module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.MultiIndex
public import PaperLib.Order.Partition.Pairing
public import Mathlib.GroupTheory.GroupAction.Quotient

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Half-Edge Pairings, Isomorphism Groups, and Sunset Symmetry Factors

Formalizes pre-Feynman vertices and half-edges, the isomorphism group of Feynman diagrams and
multi-indices, loopless half-edge pairings and their induced multigraphs, orbit and stabilizer
characterizations for the `PreIsoGroup` action on pairings, and concrete `k`-edge banana and
sunset (`k = 3`) diagrams under standard Lean axioms, following Bruned and Hou
(`arXiv:2501.08151v3`, Sections 2.1, 3, and 4.1).

## Main declarations

- `PreVertex`, `PreHalfEdge`, `ActivePreVertex`, `DiagramHalfEdge`: canonical labeled vertices and
  half-edges of a raw multi-index or concrete Feynman diagram.
- `PreIsoGroup`, `DiagramIsoGroup`: vertex and half-edge permutation groups preserving attachment,
  with cardinalities equal to `rawSymmFactorM` and `symmFactorM`.
- `IsLooplessPairing`, `LooplessPairing`, `pairingGraph`: loopless half-edge pairings and their
  induced finite loopless multigraphs.
- `pairingGraphIsoOfGroup`, `liftPairingGraphIso`, `nonempty_pairingGraphIso_iff_mem_orbit`,
  `stabilizer_looplessPairing_equiv_aut`: equivalence between `PreIsoGroup` orbits/stabilizers and
  isomorphisms/automorphisms of `pairingGraph`.
- `concreteBanana`, `concreteFGIII`, `fgIII`: concrete `k`-edge banana and sunset (`k = 3`)
  diagrams with explicit multi-index and symmetry-factor evaluations.

## Source correspondence

- Loopless half-edge pairings and pre-Feynman diagrams (`multi_indices_QFT.tex`, L1649,
  `eq:pairing_problem`, L1921–1928)
- Isomorphism group of Feynman diagrams (`def:iso_group`, L2308–2322)
- Orbit-Stabilizer action and stabilizer identification (`prop:Sta_Orb`, L2324–2349)
- Sunset diagram `\FGIII` symmetry factors (Example, L2354–2382)

## Formalization Notes

None.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators DiagramAut

/-! ### Pre-Feynman Vertices, Half-Edges, and Isomorphism Groups -/

@[expose] public section

/-- Canonical labeled vertices encoded by a raw multi-index `\beta`: pairs of an arity
`k \in \beta.\mathrm{support}` and a vertex index in `Fin (\beta k)`. -/
abbrev PreVertex (β : RawMultiIndex) := Σ k : β.support, Fin (β k.1)

/-- Canonical half-edges encoded by a raw multi-index `\beta`: pairs of a vertex
`v : PreVertex \beta` and a half-edge slot in `Fin v.1.1`. -/
abbrev PreHalfEdge (β : RawMultiIndex) := Σ v : PreVertex β, Fin v.1.1

/-- Positive-arity labeled vertices of a raw multi-index `\beta`. -/
abbrev ActivePreVertex (β : RawMultiIndex) := { v : PreVertex β // 0 < v.1.1 }

/-- Half-edges of a concrete Feynman diagram `G`, realized as vertex-incidence pairs
`(v, e)` with `e \in G.\mathrm{incEdges}\ v`. -/
noncomputable abbrev DiagramHalfEdge (G : ConcreteDiagram) := Σ v : Fin G.nv, G.incEdges v

/-- The pre-isomorphism group on `(PreVertex \beta, PreHalfEdge \beta)` consisting of vertex and
half-edge permutations compatible with half-edge attachment. -/
@[ext]
structure PreIsoGroup (β : RawMultiIndex) where
  /-- Permutation of labeled vertices. -/
  hV : Equiv.Perm (PreVertex β)
  /-- Permutation of labeled half-edges. -/
  hL : Equiv.Perm (PreHalfEdge β)
  /-- Half-edge attachment is preserved under `(hV, hL)`. -/
  map_fst : ∀ ℓ : PreHalfEdge β, (hL ℓ).1 = hV ℓ.1

/-- The isomorphism group `\mathrm{Iso}(G)` of a concrete Feynman diagram `G`, consisting of
vertex permutations and half-edge permutations preserving vertex attachment. -/
@[ext]
structure DiagramIsoGroup (G : ConcreteDiagram) where
  /-- Permutation of the vertices of `G`. -/
  hV : Equiv.Perm (Fin G.nv)
  /-- Permutation of the half-edges of `G`. -/
  hL : Equiv.Perm (DiagramHalfEdge G)
  /-- Half-edge attachment is preserved under `(hV, hL)`. -/
  map_fst : ∀ ℓ : DiagramHalfEdge G, (hL ℓ).1 = hV ℓ.1

end

public section

/-- The arity `k` of a pre-Feynman vertex `v : PreVertex \beta`. -/
def PreVertex.arity {β : RawMultiIndex} (v : PreVertex β) : ℕ := v.1.1

@[simp]
theorem PreVertex.arity_def {β : RawMultiIndex} (v : PreVertex β) : v.arity = v.1.1 := by rfl

/-- Congruence of `PreVertex` along raw multi-index equality. -/
def preVertexCongr {β₁ β₂ : RawMultiIndex} (h : β₁ = β₂) : PreVertex β₁ ≃ PreVertex β₂ :=
  h ▸ Equiv.refl (PreVertex β₁)

@[simp]
theorem preVertexCongr_arity {β₁ β₂ : RawMultiIndex} (h : β₁ = β₂) (v : PreVertex β₁) :
    (preVertexCongr h v).1.1 = v.1.1 := by
  subst h; rfl

/-- The number of pre-Feynman vertices of `\beta` equals `multiNorm \beta`. -/
theorem card_preVertex (β : RawMultiIndex) : Fintype.card (PreVertex β) = multiNorm β := by
  classical
  rw [Fintype.card_sigma, multiNorm_def, Finsupp.sum]
  simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort β.support (fun k ↦ β k)

/-- The number of pre-Feynman half-edges of `\beta` equals `multiEdgeSum \beta`. -/
theorem card_preHalfEdge (β : RawMultiIndex) :
    Fintype.card (PreHalfEdge β) = multiEdgeSum β := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [multiEdgeSum_def, Finsupp.sum]
  rw [Finset.sum_coe_sort β.support (fun k ↦ β k * k)]
  exact Finset.sum_congr rfl fun k _ ↦ Nat.mul_comm (β k) k

/-- When `\beta 0 = 0`, every vertex in `PreVertex \beta` has arity at least `1`. -/
theorem PreVertex.one_le_arity_of_apply_zero {β : RawMultiIndex} (hβ : β 0 = 0)
    (v : PreVertex β) : 1 ≤ v.1.1 := by
  have hmem : v.1.1 ∈ β.support := v.1.2
  have hne : β v.1.1 ≠ 0 := Finsupp.mem_support_iff.mp hmem
  have hv0 : v.1.1 ≠ 0 := fun h0 ↦ hne (h0 ▸ hβ)
  omega

/-- Every vertex of a populated multi-index `\beta \in \mathbf{M}` has arity at least `1`. -/
theorem PreVertex.one_le_arity_multiIndex (β : MultiIndex) (v : PreVertex β.1) : 1 ≤ v.1.1 :=
  PreVertex.one_le_arity_of_apply_zero β.apply_zero v

/-- When `\beta 0 = 0`, `ActivePreVertex \beta` is canonically equivalent to `PreVertex \beta`. -/
def activePreVertexEquiv {β : RawMultiIndex} (hβ : β 0 = 0) :
    ActivePreVertex β ≃ PreVertex β where
  toFun v := v.1
  invFun v := ⟨v, PreVertex.one_le_arity_of_apply_zero hβ v⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem activePreVertexEquiv_apply {β : RawMultiIndex} (hβ : β 0 = 0) (v : ActivePreVertex β) :
    activePreVertexEquiv hβ v = v.1 := by rfl

private theorem preVertex_ext {β : RawMultiIndex} {u w : PreVertex β}
    (h1 : u.1.1 = w.1.1) (h2 : u.2.1 = w.2.1) : u = w := by
  rcases u with ⟨⟨uk, hu⟩, ⟨uj, huj⟩⟩
  rcases w with ⟨⟨wk, hw⟩, ⟨wj, hwj⟩⟩
  dsimp at h1 h2
  subst h1; subst h2; rfl

private theorem preHalfEdge_ext {β : RawMultiIndex} {x y : PreHalfEdge β}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨xv, ⟨xi, hxi⟩⟩
  rcases y with ⟨yv, ⟨yi, hyi⟩⟩
  dsimp at h1 h2
  subst h1; subst h2; rfl

private theorem diagramHalfEdge_ext {G : ConcreteDiagram} {x y : DiagramHalfEdge G}
    (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  rcases x with ⟨xv, ⟨xe, hxe⟩⟩
  rcases y with ⟨yv, ⟨ye, hye⟩⟩
  dsimp at h1 h2
  subst h1; subst h2; rfl

/-- Canonical arity-preserving bijection from any finite vertex type `V` with arity function
`arity : V → ℕ` to `PreVertex (∑ v : V, Finsupp.single (arity v) 1)`. -/
noncomputable def equivPreVertexOfArity {V : Type*} [Fintype V] (arity : V → ℕ) :
    V ≃ PreVertex (∑ v : V, Finsupp.single (arity v) 1) := by
  classical
  set β : RawMultiIndex := ∑ v : V, Finsupp.single (arity v) 1
  have hmem : ∀ v : V, arity v ∈ β.support := by
    intro v
    rw [Finsupp.mem_support_iff]
    have hval : β (arity v) = (Finset.univ.filter fun w : V ↦ arity w = arity v).card := by
      change (Finsupp.applyAddHom (arity v)) (∑ w : V, Finsupp.single (arity w) 1) = _
      rw [map_sum, Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      simp [Finsupp.single_apply, eq_comm]
    rw [hval]
    exact (Finset.card_pos.mpr ⟨v, by simp⟩).ne'
  have hcard : ∀ k : β.support, Fintype.card { v : V // arity v = k.1 } = β k.1 := by
    intro k
    rw [Fintype.card_subtype]
    change _ = (Finsupp.applyAddHom k.1) (∑ w : V, Finsupp.single (arity w) 1)
    rw [map_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [Finsupp.single_apply, eq_comm]
  let e1 : V ≃ Σ k : β.support, { v : V // arity v = k.1 } :=
    { toFun := fun v ↦ ⟨⟨arity v, hmem v⟩, ⟨v, rfl⟩⟩
      invFun := fun ⟨_, v⟩ ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨k, hk⟩, ⟨v, hv⟩⟩ ↦ by
        dsimp at hv
        subst hv
        rfl }
  exact e1.trans (Equiv.sigmaCongrRight fun k ↦ Fintype.equivFinOfCardEq (hcard k))

/-- `equivPreVertexOfArity` preserves the arity of every vertex. -/
@[simp]
theorem equivPreVertexOfArity_arity {V : Type*} [Fintype V] (arity : V → ℕ) (v : V) :
    (equivPreVertexOfArity arity v).1.1 = arity v := by
  simp [equivPreVertexOfArity]

/-- Canonical arity-preserving bijection `Fin G.nv ≃ PreVertex G.countingMapRaw` for a concrete
Feynman diagram `G`. -/
noncomputable def ConcreteDiagram.vertexEquivPreVertex (G : ConcreteDiagram) :
    Fin G.nv ≃ PreVertex G.countingMapRaw :=
  (equivPreVertexOfArity G.arity).trans (preVertexCongr G.countingMapRaw_def.symm)

@[simp]
theorem ConcreteDiagram.vertexEquivPreVertex_arity (G : ConcreteDiagram) (v : Fin G.nv) :
    (G.vertexEquivPreVertex v).1.1 = G.arity v := by
  simp [ConcreteDiagram.vertexEquivPreVertex]

/-- Canonical half-edge bijection `DiagramHalfEdge G ≃ PreHalfEdge G.countingMapRaw` compatible
with `G.vertexEquivPreVertex`. -/
noncomputable def ConcreteDiagram.halfEdgeEquivPreHalfEdge (G : ConcreteDiagram) :
    DiagramHalfEdge G ≃ PreHalfEdge G.countingMapRaw :=
  Equiv.sigmaCongr G.vertexEquivPreVertex fun v ↦
    Fintype.equivFinOfCardEq <| by
      rw [Fintype.card_coe, ← G.arity_eq_card_incEdges v, G.vertexEquivPreVertex_arity v]

@[simp]
theorem ConcreteDiagram.halfEdgeEquivPreHalfEdge_fst (G : ConcreteDiagram)
    (ℓ : DiagramHalfEdge G) :
    (G.halfEdgeEquivPreHalfEdge ℓ).1 = G.vertexEquivPreVertex ℓ.1 := by rfl

@[simp]
theorem ConcreteDiagram.halfEdgeEquivPreHalfEdge_symm_fst (G : ConcreteDiagram)
    (ℓ : PreHalfEdge G.countingMapRaw) :
    (G.halfEdgeEquivPreHalfEdge.symm ℓ).1 = G.vertexEquivPreVertex.symm ℓ.1 := by rfl

namespace PreIsoGroup

variable {β : RawMultiIndex}

/-- Group structure on `PreIsoGroup \beta` under composition of permutations. -/
instance instGroupPreIsoGroup (β : RawMultiIndex) : Group (PreIsoGroup β) where
  one := ⟨1, 1, fun _ ↦ rfl⟩
  mul g₁ g₂ := ⟨g₁.hV * g₂.hV, g₁.hL * g₂.hL, fun ℓ ↦ by
    change (g₁.hL (g₂.hL ℓ)).1 = g₁.hV (g₂.hV ℓ.1)
    rw [g₁.map_fst, g₂.map_fst]⟩
  inv g := ⟨g.hV⁻¹, g.hL⁻¹, fun ℓ ↦ g.hV.injective <| by
    have h1 := g.map_fst (g.hL⁻¹ ℓ)
    change (g.hL (g.hL.symm ℓ)).1 = g.hV (g.hL.symm ℓ).1 at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (Equiv.apply_symm_apply g.hV ℓ.1).symm⟩
  mul_assoc _ _ _ := PreIsoGroup.ext rfl rfl
  one_mul _ := PreIsoGroup.ext rfl rfl
  mul_one _ := PreIsoGroup.ext rfl rfl
  inv_mul_cancel g :=
    PreIsoGroup.ext (Equiv.ext fun x ↦ g.hV.symm_apply_apply x)
      (Equiv.ext fun x ↦ g.hL.symm_apply_apply x)

@[simp] theorem one_hV : (1 : PreIsoGroup β).hV = 1 := by rfl
@[simp] theorem one_hL : (1 : PreIsoGroup β).hL = 1 := by rfl
@[simp] theorem mul_hV (g₁ g₂ : PreIsoGroup β) : (g₁ * g₂).hV = g₁.hV * g₂.hV := by rfl
@[simp] theorem mul_hL (g₁ g₂ : PreIsoGroup β) : (g₁ * g₂).hL = g₁.hL * g₂.hL := by rfl
@[simp] theorem inv_hV (g : PreIsoGroup β) : g⁻¹.hV = g.hV⁻¹ := by rfl
@[simp] theorem inv_hL (g : PreIsoGroup β) : g⁻¹.hL = g.hL⁻¹ := by rfl

/-- `PreIsoGroup \beta` is finite. -/
noncomputable instance instFintypePreIsoGroup (β : RawMultiIndex) : Fintype (PreIsoGroup β) :=
  Fintype.ofInjective (fun g : PreIsoGroup β ↦ (g.hV, g.hL)) fun _ _ h ↦
    PreIsoGroup.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- Every element of `PreIsoGroup \beta` preserves vertex arities. -/
@[simp]
theorem fst_hV (g : PreIsoGroup β) (v : PreVertex β) : (g.hV v).1 = v.1 := by
  apply Subtype.ext
  let f₁ : Fin v.1.1 ≃ { ℓ : PreHalfEdge β // ℓ.1 = v } :=
    { toFun := fun i ↦ ⟨⟨v, i⟩, rfl⟩
      invFun := fun ⟨⟨w, i⟩, hw⟩ ↦ Fin.cast (congrArg (fun u : PreVertex β ↦ u.1.1) hw) i
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ Subtype.ext (preHalfEdge_ext hw.symm rfl) }
  let f₂ : { ℓ : PreHalfEdge β // ℓ.1 = v } ≃ { ℓ' : PreHalfEdge β // ℓ'.1 = g.hV v } :=
    { toFun := fun ⟨ℓ, hℓ⟩ ↦ ⟨g.hL ℓ, (g.map_fst ℓ).trans (congrArg g.hV hℓ)⟩
      invFun := fun ⟨ℓ', hℓ'⟩ ↦ ⟨g.hL.symm ℓ', g.hV.injective <| by
        have h1 := g.map_fst (g.hL.symm ℓ')
        rw [Equiv.apply_symm_apply, hℓ'] at h1
        exact h1.symm⟩
      left_inv := fun ⟨ℓ, _⟩ ↦ Subtype.ext (g.hL.symm_apply_apply ℓ)
      right_inv := fun ⟨ℓ', _⟩ ↦ Subtype.ext (g.hL.apply_symm_apply ℓ') }
  let f₃ : { ℓ' : PreHalfEdge β // ℓ'.1 = g.hV v } ≃ Fin (g.hV v).1.1 :=
    { toFun := fun ⟨⟨w, i⟩, hw⟩ ↦ Fin.cast (congrArg (fun u : PreVertex β ↦ u.1.1) hw) i
      invFun := fun i ↦ ⟨⟨g.hV v, i⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ Subtype.ext (preHalfEdge_ext hw.symm rfl)
      right_inv := fun _ ↦ Fin.ext rfl }
  have hcard := Fintype.card_congr (f₁.trans (f₂.trans f₃))
  simpa using hcard.symm

/-- Decomposition of `PreIsoGroup \beta` into arity-preserving vertex permutations and half-edge
slot permutations at each vertex. -/
private def decomposeEquiv (β : RawMultiIndex) :
    PreIsoGroup β ≃
      (∀ k : β.support, Equiv.Perm (Fin (β k.1))) ×
        (∀ k : β.support, Fin (β k.1) → Equiv.Perm (Fin k.1)) where
  toFun g :=
    (fun k ↦
      let vSlot : ∀ h : PreIsoGroup β, Fin (β k.1) → Fin (β k.1) := fun h j ↦
        Fin.cast (congrArg (fun s : β.support ↦ β s.1) (fst_hV h ⟨k, j⟩)) (h.hV ⟨k, j⟩).2
      have hv_eq : ∀ (h : PreIsoGroup β) (j : Fin (β k.1)),
          h.hV ⟨k, j⟩ = ⟨k, vSlot h j⟩ := fun h j ↦
        preVertex_ext (congrArg Subtype.val (fst_hV h ⟨k, j⟩)) rfl
      { toFun := vSlot g
        invFun := vSlot g⁻¹
        left_inv := fun j ↦ by
          apply Fin.ext
          have hc : g⁻¹.hV (g.hV ⟨k, j⟩) = ⟨k, j⟩ := g.hV.symm_apply_apply ⟨k, j⟩
          rw [hv_eq g j, hv_eq g⁻¹ (vSlot g j)] at hc
          exact congrArg (fun v : PreVertex β ↦ v.2.1) hc
        right_inv := fun j ↦ by
          apply Fin.ext
          have hc : g.hV (g⁻¹.hV ⟨k, j⟩) = ⟨k, j⟩ := g.hV.apply_symm_apply ⟨k, j⟩
          rw [hv_eq g⁻¹ j, hv_eq g (vSlot g⁻¹ j)] at hc
          exact congrArg (fun v : PreVertex β ↦ v.2.1) hc },
     fun k j ↦
      let j' : Fin (β k.1) :=
        Fin.cast (congrArg (fun s : β.support ↦ β s.1) (fst_hV g ⟨k, j⟩)) (g.hV ⟨k, j⟩).2
      have hv : g.hV ⟨k, j⟩ = ⟨k, j'⟩ :=
        preVertex_ext (congrArg Subtype.val (fst_hV g ⟨k, j⟩)) rfl
      have hv_inv : g⁻¹.hV ⟨k, j'⟩ = ⟨k, j⟩ := by
        rw [← hv]; exact g.hV.symm_apply_apply ⟨k, j⟩
      let hfst : ∀ i : Fin k.1, (g.hL ⟨⟨k, j⟩, i⟩).1.1 = k.1 := fun i ↦ by
        rw [g.map_fst, fst_hV]
      let hfst_inv : ∀ i : Fin k.1, (g⁻¹.hL ⟨⟨k, j'⟩, i⟩).1.1 = k.1 := fun i ↦ by
        rw [g⁻¹.map_fst, fst_hV]
      { toFun := fun i ↦ Fin.cast (hfst i) (g.hL ⟨⟨k, j⟩, i⟩).2
        invFun := fun i ↦ Fin.cast (hfst_inv i) (g⁻¹.hL ⟨⟨k, j'⟩, i⟩).2
        left_inv := fun i ↦ by
          apply Fin.ext
          have hℓ : g.hL ⟨⟨k, j⟩, i⟩ =
              ⟨⟨k, j'⟩, Fin.cast (hfst i) (g.hL ⟨⟨k, j⟩, i⟩).2⟩ :=
            preHalfEdge_ext ((g.map_fst ⟨⟨k, j⟩, i⟩).trans hv) rfl
          have hc : g⁻¹.hL (g.hL ⟨⟨k, j⟩, i⟩) = ⟨⟨k, j⟩, i⟩ :=
            g.hL.symm_apply_apply ⟨⟨k, j⟩, i⟩
          rw [hℓ] at hc
          simpa using congrArg (fun ℓ : PreHalfEdge β ↦ ℓ.2.1) hc
        right_inv := fun i ↦ by
          apply Fin.ext
          have hℓ : g⁻¹.hL ⟨⟨k, j'⟩, i⟩ =
              ⟨⟨k, j⟩, Fin.cast (hfst_inv i) (g⁻¹.hL ⟨⟨k, j'⟩, i⟩).2⟩ :=
            preHalfEdge_ext ((g⁻¹.map_fst ⟨⟨k, j'⟩, i⟩).trans hv_inv) rfl
          have hc : g.hL (g⁻¹.hL ⟨⟨k, j'⟩, i⟩) = ⟨⟨k, j'⟩, i⟩ :=
            g.hL.apply_symm_apply ⟨⟨k, j'⟩, i⟩
          rw [hℓ] at hc
          simpa using congrArg (fun ℓ : PreHalfEdge β ↦ ℓ.2.1) hc })
  invFun p :=
    { hV :=
        { toFun := fun ⟨k, j⟩ ↦ ⟨k, p.1 k j⟩
          invFun := fun ⟨k, j⟩ ↦ ⟨k, (p.1 k).symm j⟩
          left_inv := fun ⟨k, j⟩ ↦ by simp
          right_inv := fun ⟨k, j⟩ ↦ by simp }
      hL :=
        { toFun := fun ⟨⟨k, j⟩, i⟩ ↦ ⟨⟨k, p.1 k j⟩, p.2 k j i⟩
          invFun := fun ⟨⟨k, j⟩, i⟩ ↦ ⟨⟨k, (p.1 k).symm j⟩, (p.2 k ((p.1 k).symm j)).symm i⟩
          left_inv := fun ⟨⟨k, j⟩, i⟩ ↦ by simp
          right_inv := fun ⟨⟨k, j⟩, i⟩ ↦ by simp }
      map_fst := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  left_inv g := by
    refine PreIsoGroup.ext (Equiv.ext fun ⟨k, j⟩ ↦ ?_) (Equiv.ext fun ⟨⟨k, j⟩, i⟩ ↦ ?_)
    · exact preVertex_ext (congrArg Subtype.val (fst_hV g ⟨k, j⟩)).symm rfl
    · dsimp only
      refine preHalfEdge_ext ?_ rfl
      have hv : (⟨k, Fin.cast (congrArg (fun s : β.support ↦ β s.1) (fst_hV g ⟨k, j⟩))
          (g.hV ⟨k, j⟩).2⟩ : PreVertex β) = g.hV ⟨k, j⟩ :=
        preVertex_ext (congrArg Subtype.val (fst_hV g ⟨k, j⟩)).symm rfl
      exact hv.trans (g.map_fst ⟨⟨k, j⟩, i⟩).symm
  right_inv := fun ⟨_, _⟩ ↦
    Prod.ext (funext fun _ ↦ Equiv.ext fun _ ↦ Fin.ext rfl)
      (funext fun _ ↦ funext fun _ ↦ Equiv.ext fun _ ↦ Fin.ext rfl)

end PreIsoGroup

/-- The cardinality of `PreIsoGroup \beta` equals the multi-index symmetry factor
`rawSymmFactorM \beta`. -/
@[simp]
theorem card_preIsoGroup (β : RawMultiIndex) :
    Fintype.card (PreIsoGroup β) = rawSymmFactorM β := by
  classical
  rw [Fintype.card_congr (PreIsoGroup.decomposeEquiv β), Fintype.card_prod, Fintype.card_pi,
    Fintype.card_pi]
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_fun]
  rw [← Finset.prod_mul_distrib, rawSymmFactorM_def]
  exact Finset.prod_coe_sort β.support (fun k ↦ (β k).factorial * k.factorial ^ (β k))

namespace DiagramIsoGroup

variable {G G₁ G₂ : ConcreteDiagram}

/-- Group structure on `DiagramIsoGroup G` under composition of permutations. -/
instance instGroupDiagramIsoGroup (G : ConcreteDiagram) : Group (DiagramIsoGroup G) where
  one := ⟨1, 1, fun _ ↦ rfl⟩
  mul g₁ g₂ := ⟨g₁.hV * g₂.hV, g₁.hL * g₂.hL, fun ℓ ↦ by
    change (g₁.hL (g₂.hL ℓ)).1 = g₁.hV (g₂.hV ℓ.1)
    rw [g₁.map_fst, g₂.map_fst]⟩
  inv g := ⟨g.hV⁻¹, g.hL⁻¹, fun ℓ ↦ g.hV.injective <| by
    have h1 := g.map_fst (g.hL⁻¹ ℓ)
    change (g.hL (g.hL.symm ℓ)).1 = g.hV (g.hL.symm ℓ).1 at h1
    rw [Equiv.apply_symm_apply] at h1
    exact h1.symm.trans (Equiv.apply_symm_apply g.hV ℓ.1).symm⟩
  mul_assoc _ _ _ := DiagramIsoGroup.ext rfl rfl
  one_mul _ := DiagramIsoGroup.ext rfl rfl
  mul_one _ := DiagramIsoGroup.ext rfl rfl
  inv_mul_cancel g :=
    DiagramIsoGroup.ext (Equiv.ext fun x ↦ g.hV.symm_apply_apply x)
      (Equiv.ext fun x ↦ g.hL.symm_apply_apply x)

@[simp] theorem one_hV : (1 : DiagramIsoGroup G).hV = 1 := by rfl
@[simp] theorem one_hL : (1 : DiagramIsoGroup G).hL = 1 := by rfl
@[simp] theorem mul_hV (g₁ g₂ : DiagramIsoGroup G) : (g₁ * g₂).hV = g₁.hV * g₂.hV := by rfl
@[simp] theorem mul_hL (g₁ g₂ : DiagramIsoGroup G) : (g₁ * g₂).hL = g₁.hL * g₂.hL := by rfl
@[simp] theorem inv_hV (g : DiagramIsoGroup G) : g⁻¹.hV = g.hV⁻¹ := by rfl
@[simp] theorem inv_hL (g : DiagramIsoGroup G) : g⁻¹.hL = g.hL⁻¹ := by rfl

/-- `DiagramIsoGroup G` is finite. -/
noncomputable instance instFintypeDiagramIsoGroup (G : ConcreteDiagram) :
    Fintype (DiagramIsoGroup G) :=
  Fintype.ofInjective (fun g : DiagramIsoGroup G ↦ (g.hV, g.hL)) fun _ _ h ↦
    DiagramIsoGroup.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp h).2

/-- Every element of `DiagramIsoGroup G` preserves vertex arities. -/
theorem arity_hV (g : DiagramIsoGroup G) (v : Fin G.nv) :
    G.arity (g.hV v) = G.arity v := by
  rw [G.arity_eq_card_incEdges, G.arity_eq_card_incEdges, ← Fintype.card_coe, ← Fintype.card_coe]
  let f₁ : G.incEdges v ≃ { ℓ : DiagramHalfEdge G // ℓ.1 = v } :=
    { toFun := fun e ↦ ⟨⟨v, e⟩, rfl⟩
      invFun := fun ⟨⟨w, e⟩, hw⟩ ↦ ⟨e.1, hw ▸ e.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ Subtype.ext (diagramHalfEdge_ext hw.symm rfl) }
  let f₂ : { ℓ : DiagramHalfEdge G // ℓ.1 = v } ≃
      { ℓ' : DiagramHalfEdge G // ℓ'.1 = g.hV v } :=
    { toFun := fun ⟨ℓ, hℓ⟩ ↦ ⟨g.hL ℓ, (g.map_fst ℓ).trans (congrArg g.hV hℓ)⟩
      invFun := fun ⟨ℓ', hℓ'⟩ ↦ ⟨g.hL.symm ℓ', g.hV.injective <| by
        have h1 := g.map_fst (g.hL.symm ℓ')
        rw [Equiv.apply_symm_apply, hℓ'] at h1
        exact h1.symm⟩
      left_inv := fun ⟨ℓ, _⟩ ↦ Subtype.ext (g.hL.symm_apply_apply ℓ)
      right_inv := fun ⟨ℓ', _⟩ ↦ Subtype.ext (g.hL.apply_symm_apply ℓ') }
  let f₃ : { ℓ' : DiagramHalfEdge G // ℓ'.1 = g.hV v } ≃ G.incEdges (g.hV v) :=
    { toFun := fun ⟨⟨w, e⟩, hw⟩ ↦ ⟨e.1, hw ▸ e.2⟩
      invFun := fun e ↦ ⟨⟨g.hV v, e⟩, rfl⟩
      left_inv := fun ⟨⟨_, _⟩, hw⟩ ↦ Subtype.ext (diagramHalfEdge_ext hw.symm rfl)
      right_inv := fun _ ↦ rfl }
  exact Fintype.card_congr (f₁.trans (f₂.trans f₃)).symm

/-- Canonical group isomorphism `DiagramIsoGroup G ≃* PreIsoGroup G.countingMapRaw`. -/
noncomputable def equivPreIsoGroup (G : ConcreteDiagram) :
    DiagramIsoGroup G ≃* PreIsoGroup G.countingMapRaw where
  toFun g :=
    { hV := Equiv.permCongr G.vertexEquivPreVertex g.hV
      hL := Equiv.permCongr G.halfEdgeEquivPreHalfEdge g.hL
      map_fst := fun ℓ ↦ by
        simp [Equiv.permCongr_apply, g.map_fst] }
  invFun g :=
    { hV := Equiv.permCongr G.vertexEquivPreVertex.symm g.hV
      hL := Equiv.permCongr G.halfEdgeEquivPreHalfEdge.symm g.hL
      map_fst := fun ℓ ↦ by
        simp [Equiv.permCongr_apply, g.map_fst] }
  left_inv g :=
    DiagramIsoGroup.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
      (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
  right_inv g :=
    PreIsoGroup.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
      (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
  map_mul' g₁ g₂ :=
    PreIsoGroup.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
      (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])

/-- Half-edge bijection `DiagramHalfEdge G₁ ≃ DiagramHalfEdge G₂` induced by a diagram
isomorphism `φ : DiagramIso G₁ G₂`. -/
noncomputable def halfEdgeEquivOfIso (φ : DiagramIso G₁ G₂) :
    DiagramHalfEdge G₁ ≃ DiagramHalfEdge G₂ where
  toFun ℓ := ⟨DiagramIso.vEquiv φ ℓ.1, ⟨DiagramIso.eEquiv φ ℓ.2.1,
    G₂.mem_incEdges.mpr ((DiagramIso.map_inc_fin_iff φ ℓ.2.1 ℓ.1).mpr
      (G₁.mem_incEdges.mp ℓ.2.2))⟩⟩
  invFun ℓ := ⟨(DiagramIso.vEquiv φ).symm ℓ.1, ⟨(DiagramIso.eEquiv φ).symm ℓ.2.1,
    G₁.mem_incEdges.mpr <| by
      rw [← DiagramIso.eEquiv_symm, ← DiagramIso.vEquiv_symm]
      exact (DiagramIso.map_inc_fin_iff φ.symm ℓ.2.1 ℓ.1).mpr (G₂.mem_incEdges.mp ℓ.2.2)⟩⟩
  left_inv ℓ := diagramHalfEdge_ext (by simp) (by simp)
  right_inv ℓ := diagramHalfEdge_ext (by simp) (by simp)

/-- Group isomorphism `DiagramIsoGroup G₁ ≃* DiagramIsoGroup G₂` induced by `φ : DiagramIso G₁ G₂`.
-/
noncomputable def congrIso (φ : DiagramIso G₁ G₂) :
    DiagramIsoGroup G₁ ≃* DiagramIsoGroup G₂ where
  toFun g :=
    { hV := Equiv.permCongr (DiagramIso.vEquiv φ) g.hV
      hL := Equiv.permCongr (halfEdgeEquivOfIso φ) g.hL
      map_fst := fun ℓ ↦ by
        simp [Equiv.permCongr_apply, halfEdgeEquivOfIso, g.map_fst] }
  invFun g :=
    { hV := Equiv.permCongr (DiagramIso.vEquiv φ).symm g.hV
      hL := Equiv.permCongr (halfEdgeEquivOfIso φ).symm g.hL
      map_fst := fun ℓ ↦ by
        simp [Equiv.permCongr_apply, halfEdgeEquivOfIso, g.map_fst] }
  left_inv g :=
    DiagramIsoGroup.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
      (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
  right_inv g :=
    DiagramIsoGroup.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
      (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
  map_mul' g₁ g₂ :=
    DiagramIsoGroup.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
      (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])

end DiagramIsoGroup

/-- The cardinality of `DiagramIsoGroup G` equals `rawSymmFactorM G.countingMapRaw`. -/
@[simp]
theorem card_diagramIsoGroup (G : ConcreteDiagram) :
    Fintype.card (DiagramIsoGroup G) = rawSymmFactorM G.countingMapRaw := by
  rw [Fintype.card_congr (DiagramIsoGroup.equivPreIsoGroup G).toEquiv, card_preIsoGroup]

/-- The cardinality of `DiagramIsoGroup G` equals the multi-index symmetry factor
`symmFactorM (countingMap G.toFeynmanDiagram)`. -/
theorem card_diagramIsoGroup_eq_symmFactorM (G : ConcreteDiagram) :
    Fintype.card (DiagramIsoGroup G) = symmFactorM (countingMap G.toFeynmanDiagram) := by
  rw [card_diagramIsoGroup, symmFactorM_def, countingMap_val, countingMapRaw_mk]

/-- Isomorphic concrete Feynman diagrams have equal `DiagramIsoGroup` cardinalities. -/
theorem card_diagramIsoGroup_eq_of_iso {G₁ G₂ : ConcreteDiagram} (φ : DiagramIso G₁ G₂) :
    Fintype.card (DiagramIsoGroup G₁) = Fintype.card (DiagramIsoGroup G₂) :=
  Fintype.card_congr (DiagramIsoGroup.congrIso φ).toEquiv

/-- Canonical embedding of `DiagramAut G` into `DiagramIsoGroup G`. -/
noncomputable def DiagramAut.toDiagramIsoGroup (G : ConcreteDiagram) :
    DiagramAut G →* DiagramIsoGroup G where
  toFun φ :=
    { hV := DiagramIso.vEquiv φ
      hL := DiagramIsoGroup.halfEdgeEquivOfIso φ
      map_fst := fun _ ↦ rfl }
  map_one' :=
    DiagramIsoGroup.ext
      (Equiv.ext fun x ↦ by
        change DiagramIso.vEquiv (Graph.Iso.refl G.graph) x = x
        simp)
      (Equiv.ext fun ℓ ↦
        diagramHalfEdge_ext
          (by
            change DiagramIso.vEquiv (Graph.Iso.refl G.graph) ℓ.1 = ℓ.1
            simp)
          (by
            change DiagramIso.eEquiv (Graph.Iso.refl G.graph) ℓ.2.1 = ℓ.2.1
            simp))
  map_mul' φ ψ :=
    DiagramIsoGroup.ext
      (Equiv.ext fun x ↦ by
        change DiagramIso.vEquiv (ψ.trans φ) x = DiagramIso.vEquiv φ (DiagramIso.vEquiv ψ x)
        simp)
      (Equiv.ext fun ℓ ↦
        diagramHalfEdge_ext
          (by
            change DiagramIso.vEquiv (ψ.trans φ) ℓ.1 =
              DiagramIso.vEquiv φ (DiagramIso.vEquiv ψ ℓ.1)
            simp)
          (by
            change DiagramIso.eEquiv (ψ.trans φ) ℓ.2.1 =
              DiagramIso.eEquiv φ (DiagramIso.eEquiv ψ ℓ.2.1)
            simp))

/-- `DiagramAut.toDiagramIsoGroup G` is injective. -/
theorem DiagramAut.toDiagramIsoGroup_injective (G : ConcreteDiagram) :
    Function.Injective (DiagramAut.toDiagramIsoGroup G) := by
  intro φ ψ h
  have hv : DiagramIso.vEquiv φ = DiagramIso.vEquiv ψ := congrArg DiagramIsoGroup.hV h
  refine DiagramIso.ext_fin hv (Equiv.ext fun e ↦ ?_)
  obtain ⟨u, _, _, hlink⟩ := G.exists_isLink e
  have hu : e ∈ G.incEdges u := G.mem_incEdges.mpr hlink.inc_left
  have hL := Equiv.congr_fun (congrArg DiagramIsoGroup.hL h) ⟨u, ⟨e, hu⟩⟩
  exact congrArg (fun ℓ : DiagramHalfEdge G ↦ ℓ.2.1) hL

end

/-! ### Loopless Half-Edge Pairings and Induced Multigraphs -/

@[expose] public section

/-- A finite partition `P` of `PreHalfEdge \beta` is a loopless half-edge pairing if every block
has cardinality `2` and its two half-edges are attached to distinct vertices. -/
def IsLooplessPairing {β : RawMultiIndex}
    (P : Finpartition (Finset.univ : Finset (PreHalfEdge β))) : Prop :=
  P.IsPairing ∧ ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x.1 ≠ y.1

/-- The finite type of loopless half-edge pairings on `PreHalfEdge \beta`. -/
abbrev LooplessPairing (β : RawMultiIndex) :=
  { P : Finpartition (Finset.univ : Finset (PreHalfEdge β)) // IsLooplessPairing P }

end

public section

@[simp]
theorem isLooplessPairing_iff {β : RawMultiIndex}
    (P : Finpartition (Finset.univ : Finset (PreHalfEdge β))) :
    IsLooplessPairing P ↔
      P.IsPairing ∧ ∀ B ∈ P.parts, ∀ x ∈ B, ∀ y ∈ B, x ≠ y → x.1 ≠ y.1 := by rfl

/-- Pushforward of a `Finpartition` of `Finset.univ` along a bijection `e : \alpha \simeq \gamma`.
-/
def mapUnivFinpartition {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (e : α ≃ γ)
    (P : Finpartition (Finset.univ : Finset α)) :
    Finpartition (Finset.univ : Finset γ) :=
  Finpartition.ofExistsUnique
    (P.parts.image fun B ↦ B.image e)
    (fun _ _ ↦ Finset.subset_univ _)
    (fun b _ ↦ by
      refine ⟨(P.part (e.symm b)).image e, ?_, ?_⟩
      · refine ⟨Finset.mem_image.mpr
            ⟨P.part (e.symm b), P.part_mem.mpr (Finset.mem_univ _), rfl⟩,
          Finset.mem_image.mpr
            ⟨e.symm b, P.mem_part_self.mpr (Finset.mem_univ _), e.apply_symm_apply b⟩⟩
      · rintro t ⟨ht, hbt⟩
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨a, haB, rfl⟩ := Finset.mem_image.mp hbt
        have hBeq : B = P.part (e.symm (e a)) := by
          rw [e.symm_apply_apply]
          exact P.eq_of_mem_parts hB (P.part_mem.mpr (Finset.mem_univ a)) haB
            (P.mem_part_self.mpr (Finset.mem_univ a))
        rw [hBeq])
    (by
      intro h
      obtain ⟨B, hB, hBe⟩ := Finset.mem_image.mp h
      exact P.empty_notMem_parts (Finset.image_eq_empty.mp hBe ▸ hB))

@[simp]
theorem mapUnivFinpartition_parts {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ] (e : α ≃ γ)
    (P : Finpartition (Finset.univ : Finset α)) :
    (mapUnivFinpartition e P).parts = P.parts.image fun B ↦ B.image e := by rfl

/-- Left action of `PreIsoGroup \beta` on `LooplessPairing \beta` by permuting half-edges. -/
instance instMulActionPreIsoGroupLooplessPairing (β : RawMultiIndex) :
    MulAction (PreIsoGroup β) (LooplessPairing β) where
  smul g P :=
    ⟨mapUnivFinpartition g.hL P.1, by
      refine ⟨Finpartition.isPairing_iff.mpr fun C hC ↦ ?_, fun C hC x hx y hy hxy ↦ ?_⟩
      · rw [mapUnivFinpartition_parts] at hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        rw [Finset.card_image_of_injective B g.hL.injective]
        exact Finpartition.isPairing_iff.mp P.2.1 B hB
      · rw [mapUnivFinpartition_parts] at hC
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hC
        obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.mp hy
        have hne : x₀ ≠ y₀ := fun h ↦ hxy (congrArg g.hL h)
        rw [g.map_fst, g.map_fst]
        exact fun h ↦ P.2.2 B hB x₀ hx₀ y₀ hy₀ hne (g.hV.injective h)⟩
  one_smul P := by
    have hid : ∀ A : Finset (PreHalfEdge β), A.image (1 : PreIsoGroup β).hL = A := fun A ↦ by
      ext x
      rw [Finset.mem_image]
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩
    apply Subtype.ext; apply Finpartition.ext
    change (mapUnivFinpartition (1 : PreIsoGroup β).hL P.1).parts = P.1.parts
    rw [mapUnivFinpartition_parts]
    ext B
    rw [Finset.mem_image]
    exact ⟨fun ⟨A, hA, hAB⟩ ↦ (hid A ▸ hAB) ▸ hA, fun hB ↦ ⟨B, hB, hid B⟩⟩
  mul_smul g₁ g₂ P := by
    have hcomp : ∀ A : Finset (PreHalfEdge β),
        (A.image g₂.hL).image g₁.hL = A.image (g₁ * g₂).hL := fun A ↦ by
      ext x
      simp only [Finset.mem_image, PreIsoGroup.mul_hL, Equiv.Perm.mul_apply]
      exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ ⟨a, ha, hax⟩,
        fun ⟨a, ha, hax⟩ ↦ ⟨g₂.hL a, ⟨a, ha, rfl⟩, hax⟩⟩
    apply Subtype.ext; apply Finpartition.ext
    change (mapUnivFinpartition (g₁ * g₂).hL P.1).parts =
      (mapUnivFinpartition g₁.hL (mapUnivFinpartition g₂.hL P.1)).parts
    rw [mapUnivFinpartition_parts, mapUnivFinpartition_parts, mapUnivFinpartition_parts]
    ext C
    simp only [Finset.mem_image]
    exact ⟨fun ⟨B, hB, hBC⟩ ↦ ⟨B.image g₂.hL, ⟨B, hB, rfl⟩, (hcomp B).trans hBC⟩,
      fun ⟨_, ⟨B, hB, rfl⟩, hBC⟩ ↦ ⟨B, hB, (hcomp B).symm.trans hBC⟩⟩

@[simp]
theorem smul_looplessPairing_parts {β : RawMultiIndex} (g : PreIsoGroup β)
    (P : LooplessPairing β) :
    (g • P).1.parts = P.1.parts.image fun B ↦ B.image g.hL := by
  change (mapUnivFinpartition g.hL P.1).parts = _
  rw [mapUnivFinpartition_parts]

/-- Congruence of `LooplessPairing` along raw multi-index equality. -/
def looplessPairingCongr {β₁ β₂ : RawMultiIndex} (h : β₁ = β₂) :
    LooplessPairing β₁ ≃ LooplessPairing β₂ :=
  h ▸ Equiv.refl (LooplessPairing β₁)

/-- Every block of a `LooplessPairing` consists of two half-edges attached to distinct
positive-arity vertices. -/
theorem LooplessPairing.exists_pair {β : RawMultiIndex} (P : LooplessPairing β)
    (B : P.1.parts) :
    ∃ x y : PreHalfEdge β, x ≠ y ∧ x.1 ≠ y.1 ∧ B.1 = {x, y} := by
  have hcard : B.1.card = 2 := Finpartition.isPairing_iff.mp P.2.1 B.1 B.2
  obtain ⟨x, y, hxy, hB⟩ := Finset.card_eq_two.mp hcard
  have hxB : x ∈ B.1 := by rw [hB]; simp
  have hyB : y ∈ B.1 := by rw [hB]; simp
  exact ⟨x, y, hxy, P.2.2 B.1 B.2 x hxB y hyB hxy, hB⟩

/-- The finite loopless multigraph on `ActivePreVertex \beta` and `P.1.parts` induced by a
loopless half-edge pairing `P`. -/
def pairingGraph {β : RawMultiIndex} (P : LooplessPairing β) :
    Graph (ActivePreVertex β) P.1.parts where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink B u w := u ≠ w ∧ (∃ x ∈ B.1, x.1 = u.1) ∧ (∃ y ∈ B.1, y.1 = w.1)
  isLink_symm _ _ := ⟨fun _ _ ⟨hne, hx, hy⟩ ↦ ⟨hne.symm, hy, hx⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro B u w u' w' ⟨_, ⟨x, hxB, hxu⟩, _⟩ ⟨hu'w', ⟨x', hx'B, hx'u'⟩, ⟨y', hy'B, hy'w'⟩⟩
    obtain ⟨a, b, _, _, hB⟩ := P.exists_pair B
    have hmem : ∀ z ∈ B.1, z = a ∨ z = b := fun z hz ↦ by
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hz; exact hz
    have hneq : x' ≠ y' := fun h ↦ hu'w' (Subtype.ext (hx'u'.symm.trans (h ▸ hy'w')))
    rcases hmem x hxB with rfl | rfl <;> rcases hmem x' hx'B with rfl | rfl <;>
      rcases hmem y' hy'B with rfl | rfl
    · exact absurd rfl hneq
    · exact Or.inl (Subtype.ext (hxu.symm.trans hx'u'))
    · exact Or.inr (Subtype.ext (hxu.symm.trans hy'w'))
    · exact absurd rfl hneq
    · exact absurd rfl hneq
    · exact Or.inr (Subtype.ext (hxu.symm.trans hy'w'))
    · exact Or.inl (Subtype.ext (hxu.symm.trans hx'u'))
    · exact absurd rfl hneq
  edge_mem_iff_exists_isLink B := by
    simp only [Set.mem_univ, true_iff]
    obtain ⟨x, y, _, hvne, hB⟩ := P.exists_pair B
    have hxpos : 0 < x.1.1.1 := Nat.zero_lt_of_lt x.2.2
    have hypos : 0 < y.1.1.1 := Nat.zero_lt_of_lt y.2.2
    refine ⟨⟨x.1, hxpos⟩, ⟨y.1, hypos⟩, fun h ↦ hvne (congrArg Subtype.val h),
      ⟨x, by rw [hB]; simp, rfl⟩, ⟨y, by rw [hB]; simp, rfl⟩⟩

@[simp]
theorem pairingGraph_vertexSet {β : RawMultiIndex} (P : LooplessPairing β) :
    (pairingGraph P).vertexSet = Set.univ := by rfl

@[simp]
theorem pairingGraph_edgeSet {β : RawMultiIndex} (P : LooplessPairing β) :
    (pairingGraph P).edgeSet = Set.univ := by rfl

theorem pairingGraph_isLink_iff {β : RawMultiIndex} (P : LooplessPairing β)
    (B : P.1.parts) (u w : ActivePreVertex β) :
    (pairingGraph P).IsLink B u w ↔
      u ≠ w ∧ (∃ x ∈ B.1, x.1 = u.1) ∧ (∃ y ∈ B.1, y.1 = w.1) := by rfl

/-- `pairingGraph P` has no self-loops. -/
instance instLooplessPairingGraph {β : RawMultiIndex} (P : LooplessPairing β) :
    (pairingGraph P).Loopless where
  not_isLoopAt B v h := by
    rw [← Graph.isLink_self_iff, pairingGraph_isLink_iff] at h
    exact h.1 rfl

/-- Incidence in `pairingGraph P` holds iff `B` contains a half-edge attached to `v`. -/
theorem pairingGraph_inc_iff {β : RawMultiIndex} (P : LooplessPairing β)
    (B : P.1.parts) (v : ActivePreVertex β) :
    (pairingGraph P).Inc B v ↔ ∃ x ∈ B.1, x.1 = v.1 := by
  constructor
  · rintro ⟨w, hlink⟩
    exact (pairingGraph_isLink_iff P B v w).mp hlink |>.2.1
  · rintro ⟨x, hxB, hxv⟩
    obtain ⟨a, b, _, hvne, hB⟩ := P.exists_pair B
    have hmem : x = a ∨ x = b := by
      rw [hB, Finset.mem_insert, Finset.mem_singleton] at hxB; exact hxB
    rcases hmem with rfl | rfl
    · refine ⟨⟨b.1, Nat.zero_lt_of_lt b.2.2⟩, ?_⟩
      rw [pairingGraph_isLink_iff]
      exact ⟨fun h ↦ hvne (hxv.trans (congrArg Subtype.val h)),
        ⟨x, by rw [hB]; simp, hxv⟩, ⟨b, by rw [hB]; simp, rfl⟩⟩
    · refine ⟨⟨a.1, Nat.zero_lt_of_lt a.2.2⟩, ?_⟩
      rw [pairingGraph_isLink_iff]
      exact ⟨fun h ↦ hvne ((congrArg Subtype.val h).symm.trans hxv.symm),
        ⟨x, by rw [hB]; simp, hxv⟩, ⟨a, by rw [hB]; simp, rfl⟩⟩

/-- An incident block `B` of `pairingGraph P` at `v` contains a unique half-edge attached to `v`. -/
theorem pairingGraph_existsUnique_mem_of_inc {β : RawMultiIndex} (P : LooplessPairing β)
    {B : P.1.parts} {v : ActivePreVertex β} (hinc : (pairingGraph P).Inc B v) :
    ∃! x : PreHalfEdge β, x ∈ B.1 ∧ x.1 = v.1 := by
  obtain ⟨x, hxB, hxv⟩ := (pairingGraph_inc_iff P B v).mp hinc
  refine ⟨x, ⟨hxB, hxv⟩, fun y ⟨hyB, hyv⟩ ↦ ?_⟩
  by_contra hyx
  exact P.2.2 B.1 B.2 y hyB x hxB hyx (hyv.trans hxv.symm)

/-- Every active vertex in `pairingGraph P` has at least one incident link. -/
theorem pairingGraph_exists_isLink {β : RawMultiIndex} (P : LooplessPairing β)
    (v : ActivePreVertex β) :
    ∃ (B : P.1.parts) (w : ActivePreVertex β), (pairingGraph P).IsLink B v w := by
  let ℓ : PreHalfEdge β := ⟨v.1, ⟨0, v.2⟩⟩
  have hBmem : P.1.part ℓ ∈ P.1.parts := P.1.part_mem.mpr (Finset.mem_univ ℓ)
  have hℓB : ℓ ∈ P.1.part ℓ := P.1.mem_part_self.mpr (Finset.mem_univ ℓ)
  have hinc : (pairingGraph P).Inc ⟨P.1.part ℓ, hBmem⟩ v :=
    (pairingGraph_inc_iff P ⟨P.1.part ℓ, hBmem⟩ v).mpr ⟨ℓ, hℓB, rfl⟩
  obtain ⟨w, hw⟩ := hinc
  exact ⟨⟨P.1.part ℓ, hBmem⟩, w, hw⟩

/-- Every element `g : PreIsoGroup \beta` induces a graph isomorphism
`pairingGraph P ≃ pairingGraph (g • P)`. -/
def pairingGraphIsoOfGroup {β : RawMultiIndex} (g : PreIsoGroup β) (P : LooplessPairing β) :
    Graph.Iso (pairingGraph P) (pairingGraph (g • P)) where
  vertexEquiv :=
    { toFun := fun ⟨v, _⟩ ↦ ⟨⟨g.hV v.1, by
        have := PreIsoGroup.fst_hV g v.1
        rw [congrArg Subtype.val this]; exact v.2⟩, trivial⟩
      invFun := fun ⟨v, _⟩ ↦ ⟨⟨g⁻¹.hV v.1, by
        have := PreIsoGroup.fst_hV g⁻¹ v.1
        rw [congrArg Subtype.val this]; exact v.2⟩, trivial⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Subtype.ext (g.hV.symm_apply_apply v.1))
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (Subtype.ext (g.hV.apply_symm_apply v.1)) }
  edgeEquiv :=
    { toFun := fun ⟨B, _⟩ ↦ ⟨⟨B.1.image g.hL, by
        rw [smul_looplessPairing_parts]
        exact Finset.mem_image.mpr ⟨B.1, B.2, rfl⟩⟩, trivial⟩
      invFun := fun ⟨C, _⟩ ↦ ⟨⟨C.1.image g⁻¹.hL, by
        let Cval : Finset (PreHalfEdge β) := C.1
        have hC : Cval ∈ (g • P).1.parts := C.2
        rw [smul_looplessPairing_parts] at hC
        obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
        have hEq : Cval.image g⁻¹.hL = B := by
          rw [← hBC]
          ext x
          simp only [Finset.mem_image, PreIsoGroup.inv_hL]
          exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ (g.hL.symm_apply_apply a).symm.trans hax ▸ ha,
            fun hx ↦ ⟨g.hL x, ⟨x, hx, rfl⟩, g.hL.symm_apply_apply x⟩⟩
        exact hEq ▸ hB⟩, trivial⟩
      left_inv := fun ⟨B, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext x
        simp only [Finset.mem_image, PreIsoGroup.inv_hL]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ (g.hL.symm_apply_apply a).symm.trans hax ▸ ha,
          fun hx ↦ ⟨g.hL x, ⟨x, hx, rfl⟩, g.hL.symm_apply_apply x⟩⟩
      right_inv := fun ⟨C, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext x
        simp only [Finset.mem_image, PreIsoGroup.inv_hL]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ (g.hL.apply_symm_apply a).symm.trans hax ▸ ha,
          fun hx ↦ ⟨g.hL.symm x, ⟨x, hx, rfl⟩, g.hL.apply_symm_apply x⟩⟩ }
  map_isLink_iff := by
    rintro ⟨B, _⟩ ⟨u, _⟩ ⟨w, _⟩
    have hu : 0 < (g.hV u.1).1.1 := by
      have := PreIsoGroup.fst_hV g u.1; rw [congrArg Subtype.val this]; exact u.2
    have hw : 0 < (g.hV w.1).1.1 := by
      have := PreIsoGroup.fst_hV g w.1; rw [congrArg Subtype.val this]; exact w.2
    change ((⟨g.hV u.1, hu⟩ : ActivePreVertex β) ≠ ⟨g.hV w.1, hw⟩ ∧
        (∃ x ∈ B.1.image g.hL, x.1 = g.hV u.1) ∧ (∃ y ∈ B.1.image g.hL, y.1 = g.hV w.1)) ↔
      (u ≠ w ∧ (∃ x ∈ B.1, x.1 = u.1) ∧ (∃ y ∈ B.1, y.1 = w.1))
    have hne_iff : (⟨g.hV u.1, hu⟩ : ActivePreVertex β) ≠ ⟨g.hV w.1, hw⟩ ↔ u ≠ w := by
      simp [Subtype.ext_iff, g.hV.injective.eq_iff]
    refine and_congr hne_iff (and_congr ?_ ?_)
    · constructor
      · rintro ⟨z, hz, hzu⟩
        obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨x, hxB, g.hV.injective ((g.map_fst x).symm.trans hzu)⟩
      · rintro ⟨x, hxB, hxu⟩
        exact ⟨g.hL x, Finset.mem_image.mpr ⟨x, hxB, rfl⟩, (g.map_fst x).trans (congrArg g.hV hxu)⟩
    · constructor
      · rintro ⟨z, hz, hzw⟩
        obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hz
        exact ⟨y, hyB, g.hV.injective ((g.map_fst y).symm.trans hzw)⟩
      · rintro ⟨y, hyB, hyw⟩
        exact ⟨g.hL y, Finset.mem_image.mpr ⟨y, hyB, rfl⟩,
          (g.map_fst y).trans (congrArg g.hV hyw)⟩

private def liftIsoVertexFun {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (v : PreVertex β) : PreVertex β :=
  if hv : 0 < v.1.1 then ((φ.vertexEquiv ⟨⟨v, hv⟩, trivial⟩).1).1 else v

private theorem liftIsoVertexFun_symm_apply {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (v : PreVertex β) :
    liftIsoVertexFun φ.symm (liftIsoVertexFun φ v) = v := by
  by_cases hv : 0 < v.1.1
  · have hu : liftIsoVertexFun φ v = ((φ.vertexEquiv ⟨⟨v, hv⟩, trivial⟩).1).1 := by
      simp [liftIsoVertexFun, hv]
    have hpos : 0 < (liftIsoVertexFun φ v).1.1 := by
      rw [hu]; exact ((φ.vertexEquiv ⟨⟨v, hv⟩, trivial⟩).1).2
    have h1 : liftIsoVertexFun φ.symm (liftIsoVertexFun φ v) =
        ((φ.symm.vertexEquiv ⟨⟨liftIsoVertexFun φ v, hpos⟩, trivial⟩).1).1 := by
      rw [liftIsoVertexFun]; simp [hpos]
    have hsub : (⟨⟨liftIsoVertexFun φ v, hpos⟩, trivial⟩ : (pairingGraph Q).vertexSet) =
        φ.vertexEquiv ⟨⟨v, hv⟩, trivial⟩ := by
      apply Subtype.ext; apply Subtype.ext; exact hu
    rw [h1, hsub, Graph.Iso.symm_vertexEquiv_apply_vertexEquiv]
  · simp [liftIsoVertexFun, hv]

private theorem liftIsoHalfEdge_inc {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (ℓ : PreHalfEdge β) :
    (pairingGraph Q).Inc
      (φ.edgeEquiv ⟨⟨P.1.part ℓ, P.1.part_mem.mpr (Finset.mem_univ ℓ)⟩, trivial⟩).1
      (φ.vertexEquiv ⟨⟨ℓ.1, Nat.zero_lt_of_lt ℓ.2.2⟩, trivial⟩).1 :=
  (φ.map_inc_iff ⟨⟨P.1.part ℓ, P.1.part_mem.mpr (Finset.mem_univ ℓ)⟩, trivial⟩
    ⟨⟨ℓ.1, Nat.zero_lt_of_lt ℓ.2.2⟩, trivial⟩).mpr
    ((pairingGraph_inc_iff P ⟨P.1.part ℓ, P.1.part_mem.mpr (Finset.mem_univ ℓ)⟩
      ⟨ℓ.1, Nat.zero_lt_of_lt ℓ.2.2⟩).mpr
      ⟨ℓ, P.1.mem_part_self.mpr (Finset.mem_univ ℓ), rfl⟩)

private noncomputable def liftIsoHalfEdgeFun {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (ℓ : PreHalfEdge β) : PreHalfEdge β :=
  Classical.choose (pairingGraph_existsUnique_mem_of_inc Q (liftIsoHalfEdge_inc φ ℓ))

private theorem liftIsoHalfEdgeFun_spec {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (ℓ : PreHalfEdge β) :
    liftIsoHalfEdgeFun φ ℓ ∈
        ((φ.edgeEquiv ⟨⟨P.1.part ℓ, P.1.part_mem.mpr (Finset.mem_univ ℓ)⟩, trivial⟩).1).1 ∧
      (liftIsoHalfEdgeFun φ ℓ).1 =
        ((φ.vertexEquiv ⟨⟨ℓ.1, Nat.zero_lt_of_lt ℓ.2.2⟩, trivial⟩).1).1 :=
  (Classical.choose_spec (pairingGraph_existsUnique_mem_of_inc Q (liftIsoHalfEdge_inc φ ℓ))).1

private theorem liftIsoHalfEdgeFun_symm_apply {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (ℓ : PreHalfEdge β) :
    liftIsoHalfEdgeFun φ.symm (liftIsoHalfEdgeFun φ ℓ) = ℓ := by
  let hv : 0 < ℓ.1.1.1 := Nat.zero_lt_of_lt ℓ.2.2
  let B : P.1.parts := ⟨P.1.part ℓ, P.1.part_mem.mpr (Finset.mem_univ ℓ)⟩
  let ℓ' := liftIsoHalfEdgeFun φ ℓ
  obtain ⟨hℓ'C, hℓ'v⟩ := liftIsoHalfEdgeFun_spec φ ℓ
  have hpartQ : Q.1.part ℓ' = ((φ.edgeEquiv ⟨B, trivial⟩).1).1 :=
    (Q.1.eq_of_mem_parts ((φ.edgeEquiv ⟨B, trivial⟩).1).2
      (Q.1.part_mem.mpr (Finset.mem_univ ℓ')) hℓ'C
      (Q.1.mem_part_self.mpr (Finset.mem_univ ℓ'))).symm
  have hedgeQ : (⟨⟨Q.1.part ℓ', Q.1.part_mem.mpr (Finset.mem_univ ℓ')⟩, trivial⟩ :
      (pairingGraph Q).edgeSet) = φ.edgeEquiv ⟨B, trivial⟩ := by
    apply Subtype.ext; apply Subtype.ext; exact hpartQ
  have hvertQ : (⟨⟨ℓ'.1, Nat.zero_lt_of_lt ℓ'.2.2⟩, trivial⟩ : (pairingGraph Q).vertexSet) =
      φ.vertexEquiv ⟨⟨ℓ.1, hv⟩, trivial⟩ := by
    apply Subtype.ext; apply Subtype.ext; exact hℓ'v
  obtain ⟨hmemP, hfstP⟩ := liftIsoHalfEdgeFun_spec φ.symm ℓ'
  rw [hedgeQ, Graph.Iso.symm_edgeEquiv_apply_edgeEquiv] at hmemP
  rw [hvertQ, Graph.Iso.symm_vertexEquiv_apply_vertexEquiv] at hfstP
  have hincP : (pairingGraph P).Inc B ⟨ℓ.1, hv⟩ :=
    (pairingGraph_inc_iff P B ⟨ℓ.1, hv⟩).mpr ⟨ℓ, P.1.mem_part_self.mpr (Finset.mem_univ ℓ), rfl⟩
  obtain ⟨_, _, huniq⟩ := pairingGraph_existsUnique_mem_of_inc P hincP
  exact (huniq _ ⟨hmemP, hfstP⟩).trans
    (huniq ℓ ⟨P.1.mem_part_self.mpr (Finset.mem_univ ℓ), rfl⟩).symm

/-- Lift any graph isomorphism `pairingGraph P ≃ pairingGraph Q` to an element of
`PreIsoGroup \beta` sending `P` to `Q`. -/
noncomputable def liftPairingGraphIso {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) : PreIsoGroup β where
  hV :=
    { toFun := liftIsoVertexFun φ
      invFun := liftIsoVertexFun φ.symm
      left_inv := liftIsoVertexFun_symm_apply φ
      right_inv := fun v ↦ by simpa using liftIsoVertexFun_symm_apply φ.symm v }
  hL :=
    { toFun := liftIsoHalfEdgeFun φ
      invFun := liftIsoHalfEdgeFun φ.symm
      left_inv := liftIsoHalfEdgeFun_symm_apply φ
      right_inv := fun ℓ ↦ by simpa using liftIsoHalfEdgeFun_symm_apply φ.symm ℓ }
  map_fst ℓ := by
    change (liftIsoHalfEdgeFun φ ℓ).1 = liftIsoVertexFun φ ℓ.1
    have hv : 0 < ℓ.1.1.1 := Nat.zero_lt_of_lt ℓ.2.2
    rw [(liftIsoHalfEdgeFun_spec φ ℓ).2]
    simp [liftIsoVertexFun, hv]

private theorem liftPairingGraphIso_image_part {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) (B : P.1.parts) :
    B.1.image (liftPairingGraphIso φ).hL = ((φ.edgeEquiv ⟨B, trivial⟩).1).1 := by
  refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_) ?_
  · obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hy
    have hx := (liftIsoHalfEdgeFun_spec φ x).1
    have hB : P.1.part x = B.1 :=
      (P.1.eq_of_mem_parts B.2 (P.1.part_mem.mpr (Finset.mem_univ x)) hxB
        (P.1.mem_part_self.mpr (Finset.mem_univ x))).symm
    have hedge : (⟨⟨P.1.part x, P.1.part_mem.mpr (Finset.mem_univ x)⟩, trivial⟩ :
        (pairingGraph P).edgeSet) = ⟨B, trivial⟩ := by
      apply Subtype.ext; apply Subtype.ext; exact hB
    rw [hedge] at hx
    exact hx
  · rw [Finset.card_image_of_injective B.1 (liftPairingGraphIso φ).hL.injective,
      Finpartition.isPairing_iff.mp P.2.1 B.1 B.2,
      Finpartition.isPairing_iff.mp Q.2.1 _ ((φ.edgeEquiv ⟨B, trivial⟩).1).2]

/-- The lifted element `liftPairingGraphIso \varphi` maps `P` to `Q`. -/
@[simp]
theorem liftPairingGraphIso_smul {β : RawMultiIndex} {P Q : LooplessPairing β}
    (φ : Graph.Iso (pairingGraph P) (pairingGraph Q)) :
    liftPairingGraphIso φ • P = Q := by
  apply Subtype.ext; apply Finpartition.ext
  rw [smul_looplessPairing_parts]
  ext C
  rw [Finset.mem_image]
  constructor
  · rintro ⟨B, hB, rfl⟩
    rw [liftPairingGraphIso_image_part φ ⟨B, hB⟩]
    exact ((φ.edgeEquiv ⟨⟨B, hB⟩, trivial⟩).1).2
  · intro hC
    let B₀ := (φ.edgeEquiv.symm ⟨⟨C, hC⟩, trivial⟩).1
    refine ⟨B₀.1, B₀.2, ?_⟩
    rw [liftPairingGraphIso_image_part φ B₀]
    exact congrArg (fun e : (pairingGraph Q).edgeSet ↦ e.1.1)
      (φ.edgeEquiv.apply_symm_apply ⟨⟨C, hC⟩, trivial⟩)

/-- Two loopless pairings on `\beta` induce isomorphic multigraphs if and only if they lie in the
same `PreIsoGroup \beta`-orbit. -/
theorem nonempty_pairingGraphIso_iff_mem_orbit {β : RawMultiIndex}
    (P Q : LooplessPairing β) :
    Nonempty (Graph.Iso (pairingGraph P) (pairingGraph Q)) ↔
      Q ∈ MulAction.orbit (PreIsoGroup β) P := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨liftPairingGraphIso φ, liftPairingGraphIso_smul φ⟩
  · rintro ⟨g, rfl⟩
    exact ⟨pairingGraphIsoOfGroup g P⟩

private def autOfStabilizer {β : RawMultiIndex} {P : LooplessPairing β}
    (g : PreIsoGroup β) (hg : g • P = P) :
    Graph.Iso (pairingGraph P) (pairingGraph P) where
  vertexEquiv := (pairingGraphIsoOfGroup g P).vertexEquiv
  edgeEquiv :=
    { toFun := fun ⟨B, _⟩ ↦ ⟨⟨B.1.image g.hL, by
        let Bval : Finset (PreHalfEdge β) := B.1
        change Bval.image g.hL ∈ P.1.parts
        rw [← hg, smul_looplessPairing_parts]
        exact Finset.mem_image.mpr ⟨Bval, B.2, rfl⟩⟩, trivial⟩
      invFun := fun ⟨C, _⟩ ↦ ⟨⟨C.1.image g⁻¹.hL, by
        let Cval : Finset (PreHalfEdge β) := C.1
        have hC : Cval ∈ (g • P).1.parts := by rw [hg]; exact C.2
        rw [smul_looplessPairing_parts] at hC
        obtain ⟨B, hB, hBC⟩ := Finset.mem_image.mp hC
        have hEq : Cval.image g⁻¹.hL = B := by
          rw [← hBC]
          ext x
          simp only [Finset.mem_image, PreIsoGroup.inv_hL]
          exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ (g.hL.symm_apply_apply a).symm.trans hax ▸ ha,
            fun hx ↦ ⟨g.hL x, ⟨x, hx, rfl⟩, g.hL.symm_apply_apply x⟩⟩
        exact hEq ▸ hB⟩, trivial⟩
      left_inv := fun ⟨B, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext x
        simp only [Finset.mem_image, PreIsoGroup.inv_hL]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ (g.hL.symm_apply_apply a).symm.trans hax ▸ ha,
          fun hx ↦ ⟨g.hL x, ⟨x, hx, rfl⟩, g.hL.symm_apply_apply x⟩⟩
      right_inv := fun ⟨C, _⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; ext x
        simp only [Finset.mem_image, PreIsoGroup.inv_hL]
        exact ⟨fun ⟨_, ⟨a, ha, rfl⟩, hax⟩ ↦ (g.hL.apply_symm_apply a).symm.trans hax ▸ ha,
          fun hx ↦ ⟨g.hL.symm x, ⟨x, hx, rfl⟩, g.hL.apply_symm_apply x⟩⟩ }
  map_isLink_iff := fun ⟨B, hB⟩ ⟨u, hu⟩ ⟨w, hw⟩ ↦
    (pairingGraphIsoOfGroup g P).map_isLink_iff ⟨B, hB⟩ ⟨u, hu⟩ ⟨w, hw⟩

/-- When `\beta(0) = 0`, the stabilizer of a loopless pairing `P` in `PreIsoGroup \beta` is in
bijection with the graph automorphism group of `pairingGraph P`. -/
noncomputable def stabilizer_looplessPairing_equiv_aut {β : RawMultiIndex} (hβ : β 0 = 0)
    (P : LooplessPairing β) :
    MulAction.stabilizer (PreIsoGroup β) P ≃ Graph.Iso (pairingGraph P) (pairingGraph P) where
  toFun s := autOfStabilizer s.1 s.2
  invFun φ := ⟨liftPairingGraphIso φ, liftPairingGraphIso_smul φ⟩
  left_inv := fun ⟨g, hg⟩ ↦ by
    apply Subtype.ext
    refine PreIsoGroup.ext (Equiv.ext fun v ↦ ?_) (Equiv.ext fun ℓ ↦ ?_)
    · have hv : 0 < v.1.1 := PreVertex.one_le_arity_of_apply_zero hβ v
      change liftIsoVertexFun (autOfStabilizer g hg) v = g.hV v
      simp [liftIsoVertexFun, hv]
      rfl
    · change liftIsoHalfEdgeFun (autOfStabilizer g hg) ℓ = g.hL ℓ
      let φ := autOfStabilizer g hg
      let hv : 0 < ℓ.1.1.1 := Nat.zero_lt_of_lt ℓ.2.2
      let B : P.1.parts := ⟨P.1.part ℓ, P.1.part_mem.mpr (Finset.mem_univ ℓ)⟩
      obtain ⟨hmem, hfst⟩ := liftIsoHalfEdgeFun_spec φ ℓ
      have hinc' : (pairingGraph P).Inc (φ.edgeEquiv ⟨B, trivial⟩).1
          (φ.vertexEquiv ⟨⟨ℓ.1, hv⟩, trivial⟩).1 :=
        (pairingGraph_inc_iff P _ _).mpr ⟨liftIsoHalfEdgeFun φ ℓ, hmem, hfst⟩
      obtain ⟨_, _, huniq⟩ := pairingGraph_existsUnique_mem_of_inc P hinc'
      have hgmem : g.hL ℓ ∈ ((φ.edgeEquiv ⟨B, trivial⟩).1).1 :=
        Finset.mem_image.mpr ⟨ℓ, P.1.mem_part_self.mpr (Finset.mem_univ ℓ), rfl⟩
      have hgfst : (g.hL ℓ).1 = ((φ.vertexEquiv ⟨⟨ℓ.1, hv⟩, trivial⟩).1).1 := g.map_fst ℓ
      exact (huniq _ ⟨hmem, hfst⟩).trans (huniq (g.hL ℓ) ⟨hgmem, hgfst⟩).symm
  right_inv φ := by
    cases hφ : φ with | mk fV fE _ =>
    rw [← hφ]
    set ψ := autOfStabilizer (liftPairingGraphIso φ) (liftPairingGraphIso_smul φ)
    cases hψ : ψ with | mk gV gE _ =>
    have hvEq : gV = fV := Equiv.ext fun ⟨v, _⟩ ↦ by
      have h1 : (ψ.vertexEquiv ⟨v, trivial⟩).1 = (φ.vertexEquiv ⟨v, trivial⟩).1 := by
        apply Subtype.ext
        change liftIsoVertexFun φ v.1 = ((φ.vertexEquiv ⟨v, trivial⟩).1).1
        have hv : 0 < v.1.1.1 := v.2
        simp [liftIsoVertexFun, hv]
      rw [hψ, hφ] at h1
      exact Subtype.ext h1
    have heEq : gE = fE := Equiv.ext fun ⟨B, _⟩ ↦ by
      have h1 : ((ψ.edgeEquiv ⟨B, trivial⟩).1).1 = ((φ.edgeEquiv ⟨B, trivial⟩).1).1 :=
        liftPairingGraphIso_image_part φ B
      rw [hψ, hφ] at h1
      exact Subtype.ext (Subtype.ext h1)
    subst hvEq; subst heEq
    exact hψ.trans hφ.symm

end

/-! ### Banana Diagrams and Sunset Diagram Example -/

public section

/-- The concrete `k`-edge banana diagram on `2` vertices, where all `k` edges link vertex `0` and
vertex `1`. -/
def concreteBanana (k : ℕ) (hk : 0 < k) : ConcreteDiagram where
  nv := 2
  ne := k
  graph :=
    { vertexSet := Set.univ
      edgeSet := Set.univ
      IsLink := fun _ u w ↦ u ≠ w
      isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
      eq_or_eq_of_isLink_of_isLink := fun _ u w u' w' _ _ ↦ by omega
      edge_mem_iff_exists_isLink := fun _ ↦ by
        simp only [Set.mem_univ, true_iff]
        exact ⟨0, 1, by decide⟩ }
  vertexSet_eq := rfl
  edgeSet_eq := rfl
  loopless := ⟨fun _ _ h ↦ by rw [← Graph.isLink_self_iff] at h; exact h rfl⟩
  connected := by
    rw [Graph.connected_iff_forall_reachable]
    refine ⟨⟨0, trivial⟩, fun a b _ _ ↦ ?_⟩
    by_cases hab : a = b
    · subst hab; exact Graph.Reachable.refl trivial
    · exact Graph.IsLink.reachable (e := ⟨0, hk⟩) hab
  ne_pos := hk

/-- Every vertex of `concreteBanana k hk` has arity `k`. -/
@[simp]
theorem concreteBanana_arity (k : ℕ) (hk : 0 < k) (v : Fin (concreteBanana k hk).nv) :
    (concreteBanana k hk).arity v = k := by
  rw [ConcreteDiagram.arity_eq_card_incEdges]
  have hlt : v.1 < 2 := v.2
  have hinc : (concreteBanana k hk).incEdges v = Finset.univ := by
    ext e
    simp only [ConcreteDiagram.mem_incEdges, Finset.mem_univ, iff_true]
    refine ⟨⟨1 - v.1, by change 1 - v.1 < 2; omega⟩, ?_⟩
    intro h
    have hv : v.1 = 1 - v.1 := congrArg Fin.val h
    omega
  rw [hinc]
  exact Fintype.card_fin k

/-- The raw counting map of `concreteBanana k hk` is `Finsupp.single k 2`. -/
@[simp]
theorem concreteBanana_countingMapRaw (k : ℕ) (hk : 0 < k) :
    (concreteBanana k hk).countingMapRaw = Finsupp.single k 2 := by
  rw [ConcreteDiagram.countingMapRaw_def]
  simp only [concreteBanana_arity]
  change ∑ _ : Fin 2, Finsupp.single k 1 = Finsupp.single k 2
  rw [Fin.sum_univ_two, ← Finsupp.single_add]

private noncomputable def bananaAutEquiv (k : ℕ) (hk : 0 < k) :
    DiagramAut (concreteBanana k hk) ≃ Equiv.Perm (Fin 2) × Equiv.Perm (Fin k) where
  toFun φ := (DiagramIso.vEquiv φ, DiagramIso.eEquiv φ)
  invFun p := DiagramIso.mkFin (Γ₁ := concreteBanana k hk) (Γ₂ := concreteBanana k hk) p.1 p.2
    (fun _ _ _ ↦ p.1.injective.ne_iff.symm)
  left_inv _ :=
    DiagramIso.ext_fin (DiagramIso.vEquiv_mkFin _ _ _) (DiagramIso.eEquiv_mkFin _ _ _)
  right_inv _ :=
    Prod.ext (DiagramIso.vEquiv_mkFin _ _ _) (DiagramIso.eEquiv_mkFin _ _ _)

/-- The symmetry factor of the `k`-edge banana diagram is `2 * k!`. -/
theorem concreteBanana_symmFactor (k : ℕ) (hk : 0 < k) :
    concreteSymmFactor (concreteBanana k hk) = 2 * k.factorial := by
  rw [concreteSymmFactor_def]
  let _ := DiagramAut.instFintypeDiagramAut (concreteBanana k hk)
  rw [Fintype.card_congr (bananaAutEquiv k hk), Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
  rfl

/-- Concrete representative of the 3-edge sunset diagram `\FGIII`. -/
def concreteFGIII : ConcreteDiagram :=
  concreteBanana 3 (by omega)

/-- Isomorphism class of the 3-edge sunset diagram `\FGIII`. -/
def fgIII : FeynmanDiagram :=
  concreteFGIII.toFeynmanDiagram

/-- The raw counting map of `\FGIII` is `Finsupp.single 3 2`. -/
@[simp]
theorem countingMapRaw_fgIII : countingMapRaw fgIII = Finsupp.single 3 2 := by
  rw [fgIII, countingMapRaw_mk, concreteFGIII, concreteBanana_countingMapRaw]

/-- The multi-index of `\FGIII` is `z_3^2`, represented by `Finsupp.single 3 2`. -/
theorem countingMap_fgIII : (countingMap fgIII).1 = Finsupp.single 3 2 := by
  rw [countingMap_val, countingMapRaw_fgIII]

/-- The diagram symmetry factor `S_\mathbf{F}(\FGIII)` equals `12`. -/
@[simp]
theorem symmFactorF_fgIII : symmFactorF fgIII = 12 := by
  rw [fgIII, symmFactorF_mk, concreteFGIII, concreteBanana_symmFactor]
  decide

/-- The multi-index symmetry factor `S_\mathbf{M}(\Phi(\FGIII))` equals `72`. -/
@[simp]
theorem symmFactorM_fgIII : symmFactorM (countingMap fgIII) = 72 := by
  rw [symmFactorM_def, countingMap_fgIII, rawSymmFactorM_single]
  decide

end

end Papers.arxiv_2501_08151
