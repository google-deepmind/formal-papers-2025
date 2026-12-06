module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjana Kundu, Katharina Mueller,
   "Understanding ramification of branched {$\mathbb{Z}_p$}-covers", arXiv:2508.15677,
   https://arxiv.org/abs/2508.15677. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.SpanningTrees
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RepresentationTheory.Basic
public import TauCeti.Combinatorics.Graph.Serre.Aut
public import TauCeti.Combinatorics.Graph.Serre.Basic
public import TauCeti.Combinatorics.Graph.Serre.Multigraph
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicInt.Basic

import PaperLib.Combinatorics.Graph.ArithmeticalStructure
import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import TauCeti.NumberTheory.Padics.QuotientTower
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Preliminaries: Serre Graphs, Jacobians, Galois Covers, and Branched `ℤ_p`-Towers

Graph-theoretic, divisor-theoretic, Galois-covering, and voltage-tower foundations for branched
`ℤ_p`-covers of finite connected graphs:

1. **Serre graphs and morphisms**: incident darts, vertex valencies, undirected loops, undirected
   edges between vertices, dart-to-edge counting identities, and target preservation under
   morphisms.
2. **Divisors, Picard groups, and Jacobians**: the divisor group, degree homomorphism, degree-zero
   divisors, principal divisors via the discrete Laplacian operator, Picard and Jacobian groups,
   and Kirchhoff's matrix--tree identification `Nat.card (JacobianGroup Γ) =
   Γ.toGraph.spanningTreeCount`.
3. **Group actions without inversion and branched Galois covers**: actions without inversion,
   canonical `ℤ[G]`-module structures on Picard and Jacobian groups compatible with divisors and
   degree, branched coverings, and branched Galois coverings.
4. **Branched `ℤ_p`-towers from voltage assignments**: voltage assignments, branched towers
   `BranchedTower p`, inertia subgroups `TauCeti.padicIntLevel`, infinite cover `topGraph`,
   finite layers `layerGraph n`, covering morphisms, deck group actions, Galois and connectivity
   theorems, base-layer isomorphism, and concrete intended-domain witnesses.

## Source correspondence

Preliminaries section of Debanjana Kundu and Katharina Mueller,
"Understanding ramification of branched `ℤ_p`-covers" (`arXiv:2508.15677`):
* Serre graphs, undirected edges, and morphisms (`incidentDarts`, `valency`, `undirectedLoopsAt`,
  `undirectedEdgesBetween`, `card_incidentDarts_eq_two_mul_loops_add_nonloops`,
  `card_darts_between_eq_undirectedEdgesBetween`, `hom_map_tgt`).
* Divisors, principal divisors, Picard group, Jacobian group, and spanning-tree cardinality
  (`Divisor`, `degHom`, `DivisorZero`, `MeromorphicFun`, `rhoCoeff`, `divHom`,
  `divHom_single_eq_sum_darts`, `degHom_divHom_eq_zero`, `principalDivisors`,
  `principalDivisorsZero`, `PicardGroup`, `JacobianGroup`,
  `natCard_jacobianGroup_eq_spanningTreeCount`).
* Group actions without inversion, `ℤ[G]`-module structure on Jacobians and Picard groups, and
  branched Galois covers (`ActsWithoutInversion`, `instModuleMonoidAlgebraJacobianGroup`,
  `instModuleMonoidAlgebraPicardGroup`, `IsBranchedCover`, `IsBranchedGaloisCover`).
* Branched `ℤ_p`-towers from voltage assignments (`VoltageAssignment`, `BranchedTower`,
  `BranchedTower.IsTotallyRamified`, `BranchedTower.inertiaSubgroup`, `BranchedTower.topGraph`,
  `BranchedTower.layerGraph`, `layerProj`, `layerTransition`, `topToLayer`, `layerDeckAction`,
  `layerGraph_isBranchedGaloisCover`, `layerGraph_connected`, `layerGraph_zero_iso`).

## Formalization notes

None.
-/

public section

open Matrix TauCeti

namespace Papers.arxiv_2508_15677

/-! ### 1. Serre Graphs and Morphisms -/

section SerreGraphs

/-- A Serre graph is locally finite when every vertex has finitely many incident darts. -/
class LocallyFinite (Γ : SerreGraph) : Prop where
  /-- Every vertex has finitely many darts issuing from it. -/
  finite_incident : ∀ v : Γ.V, {e : Γ.E | Γ.src e = v}.Finite

/-- Every Serre graph with finitely many darts is locally finite. -/
instance instLocallyFinite_of_finite (Γ : SerreGraph) [Finite Γ.E] : LocallyFinite Γ where
  finite_incident _ := Set.toFinite _

/-- The finset of darts in `Γ` whose initial vertex is `v`. -/
noncomputable def incidentDarts (Γ : SerreGraph) [LocallyFinite Γ] (v : Γ.V) : Finset Γ.E :=
  (LocallyFinite.finite_incident v).toFinset

@[simp, grind =]
theorem mem_incidentDarts {Γ : SerreGraph} [LocallyFinite Γ] {v : Γ.V} {e : Γ.E} :
    e ∈ incidentDarts Γ v ↔ Γ.src e = v := by
  simp [incidentDarts]

/-- The valency (out-degree) of a vertex `v` in a locally finite Serre graph `Γ`. -/
@[expose] noncomputable def valency (Γ : SerreGraph) [LocallyFinite Γ] (v : Γ.V) : ℕ :=
  (incidentDarts Γ v).card

theorem valency_def (Γ : SerreGraph) [LocallyFinite Γ] (v : Γ.V) :
    valency Γ v = (incidentDarts Γ v).card := rfl

/-- The finset of undirected loop edges at a vertex `v`. -/
noncomputable def undirectedLoopsAt (Γ : SerreGraph) [LocallyFinite Γ]
    (v : Γ.V) : Finset Γ.Edge := by
  classical
  exact ((incidentDarts Γ v).image Γ.edge).filter fun q ↦ Γ.edgeEnds q = s(v, v)

@[simp, grind =]
theorem mem_undirectedLoopsAt {Γ : SerreGraph} [LocallyFinite Γ]
    {v : Γ.V} {q : Γ.Edge} :
    q ∈ undirectedLoopsAt Γ v ↔ Γ.edgeEnds q = s(v, v) := by
  classical
  simp only [undirectedLoopsAt, Finset.mem_filter, Finset.mem_image, mem_incidentDarts,
    and_iff_right_iff_imp]
  intro hq
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  rw [Γ.edgeEnds_edge] at hq
  rcases Sym2.eq_iff.mp hq with ⟨hs, _⟩ | ⟨hs, _⟩
  · exact ⟨e, hs, rfl⟩
  · exact ⟨e, hs, rfl⟩

/-- The finset of undirected edges joining `u` and `v`. -/
noncomputable def undirectedEdgesBetween (Γ : SerreGraph) [LocallyFinite Γ]
    (u v : Γ.V) : Finset Γ.Edge := by
  classical
  exact ((incidentDarts Γ u).image Γ.edge).filter fun q ↦ Γ.edgeEnds q = s(u, v)

@[simp, grind =]
theorem mem_undirectedEdgesBetween {Γ : SerreGraph} [LocallyFinite Γ]
    {u v : Γ.V} {q : Γ.Edge} :
    q ∈ undirectedEdgesBetween Γ u v ↔ Γ.edgeEnds q = s(u, v) := by
  classical
  simp only [undirectedEdgesBetween, Finset.mem_filter, Finset.mem_image, mem_incidentDarts,
    and_iff_right_iff_imp]
  intro hq
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  rw [Γ.edgeEnds_edge] at hq
  rcases Sym2.eq_iff.mp hq with ⟨hs, _⟩ | ⟨_, ht⟩
  · exact ⟨e, hs, rfl⟩
  · exact ⟨Γ.rev e, by simpa using ht, Γ.edge_rev e⟩

/-- Undirected edges between `u` and `v` agree with undirected edges between `v` and `u`. -/
theorem undirectedEdgesBetween_symm (Γ : SerreGraph) [LocallyFinite Γ]
    (u v : Γ.V) :
    undirectedEdgesBetween Γ u v = undirectedEdgesBetween Γ v u := by
  ext q
  simp only [mem_undirectedEdgesBetween, Sym2.eq_swap]

/-- Undirected edges from `v` to `v` coincide with undirected loops at `v`. -/
@[simp]
theorem undirectedEdgesBetween_self (Γ : SerreGraph) [LocallyFinite Γ]
    (v : Γ.V) :
    undirectedEdgesBetween Γ v v = undirectedLoopsAt Γ v := by
  ext q
  simp

/-- A morphism of Serre graphs preserves target vertices of darts. -/
theorem hom_map_tgt {Γ Δ : SerreGraph} (f : Γ.Hom Δ) (e : Γ.E) :
    Δ.tgt (f.mapE e) = f.mapV (Γ.tgt e) :=
  @SerreGraph.Hom.map_tgt Γ Δ f e

private lemma card_loopDarts_eq_two_mul_loops (Γ : SerreGraph) [LocallyFinite Γ]
    [DecidableEq Γ.V] (v : Γ.V) :
    ((incidentDarts Γ v).filter fun e ↦ Γ.tgt e = v).card =
      2 * (undirectedLoopsAt Γ v).card := by
  classical
  let L := (incidentDarts Γ v).filter fun e ↦ Γ.tgt e = v
  have hmaps : ∀ e ∈ L, Γ.edge e ∈ undirectedLoopsAt Γ v := by
    intro e he
    simp only [L, Finset.mem_filter, mem_incidentDarts] at he
    rw [mem_undirectedLoopsAt, Γ.edgeEnds_edge, he.1, he.2]
  have hfib : ∀ q ∈ undirectedLoopsAt Γ v, (L.filter fun e ↦ Γ.edge e = q).card = 2 := by
    intro q hq
    rw [mem_undirectedLoopsAt] at hq
    obtain ⟨e₀, rfl⟩ := Γ.edge_surjective q
    rw [Γ.edgeEnds_edge] at hq
    have hs : Γ.src e₀ = v ∧ Γ.tgt e₀ = v := by
      rcases Sym2.eq_iff.mp hq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩
    have hset : (L.filter fun e ↦ Γ.edge e = Γ.edge e₀) = {e₀, Γ.rev e₀} := by
      ext e
      simp only [L, Finset.mem_filter, mem_incidentDarts, Finset.mem_insert,
        Finset.mem_singleton, Γ.edge_eq_iff]
      constructor
      · rintro ⟨_, h⟩
        exact h
      · rintro (rfl | rfl)
        · exact ⟨⟨hs.1, hs.2⟩, Or.inl rfl⟩
        · exact ⟨⟨by simpa using hs.2, by simpa using hs.1⟩, Or.inr rfl⟩
    rw [hset, Finset.card_pair (Γ.rev_ne e₀).symm]
  have hsum := Finset.card_eq_sum_card_fiberwise (f := Γ.edge) (s := L)
    (t := undirectedLoopsAt Γ v) hmaps
  rw [hsum, Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- The number of darts incident from `v` equals twice the number of undirected loops at `v`
plus the number of non-loop darts incident from `v`. -/
theorem card_incidentDarts_eq_two_mul_loops_add_nonloops (Γ : SerreGraph) [LocallyFinite Γ]
    [DecidableEq Γ.V] (v : Γ.V) :
    (incidentDarts Γ v).card = 2 * (undirectedLoopsAt Γ v).card +
      ((incidentDarts Γ v).filter fun e ↦ Γ.tgt e ≠ v).card := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := incidentDarts Γ v) (p := fun e ↦ Γ.tgt e = v)
  rw [card_loopDarts_eq_two_mul_loops] at hsplit
  exact hsplit.symm

/-- For distinct vertices `u ≠ v`, the darts from `u` to `v` are in bijection with the
undirected edges joining `u` and `v`. -/
theorem card_darts_between_eq_undirectedEdgesBetween (Γ : SerreGraph) [LocallyFinite Γ]
    [DecidableEq Γ.V] {u v : Γ.V} (huv : u ≠ v) :
    ((incidentDarts Γ u).filter fun e ↦ Γ.tgt e = v).card =
      (undirectedEdgesBetween Γ u v).card := by
  refine Finset.card_bij (fun e _ ↦ Γ.edge e) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, mem_incidentDarts] at he
    rw [mem_undirectedEdgesBetween, Γ.edgeEnds_edge, he.1, he.2]
  · intro e₁ he₁ e₂ he₂ h
    simp only [Finset.mem_filter, mem_incidentDarts] at he₁ he₂
    rcases (Γ.edge_eq_iff e₁ e₂).mp h with rfl | hrev
    · rfl
    · exfalso
      have hsrc : Γ.src e₁ = Γ.tgt e₂ := by rw [hrev, Γ.src_rev]
      exact huv (he₁.1.symm.trans (hsrc.trans he₂.2))
  · intro q hq
    rw [mem_undirectedEdgesBetween] at hq
    obtain ⟨e, rfl⟩ := Γ.edge_surjective q
    rw [Γ.edgeEnds_edge] at hq
    rcases Sym2.eq_iff.mp hq with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact ⟨e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr hs, ht⟩, rfl⟩
    · refine ⟨Γ.rev e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr ?_, ?_⟩, Γ.edge_rev e⟩
      · simpa using ht
      · simpa using hs

end SerreGraphs

/-! ### 2. Divisors, Picard Group, and Jacobian Group -/

section Jacobians

/-- Divisors on a Serre graph `Γ`: finitely supported `ℤ`-linear combinations of vertices. -/
abbrev Divisor (Γ : SerreGraph) := Γ.V →₀ ℤ

/-- The degree homomorphism `Divisor Γ →+ ℤ`. -/
@[expose] noncomputable def degHom (Γ : SerreGraph) : Divisor Γ →+ ℤ :=
  Finsupp.liftAddHom fun _ : Γ.V ↦ AddMonoidHom.id ℤ

@[simp, grind =]
theorem degHom_apply (Γ : SerreGraph) (D : Divisor Γ) :
    degHom Γ D = D.sum (fun _ a ↦ a) := rfl

theorem degHom_single (Γ : SerreGraph) (v : Γ.V) (a : ℤ) :
    degHom Γ (Finsupp.single v a) = a :=
  Finsupp.liftAddHom_apply_single _ v a

/-- The subgroup of degree-zero divisors on `Γ`. -/
@[expose] noncomputable def DivisorZero (Γ : SerreGraph) : AddSubgroup (Divisor Γ) :=
  (degHom Γ).ker

@[simp, grind =]
theorem mem_divisorZero_iff {Γ : SerreGraph} {D : Divisor Γ} :
    D ∈ DivisorZero Γ ↔ degHom Γ D = 0 := Iff.rfl

/-- Finitely supported `ℤ`-valued functions on the vertices of `Γ`. -/
abbrev MeromorphicFun (Γ : SerreGraph) := Γ.V →₀ ℤ

/-- The discrete Laplacian entry `ρ_v(v₀)` at vertices `v` and `v₀`. -/
@[expose] noncomputable def rhoCoeff (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V]
    (v v₀ : Γ.V) : ℤ :=
  if v = v₀ then
    (valency Γ v₀ : ℤ) - 2 * ((undirectedLoopsAt Γ v₀).card : ℤ)
  else
    -((undirectedEdgesBetween Γ v v₀).card : ℤ)

/-- The principal divisor associated to the indicator function of a single vertex `v₀`. -/
noncomputable def divSingle (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V]
    (v₀ : Γ.V) : Divisor Γ :=
  Finsupp.onFinset (insert v₀ ((incidentDarts Γ v₀).image Γ.tgt))
    (fun v ↦ rhoCoeff Γ v v₀) (fun v hv ↦ by
      by_contra hmem
      have hne : v ≠ v₀ := fun h ↦ hmem (h.symm ▸ Finset.mem_insert_self v₀ _)
      have hempty : undirectedEdgesBetween Γ v v₀ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro q hq
        rw [mem_undirectedEdgesBetween] at hq
        obtain ⟨e, rfl⟩ := Γ.edge_surjective q
        rw [Γ.edgeEnds_edge] at hq
        rcases Sym2.eq_iff.mp hq with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · have hrev : Γ.rev e ∈ incidentDarts Γ v₀ := by
            rw [mem_incidentDarts, Γ.src_rev]
            exact ht
          have htgt : Γ.tgt (Γ.rev e) = v := by
            rw [Γ.tgt_rev]
            exact hs
          exact hmem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨Γ.rev e, hrev, htgt⟩))
        · have he : e ∈ incidentDarts Γ v₀ := mem_incidentDarts.mpr hs
          exact hmem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨e, he, ht⟩))
      exact hv (by simp [rhoCoeff, hne, hempty]))

@[simp]
theorem divSingle_apply (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V]
    (v v₀ : Γ.V) :
    divSingle Γ v₀ v = rhoCoeff Γ v v₀ :=
  Finsupp.onFinset_apply ..

/-- The principal-divisor homomorphism `div : MeromorphicFun Γ →+ Divisor Γ`. -/
noncomputable def divHom (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V] :
    MeromorphicFun Γ →+ Divisor Γ :=
  (Finsupp.linearCombination ℤ (divSingle Γ)).toAddMonoidHom

@[simp]
theorem divHom_single_apply (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V]
    (v v₀ : Γ.V) :
    divHom Γ (Finsupp.single v₀ 1) v = rhoCoeff Γ v v₀ := by
  simp [divHom]

/-- The principal divisor of the indicator `ψ_{v₀}` equals the sum of `v₀ - t(e)` over all
darts `e` starting at `v₀`. -/
theorem divHom_single_eq_sum_darts (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V]
    (v₀ : Γ.V) :
    divHom Γ (Finsupp.single v₀ 1) =
      ∑ e ∈ incidentDarts Γ v₀, (Finsupp.single v₀ 1 - Finsupp.single (Γ.tgt e) 1) := by
  ext v
  rw [divHom_single_apply, ← Finsupp.applyAddHom_apply, map_sum]
  simp only [Finsupp.applyAddHom_apply, Finsupp.sub_apply, Finsupp.single_apply]
  by_cases hv : v = v₀
  · subst hv
    simp only [rhoCoeff, ↓reduceIte, valency_def]
    have hsum : ∑ x ∈ incidentDarts Γ v, ((1 : ℤ) - if Γ.tgt x = v then 1 else 0) =
        ∑ x ∈ incidentDarts Γ v, if Γ.tgt x ≠ v then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : Γ.tgt x = v <;> simp [hx]
    rw [hsum, Finset.sum_boole]
    have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops Γ v
    omega
  · simp only [rhoCoeff, hv, ↓reduceIte]
    have hne : v₀ ≠ v := Ne.symm hv
    have hsum : ∑ x ∈ incidentDarts Γ v₀,
        ((if v₀ = v then (1 : ℤ) else 0) - if Γ.tgt x = v then 1 else 0) =
        -(∑ x ∈ incidentDarts Γ v₀, if Γ.tgt x = v then (1 : ℤ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [hne]
    rw [hsum, Finset.sum_boole, undirectedEdgesBetween_symm Γ v v₀,
      ← card_darts_between_eq_undirectedEdgesBetween Γ hne]

private lemma divHom_congr_decidableEq (Γ : SerreGraph) [LocallyFinite Γ]
    (dV₁ dV₂ : DecidableEq Γ.V) (f : MeromorphicFun Γ) :
    @divHom Γ _ dV₁ f = @divHom Γ _ dV₂ f := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => simp [h₁, h₂]
  | single v₀ a =>
    rw [show Finsupp.single v₀ a = a • Finsupp.single v₀ 1 by simp, map_zsmul, map_zsmul,
      @divHom_single_eq_sum_darts Γ _ dV₁ v₀, @divHom_single_eq_sum_darts Γ _ dV₂ v₀]

/-- Every principal divisor has degree zero. -/
theorem degHom_divHom_eq_zero (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V]
    (f : MeromorphicFun Γ) :
    degHom Γ (divHom Γ f) = 0 := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
  | single v₀ a =>
    rw [show Finsupp.single v₀ a = a • Finsupp.single v₀ 1 by simp, map_zsmul, map_zsmul,
      divHom_single_eq_sum_darts, map_sum]
    have hterm : ∑ x ∈ incidentDarts Γ v₀,
        degHom Γ (Finsupp.single v₀ 1 - Finsupp.single (Γ.tgt x) 1) = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      rw [map_sub, degHom_single, degHom_single, sub_self]
    rw [hterm, smul_zero]

/-- The subgroup of principal divisors on `Γ`. -/
@[expose] noncomputable def principalDivisors (Γ : SerreGraph) [LocallyFinite Γ] :
    AddSubgroup (Divisor Γ) := by
  classical
  exact (divHom Γ).range

@[simp]
theorem range_divHom (Γ : SerreGraph) [LocallyFinite Γ] [DecidableEq Γ.V] :
    (divHom Γ).range = principalDivisors Γ := by
  classical
  ext D
  simp only [principalDivisors, AddMonoidHom.mem_range]
  constructor <;> rintro ⟨f, rfl⟩ <;> exact ⟨f, divHom_congr_decidableEq Γ _ _ f⟩

/-- Every principal divisor lies in `DivisorZero Γ`. -/
theorem principalDivisors_le_divisorZero (Γ : SerreGraph) [LocallyFinite Γ] :
    principalDivisors Γ ≤ DivisorZero Γ := by
  classical
  rintro D ⟨f, rfl⟩
  exact degHom_divHom_eq_zero Γ f

/-- The subgroup of principal divisors inside `DivisorZero Γ`. -/
@[expose] noncomputable def principalDivisorsZero (Γ : SerreGraph) [LocallyFinite Γ] :
    AddSubgroup (DivisorZero Γ) :=
  (principalDivisors Γ).comap (DivisorZero Γ).subtype

@[simp, grind =]
theorem mem_principalDivisorsZero_iff {Γ : SerreGraph} [LocallyFinite Γ] {D : DivisorZero Γ} :
    D ∈ principalDivisorsZero Γ ↔ (D : Divisor Γ) ∈ principalDivisors Γ :=
  AddSubgroup.mem_comap

/-- The Picard group `Pic(Γ) = Div(Γ) / Pr(Γ)`. -/
abbrev PicardGroup (Γ : SerreGraph) [LocallyFinite Γ] :=
  Divisor Γ ⧸ principalDivisors Γ

/-- The Jacobian group `Jac(Γ) = Div⁰(Γ) / Pr(Γ)`. -/
abbrev JacobianGroup (Γ : SerreGraph) [LocallyFinite Γ] :=
  DivisorZero Γ ⧸ principalDivisorsZero Γ

/-- The degree homomorphism on `PicardGroup Γ`. -/
@[expose] noncomputable def picardDegHom (Γ : SerreGraph) [LocallyFinite Γ] : PicardGroup Γ →+ ℤ :=
  QuotientAddGroup.lift (principalDivisors Γ) (degHom Γ) fun _ hD ↦
    principalDivisors_le_divisorZero Γ hD

@[simp]
theorem picardDegHom_mk (Γ : SerreGraph) [LocallyFinite Γ] (D : Divisor Γ) :
    picardDegHom Γ (QuotientAddGroup.mk D) = degHom Γ D := rfl

/-- The canonical embedding `JacobianGroup Γ →+ PicardGroup Γ`. -/
@[expose] noncomputable def jacobianToPicard (Γ : SerreGraph) [LocallyFinite Γ] :
    JacobianGroup Γ →+ PicardGroup Γ :=
  QuotientAddGroup.map (principalDivisorsZero Γ) (principalDivisors Γ)
    (DivisorZero Γ).subtype (fun _ h ↦ h)

theorem jacobianToPicard_injective (Γ : SerreGraph) [LocallyFinite Γ] :
    Function.Injective (jacobianToPicard Γ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [QuotientAddGroup.eq_zero_iff, mem_principalDivisorsZero_iff, ← QuotientAddGroup.eq_zero_iff]
  exact hx

private def toGraphVertexEquiv (Γ : SerreGraph) : Γ.V ≃ Γ.toGraph.vertexSet where
  toFun v := ⟨v, Γ.vertexSet_toGraph ▸ trivial⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := rfl

private lemma toGraph_weightedLaplacian_eq_rhoCoeff (Γ : SerreGraph) [Finite Γ.E]
    [DecidableEq Γ.V] :
    let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
    let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
    (Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))).submatrix
      (toGraphVertexEquiv Γ) (toGraphVertexEquiv Γ) =
      Matrix.of (fun u v ↦ rhoCoeff Γ u v) := by
  classical
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Fintype Γ.Edge := Fintype.ofFinite Γ.Edge
  let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
  let eV := toGraphVertexEquiv Γ
  ext u v
  rw [Matrix.submatrix_apply, Matrix.of_apply]
  by_cases huv : u = v
  · subst huv
    rw [Graph.weightedLaplacian_apply_self]
    simp only [rhoCoeff, ↓reduceIte]
    have hEfin : Γ.toGraph.edgeSet.Finite := Set.toFinite Γ.toGraph.edgeSet
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin]
    have hsum : ∑ q ∈ hEfin.toFinset,
        (if Γ.toGraph.IsNonloopAt q (eV u).1 then (1 : ℤ) else 0) =
        ((Finset.univ.filter fun q : Γ.Edge ↦ Γ.toGraph.IsNonloopAt q (eV u).1).card : ℤ) := by
      rw [Finset.sum_boole]
      congr 1
      refine Finset.card_bij (fun q _ ↦ q) (fun q hq ↦ ?_)
        (fun _ _ _ _ h ↦ h) (fun q hq ↦ ?_)
      · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.2⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨q, Finset.mem_filter.mpr ⟨hEfin.mem_toFinset.mpr ?_, hq⟩, rfl⟩
        rw [Γ.edgeSet_toGraph]
        trivial
    have hnl : (Finset.univ.filter fun q : Γ.Edge ↦ Γ.toGraph.IsNonloopAt q (eV u).1).card =
        ((incidentDarts Γ u).filter fun e ↦ Γ.tgt e ≠ u).card := by
      symm
      refine Finset.card_bij (fun e _ ↦ Γ.edge e) (fun e he ↦ ?_) ?_ ?_
      · simp only [Finset.mem_filter, mem_incidentDarts] at he
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨Γ.tgt e, he.2, ?_⟩⟩
        rw [Γ.toGraph_isLink, Γ.edgeEnds_edge, he.1]
        rfl
      · intro e₁ he₁ e₂ he₂ h
        simp only [Finset.mem_filter, mem_incidentDarts] at he₁ he₂
        rcases (Γ.edge_eq_iff e₁ e₂).mp h with rfl | hrev
        · rfl
        · exfalso
          exact he₂.2 (by rw [← Γ.src_rev, ← hrev, he₁.1])
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        obtain ⟨w, hwu, hlink⟩ := hq
        obtain ⟨e, rfl⟩ := Γ.edge_surjective q
        rw [Γ.toGraph_isLink, Γ.edgeEnds_edge] at hlink
        have hwu' : w ≠ u := hwu
        rcases Sym2.eq_iff.mp hlink with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · exact ⟨e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr hs, ht ▸ hwu'⟩, rfl⟩
        · exact ⟨Γ.rev e, Finset.mem_filter.mpr ⟨mem_incidentDarts.mpr
            (by simpa [eV, toGraphVertexEquiv] using ht),
            by simpa [eV, toGraphVertexEquiv] using hs ▸ hwu'⟩, Γ.edge_rev e⟩
    have hcard := card_incidentDarts_eq_two_mul_loops_add_nonloops Γ u
    rw [hsum, hnl, valency_def]
    omega
  · have hene : eV u ≠ eV v := fun h ↦ huv (eV.injective h)
    rw [Graph.weightedLaplacian_apply_of_ne _ _ hene]
    simp only [rhoCoeff, huv, ↓reduceIte]
    congr 1
    have hEfin : Γ.toGraph.edgeSet.Finite := Set.toFinite Γ.toGraph.edgeSet
    rw [finsum_mem_eq_finite_toFinset_sum _ hEfin, Finset.sum_boole]
    congr 1
    refine Finset.card_bij (fun q _ ↦ q) (fun q hq ↦ ?_)
      (fun _ _ _ _ h ↦ h) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Set.Finite.mem_toFinset] at hq
      exact mem_undirectedEdgesBetween.mpr ((Γ.toGraph_isLink q (eV u) (eV v)).mp hq.2)
    · rw [mem_undirectedEdgesBetween] at hq
      refine ⟨q, Finset.mem_filter.mpr ⟨hEfin.mem_toFinset.mpr ?_,
        (Γ.toGraph_isLink q (eV u) (eV v)).mpr hq⟩, rfl⟩
      rw [Γ.edgeSet_toGraph]
      trivial

/-- For a finite connected Serre graph `Γ`, the cardinality of `JacobianGroup Γ` equals the
number of spanning trees of `Γ.toGraph`. -/
theorem natCard_jacobianGroup_eq_spanningTreeCount (Γ : SerreGraph) [Finite Γ.V] [Finite Γ.E]
    (hconn : Γ.Connected) :
    Nat.card (JacobianGroup Γ) = Γ.toGraph.spanningTreeCount := by
  classical
  let _ : Fintype Γ.V := Fintype.ofFinite Γ.V
  let _ : Finite Γ.Edge := Finite.of_surjective Γ.edge Γ.edge_surjective
  let _ : Finite Γ.toGraph.edgeSet := Subtype.finite
  let eV := toGraphVertexEquiv Γ
  let L : Matrix Γ.toGraph.vertexSet Γ.toGraph.vertexSet ℤ :=
    Γ.toGraph.weightedLaplacian (fun _ ↦ (1 : ℤ))
  let M : Matrix Γ.V Γ.V ℤ := L.submatrix eV eV
  have hM_eq : M = Matrix.of (fun u v ↦ rhoCoeff Γ u v) :=
    toGraph_weightedLaplacian_eq_rhoCoeff Γ
  have hdiv_eq : ∀ (f : MeromorphicFun Γ) (v : Γ.V),
      (divHom Γ f) v = (M.mulVecLin f) v := by
    intro f v
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
    have hf : f = ∑ u : Γ.V, Finsupp.single u (f u) := (Finsupp.univ_sum_single f).symm
    conv_lhs => rw [hf, map_sum, ← Finsupp.applyAddHom_apply, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Finsupp.applyAddHom_apply, show Finsupp.single u (f u) = f u • Finsupp.single u 1 by simp,
      map_zsmul, Finsupp.smul_apply, smul_eq_mul, divHom_single_apply, hM_eq, Matrix.of_apply,
      mul_comm]
  let eFun : Divisor Γ ≃+ (Γ.V → ℤ) := Finsupp.addEquivFunOnFinite
  have hrange : (principalDivisors Γ).map eFun = (LinearMap.range M.mulVecLin).toAddSubgroup := by
    ext y
    simp only [AddSubgroup.mem_map, ← range_divHom Γ, AddMonoidHom.mem_range,
      Submodule.mem_toAddSubgroup, LinearMap.mem_range]
    constructor
    · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
      exact ⟨eFun f, funext fun v ↦ (hdiv_eq f v).symm⟩
    · rintro ⟨g, hg⟩
      refine ⟨divHom Γ (eFun.symm g), ⟨eFun.symm g, rfl⟩, funext fun v ↦ ?_⟩
      exact (hdiv_eq (eFun.symm g) v).trans (congrFun hg v)
  let ePic : PicardGroup Γ ≃+ Matrix.intCokernel M :=
    QuotientAddGroup.congr (principalDivisors Γ) (LinearMap.range M.mulVecLin).toAddSubgroup
      eFun hrange
  have hGconn : Γ.toGraph.Connected := Γ.connected_toGraph_iff.mpr hconn
  obtain ⟨v₀, hv₀⟩ := hGconn.nonempty
  let v₀' : Γ.toGraph.vertexSet := ⟨v₀, hv₀⟩
  let L₀ := Γ.toGraph.reducedLaplacian (fun _ ↦ (1 : ℤ)) v₀'
  have hdetL₀ : L₀.det = (Γ.toGraph.spanningTreeCount : ℤ) :=
    Γ.toGraph.det_reducedLaplacian_one v₀'
  have hNpos : 0 < Γ.toGraph.spanningTreeCount := hGconn.spanningTreeCount_pos
  let N : ℤ := Γ.toGraph.spanningTreeCount
  have hNne : N ≠ 0 := Int.natCast_ne_zero.mpr hNpos.ne'
  have hLcol : ∀ y : Γ.toGraph.vertexSet, ∑ x : Γ.toGraph.vertexSet, L x y = 0 := by
    intro y
    have hrow : ∑ x : Γ.toGraph.vertexSet, L y x = 0 := by
      have h := congrFun (Matrix.graphLaplacian_mulVec_one Γ.toGraph.adjMatrixInt) y
      rw [Γ.toGraph.graphLaplacian_adjMatrixInt_eq_weightedLaplacian] at h
      simpa [L, Matrix.mulVec, dotProduct] using h
    have hsym : ∀ x : Γ.toGraph.vertexSet, L x y = L y x := fun x ↦ by
      simp [L, Γ.toGraph.weightedLaplacian_symm]
    simp_rw [hsym]
    exact hrow
  have htor : ∀ D : DivisorZero Γ, N • (D : Divisor Γ) ∈ principalDivisors Γ := by
    intro D
    let d : Γ.toGraph.vertexSet → ℤ := fun x ↦ (D : Divisor Γ) (eV.symm x)
    have hdsum : ∑ x : Γ.toGraph.vertexSet, d x = 0 := by
      dsimp only [d]
      rw [Fintype.sum_equiv eV.symm (fun x ↦ (D : Divisor Γ) (eV.symm x))
        (fun v ↦ (D : Divisor Γ) v) (fun _ ↦ rfl)]
      have h := D.2
      rw [mem_divisorZero_iff, degHom_apply, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at h
      exact h
    let g : Γ.toGraph.vertexSet → ℤ := fun x ↦
      if hx : x = v₀' then 0
      else (L₀.adjugate *ᵥ fun y : {y : Γ.toGraph.vertexSet // y ≠ v₀'} ↦ d y.1) ⟨x, hx⟩
    have hLg_ne : ∀ x : Γ.toGraph.vertexSet, x ≠ v₀' → (L *ᵥ g) x = N * d x := by
      intro x hx
      have hsub : (L *ᵥ g) x =
          (L₀ *ᵥ (L₀.adjugate *ᵥ fun y : {y : Γ.toGraph.vertexSet // y ≠ v₀'} ↦ d y.1))
            ⟨x, hx⟩ := by
        simp only [Matrix.mulVec, dotProduct, L₀, Graph.reducedLaplacian_apply]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v₀')]
        have hv₀g : g v₀' = 0 := by
          dsimp only [g]
          split_ifs with h
          · rfl
          · exact absurd rfl h
        rw [hv₀g, mul_zero, zero_add]
        refine Finset.sum_bij (fun y hy ↦ ⟨y, (Finset.mem_erase.mp hy).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun y _ ↦ ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩, rfl⟩)
          (fun y hy ↦ ?_)
        have hyne : y ≠ v₀' := (Finset.mem_erase.mp hy).1
        dsimp only [g]
        split_ifs with h
        · exact absurd h hyne
        · rfl
      rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_adjugate, hdetL₀, Matrix.smul_mulVec,
        Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    have hLg_sum : ∑ x : Γ.toGraph.vertexSet, (L *ᵥ g) x = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun y _ ↦ ?_
      rw [← Finset.sum_mul, hLcol y, zero_mul]
    have hLg_v₀ : (L *ᵥ g) v₀' = N * d v₀' := by
      have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ (L *ᵥ g) x) (Finset.mem_univ v₀')
      have h2 := Finset.add_sum_erase Finset.univ (fun x ↦ N * d x) (Finset.mem_univ v₀')
      have hsum_eq : ∑ x ∈ Finset.univ.erase v₀', (L *ᵥ g) x =
          ∑ x ∈ Finset.univ.erase v₀', N * d x :=
        Finset.sum_congr rfl fun x hx ↦ hLg_ne x (Finset.mem_erase.mp hx).1
      have h2' : ∑ x : Γ.toGraph.vertexSet, N * d x = 0 := by
        rw [← Finset.mul_sum, hdsum, mul_zero]
      rw [hLg_sum] at h1
      rw [h2'] at h2
      omega
    have hLg_all : ∀ x : Γ.toGraph.vertexSet, (L *ᵥ g) x = N * d x := fun x ↦
      if hx : x = v₀' then hx ▸ hLg_v₀ else hLg_ne x hx
    rw [← range_divHom Γ]
    refine ⟨eFun.symm (g ∘ eV), Finsupp.ext fun v ↦ ?_⟩
    rw [hdiv_eq, Matrix.mulVecLin_apply]
    change (∑ i : Γ.V, L (eV v) (eV i) * (eFun.symm (g ∘ eV)) i) = N * (D : Divisor Γ) v
    have hsymm : ∀ i, (eFun.symm (g ∘ eV)) i = g (eV i) := fun _ ↦ rfl
    simp_rw [hsymm]
    rw [eV.sum_comp (fun y ↦ L (eV v) y * g y)]
    exact hLg_all (eV v)
  let φ : JacobianGroup Γ →+ Matrix.intCriticalGroup M :=
    { toFun := fun x ↦ ⟨ePic (jacobianToPicard Γ x), by
        obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective x
        rw [Matrix.mem_intCriticalGroup_iff]
        refine ⟨N, hNne, ?_⟩
        rw [← map_zsmul ePic]
        have hzero : N • (QuotientAddGroup.mk (D : Divisor Γ) : PicardGroup Γ) = 0 := by
          rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff]
          exact htor D
        change ePic (N • (QuotientAddGroup.mk (D : Divisor Γ) : PicardGroup Γ)) = 0
        rw [hzero, map_zero]⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y ↦ Subtype.ext (by simp) }
  have hφ_bij : Function.Bijective φ := by
    constructor
    · intro x y hxy
      exact jacobianToPicard_injective Γ (ePic.injective (Subtype.ext_iff.mp hxy))
    · rintro ⟨z, hz⟩
      obtain ⟨y, rfl⟩ := ePic.surjective z
      obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y
      rw [Matrix.mem_intCriticalGroup_iff] at hz
      obtain ⟨c, hcne, hcz⟩ := hz
      have hcD : c • D ∈ principalDivisors Γ := by
        rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_zsmul]
        apply ePic.injective
        simpa [map_zsmul] using hcz
      have hdeg : degHom Γ D = 0 := by
        have h0 := principalDivisors_le_divisorZero Γ hcD
        rw [mem_divisorZero_iff, map_zsmul, smul_eq_mul, mul_eq_zero] at h0
        exact h0.resolve_left hcne
      refine ⟨QuotientAddGroup.mk ⟨D, hdeg⟩, Subtype.ext ?_⟩
      rfl
  let eCrit : JacobianGroup Γ ≃+ Matrix.intCriticalGroup M := AddEquiv.ofBijective φ hφ_bij
  have hiso : Matrix.intCriticalGroup M ≃+ Matrix.intCriticalGroup L :=
    Matrix.intCriticalGroupEquivSubmatrix eV L
  rw [Nat.card_congr eCrit.toEquiv, Nat.card_congr hiso.toEquiv]
  exact Γ.toGraph.natCard_intCriticalGroup_weightedLaplacian_one_eq_spanningTreeCount hGconn

end Jacobians

/-! ### 3. Group Actions Without Inversion and Branched Galois Covers -/

section GroupActionsAndCovers

/-- A group homomorphism `φ : G →* Γ.Aut` acts without inversion when no group element maps any
dart to its reverse. -/
@[expose] def ActsWithoutInversion {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut) : Prop :=
  ∀ (g : G) (e : Γ.E), φ g • e ≠ Γ.rev e

@[simp, grind =]
theorem actsWithoutInversion_iff {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut) :
    ActsWithoutInversion φ ↔ ∀ (g : G) (e : Γ.E), φ g • e ≠ Γ.rev e := Iff.rfl

/-- The `ℤ`-linear representation of `G` on `Divisor Γ` induced by `φ : G →* Γ.Aut`. -/
@[expose] noncomputable def divisorRep {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut) :
    Representation ℤ G (Divisor Γ) where
  toFun g := Finsupp.lmapDomain ℤ ℤ (φ g • ·)
  map_one' := by
    ext D v
    simp
  map_mul' g h := by
    ext D v
    simp [mul_smul]

@[simp]
theorem divisorRep_apply_single {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut)
    (g : G) (v : Γ.V) (c : ℤ) :
    divisorRep φ g (Finsupp.single v c) = Finsupp.single (φ g • v) c := by
  ext w
  simp [divisorRep, Finsupp.mapDomain_single]

theorem degHom_divisorRep {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut)
    (g : G) (D : Divisor Γ) :
    degHom Γ (divisorRep φ g D) = degHom Γ D := by
  induction D using Finsupp.induction_linear with
  | zero => simp
  | add D₁ D₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | single v c => simp

theorem divisorRep_divHom_single {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    [DecidableEq Γ.V] (φ : G →* Γ.Aut) (g : G) (v₀ : Γ.V) :
    divisorRep φ g (divHom Γ (Finsupp.single v₀ 1)) =
      divHom Γ (Finsupp.single (φ g • v₀) 1) := by
  rw [divHom_single_eq_sum_darts, divHom_single_eq_sum_darts, map_sum]
  refine Finset.sum_bij (fun e _ ↦ φ g • e) (fun e he ↦ ?_)
    (fun e₁ _ e₂ _ h ↦ MulAction.injective (φ g) h) (fun e' he' ↦ ?_) (fun e _ ↦ ?_)
  · rw [mem_incidentDarts] at he ⊢
    rw [SerreGraph.Aut.src_smul, he]
  · rw [mem_incidentDarts] at he'
    refine ⟨(φ g)⁻¹ • e', ?_, smul_inv_smul (φ g) e'⟩
    rw [mem_incidentDarts, SerreGraph.Aut.src_smul, he', inv_smul_smul]
  · simp [SerreGraph.Aut.tgt_smul]

theorem divisorRep_mem_principalDivisors {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    (φ : G →* Γ.Aut) (g : G) {D : Divisor Γ} (hD : D ∈ principalDivisors Γ) :
    divisorRep φ g D ∈ principalDivisors Γ := by
  classical
  rw [← range_divHom Γ] at hD ⊢
  obtain ⟨f, rfl⟩ := hD
  refine ⟨Finsupp.mapDomain (φ g • ·) f, ?_⟩
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f₁ f₂ h₁ h₂ => rw [Finsupp.mapDomain_add, map_add, map_add, map_add, h₁, h₂]
  | single v₀ a =>
    rw [Finsupp.mapDomain_single, show Finsupp.single v₀ a = a • Finsupp.single v₀ 1 by simp,
      show Finsupp.single (φ g • v₀) a = a • Finsupp.single (φ g • v₀) 1 by simp, map_zsmul,
      map_zsmul, map_zsmul, divisorRep_divHom_single]

/-- The canonical left `MonoidAlgebra ℤ G`-module structure on `Divisor Γ`. -/
@[instance_reducible]
noncomputable def instModuleMonoidAlgebraDivisor {G : Type*} [Group G] {Γ : SerreGraph}
    (φ : G →* Γ.Aut) : Module (MonoidAlgebra ℤ G) (Divisor Γ) :=
  Module.compHom (Divisor Γ) (Representation.asAlgebraHom (divisorRep φ)).toRingHom

/-- The `ℤ`-linear representation of `G` on `DivisorZero Γ` induced by `φ : G →* Γ.Aut`. -/
@[expose] noncomputable def divisorZeroRep {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut) :
    Representation ℤ G (DivisorZero Γ) :=
  (divisorRep φ).subrepresentation (DivisorZero Γ).toIntSubmodule fun g D hD ↦ by
    change degHom Γ (divisorRep φ g D) = 0
    rw [degHom_divisorRep]
    exact hD

/-- The canonical left `MonoidAlgebra ℤ G`-module structure on `DivisorZero Γ`. -/
@[instance_reducible]
noncomputable def instModuleMonoidAlgebraDivisorZero {G : Type*} [Group G] {Γ : SerreGraph}
    (φ : G →* Γ.Aut) : Module (MonoidAlgebra ℤ G) (DivisorZero Γ) :=
  Module.compHom (DivisorZero Γ) (Representation.asAlgebraHom (divisorZeroRep φ)).toRingHom

/-- The induced `ℤ`-linear representation of `G` on `PicardGroup Γ`. -/
@[expose] noncomputable def picardRep {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    (φ : G →* Γ.Aut) : Representation ℤ G (PicardGroup Γ) :=
  (divisorRep φ).quotient (principalDivisors Γ).toIntSubmodule fun g _ hD ↦
    divisorRep_mem_principalDivisors φ g hD

/-- The canonical left `MonoidAlgebra ℤ G`-module structure on `PicardGroup Γ` when `φ` acts
without inversion. -/
@[instance_reducible]
noncomputable def instModuleMonoidAlgebraPicardGroup {G : Type*} [Group G] {Γ : SerreGraph}
    [LocallyFinite Γ] (φ : G →* Γ.Aut) (hφ : ActsWithoutInversion φ) :
    Module (MonoidAlgebra ℤ G) (PicardGroup Γ) :=
  let _ := hφ
  Module.compHom (PicardGroup Γ) (Representation.asAlgebraHom (picardRep φ)).toRingHom

/-- The induced `ℤ`-linear representation of `G` on `JacobianGroup Γ`. -/
@[expose] noncomputable def jacobianRep {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    (φ : G →* Γ.Aut) : Representation ℤ G (JacobianGroup Γ) :=
  (divisorZeroRep φ).quotient (principalDivisorsZero Γ).toIntSubmodule fun g _ hD ↦
    divisorRep_mem_principalDivisors φ g hD

/-- The canonical left `MonoidAlgebra ℤ G`-module structure on `JacobianGroup Γ` when `φ` acts
without inversion. -/
@[instance_reducible]
noncomputable def instModuleMonoidAlgebraJacobianGroup {G : Type*} [Group G] {Γ : SerreGraph}
    [LocallyFinite Γ] (φ : G →* Γ.Aut) (hφ : ActsWithoutInversion φ) :
    Module (MonoidAlgebra ℤ G) (JacobianGroup Γ) :=
  let _ := hφ
  Module.compHom (JacobianGroup Γ) (Representation.asAlgebraHom (jacobianRep φ)).toRingHom

private lemma module_zero_smul {R M : Type*} [Semiring R] [AddCommMonoid M]
    (inst : Module R M) (x : M) :
    @HSMul.hSMul R M M (@instHSMul R M inst.toSMul) 0 x = 0 :=
  @zero_smul R M _ _ (@Module.toMulActionWithZero R M _ _ inst).toSMulWithZero x

private lemma module_add_smul {R M : Type*} [Semiring R] [AddCommMonoid M]
    (inst : Module R M) (r s : R) (x : M) :
    @HSMul.hSMul R M M (@instHSMul R M inst.toSMul) (r + s) x =
      @HSMul.hSMul R M M (@instHSMul R M inst.toSMul) r x +
        @HSMul.hSMul R M M (@instHSMul R M inst.toSMul) s x :=
  @add_smul R M _ _ inst r s x

/-- Group basis elements `single g c` act on `Divisor Γ` by translating vertices by `φ g` and
scaling by `c`. -/
theorem monoidAlgebra_single_smul_divisor {G : Type*} [Group G] {Γ : SerreGraph}
    (φ : G →* Γ.Aut) (g : G) (c : ℤ) (v : Γ.V) (a : ℤ) :
    (let _ := instModuleMonoidAlgebraDivisor φ
    (MonoidAlgebra.single g c : MonoidAlgebra ℤ G) • Finsupp.single v a) =
      Finsupp.single (φ g • v) (c * a) := by
  dsimp only
  change ((Representation.asAlgebraHom (divisorRep φ)) (MonoidAlgebra.single g c))
    (Finsupp.single v a) = _
  rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, divisorRep_apply_single,
    Finsupp.smul_single, smul_eq_mul]

/-- The `MonoidAlgebra ℤ G`-action on `Divisor Γ` is compatible with `degHom Γ` via the
augmentation map. -/
theorem degHom_monoidAlgebra_smul {G : Type*} [Group G] {Γ : SerreGraph} (φ : G →* Γ.Aut)
    (r : MonoidAlgebra ℤ G) (D : Divisor Γ) :
    (let _ := instModuleMonoidAlgebraDivisor φ
    degHom Γ (r • D)) =
      (MonoidAlgebra.lift ℤ ℤ G (1 : G →* ℤ) r) * degHom Γ D := by
  dsimp only
  let inst := instModuleMonoidAlgebraDivisor φ
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    change degHom Γ (@HSMul.hSMul (MonoidAlgebra ℤ G) (Divisor Γ) (Divisor Γ)
      (@instHSMul (MonoidAlgebra ℤ G) (Divisor Γ) inst.toSMul) 0 D) = _
    rw [module_zero_smul inst]
    simp
  | add r₁ r₂ h₁ h₂ =>
    change degHom Γ (@HSMul.hSMul (MonoidAlgebra ℤ G) (Divisor Γ) (Divisor Γ)
      (@instHSMul (MonoidAlgebra ℤ G) (Divisor Γ) inst.toSMul) (r₁ + r₂) D) = _
    rw [module_add_smul inst r₁ r₂ D, map_add, h₁, h₂, map_add, add_mul]
  | single g c =>
    change degHom Γ ((Representation.asAlgebraHom (divisorRep φ))
      (MonoidAlgebra.single g c) D) = _
    rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, map_zsmul, degHom_divisorRep,
      MonoidAlgebra.lift_single, MonoidHom.one_apply, smul_eq_mul, smul_eq_mul, mul_one]

private lemma compHom_asAlgebraHom_map_smul {G M₁ M₂ : Type*} [Group G]
    [AddCommGroup M₁] [AddCommGroup M₂] (ρ₁ : Representation ℤ G M₁)
    (ρ₂ : Representation ℤ G M₂) (f : M₁ →+ M₂) (hf : ∀ g x, f (ρ₁ g x) = ρ₂ g (f x))
    (r : MonoidAlgebra ℤ G) (x : M₁) :
    (let _ := Module.compHom M₁ (Representation.asAlgebraHom ρ₁).toRingHom
    f (r • x)) =
      (let _ := Module.compHom M₂ (Representation.asAlgebraHom ρ₂).toRingHom
      r • f x) := by
  dsimp only
  let i₁ := Module.compHom M₁ (Representation.asAlgebraHom ρ₁).toRingHom
  let i₂ := Module.compHom M₂ (Representation.asAlgebraHom ρ₂).toRingHom
  induction r using MonoidAlgebra.induction_linear with
  | zero =>
    change f (@HSMul.hSMul _ _ _ (@instHSMul _ _ i₁.toSMul) 0 x) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ i₂.toSMul) 0 (f x)
    rw [module_zero_smul i₁, map_zero, module_zero_smul i₂]
  | add r₁ r₂ h₁ h₂ =>
    change f (@HSMul.hSMul _ _ _ (@instHSMul _ _ i₁.toSMul) (r₁ + r₂) x) =
      @HSMul.hSMul _ _ _ (@instHSMul _ _ i₂.toSMul) (r₁ + r₂) (f x)
    rw [module_add_smul i₁, map_add, h₁, h₂, module_add_smul i₂]
  | single g c =>
    change f ((Representation.asAlgebraHom ρ₁) (MonoidAlgebra.single g c) x) =
      (Representation.asAlgebraHom ρ₂) (MonoidAlgebra.single g c) (f x)
    rw [Representation.asAlgebraHom_single, Representation.asAlgebraHom_single,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, hf]

/-- The quotient map `Divisor Γ →+ PicardGroup Γ` is `MonoidAlgebra ℤ G`-equivariant. -/
theorem monoidAlgebra_smul_picardGroup_mk {G : Type*} [Group G] {Γ : SerreGraph} [LocallyFinite Γ]
    (φ : G →* Γ.Aut) (hφ : ActsWithoutInversion φ) (r : MonoidAlgebra ℤ G) (D : Divisor Γ) :
    (let _ := instModuleMonoidAlgebraPicardGroup φ hφ
    r • (QuotientAddGroup.mk D : PicardGroup Γ)) =
      (let _ := instModuleMonoidAlgebraDivisor φ
      QuotientAddGroup.mk (r • D)) :=
  (compHom_asAlgebraHom_map_smul (divisorRep φ) (picardRep φ)
    (QuotientAddGroup.mk' (principalDivisors Γ)) (fun _ _ ↦ rfl) r D).symm

/-- The quotient map `DivisorZero Γ →+ JacobianGroup Γ` is `MonoidAlgebra ℤ G`-equivariant. -/
theorem monoidAlgebra_smul_jacobianGroup_mk {G : Type*} [Group G] {Γ : SerreGraph}
    [LocallyFinite Γ] (φ : G →* Γ.Aut) (hφ : ActsWithoutInversion φ)
    (r : MonoidAlgebra ℤ G) (D : DivisorZero Γ) :
    (let _ := instModuleMonoidAlgebraJacobianGroup φ hφ
    r • (QuotientAddGroup.mk D : JacobianGroup Γ)) =
      (let _ := instModuleMonoidAlgebraDivisorZero φ
      QuotientAddGroup.mk (r • D)) :=
  (compHom_asAlgebraHom_map_smul (divisorZeroRep φ) (jacobianRep φ)
    (QuotientAddGroup.mk' (principalDivisorsZero Γ)) (fun _ _ ↦ rfl) r D).symm

/-- The embedding `JacobianGroup Γ →+ PicardGroup Γ` is `MonoidAlgebra ℤ G`-linear. -/
theorem jacobianToPicard_monoidAlgebra_smul {G : Type*} [Group G] {Γ : SerreGraph}
    [LocallyFinite Γ] (φ : G →* Γ.Aut) (hφ : ActsWithoutInversion φ)
    (r : MonoidAlgebra ℤ G) (x : JacobianGroup Γ) :
    (let _ := instModuleMonoidAlgebraJacobianGroup φ hφ
    jacobianToPicard Γ (r • x)) =
      (let _ := instModuleMonoidAlgebraPicardGroup φ hφ
      r • jacobianToPicard Γ x) :=
  compHom_asAlgebraHom_map_smul (jacobianRep φ) (picardRep φ) (jacobianToPicard Γ)
    (fun _ y ↦ by obtain ⟨D, rfl⟩ := QuotientAddGroup.mk_surjective y; rfl) r x

/-- A morphism `f : Y → X` of Serre graphs is a branched covering when `f` is surjective on
vertices and darts and every incident dart at `f(w)` lifts to an incident dart at `w`, with
equipotent lift fibers across all darts starting at `f(w)`. -/
@[ext]
structure IsBranchedCover {Y X : SerreGraph} (f : Y.Hom X) : Prop where
  /-- The vertex map is surjective. -/
  surjective_mapV : Function.Surjective f.mapV
  /-- The dart map is surjective. -/
  surjective_mapE : Function.Surjective f.mapE
  /-- Every dart starting at `f(w)` lifts to a dart starting at `w`. -/
  exists_dart_lift : ∀ (w : Y.V) (e' : X.E), X.src e' = f.mapV w →
    ∃ e : Y.E, Y.src e = w ∧ f.mapE e = e'
  /-- The fiber of lifts starting at `w` has the same cardinality for every dart starting at
  `f(w)`. -/
  equipotent_dart_lifts : ∀ (w : Y.V) (e₁' e₂' : X.E),
    X.src e₁' = f.mapV w → X.src e₂' = f.mapV w →
      Nonempty ({e : Y.E // Y.src e = w ∧ f.mapE e = e₁'} ≃
        {e : Y.E // Y.src e = w ∧ f.mapE e = e₂'})

/-- A branched covering `f : Y → X` together with a group action `φ : G →* Y.Aut` is Galois when
`G` acts freely and without inversion on `Y.E`, acts trivially on `X` via `f`, and acts
transitively on the vertex and dart fibers of `f`. -/
@[ext]
structure IsBranchedGaloisCover {Y X : SerreGraph} (f : Y.Hom X) {G : Type*} [Group G]
    (φ : G →* Y.Aut) : Prop where
  /-- The underlying morphism is a branched covering. -/
  branchedCover : IsBranchedCover f
  /-- `G` acts freely on the darts of `Y`. -/
  free_edges : ∀ (g : G) (e : Y.E), φ g • e = e → g = 1
  /-- `G` acts without inversion on `Y`. -/
  withoutInversion : ActsWithoutInversion φ
  /-- `G` preserves fibers of `f` on vertices. -/
  compat_V : ∀ (g : G) (v : Y.V), f.mapV (φ g • v) = f.mapV v
  /-- `G` preserves fibers of `f` on darts. -/
  compat_E : ∀ (g : G) (e : Y.E), f.mapE (φ g • e) = f.mapE e
  /-- `G` acts transitively on each vertex fiber of `f`. -/
  transitive_V : ∀ (v₁ v₂ : Y.V), f.mapV v₁ = f.mapV v₂ → ∃ g : G, φ g • v₁ = v₂
  /-- `G` acts transitively on each dart fiber of `f`. -/
  transitive_E : ∀ (e₁ e₂ : Y.E), f.mapE e₁ = f.mapE e₂ → ∃ g : G, φ g • e₁ = e₂

end GroupActionsAndCovers

/-! ### 4. Branched `ℤ_p`-Towers from Voltage Assignments -/

section BranchedTowers

/-- A `G`-valued voltage assignment on a Serre graph `Γ`. -/
abbrev VoltageAssignment (Γ : SerreGraph) (G : Type*) [Group G] :=
  { α : Γ.E → G // ∀ e, α (Γ.rev e) = (α e)⁻¹ }

@[simp]
theorem voltage_rev {Γ : SerreGraph} {G : Type*} [Group G] (α : VoltageAssignment Γ G)
    (e : Γ.E) :
    α.1 (Γ.rev e) = (α.1 e)⁻¹ :=
  α.2 e

theorem voltage_tgt_inv {Γ : SerreGraph} {G : Type*} [Group G] (α : VoltageAssignment Γ G)
    (e : Γ.E) :
    α.1 e * α.1 (Γ.rev e) = 1 := by
  simp

/-- Data of a branched `ℤ_p`-tower of graphs: a base Serre graph, a ramified vertex set,
inertia levels `inertiaLevel v` (encoding `I_v = Γ^{p^{inertiaLevel v}}` for `v ∈ ramified`
and `I_v = {1}` otherwise), and a `ℤ_p`-valued voltage assignment. -/
@[ext]
structure BranchedTower (p : ℕ) [Fact p.Prime] where
  /-- The base Serre graph. -/
  base : SerreGraph
  /-- The set of ramified vertices of the base graph. -/
  ramified : Set base.V
  /-- Inertia depth `k_v` at each vertex `v` (`I_v = Γ^{p^{k_v}}` on `ramified`). -/
  inertiaLevel : base.V → ℕ
  /-- Voltage assignment taking values in `Multiplicative ℤ_[p]`. -/
  voltage : VoltageAssignment base (Multiplicative ℤ_[p])

/-- A branched tower is totally ramified when every ramified vertex has inertia level `0`. -/
@[expose] def BranchedTower.IsTotallyRamified {p : ℕ} [Fact p.Prime] (T : BranchedTower p) : Prop :=
  ∀ v ∈ T.ramified, T.inertiaLevel v = 0

/-- The inertia subgroup `I_v ≤ Multiplicative ℤ_[p]` at a base vertex `v`. -/
@[expose] noncomputable def BranchedTower.inertiaSubgroup {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (v : T.base.V) : Subgroup (Multiplicative ℤ_[p]) := by
  classical
  exact if v ∈ T.ramified then (TauCeti.padicIntLevel p (T.inertiaLevel v)).toSubgroup else ⊥

@[simp]
theorem BranchedTower.inertiaSubgroup_of_mem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) {v : T.base.V} (hv : v ∈ T.ramified) :
    T.inertiaSubgroup v = (TauCeti.padicIntLevel p (T.inertiaLevel v)).toSubgroup := by
  classical change (if v ∈ T.ramified then _ else ⊥) = _; simp [hv]

@[simp]
theorem BranchedTower.inertiaSubgroup_of_notMem {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) {v : T.base.V} (hv : v ∉ T.ramified) :
    T.inertiaSubgroup v = ⊥ := by
  classical change (if v ∈ T.ramified then _ else ⊥) = ⊥; simp [hv]

theorem BranchedTower.inertiaSubgroup_eq_top_of_zero {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) {v : T.base.V} (hv : v ∈ T.ramified) (hl : T.inertiaLevel v = 0) :
    T.inertiaSubgroup v = ⊤ := by
  rw [T.inertiaSubgroup_of_mem hv]
  rw [hl, eq_top_iff]
  intro x _
  change x ∈ TauCeti.padicIntLevel p 0
  rw [TauCeti.mem_padicIntLevel_iff]
  rw [pow_zero]
  exact one_dvd _

/-- The canonical projection `Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ n))`. -/
@[expose] noncomputable def padicQuotientProj (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Multiplicative ℤ_[p] →* Multiplicative (ZMod (p ^ n)) :=
  (PadicInt.toZModPow (p := p) n).toAddMonoidHom.toMultiplicative

theorem padicQuotientProj_surjective (p : ℕ) [Fact p.Prime] (n : ℕ) :
    Function.Surjective (padicQuotientProj p n) := by
  intro y
  obtain ⟨x, hx⟩ := ZMod.ringHom_surjective (PadicInt.toZModPow (p := p) n) y.toAdd
  exact ⟨Multiplicative.ofAdd x, by simp [padicQuotientProj, hx]⟩

/-- The canonical transition homomorphism `Multiplicative (ZMod (p ^ n)) →*
Multiplicative (ZMod (p ^ m))` for `m ≤ n`. -/
@[expose] def padicQuotientTransition (p : ℕ) {m n : ℕ} (h : m ≤ n) :
    Multiplicative (ZMod (p ^ n)) →* Multiplicative (ZMod (p ^ m)) :=
  (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m))).toAddMonoidHom.toMultiplicative

@[simp]
theorem padicQuotientTransition_self (p n : ℕ) (x : Multiplicative (ZMod (p ^ n))) :
    padicQuotientTransition p (le_refl n) x = x := by
  apply Multiplicative.toAdd.injective
  simp [padicQuotientTransition, ZMod.castHom_self]

@[simp]
theorem padicQuotientTransition_proj (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n)
    (x : Multiplicative ℤ_[p]) :
    padicQuotientTransition p h (padicQuotientProj p n x) = padicQuotientProj p m x := by
  apply Multiplicative.toAdd.injective
  exact PadicInt.cast_toZModPow m n h x.toAdd

theorem padicQuotientTransition_surjective (p : ℕ) [Fact p.Prime] {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (padicQuotientTransition p h) := by
  intro y
  obtain ⟨x, rfl⟩ := padicQuotientProj_surjective p m y
  exact ⟨padicQuotientProj p n x, padicQuotientTransition_proj p h x⟩

/-- The image `π_n(I_v)` of the inertia subgroup at level `n`. -/
@[expose] noncomputable def BranchedTower.layerInertiaSubgroup {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (n : ℕ) (v : T.base.V) :
    Subgroup (Multiplicative (ZMod (p ^ n))) :=
  (T.inertiaSubgroup v).map (padicQuotientProj p n)

theorem BranchedTower.layerInertiaSubgroup_def {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (n : ℕ) (v : T.base.V) :
    T.layerInertiaSubgroup n v = (T.inertiaSubgroup v).map (padicQuotientProj p n) := rfl

theorem BranchedTower.layerInertiaSubgroup_eq_top_of_zero {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (n : ℕ) {v : T.base.V} (hv : v ∈ T.ramified)
    (hl : T.inertiaLevel v = 0) :
    T.layerInertiaSubgroup n v = ⊤ := by
  rw [BranchedTower.layerInertiaSubgroup_def, T.inertiaSubgroup_eq_top_of_zero hv hl,
    Subgroup.map_top_of_surjective _ (padicQuotientProj_surjective p n)]

theorem BranchedTower.map_layerInertiaSubgroup {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) {m n : ℕ} (h : m ≤ n) (v : T.base.V) :
    (T.layerInertiaSubgroup n v).map (padicQuotientTransition p h) =
      T.layerInertiaSubgroup m v := by
  rw [T.layerInertiaSubgroup_def n v, T.layerInertiaSubgroup_def m v, Subgroup.map_map]
  congr 1
  ext x
  exact padicQuotientTransition_proj p h x

/-- The reduced voltage assignment at finite layer `n`. -/
@[expose] noncomputable def BranchedTower.layerVoltage {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (n : ℕ) :
    VoltageAssignment T.base (Multiplicative (ZMod (p ^ n))) :=
  ⟨fun e ↦ padicQuotientProj p n (T.voltage.1 e), fun e ↦ by simp⟩

@[simp]
theorem BranchedTower.layerVoltage_apply {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) (n : ℕ) (e : T.base.E) :
    (T.layerVoltage n).1 e = padicQuotientProj p n (T.voltage.1 e) :=
  rfl

/-- The infinite branched covering graph `X_∞ = X(Γ, I, α)`. -/
@[expose] noncomputable def BranchedTower.topGraph {p : ℕ} [Fact p.Prime] (T : BranchedTower p) :
    SerreGraph where
  V := (v : T.base.V) × (Multiplicative ℤ_[p] ⧸ T.inertiaSubgroup v)
  E := T.base.E × Multiplicative ℤ_[p]
  src e := ⟨T.base.src e.1, (e.2 : Multiplicative ℤ_[p] ⧸ T.inertiaSubgroup (T.base.src e.1))⟩
  rev e := (T.base.rev e.1, e.2 * T.voltage.1 e.1)
  rev_rev e := Prod.ext (T.base.rev_rev e.1) (by simp [mul_assoc])
  rev_ne e h := T.base.rev_ne e.1 (congrArg Prod.fst h)

/-- The `n`-th finite layer graph `X_n = X(Γ_n, I_n, α_n)`. -/
@[expose] noncomputable def BranchedTower.layerGraph {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) : SerreGraph where
  V := (v : T.base.V) × (Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v)
  E := T.base.E × Multiplicative (ZMod (p ^ n))
  src e := ⟨T.base.src e.1,
    (e.2 : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n (T.base.src e.1))⟩
  rev e := (T.base.rev e.1, e.2 * (T.layerVoltage n).1 e.1)
  rev_rev e := Prod.ext (T.base.rev_rev e.1) (by simp [mul_assoc])
  rev_ne e h := T.base.rev_ne e.1 (congrArg Prod.fst h)

@[simp]
theorem BranchedTower.layerGraph_src {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) (e : (T.layerGraph n).E) :
    (T.layerGraph n).src e = ⟨T.base.src e.1,
      (e.2 : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n (T.base.src e.1))⟩ :=
  rfl

@[simp]
theorem BranchedTower.layerGraph_rev {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) (e : (T.layerGraph n).E) :
    (T.layerGraph n).rev e = (T.base.rev e.1, e.2 * (T.layerVoltage n).1 e.1) :=
  rfl

noncomputable instance instDecidableEqLayerGraphV {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) : DecidableEq (T.layerGraph n).V := by classical exact inferInstance

noncomputable instance instFiniteLayerGraphV {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) [Finite T.base.V] : Finite (T.layerGraph n).V :=
  inferInstanceAs
    (Finite ((v : T.base.V) × (Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v)))

noncomputable instance instFintypeLayerGraphV {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) [Fintype T.base.V] : Fintype (T.layerGraph n).V := Fintype.ofFinite _

noncomputable instance instFiniteLayerGraphE {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) [Finite T.base.E] : Finite (T.layerGraph n).E :=
  inferInstanceAs (Finite (T.base.E × Multiplicative (ZMod (p ^ n))))

noncomputable instance instFintypeLayerGraphE {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) [Fintype T.base.E] : Fintype (T.layerGraph n).E :=
  inferInstanceAs (Fintype (T.base.E × Multiplicative (ZMod (p ^ n))))

/-- The covering projection `X_n → X` from the `n`-th layer to the base graph. -/
@[expose] noncomputable def layerProj {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    (T.layerGraph n).Hom T.base where
  mapV := Sigma.fst; mapE := Prod.fst; map_src _ := rfl; map_rev _ := rfl

/-- The covering projection `X_∞ → X` from the infinite cover to the base graph. -/
@[expose] noncomputable def topProj {p : ℕ} [Fact p.Prime] (T : BranchedTower p) :
    T.topGraph.Hom T.base where
  mapV := Sigma.fst; mapE := Prod.fst; map_src _ := rfl; map_rev _ := rfl

/-- The covering transition morphism `X_n → X_m` for `m ≤ n`. -/
@[expose] noncomputable def layerTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p) {m n : ℕ}
    (h : m ≤ n) : (T.layerGraph n).Hom (T.layerGraph m) where
  mapV x := ⟨x.1, QuotientGroup.map (T.layerInertiaSubgroup n x.1)
    (T.layerInertiaSubgroup m x.1) (padicQuotientTransition p h)
    (Subgroup.map_le_iff_le_comap.mp (le_of_eq (T.map_layerInertiaSubgroup h x.1))) x.2⟩
  mapE e := (e.1, padicQuotientTransition p h e.2)
  map_src _ := rfl
  map_rev e := Prod.ext rfl (by
    simp only [BranchedTower.layerGraph, BranchedTower.layerVoltage, map_mul]
    rw [padicQuotientTransition_proj p h])

@[simp]
theorem layerTransition_mapE {p : ℕ} [Fact p.Prime] (T : BranchedTower p) {m n : ℕ} (h : m ≤ n)
    (e : (T.layerGraph n).E) :
    (layerTransition T h).mapE e = (e.1, padicQuotientTransition p h e.2) := rfl

/-- The covering projection `X_∞ → X_n` from the infinite cover to the `n`-th layer. -/
noncomputable def topToLayer {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    T.topGraph.Hom (T.layerGraph n) where
  mapV x := ⟨x.1, QuotientGroup.map (T.inertiaSubgroup x.1) (T.layerInertiaSubgroup n x.1)
    (padicQuotientProj p n) (Subgroup.le_comap_map _ _) x.2⟩
  mapE e := (e.1, padicQuotientProj p n e.2)
  map_src _ := rfl
  map_rev e := Prod.ext rfl (by
    simp [BranchedTower.topGraph, BranchedTower.layerGraph, BranchedTower.layerVoltage])

@[simp]
theorem layerProj_comp_layerTransition {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    {m n : ℕ} (h : m ≤ n) :
    (layerProj T m).comp (layerTransition T h) = layerProj T n := by
  have _ := T.base; ext x <;> simp [layerProj, layerTransition] <;> rfl

@[simp]
theorem layerProj_comp_topToLayer {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    (layerProj T n).comp (topToLayer T n) = topProj T := by
  have _ := T.base; ext x <;> simp [layerProj, topToLayer, topProj] <;> rfl

/-- The deck transformation action of `Multiplicative (ZMod (p ^ n))` on `T.layerGraph n`. -/
@[expose] noncomputable def layerDeckAction {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    Multiplicative (ZMod (p ^ n)) →* (T.layerGraph n).Aut where
  toFun g :=
    { equivV :=
        { toFun := fun x ↦ ⟨x.1, QuotientGroup.mk g * x.2⟩
          invFun := fun x ↦ ⟨x.1, QuotientGroup.mk g⁻¹ * x.2⟩
          left_inv := fun ⟨v, q⟩ ↦ by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
            exact Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (inv_mul_cancel_left g x)))
          right_inv := fun ⟨v, q⟩ ↦ by
            obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
            exact Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (mul_inv_cancel_left g x))) }
      equivE := (Equiv.refl T.base.E).prodCongr (Equiv.mulLeft g)
      map_src := fun ⟨_, _⟩ ↦ rfl
      map_rev := fun ⟨_, x⟩ ↦ Prod.ext rfl (mul_assoc g x _).symm }
  map_one' := by
    ext v
    · obtain ⟨v, q⟩ := v
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
      exact Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (one_mul x)))
    · rw [show (1 : (T.layerGraph n).Aut).equivE v = v from one_smul (T.layerGraph n).Aut v]
      rcases v with ⟨e, x⟩; exact Prod.ext rfl (one_mul x)
  map_mul' g₁ g₂ := by
    ext v
    · obtain ⟨v, q⟩ := v
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
      exact Sigma.ext rfl (heq_of_eq (congrArg QuotientGroup.mk (mul_assoc g₁ g₂ x)))
    · have hmul (φ₁ φ₂ : (T.layerGraph n).Aut) : (φ₁ * φ₂).equivE v = φ₁.equivE (φ₂.equivE v) :=
        mul_smul φ₁ φ₂ v
      rw [hmul]; rcases v with ⟨e, x⟩; exact Prod.ext rfl (mul_assoc g₁ g₂ x)

private lemma layerGraph_src_eq_iff {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    {d : T.base.E} {x : Multiplicative (ZMod (p ^ n))} {v : T.base.V}
    {q : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v}
    (hd : T.base.src d = v) :
    (T.layerGraph n).src (d, x) = ⟨v, q⟩ ↔
      (x : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) = q := by
  subst hd; exact ⟨fun h ↦ eq_of_heq (Sigma.ext_iff.mp h).2, fun h ↦ Sigma.ext rfl (heq_of_eq h)⟩

private def layerDartLiftEquiv {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ)
    {v : T.base.V} {q : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v}
    {e' : T.base.E} (he' : T.base.src e' = v) :
    {e : (T.layerGraph n).E //
        (T.layerGraph n).src e = ⟨v, q⟩ ∧ (layerProj T n).mapE e = e'} ≃
      {x : Multiplicative (ZMod (p ^ n)) //
        (x : Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v) = q} where
  toFun := fun ⟨⟨d, x⟩, hsrc, hd⟩ ↦ ⟨x, by
    change d = e' at hd; subst hd; exact (layerGraph_src_eq_iff T n he').mp hsrc⟩
  invFun := fun ⟨x, hx⟩ ↦ ⟨(e', x), (layerGraph_src_eq_iff T n he').mpr hx, rfl⟩
  left_inv := fun ⟨⟨d, x⟩, _, hd⟩ ↦ by change d = e' at hd; subst hd; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- The `n`-th layer `T.layerGraph n` is a branched Galois cover of `T.base` with Galois group
`Multiplicative (ZMod (p ^ n))`. -/
theorem layerGraph_isBranchedGaloisCover {p : ℕ} [Fact p.Prime] (T : BranchedTower p) (n : ℕ) :
    IsBranchedGaloisCover (layerProj T n) (layerDeckAction T n) where
  branchedCover :=
    { surjective_mapV := fun v ↦ ⟨⟨v, 1⟩, rfl⟩
      surjective_mapE := fun e ↦ ⟨(e, 1), rfl⟩
      exists_dart_lift := fun ⟨v, q⟩ e' he' ↦ by
        obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
        exact ⟨(e', x), (layerGraph_src_eq_iff T n he').mpr hx, rfl⟩
      equipotent_dart_lifts := fun ⟨_, _⟩ _ _ he₁' he₂' ↦
        ⟨(layerDartLiftEquiv T n he₁').trans (layerDartLiftEquiv T n he₂').symm⟩ }
  free_edges := fun g ⟨e, x⟩ h ↦ by
    change (e, g * x) = (e, x) at h
    exact mul_right_cancel ((congrArg Prod.snd h).trans (one_mul x).symm)
  withoutInversion := fun g ⟨e, x⟩ h ↦ by
    change (e, g * x) = (T.base.rev e, x * (T.layerVoltage n).1 e) at h
    exact T.base.rev_ne e (congrArg Prod.fst h).symm
  compat_V := fun g ⟨v, q⟩ ↦ rfl
  compat_E := fun g ⟨e, x⟩ ↦ rfl
  transitive_V := fun ⟨v₁, q₁⟩ ⟨v₂, q₂⟩ hv ↦ by
    change v₁ = v₂ at hv; subst hv
    obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v₁) q₁
    obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v₁) q₂
    exact ⟨x₂ * x₁⁻¹, Sigma.ext rfl
      (heq_of_eq (congrArg QuotientGroup.mk (inv_mul_cancel_right x₂ x₁)))⟩
  transitive_E := fun ⟨e₁, x₁⟩ ⟨e₂, x₂⟩ he ↦ by
    change e₁ = e₂ at he; subst he
    exact ⟨x₂ * x₁⁻¹, Prod.ext rfl (inv_mul_cancel_right x₂ x₁)⟩

private lemma exists_layerGraph_path_of_base_path {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (n : ℕ) {a b : T.base.V} (q : T.base.Path a b)
    (g : Multiplicative (ZMod (p ^ n))) :
    ∃ g' : Multiplicative (ZMod (p ^ n)),
      Nonempty ((T.layerGraph n).Path ⟨a, QuotientGroup.mk g⟩ ⟨b, QuotientGroup.mk g'⟩) := by
  induction q with
  | nil => exact ⟨g, ⟨Quiver.Path.nil⟩⟩
  | @cons b c q e ih =>
    obtain ⟨g₁, ⟨lq⟩⟩ := ih
    rcases e with ⟨e, rfl, rfl⟩
    let d : (T.layerGraph n).E := (e, g₁)
    have hsrc : (T.layerGraph n).src d = ⟨T.base.src e, QuotientGroup.mk g₁⟩ := rfl
    have htgt : (T.layerGraph n).tgt d =
        ⟨T.base.tgt e, QuotientGroup.mk (g₁ * (T.layerVoltage n).1 e)⟩ := rfl
    exact ⟨g₁ * (T.layerVoltage n).1 e,
      ⟨lq.cons ((T.layerGraph n).dart d |>.cast hsrc htgt)⟩⟩

/-- When the base graph is connected and there is at least one totally ramified vertex, every
finite layer `T.layerGraph n` is connected. -/
theorem layerGraph_connected {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (hbase : T.base.Connected) (hram : ∃ v₀ ∈ T.ramified, T.inertiaLevel v₀ = 0) (n : ℕ) :
    (T.layerGraph n).Connected := by
  obtain ⟨v₀, hv₀, hl₀⟩ := hram
  have hpre : (T.layerGraph n).Preconnected := by
    refine SerreGraph.preconnected_of_forall_nonempty_path (T.layerGraph n)
      (⟨v₀, 1⟩ : (T.layerGraph n).V) fun w ↦ ?_
    obtain ⟨v, q⟩ := w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup n v) q
    obtain ⟨bp⟩ := (T.base.preconnected_iff.mp (T.base.connected_iff.mp hbase).2) v v₀
    obtain ⟨g', ⟨lp⟩⟩ := exists_layerGraph_path_of_base_path T n bp g
    have hsub : Subsingleton (Multiplicative (ZMod (p ^ n)) ⧸ T.layerInertiaSubgroup n v₀) := by
      rw [T.layerInertiaSubgroup_eq_top_of_zero n hv₀ hl₀]
      exact QuotientGroup.subsingleton_quotient_top
    have heq : (⟨v₀, QuotientGroup.mk g'⟩ : (T.layerGraph n).V) = ⟨v₀, 1⟩ :=
      Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))
    rw [heq] at lp; exact ⟨lp.reverse⟩
  exact (T.layerGraph n).connected_iff.mpr ⟨⟨⟨v₀, 1⟩⟩, hpre⟩

/-- An isomorphism between two Serre graphs. -/
@[ext]
structure SerreGraphIso (Γ Δ : SerreGraph) where
  /-- The forward morphism. -/
  toHom : Γ.Hom Δ
  /-- The inverse morphism. -/
  invHom : Δ.Hom Γ
  /-- Left inverse identity. -/
  left_inv : invHom.comp toHom = SerreGraph.Hom.id Γ
  /-- Right inverse identity. -/
  right_inv : toHom.comp invHom = SerreGraph.Hom.id Δ

lemma layerZero_subsingleton_group (p : ℕ) :
    Subsingleton (Multiplicative (ZMod (p ^ 0))) := by
  let _ : Subsingleton (ZMod (p ^ 0)) := pow_zero p ▸ inferInstance
  exact Equiv.subsingleton Multiplicative.toAdd

lemma layerZero_subsingleton_quotient {p : ℕ} [Fact p.Prime] (T : BranchedTower p)
    (v : T.base.V) :
    Subsingleton (Multiplicative (ZMod (p ^ 0)) ⧸ T.layerInertiaSubgroup 0 v) := by
  let _ := layerZero_subsingleton_group p
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup 0 v) q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk'_surjective (T.layerInertiaSubgroup 0 v) q₂
  rw [Subsingleton.elim x₁ x₂]

/-- Explicit isomorphism between the zero-th layer `T.layerGraph 0` and the base graph `T.base`.
-/
noncomputable def layerZeroIso {p : ℕ} [Fact p.Prime] (T : BranchedTower p) :
    SerreGraphIso (T.layerGraph 0) T.base where
  toHom := layerProj T 0
  invHom :=
    { mapV := fun v ↦ ⟨v, 1⟩
      mapE := fun e ↦ (e, 1)
      map_src := fun e ↦ Sigma.ext rfl
        (heq_of_eq (@Subsingleton.elim _ (layerZero_subsingleton_quotient T _) _ _))
      map_rev := fun e ↦ Prod.ext rfl
        (@Subsingleton.elim _ (layerZero_subsingleton_group p) _ _) }
  left_inv := by
    ext x
    · obtain ⟨v, q⟩ := x
      simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV]
      exact Sigma.ext rfl
        (heq_of_eq (@Subsingleton.elim _ (layerZero_subsingleton_quotient T v) _ _))
    · rcases ‹_› with ⟨e, y⟩
      simp only [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE]
      exact Prod.ext rfl (@Subsingleton.elim _ (layerZero_subsingleton_group p) _ _)
  right_inv := by
    ext x <;> simp only [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV,
      SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE] <;> rfl

/-- The zero-th layer projection `layerProj T 0 : T.layerGraph 0 → T.base` is a bijection on both
vertices and darts. -/
theorem layerGraph_zero_iso {p : ℕ} [Fact p.Prime] (T : BranchedTower p) :
    Function.Bijective (layerProj T 0).mapV ∧ Function.Bijective (layerProj T 0).mapE := by
  have hleftV : ∀ x, (layerZeroIso T).invHom.mapV ((layerProj T 0).mapV x) = x := fun x ↦ by
    have h := congrArg (fun f : (T.layerGraph 0).Hom _ ↦ f.mapV x) (layerZeroIso T).left_inv
    rw [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV] at h; exact h
  have hrightV : ∀ v, (layerProj T 0).mapV ((layerZeroIso T).invHom.mapV v) = v := fun v ↦ by
    have h := congrArg (fun f : T.base.Hom T.base ↦ f.mapV v) (layerZeroIso T).right_inv
    rw [SerreGraph.Hom.comp_mapV, SerreGraph.Hom.id_mapV] at h; exact h
  have hleftE : ∀ e, (layerZeroIso T).invHom.mapE ((layerProj T 0).mapE e) = e := fun e ↦ by
    have h := congrArg (fun f : (T.layerGraph 0).Hom _ ↦ f.mapE e) (layerZeroIso T).left_inv
    rw [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE] at h; exact h
  have hrightE : ∀ e, (layerProj T 0).mapE ((layerZeroIso T).invHom.mapE e) = e := fun e ↦ by
    have h := congrArg (fun f : T.base.Hom T.base ↦ f.mapE e) (layerZeroIso T).right_inv
    rw [SerreGraph.Hom.comp_mapE, SerreGraph.Hom.id_mapE] at h; exact h
  exact ⟨⟨fun x y h ↦ (hleftV x).symm.trans ((congrArg (layerZeroIso T).invHom.mapV h).trans
        (hleftV y)),
      fun v ↦ ⟨(layerZeroIso T).invHom.mapV v, hrightV v⟩⟩,
    ⟨fun e₁ e₂ h ↦ (hleftE e₁).symm.trans ((congrArg (layerZeroIso T).invHom.mapE h).trans
        (hleftE e₂)),
      fun e ↦ ⟨(layerZeroIso T).invHom.mapE e, hrightE e⟩⟩⟩

/-! ### 5. Concrete Intended-Domain Witnesses -/

section Witnesses

/-- Concrete two-vertex connected Serre graph (a single undirected edge between `true` and
`false`). -/
@[expose] def twoVertexGraph : SerreGraph where
  V := Bool
  E := Bool
  src := id
  rev := not
  rev_rev := Bool.not_not
  rev_ne := Bool.not_ne_self

instance instFintypeTwoVertexGraphV : Fintype twoVertexGraph.V := inferInstanceAs (Fintype Bool)
instance instFintypeTwoVertexGraphE : Fintype twoVertexGraph.E := inferInstanceAs (Fintype Bool)
instance instDecidableEqTwoVertexGraphV : DecidableEq twoVertexGraph.V :=
  inferInstanceAs (DecidableEq Bool)
instance instDecidableEqTwoVertexGraphE : DecidableEq twoVertexGraph.E :=
  inferInstanceAs (DecidableEq Bool)

theorem twoVertexGraph_connected : twoVertexGraph.Connected := by
  refine twoVertexGraph.connected_iff.mpr ⟨⟨true⟩,
    (twoVertexGraph.preconnected_iff).mpr fun a b ↦ ?_⟩
  cases a <;> cases b
  · exact ⟨Quiver.Path.nil⟩
  · exact ⟨Quiver.Path.nil.cons ⟨false, rfl, rfl⟩⟩
  · exact ⟨Quiver.Path.nil.cons ⟨true, rfl, rfl⟩⟩
  · exact ⟨Quiver.Path.nil⟩

/-- Concrete `ℤ_[p]`-valued voltage assignment on `twoVertexGraph`, assigning topological
generator `1` to `true` and `-1` to `false`. -/
noncomputable def twoVertexGeneratorVoltage (p : ℕ) [Fact p.Prime] :
    VoltageAssignment twoVertexGraph (Multiplicative ℤ_[p]) :=
  ⟨fun b : Bool ↦ if b then Multiplicative.ofAdd (1 : ℤ_[p]) else Multiplicative.ofAdd (-1 : ℤ_[p]),
    fun b : Bool ↦ by cases b <;> simp [twoVertexGraph]⟩

/-- Concrete branched `ℤ_p`-tower over `twoVertexGraph` with one totally ramified vertex (`true`)
and one unramified vertex (`false`). -/
@[expose] noncomputable def twoVertexBranchedTower (p : ℕ) [Fact p.Prime] : BranchedTower p where
  base := twoVertexGraph
  ramified := {true}
  inertiaLevel := fun _ ↦ 0
  voltage := twoVertexGeneratorVoltage p

instance instFintypeTwoVertexBranchedTowerBaseV (p : ℕ) [Fact p.Prime] :
    Fintype (twoVertexBranchedTower p).base.V := inferInstanceAs (Fintype Bool)
instance instFintypeTwoVertexBranchedTowerBaseE (p : ℕ) [Fact p.Prime] :
    Fintype (twoVertexBranchedTower p).base.E := inferInstanceAs (Fintype Bool)

private lemma twoVertexBranchedTower_false_not_mem (p : ℕ) [Fact p.Prime] :
    (false : (twoVertexBranchedTower p).base.V) ∉ (twoVertexBranchedTower p).ramified := by
  change (false : Bool) ∉ ({true} : Set Bool); simp

/-- Intended-domain witness at `p = 3`: the concrete branched `ℤ_3`-tower over `twoVertexGraph`
has one ramified vertex, one unramified vertex, nontrivial voltage, connected Galois covers at
every layer, `6` darts at layer `1`, and `Nat.card (JacobianGroup (T.layerGraph 1)) =
(T.layerGraph 1).toGraph.spanningTreeCount`. -/
theorem twoVertexBranchedTower_witness :
    (twoVertexBranchedTower 3).base.Connected ∧
      (twoVertexBranchedTower 3).IsTotallyRamified ∧
      (twoVertexBranchedTower 3).inertiaSubgroup true = ⊤ ∧
      (twoVertexBranchedTower 3).inertiaSubgroup false = ⊥ ∧
      (∀ n, IsBranchedGaloisCover (layerProj (twoVertexBranchedTower 3) n)
        (layerDeckAction (twoVertexBranchedTower 3) n)) ∧
      (∀ n, ((twoVertexBranchedTower 3).layerGraph n).Connected) ∧
      Fintype.card ((twoVertexBranchedTower 3).layerGraph 1).E = 6 ∧
      Nat.card (JacobianGroup ((twoVertexBranchedTower 3).layerGraph 1)) =
        ((twoVertexBranchedTower 3).layerGraph 1).toGraph.spanningTreeCount := by
  refine ⟨twoVertexGraph_connected, fun _ h ↦ by cases h; rfl,
    (twoVertexBranchedTower 3).inertiaSubgroup_eq_top_of_zero rfl rfl,
    (twoVertexBranchedTower 3).inertiaSubgroup_of_notMem (twoVertexBranchedTower_false_not_mem 3),
    fun n ↦ layerGraph_isBranchedGaloisCover (twoVertexBranchedTower 3) n,
    fun n ↦ layerGraph_connected (twoVertexBranchedTower 3)
      twoVertexGraph_connected ⟨true, rfl, rfl⟩ n,
    by rw [Fintype.card_eq_nat_card]
       change Nat.card (Bool × Multiplicative (ZMod (3 ^ 1))) = 6; simp,
    natCard_jacobianGroup_eq_spanningTreeCount ((twoVertexBranchedTower 3).layerGraph 1)
      (layerGraph_connected (twoVertexBranchedTower 3)
        twoVertexGraph_connected ⟨true, rfl, rfl⟩ 1)⟩

/-- When `T.ramified = ∅` and `T.base` has finitely many darts, `T.topGraph` is locally finite. -/
theorem locallyFinite_topGraph_of_ramified_eq_empty {p : ℕ} [Fact p.Prime]
    (T : BranchedTower p) [Finite T.base.E] (hR : T.ramified = ∅) :
    LocallyFinite T.topGraph where
  finite_incident v := by
    obtain ⟨u, q⟩ := v; obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (T.inertiaSubgroup u) q
    have hbot : T.inertiaSubgroup u = ⊥ := T.inertiaSubgroup_of_notMem (by simp [hR])
    refine (Set.finite_range fun d : {d : T.base.E // T.base.src d = u} ↦ (d.1, g)).subset ?_
    rintro ⟨d, x⟩ hd
    have hsrc : T.base.src d = u := congrArg Sigma.fst hd
    have hx_q : (x : Multiplicative ℤ_[p] ⧸ T.inertiaSubgroup u) = QuotientGroup.mk g := by
      have hheq := (Sigma.ext_iff.mp hd).2; subst hsrc; exact eq_of_heq hheq
    have hker : x⁻¹ * g ∈ T.inertiaSubgroup u := QuotientGroup.eq.mp hx_q
    rw [hbot, Subgroup.mem_bot, mul_eq_one_iff_inv_eq, inv_inv] at hker
    exact ⟨⟨d, hsrc⟩, Prod.ext rfl hker.symm⟩
end Witnesses
end BranchedTowers
end Papers.arxiv_2508_15677
