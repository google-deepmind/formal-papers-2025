module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Gorazd, "Embedding Higman-Thompson
   groups of unfolding trees into the Leavitt path algebras", arXiv:2504.01363,
   https://arxiv.org/abs/2504.01363. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2504_01363.HigmanThompson
public import Papers.arxiv_2504_01363.LeavittPathAlgebra

/-!
# Unitary elements of `L_R(G, r)` and orthogonal integer matrices

This module formalizes Lemmas 3 and 5 from Section 4 of Roman Gorazd, *Embedding
Higman-Thompson groups of unfolding trees into the Leavitt path algebras* (`arXiv:2504.01363v3`):

1. **Lemma 3 (`ch4-lem3`)**: Every Higman-Thompson representative `φ : S(B) → S(B')` defines a
   unitary element `∑ b ∈ B, φ(b) b* ∈ U(L_R(G, r))`, invariant under passing to equivalent
   representatives on sinkless graphs.
2. **Lemma 5 (`ch4-lem5`)**: Characterization of `U(L_ℤ(G, r))` via orthogonal integer matrices
   indexed by pairs of finite maximal bases (and the forward inclusion `⊇` over any commutative
   ring `R`), together with the canonical Higman-Thompson + sign decomposition
   `x = ∑ b ∈ B, κ_b φ(b) b*` (`κ_b ∈ {1, -1}`).

The group embedding `i : HT(T(G, r)) ↪* U(L_R(G, r))` (`ch4-lem6`) and diagonal unitary quotient
(`ch4-lem7`) are formalized in `Papers.«arxiv-2504.01363».DiagonalUnitaries`.

## Main declarations

* `repToAlgebra`, `repToUnitary`, `repToAlgebra_eq_of_equivRel`: Lemma 3 (`ch4-lem3`).
* `IsOrthogonalBasisMatrix`, `basisMatrixElement`, `basisMatrixElement_mem_unitary`,
  `exists_orthogonal_basisMatrix_of_mem_unitary`, `exists_rep_signs_of_mem_unitary`: Lemma 5
  (`ch4-lem5`).

## Source correspondence

* Section 4 (`arXiv:2504.01363v3`, lines 330–468): Lemmas 3 and 5.

## Formalization notes

* See `Papers/arxiv-2504.01363/README.md` (`## Formalization Notes`) for the standing no-sinks
  hypothesis ensuring every cofinite subspace is inescapable and contains a finite maximal basis.
-/

public section

namespace Papers.arxiv_2504_01363

universe u v w

open Quiver.RowFiniteLeavittPathAlgebra

/-! ### 1. Basis restriction of Higman-Thompson representatives and Lemma 3 (`ch4-lem3`) -/

section RepToUnitary

variable {V : Type u} [Quiver.{v} V] {r : V}

private theorem rootedPathPair_congr_left {R : Type w} [CommRing R]
    {p₁ p₂ : RootedPath V r} (hp : p₁ = p₂) {q : RootedPath V r}
    (h₁ : p₁.terminus = q.terminus) (h₂ : p₂.terminus = q.terminus) :
    rootedPathPair (R := R) p₁ (rootedPathOfTerminus h₁) =
      rootedPathPair p₂ (rootedPathOfTerminus h₂) := by
  subst hp
  rfl

private theorem star_rootedPathPair_rootedPathOfTerminus {R : Type w} [CommRing R]
    (p q : RootedPath V r) (hp : p.terminus = q.terminus) :
    star (rootedPathPair (R := R) p (rootedPathOfTerminus hp)) =
      rootedPathPair q (rootedPathOfTerminus hp.symm) := by
  rw [← rootedMonomial_of_eq hp, ← rootedMonomial_of_eq hp.symm, star_rootedMonomial]

private theorem rootedPathPair_rootedPathOfTerminus_mul_of_eq {R : Type w} [CommRing R]
    (p b : RootedPath V r) (hp : p.terminus = b.terminus)
    (q : Quiver.Path r b.terminus) :
    rootedPathPair (R := R) p (rootedPathOfTerminus hp) * rootedPathPair b q =
      rootedPathPair p (hp ▸ q) :=
  rootedPathPair_mul_rootedPathPair_of_eq p b hp q

private theorem rootedPathPair_rootedPathOfTerminus_mul_of_ne {R : Type w} [CommRing R]
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂)
    (p₁ : RootedPath V r) (hp₁ : p₁.terminus = b₁.terminus)
    (q₂ : Quiver.Path r b₂.terminus) :
    rootedPathPair (R := R) p₁ (rootedPathOfTerminus hp₁) * rootedPathPair b₂ q₂ = 0 :=
  rootedPathPair_mul_rootedPathPair_of_ne B hb₁ hb₂ hne p₁ hp₁ q₂

private theorem transport_rootedPathOfTerminus {p q s : RootedPath V r}
    (hpq : p.terminus = q.terminus) (hqs : q.terminus = s.terminus) :
    hpq ▸ rootedPathOfTerminus hqs = rootedPathOfTerminus (hpq.trans hqs) := by
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  rcases s with ⟨ws, ps⟩
  have hpq' : wp = wq := hpq
  have hqs' : wq = ws := hqs
  subst hpq' hqs'
  obtain rfl : hpq = rfl := Subsingleton.elim _ _
  obtain rfl : hqs = rfl := Subsingleton.elim _ _
  rfl

private theorem rootedPathPair_eq_rootedMonomial {R : Type w} [CommRing R]
    (p q : RootedPath V r) (h : q.terminus = p.terminus) :
    rootedPathPair (R := R) p (h ▸ q.2) = rootedMonomial (R := R) p q := by
  rw [rootedMonomial_of_eq h.symm]
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  have h' : wq = wp := h
  subst h'
  obtain rfl : h = rfl := Subsingleton.elim _ _
  rfl

/-- The element `∑ b ∈ B, φ(b) b*` in `RootedLeavittPathAlgebra R V r` associated to a
Higman-Thompson representative `φ : S(B) → S(B')`. -/
noncomputable def repToAlgebra (R : Type w) [CommRing R] (φ : HigmanThompsonRep V r) :
    RootedLeavittPathAlgebra R V r :=
  ∑ b : φ.domBasis.paths,
    rootedPathPair (R := R) (φ.applyBasis b) (rootedPathOfTerminus (φ.terminus_applyBasis b))

theorem repToAlgebra_def (R : Type w) [CommRing R] (φ : HigmanThompsonRep V r) :
    repToAlgebra R φ =
      ∑ b : φ.domBasis.paths,
        rootedPathPair (R := R) (φ.applyBasis b)
          (rootedPathOfTerminus (φ.terminus_applyBasis b)) := by
  rfl

@[simp]
theorem repToAlgebra_id (R : Type w) [CommRing R] [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) :
    repToAlgebra R (HigmanThompsonRep.id B) = 1 := by
  rw [← sum_rootedProj_eq_one R B, repToAlgebra_def, ← Finset.sum_coe_sort B.paths]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb : (HigmanThompsonRep.id B).applyBasis b = b.1 :=
    HigmanThompsonRep.id_applyBasis B b
  have h1 : rootedPathPair (R := R) ((HigmanThompsonRep.id B).applyBasis b)
      (rootedPathOfTerminus ((HigmanThompsonRep.id B).terminus_applyBasis b)) =
      rootedProj (R := R) b.1 := by
    refine (rootedPathPair_congr_left hb _ (rfl : b.1.terminus = b.1.terminus)).trans ?_
    rw [rootedPathOfTerminus_rfl]
    rfl
  exact h1

theorem star_repToAlgebra (R : Type w) [CommRing R] (φ : HigmanThompsonRep V r) :
    star (repToAlgebra R φ) = repToAlgebra R φ.symm := by
  rw [repToAlgebra_def, star_sum, repToAlgebra_def]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans
    (Equiv.sum_comp φ.bij (fun c : φ.codBasis.paths =>
      rootedPathPair (R := R) (φ.symm.applyBasis c)
        (rootedPathOfTerminus (φ.symm.terminus_applyBasis c))))
  rw [star_rootedPathPair_rootedPathOfTerminus]
  exact rootedPathPair_congr_left (φ.symm_applyBasis_bij b).symm _ _

theorem repToAlgebra_mul_star (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r) :
    repToAlgebra R φ * star (repToAlgebra R φ) = 1 := by
  classical
  rw [repToAlgebra_def, star_sum, Finset.sum_mul]
  have hterm : ∀ b₁ : φ.domBasis.paths,
      rootedPathPair (R := R) (φ.applyBasis b₁) (rootedPathOfTerminus (φ.terminus_applyBasis b₁)) *
        (∑ b₂ : φ.domBasis.paths,
          star (rootedPathPair (R := R) (φ.applyBasis b₂)
            (rootedPathOfTerminus (φ.terminus_applyBasis b₂)))) =
      rootedProj (R := R) (φ.applyBasis b₁) := by
    intro b₁
    rw [Finset.mul_sum, Finset.sum_eq_single b₁]
    · rw [star_rootedPathPair_rootedPathOfTerminus,
        rootedPathPair_rootedPathOfTerminus_mul_of_eq _ _ (φ.terminus_applyBasis b₁)]
      have hpot := transport_rootedPathOfTerminus
        (φ.terminus_applyBasis b₁) (φ.terminus_applyBasis b₁).symm
      rw [hpot, rootedPathOfTerminus_rfl]
      rfl
    · intro b₂ _ hne
      rw [star_rootedPathPair_rootedPathOfTerminus]
      have hne_dom : b₁.1 ≠ b₂.1 := fun h => hne (Subtype.ext h.symm)
      exact rootedPathPair_rootedPathOfTerminus_mul_of_ne φ.domBasis b₁.2 b₂.2 hne_dom
        (φ.applyBasis b₁) (φ.terminus_applyBasis b₁) _
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b₁))
  simp_rw [hterm]
  rw [← sum_rootedProj_eq_one R φ.codBasis,
    ← Finset.sum_coe_sort φ.codBasis.paths (fun c => rootedProj (R := R) c)]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans
    (Equiv.sum_comp φ.bij (fun c : φ.codBasis.paths => rootedProj (R := R) c.1))
  rw [φ.applyBasis_def]

theorem star_mul_repToAlgebra (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r) :
    star (repToAlgebra R φ) * repToAlgebra R φ = 1 := by
  have h := repToAlgebra_mul_star R φ.symm
  rwa [← star_repToAlgebra R φ, star_star] at h

/-- **Lemma 3 (`ch4-lem3`)**: For any Higman-Thompson representative `φ : S(B) → S(B')`, the
element `∑ b ∈ B, φ(b) b*` is unitary in `L_R(G, r)`. -/
noncomputable def repToUnitary (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r) :
    unitary (RootedLeavittPathAlgebra R V r) :=
  ⟨repToAlgebra R φ, star_mul_repToAlgebra R φ, repToAlgebra_mul_star R φ⟩

@[simp]
theorem repToUnitary_coe (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r) :
    ((repToUnitary R φ : unitary (RootedLeavittPathAlgebra R V r)) :
      RootedLeavittPathAlgebra R V r) = repToAlgebra R φ := by
  rfl

private theorem realPath_applyBasis_mul_vertex {R : Type w} [CommRing R]
    (φ : HigmanThompsonRep V r) (b : φ.domBasis.paths) :
    realPath (k := R) (φ.applyBasis b).2 * vertex b.1.terminus =
      realPath (k := R) (φ.applyBasis b).2 := by
  rw [← φ.terminus_applyBasis b]
  exact realPath_mul_vertex _

private theorem val_rootedPathPair_append_transport {R : Type w} [CommRing R]
    (b y : RootedPath V r) (ht : y.terminus = b.terminus) (ht' : b.terminus = y.terminus)
    {w : V} (s : Quiver.Path b.terminus w)
    (h' : (y.append (transportPath ht' s)).terminus = (b.append s).terminus) :
    (rootedPathPair (R := R) (y.append (transportPath ht' s))
      (rootedPathOfTerminus h')).1 =
      realPath (k := R) y.2 * (realPath s * ghostPath s) *
        ghostPath (rootedPathOfTerminus ht) := by
  have aux : ∀ (wy : V) (pb py : Quiver.Path r wy)
      (ht0 : RootedPath.terminus (V := V) (r := r) ⟨wy, py⟩ =
        RootedPath.terminus (V := V) (r := r) ⟨wy, pb⟩)
      (ht0' : RootedPath.terminus (V := V) (r := r) ⟨wy, pb⟩ =
        RootedPath.terminus (V := V) (r := r) ⟨wy, py⟩)
      (s0 : Quiver.Path wy w)
      (h0' : (RootedPath.append ⟨wy, py⟩ (transportPath ht0' s0)).terminus =
        (RootedPath.append ⟨wy, pb⟩ s0).terminus),
      (rootedPathPair (R := R) (RootedPath.append ⟨wy, py⟩ (transportPath ht0' s0))
        (rootedPathOfTerminus h0')).1 =
      realPath (k := R) py * (realPath s0 * ghostPath s0) *
        ghostPath (rootedPathOfTerminus ht0) := by
    intro wy pb py ht0 ht0' s0 h0'
    obtain rfl : ht0 = rfl := Subsingleton.elim _ _
    obtain rfl : ht0' = rfl := Subsingleton.elim _ _
    obtain rfl : h0' = rfl := Subsingleton.elim _ _
    change realPath (k := R) (py.comp s0) * ghostPath (pb.comp s0) =
      realPath (k := R) py * (realPath s0 * ghostPath s0) * ghostPath pb
    rw [realPath_comp, ghostPath_comp]
    simp only [mul_assoc]
  rcases b with ⟨wb, pb⟩
  rcases y with ⟨wy, py⟩
  have hwyb : wy = wb := ht
  subst hwyb
  exact aux wy pb py ht ht' s h'

private theorem sigma_suffixBasis_ext {B C : MaximalBasis V r}
    (hC : ∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c)
    {b₁ b₂ : B.paths} (hb : b₁ = b₂)
    {s₁ : (C.suffixBasis b₁.1 (hC b₁.1 b₁.2)).paths}
    {s₂ : (C.suffixBasis b₂.1 (hC b₂.1 b₂.2)).paths}
    (happ : b₁.1.append s₁.1.2 = b₂.1.append s₂.1.2) :
    (⟨b₁, s₁⟩ : Σ b : B.paths, (C.suffixBasis b.1 (hC b.1 b.2)).paths) = ⟨b₂, s₂⟩ := by
  subst hb
  congr 1
  apply Subtype.ext
  rcases s₁ with ⟨⟨ws₁, ps₁⟩, hs₁⟩
  rcases s₂ with ⟨⟨ws₂, ps₂⟩, hs₂⟩
  have hw : ws₁ = ws₂ := congrArg RootedPath.terminus happ
  subst hw
  have hps : ps₁ = ps₂ := (RootedPath.append_inj_right b₁.1).1 happ
  subst hps
  rfl

theorem repToAlgebra_restrictDom (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] (φ : HigmanThompsonRep V r)
    (C : MaximalBasis V r) (hC : ∀ b ∈ φ.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    repToAlgebra R (φ.restrictDom C hC) = repToAlgebra R φ := by
  classical
  have hC_sub := HigmanThompsonRep.subset_generatedSubspace_of_refines hC
  have hpart : ∀ c : C.paths, ∃ (b : φ.domBasis.paths)
      (s : (C.suffixBasis b.1 (hC b.1 b.2)).paths), c.1 = b.1.append s.1.2 := by
    intro c
    let b : φ.domBasis.paths := ⟨φ.domBasis.prefixOf (hC_sub c.2), φ.domBasis.prefixOf_mem _⟩
    obtain ⟨s, hs⟩ := (φ.domBasis.prefixOf_le (hC_sub c.2)).exists_append
    have hsmem : (⟨c.1.terminus, s⟩ : RootedPath V b.1.terminus) ∈
        (C.suffixBasis b.1 (hC b.1 b.2)).paths :=
      (C.mem_suffixBasis_iff b.1 (hC b.1 b.2) ⟨c.1.terminus, s⟩).2 (hs ▸ c.2)
    exact ⟨b, ⟨⟨c.1.terminus, s⟩, hsmem⟩, hs⟩
  rw [repToAlgebra_def, repToAlgebra_def]
  have hsum_c :
      (∑ x : (φ.restrictDom C hC).domBasis.paths,
        rootedPathPair (R := R) ((φ.restrictDom C hC).applyBasis x)
          (rootedPathOfTerminus ((φ.restrictDom C hC).terminus_applyBasis x))) =
      ∑ c : C.paths,
        rootedPathPair (R := R) (φ.applyPath (hC_sub c.2))
          (rootedPathOfTerminus (φ.terminus_applyPath (hC_sub c.2))) := by
    refine Finset.sum_congr rfl fun c _ => ?_
    exact rootedPathPair_congr_left (φ.restrictDom_applyBasis C hC c) _ _
  rw [hsum_c]
  have hsum_b :
      ∑ b : φ.domBasis.paths,
        rootedPathPair (R := R) (φ.applyBasis b) (rootedPathOfTerminus (φ.terminus_applyBasis b)) =
      ∑ b : φ.domBasis.paths,
        ∑ s : (C.suffixBasis b.1 (hC b.1 b.2)).paths,
          rootedPathPair (R := R)
            ((φ.applyBasis b).append (transportPath (φ.terminus_eq b) s.1.2))
            (rootedPathOfTerminus (n := b.1.append s.1.2) (by simp)) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    apply Subtype.ext
    have h1 := congrArg
      (fun a : RootedLeavittPathAlgebra R V b.1.terminus =>
        realPath (k := R) (φ.applyBasis b).2 * a.1 *
          ghostPath (rootedPathOfTerminus (φ.terminus_applyBasis b)))
      (sum_rootedProj_eq_one R (C.suffixBasis b.1 (hC b.1 b.2)))
    rw [RootedLeavittPathAlgebra.val_one, realPath_applyBasis_mul_vertex,
      RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_coe_sort ((C.suffixBasis b.1 (hC b.1 b.2)).paths)
        (fun s => realPath (k := R) (φ.applyBasis b).2 *
          (rootedProj (R := R) s).1 * ghostPath (rootedPathOfTerminus (φ.terminus_applyBasis b)))]
      at h1
    rw [val_rootedPathPair, ← h1, RootedLeavittPathAlgebra.val_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [val_rootedProj]
    exact (val_rootedPathPair_append_transport b.1 (φ.applyBasis b)
      (φ.terminus_applyBasis b) (φ.terminus_eq b) s.1.2 _).symm
  rw [hsum_b]
  have hsig :
      (∑ bs : (Σ b : φ.domBasis.paths, (C.suffixBasis b.1 (hC b.1 b.2)).paths),
        rootedPathPair (R := R)
          ((φ.applyBasis bs.1).append (transportPath (φ.terminus_eq bs.1) bs.2.1.2))
          (rootedPathOfTerminus (n := bs.1.1.append bs.2.1.2) (by simp))) =
      ∑ b : φ.domBasis.paths,
        ∑ s : (C.suffixBasis b.1 (hC b.1 b.2)).paths,
          rootedPathPair (R := R)
            ((φ.applyBasis b).append (transportPath (φ.terminus_eq b) s.1.2))
            (rootedPathOfTerminus (n := b.1.append s.1.2) (by simp)) :=
    Fintype.sum_sigma _
  rw [← hsig]
  symm
  refine Finset.sum_nbij'
    (fun bs =>
      ⟨bs.1.1.append bs.2.1.2,
        (C.mem_suffixBasis_iff bs.1.1 (hC bs.1.1 bs.1.2) bs.2.1).1 bs.2.2⟩)
    (fun c =>
      (⟨(hpart c).choose, (hpart c).choose_spec.choose⟩ :
        Σ b : φ.domBasis.paths, (C.suffixBasis b.1 (hC b.1 b.2)).paths))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨b, s⟩ _ => by
      let c₀ : C.paths := ⟨b.1.append s.1.2,
        (C.mem_suffixBasis_iff b.1 (hC b.1 b.2) s.1).1 s.2⟩
      have hspec := (hpart c₀).choose_spec.choose_spec
      have hb_eq : (hpart c₀).choose = b := by
        apply Subtype.ext
        refine φ.domBasis.independent.eq_of_le (hpart c₀).choose.2 b.2 ?_
        have hle1 : (hpart c₀).choose.1 ≼ₚ b.1.append s.1.2 := by
          have h0 := IsPrefix.append_right (hpart c₀).choose.1 (hpart c₀).choose_spec.choose.1.2
          rw [← hspec] at h0
          exact h0
        have hle2 : b.1 ≼ₚ b.1.append s.1.2 := IsPrefix.append_right _ _
        rcases IsPrefix.totality hle1 hle2 with h12 | h21
        · exact h12
        · exact (φ.domBasis.independent.eq_of_le b.2 (hpart c₀).choose.2 h21) ▸ IsPrefix.refl _
      exact sigma_suffixBasis_ext hC hb_eq hspec.symm)
    (fun c _ => Subtype.ext (hpart c).choose_spec.choose_spec.symm)
    (fun ⟨b, s⟩ _ => by
      have hc_mem := (C.mem_suffixBasis_iff b.1 (hC b.1 b.2) s.1).1 s.2
      exact rootedPathPair_congr_left
        (φ.applyPath_append_of_eq b s.1.2 (hC_sub hc_mem) rfl).symm _ _)

/-- On a sinkless graph, any finite maximal basis `B` can be refined so that every basis path
has length at least `n`. -/
theorem MaximalBasis.exists_refining_le_length
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (n : ℕ) :
    ∃ C : MaximalBasis V r,
      (∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c) ∧ ∀ c ∈ C.paths, n ≤ c.length := by
  classical
  induction n with
  | zero => exact ⟨B, fun b hb => ⟨b, hb, IsPrefix.refl b⟩, fun _ _ => Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨C₀, hBC₀, hlen₀⟩ := ih
    suffices hstep : ∀ (k : ℕ) (C : MaximalBasis V r),
        (∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c) →
        (∀ c ∈ C.paths, n ≤ c.length) →
        (C.paths.filter (fun c => c.length ≤ n)).card = k →
        ∃ C' : MaximalBasis V r,
          (∀ b ∈ B.paths, ∃ c ∈ C'.paths, b ≼ₚ c) ∧ ∀ c ∈ C'.paths, n + 1 ≤ c.length from
      hstep _ C₀ hBC₀ hlen₀ rfl
    intro k
    induction k with
    | zero =>
      intro C hBC hlen hk
      refine ⟨C, hBC, fun c hc => ?_⟩
      have hnot : c ∉ C.paths.filter (fun c => c.length ≤ n) := by
        rw [Finset.card_eq_zero.1 hk]
        exact Finset.notMem_empty c
      rw [Finset.mem_filter] at hnot
      have : ¬ c.length ≤ n := fun h => hnot ⟨hc, h⟩
      omega
    | succ k ihk =>
      intro C hBC hlen hk
      have hne_filt : (C.paths.filter (fun c => c.length ≤ n)).Nonempty :=
        Finset.card_pos.1 (by omega)
      obtain ⟨c₀, hc₀f⟩ := hne_filt
      rw [Finset.mem_filter] at hc₀f
      let _ : ∀ v : V, Fintype (Σ w : V, v ⟶ w) := fun v => Fintype.ofFinite _
      let C₁ := C.simpleExpand c₀ hc₀f.1 inferInstance
      have hBC₁ : ∀ b ∈ B.paths, ∃ c ∈ C₁.paths, b ≼ₚ c := by
        intro b hb
        obtain ⟨c, hcC, hbc⟩ := hBC b hb
        by_cases hcc₀ : c = c₀
        · subst hcc₀
          obtain ⟨⟨w, e⟩⟩ := (inferInstance : Nonempty (Σ w : V, c.terminus ⟶ w))
          refine ⟨c.appendEdge e, ?_, hbc.trans (IsPrefix.appendEdge_right c e)⟩
          exact (MaximalBasis.mem_paths_simpleExpand_iff C c hc₀f.1 inferInstance _).2
            (Or.inr ⟨w, e, rfl⟩)
        · exact ⟨c, (MaximalBasis.mem_paths_simpleExpand_iff C c₀ hc₀f.1 inferInstance c).2
            (Or.inl ⟨hcc₀, hcC⟩), hbc⟩
      have hlen₁ : ∀ c ∈ C₁.paths, n ≤ c.length := by
        intro c hc
        rcases (MaximalBasis.mem_paths_simpleExpand_iff C c₀ hc₀f.1 inferInstance c).1 hc with
          ⟨_, hcC⟩ | ⟨w, e, rfl⟩
        · exact hlen c hcC
        · have := hlen c₀ hc₀f.1
          simp only [RootedPath.length_appendEdge]
          omega
      have hfilt_eq : C₁.paths.filter (fun c => c.length ≤ n) =
          (C.paths.filter (fun c => c.length ≤ n)).erase c₀ := by
        ext c
        simp only [Finset.mem_filter, Finset.mem_erase, C₁,
          MaximalBasis.mem_paths_simpleExpand_iff]
        constructor
        · rintro ⟨⟨hne, hcC⟩ | ⟨w, e, rfl⟩, hcle⟩
          · exact ⟨hne, hcC, hcle⟩
          · exfalso
            have := hlen c₀ hc₀f.1
            simp only [RootedPath.length_appendEdge] at hcle
            omega
        · rintro ⟨hne, hcC, hcle⟩
          exact ⟨Or.inl ⟨hne, hcC⟩, hcle⟩
      have hk₁ : (C₁.paths.filter (fun c => c.length ≤ n)).card = k := by
        rw [hfilt_eq, Finset.card_erase_of_mem (Finset.mem_filter.2 hc₀f), hk]
        omega
      exact ihk C₁ hBC₁ hlen₁ hk₁

theorem repToAlgebra_eq_of_equivRel (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    {φ ψ : HigmanThompsonRep V r}
    (heq : AlmostAutRep.EquivRel φ.toAlmostAutRep ψ.toAlmostAutRep) :
    repToAlgebra R φ = repToAlgebra R ψ := by
  classical
  obtain ⟨C, hC₁, hC₂⟩ := MaximalBasis.exists_common_refinement φ.domBasis ψ.domBasis
  rw [AlmostAutRep.equivRel_iff] at heq
  rcases heq with ⟨D, hD_cof, _, _, hD_agree⟩
  let F : Finset (RootedPath V r) := hD_cof.compl_finite.toFinset
  obtain ⟨C', hCC', hlenC'⟩ := C.exists_refining_le_length (F.sup RootedPath.length + 1)
  have hC'₁ : ∀ b ∈ φ.domBasis.paths, ∃ c' ∈ C'.paths, b ≼ₚ c' := by
    intro b hb
    obtain ⟨c, hcC, hbc⟩ := hC₁ b hb
    obtain ⟨c', hc'C', hcc'⟩ := hCC' c hcC
    exact ⟨c', hc'C', hbc.trans hcc'⟩
  have hC'₂ : ∀ b ∈ ψ.domBasis.paths, ∃ c' ∈ C'.paths, b ≼ₚ c' := by
    intro b hb
    obtain ⟨c, hcC, hbc⟩ := hC₂ b hb
    obtain ⟨c', hc'C', hcc'⟩ := hCC' c hcC
    exact ⟨c', hc'C', hbc.trans hcc'⟩
  have hC'_in_D : ∀ c' ∈ C'.paths, c' ∈ D := by
    intro c' hc'
    by_contra hnotD
    have hc'F : c' ∈ F := hD_cof.compl_finite.mem_toFinset.2 hnotD
    have hle : c'.length ≤ F.sup RootedPath.length := Finset.le_sup (f := RootedPath.length) hc'F
    have hge := hlenC' c' hc'
    omega
  rw [← repToAlgebra_restrictDom R φ C' hC'₁, ← repToAlgebra_restrictDom R ψ C' hC'₂]
  have hsum_eq (χ : HigmanThompsonRep V r)
      (hC' : ∀ b ∈ χ.domBasis.paths, ∃ c' ∈ C'.paths, b ≼ₚ c') :
      repToAlgebra R (χ.restrictDom C' hC') =
        ∑ c' : C'.paths,
          rootedPathPair (R := R)
            (χ.applyPath (HigmanThompsonRep.subset_generatedSubspace_of_refines hC' c'.2))
            (rootedPathOfTerminus (χ.terminus_applyPath _)) := by
    rw [repToAlgebra_def]
    refine Finset.sum_congr rfl fun c' _ => ?_
    exact rootedPathPair_congr_left (χ.restrictDom_applyBasis C' hC' c') _ _
  rw [hsum_eq φ hC'₁, hsum_eq ψ hC'₂]
  refine Finset.sum_congr rfl fun c' _ => ?_
  have hc'D : c'.1 ∈ D := hC'_in_D c'.1 c'.2
  have hag := hD_agree ⟨c'.1, hc'D⟩
  rw [HigmanThompsonRep.toAlmostAutRep_toEquiv_apply,
    HigmanThompsonRep.toAlmostAutRep_toEquiv_apply] at hag
  exact rootedPathPair_congr_left hag _ _

theorem repToUnitary_eq_of_equivRel (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    {φ ψ : HigmanThompsonRep V r}
    (heq : AlmostAutRep.EquivRel φ.toAlmostAutRep ψ.toAlmostAutRep) :
    repToUnitary R φ = repToUnitary R ψ :=
  Subtype.ext (repToAlgebra_eq_of_equivRel R heq)

end RepToUnitary

/-! ### 2. Orthogonal matrix characterization of `U(L_ℤ(G, r))` (`ch4-lem5`) -/

section OrthogonalMatrices

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- An orthogonal matrix over `R` indexed by two finite maximal bases `B` and `B'` whose
off-terminus entries vanish (`T(b) ≠ T(b') → K b b' = 0`). -/
structure IsOrthogonalBasisMatrix {R : Type w} [CommRing R]
    (B B' : MaximalBasis V r) (K : B.paths → B'.paths → R) : Prop where
  /-- Entries vanish whenever the endpoints of `b` and `b'` differ. -/
  terminus_eq : ∀ (b : B.paths) (b' : B'.paths), b.1.terminus ≠ b'.1.terminus → K b b' = 0
  /-- Rows are orthonormal (`K Kᵀ = I`). -/
  row_orthonormal : ∀ b₁ b₂ : B.paths,
    ∑ b' : B'.paths, K b₁ b' * K b₂ b' = @ite _ (b₁ = b₂) (Classical.propDecidable _) 1 0
  /-- Columns are orthonormal (`Kᵀ K = I`). -/
  col_orthonormal : ∀ b'₁ b'₂ : B'.paths,
    ∑ b : B.paths, K b b'₁ * K b b'₂ = @ite _ (b'₁ = b'₂) (Classical.propDecidable _) 1 0

theorem IsOrthogonalBasisMatrix.transpose {R : Type w} [CommRing R]
    {B B' : MaximalBasis V r} {K : B.paths → B'.paths → R}
    (hK : IsOrthogonalBasisMatrix B B' K) :
    IsOrthogonalBasisMatrix B' B (fun b' b => K b b') where
  terminus_eq b' b h := hK.terminus_eq b b' h.symm
  row_orthonormal := hK.col_orthonormal
  col_orthonormal := hK.row_orthonormal

/-- The matrix-like element `∑ b ∈ B, ∑ b' ∈ B', K b b' • b (b')*` in `L_R(G, r)`. -/
noncomputable def basisMatrixElement (R : Type w) [CommRing R]
    (B B' : MaximalBasis V r) (K : B.paths → B'.paths → R) :
    RootedLeavittPathAlgebra R V r :=
  ∑ b : B.paths, ∑ b' : B'.paths, K b b' • rootedMonomial (R := R) b.1 b'.1

theorem basisMatrixElement_def (R : Type w) [CommRing R]
    (B B' : MaximalBasis V r) (K : B.paths → B'.paths → R) :
    basisMatrixElement R B B' K =
      ∑ b : B.paths, ∑ b' : B'.paths, K b b' • rootedMonomial (R := R) b.1 b'.1 := by
  rfl

theorem star_basisMatrixElement (R : Type w) [CommRing R]
    (B B' : MaximalBasis V r) (K : B.paths → B'.paths → R) :
    star (basisMatrixElement R B B' K) = basisMatrixElement R B' B (fun b' b => K b b') := by
  apply Subtype.ext
  rw [RootedLeavittPathAlgebra.val_star, basisMatrixElement_def, basisMatrixElement_def]
  simp_rw [RootedLeavittPathAlgebra.val_sum, map_sum, RootedLeavittPathAlgebra.val_smul, map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1
  by_cases ht : b.1.terminus = b'.1.terminus
  · rw [val_rootedMonomial_of_eq ht, val_rootedMonomial_of_eq ht.symm]
    rcases b with ⟨⟨wb, pb⟩, hbB⟩
    rcases b' with ⟨⟨wb', pb'⟩, hb'B⟩
    rw [RootedPath.terminus_mk, RootedPath.terminus_mk] at ht
    subst ht
    simp [rootedPathOfTerminus_mk, invol_mul, invol_ghostPath, invol_realPath]
  · rw [val_rootedMonomial_of_ne ht, val_rootedMonomial_of_ne (Ne.symm ht), map_zero]

/-- **Lemma 5 (`ch4-lem5`, forward inclusion `⊇`)**: Over any commutative ring `R`, every
orthogonal matrix indexed by finite maximal bases `B, B'` defines a unitary element of
`L_R(G, r)`. -/
theorem basisMatrixElement_mul_star (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B B' : MaximalBasis V r) (K : B.paths → B'.paths → R)
    (hK : IsOrthogonalBasisMatrix B B' K) :
    basisMatrixElement R B B' K * star (basisMatrixElement R B B' K) = 1 := by
  classical
  rw [star_basisMatrixElement, basisMatrixElement_def, basisMatrixElement_def, Finset.sum_mul]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hprod : ∀ (b₁ : B.paths) (b'₁ : B'.paths) (b'₂ : B'.paths) (b₂ : B.paths),
      (K b₁ b'₁ • rootedMonomial (R := R) b₁.1 b'₁.1) *
        (K b₂ b'₂ • rootedMonomial (R := R) b'₂.1 b₂.1) =
      if b'₁ = b'₂ then (K b₁ b'₁ * K b₂ b'₁) • rootedMonomial (R := R) b₁.1 b₂.1 else 0 := by
    intro b₁ b'₁ b'₂ b₂
    by_cases ht₁ : b₁.1.terminus = b'₁.1.terminus
    · by_cases ht₂ : b₂.1.terminus = b'₂.1.terminus
      · rw [rootedMonomial_of_eq ht₁, rootedMonomial_of_eq ht₂.symm]
        by_cases hb' : b'₁ = b'₂
        · subst hb'
          rw [ite_eq_left rfl, rootedMonomial_of_eq (ht₁.trans ht₂.symm), smul_mul_smul_comm]
          congr 1
          rw [rootedPathPair_rootedPathOfTerminus_mul_of_eq b₁.1 b'₁.1 ht₁
            (rootedPathOfTerminus ht₂.symm)]
          exact congrArg (rootedPathPair (R := R) b₁.1)
            (transport_rootedPathOfTerminus ht₁ ht₂.symm)
        · rw [ite_eq_right hb', smul_mul_smul_comm]
          have hne : b'₁.1 ≠ b'₂.1 := fun h => hb' (Subtype.ext h)
          rw [rootedPathPair_rootedPathOfTerminus_mul_of_ne B' b'₁.2 b'₂.2 hne b₁.1 ht₁
            (rootedPathOfTerminus ht₂.symm), smul_zero]
      · rw [hK.terminus_eq b₂ b'₂ ht₂, zero_smul, mul_zero]
        split_ifs with hb'
        · subst hb'
          rw [hK.terminus_eq b₂ b'₁ ht₂, mul_zero, zero_smul]
        · rfl
    · rw [hK.terminus_eq b₁ b'₁ ht₁, zero_smul, zero_mul]
      split_ifs with hb'
      · rw [zero_mul, zero_smul]
      · rfl
  simp_rw [hprod]
  calc
    ∑ b₁ : B.paths, ∑ b'₁ : B'.paths, ∑ b'₂ : B'.paths, ∑ b₂ : B.paths,
        (if b'₁ = b'₂ then (K b₁ b'₁ * K b₂ b'₁) • rootedMonomial (R := R) b₁.1 b₂.1 else 0)
      = ∑ b₁ : B.paths, ∑ b₂ : B.paths,
          (∑ b'₁ : B'.paths, K b₁ b'₁ * K b₂ b'₁) • rootedMonomial (R := R) b₁.1 b₂.1 := by
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        have hcol : ∀ b'₁ : B'.paths,
            (∑ b'₂ : B'.paths, ∑ b₂ : B.paths,
              if b'₁ = b'₂ then (K b₁ b'₁ * K b₂ b'₁) • rootedMonomial (R := R) b₁.1 b₂.1
              else 0) =
            ∑ b₂ : B.paths, (K b₁ b'₁ * K b₂ b'₁) • rootedMonomial (R := R) b₁.1 b₂.1 := by
          intro b'₁
          rw [Finset.sum_eq_single b'₁]
          · simp only [↓reduceIte]
          · intro b'₂ _ hne
            exact Finset.sum_eq_zero fun b₂ _ => ite_eq_right hne.symm
          · intro hnot; exact False.elim (hnot (Finset.mem_univ b'₁))
        simp_rw [hcol]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_smul]
    _ = ∑ b₁ : B.paths, ∑ b₂ : B.paths,
          (if b₁ = b₂ then (1 : R) else 0) • rootedMonomial (R := R) b₁.1 b₂.1 := by
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        have hrow := hK.row_orthonormal b₁ b₂
        rw [Subsingleton.elim (Classical.propDecidable (b₁ = b₂))
          (inferInstance : Decidable (b₁ = b₂))] at hrow
        rw [hrow]
    _ = ∑ b₁ : B.paths, rootedProj (R := R) b₁.1 := by
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · rw [ite_eq_left rfl, one_smul, rootedMonomial_self]
        · intro b₂ _ hne
          rw [ite_eq_right hne.symm, zero_smul]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ b₁))
    _ = 1 := by
        rw [Finset.sum_coe_sort B.paths (fun b => rootedProj (R := R) b)]
        exact sum_rootedProj_eq_one R B

theorem basisMatrixElement_mem_unitary (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B B' : MaximalBasis V r) (K : B.paths → B'.paths → R)
    (hK : IsOrthogonalBasisMatrix B B' K) :
    basisMatrixElement R B B' K ∈ unitary (RootedLeavittPathAlgebra R V r) := by
  rw [Unitary.mem_iff]
  refine ⟨?_, basisMatrixElement_mul_star R B B' K hK⟩
  rw [star_basisMatrixElement]
  have h := basisMatrixElement_mul_star R B' B (fun b' b => K b b') hK.transpose
  rwa [star_basisMatrixElement] at h

/-- **Lemma 5 (`ch4-lem5`, reverse inclusion `⊆` over `ℤ`)** and canonical Higman-Thompson +
sign decomposition: every unitary element `x ∈ U(L_ℤ(G, r))` is represented as
`∑ b ∈ B, κ_b • φ(b) b*` for a Higman-Thompson representative `φ : S(B) → S(B')` and signs
`κ_b ∈ {1, -1}`. -/
theorem exists_rep_signs_of_mem_unitary
    [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    ∃ (φ : HigmanThompsonRep V r) (κ : φ.domBasis.paths → ({1, -1} : Set ℤ)),
      (x : RootedLeavittPathAlgebra ℤ V r) =
        ∑ b : φ.domBasis.paths,
          (κ b).1 • rootedPathPair (R := ℤ) (φ.applyBasis b) (φ.terminus_eq b ▸ b.1.2) := by
  classical
  obtain ⟨n₀, k₀, m₀, q₀, hx_eq_c₀⟩ :=
    exists_finset_rootedPathPair_eq (x : RootedLeavittPathAlgebra ℤ V r)
  let S₀ : Finset (RootedPath V r) := Finset.univ.image m₀
  obtain ⟨B, hBS₀⟩ := MaximalBasis.exists_refining S₀
  have href_B : ∀ i ∈ (Finset.univ : Finset (Fin n₀)), ∃ b ∈ B.paths, m₀ i ≼ₚ b :=
    fun i _ => hBS₀ (m₀ i) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  have hx_span_B := mem_span_rootedPathPair_left_of_refines ℤ Finset.univ k₀ m₀ q₀ B href_B
  rw [← hx_eq_c₀, Finsupp.mem_span_range_iff_exists_finsupp] at hx_span_B
  obtain ⟨c₁, hc₁⟩ := hx_span_B
  let M : Finset (RootedPath V r) :=
    (c₁.support.image (fun z => (⟨z.1.1.terminus, z.2⟩ : RootedPath V r))).filter
      (fun m => ∃ b : B.paths, ∃ h : b.1.terminus = m.terminus,
        c₁ ⟨b, rootedPathOfTerminus h⟩ ≠ 0)
  let k : B.paths → RootedPath V r → ℤ := fun b m =>
    if h : b.1.terminus = m.terminus then c₁ ⟨b, rootedPathOfTerminus h⟩ else 0
  have hx_eq : (x : RootedLeavittPathAlgebra ℤ V r) =
      ∑ b : B.paths, ∑ m ∈ M, k b m • rootedMonomial (R := ℤ) b.1 m := by
    rw [← hc₁, Finsupp.sum]
    have hrewrite :
        ∑ z ∈ c₁.support, c₁ z • rootedPathPair (R := ℤ) z.1.1 z.2 =
        ∑ b : B.paths, ∑ m ∈ M, k b m • rootedMonomial (R := ℤ) b.1 m := by
      have hpot_pair : ∀ (b : B.paths) (pz : Quiver.Path r b.1.terminus)
          (ht : b.1.terminus = RootedPath.terminus ⟨b.1.terminus, pz⟩),
          rootedPathOfTerminus ht = pz := by
        intro ⟨⟨wb, pb⟩, _⟩ pz ht
        exact rootedPathOfTerminus_mk pb pz ht
      have h1 : ∀ z ∈ c₁.support,
          c₁ z • rootedPathPair (R := ℤ) z.1.1 z.2 =
          k z.1 ⟨z.1.1.terminus, z.2⟩ • rootedMonomial (R := ℤ) z.1.1 ⟨z.1.1.terminus, z.2⟩ := by
        intro ⟨b, pz⟩ _
        have ht : b.1.terminus = RootedPath.terminus ⟨b.1.terminus, pz⟩ := rfl
        have hpot : rootedPathOfTerminus ht = pz := hpot_pair b pz ht
        dsimp only [k]
        rw [dite_eq_left ht, rootedMonomial_of_eq ht, hpot]
      rw [Finset.sum_congr rfl h1]
      -- Reindex c₁.support into B.paths × M
      have hpair : ∀ (b : B.paths) (m : RootedPath V r),
          k b m • rootedMonomial (R := ℤ) b.1 m =
          if h : b.1.terminus = m.terminus then
            if ⟨b, rootedPathOfTerminus h⟩ ∈ c₁.support then
              c₁ ⟨b, rootedPathOfTerminus h⟩ •
                rootedPathPair (R := ℤ) b.1 (rootedPathOfTerminus h)
            else 0
          else 0 := by
        intro b m
        dsimp only [k]
        by_cases h : b.1.terminus = m.terminus
        · rw [dite_eq_left h, dite_eq_left h, rootedMonomial_of_eq h]
          split_ifs with hmem
          · rfl
          · rw [Finsupp.notMem_support_iff.1 hmem, zero_smul]
        · rw [dite_eq_right h, dite_eq_right h, rootedMonomial_of_ne h, zero_smul]
      simp_rw [hpair]
      rw [← Finset.sum_product']
      let S : Finset (B.paths × RootedPath V r) :=
        (Finset.univ ×ˢ M).filter (fun bm =>
          ∃ h : bm.1.1.terminus = bm.2.terminus, ⟨bm.1, rootedPathOfTerminus h⟩ ∈ c₁.support)
      have hsub_S : S ⊆ Finset.univ ×ˢ M := Finset.filter_subset _ _
      rw [← Finset.sum_subset hsub_S (fun bm hbm hnot => by
        by_cases h : bm.1.1.terminus = bm.2.terminus
        · rw [dite_eq_left h]
          split_ifs with hmem
          · exact False.elim (hnot (Finset.mem_filter.2 ⟨hbm, ⟨h, hmem⟩⟩))
          · rfl
        · rw [dite_eq_right h])]
      refine Finset.sum_nbij'
        (fun z => ((z.1, ⟨z.1.1.terminus, z.2⟩) : B.paths × RootedPath V r))
        (fun bm => if h : bm.1.1.terminus = bm.2.terminus then
          ⟨bm.1, rootedPathOfTerminus h⟩ else ⟨bm.1, bm.1.1.path⟩)
        (fun z hz => Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hz,
            ⟨z.1, rfl, Finsupp.mem_support_iff.1 hz⟩⟩⟩, ⟨rfl, hz⟩⟩)
        (fun bm hbm => by
          obtain ⟨h, hmem⟩ := (Finset.mem_filter.1 hbm).2
          rw [dite_eq_left h]
          exact hmem)
        (fun z _ => by
          rcases z with ⟨b, pz⟩
          have ht : b.1.terminus = RootedPath.terminus ⟨b.1.terminus, pz⟩ := rfl
          have hpot : rootedPathOfTerminus ht = pz := hpot_pair b pz ht
          dsimp only
          rw [dite_eq_left ht, hpot])
        (fun bm hbm => by
          obtain ⟨h, _⟩ := (Finset.mem_filter.1 hbm).2
          rcases bm with ⟨b, m⟩
          dsimp only at h ⊢
          rw [dite_eq_left h]
          rcases b with ⟨⟨wb, pb⟩, hbB⟩
          rcases m with ⟨wm, pm⟩
          have hw : wb = wm := h
          subst hw
          have hpot : rootedPathOfTerminus h = pm := rootedPathOfTerminus_mk pb pm h
          rw [hpot]
          rfl)
        (fun z _ => by
          rcases z with ⟨b, pz⟩
          dsimp only)
    exact hrewrite
  have hk_term : ∀ (b : B.paths) (m : RootedPath V r), b.1.terminus ≠ m.terminus → k b m = 0 :=
    fun b m h => dite_eq_right h
  have hk_M : ∀ m ∈ M, ∃ b : B.paths, k b m ≠ 0 := by
    intro m hm
    obtain ⟨b, h, hc⟩ := (Finset.mem_filter.1 hm).2
    exact ⟨b, by dsimp only [k]; rw [dite_eq_left h]; exact hc⟩
  have hortho_row : ∀ b₁ b₂ : B.paths,
      ∑ m ∈ M, k b₁ m * k b₂ m = if b₁ = b₂ then 1 else 0 := by
    intro b₁ b₂
    have hpot_ghost : ∀ (b : B.paths) (m : RootedPath V r) (h : b.1.terminus = m.terminus),
        ghostPath (k := ℤ) (rootedPathOfTerminus h) = ghostPath m.2 := by
      intro b m h
      rcases b with ⟨⟨wb, pb⟩, hbB⟩
      rcases m with ⟨wm, pm⟩
      have hw : wb = wm := h
      subst hw
      obtain rfl : h = rfl := Subsingleton.elim _ _
      rfl
    have hbasis_orth : ∀ c₁ c₂ : B.paths, c₁ ≠ c₂ →
        ghostPath (k := ℤ) c₁.1.2 * realPath c₂.1.2 = 0 := by
      intro c₁ c₂ hne
      rcases c₁ with ⟨⟨w₁, p₁⟩, h1⟩
      rcases c₂ with ⟨⟨w₂, p₂⟩, h2⟩
      rcases ghostPath_mul_realPath_trichotomy (k := ℤ) p₁ p₂ with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
      · exact False.elim
          (hne (Subtype.ext (B.independent.eq_of_le h1 h2 ((IsPrefix.mk_iff p₁ p₂).2 ⟨t, ht⟩))))
      · exact False.elim (hne
          (Subtype.ext (B.independent.eq_of_le h2 h1 ((IsPrefix.mk_iff p₂ p₁).2 ⟨t, ht⟩)).symm))
      · exact h0
    have h1 := congrArg (fun a : RootedLeavittPathAlgebra ℤ V r =>
      ghostPath (k := ℤ) b₁.1.2 * a.1 * realPath b₂.1.2) x.2.2
    rw [RootedLeavittPathAlgebra.val_one] at h1
    have hrhs : ghostPath (k := ℤ) b₁.1.2 * vertex r * realPath b₂.1.2 =
        if b₁ = b₂ then vertex b₁.1.terminus else 0 := by
      rw [mul_assoc, vertex_mul_realPath]
      by_cases hb12 : b₁ = b₂
      · subst hb12
        rw [ite_eq_left rfl, ghostPath_mul_realPath_self]
        rfl
      · rw [ite_eq_right hb12]
        exact hbasis_orth b₁ b₂ hb12
    rw [hrhs] at h1
    have hlhs : ghostPath (k := ℤ) b₁.1.2 * (x : RootedLeavittPathAlgebra ℤ V r).1 *
        (star (x : RootedLeavittPathAlgebra ℤ V r)).1 * realPath b₂.1.2 =
        ∑ m ∈ M, ∑ n ∈ M, (k b₁ m * k b₂ n) • (ghostPath (k := ℤ) m.2 * realPath n.2) := by
      have hleft : ghostPath (k := ℤ) b₁.1.2 * (x : RootedLeavittPathAlgebra ℤ V r).1 =
          ∑ m ∈ M, k b₁ m • ghostPath (k := ℤ) m.2 := by
        rw [hx_eq, RootedLeavittPathAlgebra.val_sum, Finset.mul_sum]
        rw [Finset.sum_eq_single b₁]
        · rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          by_cases ht : b₁.1.terminus = m.terminus
          · rw [rootedMonomial_of_eq ht]
            erw [RootedLeavittPathAlgebra.val_smul]
            rw [val_rootedPathPair]
            erw [mul_smul_comm]
            rw [← mul_assoc, ghostPath_mul_realPath_self]
            erw [vertex_mul_ghostPath, hpot_ghost b₁ m ht]
            rfl
          · rw [hk_term b₁ m ht]
            erw [zero_smul]
            rw [RootedLeavittPathAlgebra.val_zero, mul_zero]
            erw [zero_smul]
        · intro b _ hne
          rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum]
          refine Finset.sum_eq_zero fun m _ => ?_
          by_cases ht : b.1.terminus = m.terminus
          · rw [rootedMonomial_of_eq ht]
            erw [RootedLeavittPathAlgebra.val_smul]
            rw [val_rootedPathPair]
            erw [mul_smul_comm]
            rw [← mul_assoc, hbasis_orth b₁ b hne.symm, zero_mul]
            erw [smul_zero]
          · rw [rootedMonomial_of_ne ht]
            erw [smul_zero]
            rw [RootedLeavittPathAlgebra.val_zero, mul_zero]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ b₁))
      have hright : (star (x : RootedLeavittPathAlgebra ℤ V r)).1 * realPath b₂.1.2 =
          ∑ n ∈ M, k b₂ n • realPath (k := ℤ) n.2 := by
        have h2 := congrArg (invol ℤ V) (by
          rw [hx_eq, RootedLeavittPathAlgebra.val_sum, Finset.mul_sum]
          rw [Finset.sum_eq_single b₂]
          · rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            by_cases ht : b₂.1.terminus = n.terminus
            · rw [rootedMonomial_of_eq ht]
              erw [RootedLeavittPathAlgebra.val_smul]
              rw [val_rootedPathPair]
              erw [mul_smul_comm]
              rw [← mul_assoc, ghostPath_mul_realPath_self]
              erw [vertex_mul_ghostPath, hpot_ghost b₂ n ht]
              rfl
            · rw [hk_term b₂ n ht]
              erw [zero_smul]
              rw [RootedLeavittPathAlgebra.val_zero, mul_zero]
              erw [zero_smul]
          · intro b _ hne
            rw [RootedLeavittPathAlgebra.val_sum, Finset.mul_sum]
            refine Finset.sum_eq_zero fun n _ => ?_
            by_cases ht : b.1.terminus = n.terminus
            · rw [rootedMonomial_of_eq ht]
              erw [RootedLeavittPathAlgebra.val_smul]
              rw [val_rootedPathPair]
              erw [mul_smul_comm]
              rw [← mul_assoc, hbasis_orth b₂ b hne.symm, zero_mul]
              erw [smul_zero]
            · rw [rootedMonomial_of_ne ht]
              erw [smul_zero]
              rw [RootedLeavittPathAlgebra.val_zero, mul_zero]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ b₂)) :
          ghostPath (k := ℤ) b₂.1.2 * (x : RootedLeavittPathAlgebra ℤ V r).1 =
            ∑ n ∈ M, k b₂ n • ghostPath (k := ℤ) n.2)
        rw [invol_mul, invol_ghostPath, map_sum] at h2
        simp_rw [map_zsmul, invol_ghostPath] at h2
        exact h2
      calc
        ghostPath (k := ℤ) b₁.1.2 * (x : RootedLeavittPathAlgebra ℤ V r).1 *
            (star (x : RootedLeavittPathAlgebra ℤ V r)).1 * realPath b₂.1.2
          = (ghostPath (k := ℤ) b₁.1.2 * (x : RootedLeavittPathAlgebra ℤ V r).1) *
              ((star (x : RootedLeavittPathAlgebra ℤ V r)).1 * realPath b₂.1.2) := by
            simp only [mul_assoc]
        _ = (∑ m ∈ M, k b₁ m • ghostPath (k := ℤ) m.2) *
              (∑ n ∈ M, k b₂ n • realPath (k := ℤ) n.2) := by rw [hleft, hright]
        _ = ∑ m ∈ M, ∑ n ∈ M, (k b₁ m * k b₂ n) • (ghostPath (k := ℤ) m.2 * realPath n.2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            simp_rw [smul_mul_smul_comm]
    rw [RootedLeavittPathAlgebra.val_mul, ← mul_assoc] at h1
    rw [hlhs] at h1
    have hdec_sum : ∀ (s : Finset (RootedPath V r))
        (f : RootedPath V r → Quiver.RowFiniteLeavittPathAlgebra ℤ V),
        (DirectSum.decompose (unweightedGrading ℤ V) (∑ i ∈ s, f i) 0 :
          Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
        ∑ i ∈ s, (DirectSum.decompose (unweightedGrading ℤ V) (f i) 0 :
          Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, DirectSum.decompose_zero, DirectSum.zero_apply,
          ZeroMemClass.coe_zero]
      | @insert a s' ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, DirectSum.decompose_add,
          DirectSum.add_apply, Submodule.coe_add, ih]
    have hdec_smul : ∀ (c : ℤ) (a : Quiver.RowFiniteLeavittPathAlgebra ℤ V),
        (DirectSum.decompose (unweightedGrading ℤ V) (c • a) 0 :
          Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
        c • (DirectSum.decompose (unweightedGrading ℤ V) a 0 :
          Quiver.RowFiniteLeavittPathAlgebra ℤ V) := by
      intro c a
      erw [DirectSum.decompose_smul, DirectSum.smul_apply, Submodule.coe_smul]
      rfl
    have hdeg0 := congrArg (fun a => (DirectSum.decompose (unweightedGrading ℤ V) a 0 :
      Quiver.RowFiniteLeavittPathAlgebra ℤ V)) h1
    rw [hdec_sum] at hdeg0
    simp_rw [hdec_sum, hdec_smul] at hdeg0
    have hmn_deg0 : ∀ m n : RootedPath V r,
        (DirectSum.decompose (unweightedGrading ℤ V)
          (ghostPath (k := ℤ) m.2 * realPath n.2) 0 :
          Quiver.RowFiniteLeavittPathAlgebra ℤ V) =
        if m = n then vertex m.terminus else 0 := by
      intro m n
      rcases m with ⟨wm, pm⟩
      rcases n with ⟨wn, pn⟩
      rcases ghostPath_mul_realPath_trichotomy (k := ℤ) pm pn with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
      · by_cases ht0 : t.length = 0
        · have hw : wm = wn := Quiver.Path.eq_of_length_zero t ht0
          subst hw
          obtain rfl := Quiver.Path.eq_nil_of_length_zero t ht0
          rw [ht, Quiver.Path.comp_nil, ghostPath_mul_realPath_self, ite_eq_left rfl,
            DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
          rfl
        · rw [ht, ghostPath_mul_realPath_comp]
          have hne : (⟨wm, pm⟩ : RootedPath V r) ≠ ⟨wn, pm.comp t⟩ := by
            intro h
            injection h with hw hq
            subst hw
            have hq' := eq_of_heq hq
            have hlen := congrArg Quiver.Path.length hq'
            rw [Quiver.Path.length_comp] at hlen
            omega
          rw [ite_eq_right hne]
          rw [DirectSum.decompose_of_mem_ne _ (realPath_mem_unweightedGrading t)
            (Int.natCast_ne_zero.2 ht0)]
      · by_cases ht0 : t.length = 0
        · have hw : wn = wm := Quiver.Path.eq_of_length_zero t ht0
          subst hw
          obtain rfl := Quiver.Path.eq_nil_of_length_zero t ht0
          rw [ht, Quiver.Path.comp_nil, ghostPath_mul_realPath_self, ite_eq_left rfl,
            DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)]
          rfl
        · rw [ht, ghostPath_comp_mul_realPath]
          have hne : (⟨wm, pn.comp t⟩ : RootedPath V r) ≠ ⟨wn, pn⟩ := by
            intro h
            injection h with hw hq
            subst hw
            have hq' := eq_of_heq hq
            have hlen := congrArg Quiver.Path.length hq'
            rw [Quiver.Path.length_comp] at hlen
            omega
          rw [ite_eq_right hne]
          rw [DirectSum.decompose_of_mem_ne _ (ghostPath_mem_unweightedGrading t)
            (neg_ne_zero.2 (Int.natCast_ne_zero.2 ht0))]
      · rw [h0, DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero,
          ite_eq_right]
        intro h; cases h; rw [ghostPath_mul_realPath_self] at h0
        exact vertex_ne_zero (k := ℤ) wm h0
    simp_rw [hmn_deg0] at hdeg0
    have hcollapse :
        (∑ m ∈ M, ∑ n ∈ M, (k b₁ m * k b₂ n) • (if m = n then vertex m.terminus else 0)) =
        (∑ m ∈ M, k b₁ m * k b₂ m) • vertex (k := ℤ) b₁.1.terminus := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left rfl]
        by_cases ht : b₁.1.terminus = m.terminus
        · rw [ht]
        · rw [hk_term b₁ m ht, zero_mul]
          erw [zero_smul, zero_smul]
      · intro n _ hne
        rw [ite_eq_right hne.symm]
        erw [smul_zero]
      · intro hnot; exact False.elim (hnot hm)
    rw [hcollapse] at hdeg0
    by_cases hb12 : b₁ = b₂
    · subst hb12
      rw [ite_eq_left rfl]
      rw [ite_eq_left rfl,
        DirectSum.decompose_of_mem_same _ (vertex_mem_unweightedGrading _)] at hdeg0
      have hdiff : ((∑ m ∈ M, k b₁ m * k b₁ m) - 1) • vertex (k := ℤ) b₁.1.terminus = 0 := by
        rw [sub_smul, one_smul, hdeg0, sub_self]
      erw [smul_vertex_eq_zero_iff] at hdiff
      exact sub_eq_zero.1 hdiff
    · rw [ite_eq_right hb12]
      rw [ite_eq_right hb12, DirectSum.decompose_zero, DirectSum.zero_apply,
        ZeroMemClass.coe_zero] at hdeg0
      erw [smul_vertex_eq_zero_iff] at hdeg0
      exact hdeg0
  have hsq1 : ∀ (s : Finset (RootedPath V r)) (f : RootedPath V r → ℤ),
      ∑ m ∈ s, f m * f m = 1 →
      ∃ m₀ ∈ s, (f m₀ = 1 ∨ f m₀ = -1) ∧ ∀ m ∈ s, m ≠ m₀ → f m = 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ h; simp at h
    | @insert a s' ha ih =>
      intro f h
      rw [Finset.sum_insert ha] at h
      have h1 : 0 ≤ f a * f a := mul_self_nonneg (f a)
      have h2 : 0 ≤ ∑ m ∈ s', f m * f m := Finset.sum_nonneg fun m _ => mul_self_nonneg (f m)
      have hcases : (f a * f a = 1 ∧ ∑ m ∈ s', f m * f m = 0) ∨
          (f a * f a = 0 ∧ ∑ m ∈ s', f m * f m = 1) := by omega
      rcases hcases with ⟨hfa, hs'⟩ | ⟨hfa, hs'⟩
      · have hpm : f a = 1 ∨ f a = -1 := by
          have : (f a - 1) * (f a + 1) = 0 := by ring_nf; linarith
          rcases mul_eq_zero.1 this with hsub | hadd
          · left; omega
          · right; omega
        have hall0 : ∀ m ∈ s', f m = 0 := by
          intro m hm
          have h0 := (Finset.sum_eq_zero_iff_of_nonneg
            (fun i _ => mul_self_nonneg (f i))).1 hs' m hm
          exact mul_self_eq_zero.1 h0
        refine ⟨a, Finset.mem_insert_self a s', hpm, fun m hm hne => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hm'
        · exact False.elim (hne rfl)
        · exact hall0 m hm'
      · obtain ⟨m₀, hm₀, hpm, hall0⟩ := ih f hs'
        have hfa0 : f a = 0 := mul_self_eq_zero.1 hfa
        refine ⟨m₀, Finset.mem_insert_of_mem hm₀, hpm, fun m hm hne => ?_⟩
        rcases Finset.mem_insert.1 hm with rfl | hm'
        · exact hfa0
        · exact hall0 m hm' hne
  have hrow_pick : ∀ b : B.paths, ∃ m₀ : M, (k b m₀.1 = 1 ∨ k b m₀.1 = -1) ∧
      ∀ m ∈ M, m ≠ m₀.1 → k b m = 0 := by
    intro b
    have h := hortho_row b b
    rw [ite_eq_left rfl] at h
    obtain ⟨m₀, hm₀M, hpm, hall0⟩ := hsq1 M (k b) h
    exact ⟨⟨m₀, hm₀M⟩, hpm, hall0⟩
  let toM : B.paths → M := fun b => (hrow_pick b).choose
  have htoM_pm : ∀ b : B.paths, k b (toM b).1 = 1 ∨ k b (toM b).1 = -1 := fun b =>
    (hrow_pick b).choose_spec.1
  have htoM_zero : ∀ (b : B.paths) (m : RootedPath V r), m ∈ M → m ≠ (toM b).1 → k b m = 0 :=
    fun b => (hrow_pick b).choose_spec.2
  have htoM_inj : Function.Injective toM := by
    intro b₁ b₂ h
    by_contra hne
    have h0 := hortho_row b₁ b₂
    rw [ite_eq_right hne, Finset.sum_eq_single (toM b₁).1] at h0
    · rw [h] at h0
      rcases htoM_pm b₁ with h1 | h1 <;> rcases htoM_pm b₂ with h2 | h2
      · rw [h] at h1; rw [h1, h2] at h0; norm_num at h0
      · rw [h] at h1; rw [h1, h2] at h0; norm_num at h0
      · rw [h] at h1; rw [h1, h2] at h0; norm_num at h0
      · rw [h] at h1; rw [h1, h2] at h0; norm_num at h0
    · intro m hm hne_m; rw [htoM_zero b₁ m hm hne_m, zero_mul]
    · intro hnot; exact False.elim (hnot (toM b₁).2)
  have htoM_surj : Function.Surjective toM := by
    intro m
    obtain ⟨b, hb⟩ := hk_M m.1 m.2
    refine ⟨b, ?_⟩
    by_contra hne
    exact hb (htoM_zero b m.1 m.2 (fun h => hne (Subtype.ext h.symm)))
  let e : B.paths ≃ M := Equiv.ofBijective toM ⟨htoM_inj, htoM_surj⟩
  have hsum_M_one : ∑ m : M, rootedProj (R := ℤ) m.1 = 1 := by
    have h1 := x.2.1
    have hcalc : star (x : RootedLeavittPathAlgebra ℤ V r) * (x : RootedLeavittPathAlgebra ℤ V r) =
        ∑ m : M, rootedProj (R := ℤ) m.1 := by
      rw [hx_eq, star_sum, Finset.sum_mul]
      simp_rw [star_sum, star_smul, star_trivial, star_rootedMonomial]
      have hterm_b : ∀ b : B.paths,
          (∑ m ∈ M, k b m • rootedMonomial (R := ℤ) m b.1) *
            (∑ n ∈ M, k b n • rootedMonomial (R := ℤ) b.1 n) =
          rootedProj (R := ℤ) (toM b).1 := by
        intro b
        rw [Finset.sum_eq_single (toM b).1]
        · rw [Finset.sum_eq_single (toM b).1]
          · have htb : b.1.terminus = (toM b).1.terminus := by
              by_contra hne
              have := hk_term b (toM b).1 hne
              rcases htoM_pm b with h1 | h1 <;> rw [h1] at this <;> norm_num at this
            rw [rootedMonomial_of_eq htb.symm, rootedMonomial_of_eq htb, smul_mul_smul_comm,
              rootedPathPair_rootedPathOfTerminus_mul_of_eq (toM b).1 b.1 htb.symm
                (rootedPathOfTerminus htb)]
            have hpot := transport_rootedPathOfTerminus htb.symm htb
            have hsq : k b (toM b).1 * k b (toM b).1 = 1 := by
              rcases htoM_pm b with h1 | h1 <;> rw [h1] <;> norm_num
            rw [hsq, one_smul, hpot, rootedPathOfTerminus_rfl]
            rfl
          · intro n hn hne; rw [htoM_zero b n hn hne, zero_smul]
          · intro hnot; exact False.elim (hnot (toM b).2)
        · intro m hm hne; rw [htoM_zero b m hm hne, zero_smul]
        · intro hnot; exact False.elim (hnot (toM b).2)
      have hcross : ∀ b₁ b₂ : B.paths, b₁ ≠ b₂ →
          (∑ m ∈ M, k b₁ m • rootedMonomial (R := ℤ) m b₁.1) *
            (∑ n ∈ M, k b₂ n • rootedMonomial (R := ℤ) b₂.1 n) = 0 := by
        intro b₁ b₂ hne
        rw [Finset.sum_mul]
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun n _ => ?_
        by_cases htm : b₁.1.terminus = m.terminus
        · by_cases htn : b₂.1.terminus = n.terminus
          · rw [rootedMonomial_of_eq htm.symm, rootedMonomial_of_eq htn, smul_mul_smul_comm,
              rootedPathPair_rootedPathOfTerminus_mul_of_ne B b₁.2 b₂.2
                (fun h => hne (Subtype.ext h)) m htm.symm (rootedPathOfTerminus htn), smul_zero]
          · rw [hk_term b₂ n htn, zero_smul, mul_zero]
        · rw [hk_term b₁ m htm, zero_smul, zero_mul]
      calc
        ∑ b₁ : B.paths, (∑ m ∈ M, k b₁ m • rootedMonomial (R := ℤ) m b₁.1) *
            ∑ b₂ : B.paths, ∑ n ∈ M, k b₂ n • rootedMonomial (R := ℤ) b₂.1 n
          = ∑ b₁ : B.paths, ∑ b₂ : B.paths,
              (∑ m ∈ M, k b₁ m • rootedMonomial (R := ℤ) m b₁.1) *
                (∑ n ∈ M, k b₂ n • rootedMonomial (R := ℤ) b₂.1 n) := by
            refine Finset.sum_congr rfl fun b₁ _ => Finset.mul_sum _ _ _
        _ = ∑ b : B.paths,
              (∑ m ∈ M, k b m • rootedMonomial (R := ℤ) m b.1) *
                (∑ n ∈ M, k b n • rootedMonomial (R := ℤ) b.1 n) := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_eq_single b₁]
            · intro b₂ _ hne; exact hcross b₁ b₂ hne.symm
            · intro hnot; exact False.elim (hnot (Finset.mem_univ b₁))
        _ = ∑ b : B.paths, rootedProj (R := ℤ) (toM b).1 :=
            Finset.sum_congr rfl fun b _ => hterm_b b
        _ = ∑ m : M, rootedProj (R := ℤ) m.1 :=
            Equiv.sum_comp e (fun m : M => rootedProj (R := ℤ) m.1)
    rwa [hcalc] at h1
  obtain ⟨C, hCM⟩ := MaximalBasis.exists_refining M
  have hcard1 : ∀ c ∈ C.paths, (M.filter (· ≼ₚ c)).card = 1 := by
    intro c hcC
    let U : Finset (RootedPath V r) := C.paths ∪ M
    have heq_sum :
        ∑ p ∈ U, ∑ q ∈ U,
          (if p = q ∧ p ∈ C.paths then (1 : ℤ) else 0) • rootedMonomial (R := ℤ) p q =
        ∑ p ∈ U, ∑ q ∈ U,
          (if p = q ∧ p ∈ M then (1 : ℤ) else 0) • rootedMonomial (R := ℤ) p q := by
      have hL : ∑ p ∈ U, ∑ q ∈ U,
          (if p = q ∧ p ∈ C.paths then (1 : ℤ) else 0) • rootedMonomial (R := ℤ) p q = 1 := by
        rw [← sum_rootedProj_eq_one ℤ C, ← Finset.sum_subset (Finset.subset_union_left (s₂ := M))
          (fun p _ hpC => Finset.sum_eq_zero fun q _ => by simp [hpC])]
        refine Finset.sum_congr rfl fun p hpC => ?_
        rw [Finset.sum_eq_single p]
        · simp [hpC, rootedMonomial_self]
        · intro q _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_union_left _ hpC))
      have hR : ∑ p ∈ U, ∑ q ∈ U,
          (if p = q ∧ p ∈ M then (1 : ℤ) else 0) • rootedMonomial (R := ℤ) p q = 1 := by
        rw [← hsum_M_one, Finset.sum_coe_sort M (fun m => rootedProj (R := ℤ) m),
          ← Finset.sum_subset (Finset.subset_union_right (s₁ := C.paths))
            (fun p _ hpM => Finset.sum_eq_zero fun q _ => by simp [hpM])]
        refine Finset.sum_congr rfl fun p hpM => ?_
        rw [Finset.sum_eq_single p]
        · simp [hpM, rootedMonomial_self]
        · intro q _ hne; simp [hne.symm]
        · intro hnot; exact False.elim (hnot (Finset.mem_union_right _ hpM))
      exact hL.trans hR.symm
    have hmax_c : ∀ p ∈ U ∪ U, ¬ (c ≼ₚ p ∧ c ≠ p) := by
      intro p hp ⟨hcp, hne⟩
      rcases Finset.mem_union.1 (Finset.union_self U ▸ hp) with hpC | hpM
      · exact hne (C.independent.eq_of_le hcC hpC hcp)
      · obtain ⟨c', hc'C, hpc'⟩ := hCM p hpM
        obtain rfl := C.independent.eq_of_le hcC hc'C (hcp.trans hpc')
        exact hne (IsPrefix.antisymm hcp hpc')
    have hcoeff := sum_prefix_coeff_eq ℤ U U _ _ heq_sum c hmax_c
    rw [Finset.inter_self, Finset.filter_congr_decidable] at hcoeff
    have hLHS : ∑ m ∈ U.filter (· ≼ₚ c), (if m = m ∧ m ∈ C.paths then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single c]
      · simp [hcC]
      · intro m hm hne
        rw [Finset.mem_filter] at hm
        rw [ite_eq_right]
        rintro ⟨_, hmC⟩
        exact hne (C.independent.eq_of_le hmC hcC hm.2)
      · intro hnot; exact False.elim (hnot (Finset.mem_filter.2
          ⟨Finset.mem_union_left _ hcC, IsPrefix.refl c⟩))
    have hRHS : ∑ m ∈ U.filter (· ≼ₚ c), (if m = m ∧ m ∈ M then (1 : ℤ) else 0) =
        ((M.filter (· ≼ₚ c)).card : ℤ) := by
      have hsub : M.filter (· ≼ₚ c) ⊆ U.filter (· ≼ₚ c) := fun m hm => by
        rw [Finset.mem_filter] at hm ⊢
        exact ⟨Finset.mem_union_right _ hm.1, hm.2⟩
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [Finset.mem_filter] at hm
        simp [hm.1]
      · intro m hmU hmM
        rw [ite_eq_right]
        rintro ⟨_, hmM'⟩
        exact hmM (Finset.mem_filter.2 ⟨hmM', (Finset.mem_filter.1 hmU).2⟩)
    rw [hLHS, hRHS] at hcoeff
    exact Int.ofNat.inj hcoeff.symm
  have hM_ind : IsIndependent (M : Set (RootedPath V r)) := by
    rw [isIndependent_iff]
    intro m₁ m₂ hm₁ hm₂ hm₁₂
    obtain ⟨c, hcC, hm₂c⟩ := hCM m₂ (Finset.mem_coe.1 hm₂)
    have hmem₁ : m₁ ∈ M.filter (· ≼ₚ c) :=
      Finset.mem_filter.2 ⟨Finset.mem_coe.1 hm₁, hm₁₂.trans hm₂c⟩
    have hmem₂ : m₂ ∈ M.filter (· ≼ₚ c) :=
      Finset.mem_filter.2 ⟨Finset.mem_coe.1 hm₂, hm₂c⟩
    obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.1 (hcard1 c hcC)
    rw [hx₀, Finset.mem_singleton] at hmem₁ hmem₂
    exact hmem₁.trans hmem₂.symm
  have hM_max : ∀ q : RootedPath V r, ∃ m ∈ M, m ≼ₚ q ∨ q ≼ₚ m := by
    intro q
    obtain ⟨c, hcC, hcomp⟩ := C.maximal q
    obtain ⟨m, hm⟩ := Finset.card_pos.1 (by rw [hcard1 c hcC]; omega)
    rw [Finset.mem_filter] at hm
    rcases hcomp with hcq | hqc
    · exact ⟨m, hm.1, Or.inl (hm.2.trans hcq)⟩
    · exact ⟨m, hm.1, IsPrefix.totality hm.2 hqc⟩
  let B' : MaximalBasis V r := ⟨M, hM_ind, hM_max⟩
  let eB : B.paths ≃ B'.paths := e
  let φ : HigmanThompsonRep V r :=
    { domBasis := B'
      codBasis := B
      bij := eB.symm
      terminus_eq := fun m => by
        by_contra hne
        have hm : m.1 = (toM (eB.symm m)).1 :=
          congrArg Subtype.val (Equiv.apply_symm_apply eB m).symm
        have hbne : (eB.symm m).1.terminus ≠ (toM (eB.symm m)).1.terminus := by
          intro h
          apply hne
          rw [hm]
          exact h.symm
        have := hk_term (eB.symm m) (toM (eB.symm m)).1 hbne
        rcases htoM_pm (eB.symm m) with h1 | h1 <;> rw [h1] at this <;> norm_num at this }
  let κ : φ.domBasis.paths → ({1, -1} : Set ℤ) := fun m =>
    ⟨k (eB.symm m) m.1, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      have hm : m.1 = (toM (eB.symm m)).1 :=
        congrArg Subtype.val (Equiv.apply_symm_apply eB m).symm
      rw [hm]
      exact htoM_pm (eB.symm m)⟩
  refine ⟨φ, κ, ?_⟩
  rw [hx_eq, ← Equiv.sum_comp eB (fun m : φ.domBasis.paths =>
    (κ m).1 • rootedPathPair (R := ℤ) (φ.applyBasis m) (φ.terminus_eq m ▸ m.1.2))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (toM b).1]
  · have hm_eq : (eB b).1 = (toM b).1 := rfl
    have hk_eq : (κ (eB b)).1 = k b (toM b).1 := by
      change k (eB.symm (eB b)) (eB b).1 = k b (toM b).1
      rw [Equiv.symm_apply_apply]
      rfl
    have happly_eq : φ.applyBasis (eB b) = b.1 := by
      change (eB.symm (eB b)).1 = b.1
      rw [Equiv.symm_apply_apply]
    have hpair :
        rootedPathPair (R := ℤ) (φ.applyBasis (eB b)) (φ.terminus_eq (eB b) ▸ (eB b).1.2) =
        rootedMonomial (R := ℤ) b.1 (toM b).1 := by
      refine (rootedPathPair_eq_rootedMonomial (φ.applyBasis (eB b)) (eB b).1
        (φ.terminus_eq (eB b))).trans ?_
      rw [happly_eq, hm_eq]
    rw [hk_eq, hpair]
  · intro m hm hne; rw [htoM_zero b m hm hne, zero_smul]
  · intro hnot; exact False.elim (hnot (toM b).2)

/-- **Lemma 5 (`ch4-lem5`, reverse inclusion `⊆` over `ℤ`)**: Every unitary element
`x ∈ U(L_ℤ(G, r))` is of the form `∑ b ∈ B, ∑ b' ∈ B', K b b' • b (b')*` for finite maximal
bases `B, B'` and an orthogonal integer matrix `K` with `T(b) ≠ T(b') → K b b' = 0`. -/
theorem exists_orthogonal_basisMatrix_of_mem_unitary
    [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    ∃ (B B' : MaximalBasis V r) (K : B.paths → B'.paths → ℤ),
      IsOrthogonalBasisMatrix B B' K ∧
        (x : RootedLeavittPathAlgebra ℤ V r) = basisMatrixElement ℤ B B' K := by
  classical
  obtain ⟨φ, κ, hx⟩ := exists_rep_signs_of_mem_unitary x
  let K : φ.codBasis.paths → φ.domBasis.paths → ℤ := fun c b =>
    if c = φ.bij b then (κ b).1 else 0
  have hK : IsOrthogonalBasisMatrix φ.codBasis φ.domBasis K :=
    { terminus_eq := fun c b ht => by
        dsimp only [K]
        rw [ite_eq_right]
        rintro rfl
        exact ht (φ.terminus_eq b).symm
      row_orthonormal := fun c₁ c₂ => by
        dsimp only [K]
        rw [Finset.sum_eq_single (φ.bij.symm c₁)]
        · rw [ite_eq_left (Equiv.apply_symm_apply φ.bij c₁).symm]
          by_cases h12 : c₁ = c₂
          · subst h12
            rw [ite_eq_left rfl, ite_eq_left (Equiv.apply_symm_apply φ.bij c₁).symm]
            rcases (κ (φ.bij.symm c₁)).2 with h | h <;> rw [h] <;> norm_num
          · have hne' : c₂ ≠ φ.bij (φ.bij.symm c₁) := by
              rw [Equiv.apply_symm_apply]
              exact Ne.symm h12
            rw [ite_eq_right h12, ite_eq_right hne', mul_zero]
        · intro b _ hne
          rw [ite_eq_right (fun h : c₁ = φ.bij b =>
            hne ((Equiv.eq_symm_apply φ.bij).2 h.symm)), zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
      col_orthonormal := fun b₁ b₂ => by
        dsimp only [K]
        rw [Finset.sum_eq_single (φ.bij b₁)]
        · rw [ite_eq_left rfl]
          by_cases h12 : b₁ = b₂
          · subst h12
            rw [ite_eq_left rfl, ite_eq_left rfl]
            rcases (κ b₁).2 with h | h <;> rw [h] <;> norm_num
          · have hne' : φ.bij b₁ ≠ φ.bij b₂ := fun h => h12 (φ.bij.injective h)
            rw [ite_eq_right h12, ite_eq_right hne', mul_zero]
        · intro c _ hne; rw [ite_eq_right hne, zero_mul]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ _)) }
  refine ⟨φ.codBasis, φ.domBasis, K, hK, hx.trans ?_⟩
  rw [basisMatrixElement_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (φ.bij b)]
  · dsimp only [K]
    rw [ite_eq_left rfl]
    congr 1
    exact (rootedPathPair_eq_rootedMonomial (φ.applyBasis b) b.1 (φ.terminus_eq b)).trans
      (by rw [φ.applyBasis_def])
  · intro c _ hne
    dsimp only [K]
    rw [ite_eq_right hne]
    erw [zero_smul]
  · intro hnot; exact False.elim (hnot (Finset.mem_univ _))

end OrthogonalMatrices

end Papers.arxiv_2504_01363

