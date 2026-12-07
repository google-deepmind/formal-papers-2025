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

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Papers.arxiv_2504_01363.UnitaryEmbedding

/-!
# Embedding `HT(T(G, r))` into `U(L_R(G, r))` and diagonal unitaries

This module formalizes Lemmas 6 and 7 and the semidirect product decomposition from Section 4
of Roman Gorazd, *Embedding Higman-Thompson groups of unfolding trees into the Leavitt path
algebras* (`arXiv:2504.01363v3`):

1. **Lemma 6 (`ch4-lem6`)**: The injective group homomorphism
   `embedHT R : HT(T(G, r)) ↪* U(L_R(G, r))` over any nontrivial commutative ring `R` (on a
   sinkless graph).
2. **Lemma 7 (`ch4-lem7`)**: The normal subgroup of diagonal unitary elements
   `DU(L_ℤ(G, r)) ◁ U(L_ℤ(G, r))` and the quotient isomorphism
   `U(L_ℤ(G, r)) / DU(L_ℤ(G, r)) ≃* HT(T(G, r))`.
3. **Split Short Exact Sequence & Semidirect Product**: Exactness of
   `1 → DU(L_ℤ(G, r)) → U(L_ℤ(G, r)) → HT(T(G, r)) → 1` and the decomposition
   `DU(L_ℤ(G, r)) ⋊ HT(T(G, r)) ≃* U(L_ℤ(G, r))`.

## Main declarations

* `repToAlgebra_compRep`, `embedHT`, `embedHT_injective`: Lemma 6 (`ch4-lem6`).
* `IsDiagonalUnitary`, `diagonalUnitarySubgroup`, `diagonalUnitarySubgroup_normal`, `thetaHom`,
  `quotientDiagonalUnitaryMulEquiv`: Lemma 7 (`ch4-lem7`).
* `exact_subtype_thetaHom`, `semidirectProductMulEquiv`: Split short exact sequence and
  semidirect product decomposition.

## Source correspondence

* Section 4 (`arXiv:2504.01363v3`, lines 468–523): Lemmas 6, 7, and the semidirect product.

## Formalization notes

* See `Papers/arxiv-2504.01363/README.md` (`## Formalization Notes`) for the standing no-sinks
  hypothesis required so that `embedHT` is well-defined on equivalence classes of
  Higman-Thompson representatives.
-/

public section

namespace Papers.arxiv_2504_01363

universe u v w

open Quiver.RowFiniteLeavittPathAlgebra

/-! ### 1. Group homomorphism `embedHT : HT(T(G, r)) ↪* U(L_R(G, r))` (`ch4-lem6`) -/

section EmbedHT

variable {V : Type u} [Quiver.{v} V] {r : V}

private theorem rootedPathPair_congr_right {R : Type w} [CommRing R]
    {m₁ m₂ n₁ n₂ : RootedPath V r} (hm : m₁ = m₂) (hn : n₁ = n₂)
    (h₁ : m₁.terminus = n₁.terminus) (h₂ : m₂.terminus = n₂.terminus) :
    rootedPathPair (R := R) m₁ (rootedPathOfTerminus h₁) =
      rootedPathPair m₂ (rootedPathOfTerminus h₂) := by
  subst hm
  subst hn
  rfl

private theorem rootedPathPair_congr_left {R : Type w} [CommRing R]
    {m₁ m₂ : RootedPath V r} (hm : m₁ = m₂) {n : RootedPath V r}
    (h₁ : m₁.terminus = n.terminus) (h₂ : m₂.terminus = n.terminus) :
    rootedPathPair (R := R) m₁ (rootedPathOfTerminus h₁) =
      rootedPathPair m₂ (rootedPathOfTerminus h₂) := by
  subst hm
  rfl

private theorem star_rootedPathPair_rootedPathOfTerminus {R : Type w} [CommRing R]
    (p q : RootedPath V r) (hp : p.terminus = q.terminus) :
    star (rootedPathPair (R := R) p (rootedPathOfTerminus hp)) =
      rootedPathPair q (rootedPathOfTerminus hp.symm) := by
  rw [← rootedMonomial_of_eq hp, ← rootedMonomial_of_eq hp.symm, star_rootedMonomial]

private theorem rootedPathPair_rootedPathOfTerminus_mul_of_eq {R : Type w} [CommRing R]
    (p b : RootedPath V r) (hp : p.terminus = b.terminus) (q : Quiver.Path r b.terminus) :
    rootedPathPair (R := R) p (rootedPathOfTerminus hp) * rootedPathPair b q =
      rootedPathPair p (hp ▸ q) :=
  rootedPathPair_mul_rootedPathPair_of_eq p b hp q

private theorem rootedPathPair_rootedPathOfTerminus_mul_of_ne {R : Type w} [CommRing R]
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂)
    (p₁ : RootedPath V r) (hp₁ : p₁.terminus = b₁.terminus) (q₂ : Quiver.Path r b₂.terminus) :
    rootedPathPair (R := R) p₁ (rootedPathOfTerminus hp₁) * rootedPathPair b₂ q₂ = 0 :=
  rootedPathPair_mul_rootedPathPair_of_ne B hb₁ hb₂ hne p₁ hp₁ q₂

private theorem rootedProj_mul_of_ne {R : Type w} [CommRing R]
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂) :
    rootedProj (R := R) b₁ * rootedProj (R := R) b₂ = 0 :=
  rootedPathPair_mul_rootedPathPair_of_ne B hb₁ hb₂ hne b₁ rfl b₂.2

private theorem rootedPathPair_rootedPathOfTerminus_mul_rootedProj_of_ne
    {R : Type w} [CommRing R] (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂)
    (p₁ : RootedPath V r) (hp₁ : p₁.terminus = b₁.terminus) :
    rootedPathPair (R := R) p₁ (rootedPathOfTerminus hp₁) * rootedProj (R := R) b₂ = 0 :=
  rootedPathPair_mul_rootedPathPair_of_ne B hb₁ hb₂ hne p₁ hp₁ b₂.2

private theorem rootedPathPair_rootedPathOfTerminus_mul_symm {R : Type w} [CommRing R]
    (p q : RootedPath V r) (hpq : p.terminus = q.terminus) :
    rootedPathPair (R := R) p (rootedPathOfTerminus hpq) *
      rootedPathPair q (rootedPathOfTerminus hpq.symm) = rootedProj p := by
  have aux : ∀ (wp : V) (pp pq : Quiver.Path r wp)
      (hpq' : RootedPath.terminus (V := V) (r := r) ⟨wp, pp⟩ =
        RootedPath.terminus (V := V) (r := r) ⟨wp, pq⟩),
      rootedPathPair (R := R) ⟨wp, pp⟩ (rootedPathOfTerminus hpq') *
        rootedPathPair ⟨wp, pq⟩ (rootedPathOfTerminus hpq'.symm) =
          rootedProj (R := R) ⟨wp, pp⟩ := by
    intro wp pp pq hpq'
    have h1 : (rootedPathPair (R := R) ⟨wp, pp⟩ (rootedPathOfTerminus hpq')).1 =
        realPath (k := R) pp * ghostPath pq := by
      obtain rfl : hpq' = rfl := Subsingleton.elim _ _
      rfl
    have h2 : (rootedPathPair (R := R) ⟨wp, pq⟩ (rootedPathOfTerminus hpq'.symm)).1 =
        realPath (k := R) pq * ghostPath pp := by
      obtain rfl : hpq' = rfl := Subsingleton.elim _ _
      rfl
    apply Subtype.ext
    rw [RootedLeavittPathAlgebra.val_mul, h1, h2, val_rootedProj,
      mul_assoc, ← mul_assoc (ghostPath pq), ghostPath_mul_realPath_self, vertex_mul_ghostPath]
  rcases p with ⟨wp, pp⟩
  rcases q with ⟨wq, pq⟩
  rw [RootedPath.terminus_mk, RootedPath.terminus_mk] at hpq
  subst hpq
  exact aux wp pp pq _

private theorem ghostPath_mul_realPath_of_ne {R : Type w} [CommRing R]
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂) :
    ghostPath (k := R) b₁.2 * realPath b₂.2 = 0 := by
  rcases b₁ with ⟨w₁, p₁⟩
  rcases b₂ with ⟨w₂, p₂⟩
  rcases ghostPath_mul_realPath_trichotomy (k := R) p₁ p₂ with ⟨t, ht⟩ | ⟨t, ht⟩ | h0
  · exact False.elim (hne (B.independent.eq_of_le hb₁ hb₂ ((IsPrefix.mk_iff p₁ p₂).2 ⟨t, ht⟩)))
  · exact False.elim (hne (B.independent.eq_of_le hb₂ hb₁ ((IsPrefix.mk_iff p₂ p₁).2 ⟨t, ht⟩)).symm)
  · exact h0

private theorem ghostPath_rootedPathOfTerminus_mul_realPath_of_ne {R : Type w} [CommRing R]
    (B : MaximalBasis V r) {b₁ b₂ : RootedPath V r}
    (hb₁ : b₁ ∈ B.paths) (hb₂ : b₂ ∈ B.paths) (hne : b₁ ≠ b₂)
    {m : RootedPath V r} (hm : m.terminus = b₁.terminus) :
    ghostPath (k := R) (rootedPathOfTerminus hm) * realPath b₂.2 = 0 := by
  have aux : ∀ (wm : V) (pm : Quiver.Path r wm) (p₁ : Quiver.Path r wm)
      (hb₁' : (⟨wm, p₁⟩ : RootedPath V r) ∈ B.paths)
      (hne' : (⟨wm, p₁⟩ : RootedPath V r) ≠ b₂)
      (hm' : RootedPath.terminus (V := V) (r := r) ⟨wm, pm⟩ =
        RootedPath.terminus (V := V) (r := r) ⟨wm, p₁⟩),
      ghostPath (k := R) (rootedPathOfTerminus hm') * realPath b₂.2 = 0 := by
    intro wm pm p₁ hb₁' hne' hm'
    rw [rootedPathOfTerminus_mk]
    exact ghostPath_mul_realPath_of_ne B hb₁' hb₂ hne'
  rcases m with ⟨wm, pm⟩
  rcases b₁ with ⟨w₁, p₁⟩
  rw [RootedPath.terminus_mk, RootedPath.terminus_mk] at hm
  subst hm
  exact aux wm pm p₁ hb₁ hne _

private theorem path_eq_of_ghostPath_eq {R : Type w} [CommRing R] [Nontrivial R]
    {w : V} {p q : Quiver.Path r w}
    (h : ghostPath (k := R) p = ghostPath (k := R) q) : p = q := by
  by_cases hp0 : p.length = 0
  · obtain rfl := Quiver.Path.eq_of_length_zero p hp0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hp0
    rw [ghostPath_nil] at h
    have hq0 : q.length = 0 := by
      by_contra hpos
      have hlin := Fintype.linearIndependent_iff.1
        ((linearIndependent_pathBasisVal R V).comp
          (fun i : Bool => if i then (.inl r : PathBasisElement V)
            else .inr (.inr ⟨r, r, q, ⟨Nat.pos_of_ne_zero hpos⟩⟩))
          (by intro a b hab; cases a <;> cases b <;> simp at hab ⊢))
      have h0 := hlin (fun i => if i then (1 : R) else -1) (by
        simp [h]) true
      simp at h0
    exact (Quiver.Path.eq_nil_of_length_zero q hq0).symm
  · have hppos : 0 < p.length := Nat.pos_of_ne_zero hp0
    have hqpos : 0 < q.length := by
      by_contra h0
      have hq0 : q.length = 0 := Nat.eq_zero_of_not_pos h0
      obtain rfl := Quiver.Path.eq_of_length_zero q hq0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq0
      rw [ghostPath_nil] at h
      have hlin := Fintype.linearIndependent_iff.1
        ((linearIndependent_pathBasisVal R V).comp
          (fun i : Bool => if i then (.inl r : PathBasisElement V)
            else .inr (.inr ⟨r, r, p, ⟨hppos⟩⟩))
          (by intro a b hab; cases a <;> cases b <;> simp at hab ⊢))
      have h0 := hlin (fun i => if i then (1 : R) else -1) (by
        simp [h]) true
      simp at h0
    by_contra hpq
    have hlin := Fintype.linearIndependent_iff.1
      ((linearIndependent_pathBasisVal R V).comp
        (fun i : Bool => if i then (.inr (.inr ⟨r, w, p, ⟨hppos⟩⟩) : PathBasisElement V)
          else .inr (.inr ⟨r, w, q, ⟨hqpos⟩⟩))
        (by
          intro a b hab
          cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Sum.inr.injEq,
            Sigma.mk.injEq, heq_eq_eq, true_and] at hab ⊢
          · exact False.elim (hpq hab.1.symm)
          · exact False.elim (hpq hab.1)))
    have h0 := hlin (fun i => if i then (1 : R) else -1) (by
      simp [h]) true
    simp at h0

private theorem false_of_realPath_eq_neg {w : V} {p q : Quiver.Path r w}
    (h : realPath (k := ℤ) p = -realPath (k := ℤ) q) : False := by
  by_cases hp0 : p.length = 0
  · obtain rfl := Quiver.Path.eq_of_length_zero p hp0
    obtain rfl := Quiver.Path.eq_nil_of_length_zero p hp0
    rw [realPath_nil] at h
    by_cases hq0 : q.length = 0
    · obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq0
      rw [realPath_nil] at h
      have hlin := Fintype.linearIndependent_iff.1
        ((linearIndependent_pathBasisVal ℤ V).comp
          (fun _ : Unit => (.inl r : PathBasisElement V))
          (fun _ _ _ => rfl))
      have hsum_zero : ∑ i : Unit, (2 : ℤ) •
          ((pathBasisVal ℤ ∘ fun _ : Unit => (.inl r : PathBasisElement V)) i) = 0 := by
        rw [Fintype.sum_unique]
        simp only [Function.comp_apply, pathBasisVal_inl]
        rw [two_zsmul]
        calc vertex (k := ℤ) r + vertex (k := ℤ) r
            = vertex r - (-vertex r) := by abel
          _ = 0 := by rw [← h, sub_self]
      have h0 := hlin (fun _ => (2 : ℤ)) hsum_zero ()
      simp at h0
    · have hlin := Fintype.linearIndependent_iff.1
        ((linearIndependent_pathBasisVal ℤ V).comp
          (fun i : Bool => if i then (.inl r : PathBasisElement V)
            else .inr (.inl ⟨r, r, q, ⟨Nat.pos_of_ne_zero hq0⟩⟩))
          (by intro a b hab; cases a <;> cases b <;> simp at hab ⊢))
      have hsum_zero : ∑ i : Bool, (1 : ℤ) •
          ((pathBasisVal ℤ ∘ fun i : Bool => if i then (.inl r : PathBasisElement V)
            else .inr (.inl ⟨r, r, q, ⟨Nat.pos_of_ne_zero hq0⟩⟩)) i) = 0 := by
        rw [Fintype.sum_bool]
        simp [h]
      have h0 := hlin (fun _ => (1 : ℤ)) hsum_zero true
      simp at h0
  · have hppos : 0 < p.length := Nat.pos_of_ne_zero hp0
    by_cases hq0 : q.length = 0
    · obtain rfl := Quiver.Path.eq_of_length_zero q hq0
      obtain rfl := Quiver.Path.eq_nil_of_length_zero q hq0
      rw [realPath_nil] at h
      have hlin := Fintype.linearIndependent_iff.1
        ((linearIndependent_pathBasisVal ℤ V).comp
          (fun i : Bool => if i then (.inl r : PathBasisElement V)
            else .inr (.inl ⟨r, r, p, ⟨hppos⟩⟩))
          (by intro a b hab; cases a <;> cases b <;> simp at hab ⊢))
      have hsum_zero : ∑ i : Bool, (1 : ℤ) •
          ((pathBasisVal ℤ ∘ fun i : Bool => if i then (.inl r : PathBasisElement V)
            else .inr (.inl ⟨r, r, p, ⟨hppos⟩⟩)) i) = 0 := by
        rw [Fintype.sum_bool]
        simp [h]
      have h0 := hlin (fun _ => (1 : ℤ)) hsum_zero true
      simp at h0
    · have hqpos : 0 < q.length := Nat.pos_of_ne_zero hq0
      by_cases hpq : p = q
      · subst hpq
        have hlin := Fintype.linearIndependent_iff.1
          ((linearIndependent_pathBasisVal ℤ V).comp
            (fun _ : Unit => (.inr (.inl ⟨r, w, p, ⟨hppos⟩⟩) : PathBasisElement V))
            (fun _ _ _ => rfl))
        have hsum_zero : ∑ i : Unit, (2 : ℤ) •
            ((pathBasisVal ℤ ∘ fun _ : Unit =>
              (.inr (.inl ⟨r, w, p, ⟨hppos⟩⟩) : PathBasisElement V)) i) = 0 := by
          rw [Fintype.sum_unique]
          simp only [Function.comp_apply, pathBasisVal_inr_inl]
          rw [two_zsmul]
          calc realPath (k := ℤ) p + realPath (k := ℤ) p
              = realPath p - (-realPath p) := by abel
            _ = 0 := by rw [← h, sub_self]
        have h0 := hlin (fun _ => (2 : ℤ)) hsum_zero ()
        norm_num at h0
      · have hlin := Fintype.linearIndependent_iff.1
          ((linearIndependent_pathBasisVal ℤ V).comp
            (fun i : Bool => if i then (.inr (.inl ⟨r, w, p, ⟨hppos⟩⟩) : PathBasisElement V)
              else .inr (.inl ⟨r, w, q, ⟨hqpos⟩⟩))
            (by
              intro a b hab
              cases a <;> cases b <;> simp only [↓reduceIte, Bool.false_eq_true, Sum.inr.injEq,
                Sum.inl.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at hab ⊢
              · exact False.elim (hpq hab.1.symm)
              · exact False.elim (hpq hab.1)))
        have hsum_zero : ∑ i : Bool, (1 : ℤ) •
            ((pathBasisVal ℤ ∘ fun i : Bool =>
              if i then (.inr (.inl ⟨r, w, p, ⟨hppos⟩⟩) : PathBasisElement V)
              else .inr (.inl ⟨r, w, q, ⟨hqpos⟩⟩)) i) = 0 := by
          rw [Fintype.sum_bool]
          simp [h]
        have h0 := hlin (fun _ => (1 : ℤ)) hsum_zero true
        norm_num at h0

private theorem val_rootedProj_append {R : Type w} [CommRing R]
    (b : RootedPath V r) {w : V} (s : Quiver.Path b.terminus w) :
    (rootedProj (R := R) (b.append s)).1 =
      realPath (k := R) b.2 * (realPath s * ghostPath s) * ghostPath b.2 := by
  have aux : ∀ (wb : V) (pb : Quiver.Path r wb) (s' : Quiver.Path wb w),
      (rootedProj (R := R) (RootedPath.append ⟨wb, pb⟩ s')).1 =
        realPath (k := R) pb * (realPath s' * ghostPath s') * ghostPath pb := by
    intro wb pb s'
    rw [RootedPath.append_mk, val_rootedProj, realPath_comp, ghostPath_comp]
    simp only [mul_assoc]
  exact aux b.1 b.2 s

theorem repToAlgebra_compRep (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] (ψ φ : HigmanThompsonRep V r) :
    repToAlgebra R (HigmanThompsonRep.compRep ψ φ) = repToAlgebra R ψ * repToAlgebra R φ := by
  classical
  obtain ⟨C, hC₂, hC₃, hcomp⟩ := HigmanThompsonRep.compRep_eq_compAlongRefinement ψ φ
  let φ' := φ.restrictCod C hC₂
  let ψ' := ψ.restrictDom C hC₃
  have hφ_eq : repToAlgebra R φ' = repToAlgebra R φ := by
    have hC₂' : ∀ b ∈ φ.symm.domBasis.paths, ∃ c ∈ C.paths, b ≼ₚ c := hC₂
    rw [← star_star (repToAlgebra R φ'), star_repToAlgebra, HigmanThompsonRep.restrictCod_symm,
      repToAlgebra_restrictDom R φ.symm C hC₂', ← star_repToAlgebra, star_star]
  have hψ_eq : repToAlgebra R ψ' = repToAlgebra R ψ := repToAlgebra_restrictDom R ψ C hC₃
  rw [hcomp, ← hψ_eq, ← hφ_eq]
  rw [repToAlgebra_def,
    ← Equiv.sum_comp (HigmanThompsonRep.compAlongRefinementDomEquiv ψ φ C hC₂ hC₃)]
  rw [repToAlgebra_def, repToAlgebra_def]
  let eCod : C.paths ≃ φ'.codBasis.paths :=
    { toFun := fun c => ⟨c.1, (φ.restrictCod_codBasis C hC₂).symm ▸ c.2⟩
      invFun := fun c => ⟨c.1, (φ.restrictCod_codBasis C hC₂) ▸ c.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hφ'_sum :
      (∑ b : φ'.domBasis.paths,
        rootedPathPair (R := R) (φ'.applyBasis b)
          (rootedPathOfTerminus (φ'.terminus_applyBasis b))) =
      ∑ c : C.paths,
        let c' := eCod c
        rootedPathPair (R := R) c.1
          (rootedPathOfTerminus
            (r := r) (m := c.1) (n := (φ'.bij.symm c').1)
            ((congrArg RootedPath.terminus
              (φ.restrictCod_applyBasis_symm_bij C hC₂ c')).symm.trans
              (φ'.terminus_applyBasis (φ'.bij.symm c')))) := by
    refine (Equiv.sum_comp (eCod.trans φ'.bij.symm) (fun b : φ'.domBasis.paths =>
      rootedPathPair (R := R) (φ'.applyBasis b)
        (rootedPathOfTerminus (φ'.terminus_applyBasis b)))).symm.trans ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    exact rootedPathPair_congr_right
      (φ.restrictCod_applyBasis_symm_bij C hC₂ (eCod c))
      rfl _ _
  rw [hφ'_sum, Finset.sum_mul]
  have hrow : ∀ b : C.paths,
      rootedPathPair (R := R) (ψ'.applyBasis b)
          (rootedPathOfTerminus (ψ'.terminus_applyBasis b)) *
        (∑ c : C.paths,
          let c' := eCod c
          rootedPathPair (R := R) c.1
            (rootedPathOfTerminus
              (r := r) (m := c.1) (n := (φ'.bij.symm c').1)
              ((congrArg RootedPath.terminus
                (φ.restrictCod_applyBasis_symm_bij C hC₂ c')).symm.trans
                (φ'.terminus_applyBasis (φ'.bij.symm c'))))) =
      rootedPathPair (R := R)
        ((HigmanThompsonRep.compAlongRefinement ψ φ C hC₂ hC₃).applyBasis
          (HigmanThompsonRep.compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ b))
        (rootedPathOfTerminus
          ((HigmanThompsonRep.compAlongRefinement ψ φ C hC₂ hC₃).terminus_applyBasis
            (HigmanThompsonRep.compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ b))) := by
    intro b
    let b' := eCod b
    rw [Finset.mul_sum, Finset.sum_eq_single b]
    · dsimp only
      rw [rootedPathPair_rootedPathOfTerminus_mul_of_eq]
      have happ_eq :
          (HigmanThompsonRep.compAlongRefinement ψ φ C hC₂ hC₃).applyBasis
            (HigmanThompsonRep.compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ b) =
          ψ'.applyBasis b := by
        rw [HigmanThompsonRep.compAlongRefinement_applyBasis_domEquiv,
          HigmanThompsonRep.restrictDom_applyBasis]
      have hdom_eq :
          (HigmanThompsonRep.compAlongRefinementDomEquiv ψ φ C hC₂ hC₃ b).1 =
          (φ'.bij.symm b').1 := by
        rw [HigmanThompsonRep.compAlongRefinementDomEquiv_apply_val]
        exact (φ.restrictCod_symm_bij_apply_val C hC₂ b').symm
      have hterm_comp :
          (ψ'.applyBasis b).terminus = (φ'.bij.symm b').1.terminus :=
        (ψ'.terminus_applyBasis b).trans
          ((congrArg RootedPath.terminus
            (φ.restrictCod_applyBasis_symm_bij C hC₂ b')).symm.trans
            (φ'.terminus_applyBasis (φ'.bij.symm b')))
      have hpath_eq :
          (ψ'.terminus_applyBasis b ▸
            rootedPathOfTerminus (r := r) (m := b.1) (n := (φ'.bij.symm b').1)
              ((congrArg RootedPath.terminus
                (φ.restrictCod_applyBasis_symm_bij C hC₂ b')).symm.trans
                (φ'.terminus_applyBasis (φ'.bij.symm b')))) =
          rootedPathOfTerminus (r := r) (m := ψ'.applyBasis b) (n := (φ'.bij.symm b').1)
            hterm_comp := by
        have haux : ∀ (m₁ m₂ n : RootedPath V r) (h₁ : m₁.terminus = m₂.terminus)
            (h₂ : m₂.terminus = n.terminus),
            h₁ ▸ rootedPathOfTerminus h₂ = rootedPathOfTerminus (h₁.trans h₂) := by
          intro m₁ m₂ n h₁ h₂
          rcases m₁ with ⟨w₁, p₁⟩
          rcases m₂ with ⟨w₂, p₂⟩
          rcases n with ⟨wn, pn⟩
          rw [RootedPath.terminus_mk] at h₁ h₂
          subst h₁
          subst h₂
          rfl
        exact haux (ψ'.applyBasis b) b.1 (φ'.bij.symm b').1 (ψ'.terminus_applyBasis b)
          ((congrArg RootedPath.terminus
            (φ.restrictCod_applyBasis_symm_bij C hC₂ b')).symm.trans
            (φ'.terminus_applyBasis (φ'.bij.symm b')))
      rw [hpath_eq, ← rootedMonomial_of_eq hterm_comp, ← rootedMonomial_of_eq, happ_eq, hdom_eq]
    · intro c _ hne
      dsimp only
      exact rootedPathPair_rootedPathOfTerminus_mul_of_ne C b.2 c.2
        (fun h => hne (Subtype.ext h.symm)) (ψ'.applyBasis b) (ψ'.terminus_applyBasis b) _
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b))
  symm
  exact Finset.sum_congr rfl fun b _ => hrow b

/-- **Lemma 6 (`ch4-lem6`, map)**: The canonical group homomorphism
`i : HT(T(G, r)) →* U(L_R(G, r))` sending `[φ]` to `∑ b ∈ B, φ(b) b*`. -/
noncomputable def embedHT (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    HigmanThompsonGroup V r →* unitary (RootedLeavittPathAlgebra R V r) where
  toFun g := repToUnitary R (HigmanThompsonGroup.exists_rep g).choose
  map_one' := by
    let φ₁ := (HigmanThompsonGroup.exists_rep (1 : HigmanThompsonGroup V r)).choose
    have hrep : φ₁.toGroup = 1 :=
      (HigmanThompsonGroup.exists_rep (1 : HigmanThompsonGroup V r)).choose_spec
    rw [← HigmanThompsonRep.toGroup_id (r := r), HigmanThompsonRep.toGroup_eq_iff,
      HigmanThompsonRep.equivRel_iff_almostAutRep] at hrep
    change repToUnitary R φ₁ = 1
    rw [repToUnitary_eq_of_equivRel R hrep]
    exact Subtype.ext (by
      rw [repToUnitary_coe, repToAlgebra_id R (MaximalBasis.root r), OneMemClass.coe_one])
  map_mul' g₁ g₂ := by
    let φ₁ := (HigmanThompsonGroup.exists_rep g₁).choose
    let φ₂ := (HigmanThompsonGroup.exists_rep g₂).choose
    let φ₁₂ := (HigmanThompsonGroup.exists_rep (g₁ * g₂)).choose
    have h₁ : φ₁.toGroup = g₁ := (HigmanThompsonGroup.exists_rep g₁).choose_spec
    have h₂ : φ₂.toGroup = g₂ := (HigmanThompsonGroup.exists_rep g₂).choose_spec
    have h₁₂ : φ₁₂.toGroup = g₁ * g₂ := (HigmanThompsonGroup.exists_rep (g₁ * g₂)).choose_spec
    have hcomp : HigmanThompsonRep.EquivRel φ₁₂ (HigmanThompsonRep.compRep φ₁ φ₂) := by
      rw [← HigmanThompsonRep.toGroup_eq_iff, HigmanThompsonRep.toGroup_compRep, h₁, h₂, h₁₂]
    rw [HigmanThompsonRep.equivRel_iff_almostAutRep] at hcomp
    change repToUnitary R φ₁₂ = repToUnitary R φ₁ * repToUnitary R φ₂
    rw [repToUnitary_eq_of_equivRel R hcomp]
    apply Subtype.ext
    rw [Submonoid.coe_mul, repToUnitary_coe, repToUnitary_coe, repToUnitary_coe,
      repToAlgebra_compRep R φ₁ φ₂]

@[simp]
theorem embedHT_toGroup (R : Type w) [CommRing R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) :
    embedHT R φ.toGroup = repToUnitary R φ := by
  have heq : HigmanThompsonRep.EquivRel
      (HigmanThompsonGroup.exists_rep φ.toGroup).choose φ := by
    rw [← HigmanThompsonRep.toGroup_eq_iff]
    exact (HigmanThompsonGroup.exists_rep φ.toGroup).choose_spec
  rw [HigmanThompsonRep.equivRel_iff_almostAutRep] at heq
  exact repToUnitary_eq_of_equivRel R heq

/-- **Lemma 6 (`ch4-lem6`, injectivity)**: Over any nontrivial commutative ring `R` (on a
sinkless graph), `embedHT R : HT(T(G, r)) →* U(L_R(G, r))` is injective. -/
theorem embedHT_injective (R : Type w) [CommRing R] [Nontrivial R]
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    Function.Injective (embedHT R (V := V) (r := r)) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro g hg
  obtain ⟨φ, rfl⟩ := HigmanThompsonGroup.exists_rep g
  rw [MonoidHom.mem_ker, embedHT_toGroup] at hg
  have halg : repToAlgebra R φ = 1 := by
    simpa [repToUnitary_coe] using congrArg Subtype.val hg
  have hstar : repToAlgebra R φ.symm = 1 := by
    rw [← star_repToAlgebra, halg, star_one]
  rw [← HigmanThompsonRep.toGroup_id (r := r), HigmanThompsonRep.toGroup_eq_iff,
    HigmanThompsonRep.equivRel_iff_almostAutRep, AlmostAutRep.equivRel_iff]
  have hφ_dom : generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) ⊆
      φ.toAlmostAutRep.domain := fun _ hx => by
    rw [HigmanThompsonRep.toAlmostAutRep_domain]
    exact hx
  have hψ_dom : generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)) ⊆
      (HigmanThompsonRep.id (MaximalBasis.root r)).toAlmostAutRep.domain := fun q _ => by
    rw [HigmanThompsonRep.toAlmostAutRep_domain, HigmanThompsonRep.id_domBasis,
      mem_generatedSubspace_iff]
    exact ⟨RootedPath.nil r, by simp [MaximalBasis.paths_root],
      IsPrefix.of_append q.2 (RootedPath.nil_append q.2).symm⟩
  refine ⟨generatedSubspace (φ.domBasis.paths : Set (RootedPath V r)),
    φ.domBasis.isCofiniteSubspace, hφ_dom, hψ_dom, fun p => ?_⟩
  have hp := p.2
  rw [mem_generatedSubspace_iff] at hp
  obtain ⟨b, hbB, hbp⟩ := hp
  obtain ⟨s, hq_eq⟩ := hbp.exists_append
  let b₀ : φ.domBasis.paths := ⟨b, Finset.mem_coe.1 hbB⟩
  have h1 := congrArg (fun a : RootedLeavittPathAlgebra R V r =>
    ghostPath (k := R) b₀.1.2 * a.1) hstar
  rw [RootedLeavittPathAlgebra.val_one, ghostPath_mul_vertex] at h1
  have hrhs : ghostPath (k := R) b₀.1.2 * (repToAlgebra R φ.symm).1 =
      ghostPath (k := R) (φ.applyBasis b₀).2 := by
    have hsum : (repToAlgebra R φ.symm).1 =
        (∑ b : φ.domBasis.paths,
          rootedPathPair (R := R) (φ.symm.applyBasis (φ.bij b))
            (rootedPathOfTerminus (φ.symm.terminus_applyBasis (φ.bij b)))).1 := by
      rw [repToAlgebra_def]
      exact congrArg Subtype.val ((Equiv.sum_comp φ.bij (fun c : φ.codBasis.paths =>
        rootedPathPair (R := R) (φ.symm.applyBasis c)
          (rootedPathOfTerminus (φ.symm.terminus_applyBasis c)))).symm)
    rw [hsum, RootedLeavittPathAlgebra.val_sum, Finset.mul_sum, Finset.sum_eq_single b₀]
    · have hpair_eq :
          rootedPathPair (R := R) (φ.symm.applyBasis (φ.bij b₀))
            (rootedPathOfTerminus (φ.symm.terminus_applyBasis (φ.bij b₀))) =
          rootedPathPair (R := R) b₀.1
            (rootedPathOfTerminus (r := r) (m := b₀.1) (n := φ.applyBasis b₀)
              (φ.terminus_applyBasis b₀).symm) :=
        rootedPathPair_congr_right (φ.symm_applyBasis_bij b₀) rfl _ _
      have aux : ∀ (m n : RootedPath V r) (hm : m.terminus = n.terminus),
          ghostPath (k := R) m.2 * (rootedPathPair (R := R) m (rootedPathOfTerminus hm)).1 =
            ghostPath (k := R) n.2 := by
        rintro ⟨wm, pm⟩ ⟨wn, pn⟩ hm
        rw [RootedPath.terminus_mk, RootedPath.terminus_mk] at hm
        subst hm
        rw [val_rootedPathPair, rootedPathOfTerminus_mk, ← mul_assoc,
          ghostPath_mul_realPath_self]
        exact vertex_mul_ghostPath pn
      rw [hpair_eq]
      exact aux b₀.1 (φ.applyBasis b₀) _
    · intro b₁ _ hne
      have hpair_eq :
          rootedPathPair (R := R) (φ.symm.applyBasis (φ.bij b₁))
            (rootedPathOfTerminus (φ.symm.terminus_applyBasis (φ.bij b₁))) =
          rootedPathPair (R := R) b₁.1
            (rootedPathOfTerminus (r := r) (m := b₁.1) (n := φ.applyBasis b₁)
              (φ.terminus_applyBasis b₁).symm) :=
        rootedPathPair_congr_right (φ.symm_applyBasis_bij b₁) rfl _ _
      rw [hpair_eq, val_rootedPathPair, ← mul_assoc (ghostPath (k := R) b₀.1.2),
        ghostPath_mul_realPath_of_ne φ.domBasis b₀.2 b₁.2 (fun h => hne (Subtype.ext h.symm)),
        zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b₀))
  rw [hrhs] at h1
  have hpath_eq : φ.applyBasis b₀ = b₀.1 := by
    have ht := φ.terminus_applyBasis b₀
    rcases hφb : φ.applyBasis b₀ with ⟨wφ, pφ⟩
    rcases b₀ with ⟨⟨wb₀, pb₀⟩, hb₀B⟩
    rw [hφb, RootedPath.terminus_mk, RootedPath.terminus_mk] at ht
    subst ht
    rw [hφb] at h1
    exact Sigma.ext rfl (heq_of_eq (path_eq_of_ghostPath_eq (R := R) h1))
  rw [HigmanThompsonRep.toAlmostAutRep_toEquiv_apply,
    HigmanThompsonRep.toAlmostAutRep_toEquiv_apply]
  have hid_p : (HigmanThompsonRep.id (MaximalBasis.root r)).applyPath (hψ_dom p.2) = p.1 :=
    HigmanThompsonRep.id_applyPath (MaximalBasis.root r) _
  have hφ_p : φ.applyPath (hφ_dom p.2) =
      (φ.applyBasis b₀).append (transportPath (φ.terminus_eq b₀) s) :=
    φ.applyPath_append_of_eq b₀ s _ hq_eq
  rw [hid_p, hφ_p]
  have hcongr : ∀ {x₁ : RootedPath V r} (hx : x₁ = b₀.1)
      (h₁ : b₀.1.terminus = x₁.terminus) (s' : Quiver.Path b₀.1.terminus p.1.terminus),
      x₁.append (transportPath h₁ s') = b₀.1.append s' := by
    intro _ hx _ _
    subst hx
    rfl
  exact (hcongr hpath_eq _ s).trans hq_eq.symm

end EmbedHT

/-! ### 2. Diagonal unitaries `DU(L_ℤ(G, r))`, Lemma 7 (`ch4-lem7`), and semidirect product -/

section DiagonalAndSplitExact

variable {V : Type u} [Quiver.{v} V] {r : V}

/-- Predicate characterizing diagonal unitary elements `∑ b ∈ B, κ_b b b*` (`κ_b ∈ {1, -1}`)
in `U(L_ℤ(G, r))`. -/
def IsDiagonalUnitary (x : unitary (RootedLeavittPathAlgebra ℤ V r)) : Prop :=
  ∃ (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)),
    (x : RootedLeavittPathAlgebra ℤ V r) =
      ∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1

theorem isDiagonalUnitary_def (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    IsDiagonalUnitary x =
      ∃ (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)),
        (x : RootedLeavittPathAlgebra ℤ V r) =
          ∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1 := by
  rfl

theorem isDiagonalUnitary_iff (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    IsDiagonalUnitary x ↔
      ∃ (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)),
        (x : RootedLeavittPathAlgebra ℤ V r) =
          ∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1 := by
  rfl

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

theorem IsDiagonalUnitary.refine [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    {x : unitary (RootedLeavittPathAlgebra ℤ V r)}
    {B : MaximalBasis V r} {κ : B.paths → ({1, -1} : Set ℤ)}
    (hx : (x : RootedLeavittPathAlgebra ℤ V r) =
      ∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1)
    (C : MaximalBasis V r) (hBC : ∀ b ∈ B.paths, ∃ c ∈ C.paths, b ≼ₚ c) :
    ∃ κ' : C.paths → ({1, -1} : Set ℤ),
      (x : RootedLeavittPathAlgebra ℤ V r) =
        ∑ c : C.paths, (κ' c).1 • rootedProj (R := ℤ) c.1 := by
  classical
  have hC_sub : (C.paths : Set (RootedPath V r)) ⊆
      generatedSubspace (B.paths : Set (RootedPath V r)) := by
    intro c hc
    obtain ⟨b, hbB, hbc⟩ := B.maximal c
    rcases hbc with hle | hge
    · exact mem_generatedSubspace_iff.2 ⟨b, hbB, hle⟩
    · obtain ⟨c', hc'C, hbc'⟩ := hBC b hbB
      obtain rfl := C.independent.eq_of_le hc hc'C (hge.trans hbc')
      obtain rfl := IsPrefix.antisymm hge hbc'
      exact mem_generatedSubspace_self hbB
  let κ' : C.paths → ({1, -1} : Set ℤ) := fun c =>
    κ ⟨B.prefixOf (hC_sub c.2), B.prefixOf_mem (hC_sub c.2)⟩
  refine ⟨κ', hx.trans ?_⟩
  have hsplit_b : ∀ b : B.paths,
      rootedProj (R := ℤ) b.1 =
        ∑ s : (C.suffixBasis b.1 (hBC b.1 b.2)).paths,
          rootedProj (R := ℤ) (b.1.append s.1.2) := by
    intro b
    apply Subtype.ext
    have h1 := congrArg (fun a : RootedLeavittPathAlgebra ℤ V b.1.terminus =>
      realPath (k := ℤ) b.1.2 * a.1 * ghostPath b.1.2)
      (sum_rootedProj_eq_one ℤ (C.suffixBasis b.1 (hBC b.1 b.2)))
    simp only [RootedLeavittPathAlgebra.val_one, RootedLeavittPathAlgebra.val_sum,
      val_rootedProj, Finset.mul_sum, Finset.sum_mul] at h1
    rw [val_rootedProj]
    have h2 : realPath (k := ℤ) b.1.2 * vertex b.1.terminus * ghostPath b.1.2 =
        realPath b.1.2 * ghostPath b.1.2 := by
      have hrm : realPath (k := ℤ) b.1.2 * vertex b.1.terminus = realPath b.1.2 := by
        rcases b.1 with ⟨wb, pb⟩
        exact realPath_mul_vertex pb
      rw [hrm]
    rw [← h2, ← h1, RootedLeavittPathAlgebra.val_sum, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun s _ => ?_
    exact (val_rootedProj_append b.1 s.1.2).symm
  simp_rw [hsplit_b, Finset.smul_sum]
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun bs => ⟨bs.1.1.append bs.2.1.2,
      (C.mem_suffixBasis_iff bs.1.1 (hBC bs.1.1 bs.1.2) bs.2.1).1 bs.2.2⟩)
    (fun c =>
      let b : B.paths := ⟨B.prefixOf (hC_sub c.2), B.prefixOf_mem (hC_sub c.2)⟩
      let s : RootedPath V b.1.terminus := ⟨c.1.terminus, B.suffixOf (hC_sub c.2)⟩
      have hs_eq : b.1.append s.2 = c.1 := B.prefixOf_append_suffixOf (hC_sub c.2)
      ⟨b, ⟨s, (C.mem_suffixBasis_iff b.1 (hBC b.1 b.2) s).2 (hs_eq.symm ▸ c.2)⟩⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ => Finset.mem_univ _)
    (fun ⟨b, s⟩ _ => by
      have hc_mem : b.1.append s.1.2 ∈ C.paths :=
        (C.mem_suffixBasis_iff b.1 (hBC b.1 b.2) s.1).1 s.2
      let b' : B.paths := ⟨B.prefixOf (hC_sub hc_mem), B.prefixOf_mem (hC_sub hc_mem)⟩
      have hb_eq : b' = b :=
        Subtype.ext (B.prefixOf_unique (hC_sub hc_mem) b.2 (IsPrefix.append_right b.1 s.1.2)).symm
      exact sigma_suffixBasis_ext hBC hb_eq (B.prefixOf_append_suffixOf (hC_sub hc_mem)))
    (fun c _ => Subtype.ext (B.prefixOf_append_suffixOf (hC_sub c.2)))
    (fun ⟨b, s⟩ _ => by
      have hc_mem : b.1.append s.1.2 ∈ C.paths :=
        (C.mem_suffixBasis_iff b.1 (hBC b.1 b.2) s.1).1 s.2
      have hb_eq : (⟨B.prefixOf (hC_sub hc_mem), B.prefixOf_mem (hC_sub hc_mem)⟩ : B.paths) = b :=
        Subtype.ext (B.prefixOf_unique (hC_sub hc_mem) b.2 (IsPrefix.append_right b.1 s.1.2)).symm
      dsimp only [κ']
      rw [hb_eq])

/-- The normal subgroup `DU(L_ℤ(G, r)) ◁ U(L_ℤ(G, r))` of diagonal unitary elements. -/
noncomputable def diagonalUnitarySubgroup (V : Type u) [Quiver.{v} V] (r : V)
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] :
    Subgroup (unitary (RootedLeavittPathAlgebra ℤ V r)) where
  carrier := { x | IsDiagonalUnitary x }
  one_mem' := ⟨MaximalBasis.root r, fun _ => ⟨1, Or.inl rfl⟩, by
    rw [OneMemClass.coe_one, ← sum_rootedProj_eq_one ℤ (MaximalBasis.root r),
      ← Finset.sum_coe_sort (MaximalBasis.root r).paths]
    refine Finset.sum_congr rfl fun b _ => by simp⟩
  mul_mem' := by
    rintro x₁ x₂ ⟨B₁, κ₁, hx₁⟩ ⟨B₂, κ₂, hx₂⟩
    obtain ⟨C, hC₁, hC₂⟩ := MaximalBasis.exists_common_refinement B₁ B₂
    obtain ⟨κ₁', hx₁'⟩ := IsDiagonalUnitary.refine hx₁ C hC₁
    obtain ⟨κ₂', hx₂'⟩ := IsDiagonalUnitary.refine hx₂ C hC₂
    refine ⟨C, fun c => ⟨(κ₁' c).1 * (κ₂' c).1, by
      rcases (κ₁' c).2 with h1 | h1 <;> rcases (κ₂' c).2 with h2 | h2 <;>
        rw [h1, h2] <;> simp⟩, ?_⟩
    rw [Submonoid.coe_mul, hx₁', hx₂', Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c₁]
    · rw [smul_mul_smul_comm]
      congr 1
      exact rootedPathPair_mul_rootedPathPair_of_eq c₁.1 c₁.1 rfl c₁.1.2
    · intro c₂ _ hne
      rw [smul_mul_smul_comm, rootedProj_mul_of_ne C c₁.2 c₂.2 (fun h => hne (Subtype.ext h.symm)),
        smul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ c₁))
  inv_mem' := by
    rintro x ⟨B, κ, hx⟩
    refine ⟨B, κ, ?_⟩
    rw [← Unitary.star_eq_inv, Unitary.coe_star, hx, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [star_smul, star_rootedProj]
    rfl

@[simp]
theorem mem_diagonalUnitarySubgroup_iff [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    x ∈ diagonalUnitarySubgroup V r ↔ IsDiagonalUnitary x :=
  Iff.rfl

private theorem diagonalUnitaryVal_star_self
    (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)) :
    star (∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1) =
      ∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1 := by
  rw [star_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [star_smul, star_rootedProj]
  rfl

private theorem diagonalUnitaryVal_mul_self [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)) :
    (∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1) *
        (∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1) = 1 := by
  rw [Finset.sum_mul]
  have hdiag : ∀ b₁ : B.paths,
      (κ b₁).1 • rootedProj (R := ℤ) b₁.1 *
        (∑ b₂ : B.paths, (κ b₂).1 • rootedProj (R := ℤ) b₂.1) =
      rootedProj (R := ℤ) b₁.1 := by
    intro b₁
    rw [Finset.mul_sum, Finset.sum_eq_single b₁]
    · have hsq : rootedProj (R := ℤ) b₁.1 * rootedProj (R := ℤ) b₁.1 = rootedProj b₁.1 :=
        rootedPathPair_mul_rootedPathPair_of_eq b₁.1 b₁.1 rfl b₁.1.2
      rw [smul_mul_smul_comm, hsq]
      rcases (κ b₁).2 with h | h <;> rw [h] <;> simp
    · intro b₂ _ hne
      rw [smul_mul_smul_comm, rootedProj_mul_of_ne B b₁.2 b₂.2 (fun h => hne (Subtype.ext h.symm)),
        smul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ b₁))
  simp_rw [hdiag]
  rw [Finset.sum_coe_sort B.paths (fun b => rootedProj (R := ℤ) b)]
  exact sum_rootedProj_eq_one ℤ B

/-- Construct the diagonal unitary element `∑ b ∈ B, κ_b b b* ∈ DU(L_ℤ(G, r))`. -/
noncomputable def diagonalUnitaryOfSigns [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)) :
    diagonalUnitarySubgroup V r :=
  ⟨⟨∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1,
    by rw [diagonalUnitaryVal_star_self]; exact diagonalUnitaryVal_mul_self B κ,
    by rw [diagonalUnitaryVal_star_self]; exact diagonalUnitaryVal_mul_self B κ⟩,
    ⟨B, κ, rfl⟩⟩

@[simp]
theorem coe_diagonalUnitaryOfSigns [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (B : MaximalBasis V r) (κ : B.paths → ({1, -1} : Set ℤ)) :
    ((diagonalUnitaryOfSigns B κ).1 : RootedLeavittPathAlgebra ℤ V r) =
      ∑ b : B.paths, (κ b).1 • rootedProj (R := ℤ) b.1 := by
  rfl

theorem repToUnitary_mul_diagonalUnitaryOfSigns [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) (κ : φ.domBasis.paths → ({1, -1} : Set ℤ)) :
    ((repToUnitary ℤ φ * (diagonalUnitaryOfSigns φ.domBasis κ).1 :
        unitary (RootedLeavittPathAlgebra ℤ V r)) : RootedLeavittPathAlgebra ℤ V r) =
      ∑ b : φ.domBasis.paths,
        (κ b).1 • rootedPathPair (R := ℤ) (φ.applyBasis b) (φ.terminus_eq b ▸ b.1.2) := by
  rw [Submonoid.coe_mul, repToUnitary_coe, repToAlgebra_def, coe_diagonalUnitaryOfSigns,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single b₁]
  · rw [mul_smul_comm]
    congr 1
    exact rootedPathPair_rootedPathOfTerminus_mul_of_eq (φ.applyBasis b₁) b₁.1
      (φ.terminus_applyBasis b₁) b₁.1.2
  · intro b₂ _ hne
    rw [mul_smul_comm, rootedPathPair_rootedPathOfTerminus_mul_rootedProj_of_ne φ.domBasis
      b₁.2 b₂.2 (fun h => hne (Subtype.ext h.symm)) (φ.applyBasis b₁)
      (φ.terminus_applyBasis b₁), smul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ b₁))

theorem exists_rep_mul_diagonal_of_mem_unitary [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    ∃ (φ : HigmanThompsonRep V r) (d : diagonalUnitarySubgroup V r),
      x = repToUnitary ℤ φ * d.1 := by
  obtain ⟨φ, κ, hx⟩ := exists_rep_signs_of_mem_unitary x
  refine ⟨φ, diagonalUnitaryOfSigns φ.domBasis κ, Subtype.ext ?_⟩
  rw [hx, repToUnitary_mul_diagonalUnitaryOfSigns]

theorem conj_repToUnitary_mem_diagonal [∀ v : V, Finite (Σ w : V, v ⟶ w)]
    (φ : HigmanThompsonRep V r) {d : unitary (RootedLeavittPathAlgebra ℤ V r)}
    (hd : d ∈ diagonalUnitarySubgroup V r) :
    repToUnitary ℤ φ * d * (repToUnitary ℤ φ)⁻¹ ∈ diagonalUnitarySubgroup V r := by
  rcases hd with ⟨B, κ, hd⟩
  obtain ⟨C, hC₁, hC₂⟩ := MaximalBasis.exists_common_refinement φ.domBasis B
  obtain ⟨κ', hd'⟩ := IsDiagonalUnitary.refine hd C hC₂
  let φ' := φ.restrictDom C hC₁
  have hφ_eq : repToUnitary ℤ φ = repToUnitary ℤ φ' := by
    apply Subtype.ext
    rw [repToUnitary_coe, repToUnitary_coe, repToAlgebra_restrictDom ℤ φ C hC₁]
  rw [hφ_eq]
  refine ⟨φ'.codBasis, fun c' => κ' (φ'.bij.symm c'), ?_⟩
  rw [Submonoid.coe_mul, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star,
    repToUnitary_coe]
  have hd'' : (d : RootedLeavittPathAlgebra ℤ V r) =
      ∑ c : φ'.domBasis.paths, (κ' c).1 • rootedProj (R := ℤ) c.1 := hd'
  have hstep1 : repToAlgebra ℤ φ' * (d : RootedLeavittPathAlgebra ℤ V r) =
      ∑ c : φ'.domBasis.paths, (κ' c).1 •
        rootedPathPair (R := ℤ) (φ'.applyBasis c)
          (rootedPathOfTerminus (φ'.terminus_applyBasis c)) := by
    rw [repToAlgebra_def, hd'', Finset.sum_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single c₁]
    · rw [mul_smul_comm]
      congr 1
      exact rootedPathPair_rootedPathOfTerminus_mul_of_eq (φ'.applyBasis c₁) c₁.1
        (φ'.terminus_applyBasis c₁) c₁.1.2
    · intro c₂ _ hne
      rw [mul_smul_comm, rootedPathPair_rootedPathOfTerminus_mul_rootedProj_of_ne φ'.domBasis
        c₁.2 c₂.2 (fun h => hne (Subtype.ext h.symm)) (φ'.applyBasis c₁)
        (φ'.terminus_applyBasis c₁), smul_zero]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ c₁))
  rw [hstep1, repToAlgebra_def, star_sum, Finset.sum_mul]
  rw [← Equiv.sum_comp φ'.bij (fun c' : φ'.codBasis.paths =>
    (κ' (φ'.bij.symm c')).1 • rootedProj (R := ℤ) c'.1)]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  rw [Equiv.symm_apply_apply, Finset.mul_sum, Finset.sum_eq_single c₁]
  · rw [smul_mul_assoc, star_rootedPathPair_rootedPathOfTerminus]
    congr 1
    rw [rootedPathPair_rootedPathOfTerminus_mul_symm (φ'.applyBasis c₁) c₁.1
      (φ'.terminus_applyBasis c₁), ← φ'.applyBasis_def c₁]
  · intro c₂ _ hne
    rw [smul_mul_assoc, star_rootedPathPair_rootedPathOfTerminus,
      rootedPathPair_rootedPathOfTerminus_mul_of_ne φ'.domBasis c₁.2 c₂.2
        (fun h => hne (Subtype.ext h.symm)) (φ'.applyBasis c₁)
        (φ'.terminus_applyBasis c₁) (rootedPathOfTerminus (φ'.terminus_applyBasis c₂).symm),
      smul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ c₁))

scoped instance diagonalUnitarySubgroup_normal [∀ v : V, Finite (Σ w : V, v ⟶ w)] :
    (diagonalUnitarySubgroup V r).Normal where
  conj_mem := by
    intro d hd u
    obtain ⟨φ, du, rfl⟩ := exists_rep_mul_diagonal_of_mem_unitary u
    have h1 : (repToUnitary ℤ φ * du.1) * d * (repToUnitary ℤ φ * du.1)⁻¹ =
        repToUnitary ℤ φ * (du.1 * d * du.1⁻¹) * (repToUnitary ℤ φ)⁻¹ := by
      group
    rw [h1]
    exact conj_repToUnitary_mem_diagonal φ
      ((diagonalUnitarySubgroup V r).mul_mem
        ((diagonalUnitarySubgroup V r).mul_mem du.2 hd)
        ((diagonalUnitarySubgroup V r).inv_mem du.2))

theorem embedHT_mem_diagonalUnitarySubgroup_iff
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    (g : HigmanThompsonGroup V r) :
    embedHT ℤ g ∈ diagonalUnitarySubgroup V r ↔ g = 1 := by
  refine ⟨fun hg => ?_, fun h => by rw [h, map_one]; exact (diagonalUnitarySubgroup V r).one_mem⟩
  obtain ⟨φ, rfl⟩ := HigmanThompsonGroup.exists_rep g
  rw [embedHT_toGroup, mem_diagonalUnitarySubgroup_iff] at hg
  rcases hg with ⟨B, κ, hd⟩
  obtain ⟨C, hC₁, hC₂⟩ := MaximalBasis.exists_common_refinement φ.domBasis B
  obtain ⟨κ', hd'⟩ := IsDiagonalUnitary.refine hd C hC₂
  let φ' := φ.restrictDom C hC₁
  let κ'' : φ'.domBasis.paths → ({1, -1} : Set ℤ) := fun c =>
    κ' ⟨c.1, (φ.restrictDom_domBasis C hC₁) ▸ c.2⟩
  have halg : repToAlgebra ℤ φ' =
      ∑ c : φ'.domBasis.paths, (κ'' c).1 • rootedProj (R := ℤ) c.1 := by
    rw [repToAlgebra_restrictDom ℤ φ C hC₁, ← repToUnitary_coe ℤ φ, hd']
    let eDom : φ'.domBasis.paths ≃ C.paths :=
      { toFun := fun c => ⟨c.1, (φ.restrictDom_domBasis C hC₁) ▸ c.2⟩
        invFun := fun c => ⟨c.1, (φ.restrictDom_domBasis C hC₁).symm ▸ c.2⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
    exact (Equiv.sum_comp eDom
      (fun c : C.paths => (κ' c).1 • rootedProj (R := ℤ) c.1)).symm
  have val_zsmul : ∀ (a : ℤ) (y : RootedLeavittPathAlgebra ℤ V r),
      (a • y).1 = a • y.1 := fun _ _ => rfl
  have h1 : embedHT ℤ φ'.toGroup = 1 := by
    rw [embedHT_toGroup]
    apply Subtype.ext
    rw [repToUnitary_coe, OneMemClass.coe_one, halg, ← sum_rootedProj_eq_one ℤ φ'.domBasis,
      ← Finset.sum_coe_sort φ'.domBasis.paths]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    have hmul_lhs : (repToAlgebra ℤ φ').1 * realPath (k := ℤ) c₀.1.2 =
        (rootedPathPair (R := ℤ) (φ'.applyBasis c₀)
          (rootedPathOfTerminus (φ'.terminus_applyBasis c₀))).1 *
            realPath (k := ℤ) c₀.1.2 := by
      rw [repToAlgebra_def, RootedLeavittPathAlgebra.val_sum, Finset.sum_mul]
      refine Finset.sum_eq_single c₀ ?_ ?_
      · intro c _ hne
        rw [val_rootedPathPair, mul_assoc,
          ghostPath_rootedPathOfTerminus_mul_realPath_of_ne φ'.domBasis c.2 c₀.2
            (fun h => hne (Subtype.ext h)) (φ'.terminus_applyBasis c),
          mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ c₀))
    have hmul_rhs : (∑ c : φ'.domBasis.paths, (κ'' c).1 • rootedProj (R := ℤ) c.1).1 *
          realPath (k := ℤ) c₀.1.2 =
        ((κ'' c₀).1 • rootedProj (R := ℤ) c₀.1).1 * realPath (k := ℤ) c₀.1.2 := by
      rw [RootedLeavittPathAlgebra.val_sum, Finset.sum_mul]
      refine Finset.sum_eq_single c₀ ?_ ?_
      · intro c _ hne
        rw [val_zsmul, val_rootedProj, smul_mul_assoc, mul_assoc,
          ghostPath_mul_realPath_of_ne φ'.domBasis c.2 c₀.2 (fun h => hne (Subtype.ext h)),
          mul_zero, smul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ c₀))
    have hmul := hmul_lhs.symm.trans ((congrArg (fun a : RootedLeavittPathAlgebra ℤ V r =>
      a.1 * realPath (k := ℤ) c₀.1.2) halg).trans hmul_rhs)
    have hκ1 : (κ'' c₀).1 = 1 := by
      rcases (κ'' c₀).2 with h | h
      · exact h
      · exfalso
        have hterm_φ := φ'.terminus_applyBasis c₀
        rcases hφc : φ'.applyBasis c₀ with ⟨wφ, pφ⟩
        rcases c₀ with ⟨⟨wc₀, pc₀⟩, hc₀C⟩
        rw [hφc, RootedPath.terminus_mk, RootedPath.terminus_mk] at hterm_φ
        subst hterm_φ
        have hpair_lhs :
            (rootedPathPair (R := ℤ) (φ'.applyBasis ⟨⟨wφ, pc₀⟩, hc₀C⟩)
              (rootedPathOfTerminus (φ'.terminus_applyBasis ⟨⟨wφ, pc₀⟩, hc₀C⟩))).1 =
            realPath (k := ℤ) pφ * ghostPath pc₀ := by
          have aux : ∀ (m : RootedPath V r) (hm : m = ⟨wφ, pφ⟩)
              (ht' : RootedPath.terminus (V := V) (r := r) m =
                RootedPath.terminus (V := V) (r := r) ⟨wφ, pc₀⟩),
              (rootedPathPair (R := ℤ) m (rootedPathOfTerminus ht')).1 =
                realPath (k := ℤ) pφ * ghostPath pc₀ := by
            rintro m rfl ht'
            rw [val_rootedPathPair, rootedPathOfTerminus_mk]
            rfl
          exact aux _ hφc _
        rw [hpair_lhs, val_zsmul, val_rootedProj] at hmul
        change realPath (k := ℤ) pφ * ghostPath pc₀ * realPath pc₀ =
          (κ'' ⟨⟨wφ, pc₀⟩, hc₀C⟩).1 • (realPath (k := ℤ) pc₀ * ghostPath pc₀) *
            realPath pc₀ at hmul
        rw [mul_assoc (realPath (k := ℤ) pφ), ghostPath_mul_realPath_self, realPath_mul_vertex,
          smul_mul_assoc, mul_assoc (realPath (k := ℤ) pc₀), ghostPath_mul_realPath_self,
          realPath_mul_vertex, h, neg_one_smul] at hmul
        exact false_of_realPath_eq_neg hmul
    rw [hκ1, one_smul]
  have hφ'_eq_1 : φ'.toGroup = 1 := embedHT_injective ℤ (h1.trans (map_one _).symm)
  have hφ_eq_φ' : φ'.toGroup = φ.toGroup := by
    rw [HigmanThompsonRep.toGroup_eq_iff, HigmanThompsonRep.equivRel_iff_almostAutRep]
    exact φ.toAlmostAutRep_restrictDom C hC₁
  exact hφ_eq_φ'.symm.trans hφ'_eq_1

theorem exists_unique_decomp_mem_unitary
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    (x : unitary (RootedLeavittPathAlgebra ℤ V r)) :
    ∃! g : HigmanThompsonGroup V r, ∃ d : diagonalUnitarySubgroup V r, x = embedHT ℤ g * d.1 := by
  obtain ⟨φ, d, hx⟩ := exists_rep_mul_diagonal_of_mem_unitary x
  rw [← embedHT_toGroup ℤ φ] at hx
  refine ⟨φ.toGroup, ⟨d, hx⟩, ?_⟩
  rintro g' ⟨d', hx'⟩
  have hmem : embedHT ℤ (g'⁻¹ * φ.toGroup) ∈ diagonalUnitarySubgroup V r := by
    have heq : embedHT ℤ (g'⁻¹ * φ.toGroup) = d'.1 * d.1⁻¹ := by
      rw [map_mul, map_inv]
      calc (embedHT ℤ g')⁻¹ * embedHT ℤ φ.toGroup
          = (embedHT ℤ g')⁻¹ * (embedHT ℤ φ.toGroup * d.1) * d.1⁻¹ := by group
        _ = (embedHT ℤ g')⁻¹ * (embedHT ℤ g' * d'.1) * d.1⁻¹ := by rw [← hx, hx']
        _ = d'.1 * d.1⁻¹ := by group
    rw [heq]
    exact (diagonalUnitarySubgroup V r).mul_mem d'.2 ((diagonalUnitarySubgroup V r).inv_mem d.2)
  have h1 := (embedHT_mem_diagonalUnitarySubgroup_iff (g'⁻¹ * φ.toGroup)).1 hmem
  exact inv_mul_eq_one.1 h1

/-- The canonical surjection `Θ : U(L_ℤ(G, r)) →* HT(T(G, r))` sending `i(g) d` to `g`. -/
noncomputable def thetaHom
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    unitary (RootedLeavittPathAlgebra ℤ V r) →* HigmanThompsonGroup V r where
  toFun x := (exists_unique_decomp_mem_unitary x).choose
  map_one' :=
    ExistsUnique.unique
      (exists_unique_decomp_mem_unitary (1 : unitary (RootedLeavittPathAlgebra ℤ V r)))
      (exists_unique_decomp_mem_unitary 1).choose_spec.1
      ⟨1, by rw [map_one, one_mul, Subgroup.coe_one]⟩
  map_mul' x₁ x₂ := by
    obtain ⟨d₁, hx₁⟩ := (exists_unique_decomp_mem_unitary x₁).choose_spec.1
    obtain ⟨d₂, hx₂⟩ := (exists_unique_decomp_mem_unitary x₂).choose_spec.1
    let g₁ := (exists_unique_decomp_mem_unitary x₁).choose
    let g₂ := (exists_unique_decomp_mem_unitary x₂).choose
    let d' : diagonalUnitarySubgroup V r :=
      ⟨(embedHT ℤ g₂)⁻¹ * d₁.1 * embedHT ℤ g₂ * d₂.1,
        (diagonalUnitarySubgroup V r).mul_mem
          (by simpa [mul_assoc, inv_inv] using
            diagonalUnitarySubgroup_normal.conj_mem d₁.1 d₁.2 (embedHT ℤ g₂)⁻¹) d₂.2⟩
    have hmul : x₁ * x₂ = embedHT ℤ (g₁ * g₂) * d'.1 := by
      rw [hx₁, hx₂, map_mul]
      dsimp only [d', g₁, g₂]
      group
    exact ExistsUnique.unique (exists_unique_decomp_mem_unitary (x₁ * x₂))
      (exists_unique_decomp_mem_unitary (x₁ * x₂)).choose_spec.1 ⟨d', hmul⟩

@[simp]
theorem thetaHom_embedHT
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)]
    (g : HigmanThompsonGroup V r) :
    thetaHom (embedHT ℤ g) = g :=
  ExistsUnique.unique (exists_unique_decomp_mem_unitary (embedHT ℤ g))
    (exists_unique_decomp_mem_unitary (embedHT ℤ g)).choose_spec.1
    ⟨1, by rw [Subgroup.coe_one, mul_one]⟩

theorem thetaHom_surjective
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    Function.Surjective (thetaHom (V := V) (r := r)) :=
  fun g => ⟨embedHT ℤ g, thetaHom_embedHT g⟩

theorem ker_thetaHom
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    (thetaHom (V := V) (r := r)).ker = diagonalUnitarySubgroup V r := by
  ext x
  rw [MonoidHom.mem_ker]
  constructor
  · intro hx
    obtain ⟨d, hdecomp⟩ := (exists_unique_decomp_mem_unitary x).choose_spec.1
    change (exists_unique_decomp_mem_unitary x).choose = 1 at hx
    rw [hx, map_one, one_mul] at hdecomp
    rw [hdecomp]
    exact d.2
  · intro hx
    exact ExistsUnique.unique (exists_unique_decomp_mem_unitary x)
      (exists_unique_decomp_mem_unitary x).choose_spec.1
      ⟨⟨x, hx⟩, by rw [map_one, one_mul]⟩

/-- **Lemma 7 (`ch4-lem7`)**: For any sinkless rooted graph `(G, r)`,
`U(L_ℤ(G, r)) / DU(L_ℤ(G, r)) ≃* HT(T(G, r))`. -/
noncomputable def quotientDiagonalUnitaryMulEquiv
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    (unitary (RootedLeavittPathAlgebra ℤ V r) ⧸ diagonalUnitarySubgroup V r) ≃*
      HigmanThompsonGroup V r :=
  (QuotientGroup.quotientMulEquivOfEq ker_thetaHom.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective thetaHom thetaHom_surjective)

/-- Exactness of the short exact sequence
`1 → DU(L_ℤ(G, r)) → U(L_ℤ(G, r)) → HT(T(G, r)) → 1`. -/
theorem exact_subtype_thetaHom
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    Function.MulExact (diagonalUnitarySubgroup V r).subtype (thetaHom (V := V) (r := r)) := by
  intro x
  rw [← MonoidHom.mem_ker, ker_thetaHom]
  exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨⟨y, hy⟩, rfl⟩; exact hy⟩

/-- Conjugation action of `HT(T(G, r))` on `DU(L_ℤ(G, r))` via `embedHT ℤ`. -/
noncomputable def htConjDiagonalAct
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    HigmanThompsonGroup V r →* MulAut (diagonalUnitarySubgroup V r) where
  toFun g :=
    { toFun := fun d => ⟨embedHT ℤ g * d.1 * (embedHT ℤ g)⁻¹,
        diagonalUnitarySubgroup_normal.conj_mem d.1 d.2 (embedHT ℤ g)⟩
      invFun := fun d => ⟨(embedHT ℤ g)⁻¹ * d.1 * embedHT ℤ g, by
        simpa [mul_assoc, inv_inv] using
          diagonalUnitarySubgroup_normal.conj_mem d.1 d.2 (embedHT ℤ g)⁻¹⟩
      left_inv := fun d => Subtype.ext (by group)
      right_inv := fun d => Subtype.ext (by group)
      map_mul' := fun d₁ d₂ => Subtype.ext (by
        simp only [Subgroup.coe_mul]
        group) }
  map_one' := MulEquiv.ext fun d => Subtype.ext (by simp)
  map_mul' g₁ g₂ := MulEquiv.ext fun d => Subtype.ext (by simp [map_mul]; group)

/-- **Semidirect product decomposition**: Because `embedHT ℤ` splits `thetaHom`,
`DU(L_ℤ(G, r)) ⋊ HT(T(G, r)) ≃* U(L_ℤ(G, r))`. -/
noncomputable def semidirectProductMulEquiv
    [∀ v : V, Finite (Σ w : V, v ⟶ w)] [∀ v : V, Nonempty (Σ w : V, v ⟶ w)] :
    (diagonalUnitarySubgroup V r ⋊[htConjDiagonalAct] HigmanThompsonGroup V r) ≃*
      unitary (RootedLeavittPathAlgebra ℤ V r) where
  toFun p := p.left.1 * embedHT ℤ p.right
  invFun x :=
    ⟨⟨x * (embedHT ℤ (thetaHom x))⁻¹, by
        rw [← ker_thetaHom, MonoidHom.mem_ker, map_mul, map_inv, thetaHom_embedHT,
          mul_inv_cancel]⟩,
      thetaHom x⟩
  left_inv p := by
    apply SemidirectProduct.ext
    · apply Subtype.ext
      dsimp only
      have hker : thetaHom p.left.1 = 1 :=
        MonoidHom.mem_ker.1 (by rw [ker_thetaHom]; exact p.left.2)
      have hth : thetaHom (p.left.1 * embedHT ℤ p.right) = p.right := by
        rw [map_mul, hker, one_mul, thetaHom_embedHT]
      rw [hth, mul_inv_cancel_right]
    · dsimp only
      have hker : thetaHom p.left.1 = 1 :=
        MonoidHom.mem_ker.1 (by rw [ker_thetaHom]; exact p.left.2)
      rw [map_mul, hker, one_mul, thetaHom_embedHT]
  right_inv x := by
    change x * (embedHT ℤ (thetaHom x))⁻¹ * embedHT ℤ (thetaHom x) = x
    exact inv_mul_cancel_right x (embedHT ℤ (thetaHom x))
  map_mul' p₁ p₂ := by
    have hL := SemidirectProduct.mul_left p₁ p₂
    have hR := SemidirectProduct.mul_right p₁ p₂
    have hAct : ∀ (g : HigmanThompsonGroup V r) (d : diagonalUnitarySubgroup V r),
        ((htConjDiagonalAct g d : diagonalUnitarySubgroup V r) :
          unitary (RootedLeavittPathAlgebra ℤ V r)) =
        embedHT ℤ g * d.1 * (embedHT ℤ g)⁻¹ := fun _ _ => rfl
    change (p₁ * p₂).left.1 * embedHT ℤ (p₁ * p₂).right =
      (p₁.left.1 * embedHT ℤ p₁.right) * (p₂.left.1 * embedHT ℤ p₂.right)
    rw [hL, hR, Subgroup.coe_mul, hAct, map_mul]
    group

end DiagonalAndSplitExact

end Papers.arxiv_2504_01363
