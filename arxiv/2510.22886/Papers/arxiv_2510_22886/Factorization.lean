/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.Congruence.Basic

/-! # Minimum monoid factorizations (Appendix A) -/

public section

namespace Papers.arxiv_2510_22886

universe u
variable {M : Type u} {N A : Type*} [Monoid M] [Monoid N]

/-- Indistinguishability in every two-sided multiplicative context. -/
@[expose] def contextCon (v : M → A) : Con M where
  r x y := ∀ l r, v (l * x * r) = v (l * y * r)
  iseqv := ⟨fun _ _ _ => rfl, fun h l r => (h l r).symm, fun h k l r => (h l r).trans (k l r)⟩
  mul' {x y z w} h k l r := by
    simpa only [mul_assoc] using (h l (z * r)).trans (by simpa only [mul_assoc] using k (l * y) r)

/-- The label induced on the syntactic quotient. -/
@[expose] def quotientValue (v : M → A) (x : (contextCon v).Quotient) : A :=
  (contextCon v).liftOn x v (fun _ _ h => by simpa using h 1 1)

private theorem respects_context (v : M → A) (g : M →* N) (a : N → A)
    (ha : ∀ x, a (g x) = v x) {x y : M} (h : g x = g y) :
    contextCon v x y := by
  intro l r
  simp only [← ha, map_mul, h]

/-- Proposition A.1. Every competing factorization maps onto the syntactic quotient
from its image submonoid, respecting both the state map and the readout. -/
theorem minimumFactorization (v : M → A) (g : M →* N) (a : N → A)
    (ha : ∀ x, a (g x) = v x) :
    ∃ q : (MonoidHom.mrange g) →* (contextCon v).Quotient, Function.Surjective q ∧
      (∀ x, q (g.mrangeRestrict x) = (contextCon v).mk' x) ∧
      ∀ x, quotientValue v (q x) = a x := by
  let rep := Function.surjInv g.mrangeRestrict_surjective
  have hr (z : (MonoidHom.mrange g)) : g (rep z) = z.val :=
    congrArg Subtype.val (Function.surjInv_eq g.mrangeRestrict_surjective z)
  let F (z : (MonoidHom.mrange g)) := (contextCon v).mk' (rep z)
  have heq (z : (MonoidHom.mrange g)) (x : M) (hx : g x = z.val) : F z = (contextCon v).mk' x :=
    (contextCon v).eq.mpr (respects_context v g a ha ((hr z).trans hx.symm))
  let q : (MonoidHom.mrange g) →* (contextCon v).Quotient :=
    { toFun := F
      map_one' := heq 1 1 (map_one g)
      map_mul' := fun z t => heq (z * t) (rep z * rep t) (by simp [map_mul, hr]) }
  have hq (x : M) : q (g.mrangeRestrict x) = (contextCon v).mk' x :=
    heq _ _ rfl
  refine ⟨q, ?_, hq, ?_⟩
  · intro z
    obtain ⟨x, rfl⟩ := (contextCon v).mk'_surjective z
    exact ⟨_, hq x⟩
  · intro z
    obtain ⟨x, rfl⟩ := g.mrangeRestrict_surjective z
    rw [hq]
    exact (ha x).symm

/-- Definition 4.13, including the two triangles on the entire intermediate submonoid. -/
def IsMinimumFactorization (v : M → A) (f : M →* N) (readout : N → A) : Prop :=
  (∀ x, readout (f x) = v x) ∧
    ∀ (D : Type u) [Monoid D] (d : M →* D) (r : D → A), (∀ x, r (d x) = v x) →
      ∃ (S : Submonoid D) (q : S →* N), Function.Surjective q ∧
        (∀ x, ∃ s : S, s.val = d x ∧ q s = f x) ∧ ∀ s, readout (q s) = r s.val

theorem quotient_minimum (v : M → A) :
    IsMinimumFactorization v (contextCon v).mk' (quotientValue v) := by
  refine ⟨fun _ => rfl, ?_⟩
  intro D inst d r hr
  obtain ⟨q, hq, hs, hv⟩ := minimumFactorization v d r hr
  exact ⟨_, q, hq, fun x => ⟨d.mrangeRestrict x, rfl, hs x⟩, hv⟩

/-- Proposition A.1. Every minimum is canonically isomorphic to the context quotient,
and its state and readout maps are transported by the same isomorphism. -/
theorem minimum_unique {v : M → A} {g : M →* N} {r : N → A}
    (hm : IsMinimumFactorization v g r) :
    ∃! e : (contextCon v).Quotient ≃* N,
      (∀ x, e ((contextCon v).mk' x) = g x) ∧ ∀ z, r (e z) = quotientValue v z := by
  let c := contextCon v
  obtain ⟨S, q, hq, hg, hr⟩ := hm.right c.Quotient c.mk' (quotientValue v) (fun _ => rfl)
  have allmem (z : c.Quotient) : z ∈ S := by
    obtain ⟨x, rfl⟩ := c.mk'_surjective z
    obtain ⟨t, ht, _⟩ := hg x
    exact ht ▸ t.property
  let j := (MonoidHom.id c.Quotient).codRestrict S allmem
  let f := q.comp j
  have eqn (x) : f (c.mk' x) = g x := by
    obtain ⟨t, ht, h⟩ := hg x
    exact (congrArg q (Subtype.ext ht.symm : j (c.mk' x) = t)).trans h
  have bij : Function.Bijective f := by
    constructor
    · intro a b
      obtain ⟨x, rfl⟩ := c.mk'_surjective a
      obtain ⟨y, rfl⟩ := c.mk'_surjective b
      intro h
      rw [eqn, eqn] at h
      exact c.eq.mpr (respects_context v g r hm.left h)
    · intro z
      obtain ⟨s, rfl⟩ := hq z
      exact ⟨s.val, congrArg q (Subtype.ext rfl : j s.val = s)⟩
  refine ⟨MulEquiv.ofBijective f bij, ⟨eqn, fun z => hr (j z)⟩, ?_⟩
  intro e he
  ext z
  obtain ⟨x, rfl⟩ := c.mk'_surjective z
  exact (he.left x).trans (eqn x).symm

end Papers.arxiv_2510_22886
