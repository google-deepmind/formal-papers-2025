module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Lorenz, Marc Christian Zimmermann,
   "Diameter and Girth of Representation Graphs of Quadratic Forms", arXiv:2503.01721v1,
   https://arxiv.org/abs/2503.01721. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01721.FiniteClassification

import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.QuadraticForm.Basis

/-!
# Odd-Dimensional Similarity Factors and Value-Set Cardinalities over Finite Fields

This module completes Section 2.1 of Nico Lorenz and Marc Christian Zimmermann,
*Diameter and Girth of Representation Graphs of Quadratic Forms* (`arXiv:2503.01721v1`):

- **Remark 2.2(4) (`rem:finite_field_remarks4`, odd dimension)**: over any field `F` with
  `char(F) ≠ 2`, if `q` is nondegenerate on `V` of odd dimension, then `u ∈ Fˣ` is a similarity
  factor of `q` if and only if `u` is a square in `F` (`G(q) = (Fˣ)²`).
- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, `tbl:NUmberOfRepresentations`)**:
  exact cardinalities of `valueSet q 0` and `valueSet q a` (`a ≠ 0`) over finite fields of
  cardinality `f`:
  - `dim(q) = 1`: `|V_0| = 1`, and `|V_a| = 2` if `a * b` is a square (else `0`).
  - `dim(q) = 2m`, hyperbolic (`q ≅ m × ℍ`): `|V_0| = f^(2m - 1) + f^m - f^(m - 1)` and
    `|V_a| = f^(2m - 1) - f^(m - 1)` (`m ≥ 1`).
  - `dim(q) = 2m`, non-hyperbolic: `|V_0| = f^(2m - 1) - f^m + f^(m - 1)` and
    `|V_a| = f^(2m - 1) + f^(m - 1)` (`m ≥ 1`).
  - `dim(q) = 2m + 1`: `|V_0| = f^(2m)`, and `|V_a| = f^(2m) + f^m` if `(-1)^m * discr(q) = [a]`
    in `Fˣ / (Fˣ)²` else `f^(2m) - f^m`.
-/

public section

namespace Papers.arxiv_2503_01721

open QuadraticMap

section OddSimilarityAndDimOne

/-- **Remark 2.2(4) (`rem:finite_field_remarks4`, odd dimension)**: over any field `F` with
`char(F) ≠ 2`, if `q` is nondegenerate on a finite-dimensional space `V` of odd dimension, then
`u : Fˣ` belongs to `q.similarityFactorGroup` if and only if `IsSquare (u : F)`. -/
theorem mem_similarityFactorGroup_iff_isSquare_of_odd_finrank {F V : Type*} [Field F]
    [Invertible (2 : F)] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (hodd : Odd (Module.finrank F V))
    (u : Fˣ) :
    u ∈ q.similarityFactorGroup ↔ IsSquare (u : F) := by
  constructor
  · intro hu
    have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
    have hureg : ((u : F) • q).Nondegenerate :=
      (QuadraticMap.nondegenerate_smul_iff u.isUnit q).mpr hreg
    have heq := QuadraticMap.mem_similarityFactorGroup_iff.mp hu
    have hfc := (TauCeti.formClass_eq_iff _ hureg q hreg).mpr heq
    have hdiscr := congrArg TauCeti.RegularFormClass.discr hfc
    rw [TauCeti.formClass_smul u q hreg, TauCeti.RegularFormClass.discr_mk_rankOne_mul,
      TauCeti.rank_formClass, add_eq_right] at hdiscr
    have htwo : ∀ s : TauCeti.SquareClassGroup F, s + s = 0 := fun s ↦ by
      obtain ⟨w, rfl⟩ : ∃ w : Fˣ, TauCeti.squareClass w = s :=
        ⟨_, TauCeti.squareClass_toMul_out s⟩
      rw [← TauCeti.squareClass_mul, TauCeti.squareClass_eq_zero_iff]
      exact ⟨w, rfl⟩
    rcases hodd with ⟨m, hm⟩
    rw [hm, add_nsmul, one_nsmul, two_mul, add_nsmul, htwo, zero_add,
      TauCeti.squareClass_eq_zero_iff, ← Units.isSquare_coe_iff] at hdiscr
    exact hdiscr
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hr
      exact u.ne_zero hr
    have hu_eq : u = (Units.mk0 r hr0) ^ 2 := Units.ext (by simpa [_root_.sq] using hr)
    rw [hu_eq]
    exact QuadraticMap.sq_mem_similarityFactorGroup q (Units.mk0 r hr0)

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, dimension `1`)**: over a finite
field `F` with `char(F) ≠ 2` and `b ≠ 0`, `|V_{⟨b⟩, 0}| = 1` and `|V_{⟨b⟩, a}| = 2` if `a * b` is a
nonzero square (and `0` otherwise). -/
theorem natCard_valueSet_dim_one {F : Type*} [Field F] [Invertible (2 : F)]
    {b a : F} (hb : b ≠ 0) :
    Nat.card (valueSet (QuadraticMap.weightedSumSquares F ![b]) 0) = 1 ∧
      (a ≠ 0 → IsSquare (a * b) →
        Nat.card (valueSet (QuadraticMap.weightedSumSquares F ![b]) a) = 2) ∧
      (¬ IsSquare (a * b) →
        Nat.card (valueSet (QuadraticMap.weightedSumSquares F ![b]) a) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by simp⟩, fun ⟨x, hx⟩ ↦ Subtype.ext ?_⟩
    simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, smul_eq_mul] at hx
    have hx0 : x 0 = 0 := mul_self_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hb)
    ext i; fin_cases i; exact hx0
  · intro ha0 ⟨r, hr⟩
    have hr0 : r ≠ 0 := by
      rintro rfl
      simp only [mul_zero] at hr
      rcases mul_eq_zero.mp hr with rfl | rfl
      · exact ha0 rfl
      · exact hb rfl
    let x₁ : Fin 1 → F := ![r * b⁻¹]
    let x₂ : Fin 1 → F := ![-(r * b⁻¹)]
    have hx₁ : x₁ ∈ valueSet (QuadraticMap.weightedSumSquares F ![b]) a := by
      simp only [x₁, mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
        Matrix.cons_val_zero, smul_eq_mul]
      calc b * (r * b⁻¹ * (r * b⁻¹)) = (b * b⁻¹) * (r * r) * b⁻¹ := by ring
        _ = (a * b) * b⁻¹ := by rw [mul_inv_cancel₀ hb, one_mul, ← hr]
        _ = a := mul_inv_cancel_right₀ hb a
    have hx₂ : x₂ ∈ valueSet (QuadraticMap.weightedSumSquares F ![b]) a := by
      simpa [x₂, x₁] using neg_mem_valueSet hx₁
    have hne : (⟨x₁, hx₁⟩ : valueSet (QuadraticMap.weightedSumSquares F ![b]) a) ≠ ⟨x₂, hx₂⟩ := by
      intro h
      have h0 : r * b⁻¹ = -(r * b⁻¹) := congrFun (congrArg Subtype.val h) 0
      have h2 : (2 : F) * (r * b⁻¹) = 0 := by linear_combination h0
      rcases mul_eq_zero.mp h2 with h20 | hrb0
      · exact Invertible.ne_zero (2 : F) h20
      · rcases mul_eq_zero.mp hrb0 with rfl | hb0
        · exact hr0 rfl
        · exact inv_ne_zero hb hb0
    refine Nat.card_eq_two_iff.mpr ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, hne, ?_⟩
    rw [Set.eq_univ_iff_forall]
    rintro ⟨x, hx⟩
    simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, smul_eq_mul] at hx
    have hsq : (x 0) ^ 2 = (r * b⁻¹) ^ 2 := by
      have hbx : b * (x 0) ^ 2 = a := by simpa [_root_.sq] using hx
      calc (x 0) ^ 2 = (b * (x 0) ^ 2) * b⁻¹ := by rw [mul_comm b, mul_inv_cancel_right₀ hb]
        _ = a * b⁻¹ := by rw [hbx]
        _ = (a * b) * (b⁻¹) ^ 2 := by
            rw [mul_assoc, _root_.sq, ← mul_assoc b, mul_inv_cancel₀ hb, one_mul]
        _ = (r * b⁻¹) ^ 2 := by rw [hr]; ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
    · left; apply Subtype.ext; ext i; fin_cases i; exact hpos
    · right; apply Subtype.ext; ext i; fin_cases i; exact hneg
  · intro hnsq
    rw [Nat.card_eq_zero]
    left
    refine ⟨fun ⟨x, hx⟩ ↦ hnsq ⟨x 0 * b, ?_⟩⟩
    simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
      Matrix.cons_val_zero, smul_eq_mul] at hx
    calc a * b = (b * (x 0 * x 0)) * b := by rw [hx]
      _ = x 0 * b * (x 0 * b) := by ring

end OddSimilarityAndDimOne

section ValueSetCardinalities

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Equivalent quadratic forms have equinumerous value sets `V_{q, a}`. -/
theorem natCard_valueSet_eq_of_equivalent {W : Type*} [AddCommGroup W] [Module F W]
    {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W} (heq : q₁.Equivalent q₂) (a : F) :
    Nat.card (valueSet q₁ a) = Nat.card (valueSet q₂ a) := by
  obtain ⟨e⟩ := heq
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨e x.1, by
        have hx := x.2
        simp only [mem_valueSet] at hx ⊢
        change q₂ (e x.1) = a
        rw [e.map_app]
        exact hx⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        have hy := y.2
        simp only [mem_valueSet] at hy ⊢
        rw [e.symm.map_app]
        exact hy⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

end ValueSetCardinalities

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, hyperbolic plane)**: over a
finite field `F` of cardinality `f`, `|V_{ℍ, 0}| = 2 * f - 1` and `|V_{ℍ, a}| = f - 1` for
`a ≠ 0`. -/
theorem natCard_valueSet_hyperbolicPlane₂ (F : Type*) [Field F] [Finite F] :
    Nat.card (valueSet (hyperbolicPlane₂ F) 0) = 2 * Nat.card F - 1 ∧
      ∀ a : F, a ≠ 0 → Nat.card (valueSet (hyperbolicPlane₂ F) a) = Nat.card F - 1 := by
  cases nonempty_fintype F
  classical
  have hcard : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  refine ⟨?_, ?_⟩
  · have hbij : valueSet (hyperbolicPlane₂ F) 0 ≃ {p : F × F // p.1 = 0 ∨ p.2 = 0} :=
      { toFun := fun x ↦ ⟨(x.1 0, x.1 1), by
          have hx := x.2
          simp only [mem_valueSet, hyperbolicPlane₂_apply] at hx
          exact mul_eq_zero.mp hx⟩
        invFun := fun p ↦ ⟨![p.1.1, p.1.2], by
          simp only [mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          exact mul_eq_zero.mpr p.2⟩
        left_inv := fun x ↦ Subtype.ext (by ext i; fin_cases i <;> rfl)
        right_inv := fun p ↦ Subtype.ext rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, hcard]
    let s₁ : Finset (F × F) := Finset.univ.image (fun y : F ↦ ((0 : F), y))
    let s₂ : Finset (F × F) := Finset.univ.image (fun x : F ↦ (x, (0 : F)))
    have huniv : (Finset.univ : Finset {p : F × F // p.1 = 0 ∨ p.2 = 0}).card = (s₁ ∪ s₂).card := by
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p _
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, s₁, s₂]
        rcases p.2 with h1 | h2
        · left; exact ⟨p.1.2, Prod.ext h1.symm rfl⟩
        · right; exact ⟨p.1.1, Prod.ext rfl h2.symm⟩
      · intro _ _ _ _ h
        exact Subtype.ext h
      · intro q hq
        simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, s₁, s₂] at hq
        rcases hq with ⟨y, rfl⟩ | ⟨x, rfl⟩
        · exact ⟨⟨(0, y), Or.inl rfl⟩, Finset.mem_univ _, rfl⟩
        · exact ⟨⟨(x, 0), Or.inr rfl⟩, Finset.mem_univ _, rfl⟩
    rw [← Finset.card_univ, huniv]
    have hcard₁ : s₁.card = Fintype.card F :=
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
    have hcard₂ : s₂.card = Fintype.card F :=
      Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1
    have hinter : s₁ ∩ s₂ = {((0 : F), (0 : F))} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton, Prod.mk.injEq, s₁, s₂]
      constructor
      · rintro ⟨⟨y', hy'⟩, ⟨x', hx'⟩⟩
        exact ⟨hy'.1.symm, hx'.2.symm⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨0, rfl, rfl⟩, ⟨0, rfl, rfl⟩⟩
    have hunion := Finset.card_union_add_card_inter s₁ s₂
    rw [hcard₁, hcard₂, hinter, Finset.card_singleton] at hunion
    have hpos : 1 ≤ Fintype.card F := Fintype.card_pos
    omega
  · intro a ha0
    have hbij : valueSet (hyperbolicPlane₂ F) a ≃ {x : F // x ≠ 0} :=
      { toFun := fun v ↦ ⟨v.1 0, fun h0 ↦ ha0 (by
          have hv := v.2
          simp only [mem_valueSet, hyperbolicPlane₂_apply, h0, zero_mul] at hv
          exact hv.symm)⟩
        invFun := fun x ↦ ⟨![x.1, a * x.1⁻¹], by
          simp only [mem_valueSet, hyperbolicPlane₂_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [← mul_assoc, mul_comm x.1 a, mul_assoc, mul_inv_cancel₀ x.2, mul_one]⟩
        left_inv := fun v ↦ by
          apply Subtype.ext
          ext i; fin_cases i
          · rfl
          · have hv := v.2
            simp only [mem_valueSet, hyperbolicPlane₂_apply] at hv
            have hv0 : v.1 0 ≠ 0 := fun h0 ↦ ha0 (by rw [← hv, h0, zero_mul])
            change a * (v.1 0)⁻¹ = v.1 1
            calc a * (v.1 0)⁻¹ = (v.1 0 * v.1 1) * (v.1 0)⁻¹ := by rw [hv]
              _ = v.1 1 := by rw [mul_comm (v.1 0), mul_inv_cancel_right₀ hv0]
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, hcard]

section ValueSetCountsSpace

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, anisotropic binary form)**:
over a finite field `F` of cardinality `f`, if `q` is a `2`-dimensional anisotropic quadratic form,
then `|V_{q, 0}| = 1` and `|V_{q, a}| = f + 1` for every `a ≠ 0`. -/
theorem natCard_valueSet_anisotropic_dim_two [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q) (haniso : q.Anisotropic)
    (hdim : Module.finrank F V = 2) :
    Nat.card (valueSet q 0) = 1 ∧
      ∀ a : F, a ≠ 0 → Nat.card (valueSet q a) = Nat.card F + 1 := by
  cases nonempty_fintype F
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hcardV : Fintype.card V = Fintype.card F ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := F), hdim]
  refine ⟨?_, ?_⟩
  · refine Nat.card_eq_one_iff_exists.mpr ⟨⟨0, by simp⟩, fun ⟨v, hv⟩ ↦ Subtype.ext (haniso v hv)⟩
  · intro a ha0
    have hround : q.IsRound := (binary_dichotomy_and_isRound_of_finite hq hdim).2
    have hsim : ∀ u : Fˣ, Nat.card (valueSet q (u : F)) = Nat.card (valueSet q 1) := by
      intro u
      have hu_rep : u ∈ QuadraticMap.unitValueSet q := by
        rw [QuadraticMap.mem_unitValueSet, QuadraticMap.represents_iff]
        have hmem : (u : F) ∈ unitRepSet q := by
          rw [unitRepSet_eq_compl_zero_of_finrank_ge_two hq (by omega)]
          exact u.ne_zero
        exact (mem_unitRepSet.mp hmem).2
      obtain ⟨e⟩ := QuadraticMap.mem_similarityFactorGroup_iff.mp
        (hround.mem_similarityFactorGroup_iff.mpr hu_rep)
      refine (Nat.card_congr
        { toFun := fun x ↦ ⟨e x.1, by
            have hx := x.2
            simp only [mem_valueSet] at hx ⊢
            have he := e.map_app x.1
            change q (e x.1) = (u : F) * q x.1 at he
            rw [he, hx, mul_one]⟩
          invFun := fun y ↦ ⟨e.symm y.1, by
            have hy := y.2
            simp only [mem_valueSet] at hy ⊢
            have he := e.map_app (e.symm y.1)
            rw [e.apply_symm_apply] at he
            change q y.1 = (u : F) * q (e.symm y.1) at he
            calc q (e.symm y.1) = (u : F)⁻¹ * ((u : F) * q (e.symm y.1)) := by
                  rw [← mul_assoc, inv_mul_cancel₀ u.ne_zero, one_mul]
              _ = (u : F)⁻¹ * q y.1 := by rw [← he]
              _ = 1 := by rw [hy, inv_mul_cancel₀ u.ne_zero]⟩
          left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }).symm
    have hpart : Fintype.card V =
        1 + (Fintype.card F - 1) * Nat.card (valueSet q 1) := by
      classical
      have huniv : Fintype.card V =
          (Finset.univ.filter fun v : V ↦ q v = 0).card +
            (Finset.univ.filter fun v : V ↦ q v ≠ 0).card :=
        (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
          (fun v : V ↦ q v = 0)).symm
      have h0 : (Finset.univ.filter fun v : V ↦ q v = 0).card = 1 := by
        have hset : (Finset.univ.filter fun v : V ↦ q v = 0) = {0} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨haniso v, fun h ↦ by simp [h]⟩
        rw [hset, Finset.card_singleton]
      have hne : (Finset.univ.filter fun v : V ↦ q v ≠ 0).card =
          ∑ u : Fˣ, (Finset.univ.filter fun v : V ↦ q v = (u : F)).card := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun v : V ↦ q v ≠ 0)
          (t := (Finset.univ : Finset Fˣ))
          (f := fun v : V ↦ if hv : q v ≠ 0 then Units.mk0 (q v) hv else 1)
          (fun _ _ ↦ Finset.mem_univ _)
        rw [hfib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        congr 1
        ext v
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hv, hmk⟩
          split_ifs at hmk
          exact congrArg Units.val hmk
        · intro hqv
          refine ⟨hqv ▸ u.ne_zero, ?_⟩
          split_ifs with h
          · exact Units.ext hqv
          · exact absurd (hqv ▸ u.ne_zero) h
      have hsum_eq : ∑ u : Fˣ, (Finset.univ.filter fun v : V ↦ q v = (u : F)).card =
          (Fintype.card F - 1) * Nat.card (valueSet q 1) := by
        have hterm : ∀ u : Fˣ,
            (Finset.univ.filter fun v : V ↦ q v = (u : F)).card =
              Nat.card (valueSet q 1) := by
          intro u
          rw [← hsim u, Nat.card_eq_fintype_card, Fintype.card_subtype]
          rfl
        simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_units, smul_eq_mul]
      rw [huniv, h0, hne, hsum_eq]
    have h1_eq : Nat.card (valueSet q 1) = Fintype.card F + 1 := by
      have hf2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
      rw [hcardV] at hpart
      have h1 : 1 ≤ Fintype.card F := by omega
      zify [h1] at hpart ⊢
      nlinarith
    have ha_eq : Nat.card (valueSet q a) = Nat.card (valueSet q (Units.mk0 a ha0 : F)) := rfl
    rw [ha_eq, hsim (Units.mk0 a ha0), h1_eq, hcardF]

/-- Recurrence for value-set cardinalities under orthogonal sum with `hyperbolicPlane₂ F`:
`|V_{ℍ ⊥ q, a}| = f * |V_{q, a}| + (f - 1) * f^(dim q)` for every `a : F`. -/
theorem natCard_valueSet_hyperbolicPlane₂_prod [FiniteDimensional F V]
    (q : QuadraticForm F V) (a : F) :
    Nat.card (valueSet ((hyperbolicPlane₂ F).prod q) a) =
      Nat.card F * Nat.card (valueSet q a) +
        (Nat.card F - 1) * Nat.card F ^ Module.finrank F V := by
  cases nonempty_fintype F
  have hfinV : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hcardV : Fintype.card V = Fintype.card F ^ Module.finrank F V :=
    Module.card_eq_pow_finrank (K := F)
  rw [Nat.card_eq_fintype_card (α := valueSet _ a), Nat.card_eq_fintype_card (α := valueSet q a),
    hcardF, ← hcardV, Fintype.card_subtype, Fintype.card_subtype]
  have hsplit : (Finset.univ.filter fun p : (Fin 2 → F) × V ↦
        ((hyperbolicPlane₂ F).prod q) p = a).card =
      (Finset.univ.filter fun p : (Fin 2 → F) × V ↦
        p.1 0 = 0 ∧ q p.2 = a).card +
      (Finset.univ.filter fun p : (Fin 2 → F) × V ↦
        p.1 0 ≠ 0 ∧ p.1 1 = (a - q p.2) * (p.1 0)⁻¹).card := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun p : (Fin 2 → F) × V ↦ ((hyperbolicPlane₂ F).prod q) p = a)
      (fun p : (Fin 2 → F) × V ↦ p.1 0 = 0)
    rw [← hpart]
    congr 1
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuadraticMap.prod_apply,
        hyperbolicPlane₂_apply]
      constructor
      · rintro ⟨hp, h0⟩
        rw [h0, zero_mul, zero_add] at hp
        exact ⟨h0, hp⟩
      · rintro ⟨h0, hq⟩
        exact ⟨by rw [h0, zero_mul, zero_add]; exact hq, h0⟩
    · congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, QuadraticMap.prod_apply,
        hyperbolicPlane₂_apply]
      constructor
      · rintro ⟨hp, hne⟩
        refine ⟨hne, ?_⟩
        have hmul : p.1 0 * p.1 1 = a - q p.2 := eq_sub_of_add_eq hp
        calc p.1 1 = (p.1 0)⁻¹ * (p.1 0 * p.1 1) := by
              rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
          _ = (a - q p.2) * (p.1 0)⁻¹ := by rw [hmul, mul_comm]
      · rintro ⟨hne, hy⟩
        refine ⟨?_, hne⟩
        calc p.1 0 * p.1 1 + q p.2 =
              (p.1 0 * (p.1 0)⁻¹) * (a - q p.2) + q p.2 := by rw [hy]; ring
          _ = a := by rw [mul_inv_cancel₀ hne, one_mul, sub_add_cancel]
  change (Finset.univ.filter fun p : (Fin 2 → F) × V ↦ ((hyperbolicPlane₂ F).prod q) p = a).card =
    Fintype.card F * (Finset.univ.filter fun v : V ↦ q v = a).card +
      (Fintype.card F - 1) * Fintype.card V
  rw [hsplit]
  congr 1
  · have h1 : (Finset.univ.filter fun p : (Fin 2 → F) × V ↦ p.1 0 = 0 ∧ q p.2 = a).card =
        ((Finset.univ : Finset F) ×ˢ (Finset.univ.filter fun v : V ↦ q v = a)).card := by
      refine Finset.card_bij (fun p _ ↦ (p.1 1, p.2)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at hp ⊢
        exact hp.2
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq] at h
        refine Prod.ext (funext fun i ↦ ?_) h.2
        fin_cases i
        · exact hp₁.1.trans hp₂.1.symm
        · exact h.1
      · intro ⟨y, v⟩ hv
        simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_filter] at hv
        exact ⟨(![0, y], v), by simp [hv], rfl⟩
    rw [h1, Finset.card_product, Finset.card_univ]
  · have h2 : (Finset.univ.filter fun p : (Fin 2 → F) × V ↦
          p.1 0 ≠ 0 ∧ p.1 1 = (a - q p.2) * (p.1 0)⁻¹).card =
        ((Finset.univ : Finset {x : F // x ≠ 0}) ×ˢ (Finset.univ : Finset V)).card := by
      refine Finset.card_bij (fun p hp ↦ (⟨p.1 0, (Finset.mem_filter.mp hp).2.1⟩, p.2)) ?_ ?_ ?_
      · intro _ _
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        refine Prod.ext (funext fun i ↦ ?_) h.2
        fin_cases i
        · exact h.1
        · change p₁.1 1 = p₂.1 1; rw [hp₁.2, hp₂.2, h.1, h.2]
      · intro ⟨⟨x, hx⟩, v⟩ _
        exact ⟨(![x, (a - q v) * x⁻¹], v), by simp [hx], rfl⟩
    rw [h2, Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq]

end ValueSetCountsSpace

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, hyperbolic even dimension
`2 * m`)**: over a finite field `F` of cardinality `f`, for `m ≥ 1`,
`|V_{m × ℍ, 0}| = f^(2m - 1) + f^m - f^(m - 1)` and `|V_{m × ℍ, a}| = f^(2m - 1) - f^(m - 1)` for
`a ≠ 0`. -/
theorem natCard_valueSet_iteratedHyperbolic (F : Type*) [Field F] [Finite F]
    {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (valueSet (iteratedHyperbolic F m) 0) =
        Nat.card F ^ (2 * m - 1) + Nat.card F ^ m - Nat.card F ^ (m - 1) ∧
      ∀ a : F, a ≠ 0 →
        Nat.card (valueSet (iteratedHyperbolic F m) a) =
          Nat.card F ^ (2 * m - 1) - Nat.card F ^ (m - 1) := by
  cases nonempty_fintype F
  have hf2 : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  induction m with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · have hdim0 : Module.finrank F (Fin 0 → Fin 2 → F) = 0 := by
        rw [Module.finrank_pi_fintype]; simp
      refine ⟨?_, fun a ha0 ↦ ?_⟩
      · rw [natCard_valueSet_eq_of_equivalent (equivalent_iteratedHyperbolic_succ F 0) 0,
          natCard_valueSet_hyperbolicPlane₂_prod, hdim0]
        have hzero : Nat.card (valueSet (iteratedHyperbolic F 0) 0) = 1 := by
          refine Nat.card_eq_one_iff_exists.mpr
            ⟨⟨0, by simp [iteratedHyperbolic_apply]⟩, fun ⟨x, _⟩ ↦
              Subtype.ext (funext fun i ↦ Fin.elim0 i)⟩
        rw [hzero]
        have h1 : 2 * (0 + 1) - 1 = 1 := rfl
        rw [h1]
        simp only [pow_zero, mul_one, pow_one, Nat.sub_self, zero_add]
        omega
      · rw [natCard_valueSet_eq_of_equivalent (equivalent_iteratedHyperbolic_succ F 0) a,
          natCard_valueSet_hyperbolicPlane₂_prod, hdim0]
        have hzero : Nat.card (valueSet (iteratedHyperbolic F 0) a) = 0 := by
          rw [Nat.card_eq_zero]
          left
          refine ⟨fun ⟨x, hx⟩ ↦ ha0 ?_⟩
          simpa [mem_valueSet, iteratedHyperbolic_apply] using hx.symm
        rw [hzero]
        have h1 : 2 * (0 + 1) - 1 = 1 := rfl
        rw [h1]
        simp only [mul_zero, zero_add, pow_zero, mul_one, pow_one, Nat.sub_self]
    · obtain ⟨ih0, iha⟩ := ih (by omega)
      have hdim : Module.finrank F (Fin (k + 1) → Fin 2 → F) = 2 * (k + 1) := by
        rw [Module.finrank_pi_fintype]; simp [mul_comm]
      refine ⟨?_, fun a ha0 ↦ ?_⟩
      · rw [natCard_valueSet_eq_of_equivalent (equivalent_iteratedHyperbolic_succ F (k + 1)) 0,
          natCard_valueSet_hyperbolicPlane₂_prod, hdim, ih0]
        set f := Nat.card F
        have hexp1 : f * f ^ (2 * (k + 1) - 1) = f ^ (2 * (k + 1)) := by
          rw [← pow_succ']; congr 1
        have hexp2 : f * f ^ (k + 1) = f ^ (k + 2) := by
          rw [← pow_succ']
        have hexp3 : f * f ^ ((k + 1) - 1) = f ^ ((k + 2) - 1) := by
          rw [← pow_succ']; congr 1
        have hexp4 : (f - 1) * f ^ (2 * (k + 1)) = f ^ (2 * (k + 2) - 1) - f ^ (2 * (k + 1)) := by
          rw [Nat.sub_mul, one_mul, ← pow_succ']; congr 2
        have hle_big : f ^ (2 * (k + 1)) ≤ f ^ (2 * (k + 2) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hle_small : f ^ ((k + 1) - 1) ≤ f ^ (2 * (k + 1) - 1) + f ^ (k + 1) := by
          have : f ^ ((k + 1) - 1) ≤ f ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hle_res : f ^ ((k + 2) - 1) ≤ f ^ (2 * (k + 2) - 1) + f ^ (k + 2) := by
          have : f ^ ((k + 2) - 1) ≤ f ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        zify [hle_big, hle_small, hle_res] at hexp1 hexp2 hexp3 hexp4 ⊢
        linear_combination hexp1 + hexp2 - hexp3 + hexp4
      · rw [natCard_valueSet_eq_of_equivalent (equivalent_iteratedHyperbolic_succ F (k + 1)) a,
          natCard_valueSet_hyperbolicPlane₂_prod, hdim, iha a ha0]
        set f := Nat.card F
        have hexp1 : f * f ^ (2 * (k + 1) - 1) = f ^ (2 * (k + 1)) := by
          rw [← pow_succ']; congr 1
        have hexp3 : f * f ^ ((k + 1) - 1) = f ^ ((k + 2) - 1) := by
          rw [← pow_succ']; congr 1
        have hexp4 : (f - 1) * f ^ (2 * (k + 1)) = f ^ (2 * (k + 2) - 1) - f ^ (2 * (k + 1)) := by
          rw [Nat.sub_mul, one_mul, ← pow_succ']; congr 2
        have hle_big : f ^ (2 * (k + 1)) ≤ f ^ (2 * (k + 2) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hle_small : f ^ ((k + 1) - 1) ≤ f ^ (2 * (k + 1) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have hle_res : f ^ ((k + 2) - 1) ≤ f ^ (2 * (k + 2) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        zify [hle_big, hle_small, hle_res] at hexp1 hexp3 hexp4 ⊢
        linear_combination hexp1 - hexp3 + hexp4

section NonhyperbolicEven

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, non-hyperbolic even dimension
`2 * m`)**: if `q_aniso` is a `2`-dimensional anisotropic form over finite `F`, then for
`q = (m - 1) × ℍ ⊥ q_aniso` (`m ≥ 1`), `|V_{q, 0}| = f^(2m - 1) - f^m + f^(m - 1)` and
`|V_{q, a}| = f^(2m - 1) + f^(m - 1)` for `a ≠ 0`. -/
theorem natCard_valueSet_nonhyperbolic_even [FiniteDimensional F V]
    {q_aniso : QuadraticForm F V} (hq : IsNondegeneratePolar q_aniso)
    (haniso : q_aniso.Anisotropic) (hdim : Module.finrank F V = 2)
    {m : ℕ} (hm : 1 ≤ m) :
    Nat.card (valueSet ((iteratedHyperbolic F (m - 1)).prod q_aniso) 0) =
        Nat.card F ^ (2 * m - 1) + Nat.card F ^ (m - 1) - Nat.card F ^ m ∧
      ∀ a : F, a ≠ 0 →
        Nat.card (valueSet ((iteratedHyperbolic F (m - 1)).prod q_aniso) a) =
          Nat.card F ^ (2 * m - 1) + Nat.card F ^ (m - 1) := by
  cases nonempty_fintype F
  have hf2 : 2 ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  induction k with
  | zero =>
    obtain ⟨h0, ha⟩ := natCard_valueSet_anisotropic_dim_two hq haniso hdim
    have hzero_eq : ((iteratedHyperbolic F 0).prod q_aniso).Equivalent q_aniso :=
      ⟨{ toLinearEquiv :=
          { toFun := fun p ↦ p.2
            invFun := fun v ↦ (0, v)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun p ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
            right_inv := fun _ ↦ rfl }
         map_app' := fun p ↦ by simp [QuadraticMap.prod_apply, iteratedHyperbolic_apply] }⟩
    refine ⟨?_, fun a ha0 ↦ ?_⟩
    · rw [natCard_valueSet_eq_of_equivalent hzero_eq 0, h0]
      simp
    · rw [natCard_valueSet_eq_of_equivalent hzero_eq a, ha a ha0]
      simp
  | succ k ih =>
    obtain ⟨ih0, iha⟩ := ih (by omega)
    have hstep : ((iteratedHyperbolic F (k + 1)).prod q_aniso).Equivalent
        ((hyperbolicPlane₂ F).prod ((iteratedHyperbolic F k).prod q_aniso)) :=
      ((equivalent_iteratedHyperbolic_succ F k).prod (QuadraticMap.Equivalent.refl q_aniso)).trans
        ⟨{ toLinearEquiv := LinearEquiv.prodAssoc F _ _ _
           map_app' := fun ⟨⟨a, b⟩, c⟩ ↦ by
             simp only [QuadraticMap.prod_apply]
             change hyperbolicPlane₂ F a + (iteratedHyperbolic F k b + q_aniso c) =
               hyperbolicPlane₂ F a + iteratedHyperbolic F k b + q_aniso c
             ring }⟩
    have hdim_inner :
        Module.finrank F ((Fin k → Fin 2 → F) × V) = 2 * (k + 1) := by
      rw [Module.finrank_prod, Module.finrank_pi_fintype, hdim]
      simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
      omega
    refine ⟨?_, fun a ha0 ↦ ?_⟩
    · rw [show k + 1 + 1 - 1 = k + 1 by omega]
      rw [natCard_valueSet_eq_of_equivalent hstep 0,
        natCard_valueSet_hyperbolicPlane₂_prod, hdim_inner]
      have ih0' : Nat.card (valueSet ((iteratedHyperbolic F k).prod q_aniso) 0) =
          Nat.card F ^ (2 * (k + 1) - 1) + Nat.card F ^ k - Nat.card F ^ (k + 1) := by
        simpa using ih0
      rw [ih0']
      set f := Nat.card F
      have hexp1 : f * f ^ (2 * (k + 1) - 1) = f ^ (2 * (k + 1)) := by
        rw [← pow_succ']; congr 1
      have hexp2 : f * f ^ k = f ^ (k + 1) := by rw [← pow_succ']
      have hexp3 : f * f ^ (k + 1) = f ^ (k + 2) := by rw [← pow_succ']
      have hexp4 : (f - 1) * f ^ (2 * (k + 1)) = f ^ (2 * (k + 2) - 1) - f ^ (2 * (k + 1)) := by
        rw [Nat.sub_mul, one_mul, ← pow_succ']; congr 2
      have hle_big : f ^ (2 * (k + 1)) ≤ f ^ (2 * (k + 2) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle_small : f ^ (k + 1) ≤ f ^ (2 * (k + 1) - 1) + f ^ k := by
        have : f ^ (k + 1) ≤ f ^ (2 * (k + 1) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hle_res : f ^ (k + 2) ≤ f ^ (2 * (k + 2) - 1) + f ^ (k + 1) := by
        have : f ^ (k + 2) ≤ f ^ (2 * (k + 2) - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        omega
      zify [hle_big, hle_small, hle_res] at hexp1 hexp2 hexp3 hexp4 ⊢
      linear_combination hexp1 + hexp2 - hexp3 + hexp4
    · rw [show k + 1 + 1 - 1 = k + 1 by omega]
      rw [natCard_valueSet_eq_of_equivalent hstep a,
        natCard_valueSet_hyperbolicPlane₂_prod, hdim_inner]
      have iha' : Nat.card (valueSet ((iteratedHyperbolic F k).prod q_aniso) a) =
          Nat.card F ^ (2 * (k + 1) - 1) + Nat.card F ^ k := by
        simpa using iha a ha0
      rw [iha']
      set f := Nat.card F
      have hexp1 : f * f ^ (2 * (k + 1) - 1) = f ^ (2 * (k + 1)) := by
        rw [← pow_succ']; congr 1
      have hexp2 : f * f ^ k = f ^ (k + 1) := by rw [← pow_succ']
      have hexp4 : (f - 1) * f ^ (2 * (k + 1)) = f ^ (2 * (k + 2) - 1) - f ^ (2 * (k + 1)) := by
        rw [Nat.sub_mul, one_mul, ← pow_succ']; congr 2
      have hle_big : f ^ (2 * (k + 1)) ≤ f ^ (2 * (k + 2) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      zify [hle_big] at hexp1 hexp2 hexp4 ⊢
      linear_combination hexp1 + hexp2 + hexp4

end NonhyperbolicEven

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, odd dimension `2 * m + 1`)**:
over a finite field `F` of cardinality `f` with `char(F) ≠ 2` and `c ≠ 0`, for
`q = (m × ℍ) ⊥ ⟨c⟩`, `|V_{q, 0}| = f^(2m)`, and for `a ≠ 0`, `|V_{q, a}| = f^(2m) + f^m` if
`IsSquare (a * c)` and `|V_{q, a}| = f^(2m) - f^m` otherwise. -/
theorem natCard_valueSet_odd_dim (F : Type*) [Field F] [Finite F] [Invertible (2 : F)]
    (m : ℕ) {c : F} (hc : c ≠ 0) :
    let q := (iteratedHyperbolic F m).prod (QuadraticMap.weightedSumSquares F ![c])
    Nat.card (valueSet q 0) = Nat.card F ^ (2 * m) ∧
      ∀ a : F, a ≠ 0 →
        (IsSquare (a * c) → Nat.card (valueSet q a) = Nat.card F ^ (2 * m) + Nat.card F ^ m) ∧
        (¬ IsSquare (a * c) → Nat.card (valueSet q a) = Nat.card F ^ (2 * m) - Nat.card F ^ m) := by
  intro q
  cases nonempty_fintype F
  classical
  have hcardF : Nat.card F = Fintype.card F := Nat.card_eq_fintype_card
  have hf2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rcases m with _ | m
  · have hzero_eq : q.Equivalent (QuadraticMap.weightedSumSquares F ![c]) :=
      ⟨{ toLinearEquiv :=
          { toFun := fun p ↦ p.2
            invFun := fun v ↦ (0, v)
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl
            left_inv := fun p ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
            right_inv := fun _ ↦ rfl }
         map_app' := fun p ↦ by simp [q, QuadraticMap.prod_apply, iteratedHyperbolic_apply] }⟩
    refine ⟨?_, fun a ha0 ↦ ⟨fun hsq ↦ ?_, fun hnsq ↦ ?_⟩⟩
    · rw [natCard_valueSet_eq_of_equivalent hzero_eq 0, (natCard_valueSet_dim_one (a := 0) hc).1]
      simp
    · rw [natCard_valueSet_eq_of_equivalent hzero_eq a,
        (natCard_valueSet_dim_one (a := a) hc).2.1 ha0 hsq]
      simp
    · rw [natCard_valueSet_eq_of_equivalent hzero_eq a,
        (natCard_valueSet_dim_one (a := a) hc).2.2 hnsq]
      simp
  · obtain ⟨hH0, hHa⟩ := natCard_valueSet_iteratedHyperbolic F (m := m + 1) (by omega)
    have hfiber (a : F) :
        Nat.card (valueSet q a) =
          ∑ x : F, Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun p : (Fin (m + 1) → Fin 2 → F) × (Fin 1 → F) ↦ q p = a)
        (t := (Finset.univ : Finset F))
        (f := fun p ↦ p.2 0)
        (fun _ _ ↦ Finset.mem_univ _)
      change (Finset.univ.filter fun p : (Fin (m + 1) → Fin 2 → F) × (Fin 1 → F) ↦ q p = a).card = _
      rw [hfib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_valueSet, q,
          QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
          Matrix.cons_val_zero, smul_eq_mul] at hp ⊢
        rw [hp.2, ← _root_.sq] at hp
        linear_combination hp.1
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        refine Prod.ext h (funext fun i ↦ ?_)
        fin_cases i
        exact hp₁.2.trans hp₂.2.symm
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_valueSet] at hv
        refine ⟨(v, ![x]), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, q, QuadraticMap.prod_apply,
          QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
          smul_eq_mul]
        rw [← _root_.sq]
        exact ⟨by linear_combination hv, trivial⟩
    refine ⟨?_, fun a ha0 ↦ ⟨fun hsq ↦ ?_, fun hnsq ↦ ?_⟩⟩
    · rw [hfiber 0, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F))]
      have hterm0 : Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (0 - c * (0 : F) ^ 2)) =
          Nat.card F ^ (2 * (m + 1) - 1) + Nat.card F ^ (m + 1) - Nat.card F ^ m := by
        simpa using hH0
      have hterm_ne : ∀ x ∈ Finset.univ.erase (0 : F),
          Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (0 - c * x ^ 2)) =
            Nat.card F ^ (2 * (m + 1) - 1) - Nat.card F ^ m := by
        intro x hx
        have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
        have harg : 0 - c * x ^ 2 ≠ 0 := by simp [hc, hx0]
        simpa using hHa (0 - c * x ^ 2) harg
      rw [hterm0, Finset.sum_congr rfl hterm_ne, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ (0 : F)), Finset.card_univ, smul_eq_mul,
        ← hcardF]
      set f := Nat.card F
      have hf2' : 2 ≤ f := by simpa [f, hcardF] using hf2
      have hle1 : f ^ m ≤ f ^ (2 * (m + 1) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : f ^ m ≤ f ^ (2 * (m + 1) - 1) + f ^ (m + 1) := by omega
      have hexp1 : f * f ^ (2 * (m + 1) - 1) = f ^ (2 * (m + 1)) := by
        rw [← pow_succ']; congr 1
      have hexp2 : f * f ^ m = f ^ (m + 1) := by rw [← pow_succ']
      have hmul_sub : (f - 1) * (f ^ (2 * (m + 1) - 1) - f ^ m) =
          (f * f ^ (2 * (m + 1) - 1) - f * f ^ m) - (f ^ (2 * (m + 1) - 1) - f ^ m) := by
        rw [Nat.sub_mul, one_mul, Nat.mul_sub]
      rw [hmul_sub]
      have hle3 : f * f ^ m ≤ f * f ^ (2 * (m + 1) - 1) :=
        Nat.mul_le_mul_left f hle1
      have hle4 : f ^ (2 * (m + 1) - 1) - f ^ m ≤ f * f ^ (2 * (m + 1) - 1) - f * f ^ m := by
        rw [← Nat.mul_sub]
        exact Nat.le_mul_of_pos_left _ (by omega)
      zify [hle1, hle2, hle3, hle4] at hexp1 hexp2 ⊢
      linear_combination hexp1 - hexp2
    · rw [hfiber a]
      let roots : Finset F := Finset.univ.filter fun x : F ↦ a - c * x ^ 2 = 0
      have hroots_card : roots.card = 2 := by
        have hbij : roots ≃ valueSet (QuadraticMap.weightedSumSquares F ![c]) a :=
          { toFun := fun x ↦ ⟨![x.1], by
              have hx := (Finset.mem_filter.mp x.2).2
              simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
                Matrix.cons_val_zero, smul_eq_mul, ← _root_.sq]
              linear_combination -hx⟩
            invFun := fun v ↦ ⟨v.1 0, by
              have hv := v.2
              simp only [mem_valueSet, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one,
                Matrix.cons_val_zero, smul_eq_mul, ← _root_.sq] at hv
              simp only [roots, Finset.mem_filter, Finset.mem_univ, true_and]
              linear_combination -hv⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun v ↦ Subtype.ext (by ext i; fin_cases i; rfl) }
        rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, Nat.card_congr hbij]
        exact (natCard_valueSet_dim_one (a := a) hc).2.1 ha0 hsq
      have hsplit_sum := Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun x : F ↦ a - c * x ^ 2 = 0)
        (f := fun x : F ↦ Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)))
      rw [← hsplit_sum]
      have hsum_in : ∑ x ∈ roots,
          Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)) =
          2 * (Nat.card F ^ (2 * (m + 1) - 1) + Nat.card F ^ (m + 1) - Nat.card F ^ m) := by
        have ht : ∀ x ∈ roots,
            Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)) =
              Nat.card F ^ (2 * (m + 1) - 1) + Nat.card F ^ (m + 1) - Nat.card F ^ m := by
          intro x hx
          rw [(Finset.mem_filter.mp hx).2]
          simpa using hH0
        rw [Finset.sum_congr rfl ht, Finset.sum_const, hroots_card, smul_eq_mul]
      have hsum_out : ∑ x ∈ Finset.univ.filter (fun x : F ↦ ¬ a - c * x ^ 2 = 0),
          Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)) =
          (Nat.card F - 2) * (Nat.card F ^ (2 * (m + 1) - 1) - Nat.card F ^ m) := by
        have ht : ∀ x ∈ Finset.univ.filter (fun x : F ↦ ¬ a - c * x ^ 2 = 0),
            Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)) =
              Nat.card F ^ (2 * (m + 1) - 1) - Nat.card F ^ m := by
          intro x hx
          simpa using hHa (a - c * x ^ 2) (Finset.mem_filter.mp hx).2
        have hcomp_card : (Finset.univ.filter (fun x : F ↦ ¬ a - c * x ^ 2 = 0)).card =
            Nat.card F - 2 := by
          have htot := Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset F)) (fun x : F ↦ a - c * x ^ 2 = 0)
          change roots.card + _ = Fintype.card F at htot
          rw [hroots_card, ← hcardF] at htot
          omega
        rw [Finset.sum_congr rfl ht, Finset.sum_const, hcomp_card, smul_eq_mul]
      change ∑ x ∈ roots, _ + ∑ x ∈ Finset.univ.filter (fun x : F ↦ ¬ a - c * x ^ 2 = 0), _ = _
      rw [hsum_in, hsum_out]
      set f := Nat.card F
      have hf2' : 2 ≤ f := by simpa [f, hcardF] using hf2
      have hle1 : f ^ m ≤ f ^ (2 * (m + 1) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : f ^ m ≤ f ^ (2 * (m + 1) - 1) + f ^ (m + 1) := by omega
      have hexp1 : f * f ^ (2 * (m + 1) - 1) = f ^ (2 * (m + 1)) := by
        rw [← pow_succ']; congr 1
      have hexp2 : f * f ^ m = f ^ (m + 1) := by rw [← pow_succ']
      have hmul_sub : (f - 2) * (f ^ (2 * (m + 1) - 1) - f ^ m) =
          (f * f ^ (2 * (m + 1) - 1) - f * f ^ m) - 2 * (f ^ (2 * (m + 1) - 1) - f ^ m) := by
        rw [Nat.sub_mul, Nat.mul_sub]
      rw [hmul_sub]
      have hle3 : f * f ^ m ≤ f * f ^ (2 * (m + 1) - 1) := Nat.mul_le_mul_left f hle1
      have hle4 : 2 * (f ^ (2 * (m + 1) - 1) - f ^ m) ≤ f * f ^ (2 * (m + 1) - 1) - f * f ^ m := by
        rw [← Nat.mul_sub]
        exact Nat.mul_le_mul_right _ hf2'
      zify [hle1, hle2, hle3, hle4] at hexp1 hexp2 ⊢
      linear_combination hexp1 - hexp2
    · rw [hfiber a]
      have hterm : ∀ x ∈ (Finset.univ : Finset F),
          Nat.card (valueSet (iteratedHyperbolic F (m + 1)) (a - c * x ^ 2)) =
            Nat.card F ^ (2 * (m + 1) - 1) - Nat.card F ^ m := by
        intro x _
        have hne0 : a - c * x ^ 2 ≠ 0 := by
          intro h0
          apply hnsq
          refine ⟨c * x, ?_⟩
          calc a * c = c * (c * x ^ 2) := by linear_combination c * h0
            _ = c * x * (c * x) := by ring
        simpa using hHa (a - c * x ^ 2) hne0
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hcardF]
      set f := Nat.card F
      have hf2' : 2 ≤ f := by simpa [f, hcardF] using hf2
      have hle1 : f ^ m ≤ f ^ (2 * (m + 1) - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hle2 : f ^ (m + 1) ≤ f ^ (2 * (m + 1)) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hexp1 : f * f ^ (2 * (m + 1) - 1) = f ^ (2 * (m + 1)) := by
        rw [← pow_succ']; congr 1
      have hexp2 : f * f ^ m = f ^ (m + 1) := by rw [← pow_succ']
      rw [Nat.mul_sub]
      have hle3 : f * f ^ m ≤ f * f ^ (2 * (m + 1) - 1) := Nat.mul_le_mul_left f hle1
      zify [hle1, hle2, hle3] at hexp1 hexp2 ⊢
      linear_combination hexp1 - hexp2

section GeneralProposition23

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, general even dimension `2 * m`)**:
for any polar-nondegenerate quadratic form `q` of positive even dimension `2 * m` (`m ≥ 1`) over a
finite field `F` of cardinality `f`, `|V_{q, 0}|` and `|V_{q, a}|` (`a ≠ 0`) equal the hyperbolic
counts if `q.Equivalent (iteratedHyperbolic F m)` and the non-hyperbolic counts otherwise. -/
theorem natCard_valueSet_of_even_finrank [FiniteDimensional F V]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    {m : ℕ} (hm : 1 ≤ m) (hdim : Module.finrank F V = 2 * m) :
    (q.Equivalent (iteratedHyperbolic F m) →
      Nat.card (valueSet q 0) =
          Nat.card F ^ (2 * m - 1) + Nat.card F ^ m - Nat.card F ^ (m - 1) ∧
        ∀ a : F, a ≠ 0 →
          Nat.card (valueSet q a) = Nat.card F ^ (2 * m - 1) - Nat.card F ^ (m - 1)) ∧
    (¬ q.Equivalent (iteratedHyperbolic F m) →
      Nat.card (valueSet q 0) =
          Nat.card F ^ (2 * m - 1) + Nat.card F ^ (m - 1) - Nat.card F ^ m ∧
        ∀ a : F, a ≠ 0 →
          Nat.card (valueSet q a) = Nat.card F ^ (2 * m - 1) + Nat.card F ^ (m - 1)) := by
  refine ⟨fun hhyp ↦ ?_, fun hnhyp ↦ ?_⟩
  · obtain ⟨h0, ha⟩ := natCard_valueSet_iteratedHyperbolic F hm
    exact ⟨(natCard_valueSet_eq_of_equivalent hhyp 0).trans h0,
      fun a ha0 ↦ (natCard_valueSet_eq_of_equivalent hhyp a).trans (ha a ha0)⟩
  · by_cases h2 : (2 : F) ≠ 0
    · let _ : Invertible (2 : F) := invertibleOfNonzero h2
      have hns := FiniteField.not_forall_isSquare (K := F)
      push Not at hns
      obtain ⟨lam, hlam⟩ := hns
      have hlam0 : lam ≠ 0 := fun h0 ↦ hlam (h0 ▸ IsSquare.zero)
      have hcls := (classification_finite_even_dim_of_invertible_two hq hm hdim hlam).1
      have heq : q.Equivalent (evenModelAniso F m lam) := hcls.resolve_left hnhyp
      have haniso_nd : IsNondegeneratePolar (QuadraticMap.weightedSumSquares F ![(1 : F), -lam]) :=
        isNondegeneratePolar_weightedSumSquares_two (by simpa using h2)
          (mul_ne_zero h2 (neg_ne_zero.mpr hlam0))
      have haniso : (QuadraticMap.weightedSumSquares F ![(1 : F), -lam]).Anisotropic := by
        intro x hx
        simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
          Matrix.cons_val_one, smul_eq_mul, one_mul, neg_mul] at hx
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 = 0 := by
            rw [hx1, mul_zero, mul_zero, neg_zero, add_zero] at hx
            exact mul_self_eq_zero.mp hx
          ext i; fin_cases i <;> assumption
        · exfalso
          apply hlam
          refine ⟨x 0 * (x 1)⁻¹, ?_⟩
          have hsq : x 0 * x 0 = lam * (x 1 * x 1) := by linear_combination hx
          calc lam = lam * ((x 1 * (x 1)⁻¹) * (x 1 * (x 1)⁻¹)) := by
                rw [mul_inv_cancel₀ hx1, mul_one, mul_one]
            _ = (lam * (x 1 * x 1)) * ((x 1)⁻¹ * (x 1)⁻¹) := by ring
            _ = (x 0 * x 0) * ((x 1)⁻¹ * (x 1)⁻¹) := by rw [← hsq]
            _ = x 0 * (x 1)⁻¹ * (x 0 * (x 1)⁻¹) := by ring
      have hdim2 : Module.finrank F (Fin 2 → F) = 2 := Module.finrank_fin_fun F
      obtain ⟨h0, ha⟩ := natCard_valueSet_nonhyperbolic_even haniso_nd haniso hdim2 hm
      exact ⟨(natCard_valueSet_eq_of_equivalent heq 0).trans h0,
        fun a ha0 ↦ (natCard_valueSet_eq_of_equivalent heq a).trans (ha a ha0)⟩
    · push Not at h2
      have hchar2 : CharP F 2 :=
        ⟨fun n ↦ by
          rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
          · simp [Nat.cast_mul, h2]
          · simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul, Nat.cast_one,
              zero_add]
            exact ⟨fun h1 ↦ absurd h1 one_ne_zero, fun h ↦ by omega⟩⟩
      obtain ⟨_, lam, hlam⟩ := index_artinSchreierHom_eq_two_of_charTwo F
      have hcls := (classification_finite_even_dim_of_charTwo hq hm hdim hlam).1
      have heq : q.Equivalent (evenModelCharTwoAniso F m lam) := hcls.resolve_left hnhyp
      have haniso_nd : IsNondegeneratePolar (binaryQuadForm (1 : F) lam) :=
        isNondegeneratePolar_binaryQuadForm (by
          have h4 : (4 : F) = 0 := by
            calc (4 : F) = 2 * 2 := by norm_num
              _ = 0 := by rw [h2, zero_mul]
          rw [h4, zero_mul, zero_mul]
          exact zero_ne_one)
      have haniso : (binaryQuadForm (1 : F) lam).Anisotropic := by
        intro x hx
        simp only [binaryQuadForm_apply, one_mul] at hx
        by_cases hx1 : x 1 = 0
        · have hx0 : x 0 = 0 := by
            rw [hx1, mul_zero, zero_pow (by norm_num), mul_zero, add_zero, add_zero] at hx
            exact sq_eq_zero_iff.mp hx
          ext i; fin_cases i <;> assumption
        · exfalso
          apply hlam
          refine ⟨x 0 * (x 1)⁻¹, ?_⟩
          rw [ExpChar.artinSchreierHom_apply, CharTwo.sub_eq_add]
          have hdiv : (x 0 ^ 2 + x 0 * x 1 + lam * x 1 ^ 2) * (x 1)⁻¹ ^ 2 = 0 := by
            rw [hx, zero_mul]
          have hsimp : (x 0 * (x 1)⁻¹) ^ 2 + x 0 * (x 1)⁻¹ + lam = 0 := by
            have hinv : x 1 * (x 1)⁻¹ = 1 := mul_inv_cancel₀ hx1
            calc (x 0 * (x 1)⁻¹) ^ 2 + x 0 * (x 1)⁻¹ + lam
                = (x 0 ^ 2 + x 0 * x 1 + lam * x 1 ^ 2) * (x 1)⁻¹ ^ 2 := by
                  linear_combination -x 0 * (x 1)⁻¹ * hinv - lam * (x 1 * (x 1)⁻¹ + 1) * hinv
              _ = 0 := hdiv
          have hlam2 : lam + lam = 0 := CharTwo.add_self_eq_zero lam
          linear_combination hsimp - hlam2
      have hdim2 : Module.finrank F (Fin 2 → F) = 2 := Module.finrank_fin_fun F
      obtain ⟨h0, ha⟩ := natCard_valueSet_nonhyperbolic_even haniso_nd haniso hdim2 hm
      exact ⟨(natCard_valueSet_eq_of_equivalent heq 0).trans h0,
        fun a ha0 ↦ (natCard_valueSet_eq_of_equivalent heq a).trans (ha a ha0)⟩

/-- **Proposition 2.3 & Table 1 (`prop:NumberOfRepresentations`, general odd dimension
`2 * m + 1`)**: for any polar-nondegenerate quadratic form `q` of odd dimension `2 * m + 1` over a
finite field `F` of cardinality `f` (necessarily `char(F) ≠ 2`), `|V_{q, 0}| = f^(2m)`, and for
`a ≠ 0`, `|V_{q, a}| = f^(2m) + f^m` if `(-1)^m * discr(q) = [a]` in `Fˣ / (Fˣ)²` and
`|V_{q, a}| = f^(2m) - f^m` otherwise. -/
theorem natCard_valueSet_of_odd_finrank [FiniteDimensional F V] [Invertible (2 : F)]
    {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    {m : ℕ} (hdim : Module.finrank F V = 2 * m + 1) :
    Nat.card (valueSet q 0) = Nat.card F ^ (2 * m) ∧
      ∀ a : F, (ha : a ≠ 0) →
        (TauCeti.squareClass ((-1 : Fˣ) ^ m) +
            TauCeti.RegularFormClass.discr
              (TauCeti.formClass q (isNondegeneratePolar_iff_nondegenerate.mp hq)) =
            TauCeti.squareClass (Units.mk0 a ha) →
          Nat.card (valueSet q a) = Nat.card F ^ (2 * m) + Nat.card F ^ m) ∧
        (TauCeti.squareClass ((-1 : Fˣ) ^ m) +
            TauCeti.RegularFormClass.discr
              (TauCeti.formClass q (isNondegeneratePolar_iff_nondegenerate.mp hq)) ≠
            TauCeti.squareClass (Units.mk0 a ha) →
          Nat.card (valueSet q a) = Nat.card F ^ (2 * m) - Nat.card F ^ m) := by
  have hns := FiniteField.not_forall_isSquare (K := F)
  push Not at hns
  obtain ⟨lam, hlam⟩ := hns
  have hlam0 : lam ≠ 0 := fun h0 ↦ hlam (h0 ▸ IsSquare.zero)
  have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
  have hreg : q.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp hq
  have hm_nd : (iteratedHyperbolic F m).Nondegenerate :=
    isNondegeneratePolar_iff_nondegenerate.mp (isNondegeneratePolar_iteratedHyperbolic F m)
  have hcls := (classification_finite_odd_dim_of_invertible_two hq hdim hlam).1
  have hsq_pow : ∀ n : ℕ,
      TauCeti.squareClass ((-1 : Fˣ) ^ n) = n • TauCeti.squareClass (-1 : Fˣ) := fun n ↦ by
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ, TauCeti.squareClass_mul, ih, succ_nsmul]
  have htwo_zero : ∀ s : TauCeti.SquareClassGroup F, s + s = 0 := fun s ↦ by
    obtain ⟨u, rfl⟩ : ∃ u : Fˣ, TauCeti.squareClass u = s := ⟨_, TauCeti.squareClass_toMul_out s⟩
    rw [← TauCeti.squareClass_mul, TauCeti.squareClass_eq_zero_iff]
    exact ⟨u, rfl⟩
  rcases hcls with heq | heq
  · obtain ⟨h0, ha⟩ := natCard_valueSet_odd_dim F m (c := (1 : F)) one_ne_zero
    have h1_nd : (QuadraticMap.weightedSumSquares F ![(1 : F)]).Nondegenerate :=
      isNondegeneratePolar_iff_nondegenerate.mp
        (isNondegeneratePolar_weightedSumSquares_one (by simpa using h2ne))
    have hdiscr : TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        m • TauCeti.squareClass (-1 : Fˣ) := by
      have hfc := (TauCeti.formClass_eq_iff q hreg (oddModelOne F m) (hm_nd.prod h1_nd)).mpr heq
      rw [hfc]
      simp_rw [oddModelOne_def]
      rw [TauCeti.formClass_prod _ hm_nd _ h1_nd,
        TauCeti.RegularFormClass.discr_add, discr_formClass_iteratedHyperbolic F m hm_nd,
        discr_formClass_weightedSumSquares_one (one_ne_zero : (1 : F) ≠ 0) h1_nd]
      simp
    refine ⟨(natCard_valueSet_eq_of_equivalent heq 0).trans h0, fun a ha0 ↦ ?_⟩
    have hcond : (TauCeti.squareClass ((-1 : Fˣ) ^ m) +
        TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        TauCeti.squareClass (Units.mk0 a ha0)) ↔ IsSquare (a * 1) := by
      rw [hsq_pow m, hdiscr, htwo_zero, eq_comm, TauCeti.squareClass_eq_zero_iff,
        ← Units.isSquare_coe_iff, Units.val_mk0, mul_one]
    refine ⟨fun h ↦ (natCard_valueSet_eq_of_equivalent heq a).trans ((ha a ha0).1 (hcond.mp h)),
      fun h ↦ (natCard_valueSet_eq_of_equivalent heq a).trans ((ha a ha0).2 (mt hcond.mpr h))⟩
  · obtain ⟨h0, ha⟩ := natCard_valueSet_odd_dim F m (c := lam) hlam0
    let ulam : Fˣ := Units.mk0 lam hlam0
    have hl_nd : (QuadraticMap.weightedSumSquares F ![lam]).Nondegenerate :=
      isNondegeneratePolar_iff_nondegenerate.mp
        (isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero h2ne hlam0))
    have hdiscr : TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        m • TauCeti.squareClass (-1 : Fˣ) + TauCeti.squareClass ulam := by
      have hfc :=
        (TauCeti.formClass_eq_iff q hreg (oddModelLam F m lam) (hm_nd.prod hl_nd)).mpr heq
      rw [hfc]
      simp_rw [oddModelLam_def]
      rw [TauCeti.formClass_prod _ hm_nd _ hl_nd,
        TauCeti.RegularFormClass.discr_add, discr_formClass_iteratedHyperbolic F m hm_nd,
        discr_formClass_weightedSumSquares_one hlam0 hl_nd]
    refine ⟨(natCard_valueSet_eq_of_equivalent heq 0).trans h0, fun a ha0 ↦ ?_⟩
    have hcond : (TauCeti.squareClass ((-1 : Fˣ) ^ m) +
        TauCeti.RegularFormClass.discr (TauCeti.formClass q hreg) =
        TauCeti.squareClass (Units.mk0 a ha0)) ↔ IsSquare (a * lam) := by
      rw [hsq_pow m, hdiscr, ← add_assoc, htwo_zero, zero_add, eq_comm,
        TauCeti.squareClass_eq_iff_isSquare_mul, ← Units.isSquare_coe_iff, Units.val_mul,
        Units.val_mk0, Units.val_mk0]
    refine ⟨fun h ↦ (natCard_valueSet_eq_of_equivalent heq a).trans ((ha a ha0).1 (hcond.mp h)),
      fun h ↦ (natCard_valueSet_eq_of_equivalent heq a).trans ((ha a ha0).2 (mt hcond.mpr h))⟩

end GeneralProposition23

end Papers.arxiv_2503_01721

end
