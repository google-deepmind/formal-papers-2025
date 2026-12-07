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

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2503_01721.GirthAndTriangles

import Papers.arxiv_2503_01721.LengthTwoPaths

/-!
# Counting Nonzero Triangles in Representation Graphs of Quadratic Forms

This module formalizes Lemma 4.5 (`main.tex:1084–1095`) and Example 4.6
(`main.tex:1079–1156`) of Nico Lorenz and Marc Christian Zimmermann, *Diameter and Girth of
Representation Graphs of Quadratic Forms* (`arXiv:2503.01721v1`), under standard Lean axioms.

## Main declarations

* **Lemma 4.5(1) (`main.tex:1087`)**: `cCount_one_eq_zero_of_char_ne_three`,
  `two_mul_cCount_one_eq_of_char_three`, `cCount_one_eq_div_two_of_char_three`.
* **Lemma 4.5(2) (`main.tex:1088–1090`)**: `mem_unitRepSet_iff_exists_split_one`,
  `two_mul_cCount_two_eq_of_split_one`, `cCount_two_eq_div_two_of_split_one`,
  `two_mul_cCount_two_eq_of_split_one_of_char_ne_three`,
  `cCount_two_eq_div_two_of_split_one_of_char_ne_three`,
  `cCount_two_eq_zero_of_not_mem_unitRepSet`, `cCount_two_eq_zero_of_no_split_one`.
* **Lemma 4.5(3) (`main.tex:1091–1093`)**: `equivalent_of_prod_equivalent_of_finite`,
  `exists_orthogonalGroup_map_eq_of_equivalent_binaryQuadForm`,
  `orthogonalGroupStabilizerEquivProd`, `natCard_binaryQuadForm_subspaces_mul_eq`,
  `natCard_trianglesInSubspace_eq`, `cCount_two_mul_orthogonalGroup_eq`,
  `cCount_two_eq_orthogonalGroup_formula`, `cCount_two_eq_zero_of_no_binaryQuadForm_subspace`.
* **Example 4.6 (`main.tex:1132–1156`)**: `natCard_orthogonalGroup_eq_mul_of_split_one`,
  `example_sum_four_squares_zmod_five`.

## Formalization Notes (`arXiv:2503.01721v1`)

In Lemma 4.5(2) (`main.tex:1088–1090`), when `char(F) = 3` we have `3a = 0`, so the
zero vector `w₀ = 0 ∈ V_{q', 0}` yields `w = (1/2) v = -v` which is linearly dependent on `v`
(already counted in `c_1`, not `c_2`). Removing `{0}` yields the sharp formula
`c_2 = |V_{q, a}| * |V_{q', 3a} \ {0}| / 2` valid for all `char(F) ≠ 2`, which reduces verbatim to
the paper's `|V_{q, a}| * |V_{q', 3a}| / 2` whenever `char(F) ≠ 3`.
-/

public section

open QuadraticMap QuadraticForm SimpleGraph

namespace Papers.arxiv_2503_01721

/-! ### 1. Shared Helpers: Triangle-Pair Counting, Witt Cancellation, and Orbit-Stabilizer -/

section SharedHelpers

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

omit [Field F] in
private lemma vecCons_fin1_eq (a : F) : (![a] : Fin 1 → F) = fun _ ↦ a := by
  ext i; fin_cases i; rfl

private lemma finite_orthogonalGroup [Finite F] [FiniteDimensional F V] (q : QuadraticForm F V) :
    Finite (TauCeti.QuadraticMap.orthogonalGroup q) := by
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (V ≃ₗ[F] V) :=
    Finite.of_injective (fun f : V ≃ₗ[F] V ↦ (f : V → V)) DFunLike.coe_injective
  exact Subtype.finite

private lemma isNondegeneratePolar_of_prod {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] {q₁ : QuadraticForm F V₁} {q₂ : QuadraticForm F V₂}
    (h : IsNondegeneratePolar (q₁.prod q₂)) :
    IsNondegeneratePolar q₁ ∧ IsNondegeneratePolar q₂ := by
  rw [isNondegeneratePolar_iff] at h
  rw [isNondegeneratePolar_iff, isNondegeneratePolar_iff]
  refine ⟨fun x hx ↦ congrArg Prod.fst (h (x, 0) fun p ↦ ?_),
    fun y hy ↦ congrArg Prod.snd (h (0, y) fun p ↦ ?_)⟩
  · rw [QuadraticMap.polar_prod, hx p.1, QuadraticMap.polar_zero_left, add_zero]
  · rw [QuadraticMap.polar_prod, QuadraticMap.polar_zero_left, hy p.2, zero_add]

private lemma prodOrthogonal_apply [FiniteDimensional F V] (q : QuadraticForm F V)
    (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W))
    (w : W) (p : LinearMap.BilinForm.orthogonal q.polarBilin W) :
    (isometryEquivProdOrthogonal q W hW (w, p) : V) = w.1 + p.1 :=
  QuadraticMap.IsometryEquiv.prodRestrictOrthogonal_apply q W
    (isCompl_orthogonal_of_nondegeneratePolar_restrict hW) (w, p)

private lemma prodOrthogonal_symm_left [FiniteDimensional F V] (q : QuadraticForm F V)
    (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W)) {x : V} (hx : x ∈ W) :
    (isometryEquivProdOrthogonal q W hW).symm x = (⟨x, hx⟩, 0) := by
  apply (isometryEquivProdOrthogonal q W hW).injective
  change isometryEquivProdOrthogonal q W hW ((isometryEquivProdOrthogonal q W hW).symm x) =
    isometryEquivProdOrthogonal q W hW (⟨x, hx⟩, 0)
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply, prodOrthogonal_apply, ZeroMemClass.coe_zero,
    add_zero]

private lemma prodOrthogonal_symm_right [FiniteDimensional F V] (q : QuadraticForm F V)
    (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W))
    {p : V} (hp : p ∈ LinearMap.BilinForm.orthogonal q.polarBilin W) :
    (isometryEquivProdOrthogonal q W hW).symm p = (0, ⟨p, hp⟩) := by
  apply (isometryEquivProdOrthogonal q W hW).injective
  change isometryEquivProdOrthogonal q W hW ((isometryEquivProdOrthogonal q W hW).symm p) =
    isometryEquivProdOrthogonal q W hW (0, ⟨p, hp⟩)
  rw [QuadraticMap.IsometryEquiv.apply_symm_apply, prodOrthogonal_apply, ZeroMemClass.coe_zero,
    zero_add]

private lemma linearIndependent_pair_of_not_mem_span_local {v w : V} (hv0 : v ≠ 0)
    (hw : w ∉ Submodule.span F ({v} : Set V)) :
    LinearIndependent F ![v, w] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  have hg1 : g 1 = 0 := by
    by_contra hg1_ne
    apply hw
    refine Submodule.mem_span_singleton.mpr ⟨-(g 1)⁻¹ * g 0, ?_⟩
    calc (-(g 1)⁻¹ * g 0) • v = (g 1)⁻¹ • (-(g 0 • v)) := by
          rw [neg_mul, neg_smul, smul_neg, mul_smul]
      _ = (g 1)⁻¹ • (g 1 • w) := by rw [← eq_neg_of_add_eq_zero_right hg]
      _ = w := inv_smul_smul₀ hg1_ne w
  have hg0 : g 0 = 0 := by
    rw [hg1, zero_smul, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hv0
  intro i; fin_cases i <;> assumption

private lemma cCount_eq_natCard_trianglePairs [Fintype V] (q : QuadraticForm F V) (a : F) (k : ℕ) :
    cCount q a k =
      Nat.card {p : Finset V // IsTrianglePairAtZero q a p ∧
        Module.finrank F (Submodule.span F (p : Set V)) = k} := by
  classical
  let Pk := {p : Finset V // IsTrianglePairAtZero q a p ∧
    Module.finrank F (Submodule.span F (p : Set V)) = k}
  rw [cCount_def, trianglesAtZeroOfDim_def, Nat.card_eq_fintype_card, ← Finset.card_univ]
  refine Finset.card_bij
    (fun γ hγ ↦ (⟨(repGraphCyclesOfLengthAtThreeZeroEquiv q a
        ⟨γ, (Finset.mem_filter.mp hγ).1⟩).1,
      (repGraphCyclesOfLengthAtThreeZeroEquiv q a ⟨γ, (Finset.mem_filter.mp hγ).1⟩).2, by
        rw [← triangleSpanDim_eq_finrank_span_equiv q a ⟨γ, (Finset.mem_filter.mp hγ).1⟩]
        exact (Finset.mem_filter.mp hγ).2⟩ : Pk))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val
      ((repGraphCyclesOfLengthAtThreeZeroEquiv q a).injective
        (Subtype.ext (congrArg (fun x : Pk ↦ x.1) h)))) fun ⟨p, hp, hdim⟩ _ ↦ ?_
  let γ := (repGraphCyclesOfLengthAtThreeZeroEquiv q a).symm ⟨p, hp⟩
  have heq := (repGraphCyclesOfLengthAtThreeZeroEquiv q a).apply_symm_apply ⟨p, hp⟩
  exact ⟨γ.1, Finset.mem_filter.mpr ⟨γ.2, (triangleSpanDim_eq_finrank_span_equiv q a γ).trans
    (by rw [heq]; exact hdim)⟩,
    Subtype.ext (congrArg (fun x : {p : Finset V // IsTrianglePairAtZero q a p} ↦ x.1) heq)⟩

private lemma two_mul_cCount_eq_natCard_orderedTrianglePairs [Fintype V]
    (q : QuadraticForm F V) (a : F) (k : ℕ) :
    2 * cCount q a k =
      Nat.card {vw : V × V // vw.1 ≠ 0 ∧ vw.2 ≠ 0 ∧ vw.1 ≠ vw.2 ∧
        q vw.1 = a ∧ q vw.2 = a ∧ q (vw.1 - vw.2) = a ∧
        Module.finrank F (Submodule.span F ({vw.1, vw.2} : Set V)) = k} := by
  classical
  rw [cCount_eq_natCard_trianglePairs, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Finset.card_univ, ← Finset.card_univ]
  let Pk := {p : Finset V // IsTrianglePairAtZero q a p ∧
    Module.finrank F (Submodule.span F (p : Set V)) = k}
  let Ok := {vw : V × V // vw.1 ≠ 0 ∧ vw.2 ≠ 0 ∧ vw.1 ≠ vw.2 ∧
    q vw.1 = a ∧ q vw.2 = a ∧ q (vw.1 - vw.2) = a ∧
    Module.finrank F (Submodule.span F ({vw.1, vw.2} : Set V)) = k}
  let f : Ok → Pk := fun vw ↦
    ⟨{vw.1.1, vw.1.2}, ⟨Finset.card_pair vw.2.2.2.1, fun x hx y hy hxy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨vw.2.1, vw.2.2.1, vw.2.2.2.2.1, vw.2.2.2.2.2.1, vw.2.2.2.2.2.2.1⟩
      · exact ⟨vw.2.2.1, vw.2.1, vw.2.2.2.2.2.1, vw.2.2.2.2.1,
          by rw [← neg_sub, QuadraticMap.map_neg]; exact vw.2.2.2.2.2.2.1⟩
      · exact absurd rfl hxy⟩,
      by rw [Finset.coe_pair]; exact vw.2.2.2.2.2.2.2⟩
  symm
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := (Finset.univ : Finset Pk))
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ p ∈ (Finset.univ : Finset Pk),
      ((Finset.univ : Finset Ok).filter fun vw ↦ f vw = p).card = 2 := by
    intro p _
    obtain ⟨u, v, huv, hp_eq⟩ := Finset.card_eq_two.mp p.2.1.1
    have hpair := p.2.1.2 u (by rw [hp_eq]; simp) v (by rw [hp_eq]; simp) huv
    have hspan_uv : Module.finrank F (Submodule.span F ({u, v} : Set V)) = k := by
      have h := p.2.2; rwa [hp_eq, Finset.coe_pair] at h
    let uv : Ok := ⟨(u, v), hpair.1, hpair.2.1, huv, hpair.2.2.1, hpair.2.2.2.1, hpair.2.2.2.2,
      hspan_uv⟩
    let vu : Ok := ⟨(v, u), hpair.2.1, hpair.1, huv.symm, hpair.2.2.2.1, hpair.2.2.1,
      by rw [← neg_sub, QuadraticMap.map_neg]; exact hpair.2.2.2.2,
      by rw [Set.pair_comm]; exact hspan_uv⟩
    have hfilt : (Finset.univ : Finset Ok).filter (fun vw ↦ f vw = p) = {uv, vu} := by
      ext vw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hset : ({vw.1.1, vw.1.2} : Finset V) = {u, v} :=
          (congrArg Subtype.val h).trans hp_eq
        have h1 : vw.1.1 = u ∨ vw.1.1 = v := by simpa using congrArg (vw.1.1 ∈ ·) hset
        have h2 : vw.1.2 = u ∨ vw.1.2 = v := by simpa using congrArg (vw.1.2 ∈ ·) hset
        rcases h1 with h1u | h1v <;> rcases h2 with h2u | h2v
        · exact absurd (h1u.trans h2u.symm) vw.2.2.2.1
        · exact Or.inl (Subtype.ext (Prod.ext h1u h2v))
        · exact Or.inr (Subtype.ext (Prod.ext h1v h2u))
        · exact absurd (h1v.trans h2v.symm) vw.2.2.2.1
      · rcases h with rfl | rfl
        · exact Subtype.ext hp_eq.symm
        · exact Subtype.ext ((Finset.pair_comm v u).trans hp_eq.symm)
    rw [hfilt, Finset.card_pair fun h ↦ huv (congrArg (fun x : Ok ↦ x.1.1) h)]
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma card_mul_card_stabilizer_eq_card_group {G X : Type*} [Group G] [Finite G] [Finite X]
    (act : G → X → X) (hact_mul : ∀ g₁ g₂ x, act (g₁ * g₂) x = act g₁ (act g₂ x))
    (hact_one : ∀ x, act 1 x = x) (x₀ : X) (htrans : ∀ x : X, ∃ g : G, act g x₀ = x) :
    Nat.card X * Nat.card {g : G // act g x₀ = x₀} = Nat.card G := by
  cases nonempty_fintype G; cases nonempty_fintype X; classical
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← Finset.card_univ (α := G),
    Finset.card_eq_sum_card_fiberwise (f := fun g : G ↦ act g x₀) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ x ∈ (Finset.univ : Finset X),
      ((Finset.univ : Finset G).filter fun g ↦ act g x₀ = x).card =
        Fintype.card {g : G // act g x₀ = x₀} := fun x _ ↦ by
    obtain ⟨g₀, hg₀⟩ := htrans x
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun g hg ↦ ⟨g₀⁻¹ * g, by
        rw [hact_mul, (Finset.mem_filter.mp hg).2, ← hg₀, ← hact_mul, inv_mul_cancel, hact_one]⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ mul_left_cancel (Subtype.mk.inj h))
      fun ⟨h, hh⟩ _ ↦ ⟨g₀ * h,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hact_mul, hh, hg₀]⟩,
        Subtype.ext (by simp)⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Witt cancellation over finite fields (all characteristics)**: if `q₀, q₁, q₂` are
polar-nondegenerate quadratic forms on finite-dimensional spaces over a finite field `F` and
`q₀ ⊥ q₁ ≅ q₀ ⊥ q₂`, then `q₁ ≅ q₂`. -/
theorem equivalent_of_prod_equivalent_of_finite [Finite F]
    {V₀ V₁ V₂ : Type*} [AddCommGroup V₀] [Module F V₀] [FiniteDimensional F V₀]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {q₀ : QuadraticForm F V₀} {q₁ : QuadraticForm F V₁} {q₂ : QuadraticForm F V₂}
    (h₀ : IsNondegeneratePolar q₀) (h₁ : IsNondegeneratePolar q₁) (h₂ : IsNondegeneratePolar q₂)
    (heq : (q₀.prod q₁).Equivalent (q₀.prod q₂)) :
    q₁.Equivalent q₂ := by
  obtain ⟨e⟩ := heq
  have hdim : Module.finrank F V₁ = Module.finrank F V₂ := by
    have hfe := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, Module.finrank_prod] at hfe; omega
  by_cases h2 : (2 : F) = 0
  · have _ : CharP F 2 :=
      (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 2)).mpr (by simpa using h2)
    have hs₀ := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₀
    have hs₁ := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₁
    have hs₂ := QuadraticForm.hasSymplecticPolarBasis_of_polarBilin_nondegenerate h₂
    have harf := QuadraticForm.arfInvariant_eq_of_isometryEquiv (hs₀.prod hs₁) (hs₀.prod hs₂) e
    rw [QuadraticForm.arfInvariant_prod hs₀ hs₁, QuadraticForm.arfInvariant_prod hs₀ hs₂] at harf
    exact (equivalent_iff_finrank_eq_and_arfInvariant_eq_of_finite_charTwo h₁ h₂).mpr
      ⟨hdim, add_left_cancel harf⟩
  · let _ : Invertible (2 : F) := invertibleOfNonzero h2
    have hn₀ : q₀.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp h₀
    have hn₁ : q₁.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp h₁
    have hn₂ : q₂.Nondegenerate := isNondegeneratePolar_iff_nondegenerate.mp h₂
    have hdiscr := ((QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite
      (q₀.prod q₁) (hn₀.prod hn₁) (q₀.prod q₂) (hn₀.prod hn₂)).mp ⟨e⟩).2
    rw [TauCeti.formClass_prod q₀ hn₀ q₁ hn₁, TauCeti.formClass_prod q₀ hn₀ q₂ hn₂,
      TauCeti.RegularFormClass.discr_add, TauCeti.RegularFormClass.discr_add] at hdiscr
    exact (QuadraticForm.equivalent_iff_finrank_eq_and_discr_eq_of_finite q₁ hn₁ q₂ hn₂).mpr
      ⟨hdim, add_left_cancel hdiscr⟩

end SharedHelpers

/-! ### 2. Lemma 4.5(1) (`main.tex:1087`) -/

section Lemma45Part1

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma orderedTrianglePair_dim_one_iff {q : QuadraticForm F V} {a : F} (ha : a ≠ 0)
    (v w : V) :
    (v ≠ 0 ∧ w ≠ 0 ∧ v ≠ w ∧ q v = a ∧ q w = a ∧ q (v - w) = a ∧
        Module.finrank F (Submodule.span F ({v, w} : Set V)) = 1) ↔
      ((3 : F) = 0 ∧ v ∈ valueSet q a ∧ w = -v) := by
  constructor
  · rintro ⟨hv0, _, hvw, hqv, hqw, hqvw, hdim1⟩
    have hdep : ¬ LinearIndependent F ![v, w] := fun hli ↦ by
      have hrng : Submodule.span F (Set.range (![v, w] : Fin 2 → V)) =
          Submodule.span F ({v, w} : Set V) := by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      have h2 := (finrank_span_eq_card hli).symm
      rw [hrng, hdim1, Fintype.card_fin] at h2; omega
    have hw_mem : w ∈ Submodule.span F ({v} : Set V) := by
      by_contra hnot; exact hdep (linearIndependent_pair_of_not_mem_span_local hv0 hnot)
    rcases Submodule.mem_span_singleton.mp hw_mem with ⟨lam, rfl⟩
    have hlam_sq : lam ^ 2 = 1 := by
      rw [q.map_smul, hqv, smul_eq_mul, ← _root_.sq] at hqw
      exact sub_eq_zero.mp
        ((mul_eq_zero.mp (by linear_combination hqw : (lam ^ 2 - 1) * a = 0)).resolve_right ha)
    have hlam_neg : lam = -1 :=
      (sq_eq_one_iff.mp hlam_sq).resolve_left fun h1 ↦ hvw (by rw [h1, one_smul])
    have hw_eq : lam • v = -v := by rw [hlam_neg, neg_one_smul]
    rw [hw_eq] at hqvw ⊢
    rw [sub_neg_eq_add, ← two_smul F v, q.map_smul, hqv, smul_eq_mul] at hqvw
    exact ⟨(mul_eq_zero.mp (by linear_combination hqvw : (3 : F) * a = 0)).resolve_right ha,
      hqv, rfl⟩
  · rintro ⟨h3, hv, rfl⟩
    have hqv : q v = a := hv
    have hv0 : v ≠ 0 := fun h0 ↦ ha (by rw [← hqv, h0, map_zero])
    have h2ne : (2 : F) ≠ 0 := fun h2 ↦ one_ne_zero (by linear_combination h3 - h2 : (1 : F) = 0)
    have hne : v ≠ -v := fun h ↦ hv0 <|
      (smul_eq_zero.mp (by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h)).resolve_left h2ne
    have hspan : Submodule.span F ({v, -v} : Set V) = Submodule.span F ({v} : Set V) :=
      le_antisymm (Submodule.span_le.mpr fun x hx ↦ by
        rcases hx with rfl | rfl <;> [exact Submodule.subset_span (by simp);
          exact neg_mem (Submodule.subset_span (by simp))]) (Submodule.span_mono (by simp))
    refine ⟨hv0, neg_ne_zero.mpr hv0, hne, hqv, by simpa using hqv, ?_, by
      rw [hspan, finrank_span_singleton hv0]⟩
    rw [sub_neg_eq_add, ← two_smul F v, q.map_smul, hqv, smul_eq_mul]
    linear_combination a * h3

/-- **Lemma 4.5(1) (`main.tex:1087`, `char(F) ≠ 3`)**: for any quadratic form `q`
on a finite `F`-vector space `V` with `char(F) ≠ 3` and `a ≠ 0`, `cCount q a 1 = 0`. -/
theorem cCount_one_eq_zero_of_char_ne_three [Fintype V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0) :
    cCount q a 1 = 0 := by
  have h2 := two_mul_cCount_eq_natCard_orderedTrianglePairs q a 1
  have hempty : IsEmpty {vw : V × V // vw.1 ≠ 0 ∧ vw.2 ≠ 0 ∧ vw.1 ≠ vw.2 ∧
      q vw.1 = a ∧ q vw.2 = a ∧ q (vw.1 - vw.2) = a ∧
      Module.finrank F (Submodule.span F ({vw.1, vw.2} : Set V)) = 1} :=
    ⟨fun ⟨⟨v, w⟩, h⟩ ↦ h3 ((orderedTrianglePair_dim_one_iff ha v w).mp h).1⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty)] at h2; omega

/-- **Lemma 4.5(1) (`main.tex:1087`, `char(F) = 3`, double-counting form)**:
for any quadratic form `q` on a finite `F`-vector space `V` with `(3 : F) = 0` and `a ≠ 0`,
`2 * cCount q a 1 = Nat.card (valueSet q a)`. -/
theorem two_mul_cCount_one_eq_of_char_three [Fintype V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) (h3 : (3 : F) = 0) :
    2 * cCount q a 1 = Nat.card (valueSet q a) := by
  rw [two_mul_cCount_eq_natCard_orderedTrianglePairs q a 1]
  refine Nat.card_congr
    { toFun := fun ⟨⟨v, w⟩, h⟩ ↦ ⟨v, ((orderedTrianglePair_dim_one_iff ha v w).mp h).2.1⟩
      invFun := fun ⟨v, hv⟩ ↦
        ⟨(v, -v), (orderedTrianglePair_dim_one_iff ha v (-v)).mpr ⟨h3, hv, rfl⟩⟩
      left_inv := fun ⟨⟨v, w⟩, h⟩ ↦ Subtype.ext <| Prod.ext rfl <|
        ((orderedTrianglePair_dim_one_iff ha v w).mp h).2.2.symm
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- **Lemma 4.5(1) (`main.tex:1087`, `char(F) = 3`, division form)**:
for any quadratic form `q` on a finite `F`-vector space `V` with `(3 : F) = 0` and `a ≠ 0`,
`cCount q a 1 = Nat.card (valueSet q a) / 2` and `2 ∣ Nat.card (valueSet q a)`. -/
theorem cCount_one_eq_div_two_of_char_three [Fintype V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) (h3 : (3 : F) = 0) :
    cCount q a 1 = Nat.card (valueSet q a) / 2 ∧ 2 ∣ Nat.card (valueSet q a) := by
  have h := two_mul_cCount_one_eq_of_char_three (q := q) ha h3
  exact ⟨by omega, ⟨cCount q a 1, h.symm⟩⟩

end Lemma45Part1

/-! ### 3. Lemma 4.5(2) (`main.tex:1088–1090`) -/

section Lemma45Part2

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private noncomputable def isometryEquiv_span_singleton {q : QuadraticForm F V} {a : F}
    (ha : a ≠ 0) {v : V} (hv : q v = a) :
    (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).IsometryEquiv
      (q.restrict (Submodule.span F ({v} : Set V))) := by
  have hv0 : v ≠ 0 := fun h0 ↦ ha (by rw [← hv, h0, map_zero])
  have hli : LinearIndependent F ![v] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    fin_cases i; simp only [Fin.sum_univ_one, Matrix.cons_val_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hv0
  have hrng : Submodule.span F (Set.range (![v] : Fin 1 → V)) = Submodule.span F ({v} : Set V) := by
    simp [Matrix.range_cons, Matrix.range_empty]
  let e : (Fin 1 → F) ≃ₗ[F] Submodule.span F ({v} : Set V) :=
    (Module.Basis.span hli).equivFun.symm.trans (LinearEquiv.ofEq _ _ hrng)
  refine ⟨e, fun x ↦ ?_⟩
  have hx : (e x : V) = x 0 • v := by
    simp [e, Module.Basis.equivFun_symm_apply, Module.Basis.span_apply]
  change q (e x : V) = QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a) x
  rw [hx, q.map_smul, hv, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, smul_eq_mul,
    smul_eq_mul]
  ring

private lemma natCard_valueSet_sdiff_zero_eq_of_equivalent {W : Type*} [AddCommGroup W] [Module F W]
    {q₁ : QuadraticForm F V} {q₂ : QuadraticForm F W} (heq : q₁.Equivalent q₂) (c : F) :
    Nat.card (valueSet q₁ c \ ({0} : Set V) : Set V) =
      Nat.card (valueSet q₂ c \ ({0} : Set W) : Set W) := by
  obtain ⟨e⟩ := heq
  refine Nat.card_congr
    { toFun := fun ⟨x, hx⟩ ↦ ⟨e x,
        ⟨by change q₂ (e x) = c; rw [e.map_app]; exact hx.1,
         fun h0 ↦ hx.2 (e.injective (h0.trans (map_zero e).symm))⟩⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨e.symm y,
        ⟨by change q₁ (e.symm y) = c; rw [e.symm.map_app]; exact hy.1,
         fun h0 ↦ hy.2 (e.symm.injective (h0.trans (map_zero e.symm).symm))⟩⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (e.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (e.apply_symm_apply y) }

/-- Over a field with `2` invertible, a quadratic form `q` represents `a ≠ 0` (`a ∈ unitRepSet q`)
if and only if `q` splits orthogonally as `⟨a⟩ ⊥ q|_W` for some submodule `W`. -/
theorem mem_unitRepSet_iff_exists_split_one [Invertible (2 : F)] [FiniteDimensional F V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) :
    a ∈ unitRepSet q ↔
      ∃ W : Submodule F V,
        q.Equivalent
          ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod (q.restrict W)) := by
  rw [mem_unitRepSet]
  constructor
  · rintro ⟨_, v, hv⟩
    let L := Submodule.span F ({v} : Set V)
    let P := LinearMap.BilinForm.orthogonal q.polarBilin L
    have heL : (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).Equivalent (q.restrict L) :=
      ⟨isometryEquiv_span_singleton ha hv⟩
    have hnd1 : IsNondegeneratePolar (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)) := by
      rw [← vecCons_fin1_eq a]
      exact isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero (Invertible.ne_zero 2) ha)
    have hL : IsNondegeneratePolar (q.restrict L) :=
      (Equivalent.isNondegeneratePolar_iff heL).mp hnd1
    exact ⟨P, QuadraticMap.Equivalent.trans ⟨(isometryEquivProdOrthogonal q L hL).symm⟩
      (Equivalent.prod heL.symm (QuadraticMap.Equivalent.refl _))⟩
  · rintro ⟨W, ⟨e⟩⟩
    refine ⟨ha, e.symm (![1], 0), ?_⟩
    rw [e.symm.map_app]
    simp [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply]

/-- **Lemma 4.5(2) (`main.tex:1088–1090`, sharp universal formula for all
`char(F) ≠ 2`, double-counting form)**: if `q ≅ ⟨a⟩ ⊥ q'` with `a ≠ 0` and `q` polar-nondegenerate,
then `2 * cCount q a 2 = |V_{q, a}| * |V_{q', 3a} \ {0}|`. -/
theorem two_mul_cCount_two_eq_of_split_one [Finite F] [Invertible (2 : F)]
    [FiniteDimensional F V] [Fintype V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {q : QuadraticForm F V} {q' : QuadraticForm F W} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0)
    (heq : q.Equivalent ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod q')) :
    2 * cCount q a 2 =
      Nat.card (valueSet q a) * Nat.card (valueSet q' (3 * a) \ ({0} : Set W) : Set W) := by
  classical
  have hnd1 : IsNondegeneratePolar (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)) := by
    rw [← vecCons_fin1_eq a]
    exact isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero (Invertible.ne_zero 2) ha)
  have hq' : IsNondegeneratePolar q' :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff heq).mp hq)).2
  rw [two_mul_cCount_eq_natCard_orderedTrianglePairs q a 2]
  let O2 := {vw : V × V // vw.1 ≠ 0 ∧ vw.2 ≠ 0 ∧ vw.1 ≠ vw.2 ∧
    q vw.1 = a ∧ q vw.2 = a ∧ q (vw.1 - vw.2) = a ∧
    Module.finrank F (Submodule.span F ({vw.1, vw.2} : Set V)) = 2}
  rw [Nat.card_eq_fintype_card (α := O2), Nat.card_eq_fintype_card (α := valueSet q a),
    ← Finset.card_univ (α := O2), ← Finset.card_univ (α := valueSet q a)]
  let fstVal : O2 → valueSet q a := fun vw ↦ ⟨vw.1.1, vw.2.2.2.2.1⟩
  rw [Finset.card_eq_sum_card_fiberwise (f := fstVal) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfib : ∀ v ∈ (Finset.univ : Finset (valueSet q a)),
      ((Finset.univ : Finset O2).filter fun vw ↦ fstVal vw = v).card =
        Nat.card (valueSet q' (3 * a) \ ({0} : Set W) : Set W) := by
    intro ⟨v, hv⟩ _
    have hqv : q v = a := hv
    have hv0 : v ≠ 0 := fun h0 ↦ ha (by rw [← hqv, h0, map_zero])
    let L := Submodule.span F ({v} : Set V)
    let P := LinearMap.BilinForm.orthogonal q.polarBilin L
    have heL : (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).Equivalent (q.restrict L) :=
      ⟨isometryEquiv_span_singleton ha hqv⟩
    have hL : IsNondegeneratePolar (q.restrict L) :=
      (Equivalent.isNondegeneratePolar_iff heL).mp hnd1
    have hsplit : ((q.restrict L).prod (q.restrict P)).Equivalent q :=
      ⟨isometryEquivProdOrthogonal q L hL⟩
    have hP_nd : IsNondegeneratePolar (q.restrict P) :=
      (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff hsplit).mpr hq)).2
    have hP_eq : (q.restrict P).Equivalent q' :=
      equivalent_of_prod_equivalent_of_finite hnd1 hP_nd hq'
        ((Equivalent.prod heL (QuadraticMap.Equivalent.refl _)).trans (hsplit.trans heq))
    rw [← natCard_valueSet_sdiff_zero_eq_of_equivalent hP_eq (3 * a), Nat.card_eq_fintype_card,
      ← Finset.card_univ]
    have hdisj : Disjoint L P := (isCompl_orthogonal_of_nondegeneratePolar_restrict hL).disjoint
    have h2ne : (2 : F) ≠ 0 := Invertible.ne_zero 2
    have hmul2 : (2 : F) * ⅟2 = 1 := mul_invOf_self 2
    let S_P : Set P := valueSet (q.restrict P) (3 * a) \ ({0} : Set P)
    refine Finset.card_bij
      (fun vw hvw ↦
        have hv_eq : vw.1.1 = v := congrArg Subtype.val (Finset.mem_filter.mp hvw).2
        have htri := (repGraph_isTriangle_at_zero_iff q a vw.1.1 vw.1.2).mp
          ⟨vw.2.1, vw.2.2.1, vw.2.2.2.1, vw.2.2.2.2.1, vw.2.2.2.2.2.1, vw.2.2.2.2.2.2.1⟩
        have hpol : QuadraticMap.polar q v vw.1.2 = a := hv_eq ▸ htri.2.2.2.2.2
        have hxP : (2 : F) • vw.1.2 - v ∈ P := by
          rw [LinearMap.BilinForm.mem_orthogonal_iff]
          intro u hu
          rcases Submodule.mem_span_singleton.mp hu with ⟨c, rfl⟩
          simp only [QuadraticMap.polarBilin_apply_apply, sub_eq_add_neg,
            QuadraticMap.polar_add_right, QuadraticMap.polar_neg_right,
            QuadraticMap.polar_smul_left, QuadraticMap.polar_smul_right, QuadraticMap.polar_self,
            hpol, hqv, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
          ring
        (⟨⟨(2 : F) • vw.1.2 - v, hxP⟩, ⟨by
          change q ((2 : F) • vw.1.2 - v) = 3 * a
          rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg, q.map_smul,
            vw.2.2.2.2.2.1, hqv, QuadraticMap.polar_neg_right, QuadraticMap.polar_smul_left,
            QuadraticMap.polar_comm q vw.1.2 v, hpol, smul_eq_mul]
          ring, fun h0 ↦ by
          have h2w : v = (2 : F) • vw.1.2 := (sub_eq_zero.mp (congrArg Subtype.val h0)).symm
          have hsp : Submodule.span F ({vw.1.1, vw.1.2} : Set V) =
              Submodule.span F ({vw.1.2} : Set V) := by
            rw [hv_eq, h2w]
            exact le_antisymm (Submodule.span_le.mpr fun z hz ↦ by
              rcases hz with rfl | rfl
              · exact Submodule.smul_mem _ 2 (Submodule.subset_span (by simp))
              · exact Submodule.subset_span (by simp)) (Submodule.span_mono (by simp))
          have hdim := vw.2.2.2.2.2.2.2
          rw [hsp, finrank_span_singleton vw.2.2.1] at hdim; omega⟩⟩ : S_P))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun vw₁ h₁ vw₂ h₂ h ↦ by
        have hv₁ : vw₁.1.1 = v := congrArg Subtype.val (Finset.mem_filter.mp h₁).2
        have hv₂ : vw₂.1.1 = v := congrArg Subtype.val (Finset.mem_filter.mp h₂).2
        have hsub : (2 : F) • vw₁.1.2 - v = (2 : F) • vw₂.1.2 - v :=
          congrArg (fun z : S_P ↦ (z.1 : V)) h
        exact Subtype.ext (Prod.ext (hv₁.trans hv₂.symm)
          (smul_right_injective V h2ne (sub_left_inj.mp hsub))))
      fun ⟨⟨x, hxP⟩, hx_mem⟩ _ ↦ ?_
    have hqx : q x = 3 * a := hx_mem.1
    have hx0 : x ≠ 0 := fun h0 ↦ hx_mem.2 (Subtype.ext h0)
    have hpol_vx : QuadraticMap.polar q v x = 0 := by
      simpa [QuadraticMap.polarBilin_apply_apply] using
        (LinearMap.BilinForm.mem_orthogonal_iff.mp hxP) v (Submodule.subset_span (by simp))
    let w : V := ⅟(2 : F) • (v + x)
    have h2w : (2 : F) • w - v = x := by
      simp only [w, smul_smul, hmul2, one_smul, add_sub_cancel_left]
    have hqw : q w = a := by
      simp only [w, q.map_smul, QuadraticMap.map_add (⇑q), hqv, hqx, hpol_vx, add_zero, smul_eq_mul]
      calc ⅟(2 : F) * ⅟2 * (a + 3 * a) = ((2 : F) * ⅟2) * ((2 : F) * ⅟2) * a := by ring
        _ = a := by rw [hmul2, one_mul, one_mul]
    have hpol_vw : QuadraticMap.polar q v w = a := by
      simp only [w, QuadraticMap.polar_smul_right, QuadraticMap.polar_add_right,
        QuadraticMap.polar_self, hqv, hpol_vx, add_zero, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
      calc ⅟(2 : F) * (2 * a) = ((2 : F) * ⅟2) * a := by ring
        _ = a := by rw [hmul2, one_mul]
    have hqvw : q (v - w) = a := by
      rw [sub_eq_add_neg, QuadraticMap.map_add (⇑q), QuadraticMap.map_neg, hqv, hqw,
        QuadraticMap.polar_neg_right, hpol_vw]; ring
    have hw0 : w ≠ 0 := fun h0 ↦ ha (by rw [← hqw, h0, map_zero])
    have hvw_ne : v ≠ w := fun h ↦ ha (by rw [← hqvw, h, sub_self, map_zero])
    have hw_not_L : w ∉ L := fun hwL ↦ by
      have hxL : x ∈ L := by
        rw [← h2w]
        exact Submodule.sub_mem L (Submodule.smul_mem L 2 hwL) (Submodule.subset_span (by simp))
      exact hx0 (Submodule.disjoint_def.mp hdisj x hxL hxP)
    have hli : LinearIndependent F ![v, w] :=
      linearIndependent_pair_of_not_mem_span_local hv0 hw_not_L
    have hdim2 : Module.finrank F (Submodule.span F ({v, w} : Set V)) = 2 := by
      have hrng : Submodule.span F (Set.range (![v, w] : Fin 2 → V)) =
          Submodule.span F ({v, w} : Set V) := by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      rw [← hrng, finrank_span_eq_card hli, Fintype.card_fin]
    exact ⟨⟨(v, w), hv0, hw0, hvw_ne, hqv, hqw, hqvw, hdim2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext rfl⟩,
      Subtype.ext (Subtype.ext h2w)⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]

/-- **Lemma 4.5(2) (`main.tex:1088–1090`, sharp universal formula for all
`char(F) ≠ 2`, division form)**: `cCount q a 2 = |V_{q, a}| * |V_{q', 3a} \ {0}| / 2`. -/
theorem cCount_two_eq_div_two_of_split_one [Finite F] [Invertible (2 : F)]
    [FiniteDimensional F V] [Fintype V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {q : QuadraticForm F V} {q' : QuadraticForm F W} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0)
    (heq : q.Equivalent ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod q')) :
    cCount q a 2 =
      Nat.card (valueSet q a) * Nat.card (valueSet q' (3 * a) \ ({0} : Set W) : Set W) / 2 := by
  have h := two_mul_cCount_two_eq_of_split_one hq ha heq; omega

/-- **Lemma 4.5(2) (`main.tex:1088–1090`, `char(F) ≠ 2, 3`, double-counting form)**:
when `(3 : F) ≠ 0`, `0 ∉ V_{q', 3a}`, recovering the literal paper formula
`2 * cCount q a 2 = |V_{q, a}| * |V_{q', 3a}|`. -/
theorem two_mul_cCount_two_eq_of_split_one_of_char_ne_three [Finite F] [Invertible (2 : F)]
    [FiniteDimensional F V] [Fintype V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {q : QuadraticForm F V} {q' : QuadraticForm F W} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0)
    (heq : q.Equivalent ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod q')) :
    2 * cCount q a 2 = Nat.card (valueSet q a) * Nat.card (valueSet q' (3 * a)) := by
  have h0_not : (0 : W) ∉ valueSet q' (3 * a) := fun h0 ↦
    mul_ne_zero h3 ha (by simpa [mem_valueSet] using h0.symm)
  simpa [Set.sdiff_singleton_eq_self h0_not] using two_mul_cCount_two_eq_of_split_one hq ha heq

/-- **Lemma 4.5(2) (`main.tex:1088–1090`, `char(F) ≠ 2, 3`, division form)**:
`cCount q a 2 = |V_{q, a}| * |V_{q', 3a}| / 2`. -/
theorem cCount_two_eq_div_two_of_split_one_of_char_ne_three [Finite F] [Invertible (2 : F)]
    [FiniteDimensional F V] [Fintype V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {q : QuadraticForm F V} {q' : QuadraticForm F W} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0)
    (heq : q.Equivalent ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod q')) :
    cCount q a 2 = Nat.card (valueSet q a) * Nat.card (valueSet q' (3 * a)) / 2 := by
  have h := two_mul_cCount_two_eq_of_split_one_of_char_ne_three hq ha h3 heq; omega

/-- **Lemma 4.5(2) (`main.tex:1088–1090`, otherwise branch)**: if `a ∉ unitRepSet q`
(`a ≠ 0`), then `cCount q a 2 = 0`. -/
theorem cCount_two_eq_zero_of_not_mem_unitRepSet [Fintype V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) (hnot : a ∉ unitRepSet q) :
    cCount q a 2 = 0 := by
  have h2 := two_mul_cCount_eq_natCard_orderedTrianglePairs q a 2
  have hempty : IsEmpty {vw : V × V // vw.1 ≠ 0 ∧ vw.2 ≠ 0 ∧ vw.1 ≠ vw.2 ∧
      q vw.1 = a ∧ q vw.2 = a ∧ q (vw.1 - vw.2) = a ∧
      Module.finrank F (Submodule.span F ({vw.1, vw.2} : Set V)) = 2} :=
    ⟨fun ⟨⟨v, _⟩, _, _, _, hqv, _, _, _⟩ ↦ hnot (mem_unitRepSet.mpr ⟨ha, v, hqv⟩)⟩
  rw [Nat.card_eq_zero.mpr (Or.inl hempty)] at h2; omega

/-- **Lemma 4.5(2) (`main.tex:1088–1090`, otherwise branch in split form)**: if no
submodule `W` satisfies `q ≅ ⟨a⟩ ⊥ q|_W`, then `cCount q a 2 = 0`. -/
theorem cCount_two_eq_zero_of_no_split_one [Invertible (2 : F)] [FiniteDimensional F V] [Fintype V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0)
    (hno : ¬ ∃ W : Submodule F V,
      q.Equivalent ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod (q.restrict W))) :
    cCount q a 2 = 0 :=
  cCount_two_eq_zero_of_not_mem_unitRepSet ha fun hmem ↦
    hno ((mem_unitRepSet_iff_exists_split_one ha).mp hmem)

end Lemma45Part2

/-! ### 4. Lemma 4.5(3) (`main.tex:1091–1093`) -/

section Lemma45Part3

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

private lemma isNondegeneratePolar_binaryQuadForm_inv {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0) :
    IsNondegeneratePolar (binaryQuadForm a a⁻¹) := by
  refine isNondegeneratePolar_binaryQuadForm fun h4 ↦ h3 ?_
  rw [mul_assoc, mul_inv_cancel₀ ha, mul_one] at h4; linear_combination h4

/-- **Witt transitivity on `[a, a⁻¹]`-subspaces over finite fields**: when `char(F) ≠ 3` and
`a ≠ 0`, `O(q)` acts transitively on
`{W : Submodule F V | (q.restrict W).Equivalent (binaryQuadForm a a⁻¹)}`. -/
theorem exists_orthogonalGroup_map_eq_of_equivalent_binaryQuadForm [Finite F]
    [FiniteDimensional F V] {q : QuadraticForm F V} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0) {W₁ W₂ : Submodule F V}
    (hW₁ : (q.restrict W₁).Equivalent (binaryQuadForm a a⁻¹))
    (hW₂ : (q.restrict W₂).Equivalent (binaryQuadForm a a⁻¹)) :
    ∃ σ : TauCeti.QuadraticMap.orthogonalGroup q,
      W₁.map (σ : V ≃ₗ[F] V).toLinearMap = W₂ := by
  have hB_nd : IsNondegeneratePolar (binaryQuadForm a a⁻¹) :=
    isNondegeneratePolar_binaryQuadForm_inv ha h3
  have hW₁_nd : IsNondegeneratePolar (q.restrict W₁) :=
    (Equivalent.isNondegeneratePolar_iff hW₁).mpr hB_nd
  have hW₂_nd : IsNondegeneratePolar (q.restrict W₂) :=
    (Equivalent.isNondegeneratePolar_iff hW₂).mpr hB_nd
  let P₁ := LinearMap.BilinForm.orthogonal q.polarBilin W₁
  let P₂ := LinearMap.BilinForm.orthogonal q.polarBilin W₂
  let d₁ := isometryEquivProdOrthogonal q W₁ hW₁_nd
  let d₂ := isometryEquivProdOrthogonal q W₂ hW₂_nd
  have hP₁_nd : IsNondegeneratePolar (q.restrict P₁) :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff ⟨d₁⟩).mpr hq)).2
  have hP₂_nd : IsNondegeneratePolar (q.restrict P₂) :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff ⟨d₂⟩).mpr hq)).2
  have hP_eq : (q.restrict P₁).Equivalent (q.restrict P₂) :=
    equivalent_of_prod_equivalent_of_finite hB_nd hP₁_nd hP₂_nd <|
      (Equivalent.prod hW₁.symm (QuadraticMap.Equivalent.refl _)).trans <|
        QuadraticMap.Equivalent.trans ⟨d₁⟩ <|
          QuadraticMap.Equivalent.trans ⟨d₂.symm⟩ <|
            Equivalent.prod hW₂ (QuadraticMap.Equivalent.refl _)
  obtain ⟨eW⟩ := hW₁.trans hW₂.symm
  obtain ⟨eP⟩ := hP_eq
  let φ : q.IsometryEquiv q := d₁.symm.trans ((eW.prod eP).trans d₂)
  let σ : TauCeti.QuadraticMap.orthogonalGroup q :=
    (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm φ
  refine ⟨σ, le_antisymm ?_ ?_⟩
  · rintro y ⟨x, hx, rfl⟩
    change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm φ : V ≃ₗ[F] V) :
      V → V) x ∈ W₂
    rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
    change d₂ (eW (d₁.symm x).1, eP (d₁.symm x).2) ∈ W₂
    rw [prodOrthogonal_symm_left q W₁ hW₁_nd hx, map_zero, prodOrthogonal_apply]
    simp
  · intro y hy
    let x : V := (eW.symm ⟨y, hy⟩ : V)
    refine ⟨x, (eW.symm ⟨y, hy⟩).2, ?_⟩
    change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm φ : V ≃ₗ[F] V) :
      V → V) x = y
    rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
    change d₂ (eW (d₁.symm x).1, eP (d₁.symm x).2) = y
    rw [prodOrthogonal_symm_left q W₁ hW₁_nd (eW.symm ⟨y, hy⟩).2, map_zero]
    have hpair : (⟨x, (eW.symm ⟨y, hy⟩).2⟩ : W₁) = eW.symm ⟨y, hy⟩ := rfl
    rw [hpair, eW.apply_symm_apply, prodOrthogonal_apply]; simp

/-- Canonical bijection between the stabilizer in `O(q)` of a polar-nondegenerate submodule `W` and
`O(q|_W) × O(q|_{W^⊥})`. -/
@[nolint defsWithUnderscore]
noncomputable def orthogonalGroupStabilizerEquivProd [FiniteDimensional F V]
    (q : QuadraticForm F V) (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W)) :
    {σ : TauCeti.QuadraticMap.orthogonalGroup q // W.map (σ : V ≃ₗ[F] V).toLinearMap = W} ≃
      TauCeti.QuadraticMap.orthogonalGroup (q.restrict W) ×
        TauCeti.QuadraticMap.orthogonalGroup
          (q.restrict (LinearMap.BilinForm.orthogonal q.polarBilin W)) := by
  let P := LinearMap.BilinForm.orthogonal q.polarBilin W
  let d := isometryEquivProdOrthogonal q W hW
  have hpresP : ∀ (σ : TauCeti.QuadraticMap.orthogonalGroup q),
      W.map (σ : V ≃ₗ[F] V).toLinearMap = W →
      ∀ p : V, p ∈ P → (σ : V ≃ₗ[F] V) p ∈ P := fun σ hσ p hp ↦ by
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro w hw
    rcases (hσ.symm ▸ hw : w ∈ W.map (σ : V ≃ₗ[F] V).toLinearMap) with ⟨w', hw', rfl⟩
    have hmap : ∀ x : V, q ((σ : V ≃ₗ[F] V) x) = q x :=
      fun x ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2 x
    have h0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp hp) w' hw'
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      LinearEquiv.coe_toLinearMap] at h0 ⊢
    rw [← map_add (σ : V ≃ₗ[F] V), hmap, hmap, hmap]
    exact h0
  have hinvW : ∀ (σ : TauCeti.QuadraticMap.orthogonalGroup q),
      W.map (σ : V ≃ₗ[F] V).toLinearMap = W →
      W.map ((σ⁻¹ : TauCeti.QuadraticMap.orthogonalGroup q) : V ≃ₗ[F] V).toLinearMap = W :=
    fun σ hσ ↦ le_antisymm
      (fun y ⟨x, hx, hy⟩ ↦ by
        rcases (hσ.symm ▸ hx : x ∈ W.map (σ : V ≃ₗ[F] V).toLinearMap) with ⟨w, hw, rfl⟩
        have hcancel : (((σ⁻¹ : TauCeti.QuadraticMap.orthogonalGroup q) : V ≃ₗ[F] V)
            ((σ : V ≃ₗ[F] V) w)) = w := (σ : V ≃ₗ[F] V).symm_apply_apply w
        rw [← hy, LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, hcancel]; exact hw)
      (fun x hx ↦ ⟨(σ : V ≃ₗ[F] V) x, by rw [← hσ]; exact ⟨x, hx, rfl⟩,
        (σ : V ≃ₗ[F] V).symm_apply_apply x⟩)
  let mkIso (U : Submodule F V) (σ : TauCeti.QuadraticMap.orthogonalGroup q)
      (h1 : ∀ u : V, u ∈ U → (σ : V ≃ₗ[F] V) u ∈ U)
      (h2 : ∀ u : V, u ∈ U → ((σ⁻¹ : TauCeti.QuadraticMap.orthogonalGroup q) : V ≃ₗ[F] V) u ∈ U) :
      TauCeti.QuadraticMap.orthogonalGroup (q.restrict U) :=
    (TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv (q.restrict U)).symm
      { toLinearEquiv :=
          { toFun := fun u ↦ ⟨(σ : V ≃ₗ[F] V) u.1, h1 u.1 u.2⟩
            invFun := fun u ↦
              ⟨((σ⁻¹ : TauCeti.QuadraticMap.orthogonalGroup q) : V ≃ₗ[F] V) u.1, h2 u.1 u.2⟩
            map_add' := fun _ _ ↦ Subtype.ext (map_add (σ : V ≃ₗ[F] V) _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul (σ : V ≃ₗ[F] V) _ _)
            left_inv := fun u ↦ Subtype.ext ((σ : V ≃ₗ[F] V).symm_apply_apply u.1)
            right_inv := fun u ↦ Subtype.ext ((σ : V ≃ₗ[F] V).apply_symm_apply u.1) }
        map_app' := fun u ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2 u.1 }
  refine
    { toFun := fun ⟨σ, hσ⟩ ↦
        (mkIso W σ (fun _ hu ↦ hσ.le ⟨_, hu, rfl⟩) (fun _ hu ↦ (hinvW σ hσ).le ⟨_, hu, rfl⟩),
         mkIso P σ (hpresP σ hσ) (hpresP σ⁻¹ (hinvW σ hσ)))
      invFun := fun ⟨τW, τP⟩ ↦
        let eW := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv (q.restrict W) τW
        let eP := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv (q.restrict P) τP
        let φ : q.IsometryEquiv q := d.symm.trans ((eW.prod eP).trans d)
        ⟨(TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm φ, le_antisymm
          (fun y ⟨x, hx, hy⟩ ↦ by
            rw [← hy, LinearEquiv.coe_toLinearMap]
            change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm φ :
              V ≃ₗ[F] V) : V → V) x ∈ W
            rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
            change d (eW (d.symm x).1, eP (d.symm x).2) ∈ W
            rw [prodOrthogonal_symm_left q W hW hx, map_zero, prodOrthogonal_apply]; simp)
          (fun y hy ↦ by
            let x : V := (eW.symm ⟨y, hy⟩ : V)
            refine ⟨x, (eW.symm ⟨y, hy⟩).2, ?_⟩
            rw [LinearEquiv.coe_toLinearMap]
            change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm φ :
              V ≃ₗ[F] V) : V → V) x = y
            rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
            change d (eW (d.symm x).1, eP (d.symm x).2) = y
            rw [prodOrthogonal_symm_left q W hW (eW.symm ⟨y, hy⟩).2, map_zero]
            have hpair : (⟨x, (eW.symm ⟨y, hy⟩).2⟩ : W) = eW.symm ⟨y, hy⟩ := rfl
            rw [hpair, eW.apply_symm_apply, prodOrthogonal_apply]; simp)⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext; apply Subtype.ext; apply LinearEquiv.ext; intro v
        rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
        rcases d.surjective v with ⟨⟨w, p⟩, rfl⟩
        have hd_val : (d (w, p) : V) = w.1 + p.1 := prodOrthogonal_apply q W hW w p
        change d (_, _) = (σ : V ≃ₗ[F] V) (d (w, p))
        rw [prodOrthogonal_apply, hd_val, map_add]
        simp [mkIso]
      right_inv := fun ⟨τW, τP⟩ ↦ by
        let eW := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv (q.restrict W) τW
        let eP := TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv (q.restrict P) τP
        refine Prod.ext ?_ ?_
        · apply Subtype.ext; apply LinearEquiv.ext; intro z; apply Subtype.ext
          rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
          change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm _ :
            V ≃ₗ[F] V) : V → V) z.1 = _
          rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
          change (d (eW (d.symm z.1).1, eP (d.symm z.1).2) : V) = _
          rw [prodOrthogonal_symm_left q W hW z.2, map_zero, prodOrthogonal_apply]
          simp [eW, TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv]
        · apply Subtype.ext; apply LinearEquiv.ext; intro z; apply Subtype.ext
          rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
          change (((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv q).symm _ :
            V ≃ₗ[F] V) : V → V) z.1 = _
          rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]
          change (d (eW (d.symm z.1).1, eP (d.symm z.1).2) : V) = _
          rw [prodOrthogonal_symm_right q W hW z.2, map_zero, prodOrthogonal_apply]
          simp [eP, TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv] }

/-- The first component of `orthogonalGroupStabilizerEquivProd` restricts `σ` to `W`. -/
@[simp]
lemma orthogonalGroupStabilizerEquivProd_fst_apply [FiniteDimensional F V]
    (q : QuadraticForm F V) (W : Submodule F V) (hW : IsNondegeneratePolar (q.restrict W))
    (σ : {σ : TauCeti.QuadraticMap.orthogonalGroup q // W.map (σ : V ≃ₗ[F] V).toLinearMap = W})
    (w : W) :
    (((orthogonalGroupStabilizerEquivProd q W hW σ).1 : W ≃ₗ[F] W) w : V) =
      (σ.1 : V ≃ₗ[F] V) w.1 := by
  change ((((TauCeti.QuadraticMap.orthogonalGroupEquivIsometryEquiv (q.restrict W)).symm _ :
    W ≃ₗ[F] W) : W → W) w : V) = _
  rw [TauCeti.QuadraticMap.coe_orthogonalGroupEquivIsometryEquiv_symm]; rfl

/-- **Orbit-stabilizer count of `[a, a⁻¹]`-subspaces (`main.tex:1118–1122`)**: if `char(F) ≠ 3`,
`a ≠ 0`, `q` is polar-nondegenerate, and `q ≅ [a, a⁻¹] ⊥ q'`, then
`|{W | q|_W ≅ [a, a⁻¹]}| * (|O([a, a⁻¹])| * |O(q')|) = |O(q)|`. -/
theorem natCard_binaryQuadForm_subspaces_mul_eq [Finite F] [FiniteDimensional F V]
    {W' : Type*} [AddCommGroup W'] [Module F W'] [FiniteDimensional F W']
    {q : QuadraticForm F V} {q' : QuadraticForm F W'} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0)
    (heq : q.Equivalent ((binaryQuadForm a a⁻¹).prod q')) :
    Nat.card {W : Submodule F V | (q.restrict W).Equivalent (binaryQuadForm a a⁻¹)} *
        (Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
          Nat.card (TauCeti.QuadraticMap.orthogonalGroup q')) =
      Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) := by
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (TauCeti.QuadraticMap.orthogonalGroup q) := finite_orthogonalGroup q
  obtain ⟨e⟩ := heq
  let S := {W : Submodule F V | (q.restrict W).Equivalent (binaryQuadForm a a⁻¹)}
  let W₀ : Submodule F V :=
    (LinearMap.range (LinearMap.inl F (Fin 2 → F) W')).map e.symm.toLinearEquiv.toLinearMap
  let eW₀ : (binaryQuadForm a a⁻¹).IsometryEquiv (q.restrict W₀) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ ⟨e.symm (x, 0), ⟨(x, 0), ⟨x, rfl⟩, rfl⟩⟩
          invFun := fun z ↦ (e z.1).1
          map_add' := fun _ _ ↦ Subtype.ext (by simp [← map_add])
          map_smul' := fun _ _ ↦ Subtype.ext (by simp [← map_smul])
          left_inv := fun _ ↦ by simp
          right_inv := fun ⟨_, hz⟩ ↦ by rcases hz with ⟨_, ⟨x, rfl⟩, rfl⟩; simp }
      map_app' := fun x ↦ by
        change q (e.symm (x, 0)) = binaryQuadForm a a⁻¹ x
        rw [e.symm.map_app]; simp [QuadraticMap.prod_apply] }
  have hW₀_S : W₀ ∈ S := ⟨eW₀.symm⟩
  have hB_nd : IsNondegeneratePolar (binaryQuadForm a a⁻¹) :=
    isNondegeneratePolar_binaryQuadForm_inv ha h3
  have hW₀_nd : IsNondegeneratePolar (q.restrict W₀) :=
    (Equivalent.isNondegeneratePolar_iff ⟨eW₀⟩).mp hB_nd
  let P₀ := LinearMap.BilinForm.orthogonal q.polarBilin W₀
  have hP₀_nd : IsNondegeneratePolar (q.restrict P₀) :=
    (isNondegeneratePolar_of_prod
      ((Equivalent.isNondegeneratePolar_iff ⟨isometryEquivProdOrthogonal q W₀ hW₀_nd⟩).mpr hq)).2
  have hq'_nd : IsNondegeneratePolar q' :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff ⟨e⟩).mp hq)).2
  obtain ⟨eP₀⟩ : (q.restrict P₀).Equivalent q' :=
    equivalent_of_prod_equivalent_of_finite hB_nd hP₀_nd hq'_nd <|
      (Equivalent.prod ⟨eW₀⟩ (QuadraticMap.Equivalent.refl _)).trans <|
        QuadraticMap.Equivalent.trans ⟨isometryEquivProdOrthogonal q W₀ hW₀_nd⟩ ⟨e⟩
  let act : TauCeti.QuadraticMap.orthogonalGroup q → S → S := fun σ W ↦
    ⟨W.1.map (σ : V ≃ₗ[F] V).toLinearMap, by
      let eσ : (q.restrict W.1).IsometryEquiv
          (q.restrict (W.1.map (σ : V ≃ₗ[F] V).toLinearMap)) :=
        { toLinearEquiv :=
            { toFun := fun z ↦ ⟨(σ : V ≃ₗ[F] V) z.1, ⟨z.1, z.2, rfl⟩⟩
              invFun := fun z ↦ ⟨(σ : V ≃ₗ[F] V).symm z.1, by
                rcases z.2 with ⟨x, hx, hxz⟩
                rw [← hxz, LinearEquiv.coe_toLinearMap, (σ : V ≃ₗ[F] V).symm_apply_apply]
                exact hx⟩
              map_add' := fun _ _ ↦ Subtype.ext (map_add (σ : V ≃ₗ[F] V) _ _)
              map_smul' := fun _ _ ↦ Subtype.ext (map_smul (σ : V ≃ₗ[F] V) _ _)
              left_inv := fun z ↦ Subtype.ext ((σ : V ≃ₗ[F] V).symm_apply_apply z.1)
              right_inv := fun z ↦ Subtype.ext ((σ : V ≃ₗ[F] V).apply_symm_apply z.1) }
          map_app' := fun z ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2 z.1 }
      exact QuadraticMap.Equivalent.trans ⟨eσ.symm⟩ W.2⟩
  have hact_mul : ∀ σ₁ σ₂ (W : S), act (σ₁ * σ₂) W = act σ₁ (act σ₂ W) := fun σ₁ σ₂ W ↦ by
    apply Subtype.ext
    have hcomp : ((σ₁ * σ₂ : TauCeti.QuadraticMap.orthogonalGroup q) : V ≃ₗ[F] V).toLinearMap =
        (σ₁ : V ≃ₗ[F] V).toLinearMap.comp (σ₂ : V ≃ₗ[F] V).toLinearMap := LinearMap.ext fun _ ↦ rfl
    change W.1.map _ = (W.1.map _).map _
    rw [hcomp, Submodule.map_comp]
  have horb := card_mul_card_stabilizer_eq_card_group act hact_mul
    (fun W ↦ Subtype.ext (Submodule.map_id W.1)) ⟨W₀, hW₀_S⟩ fun W ↦ by
      obtain ⟨σ, hσ⟩ :=
        exists_orthogonalGroup_map_eq_of_equivalent_binaryQuadForm hq ha h3 hW₀_S W.2
      exact ⟨σ, Subtype.ext hσ⟩
  have hstab_eq : Nat.card {σ : TauCeti.QuadraticMap.orthogonalGroup q //
      act σ ⟨W₀, hW₀_S⟩ = ⟨W₀, hW₀_S⟩} =
      Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
        Nat.card (TauCeti.QuadraticMap.orthogonalGroup q') := by
    have he1 : {σ : TauCeti.QuadraticMap.orthogonalGroup q // act σ ⟨W₀, hW₀_S⟩ = ⟨W₀, hW₀_S⟩} ≃
        {σ : TauCeti.QuadraticMap.orthogonalGroup q // W₀.map (σ : V ≃ₗ[F] V).toLinearMap = W₀} :=
      Equiv.subtypeEquivRight fun _ ↦ Subtype.ext_iff
    have he3 := Equiv.prodCongr eW₀.symm.orthogonalGroupCongr.toEquiv
      eP₀.orthogonalGroupCongr.toEquiv
    rw [Nat.card_congr (he1.trans ((orthogonalGroupStabilizerEquivProd q W₀ hW₀_nd).trans he3)),
      Nat.card_prod]
  rwa [hstab_eq] at horb

/-- **Triangles within a fixed `[a, a⁻¹]`-subspace (`main.tex:1124–1127`)**: when `char(F) ≠ 3`,
`a ≠ 0`, and `q|_W ≅ [a, a⁻¹]`, the map `{v, w} ↦ v + w` is a bijection from `2`-dimensional
triangle pairs spanning `W` onto `V_{q|_W, 3a}`, so there are `|V_{[a, a⁻¹], 3a}|` such triangles.
-/
theorem natCard_trianglesInSubspace_eq [Finite F] [FiniteDimensional F V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0) {W : Submodule F V}
    (hW : (q.restrict W).Equivalent (binaryQuadForm a a⁻¹)) :
    Nat.card {p : Finset V // IsTrianglePairAtZero q a p ∧ Submodule.span F (p : Set V) = W} =
      Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) := by
  classical
  have hW_nd : IsNondegeneratePolar (q.restrict W) :=
    (Equivalent.isNondegeneratePolar_iff hW).mpr (isNondegeneratePolar_binaryQuadForm_inv ha h3)
  obtain ⟨e⟩ := hW.symm
  have hW_dim : Module.finrank F W = 2 := by
    rw [← e.toLinearEquiv.finrank_eq, Module.finrank_fin_fun]
  rw [← natCard_valueSet_eq_of_equivalent hW (3 * a)]
  have h3a : (3 : F) * a ≠ 0 := mul_ne_zero h3 ha
  have _ : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V; cases nonempty_fintype W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Finset.card_univ, ← Finset.card_univ]
  refine Finset.card_bij
    (fun p _ ↦
      ⟨⟨p.1.sum id, Submodule.sum_mem W fun x hx ↦ p.2.2 ▸ Submodule.subset_span hx⟩, by
        obtain ⟨v, w, hvw, hp_eq⟩ := Finset.card_eq_two.mp p.2.1.1
        have hpair := p.2.1.2 v (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw
        have hpol := ((repGraph_isTriangle_at_zero_iff q a v w).mp
          ⟨hpair.1, hpair.2.1, hvw, hpair.2.2.1, hpair.2.2.2.1, hpair.2.2.2.2⟩).2.2.2.2.2
        change q (p.1.sum id) = 3 * a
        rw [hp_eq, Finset.sum_pair hvw, id, id, QuadraticMap.map_add (⇑q),
          hpair.2.2.1, hpair.2.2.2.1, hpol]; ring⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun p₁ _ p₂ _ h ↦ by
      have hsum_eq : p₁.1.sum id = p₂.1.sum id :=
        congrArg (fun z : valueSet (q.restrict W) (3 * a) ↦ (z.1 : V)) h
      obtain ⟨v₁, w₁, hvw₁, hp₁⟩ := Finset.card_eq_two.mp p₁.2.1.1
      obtain ⟨v₂, w₂, hvw₂, hp₂⟩ := Finset.card_eq_two.mp p₂.2.1.1
      have hpair₁ := p₁.2.1.2 v₁ (by rw [hp₁]; simp) w₁ (by rw [hp₁]; simp) hvw₁
      have hpair₂ := p₂.2.1.2 v₂ (by rw [hp₂]; simp) w₂ (by rw [hp₂]; simp) hvw₂
      let v₁W : W := ⟨v₁, p₁.2.2 ▸ Submodule.subset_span (by rw [hp₁]; simp)⟩
      let w₁W : W := ⟨w₁, p₁.2.2 ▸ Submodule.subset_span (by rw [hp₁]; simp)⟩
      let v₂W : W := ⟨v₂, p₂.2.2 ▸ Submodule.subset_span (by rw [hp₂]; simp)⟩
      let w₂W : W := ⟨w₂, p₂.2.2 ▸ Submodule.subset_span (by rw [hp₂]; simp)⟩
      let uW : W := v₁W + w₁W
      have huW_eq : v₂W + w₂W = uW := Subtype.ext <| by
        have h1 : p₁.1.sum id = v₁ + w₁ := by rw [hp₁, Finset.sum_pair hvw₁]; rfl
        have h2 : p₂.1.sum id = v₂ + w₂ := by rw [hp₂, Finset.sum_pair hvw₂]; rfl
        exact h2.symm.trans (hsum_eq.symm.trans h1)
      have hquW : (q.restrict W) uW = 3 * a := by
        have hpol := ((repGraph_isTriangle_at_zero_iff q a v₁ w₁).mp
          ⟨hpair₁.1, hpair₁.2.1, hvw₁, hpair₁.2.2.1, hpair₁.2.2.2.1, hpair₁.2.2.2.2⟩).2.2.2.2.2
        change q (v₁ + w₁) = 3 * a
        rw [QuadraticMap.map_add (⇑q), hpair₁.2.2.1, hpair₁.2.2.2.1, hpol]; ring
      have huW0 : uW ≠ 0 := fun h0 ↦ h3a (by rw [← hquW, h0, map_zero])
      have hd1 : (v₁W, w₁W) ∈ sumDecomps (q.restrict W) a a uW :=
        ⟨hpair₁.2.2.1, hpair₁.2.2.2.1, rfl⟩
      have hd3 : (v₂W, w₂W) ∈ sumDecomps (q.restrict W) a a uW :=
        ⟨hpair₂.2.2.1, hpair₂.2.2.2.1, huW_eq⟩
      rcases eq_or_eq_or_eq_of_mem_sumDecomps hW_nd hW_dim ha huW0 hd1
          (swap_mem_sumDecomps hd1) hd3 with h12 | h13 | h23
      · exact absurd (congrArg Subtype.val (Prod.mk.inj h12).1) hvw₁
      · have hv12 : v₁ = v₂ := congrArg Subtype.val (Prod.mk.inj h13).1
        have hw12 : w₁ = w₂ := congrArg Subtype.val (Prod.mk.inj h13).2
        exact Subtype.ext (by rw [hp₁, hp₂, hv12, hw12])
      · have hw12 : w₁ = v₂ := congrArg Subtype.val (Prod.mk.inj h23).1
        have hv12 : v₁ = w₂ := congrArg Subtype.val (Prod.mk.inj h23).2
        exact Subtype.ext (by rw [hp₁, hp₂, hv12, hw12, Finset.pair_comm]))
    fun ⟨u, hu⟩ _ ↦ ?_
  have hqu : (q.restrict W) u = 3 * a := hu
  have hu0 : u ≠ 0 := fun h0 ↦ h3a (by rw [← hqu, h0, map_zero])
  let x₀ : Fin 2 → F := ![1, 0]
  let y₀ : Fin 2 → F := ![0, a]
  have hinv : a⁻¹ * a = 1 := inv_mul_cancel₀ ha
  have hqx₀ : binaryQuadForm a a⁻¹ x₀ = a := by simp [x₀]
  have hqy₀ : binaryQuadForm a a⁻¹ y₀ = a := by
    simp only [y₀, binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination a * hinv
  have hqxy₀ : binaryQuadForm a a⁻¹ (x₀ - y₀) = a := by
    rw [show x₀ - y₀ = ![1, -a] by ext i; fin_cases i <;> simp [x₀, y₀]]
    simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination a * hinv
  have hqsum₀ : binaryQuadForm a a⁻¹ (x₀ + y₀) = 3 * a := by
    rw [show x₀ + y₀ = ![1, a] by ext i; fin_cases i <;> simp [x₀, y₀]]
    simp only [binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination a * hinv
  have hesum0 : e (x₀ + y₀) ≠ 0 := fun h0 ↦ h3a (by rw [← hqsum₀, ← e.map_app, h0, map_zero])
  obtain ⟨σ, hσ_mem, hσ_eq⟩ := exists_orthogonalGroup_apply_eq hW_nd hesum0 hu0
    (by rw [e.map_app, hqsum₀, hqu])
  let vW : W := σ (e x₀)
  let wW : W := σ (e y₀)
  have hσ_map : ∀ z : W, q (σ z : V) = (q.restrict W) z :=
    fun z ↦ TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup hσ_mem z
  have hqv : q (vW : V) = a := by rw [hσ_map, e.map_app, hqx₀]
  have hqw : q (wW : V) = a := by rw [hσ_map, e.map_app, hqy₀]
  have hqvw : q ((vW : V) - (wW : V)) = a := by
    rw [show (vW : V) - (wW : V) = (σ (e (x₀ - y₀)) : V) by simp [vW, wW, map_sub],
      hσ_map, e.map_app, hqxy₀]
  have hv0 : (vW : V) ≠ 0 := fun h0 ↦ ha (by rw [← hqv, h0, map_zero])
  have hw0 : (wW : V) ≠ 0 := fun h0 ↦ ha (by rw [← hqw, h0, map_zero])
  have hvw_ne : (vW : V) ≠ (wW : V) := fun h ↦ ha (by rw [← hqvw, h, sub_self, map_zero])
  have hli0 : LinearIndependent F ![x₀, y₀] := Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
    have h0 := congrFun hg 0; have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, x₀, y₀, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add,
      Pi.zero_apply] at h0 h1
    fin_cases i
    · exact h0
    · exact (mul_eq_zero.mp h1).resolve_right ha
  have hli_V : LinearIndependent F ![(vW : V), (wW : V)] := by
    let φ : (Fin 2 → F) →ₗ[F] V :=
      (Submodule.subtype W).comp (σ.toLinearMap.comp e.toLinearEquiv.toLinearMap)
    have hcomp : ![(vW : V), (wW : V)] = φ ∘ ![x₀, y₀] := by ext i; fin_cases i <;> rfl
    rw [hcomp]
    exact hli0.map' φ (LinearMap.ker_eq_bot.mpr
      (Subtype.val_injective.comp (σ.injective.comp e.injective)))
  have hspan_eq : Submodule.span F (({(vW : V), (wW : V)} : Finset V) : Set V) = W := by
    rw [Finset.coe_pair]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
    · rintro z (rfl | rfl) <;> [exact vW.2; exact wW.2]
    · have hrng : Submodule.span F (Set.range (![(vW : V), (wW : V)] : Fin 2 → V)) =
          Submodule.span F ({(vW : V), (wW : V)} : Set V) := by
        simp [Matrix.range_cons, Matrix.range_empty, Set.pair_comm]
      rw [← hrng, finrank_span_eq_card hli_V, Fintype.card_fin, hW_dim]
  have hp_tri : IsTrianglePairAtZero q a {(vW : V), (wW : V)} :=
    ⟨Finset.card_pair hvw_ne, fun x hx y hy hxy ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · exact ⟨hv0, hw0, hqv, hqw, hqvw⟩
      · exact ⟨hw0, hv0, hqw, hqv, by rw [← neg_sub, QuadraticMap.map_neg]; exact hqvw⟩
      · exact absurd rfl hxy⟩
  refine ⟨⟨{(vW : V), (wW : V)}, hp_tri, hspan_eq⟩, Finset.mem_univ _,
    Subtype.ext (Subtype.ext ?_)⟩
  change ({(vW : V), (wW : V)} : Finset V).sum id = u.1
  rw [Finset.sum_pair hvw_ne, id, id]
  exact congrArg Subtype.val
    (by change σ (e x₀) + σ (e y₀) = u; rw [← map_add, ← map_add]; exact hσ_eq)

/-- **Lemma 4.5(3) (`main.tex:1091–1093`, multiplicative form)**: over any finite field
`F` with `char(F) ≠ 3` (including `char(F) = 2`), for polar-nondegenerate `q`, `a ≠ 0`, and
`q ≅ [a, a⁻¹] ⊥ q'`,
`c_2 * (|O([a, a⁻¹])| * |O(q')|) = |V_{[a, a⁻¹], 3a}| * |O(q)|`. -/
theorem cCount_two_mul_orthogonalGroup_eq [Finite F] [FiniteDimensional F V] [Fintype V]
    {W' : Type*} [AddCommGroup W'] [Module F W'] [FiniteDimensional F W']
    {q : QuadraticForm F V} {q' : QuadraticForm F W'} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0)
    (heq : q.Equivalent ((binaryQuadForm a a⁻¹).prod q')) :
    cCount q a 2 *
        (Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
          Nat.card (TauCeti.QuadraticMap.orthogonalGroup q')) =
      Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) *
        Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) := by
  classical
  cases nonempty_fintype F
  let S := {W : Submodule F V | (q.restrict W).Equivalent (binaryQuadForm a a⁻¹)}
  let P2 := {p : Finset V // IsTrianglePairAtZero q a p ∧
    Module.finrank F (Submodule.span F (p : Set V)) = 2}
  have hmemS : ∀ p : P2, Submodule.span F (p.1 : Set V) ∈ S := fun p ↦ by
    obtain ⟨v, w, hvw, hp_eq⟩ := Finset.card_eq_two.mp p.2.1.1
    have hpair := p.2.1.2 v (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw
    rcases (exists_spanning_triangle_iff ha (Submodule.span F (p.1 : Set V))).mp
        ⟨v, w, hpair.1, hpair.2.1, hvw, hpair.2.2.1, hpair.2.2.2.1, hpair.2.2.2.2,
          by simp [hp_eq]⟩ with hbin | ⟨⟨e1⟩, _⟩
    · exact hbin
    · have hdim1 : Module.finrank F (Submodule.span F (p.1 : Set V)) = 1 :=
        e1.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)
      have := p.2.2; omega
  have hc2_eq : cCount q a 2 =
      Nat.card S * Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) := by
    rw [cCount_eq_natCard_trianglePairs, Nat.card_eq_fintype_card (α := P2),
      Nat.card_eq_fintype_card (α := S), ← Finset.card_univ (α := P2),
      ← Finset.card_univ (α := S)]
    let proj : P2 → S := fun p ↦ ⟨Submodule.span F (p.1 : Set V), hmemS p⟩
    rw [Finset.card_eq_sum_card_fiberwise (f := proj) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    have hfib : ∀ W ∈ (Finset.univ : Finset S),
        ((Finset.univ : Finset P2).filter fun p ↦ proj p = W).card =
          Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) := fun W _ ↦ by
      rw [← natCard_trianglesInSubspace_eq ha h3 W.2, Nat.card_eq_fintype_card, ← Finset.card_univ]
      obtain ⟨eW⟩ := W.2
      have hW_dim : Module.finrank F W.1 = 2 :=
        eW.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)
      refine Finset.card_bij
        (fun p hp ↦ ⟨p.1, p.2.1, congrArg Subtype.val (Finset.mem_filter.mp hp).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        fun ⟨p, hp1, hp2⟩ _ ↦ ⟨⟨p, hp1, hp2.symm ▸ hW_dim⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subtype.ext hp2⟩, rfl⟩
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul]
  have horb := natCard_binaryQuadForm_subspaces_mul_eq hq ha h3 heq
  calc cCount q a 2 *
          (Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
            Nat.card (TauCeti.QuadraticMap.orthogonalGroup q'))
      = Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) *
          (Nat.card S *
            (Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
              Nat.card (TauCeti.QuadraticMap.orthogonalGroup q'))) := by rw [hc2_eq]; ring
    _ = Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) *
          Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) := by rw [horb]

/-- **Lemma 4.5(3) (`main.tex:1091–1093`, division form and divisibility)**: over any
finite field `F` with `char(F) ≠ 3`, for polar-nondegenerate `q`, `a ≠ 0`, and
`q ≅ [a, a⁻¹] ⊥ q'`,
`c_2 = |V_{[a, a⁻¹], 3a}| * |O(q)| / (|O([a, a⁻¹])| * |O(q')|)` with exact divisibility. -/
theorem cCount_two_eq_orthogonalGroup_formula [Finite F] [FiniteDimensional F V] [Fintype V]
    {W' : Type*} [AddCommGroup W'] [Module F W'] [FiniteDimensional F W']
    {q : QuadraticForm F V} {q' : QuadraticForm F W'} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0) (h3 : (3 : F) ≠ 0)
    (heq : q.Equivalent ((binaryQuadForm a a⁻¹).prod q')) :
    cCount q a 2 =
      Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) *
        Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) /
          (Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
            Nat.card (TauCeti.QuadraticMap.orthogonalGroup q')) ∧
      (Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) *
          Nat.card (TauCeti.QuadraticMap.orthogonalGroup q')) ∣
        (Nat.card (valueSet (binaryQuadForm a a⁻¹) (3 * a)) *
          Nat.card (TauCeti.QuadraticMap.orthogonalGroup q)) := by
  have _ : Finite (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) :=
    finite_orthogonalGroup _
  have _ : Finite (TauCeti.QuadraticMap.orthogonalGroup q') := finite_orthogonalGroup q'
  have hmul := cCount_two_mul_orthogonalGroup_eq hq ha h3 heq
  have hpos1 : 0 < Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm a a⁻¹)) :=
    Nat.card_pos
  have hpos2 : 0 < Nat.card (TauCeti.QuadraticMap.orthogonalGroup q') := Nat.card_pos
  exact ⟨Nat.eq_div_of_mul_eq_left (Nat.mul_ne_zero hpos1.ne' hpos2.ne') hmul,
    ⟨cCount q a 2, by rw [← hmul, mul_comm]⟩⟩

/-- **Lemma 4.5(3) (`main.tex:1091–1093`, otherwise branch)**: if no submodule `W`
satisfies `q|_W ≅ [a, a⁻¹]`, then `cCount q a 2 = 0`. -/
theorem cCount_two_eq_zero_of_no_binaryQuadForm_subspace [Fintype V]
    {q : QuadraticForm F V} {a : F} (ha : a ≠ 0)
    (hno : ¬ ∃ W : Submodule F V, (q.restrict W).Equivalent (binaryQuadForm a a⁻¹)) :
    cCount q a 2 = 0 := by
  classical
  rw [cCount_eq_natCard_trianglePairs]
  have hempty : IsEmpty {p : Finset V // IsTrianglePairAtZero q a p ∧
      Module.finrank F (Submodule.span F (p : Set V)) = 2} := ⟨fun ⟨p, hp, hdim2⟩ ↦ by
    obtain ⟨v, w, hvw, hp_eq⟩ := Finset.card_eq_two.mp hp.1
    have hpair := hp.2 v (by rw [hp_eq]; simp) w (by rw [hp_eq]; simp) hvw
    rcases (exists_spanning_triangle_iff ha (Submodule.span F (p : Set V))).mp
        ⟨v, w, hpair.1, hpair.2.1, hvw, hpair.2.2.1, hpair.2.2.2.1, hpair.2.2.2.2,
          by simp [hp_eq]⟩ with hbin | ⟨⟨e1⟩, _⟩
    · exact hno ⟨Submodule.span F (p : Set V), hbin⟩
    · have hdim1 : Module.finrank F (Submodule.span F (p : Set V)) = 1 :=
        e1.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun F)
      omega⟩
  exact Nat.card_eq_zero.mpr (Or.inl hempty)

end Lemma45Part3

/-! ### 5. Example 4.6 (`main.tex:1132–1156`): Four-Fold Sum of Squares over `𝔽_5` -/

section Example46

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Orbit-stabilizer cardinality formula for `O(q)` when `q ≅ ⟨a⟩ ⊥ q'` (`char(F) ≠ 2`, `a ≠ 0`):
`|O(q)| = |V_{q, a}| * |O(q')|`. -/
theorem natCard_orthogonalGroup_eq_mul_of_split_one [Finite F] [Invertible (2 : F)]
    [FiniteDimensional F V]
    {W : Type*} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    {q : QuadraticForm F V} {q' : QuadraticForm F W} (hq : IsNondegeneratePolar q)
    {a : F} (ha : a ≠ 0)
    (heq : q.Equivalent ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod q')) :
    Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) =
      Nat.card (valueSet q a) * Nat.card (TauCeti.QuadraticMap.orthogonalGroup q') := by
  have _ : Finite V := Module.finite_of_finite F
  have _ : Finite (TauCeti.QuadraticMap.orthogonalGroup q) := finite_orthogonalGroup q
  obtain ⟨e⟩ := heq
  let v₀ : V := e.symm (![1], 0)
  have hv₀ : v₀ ∈ valueSet q a := by
    change q (e.symm (![1], 0)) = a
    rw [e.symm.map_app]; simp [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply]
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ ha (by
    have hq0 : q v₀ = a := hv₀; rw [h0, map_zero] at hq0; exact hq0.symm)
  let L := Submodule.span F ({v₀} : Set V)
  let P := LinearMap.BilinForm.orthogonal q.polarBilin L
  have hnd1 : IsNondegeneratePolar (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)) := by
    rw [← vecCons_fin1_eq a]
    exact isNondegeneratePolar_weightedSumSquares_one (mul_ne_zero (Invertible.ne_zero 2) ha)
  have heL : (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).Equivalent (q.restrict L) :=
    ⟨isometryEquiv_span_singleton ha hv₀⟩
  have hL : IsNondegeneratePolar (q.restrict L) := (Equivalent.isNondegeneratePolar_iff heL).mp hnd1
  let d := isometryEquivProdOrthogonal q L hL
  have hP_nd : IsNondegeneratePolar (q.restrict P) :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff ⟨d⟩).mpr hq)).2
  have hq'_nd : IsNondegeneratePolar q' :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff ⟨e⟩).mp hq)).2
  obtain ⟨eP⟩ : (q.restrict P).Equivalent q' :=
    equivalent_of_prod_equivalent_of_finite hnd1 hP_nd hq'_nd <|
      (Equivalent.prod heL (QuadraticMap.Equivalent.refl _)).trans <|
        QuadraticMap.Equivalent.trans ⟨d⟩ ⟨e⟩
  let act : TauCeti.QuadraticMap.orthogonalGroup q → valueSet q a → valueSet q a := fun σ v ↦
    ⟨(σ : V ≃ₗ[F] V) v.1, by
      change q ((σ : V ≃ₗ[F] V) v.1) = a
      rw [TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2]; exact v.2⟩
  have horb := card_mul_card_stabilizer_eq_card_group act (fun _ _ _ ↦ Subtype.ext rfl)
    (fun _ ↦ Subtype.ext rfl) ⟨v₀, hv₀⟩ fun ⟨v, hv⟩ ↦ by
      have hv_ne : v ≠ 0 := fun h0 ↦ ha (by
        have hqv : q v = a := hv; rw [h0, map_zero] at hqv; exact hqv.symm)
      obtain ⟨σ, hσ_mem, hσ_eq⟩ :=
        exists_orthogonalGroup_apply_eq hq hv₀_ne hv_ne (hv₀.trans hv.symm)
      exact ⟨⟨σ, hσ_mem⟩, Subtype.ext hσ_eq⟩
  have hmapL : ∀ σ : TauCeti.QuadraticMap.orthogonalGroup q,
      (σ : V ≃ₗ[F] V) v₀ = v₀ → L.map (σ : V ≃ₗ[F] V).toLinearMap = L := fun σ hσ ↦
    le_antisymm
      (fun y ⟨x, hx, hy⟩ ↦ by
        rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
        rw [← hy, LinearEquiv.coe_toLinearMap, map_smul, hσ]
        exact Submodule.smul_mem L c (Submodule.subset_span (by simp)))
      (fun y hy ↦ by
        rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
        exact ⟨c • v₀, Submodule.smul_mem L c (Submodule.subset_span (by simp)),
          by rw [LinearEquiv.coe_toLinearMap, map_smul, hσ]⟩)
  let stabEquiv := orthogonalGroupStabilizerEquivProd q L hL
  have hstab_equiv :
      {σ : TauCeti.QuadraticMap.orthogonalGroup q // act σ ⟨v₀, hv₀⟩ = ⟨v₀, hv₀⟩} ≃
        TauCeti.QuadraticMap.orthogonalGroup (q.restrict P) :=
    { toFun := fun ⟨σ, hσ⟩ ↦ (stabEquiv ⟨σ, hmapL σ (Subtype.ext_iff.mp hσ)⟩).2
      invFun := fun τP ↦
        ⟨(stabEquiv.symm (1, τP)).1, Subtype.ext <| by
          have h1 := congrArg Prod.fst (stabEquiv.apply_symm_apply (1, τP))
          have h0 := congrArg (fun τ : TauCeti.QuadraticMap.orthogonalGroup (q.restrict L) ↦
            ((τ : L ≃ₗ[F] L) ⟨v₀, Submodule.subset_span (by simp)⟩ : V)) h1
          have hfst := orthogonalGroupStabilizerEquivProd_fst_apply q L hL
            (stabEquiv.symm (1, τP)) ⟨v₀, Submodule.subset_span (by simp)⟩
          exact hfst.symm.trans h0⟩
      left_inv := fun ⟨σ, hσ⟩ ↦ by
        apply Subtype.ext
        have hσ_fix : (σ : V ≃ₗ[F] V) v₀ = v₀ := Subtype.ext_iff.mp hσ
        have h1 : (stabEquiv ⟨σ, hmapL σ hσ_fix⟩).1 = 1 := by
          apply Subtype.ext; apply LinearEquiv.ext; rintro ⟨x, hx⟩; apply Subtype.ext
          rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
          rw [orthogonalGroupStabilizerEquivProd_fst_apply, map_smul, hσ_fix]; rfl
        have hpair : (1, (stabEquiv ⟨σ, hmapL σ hσ_fix⟩).2) =
            stabEquiv ⟨σ, hmapL σ hσ_fix⟩ := Prod.ext h1.symm rfl
        change (stabEquiv.symm (1, (stabEquiv ⟨σ, hmapL σ hσ_fix⟩).2)).1 = σ
        rw [hpair, stabEquiv.symm_apply_apply]
      right_inv := fun τP ↦ by
        change (stabEquiv (stabEquiv.symm (1, τP))).2 = τP
        rw [stabEquiv.apply_symm_apply] }
  rw [← horb, Nat.card_congr (hstab_equiv.trans eP.orthogonalGroupCongr.toEquiv)]

private lemma natCard_orthogonalGroup_dim_one [Invertible (2 : F)] {b : F} (hb : b ≠ 0) :
    Nat.card (TauCeti.QuadraticMap.orthogonalGroup
      (QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ b))) = 2 := by
  let q1 := QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ b)
  let negO : TauCeti.QuadraticMap.orthogonalGroup q1 :=
    ⟨LinearEquiv.neg F, QuadraticMap.neg_mem_orthogonalGroup (Q := q1)⟩
  have hne : (1 : TauCeti.QuadraticMap.orthogonalGroup q1) ≠ negO := fun h ↦ by
    have h0 := congrFun (congrArg (fun g : TauCeti.QuadraticMap.orthogonalGroup q1 ↦
      (g : (Fin 1 → F) ≃ₗ[F] (Fin 1 → F)) ![1]) h) 0
    have h1 : ((1 : TauCeti.QuadraticMap.orthogonalGroup q1) :
        (Fin 1 → F) ≃ₗ[F] (Fin 1 → F)) ![1] 0 = 1 := rfl
    rw [h1] at h0
    simp only [negO, LinearEquiv.neg_apply, Pi.neg_apply, Matrix.cons_val_zero] at h0
    exact Invertible.ne_zero (2 : F) (by linear_combination h0)
  refine Nat.card_eq_two_iff.mpr ⟨1, negO, hne, Set.eq_univ_iff_forall.mpr fun σ ↦ ?_⟩
  let c : F := ((σ : (Fin 1 → F) ≃ₗ[F] (Fin 1 → F)) ![1]) 0
  have hc_sq : c ^ 2 = 1 := by
    have hmap := TauCeti.QuadraticMap.map_app_of_mem_orthogonalGroup σ.2 ![1]
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_one, Matrix.cons_val_zero,
      smul_eq_mul, mul_one] at hmap
    exact mul_left_cancel₀ hb (by simpa [c, _root_.sq] using hmap)
  have hσ_apply : ∀ x : Fin 1 → F, ((σ : (Fin 1 → F) ≃ₗ[F] (Fin 1 → F)) x) 0 = c * x 0 :=
    fun x ↦ by
      have hx : x = x 0 • ![1] := by ext i; fin_cases i; simp
      conv_lhs => rw [hx, map_smul]
      simp [c, mul_comm]
  rcases sq_eq_one_iff.mp hc_sq with hc1 | hcn1
  · left; apply Subtype.ext; apply LinearEquiv.ext; intro x; ext i; fin_cases i
    simp [hσ_apply, hc1]
  · right; apply Subtype.ext; apply LinearEquiv.ext; intro x; ext i; fin_cases i
    simp [negO, hσ_apply, hcn1]

private def weightedSumSquaresFinSuccEquiv (n : ℕ) (a : F) :
    (QuadraticMap.weightedSumSquares F (fun _ : Fin (n + 1) ↦ a)).IsometryEquiv
      ((QuadraticMap.weightedSumSquares F (fun _ : Fin 1 ↦ a)).prod
        (QuadraticMap.weightedSumSquares F (fun _ : Fin n ↦ a))) where
  toLinearEquiv :=
    { toFun := fun x ↦ (![x 0], fun i ↦ x i.succ), invFun := fun p ↦ Fin.cons (p.1 0) p.2
      map_add' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i; simp) (by ext i; simp)
      map_smul' := fun _ _ ↦ Prod.ext (by ext i; fin_cases i; simp) (by ext i; simp)
      left_inv := fun x ↦ by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp
      right_inv := fun p ↦ Prod.ext (by ext i; fin_cases i; simp) (by ext i; simp) }
  map_app' := fun x ↦ by
    simp [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_succ]

local instance instFactPrimeFive_TrianglesNonzero : Fact (Nat.Prime 5) := ⟨by decide⟩

private lemma not_isSquare_three_zmod_five : ¬ IsSquare (3 : ZMod 5) :=
  fun ⟨r, hr⟩ ↦ (by decide : ∀ t : ZMod 5, t * t ≠ 3) r hr.symm

private lemma anisotropic_binaryQuadForm_one_one_zmod_five :
    (binaryQuadForm (1 : ZMod 5) 1).Anisotropic := fun x hx ↦ by
  simp only [binaryQuadForm_apply] at hx
  have ⟨h0, h1⟩ := (by decide : ∀ a b : ZMod 5, 1 * a ^ 2 + a * b + 1 * b ^ 2 = 0 →
    a = 0 ∧ b = 0) (x 0) (x 1) hx
  ext i; fin_cases i <;> assumption

private def zmod5Sum2EquivHyp :
    (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 2 ↦ (1 : ZMod 5))).IsometryEquiv
      (hyperbolicPlane₂ (ZMod 5)) where
  toLinearEquiv :=
    { toFun := fun x ↦ ![x 0 + 2 * x 1, x 0 - 2 * x 1]
      invFun := fun y ↦ ![3 * (y 0 + y 1), 4 * (y 0 - y 1)]
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp [smul_eq_mul]; ring)
      left_inv := by decide
      right_inv := by decide }
  map_app' := by decide

private lemma zmod5Sum4_equivalent_iterHyp :
    (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 4 ↦ (1 : ZMod 5))).Equivalent
      (iteratedHyperbolic (ZMod 5) 2) := by
  let e4 : (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 4 ↦ (1 : ZMod 5))).IsometryEquiv
      ((QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 2 ↦ (1 : ZMod 5))).prod
        (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 2 ↦ (1 : ZMod 5)))) :=
    { toLinearEquiv :=
        { toFun := fun x ↦ (![x 0, x 1], ![x 2, x 3])
          invFun := fun p ↦ ![p.1 0, p.1 1, p.2 0, p.2 1]
          map_add' := fun _ _ ↦
            Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
          map_smul' := fun _ _ ↦
            Prod.ext (by ext i; fin_cases i <;> simp) (by ext i; fin_cases i <;> simp)
          left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
          right_inv := fun p ↦
            Prod.ext (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl) }
      map_app' := fun x ↦ by
        simp only [QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply,
          Fin.sum_univ_two, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
          smul_eq_mul, one_mul]; ring }
  let e1 : (hyperbolicPlane₂ (ZMod 5)).IsometryEquiv (iteratedHyperbolic (ZMod 5) 1) :=
    { toLinearEquiv :=
        { toFun := fun x _ ↦ x, invFun := fun y ↦ y 0, map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl, left_inv := fun _ ↦ rfl
          right_inv := fun y ↦ by ext i; fin_cases i; rfl }
      map_app' := fun x ↦ by simp [iteratedHyperbolic_apply] }
  exact QuadraticMap.Equivalent.trans ⟨e4⟩ <|
    (Equivalent.prod ⟨zmod5Sum2EquivHyp⟩
      (QuadraticMap.Equivalent.trans ⟨zmod5Sum2EquivHyp⟩ ⟨e1⟩)).trans
      (equivalent_iteratedHyperbolic_succ (ZMod 5) 1).symm

private def zmod5BinProdBinEquivSum4 :
    ((binaryQuadForm (1 : ZMod 5) 1).prod (binaryQuadForm (1 : ZMod 5) 1)).IsometryEquiv
      (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 4 ↦ (1 : ZMod 5))) where
  toLinearEquiv :=
    { toFun := fun p ↦ ![p.1 0 + 3 * p.1 1, p.2 0 + 3 * p.2 1, p.1 1 + p.2 1, p.1 1 - p.2 1]
      invFun := fun x ↦
        (![x 0 - 4 * (x 2 + x 3), 3 * (x 2 + x 3)], ![x 1 - 4 * (x 2 - x 3), 3 * (x 2 - x 3)])
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> (simp; ring)
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> (simp [smul_eq_mul]; ring)
      left_inv := fun p ↦ by
        have h6 : (6 : ZMod 5) = 1 := by decide
        have h5 : (5 : ZMod 5) = 0 := by decide
        refine Prod.ext (by ext i; fin_cases i <;> first
          | (change p.1 0 + 3 * p.1 1 - 4 * (p.1 1 + p.2 1 + (p.1 1 - p.2 1)) = p.1 0
             linear_combination -p.1 1 * h5)
          | (change 3 * (p.1 1 + p.2 1 + (p.1 1 - p.2 1)) = p.1 1; linear_combination p.1 1 * h6))
          (by ext i; fin_cases i <;> first
          | (change p.2 0 + 3 * p.2 1 - 4 * (p.1 1 + p.2 1 - (p.1 1 - p.2 1)) = p.2 0
             linear_combination -p.2 1 * h5)
          | (change 3 * (p.1 1 + p.2 1 - (p.1 1 - p.2 1)) = p.2 1; linear_combination p.2 1 * h6))
      right_inv := fun x ↦ by
        have h5 : (5 : ZMod 5) = 0 := by decide
        have h6 : (6 : ZMod 5) = 1 := by decide
        ext i; fin_cases i
        · change x 0 - 4 * (x 2 + x 3) + 3 * (3 * (x 2 + x 3)) = x 0
          linear_combination (x 2 + x 3) * h5
        · change x 1 - 4 * (x 2 - x 3) + 3 * (3 * (x 2 - x 3)) = x 1
          linear_combination (x 2 - x 3) * h5
        · change 3 * (x 2 + x 3) + 3 * (x 2 - x 3) = x 2; linear_combination x 2 * h6
        · change 3 * (x 2 + x 3) - 3 * (x 2 - x 3) = x 3; linear_combination x 3 * h6 }
  map_app' := fun p ↦ by
    simp only [QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four, QuadraticMap.prod_apply,
      binaryQuadForm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, one_mul]
    have h5 : (5 : ZMod 5) = 0 := by decide
    linear_combination (p.1 0 * p.1 1 + 2 * p.1 1 ^ 2 + p.2 0 * p.2 1 + 2 * p.2 1 ^ 2) * h5

/-- **Example 4.6 (`main.tex:1132–1156`)**: for the four-fold sum of squares
`q = ⟨1, 1, 1, 1⟩` over `𝔽_5` and `a = 1`, `q` is hyperbolic (`q ≅ ℍ ⊥ ℍ`), `c_1 = 0`, both
decompositions `⟨1⟩ ⊥ ⟨1, 1, 1⟩ ≅ q ≅ [1, 1] ⊥ [1, 1]` hold with all explicit factor counts
(`|V_{q, 1}| = 120`, `|V_{⟨1, 1, 1⟩, 3}| = 20`, `|V_{[1, 1], 3}| = 6`, `|O([1, 1])| = 12`,
`|O(q)| = 28800`), both parts of Lemma 4.5 yield `c_2 = 1200`, and `(repGraph q 1).cycleCount 3 =
250000`. -/
theorem example_sum_four_squares_zmod_five :
    let q := QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 4 ↦ (1 : ZMod 5))
    let q1 := QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 1 ↦ (1 : ZMod 5))
    let q3 := QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 3 ↦ (1 : ZMod 5))
    q.Equivalent (iteratedHyperbolic (ZMod 5) 2) ∧
      cCount q 1 1 = 0 ∧ q.Equivalent (q1.prod q3) ∧
      q.Equivalent ((binaryQuadForm (1 : ZMod 5) 1).prod (binaryQuadForm (1 : ZMod 5) 1)) ∧
      Nat.card (valueSet q 1) = 120 ∧ Nat.card (valueSet q3 3) = 20 ∧
      Nat.card (valueSet (binaryQuadForm (1 : ZMod 5) 1) 3) = 6 ∧
      Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm (1 : ZMod 5) 1)) = 12 ∧
      Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) = 28800 ∧
      cCount q 1 2 = 1200 ∧ (repGraph q 1).cycleCount 3 = 250000 := by
  intro q q1 q3
  let _ : Invertible (2 : ZMod 5) := invertibleOfNonzero (by decide)
  have hcard5 : Nat.card (ZMod 5) = 5 := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have h1ne : (1 : ZMod 5) ≠ 0 := by decide
  have h3ne : (3 : ZMod 5) ≠ 0 := by decide
  have hq_hyp : q.Equivalent (iteratedHyperbolic (ZMod 5) 2) := zmod5Sum4_equivalent_iterHyp
  have hq_nd : IsNondegeneratePolar q :=
    (Equivalent.isNondegeneratePolar_iff hq_hyp).mpr (isNondegeneratePolar_iteratedHyperbolic _ 2)
  have hc1 : cCount q 1 1 = 0 := cCount_one_eq_zero_of_char_ne_three h1ne h3ne
  have hsplit13 : q.Equivalent (q1.prod q3) := ⟨weightedSumSquaresFinSuccEquiv 3 (1 : ZMod 5)⟩
  have hsplitBB : q.Equivalent
      ((binaryQuadForm (1 : ZMod 5) 1).prod (binaryQuadForm (1 : ZMod 5) 1)) :=
    ⟨zmod5BinProdBinEquivSum4.symm⟩
  have hVq1 : Nat.card (valueSet q 1) = 120 := by
    rw [natCard_valueSet_eq_of_equivalent hq_hyp 1,
      (natCard_valueSet_iteratedHyperbolic (ZMod 5) (m := 2) (by decide)).2 1 h1ne, hcard5]
    norm_num
  have hq2_hyp :
      (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 2 ↦ (1 : ZMod 5))).Equivalent
        (hyperbolicPlane₂ (ZMod 5)) := ⟨zmod5Sum2EquivHyp⟩
  have hq3_hyp1 : q3.Equivalent ((hyperbolicPlane₂ (ZMod 5)).prod q1) :=
    QuadraticMap.Equivalent.trans ⟨weightedSumSquaresFinSuccEquiv 2 (1 : ZMod 5)⟩ <|
      (Equivalent.prod (QuadraticMap.Equivalent.refl q1) hq2_hyp).trans
        ⟨{ toLinearEquiv := LinearEquiv.prodComm (ZMod 5) _ _
           map_app' := fun p ↦ by simp [QuadraticMap.prod_apply, add_comm] }⟩
  have hVq3_3 : Nat.card (valueSet q3 3) = 20 := by
    rw [natCard_valueSet_eq_of_equivalent hq3_hyp1 3, natCard_valueSet_hyperbolicPlane₂_prod,
      hcard5, Module.finrank_fin_fun]
    have h := (natCard_valueSet_dim_one (F := ZMod 5) (b := 1) (a := 3) h1ne).2.2
      (by simpa using not_isSquare_three_zmod_five)
    rw [vecCons_fin1_eq] at h; rw [h]; norm_num
  have hVq3_1 : Nat.card (valueSet q3 1) = 30 := by
    rw [natCard_valueSet_eq_of_equivalent hq3_hyp1 1, natCard_valueSet_hyperbolicPlane₂_prod,
      hcard5, Module.finrank_fin_fun]
    have h := (natCard_valueSet_dim_one (F := ZMod 5) (b := 1) (a := 1) h1ne).2.1 h1ne ⟨1, by ring⟩
    rw [vecCons_fin1_eq] at h; rw [h]; norm_num
  have hB_nd : IsNondegeneratePolar (binaryQuadForm (1 : ZMod 5) 1) :=
    isNondegeneratePolar_binaryQuadForm (by decide)
  have hVB : ∀ c : ZMod 5, c ≠ 0 → Nat.card (valueSet (binaryQuadForm (1 : ZMod 5) 1) c) = 6 :=
    fun c hc ↦ by
      have h := (natCard_valueSet_anisotropic_dim_two hB_nd
        anisotropic_binaryQuadForm_one_one_zmod_five (Module.finrank_fin_fun (ZMod 5))).2 c hc
      rwa [hcard5] at h
  have hVB3 : Nat.card (valueSet (binaryQuadForm (1 : ZMod 5) 1) 3) = 6 := hVB 3 h3ne
  have hOB :
      Nat.card (TauCeti.QuadraticMap.orthogonalGroup (binaryQuadForm (1 : ZMod 5) 1)) = 12 := by
    have hB_diag : (binaryQuadForm (1 : ZMod 5) 1).Equivalent
        (q1.prod (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 1 ↦ (3 : ZMod 5)))) := by
      have h1 : (binaryQuadForm (1 : ZMod 5) 1⁻¹).Equivalent
          (QuadraticMap.weightedSumSquares (ZMod 5) ![(1 : ZMod 5), 3 * 1]) :=
        equivalent_binaryQuadForm_weightedSumSquares_three h1ne
      simp only [inv_one, mul_one] at h1
      refine h1.trans ⟨{
        toLinearEquiv :=
          { toFun := fun x ↦ (![x 0], ![x 1]), invFun := fun p ↦ ![p.1 0, p.2 0]
            map_add' := fun _ _ ↦
              Prod.ext (by ext i; fin_cases i; simp) (by ext i; fin_cases i; simp)
            map_smul' := fun _ _ ↦
              Prod.ext (by ext i; fin_cases i; simp) (by ext i; fin_cases i; simp)
            left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
            right_inv := fun p ↦
              Prod.ext (by ext i; fin_cases i; rfl) (by ext i; fin_cases i; rfl) }
        map_app' := fun x ↦ by
          simp only [q1, QuadraticMap.prod_apply, QuadraticMap.weightedSumSquares_apply,
            Fin.sum_univ_one, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            smul_eq_mul] }⟩
    rw [natCard_orthogonalGroup_eq_mul_of_split_one hB_nd h1ne hB_diag, hVB 1 h1ne,
      natCard_orthogonalGroup_dim_one h3ne]
  have hO1 : Nat.card (TauCeti.QuadraticMap.orthogonalGroup q1) = 2 :=
    natCard_orthogonalGroup_dim_one h1ne
  have hq2_nd : IsNondegeneratePolar
      (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 2 ↦ (1 : ZMod 5))) :=
    (Equivalent.isNondegeneratePolar_iff hq2_hyp).mpr (isNondegeneratePolar_hyperbolicPlane₂ _)
  have hO2 : Nat.card (TauCeti.QuadraticMap.orthogonalGroup
      (QuadraticMap.weightedSumSquares (ZMod 5) (fun _ : Fin 2 ↦ (1 : ZMod 5)))) = 8 := by
    rw [natCard_orthogonalGroup_eq_mul_of_split_one hq2_nd h1ne
        ⟨weightedSumSquaresFinSuccEquiv 1 (1 : ZMod 5)⟩,
      natCard_valueSet_eq_of_equivalent hq2_hyp 1,
      (natCard_valueSet_hyperbolicPlane₂ (ZMod 5)).2 1 h1ne, hcard5, hO1]
  have hq3_nd : IsNondegeneratePolar q3 :=
    (isNondegeneratePolar_of_prod ((Equivalent.isNondegeneratePolar_iff hsplit13).mp hq_nd)).2
  have hO3 : Nat.card (TauCeti.QuadraticMap.orthogonalGroup q3) = 240 := by
    rw [natCard_orthogonalGroup_eq_mul_of_split_one hq3_nd h1ne
        ⟨weightedSumSquaresFinSuccEquiv 2 (1 : ZMod 5)⟩, hVq3_1, hO2]
  have hOq : Nat.card (TauCeti.QuadraticMap.orthogonalGroup q) = 28800 := by
    rw [natCard_orthogonalGroup_eq_mul_of_split_one hq_nd h1ne hsplit13, hVq1, hO3]
  have hc2_by_part2 : cCount q 1 2 = 1200 := by
    rw [cCount_two_eq_div_two_of_split_one_of_char_ne_three hq_nd h1ne h3ne hsplit13,
      mul_one, hVq1, hVq3_3]
  have hc2_by_part3 : cCount q 1 2 = 1200 := by
    have h3form := (cCount_two_eq_orthogonalGroup_formula hq_nd h1ne h3ne
      (by simpa only [inv_one] using hsplitBB)).1
    simp only [inv_one, mul_one] at h3form; rw [h3form, hVB3, hOq, hOB]
  have hcyc3 : (repGraph q 1).cycleCount 3 = 250000 := by
    rw [cycleCount_three_eq_div, hc1, hc2_by_part3, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  exact ⟨hq_hyp, hc1, hsplit13, hsplitBB, hVq1, hVq3_3, hVB3, hOB, hOq, hc2_by_part2, hcyc3⟩

end Example46

end Papers.arxiv_2503_01721

end
