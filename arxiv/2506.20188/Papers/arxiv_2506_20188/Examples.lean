module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.Algorithms
public import Papers.arxiv_2506_20188.PolynomialSpaces

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Scalar Lagrange Elements, Trace Spaces, Variant Verification, Compatibility, and Direct Elements

This module constructs concrete scalar finite element families, trace decompositions, algorithmic
verification witnesses, cross-cell pushforwards, cross-cell compatibility witnesses, and direct
finite elements from `arXiv:2506.20188` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_20188.intervalPointEval`, `Papers.arxiv_2506_20188.mkIntervalLagrangeDual`,
  `Papers.arxiv_2506_20188.mkIntervalLagrangeElement`,
  `Papers.arxiv_2506_20188.lagrangeP1Interval`..
    `Papers.arxiv_2506_20188.lagrangeP3GLLLikeInterval`,
  `Papers.arxiv_2506_20188.uncontrolledTrace_mkIntervalLagrangeDual`,
  `Papers.arxiv_2506_20188.controlledTrace_mkIntervalLagrangeDual`,
  `Papers.arxiv_2506_20188.isVariant_lagrangeP3_equispaced_gllLike`,
  `Papers.arxiv_2506_20188.verifySameCellVariant_lagrangeP3_equispaced_gllLike`,
  `Papers.arxiv_2506_20188.checkSameSpan_lagrangeP3_equispaced_gllLike`: interval Lagrange
  elements, exact trace decompositions, degree-`3` variants, and same-cell verification.
* `Papers.arxiv_2506_20188.symIntervalCell`, `Papers.arxiv_2506_20188.symToUnitCellIso`,
  `Papers.arxiv_2506_20188.lagrangeP1SymInterval`,
  `Papers.arxiv_2506_20188.verifyCrossCellVariant_lagrangeP1Sym_unit`,
  `Papers.arxiv_2506_20188.isVariant_pushforward_lagrangeP1Sym_unit`,
  `Papers.arxiv_2506_20188.lagrangeP1Triangle`, `Papers.arxiv_2506_20188.lagrangeQ1Quad`,
  `Papers.arxiv_2506_20188.areCompatibleElements_lagrangeP1Triangle_lagrangeQ1Quad`,
  `Papers.arxiv_2506_20188.areCompatibleElements_lagrangeQ1Quad_lagrangeP1Triangle`,
  `Papers.arxiv_2506_20188.embeddedTriangleDirectElement`: cross-cell verification,
  triangle/quadrilateral compatibility, and concrete `DirectElement 2 3 ℝ`.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`):
  *  (lines 373–392, 851–855): `embeddedTriangleCell`..
    `embeddedTriangleDirectElement_basisFun`.
  * , ,  (lines 616–619,
    1512–1521): `intervalPointEval`..`lagrangeP3EquispacedInterval_basisFun_two_ne_gllLike`.
  *  (lines 898–910): `lagrangeP1Triangle`, `lagrangeQ1Quad`,
    `areCompatibleElements_lagrangeP1Triangle_lagrangeQ1Quad`,
    `areCompatibleElements_lagrangeQ1Quad_lagrangeP1Triangle`.
  * ,  (lines 1912–2014):
    `verifySameCellVariant_mkIntervalLagrangeElement`..
      `checkSameSpan_lagrangeP3_equispaced_gllLike`,
    `symIntervalCell`..`isVariant_pushforward_lagrangeP1Sym_unit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement MeasureTheory
open scoped Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. Degree-`k` Interval Lagrange Family, Trace Spaces, Variants, and Span Verification -/

section IntervalLagrange

/-- Point-evaluation linear functional on a subspace `V` of scalar functions on `Fin 1 → ℝ`. -/
@[expose] def intervalPointEval (V : Submodule ℝ ((Fin 1 → ℝ) → ℝ)) (t : ℝ) : Module.Dual ℝ V :=
  { toFun := fun p ↦ p.1 ![t], map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp, grind =] theorem intervalPointEval_apply (V : Submodule ℝ ((Fin 1 → ℝ) → ℝ))
    (t : ℝ) (p : V) : intervalPointEval V t p = p.1 ![t] := rfl

private noncomputable def lagrangeBasisFun {k : ℕ} (pts : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) (x : Fin 1 → ℝ) : ℝ :=
  ∏ m ∈ Finset.univ.erase j, (x 0 - pts m) / (pts j - pts m)

private theorem lagrangeBasisFun_eval {k : ℕ} {pts : Fin (k + 1) → ℝ}
    (hinj : Function.Injective pts) (i j : Fin (k + 1)) :
    lagrangeBasisFun pts j ![pts i] = if i = j then 1 else 0 := by
  dsimp only [lagrangeBasisFun]; split_ifs with hij
  · subst hij; refine Finset.prod_eq_one fun m hm ↦ ?_
    simpa using div_self (sub_ne_zero.mpr fun h ↦ (Finset.ne_of_mem_erase hm) (hinj h).symm)
  · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩) (by simp)

private theorem mul_mem_intervalPolySpace {k : ℕ} {f : (Fin 1 → ℝ) → ℝ}
    (hf : f ∈ intervalPolySpace k) (a b : ℝ) :
    (fun x : Fin 1 → ℝ ↦ (a * x 0 + b) * f x) ∈ intervalPolySpace (k + 1) := by
  refine Submodule.span_induction ?_ (by convert Submodule.zero_mem _; simp)
    (fun _ _ _ _ h₁ h₂ ↦ by convert Submodule.add_mem _ h₁ h₂ using 1; ext x; simp; ring)
    (fun c _ _ hf' ↦ by convert Submodule.smul_mem _ c hf' using 1; ext x; simp; ring) hf
  rintro _ ⟨p₀, hp₀, rfl⟩
  convert Submodule.add_mem _
    (Submodule.smul_mem _ a (pow_mem_intervalPolySpace (p₀ := p₀ + 1) (k := k + 1) (by omega)))
    (Submodule.smul_mem _ b (pow_mem_intervalPolySpace (p₀ := p₀) (k := k + 1) (by omega)))
    using 1; ext x; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pow_succ]; ring

private theorem lagrangeBasisFun_mem_intervalPolySpace {k : ℕ} (pts : Fin (k + 1) → ℝ)
    (j : Fin (k + 1)) : lagrangeBasisFun pts j ∈ intervalPolySpace k := by
  have hprod : ∀ (s : Finset (Fin (k + 1))) (a b : Fin (k + 1) → ℝ),
      (fun x : Fin 1 → ℝ ↦ ∏ m ∈ s, (a m * x 0 + b m)) ∈ intervalPolySpace s.card := by
    intro s a b; classical induction s using Finset.induction_on with
    | empty => simpa using pow_mem_intervalPolySpace (p₀ := 0) (k := 0) le_rfl
    | @insert m s hms ih =>
      rw [Finset.card_insert_of_notMem hms]
      convert mul_mem_intervalPolySpace ih (a m) (b m) using 1; ext x; rw [Finset.prod_insert hms]
  have hcard : (Finset.univ.erase j).card = k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]; omega
  have hmem := hprod (Finset.univ.erase j) (fun m ↦ (pts j - pts m)⁻¹)
    (fun m ↦ -(pts m * (pts j - pts m)⁻¹))
  rw [hcard] at hmem; convert hmem using 1
  ext x; dsimp only [lagrangeBasisFun]; exact Finset.prod_congr rfl fun _ _ ↦ by ring

private theorem intervalPolySpace_eq_zero_of_eval_zero {k : ℕ} {pts : Fin (k + 1) → ℝ}
    (hinj : Function.Injective pts) {f : (Fin 1 → ℝ) → ℝ}
    (hf : f ∈ intervalPolySpace k) (hzero : ∀ i : Fin (k + 1), f ![pts i] = 0) : f = 0 := by
  rcases exists_poly_eq_smul_of_mem_completePolySpace (c := .interval) hf ![1] with ⟨p, hp, hpeq⟩
  have heval : ∀ t : ℝ, f ![t] = p.eval t := fun t ↦ by
    rw [show (![t] : Fin 1 → ℝ) = t • ![1] by ext i; fin_cases i; simp]; exact hpeq t
  have hp0 : p = 0 := by
    by_contra hne
    have hcard : (Finset.univ.image pts).card = k + 1 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    have hsub : (Finset.univ.image pts).val ≤ Polynomial.roots p :=
      Finset.val_le_iff_val_subset.mpr fun r hr ↦ by
        rcases Finset.mem_image.mp (Finset.mem_val.mp hr) with ⟨i, _, rfl⟩
        exact (Polynomial.mem_roots hne).mpr (by rw [Polynomial.IsRoot.def, ← heval]; exact hzero i)
    have hle : (Finset.univ.image pts).card ≤ p.natDegree :=
      (Multiset.card_le_card hsub).trans (Polynomial.card_roots' p)
    omega
  ext x; rw [show x = ![x 0] by ext i; fin_cases i; rfl, heval, hp0, Polynomial.eval_zero]; rfl

private theorem bijective_intervalPointEval {k : ℕ} {pts : Fin (k + 1) → ℝ}
    (hinj : Function.Injective pts) :
    Function.Bijective (fun (p : intervalPolySpace k) (i : Fin (k + 1)) ↦
      intervalPointEval (intervalPolySpace k) (pts i) p) := by
  refine ⟨fun p q hpq ↦ Subtype.ext (sub_eq_zero.mp ?_), fun v ↦ ?_⟩
  · exact intervalPolySpace_eq_zero_of_eval_zero hinj (Submodule.sub_mem _ p.2 q.2) fun i ↦
      sub_eq_zero.mpr (congrFun hpq i)
  · refine ⟨⟨∑ j, v j • lagrangeBasisFun pts j, Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (lagrangeBasisFun_mem_intervalPolySpace pts j)⟩, funext fun i ↦ ?_⟩
    change (∑ j, v j • lagrangeBasisFun pts j) ![pts i] = v i
    rw [Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul, lagrangeBasisFun_eval hinj]

/-- Degree-`k` interval Lagrange `CiarletDualBasis` (`1 ≤ k`) with boundary nodes at `0, 1`. -/
@[expose] noncomputable def mkIntervalLagrangeDual {k : ℕ} (hk : 1 ≤ k) (pts : Fin (k + 1) → ℝ)
    (hinj : Function.Injective pts) (h0 : pts ⟨0, by omega⟩ = 0) (h1 : pts ⟨1, by omega⟩ = 1)
    (hmem : ∀ i, 0 ≤ pts i ∧ pts i ≤ 1) :
    CiarletDualBasis intervalCell (intervalPolySpace k) :=
  { dim := k + 1, dofs := fun i ↦ intervalPointEval (intervalPolySpace k) (pts i),
    evalBijective := by exact bijective_intervalPointEval hinj,
    entityOf := fun i ↦ if i.1 = 0 then .v0 else if i.1 = 1 then .v1 else .cell,
    dof_local := fun i _ _ heq ↦ by
      have hpt : (![pts i] : Fin 1 → ℝ) ∈ intervalEntitySet
          (if i.1 = 0 then IntervalEntity.v0 else if i.1 = 1 then IntervalEntity.v1
            else IntervalEntity.cell) := by
        split_ifs with hi0 hi1
        · change pts i = 0; rwa [show i = ⟨0, by omega⟩ from Fin.ext hi0]
        · change pts i = 1; rwa [show i = ⟨1, by omega⟩ from Fin.ext hi1]
        · exact hmem i
      exact heq hpt }

/-- Degree-`k` interval Lagrange `CiarletElement 1 ℝ` (`1 ≤ k`) with boundary nodes at `0, 1`. -/
@[expose] noncomputable def mkIntervalLagrangeElement {k : ℕ} (hk : 1 ≤ k) (pts : Fin (k + 1) → ℝ)
    (hinj : Function.Injective pts) (h0 : pts ⟨0, by omega⟩ = 0) (h1 : pts ⟨1, by omega⟩ = 1)
    (hmem : ∀ i, 0 ≤ pts i ∧ pts i ≤ 1) : CiarletElement 1 ℝ :=
  { cell := intervalCell, space := intervalPolySpace k,
    dual := mkIntervalLagrangeDual hk pts hinj h0 h1 hmem }

/-- Injectivity of the degree-`1` interval Lagrange node tuple `![0, 1]`. -/
theorem injective_p1Nodes : Function.Injective (![0, 1] : Fin 2 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
/-- Injectivity of the degree-`2` equispaced interval Lagrange node tuple `![0, 1, 1/2]`. -/
theorem injective_p2EquispacedNodes : Function.Injective (![0, 1, (1 : ℝ) / 2] : Fin 3 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
/-- Injectivity of the degree-`3` equispaced node tuple `![0, 1, 1/3, 2/3]`. -/
theorem injective_p3EquispacedNodes :
    Function.Injective (![0, 1, (1 : ℝ) / 3, (2 : ℝ) / 3] : Fin 4 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij
/-- Injectivity of the degree-`3` symmetric non-equispaced node tuple `![0, 1, 1/4, 3/4]`. -/
theorem injective_p3GLLNodes :
    Function.Injective (![0, 1, (1 : ℝ) / 4, (3 : ℝ) / 4] : Fin 4 → ℝ) :=
  fun i j hij ↦ by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- Degree-`1` Lagrange element on the reference interval with nodes `0, 1`. -/
@[expose] noncomputable def lagrangeP1Interval : CiarletElement 1 ℝ :=
  mkIntervalLagrangeElement le_rfl ![0, 1] injective_p1Nodes rfl rfl
    (fun i ↦ by fin_cases i <;> norm_num)
/-- Degree-`2` equispaced Lagrange element on the reference interval with nodes `0, 1, 1/2`. -/
@[expose] noncomputable def lagrangeP2EquispacedInterval : CiarletElement 1 ℝ :=
  mkIntervalLagrangeElement (k := 2) (by omega) ![0, 1, (1 : ℝ) / 2]
    injective_p2EquispacedNodes rfl rfl (fun i ↦ by fin_cases i <;> norm_num)
/-- Degree-`3` equispaced Lagrange element on the reference interval with nodes `0, 1, 1/3, 2/3`. -/
@[expose] noncomputable def lagrangeP3EquispacedInterval : CiarletElement 1 ℝ :=
  mkIntervalLagrangeElement (k := 3) (by omega) ![0, 1, (1 : ℝ) / 3, (2 : ℝ) / 3]
    injective_p3EquispacedNodes rfl rfl (fun i ↦ by fin_cases i <;> norm_num)
/-- Degree-`3` symmetric non-equispaced Lagrange element on `[0, 1]` with nodes `0, 1, 1/4, 3/4`. -/
@[expose] noncomputable def lagrangeP3GLLLikeInterval : CiarletElement 1 ℝ :=
  mkIntervalLagrangeElement (k := 3) (by omega) ![0, 1, (1 : ℝ) / 4, (3 : ℝ) / 4]
    injective_p3GLLNodes rfl rfl (fun i ↦ by fin_cases i <;> norm_num)

/-- Every degree-`k` interval Lagrange dual basis has vanishing uncontrolled trace on all `e`. -/
@[simp] theorem uncontrolledTrace_mkIntervalLagrangeDual {k : ℕ} (hk : 1 ≤ k)
    (pts : Fin (k + 1) → ℝ) (hinj : Function.Injective pts) (h0 : pts ⟨0, by omega⟩ = 0)
    (h1 : pts ⟨1, by omega⟩ = 1) (hmem : ∀ i, 0 ≤ pts i ∧ pts i ≤ 1) (e : intervalCell.Entity) :
    uncontrolledTrace (mkIntervalLagrangeDual hk pts hinj h0 h1 hmem) e = ⊥ := by
  set L := mkIntervalLagrangeDual hk pts hinj h0 h1 hmem
  rw [Submodule.eq_bot_iff]; intro f hf; rcases mem_uncontrolledTrace_iff.mp hf with ⟨p, rfl, hp⟩
  cases e
  · have hz : p.1 ![pts ⟨0, by omega⟩] = 0 := hp ⟨0, by dsimp [L, mkIntervalLagrangeDual]; omega⟩
      (L.mem_closureDofIndices_iff.mpr (show IntervalEntity.v0 ∈ intervalClosureSet .v0 by decide))
    rw [h0] at hz; ext ⟨x, hx⟩
    simpa [Set.domRestrict_apply, show x = ![0] by ext j; fin_cases j; exact hx] using hz
  · have hz : p.1 ![pts ⟨1, by omega⟩] = 0 := hp ⟨1, by dsimp [L, mkIntervalLagrangeDual]; omega⟩
      (L.mem_closureDofIndices_iff.mpr (show IntervalEntity.v1 ∈ intervalClosureSet .v1 by decide))
    rw [h1] at hz; ext ⟨x, hx⟩
    simpa [Set.domRestrict_apply, show x = ![1] by ext j; fin_cases j; exact hx] using hz
  · have hp_zero : p = 0 := L.evalBijective.1 <| funext fun i ↦ hp i <|
      L.mem_closureDofIndices_iff.mpr (by
        change (if i.1 = 0 then IntervalEntity.v0 else if i.1 = 1 then IntervalEntity.v1
          else IntervalEntity.cell) ∈ intervalClosureSet .cell; split_ifs <;> decide)
    subst hp_zero; rfl

/-- For every faithful trace measure `μ`, the controlled trace of an interval Lagrange dual basis
equals the full restricted Lagrange polynomial space `traceSpace (intervalPolySpace k) _`. -/
theorem controlledTrace_mkIntervalLagrangeDual {k : ℕ} (hk : 1 ≤ k) (pts : Fin (k + 1) → ℝ)
    (hinj : Function.Injective pts) (h0 : pts ⟨0, by omega⟩ = 0) (h1 : pts ⟨1, by omega⟩ = 1)
    (hmem : ∀ i, 0 ≤ pts i ∧ pts i ≤ 1) (e : intervalCell.Entity)
    (μ : Measure (intervalCell.entitySet e))
    [IsFaithfulTraceMeasure (traceSpace (intervalPolySpace k) (intervalCell.entitySet e)) μ] :
    controlledTrace (mkIntervalLagrangeDual hk pts hinj h0 h1 hmem) e μ =
      traceSpace (intervalPolySpace k) (intervalCell.entitySet e) := by
  have hsup := uncontrolledTrace_sup_controlledTrace (mkIntervalLagrangeDual hk pts hinj h0 h1 hmem)
    e μ
  rwa [uncontrolledTrace_mkIntervalLagrangeDual, bot_sup_eq] at hsup

/-- Any two degree-`k` interval Lagrange dual bases (`1 ≤ k`) are variants (`IsVariantDual`). -/
theorem isVariantDual_mkIntervalLagrangeDual {k : ℕ} (hk : 1 ≤ k) (pts₁ pts₂ : Fin (k + 1) → ℝ)
    (hinj₁ : Function.Injective pts₁) (hinj₂ : Function.Injective pts₂)
    (h0₁ : pts₁ ⟨0, by omega⟩ = 0) (h1₁ : pts₁ ⟨1, by omega⟩ = 1)
    (h0₂ : pts₂ ⟨0, by omega⟩ = 0) (h1₂ : pts₂ ⟨1, by omega⟩ = 1)
    (hmem₁ : ∀ i, 0 ≤ pts₁ i ∧ pts₁ i ≤ 1) (hmem₂ : ∀ i, 0 ≤ pts₂ i ∧ pts₂ i ≤ 1) :
    IsVariantDual (mkIntervalLagrangeDual hk pts₁ hinj₁ h0₁ h1₁ hmem₁)
      (mkIntervalLagrangeDual hk pts₂ hinj₂ h0₂ h1₂ hmem₂) :=
  isVariantDual_of_uncontrolledTrace_eq _ _ fun _ ↦ by
    rw [uncontrolledTrace_mkIntervalLagrangeDual, uncontrolledTrace_mkIntervalLagrangeDual]

/-- Any two degree-`k` interval Lagrange elements (`1 ≤ k`) satisfy `verifySameCellVariant`. -/
theorem verifySameCellVariant_mkIntervalLagrangeElement {k : ℕ} (hk : 1 ≤ k)
    (pts₁ pts₂ : Fin (k + 1) → ℝ) (hinj₁ : Function.Injective pts₁)
    (hinj₂ : Function.Injective pts₂) (h0₁ : pts₁ ⟨0, by omega⟩ = 0)
    (h1₁ : pts₁ ⟨1, by omega⟩ = 1) (h0₂ : pts₂ ⟨0, by omega⟩ = 0) (h1₂ : pts₂ ⟨1, by omega⟩ = 1)
    (hmem₁ : ∀ i, 0 ≤ pts₁ i ∧ pts₁ i ≤ 1) (hmem₂ : ∀ i, 0 ≤ pts₂ i ∧ pts₂ i ≤ 1) :
    verifySameCellVariant (mkIntervalLagrangeElement hk pts₁ hinj₁ h0₁ h1₁ hmem₁)
      (mkIntervalLagrangeElement hk pts₂ hinj₂ h0₂ h1₂ hmem₂) :=
  verifySameCellVariant_of_closureDofSpan_eq rfl rfl fun e ↦
    (uncontrolledTrace_eq_iff_closureDofSpan_eq _ _ e).mp
      ((uncontrolledTrace_mkIntervalLagrangeDual hk pts₁ hinj₁ h0₁ h1₁ hmem₁ e).trans
        (uncontrolledTrace_mkIntervalLagrangeDual hk pts₂ hinj₂ h0₂ h1₂ hmem₂ e).symm)

/-- Same-cell variant verification holds between equispaced and non-equispaced degree-`3`
interval Lagrange elements. -/
theorem verifySameCellVariant_lagrangeP3_equispaced_gllLike :
    verifySameCellVariant lagrangeP3EquispacedInterval lagrangeP3GLLLikeInterval :=
  verifySameCellVariant_mkIntervalLagrangeElement (k := 3) (by omega)
    ![0, 1, (1 : ℝ) / 3, (2 : ℝ) / 3] ![0, 1, (1 : ℝ) / 4, (3 : ℝ) / 4]
    injective_p3EquispacedNodes injective_p3GLLNodes rfl rfl rfl rfl
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- The degree-`3` equispaced and symmetric non-equispaced interval Lagrange elements are
variants. -/
theorem isVariant_lagrangeP3_equispaced_gllLike :
    IsVariant lagrangeP3EquispacedInterval lagrangeP3GLLLikeInterval :=
  isVariant_of_verifySameCellVariant verifySameCellVariant_lagrangeP3_equispaced_gllLike

private theorem basisFun_mkIntervalLagrangeDual {k : ℕ} (hk : 1 ≤ k) (pts : Fin (k + 1) → ℝ)
    (hinj : Function.Injective pts) (h0 : pts ⟨0, by omega⟩ = 0) (h1 : pts ⟨1, by omega⟩ = 1)
    (hmem : ∀ i, 0 ≤ pts i ∧ pts i ≤ 1)
    (j : Fin (mkIntervalLagrangeDual hk pts hinj h0 h1 hmem).dim) :
    let hdim : (mkIntervalLagrangeDual hk pts hinj h0 h1 hmem).dim = k + 1 := rfl
    (mkIntervalLagrangeDual hk pts hinj h0 h1 hmem).basisFun j =
      ⟨lagrangeBasisFun pts ⟨j.1, hdim ▸ j.2⟩,
        lagrangeBasisFun_mem_intervalPolySpace pts ⟨j.1, hdim ▸ j.2⟩⟩ := by
  let L := mkIntervalLagrangeDual hk pts hinj h0 h1 hmem
  intro hdim; apply L.evalEquiv.injective; ext i
  rw [CiarletDualBasis.evalEquiv_apply, CiarletDualBasis.dofs_basisFun,
    CiarletDualBasis.evalEquiv_apply]
  have hrhs : L.dofs i ⟨lagrangeBasisFun pts ⟨j.1, hdim ▸ j.2⟩,
      lagrangeBasisFun_mem_intervalPolySpace pts ⟨j.1, hdim ▸ j.2⟩⟩ =
      lagrangeBasisFun pts ⟨j.1, hdim ▸ j.2⟩ ![pts ⟨i.1, hdim ▸ i.2⟩] := rfl
  rw [hrhs, lagrangeBasisFun_eval hinj ⟨i.1, hdim ▸ i.2⟩ ⟨j.1, hdim ▸ j.2⟩]; simp [Fin.ext_iff]

/-- Interior degrees of freedom at index `2` (`1/3` versus `1/4`) are distinct on the degree-`3`
interval Lagrange variants. -/
theorem lagrangeP3EquispacedInterval_dofs_two_ne_gllLike :
    lagrangeP3EquispacedInterval.dual.dofs ⟨2, by decide⟩ ≠
      lagrangeP3GLLLikeInterval.dual.dofs ⟨2, by decide⟩ := by
  intro heq
  let p : intervalPolySpace 3 := ⟨fun x ↦ (x 0) ^ 1, pow_mem_intervalPolySpace (by omega)⟩
  have hp := congrArg (fun f : Module.Dual ℝ (intervalPolySpace 3) ↦ f p) heq
  change ((1 : ℝ) / 3) ^ 1 = ((1 : ℝ) / 4) ^ 1 at hp; norm_num at hp

/-- Nodal basis functions at index `2` are distinct between the two degree-`3` variants. -/
theorem lagrangeP3EquispacedInterval_basisFun_two_ne_gllLike :
    lagrangeP3EquispacedInterval.dual.basisFun ⟨2, by decide⟩ ≠
      lagrangeP3GLLLikeInterval.dual.basisFun ⟨2, by decide⟩ := by
  intro heq; have hval := congrFun (congrArg Subtype.val heq) ![(1 : ℝ) / 3]
  have hb1 := basisFun_mkIntervalLagrangeDual (k := 3) (by omega)
    ![0, 1, (1 : ℝ) / 3, (2 : ℝ) / 3] injective_p3EquispacedNodes rfl rfl
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by decide⟩
  have hb2 := basisFun_mkIntervalLagrangeDual (k := 3) (by omega)
    ![0, 1, (1 : ℝ) / 4, (3 : ℝ) / 4] injective_p3GLLNodes rfl rfl
    (fun i ↦ by fin_cases i <;> norm_num) ⟨2, by decide⟩
  change lagrangeP3EquispacedInterval.dual.basisFun ⟨2, by decide⟩ = _ at hb1
  change lagrangeP3GLLLikeInterval.dual.basisFun ⟨2, by decide⟩ = _ at hb2
  rw [hb1, hb2] at hval
  change lagrangeBasisFun ![0, 1, (1 : ℝ) / 3, (2 : ℝ) / 3] 2 ![(1 : ℝ) / 3] =
    lagrangeBasisFun ![0, 1, (1 : ℝ) / 4, (3 : ℝ) / 4] 2 ![(1 : ℝ) / 3] at hval
  dsimp only [lagrangeBasisFun] at hval
  rw [show (Finset.univ.erase (2 : Fin 4)) = {0, 1, 3} by decide] at hval
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hval; norm_num at hval

/-- Canonical linear equivalence `ℝ ≃ₗ[ℝ] (Fin 1 → ℝ)` flattening scalar values. -/
@[expose] def scalarFlatEquiv : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) :=
  { toFun := fun r _ ↦ r, invFun := fun v ↦ v 0, left_inv := fun _ ↦ rfl,
    right_inv := fun v ↦ funext fun i ↦ by fin_cases i; rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

/-- Four equispaced sample points `0, 1/3, 2/3, 1` in `refInterval` distinguishing cubics. -/
@[expose] noncomputable def p3SamplePoints : Fin 4 → (Fin 1 → ℝ) :=
  ![![0], ![(1 : ℝ) / 3], ![(2 : ℝ) / 3], ![1]]

/-- `p3SamplePoints` is a distinguishing point set on `refInterval` for flattened cubics. -/
theorem isDistinguishingPointSet_p3SamplePoints :
    IsDistinguishingPointSet refInterval p3SamplePoints
      ((intervalPolySpace 3).map (flattenValueEquiv scalarFlatEquiv).toLinearMap) := by
  refine ⟨fun i ↦ by fin_cases i <;> simp [p3SamplePoints, mem_refInterval_iff] <;> norm_num, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ hvan
  let nodes : Fin 4 → ℝ := ![0, (1 : ℝ) / 3, (2 : ℝ) / 3, 1]
  have hinj : Function.Injective nodes := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [nodes] at hij
  have hf0 : f = 0 := intervalPolySpace_eq_zero_of_eval_zero hinj hf fun i ↦ by
    have hi : p3SamplePoints i = ![nodes i] := by fin_cases i <;> rfl
    simpa [hi, flattenValueEquiv_apply, scalarFlatEquiv] using congrFun (hvan i) 0
  intro x _; ext j; simp [hf0, flattenValueEquiv_apply, scalarFlatEquiv]

/-- Matrix-rank span verification `checkSameSpan` holds on `p3SamplePoints` for the flattened
nodal basis families of `lagrangeP3EquispacedInterval` and `lagrangeP3GLLLikeInterval`. -/
theorem checkSameSpan_lagrangeP3_equispaced_gllLike :
    checkSameSpan p3SamplePoints
      (flatBasisFamily scalarFlatEquiv lagrangeP3EquispacedInterval.dual)
      (flatBasisFamily scalarFlatEquiv lagrangeP3GLLLikeInterval.dual) := by
  let b₁ := flatBasisFamily scalarFlatEquiv lagrangeP3EquispacedInterval.dual
  let b₂ := flatBasisFamily scalarFlatEquiv lagrangeP3GLLLikeInterval.dual
  have hle : Submodule.span ℝ (Set.range b₁) ⊔ Submodule.span ℝ (Set.range b₂) ≤
      (intervalPolySpace 3).map (flattenValueEquiv scalarFlatEquiv).toLinearMap := by
    refine sup_le ?_ ?_ <;> rw [Submodule.span_le] <;> rintro _ ⟨k, rfl⟩
    · exact Submodule.mem_map_of_mem (lagrangeP3EquispacedInterval.dual.basisFun k).2
    · exact Submodule.mem_map_of_mem (lagrangeP3GLLLikeInterval.dual.basisFun k).2
  rw [checkSameSpan_iff_span_restrict_eq refInterval p3SamplePoints b₁ b₂
    (isDistinguishingPointSet_p3SamplePoints.mono hle)]
  let resFlat : (refInterval → ℝ) →ₗ[ℝ] (refInterval → (Fin 1 → ℝ)) :=
    { toFun := fun g x ↦ scalarFlatEquiv (g x), map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl }
  have hspan_eq : ∀ (L : CiarletDualBasis intervalCell (intervalPolySpace 3)),
      Submodule.span ℝ (Set.range fun k : Fin L.dim ↦
        refInterval.domRestrict (flatBasisFamily scalarFlatEquiv L k)) =
        (traceSpace (intervalPolySpace 3) refInterval).map resFlat := fun L ↦ by
    rw [traceSpace_eq_span_basisFun L refInterval, Submodule.map_span, ← Set.range_comp]; rfl
  exact (hspan_eq lagrangeP3EquispacedInterval.dual).trans
    (hspan_eq lagrangeP3GLLLikeInterval.dual).symm

end IntervalLagrange

/-! ### 2. Cross-Cell Pushforward Verification (`[-1, 1]` versus `[0, 1]`) -/

section CrossCellInterval

/-- The symmetric reference interval `[-1, 1]` in `Fin 1 → ℝ`. -/
@[expose] def refSymInterval : Set (Fin 1 → ℝ) := {x | -1 ≤ x 0 ∧ x 0 ≤ 1}
@[simp, grind =] theorem mem_refSymInterval_iff {x : Fin 1 → ℝ} :
    x ∈ refSymInterval ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 := Iff.rfl
/-- Geometric subsets of `Fin 1 → ℝ` for the sub-entities of the symmetric interval `[-1, 1]`. -/
@[expose] def symIntervalEntitySet : IntervalEntity → Set (Fin 1 → ℝ)
  | .v0 => {x | x 0 = -1} | .v1 => {x | x 0 = 1} | .cell => refSymInterval

/-- The symmetric interval `[-1, 1]` as a `PolytopeCell 1`. -/
@[expose] def symIntervalCell : PolytopeCell 1 :=
  { refCell := refSymInterval, Entity := IntervalEntity, entitySet := symIntervalEntitySet,
    entityDim := intervalEntityDim, entityDim_le := intervalCell.entityDim_le,
    closureSet := intervalClosureSet, mem_closureSet_self := intervalCell.mem_closureSet_self,
    entityDim_lt_of_mem_closureSet_ne := intervalCell.entityDim_lt_of_mem_closureSet_ne,
    closureSet_trans := intervalCell.closureSet_trans,
    entitySet_subset := fun e ↦ by
      cases e <;> intro x hx <;>
        simp only [symIntervalEntitySet, Set.mem_ofPred_eq, mem_refSymInterval_iff] at hx ⊢ <;>
        exact ⟨by linarith, by linarith⟩,
    closureSet_subset := fun e e' he' ↦ by
      cases e <;> cases e' <;>
        first
        | exact absurd he' (by decide)
        | exact fun _ hx ↦ hx
        | exact fun x hx ↦ by
            simp only [symIntervalEntitySet, Set.mem_ofPred_eq, mem_refSymInterval_iff] at hx ⊢
            exact ⟨by linarith, by linarith⟩ }

/-- `symIntervalCell` and `intervalCell` are distinct reference cells (`[-1, 1] ≠ [0, 1]`). -/
theorem symIntervalCell_ne_intervalCell : symIntervalCell ≠ intervalCell := by
  intro h; have hmem : (![-1] : Fin 1 → ℝ) ∈ symIntervalCell.refCell := by
    simp [symIntervalCell, mem_refSymInterval_iff]
  rw [congrArg PolytopeCell.refCell h, intervalCell_refCell, mem_refInterval_iff] at hmem
  simp at hmem; linarith

/-- Affine equivalence `x ↦ (x + 1) / 2` mapping `[-1, 1]` onto `[0, 1]` (inverse `2 * y - 1`). -/
@[expose] noncomputable def symToUnitAffine : (Fin 1 → ℝ) ≃ᵃ[ℝ] (Fin 1 → ℝ) :=
  { toFun := fun x ↦ ![(x 0 + 1) / 2], invFun := fun y ↦ ![2 * y 0 - 1],
    left_inv := fun x ↦ by ext i; fin_cases i; simp; ring,
    right_inv := fun y ↦ by ext i; fin_cases i; simp,
    linear := ({ toFun := fun v ↦ ![v 0 / 2], invFun := fun w ↦ ![2 * w 0],
                 left_inv := fun v ↦ by ext i; fin_cases i; simp; ring,
                 right_inv := fun w ↦ by ext i; fin_cases i; simp,
                 map_add' := fun u v ↦ by ext i; fin_cases i; simp; ring,
                 map_smul' := fun c v ↦ by ext i; fin_cases i; simp; ring } :
      (Fin 1 → ℝ) ≃ₗ[ℝ] (Fin 1 → ℝ)),
    map_vadd' := fun p v ↦ by ext i; fin_cases i; simp; ring }

@[simp] theorem symToUnitAffine_apply (x : Fin 1 → ℝ) :
    symToUnitAffine x = ![(x 0 + 1) / 2] := rfl
@[simp] theorem symToUnitAffine_symm_apply (y : Fin 1 → ℝ) :
    symToUnitAffine.symm y = ![2 * y 0 - 1] := rfl

private theorem image_symToUnitAffine_refSymInterval :
    symToUnitAffine '' refSymInterval = refInterval := by
  ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨symToUnitAffine.symm y, ?_,
    symToUnitAffine.apply_symm_apply y⟩⟩
  · subst hxy; simp only [mem_refSymInterval_iff, mem_refInterval_iff, symToUnitAffine_apply,
      Matrix.cons_val_zero] at hx ⊢; exact ⟨by linarith, by linarith⟩
  · simp only [mem_refInterval_iff, mem_refSymInterval_iff, symToUnitAffine_symm_apply,
      Matrix.cons_val_zero] at hy ⊢; exact ⟨by linarith, by linarith⟩

/-- Reference-cell isomorphism `PolytopeCellIso symIntervalCell intervalCell` via `(x + 1) / 2`. -/
@[expose] noncomputable def symToUnitCellIso : PolytopeCellIso symIntervalCell intervalCell :=
  { map := symToUnitAffine, map_refCell := by exact image_symToUnitAffine_refSymInterval,
    entityEquiv := Equiv.refl IntervalEntity, entityDim_eq := fun _ ↦ rfl,
    closureSet_eq := fun _ _ ↦ Iff.rfl,
    map_entitySet := fun e ↦ by
      cases e
      · change symToUnitAffine '' {x : Fin 1 → ℝ | x 0 = -1} = {y : Fin 1 → ℝ | y 0 = 0}
        ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simp [hx], fun hy ↦
          ⟨symToUnitAffine.symm y, by simp [hy], symToUnitAffine.apply_symm_apply y⟩⟩
      · change symToUnitAffine '' {x : Fin 1 → ℝ | x 0 = 1} = {y : Fin 1 → ℝ | y 0 = 1}
        ext y; simp only [Set.mem_image, Set.mem_ofPred_eq]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simp [hx], fun hy ↦
          ⟨symToUnitAffine.symm y, by simp [hy]; norm_num, symToUnitAffine.apply_symm_apply y⟩⟩
      · exact image_symToUnitAffine_refSymInterval }

/-- Degree-`1` scalar Lagrange element on `symIntervalCell` with evaluations at `-1` and `1`. -/
@[expose] noncomputable def lagrangeP1SymInterval : CiarletElement 1 ℝ :=
  { cell := symIntervalCell, space := intervalPolySpace 1,
    dual :=
      { dim := 2, dofs := fun i ↦ intervalPointEval (intervalPolySpace 1) (![-1, 1] i),
        evalBijective := by
          exact bijective_intervalPointEval fun i j hij ↦ by
            fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij,
        entityOf := ![.v0, .v1], dof_local := fun i _ _ heq ↦ by fin_cases i <;> exact heq rfl } }

private theorem map_symToUnit_intervalPolySpace_one :
    (intervalPolySpace 1).map
        (idPushforwardEquiv (W := ℝ) symToUnitCellIso.map.toEquiv).toLinearMap =
      intervalPolySpace 1 := by
  let push := (idPushforwardEquiv (W := ℝ) symToUnitCellIso.map.toEquiv).toLinearMap
  have hm0 := pow_mem_intervalPolySpace (p₀ := 0) (k := 1) (by omega)
  have hm1 := pow_mem_intervalPolySpace (p₀ := 1) (k := 1) (by omega)
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun f hf ↦ ?_) fun f hf ↦ ?_
  · refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hf
    rintro _ ⟨p₀, hp₀, rfl⟩; change push (fun x : Fin 1 → ℝ ↦ (x 0) ^ p₀) ∈ intervalPolySpace 1
    interval_cases p₀
    · exact hm0
    · convert Submodule.sub_mem _ (Submodule.smul_mem _ (2 : ℝ) hm1) hm0 using 1
      ext y; simp [push, idPushforwardEquiv_apply, symToUnitCellIso]
  · refine Submodule.span_induction ?_ (Submodule.zero_mem _)
      (fun _ _ _ _ ↦ Submodule.add_mem _) (fun c _ _ ↦ Submodule.smul_mem _ c) hf
    rintro _ ⟨p₀, hp₀, rfl⟩; interval_cases p₀
    · exact ⟨fun x ↦ (x 0) ^ 0, hm0, rfl⟩
    · refine ⟨(1 / 2 : ℝ) • (fun x : Fin 1 → ℝ ↦ (x 0) ^ 1) +
          (1 / 2 : ℝ) • (fun x : Fin 1 → ℝ ↦ (x 0) ^ 0),
        Submodule.add_mem _ (Submodule.smul_mem _ _ hm1) (Submodule.smul_mem _ _ hm0), ?_⟩
      ext y; simp [idPushforwardEquiv_apply, symToUnitCellIso]; ring

/-- Cross-cell verification holds between `lagrangeP1SymInterval` and `lagrangeP1Interval`. -/
theorem verifyCrossCellVariant_lagrangeP1Sym_unit :
    verifyCrossCellVariant lagrangeP1SymInterval lagrangeP1Interval symToUnitCellIso
      (idPushforwardEquiv (W := ℝ) symToUnitCellIso.map.toEquiv)
      (CiarletElement.pushforward_idPushforward_locality (W := ℝ) symToUnitCellIso) := by
  let push := idPushforwardEquiv (W := ℝ) symToUnitCellIso.map.toEquiv
  let hloc := CiarletElement.pushforward_idPushforward_locality (W := ℝ) symToUnitCellIso
  let E₀ := lagrangeP1SymInterval.pushforward symToUnitCellIso push hloc
  refine ⟨rfl, map_symToUnit_intervalPolySpace_one, fun e ↦ by cases e <;> decide, fun e ↦ ?_⟩
  have h1 : uncontrolledTrace lagrangeP1Interval.dual e = ⊥ :=
    uncontrolledTrace_mkIntervalLagrangeDual le_rfl ![0, 1] injective_p1Nodes rfl rfl
      (fun i ↦ by fin_cases i <;> norm_num) e
  have h0 : uncontrolledTrace E₀.dual e = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf; rcases mem_uncontrolledTrace_iff.mp hf with ⟨q, rfl, hq⟩
    cases e
    · have hz := hq ⟨0, by decide⟩ (by decide); change q.1 (symToUnitAffine ![-1]) = 0 at hz
      rw [show symToUnitAffine ![-1] = ![0] by ext j; fin_cases j; simp] at hz
      ext ⟨x, hx⟩; simpa [Set.domRestrict_apply, show x = ![0] by ext j; fin_cases j; exact hx]
        using hz
    · have hz := hq ⟨1, by decide⟩ (by decide); change q.1 (symToUnitAffine ![1]) = 0 at hz
      rw [show symToUnitAffine ![1] = ![1] by ext j; fin_cases j; simp] at hz
      ext ⟨x, hx⟩; simpa [Set.domRestrict_apply, show x = ![1] by ext j; fin_cases j; exact hx]
        using hz
    · have hq_zero : q = 0 := E₀.dual.evalBijective.1 <| funext fun i ↦
        hq i (by fin_cases i <;> decide)
      subst hq_zero; rfl
  exact (uncontrolledTrace_eq_span E₀.dual e).symm.trans
    ((h0.trans h1.symm).trans (uncontrolledTrace_eq_span lagrangeP1Interval.dual e))

/-- Pushing forward `lagrangeP1SymInterval` to `[0, 1]` yields a variant of
`lagrangeP1Interval`. -/
theorem isVariant_pushforward_lagrangeP1Sym_unit :
    IsVariant (lagrangeP1SymInterval.pushforward symToUnitCellIso
      (idPushforwardEquiv (W := ℝ) symToUnitCellIso.map.toEquiv)
      (CiarletElement.pushforward_idPushforward_locality (W := ℝ) symToUnitCellIso))
      lagrangeP1Interval :=
  isVariant_pushforward_of_verifyCrossCellVariant verifyCrossCellVariant_lagrangeP1Sym_unit
end CrossCellInterval

/-! ### 3. Compatible Elements Across the Reference Triangle and Reference Quadrilateral -/
section CompatibleTriangleQuad
private theorem bijective_nodal_eval {n : ℕ} {X : Type*} {V : Submodule ℝ (X → ℝ)}
    {G : Set (X → ℝ)} (nodes : Fin n → X) (gen : Fin n → X → ℝ) (hmem : ∀ j, gen j ∈ V)
    (hdelta : ∀ i j : Fin n, gen j (nodes i) = if i = j then 1 else 0)
    (hV : V ≤ Submodule.span ℝ G) (hG : ∀ g ∈ G, g = ∑ j : Fin n, g (nodes j) • gen j) :
    Function.Bijective (fun (p : V) (i : Fin n) ↦ p.1 (nodes i)) := by
  have hexp : ∀ f ∈ V, f = ∑ j : Fin n, f (nodes j) • gen j := fun f hf ↦ by
    refine Submodule.span_induction hG (by ext x; simp) ?_ ?_ (hV hf)
    · intro _ _ _ _ h₁ h₂; ext x; conv_lhs => rw [Pi.add_apply, h₁, h₂]
      simp [Finset.sum_apply, add_mul, Finset.sum_add_distrib]
    · intro c _ _ hg; ext x; conv_lhs => rw [Pi.smul_apply, hg]
      simp [Finset.sum_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  refine ⟨fun p q hpq ↦ Subtype.ext ?_, fun v ↦ ?_⟩
  · rw [hexp p.1 p.2, hexp q.1 q.2]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show p.1 (nodes j) = q.1 (nodes j) from congrFun hpq j]
  · refine ⟨⟨∑ j : Fin n, v j • gen j,
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hmem j)⟩, funext fun i ↦ ?_⟩
    change (∑ j : Fin n, v j • gen j) (nodes i) = v i
    rw [Finset.sum_apply]; simp [Pi.smul_apply, smul_eq_mul, hdelta]

/-- Vertex coordinates `(0, 0), (1, 0), (0, 1)` of `triangleCell`. -/
@[expose] def triP1Nodes : Fin 3 → (Fin 2 → ℝ)
  | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![0, 1]
private def triP1BasisGen : Fin 3 → (Fin 2 → ℝ) → ℝ
  | 0 => fun x ↦ 1 - x 0 - x 1 | 1 => fun x ↦ x 0 | 2 => fun x ↦ x 1

private theorem triP1BasisGen_mem (j : Fin 3) : triP1BasisGen j ∈ trianglePolySpace 1 := by
  have h00 := monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 0) (k := 1) (by omega)
  have h10 := monomial_mem_trianglePolySpace (p₀ := 1) (p₁ := 0) (k := 1) (by omega)
  have h01 := monomial_mem_trianglePolySpace (p₀ := 0) (p₁ := 1) (k := 1) (by omega)
  fin_cases j
  · convert Submodule.sub_mem _ (Submodule.sub_mem _ h00 h10) h01 using 1
    ext x; simp [triP1BasisGen]
  · convert h10 using 1; ext x; simp [triP1BasisGen]
  · convert h01 using 1; ext x; simp [triP1BasisGen]

/-- Degree-`1` scalar Lagrange element on `triangleCell` with vertex point evaluations. -/
@[expose] noncomputable def lagrangeP1Triangle : CiarletElement 2 ℝ :=
  { cell := triangleCell, space := trianglePolySpace 1,
    dual :=
      { dim := 3,
        dofs := fun i ↦ { toFun := fun p ↦ p.1 (triP1Nodes i), map_add' := fun _ _ ↦ rfl,
                          map_smul' := fun _ _ ↦ rfl },
        evalBijective := by
          refine bijective_nodal_eval triP1Nodes triP1BasisGen triP1BasisGen_mem
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [triP1Nodes, triP1BasisGen])
            le_rfl ?_
          rintro _ ⟨p₀, p₁, hp, rfl⟩
          rcases (by omega : (p₀ = 0 ∧ p₁ = 0) ∨ (p₀ = 1 ∧ p₁ = 0) ∨ (p₀ = 0 ∧ p₁ = 1)) with
            ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          all_goals ext x; simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            triP1Nodes, triP1BasisGen, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero,
            pow_one]; ring,
        entityOf := ![.v0, .v1, .v2],
        dof_local := fun i _ _ heq ↦ by fin_cases i <;> exact heq ⟨rfl, rfl⟩ } }

/-- Vertex coordinates `(0, 0), (1, 0), (0, 1), (1, 1)` of `quadrilateralCell`. -/
@[expose] def quadQ1Nodes : Fin 4 → (Fin 2 → ℝ)
  | 0 => ![0, 0] | 1 => ![1, 0] | 2 => ![0, 1] | 3 => ![1, 1]
private def quadQ1BasisGen : Fin 4 → (Fin 2 → ℝ) → ℝ
  | 0 => fun x ↦ (1 - x 0) * (1 - x 1) | 1 => fun x ↦ x 0 * (1 - x 1)
  | 2 => fun x ↦ (1 - x 0) * x 1 | 3 => fun x ↦ x 0 * x 1

private theorem quadQ1BasisGen_mem (j : Fin 4) : quadQ1BasisGen j ∈ quadPolySpace 1 := by
  have h00 := monomial_mem_quadPolySpace (p₀ := 0) (p₁ := 0) (k := 1) (by omega) (by omega)
  have h10 := monomial_mem_quadPolySpace (p₀ := 1) (p₁ := 0) (k := 1) (by omega) (by omega)
  have h01 := monomial_mem_quadPolySpace (p₀ := 0) (p₁ := 1) (k := 1) (by omega) (by omega)
  have h11 := monomial_mem_quadPolySpace (p₀ := 1) (p₁ := 1) (k := 1) (by omega) (by omega)
  fin_cases j
  · convert Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ h00 h10) h01) h11
      using 1; ext x; simp [quadQ1BasisGen]; ring
  · convert Submodule.sub_mem _ h10 h11 using 1; ext x; simp [quadQ1BasisGen]; ring
  · convert Submodule.sub_mem _ h01 h11 using 1; ext x; simp [quadQ1BasisGen]; ring
  · convert h11 using 1; ext x; simp [quadQ1BasisGen]

/-- Bilinear degree-`1` scalar Lagrange element on `quadrilateralCell` with vertex evaluations. -/
@[expose] noncomputable def lagrangeQ1Quad : CiarletElement 2 ℝ :=
  { cell := quadrilateralCell, space := quadPolySpace 1,
    dual :=
      { dim := 4,
        dofs := fun i ↦ { toFun := fun p ↦ p.1 (quadQ1Nodes i), map_add' := fun _ _ ↦ rfl,
                          map_smul' := fun _ _ ↦ rfl },
        evalBijective := by
          refine bijective_nodal_eval quadQ1Nodes quadQ1BasisGen quadQ1BasisGen_mem
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [quadQ1Nodes, quadQ1BasisGen])
            le_rfl ?_
          rintro _ ⟨p₀, p₁, h₀, h₁, rfl⟩; interval_cases p₀ <;> interval_cases p₁
          all_goals ext x; simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            quadQ1Nodes, quadQ1BasisGen, Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero,
            pow_one]; ring,
        entityOf := ![.v0, .v1, .v2, .v3],
        dof_local := fun i _ _ heq ↦ by fin_cases i <;> exact heq ⟨rfl, rfl⟩ } }

private theorem areEquivalentFunctionalSets_of_empty {d : ℕ} {W : Type*}
    [AddCommGroup W] [Module ℝ W] (E₁ E₂ : CiarletElement d W)
    (pf : ((Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ)) → ((Fin d → ℝ) → W) →ₗ[ℝ] ((Fin d → ℝ) → W))
    {e₁ : E₁.cell.Entity} {e₂ : E₂.cell.Entity}
    (h₁ : E₁.dual.entityDofIndices e₁ = ∅) (h₂ : E₂.dual.entityDofIndices e₂ = ∅)
    (g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    (hg : g '' E₁.cell.entitySet e₁ = E₂.cell.entitySet e₂) :
    AreEquivalentFunctionalSets E₁ E₂ pf e₁ e₂ :=
  let _ : IsEmpty (E₁.dual.entityDofIndices e₁) := ⟨fun ⟨_, hj⟩ ↦ by simp [h₁] at hj⟩
  let _ : IsEmpty (E₂.dual.entityDofIndices e₂) := ⟨fun ⟨_, hk⟩ ↦ by simp [h₂] at hk⟩
  ⟨Equiv.equivOfIsEmpty _ _, g, 0, fun j ↦ isEmptyElim j, hg,
    fun j ↦ isEmptyElim j, fun i ↦ isEmptyElim i⟩

private theorem areEquivalentFunctionalSets_of_singleton_vertex {d : ℕ}
    (E₁ E₂ : CiarletElement d ℝ)
    {e₁ : E₁.cell.Entity} {e₂ : E₂.cell.Entity} {i₁ : Fin E₁.dual.dim} {i₂ : Fin E₂.dual.dim}
    {v₁ v₂ : Fin d → ℝ}
    (h₁ : E₁.dual.entityDofIndices e₁ = {i₁}) (h₂ : E₂.dual.entityDofIndices e₂ = {i₂})
    (hs₁ : E₁.cell.entitySet e₁ = {v₁}) (hs₂ : E₂.cell.entitySet e₂ = {v₂})
    (hd₁ : ∀ p : E₁.space, E₁.dual.dofs i₁ p = p.1 v₁)
    (hd₂ : ∀ p : E₂.space, E₂.dual.dofs i₂ p = p.1 v₂) :
    AreEquivalentFunctionalSets E₁ E₂
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv) e₁ e₂ := by
  have u₁ : ∀ x : E₁.dual.entityDofIndices e₁, x = ⟨i₁, by simp [h₁]⟩ :=
    fun x ↦ Subtype.ext (Finset.mem_singleton.mp (h₁ ▸ x.2))
  have u₂ : ∀ y : E₂.dual.entityDofIndices e₂, y = ⟨i₂, by simp [h₂]⟩ :=
    fun y ↦ Subtype.ext (Finset.mem_singleton.mp (h₂ ▸ y.2))
  let g : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ) := AffineEquiv.constVAdd ℝ (Fin d → ℝ) (v₂ - v₁)
  have hgv : g v₁ = v₂ := by simp [g, vadd_eq_add]
  have hsymv : g.toEquiv.symm v₂ = v₁ := g.symm_apply_eq.mpr hgv.symm
  refine ⟨⟨fun _ ↦ ⟨i₂, by simp [h₂]⟩, fun _ ↦ ⟨i₁, by simp [h₁]⟩, fun x ↦ (u₁ x).symm,
    fun y ↦ (u₂ y).symm⟩, g, 1, fun _ ↦ E₂.dual.basisFun i₂,
    by rw [hs₁, hs₂, Set.image_singleton, hgv], ?_, ?_⟩
  · intro j x hx
    have hsum : (∑ m : E₁.dual.entityDofIndices e₁,
        (1 : Matrix _ _ ℝ) j m • (E₁.dual.basisFun m.1).1) = (E₁.dual.basisFun i₁).1 := by
      simp [Matrix.one_apply, u₁ j]
    rw [hsum, show x = v₂ by simpa [hs₂] using hx, idPushforward_apply, hsymv]
    exact (by rw [← hd₁ _, E₁.dual.dofs_basisFun]; simp : (E₁.dual.basisFun i₁).1 v₁ = 1).trans
      (by rw [← hd₂ _, E₂.dual.dofs_basisFun]; simp : (E₂.dual.basisFun i₂).1 v₂ = 1).symm
  · intro i j
    rw [show i = j from (u₁ i).trans (u₁ j).symm]
    simp [E₂.dual.dofs_basisFun]

private lemma fin2_singleton {a b : ℝ} : {x : Fin 2 → ℝ | x 0 = a ∧ x 1 = b} = {![a, b]} := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨h0, h1⟩ ↦ by ext k; fin_cases k <;> simp [h0, h1], fun h ↦ by rw [h]; simp⟩

private lemma triP1_vertex_data {e : TriangleEntity} (he : triangleCell.entityDim e = 0) :
    ∃ (i : Fin lagrangeP1Triangle.dual.dim) (v : Fin 2 → ℝ),
      lagrangeP1Triangle.dual.entityDofIndices e = {i} ∧ triangleCell.entitySet e = {v} ∧
      ∀ p : lagrangeP1Triangle.space, lagrangeP1Triangle.dual.dofs i p = p.1 v := by
  cases e <;> first | exact absurd he (by decide) |
    exact ⟨⟨0, by decide⟩, ![0, 0], by decide, fin2_singleton, fun _ ↦ rfl⟩ |
    exact ⟨⟨1, by decide⟩, ![1, 0], by decide, fin2_singleton, fun _ ↦ rfl⟩ |
    exact ⟨⟨2, by decide⟩, ![0, 1], by decide, fin2_singleton, fun _ ↦ rfl⟩

private lemma quadQ1_vertex_data {e : QuadrilateralEntity}
    (he : quadrilateralCell.entityDim e = 0) :
    ∃ (i : Fin lagrangeQ1Quad.dual.dim) (v : Fin 2 → ℝ),
      lagrangeQ1Quad.dual.entityDofIndices e = {i} ∧ quadrilateralCell.entitySet e = {v} ∧
      ∀ p : lagrangeQ1Quad.space, lagrangeQ1Quad.dual.dofs i p = p.1 v := by
  cases e <;> first | exact absurd he (by decide) |
    exact ⟨⟨0, by decide⟩, ![0, 0], by decide, fin2_singleton, fun _ ↦ rfl⟩ |
    exact ⟨⟨1, by decide⟩, ![1, 0], by decide, fin2_singleton, fun _ ↦ rfl⟩ |
    exact ⟨⟨2, by decide⟩, ![0, 1], by decide, fin2_singleton, fun _ ↦ rfl⟩ |
    exact ⟨⟨3, by decide⟩, ![1, 1], by decide, fin2_singleton, fun _ ↦ rfl⟩

private def unitSeg : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0}
private lemma image_affine_eq {s t : Set (Fin 2 → ℝ)} (g : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (hfwd : ∀ x ∈ s, g x ∈ t) (hbwd : ∀ y ∈ t, g.symm y ∈ s) : g '' s = t :=
  Set.Subset.antisymm (Set.image_subset_iff.mpr hfwd)
    fun y hy ↦ ⟨g.symm y, hbwd y hy, g.apply_symm_apply y⟩
private lemma image_symm_trans_eq {s t u : Set (Fin 2 → ℝ)}
    {g₁ g₂ : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)} (h₁ : g₁ '' s = t) (h₂ : g₂ '' s = u) :
    (g₁.symm.trans g₂) '' t = u := by
  rw [← h₁, ← h₂, AffineEquiv.coe_trans, Set.image_comp, ← Set.image_comp]; ext y; simp

private def triEdgeMap : TriangleEntity → (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)
  | .e0 => triangleRot | .e1 => triangleRefl | _ => AffineEquiv.refl ℝ _
private def quadEdgeMap : QuadrilateralEntity → (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)
  | .e1 => quadRefl | .e2 => quadRot | .e3 => quadRot.trans quadRot | _ => AffineEquiv.refl ℝ _

private lemma triEdgeMap_image {e : TriangleEntity} (he : triangleCell.entityDim e = 1) :
    triEdgeMap e '' unitSeg = triangleCell.entitySet e := by
  cases e <;> try exact absurd he (by decide)
  · exact image_affine_eq triangleRot
      (fun x ⟨h0, h1, h2⟩ ↦ ⟨by simp; linarith, h0, by simp; linarith⟩)
      (fun y ⟨h0, h1, h2⟩ ↦ ⟨h1, by simp; linarith, by simp; linarith⟩)
  · exact image_affine_eq triangleRefl
      (fun x ⟨h0, h1, h2⟩ ↦ ⟨h2, h0, h1⟩) (fun y ⟨h0, h1, h2⟩ ↦ ⟨h1, h2, h0⟩)
  · exact image_affine_eq (AffineEquiv.refl ℝ _) (fun _ h ↦ h) (fun _ h ↦ h)

private lemma quadEdgeMap_image {e : QuadrilateralEntity}
    (he : quadrilateralCell.entityDim e = 1) :
    quadEdgeMap e '' unitSeg = quadrilateralCell.entitySet e := by
  cases e <;> try exact absurd he (by decide)
  · exact image_affine_eq (AffineEquiv.refl ℝ _) (fun _ h ↦ h) (fun _ h ↦ h)
  · exact image_affine_eq quadRefl
      (fun x ⟨h0, h1, h2⟩ ↦ ⟨h2, h0, h1⟩) (fun y ⟨h0, h1, h2⟩ ↦ ⟨h1, h2, h0⟩)
  · exact image_affine_eq quadRot
      (fun x ⟨h0, h1, h2⟩ ↦ ⟨by simp; linarith, h0, h1⟩)
      (fun y ⟨h0, h1, h2⟩ ↦ ⟨h1, h2, by simp; linarith⟩)
  · exact image_affine_eq (quadRot.trans quadRot)
      (fun x ⟨h0, h1, h2⟩ ↦ ⟨by simp; linarith, by simp; linarith, by simp; linarith⟩)
      (fun y ⟨h0, h1, h2⟩ ↦ by
        change quadRot.symm (quadRot.symm y) ∈ unitSeg
        simp only [unitSeg, Set.mem_ofPred_eq, quadRot_symm_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        exact ⟨by linarith, by linarith, by linarith⟩)

private theorem areCompatibleElements_dim01 (E₁ E₂ : CiarletElement 2 ℝ)
    (hv₁ : ∀ e, E₁.cell.entityDim e = 0 → ∃ i v, E₁.dual.entityDofIndices e = {i} ∧
      E₁.cell.entitySet e = {v} ∧ ∀ p : E₁.space, E₁.dual.dofs i p = p.1 v)
    (hv₂ : ∀ e, E₂.cell.entityDim e = 0 → ∃ i v, E₂.dual.entityDofIndices e = {i} ∧
      E₂.cell.entitySet e = {v} ∧ ∀ p : E₂.space, E₂.dual.dofs i p = p.1 v)
    (he₁ : ∀ e, E₁.cell.entityDim e = 1 → E₁.dual.entityDofIndices e = ∅)
    (he₂ : ∀ e, E₂.cell.entityDim e = 1 → E₂.dual.entityDofIndices e = ∅)
    (m₁ : E₁.cell.Entity → (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (m₂ : E₂.cell.Entity → (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ))
    (hm₁ : ∀ e, E₁.cell.entityDim e = 1 → m₁ e '' unitSeg = E₁.cell.entitySet e)
    (hm₂ : ∀ e, E₂.cell.entityDim e = 1 → m₂ e '' unitSeg = E₂.cell.entitySet e) :
    AreCompatibleElements E₁ E₂ (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv)
      (fun e₁ e₂ ↦ E₁.cell.entityDim e₁ = E₂.cell.entityDim e₂) := by
  refine ⟨rfl, fun hc e₁ e₂ hc₁ _ hdim ↦ ?_⟩
  rw [Subsingleton.elim hc rfl]
  have hle : E₁.cell.entityDim e₁ ≤ 2 := E₁.cell.entityDim_le e₁
  have hne : E₁.cell.entityDim e₁ ≠ 2 :=
    fun h2 ↦ hc₁ ((E₁.cell.isCell_iff_entityDim_eq e₁).mpr h2)
  rcases (by omega : E₁.cell.entityDim e₁ = 0 ∨ E₁.cell.entityDim e₁ = 1) with h0 | h1
  · obtain ⟨i₁, v₁, hi₁, hs₁, hd₁⟩ := hv₁ e₁ h0
    obtain ⟨i₂, v₂, hi₂, hs₂, hd₂⟩ := hv₂ e₂ (hdim.symm.trans h0)
    exact areEquivalentFunctionalSets_of_singleton_vertex E₁ E₂ hi₁ hi₂ hs₁ hs₂ hd₁ hd₂
  · exact areEquivalentFunctionalSets_of_empty E₁ E₂ _ (he₁ e₁ h1)
      (he₂ e₂ (hdim.symm.trans h1)) ((m₁ e₁).symm.trans (m₂ e₂))
      (image_symm_trans_eq (hm₁ e₁ h1) (hm₂ e₂ (hdim.symm.trans h1)))

/-- `lagrangeP1Triangle` and `lagrangeQ1Quad` are compatible with respect to
`FiniteElement.idPushforward` and sub-entity dimension `entityDim`. -/
theorem areCompatibleElements_lagrangeP1Triangle_lagrangeQ1Quad :
    AreCompatibleElements lagrangeP1Triangle lagrangeQ1Quad
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv)
      (fun e₁ e₂ ↦ triangleCell.entityDim e₁ = quadrilateralCell.entityDim e₂) :=
  areCompatibleElements_dim01 lagrangeP1Triangle lagrangeQ1Quad
    (fun _ h ↦ triP1_vertex_data h) (fun _ h ↦ quadQ1_vertex_data h)
    (fun e h ↦ by cases e <;> first | exact absurd h (by decide) | decide)
    (fun e h ↦ by cases e <;> first | exact absurd h (by decide) | decide)
    triEdgeMap quadEdgeMap (fun _ h ↦ triEdgeMap_image h) (fun _ h ↦ quadEdgeMap_image h)

/-- Symmetric reverse compatibility: `lagrangeQ1Quad` and `lagrangeP1Triangle` are compatible with
respect to `FiniteElement.idPushforward` and sub-entity dimension `entityDim` (showing why
`AreEquivalentFunctionalSets` uses `Set.EqOn` only with a representative `ψ ∈ E₂.space` on
`entitySet e₂`: `Q₁` vertex basis functions like `x₀ * x₁` are not in `P₁`, yet coincide with
`1` on the target vertex `{v₂}`). -/
theorem areCompatibleElements_lagrangeQ1Quad_lagrangeP1Triangle :
    AreCompatibleElements lagrangeQ1Quad lagrangeP1Triangle
      (fun g ↦ FiniteElement.idPushforward (R := ℝ) g.toEquiv)
      (fun e₁ e₂ ↦ quadrilateralCell.entityDim e₁ = triangleCell.entityDim e₂) :=
  areCompatibleElements_dim01 lagrangeQ1Quad lagrangeP1Triangle
    (fun _ h ↦ quadQ1_vertex_data h) (fun _ h ↦ triP1_vertex_data h)
    (fun e h ↦ by cases e <;> first | exact absurd h (by decide) | decide)
    (fun e h ↦ by cases e <;> first | exact absurd h (by decide) | decide)
    quadEdgeMap triEdgeMap (fun _ h ↦ quadEdgeMap_image h) (fun _ h ↦ triEdgeMap_image h)

end CompatibleTriangleQuad

/-! ### 4. Concrete Direct Finite Element Witness on a Triangle Embedded in `ℝ³` -/

section DirectElementWitness

/-- Affine embedding `(x, y) ↦ (x, y, 1 - x - y)` mapping `ℝ²` onto `{x + y + z = 1}` in `ℝ³`. -/
@[expose] def embedTriangleInR3 (x : Fin 2 → ℝ) : Fin 3 → ℝ := ![x 0, x 1, 1 - x 0 - x 1]

/-- Two-dimensional triangular cell embedded in `ℝ³` as `embedTriangleInR3 '' refTriangle`. -/
@[expose] def embeddedTriangleCell : EmbeddedPolytopeCell 2 3 :=
  { dim_le := by omega, refCell := embedTriangleInR3 '' triangleCell.refCell,
    Entity := TriangleEntity, entitySet := fun e ↦ embedTriangleInR3 '' triangleCell.entitySet e,
    entityDim := triangleCell.entityDim,
    entitySet_subset := fun e ↦ Set.image_mono (triangleCell.entitySet_subset e),
    entityDim_le := triangleCell.entityDim_le, closureSet := triangleCell.closureSet,
    mem_closureSet_self := triangleCell.mem_closureSet_self,
    closureSet_subset := fun e e' h ↦ Set.image_mono (triangleCell.closureSet_subset e e' h),
    entityDim_lt_of_mem_closureSet_ne := triangleCell.entityDim_lt_of_mem_closureSet_ne,
    closureSet_trans := triangleCell.closureSet_trans }

/-- Nodal linear basis generators `1 - y_0 - y_1`, `y_0`, `y_1` on `ℝ³`. -/
@[expose] def embeddedTriBasisGen : Fin 3 → (Fin 3 → ℝ) → ℝ
  | 0 => fun y ↦ 1 - y 0 - y 1 | 1 => fun y ↦ y 0 | 2 => fun y ↦ y 1
/-- Three-dimensional space of linear functions on `ℝ³` spanned by `1`, `y_0`, and `y_1`. -/
@[expose] def embeddedTriangleLinearSpace : Submodule ℝ ((Fin 3 → ℝ) → ℝ) :=
  Submodule.span ℝ {fun _ : Fin 3 → ℝ ↦ (1 : ℝ), fun y ↦ y 0, fun y ↦ y 1}
/-- Vertex coordinates `(0, 0, 1), (1, 0, 0), (0, 1, 0)` of `embeddedTriangleCell` in `ℝ³`. -/
@[expose] def embeddedTriNodes : Fin 3 → (Fin 3 → ℝ)
  | 0 => ![0, 0, 1] | 1 => ![1, 0, 0] | 2 => ![0, 1, 0]

private theorem embeddedTriBasisGen_mem (j : Fin 3) :
    embeddedTriBasisGen j ∈ embeddedTriangleLinearSpace := by
  fin_cases j
  · exact Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.subset_span (by simp))
      (Submodule.subset_span (by simp))) (Submodule.subset_span (by simp))
  · exact Submodule.subset_span (by simp [embeddedTriBasisGen])
  · exact Submodule.subset_span (by simp [embeddedTriBasisGen])

/-- Explicit `DirectElement 2 3 ℝ` on `embeddedTriangleCell` with vertex point evaluations. -/
@[expose] noncomputable def embeddedTriangleDirectElement : DirectElement 2 3 ℝ :=
  { cell := embeddedTriangleCell, space := embeddedTriangleLinearSpace,
    dual :=
      { dim := 3,
        dofs := fun i ↦ { toFun := fun p ↦ p.1 (embeddedTriNodes i), map_add' := fun _ _ ↦ rfl,
                          map_smul' := fun _ _ ↦ rfl },
        evalBijective := by
          refine bijective_nodal_eval embeddedTriNodes embeddedTriBasisGen embeddedTriBasisGen_mem
            (fun i j ↦ by
              fin_cases i <;> fin_cases j <;> simp [embeddedTriNodes, embeddedTriBasisGen])
            le_rfl ?_
          rintro _ (rfl | rfl | rfl)
          all_goals ext y; simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            embeddedTriNodes, embeddedTriBasisGen, Matrix.cons_val_zero, Matrix.cons_val_one]; ring,
        entityOf := ![.v0, .v1, .v2],
        dof_local := fun i _ _ heq ↦ by
          fin_cases i
          · exact heq ⟨![0, 0], ⟨rfl, rfl⟩, by ext k; fin_cases k <;> simp [embedTriangleInR3,
              embeddedTriNodes]⟩
          · exact heq ⟨![1, 0], ⟨rfl, rfl⟩, by ext k; fin_cases k <;> simp [embedTriangleInR3,
              embeddedTriNodes]⟩
          · exact heq ⟨![0, 1], ⟨rfl, rfl⟩, by ext k; fin_cases k <;> simp [embedTriangleInR3,
              embeddedTriNodes]⟩ } }

/-- The local shape-function space of `embeddedTriangleDirectElement` has dimension `3`. -/
theorem finrank_embeddedTriangleLinearSpace :
    Module.finrank ℝ embeddedTriangleDirectElement.space = 3 := by
  rw [Module.finrank_eq_card_basis embeddedTriangleDirectElement.dual.basisFunBasis]; rfl

/-- Nodal basis functions of `embeddedTriangleDirectElement` match `embeddedTriBasisGen`. -/
theorem embeddedTriangleDirectElement_basisFun (j : Fin 3) :
    (embeddedTriangleDirectElement.dual.basisFun ⟨j.1, j.2⟩).1 = embeddedTriBasisGen j := by
  have heq : embeddedTriangleDirectElement.dual.basisFun ⟨j.1, j.2⟩ =
      ⟨embeddedTriBasisGen j, embeddedTriBasisGen_mem j⟩ := by
    apply embeddedTriangleDirectElement.dual.evalEquiv.injective; ext i
    rw [DirectDualBasis.evalEquiv_apply, DirectDualBasis.dofs_basisFun,
      DirectDualBasis.evalEquiv_apply]
    change (if i = ⟨j.1, j.2⟩ then (1 : ℝ) else 0) =
      embeddedTriBasisGen j (embeddedTriNodes ⟨i.1, i.2⟩)
    rcases i with ⟨i, hi⟩; have hi' : i < 3 := hi
    interval_cases i <;> fin_cases j <;> simp [Fin.ext_iff, embeddedTriBasisGen, embeddedTriNodes]
  exact congrArg Subtype.val heq

end DirectElementWitness

end Papers.arxiv_2506_20188
