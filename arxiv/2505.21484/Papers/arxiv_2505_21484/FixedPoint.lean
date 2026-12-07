module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TOM HUTCHCROFT, NICOLAS MONOD, OMER TAMUZ,
   "A fixed-point theorem for face maps, or deletion-tolerant random finite sets",
   arXiv:2505.21484v2 (arXiv:2505.21484), https://arxiv.org/abs/2505.21484, DOI:
   https://doi.org/10.1017/s0305004126101868. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Amenable.DayFixedPoint
public import Mathlib.Algebra.Group.Finsupp
public import Papers.arxiv_2505_21484.DeletingFilling
public import Papers.arxiv_2505_21484.FaceShiftDefs
public import Papers.arxiv_2505_21484.FacialMonoid
import Mathlib.Tactic.TFAE

/-!
# Fixed-Point Theorem for Face Maps and Amenability of the Facial Monoid

Formalization of Lemma 4.2, Proposition 4.5, Theorem B
(`\label{thm:fixed-pt}` with finite-`n` sharpness and non-commuting intended-domain non-vacuity),
and all of Section 5 (`\label{sec:amen}`, lines 484--590) of Tom Hutchcroft, Nicolas Monod, and
Omer Tamuz, *A fixed-point theorem for face maps, or deletion-tolerant random finite sets*,
`arXiv:2505.21484v2` (`arXiv:2505.21484`; `sums.tex`), proved under
standard Lean axioms.

## Main declarations

- Lemma 4.2 & amenability of `S`: `facialLeftHole_eq_nthHole`,
  `facialFlatNormalEquiv_facialGen_mul_eq_holeFill`, `exists_leftInvariantMean_facialMonoid`,
  `isLeftAmenable_facialMonoid`.
- Theorem 5.1 & Theorem B: `day_monoid_tfae`, `day_semigroup_tfae`,
  `exists_common_fixedPoint_faceMaps_convexComb`, `exists_common_fixedPoint_faceMaps_affineMap`,
  `exists_common_fixedPoint_faceMaps_ambientAffine`, `faceMaps_noncommuting_nonvacuity`.
- Finite-`n` sharpness & Proposition 4.5: `exists_fixedPointFree_truncated_faceMaps`,
  `not_isLeftAmenable_facialTruncMonoid`, `not_isLeftAmenable_facialSubmonoid`.
- Section 5.1--5.3 (`Sᵐᵒᵖ`, one-sided Følner & Følner obstruction, `S ltimes T`, and `F_+`):
  `fixedPoints_facialMonoid_op_eq`, `isLeftAmenable_facialMonoid_op`,
  `facialMonoid_folner_left_almost_invariant`, `facialMonoid_folner_obstruction`,
  `facialRightActionNat`, `facialRightActionInt`, `isLeftAmenable_facialSemidirectNat`,
  `isLeftAmenable_facialSemidirectInt`, `ThompsonPosMonoid`, `thompsonPosToFacial`,
  `existsUnique_thompsonAscNormalForm`, `thompsonPosToSemidirectNat_injective`,
  `thompsonPosToSemidirectInt_injective`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_21484

open Finset Function Set Topology
open scoped lp ENNReal NNReal

/-! ## Identification of Left Multiplication with Hole Filling and Amenability of `FacialMonoid` -/
/-- The inserted flat-normal-form index `facialLeftHole i E` coincides with `nthHole i E`. -/
theorem facialLeftHole_eq_nthHole (i : ℕ+) (E : Finset ℕ+) :
    facialLeftHole i E = nthHole i E :=
  (nthHole_eq_iff.mpr ⟨facialLeftHole_notMem i E, card_Ico_sdiff_facialLeftHole i E⟩).symm
/-- Under `facialFlatNormalEquiv : FacialMonoid ≃ Finset ℕ+`, left multiplication by `facialGen i`
corresponds to the hole-filling transformation `holeFill i`. -/
theorem facialFlatNormalEquiv_facialGen_mul_eq_holeFill (i : ℕ+) (x : FacialMonoid) :
    facialFlatNormalEquiv (facialGen i * x) = holeFill i (facialFlatNormalEquiv x) := by
  rw [facialFlatNormalEquiv_facialGen_mul, facialLeftHole_eq_nthHole, holeFill_apply]
/-- `facialFlatNormalEquiv.symm` conjugates `holeFill i` into `(facialGen i * ·)`. -/
theorem facialFlatNormalEquiv_symm_holeFill (i : ℕ+) (E : Finset ℕ+) :
    facialFlatNormalEquiv.symm (holeFill i E) = facialGen i * facialFlatNormalEquiv.symm E :=
  facialFlatNormalEquiv.injective <| by
    rw [facialFlatNormalEquiv.apply_symm_apply, facialFlatNormalEquiv_facialGen_mul_eq_holeFill,
      facialFlatNormalEquiv.apply_symm_apply]
/-- `holeFill` satisfies `holeFill j ∘ holeFill i = holeFill i ∘ holeFill (j+1)` for `i ≤ j`. -/
theorem satisfiesFaceRelations_holeFill : SatisfiesFaceRelations holeFill :=
  satisfiesFaceRelations_iff.mpr fun i j hij ↦ funext fun E ↦ by
    dsimp only [Function.comp_apply]
    have hmul (a b : ℕ+) : holeFill a (holeFill b E) =
        facialFlatNormalEquiv (facialGen a * facialGen b * facialFlatNormalEquiv.symm E) := by
      rw [mul_assoc, facialFlatNormalEquiv_facialGen_mul_eq_holeFill,
        facialFlatNormalEquiv_facialGen_mul_eq_holeFill, facialFlatNormalEquiv.apply_symm_apply]
    exact (hmul j i).trans (by rw [facialGen_mul_facialGen hij, ← hmul i (j + 1)])
/-- Existence of a left-invariant discrete mean on `FacialMonoid`. -/
theorem exists_leftInvariantMean_facialMonoid :
    ∃ m : lp.DiscreteMean FacialMonoid, Semigroup.IsLeftInvariantMean m := by
  obtain ⟨μ, hμ⟩ := exists_holeFill_invariant_mean
  let m : lp.DiscreteMean FacialMonoid := μ.map facialFlatNormalEquiv.symm
  refine ⟨m, Semigroup.isLeftInvariantMean_iff.mpr fun x ↦ ?_⟩
  have hgen : ∀ i : ℕ+, m.map (facialGen i * ·) = m := fun i ↦ by
    dsimp only [m]; rw [lp.DiscreteMean.map_comp,
      show (facialGen i * ·) ∘ facialFlatNormalEquiv.symm = facialFlatNormalEquiv.symm ∘ holeFill i
        from funext fun E ↦ (facialFlatNormalEquiv_symm_holeFill i E).symm,
      ← lp.DiscreteMean.map_comp, hμ i]
  refine PresentedMonoid.inductionOn x fun w ↦ ?_
  induction w using FreeMonoid.inductionOn' with
  | one =>
    rw [map_one, show (fun y : FacialMonoid ↦ (1 : FacialMonoid) * y) = id from funext one_mul,
      lp.DiscreteMean.map_id]
  | of_mul i u ih =>
    rw [map_mul, ← facialGen_eq_mk_of,
      show (fun z : FacialMonoid ↦ facialGen i * PresentedMonoid.mk facialRel u * z) =
        (facialGen i * ·) ∘ (PresentedMonoid.mk facialRel u * ·) from
          funext fun _ ↦ mul_assoc _ _ _,
      ← lp.DiscreteMean.map_comp, ih, hgen i]
/-- The facial monoid `FacialMonoid` is left-amenable. -/
theorem isLeftAmenable_facialMonoid : Semigroup.IsLeftAmenable FacialMonoid :=
  (Semigroup.isLeftAmenable_iff (S := FacialMonoid)).mpr exists_leftInvariantMean_facialMonoid

/-! ## Day's Equivalence Theorem and the Common Fixed-Point Theorem for Face Maps -/
/-- Day's three-way equivalence for monoids: fixed point on nonempty compact convex ambient affine
`M`-spaces in Hausdorff real TVSs, left-invariant discrete mean, and Reiter's `ℓ¹` condition. -/
theorem day_monoid_tfae.{u} {M : Type u} [Monoid M] : List.TFAE
    [∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K → Convex ℝ K →
        ∀ (A : M → V →ᵃ[ℝ] V), Monoid.IsAmbientAffineAction K A → ∃ x ∈ K, ∀ m : M, A m x = x,
     ∃ m : lp.DiscreteMean M, Semigroup.IsLeftInvariantMean m,
     ∀ (F : Finset M) (ε : ℝ), 0 < ε → ∃ p : M →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
        ∀ m ∈ F, ∑ t ∈ (p.mapDomain (m * ·) - p).support, |(p.mapDomain (m * ·) - p) t| < ε] := by
  tfae_have 1 ↔ 2 := Monoid.isLeftAmenable_iff_forall_ambientAffineAction_fixedPoint.symm.trans
    (Semigroup.isLeftAmenable_iff (S := M))
  tfae_have 2 ↔ 3 :=
    (Semigroup.isLeftAmenable_iff (S := M)).symm.trans Monoid.isLeftAmenable_iff_reiter
  tfae_finish
/-- Day's three-way equivalence for nonempty semigroups: fixed point on nonempty compact convex
ambient affine `S`-spaces in Hausdorff real TVSs, left-invariant discrete mean, and Reiter's `ℓ¹`
condition. -/
theorem day_semigroup_tfae.{u} {S : Type u} [Semigroup S] [Nonempty S] : List.TFAE
    [∀ (V : Type u) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
        [ContinuousSMul ℝ V] [T2Space V] (K : Set V), K.Nonempty → IsCompact K → Convex ℝ K →
        ∀ (A : S → V →ᵃ[ℝ] V), Semigroup.IsAmbientAffineAction K A → ∃ x ∈ K, ∀ s : S, A s x = x,
     ∃ m : lp.DiscreteMean S, Semigroup.IsLeftInvariantMean m,
     ∀ (F : Finset S) (ε : ℝ), 0 < ε → ∃ p : S →₀ ℝ, 0 ≤ p ∧ p.sum (fun _ w ↦ w) = 1 ∧
        ∀ s ∈ F, ∑ t ∈ (p.mapDomain (s * ·) - p).support, |(p.mapDomain (s * ·) - p) t| < ε] := by
  tfae_have 1 ↔ 2 := Semigroup.isLeftAmenable_iff_forall_ambientAffineAction_fixedPoint.symm.trans
    (Semigroup.isLeftAmenable_iff (S := S))
  tfae_have 2 ↔ 3 :=
    (Semigroup.isLeftAmenable_iff (S := S)).symm.trans Semigroup.isLeftAmenable_iff_reiter
  tfae_finish

private theorem isConvexCombAction_of_presentedHom {α V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {K : Set V} (hKconv : Convex ℝ K) {R : FreeMonoid α → FreeMonoid α → Prop}
    {s : α → K → K} (hcont : ∀ i, Continuous (s i))
    (haff : ∀ i, Semigroup.IsConvexCombMap hKconv (s i))
    (hom : PresentedMonoid R →* Function.End K)
    (hhom : ∀ i : α, (hom (PresentedMonoid.of R i) : K → K) = s i) :
    Monoid.IsConvexCombAction hKconv (fun m x ↦ hom m x) := by
  let act : PresentedMonoid R → K → K := fun m x ↦ hom m x
  have h1 : act 1 = id := map_one hom
  have hmul : ∀ m₁ m₂, act (m₁ * m₂) = act m₁ ∘ act m₂ := map_mul hom
  have hprops : ∀ m, Continuous (act m) ∧ Semigroup.IsConvexCombMap hKconv (act m) := fun m ↦ by
    refine PresentedMonoid.inductionOn m fun w ↦ ?_
    induction w using FreeMonoid.inductionOn' with
    | one => rw [map_one, h1]; exact ⟨continuous_id, Semigroup.IsConvexCombMap.id hKconv⟩
    | of_mul i u ih =>
      have hgen : act (PresentedMonoid.mk R (FreeMonoid.of i)) = s i := hhom i
      rw [map_mul, hmul, hgen]; exact ⟨(hcont i).comp ih.1, (haff i).comp ih.2⟩
  exact Monoid.isConvexCombAction_iff.mpr ⟨Semigroup.isConvexCombAction_iff.mpr
    ⟨fun m₁ m₂ x ↦ congrFun (hmul m₁ m₂) x, fun m ↦ (hprops m).1, fun m ↦ (hprops m).2⟩, h1⟩

section FixedPointTheorem
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] {K : Set V}
/-- Common fixed-point theorem for simplicial face maps (intrinsic convex-combination version): in
any Hausdorff real topological vector space `V`, if `K ⊆ V` is nonempty, compact, and convex, and
`s : ℕ+ → K → K` consists of continuous convex-combination-preserving maps satisfying
`s j ∘ s i = s i ∘ s (j + 1)` for all `1 ≤ i ≤ j`, then `K` has a point fixed by every `s i`. -/
theorem exists_common_fixedPoint_faceMaps_convexComb (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) {s : ℕ+ → K → K} (hcont : ∀ i : ℕ+, Continuous (s i))
    (haff : ∀ i : ℕ+, Semigroup.IsConvexCombMap hKconv (s i)) (hrel : SatisfiesFaceRelations s) :
    ∃ x : K, ∀ i : ℕ+, s i x = x := by
  let hom : FacialMonoid →* Function.End K :=
    facialLift (M := Function.End K) s fun _ _ hij ↦ satisfiesFaceRelations_iff.mp hrel hij
  have hgen : ∀ i : ℕ+, (hom (facialGen i) : K → K) = s i :=
    facialLift_facialGen (M := Function.End K) s fun _ _ hij ↦
      satisfiesFaceRelations_iff.mp hrel hij
  have hact := isConvexCombAction_of_presentedHom hKconv hcont haff hom
    fun i ↦ by rw [← facialGen_def]; exact hgen i
  obtain ⟨x, hx⟩ := Monoid.exists_fixedPoint_convexCombAction isLeftAmenable_facialMonoid
    hKne hKcomp hKconv hact
  exact ⟨x, fun i ↦ by rw [← hgen i]; exact hx (facialGen i)⟩
/-- Common fixed-point theorem for ambient affine face maps preserving `K`: in any Hausdorff real
topological vector space `V`, if `K ⊆ V` is nonempty, compact, and convex, and `s : ℕ+ → V →ᵃ[ℝ] V`
is continuous on `K`, maps `K` into `K`, and satisfies `s j (s i x) = s i (s (j + 1) x)` for all
`1 ≤ i ≤ j` and `x ∈ K`, then `K` contains a common fixed point of all `s i`. -/
theorem exists_common_fixedPoint_faceMaps_affineMap (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) {s : ℕ+ → V →ᵃ[ℝ] V} (hcont : ∀ i : ℕ+, ContinuousOn (s i) K)
    (hmaps : ∀ i : ℕ+, MapsTo (s i) K K)
    (hrel : ∀ ⦃i j : ℕ+⦄, i ≤ j → ∀ x ∈ K, s j (s i x) = s i (s (j + 1) x)) :
    ∃ x ∈ K, ∀ i : ℕ+, s i x = x := by
  let sK : ℕ+ → K → K := fun i x ↦ ⟨s i x.1, hmaps i x.2⟩
  have hcontK : ∀ i : ℕ+, Continuous (sK i) := fun i ↦
    ((hcont i).comp_continuous continuous_subtype_val fun x ↦ x.2).subtype_mk _
  have haffK : ∀ i : ℕ+, Semigroup.IsConvexCombMap hKconv (sK i) := fun i ↦
    Semigroup.isConvexCombMap_iff.mpr fun x y a b _ _ hab ↦ by
      have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab
      change s i (a • (x : V) + b • (y : V)) = a • s i x + b • s i y
      rw [show a • (x : V) + b • (y : V) = AffineMap.lineMap (y : V) (x : V) a by
        rw [hb_eq, AffineMap.lineMap_apply_module, add_comm],
        AffineMap.apply_lineMap, AffineMap.lineMap_apply_module, hb_eq, add_comm]
  have hrelK : SatisfiesFaceRelations sK :=
    satisfiesFaceRelations_iff.mpr fun i j hij ↦ funext fun x ↦ Subtype.ext (hrel hij x.1 x.2)
  obtain ⟨x, hx⟩ := exists_common_fixedPoint_faceMaps_convexComb hKne hKcomp hKconv
    hcontK haffK hrelK
  exact ⟨x.1, x.2, fun i ↦ congrArg Subtype.val (hx i)⟩
/-- Common fixed-point theorem for globally continuous ambient affine face maps `s : ℕ+ → V →ᵃ[ℝ] V`
preserving `K` and satisfying `(s j).comp (s i) = (s i).comp (s (j + 1))` for all `1 ≤ i ≤ j`. -/
theorem exists_common_fixedPoint_faceMaps_ambientAffine (hKne : K.Nonempty) (hKcomp : IsCompact K)
    (hKconv : Convex ℝ K) {s : ℕ+ → V →ᵃ[ℝ] V} (hcont : ∀ i : ℕ+, Continuous (s i))
    (hmaps : ∀ i : ℕ+, MapsTo (s i) K K)
    (hrel : ∀ ⦃i j : ℕ+⦄, i ≤ j → (s j).comp (s i) = (s i).comp (s (j + 1))) :
    ∃ x ∈ K, ∀ i : ℕ+, s i x = x :=
  exists_common_fixedPoint_faceMaps_affineMap hKne hKcomp hKconv (fun i ↦ (hcont i).continuousOn)
    hmaps fun _ _ hij x _ ↦ DFunLike.congr_fun (hrel hij) x
end FixedPointTheorem

/-! ### Non-Commuting Intended-Domain Non-Vacuity Witness -/
private noncomputable def holeFillCompCLM (i : ℕ+) :
    ℓ^∞(Finset ℕ+, ℝ) →L[ℝ] ℓ^∞(Finset ℕ+, ℝ) where
  toFun := lp.compRightInfty (holeFill i)
  map_add' := lp.compRightInfty_add (holeFill i)
  map_smul' := lp.compRightInfty_smul (holeFill i)
  cont := (LipschitzWith.of_dist_le_mul (K := 1) fun f₁ f₂ ↦ by
    simpa only [dist_eq_norm, ← lp.compRightInfty_sub, NNReal.coe_one, one_mul] using
      lp.norm_compRightInfty_le (holeFill i) (f₁ - f₂)).continuous
/-- Ambient weak-* continuous affine transformation on `WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ)` induced by
pushing functionals forward along `holeFill i`. -/
noncomputable def holeFillWeakDual (i : ℕ+) :
    WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ) →ᵃ[ℝ] WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ) :=
  ({ toFun := fun φ ↦ StrongDual.toWeakDual ((WeakDual.toStrongDual φ).comp (holeFillCompCLM i))
     map_add' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [holeFillCompCLM]
     map_smul' := fun _ _ ↦ DFunLike.ext _ _ fun _ ↦ by simp [holeFillCompCLM] } :
    WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ) →ₗ[ℝ] WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ)).toAffineMap
/-- Pointwise evaluation formula for `holeFillWeakDual`. -/
@[simp, grind =] theorem holeFillWeakDual_apply_apply (i : ℕ+) (φ : WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ))
    (f : ℓ^∞(Finset ℕ+, ℝ)) :
    holeFillWeakDual i φ f = φ (lp.compRightInfty (holeFill i) f) := by
  simp [holeFillWeakDual, holeFillCompCLM]
/-- On `lp.DiscreteMean.toWeakDual`, `holeFillWeakDual i` acts via `lp.DiscreteMean.map`. -/
@[simp, grind =] theorem holeFillWeakDual_toWeakDual (i : ℕ+) (m : lp.DiscreteMean (Finset ℕ+)) :
    holeFillWeakDual i m.toWeakDual = (m.map (holeFill i)).toWeakDual :=
  DFunLike.ext _ _ fun f ↦ by
    rw [holeFillWeakDual_apply_apply, lp.DiscreteMean.toWeakDual_apply,
      lp.DiscreteMean.toWeakDual_apply, lp.DiscreteMean.map_apply]
/-- Intended-domain non-vacuity of the face-map fixed-point theorem on
`WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ)` with `K = Set.range lp.DiscreteMean.toWeakDual` and
`s = holeFillWeakDual`: all hypotheses hold simultaneously and yield a common fixed point in `K`,
whereas `s 1` and `s 2` do not commute on `K` (`∅` maps to `{1, 2}` vs `{1, 3}`). -/
theorem faceMaps_noncommuting_nonvacuity :
    let K : Set (WeakDual ℝ ℓ^∞(Finset ℕ+, ℝ)) := Set.range lp.DiscreteMean.toWeakDual
    K.Nonempty ∧ IsCompact K ∧ Convex ℝ K ∧
      (∀ i : ℕ+, Continuous (holeFillWeakDual i)) ∧ (∀ i : ℕ+, MapsTo (holeFillWeakDual i) K K) ∧
      (∀ ⦃i j : ℕ+⦄, i ≤ j → (holeFillWeakDual j).comp (holeFillWeakDual i) =
        (holeFillWeakDual i).comp (holeFillWeakDual (j + 1))) ∧
      holeFillWeakDual 1 (holeFillWeakDual 2 (lp.DiscreteMean.eval ∅).toWeakDual) =
        (lp.DiscreteMean.eval {1, 2}).toWeakDual ∧
      holeFillWeakDual 2 (holeFillWeakDual 1 (lp.DiscreteMean.eval ∅).toWeakDual) =
        (lp.DiscreteMean.eval {1, 3}).toWeakDual ∧
      (∃ φ₀ ∈ K, holeFillWeakDual 1 (holeFillWeakDual 2 φ₀) ≠
        holeFillWeakDual 2 (holeFillWeakDual 1 φ₀)) ∧
      (∃ φ ∈ K, ∀ i : ℕ+, holeFillWeakDual i φ = φ) := by
  intro K
  have hKne : K.Nonempty := ⟨(lp.DiscreteMean.eval ∅).toWeakDual, lp.DiscreteMean.eval ∅, rfl⟩
  have hKcomp : IsCompact K := lp.DiscreteMean.isCompact_range_toWeakDual
  have hKconv : Convex ℝ K := fun φ₁ hφ₁ φ₂ hφ₂ a b ha hb hab ↦ by
    rw [lp.DiscreteMean.mem_range_toWeakDual_iff] at hφ₁ hφ₂ ⊢
    refine ⟨fun f hf ↦ add_nonneg (mul_nonneg ha (hφ₁.1 f hf)) (mul_nonneg hb (hφ₂.1 f hf)), ?_⟩
    change a * φ₁ 1 + b * φ₂ 1 = 1; rw [hφ₁.2, hφ₂.2, mul_one, mul_one, hab]
  have hcont : ∀ i : ℕ+, Continuous (holeFillWeakDual i) := fun i ↦
    WeakBilin.continuous_of_continuous_eval (B := topDualPairing ℝ ℓ^∞(Finset ℕ+, ℝ)) fun f ↦
      (funext fun φ ↦ holeFillWeakDual_apply_apply i φ f) ▸
        WeakDual.eval_continuous (lp.compRightInfty (holeFill i) f)
  have hmaps : ∀ i : ℕ+, MapsTo (holeFillWeakDual i) K K := fun i _ ⟨m, hm⟩ ↦
    hm ▸ ⟨m.map (holeFill i), (holeFillWeakDual_toWeakDual i m).symm⟩
  have hrel : ∀ ⦃i j : ℕ+⦄, i ≤ j → (holeFillWeakDual j).comp (holeFillWeakDual i) =
      (holeFillWeakDual i).comp (holeFillWeakDual (j + 1)) := fun i j hij ↦ by
    ext φ : 1; refine DFunLike.ext _ _ fun f ↦ ?_
    simp only [AffineMap.comp_apply, holeFillWeakDual_apply_apply]; congr 1
    exact lp.ext (funext fun E ↦ by
      simp only [lp.compRightInfty_apply]
      exact congrArg (fun S ↦ f S) (satisfiesFaceRelations_holeFill.comp_eq hij E))
  have heval12 : holeFillWeakDual 1 (holeFillWeakDual 2 (lp.DiscreteMean.eval ∅).toWeakDual) =
      (lp.DiscreteMean.eval {1, 2}).toWeakDual := by
    rw [holeFillWeakDual_toWeakDual, lp.DiscreteMean.map_eval, holeFill_apply,
      show nthHole 2 (∅ : Finset ℕ+) = 2 from nthHole_eq_iff.mpr ⟨notMem_empty 2, by decide⟩,
      holeFillWeakDual_toWeakDual, lp.DiscreteMean.map_eval, holeFill_apply,
      show nthHole 1 (insert 2 ∅ : Finset ℕ+) = 1 from nthHole_eq_iff.mpr ⟨by decide, by decide⟩]
    rfl
  have heval21 : holeFillWeakDual 2 (holeFillWeakDual 1 (lp.DiscreteMean.eval ∅).toWeakDual) =
      (lp.DiscreteMean.eval {1, 3}).toWeakDual := by
    rw [holeFillWeakDual_toWeakDual, lp.DiscreteMean.map_eval, holeFill_apply,
      show nthHole 1 (∅ : Finset ℕ+) = 1 from nthHole_eq_iff.mpr ⟨notMem_empty 1, by decide⟩,
      holeFillWeakDual_toWeakDual, lp.DiscreteMean.map_eval, holeFill_apply,
      show nthHole 2 (insert 1 ∅ : Finset ℕ+) = 3 from nthHole_eq_iff.mpr ⟨by decide, by decide⟩]
    congr 2; decide
  have hnoncomm : ∃ φ₀ ∈ K, holeFillWeakDual 1 (holeFillWeakDual 2 φ₀) ≠
      holeFillWeakDual 2 (holeFillWeakDual 1 φ₀) :=
    ⟨(lp.DiscreteMean.eval ∅).toWeakDual, ⟨lp.DiscreteMean.eval ∅, rfl⟩, fun heq ↦ by
      have hval := DFunLike.congr_fun (heval12.symm.trans (heq.trans heval21))
        (lp.DiscreteMean.indicatorInfty {{1, 2}})
      simp only [lp.DiscreteMean.toWeakDual_apply, lp.DiscreteMean.eval_apply,
        lp.DiscreteMean.indicatorInfty_apply] at hval
      simp [show ({1, 3} : Finset ℕ+) ≠ {1, 2} by decide] at hval⟩
  exact ⟨hKne, hKcomp, hKconv, hcont, hmaps, hrel, heval12, heval21, hnoncomm,
    exists_common_fixedPoint_faceMaps_ambientAffine hKne hKcomp hKconv hcont hmaps hrel⟩

/-! ## Finite-`n` Sharpness and Non-Amenability of Truncated Facial Submonoids -/
/-- Finite-`n` sharpness of the face-map fixed-point theorem: for every `n ≥ 2` and every convex
subset `K ⊆ V` containing `x ≠ y`, setting `s i = const x` for `i.1 + 1 < n` and `s ⟨n - 1, _⟩ =
const y` satisfies the truncated face relations `s j ∘ s i = s i ∘ s ⟨j.1 + 1, hj⟩` (`i ≤ j`,
`j.1 + 1 < n`) without any common fixed point. -/
theorem exists_fixedPointFree_truncated_faceMaps {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] {K : Set V} (hKconv : Convex ℝ K) {n : ℕ} (hn : 2 ≤ n) {x y : K}
    (hxy : x ≠ y) :
    ∃ s : Fin n → K → K,
      (∀ i : Fin n, Continuous (s i)) ∧ (∀ i : Fin n, Semigroup.IsConvexCombMap hKconv (s i)) ∧
      (∀ i : Fin n, i.1 + 1 < n → s i = Function.const K x) ∧
      s ⟨n - 1, Nat.sub_one_lt_of_le (by omega) le_rfl⟩ = Function.const K y ∧
      (∀ ⦃i j : Fin n⦄ (hj : j.1 + 1 < n), i ≤ j → s j ∘ s i = s i ∘ s ⟨j.1 + 1, hj⟩) ∧
      ¬ ∃ z : K, ∀ i : Fin n, s i z = z := by
  let s : Fin n → K → K := fun i ↦ if i.1 + 1 < n then Function.const K x else Function.const K y
  refine ⟨s, fun i ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_, ?_, fun i j hj hij ↦ ?_, ?_⟩
  · dsimp only [s]; split_ifs <;> exact continuous_const
  · refine Semigroup.isConvexCombMap_iff.mpr fun u v a b _ _ hab ↦ ?_
    dsimp only [s]; split_ifs <;> simp only [Function.const_apply, ← add_smul, hab, one_smul]
  · exact ite_eq_left_iff.mpr fun h ↦ absurd hi h
  · exact ite_eq_right_iff.mpr fun h ↦ by dsimp only at h; omega
  · have hi : i.1 + 1 < n := Nat.lt_of_le_of_lt (Nat.add_le_add_right hij 1) hj
    funext z; dsimp only [s, Function.comp_apply]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h, ite_eq_left_iff.mpr fun h ↦ absurd hi h]; rfl
  · rintro ⟨z, hz⟩
    have h0 := hz ⟨0, by omega⟩; have h1 := hz ⟨n - 1, Nat.sub_one_lt_of_le (by omega) le_rfl⟩
    dsimp only [s] at h0 h1; rw [ite_eq_left_iff.mpr fun _ ↦ by omega] at h0
    rw [ite_eq_right_iff.mpr fun _ ↦ by omega] at h1; exact hxy (h0.trans h1.symm)
/-- For every `n ≥ 2`, the truncated facial monoid `FacialTruncMonoid n` is not left-amenable. -/
theorem not_isLeftAmenable_facialTruncMonoid {n : ℕ} (hn : 2 ≤ n) :
    ¬ Semigroup.IsLeftAmenable (FacialTruncMonoid n) := by
  intro hAmen
  let K : Set ℝ := Set.Icc 0 1; have hKconv : Convex ℝ K := convex_Icc 0 1
  have hKne : K.Nonempty := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨s, hcont, haff, -, -, hrel, hnofix⟩ := exists_fixedPointFree_truncated_faceMaps hKconv hn
    (x := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩) (y := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩)
    (fun h ↦ zero_ne_one (congrArg Subtype.val h))
  let hom : FacialTruncMonoid n →* Function.End K := facialTruncLift (M := Function.End K) s hrel
  have hgen : ∀ i : Fin n, (hom (facialTruncGen i) : K → K) = s i :=
    facialTruncLift_facialTruncGen (M := Function.End K) s hrel
  have hact := isConvexCombAction_of_presentedHom hKconv hcont haff hom
    fun i ↦ by rw [← facialTruncGen_def]; exact hgen i
  obtain ⟨z, hz⟩ := Monoid.exists_fixedPoint_convexCombAction hAmen hKne isCompact_Icc hKconv hact
  exact hnofix ⟨z, fun i ↦ by rw [← hgen i]; exact hz (facialTruncGen i)⟩
/-- For `n ≥ 2`, the submonoid `facialSubmonoid n ≤ FacialMonoid` is not left-amenable. -/
theorem not_isLeftAmenable_facialSubmonoid {n : ℕ} (hn : 2 ≤ n) :
    ¬ Semigroup.IsLeftAmenable (facialSubmonoid n) := fun h ↦
  not_isLeftAmenable_facialTruncMonoid hn
    ((Semigroup.IsLeftAmenable.congr (facialTruncMulEquivSubmonoid n)).mpr h)

/-! ## Amenability of `FacialMonoidᵐᵒᵖ` and Klawe's Følner Obstruction -/
/-- Global fixed points of `FacialMonoidᵐᵒᵖ` coincide with fixed points of `op (facialGen 1)`. -/
theorem fixedPoints_facialMonoid_op_eq {α : Type*} [MulAction FacialMonoidᵐᵒᵖ α] :
    {p : α | ∀ m : FacialMonoidᵐᵒᵖ, m • p = p} =
      {p : α | MulOpposite.op (facialGen 1) • p = p} := by
  ext p; exact ⟨fun h ↦ h (MulOpposite.op (facialGen 1)), fun hp m ↦ by
    simpa only [MulOpposite.op_unop] using smul_op_eq_of_facialGen_one hp m.unop⟩
/-- The opposite monoid `FacialMonoidᵐᵒᵖ` is left-amenable. -/
theorem isLeftAmenable_facialMonoid_op : Semigroup.IsLeftAmenable FacialMonoidᵐᵒᵖ := by
  refine Monoid.isLeftAmenable_iff_forall_convexCombAction_fixedPoint.mpr
    fun V _ _ _ _ _ _ K hKne hKcomp hKconv act hact ↦ ?_
  obtain ⟨p, hp⟩ := Semigroup.exists_fixedPoint_isConvexCombMap hKne hKcomp hKconv
    (hact.toSemigroup.continuous (MulOpposite.op (facialGen 1)))
    (hact.toSemigroup.isConvexCombMap (MulOpposite.op (facialGen 1)))
  have hpow : ∀ n : ℕ, act (MulOpposite.op (facialGen 1 ^ n)) p = p := fun n ↦ by
    induction n with
    | zero => simpa using hact.one_apply p
    | succ n ihn => rw [pow_succ', MulOpposite.op_mul, hact.toSemigroup.map_mul, hp, ihn]
  have hgen : ∀ i : ℕ+, act (MulOpposite.op (facialGen i)) p = p := fun i ↦ by
    calc act (MulOpposite.op (facialGen i)) p
        = act (MulOpposite.op (facialGen 1 ^ ((i : ℕ) - 1) * facialGen i)) p := by
          rw [MulOpposite.op_mul, hact.toSemigroup.map_mul, hpow]
      _ = p := by rw [facialGen_one_pow_pred_mul, hpow]
  refine ⟨p, fun m ↦ ?_⟩
  have hm : act (MulOpposite.op m.unop) p = p := by
    refine PresentedMonoid.inductionOn m.unop fun w ↦ ?_
    induction w using FreeMonoid.inductionOn' with
    | one => simpa using hact.one_apply p
    | of_mul i u ih =>
      rw [map_mul, ← facialGen_eq_mk_of, MulOpposite.op_mul, hact.toSemigroup.map_mul, hgen, ih]
  simpa only [MulOpposite.op_unop] using hm
/-- Existence of a left-invariant discrete mean on `FacialMonoidᵐᵒᵖ`. -/
theorem exists_leftInvariantMean_facialMonoid_op :
    ∃ m : lp.DiscreteMean FacialMonoidᵐᵒᵖ, Semigroup.IsLeftInvariantMean m :=
  (Semigroup.isLeftAmenable_iff (S := FacialMonoidᵐᵒᵖ)).mp isLeftAmenable_facialMonoid_op
/-- Frey's one-sided Følner property for `FacialMonoid`: for every finite subset
`S₀ : Finset FacialMonoid` and every `ε > 0`, there exists a finite nonempty subset
`A : Finset FacialMonoid` such that `|(s A) \ A| < ε |A|` for all `s ∈ S₀`. -/
theorem facialMonoid_folner_left_almost_invariant (S₀ : Finset FacialMonoid) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ A : Finset FacialMonoid, A.Nonempty ∧
      ∀ s ∈ S₀, ((A.image (s * ·) \ A).card : ℝ) < ε * (A.card : ℝ) :=
  isLeftAmenable_facialMonoid.exists_finset_card_image_sdiff_lt S₀ hε
/-- Klawe's Følner obstruction: `|A| / 5 ≤ |A \ s_1 A|` or `|A| / 5 ≤ |A \ s_2 A|`. -/
theorem facialMonoid_folner_obstruction (A : Finset FacialMonoid) :
    (A.card : ℝ) / 5 ≤ ((A \ A.image (facialGen 1 * ·)).card : ℝ) ∨
      (A.card : ℝ) / 5 ≤ ((A \ A.image (facialGen 2 * ·)).card : ℝ) :=
  Semigroup.klawe_div_five_le_or (fun h ↦ absurd (facialGen_injective h) (by decide))
    (facialGen_mul_facialGen le_rfl) A
/-- Symmetric-difference Følner obstruction for `FacialMonoid`. -/
theorem facialMonoid_folner_symmDiff_obstruction (A : Finset FacialMonoid) :
    (A.card : ℝ) / 5 ≤ ((symmDiff (A.image (facialGen 1 * ·)) A).card : ℝ) ∨
      (A.card : ℝ) / 5 ≤ ((symmDiff (A.image (facialGen 2 * ·)) A).card : ℝ) :=
  Semigroup.klawe_div_five_le_symmDiff_or (fun h ↦ absurd (facialGen_injective h) (by decide))
    (facialGen_mul_facialGen le_rfl) A

/-! ## Right Semidirect Product `S ltimes T` and Embedding of Thompson's Monoid `F_+` -/
/-- Index shift `n ↦ n` (`n ≤ i`), `n ↦ n + 1` (`n > i`) dual to the right `FacialMonoid`-action. -/
def facialRightShiftIdx (i n : ℕ+) : ℕ+ := if n ≤ i then n else n + 1
/-- Unapplied definitional equation for `facialRightShiftIdx`. -/
theorem facialRightShiftIdx_def (i : ℕ+) :
    facialRightShiftIdx i = fun n : ℕ+ ↦ if n ≤ i then n else n + 1 := by rfl
/-- Evaluation of `facialRightShiftIdx i n` for `n ≤ i`. -/
@[simp, grind =] theorem facialRightShiftIdx_of_le {i n : ℕ+} (h : n ≤ i) :
    facialRightShiftIdx i n = n := ite_eq_left_iff.mpr fun hn ↦ absurd h hn
/-- Evaluation of `facialRightShiftIdx i n` for `i < n`. -/
@[simp, grind =] theorem facialRightShiftIdx_of_gt {i n : ℕ+} (h : i < n) :
    facialRightShiftIdx i n = n + 1 := ite_eq_right_iff.mpr fun hn ↦ absurd hn (not_le.mpr h)
/-- `facialRightShiftIdx i` is injective on `ℕ+`. -/
theorem facialRightShiftIdx_injective (i : ℕ+) : Function.Injective (facialRightShiftIdx i) := by
  intro a b hab; dsimp only [facialRightShiftIdx] at hab; split_ifs at hab with ha hb hb
  · exact hab
  · exact absurd hab (lt_of_le_of_lt ha (lt_trans (not_le.mp hb) (PNat.lt_add_right b 1))).ne
  · exact absurd hab (lt_of_le_of_lt hb (lt_trans (not_le.mp ha) (PNat.lt_add_right a 1))).ne'
  · exact PNat.eq (Nat.succ.inj (congrArg PNat.val hab))
/-- Coface relation for `facialRightShiftIdx` whenever `1 ≤ i ≤ j`. -/
theorem facialRightShiftIdx_comp {i j : ℕ+} (hij : i ≤ j) :
    facialRightShiftIdx i ∘ facialRightShiftIdx j =
      facialRightShiftIdx (j + 1) ∘ facialRightShiftIdx i := by
  funext k; dsimp only [Function.comp_apply]
  by_cases hki : k ≤ i
  · have hkj : k ≤ j := le_trans hki hij
    simp only [facialRightShiftIdx_of_le hkj, facialRightShiftIdx_of_le hki,
      facialRightShiftIdx_of_le (le_trans hkj (le_of_lt (PNat.lt_add_right j 1)))]
  · have hik : i < k := not_le.mp hki
    by_cases hkj : k ≤ j
    · have hkj1 : k + 1 ≤ j + 1 := (PNat.coe_le_coe (k + 1) (j + 1)).mp
        (by simp only [PNat.add_coe, PNat.val_ofNat]; exact Nat.succ_le_succ hkj)
      simp only [facialRightShiftIdx_of_le hkj, facialRightShiftIdx_of_gt hik,
        facialRightShiftIdx_of_le hkj1]
    · have hjk : j < k := not_le.mp hkj
      have hjk1 : j + 1 < k + 1 := (PNat.coe_lt_coe (j + 1) (k + 1)).mp
        (by simp only [PNat.add_coe, PNat.val_ofNat]; exact Nat.succ_lt_succ hjk)
      simp only [facialRightShiftIdx_of_gt hjk,
        facialRightShiftIdx_of_gt (lt_trans hik (PNat.lt_add_right k 1)),
        facialRightShiftIdx_of_gt hik, facialRightShiftIdx_of_gt hjk1]
private noncomputable def facialRightGenEnd {A : Type*} [AddCommMonoid A] (i : ℕ+) :
    Monoid.End (Multiplicative (ℕ+ →₀ A)) :=
  (Finsupp.mapDomain.addMonoidHom (facialRightShiftIdx i) : (ℕ+ →₀ A) →+ (ℕ+ →₀ A)).toMultiplicative
private theorem monoidEnd_mul_apply {M : Type*} [Monoid M] (f g : Monoid.End M) (x : M) :
    (f * g) x = f (g x) := rfl
private theorem facialRightGenEnd_rel {A : Type*} [AddCommMonoid A] {i j : ℕ+} (hij : i ≤ j) :
    MulOpposite.op (facialRightGenEnd (A := A) j) * MulOpposite.op (facialRightGenEnd i) =
      MulOpposite.op (facialRightGenEnd i) * MulOpposite.op (facialRightGenEnd (j + 1)) := by
  rw [← MulOpposite.op_mul, ← MulOpposite.op_mul]; congr 1; refine MonoidHom.ext fun t ↦ ?_
  change Multiplicative.ofAdd (((Finsupp.mapDomain.addMonoidHom (facialRightShiftIdx i)).comp
      (Finsupp.mapDomain.addMonoidHom (facialRightShiftIdx j))) (Multiplicative.toAdd t)) =
    Multiplicative.ofAdd (((Finsupp.mapDomain.addMonoidHom (facialRightShiftIdx (j + 1))).comp
      (Finsupp.mapDomain.addMonoidHom (facialRightShiftIdx i))) (Multiplicative.toAdd t))
  rw [← Finsupp.mapDomain.addMonoidHom_comp, ← Finsupp.mapDomain.addMonoidHom_comp,
    facialRightShiftIdx_comp hij]
/-- Right action `FacialMonoidᵐᵒᵖ →* Monoid.End (Multiplicative (ℕ+ →₀ A))`. -/
noncomputable def facialRightAction {A : Type*} [AddCommMonoid A] :
    FacialMonoidᵐᵒᵖ →* Monoid.End (Multiplicative (ℕ+ →₀ A)) where
  toFun x := (facialLift (fun i ↦ MulOpposite.op (facialRightGenEnd (A := A) i))
    (fun _ _ hij ↦ facialRightGenEnd_rel hij) x.unop).unop
  map_one' := by simp
  map_mul' x y := by simp [MulOpposite.unop_mul]
/-- Right action `FacialMonoidᵐᵒᵖ →* Monoid.End (Multiplicative (ℕ+ →₀ ℕ))` on `ℕ[ℕ+]`. -/
noncomputable abbrev facialRightActionNat :
    FacialMonoidᵐᵒᵖ →* Monoid.End (Multiplicative (ℕ+ →₀ ℕ)) := facialRightAction
/-- Right action `FacialMonoidᵐᵒᵖ →* Monoid.End (Multiplicative (ℕ+ →₀ ℤ))` on `ℤ[ℕ+]`. -/
noncomputable abbrev facialRightActionInt :
    FacialMonoidᵐᵒᵖ →* Monoid.End (Multiplicative (ℕ+ →₀ ℤ)) := facialRightAction
/-- Action of `MulOpposite.op (facialGen i)` via `Finsupp.mapDomain (facialRightShiftIdx i)`. -/
theorem facialRightAction_op_facialGen_ofAdd {A : Type*} [AddCommMonoid A] (i : ℕ+) (t : ℕ+ →₀ A) :
    facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd t) =
      Multiplicative.ofAdd (Finsupp.mapDomain (facialRightShiftIdx i) t) := by
  change (facialLift (fun k ↦ MulOpposite.op (facialRightGenEnd (A := A) k))
    (fun _ _ hij ↦ facialRightGenEnd_rel hij) (facialGen i)).unop (Multiplicative.ofAdd t) = _
  rw [facialLift_facialGen]; rfl
/-- Action of `MulOpposite.op (facialGen i)` on `Finsupp.single`. -/
@[simp, grind =] theorem facialRightAction_op_facialGen_single {A : Type*} [AddCommMonoid A]
    (i k : ℕ+) (a : A) :
    facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd (Finsupp.single k a)) =
      Multiplicative.ofAdd (Finsupp.single (facialRightShiftIdx i k) a) := by
  rw [facialRightAction_op_facialGen_ofAdd, Finsupp.mapDomain_single]
/-- Coordinate evaluation `(t^{s_i})_n = t_n` for `n ≤ i`. -/
@[simp, grind =] theorem facialRightAction_op_facialGen_toAdd_of_le {A : Type*} [AddCommMonoid A]
    {i n : ℕ+} (h : n ≤ i) (t : ℕ+ →₀ A) :
    (facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd t)).toAdd n = t n := by
  rw [facialRightAction_op_facialGen_ofAdd, toAdd_ofAdd]
  conv_lhs => rw [← facialRightShiftIdx_of_le h]
  exact Finsupp.mapDomain_apply_of_injective (facialRightShiftIdx_injective i) t n
/-- Coordinate evaluation `(t^{s_i})_{i + 1} = 0`. -/
@[simp, grind =] theorem facialRightAction_op_facialGen_toAdd_add_one {A : Type*} [AddCommMonoid A]
    (i : ℕ+) (t : ℕ+ →₀ A) :
    (facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd t)).toAdd (i + 1) =
      0 := by
  rw [facialRightAction_op_facialGen_ofAdd, toAdd_ofAdd]
  refine Finsupp.mapDomain_of_notMem_range t _ fun ⟨k, hk⟩ ↦ ?_
  by_cases hki : k ≤ i
  · rw [facialRightShiftIdx_of_le hki] at hk
    exact (lt_of_le_of_lt hki (PNat.lt_add_right i 1)).ne hk
  · rw [facialRightShiftIdx_of_gt (not_le.mp hki)] at hk
    have hik : (i : ℕ) < (k : ℕ) := not_le.mp hki
    have hkeq := congrArg PNat.val hk; simp only [PNat.add_coe, PNat.val_ofNat] at hkeq; omega
/-- Coordinate evaluation `(t^{s_i})_{m + 1} = t_m` for `i < m` (equivalently `m + 1 ≥ i + 2`). -/
@[simp, grind =] theorem facialRightAction_op_facialGen_toAdd_add_one_of_gt {A : Type*}
    [AddCommMonoid A] {i m : ℕ+} (h : i < m) (t : ℕ+ →₀ A) :
    (facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd t)).toAdd (m + 1) =
      t m := by
  rw [facialRightAction_op_facialGen_ofAdd, toAdd_ofAdd]
  conv_lhs => rw [← facialRightShiftIdx_of_gt h]
  exact Finsupp.mapDomain_apply_of_injective (facialRightShiftIdx_injective i) t m
/-- Piecewise coordinate formula `(t^{s_i})_n` for `n ≤ i`, `n = i + 1`, and `n ≥ i + 2`. -/
theorem facialRightAction_op_facialGen_toAdd_piecewise {A : Type*} [AddCommMonoid A] (i n : ℕ+)
    (t : ℕ+ →₀ A) :
    (facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd t)).toAdd n =
      if h : n ≤ i then t n
      else if n = i + 1 then 0
      else t ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (lt_of_le_of_lt i.pos (not_le.mp h))⟩ := by
  split_ifs with hle heq
  · exact facialRightAction_op_facialGen_toAdd_of_le hle t
  · subst heq; exact facialRightAction_op_facialGen_toAdd_add_one i t
  · let m : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (lt_of_le_of_lt i.pos (not_le.mp hle))⟩
    have hm_val : (m : ℕ) = (n : ℕ) - 1 := rfl
    have h1 : (i : ℕ) < (n : ℕ) := not_le.mp hle
    have h2 : (n : ℕ) ≠ (i : ℕ) + 1 := fun hc ↦ heq (PNat.eq hc)
    have hm1 : m + 1 = n := PNat.eq (by simp only [PNat.add_coe, PNat.val_ofNat, hm_val]; omega)
    change (facialRightAction (MulOpposite.op (facialGen i)) (Multiplicative.ofAdd t)).toAdd n = t m
    rw [← hm1, facialRightAction_op_facialGen_toAdd_add_one_of_gt
      ((PNat.coe_lt_coe i m).mp (by rw [hm_val]; omega)) t]
/-- Left amenability of `S ltimes T` (`T = Multiplicative (ℕ+ →₀ A)`). -/
theorem isLeftAmenable_facialSemidirect {A : Type*} [AddCommMonoid A] :
    Semigroup.IsLeftAmenable (Monoid.SemidirectRight (facialRightAction (A := A))) :=
  Monoid.isLeftAmenable_semidirectRight _ isLeftAmenable_facialMonoid
    Monoid.isLeftAmenable_of_commMonoid
/-- The right semidirect product `S ltimes ℕ[ℕ+]` is left-amenable. -/
theorem isLeftAmenable_facialSemidirectNat :
    Semigroup.IsLeftAmenable (Monoid.SemidirectRight facialRightActionNat) :=
  isLeftAmenable_facialSemidirect
/-- The right semidirect product `S ltimes ℤ[ℕ+]` is left-amenable. -/
theorem isLeftAmenable_facialSemidirectInt :
    Semigroup.IsLeftAmenable (Monoid.SemidirectRight facialRightActionInt) :=
  isLeftAmenable_facialSemidirect

/-! ### Thompson's Positive Monoid `F_+` and Lift Embedding into `S ltimes T` -/
/-- Defining relation `g_j g_i = g_i g_{j+1}` (`1 ≤ i < j`) of Thompson's positive monoid `F_+`. -/
def thompsonPosRel (l r : FreeMonoid ℕ+) : Prop :=
  ∃ i j : ℕ+, i < j ∧ l = FreeMonoid.of j * FreeMonoid.of i ∧
    r = FreeMonoid.of i * FreeMonoid.of (j + 1)
/-- Unapplied definitional equation for `thompsonPosRel`. -/
theorem thompsonPosRel_def (l r : FreeMonoid ℕ+) :
    thompsonPosRel l r = (∃ i j : ℕ+, i < j ∧ l = FreeMonoid.of j * FreeMonoid.of i ∧
      r = FreeMonoid.of i * FreeMonoid.of (j + 1)) := by rfl
/-- Characterization of `thompsonPosRel`. -/
@[simp, grind =] theorem thompsonPosRel_iff {l r : FreeMonoid ℕ+} :
    thompsonPosRel l r ↔ ∃ i j : ℕ+, i < j ∧ l = FreeMonoid.of j * FreeMonoid.of i ∧
      r = FreeMonoid.of i * FreeMonoid.of (j + 1) := by rfl
/-- Thompson's positive monoid `F_+ = ⟨g_i (i ∈ ℕ+) | g_j g_i = g_i g_{j+1} ∀ 1 ≤ i < j⟩`. -/
abbrev ThompsonPosMonoid : Type := PresentedMonoid thompsonPosRel
/-- Canonical `i`-th generator `g_i` of `ThompsonPosMonoid`. -/
def thompsonPosGen (i : ℕ+) : ThompsonPosMonoid := PresentedMonoid.of thompsonPosRel i
/-- Unapplied definitional equation for `thompsonPosGen`. -/
theorem thompsonPosGen_def : thompsonPosGen = PresentedMonoid.of thompsonPosRel := by rfl
/-- Expression of `thompsonPosGen i` via `PresentedMonoid.mk`. -/
theorem thompsonPosGen_eq_mk_of (i : ℕ+) :
    thompsonPosGen i = PresentedMonoid.mk thompsonPosRel (FreeMonoid.of i) := by rfl
/-- Defining relation `g_j g_i = g_i g_{j+1}` (`1 ≤ i < j`) in `ThompsonPosMonoid`. -/
theorem thompsonPosGen_mul_thompsonPosGen {i j : ℕ+} (hij : i < j) :
    thompsonPosGen j * thompsonPosGen i = thompsonPosGen i * thompsonPosGen (j + 1) := by
  simpa only [thompsonPosGen_eq_mk_of, ← map_mul] using
    PresentedMonoid.mk_eq_mk_of_rel ⟨i, j, hij, rfl, rfl⟩
/-- Extensionality of monoid homomorphisms out of `ThompsonPosMonoid`. -/
@[scoped ext] theorem thompsonPosMonoid_hom_ext {M : Type*} [Monoid M]
    {φ ψ : ThompsonPosMonoid →* M}
    (h : ∀ i : ℕ+, φ (thompsonPosGen i) = ψ (thompsonPosGen i)) : φ = ψ :=
  PresentedMonoid.ext thompsonPosRel h
private theorem lift_eq_of_thompsonPosRel {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i < j → f j * f i = f i * f (j + 1)) :
    ∀ l r : FreeMonoid ℕ+, thompsonPosRel l r → FreeMonoid.lift f l = FreeMonoid.lift f r := by
  rintro _ _ ⟨i, j, hij, rfl, rfl⟩; simp only [map_mul, FreeMonoid.lift_eval_of]; exact hf hij
/-- Universal lift out of `ThompsonPosMonoid` for `f j * f i = f i * f (j + 1)` (`i < j`). -/
def thompsonPosLift {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i < j → f j * f i = f i * f (j + 1)) : ThompsonPosMonoid →* M :=
  PresentedMonoid.lift f (lift_eq_of_thompsonPosRel f hf)
/-- Evaluation of `thompsonPosLift` on `thompsonPosGen`. -/
@[simp, grind =] theorem thompsonPosLift_thompsonPosGen {M : Type*} [Monoid M] (f : ℕ+ → M)
    (hf : ∀ ⦃i j : ℕ+⦄, i < j → f j * f i = f i * f (j + 1)) (i : ℕ+) :
    thompsonPosLift f hf (thompsonPosGen i) = f i := by rfl
/-- Canonical surjective quotient homomorphism `F_+ →* S` sending `g_i ↦ s_i`. -/
def thompsonPosToFacial : ThompsonPosMonoid →* FacialMonoid :=
  thompsonPosLift facialGen fun _ _ hij ↦ facialGen_mul_facialGen (le_of_lt hij)
/-- Unapplied definitional equation for `thompsonPosToFacial`. -/
theorem thompsonPosToFacial_def : thompsonPosToFacial =
    thompsonPosLift facialGen (fun _ _ hij ↦ facialGen_mul_facialGen (le_of_lt hij)) := by rfl
/-- Evaluation of `thompsonPosToFacial` on `thompsonPosGen i`. -/
@[simp, grind =] theorem thompsonPosToFacial_thompsonPosGen (i : ℕ+) :
    thompsonPosToFacial (thompsonPosGen i) = facialGen i := by rfl
/-- `thompsonPosToFacial : ThompsonPosMonoid →* FacialMonoid` is surjective. -/
theorem thompsonPosToFacial_surjective : Function.Surjective thompsonPosToFacial := by
  intro x; refine PresentedMonoid.inductionOn x fun w ↦ ?_
  induction w using FreeMonoid.inductionOn' with
  | one => exact ⟨1, map_one _⟩
  | of_mul i u ih =>
    obtain ⟨g, hg⟩ := ih; exact ⟨thompsonPosGen i * g,
      by rw [map_mul, thompsonPosToFacial_thompsonPosGen, hg, facialGen_eq_mk_of, ← map_mul]⟩
/-- Strict Thompson face relation for `(s_i, single i a)` in `Monoid.SemidirectRight`. -/
theorem facialSemidirect_gen_mul_gen {A : Type*} [AddCommMonoid A] (a : A) {i j : ℕ+}
    (hij : i < j) :
    (⟨facialGen j, Multiplicative.ofAdd (Finsupp.single j a)⟩ *
      ⟨facialGen i, Multiplicative.ofAdd (Finsupp.single i a)⟩ :
        Monoid.SemidirectRight (facialRightAction (A := A))) =
    ⟨facialGen i, Multiplicative.ofAdd (Finsupp.single i a)⟩ *
      ⟨facialGen (j + 1), Multiplicative.ofAdd (Finsupp.single (j + 1) a)⟩ := by
  rw [Monoid.SemidirectRight.mk_mul_mk, Monoid.SemidirectRight.mk_mul_mk]
  have hij1 : i ≤ j + 1 := le_trans (le_of_lt hij) (le_of_lt (PNat.lt_add_right j 1))
  rw [facialGen_mul_facialGen (le_of_lt hij), facialRightAction_op_facialGen_single,
    facialRightShiftIdx_of_gt hij, facialRightAction_op_facialGen_single,
    facialRightShiftIdx_of_le hij1, ← ofAdd_add, ← ofAdd_add,
    add_comm (Finsupp.single (j + 1) a)]
/-- Canonical homomorphism `F_+ →* S ltimes A[ℕ+]` sending `g_i ↦ ⟨s_i, ofAdd (single i 1)⟩`. -/
noncomputable def thompsonPosToSemidirect {A : Type*} [AddCommMonoidWithOne A] :
    ThompsonPosMonoid →* Monoid.SemidirectRight (facialRightAction (A := A)) :=
  thompsonPosLift (fun i ↦ ⟨facialGen i, Multiplicative.ofAdd (Finsupp.single i 1)⟩)
    fun _ _ hij ↦ facialSemidirect_gen_mul_gen 1 hij
/-- Unapplied definitional equation for `thompsonPosToSemidirect`. -/
theorem thompsonPosToSemidirect_def {A : Type*} [AddCommMonoidWithOne A] :
    thompsonPosToSemidirect (A := A) =
      thompsonPosLift (fun i ↦ ⟨facialGen i, Multiplicative.ofAdd (Finsupp.single i 1)⟩)
        (fun _ _ hij ↦ facialSemidirect_gen_mul_gen 1 hij) := by rfl
/-- Canonical homomorphism `F_+ →* S ltimes ℕ[ℕ+]` sending `g_i ↦ ⟨s_i, ofAdd (single i 1)⟩`. -/
noncomputable abbrev thompsonPosToSemidirectNat :
    ThompsonPosMonoid →* Monoid.SemidirectRight facialRightActionNat := thompsonPosToSemidirect
/-- Canonical homomorphism `F_+ →* S ltimes ℤ[ℕ+]` sending `g_i ↦ ⟨s_i, ofAdd (single i 1)⟩`. -/
noncomputable abbrev thompsonPosToSemidirectInt :
    ThompsonPosMonoid →* Monoid.SemidirectRight facialRightActionInt := thompsonPosToSemidirect
/-- Evaluation of `thompsonPosToSemidirect` on `thompsonPosGen i`. -/
@[simp, grind =] theorem thompsonPosToSemidirect_thompsonPosGen {A : Type*}
    [AddCommMonoidWithOne A] (i : ℕ+) :
    thompsonPosToSemidirect (A := A) (thompsonPosGen i) =
      ⟨facialGen i, Multiplicative.ofAdd (Finsupp.single i 1)⟩ := by rfl
/-- `thompsonPosToSemidirect` lifts `thompsonPosToFacial` along `Monoid.SemidirectRight.proj`. -/
@[simp, grind =] theorem proj_comp_thompsonPosToSemidirect {A : Type*} [AddCommMonoidWithOne A] :
    Monoid.SemidirectRight.proj.comp (thompsonPosToSemidirect (A := A)) = thompsonPosToFacial :=
  thompsonPosMonoid_hom_ext fun _ ↦ by simp
/-- `thompsonPosToSemidirectNat` lifts `thompsonPosToFacial` along `Monoid.SemidirectRight.proj`. -/
theorem proj_comp_thompsonPosToSemidirectNat :
    Monoid.SemidirectRight.proj.comp thompsonPosToSemidirectNat = thompsonPosToFacial :=
  proj_comp_thompsonPosToSemidirect
/-- `thompsonPosToSemidirectInt` lifts `thompsonPosToFacial` along `Monoid.SemidirectRight.proj`. -/
theorem proj_comp_thompsonPosToSemidirectInt :
    Monoid.SemidirectRight.proj.comp thompsonPosToSemidirectInt = thompsonPosToFacial :=
  proj_comp_thompsonPosToSemidirect
/-- Left coordinate of `thompsonPosToSemidirect g` equals `thompsonPosToFacial g`. -/
@[simp, grind =] theorem left_thompsonPosToSemidirect {A : Type*} [AddCommMonoidWithOne A]
    (g : ThompsonPosMonoid) :
    (thompsonPosToSemidirect (A := A) g).left = thompsonPosToFacial g := by
  simpa only [MonoidHom.comp_apply, Monoid.SemidirectRight.proj_apply] using
    DFunLike.congr_fun (proj_comp_thompsonPosToSemidirect (A := A)) g

/-! ### Ascending Normal Forms in `F_+` and Injectivity of the Semidirect Lift -/
private def thompsonPrefixProd (p : ℕ+ →₀ ℕ) (d : ℕ) : ThompsonPosMonoid :=
  ((List.range d).map fun k ↦ thompsonPosGen (Nat.succPNat k) ^ p (Nat.succPNat k)).prod
private theorem thompsonPrefixProd_zero (p : ℕ+ →₀ ℕ) : thompsonPrefixProd p 0 = 1 := rfl
private theorem thompsonPrefixProd_succ (p : ℕ+ →₀ ℕ) (d : ℕ) :
    thompsonPrefixProd p (d + 1) =
      thompsonPrefixProd p d * thompsonPosGen (Nat.succPNat d) ^ p (Nat.succPNat d) := by
  simp [thompsonPrefixProd, List.range_succ]
private theorem thompsonPrefixProd_eq_of_sup_le {p : ℕ+ →₀ ℕ} {d : ℕ}
    (hd : p.support.sup PNat.val ≤ d) :
    thompsonPrefixProd p d = thompsonPrefixProd p (p.support.sup PNat.val) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  induction r with
  | zero => simp
  | succ r ih =>
    have ha : p (Nat.succPNat (p.support.sup PNat.val + r)) = 0 := by
      by_contra hne; have hle := Finset.le_sup (f := PNat.val) (Finsupp.mem_support_iff.mpr hne)
      change p.support.sup PNat.val + r + 1 ≤ p.support.sup PNat.val at hle; omega
    rw [← Nat.add_assoc, thompsonPrefixProd_succ, ha, pow_zero, mul_one, ih (by omega)]
/-- Ascending normal-form product `g_1^{p_1} g_2^{p_2} ⋯ g_d^{p_d}` in `ThompsonPosMonoid`
associated to `p : ℕ+ →₀ ℕ` (with `d = max(supp p)`, or `1` when `p = 0`). -/
def thompsonAscProd (p : ℕ+ →₀ ℕ) : ThompsonPosMonoid :=
  thompsonPrefixProd p (p.support.sup PNat.val)
/-- Unapplied definitional equation for `thompsonAscProd`. -/
theorem thompsonAscProd_def (p : ℕ+ →₀ ℕ) : thompsonAscProd p =
    ((List.range (p.support.sup PNat.val)).map fun k ↦
      thompsonPosGen (Nat.succPNat k) ^ p (Nat.succPNat k)).prod := by rfl
/-- `thompsonAscProd 0 = 1`. -/
@[simp, grind =] theorem thompsonAscProd_zero : thompsonAscProd 0 = 1 := by
  simp [thompsonAscProd, thompsonPrefixProd]
/-- `thompsonAscProd (Finsupp.single i 1) = thompsonPosGen i`. -/
@[simp, grind =] theorem thompsonAscProd_single_one (i : ℕ+) :
    thompsonAscProd (Finsupp.single i 1) = thompsonPosGen i := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  rw [show i = Nat.succPNat m from PNat.eq hm]
  have hsup : (Finsupp.single (Nat.succPNat m) 1).support.sup PNat.val ≤ m + 1 := by
    rw [Finsupp.support_single _ one_ne_zero, Finset.sup_singleton]; rfl
  have hpref : thompsonPrefixProd (Finsupp.single (Nat.succPNat m) 1) m = 1 :=
    List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
      rw [Finsupp.single_eq_of_ne fun h ↦ (List.mem_range.mp hk).ne (Nat.succPNat_injective h),
        pow_zero]
  rw [thompsonAscProd, ← thompsonPrefixProd_eq_of_sup_le hsup, thompsonPrefixProd_succ, hpref,
    one_mul, Finsupp.single_eq_same, pow_one]
private theorem facialRightAction_fix_of_supp_le {A : Type*} [AddCommMonoid A] {a : ℕ+}
    {q : ℕ+ →₀ A} (hq : ∀ x ∈ q.support, x ≤ a) (m : ℕ) :
    facialRightAction (MulOpposite.op (facialGen a ^ m)) (Multiplicative.ofAdd q) =
      Multiplicative.ofAdd q := by
  have hzero_of_gt : ∀ z : ℕ+, a < z → q z = 0 := fun z hz ↦ by
    by_contra hne; exact not_le_of_gt hz (hq z (Finsupp.mem_support_iff.mpr hne))
  have hstep : facialRightAction (MulOpposite.op (facialGen a)) (Multiplicative.ofAdd q) =
      Multiplicative.ofAdd q := by
    apply Multiplicative.toAdd.injective; ext n
    rw [facialRightAction_op_facialGen_toAdd_piecewise, toAdd_ofAdd]; split_ifs with hna hn1
    · rfl
    · exact (hzero_of_gt n (not_le.mp hna)).symm
    · let k : ℕ+ := ⟨(n : ℕ) - 1, Nat.sub_pos_of_lt (lt_of_le_of_lt a.pos (not_le.mp hna))⟩
      have h1 : (a : ℕ) < (n : ℕ) := not_le.mp hna
      have h2 : (n : ℕ) ≠ (a : ℕ) + 1 := fun hc ↦ hn1 (PNat.eq hc)
      have hak : a < k := (PNat.coe_lt_coe a k).mp (by change (a : ℕ) < (n : ℕ) - 1; omega)
      exact (hzero_of_gt k hak).trans (hzero_of_gt n (not_le.mp hna)).symm
  induction m with
  | zero => simp
  | succ m ihm => rw [pow_succ', MulOpposite.op_mul, map_mul, monoidEnd_mul_apply, hstep, ihm]
private theorem thompsonPosToSemidirect_gen_pow {A : Type*} [AddCommMonoidWithOne A] (a : ℕ+)
    (m : ℕ) :
    thompsonPosToSemidirect (A := A) (thompsonPosGen a ^ m) =
      ⟨facialGen a ^ m, Multiplicative.ofAdd (Finsupp.single a (m : A))⟩ := by
  induction m with
  | zero => simp [Monoid.SemidirectRight.one_def]
  | succ m ih =>
    rw [pow_succ, map_mul, ih, thompsonPosToSemidirect_thompsonPosGen,
      Monoid.SemidirectRight.mk_mul_mk, ← pow_succ, facialRightAction_op_facialGen_single,
      facialRightShiftIdx_of_le le_rfl, ← ofAdd_add, ← Finsupp.single_add, Nat.cast_succ]
/-- Evaluation of `thompsonPosToSemidirect` on `thompsonAscProd p`. -/
theorem thompsonPosToSemidirect_thompsonAscProd {A : Type*} [AddCommMonoidWithOne A]
    (p : ℕ+ →₀ ℕ) :
    thompsonPosToSemidirect (A := A) (thompsonAscProd p) =
      ⟨thompsonPosToFacial (thompsonAscProd p),
        Multiplicative.ofAdd (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom A) p)⟩ := by
  let castHom : (ℕ+ →₀ ℕ) →+ (ℕ+ →₀ A) := Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom A)
  suffices h : ∀ (d : ℕ) (q : ℕ+ →₀ ℕ), (∀ x ∈ q.support, (x : ℕ) ≤ d) →
      thompsonPosToSemidirect (A := A) (thompsonPrefixProd q d) =
        ⟨thompsonPosToFacial (thompsonPrefixProd q d), Multiplicative.ofAdd (castHom q)⟩ by
    exact h (p.support.sup PNat.val) p fun x hx ↦ Finset.le_sup (f := PNat.val) hx
  intro d; induction d with
  | zero =>
    intro q hq
    have hq0 : q = 0 := by
      ext x; by_contra hne; exact Nat.not_le_of_gt x.pos (hq x (Finsupp.mem_support_iff.mpr hne))
    subst hq0; simp [thompsonPrefixProd_zero, Monoid.SemidirectRight.one_def]
  | succ d ih =>
    intro q hq
    let a : ℕ+ := Nat.succPNat d; let q' : ℕ+ →₀ ℕ := q.erase a
    have hq'_supp : ∀ x ∈ q'.support, (x : ℕ) ≤ d := fun x hx ↦ by
      have hqx0 : q' x ≠ 0 := Finsupp.mem_support_iff.mp hx
      have hne : x ≠ a := fun hxa ↦ hqx0 (by subst hxa; exact Finsupp.erase_same)
      have hle := hq x (Finsupp.mem_support_iff.mpr (by rwa [Finsupp.erase_ne hne] at hqx0))
      have hval_ne : (x : ℕ) ≠ d + 1 := fun hc ↦ hne (PNat.eq hc)
      omega
    have hpref_eq : thompsonPrefixProd q d = thompsonPrefixProd q' d := by
      unfold thompsonPrefixProd; congr 1; refine List.map_congr_left fun k hk ↦ ?_
      exact congrArg _ (Finsupp.erase_ne fun hc ↦
        (List.mem_range.mp hk).ne (Nat.succPNat_injective hc)).symm
    rw [thompsonPrefixProd_succ, hpref_eq, map_mul, map_mul, ih q' hq'_supp,
      thompsonPosToSemidirect_gen_pow, Monoid.SemidirectRight.mk_mul_mk,
      map_pow, thompsonPosToFacial_thompsonPosGen]; congr 1
    have hq'_le_a : ∀ x ∈ (castHom q').support, x ≤ a := fun x hx ↦ by
      have hne0 : q' x ≠ 0 := fun h0 ↦ Finsupp.mem_support_iff.mp hx (by simp [castHom, h0])
      exact (PNat.coe_le_coe x a).mp
        (Nat.le_succ_of_le (hq'_supp x (Finsupp.mem_support_iff.mpr hne0)))
    have hsing : Finsupp.single a (q a : A) = castHom (Finsupp.single a (q a)) := by simp [castHom]
    rw [facialRightAction_fix_of_supp_le hq'_le_a (q a), ← ofAdd_add, add_comm, hsing, ← map_add,
      Finsupp.single_add_erase]
/-- Evaluation of `thompsonPosToSemidirectNat` on `thompsonAscProd p`. -/
@[simp, grind =] theorem thompsonPosToSemidirectNat_thompsonAscProd (p : ℕ+ →₀ ℕ) :
    thompsonPosToSemidirectNat (thompsonAscProd p) =
      ⟨thompsonPosToFacial (thompsonAscProd p), Multiplicative.ofAdd p⟩ := by
  rw [thompsonPosToSemidirect_thompsonAscProd]; congr 2; ext x; simp
/-- Evaluation of `thompsonPosToSemidirectInt` on `thompsonAscProd p`. -/
@[simp, grind =] theorem thompsonPosToSemidirectInt_thompsonAscProd (p : ℕ+ →₀ ℕ) :
    thompsonPosToSemidirectInt (thompsonAscProd p) =
      ⟨thompsonPosToFacial (thompsonAscProd p),
        Multiplicative.ofAdd (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) p)⟩ :=
  thompsonPosToSemidirect_thompsonAscProd p
private def insertThompsonAsc (i : ℕ+) : List ℕ+ → List ℕ+
  | [] => [i]
  | a :: l => if i ≤ a then i :: a :: l else a :: insertThompsonAsc (i + 1) l
private theorem insertThompsonAsc_props (i : ℕ+) {l : List ℕ+} (hl : l.Pairwise (· ≤ ·)) :
    (insertThompsonAsc i l).Pairwise (· ≤ ·) ∧ (∀ z ∈ insertThompsonAsc i l, i ≤ z ∨ z ∈ l) ∧
    PresentedMonoid.mk thompsonPosRel (FreeMonoid.of i * FreeMonoid.ofList l) =
      PresentedMonoid.mk thompsonPosRel (FreeMonoid.ofList (insertThompsonAsc i l)) := by
  induction l generalizing i with
  | nil => simp [insertThompsonAsc]
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    simp only [insertThompsonAsc]; split_ifs with hia
    · exact ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ h ▸ hia)
        fun hzl ↦ le_trans hia (ha z hzl), hl⟩,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ Or.inl (h ▸ le_rfl)) Or.inr, rfl⟩
    · have hai : a < i := not_le.mp hia
      obtain ⟨hpw, hmem, heq⟩ := ih (i + 1) hl'
      refine ⟨List.pairwise_cons.mpr ⟨fun z hz ↦ (hmem z hz).elim
          (fun h ↦ le_trans (le_of_lt (lt_trans hai (PNat.lt_add_right i 1))) h) (ha z), hpw⟩,
        fun z hz ↦ (List.mem_cons.mp hz).elim (fun h ↦ Or.inr (List.mem_cons.mpr (Or.inl h)))
          fun hz' ↦ (hmem z hz').elim
            (fun h ↦ Or.inl (le_trans (le_of_lt (PNat.lt_add_right i 1)) h))
            (fun h ↦ Or.inr (List.mem_cons_of_mem a h)), ?_⟩
      calc PresentedMonoid.mk thompsonPosRel (FreeMonoid.of i * FreeMonoid.ofList (a :: l))
          = thompsonPosGen i * thompsonPosGen a *
              PresentedMonoid.mk thompsonPosRel (FreeMonoid.ofList l) := by
            rw [FreeMonoid.ofList_cons, map_mul, map_mul, ← thompsonPosGen_eq_mk_of,
              ← thompsonPosGen_eq_mk_of, mul_assoc]
        _ = thompsonPosGen a *
              PresentedMonoid.mk thompsonPosRel (FreeMonoid.of (i + 1) * FreeMonoid.ofList l) := by
            rw [thompsonPosGen_mul_thompsonPosGen hai, mul_assoc, map_mul,
              ← thompsonPosGen_eq_mk_of]
        _ = PresentedMonoid.mk thompsonPosRel
              (FreeMonoid.ofList (a :: insertThompsonAsc (i + 1) l)) := by
            rw [heq, FreeMonoid.ofList_cons, map_mul, ← thompsonPosGen_eq_mk_of]
private theorem exists_thompsonAscProd_of_pairwise {l : List ℕ+} (hl : l.Pairwise (· ≤ ·)) :
    ∃ p : ℕ+ →₀ ℕ, (∀ x ∈ p.support, x ∈ l) ∧
      thompsonAscProd p = PresentedMonoid.mk thompsonPosRel (FreeMonoid.ofList l) := by
  induction l using List.reverseRecOn with
  | nil => exact ⟨0, by simp, by simp⟩
  | append_singleton l a ih =>
    have hle_a : ∀ z ∈ l, z ≤ a := fun z hz ↦
      (List.pairwise_append.mp hl).2.2 z hz a (List.mem_singleton.mpr rfl)
    obtain ⟨p, hp_mem, hp_eq⟩ := ih (List.pairwise_append.mp hl).1
    let p' : ℕ+ →₀ ℕ := p + Finsupp.single a 1
    refine ⟨p', fun x hx ↦ ?_, ?_⟩
    · rcases Finset.mem_union.mp (Finsupp.support_add hx) with hxp | hxa
      · exact List.mem_append_left _ (hp_mem x hxp)
      · rw [Finsupp.support_single a one_ne_zero, Finset.mem_singleton] at hxa
        subst hxa; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero a.pos.ne'
      have ha_eq : a = Nat.succPNat m := PNat.eq hm
      have hsup_p : p.support.sup PNat.val ≤ m + 1 := Finset.sup_le fun x hx ↦ by
        have hxa : (x : ℕ) ≤ (a : ℕ) := hle_a x (hp_mem x hx); omega
      have hsup_p' : p'.support.sup PNat.val ≤ m + 1 := Finset.sup_le fun x hx ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add hx) with hxp | hxa
        · exact le_trans (Finset.le_sup (f := PNat.val) hxp) hsup_p
        · rw [Finsupp.support_single a one_ne_zero, Finset.mem_singleton] at hxa; subst hxa; omega
      have hpref_m : thompsonPrefixProd p' m = thompsonPrefixProd p m := by
        unfold thompsonPrefixProd; congr 1; refine List.map_congr_left fun k hk ↦ ?_
        have hne : Nat.succPNat k ≠ a := by
          rw [ha_eq]; exact fun hc ↦ (List.mem_range.mp hk).ne (Nat.succPNat_injective hc)
        change thompsonPosGen (Nat.succPNat k) ^ (p (Nat.succPNat k) + Finsupp.single a 1 _) = _
        rw [Finsupp.single_eq_of_ne hne, add_zero]
      rw [thompsonAscProd, ← thompsonPrefixProd_eq_of_sup_le hsup_p', thompsonPrefixProd_succ,
        hpref_m, ← ha_eq, show p' a = p a + 1 by simp [p'], pow_succ, ← mul_assoc, ha_eq,
        ← thompsonPrefixProd_succ p m, thompsonPrefixProd_eq_of_sup_le hsup_p, ← thompsonAscProd,
        hp_eq, ← ha_eq, FreeMonoid.ofList_append, map_mul, FreeMonoid.ofList_singleton,
        ← thompsonPosGen_eq_mk_of]
/-- Every `g : ThompsonPosMonoid` has a unique ascending normal form `thompsonAscProd p = g`. -/
theorem existsUnique_thompsonAscNormalForm (g : ThompsonPosMonoid) :
    ∃! p : ℕ+ →₀ ℕ, thompsonAscProd p = g := by
  have hex : ∃ p : ℕ+ →₀ ℕ, thompsonAscProd p = g := by
    refine PresentedMonoid.inductionOn g fun w ↦ ?_
    have hsort : ∃ l : List ℕ+, l.Pairwise (· ≤ ·) ∧
        PresentedMonoid.mk thompsonPosRel w =
          PresentedMonoid.mk thompsonPosRel (FreeMonoid.ofList l) := by
      induction w using FreeMonoid.inductionOn' with
      | one => exact ⟨[], List.Pairwise.nil, rfl⟩
      | of_mul i u ih =>
        obtain ⟨l, hl_pw, hl_eq⟩ := ih; obtain ⟨hpw', -, hins⟩ := insertThompsonAsc_props i hl_pw
        exact ⟨insertThompsonAsc i l, hpw', by rw [map_mul, hl_eq, ← map_mul, hins]⟩
    obtain ⟨l, hl_pw, hl_eq⟩ := hsort
    obtain ⟨p, -, hp_eq⟩ := exists_thompsonAscProd_of_pairwise hl_pw
    exact ⟨p, hp_eq.trans hl_eq.symm⟩
  obtain ⟨p, hp⟩ := hex; refine ⟨p, hp, fun q hq ↦ ?_⟩
  have h1 := congrArg Monoid.SemidirectRight.right (congrArg thompsonPosToSemidirectNat hp)
  have h2 := congrArg Monoid.SemidirectRight.right (congrArg thompsonPosToSemidirectNat hq)
  rw [thompsonPosToSemidirectNat_thompsonAscProd] at h1 h2
  exact Multiplicative.ofAdd.injective (h2.trans h1.symm)
/-- For `[CharZero A]`, `thompsonPosToSemidirect : F_+ →* S ltimes A[ℕ+]` is injective. -/
theorem thompsonPosToSemidirect_injective {A : Type*} [AddCommMonoidWithOne A] [CharZero A] :
    Function.Injective (thompsonPosToSemidirect (A := A)) := by
  intro g₁ g₂ h
  obtain ⟨p₁, rfl, -⟩ := existsUnique_thompsonAscNormalForm g₁
  obtain ⟨p₂, rfl, -⟩ := existsUnique_thompsonAscNormalForm g₂
  have hp := Multiplicative.ofAdd.injective (by
    simpa only [thompsonPosToSemidirect_thompsonAscProd] using
      congrArg Monoid.SemidirectRight.right h)
  have hp12 : p₁ = p₂ := Finsupp.ext fun x ↦ Nat.cast_injective (R := A) (by
    simpa only [Finsupp.mapRange.addMonoidHom_apply, Finsupp.mapRange_apply,
      Nat.coe_castAddMonoidHom] using DFunLike.congr_fun hp x)
  rw [hp12]
/-- The canonical lift `thompsonPosToSemidirectNat : F_+ →* S ltimes ℕ[ℕ+]` is injective. -/
theorem thompsonPosToSemidirectNat_injective :
    Function.Injective thompsonPosToSemidirectNat := thompsonPosToSemidirect_injective
/-- The canonical lift `thompsonPosToSemidirectInt : F_+ →* S ltimes ℤ[ℕ+]` is injective. -/
theorem thompsonPosToSemidirectInt_injective :
    Function.Injective thompsonPosToSemidirectInt := thompsonPosToSemidirect_injective

end Papers.arxiv_2505_21484
