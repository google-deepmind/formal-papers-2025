module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Aydın, Mehmet Küçükaslan,
   Mokhwetha Mabula, "Rough convergence on Riesz spaces", arXiv:2508.11320v1,
   https://arxiv.org/abs/2508.11320v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Lattice
public import Papers.arxiv_2508_11320.Defs

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Riesz Space of Continuous Piecewise-Polynomial Functions on `[0, 1]`

This module constructs the Riesz space `PiecewisePoly` of continuous real-valued functions on
`[0, 1]` that are piecewise polynomial with finitely many pieces, equipped with the piecewise-`C^1`
supremum norm `pwC1SupNorm` and its induced net convergence structure `pwC1Convergence`, providing
the ambient space and convergence structure for the first separating example in Section 2 of
Abdullah Aydın, Mehmet Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz spaces*
(`arXiv:2508.11320v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_11320.IsPiecewisePoly`, `Papers.arxiv_2508_11320.PiecewisePoly`
- `Papers.arxiv_2508_11320.polyPiecewisePoly`, `Papers.arxiv_2508_11320.constPiecewisePoly`,
  `Papers.arxiv_2508_11320.PiecewisePoly.extendIcc`
- `Papers.arxiv_2508_11320.pwC1SupNorm`, `Papers.arxiv_2508_11320.pwC1Convergence`,
  `Papers.arxiv_2508_11320.abs_apply_le_pwC1SupNorm`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 2, Example 2.5 (lines 135–140): `IsPiecewisePoly`,
    `PiecewisePoly`, `pwC1SupNorm`, `pwC1Convergence`
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology

universe u

/-- A continuous function `f : C([0, 1], ℝ)` is piecewise polynomial with finitely many pieces if
there exist a finite knot set `S ⊂ ℝ` and a finite family `Ps` of real polynomials such that on
every nontrivial subinterval `[a, b] ⊆ [0, 1]` whose open interior avoids `S`, `f` agrees with some
polynomial in `Ps`. -/
def IsPiecewisePoly (f : C(Set.Icc (0 : ℝ) 1, ℝ)) : Prop :=
  ∃ (S : Finset ℝ) (Ps : Finset (Polynomial ℝ)),
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → b ≤ 1 → a < b → (∀ t, a < t → t < b → t ∉ S) →
      ∃ P ∈ Ps, ∀ t : Set.Icc (0 : ℝ) 1, a ≤ t.1 → t.1 ≤ b → f t = P.eval t.1

lemma isPiecewisePoly_def (f : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    IsPiecewisePoly f =
      ∃ (S : Finset ℝ) (Ps : Finset (Polynomial ℝ)),
        ∀ ⦃a b : ℝ⦄, 0 ≤ a → b ≤ 1 → a < b → (∀ t, a < t → t < b → t ∉ S) →
          ∃ P ∈ Ps, ∀ t : Set.Icc (0 : ℝ) 1, a ≤ t.1 → t.1 ≤ b → f t = P.eval t.1 :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

/-- Every polynomial restricted to `[0, 1]` is piecewise polynomial. -/
lemma IsPiecewisePoly.poly (P : Polynomial ℝ) :
    IsPiecewisePoly ⟨fun t ↦ P.eval t.1, P.continuous.comp continuous_subtype_val⟩ :=
  ⟨∅, {P}, fun _ _ _ _ _ _ ↦ ⟨P, Finset.mem_singleton_self P, fun _ _ _ ↦ rfl⟩⟩

/-- The zero continuous map on `[0, 1]` is piecewise polynomial. -/
lemma IsPiecewisePoly.zero : IsPiecewisePoly 0 :=
  ⟨∅, {0}, fun _ _ _ _ _ _ ↦ ⟨0, Finset.mem_singleton_self 0, fun _ _ _ ↦ by simp⟩⟩

/-- Piecewise-polynomial continuous maps on `[0, 1]` are closed under addition. -/
lemma IsPiecewisePoly.add {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : IsPiecewisePoly f) (hg : IsPiecewisePoly g) :
    IsPiecewisePoly (f + g) := by
  classical
  rcases hf with ⟨Sf, Psf, hSf⟩
  rcases hg with ⟨Sg, Psg, hSg⟩
  refine ⟨Sf ∪ Sg, Psf.biUnion fun P ↦ Psg.image fun Q ↦ P + Q,
    fun a b ha hb hab hdisj ↦ ?_⟩
  obtain ⟨P, hP, hfP⟩ := hSf ha hb hab fun t ht1 ht2 htS ↦
    hdisj t ht1 ht2 (Finset.mem_union_left _ htS)
  obtain ⟨Q, hQ, hgQ⟩ := hSg ha hb hab fun t ht1 ht2 htS ↦
    hdisj t ht1 ht2 (Finset.mem_union_right _ htS)
  refine ⟨P + Q, Finset.mem_biUnion.mpr ⟨P, hP, Finset.mem_image_of_mem _ hQ⟩,
    fun t hta htb ↦ ?_⟩
  simp [hfP t hta htb, hgQ t hta htb]

/-- Piecewise-polynomial continuous maps on `[0, 1]` are closed under negation. -/
lemma IsPiecewisePoly.neg {f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hf : IsPiecewisePoly f) :
    IsPiecewisePoly (-f) := by
  classical
  rcases hf with ⟨Sf, Psf, hSf⟩
  refine ⟨Sf, Psf.image (- ·), fun a b ha hb hab hdisj ↦ ?_⟩
  obtain ⟨P, hP, hfP⟩ := hSf ha hb hab hdisj
  exact ⟨-P, Finset.mem_image_of_mem _ hP, fun t hta htb ↦ by simp [hfP t hta htb]⟩

/-- Piecewise-polynomial continuous maps on `[0, 1]` are closed under real scalar multiplication. -/
lemma IsPiecewisePoly.smul (c : ℝ) {f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hf : IsPiecewisePoly f) :
    IsPiecewisePoly (c • f) := by
  classical
  rcases hf with ⟨Sf, Psf, hSf⟩
  refine ⟨Sf, Psf.image (c • ·), fun a b ha hb hab hdisj ↦ ?_⟩
  obtain ⟨P, hP, hfP⟩ := hSf ha hb hab hdisj
  refine ⟨c • P, Finset.mem_image_of_mem _ hP, fun t hta htb ↦ ?_⟩
  simp [hfP t hta htb, Polynomial.eval_smul]

private lemma poly_nonneg_of_no_root {P : Polynomial ℝ} {a b : ℝ} (hab : a < b)
    (hroot : ∀ r, a < r → r < b → P.eval r ≠ 0) (hm : 0 < P.eval ((a + b) / 2))
    {x : ℝ} (hxa : a ≤ x) (hxb : x ≤ b) :
    0 ≤ P.eval x := by
  by_contra hlt
  push Not at hlt
  set m := (a + b) / 2
  have ham : a < m := by dsimp only [m]; linarith
  have hmb : m < b := by dsimp only [m]; linarith
  rcases le_total x m with hxm | hmx
  · have hmem : (0 : ℝ) ∈ (fun s ↦ P.eval s) '' Set.Ioo x m :=
      intermediate_value_Ioo hxm P.continuous.continuousOn ⟨hlt, hm⟩
    rcases hmem with ⟨r, ⟨hr1, hr2⟩, hr0⟩
    exact hroot r (lt_of_le_of_lt hxa hr1) (lt_trans hr2 hmb) hr0
  · have hmem : (0 : ℝ) ∈ (fun s ↦ P.eval s) '' Set.Ioo m x :=
      intermediate_value_Ioo' hmx P.continuous.continuousOn ⟨hlt, hm⟩
    rcases hmem with ⟨r, ⟨hr1, hr2⟩, hr0⟩
    exact hroot r (lt_trans ham hr1) (lt_of_lt_of_le hr2 hxb) hr0

/-- Piecewise-polynomial continuous maps on `[0, 1]` are closed under pointwise modulus `|·|`. -/
lemma IsPiecewisePoly.abs {f : C(Set.Icc (0 : ℝ) 1, ℝ)} (hf : IsPiecewisePoly f) :
    IsPiecewisePoly |f| := by
  classical
  rcases hf with ⟨Sf, Psf, hSf⟩
  refine ⟨Sf ∪ Psf.biUnion fun P ↦ P.roots.toFinset, Psf ∪ Psf.image (- ·),
    fun a b ha hb hab hdisj ↦ ?_⟩
  obtain ⟨P, hP, hfP⟩ := hSf ha hb hab fun t ht1 ht2 htS ↦
    hdisj t ht1 ht2 (Finset.mem_union_left _ htS)
  by_cases hP0 : P = 0
  · subst hP0
    refine ⟨0, Finset.mem_union_left _ hP, fun t hta htb ↦ ?_⟩
    change |f t| = _
    simp [hfP t hta htb]
  · have hroot : ∀ r, a < r → r < b → P.eval r ≠ 0 := by
      intro r hr1 hr2 hr0
      apply hdisj r hr1 hr2
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨P, hP, ?_⟩)
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP0).mpr hr0)
    have hm_ne : P.eval ((a + b) / 2) ≠ 0 :=
      hroot ((a + b) / 2) (by linarith) (by linarith)
    rcases lt_or_gt_of_ne hm_ne with hm | hm
    · refine ⟨-P, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hP),
        fun t hta htb ↦ ?_⟩
      have hnonneg : 0 ≤ (-P).eval t.1 :=
        poly_nonneg_of_no_root (P := -P) hab
          (fun r hr1 hr2 ↦ by simp [hroot r hr1 hr2]) (by simp [hm]) hta htb
      have hle : P.eval t.1 ≤ 0 := by simpa using hnonneg
      change |f t| = (-P).eval t.1
      rw [hfP t hta htb, abs_of_nonpos hle, Polynomial.eval_neg]
    · refine ⟨P, Finset.mem_union_left _ hP, fun t hta htb ↦ ?_⟩
      have hge : 0 ≤ P.eval t.1 :=
        poly_nonneg_of_no_root hab hroot hm hta htb
      change |f t| = P.eval t.1
      rw [hfP t hta htb, abs_of_nonneg hge]

/-- Piecewise-polynomial continuous maps on `[0, 1]` are closed under pointwise supremum `⊔`. -/
lemma IsPiecewisePoly.sup {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : IsPiecewisePoly f) (hg : IsPiecewisePoly g) :
    IsPiecewisePoly (f ⊔ g) := by
  have heq : f ⊔ g = (1 / 2 : ℝ) • (f + g + |f + -g|) := by
    ext t
    change max (f t) (g t) = (1 / 2 : ℝ) * (f t + g t + |f t + -g t|)
    rcases le_total (f t) (g t) with h | h
    · rw [max_eq_right h, abs_of_nonpos (by linarith)]
      ring
    · rw [max_eq_left h, abs_of_nonneg (by linarith)]
      ring
  rw [heq]
  exact IsPiecewisePoly.smul (1 / 2) (hf.add hg |>.add (hf.add hg.neg).abs)

/-- Piecewise-polynomial continuous maps on `[0, 1]` are closed under pointwise infimum `⊓`. -/
lemma IsPiecewisePoly.inf {f g : C(Set.Icc (0 : ℝ) 1, ℝ)}
    (hf : IsPiecewisePoly f) (hg : IsPiecewisePoly g) :
    IsPiecewisePoly (f ⊓ g) := by
  have heq : f ⊓ g = (1 / 2 : ℝ) • (f + g + -|f + -g|) := by
    ext t
    change min (f t) (g t) = (1 / 2 : ℝ) * (f t + g t + -|f t + -g t|)
    rcases le_total (f t) (g t) with h | h
    · rw [min_eq_left h, abs_of_nonpos (by linarith)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (by linarith)]
      ring
  rw [heq]
  exact IsPiecewisePoly.smul (1 / 2) (hf.add hg |>.add (hf.add hg.neg).abs.neg)

/-- The Riesz space of continuous real-valued functions on `[0, 1]` that are piecewise polynomial
with finitely many pieces. -/
@[ext]
structure PiecewisePoly where
  /-- Underlying continuous real-valued function on `[0, 1]`. -/
  toContinuousMap : C(Set.Icc (0 : ℝ) 1, ℝ)
  /-- Proof that `toContinuousMap` is piecewise polynomial with finitely many pieces. -/
  isPiecewisePoly' : IsPiecewisePoly toContinuousMap

/-- Function coercion evaluating an element of `PiecewisePoly` at points of `[0, 1]`. -/
instance instFunLikePiecewisePoly : DFunLike PiecewisePoly (Set.Icc (0 : ℝ) 1) (fun _ ↦ ℝ) where
  coe f := f.toContinuousMap
  coe_injective _ _ h := PiecewisePoly.ext (ContinuousMap.ext (congr_fun h))

@[simp]
lemma PiecewisePoly.coe_toContinuousMap (f : PiecewisePoly) :
    (f.toContinuousMap : Set.Icc (0 : ℝ) 1 → ℝ) = f :=
  rfl

/-- Injectivity of the forgetful map `PiecewisePoly → C([0, 1], ℝ)`. -/
lemma PiecewisePoly.toContinuousMap_injective :
    Function.Injective PiecewisePoly.toContinuousMap :=
  fun _ _ h ↦ PiecewisePoly.ext h

/-- Zero element of `PiecewisePoly`. -/
instance instZeroPiecewisePoly : Zero PiecewisePoly :=
  ⟨⟨0, IsPiecewisePoly.zero⟩⟩

/-- Pointwise addition on `PiecewisePoly`. -/
instance instAddPiecewisePoly : Add PiecewisePoly :=
  ⟨fun f g ↦ ⟨f.toContinuousMap + g.toContinuousMap, f.isPiecewisePoly'.add g.isPiecewisePoly'⟩⟩

/-- Pointwise negation on `PiecewisePoly`. -/
instance instNegPiecewisePoly : Neg PiecewisePoly :=
  ⟨fun f ↦ ⟨-f.toContinuousMap, f.isPiecewisePoly'.neg⟩⟩

/-- Pointwise subtraction on `PiecewisePoly`. -/
instance instSubPiecewisePoly : Sub PiecewisePoly :=
  ⟨fun f g ↦ ⟨f.toContinuousMap - g.toContinuousMap, by
    rw [sub_eq_add_neg]
    exact f.isPiecewisePoly'.add g.isPiecewisePoly'.neg⟩⟩

/-- Scalar multiplication by `ℕ` on `PiecewisePoly`. -/
instance instNSMulPiecewisePoly : SMul ℕ PiecewisePoly :=
  ⟨fun n f ↦ ⟨n • f.toContinuousMap, by
    simpa [Nat.cast_smul_eq_nsmul ℝ] using f.isPiecewisePoly'.smul (n : ℝ)⟩⟩

/-- Scalar multiplication by `ℤ` on `PiecewisePoly`. -/
instance instZSMulPiecewisePoly : SMul ℤ PiecewisePoly :=
  ⟨fun n f ↦ ⟨n • f.toContinuousMap, by
    simpa [Int.cast_smul_eq_zsmul ℝ] using f.isPiecewisePoly'.smul (n : ℝ)⟩⟩

/-- Real scalar multiplication on `PiecewisePoly`. -/
instance instSMulRealPiecewisePoly : SMul ℝ PiecewisePoly :=
  ⟨fun c f ↦ ⟨c • f.toContinuousMap, f.isPiecewisePoly'.smul c⟩⟩

/-- Pointwise supremum on `PiecewisePoly`. -/
instance instSupPiecewisePoly : Max PiecewisePoly :=
  ⟨fun f g ↦ ⟨f.toContinuousMap ⊔ g.toContinuousMap, f.isPiecewisePoly'.sup g.isPiecewisePoly'⟩⟩

/-- Pointwise infimum on `PiecewisePoly`. -/
instance instInfPiecewisePoly : Min PiecewisePoly :=
  ⟨fun f g ↦ ⟨f.toContinuousMap ⊓ g.toContinuousMap, f.isPiecewisePoly'.inf g.isPiecewisePoly'⟩⟩

/-- Pointwise partial order on `PiecewisePoly`. -/
instance instPartialOrderPiecewisePoly : PartialOrder PiecewisePoly :=
  PartialOrder.lift PiecewisePoly.toContinuousMap PiecewisePoly.toContinuousMap_injective

/-- Additive commutative group structure on `PiecewisePoly`. -/
instance instAddCommGroupPiecewisePoly : AddCommGroup PiecewisePoly :=
  PiecewisePoly.toContinuousMap_injective.addCommGroup _
    (by rfl) (fun _ _ ↦ by rfl) (fun _ ↦ by rfl) (fun _ _ ↦ by rfl)
    (fun _ _ ↦ by rfl) (fun _ _ ↦ by rfl)

/-- Real vector-space structure on `PiecewisePoly`. -/
instance instModuleRealPiecewisePoly : Module ℝ PiecewisePoly :=
  PiecewisePoly.toContinuousMap_injective.module ℝ
    ⟨⟨PiecewisePoly.toContinuousMap, by rfl⟩, fun _ _ ↦ by rfl⟩ (fun _ _ ↦ by rfl)

/-- Lattice structure on `PiecewisePoly`. -/
instance instLatticePiecewisePoly : Lattice PiecewisePoly where
  sup := (· ⊔ ·)
  le_sup_left _ _ _ := le_max_left _ _
  le_sup_right _ _ _ := le_max_right _ _
  sup_le _ _ _ h₁ h₂ t := max_le (h₁ t) (h₂ t)
  inf := (· ⊓ ·)
  inf_le_left _ _ _ := min_le_left _ _
  inf_le_right _ _ _ := min_le_right _ _
  le_inf _ _ _ h₁ h₂ t := le_min (h₁ t) (h₂ t)

@[simp]
lemma PiecewisePoly.zero_apply (t : Set.Icc (0 : ℝ) 1) : (0 : PiecewisePoly) t = 0 :=
  rfl

@[simp]
lemma PiecewisePoly.add_apply (f g : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    (f + g) t = f t + g t :=
  rfl.trans rfl

@[simp]
lemma PiecewisePoly.neg_apply (f : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    (-f) t = -f t :=
  rfl

@[simp]
lemma PiecewisePoly.sub_apply (f g : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    (f - g) t = f t - g t :=
  rfl.trans rfl

@[simp]
lemma PiecewisePoly.smul_apply (c : ℝ) (f : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    (c • f) t = c * f t :=
  rfl

@[simp]
lemma PiecewisePoly.sup_apply (f g : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    (f ⊔ g) t = max (f t) (g t) :=
  rfl.trans rfl

@[simp]
lemma PiecewisePoly.inf_apply (f g : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    (f ⊓ g) t = min (f t) (g t) :=
  rfl.trans rfl

@[simp]
lemma PiecewisePoly.abs_apply (f : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    |f| t = |f t| := by
  change (f ⊔ -f).toContinuousMap t = |f.toContinuousMap t|
  simp only [PiecewisePoly.coe_toContinuousMap, PiecewisePoly.sup_apply,
    PiecewisePoly.neg_apply, abs]

lemma PiecewisePoly.le_iff {f g : PiecewisePoly} :
    f ≤ g ↔ ∀ t : Set.Icc (0 : ℝ) 1, f t ≤ g t :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Translation-invariant order structure on `PiecewisePoly`. -/
instance instIsOrderedAddMonoidPiecewisePoly : IsOrderedAddMonoid PiecewisePoly where
  add_le_add_left f g hfg h := PiecewisePoly.le_iff.mpr fun t ↦ by
    simpa using add_le_add_left (PiecewisePoly.le_iff.mp hfg t) (h t)

/-- Nonnegative scalar multiplication preserves order on `PiecewisePoly`. -/
instance instPosSMulMonoPiecewisePoly : PosSMulMono ℝ PiecewisePoly where
  smul_le_smul_of_nonneg_left _ hc _ _ hfg := PiecewisePoly.le_iff.mpr fun t ↦ by
    simpa using mul_le_mul_of_nonneg_left (PiecewisePoly.le_iff.mp hfg t) hc

/-- Order-preserving scalar action on nonnegative elements of `PiecewisePoly`. -/
instance instSMulPosMonoPiecewisePoly : SMulPosMono ℝ PiecewisePoly where
  smul_le_smul_of_nonneg_right _ hf _ _ hcd := PiecewisePoly.le_iff.mpr fun t ↦ by
    simpa using mul_le_mul_of_nonneg_right hcd (PiecewisePoly.le_iff.mp hf t)

/-- Ordered real module (Riesz space) instance on `PiecewisePoly`. -/
instance instIsOrderedModulePiecewisePoly : IsOrderedModule ℝ PiecewisePoly where

/-- Element of `PiecewisePoly` induced by restricting a real polynomial `P` to `[0, 1]`. -/
noncomputable def polyPiecewisePoly (P : Polynomial ℝ) : PiecewisePoly where
  toContinuousMap := ⟨fun t ↦ P.eval t.1, P.continuous.comp continuous_subtype_val⟩
  isPiecewisePoly' := IsPiecewisePoly.poly P

@[simp]
lemma polyPiecewisePoly_apply (P : Polynomial ℝ) (t : Set.Icc (0 : ℝ) 1) :
    polyPiecewisePoly P t = P.eval t.1 :=
  rfl.trans rfl

/-- Constant function `t ↦ c` as an element of the Riesz space `PiecewisePoly`. -/
noncomputable def constPiecewisePoly (c : ℝ) : PiecewisePoly :=
  polyPiecewisePoly (Polynomial.C c)

lemma constPiecewisePoly_def (c : ℝ) :
    constPiecewisePoly c = polyPiecewisePoly (Polynomial.C c) :=
  rfl.trans rfl

@[simp]
lemma constPiecewisePoly_apply (c : ℝ) (t : Set.Icc (0 : ℝ) 1) :
    constPiecewisePoly c t = c := by
  simp [constPiecewisePoly]

/-- Canonical clamping extension of `g : PiecewisePoly` to `ℝ` via `Set.projIcc 0 1`. -/
noncomputable def PiecewisePoly.extendIcc (g : PiecewisePoly) (t : ℝ) : ℝ :=
  g (Set.projIcc (0 : ℝ) 1 zero_le_one t)

@[simp]
lemma PiecewisePoly.extendIcc_of_mem (g : PiecewisePoly) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    g.extendIcc t = g ⟨t, ht⟩ := by
  change g.toContinuousMap (Set.projIcc (0 : ℝ) 1 zero_le_one t) = g.toContinuousMap ⟨t, ht⟩
  rw [Set.projIcc_of_mem zero_le_one ht]

/-- Piecewise-`C^1` supremum norm `‖g‖ = ‖g‖_∞ + sup { |g'(t)| : t ∈ [0, 1], g'(t) exists }` on
`PiecewisePoly`, taking derivatives within `[0, 1]`. -/
noncomputable def pwC1SupNorm (g : PiecewisePoly) : ℝ :=
  sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |g t|) '' Set.univ) +
    sSup ((fun t : ℝ ↦ |derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
      {t ∈ Set.Icc (0 : ℝ) 1 |
        DifferentiableWithinAt ℝ g.extendIcc (Set.Icc (0 : ℝ) 1) t})

lemma pwC1SupNorm_def (g : PiecewisePoly) :
    pwC1SupNorm g =
      sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |g t|) '' Set.univ) +
        sSup ((fun t : ℝ ↦ |derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
          {t ∈ Set.Icc (0 : ℝ) 1 |
            DifferentiableWithinAt ℝ g.extendIcc (Set.Icc (0 : ℝ) 1) t}) := by
  exact (rfl : pwC1SupNorm g = _)

/-- The value-modulus image `{ |g(t)| : t ∈ [0, 1] }` in `pwC1SupNorm` is bounded above. -/
lemma pwC1_valImage_bddAbove (g : PiecewisePoly) :
    BddAbove ((fun t : Set.Icc (0 : ℝ) 1 ↦ |g t|) '' Set.univ) :=
  (isCompact_univ.image (continuous_abs.comp g.toContinuousMap.continuous)).bddAbove

private lemma exists_poly_eventuallyEq_of_mem_Ioo {g : PiecewisePoly} {S : Finset ℝ}
    {Ps : Finset (Polynomial ℝ)}
    (hg : ∀ ⦃a b : ℝ⦄, 0 ≤ a → b ≤ 1 → a < b → (∀ t, a < t → t < b → t ∉ S) →
      ∃ P ∈ Ps, ∀ t : Set.Icc (0 : ℝ) 1, a ≤ t.1 → t.1 ≤ b → g t = P.eval t.1)
    {t₀ : ℝ} (ht₀Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1) (ht₀S : t₀ ∉ (S : Set ℝ)) :
    ∃ P ∈ Ps, g.extendIcc =ᶠ[𝓝 t₀] fun s ↦ P.eval s := by
  have hopen : IsOpen (Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ)) :=
    isOpen_Ioo.sdiff S.finite_toSet.isClosed
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ⟨ht₀Ioo, ht₀S⟩
  rw [Real.ball_eq_Ioo] at hball
  set a := t₀ - ε / 2
  set b := t₀ + ε / 2
  have haIoo : a ∈ Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ) :=
    hball ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hbIoo : b ∈ Set.Ioo (0 : ℝ) 1 \ (S : Set ℝ) :=
    hball ⟨by dsimp [b]; linarith, by dsimp [b]; linarith⟩
  obtain ⟨P, hPPs, hP⟩ := hg haIoo.1.1.le hbIoo.1.2.le (by dsimp [a, b]; linarith)
    fun s hs1 hs2 hsS ↦
      (hball ⟨by dsimp [a] at hs1; linarith, by dsimp [b] at hs2; linarith⟩).2 hsS
  refine ⟨P, hPPs, ?_⟩
  filter_upwards [Ioo_mem_nhds (by dsimp [a]; linarith : a < t₀)
    (by dsimp [b]; linarith : t₀ < b)] with s hs
  have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨haIoo.1.1.le.trans hs.1.le, hs.2.le.trans hbIoo.1.2.le⟩
  rw [g.extendIcc_of_mem hsIcc]
  exact hP ⟨s, hsIcc⟩ hs.1.le hs.2.le

/-- Every `g : PiecewisePoly` is differentiable within `[0, 1]` at a nonempty set of points. -/
lemma pwC1_derivSet_nonempty (g : PiecewisePoly) :
    {t ∈ Set.Icc (0 : ℝ) 1 |
      DifferentiableWithinAt ℝ g.extendIcc (Set.Icc (0 : ℝ) 1) t}.Nonempty := by
  rcases g.isPiecewisePoly' with ⟨S, Ps, hg⟩
  obtain ⟨t₀, ht₀Ioo, ht₀S⟩ := ((Set.Ioo_infinite zero_lt_one).sdiff S.finite_toSet).nonempty
  obtain ⟨P, _, hev⟩ := exists_poly_eventuallyEq_of_mem_Ioo hg ht₀Ioo ht₀S
  exact ⟨t₀, ⟨ht₀Ioo.1.le, ht₀Ioo.2.le⟩,
    (P.differentiableAt.congr_of_eventuallyEq hev).differentiableWithinAt⟩

/-- The derivative-modulus image in `pwC1SupNorm` is bounded above for every `g : PiecewisePoly`. -/
lemma pwC1_derivImage_bddAbove (g : PiecewisePoly) :
    BddAbove ((fun t : ℝ ↦ |derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
      {t ∈ Set.Icc (0 : ℝ) 1 |
        DifferentiableWithinAt ℝ g.extendIcc (Set.Icc (0 : ℝ) 1) t}) := by
  rcases g.isPiecewisePoly' with ⟨S, Ps, hg⟩
  set D := {t ∈ Set.Icc (0 : ℝ) 1 | DifferentiableWithinAt ℝ g.extendIcc (Set.Icc (0 : ℝ) 1) t}
  set K : Set ℝ := (S : Set ℝ) ∪ {0, 1}
  have hKfin : K.Finite := S.finite_toSet.union (by simp)
  have hbdd1 : BddAbove ((fun t : ℝ ↦ |derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
      (D ∩ K)) := ((hKfin.subset Set.inter_subset_right).image _).bddAbove
  have hcomp : IsCompact (⋃ P ∈ (Ps : Set (Polynomial ℝ)),
      (fun t : ℝ ↦ |P.derivative.eval t|) '' Set.Icc (0 : ℝ) 1) :=
    Ps.finite_toSet.isCompact_biUnion fun P _ ↦
      isCompact_Icc.image (continuous_abs.comp P.derivative.continuous)
  have hbdd2 : BddAbove ((fun t : ℝ ↦ |derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
      (D \ K)) := by
    refine hcomp.bddAbove.mono ?_
    rintro _ ⟨t, ⟨⟨htIcc, _⟩, htK⟩, rfl⟩
    have ht0 : t ≠ 0 := fun h ↦ htK (Or.inr (by simp [h]))
    have ht1 : t ≠ 1 := fun h ↦ htK (Or.inr (by simp [h]))
    have htIoo : t ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne htIcc.1 ht0.symm, lt_of_le_of_ne htIcc.2 ht1⟩
    obtain ⟨P, hPPs, hev⟩ := exists_poly_eventuallyEq_of_mem_Ioo hg htIoo fun hS ↦ htK (Or.inl hS)
    refine Set.mem_biUnion hPPs ⟨t, htIcc, ?_⟩
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2), hev.deriv_eq, Polynomial.deriv]
  have hsplit : D = (D ∩ K) ∪ (D \ K) := (Set.inter_union_sdiff D K).symm
  rw [hsplit, Set.image_union]
  exact hbdd1.union hbdd2

@[simp]
lemma pwC1SupNorm_const (c : ℝ) : pwC1SupNorm (constPiecewisePoly c) = |c| := by
  have hext : (constPiecewisePoly c).extendIcc = fun _ ↦ c := by
    ext t
    simp [PiecewisePoly.extendIcc]
  have hs1 : sSup ((fun t : Set.Icc (0 : ℝ) 1 ↦ |constPiecewisePoly c t|) '' Set.univ) = |c| := by
    have himg : ((fun t : Set.Icc (0 : ℝ) 1 ↦ |constPiecewisePoly c t|) '' Set.univ) = {|c|} := by
      ext x
      simp only [constPiecewisePoly_apply, Set.mem_image, Set.mem_univ, true_and,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, le_rfl, zero_le_one⟩, h.symm⟩⟩
    rw [himg, csSup_singleton]
  have hs2 :
      sSup ((fun t : ℝ ↦ |derivWithin (constPiecewisePoly c).extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
        {t ∈ Set.Icc (0 : ℝ) 1 |
          DifferentiableWithinAt ℝ (constPiecewisePoly c).extendIcc (Set.Icc (0 : ℝ) 1) t}) =
        0 := by
    have himg :
        ((fun t : ℝ ↦ |derivWithin (constPiecewisePoly c).extendIcc (Set.Icc (0 : ℝ) 1) t|) ''
          {t ∈ Set.Icc (0 : ℝ) 1 |
            DifferentiableWithinAt ℝ (constPiecewisePoly c).extendIcc (Set.Icc (0 : ℝ) 1) t}) =
          {0} := by
      ext x
      simp only [hext, Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨t, ⟨htIcc, _⟩, rfl⟩
        rw [(hasDerivWithinAt_const t (Set.Icc (0 : ℝ) 1) c).derivWithin
          (uniqueDiffOn_Icc_zero_one t htIcc), abs_zero]
      · rintro rfl
        refine ⟨0, ⟨⟨le_rfl, zero_le_one⟩, differentiableWithinAt_const c⟩, ?_⟩
        rw [(hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) 1) c).derivWithin
          (uniqueDiffOn_Icc_zero_one 0 ⟨le_rfl, zero_le_one⟩), abs_zero]
    rw [himg, csSup_singleton]
  rw [pwC1SupNorm_def, hs1, hs2, add_zero]

@[simp]
lemma pwC1SupNorm_zero : pwC1SupNorm 0 = 0 := by
  have h0 : (0 : PiecewisePoly) = constPiecewisePoly 0 := by
    ext t
    simp
  rw [h0, pwC1SupNorm_const, abs_zero]

/-- Pointwise evaluation bound `|g(t)| ≤ pwC1SupNorm g` for every `g : PiecewisePoly` and
`t ∈ [0, 1]`. -/
lemma abs_apply_le_pwC1SupNorm (g : PiecewisePoly) (t : Set.Icc (0 : ℝ) 1) :
    |g t| ≤ pwC1SupNorm g := by
  have h1 : |g t| ≤ sSup ((fun s : Set.Icc (0 : ℝ) 1 ↦ |g s|) '' Set.univ) :=
    le_csSup (pwC1_valImage_bddAbove g) ⟨t, Set.mem_univ t, rfl⟩
  have h2 : 0 ≤
      sSup ((fun s : ℝ ↦ |derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) s|) ''
        {s ∈ Set.Icc (0 : ℝ) 1 |
          DifferentiableWithinAt ℝ g.extendIcc (Set.Icc (0 : ℝ) 1) s}) := by
    obtain ⟨s₀, hs₀⟩ := pwC1_derivSet_nonempty g
    exact Real.sSup_nonneg' ⟨|derivWithin g.extendIcc (Set.Icc (0 : ℝ) 1) s₀|,
      ⟨s₀, hs₀, rfl⟩, abs_nonneg _⟩
  rw [pwC1SupNorm_def]
  linarith

/-- Net convergence structure on `PiecewisePoly` induced by `pwC1SupNorm (x α - a) → 0`. -/
noncomputable def pwC1Convergence : NetConvergence.{u} PiecewisePoly where
  limits x := {a | Tendsto (fun α ↦ pwC1SupNorm (x α - a)) atTop (𝓝 0)}
  converges_const a := by
    simp only [Set.mem_ofPred_eq, sub_self, pwC1SupNorm_zero]
    exact tendsto_const_nhds
  converges_subnet {A B _ _ _ _ _ _ x y φ a} hx hφ := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rcases isSubnet_iff.mp hφ with ⟨hφ₁, hφ₂⟩
    have hfun : (fun β : B ↦ pwC1SupNorm (y β - a)) =
        (fun α : A ↦ pwC1SupNorm (x α - a)) ∘ φ := by
      ext β
      simp [hφ₁ β]
    rw [hfun]
    refine hx.comp (tendsto_atTop.mpr fun α ↦ ?_)
    obtain ⟨β₀, hβ₀⟩ := hφ₂ α
    exact Filter.eventually_atTop.mpr ⟨β₀, fun β hβ ↦ hβ₀ β hβ⟩
  converges_of_tail α₀ htail := by
    simp only [Set.mem_ofPred_eq] at htail ⊢
    rw [Filter.tendsto_def] at htail ⊢
    intro U hU
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := Filter.eventually_atTop.mp (htail U hU)
    exact Filter.eventually_atTop.mpr ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩

lemma pwC1Convergence_converges_def {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → PiecewisePoly) (a : PiecewisePoly) :
    pwC1Convergence.Converges x a =
      Tendsto (fun α ↦ pwC1SupNorm (x α - a)) atTop (𝓝 0) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma pwC1Convergence_converges_iff {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → PiecewisePoly} {a : PiecewisePoly} :
    pwC1Convergence.Converges x a ↔
      Tendsto (fun α ↦ pwC1SupNorm (x α - a)) atTop (𝓝 0) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

end Papers.arxiv_2508_11320
