module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018 (v2), https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Polymatroid
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-!
# The Polytope of All $q$-Rank Functions: Dimension, Faces, and Integer Vertices

Formalization of Sections 2 and 3 (`\label{sec: prelims}` and `\label{sec: polytope}`) of Gianira
N. Alfarano and Sebastian Degen, *The polytope of all $q$-rank functions* (`arXiv:2505.08018v2`).
Concrete parameter examples (Examples 3.3, 3.6, and 3.7) appear in
`Papers.arxiv_2505_08018.PolytopeExamples`.

## Main declarations

- `nonzeroSubspaces`, `subspacesLe`, `subspacesGe`, `subspacesEq`, `hyperplanesOf`, `loopSpace`,
  `card_submodule`, `card_nonzeroSubspace_eq_sub_one`, `card_nonzeroSubspace`.
- `vanishBotSubmodule`, `vanishBotEquiv`, `qRankPolytope`, `mem_qRankPolytope_iff_constraints`,
  `mem_qRankPolytope_int_iff_exists_qMatroid`, `mem_qRankPolytope_iff_irredundant_constraints`,
  `pointOfQPolymatroid`, `pointOfQMatroid`, `reducedPointOfQPolymatroid`, `reducedPointOfQMatroid`,
  `reducedQRankPolytope`, `vanishBotEquiv_image_qRankPolytope`.
- `interiorRankFn`, `isQRankFunction_interiorRankFn`,
  `interiorRankFn_mem_interior_reducedQRankPolytope`, `reducedQRankPolytope_finrank_vectorSpan`,
  `qRankPolytope_finrank_vectorSpan`.
- `reducedPointOfQMatroid_mem_exposedPoints`, `reducedPointOfQMatroid_mem_extremePoints`,
  `pointOfQMatroid_mem_exposedPoints`, `pointOfQMatroid_mem_extremePoints`,
  `reducedPointOfQMatroid_notMem_interior`, `not_mem_interior_reducedQRankPolytope_of_int`.

## Source correspondence

In `main.tex` (`arXiv:2505.08018v2`, lines 197–526):
- Notation 2.1, L246–247, L290: subspace collections, `loopSpace`, Gaussian binomial counts.
- Definition 3.1, Remarks 3.2 & 3.4: `qRankPolytope`, `reducedQRankPolytope`, constraint forms.
- Proposition 3.5, Theorem 3.8, Remark 3.9: full-dimensionality, integer vertices, and no interior
  integer points.
-/

public section

namespace Papers.arxiv_2505_08018

open Combinatorics Submodule

/-! ### 1. Standing Subspace Collections, Loop Space, and Gaussian Binomial Totals -/

section StandingNotation
/-- Nonzero subspaces of `E` ($\mathcal{L}(E)^\ast$, Notation 2.1). -/
def nonzeroSubspaces (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E] :
    Set (Submodule F E) := {Y | Y ≠ ⊥}
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
@[simp] theorem mem_nonzeroSubspaces_iff {Y : Submodule F E} :
    Y ∈ nonzeroSubspaces F E ↔ Y ≠ ⊥ := Iff.rfl
/-- Subspaces of `X` of dimension at most `i` ($\mathcal{L}(X)_{\le i}$, Notation 2.1). -/
def subspacesLe (X : Submodule F E) (i : ℕ) : Set (Submodule F E) :=
  {Y | Y ≤ X ∧ Module.finrank F Y ≤ i}
@[simp] theorem mem_subspacesLe_iff {X Y : Submodule F E} {i : ℕ} :
    Y ∈ subspacesLe X i ↔ Y ≤ X ∧ Module.finrank F Y ≤ i := Iff.rfl
/-- Subspaces of `X` of dimension at least `i` ($\mathcal{L}(X)_{\ge i}$, Notation 2.1). -/
def subspacesGe (X : Submodule F E) (i : ℕ) : Set (Submodule F E) :=
  {Y | Y ≤ X ∧ i ≤ Module.finrank F Y}
@[simp] theorem mem_subspacesGe_iff {X Y : Submodule F E} {i : ℕ} :
    Y ∈ subspacesGe X i ↔ Y ≤ X ∧ i ≤ Module.finrank F Y := Iff.rfl
/-- Subspaces of `X` of dimension `i` ($\mathcal{L}(X)_i$, Notation 2.1). -/
def subspacesEq (X : Submodule F E) (i : ℕ) : Set (Submodule F E) :=
  {Y | Y ≤ X ∧ Module.finrank F Y = i}
@[simp] theorem mem_subspacesEq_iff {X Y : Submodule F E} {i : ℕ} :
    Y ∈ subspacesEq X i ↔ Y ≤ X ∧ Module.finrank F Y = i := Iff.rfl
/-- Codimension-one subspaces (hyperplanes) of `X` ($\mathcal{H}(X)$, Notation 2.1). -/
def hyperplanesOf (X : Submodule F E) : Set (Submodule F E) :=
  {H | H ≤ X ∧ Module.finrank F H + 1 = Module.finrank F X}
@[simp] theorem mem_hyperplanesOf_iff {X H : Submodule F E} :
    H ∈ hyperplanesOf X ↔ H ≤ X ∧ Module.finrank F H + 1 = Module.finrank F X := Iff.rfl
section LoopSpace
variable [FiniteDimensional F E]
/-- Loop space `M.closure ⊥` of a $q$-matroid `M` (Section 2, L246–247). -/
noncomputable def loopSpace (M : QMatroid F E) : Submodule F E := M.closure ⊥
theorem loopSpace_def (M : QMatroid F E) : loopSpace M = M.closure ⊥ := by rfl
@[simp] theorem rk_loopSpace (M : QMatroid F E) : M.rk (loopSpace M) = 0 := by
  have h := M.toQPolymatroid.rk_closure ⊥; simp only [QMatroid.toQPolymatroid_closure,
    QMatroid.toQPolymatroid_rk, M.rk_bot, Nat.cast_zero] at h; exact_mod_cast h
@[simp] theorem le_loopSpace_iff (M : QMatroid F E) (X : Submodule F E) :
    X ≤ loopSpace M ↔ M.rk X = 0 :=
  ⟨fun hX ↦ Nat.eq_zero_of_le_zero ((M.rk_mono hX).trans_eq (rk_loopSpace M)), fun hX _ hx ↦ by
    rw [loopSpace, QMatroid.mem_closure_iff, bot_sup_eq, M.rk_bot]
    exact Nat.eq_zero_of_le_zero ((M.rk_mono (span_le.mpr (by simpa))).trans_eq hX)⟩
end LoopSpace
/-- Total number of subspaces $T = |\mathcal{L}(E)| = \sum_{i=0}^n \binom{n}{i}_q$ (L290). -/
theorem card_submodule [Fintype F] [FiniteDimensional F E] [Fintype (Submodule F E)] :
    Fintype.card (Submodule F E) = ∑ i ∈ Finset.range (Module.finrank F E + 1),
      qBinom (Fintype.card F) (Module.finrank F E) i := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  have instEq : (‹Fintype (Submodule F E)›) = SetLike.instFintype := Subsingleton.elim _ _
  subst instEq; rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise
    (f := fun X : Submodule F E ↦ Module.finrank F X) (t := Finset.range (Module.finrank F E + 1))
    fun X _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le X))]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← Submodule.card_finrank_eq i, Finset.filter_congr_decidable]
/-- Cardinality of nonzero subspaces equals `Fintype.card (Submodule F E) - 1`. -/
theorem card_nonzeroSubspace_eq_sub_one [Fintype (Submodule F E)]
    [Fintype {X : Submodule F E // X ≠ ⊥}] :
    Fintype.card {X : Submodule F E // X ≠ ⊥} = Fintype.card (Submodule F E) - 1 := by
  classical
  have h := Fintype.card_subtype_compl (fun X : Submodule F E ↦ X = ⊥)
  rw [Fintype.card_subtype_eq] at h; exact (Fintype.card_congr (Equiv.refl _)).trans h
/-- Number of nonzero subspaces $|\mathcal{L}(E)^\ast| = \sum_{i=1}^n \binom{n}{i}_q$ (L290). -/
theorem card_nonzeroSubspace [Fintype F] [FiniteDimensional F E]
    [Fintype {X : Submodule F E // X ≠ ⊥}] :
    Fintype.card {X : Submodule F E // X ≠ ⊥} =
      ∑ i ∈ Finset.Icc 1 (Module.finrank F E), qBinom (Fintype.card F) (Module.finrank F E) i := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype (Submodule F E)
  rw [card_nonzeroSubspace_eq_sub_one, card_submodule, Finset.sum_range_succ', qBinom_zero_right,
    Nat.add_sub_cancel]
  exact Finset.sum_bij (fun k _ ↦ k + 1) (fun _ hk ↦ Finset.mem_Icc.mpr
    ⟨by omega, Finset.mem_range.mp hk⟩) (fun _ _ _ _ ↦ Nat.succ.inj) (fun b hb ↦ ⟨b - 1,
    Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hb; omega),
    by have := Finset.mem_Icc.mp hb; omega⟩) fun _ _ ↦ rfl
end StandingNotation

/-! ### 2. The $q$-Rank Polytope $\mathcal{P}_q^n$ and Reduced $q$-Rank Polytope -/

section QRankPolytope
/-- Hyperplane `{v : Submodule F E → ℝ | v ⊥ = 0}` containing $\mathcal{P}_q^n$ (L376). -/
abbrev vanishBotSubmodule (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E] :
    Submodule ℝ (Submodule F E → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (⊥ : Submodule F E))
/-- Linear equivalence identifying `vanishBotSubmodule F E` with coordinates on nonzero subspaces
`{X : Submodule F E // X ≠ ⊥}` (L376–378). -/
noncomputable def vanishBotEquiv {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] :
    vanishBotSubmodule F E ≃ₗ[ℝ] ({X : Submodule F E // X ≠ ⊥} → ℝ) :=
  let _ : DecidableEq (Submodule F E) := Classical.decEq _
  { toFun := fun v X ↦ v.1 X.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
    invFun := fun w ↦ ⟨fun X ↦ if h : X = ⊥ then 0 else w ⟨X, h⟩, by simp⟩
    left_inv := fun v ↦ Subtype.ext <| funext fun X ↦ by
      by_cases h : X = ⊥ <;> simp [h, show v.1 ⊥ = 0 from v.2]
    right_inv := fun w ↦ funext fun X ↦ by simp [X.2] }
section VanishBotSimp
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
@[simp] theorem vanishBotEquiv_apply (v : vanishBotSubmodule F E)
    (X : {X : Submodule F E // X ≠ ⊥}) : vanishBotEquiv v X = v.1 X.1 := by rfl
@[simp] theorem vanishBotEquiv_symm_apply_bot (w : {X : Submodule F E // X ≠ ⊥} → ℝ) :
    (vanishBotEquiv.symm w).1 ⊥ = 0 := (vanishBotEquiv.symm w).2
@[simp] theorem vanishBotEquiv_symm_apply_ne_bot (w : {X : Submodule F E // X ≠ ⊥} → ℝ)
    {X : Submodule F E} (hX : X ≠ ⊥) : (vanishBotEquiv.symm w).1 X = w ⟨X, hX⟩ :=
  congrFun (vanishBotEquiv.apply_symm_apply w) ⟨X, hX⟩
end VanishBotSimp
/-- The $q$-rank polytope $\mathcal{P}_q^n$ on `E` (Definition 3.1, L296–309). -/
def qRankPolytope (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] : Set (Submodule F E → ℝ) := {v | ∃ M : QPolymatroid F E, v = M.rk}
section QRankBasic
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
theorem qRankPolytope_def :
    qRankPolytope F E = {v : Submodule F E → ℝ | ∃ M : QPolymatroid F E, v = M.rk} := by rfl
@[simp] theorem mem_qRankPolytope_iff_isQRankFunction {v : Submodule F E → ℝ} :
    v ∈ qRankPolytope F E ↔ IsQRankFunction v :=
  ⟨by rintro ⟨M, rfl⟩; exact M.isQRankFunction_rk, fun hv ↦ ⟨QPolymatroid.ofIsQRankFunction v hv,
    funext fun X ↦ (QPolymatroid.ofIsQRankFunction_rk_apply v hv X).symm⟩⟩
/-- Type 1, Type 2, and Type 3 linear inequality characterization of $\mathcal{P}_q^n$
(L300–308). -/
theorem mem_qRankPolytope_iff_constraints {v : Submodule F E → ℝ} :
    v ∈ qRankPolytope F E ↔ (∀ X, 0 ≤ v X) ∧ (∀ X, v X ≤ Module.finrank F X) ∧
      (∀ ⦃X Y⦄, X ≤ Y → v X - v Y ≤ 0) ∧ (∀ X Y, v (X ⊔ Y) + v (X ⊓ Y) - v X - v Y ≤ 0) := by
  rw [mem_qRankPolytope_iff_isQRankFunction, isQRankFunction_iff]
  exact ⟨fun ⟨hb, hm, hs⟩ ↦ ⟨fun X ↦ (hb X).1, fun X ↦ (hb X).2,
    fun _ _ hXY ↦ sub_nonpos.mpr (hm hXY), fun X Y ↦ by linarith [hs X Y]⟩,
    fun ⟨h0, hd, hm, hs⟩ ↦ ⟨fun X ↦ ⟨h0 X, hd X⟩, fun _ _ hXY ↦ sub_nonpos.mp (hm hXY),
      fun X Y ↦ by linarith [hs X Y]⟩⟩
/-- Every point in $\mathcal{P}_q^n$ vanishes on `⊥`. -/
theorem rk_bot_of_mem_qRankPolytope {v : Submodule F E → ℝ} (hv : v ∈ qRankPolytope F E) :
    v ⊥ = 0 := (mem_qRankPolytope_iff_isQRankFunction.mp hv).rk_bot
/-- Point in $\mathcal{P}_q^n$ associated to a $q$-polymatroid `M`. -/
def pointOfQPolymatroid (M : QPolymatroid F E) : Submodule F E → ℝ := M.rk
@[simp] theorem pointOfQPolymatroid_apply (M : QPolymatroid F E) (X : Submodule F E) :
    pointOfQPolymatroid M X = M.rk X := by rfl
theorem pointOfQPolymatroid_mem_qRankPolytope (M : QPolymatroid F E) :
    pointOfQPolymatroid M ∈ qRankPolytope F E := ⟨M, rfl⟩
theorem pointOfQPolymatroid_injective :
    Function.Injective (pointOfQPolymatroid (F := F) (E := E)) := fun _ _ h ↦ QPolymatroid.ext h
/-- Lattice point in $\mathcal{P}_q^n$ associated to a $q$-matroid `M`. -/
def pointOfQMatroid (M : QMatroid F E) : Submodule F E → ℝ := fun X ↦ (M.rk X : ℝ)
@[simp] theorem pointOfQMatroid_apply (M : QMatroid F E) (X : Submodule F E) :
    pointOfQMatroid M X = (M.rk X : ℝ) := by rfl
theorem pointOfQMatroid_eq_pointOfQPolymatroid (M : QMatroid F E) :
    pointOfQMatroid M = pointOfQPolymatroid M.toQPolymatroid := by ext X; simp
theorem pointOfQMatroid_mem_qRankPolytope (M : QMatroid F E) :
    pointOfQMatroid M ∈ qRankPolytope F E :=
  pointOfQMatroid_eq_pointOfQPolymatroid M ▸ pointOfQPolymatroid_mem_qRankPolytope _
theorem pointOfQMatroid_injective : Function.Injective (pointOfQMatroid (F := F) (E := E)) :=
  fun _ _ h ↦ QMatroid.ext_rk fun X ↦ Nat.cast_inj.mp (congrFun h X)
/-- Point in $\bar{\mathcal{P}}_q^n$ associated to a $q$-polymatroid `M`. -/
def reducedPointOfQPolymatroid (M : QPolymatroid F E) : {X : Submodule F E // X ≠ ⊥} → ℝ :=
  fun X ↦ M.rk X.1
@[simp] theorem reducedPointOfQPolymatroid_apply (M : QPolymatroid F E)
    (X : {X : Submodule F E // X ≠ ⊥}) : reducedPointOfQPolymatroid M X = M.rk X.1 := by rfl
theorem reducedPointOfQPolymatroid_injective :
    Function.Injective (reducedPointOfQPolymatroid (F := F) (E := E)) := fun M₁ M₂ h ↦
  QPolymatroid.ext_rk fun X ↦
    if hX : X = ⊥ then by rw [hX, M₁.rk_bot, M₂.rk_bot] else congrFun h ⟨X, hX⟩
/-- Lattice point in $\bar{\mathcal{P}}_q^n$ associated to a $q$-matroid `M`. -/
def reducedPointOfQMatroid (M : QMatroid F E) : {X : Submodule F E // X ≠ ⊥} → ℝ :=
  fun X ↦ (M.rk X.1 : ℝ)
@[simp] theorem reducedPointOfQMatroid_apply (M : QMatroid F E)
    (X : {X : Submodule F E // X ≠ ⊥}) : reducedPointOfQMatroid M X = (M.rk X.1 : ℝ) := by rfl
theorem reducedPointOfQMatroid_eq_reducedPointOfQPolymatroid (M : QMatroid F E) :
    reducedPointOfQMatroid M = reducedPointOfQPolymatroid M.toQPolymatroid := by ext X; simp
theorem reducedPointOfQMatroid_injective :
    Function.Injective (reducedPointOfQMatroid (F := F) (E := E)) := fun M₁ M₂ h ↦ by
  simp only [reducedPointOfQMatroid_eq_reducedPointOfQPolymatroid] at h
  exact QMatroid.toQPolymatroid_injective (reducedPointOfQPolymatroid_injective h)
/-- Remark 3.2 (L311–313): integer points of $\mathcal{P}_q^n$ correspond to $q$-matroids. -/
theorem mem_qRankPolytope_int_iff_exists_qMatroid {v : Submodule F E → ℝ} :
    (v ∈ qRankPolytope F E ∧ ∀ X, ∃ k : ℤ, v X = k) ↔
      ∃ M : QMatroid F E, v = pointOfQMatroid M := by
  refine ⟨fun ⟨hv, hint⟩ ↦ ?_,
    fun ⟨M, hM⟩ ↦ hM ▸ ⟨pointOfQMatroid_mem_qRankPolytope M, fun X ↦ ⟨M.rk X, by simp⟩⟩⟩
  obtain ⟨P, rfl⟩ : ∃ P : QPolymatroid F E, v = P.rk := hv
  obtain ⟨M, rfl, -⟩ := QMatroid.existsUnique_toQPolymatroid_eq fun X ↦ by
    obtain ⟨k, hk⟩ := hint X; exact ⟨k.toNat, by rw [hk]; exact_mod_cast
      (Int.toNat_of_nonneg (by exact_mod_cast (hk ▸ P.rk_nonneg X : (0 : ℝ) ≤ k))).symm⟩
  exact ⟨M, by ext X; simp⟩
private lemma le_of_covBy_aux {v : Submodule F E → ℝ}
    (hcov : ∀ ⦃X Y : Submodule F E⦄, X ≠ ⊥ → Y ≠ ⊥ → X ⋖ Y → v X - v Y ≤ 0) :
    ∀ d ⦃X Y : Submodule F E⦄, X ≠ ⊥ → X ≤ Y →
      Module.finrank F Y - Module.finrank F X = d → v X - v Y ≤ 0
  | 0, X, Y, _, hXY, hd => by
    have := Submodule.finrank_mono hXY
    rw [Submodule.eq_of_le_of_finrank_eq hXY (by omega), sub_self]
  | d + 1, X, Y, hX, hXY, hd => by
    obtain ⟨y, hyY, hyX⟩ := IsConcreteLE.not_le_iff_exists.mp
      fun hYX : Y ≤ X ↦ by have := Submodule.finrank_mono hYX; omega
    have hXZ : X < X ⊔ F ∙ y := lt_of_le_not_ge le_sup_left
      fun hle ↦ hyX (hle (mem_sup_right (mem_span_singleton_self y)))
    have := Submodule.finrank_sup_span_singleton hyX
    linarith [hcov hX hXZ.ne_bot ⟨hXZ, fun W hXW hWZ ↦ by
        have := Submodule.finrank_lt_finrank_of_lt hXW
        have := Submodule.finrank_lt_finrank_of_lt hWZ; omega⟩,
      le_of_covBy_aux hcov d hXZ.ne_bot (sup_le hXY (span_le.mpr (by simpa))) (by omega)]
/-- Remark 3.4 (L368–373): irredundant covering/incomparable inequalities for $\mathcal{P}_q^n$. -/
theorem mem_qRankPolytope_iff_irredundant_constraints {v : Submodule F E → ℝ} :
    v ∈ qRankPolytope F E ↔ (∀ X, 0 ≤ v X) ∧ (∀ X, v X ≤ Module.finrank F X) ∧
      (∀ ⦃X Y : Submodule F E⦄, X ≠ ⊥ → Y ≠ ⊥ → X ⋖ Y → v X - v Y ≤ 0) ∧
      (∀ ⦃X Y : Submodule F E⦄, ¬ X ≤ Y → ¬ Y ≤ X → v (X ⊔ Y) + v (X ⊓ Y) - v X - v Y ≤ 0) := by
  rw [mem_qRankPolytope_iff_constraints]
  refine ⟨fun ⟨h0, hd, hm, hs⟩ ↦ ⟨h0, hd, fun _ _ _ _ h ↦ hm h.le, fun _ _ _ _ ↦ hs _ _⟩,
    fun ⟨h0, hd, hcov, hinc⟩ ↦ ⟨h0, hd, fun X Y hXY ↦ ?_, fun X Y ↦ ?_⟩⟩
  · by_cases hX : X = ⊥
    · subst hX; have h := hd ⊥; rw [finrank_bot, Nat.cast_zero] at h; linarith [h0 ⊥, h0 Y]
    · exact le_of_covBy_aux hcov _ hX hXY rfl
  · by_cases hXY : X ≤ Y; · rw [sup_eq_right.mpr hXY, inf_eq_left.mpr hXY]; linarith
    · by_cases hYX : Y ≤ X; · rw [sup_eq_left.mpr hYX, inf_eq_right.mpr hYX]; linarith
      · exact hinc hXY hYX
end QRankBasic
/-- The reduced $q$-rank polytope $\bar{\mathcal{P}}_q^n$ on nonzero subspaces (L376–380). -/
def reducedQRankPolytope (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    [FiniteDimensional F E] : Set ({X : Submodule F E // X ≠ ⊥} → ℝ) :=
  reducedPointOfQPolymatroid '' Set.univ
private def restrictNonzeroCLM (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E] :
    (Submodule F E → ℝ) →L[ℝ] ({X : Submodule F E // X ≠ ⊥} → ℝ) :=
  ContinuousLinearMap.pi fun X ↦ ContinuousLinearMap.proj X.1
section ReducedProperties
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
theorem reducedQRankPolytope_def :
    reducedQRankPolytope F E = reducedPointOfQPolymatroid (F := F) (E := E) '' Set.univ := by rfl
theorem mem_reducedQRankPolytope_iff {w : {X : Submodule F E // X ≠ ⊥} → ℝ} :
    w ∈ reducedQRankPolytope F E ↔
      ∃ v ∈ qRankPolytope F E, ∀ X : {X : Submodule F E // X ≠ ⊥}, w X = v X.1 := by
  rw [reducedQRankPolytope_def]
  exact ⟨fun ⟨M, _, hw⟩ ↦ ⟨M.rk, ⟨M, rfl⟩, fun X ↦ by rw [← hw]; rfl⟩,
    fun ⟨_, ⟨M, rfl⟩, hw⟩ ↦ ⟨M, Set.mem_univ M, funext fun X ↦ (hw X).symm⟩⟩
theorem reducedPointOfQPolymatroid_mem_reducedQRankPolytope (M : QPolymatroid F E) :
    reducedPointOfQPolymatroid M ∈ reducedQRankPolytope F E := ⟨M, Set.mem_univ M, rfl⟩
theorem reducedPointOfQMatroid_mem_reducedQRankPolytope (M : QMatroid F E) :
    reducedPointOfQMatroid M ∈ reducedQRankPolytope F E :=
  reducedPointOfQMatroid_eq_reducedPointOfQPolymatroid M ▸
    reducedPointOfQPolymatroid_mem_reducedQRankPolytope _
/-- `vanishBotEquiv` identifies `{v : vanishBotSubmodule F E | v.1 ∈ qRankPolytope F E}` with
`reducedQRankPolytope F E` (L376–378). -/
theorem vanishBotEquiv_image_qRankPolytope :
    vanishBotEquiv '' {v : vanishBotSubmodule F E | v.1 ∈ qRankPolytope F E} =
      reducedQRankPolytope F E := by
  ext w; rw [Set.mem_image, mem_reducedQRankPolytope_iff]
  exact ⟨fun ⟨⟨v, _⟩, hv, hw⟩ ↦ ⟨v, hv, fun X ↦ (congrFun hw X).symm⟩,
    fun ⟨v, hv, hw⟩ ↦ ⟨⟨v, rk_bot_of_mem_qRankPolytope hv⟩, hv, funext fun X ↦ (hw X).symm⟩⟩
/-- Remark 3.2 for $\bar{\mathcal{P}}_q^n$: integer points correspond to $q$-matroids. -/
theorem mem_reducedQRankPolytope_int_iff_exists_qMatroid
    {w : {X : Submodule F E // X ≠ ⊥} → ℝ} :
    (w ∈ reducedQRankPolytope F E ∧ ∀ X, ∃ k : ℤ, w X = k) ↔
      ∃ M : QMatroid F E, w = reducedPointOfQMatroid M := by
  refine ⟨fun ⟨hw, hint⟩ ↦ ?_, fun ⟨M, hM⟩ ↦
    hM ▸ ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope M, fun X ↦ ⟨M.rk X.1, by simp⟩⟩⟩
  obtain ⟨v, hv, hwv⟩ := mem_reducedQRankPolytope_iff.mp hw
  obtain ⟨M, rfl⟩ := mem_qRankPolytope_int_iff_exists_qMatroid.mp ⟨hv, fun X ↦
    if hX : X = ⊥ then ⟨0, by rw [hX, rk_bot_of_mem_qRankPolytope hv, Int.cast_zero]⟩
    else let ⟨k, hk⟩ := hint ⟨X, hX⟩; ⟨k, (hwv ⟨X, hX⟩).symm.trans hk⟩⟩
  exact ⟨M, funext hwv⟩
private lemma reducedQRankPolytope_eq_image :
    reducedQRankPolytope F E = restrictNonzeroCLM F E '' qRankPolytope F E := by
  ext w; rw [mem_reducedQRankPolytope_iff, Set.mem_image]
  exact ⟨fun ⟨v, hv, hw⟩ ↦ ⟨v, hv, funext fun X ↦ (hw X).symm⟩,
    fun ⟨v, hv, hw⟩ ↦ ⟨v, hv, fun X ↦ (congrFun hw X).symm⟩⟩
/-- Convexity of $\mathcal{P}_q^n$. -/
theorem convex_qRankPolytope : Convex ℝ (qRankPolytope F E) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab; rw [mem_qRankPolytope_iff_isQRankFunction] at hv₁ hv₂ ⊢
  obtain rfl : b = 1 - a := (by linarith); exact hv₁.convex_combo hv₂ ha (by linarith)
/-- Convexity of $\bar{\mathcal{P}}_q^n$. -/
theorem convex_reducedQRankPolytope : Convex ℝ (reducedQRankPolytope F E) := by
  rw [reducedQRankPolytope_eq_image]
  exact convex_qRankPolytope.linear_image (restrictNonzeroCLM F E).toLinearMap
/-- Closedness of $\mathcal{P}_q^n$ as an intersection of closed half-spaces. -/
theorem isClosed_qRankPolytope : IsClosed (qRankPolytope F E) := by
  rw [show qRankPolytope F E = (⋂ X, {v : Submodule F E → ℝ | 0 ≤ v X}) ∩
      (⋂ X, {v | v X ≤ Module.finrank F X}) ∩ (⋂ (X) (Y) (_ : X ≤ Y), {v | v X - v Y ≤ 0}) ∩
      (⋂ X, ⋂ Y, {v | v (X ⊔ Y) + v (X ⊓ Y) - v X - v Y ≤ 0}) by
    ext v; rw [mem_qRankPolytope_iff_constraints]
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, and_assoc]]
  refine (((IsClosed.inter ?_ ?_).inter ?_).inter ?_) <;>
    (repeat' refine isClosed_iInter fun _ ↦ ?_) <;> exact isClosed_le (by fun_prop) (by fun_prop)
/-- Compactness of $\mathcal{P}_q^n$ inside $\prod_X [0, \dim X]$. -/
theorem isCompact_qRankPolytope : IsCompact (qRankPolytope F E) :=
  (isCompact_univ_pi fun X : Submodule F E ↦
    (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) (Module.finrank F X)))).of_isClosed_subset
    isClosed_qRankPolytope fun v hv X _ ↦ by
      rw [mem_qRankPolytope_iff_isQRankFunction, isQRankFunction_iff] at hv; exact hv.1 X
/-- Compactness of $\bar{\mathcal{P}}_q^n$. -/
theorem isCompact_reducedQRankPolytope : IsCompact (reducedQRankPolytope F E) := by
  rw [reducedQRankPolytope_eq_image]
  exact isCompact_qRankPolytope.image (restrictNonzeroCLM F E).continuous
/-- Boundedness of $\mathcal{P}_q^n$ over a finite division ring `F`. -/
theorem isBounded_qRankPolytope [Finite F] : Bornology.IsBounded (qRankPolytope F E) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype (Submodule F E)
  exact isCompact_qRankPolytope.isBounded
/-- Boundedness of $\bar{\mathcal{P}}_q^n$ over a finite division ring `F`. -/
theorem isBounded_reducedQRankPolytope [Finite F] :
    Bornology.IsBounded (reducedQRankPolytope F E) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype {X : Submodule F E // X ≠ ⊥}
  exact isCompact_reducedQRankPolytope.isBounded
end ReducedProperties
end QRankPolytope

/-! ### 3. Full-Dimensionality of $\bar{\mathcal{P}}_q^n$ and $\mathcal{P}_q^n$ -/

section Dimension
/-- Strict interior $q$-rank witness $\rho(X) = \frac{\dim(X)}{\dim(X) + 1}$ (Prop. 3.5, L389). -/
noncomputable def interiorRankFn (F E : Type*) [DivisionRing F] [AddCommGroup E] [Module F E]
    (X : Submodule F E) : ℝ := (Module.finrank F X : ℝ) / ((Module.finrank F X : ℝ) + 1)
@[simp] theorem interiorRankFn_apply {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E]
    (X : Submodule F E) :
    interiorRankFn F E X = (Module.finrank F X : ℝ) / ((Module.finrank F X : ℝ) + 1) := by rfl
theorem interiorRankFn_bot {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] :
    interiorRankFn F E ⊥ = 0 := by simp
private lemma div_add_one_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : a / (a + 1) < b / (b + 1) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
private noncomputable def extendNonzeroCLM (F E : Type*) [DivisionRing F] [AddCommGroup E]
    [Module F E] : ({X : Submodule F E // X ≠ ⊥} → ℝ) →L[ℝ] (Submodule F E → ℝ) := by
  classical
  exact ContinuousLinearMap.pi fun X ↦ if h : X = ⊥ then 0 else ContinuousLinearMap.proj ⟨X, h⟩
section DimTheorems
variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]
/-- Strict submodularity of `interiorRankFn` via `(x - z)(z - y) < 0` (Prop. 3.5, L389–399). -/
theorem interiorRankFn_strict_submodular {X Y : Submodule F E} (hXY : ¬ X ≤ Y) (hYX : ¬ Y ≤ X) :
    interiorRankFn F E (X ⊔ Y) + interiorRankFn F E (X ⊓ Y) <
      interiorRankFn F E X + interiorRankFn F E Y := by
  have hlt {A B : Submodule F E} (hle : B ≤ A) (h : ¬ A ≤ B) :
      (Module.finrank F B : ℝ) < Module.finrank F A :=
    Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge hle h))
  have hzx := hlt inf_le_left fun h ↦ hXY (h.trans inf_le_right)
  have hzy := hlt inf_le_right fun h ↦ hYX (h.trans inf_le_left)
  have hg : (Module.finrank F ↥(X ⊔ Y) : ℝ) + Module.finrank F ↥(X ⊓ Y) =
      (Module.finrank F X : ℝ) + Module.finrank F Y := by
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X Y
  set x : ℝ := (Module.finrank F X : ℝ); set y : ℝ := (Module.finrank F Y : ℝ)
  set z : ℝ := (Module.finrank F ↥(X ⊓ Y) : ℝ); set t : ℝ := (Module.finrank F ↥(X ⊔ Y) : ℝ)
  have : 0 ≤ x := Nat.cast_nonneg _; have : 0 ≤ y := Nat.cast_nonneg _
  have : 0 ≤ z := Nat.cast_nonneg _; simp only [interiorRankFn_apply]; rw [← sub_pos]
  rw [show (x / (x + 1) + y / (y + 1)) - (t / (t + 1) + z / (z + 1)) =
      -(x + y + 2) * ((x - z) * (z - y)) / ((t + 1) * (z + 1) * (x + 1) * (y + 1)) by
    rw [show t = x + y - z by linarith]; field_simp [show x + 1 ≠ 0 by linarith,
      show y + 1 ≠ 0 by linarith, show z + 1 ≠ 0 by linarith, show x + y - z + 1 ≠ 0 by linarith]
    ring]
  exact div_pos (mul_pos_of_neg_of_neg (by linarith)
    (mul_neg_of_pos_of_neg (by linarith) (by linarith))) (by positivity)
/-- `interiorRankFn F E` is a $q$-rank function (Proposition 3.5, L389–399). -/
theorem isQRankFunction_interiorRankFn : IsQRankFunction (interiorRankFn F E) := by
  rw [← mem_qRankPolytope_iff_isQRankFunction, mem_qRankPolytope_iff_irredundant_constraints]
  refine ⟨fun X ↦ div_nonneg (Nat.cast_nonneg _) (by positivity), fun X ↦ div_le_self
      (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank F X)]),
    fun X Y _ _ hcov ↦ sub_nonpos.mpr (div_add_one_lt (Nat.cast_nonneg _)
      (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt hcov.lt))).le,
    fun X Y hXY hYX ↦ by linarith [interiorRankFn_strict_submodular hXY hYX]⟩
/-- Over a finite division ring `F`, `(fun X ↦ interiorRankFn F E X.1)` lies in
`interior (reducedQRankPolytope F E)` (Proposition 3.5, L400). -/
theorem interiorRankFn_mem_interior_reducedQRankPolytope [Finite F] :
    (fun X : {X : Submodule F E // X ≠ ⊥} ↦ interiorRankFn F E X.1) ∈
      interior (reducedQRankPolytope F E) := by
  have : Finite E := Module.finite_of_finite F
  let N := {X : Submodule F E // X ≠ ⊥}; let π := extendNonzeroCLM F E
  let V₀ : Set (Submodule F E → ℝ) := (⋂ X : N, {v | 0 < v X.1}) ∩
    (⋂ X : N, {v | v X.1 < Module.finrank F X.1}) ∩
    (⋂ (X : N) (Y : N) (_ : X.1 ⋖ Y.1), {v | v X.1 - v Y.1 < 0}) ∩
    (⋂ (X) (Y) (_ : ¬ X ≤ Y) (_ : ¬ Y ≤ X), {v | v (X ⊔ Y) + v (X ⊓ Y) - v X - v Y < 0})
  have hV₀ : IsOpen V₀ := by
    refine (((IsOpen.inter ?_ ?_).inter ?_).inter ?_) <;>
      (repeat' refine isOpen_iInter_of_finite fun _ ↦ ?_) <;>
      exact isOpen_lt (by fun_prop) (by fun_prop)
  refine mem_interior.mpr ⟨π ⁻¹' V₀, fun w hw ↦ ?_, hV₀.preimage π.continuous, ?_⟩
  · simp only [Set.mem_preimage, V₀, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hw
    rcases hw with ⟨⟨⟨h0, hd⟩, hc⟩, hs⟩
    exact mem_reducedQRankPolytope_iff.mpr ⟨π w, mem_qRankPolytope_iff_irredundant_constraints.mpr
      ⟨fun X ↦ if hX : X = ⊥ then by simp [π, extendNonzeroCLM, hX] else (h0 ⟨X, hX⟩).le,
       fun X ↦ if hX : X = ⊥ then by simp [π, extendNonzeroCLM, hX] else (hd ⟨X, hX⟩).le,
       fun X Y hX hY hcov ↦ (hc ⟨X, hX⟩ ⟨Y, hY⟩ hcov).le,
       fun X Y hXY hYX ↦ (hs X Y hXY hYX).le⟩, fun X ↦ by simp [π, extendNonzeroCLM, X.2]⟩
  · have hext : π (fun X ↦ interiorRankFn F E X.1) = interiorRankFn F E :=
      funext fun Z ↦ by by_cases hZ : Z = ⊥ <;> simp [π, extendNonzeroCLM, hZ]
    have hpos (X : N) : (1 : ℝ) ≤ Module.finrank F X.1 :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero fun h0 ↦ X.2 (finrank_eq_zero.mp h0))
    simp only [Set.mem_preimage, hext, V₀, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨⟨⟨fun X ↦ div_pos (by linarith [hpos X]) (by positivity),
      fun X ↦ div_lt_self (by linarith [hpos X]) (by linarith [hpos X])⟩,
      fun X Y hcov ↦ sub_neg.mpr <| div_add_one_lt (Nat.cast_nonneg _)
        (Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt hcov.lt))⟩,
      fun X Y hXY hYX ↦ by linarith [interiorRankFn_strict_submodular hXY hYX]⟩
/-- Nonemptiness of the interior of $\bar{\mathcal{P}}_q^n$ over a finite division ring `F`. -/
theorem reducedQRankPolytope_interior_nonempty [Finite F] :
    (interior (reducedQRankPolytope F E)).Nonempty :=
  ⟨_, interiorRankFn_mem_interior_reducedQRankPolytope⟩
/-- The vector span of $\bar{\mathcal{P}}_q^n$ is the entire ambient space. -/
theorem reducedQRankPolytope_vectorSpan_eq_top [Finite F] :
    vectorSpan ℝ (reducedQRankPolytope F E) = ⊤ := by
  have : Finite E := Module.finite_of_finite F; let N := {X : Submodule F E // X ≠ ⊥}
  cases nonempty_fintype N; set x₀ : N → ℝ := fun X ↦ interiorRankFn F E X.1
  have hx₀ := interiorRankFn_mem_interior_reducedQRankPolytope (F := F) (E := E)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  rw [eq_top_iff]; intro u _; set t : ℝ := (ε / 2) / (‖u‖ + 1); have ht : 0 < t := by positivity
  have hmem : x₀ + t • u ∈ reducedQRankPolytope F E := hball <| by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le,
      show t * ‖u‖ = ε / 2 * (‖u‖ / (‖u‖ + 1)) by simp [t]; ring]
    nlinarith [(div_lt_one (by positivity : (0 : ℝ) < ‖u‖ + 1)).mpr (by linarith [norm_nonneg u])]
  have hvsub := vsub_mem_vectorSpan ℝ hmem (interior_subset hx₀)
  rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
  simpa [smul_smul, inv_mul_cancel₀ ht.ne'] using
    (vectorSpan ℝ (reducedQRankPolytope F E)).smul_mem t⁻¹ hvsub
/-- Proposition 3.5 (`\label{prop:dimension}`, L385–401):
$\dim(\bar{\mathcal{P}}_q^n) = |\mathcal{L}(E)^\ast| = T - 1$. -/
theorem reducedQRankPolytope_finrank_vectorSpan [Finite F] [Fintype {X : Submodule F E // X ≠ ⊥}] :
    Module.finrank ℝ (vectorSpan ℝ (reducedQRankPolytope F E)) =
      Fintype.card {X : Submodule F E // X ≠ ⊥} := by
  rw [reducedQRankPolytope_vectorSpan_eq_top, finrank_top, Module.finrank_pi]
/-- Remark 3.9 (L523–525): $\dim(\mathcal{P}_q^n) = |\mathcal{L}(E)| - 1 = T - 1$. -/
theorem qRankPolytope_finrank_vectorSpan [Finite F] [Fintype (Submodule F E)] :
    Module.finrank ℝ (vectorSpan ℝ (qRankPolytope F E)) = Fintype.card (Submodule F E) - 1 := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype {X : Submodule F E // X ≠ ⊥}
  let H := vanishBotSubmodule F E; let S : Set H := {v : H | v.1 ∈ qRankPolytope F E}
  have himg : Subtype.val '' S = qRankPolytope F E := Set.ext fun v ↦
    ⟨fun ⟨⟨_, _⟩, hv, rfl⟩ ↦ hv, fun hv ↦ ⟨⟨v, rk_bot_of_mem_qRankPolytope hv⟩, hv, rfl⟩⟩
  have himg2 : vanishBotEquiv '' S = reducedQRankPolytope F E := vanishBotEquiv_image_qRankPolytope
  have h1 := congrArg (fun V : Submodule ℝ (Submodule F E → ℝ) ↦ Module.finrank ℝ V) <| by
    simpa [himg] using AffineMap.map_vectorSpan (k := ℝ) H.subtype.toAffineMap (s := S)
  have h2 := congrArg (fun V : Submodule ℝ _ ↦ Module.finrank ℝ V) <| by
    simpa [himg2] using
      AffineMap.map_vectorSpan (k := ℝ) vanishBotEquiv.toLinearMap.toAffineMap (s := S)
  rw [← (Submodule.equivMapOfInjective _ H.injective_subtype _).finrank_eq] at h1
  rw [← (Submodule.equivMapOfInjective _ vanishBotEquiv.injective _).finrank_eq] at h2
  rw [← h1, h2, reducedQRankPolytope_finrank_vectorSpan, card_nonzeroSubspace_eq_sub_one]
end DimTheorems
end Dimension

/-! ### 4. Integer Points Are Vertices & No Interior Lattice Points (Theorem 3.8 & Remark 3.9) -/

section IntegerVertices
variable {F E : Type*} [DivisionRing F] [Finite F]
  [AddCommGroup E] [Module F E] [FiniteDimensional F E]
/-- Theorem 3.8 (`\label{thm:integer_vertices}`, L481–519): for every $q$-matroid `M`,
`reducedPointOfQMatroid M` is an exposed point of $\bar{\mathcal{P}}_q^n$ via a
dimension-monotone lower-triangular system of $T - 1$ supporting hyperplanes with $\pm 1$
diagonal and nonzero determinant. -/
theorem reducedPointOfQMatroid_mem_exposedPoints (M : QMatroid F E) :
    reducedPointOfQMatroid M ∈ (reducedQRankPolytope F E).exposedPoints ℝ := by
  have : Finite E := Module.finite_of_finite F; classical
  let N := {X : Submodule F E // X ≠ ⊥}; cases nonempty_fintype N; let m := Fintype.card N
  let e₀ : Fin m ≃ N := (Fintype.equivFin N).symm
  let e : Fin m ≃ N := (Tuple.sort (fun i : Fin m ↦ Module.finrank F (e₀ i).1)).trans e₀
  have hmono : Monotone fun i : Fin m ↦ Module.finrank F (e i).1 :=
    Tuple.monotone_sort (fun i : Fin m ↦ Module.finrank F (e₀ i).1)
  let bIdx (i : Fin m) (hrk : M.rk (e i).1 ≠ 0) : Fin m := e.symm
    ⟨(M.exists_isBasis (e i).1).choose, fun h0 ↦
      hrk (by rw [← (M.exists_isBasis (e i).1).choose_spec.2.2, h0, M.rk_bot])⟩
  have hb_lt (i : Fin m) (hd : ¬ M.IsIndep (e i).1) (hrk : M.rk (e i).1 ≠ 0) : bIdx i hrk < i :=
    lt_of_not_ge fun hij ↦ not_lt_of_ge (hmono hij) <| by
      have hs := (M.exists_isBasis (e i).1).choose_spec; dsimp only [bIdx]
      rw [Equiv.apply_symm_apply]
      exact Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne hs.1 fun h ↦ hd (h ▸ hs.2.1))
  let A : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
    if M.IsIndep (e i).1 then (if j = i then 1 else 0)
    else if hrk : M.rk (e i).1 = 0 then (if j = i then -1 else 0)
    else (if j = bIdx i hrk then 1 else 0) - (if j = i then 1 else 0)
  let b : Fin m → ℝ := fun i ↦ if M.IsIndep (e i).1 then (Module.finrank F (e i).1 : ℝ) else 0
  have hlow : A.IsLowerTriangular := fun i j hij ↦ by
    have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij; simp only [A, Matrix.of_apply]
    by_cases hind : M.IsIndep (e i).1; · simp [hind, hij'.ne']
    by_cases hrk : M.rk (e i).1 = 0; · simp [hind, hrk, hij'.ne']
    simp [hind, hrk, hij'.ne', ((hb_lt i hind hrk).trans hij').ne']
  have hdet : A.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular A hlow]; refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    simp only [A, Matrix.of_apply]; by_cases hind : M.IsIndep (e i).1; · simp [hind]
    by_cases hrk : M.rk (e i).1 = 0; · simp [hind, hrk]
    simp [hind, hrk, (hb_lt i hind hrk).ne']
  have hA_eval (u : N → ℝ) (i : Fin m) : A.mulVec (u ∘ e) i =
      if M.IsIndep (e i).1 then u (e i) else if hrk : M.rk (e i).1 = 0 then -u (e i)
      else u (e (bIdx i hrk)) - u (e i) := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Function.comp_apply]
    split_ifs <;> simp [sub_mul, Finset.sum_sub_distrib]
  have hrow_eq : A.mulVec (reducedPointOfQMatroid M ∘ e) = b := funext fun i ↦ by
    rw [hA_eval]; split_ifs with hind hrk
    exacts [by simp [b, hind, hind.rk_eq_finrank], by simp [b, hind, hrk],
      by simp [b, hind, bIdx, (M.exists_isBasis (e i).1).choose_spec.2.2]]
  have hrow_le w (hw : w ∈ reducedQRankPolytope F E) (i : Fin m) : A.mulVec (w ∘ e) i ≤ b i := by
    rw [hA_eval]; obtain ⟨v, hv, hwv⟩ := mem_reducedQRankPolytope_iff.mp hw
    obtain ⟨hv0, hvd, hvm, -⟩ := mem_qRankPolytope_iff_constraints.mp hv
    split_ifs with hind hrk
    exacts [by simpa [b, hind, hwv] using hvd (e i).1,
      by simp only [b, hind, hwv, ↓reduceIte]; linarith [hv0 (e i).1],
      by simpa [b, hind, hwv, bIdx] using hvm (M.exists_isBasis (e i).1).choose_spec.1]
  let l : StrongDual ℝ (N → ℝ) := ∑ i, ∑ j, A i j • ContinuousLinearMap.proj (R := ℝ) (e j)
  have hl_eval (w : N → ℝ) : l w = ∑ i : Fin m, A.mulVec (w ∘ e) i := by
    simp [l, Matrix.mulVec, dotProduct]
  refine ⟨reducedPointOfQMatroid_mem_reducedQRankPolytope M, l, fun w hw ↦ ⟨?_, fun hge ↦ ?_⟩⟩
  · rw [hl_eval, hl_eval, hrow_eq]; exact Finset.sum_le_sum fun i _ ↦ hrow_le w hw i
  · rw [hl_eval, hl_eval, hrow_eq] at hge
    have hvec := Matrix.mulVec_injective_of_det_ne_zero hdet <| hrow_eq ▸ funext fun i ↦
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hrow_le w hw j).mp
        (le_antisymm (Finset.sum_le_sum fun j _ ↦ hrow_le w hw j) hge) i (Finset.mem_univ i)
    exact funext fun X ↦ by simpa using congrFun hvec (e.symm X)
/-- Theorem 3.8 (`\label{thm:integer_vertices}`, L481–519): every $q$-matroid yields an extreme
point of $\bar{\mathcal{P}}_q^n$. -/
theorem reducedPointOfQMatroid_mem_extremePoints (M : QMatroid F E) :
    reducedPointOfQMatroid M ∈ (reducedQRankPolytope F E).extremePoints ℝ :=
  exposedPoints_subset_extremePoints (reducedPointOfQMatroid_mem_exposedPoints M)
/-- Remark 3.9 (L523–525): every $q$-matroid yields an exposed point of $\mathcal{P}_q^n$. -/
theorem pointOfQMatroid_mem_exposedPoints (M : QMatroid F E) :
    pointOfQMatroid M ∈ (qRankPolytope F E).exposedPoints ℝ := by
  obtain ⟨_, l, hl⟩ := reducedPointOfQMatroid_mem_exposedPoints M; let π := restrictNonzeroCLM F E
  refine ⟨pointOfQMatroid_mem_qRankPolytope M, l.comp π, fun v hv ↦ ?_⟩
  obtain ⟨hle, heq⟩ := hl (π v) (mem_reducedQRankPolytope_iff.mpr ⟨v, hv, fun _ ↦ rfl⟩)
  have hπ : π (pointOfQMatroid M) = reducedPointOfQMatroid M := rfl
  refine ⟨by simpa [hπ] using hle, fun hge ↦ ?_⟩; have hw_eq := heq (by simpa [hπ] using hge)
  ext X; exact if hX : X = ⊥ then by subst hX; simp [rk_bot_of_mem_qRankPolytope hv]
    else congrFun hw_eq ⟨X, hX⟩
/-- Remark 3.9 (L523–525): every $q$-matroid yields an extreme point of $\mathcal{P}_q^n$. -/
theorem pointOfQMatroid_mem_extremePoints (M : QMatroid F E) :
    pointOfQMatroid M ∈ (qRankPolytope F E).extremePoints ℝ :=
  exposedPoints_subset_extremePoints (pointOfQMatroid_mem_exposedPoints M)
/-- Consequence of Theorem 3.8 (L521): when `Nontrivial E`, no $q$-matroid point lies in
`interior (reducedQRankPolytope F E)`. -/
theorem reducedPointOfQMatroid_notMem_interior [Nontrivial E] (M : QMatroid F E) :
    reducedPointOfQMatroid M ∉ interior (reducedQRankPolytope F E) := by
  intro hmem; have : Finite E := Module.finite_of_finite F; let N := {X : Submodule F E // X ≠ ⊥}
  cases nonempty_fintype N; set p := reducedPointOfQMatroid M
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hmem)
  let d : N → ℝ := fun _ ↦ ε / 2
  have hd : ‖d‖ < ε := (pi_norm_lt_iff hε).mpr fun _ ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (half_pos hε)]; exact half_lt_self hε
  have hpt := (mem_extremePoints.mp (reducedPointOfQMatroid_mem_extremePoints M)).2 (p + d)
    (hball <| by simpa [Metric.mem_ball, dist_eq_norm] using hd) (p - d)
    (hball <| by simpa [Metric.mem_ball, dist_eq_norm] using hd)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext X; simp [p, d]; ring⟩
  have hval := congrFun hpt.1 ⟨⊤, top_ne_bot⟩; simp only [Pi.add_apply, d] at hval; linarith
/-- No point with integer coordinates lies in `interior (reducedQRankPolytope F E)` when
`Nontrivial E` (L521). -/
theorem not_mem_interior_reducedQRankPolytope_of_int [Nontrivial E]
    {w : {X : Submodule F E // X ≠ ⊥} → ℝ} (hint : ∀ X, ∃ k : ℤ, w X = k) :
    w ∉ interior (reducedQRankPolytope F E) := fun hmem ↦ by
  obtain ⟨M, rfl⟩ :=
    mem_reducedQRankPolytope_int_iff_exists_qMatroid.mp ⟨interior_subset hmem, hint⟩
  exact reducedPointOfQMatroid_notMem_interior M hmem
end IntegerVertices

end Papers.arxiv_2505_08018
