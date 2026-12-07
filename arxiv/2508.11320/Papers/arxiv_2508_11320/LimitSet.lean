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

public import Papers.arxiv_2508_11320.ClosureUniqueness
public import PaperLib.Algebra.VectorLattice.OrthogonallyAdditive
public import PaperLib.Analysis.BanachLattice.LocallySolid.Basic
public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Algebra.Order.Group

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rough `c`-Limit Sets of Nets in Riesz Spaces

This module formalizes the Dedekind-complete order `limsup` characterization of rough convergence
from Section 2 and all definitions, propositions, theorems, remarks, and statement-discrepancy
counterexamples from Section 4 ("Rough $\mathbb{c}$-limit points of nets") of Abdullah Aydın,
Mehmet Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz spaces* (`arXiv:2508.11320v1`).

## Main declarations

- `Papers.arxiv_2508_11320.IsOrderLimsup`,
  `Papers.arxiv_2508_11320.roughConverges_veryStrongOrder_iff_isOrderLimsup`,
  `Papers.arxiv_2508_11320.roughConverges_not_iff_isOrderLimsup`
- `Papers.arxiv_2508_11320.roughLimitSet`, `Papers.arxiv_2508_11320.roughLimitSet_mono`,
  `Papers.arxiv_2508_11320.roughLimitSet_abs_sub_le`,
  `Papers.arxiv_2508_11320.roughLimitSet_zero_subsingleton`,
  `Papers.arxiv_2508_11320.hasUniqueRoughLimits_zero`,
  `Papers.arxiv_2508_11320.roughLimitSet_sSup_le`,
  `Papers.arxiv_2508_11320.roughLimitSet_eq_orderBall_of_converges`,
  `Papers.arxiv_2508_11320.roughLimitSet_const_eq`,
  `Papers.arxiv_2508_11320.roughLimitSet_bound_sharp`,
  `Papers.arxiv_2508_11320.roughLimitSet_bound_fails_without_closed_cone`
- `Papers.arxiv_2508_11320.roughLimitSet_subset_of_isSubnet`,
  `Papers.arxiv_2508_11320.exists_roughLimitSet_nonempty_of_isOrderBoundedSet`,
  `Papers.arxiv_2508_11320.isOrderBoundedSet_of_tendstoDown_roughLimitSet_nonempty`
- `Papers.arxiv_2508_11320.not_isCClosed_roughLimitSet_of_linear_lattice`,
  `Papers.arxiv_2508_11320.not_isCClosed_roughLimitSet_of_closed_cone`,
  `Papers.arxiv_2508_11320.isCClosed_roughLimitSet_zero`,
  `Papers.arxiv_2508_11320.isClosed_roughLimitSet_locallySolid`,
  `Papers.arxiv_2508_11320.isCClosed_roughLimitSet_locallySolid`,
  `Papers.arxiv_2508_11320.isLocallySolid_of_full_lattice`,
  `Papers.arxiv_2508_11320.isClosed_roughLimitSet_of_topological_full_lattice`,
  `Papers.arxiv_2508_11320.isCClosed_roughLimitSet_of_topological_full_lattice`,
  `Papers.arxiv_2508_11320.isCClosed_roughLimitSet_ofOrder`,
  `Papers.arxiv_2508_11320.isCClosed_roughLimitSet_ofOrderTendsto`
- `Papers.arxiv_2508_11320.roughLimitSet_convex_comb`,
  `Papers.arxiv_2508_11320.roughLimitSet_convex`,
  `Papers.arxiv_2508_11320.roughLimitSet_not_convex_without_linearity`,
  `Papers.arxiv_2508_11320.subset_roughLimitSet_of_abs_le`,
  `Papers.arxiv_2508_11320.exists_subset_roughLimitSet_of_isOrderBoundedSet`
- `Papers.arxiv_2508_11320.mem_roughLimitSet_of_orderConverges`,
  `Papers.arxiv_2508_11320.mem_roughLimitSet_of_orderTendsto`,
  `Papers.arxiv_2508_11320.mem_roughLimitSet_of_veryStrongOrderTendsto`
- `Papers.arxiv_2508_11320.roughLimitSet_eq_of_abs_sub_converges`,
  `Papers.arxiv_2508_11320.roughLimitSet_eq_of_abs_sub_converges_of_linear`,
  `Papers.arxiv_2508_11320.map_mem_roughLimitSet_of_positiveLinearMap`,
  `Papers.arxiv_2508_11320.intendedDomain_banachLattice_witness`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 2, `limsup` characterization (lines 127–130): `IsOrderLimsup`,
    `roughConverges_veryStrongOrder_iff_isOrderLimsup`, `roughConverges_not_iff_isOrderLimsup`
  - Section 4, Definition (line 379) & Proposition 4.1 (lines 382–384):
    `roughLimitSet`, `roughLimitSet_mono`
  - Section 4, Theorem 4.2 & `r = 0` corollary (lines 386–409):
    `roughLimitSet_abs_sub_le`, `roughLimitSet_zero_subsingleton`, `hasUniqueRoughLimits_zero`,
    `roughLimitSet_sSup_le`, `roughLimitSet_eq_orderBall_of_converges`, `roughLimitSet_const_eq`,
    `roughLimitSet_bound_sharp`, `roughLimitSet_bound_fails_without_closed_cone`
  - Section 4, Theorem 4.3 (lines 411–413) & Theorem 4.4
    (lines 417–433): `roughLimitSet_subset_of_isSubnet`,
    `exists_roughLimitSet_nonempty_of_isOrderBoundedSet`,
    `isOrderBoundedSet_of_tendstoDown_roughLimitSet_nonempty`
  - Section 4, Proposition 4.5 (lines 435–449):
    `not_isCClosed_roughLimitSet_of_linear_lattice`,
    `not_isCClosed_roughLimitSet_of_closed_cone`, `isCClosed_roughLimitSet_zero`,
    `isClosed_roughLimitSet_locallySolid`, `isCClosed_roughLimitSet_locallySolid`,
    `isLocallySolid_of_full_lattice`, `isClosed_roughLimitSet_of_topological_full_lattice`,
    `isCClosed_roughLimitSet_of_topological_full_lattice`, `isCClosed_roughLimitSet_ofOrder`,
    `isCClosed_roughLimitSet_ofOrderTendsto`
  - Section 4, Theorem (lines 451–471) & Remark (lines 473–479): `roughLimitSet_convex_comb`,
    `roughLimitSet_convex`, `roughLimitSet_not_convex_without_linearity`,
    `subset_roughLimitSet_of_abs_le`, `exists_subset_roughLimitSet_of_isOrderBoundedSet`
  - Section 4, Theorem 4.8 (lines 482–488), Theorem (lines 490–500), &
    Theorem (lines 503–513): `mem_roughLimitSet_of_orderConverges`,
    `mem_roughLimitSet_of_orderTendsto`, `mem_roughLimitSet_of_veryStrongOrderTendsto`,
    `roughLimitSet_eq_of_abs_sub_converges`, `roughLimitSet_eq_of_abs_sub_converges_of_linear`,
    `map_mem_roughLimitSet_of_positiveLinearMap`

## Formalization Notes

See `README.md#formalization-notes` for Section 2 `limsup` characterization (lines 127–130),
Theorem 4.2 (line 386), Proposition 4.5 (line 435), and the unlabelled
convexity theorem (line 451).
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology PaperLib
open scoped PaperLib.Order

universe u w

private lemma tendsto_fst_atTop {A B : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] :
    Tendsto (Prod.fst : A × B → A) atTop atTop :=
  tendsto_atTop.mpr fun α ↦
    Filter.eventually_atTop.mpr ⟨(α, Classical.arbitrary B), fun _ hp ↦ hp.1⟩

private lemma tendsto_snd_atTop {A B : Type*} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B] :
    Tendsto (Prod.snd : A × B → B) atTop atTop :=
  tendsto_atTop.mpr fun β ↦
    Filter.eventually_atTop.mpr ⟨(Classical.arbitrary A, β), fun _ hp ↦ hp.2⟩

/-! ### Order `limsup` Characterization in Dedekind Complete Riesz Spaces -/

/-- An element `l : E` is the order limit superior (`limsup`) of a net `u : A → E` in a preordered
space if there exists a family `s : A → E` of tail least upper bounds `IsLUB (u '' Set.Ici α) (s α)`
whose range has greatest lower bound `l`. -/
def IsOrderLimsup {A : Type u} [Preorder A] {E : Type w} [Preorder E] (u : A → E) (l : E) : Prop :=
  ∃ s : A → E, (∀ α : A, IsLUB (u '' Set.Ici α) (s α)) ∧ IsGLB (Set.range s) l

lemma isOrderLimsup_def {A : Type u} [Preorder A] {E : Type w} [Preorder E] (u : A → E) (l : E) :
    IsOrderLimsup u l =
      (∃ s : A → E, (∀ α : A, IsLUB (u '' Set.Ici α) (s α)) ∧ IsGLB (Set.range s) l) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isOrderLimsup_iff {A : Type u} [Preorder A] {E : Type w} [Preorder E] {u : A → E} {l : E} :
    IsOrderLimsup u l ↔
      ∃ s : A → E, (∀ α : A, IsLUB (u '' Set.Ici α) (s α)) ∧ IsGLB (Set.range s) l :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- For any net `x : A → E` in a Dedekind complete Riesz space `E`, rough convergence with respect
to very strong order convergence holds if and only if the order `limsup` of `fun α ↦ |x α - a|` is
at most `r`. -/
theorem roughConverges_veryStrongOrder_iff_isOrderLimsup
    {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [VectorLattice.IsDedekindComplete E] {A : Type u} [Preorder A] [Nonempty A]
    {x : A → E} (r a : E) :
    (∃ y : A → E, VectorLattice.VeryStrongOrderTendsto y 0 ∧ ∀ α : A, |x α - a| ≤ y α + r) ↔
      ∃ l : E, IsOrderLimsup (fun α : A ↦ |x α - a|) l ∧ l ≤ r := by
  refine ⟨fun ⟨y, hy, hxy⟩ ↦ ?_, fun ⟨l, hlim, hlr⟩ ↦ ?_⟩
  · obtain ⟨z, hz, hyz⟩ := VectorLattice.veryStrongOrderTendsto_iff.mp hy
    have hub : ∀ α : A, z α + r ∈ upperBounds ((fun β : A ↦ |x β - a|) '' Set.Ici α) := by
      intro α; rintro _ ⟨β, hαβ, rfl⟩
      have hyβ : y β ≤ z α := (le_abs_self (y β)).trans
        ((by simpa only [sub_zero] using hyz β : |y β| ≤ z β).trans (hz.antitone hαβ))
      exact (hxy β).trans (add_le_add_left hyβ r)
    have htail : ∀ α : A, ∃ t : E, IsLUB ((fun β : A ↦ |x β - a|) '' Set.Ici α) t := fun α ↦
      VectorLattice.IsDedekindComplete.exists_isLUB ⟨|x α - a|, α, Set.self_mem_Ici, rfl⟩
        ⟨z α + r, hub α⟩
    choose s hs using htail
    obtain ⟨l, hl⟩ := VectorLattice.IsDedekindComplete.exists_isGLB (Set.range_nonempty s)
      ⟨0, by
        rintro _ ⟨α, rfl⟩; exact (abs_nonneg (x α - a)).trans ((hs α).1 ⟨α, Set.self_mem_Ici, rfl⟩)⟩
    refine ⟨l, isOrderLimsup_iff.mpr ⟨s, hs, hl⟩, sub_nonpos.mp (hz.isGLB.2 ?_)⟩
    rintro _ ⟨α, rfl⟩
    exact sub_le_iff_le_add.mpr ((hl.1 ⟨α, rfl⟩).trans ((hs α).2 (hub α)))
  · obtain ⟨s, hs, hl⟩ := isOrderLimsup_iff.mp hlim
    have htd : VectorLattice.TendstoDown (fun α ↦ (s α - r)⁺) 0 := by
      refine VectorLattice.tendstoDown_iff.mpr ⟨fun α₁ α₂ hα ↦ ?_, ?_, fun b hb ↦ ?_⟩
      · have hsub_s : s α₂ ≤ s α₁ :=
          (hs α₂).2 fun _ hw ↦ (hs α₁).1 (Set.image_mono (Set.Ici_subset_Ici.mpr hα) hw)
        exact sup_le_sup_right (sub_le_sub_right hsub_s r) 0
      · rintro _ ⟨α, rfl⟩; exact posPart_nonneg (s α - r)
      · refine add_le_iff_nonpos_left.mp (hl.2 ?_)
        rintro _ ⟨α, rfl⟩
        have hpos := sup_le (sub_le_sub_left hlr (s α)) (sub_nonneg.mpr (hl.1 ⟨α, rfl⟩))
        exact le_sub_iff_add_le.mp ((hb ⟨α, rfl⟩).trans hpos)
    refine ⟨fun α ↦ (s α - r)⁺, VectorLattice.VeryStrongOrderTendsto.of_tendstoDown htd, fun α ↦ ?_⟩
    exact sub_le_iff_le_add.mp ((sub_le_sub_right ((hs α).1 ⟨α, Set.self_mem_Ici, rfl⟩) r).trans
      (le_posPart (s α - r)))

/-- On the Dedekind complete Riesz space `ℝ`, the order `limsup` bound `limsup |x_n - a| ≤ r` does
not characterize `RoughConverges c r x a` for arbitrary net convergences `c` (such as discrete net
convergence, which is additive, full, and lattice), even for `r = 1 > 0`. -/
theorem roughConverges_not_iff_isOrderLimsup :
    ∃ (c : NetConvergence.{0} ℝ) (x : ℕ → ℝ),
      IsAdditiveConvergence c ∧ IsFullConvergence c ∧ IsLatticeConvergence c ∧
        (∃ l : ℝ, IsOrderLimsup (fun n : ℕ ↦ |x n - 0|) l ∧ l ≤ 1) ∧
        ¬ RoughConverges c 1 x 0 := by
  let c : NetConvergence.{0} ℝ := {
    limits := fun {A _ _ _} u ↦ {b | ∃ α₀ : A, ∀ α : A, α₀ ≤ α → u α = b}
    converges_const := fun {A _ _ _} b ↦ ⟨Classical.arbitrary A, fun _ _ ↦ rfl⟩
    converges_subnet := fun {A B _ _ _ _ _ _ _ _ φ _} ⟨α₀, hα₀⟩ hφ ↦
      let ⟨β₀, hβ₀⟩ := (isSubnet_iff.mp hφ).2 α₀
      ⟨β₀, fun β hβ ↦ ((isSubnet_iff.mp hφ).1 β).trans (hα₀ (φ β) (hβ₀ β hβ))⟩
    converges_of_tail := fun _ ⟨ξ₀, hξ₀⟩ ↦ ⟨ξ₀.1, fun α hα ↦ hξ₀ ⟨α, ξ₀.2.trans hα⟩ hα⟩ }
  let x : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  have hx_abs : (fun n : ℕ ↦ |x n - 0|) = x := funext fun n ↦ by
    rw [sub_zero, abs_of_pos (by dsimp [x]; positivity)]
  have hx_anti : Antitone x := fun m n hmn ↦ by dsimp [x]; gcongr
  refine ⟨c, x,
    ⟨fun ⟨α₀, hα⟩ ⟨β₀, hβ⟩ ↦ ⟨(α₀, β₀), fun p hp ↦ by simp [hα p.1 hp.1, hβ p.2 hp.2]⟩,
     fun ⟨α₀, hα⟩ ⟨β₀, hβ⟩ ↦ ⟨(α₀, β₀), fun p hp ↦ by simp [hα p.1 hp.1, hβ p.2 hp.2]⟩⟩,
    isFullConvergence_iff.mpr fun ⟨α₀, hα⟩ huv ↦
      ⟨α₀, fun α hα' ↦ le_antisymm ((huv α).2.trans_eq (hα α hα')) (huv α).1⟩,
    isLatticeConvergence_iff.mpr fun ⟨α₀, hα⟩ ↦ ⟨α₀, fun α hα' ↦ congrArg abs (hα α hα')⟩,
    ⟨1, ?_, le_rfl⟩, fun hrc ↦ ?_⟩
  · rw [hx_abs, isOrderLimsup_iff]
    refine ⟨x, fun n ↦ ⟨by rintro _ ⟨k, hnk, rfl⟩; exact hx_anti hnk,
      fun b hb ↦ hb ⟨n, Set.self_mem_Ici, rfl⟩⟩,
      ⟨by rintro _ ⟨n, rfl⟩; dsimp [x]; linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity],
       fun b hb ↦ ?_⟩⟩
    by_contra! hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    linarith [hb ⟨n, rfl⟩]
  · obtain ⟨y, ⟨n₀, hn₀⟩, hxy⟩ := roughConverges_iff.mp hrc
    have hb := hxy n₀
    rw [congr_fun hx_abs n₀, hn₀ n₀ le_rfl, zero_add] at hb
    linarith [show (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) by positivity]

/-! ### Rough `c`-Limit Sets, Monotonicity, Diameter Bound `2 • r`, and Sharpness -/

section BasicLimitSet

variable {E : Type w} [AddCommGroup E] [Lattice E]

/-- The set `roughLimitSet c r x` of all rough `c`-limit points of a net `x : A → E` with roughness
degree `r : E`. -/
def roughLimitSet (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) : Set E :=
  {a : E | RoughConverges c r x a}

lemma roughLimitSet_def (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    roughLimitSet c r x = {a : E | RoughConverges c r x a} := by
  ext a; exact ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma mem_roughLimitSet_iff {c : NetConvergence.{u} E} {r : E}
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E} :
    a ∈ roughLimitSet c r x ↔ RoughConverges c r x a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- If `y` is a subnet of `x`, then `roughLimitSet c r x ⊆ roughLimitSet c r y`. -/
theorem roughLimitSet_subset_of_isSubnet (c : NetConvergence.{u} E) (r : E)
    {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → E} {y : B → E} {φ : B → A} (hφ : IsSubnet y x φ) :
    roughLimitSet c r x ⊆ roughLimitSet c r y := by
  intro a ha
  rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
  obtain ⟨z, hz, hxz⟩ := ha; obtain ⟨hyx, hcof⟩ := isSubnet_iff.mp hφ
  refine ⟨fun β ↦ z (φ β), c.converges_subnet hz (isSubnet_iff.mpr ⟨fun _ ↦ rfl, hcof⟩), fun β ↦ ?_⟩
  rw [hyx β]; exact hxz (φ β)

end BasicLimitSet

section OrderedGroup

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- If a sequence `x : ℕ → E` admits a rough limit point `a : E` with respect to monotonically
decreasing convergence `VectorLattice.TendstoDown y 0`, then `Set.range x` is order bounded. -/
theorem isOrderBoundedSet_of_tendstoDown_roughLimitSet_nonempty {r : E} {x : ℕ → E}
    (hne : ∃ (a : E) (y : ℕ → E),
      VectorLattice.TendstoDown y 0 ∧ ∀ n : ℕ, |x n - a| ≤ y n + r) :
    VectorLattice.IsOrderBoundedSet (Set.range x) := by
  obtain ⟨a, y, hy, hbound⟩ := hne
  have hall : ∀ n : ℕ, |x n| ≤ (y 0 + r) + |a| := fun n ↦ by
    calc |x n| = |(x n - a) + a| := by rw [sub_add_cancel]
      _ ≤ |x n - a| + |a| := abs_add_le _ _
      _ ≤ (y n + r) + |a| := add_le_add_left (hbound n) |a|
      _ ≤ (y 0 + r) + |a| := add_le_add_left (add_le_add_left (hy.antitone (Nat.zero_le n)) r) |a|
  refine VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mpr
    ⟨(y 0 + r) + |a|, (abs_nonneg (x 0)).trans (hall 0), ?_⟩
  rintro _ ⟨n, rfl⟩; exact hall n

section DirectedNet

variable {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]

/-- Monotonicity of the rough `c`-limit set in the roughness degree: if `r₁ ≤ r₂`, then
`roughLimitSet c r₁ x ⊆ roughLimitSet c r₂ x`. -/
theorem roughLimitSet_mono (c : NetConvergence.{u} E) {r₁ r₂ : E} (hr : r₁ ≤ r₂) (x : A → E) :
    roughLimitSet c r₁ x ⊆ roughLimitSet c r₂ x := by
  intro a ha; rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
  obtain ⟨y, hy, hxy⟩ := ha; exact ⟨y, hy, fun α ↦ (hxy α).trans (add_le_add_right hr (y α))⟩

/-- When `c` is an additive convergence and the positive cone `{z : E | 0 ≤ z}` is `c`-closed,
every pair `a, b ∈ roughLimitSet c r x` satisfies `|a - b| ≤ 2 • r`. -/
theorem roughLimitSet_abs_sub_le {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) (r : E) {x : A → E} {a b : E}
    (ha : a ∈ roughLimitSet c r x) (hb : b ∈ roughLimitSet c r x) :
    |a - b| ≤ 2 • r := by
  rw [mem_roughLimitSet_iff, roughConverges_iff] at ha hb
  obtain ⟨u, hu, hxu⟩ := ha; obtain ⟨v, hv, hxv⟩ := hb
  have hsum : c.Converges (fun α : A ↦ u α + v α) 0 := by simpa using hadd.add_converges_same hu hv
  have hnonneg : ∀ α : A, 0 ≤ (u α + v α) - (|a - b| - 2 • r) := fun α ↦ by
    rw [sub_nonneg, sub_le_iff_le_add]
    calc |a - b| = |(a - x α) + (x α - b)| := by abel_nf
      _ ≤ |a - x α| + |x α - b| := abs_add_le _ _
      _ = |x α - a| + |x α - b| := by rw [abs_sub_comm]
      _ ≤ (u α + r) + (v α + r) := add_le_add (hxu α) (hxv α)
      _ = (u α + v α) + 2 • r := by rw [two_nsmul]; ac_rfl
  have hmem : 0 ≤ 0 - (|a - b| - 2 • r) := isCClosed_iff.mp hcone _ _ hnonneg
    (hadd.sub_converges_same hsum (c.converges_const (|a - b| - 2 • r)))
  rwa [zero_sub, neg_nonneg, sub_nonpos] at hmem

/-- When `r = 0` under an additive convergence `c` with `c`-closed positive cone,
`roughLimitSet c 0 x` is empty or a singleton (`Subsingleton`). -/
theorem roughLimitSet_zero_subsingleton {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) (x : A → E) :
    (roughLimitSet c 0 x).Subsingleton := fun a ha b hb ↦ by
  have hle := roughLimitSet_abs_sub_le hadd hcone 0 ha hb
  rw [nsmul_zero] at hle
  exact sub_eq_zero.mp
    (le_antisymm ((le_abs_self _).trans hle) (neg_nonpos.mp ((neg_le_abs _).trans hle)))

/-- Whenever `{|a - b| : a, b ∈ roughLimitSet c r x}` admits a least upper bound `w` under an
additive convergence `c` with `c`-closed positive cone, `w ≤ 2 • r`. -/
theorem roughLimitSet_sSup_le {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) (r : E) (x : A → E) {w : E}
    (hw : IsLUB {d : E | ∃ a ∈ roughLimitSet c r x, ∃ b ∈ roughLimitSet c r x, d = |a - b|} w) :
    w ≤ 2 • r :=
  hw.2 fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ roughLimitSet_abs_sub_le hadd hcone r ha hb

/-- For an additive lattice convergence `c` with `c`-closed positive cone, the rough `c`-limit set
of any net `z : A → E` `c`-converging to `z₀` equals the order ball `{w : E | |w - z₀| ≤ r}`. -/
theorem roughLimitSet_eq_orderBall_of_converges {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (hlat : IsLatticeConvergence c)
    (hcone : IsCClosed c {u : E | 0 ≤ u}) (r : E) {z : A → E} {z₀ : E} (hz : c.Converges z z₀) :
    roughLimitSet c r z = {w : E | |w - z₀| ≤ r} := by
  have hsub0 : c.Converges (fun α : A ↦ z α - z₀) 0 := by
    simpa using hadd.sub_converges_same hz (c.converges_const z₀)
  have habs0 : c.Converges (fun α : A ↦ |z α - z₀|) 0 := by
    simpa using isLatticeConvergence_iff.mp hlat hsub0
  ext w; rw [mem_roughLimitSet_iff, roughConverges_iff]
  change (∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |z α - w| ≤ y α + r) ↔ |w - z₀| ≤ r
  refine ⟨fun ⟨y, hy, hzw⟩ ↦ ?_, fun hw ↦ ⟨fun α ↦ |z α - z₀|, habs0, fun α ↦ ?_⟩⟩
  · have hsum : c.Converges (fun α : A ↦ y α + |z α - z₀|) 0 := by
      simpa using hadd.add_converges_same hy habs0
    have hnonneg : ∀ α : A, 0 ≤ (y α + |z α - z₀|) - (|w - z₀| - r) := fun α ↦ by
      rw [sub_nonneg, sub_le_iff_le_add]
      calc |w - z₀| = |(w - z α) + (z α - z₀)| := by abel_nf
        _ ≤ |w - z α| + |z α - z₀| := abs_add_le _ _
        _ = |z α - w| + |z α - z₀| := by rw [abs_sub_comm]
        _ ≤ (y α + r) + |z α - z₀| := add_le_add_left (hzw α) _
        _ = (y α + |z α - z₀|) + r := by ac_rfl
    have hmem : 0 ≤ 0 - (|w - z₀| - r) := isCClosed_iff.mp hcone _ _ hnonneg
      (hadd.sub_converges_same hsum (c.converges_const (|w - z₀| - r)))
    rwa [zero_sub, neg_nonneg, sub_nonpos] at hmem
  · calc |z α - w| = |(z α - z₀) + (z₀ - w)| := by abel_nf
      _ ≤ |z α - z₀| + |z₀ - w| := abs_add_le _ _
      _ = |z α - z₀| + |w - z₀| := by rw [abs_sub_comm z₀ w]
      _ ≤ |z α - z₀| + r := add_le_add_right hw _

variable (A) in
/-- For an additive convergence `c` with `c`-closed positive cone, the rough `c`-limit set of a
constant net `fun _ : A ↦ z` equals the order ball `{w : E | |w - z| ≤ r}` without requiring
`IsLatticeConvergence c`. -/
theorem roughLimitSet_const_eq {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {u : E | 0 ≤ u}) (r z : E) :
    roughLimitSet c r (fun _ : A ↦ z) = {w : E | |w - z| ≤ r} := by
  ext w; rw [mem_roughLimitSet_iff, roughConverges_iff]
  change (∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |z - w| ≤ y α + r) ↔ |w - z| ≤ r
  refine ⟨fun ⟨y, hy, hzy⟩ ↦ ?_, fun hw ↦
    ⟨fun _ ↦ 0, c.converges_const 0, fun _ ↦ by rw [abs_sub_comm, zero_add]; exact hw⟩⟩
  have hnonneg : ∀ α : A, 0 ≤ y α - (|w - z| - r) := fun α ↦ by
    rw [sub_nonneg, sub_le_iff_le_add, abs_sub_comm]; exact hzy α
  have hmem : 0 ≤ 0 - (|w - z| - r) := isCClosed_iff.mp hcone _ _ hnonneg
    (hadd.sub_converges_same hy (c.converges_const (|w - z| - r)))
  rwa [zero_sub, neg_nonneg, sub_nonpos] at hmem

variable (A) in
/-- Sharpness of the `2 • r` diameter bound: on any constant net `fun _ : A ↦ z` with `0 ≤ r`
under an additive convergence `c` with `c`-closed positive cone, `z + r` and `z - r` belong to
`roughLimitSet c r (fun _ : A ↦ z)`, satisfy `|(z + r) - (z - r)| = 2 • r`, and `2 • r` is the
least upper bound of all pairwise moduli `{|a - b| : a, b ∈ roughLimitSet c r (fun _ : A ↦ z)}`. -/
theorem roughLimitSet_bound_sharp {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {u : E | 0 ≤ u}) {r : E} (hr : 0 ≤ r) (z : E) :
    (z + r ∈ roughLimitSet c r (fun _ : A ↦ z)) ∧
      (z - r ∈ roughLimitSet c r (fun _ : A ↦ z)) ∧
      |(z + r) - (z - r)| = 2 • r ∧
      IsLUB {d : E | ∃ a ∈ roughLimitSet c r (fun _ : A ↦ z),
        ∃ b ∈ roughLimitSet c r (fun _ : A ↦ z), d = |a - b|} (2 • r) := by
  have hzr_pos : z + r ∈ roughLimitSet c r (fun _ : A ↦ z) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    exact ⟨fun _ ↦ 0, c.converges_const 0,
      fun _ ↦ by rw [show z - (z + r) = -r by abel, abs_neg, abs_of_nonneg hr, zero_add]⟩
  have hzr_neg : z - r ∈ roughLimitSet c r (fun _ : A ↦ z) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    exact ⟨fun _ ↦ 0, c.converges_const 0,
      fun _ ↦ by rw [show z - (z - r) = r by abel, abs_of_nonneg hr, zero_add]⟩
  have hdist : |(z + r) - (z - r)| = 2 • r := by
    rw [show (z + r) - (z - r) = 2 • r by rw [two_nsmul]; abel, abs_of_nonneg (nsmul_nonneg hr 2)]
  exact ⟨hzr_pos, hzr_neg, hdist,
    ⟨fun _ ⟨_, ha, _, hb, h⟩ ↦ h ▸ roughLimitSet_abs_sub_le hadd hcone r ha hb,
      fun u hu ↦ hu ⟨z + r, hzr_pos, z - r, hzr_neg, hdist.symm⟩⟩⟩

/-- If a net `x : A → E` has order-bounded range in a Dedekind complete Riesz space `E`, then
there exists `0 ≤ r` such that `roughLimitSet c r x` is nonempty for every net convergence `c` on
`E`. -/
theorem exists_roughLimitSet_nonempty_of_isOrderBoundedSet [VectorLattice.IsDedekindComplete E]
    {x : A → E} (hbdd : VectorLattice.IsOrderBoundedSet (Set.range x)) :
    ∃ r : E, 0 ≤ r ∧ ∀ c : NetConvergence.{u} E, (roughLimitSet c r x).Nonempty := by
  obtain ⟨M, _, hM⟩ := VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hbdd
  obtain ⟨r, hrLUB⟩ := VectorLattice.IsDedekindComplete.exists_isLUB
    (Set.range_nonempty (fun α : A ↦ |x α|))
    ⟨M, by rintro _ ⟨α, rfl⟩; exact hM (x α) ⟨α, rfl⟩⟩
  let α₀ : A := Classical.arbitrary A
  refine ⟨r, (abs_nonneg (x α₀)).trans (hrLUB.1 ⟨α₀, rfl⟩), fun c ↦ ⟨0, ?_⟩⟩
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  exact ⟨fun _ ↦ 0, c.converges_const 0, fun α ↦ by rw [sub_zero, zero_add]; exact hrLUB.1 ⟨α, rfl⟩⟩

/-- If `∀ z ∈ B, |z| ≤ e` and `2 • e ≤ r`, then every net `x : A → E` taking values in `B`
satisfies `B ⊆ roughLimitSet c r x`. -/
theorem subset_roughLimitSet_of_abs_le (c : NetConvergence.{u} E) {B : Set E} {e r : E}
    (hB : ∀ z ∈ B, |z| ≤ e) (hr : 2 • e ≤ r) {x : A → E} (hx : ∀ α : A, x α ∈ B) :
    B ⊆ roughLimitSet c r x := by
  intro z hz; rw [mem_roughLimitSet_iff, roughConverges_iff]
  refine ⟨fun _ ↦ 0, c.converges_const 0, fun α ↦ ?_⟩
  rw [zero_add]
  calc |x α - z| = |x α + (-z)| := by rw [sub_eq_add_neg]
    _ ≤ |x α| + |-z| := abs_add_le _ _
    _ = |x α| + |z| := by rw [abs_neg]
    _ ≤ e + e := add_le_add (hB (x α) (hx α)) (hB z hz)
    _ ≤ r := (two_nsmul e).symm.trans_le hr

/-- If `x : A → E` order-converges to `a` in the sense of `Order.OrderConverges`, then
`a ∈ roughLimitSet (NetConvergence.ofOrder E) r x` for every `0 ≤ r`. -/
theorem mem_roughLimitSet_of_orderConverges {x : A → E} {a : E}
    (hx : Order.OrderConverges x a) {r : E} (hr : 0 ≤ r) :
    a ∈ roughLimitSet (NetConvergence.ofOrder.{u} E) r x := by
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  refine ⟨fun α ↦ |x α - a|, ?_, fun _ ↦ le_add_of_nonneg_right hr⟩
  rw [NetConvergence.ofOrder_converges_iff, Order.orderConverges_iff]
  rcases Order.orderConverges_iff.mp hx with ⟨M, N, ⟨m₀, hm₀⟩, hMdir, hMLUB, ⟨n₀, hn₀⟩,
    hNdir, hNGLB, hconv⟩
  refine ⟨{0}, {d : E | ∃ m ∈ M, ∃ n ∈ N, d = n - m}, Set.singleton_nonempty 0,
    fun _ h₁ _ h₂ ↦ ⟨0, Set.mem_singleton 0, h₁.le, h₂.le⟩, isLUB_singleton,
    ⟨n₀ - m₀, m₀, hm₀, n₀, hn₀, rfl⟩, ?_, ⟨?_, fun b hb ↦ ?_⟩, fun u hu v hv ↦ ?_⟩
  · rintro _ ⟨m₁, hm₁, n₁, hn₁, rfl⟩ _ ⟨m₂, hm₂, n₂, hn₂, rfl⟩
    obtain ⟨m, hm, hm₁m, hm₂m⟩ := hMdir m₁ hm₁ m₂ hm₂
    obtain ⟨n, hn, hnn₁, hnn₂⟩ := hNdir n₁ hn₁ n₂ hn₂
    exact ⟨n - m, ⟨m, hm, n, hn, rfl⟩, sub_le_sub hnn₁ hm₁m, sub_le_sub hnn₂ hm₂m⟩
  · rintro _ ⟨m, hm, n, hn, rfl⟩; exact sub_nonneg.mpr ((hMLUB.1 hm).trans (hNGLB.1 hn))
  · have ha_upper : ∀ n ∈ N, a + b ≤ n := fun n hn ↦
      le_sub_iff_add_le.mp (hMLUB.2 fun m hm ↦ le_sub_iff_add_le.mpr
        (by simpa only [add_comm] using le_sub_iff_add_le.mp (hb ⟨m, hm, n, hn, rfl⟩)))
    exact le_of_add_le_add_left (a := a) (by simpa only [add_zero] using hNGLB.2 ha_upper)
  · rw [Set.mem_singleton_iff] at hu; subst hu
    rcases hv with ⟨m, hm, n, hn, rfl⟩
    obtain ⟨α₀, hα₀⟩ := hconv m hm n hn
    refine ⟨α₀, fun α hα ↦ ⟨abs_nonneg _, ?_⟩⟩
    obtain ⟨hmα, hαn⟩ := hα₀ α hα
    exact sup_le (sub_le_sub hαn (hMLUB.1 hm))
      (by rw [neg_sub]; exact sub_le_sub (hNGLB.1 hn) hmα)

/-- If `x : A → E` order-converges to `a` in the sense of `VectorLattice.OrderTendsto`, then
`a ∈ roughLimitSet (NetConvergence.ofOrderTendsto E) r x` for every `0 ≤ r`. -/
theorem mem_roughLimitSet_of_orderTendsto {x : A → E} {a : E}
    (hx : VectorLattice.OrderTendsto x a) {r : E} (hr : 0 ≤ r) :
    a ∈ roughLimitSet (NetConvergence.ofOrderTendsto.{u} E) r x := by
  have hsub : VectorLattice.OrderTendsto (fun α : A ↦ x α - a) 0 := by
    simpa using hx.sub (VectorLattice.orderTendsto_const a)
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  exact ⟨fun α ↦ |x α - a|,
    NetConvergence.ofOrderTendsto_converges_iff.mpr (by simpa using hsub.abs),
    fun _ ↦ le_add_of_nonneg_right hr⟩

/-- If `x : A → E` very strongly order-converges to `a` (`VectorLattice.VeryStrongOrderTendsto`),
then `a ∈ roughLimitSet (NetConvergence.ofOrderTendsto E) r x` for every `0 ≤ r`. -/
theorem mem_roughLimitSet_of_veryStrongOrderTendsto {x : A → E} {a : E}
    (hx : VectorLattice.VeryStrongOrderTendsto x a) {r : E} (hr : 0 ≤ r) :
    a ∈ roughLimitSet (NetConvergence.ofOrderTendsto.{u} E) r x :=
  mem_roughLimitSet_of_orderTendsto hx.orderTendsto hr

/-- Under an additive convergence `c`, if `|x α - w α| →^c 0`, then
`roughLimitSet c r x = roughLimitSet c r w`. -/
theorem roughLimitSet_eq_of_abs_sub_converges {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (r : E) {x w : A → E}
    (hxw : c.Converges (fun α : A ↦ |x α - w α|) 0) :
    roughLimitSet c r x = roughLimitSet c r w := by
  have hsub : ∀ u v : A → E, c.Converges (fun α : A ↦ |u α - v α|) 0 →
      roughLimitSet c r u ⊆ roughLimitSet c r v := fun u v huv a ha ↦ by
    rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
    obtain ⟨y, hy, huy⟩ := ha
    have huv' : c.Converges (fun α : A ↦ |v α - u α|) 0 := by simpa only [abs_sub_comm] using huv
    have hsum : c.Converges (fun α : A ↦ |v α - u α| + y α) 0 := by
      simpa using hadd.add_converges_same huv' hy
    refine ⟨fun α : A ↦ |v α - u α| + y α, hsum, fun α ↦ ?_⟩
    calc |v α - a| = |(v α - u α) + (u α - a)| := by rw [sub_add_sub_cancel]
      _ ≤ |v α - u α| + |u α - a| := abs_add_le _ _
      _ ≤ |v α - u α| + (y α + r) := add_le_add_right (huy α) _
      _ = (|v α - u α| + y α) + r := by ac_rfl
  exact Set.Subset.antisymm (hsub x w hxw) (hsub w x (by simpa only [abs_sub_comm] using hxw))

end DirectedNet

/-- For every order-bounded subset `B` of a Riesz space `E`, there exists `0 ≤ e` such that
whenever `2 • e ≤ r`, every net `x : A → E` in `B` satisfies `B ⊆ roughLimitSet c r x` for every
net convergence `c` on `E`. -/
theorem exists_subset_roughLimitSet_of_isOrderBoundedSet {B : Set E}
    (hB : VectorLattice.IsOrderBoundedSet B) :
    ∃ e : E, 0 ≤ e ∧ ∀ {r : E}, 2 • e ≤ r → ∀ (c : NetConvergence.{u} E)
      {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E},
      (∀ α : A, x α ∈ B) → B ⊆ roughLimitSet c r x := by
  obtain ⟨e, he0, he⟩ := VectorLattice.isOrderBoundedSet_iff_exists_abs_le.mp hB
  exact ⟨e, he0, fun hr c _ _ _ _ _ hx ↦ subset_roughLimitSet_of_abs_le c he hr hx⟩

/-- When `r = 0` under an additive convergence `c` with `c`-closed positive cone, `0c`-limits are
unique (`HasUniqueRoughLimits c 0`). -/
theorem hasUniqueRoughLimits_zero {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) :
    HasUniqueRoughLimits c 0 :=
  hasUniqueRoughLimits_iff.mpr fun x _ _ ha hb ↦
    roughLimitSet_zero_subsingleton hadd hcone x (mem_roughLimitSet_iff.mpr ha)
      (mem_roughLimitSet_iff.mpr hb)

end OrderedGroup

/-- Without assuming that the positive cone `{z : ℝ | 0 ≤ z}` is `c`-closed, the `2 • r` upper
bound on `roughLimitSet` can fail even for a linear additive convergence `c` on `ℝ`: for the
indiscrete convergence and `r = 0`, both `0` and `1` lie in `roughLimitSet c 0 (fun _ : ℕ ↦ 0)`
while `2 • 0 < |0 - 1|`. -/
theorem roughLimitSet_bound_fails_without_closed_cone :
    ∃ c : NetConvergence.{0} ℝ,
      IsLinearConvergence c ∧ IsAdditiveConvergence c ∧ ¬ IsCClosed c {z : ℝ | 0 ≤ z} ∧
        (0 : ℝ) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0 : ℝ)) ∧
        (1 : ℝ) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0 : ℝ)) ∧
        2 • (0 : ℝ) < |(0 : ℝ) - 1| := by
  let c : NetConvergence.{0} ℝ := ⟨fun _ ↦ Set.univ, fun _ ↦ trivial, fun _ _ ↦ trivial,
    fun _ _ ↦ trivial⟩
  have hlin : IsLinearConvergence c := ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  refine ⟨c, hlin, hlin.isAdditiveConvergence, ?_, ?_, ?_, by norm_num⟩
  · intro hclosed
    have hmem : (-1 : ℝ) ∈ {z : ℝ | 0 ≤ z} :=
      isCClosed_iff.mp hclosed (fun _ : ℕ ↦ (0 : ℝ)) (-1) (fun _ ↦ (le_rfl : (0 : ℝ) ≤ 0)) trivial
    change (0 : ℝ) ≤ -1 at hmem; linarith
  · rw [mem_roughLimitSet_iff, roughConverges_iff]; exact ⟨fun _ ↦ 0, trivial, fun _ ↦ by norm_num⟩
  · rw [mem_roughLimitSet_iff, roughConverges_iff]; exact ⟨fun _ ↦ 1, trivial, fun _ ↦ by norm_num⟩

/-! ### Closedness: Co-Countable Pointwise Counterexample and Locally Solid Repair -/

private def coCountableConvergence : NetConvergence.{0} (ℝ → ℝ) where
  limits u := {a | ∃ S : Set ℝ, S.Countable ∧ ∀ t : ℝ, t ∉ S →
    Tendsto (fun α ↦ u α t) atTop (𝓝 (a t))}
  converges_const _ := ⟨∅, Set.countable_empty, fun _ _ ↦ tendsto_const_nhds⟩
  converges_subnet {A B _ _ _ _ _ _ u v φ a} hu hφ := by
    obtain ⟨S, hScnt, hS⟩ := hu; obtain ⟨hvu, hcof⟩ := isSubnet_iff.mp hφ
    refine ⟨S, hScnt, fun t ht ↦ ?_⟩
    rw [show (fun β : B ↦ v β t) = (fun α : A ↦ u α t) ∘ φ from funext fun β ↦ congr_fun (hvu β) t]
    exact (hS t ht).comp (tendsto_atTop.mpr fun α ↦
      let ⟨β₀, hβ₀⟩ := hcof α; Filter.eventually_atTop.mpr ⟨β₀, hβ₀⟩)
  converges_of_tail {A _ _ _ u a} α₀ htail := by
    obtain ⟨S, hScnt, hS⟩ := htail
    exact ⟨S, hScnt, fun t ht ↦ NetConvergence.ofTopologicalSpace_converges_iff.mp <|
      (NetConvergence.ofTopologicalSpace.{0} ℝ).converges_of_tail α₀
        (NetConvergence.ofTopologicalSpace_converges_iff.mpr (hS t ht))⟩

private lemma isLinearConvergence_coCountableConvergence :
    IsLinearConvergence coCountableConvergence where
  add_converges hx hy := by
    obtain ⟨Sx, hSx_cnt, hSx⟩ := hx; obtain ⟨Sy, hSy_cnt, hSy⟩ := hy
    exact ⟨Sx ∪ Sy, hSx_cnt.union hSy_cnt, fun t ht ↦
      ((hSx t fun h ↦ ht (Or.inl h)).comp tendsto_fst_atTop).add
        ((hSy t fun h ↦ ht (Or.inr h)).comp tendsto_snd_atTop)⟩
  smul_converges hs hx := by
    obtain ⟨Sx, hSx_cnt, hSx⟩ := hx
    exact ⟨Sx, hSx_cnt, fun t ht ↦
      (hs.comp tendsto_fst_atTop).smul ((hSx t ht).comp tendsto_snd_atTop)⟩

/-- On the Riesz space `ℝ → ℝ`, there exists a linear, full, lattice net convergence `c` (namely
co-countable pointwise convergence) for which `roughLimitSet c 0 (fun _ : ℕ ↦ 0)` is not
`c`-closed. -/
theorem not_isCClosed_roughLimitSet_of_linear_lattice :
    ∃ c : NetConvergence.{0} (ℝ → ℝ),
      IsLinearConvergence c ∧ IsLatticeConvergence c ∧ IsFullConvergence c ∧
        ¬ IsCClosed c (roughLimitSet c 0 (fun _ : ℕ ↦ (0 : ℝ → ℝ))) := by
  classical
  refine ⟨coCountableConvergence, isLinearConvergence_coCountableConvergence, ?_, ?_, ?_⟩
  · rw [isLatticeConvergence_iff]
    intro A _ _ _ x a ⟨S, hScnt, hS⟩; exact ⟨S, hScnt, fun t ht ↦ (hS t ht).abs⟩
  · rw [isFullConvergence_iff]
    intro A _ _ _ x y ⟨S, hScnt, hS⟩ hy
    exact ⟨S, hScnt, fun t ht ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (hS t ht) (fun α ↦ (hy α).1 t) (fun α ↦ (hy α).2 t)⟩
  · intro hclosed
    let B := {F : Set ℝ // F.Countable}
    let _ : Nonempty B := ⟨⟨∅, Set.countable_empty⟩⟩
    let _ : IsDirectedOrder B := ⟨fun F₁ F₂ ↦
      ⟨⟨F₁.1 ∪ F₂.1, F₁.2.union F₂.2⟩, Set.subset_union_left, Set.subset_union_right⟩⟩
    let z : B → ℝ → ℝ := fun F t ↦ if t ∈ F.1 then 1 else 0
    have hz_mem : ∀ F : B, z F ∈ roughLimitSet coCountableConvergence 0
        (fun _ : ℕ ↦ (0 : ℝ → ℝ)) := fun F ↦ by
      rw [mem_roughLimitSet_iff, roughConverges_iff]
      refine ⟨fun _ ↦ z F, ⟨F.1, F.2, fun t ht ↦ ?_⟩, fun _ t ↦ ?_⟩
      · simp only [z, ht, ↓reduceIte, Pi.zero_apply]; exact tendsto_const_nhds
      · dsimp only [z, Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Pi.abs_apply]
        split_ifs <;> norm_num
    have hz_conv : coCountableConvergence.Converges z (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine ⟨∅, Set.countable_empty, fun t _ ↦ tendsto_const_nhds.congr' ?_⟩
      refine Filter.eventually_atTop.mpr ⟨⟨{t}, Set.countable_singleton t⟩, fun F hF ↦ ?_⟩
      have htF : t ∈ F.1 := hF (Set.mem_singleton t)
      simp only [z, htF, ↓reduceIte]
    have hone_mem := isCClosed_iff.mp hclosed z (fun _ ↦ 1) hz_mem hz_conv
    rw [mem_roughLimitSet_iff, roughConverges_iff] at hone_mem
    obtain ⟨y, ⟨S, hScnt, hS⟩, hy_le⟩ := hone_mem
    have hex_outside : ∃ t₀ : ℝ, t₀ ∉ S := by
      by_contra hall; push Not at hall
      exact Cardinal.not_countable_real (Set.eq_univ_of_forall hall ▸ hScnt)
    obtain ⟨t₀, ht₀⟩ := hex_outside
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ y n t₀ := fun n ↦ by
      have h := hy_le n t₀
      dsimp only [Pi.sub_apply, Pi.zero_apply, Pi.add_apply, Pi.abs_apply] at h
      linarith [abs_of_neg (by norm_num : (0 : ℝ) - 1 < 0)]
    have h10 : (1 : ℝ) ≤ 0 := ge_of_tendsto' (hS t₀ ht₀) hge1
    norm_num at h10

private abbrev RuUnitSeq : Type :=
  {y : ℕ → ℝ // (∀ n : ℕ, 0 ≤ y n ∧ y n ≤ 1) ∧ Tendsto y atTop (𝓝 0)}

private def ruConvergence : NetConvergence.{0} (RuUnitSeq → ℝ) where
  limits u := {a | ∃ e : RuUnitSeq → ℝ, (∀ y : RuUnitSeq, 0 ≤ e y) ∧
    ∀ ε : ℝ, 0 < ε → ∃ α₀, ∀ α, α₀ ≤ α → ∀ y : RuUnitSeq, |u α y - a y| ≤ ε * e y}
  converges_const a := ⟨fun _ ↦ 0, fun _ ↦ le_rfl, fun _ _ ↦
    ⟨Classical.arbitrary _, fun _ _ y ↦ by simp⟩⟩
  converges_subnet {A B _ _ _ _ _ _ u v φ a} hu hφ := by
    obtain ⟨e, he, hu⟩ := hu; obtain ⟨hvu, hcof⟩ := isSubnet_iff.mp hφ
    refine ⟨e, he, fun ε hε ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hu ε hε; obtain ⟨β₀, hβ₀⟩ := hcof α₀
    exact ⟨β₀, fun β hβ y ↦ by rw [hvu β]; exact hα₀ (φ β) (hβ₀ β hβ) y⟩
  converges_of_tail {A _ _ _ u a} α₀ htail := by
    obtain ⟨e, he, h⟩ := htail
    refine ⟨e, he, fun ε hε ↦ ?_⟩
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := h ε hε
    exact ⟨ξ₀, fun α hα y ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα y⟩

private lemma isLinearConvergence_ruConvergence : IsLinearConvergence ruConvergence where
  add_converges {A B _ _ _ _ _ _ x y a b} hx hy := by
    obtain ⟨e₁, he₁, hx⟩ := hx; obtain ⟨e₂, he₂, hy⟩ := hy
    refine ⟨fun t ↦ e₁ t + e₂ t, fun t ↦ add_nonneg (he₁ t) (he₂ t), fun ε hε ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hx (ε / 2) (half_pos hε)
    obtain ⟨β₀, hβ₀⟩ := hy (ε / 2) (half_pos hε)
    refine ⟨(α₀, β₀), fun p hp t ↦ ?_⟩
    calc |(x p.1 + y p.2) t - (a + b) t|
        = |(x p.1 t - a t) + (y p.2 t - b t)| := by dsimp; ring_nf
      _ ≤ |x p.1 t - a t| + |y p.2 t - b t| := abs_add_le _ _
      _ ≤ (ε / 2) * e₁ t + (ε / 2) * e₂ t := add_le_add (hα₀ p.1 hp.1 t) (hβ₀ p.2 hp.2 t)
      _ ≤ ε * (e₁ t + e₂ t) := by nlinarith [he₁ t, he₂ t]
  smul_converges {Γ A _ _ _ _ _ _ t x t₀ a} ht hx := by
    obtain ⟨e, he, hx⟩ := hx
    refine ⟨fun y ↦ e y + |a y|, fun y ↦ add_nonneg (he y) (abs_nonneg _), fun ε hε ↦ ?_⟩
    have hM : (0 : ℝ) < |t₀| + 1 := by positivity
    have hδ : (0 : ℝ) < min 1 (ε / 3) := lt_min zero_lt_one (by positivity)
    obtain ⟨γ₀, hγ₀⟩ := Filter.eventually_atTop.mp (ht (Metric.ball_mem_nhds t₀ hδ))
    obtain ⟨α₀, hα₀⟩ := hx (ε / (3 * (|t₀| + 1))) (by positivity)
    refine ⟨(γ₀, α₀), fun p hp y ↦ ?_⟩
    have ht_lt : |t p.1 - t₀| < min 1 (ε / 3) := by
      simpa only [Metric.mem_ball, Real.dist_eq] using hγ₀ p.1 hp.1
    have ht1 : |t p.1 - t₀| ≤ 1 := ht_lt.le.trans (min_le_left _ _)
    have htε : |t p.1 - t₀| ≤ ε / 3 := ht_lt.le.trans (min_le_right _ _)
    have hx_le : |x p.2 y - a y| ≤ (ε / (3 * (|t₀| + 1))) * e y := hα₀ p.2 hp.2 y
    have hmul1 : |t p.1 - t₀| * |x p.2 y - a y| ≤ (ε / 3) * e y := by
      have h1 : |t p.1 - t₀| * |x p.2 y - a y| ≤ 1 * ((ε / (3 * (|t₀| + 1))) * e y) :=
        mul_le_mul ht1 hx_le (abs_nonneg _) zero_le_one
      have h2 : ε / (3 * (|t₀| + 1)) ≤ ε / 3 :=
        div_le_div_of_nonneg_left hε.le (by positivity)
          (le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg t₀]))
      have h3 : (ε / (3 * (|t₀| + 1))) * e y ≤ (ε / 3) * e y :=
        mul_le_mul_of_nonneg_right h2 (he y)
      linarith
    have hmul2 : |t p.1 - t₀| * |a y| ≤ (ε / 3) * |a y| :=
      mul_le_mul_of_nonneg_right htε (abs_nonneg _)
    have hmul3 : |t₀| * |x p.2 y - a y| ≤ (ε / 3) * e y := by
      have h1 : |t₀| * |x p.2 y - a y| ≤ (|t₀| + 1) * ((ε / (3 * (|t₀| + 1))) * e y) :=
        mul_le_mul (by linarith) hx_le (abs_nonneg _) hM.le
      have h2 : (|t₀| + 1) * ((ε / (3 * (|t₀| + 1))) * e y) = (ε / 3) * e y := by
        field_simp [hM.ne']
      linarith
    have hdecomp : t p.1 * x p.2 y - t₀ * a y =
        (t p.1 - t₀) * (x p.2 y - a y) + (t p.1 - t₀) * a y + t₀ * (x p.2 y - a y) := by ring
    calc |(t p.1 • x p.2 - t₀ • a) y|
        = |t p.1 * x p.2 y - t₀ * a y| := rfl
      _ = |(t p.1 - t₀) * (x p.2 y - a y) + (t p.1 - t₀) * a y + t₀ * (x p.2 y - a y)| := by
            rw [hdecomp]
      _ ≤ |(t p.1 - t₀) * (x p.2 y - a y) + (t p.1 - t₀) * a y| + |t₀ * (x p.2 y - a y)| :=
            abs_add_le _ _
      _ ≤ |(t p.1 - t₀) * (x p.2 y - a y)| + |(t p.1 - t₀) * a y| + |t₀ * (x p.2 y - a y)| :=
            add_le_add_left (abs_add_le _ _) _
      _ = |t p.1 - t₀| * |x p.2 y - a y| + |t p.1 - t₀| * |a y| + |t₀| * |x p.2 y - a y| := by
            simp only [abs_mul]
      _ ≤ (ε / 3) * e y + (ε / 3) * |a y| + (ε / 3) * e y :=
            add_le_add (add_le_add hmul1 hmul2) hmul3
      _ ≤ ε * (e y + |a y|) := by
            nlinarith [he y, abs_nonneg (a y)]

/-- Even when `c` is a linear, full, lattice convergence whose positive cone `{z | 0 ≤ z}` is
`c`-closed (here relatively uniform convergence on `RuUnitSeq → ℝ`), `roughLimitSet c r x` need
not be `c`-closed when `0 < r`. -/
theorem not_isCClosed_roughLimitSet_of_closed_cone :
    ∃ c : NetConvergence.{0}
        ({y : ℕ → ℝ // (∀ n : ℕ, 0 ≤ y n ∧ y n ≤ 1) ∧ Tendsto y atTop (𝓝 0)} → ℝ),
      IsLinearConvergence c ∧ IsLatticeConvergence c ∧ IsFullConvergence c ∧
        IsCClosed c {z | 0 ≤ z} ∧
        ∃ (r : {y : ℕ → ℝ // (∀ n : ℕ, 0 ≤ y n ∧ y n ≤ 1) ∧ Tendsto y atTop (𝓝 0)} → ℝ)
          (x : ℕ → {y : ℕ → ℝ // (∀ n : ℕ, 0 ≤ y n ∧ y n ≤ 1) ∧ Tendsto y atTop (𝓝 0)} → ℝ),
          0 ≤ r ∧ ¬ IsCClosed c (roughLimitSet c r x) := by
  classical
  refine ⟨ruConvergence, isLinearConvergence_ruConvergence, ?_, ?_, ?_,
    fun _ ↦ 1, fun n y ↦ 1 + y.1 n, fun _ ↦ zero_le_one, ?_⟩
  · rw [isLatticeConvergence_iff]
    rintro A _ _ _ x a ⟨e, he, hx⟩
    exact ⟨e, he, fun ε hε ↦ let ⟨α₀, hα₀⟩ := hx ε hε; ⟨α₀, fun α hα y ↦
      (abs_abs_sub_abs_le_abs_sub (x α y) (a y)).trans (hα₀ α hα y)⟩⟩
  · rw [isFullConvergence_iff]
    rintro A _ _ _ x y ⟨e, he, hx⟩ hy
    exact ⟨e, he, fun ε hε ↦ let ⟨α₀, hα₀⟩ := hx ε hε; ⟨α₀, fun α hα t ↦ by
      have h0 : 0 ≤ y α t := (hy α).1 t
      have hle : y α t ≤ x α t := (hy α).2 t
      calc |y α t - 0| = y α t := by rw [sub_zero, abs_of_nonneg h0]
        _ ≤ x α t := hle
        _ ≤ |x α t - 0| := by rw [sub_zero]; exact le_abs_self _
        _ ≤ ε * e t := hα₀ α hα t⟩⟩
  · rw [isCClosed_iff]
    rintro A _ _ _ z a hz ⟨e, he, hza⟩
    intro y
    by_contra hneg
    push Not at hneg
    change a y < 0 at hneg
    have he_pos : 0 < 2 * (e y + 1) := by linarith [he y]
    have hε : 0 < (-a y) / (2 * (e y + 1)) := div_pos (neg_pos.mpr hneg) he_pos
    obtain ⟨α₀, hα₀⟩ := hza _ hε
    have hle := (abs_le.mp (hα₀ α₀ le_rfl y)).2
    have hge : 0 ≤ z α₀ y := hz α₀ y
    have hbound : ((-a y) / (2 * (e y + 1))) * e y ≤ (-a y) / 2 := by
      have h1 : e y / (2 * (e y + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ he_pos two_pos]
        linarith [he y]
      have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ -a y)
      linarith [show ((-a y) / (2 * (e y + 1))) * e y = (-a y) * (e y / (2 * (e y + 1))) by ring]
    linarith
  · intro hclosed
    let r : RuUnitSeq → ℝ := fun _ ↦ 1
    let x : ℕ → RuUnitSeq → ℝ := fun n y ↦ 1 + y.1 n
    let z : ℕ → RuUnitSeq → ℝ := fun m _ ↦ 1 / ((m : ℝ) + 1)
    have hz_mem : ∀ m : ℕ, z m ∈ roughLimitSet ruConvergence r x := fun m ↦ by
      rw [mem_roughLimitSet_iff, roughConverges_iff]
      let w : ℕ → RuUnitSeq → ℝ := fun n y ↦ max (y.1 n - 1 / ((m : ℝ) + 1)) 0
      let M : RuUnitSeq → ℕ := fun y ↦ Classical.choose
        (Filter.eventually_atTop.mp (y.2.2.eventually (Iic_mem_nhds (by positivity :
          (0 : ℝ) < 1 / ((m : ℝ) + 1)))))
      have hM : ∀ (y : RuUnitSeq) (n : ℕ), M y ≤ n → y.1 n ≤ 1 / ((m : ℝ) + 1) := fun y ↦
        Classical.choose_spec (Filter.eventually_atTop.mp (y.2.2.eventually (Iic_mem_nhds
          (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)))))
      refine ⟨w, ⟨fun y ↦ (M y : ℝ) + 1, fun y ↦ by positivity, fun ε hε ↦
        ⟨Nat.ceil (1 / ε), fun n hn y ↦ ?_⟩⟩, fun n y ↦ ?_⟩
      · rw [Pi.zero_apply, sub_zero, abs_of_nonneg (le_max_right _ _)]
        by_cases hMn : M y ≤ n
        · have hsub : y.1 n - 1 / ((m : ℝ) + 1) ≤ 0 := sub_nonpos.mpr (hM y n hMn)
          simp only [w, max_eq_right hsub]
          positivity
        · have hn_lt : n < M y := Nat.lt_of_not_ge hMn
          have h1ε : 1 / ε ≤ (n : ℝ) := (Nat.ceil_le.mp hn).trans (Nat.cast_le.mpr le_rfl)
          have he_ge : 1 ≤ ε * ((M y : ℝ) + 1) := by
            have hlt : 1 / ε < (M y : ℝ) + 1 :=
              lt_of_le_of_lt h1ε (by exact_mod_cast Nat.lt_succ_of_lt hn_lt)
            exact ((div_le_iff₀ hε).mp hlt.le).trans_eq (mul_comm _ _)
          have hw_le : w n y ≤ 1 := max_le (by linarith [(y.2.1 n).2,
            show (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) by positivity]) zero_le_one
          exact hw_le.trans he_ge
      · have hpos : 0 ≤ x n y - z m y := by
          dsimp [x, z]
          have : 1 / ((m : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
          linarith [(y.2.1 n).1]
        dsimp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply]
        rw [abs_of_nonneg hpos]
        dsimp [x, z, w, r]
        linarith [le_max_left (y.1 n - 1 / ((m : ℝ) + 1)) 0]
    have hz_conv : ruConvergence.Converges z 0 :=
      ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun ε hε ↦ by
        obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hε
        refine ⟨m₀, fun m hm y ↦ ?_⟩
        rw [Pi.zero_apply, sub_zero, abs_of_nonneg (by positivity : 0 ≤ z m y), mul_one]
        have hm' : 1 / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
        exact hm'.trans hm₀.le⟩
    have h0_mem := isCClosed_iff.mp hclosed z 0 hz_mem hz_conv
    rw [mem_roughLimitSet_iff, roughConverges_iff] at h0_mem
    obtain ⟨w, ⟨e, he, hw⟩, hxw⟩ := h0_mem
    have hyw : ∀ (n : ℕ) (y : RuUnitSeq), y.1 n ≤ w n y := fun n y ↦ by
      have h := hxw n y
      dsimp only [Pi.abs_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at h
      have hpos : 0 ≤ 1 + y.1 n - 0 := by linarith [(y.2.1 n).1]
      rw [abs_of_nonneg hpos] at h
      linarith
    let N : ℕ → ℕ := fun k ↦ Classical.choose (hw (1 / ((k : ℝ) + 1) ^ 2) (by positivity))
    have hN : ∀ (k n : ℕ), N k ≤ n → ∀ y : RuUnitSeq,
        |w n y - 0| ≤ (1 / ((k : ℝ) + 1) ^ 2) * e y := fun k ↦
      Classical.choose_spec (hw (1 / ((k : ℝ) + 1) ^ 2) (by positivity))
    let M : ℕ → ℕ := Nat.rec (N 0) (fun k mk ↦ max (mk + 1) (N (k + 1)))
    have hM_mono : StrictMono M := strictMono_nat_of_lt_succ fun k ↦
      Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    have hNM : ∀ k : ℕ, N k ≤ M k := fun k ↦ match k with
      | 0 => le_rfl
      | _ + 1 => le_max_right _ _
    let y₀_fun : ℕ → ℝ := fun n ↦
      @dite ℝ (∃ k : ℕ, M k = n) (Classical.propDecidable _)
        (fun h ↦ 1 / (((Classical.choose h : ℕ) : ℝ) + 1)) (fun _ ↦ 0)
    have hy₀_pos : ∀ {n : ℕ} (h : ∃ k : ℕ, M k = n),
        y₀_fun n = 1 / (((Classical.choose h : ℕ) : ℝ) + 1) := fun h ↦ by
      dsimp only [y₀_fun]
      exact dite_eq_left_of_eq_true (eq_true h)
    have hy₀_neg : ∀ {n : ℕ}, (¬ ∃ k : ℕ, M k = n) → y₀_fun n = 0 := fun hn ↦ by
      dsimp only [y₀_fun]
      exact dite_eq_right_of_eq_false (eq_false hn)
    have hy₀_mem : ∀ n : ℕ, 0 ≤ y₀_fun n ∧ y₀_fun n ≤ 1 := fun n ↦ by
      by_cases h : ∃ k : ℕ, M k = n
      · rw [hy₀_pos h]
        exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
      · rw [hy₀_neg h]
        exact ⟨le_rfl, zero_le_one⟩
    have hy₀_tendsto : Tendsto y₀_fun atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
      refine ⟨M K, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hy₀_mem n).1]
      rcases Classical.em (∃ k : ℕ, M k = n) with h | h
      · rw [hy₀_pos h]
        have hMk : M (Classical.choose h) = n := Classical.choose_spec h
        have hKk : K ≤ Classical.choose h := hM_mono.le_iff_le.mp (hMk.symm ▸ hn)
        have hdiv : 1 / (((Classical.choose h : ℕ) : ℝ) + 1) ≤ 1 / ((K : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hKk)
        exact hdiv.trans_lt hK
      · rw [hy₀_neg h]
        exact hε
    let y₀ : RuUnitSeq := ⟨y₀_fun, hy₀_mem, hy₀_tendsto⟩
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (e y₀)
    have hy₀_val : y₀.1 (M K₀) = 1 / ((K₀ : ℝ) + 1) := by
      have hex : ∃ k : ℕ, M k = M K₀ := ⟨K₀, rfl⟩
      have hk_eq : Classical.choose hex = K₀ := hM_mono.injective (Classical.choose_spec hex)
      change y₀_fun (M K₀) = _
      rw [hy₀_pos hex, hk_eq]
    have hle1 : y₀.1 (M K₀) ≤ w (M K₀) y₀ := hyw (M K₀) y₀
    have hle2 : w (M K₀) y₀ ≤ (1 / ((K₀ : ℝ) + 1) ^ 2) * e y₀ := by
      have habs := hN K₀ (M K₀) (hNM K₀) y₀
      rw [sub_zero] at habs
      exact (le_abs_self _).trans habs
    have hlt : (1 / ((K₀ : ℝ) + 1) ^ 2) * e y₀ < 1 / ((K₀ : ℝ) + 1) := by
      have he_lt : e y₀ < (K₀ : ℝ) + 1 := hK₀.trans (by linarith)
      calc (1 / ((K₀ : ℝ) + 1) ^ 2) * e y₀
          < (1 / ((K₀ : ℝ) + 1) ^ 2) * ((K₀ : ℝ) + 1) :=
            mul_lt_mul_of_pos_left he_lt (by positivity)
        _ = 1 / ((K₀ : ℝ) + 1) := by field_simp
    linarith

/-- In any locally solid topological vector lattice `E`, the rough limit set
`roughLimitSet (NetConvergence.ofTopologicalSpace E) r x` is topologically closed. -/
theorem isClosed_roughLimitSet_locallySolid {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsLocallySolid E]
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    IsClosed (roughLimitSet (NetConvergence.ofTopologicalSpace.{u} E) r x) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro a ha
  rw [Set.mem_compl_iff, mem_roughLimitSet_iff, roughConverges_iff] at ha; push Not at ha
  let u : A → E := fun α ↦ (|x α - a| - r)⁺
  have hnot_tendsto : ¬ Tendsto u atTop (𝓝 0) := fun hu ↦
    let ⟨α, hα⟩ := ha u (NetConvergence.ofTopologicalSpace_converges_iff.mpr hu)
    hα (sub_le_iff_le_add.mp (le_posPart (|x α - a| - r)))
  have hexU : ∃ U ∈ 𝓝 (0 : E), ∀ α₀ : A, ∃ α : A, α₀ ≤ α ∧ u α ∉ U := by
    by_contra hall; push Not at hall
    exact hnot_tendsto (Filter.tendsto_def.mpr fun U hU ↦ Filter.eventually_atTop.mpr (hall U hU))
  obtain ⟨U, hU, hU_cofinal⟩ := hexU
  obtain ⟨V, hV, hVs, hVU⟩ := IsLocallySolid.exists_isSolid_nhds_zero hU
  obtain ⟨W₀, hW₀, hW₀_add⟩ := exists_nhds_zero_half hV
  obtain ⟨W, hW, hWs, hWW₀⟩ := IsLocallySolid.exists_isSolid_nhds_zero hW₀
  have hnhds : {z : E | a - z ∈ W} ∈ 𝓝 a :=
    (continuous_const.sub continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  refine Filter.mem_of_superset hnhds fun z hz ↦ ?_
  rw [Set.mem_compl_iff, mem_roughLimitSet_iff, roughConverges_iff]
  rintro ⟨w, hw, hxw⟩
  rw [NetConvergence.ofTopologicalSpace_converges_iff] at hw
  obtain ⟨α₀, hα₀⟩ := Filter.eventually_atTop.mp (hw.eventually_mem hW)
  obtain ⟨α, hα_ge, hα_notU⟩ := hU_cofinal α₀
  apply hα_notU
  have h1 : u α ≤ |w α| + |a - z| := by
    have hsub_le : |x α - a| - r ≤ |w α| + |a - z| := by
      rw [sub_le_iff_le_add]
      calc |x α - a| = |(x α - z) + (z - a)| := by rw [sub_add_sub_cancel]
        _ ≤ |x α - z| + |z - a| := abs_add_le _ _
        _ ≤ (w α + r) + |a - z| := by rw [abs_sub_comm z a]; exact add_le_add_left (hxw α) _
        _ ≤ (|w α| + r) + |a - z| := add_le_add_left (add_le_add_left (le_abs_self _) r) _
        _ = (|w α| + |a - z|) + r := by ac_rfl
    exact sup_le hsub_le (add_nonneg (abs_nonneg _) (abs_nonneg _))
  have habs_w : |w α| ∈ W₀ := hWW₀ (hWs (hα₀ α hα_ge) (by rw [abs_abs]))
  have habs_az : |a - z| ∈ W₀ := hWW₀ (hWs hz (by rw [abs_abs]))
  refine hVU (hVs (hW₀_add _ habs_w _ habs_az) ?_)
  rw [abs_of_nonneg (posPart_nonneg (|x α - a| - r)),
    abs_of_nonneg (add_nonneg (abs_nonneg (w α)) (abs_nonneg (a - z)))]
  exact h1

/-- In any locally solid topological vector lattice `E`, the rough limit set is `c`-closed with
respect to `NetConvergence.ofTopologicalSpace E`. -/
theorem isCClosed_roughLimitSet_locallySolid {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E] [IsLocallySolid E]
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    IsCClosed (NetConvergence.ofTopologicalSpace.{u} E)
      (roughLimitSet (NetConvergence.ofTopologicalSpace.{u} E) r x) := by
  rw [isCClosed_iff]; intro B _ _ _ z a hz hza
  exact (isClosed_roughLimitSet_locallySolid r x).mem_of_tendsto
    (NetConvergence.ofTopologicalSpace_converges_iff.mp hza) (Filter.Eventually.of_forall hz)

/-- When `r = 0` under an additive convergence `c` with `c`-closed positive cone,
`roughLimitSet c 0 x` is `c`-closed. -/
theorem isCClosed_roughLimitSet_zero {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {c : NetConvergence.{u} E} (hadd : IsAdditiveConvergence c)
    (hcone : IsCClosed c {z : E | 0 ≤ z}) {A : Type u} [Preorder A] [Nonempty A]
    [IsDirectedOrder A] (x : A → E) :
    IsCClosed c (roughLimitSet c 0 x) := by
  rw [isCClosed_iff]
  intro B _ _ _ z a hz hza
  let β₀ : B := Classical.arbitrary B
  have hconst : z = fun _ : B ↦ z β₀ := funext fun β ↦
    roughLimitSet_zero_subsingleton hadd hcone x (hz β) (hz β₀)
  have hz' : c.Converges (fun _ : B ↦ z β₀) a := hconst ▸ hza
  have hge : 0 ≤ a - z β₀ := isCClosed_iff.mp hcone (fun _ : B ↦ (0 : E)) (a - z β₀)
    (fun _ ↦ le_rfl)
    (by simpa only [sub_self] using hadd.sub_converges_same hz' (c.converges_const (z β₀)))
  have hle : 0 ≤ z β₀ - a := isCClosed_iff.mp hcone (fun _ : B ↦ (0 : E)) (z β₀ - a)
    (fun _ ↦ le_rfl)
    (by simpa only [sub_self] using hadd.sub_converges_same (c.converges_const (z β₀)) hz')
  have ha_eq : a = z β₀ := le_antisymm (sub_nonneg.mp hle) (sub_nonneg.mp hge)
  exact ha_eq ▸ hz β₀

/-- Every topological additive group with a lattice order whose induced net convergence
`NetConvergence.ofTopologicalSpace E` is full and lattice is locally solid (`IsLocallySolid E`). -/
theorem isLocallySolid_of_full_lattice {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (hfull : IsFullConvergence (NetConvergence.ofTopologicalSpace.{w} E))
    (hlat : IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{w} E)) :
    IsLocallySolid E := by
  rw [isLocallySolid_iff]
  intro U hU
  have hexW : ∃ W ∈ 𝓝 (0 : E), ∀ x ∈ W, ∀ y : E, |y| ≤ |x| → y ∈ U := by
    by_contra hnot
    push Not at hnot
    let I := {W : (Set E)ᵒᵈ // OrderDual.ofDual W ∈ 𝓝 (0 : E)}
    let _ : Nonempty I := ⟨⟨OrderDual.toDual Set.univ, Filter.univ_mem⟩⟩
    let _ : IsDirectedOrder I :=
      ⟨fun W₁ W₂ ↦ ⟨⟨OrderDual.toDual (OrderDual.ofDual W₁.1 ∩ OrderDual.ofDual W₂.1),
          Filter.inter_mem W₁.2 W₂.2⟩,
        Set.inter_subset_left, Set.inter_subset_right⟩⟩
    choose x hxW y hyx hyU using fun W : I ↦ hnot (OrderDual.ofDual W.1) W.2
    have hx0 : Tendsto x atTop (𝓝 (0 : E)) := by
      rw [Filter.tendsto_def]
      intro V hV
      exact Filter.eventually_atTop.mpr ⟨⟨OrderDual.toDual V, hV⟩, fun W hW ↦ hW (hxW W)⟩
    have hxabs : (NetConvergence.ofTopologicalSpace.{w} E).Converges (fun W : I ↦ |x W|) 0 := by
      simpa only [abs_zero] using
        isLatticeConvergence_iff.mp hlat (NetConvergence.ofTopologicalSpace_converges_iff.mpr hx0)
    have hypos : Tendsto (fun W : I ↦ (y W)⁺) atTop (𝓝 (0 : E)) :=
      NetConvergence.ofTopologicalSpace_converges_iff.mp <|
        isFullConvergence_iff.mp hfull hxabs fun W ↦
          ⟨posPart_nonneg (y W), (sup_le (le_abs_self _) (abs_nonneg _)).trans (hyx W)⟩
    have hyneg : Tendsto (fun W : I ↦ (y W)⁻) atTop (𝓝 (0 : E)) :=
      NetConvergence.ofTopologicalSpace_converges_iff.mp <|
        isFullConvergence_iff.mp hfull hxabs fun W ↦
          ⟨negPart_nonneg (y W), (sup_le (neg_le_abs _) (abs_nonneg _)).trans (hyx W)⟩
    have hy0 : Tendsto y atTop (𝓝 (0 : E)) := by
      simpa only [posPart_sub_negPart, sub_zero] using hypos.sub hyneg
    obtain ⟨W₀, hW₀⟩ := Filter.eventually_atTop.mp (hy0.eventually_mem hU)
    exact hyU W₀ (hW₀ W₀ le_rfl)
  obtain ⟨W, hW, hW_sub⟩ := hexW
  refine ⟨{y : E | ∃ x ∈ W, |y| ≤ |x|}, Filter.mem_of_superset hW fun x hx ↦ ⟨x, hx, le_rfl⟩,
    ?_, ?_⟩
  · rintro y ⟨x, hx, hyx⟩ z hzy
    exact ⟨x, hx, hzy.trans hyx⟩
  · rintro y ⟨x, hx, hyx⟩
    exact hW_sub x hx y hyx

/-- For any topological additive group with a lattice order whose induced net convergence is full
and lattice, the rough limit set `roughLimitSet (NetConvergence.ofTopologicalSpace E) r x` is
topologically closed. -/
theorem isClosed_roughLimitSet_of_topological_full_lattice {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (hfull : IsFullConvergence (NetConvergence.ofTopologicalSpace.{w} E))
    (hlat : IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{w} E))
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    IsClosed (roughLimitSet (NetConvergence.ofTopologicalSpace.{u} E) r x) :=
  let _ : IsLocallySolid E := isLocallySolid_of_full_lattice hfull hlat
  isClosed_roughLimitSet_locallySolid r x

/-- For any topological additive group with a lattice order whose induced net convergence is full
and lattice, the rough limit set is `c`-closed with respect to
`NetConvergence.ofTopologicalSpace E`. -/
theorem isCClosed_roughLimitSet_of_topological_full_lattice {E : Type w} [AddCommGroup E]
    [Lattice E] [IsOrderedAddMonoid E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    (hfull : IsFullConvergence (NetConvergence.ofTopologicalSpace.{w} E))
    (hlat : IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{w} E))
    (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → E) :
    IsCClosed (NetConvergence.ofTopologicalSpace.{u} E)
      (roughLimitSet (NetConvergence.ofTopologicalSpace.{u} E) r x) :=
  let _ : IsLocallySolid E := isLocallySolid_of_full_lattice hfull hlat
  isCClosed_roughLimitSet_locallySolid r x

/-- In any Riesz space `E`, `roughLimitSet (NetConvergence.ofOrderTendsto E) r x` is
order-closed (`c`-closed with respect to `NetConvergence.ofOrderTendsto E`). -/
theorem isCClosed_roughLimitSet_ofOrderTendsto {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → E) :
    IsCClosed (NetConvergence.ofOrderTendsto.{u} E)
      (roughLimitSet (NetConvergence.ofOrderTendsto.{u} E) r x) := by
  rw [isCClosed_iff]
  intro B _ _ _ z z₀ hz hzz₀
  rw [NetConvergence.ofOrderTendsto_converges_iff, VectorLattice.orderTendsto_iff] at hzz₀
  obtain ⟨Sz, hSz_ne, _, hSz_GLB, hSz_cov⟩ := hzz₀
  let u : A → E := fun α ↦ (|x α - z₀| - r)⁺
  let S : Set E := {d : E | ∃ α₀ : A, ∀ α ≥ α₀, u α ≤ d}
  have hS_from : ∀ s' ∈ Sz, ∃ Sy : Set E, Sy.Nonempty ∧ IsGLB Sy 0 ∧
      ∀ s ∈ Sy, s + s' ∈ S := by
    intro s' hs'
    obtain ⟨β₀, hβ₀⟩ := hSz_cov s' hs'
    have hzβ : z β₀ ∈ roughLimitSet (NetConvergence.ofOrderTendsto.{u} E) r x := hz β₀
    rw [mem_roughLimitSet_iff, roughConverges_iff] at hzβ
    obtain ⟨y, hy, hxy⟩ := hzβ
    rw [NetConvergence.ofOrderTendsto_converges_iff, VectorLattice.orderTendsto_iff] at hy
    obtain ⟨Sy, hSy_ne, _, hSy_GLB, hSy_cov⟩ := hy
    refine ⟨Sy, hSy_ne, hSy_GLB, fun s hs ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hSy_cov s hs
    refine ⟨α₀, fun α hα ↦ ?_⟩
    have hyα : y α ≤ s := (le_abs_self (y α)).trans (by simpa only [sub_zero] using hα₀ α hα)
    have hss' : 0 ≤ s + s' := add_nonneg (hSy_GLB.1 hs) (hSz_GLB.1 hs')
    have hdiff : |x α - z₀| - r ≤ s + s' := by
      rw [sub_le_iff_le_add]
      calc |x α - z₀| = |(x α - z β₀) + (z β₀ - z₀)| := by rw [sub_add_sub_cancel]
        _ ≤ |x α - z β₀| + |z β₀ - z₀| := abs_add_le _ _
        _ ≤ (y α + r) + s' := add_le_add (hxy α) (hβ₀ β₀ le_rfl)
        _ ≤ (s + r) + s' := add_le_add (add_le_add hyα le_rfl) le_rfl
        _ = (s + s') + r := by ac_rfl
    exact sup_le hdiff hss'
  have hS_ne : S.Nonempty := by
    obtain ⟨s', hs'⟩ := hSz_ne
    obtain ⟨Sy, hSy_ne, _, hSy_mem⟩ := hS_from s' hs'
    obtain ⟨s, hs⟩ := hSy_ne
    exact ⟨s + s', hSy_mem s hs⟩
  have hS_dir : DirectedOn (· ≥ ·) S := by
    rintro d₁ ⟨α₁, hα₁⟩ d₂ ⟨α₂, hα₂⟩
    obtain ⟨α₀, h₁, h₂⟩ := directed_of (· ≤ ·) α₁ α₂
    exact ⟨d₁ ⊓ d₂, ⟨α₀, fun α hα ↦ le_inf (hα₁ α (h₁.trans hα)) (hα₂ α (h₂.trans hα))⟩,
      inf_le_left, inf_le_right⟩
  have hS_GLB : IsGLB S 0 := by
    refine ⟨?_, fun h hh ↦ hSz_GLB.2 fun s' hs' ↦ ?_⟩
    · rintro d ⟨α₀, hα₀⟩
      exact (posPart_nonneg _).trans (hα₀ α₀ le_rfl)
    · obtain ⟨Sy, _, hSy_GLB, hSy_mem⟩ := hS_from s' hs'
      have hsub : h - s' ≤ 0 := hSy_GLB.2 fun s hs ↦ sub_le_iff_le_add.mpr (hh (hSy_mem s hs))
      exact sub_nonpos.mp hsub
  have hu_conv : VectorLattice.OrderTendsto u 0 :=
    VectorLattice.orderTendsto_iff.mpr ⟨S, hS_ne, hS_dir, hS_GLB, fun d ⟨α₀, hα₀⟩ ↦
      ⟨α₀, fun α hα ↦ by
        have hnonneg : (0 : E) ≤ u α := posPart_nonneg (|x α - z₀| - r)
        simpa only [sub_zero, abs_of_nonneg hnonneg] using hα₀ α hα⟩⟩
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  exact ⟨u, NetConvergence.ofOrderTendsto_converges_iff.mpr hu_conv,
    fun α ↦ sub_le_iff_le_add.mp (le_posPart (|x α - z₀| - r))⟩

/-- In any Riesz space `E`, `roughLimitSet (NetConvergence.ofOrder E) r x` is order-closed
(`c`-closed with respect to `NetConvergence.ofOrder E`). -/
theorem isCClosed_roughLimitSet_ofOrder {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (r : E) {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → E) :
    IsCClosed (NetConvergence.ofOrder.{u} E)
      (roughLimitSet (NetConvergence.ofOrder.{u} E) r x) := by
  rw [isCClosed_iff]
  intro B _ _ _ z z₀ hz hzz₀
  rw [NetConvergence.ofOrder_converges_iff, Order.orderConverges_iff] at hzz₀
  rcases hzz₀ with ⟨Mz, Nz, hMz_ne, _, hMz_LUB, hNz_ne, _, hNz_GLB, hzz₀_conv⟩
  let u : A → E := fun α ↦ (|x α - z₀| - r)⁺
  let S : Set E := {d : E | ∃ α₀ : A, ∀ α ≥ α₀, u α ≤ d}
  have hS_from : ∀ m' ∈ Mz, ∀ n' ∈ Nz, ∃ Nw : Set E, Nw.Nonempty ∧ IsGLB Nw 0 ∧
      ∀ n ∈ Nw, n + (n' - m') ∈ S := by
    intro m' hm' n' hn'
    obtain ⟨β₀, hβ₀⟩ := hzz₀_conv m' hm' n' hn'
    have hzm : m' ≤ z β₀ := (hβ₀ β₀ le_rfl).1
    have hzn : z β₀ ≤ n' := (hβ₀ β₀ le_rfl).2
    have hz₀m : m' ≤ z₀ := hMz_LUB.1 hm'
    have hz₀n : z₀ ≤ n' := hNz_GLB.1 hn'
    have hz_abs : |z β₀ - z₀| ≤ n' - m' :=
      sup_le (sub_le_sub hzn hz₀m) (by rw [neg_sub]; exact sub_le_sub hz₀n hzm)
    have hzβ : z β₀ ∈ roughLimitSet (NetConvergence.ofOrder.{u} E) r x := hz β₀
    rw [mem_roughLimitSet_iff, roughConverges_iff] at hzβ
    obtain ⟨y, hy, hxy⟩ := hzβ
    rw [NetConvergence.ofOrder_converges_iff, Order.orderConverges_iff] at hy
    rcases hy with ⟨Mw, Nw, ⟨m₀, hm₀⟩, _, _, hNw_ne, _, hNw_GLB, hy_conv⟩
    refine ⟨Nw, hNw_ne, hNw_GLB, fun n hn ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hy_conv m₀ hm₀ n hn
    refine ⟨α₀, fun α hα ↦ ?_⟩
    have hnonneg : 0 ≤ n + (n' - m') :=
      add_nonneg (hNw_GLB.1 hn) (sub_nonneg.mpr (hz₀m.trans hz₀n))
    have hdiff : |x α - z₀| - r ≤ n + (n' - m') := by
      rw [sub_le_iff_le_add]
      calc |x α - z₀| = |(x α - z β₀) + (z β₀ - z₀)| := by rw [sub_add_sub_cancel]
        _ ≤ |x α - z β₀| + |z β₀ - z₀| := abs_add_le _ _
        _ ≤ (y α + r) + (n' - m') := add_le_add (hxy α) hz_abs
        _ ≤ (n + r) + (n' - m') := add_le_add (add_le_add (hα₀ α hα).2 le_rfl) le_rfl
        _ = (n + (n' - m')) + r := by ac_rfl
    exact sup_le hdiff hnonneg
  have hS_ne : S.Nonempty := by
    obtain ⟨m', hm'⟩ := hMz_ne; obtain ⟨n', hn'⟩ := hNz_ne
    obtain ⟨Nw, hNw_ne, _, hNw_mem⟩ := hS_from m' hm' n' hn'
    obtain ⟨n, hn⟩ := hNw_ne
    exact ⟨n + (n' - m'), hNw_mem n hn⟩
  have hS_dir : DirectedOn (· ≥ ·) S := by
    rintro d₁ ⟨α₁, hα₁⟩ d₂ ⟨α₂, hα₂⟩
    obtain ⟨α₀, h₁, h₂⟩ := directed_of (· ≤ ·) α₁ α₂
    exact ⟨d₁ ⊓ d₂, ⟨α₀, fun α hα ↦ le_inf (hα₁ α (h₁.trans hα)) (hα₂ α (h₂.trans hα))⟩,
      inf_le_left, inf_le_right⟩
  have hS_GLB : IsGLB S 0 := by
    refine ⟨?_, fun h hh ↦ ?_⟩
    · rintro d ⟨α₀, hα₀⟩
      exact (posPart_nonneg _).trans (hα₀ α₀ le_rfl)
    · have hle_z₀ : ∀ m' ∈ Mz, h + m' ≤ z₀ := fun m' hm' ↦ hNz_GLB.2 fun n' hn' ↦ by
        obtain ⟨Nw, _, hNw_GLB, hNw_mem⟩ := hS_from m' hm' n' hn'
        have hsub : h - (n' - m') ≤ 0 :=
          hNw_GLB.2 fun n hn ↦ sub_le_iff_le_add.mpr (hh (hNw_mem n hn))
        exact le_sub_iff_add_le.mp (sub_nonpos.mp hsub)
      have hz₀_le : z₀ ≤ z₀ - h := hMz_LUB.2 fun m' hm' ↦ le_sub_iff_add_le'.mpr (hle_z₀ m' hm')
      have hadd_le : z₀ + h ≤ z₀ := le_sub_iff_add_le.mp hz₀_le
      exact le_of_add_le_add_left (a := z₀) (by simpa only [add_zero] using hadd_le)
  have hu_conv : Order.OrderConverges u 0 := Order.orderConverges_iff.mpr
    ⟨{(0 : E)}, S, Set.singleton_nonempty 0,
      fun _ h₁ _ h₂ ↦ ⟨0, Set.mem_singleton 0, h₁.le, h₂.le⟩, isLUB_singleton,
      hS_ne, hS_dir, hS_GLB, fun m hm d ⟨α₀, hα₀⟩ ↦ by
        rw [Set.mem_singleton_iff] at hm; subst hm
        exact ⟨α₀, fun α hα ↦ ⟨posPart_nonneg _, hα₀ α hα⟩⟩⟩
  rw [mem_roughLimitSet_iff, roughConverges_iff]
  exact ⟨u, NetConvergence.ofOrder_converges_iff.mpr hu_conv,
    fun α ↦ sub_le_iff_le_add.mp (le_posPart (|x α - z₀| - r))⟩

/-! ### Convexity, Linear Operators, and Counterexample Without Linearity -/

section RealRiesz

variable {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [Module ℝ E]
  {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]

/-- Under a linear convergence `c` on a Riesz space `E`, if `w₁ ∈ roughLimitSet c r₁ x`,
`w₂ ∈ roughLimitSet c r₂ x`, and `0 ≤ γ ≤ 1`, then
`γ • w₁ + (1 - γ) • w₂ ∈ roughLimitSet c (γ • r₁ + (1 - γ) • r₂) x`. -/
theorem roughLimitSet_convex_comb [PosSMulMono ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) {r₁ r₂ : E} {x : A → E} {w₁ w₂ : E}
    (hw₁ : w₁ ∈ roughLimitSet c r₁ x) (hw₂ : w₂ ∈ roughLimitSet c r₂ x)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    γ • w₁ + (1 - γ) • w₂ ∈ roughLimitSet c (γ • r₁ + (1 - γ) • r₂) x := by
  rw [mem_roughLimitSet_iff, roughConverges_iff] at hw₁ hw₂ ⊢
  obtain ⟨u, hu, hxu⟩ := hw₁; obtain ⟨v, hv, hxv⟩ := hw₂
  have h1γ : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1
  have hu' : c.Converges (fun α : A ↦ γ • u α) 0 := by
    simpa using c.converges_subnet
      (hlin.smul_converges (t := fun _ : A ↦ γ) tendsto_const_nhds hu)
      (isSubnet_diag (fun p : A × A ↦ γ • u p.2))
  have hv' : c.Converges (fun α : A ↦ (1 - γ) • v α) 0 := by
    simpa using c.converges_subnet
      (hlin.smul_converges (t := fun _ : A ↦ 1 - γ) tendsto_const_nhds hv)
      (isSubnet_diag (fun p : A × A ↦ (1 - γ) • v p.2))
  have huv : c.Converges (fun α : A ↦ γ • u α + (1 - γ) • v α) 0 := by
    simpa using hlin.isAdditiveConvergence.add_converges_same hu' hv'
  refine ⟨fun α : A ↦ γ • u α + (1 - γ) • v α, huv, fun α ↦ ?_⟩
  have hdecomp : x α - (γ • w₁ + (1 - γ) • w₂) = γ • (x α - w₁) + (1 - γ) • (x α - w₂) := by
    nth_rw 1 [show x α = γ • x α + (1 - γ) • x α by rw [← add_smul, add_sub_cancel, one_smul]]
    rw [smul_sub, smul_sub]; abel
  calc |x α - (γ • w₁ + (1 - γ) • w₂)|
      = |γ • (x α - w₁) + (1 - γ) • (x α - w₂)| := by rw [hdecomp]
    _ ≤ |γ • (x α - w₁)| + |(1 - γ) • (x α - w₂)| := abs_add_le _ _
    _ = γ • |x α - w₁| + (1 - γ) • |x α - w₂| := by
          rw [VectorLattice.abs_smul, VectorLattice.abs_smul, abs_of_nonneg hγ0, abs_of_nonneg h1γ]
    _ ≤ γ • (u α + r₁) + (1 - γ) • (v α + r₂) :=
          add_le_add (smul_le_smul_of_nonneg_left (hxu α) hγ0)
            (smul_le_smul_of_nonneg_left (hxv α) h1γ)
    _ = (γ • u α + (1 - γ) • v α) + (γ • r₁ + (1 - γ) • r₂) := by rw [smul_add, smul_add]; ac_rfl

/-- Under a linear convergence `c` on a Riesz space `E`, `roughLimitSet c r x` is convex. -/
theorem roughLimitSet_convex [PosSMulMono ℝ E] {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) (r : E) (x : A → E) :
    Convex ℝ (roughLimitSet c r x) := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  have hb_eq : b = 1 - a := eq_sub_of_add_eq' hab; subst hb_eq
  have hcomb := roughLimitSet_convex_comb hlin hw₁ hw₂ ha (by linarith)
  rwa [show a • r + (1 - a) • r = r by rw [← add_smul, add_sub_cancel, one_smul]] at hcomb

/-- Under a linear convergence `c` on a Riesz space `E`, if `|x α - w α| →^c 0`, then
`roughLimitSet c r x = roughLimitSet c r w`. -/
theorem roughLimitSet_eq_of_abs_sub_converges_of_linear {c : NetConvergence.{u} E}
    (hlin : IsLinearConvergence c) (r : E) {x w : A → E}
    (hxw : c.Converges (fun α : A ↦ |x α - w α|) 0) :
    roughLimitSet c r x = roughLimitSet c r w :=
  roughLimitSet_eq_of_abs_sub_converges hlin.isAdditiveConvergence r hxw

end RealRiesz

/-- If `T : E →ₚ[ℝ] F` is a positive `(cE, cF)`-continuous linear operator between Riesz spaces and
`a ∈ roughLimitSet cE r x`, then `T a ∈ roughLimitSet cF (T r) (fun α ↦ T (x α))`. -/
theorem map_mem_roughLimitSet_of_positiveLinearMap
    {E : Type w} [AddCommGroup E] [Lattice E] [Module ℝ E]
    {F : Type*} [AddCommGroup F] [Lattice F] [Module ℝ F]
    {cE : NetConvergence.{u} E} {cF : NetConvergence.{u} F}
    (T : E →ₚ[ℝ] F) (hT : IsCContinuous cE cF T) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} (ha : a ∈ roughLimitSet cE r x) :
    T a ∈ roughLimitSet cF (T r) (fun α : A ↦ T (x α)) := by
  rw [mem_roughLimitSet_iff, roughConverges_iff] at ha ⊢
  obtain ⟨y, hy, hxy⟩ := ha
  have hTy : cF.Converges (fun α : A ↦ T (y α)) 0 := by
    have hmap := isCContinuous_iff.mp hT hy; rwa [map_zero] at hmap
  refine ⟨fun α : A ↦ T (y α), hTy, fun α ↦ ?_⟩
  have habs : |T (x α - a)| ≤ T |x α - a| :=
    sup_le (T.monotone (le_abs_self _)) ((map_neg T _).symm.trans_le (T.monotone (neg_le_abs _)))
  calc |T (x α) - T a| = |T (x α - a)| := by rw [← map_sub]
    _ ≤ T |x α - a| := habs
    _ ≤ T (y α + r) := T.monotone (hxy α)
    _ = T (y α) + T r := map_add T (y α) r

/-- Without linearity of `c`, `roughLimitSet c r x` need not be convex: on the Riesz space `ℝ × ℝ`,
there exists a net convergence `c` such that `(1, 0)` and `(0, 1)` belong to
`roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0))` while their midpoint `(1 / 2) • (1, 0) + (1 / 2) • (0, 1)`
does not. -/
theorem roughLimitSet_not_convex_without_linearity :
    ∃ c : NetConvergence.{0} (ℝ × ℝ),
      ((1 : ℝ), (0 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) ∧
        ((0 : ℝ), (1 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) ∧
        (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) ∉
          roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) ∧
        ¬ Convex ℝ (roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0))) := by
  let c : NetConvergence.{0} (ℝ × ℝ) := {
    limits := fun {A _ _ _} u ↦ {a | ∃ α₀ : A, ∀ α : A, α₀ ≤ α →
      u α - a = (0, 0) ∨ u α - a = (1, 0) ∨ u α - a = (0, 1)}
    converges_const := fun {A _ _ _} a ↦ ⟨Classical.arbitrary A, fun _ _ ↦ Or.inl (sub_self a)⟩
    converges_subnet := fun {A B _ _ _ _ _ _ u v φ a} ⟨α₀, hα₀⟩ hφ ↦ by
      obtain ⟨hvu, hcof⟩ := isSubnet_iff.mp hφ; obtain ⟨β₀, hβ₀⟩ := hcof α₀
      exact ⟨β₀, fun β hβ ↦ by rw [hvu β]; exact hα₀ (φ β) (hβ₀ β hβ)⟩
    converges_of_tail := fun _ ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ ↦
      ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩
  }
  have habs (p : ℝ × ℝ) : |p| = (|p.1|, |p.2|) := rfl
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    refine ⟨fun _ ↦ (1, 0), ⟨0, fun _ _ ↦ Or.inr (Or.inl (sub_zero _))⟩, fun _ ↦ ?_⟩
    rw [habs]; constructor <;> norm_num
  have h01 : ((0 : ℝ), (1 : ℝ)) ∈ roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    refine ⟨fun _ ↦ (0, 1), ⟨0, fun _ _ ↦ Or.inr (Or.inr (sub_zero _))⟩, fun _ ↦ ?_⟩
    rw [habs]; constructor <;> norm_num
  have hmid : (1 / 2 : ℝ) • ((1 : ℝ), (0 : ℝ)) + (1 / 2 : ℝ) • ((0 : ℝ), (1 : ℝ)) ∉
      roughLimitSet c 0 (fun _ : ℕ ↦ (0, 0)) := by
    rw [mem_roughLimitSet_iff, roughConverges_iff]
    rintro ⟨y, ⟨n₀, hn₀⟩, hy_le⟩
    have hle := hy_le n₀; rw [habs] at hle
    have h1 : (1 / 2 : ℝ) ≤ (y n₀).1 := by have := hle.1; norm_num at this; linarith
    have h2 : (1 / 2 : ℝ) ≤ (y n₀).2 := by have := hle.2; norm_num at this; linarith
    rcases hn₀ n₀ le_rfl with hcase | hcase | hcase <;> rw [sub_zero] at hcase
    · rw [hcase] at h1; norm_num at h1
    · rw [hcase] at h2; norm_num at h2
    · rw [hcase] at h1; norm_num at h1
  exact ⟨c, h10, h01, hmid, fun hconv ↦ hmid (hconv h10 h01 (by norm_num) (by norm_num)
    (by norm_num))⟩

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

/-- Joint intended-domain witness on the two-dimensional Banach lattice `Fin 2 → ℝ` equipped with
`NetConvergence.ofTopologicalSpace (Fin 2 → ℝ)`, strictly positive roughness `fun _ ↦ 1`, and the
non-constant convergent sequence `fun n _ ↦ ((n + 1 : ℕ) : ℝ)⁻¹`, simultaneously inhabiting
linearity, fullness, lattice continuity, closedness of the positive cone, local solidity, Dedekind
completeness, and a closed, convex, nontrivial rough limit set. -/
theorem intendedDomain_banachLattice_witness :
    IsLinearConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) ∧
      IsFullConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) ∧
      IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) ∧
      IsCClosed (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) {z : Fin 2 → ℝ | 0 ≤ z} ∧
      (IsLocallySolid (Fin 2 → ℝ) ∧ VectorLattice.IsDedekindComplete (Fin 2 → ℝ)) ∧
      (IsClosed (roughLimitSet (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
          (fun _ ↦ 1) (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹)) ∧
        Convex ℝ (roughLimitSet (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
          (fun _ ↦ 1) (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹))) ∧
      (roughLimitSet (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
        (fun _ ↦ 1) (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹)).Nontrivial := by
  have hlin : IsLinearConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) :=
    ⟨fun hx hy ↦ NetConvergence.ofTopologicalSpace_converges_iff.mpr <|
        ((NetConvergence.ofTopologicalSpace_converges_iff.mp hx).comp tendsto_fst_atTop).add
          ((NetConvergence.ofTopologicalSpace_converges_iff.mp hy).comp tendsto_snd_atTop),
      fun ht hx ↦ NetConvergence.ofTopologicalSpace_converges_iff.mpr <|
        (ht.comp tendsto_fst_atTop).smul
          ((NetConvergence.ofTopologicalSpace_converges_iff.mp hx).comp tendsto_snd_atTop)⟩
  have hfull : IsFullConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) := by
    rw [isFullConvergence_iff]; intro A _ _ _ x y hx hy
    rw [NetConvergence.ofTopologicalSpace_converges_iff] at hx ⊢
    exact tendsto_pi_nhds.mpr fun i ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds (tendsto_pi_nhds.mp hx i) (fun α ↦ (hy α).1 i) (fun α ↦ (hy α).2 i)
  have hlat : IsLatticeConvergence (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)) := by
    rw [isLatticeConvergence_iff]; intro A _ _ _ x a hx
    exact NetConvergence.ofTopologicalSpace_converges_iff.mpr <|
      IsLocallySolid.continuous_abs.continuousAt.tendsto.comp
        (NetConvergence.ofTopologicalSpace_converges_iff.mp hx)
  have hcone : IsCClosed (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ))
      {z : Fin 2 → ℝ | 0 ≤ z} := by
    rw [isCClosed_iff]; intro A _ _ _ x a hx hxa
    exact IsLocallySolid.isClosed_nonneg.mem_of_tendsto
      (NetConvergence.ofTopologicalSpace_converges_iff.mp hxa) (Filter.Eventually.of_forall hx)
  refine ⟨hlin, hfull, hlat, hcone, ⟨inferInstance, inferInstance⟩,
    ⟨isClosed_roughLimitSet_locallySolid _ _, roughLimitSet_convex hlin _ _⟩, ?_⟩
  have hx0 : (NetConvergence.ofTopologicalSpace.{0} (Fin 2 → ℝ)).Converges
      (fun (n : ℕ) (_ : Fin 2) ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 :=
    NetConvergence.ofTopologicalSpace_converges_iff.mpr <| tendsto_pi_nhds.mpr fun _ ↦
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  rw [roughLimitSet_eq_orderBall_of_converges hlin.isAdditiveConvergence hlat hcone
    (fun _ : Fin 2 ↦ (1 : ℝ)) hx0]
  refine ⟨fun i ↦ if i = 0 then 1 else -1, fun i ↦ by fin_cases i <;> simp,
    fun i ↦ if i = 0 then -1 else 1, fun i ↦ by fin_cases i <;> simp, ?_⟩
  intro heq; have h0 := congr_fun heq 0; norm_num at h0

end Papers.arxiv_2508_11320
