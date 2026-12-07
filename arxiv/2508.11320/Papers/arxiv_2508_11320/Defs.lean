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

public import PaperLib.Algebra.VectorLattice.OrderCauchy
public import PaperLib.Order.Lattice.OrderConvergence.Basic
public import PaperLib.Topology.MetricSpace.ConeMetricSpace.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Foundations of Net Convergence and Rough Convergence on Riesz Spaces

This module formalizes the foundational definitions and preliminary results from Section 1 and
Section 2 of Abdullah Aydın, Mehmet Küçükaslan, and Mokhwetha Mabula, *Rough convergence on Riesz
spaces* (`arXiv:2508.11320v1`), together with the convergence-structure theorem for `rc`-convergence
from Section 3:

1. **Normed rough convergence (Section 1)**: characterization of `NormedRough.RoughConvergesTo`
   via `Filter.limsup` in `EReal` (`roughConvergesTo_iff_limsup_le`), implication from norm
   convergence (`roughConvergesTo_of_tendsto`), non-converse for positive roughness
   (`exists_roughConvergesTo_not_tendsto`), and equivalence with Riesz rough convergence on `ℝ`
   (`roughConvergesTo_iff_roughConverges_real`).
2. **Nets, subnets, and net convergence structures (Section 2)**: subnets (`IsSubnet`), abstract
   net convergence structures (`NetConvergence`), canonical instances from topologies
   (`NetConvergence.ofTopologicalSpace`) and order convergence (`NetConvergence.ofOrder`,
   `NetConvergence.ofOrderTendsto`), and structural predicates (`IsTopologicalConvergence`,
   `IsCClosed`, `IsLinearConvergence`, `IsAdditiveConvergence`, `IsFullConvergence`,
   `IsLatticeConvergence`, `SConverges`, `IsSequentialConvergence`, `fullification`,
   `IsCContinuous`).
3. **Rough `c`-convergence (`rc`-convergence)**: definition (`RoughConverges`), net convergence
   structure (`NetConvergence.rough`), coincidence with `fullification` at `r = 0`
   (`roughConverges_zero_iff_fullification`), monotonicity from `fullification`
   (`RoughConverges.of_fullification`), `r`-perturbation of `c`-convergent nets
   (`RoughConverges.of_converges_abs_sub_le`), and preservation of fullness and lattice properties
   (`RoughConverges.isFullConvergence`, `RoughConverges.isLatticeConvergence`,
   `isFullConvergence_rough`, `isLatticeConvergence_rough`).

## Main declarations

- `Papers.arxiv_2508_11320.roughConvergesTo_iff_limsup_le`,
  `Papers.arxiv_2508_11320.roughConvergesTo_of_tendsto`,
  `Papers.arxiv_2508_11320.roughConvergesTo_iff_roughConverges_real`
- `Papers.arxiv_2508_11320.IsSubnet`, `Papers.arxiv_2508_11320.NetConvergence`,
  `Papers.arxiv_2508_11320.NetConvergence.ofTopologicalSpace`,
  `Papers.arxiv_2508_11320.NetConvergence.ofOrder`,
  `Papers.arxiv_2508_11320.NetConvergence.ofOrderTendsto`
- `Papers.arxiv_2508_11320.IsTopologicalConvergence`, `Papers.arxiv_2508_11320.IsCClosed`,
  `Papers.arxiv_2508_11320.IsLinearConvergence`,
  `Papers.arxiv_2508_11320.IsAdditiveConvergence`, `Papers.arxiv_2508_11320.IsFullConvergence`,
  `Papers.arxiv_2508_11320.IsLatticeConvergence`, `Papers.arxiv_2508_11320.SConverges`,
  `Papers.arxiv_2508_11320.IsSequentialConvergence`, `Papers.arxiv_2508_11320.fullification`,
  `Papers.arxiv_2508_11320.IsCContinuous`
- `Papers.arxiv_2508_11320.RoughConverges`, `Papers.arxiv_2508_11320.NetConvergence.rough`,
  `Papers.arxiv_2508_11320.roughConverges_zero_iff_fullification`,
  `Papers.arxiv_2508_11320.RoughConverges.of_converges_abs_sub_le`,
  `Papers.arxiv_2508_11320.of_converges_abs_sub_le_fails_without_additivity`,
  `Papers.arxiv_2508_11320.isFullConvergence_rough`,
  `Papers.arxiv_2508_11320.isLatticeConvergence_rough`

## Source correspondence

- `AKM_Manuscript.tex` (`arXiv:2508.11320v1`):
  - Section 1, Definition (lines 56–60): `NormedRough.RoughConvergesTo` (reused from
    `PaperLib.Topology.ConeMetricSpace.Basic`), `roughConvergesTo_iff_limsup_le`,
    `roughConvergesTo_of_tendsto`, `exists_roughConvergesTo_not_tendsto`
  - Section 2, Definition (lines 74–79): `IsSubnet`
  - Section 2, Definition 2.2 (lines 82–89): `NetConvergence`
  - Section 2, convergence properties (lines 93–102): `NetConvergence.ofTopologicalSpace`,
    `IsTopologicalConvergence`, `IsCClosed`, `IsLinearConvergence`, `IsAdditiveConvergence`,
    `IsFullConvergence`, `IsLatticeConvergence`, `SConverges`, `IsSequentialConvergence`,
    `fullification`, `IsCContinuous`
  - Section 2, Definition 2.3 (lines 106–112):
    `VectorLattice.TendstoDown` and `VectorLattice.VeryStrongOrderTendsto` (reused from
    `PaperLib.Algebra.VectorLattice.OrderConvergence` and
    `PaperLib.Algebra.VectorLattice.OrderCauchy`), `NetConvergence.ofOrder`,
    `NetConvergence.ofOrderTendsto`
  - Section 2, Definition & motivation (lines 115–134): `RoughConverges`,
    `roughConverges_zero_iff_fullification`, `RoughConverges.of_fullification`,
    `RoughConverges.of_converges_abs_sub_le`, `of_converges_abs_sub_le_fails_without_additivity`,
    `roughConvergesTo_iff_roughConverges_real`
  - Section 2, Remark 2.7 (lines 160–166): `RoughConverges.isFullConvergence`,
    `RoughConverges.isLatticeConvergence`, `isFullConvergence_rough`,
    `isLatticeConvergence_rough`
  - Section 3, Theorem 3.3 (lines 206–224): `NetConvergence.rough`

## Formalization Notes

See `README.md#formalization-notes` for Section 2 perturbation motivation (lines 123–127:
`of_converges_abs_sub_le_fails_without_additivity` and `RoughConverges.of_converges_abs_sub_le`).
-/

public section

namespace Papers.arxiv_2508_11320

open Filter Topology PaperLib PaperLib.ConeMetric
open scoped PaperLib.Order

universe u v w

/-! ### Section 1: Phu Rough Convergence in Seminormed Spaces and `limsup` Characterization -/

/-- A sequence `u : ℕ → X` in a seminormed group is `r`-rough convergent to `x` if and only if
`limsup (fun n ↦ (‖u n - x‖ : EReal)) atTop ≤ (r : EReal)`. -/
theorem roughConvergesTo_iff_limsup_le {X : Type*} [SeminormedAddCommGroup X]
    {r : ℝ} {u : ℕ → X} {x : X} :
    NormedRough.RoughConvergesTo r u x ↔
      Filter.limsup (fun n : ℕ ↦ ((‖u n - x‖ : ℝ) : EReal)) atTop ≤ (r : EReal) := by
  constructor
  · intro h
    refine le_of_forall_gt_imp_ge_of_dense fun y hy ↦ ?_
    induction y using EReal.rec with
    | bot => exact False.elim (not_lt_bot hy)
    | top => exact le_top
    | coe b =>
      have hrb : r < b := EReal.coe_lt_coe_iff.mp hy
      obtain ⟨k, hk⟩ := h (b - r) (sub_pos.mpr hrb)
      refine Filter.limsup_le_of_le ⟨⊥, fun _ _ ↦ bot_le⟩ ?_
      refine Filter.eventually_atTop.mpr ⟨k, fun n hn ↦ EReal.coe_le_coe_iff.mpr ?_⟩
      have hlt := hk n hn
      linarith
  · intro hlim ε hε
    have hlt : Filter.limsup (fun n : ℕ ↦ ((‖u n - x‖ : ℝ) : EReal)) atTop <
        ((r + ε : ℝ) : EReal) :=
      lt_of_le_of_lt hlim (EReal.coe_lt_coe_iff.mpr (lt_add_of_pos_right r hε))
    have hev := Filter.eventually_lt_of_limsup_lt hlt
    obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp hev
    exact ⟨k, fun n hn ↦ EReal.coe_lt_coe_iff.mp (hk n hn)⟩

/-- Every norm-convergent sequence in a seminormed group is rough convergent to the same limit for
every nonnegative roughness radius `0 ≤ r`. -/
theorem roughConvergesTo_of_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {r : ℝ} (hr : 0 ≤ r) {u : ℕ → X} {x : X} (hu : Tendsto u atTop (𝓝 x)) :
    NormedRough.RoughConvergesTo r u x :=
  (NormedRough.roughConvergesTo_zero_iff.mpr hu).mono hr

/-- Rough convergence in `ℝ` with positive roughness `r = 1` does not imply norm convergence:
`(-1)^n` is `1`-rough convergent to `0` without converging in norm to `0`. -/
theorem exists_roughConvergesTo_not_tendsto :
    ∃ u : ℕ → ℝ, NormedRough.RoughConvergesTo 1 u 0 ∧ ¬ Tendsto u atTop (𝓝 (0 : ℝ)) := by
  refine ⟨fun n ↦ (-1 : ℝ) ^ n, NormedRough.roughConvergesTo_neg_one_pow, ?_⟩
  intro ht
  have hcauchy : CauchySeq (fun n : ℕ ↦ (-1 : ℝ) ^ n) := ht.cauchySeq
  exact NormedRough.not_isRoughCauchySeq_zero_neg_one_pow
    (NormedRough.isRoughCauchySeq_zero_iff.mpr hcauchy)

/-! ### Section 2: Nets, Subnets, and Abstract Net Convergence Structures -/

/-- A tail subtype `{ξ : A // α₀ ≤ ξ}` of a directed preorder is directed. -/
scoped instance instIsDirectedOrderTail {A : Type u} [Preorder A] [IsDirectedOrder A] (α₀ : A) :
    IsDirectedOrder {ξ : A // α₀ ≤ ξ} :=
  ⟨fun p q ↦
    let ⟨r, hr₁, hr₂⟩ := directed_of (· ≤ ·) p.1 q.1
    ⟨⟨r, p.2.trans hr₁⟩, hr₁, hr₂⟩⟩

/-- A net `y : B → X` is a *subnet* of `x : A → X` via `φ : B → A` if `y β = x (φ β)` for all
`β : B` and for every `α : A` there exists `β₀ : B` such that `α ≤ φ β` whenever `β₀ ≤ β`. -/
def IsSubnet {A : Type u} {B : Type v} [Preorder A] [Preorder B] {X : Type w}
    (y : B → X) (x : A → X) (φ : B → A) : Prop :=
  (∀ β : B, y β = x (φ β)) ∧ ∀ α : A, ∃ β₀ : B, ∀ β : B, β₀ ≤ β → α ≤ φ β

lemma isSubnet_def {A : Type u} {B : Type v} [Preorder A] [Preorder B] {X : Type w}
    (y : B → X) (x : A → X) (φ : B → A) :
    IsSubnet y x φ =
      ((∀ β : B, y β = x (φ β)) ∧ ∀ α : A, ∃ β₀ : B, ∀ β : B, β₀ ≤ β → α ≤ φ β) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isSubnet_iff {A : Type u} {B : Type v} [Preorder A] [Preorder B] {X : Type w}
    {y : B → X} {x : A → X} {φ : B → A} :
    IsSubnet y x φ ↔
      (∀ β : B, y β = x (φ β)) ∧ ∀ α : A, ∃ β₀ : B, ∀ β : B, β₀ ≤ β → α ≤ φ β :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Every net is a subnet of itself via `id`. -/
lemma isSubnet_id {A : Type u} [Preorder A] {X : Type w} (x : A → X) :
    IsSubnet x x id :=
  ⟨fun _ ↦ rfl, fun α ↦ ⟨α, fun _ h ↦ h⟩⟩

/-- The diagonal embedding `α ↦ (α, α)` exhibits `fun α ↦ z (α, α)` as a subnet of a product net
`z : A × A → X`. -/
lemma isSubnet_diag {A : Type u} [Preorder A] [IsDirectedOrder A] {X : Type w}
    (z : A × A → X) :
    IsSubnet (fun α : A ↦ z (α, α)) z (fun α : A ↦ (α, α)) := by
  refine ⟨fun _ ↦ rfl, fun p ↦ ?_⟩
  obtain ⟨α₀, h₁, h₂⟩ := directed_of (· ≤ ·) p.1 p.2
  exact ⟨α₀, fun α hα ↦ ⟨h₁.trans hα, h₂.trans hα⟩⟩

/-- A *net convergence structure* `c` on a type `X` (for directed index preorders in universe `u`)
assigns a convergence relation `c.Converges x a` to nets `x : A → X` and points `a : X` satisfying
the constant-net, subnet, and tail axioms. -/
@[ext]
structure NetConvergence (X : Type w) where
  /-- The set of limit points assigned to each net `x : A → X`. -/
  limits : ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A], (A → X) → Set X
  /-- Every constant net converges to its constant value. -/
  converges_const : ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (a : X),
    a ∈ limits (fun _ : A ↦ a)
  /-- Every subnet of a convergent net converges to the same limit point. -/
  converges_subnet : ∀ {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → X} {y : B → X} {φ : B → A} {a : X},
    a ∈ limits x → IsSubnet y x φ → a ∈ limits y
  /-- Convergence of a tail `{ξ : A // α₀ ≤ ξ}` implies convergence of the entire net. -/
  converges_of_tail : ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → X} {a : X} (α₀ : A),
    a ∈ limits (fun ξ : {ξ : A // α₀ ≤ ξ} ↦ x ξ.1) → a ∈ limits x

/-- The convergence relation pairing nets `x : A → X` with limit points `a : X`. -/
abbrev NetConvergence.Converges {X : Type w} (c : NetConvergence.{u} X)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X) : Prop :=
  a ∈ c.limits x

/-- The net convergence structure induced by a `TopologicalSpace` via `Tendsto · atTop (𝓝 a)`. -/
def NetConvergence.ofTopologicalSpace (X : Type w) [TopologicalSpace X] :
    NetConvergence.{u} X where
  limits x := {a | Tendsto x atTop (𝓝 a)}
  converges_const _ := tendsto_const_nhds
  converges_subnet hx hφ := by
    have hfun : _ = _ := funext hφ.1
    rw [hfun]
    refine hx.comp (tendsto_atTop.mpr fun α ↦ ?_)
    obtain ⟨β₀, hβ₀⟩ := hφ.2 α
    exact Filter.eventually_atTop.mpr ⟨β₀, fun β hβ ↦ hβ₀ β hβ⟩
  converges_of_tail {A _ _ _ x a} α₀ htail := by
    simp only [Set.mem_ofPred_eq] at htail ⊢
    rw [Filter.tendsto_def] at htail ⊢
    intro U hU
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := Filter.eventually_atTop.mp (htail U hU)
    exact Filter.eventually_atTop.mpr ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩

@[simp]
lemma NetConvergence.ofTopologicalSpace_converges_iff {X : Type w} [TopologicalSpace X]
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → X} {a : X} :
    (NetConvergence.ofTopologicalSpace.{u} X).Converges x a ↔ Tendsto x atTop (𝓝 a) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Order convergence of nets on a partial order via `Order.OrderConverges`, packaged as a
`NetConvergence` structure. -/
def NetConvergence.ofOrder (P : Type w) [PartialOrder P] : NetConvergence.{u} P where
  limits x := {a | Order.OrderConverges x a}
  converges_const a := Order.orderConverges_const a
  converges_subnet {A B _ _ _ _ _ _ x y φ a} hx hφ := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [Order.orderConverges_iff] at hx ⊢
    rcases hx with ⟨M, N, hM, hMdir, hMLUB, hN, hNdir, hNGLB, hconv⟩
    refine ⟨M, N, hM, hMdir, hMLUB, hN, hNdir, hNGLB, fun m hm n hn ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hconv m hm n hn
    obtain ⟨β₀, hβ₀⟩ := hφ.2 α₀
    refine ⟨β₀, fun β hβ ↦ ?_⟩
    rw [hφ.1 β]
    exact hα₀ (φ β) (hβ₀ β hβ)
  converges_of_tail {A _ _ _ x a} α₀ htail := by
    simp only [Set.mem_ofPred_eq] at htail ⊢
    rw [Order.orderConverges_iff] at htail ⊢
    rcases htail with ⟨M, N, hM, hMdir, hMLUB, hN, hNdir, hNGLB, hconv⟩
    refine ⟨M, N, hM, hMdir, hMLUB, hN, hNdir, hNGLB, fun m hm n hn ↦ ?_⟩
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := hconv m hm n hn
    exact ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩

@[simp]
lemma NetConvergence.ofOrder_converges_iff {P : Type w} [PartialOrder P]
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → P} {a : P} :
    (NetConvergence.ofOrder.{u} P).Converges x a ↔ Order.OrderConverges x a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Order convergence of nets on a lattice-ordered additive group via `VectorLattice.OrderTendsto`,
packaged as a `NetConvergence` structure. -/
def NetConvergence.ofOrderTendsto (E : Type w) [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] : NetConvergence.{u} E where
  limits x := {a | VectorLattice.OrderTendsto x a}
  converges_const a := VectorLattice.orderTendsto_const a
  converges_subnet {A B _ _ _ _ _ _ x y φ a} hx hφ := by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    rw [VectorLattice.orderTendsto_iff] at hx ⊢
    rcases hx with ⟨S, hS, hSdir, hSGLB, hconv⟩
    refine ⟨S, hS, hSdir, hSGLB, fun s hs ↦ ?_⟩
    obtain ⟨α₀, hα₀⟩ := hconv s hs
    obtain ⟨β₀, hβ₀⟩ := hφ.2 α₀
    refine ⟨β₀, fun β hβ ↦ ?_⟩
    rw [hφ.1 β]
    exact hα₀ (φ β) (hβ₀ β hβ)
  converges_of_tail {A _ _ _ x a} α₀ htail := by
    simp only [Set.mem_ofPred_eq] at htail ⊢
    rw [VectorLattice.orderTendsto_iff] at htail ⊢
    rcases htail with ⟨S, hS, hSdir, hSGLB, hconv⟩
    refine ⟨S, hS, hSdir, hSGLB, fun s hs ↦ ?_⟩
    obtain ⟨⟨ξ₀, hα₀ξ₀⟩, hξ₀⟩ := hconv s hs
    exact ⟨ξ₀, fun α hα ↦ hξ₀ ⟨α, hα₀ξ₀.trans hα⟩ hα⟩

@[simp]
lemma NetConvergence.ofOrderTendsto_converges_iff {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E]
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E} :
    (NetConvergence.ofOrderTendsto.{u} E).Converges x a ↔ VectorLattice.OrderTendsto x a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-! ### Structural Properties of Net Convergence Structures -/

/-- A net convergence `c` on `X` is *topological* if it is induced by a `TopologicalSpace`
structure on `X`. -/
def IsTopologicalConvergence {X : Type w} (c : NetConvergence.{u} X) : Prop :=
  ∃ τ : TopologicalSpace X, c = @NetConvergence.ofTopologicalSpace.{u} X τ

lemma isTopologicalConvergence_def {X : Type w} (c : NetConvergence.{u} X) :
    IsTopologicalConvergence c =
      (∃ τ : TopologicalSpace X, c = @NetConvergence.ofTopologicalSpace.{u} X τ) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isTopologicalConvergence_iff {X : Type w} {c : NetConvergence.{u} X} :
    IsTopologicalConvergence c ↔
      ∃ τ : TopologicalSpace X, c = @NetConvergence.ofTopologicalSpace.{u} X τ :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A subset `K` of `X` is `c`-closed if every `c`-convergent net in `K` has its limit in `K`. -/
def IsCClosed {X : Type w} (c : NetConvergence.{u} X) (K : Set X) : Prop :=
  ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X),
    (∀ α : A, x α ∈ K) → c.Converges x a → a ∈ K

lemma isCClosed_def {X : Type w} (c : NetConvergence.{u} X) (K : Set X) :
    IsCClosed c K =
      (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X),
        (∀ α : A, x α ∈ K) → c.Converges x a → a ∈ K) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isCClosed_iff {X : Type w} {c : NetConvergence.{u} X} {K : Set X} :
    IsCClosed c K ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X),
        (∀ α : A, x α ∈ K) → c.Converges x a → a ∈ K :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A convergence `c` on a real vector space `E` is *linear* if addition `E × E → E` and scalar
multiplication `ℝ × E → E` preserve `c`-convergence of product nets. -/
structure IsLinearConvergence {E : Type w} [AddCommGroup E] [Module ℝ E]
    (c : NetConvergence.{u} E) : Prop where
  /-- Continuity of vector addition on product nets. -/
  add_converges : ∀ {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → E} {y : B → E} {a b : E},
    c.Converges x a → c.Converges y b →
      c.Converges (fun p : A × B ↦ x p.1 + y p.2) (a + b)
  /-- Continuity of scalar multiplication on product nets. -/
  smul_converges : ∀ {Γ A : Type u} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {t : Γ → ℝ} {x : A → E} {t₀ : ℝ} {a : E},
    Tendsto t atTop (𝓝 t₀) → c.Converges x a →
      c.Converges (fun p : Γ × A ↦ t p.1 • x p.2) (t₀ • a)

/-- Negation preserves convergence in a linear convergence. -/
lemma IsLinearConvergence.neg_converges {E : Type w} [AddCommGroup E] [Module ℝ E]
    {c : NetConvergence.{u} E} (hc : IsLinearConvergence c)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E}
    (hx : c.Converges x a) :
    c.Converges (fun α : A ↦ -x α) (-a) := by
  have hsmul := hc.smul_converges (t := fun _ : A ↦ (-1 : ℝ)) tendsto_const_nhds hx
  have hsub := c.converges_subnet hsmul (isSubnet_diag (fun p : A × A ↦ (-1 : ℝ) • x p.2))
  simpa using hsub

/-- Difference of two convergent nets over separate directed sets converges in a linear
convergence. -/
lemma IsLinearConvergence.sub_converges {E : Type w} [AddCommGroup E] [Module ℝ E]
    {c : NetConvergence.{u} E} (hc : IsLinearConvergence c)
    {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → E} {y : B → E} {a b : E}
    (hx : c.Converges x a) (hy : c.Converges y b) :
    c.Converges (fun p : A × B ↦ x p.1 - y p.2) (a - b) := by
  simpa [sub_eq_add_neg] using hc.add_converges hx (hc.neg_converges hy)

/-- Difference of two convergent nets on the same directed set converges in a linear convergence. -/
lemma IsLinearConvergence.sub_converges_same {E : Type w} [AddCommGroup E] [Module ℝ E]
    {c : NetConvergence.{u} E} (hc : IsLinearConvergence c)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E} {a b : E}
    (hx : c.Converges x a) (hy : c.Converges y b) :
    c.Converges (fun α : A ↦ x α - y α) (a - b) :=
  c.converges_subnet (hc.sub_converges hx hy) (isSubnet_diag (fun p : A × A ↦ x p.1 - y p.2))

/-- A convergence `c` on an additive group `E` is *additive* if `x_α →^c a` and `y_β →^c b` imply
`(x_α + y_β)_{(α, β)} →^c a + b` and `(x_α - y_β)_{(α, β)} →^c a - b`. -/
structure IsAdditiveConvergence {E : Type w} [AddCommGroup E]
    (c : NetConvergence.{u} E) : Prop where
  /-- Product nets of sums converge to the sum of limits. -/
  add_converges : ∀ {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → E} {y : B → E} {a b : E},
    c.Converges x a → c.Converges y b →
      c.Converges (fun p : A × B ↦ x p.1 + y p.2) (a + b)
  /-- Product nets of differences converge to the difference of limits. -/
  sub_converges : ∀ {A B : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    [Preorder B] [Nonempty B] [IsDirectedOrder B]
    {x : A → E} {y : B → E} {a b : E},
    c.Converges x a → c.Converges y b →
      c.Converges (fun p : A × B ↦ x p.1 - y p.2) (a - b)

/-- Every linear convergence is additive. -/
lemma IsLinearConvergence.isAdditiveConvergence {E : Type w} [AddCommGroup E] [Module ℝ E]
    {c : NetConvergence.{u} E} (hc : IsLinearConvergence c) :
    IsAdditiveConvergence c :=
  ⟨hc.add_converges, hc.sub_converges⟩

/-- Sum of two convergent nets on the same directed set converges in an additive convergence. -/
lemma IsAdditiveConvergence.add_converges_same {E : Type w} [AddCommGroup E]
    {c : NetConvergence.{u} E} (hc : IsAdditiveConvergence c)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E} {a b : E}
    (hx : c.Converges x a) (hy : c.Converges y b) :
    c.Converges (fun α : A ↦ x α + y α) (a + b) :=
  c.converges_subnet (hc.add_converges hx hy) (isSubnet_diag (fun p : A × A ↦ x p.1 + y p.2))

/-- Difference of two convergent nets on the same directed set converges in an additive
convergence. -/
lemma IsAdditiveConvergence.sub_converges_same {E : Type w} [AddCommGroup E]
    {c : NetConvergence.{u} E} (hc : IsAdditiveConvergence c)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E} {a b : E}
    (hx : c.Converges x a) (hy : c.Converges y b) :
    c.Converges (fun α : A ↦ x α - y α) (a - b) :=
  c.converges_subnet (hc.sub_converges hx hy) (isSubnet_diag (fun p : A × A ↦ x p.1 - y p.2))

/-- A convergence `c` on a partially ordered additive group `E` is *full* if `0 ≤ y_α ≤ x_α` and
`x_α →^c 0` imply `y_α →^c 0`. -/
def IsFullConvergence {E : Type w} [AddCommGroup E] [PartialOrder E]
    (c : NetConvergence.{u} E) : Prop :=
  ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E},
    c.Converges x 0 → (∀ α : A, 0 ≤ y α ∧ y α ≤ x α) → c.Converges y 0

lemma isFullConvergence_def {E : Type w} [AddCommGroup E] [PartialOrder E]
    (c : NetConvergence.{u} E) :
    IsFullConvergence c =
      (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E},
        c.Converges x 0 → (∀ α : A, 0 ≤ y α ∧ y α ≤ x α) → c.Converges y 0) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isFullConvergence_iff {E : Type w} [AddCommGroup E] [PartialOrder E]
    {c : NetConvergence.{u} E} :
    IsFullConvergence c ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E},
        c.Converges x 0 → (∀ α : A, 0 ≤ y α ∧ y α ≤ x α) → c.Converges y 0 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A convergence `c` on a lattice-ordered additive group `E` is a *lattice convergence* if
`x_α →^c a` implies `|x_α| →^c |a|`. -/
def IsLatticeConvergence {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) : Prop :=
  ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E},
    c.Converges x a → c.Converges (fun α : A ↦ |x α|) |a|

lemma isLatticeConvergence_def {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) :
    IsLatticeConvergence c =
      (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E},
        c.Converges x a → c.Converges (fun α : A ↦ |x α|) |a|) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isLatticeConvergence_iff {E : Type w} [AddCommGroup E] [Lattice E]
    {c : NetConvergence.{u} E} :
    IsLatticeConvergence c ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E},
        c.Converges x a → c.Converges (fun α : A ↦ |x α|) |a| :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Sequential modification `sc` of a convergence `c`: `x` is `sc`-convergent to `a` if every
subnet of `x` admits a sequence of indices in `B` whose image `c`-converges to `a`. -/
def SConverges {X : Type w} (c : NetConvergence.{u} X)
    {A : Type u} [Preorder A] (x : A → X) (a : X) : Prop :=
  ∀ {B : Type u} [Preorder B] [Nonempty B] [IsDirectedOrder B]
    (y : B → X) (φ : B → A), IsSubnet y x φ →
      ∃ ψ : ULift.{u} ℕ → B, c.Converges (fun n ↦ y (ψ n)) a

lemma sConverges_def {X : Type w} (c : NetConvergence.{u} X)
    {A : Type u} [Preorder A] (x : A → X) (a : X) :
    SConverges c x a =
      (∀ {B : Type u} [Preorder B] [Nonempty B] [IsDirectedOrder B]
        (y : B → X) (φ : B → A), IsSubnet y x φ →
          ∃ ψ : ULift.{u} ℕ → B, c.Converges (fun n ↦ y (ψ n)) a) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma sConverges_iff {X : Type w} {c : NetConvergence.{u} X}
    {A : Type u} [Preorder A] {x : A → X} {a : X} :
    SConverges c x a ↔
      ∀ {B : Type u} [Preorder B] [Nonempty B] [IsDirectedOrder B]
        (y : B → X) (φ : B → A), IsSubnet y x φ →
          ∃ ψ : ULift.{u} ℕ → B, c.Converges (fun n ↦ y (ψ n)) a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A convergence `c` is *sequential* if `SConverges c` coincides with `c.Converges`. -/
def IsSequentialConvergence {X : Type w} (c : NetConvergence.{u} X) : Prop :=
  ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X),
    SConverges c x a ↔ c.Converges x a

lemma isSequentialConvergence_def {X : Type w} (c : NetConvergence.{u} X) :
    IsSequentialConvergence c =
      (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X),
        SConverges c x a ↔ c.Converges x a) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isSequentialConvergence_iff {X : Type w} {c : NetConvergence.{u} X} :
    IsSequentialConvergence c ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] (x : A → X) (a : X),
        SConverges c x a ↔ c.Converges x a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- Fullification `fc` of a convergence `c` on a lattice-ordered additive group: `y` `fc`-converges
to `a` if there exists `x` `c`-converging to `0` with `|y α - a| ≤ x α` for all `α`. -/
def fullification {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (y : A → E) (a : E) : Prop :=
  ∃ x : A → E, c.Converges x 0 ∧ ∀ α : A, |y α - a| ≤ x α

lemma fullification_def {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (y : A → E) (a : E) :
    fullification c y a = (∃ x : A → E, c.Converges x 0 ∧ ∀ α : A, |y α - a| ≤ x α) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma fullification_iff {E : Type w} [AddCommGroup E] [Lattice E]
    {c : NetConvergence.{u} E}
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {y : A → E} {a : E} :
    fullification c y a ↔ ∃ x : A → E, c.Converges x 0 ∧ ∀ α : A, |y α - a| ≤ x α :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- A map `T : X → Y` is `(cX, cY)`-continuous if it preserves net convergence. -/
def IsCContinuous {X : Type w} {Y : Type*}
    (cX : NetConvergence.{u} X) (cY : NetConvergence.{u} Y) (T : X → Y) : Prop :=
  ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → X} {a : X},
    cX.Converges x a → cY.Converges (fun α : A ↦ T (x α)) (T a)

lemma isCContinuous_def {X : Type w} {Y : Type*}
    (cX : NetConvergence.{u} X) (cY : NetConvergence.{u} Y) (T : X → Y) :
    IsCContinuous cX cY T =
      (∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → X} {a : X},
        cX.Converges x a → cY.Converges (fun α : A ↦ T (x α)) (T a)) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma isCContinuous_iff {X : Type w} {Y : Type*}
    {cX : NetConvergence.{u} X} {cY : NetConvergence.{u} Y} {T : X → Y} :
    IsCContinuous cX cY T ↔
      ∀ {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → X} {a : X},
        cX.Converges x a → cY.Converges (fun α : A ↦ T (x α)) (T a) :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-! ### Rough `c`-Convergence (`rc`-Convergence) and Its Fundamental Properties -/

/-- A net `x : A → E` in a Riesz space `E` is *rough `c`-convergent* (`rc`-convergent) to `a : E`
with roughness degree `r : E` if there exists `y : A → E` with `c.Converges y 0` such that
`|x α - a| ≤ y α + r` for all `α : A`. -/
def RoughConverges {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → E) (a : E) : Prop :=
  ∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |x α - a| ≤ y α + r

lemma roughConverges_def {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → E) (a : E) :
    RoughConverges c r x a =
      (∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |x α - a| ≤ y α + r) :=
  propext ⟨fun h ↦ h, fun h ↦ h⟩

@[simp]
lemma roughConverges_iff {E : Type w} [AddCommGroup E] [Lattice E]
    {c : NetConvergence.{u} E} {r : E}
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} :
    RoughConverges c r x a ↔
      ∃ y : A → E, c.Converges y 0 ∧ ∀ α : A, |x α - a| ≤ y α + r :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- If `c` is a net convergence on a Riesz space `E` and `0 ≤ r`, then `rc`-convergence is also a
`NetConvergence` structure on `E`. -/
def NetConvergence.rough {E : Type w} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (c : NetConvergence.{u} E) {r : E} (hr : 0 ≤ r) : NetConvergence.{u} E where
  limits x := {a | RoughConverges c r x a}
  converges_const a := by
    refine ⟨fun _ ↦ 0, c.converges_const 0, fun _ ↦ ?_⟩
    simpa using hr
  converges_subnet {A B _ _ _ _ _ _ x y φ a} hx hφ := by
    obtain ⟨z, hz, hxz⟩ := hx
    refine ⟨fun β ↦ z (φ β), c.converges_subnet hz ⟨fun _ ↦ rfl, hφ.2⟩, fun β ↦ ?_⟩
    rw [hφ.1 β]
    exact hxz (φ β)
  converges_of_tail {A _ _ _ x a} α₀ htail := by
    classical
    obtain ⟨y, hy, hxy⟩ := htail
    let z : A → E := fun α ↦ if h : α₀ ≤ α then y ⟨α, h⟩ else |x α - a|
    refine ⟨z, c.converges_of_tail α₀ ?_, fun α ↦ ?_⟩
    · have heq : (fun ξ : {ξ : A // α₀ ≤ ξ} ↦ z ξ.1) = y := by
        ext ξ
        simp [z, ξ.2]
      rw [heq]
      exact hy
    · dsimp only [z]
      split_ifs with h
      · exact hxy ⟨α, h⟩
      · exact le_add_of_nonneg_right hr

@[simp]
lemma NetConvergence.rough_converges_iff {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {c : NetConvergence.{u} E} {r : E} (hr : 0 ≤ r)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} :
    (NetConvergence.rough c hr).Converges x a ↔ RoughConverges c r x a :=
  ⟨fun h ↦ h, fun h ↦ h⟩

/-- For roughness `r = 0`, `rc`-convergence coincides with the fullification `fc`. -/
theorem roughConverges_zero_iff_fullification {E : Type w} [AddCommGroup E] [Lattice E]
    (c : NetConvergence.{u} E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    (x : A → E) (a : E) :
    RoughConverges c 0 x a ↔ fullification c x a := by
  constructor
  · rintro ⟨y, (hy : (0 : E) ∈ c.limits y), hxy⟩
    exact ⟨y, hy, fun α ↦ by simpa using hxy α⟩
  · rintro ⟨y, (hy : (0 : E) ∈ c.limits y), hxy⟩
    exact ⟨y, hy, fun α ↦ by simpa using hxy α⟩

/-- Every fullification-convergent net is `rc`-convergent for every `0 ≤ r`. -/
theorem RoughConverges.of_fullification {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {c : NetConvergence.{u} E} {r : E} (hr : 0 ≤ r)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x : A → E} {a : E} (hx : fullification c x a) :
    RoughConverges c r x a := by
  obtain ⟨y, hy, hxy⟩ := hx
  exact ⟨y, hy, fun α ↦ (hxy α).trans (le_add_of_nonneg_right hr)⟩

/-- If `z_α →^c a` under an additive lattice convergence `c` and `|z_α - x_α| ≤ r` for all `α`,
then `x_α →^{rc} a`. -/
theorem RoughConverges.of_converges_abs_sub_le {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {c : NetConvergence.{u} E}
    (hadd : IsAdditiveConvergence c) (hlat : IsLatticeConvergence c) {r : E}
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A]
    {x z : A → E} {a : E} (hz : c.Converges z a) (hxz : ∀ α : A, |z α - x α| ≤ r) :
    RoughConverges c r x a := by
  have hsub : c.Converges (fun α : A ↦ z α - a) 0 := by
    simpa using hadd.sub_converges_same hz (c.converges_const a)
  have habs : c.Converges (fun α : A ↦ |z α - a|) 0 := by simpa using hlat hsub
  refine ⟨fun α : A ↦ |z α - a|, habs, fun α ↦ ?_⟩
  calc |x α - a| = |(x α - z α) + (z α - a)| := by rw [sub_add_sub_cancel]
    _ ≤ |x α - z α| + |z α - a| := abs_add_le _ _
    _ = |z α - a| + |z α - x α| := by rw [abs_sub_comm (x α) (z α), add_comm]
    _ ≤ |z α - a| + r := add_le_add_right (hxz α) _

/-- Rough `c`-convergence satisfies the fullness property: if `x_α →^{rc} 0` and
`0 ≤ y_α ≤ x_α` for all `α`, then `y_α →^{rc} 0`. -/
theorem RoughConverges.isFullConvergence {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x y : A → E}
    (hx : RoughConverges c r x 0) (hy : ∀ α : A, 0 ≤ y α ∧ y α ≤ x α) :
    RoughConverges c r y 0 := by
  obtain ⟨z, hz, hxz⟩ := hx
  refine ⟨z, hz, fun α ↦ ?_⟩
  have h1 : |y α - 0| = y α := by simpa using abs_of_nonneg (hy α).1
  have h2 : |x α - 0| = x α := by simpa using abs_of_nonneg ((hy α).1.trans (hy α).2)
  rw [h1]
  exact (hy α).2.trans (h2 ▸ hxz α)

/-- For every `0 ≤ r`, `NetConvergence.rough c hr` is a full convergence. -/
theorem isFullConvergence_rough {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (c : NetConvergence.{u} E) {r : E} (hr : 0 ≤ r) :
    IsFullConvergence (NetConvergence.rough c hr) :=
  fun hx hy ↦ RoughConverges.isFullConvergence c r hx hy

/-- Rough `c`-convergence satisfies the lattice property: if `x_α →^{rc} a`, then
`|x_α| →^{rc} |a|`. -/
theorem RoughConverges.isLatticeConvergence {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (c : NetConvergence.{u} E) (r : E)
    {A : Type u} [Preorder A] [Nonempty A] [IsDirectedOrder A] {x : A → E} {a : E}
    (hx : RoughConverges c r x a) :
    RoughConverges c r (fun α : A ↦ |x α|) |a| := by
  obtain ⟨z, hz, hxz⟩ := hx
  exact ⟨z, hz, fun α ↦ (abs_abs_sub_abs_le (x α) a).trans (hxz α)⟩

/-- For every `0 ≤ r`, `NetConvergence.rough c hr` is a lattice convergence. -/
theorem isLatticeConvergence_rough {E : Type w} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (c : NetConvergence.{u} E) {r : E} (hr : 0 ≤ r) :
    IsLatticeConvergence (NetConvergence.rough c hr) :=
  fun hx ↦ RoughConverges.isLatticeConvergence c r hx

/-- On `ℝ` with the standard topology, Phu's normed rough convergence
`NormedRough.RoughConvergesTo r u a` is equivalent to Riesz rough convergence
`RoughConverges (NetConvergence.ofTopologicalSpace ℝ) r u a`. -/
theorem roughConvergesTo_iff_roughConverges_real {r : ℝ} {u : ℕ → ℝ} {a : ℝ} :
    NormedRough.RoughConvergesTo r u a ↔
      RoughConverges (NetConvergence.ofTopologicalSpace.{0} ℝ) r u a := by
  constructor
  · intro h
    refine ⟨fun n ↦ max 0 (|u n - a| - r), ?_, fun n ↦ ?_⟩
    · rw [NetConvergence.ofTopologicalSpace_converges_iff, Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨k, hk⟩ := h ε hε
      refine ⟨k, fun n hn ↦ ?_⟩
      have hlt : |u n - a| < r + ε := by simpa [Real.norm_eq_abs] using hk n hn
      have hmax : max 0 (|u n - a| - r) < ε := max_lt hε (by linarith)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_left 0 _)]
      exact hmax
    · linarith [le_max_right (0 : ℝ) (|u n - a| - r)]
  · rintro ⟨y, hy, huy⟩
    rw [NormedRough.roughConvergesTo_iff]
    rw [NetConvergence.ofTopologicalSpace_converges_iff, Metric.tendsto_atTop] at hy
    intro ε hε
    obtain ⟨k, hk⟩ := hy ε hε
    refine ⟨k, fun n hn ↦ ?_⟩
    have hyn : y n < ε := by
      have hd := hk n hn
      rw [Real.dist_eq, sub_zero] at hd
      exact (le_abs_self _).trans_lt hd
    rw [Real.norm_eq_abs]
    linarith [huy n]

private def zeroDiscreteRealConvergence : NetConvergence.{0} ℝ where
  limits u := {b | (b = 0 ∧ ∃ α₀, ∀ α, α₀ ≤ α → u α = 0) ∨ (b ≠ 0 ∧ Tendsto u atTop (𝓝 b))}
  converges_const b := if hb : b = 0 then Or.inl ⟨hb, Classical.arbitrary _, fun _ _ ↦ hb⟩
    else Or.inr ⟨hb, tendsto_const_nhds⟩
  converges_subnet {_ _ _ _ _ _ _ _ _ _ φ _} hx hφ := hx.imp
    (fun ⟨hb, α₀, hα₀⟩ ↦ let ⟨β₀, hβ₀⟩ := hφ.2 α₀
      ⟨hb, β₀, fun β hβ ↦ (hφ.1 β).trans (hα₀ (φ β) (hβ₀ β hβ))⟩)
    (fun ⟨hb, ht⟩ ↦ ⟨hb, (NetConvergence.ofTopologicalSpace.{0} ℝ).converges_subnet ht hφ⟩)
  converges_of_tail α₀ htail := htail.imp
    (fun ⟨hb, ξ₀, hξ₀⟩ ↦ ⟨hb, ξ₀.1, fun α hα ↦ hξ₀ ⟨α, ξ₀.2.trans hα⟩ hα⟩)
    (fun ⟨hb, ht⟩ ↦ ⟨hb, (NetConvergence.ofTopologicalSpace.{0} ℝ).converges_of_tail α₀ ht⟩)

/-- Without additivity of `c`, `IsFullConvergence c` and `IsLatticeConvergence c` do not imply
that `z_α →^c a` and `|z_α - x_α| ≤ r` force `x_α →^{rc} a` on `ℝ`, for any `0 ≤ r`. -/
theorem of_converges_abs_sub_le_fails_without_additivity :
    ∃ (c : NetConvergence.{0} ℝ) (z : ℕ → ℝ),
      IsFullConvergence c ∧ IsLatticeConvergence c ∧ c.Converges z 1 ∧
        ∀ r : ℝ, 0 ≤ r → ∃ x : ℕ → ℝ,
          (∀ n : ℕ, |z n - x n| ≤ r) ∧ ¬ RoughConverges c r x 1 := by
  let z : ℕ → ℝ := fun n ↦ 1 + 1 / ((n : ℝ) + 1)
  refine ⟨zeroDiscreteRealConvergence, z, fun hu huv ↦ ?_, fun hu ↦ ?_,
    Or.inr ⟨one_ne_zero, by
      simpa [z] using (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))⟩,
    fun r hr ↦ ⟨fun n ↦ z n + r, fun n ↦ ?_, fun hrc ↦ ?_⟩⟩
  · exact hu.elim
      (fun ⟨_, α₀, hα₀⟩ ↦ Or.inl ⟨rfl, α₀, fun α hα ↦
        le_antisymm ((huv α).2.trans_eq (hα₀ α hα)) (huv α).1⟩)
      fun ⟨h0, _⟩ ↦ (h0 rfl).elim
  · rcases hu with ⟨rfl, α₀, hα₀⟩ | ⟨hb, ht⟩
    · exact Or.inl ⟨abs_zero, α₀, fun α hα ↦ by simp [hα₀ α hα]⟩
    · exact Or.inr ⟨abs_ne_zero.mpr hb, ht.abs⟩
  · rw [show z n - (z n + r) = -r by ring, abs_neg, abs_of_nonneg hr]
  · obtain ⟨y, hy, hxy⟩ := hrc
    rcases hy with ⟨_, n₀, hn₀⟩ | ⟨h0, _⟩
    · have hb := hxy n₀
      have hy0 : y n₀ = 0 := hn₀ n₀ le_rfl
      have hpos : (0 : ℝ) < 1 / ((n₀ : ℝ) + 1) := by positivity
      have hval : z n₀ + r - 1 = 1 / ((n₀ : ℝ) + 1) + r := by dsimp [z]; ring
      rw [hval, abs_of_pos (by linarith), hy0, zero_add] at hb
      linarith
    · exact h0 rfl

end Papers.arxiv_2508_11320
