module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Localization: A Framework to Generalize Extremal Graph Problems", arXiv:2508.20946v4,
   https://arxiv.org/abs/2508.20946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarRotation
public import PaperLib.Topology.JordanCurve.PlanarGraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Papers.arxiv_2508_20946.Basic
public import Papers.arxiv_2508_20946.PlanarGirthBase

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.StructuralDecomposition.CombinatorialWagner
import PaperLib.Combinatorics.StructuralDecomposition.PlanarColoring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
import TauCeti.GroupTheory.Perm.Basic

/-!
# Localized Planar Girth Theorem and Classical Planar Girth Bound

Formalizes the localized planar girth inequality and equality analysis (Theorem 7),
the `2`-connected deduction (`§2.1`), and the classical planar girth bound (Theorem 2) on
canonical `SimpleGraph` and `SimpleGraph.PlanarRotation` carriers, together with sharp
counterexample witnesses for `arXiv:2508.20946v4`.

## Main declarations

* Localized planar girth theorem (Theorem 7): `girthlocal_ineq`,
  `girthlocal_strict_of_not_isVertexConnected_two`, `girthlocal_eq_iff`, `girthlocal`.
* Classical planar girth bound (`§2.1`, Theorem 2):
  `planar_girth_bound_of_girthlocal_two_connected`, `planar_girth_ineq`, `planar_girth_eq_iff`,
  `planar_girth_bound`.
* Boundary-case and equality counterexamples: `completeGraph_fin1_girthlocal_counterexample`,
  `pentangulation8`, `pentangulation8_isKAngulation`, `pentangulation8_girthlocal_counterexample`.

## Source correspondence

Corresponds to Section 1 (`k`-angulation definition and Theorem 2), Section 2 (Theorem 7),
Section 2.1 (deducing Theorem 2 from Theorem 7), and Section 3.1 (proof of Theorem 7) of
Rajat Adak and L. Sunil Chandran, *Localization: A Framework to Generalize Extremal Graph
Problems*, `arXiv:2508.20946v4`.

## Formalization notes

1. In Section 2 (Theorem 7), the inequality
   $\sum_{e \in E(G)} (g(e) - 2) / g(e) \le n - 2$ fails for $n = 1$ ($G = K_1$,
   `completeGraph_fin1_girthlocal_counterexample`), where the left-hand side is $0$ and the
   right-hand side is $-1$ (Equation (2) in Section 3.1 divides by $d(f_1) = 0$). Adding the
   hypothesis $2 \le n$ repairs the inequality.
2. In Section 2 (Theorem 7), the "if" direction of the equality characterization fails for $k \ge 5$
   (`pentangulation8_girthlocal_counterexample` on `Fin 8`), because a $2$-connected planar
   $k$-angulation can contain a separating shorter cycle (here a $4$-cycle), giving $g(e) < k$
   on those edges. Equality holds if and only if $G \cong K_2$ or $G$ is a $k$-angulation of
   girth $k$ for some $k \ge 3$.
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Equiv Equiv.Perm Finset SimpleGraph TauCeti

/-! ### 1. Localized Planar Girth Theorem (Theorem 7) -/

section LocalizedPlanarGirth

variable {V : Type*}

private lemma sum_inv_minimalPeriod_eq_orbitCount {G : SimpleGraph V}
    [Fintype G.Dart] (P : G.PlanarRotation) :
    ∑ d : G.Dart, (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ) =
      (orbitCount P.facePerm : ℝ) := by
  classical
  let q := Quotient.mk (SameCycle.setoid P.facePerm)
  let _ : Fintype (Quotient (SameCycle.setoid P.facePerm)) := Fintype.ofFinite _
  rw [← Finset.sum_fiberwise (s := (Finset.univ : Finset G.Dart)) (g := q)
    (f := fun d ↦ (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ))]
  have heach : ∀ C : Quotient (SameCycle.setoid P.facePerm),
      (∑ d ∈ Finset.univ.filter (fun d ↦ q d = C),
        (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ)) = 1 := fun C ↦ by
    induction C using Quotient.inductionOn with | _ d₀ =>
    have hconst : ∀ d ∈ Finset.univ.filter (fun d ↦ q d = ⟦d₀⟧),
        (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ) =
          (1 : ℝ) / (Function.minimalPeriod P.facePerm d₀ : ℝ) := fun d hd ↦ by
      have hsc : P.facePerm.SameCycle d d₀ := Quotient.exact (Finset.mem_filter.mp hd).2
      have hper : Function.minimalPeriod P.facePerm d = Function.minimalPeriod P.facePerm d₀ := by
        rw [← P.facePerm.ncard_setOf_sameCycle d, ← P.facePerm.ncard_setOf_sameCycle d₀]
        congr 1; ext z; exact ⟨fun hz ↦ hsc.symm.trans hz, fun hz ↦ hsc.trans hz⟩
      rw [hper]
    have hcard : (Finset.univ.filter fun d ↦ q d = ⟦d₀⟧).card =
        Function.minimalPeriod P.facePerm d₀ := by
      have hset : (Finset.univ.filter fun d : G.Dart ↦ q d = ⟦d₀⟧ : Finset G.Dart) =
          ({d : G.Dart | P.facePerm.SameCycle d₀ d} : Set G.Dart).toFinset := by
        ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset,
          Set.mem_ofPred_eq, q, Quotient.eq]; exact Perm.sameCycle_comm
      rw [hset, ← Set.ncard_coe_finset, Set.coe_toFinset, P.facePerm.ncard_setOf_sameCycle d₀]
    have hpos : (0 : ℝ) < (Function.minimalPeriod P.facePerm d₀ : ℝ) := by
      exact_mod_cast Function.minimalPeriod_pos_of_mem_periodicPts
        (P.facePerm.injective.mem_periodicPts d₀)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, hcard]; field_simp [hpos.ne']
  rw [Finset.sum_congr rfl fun C _ ↦ heach C, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, orbitCount_def, Nat.card_eq_fintype_card]

private lemma sum_inv_edgeGirth_eq_two_mul {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] [Fintype G.Dart] :
    (∑ d : G.Dart, (1 : ℝ) / (edgeGirth G d.edge : ℝ)) =
      2 * ∑ e ∈ G.edgeFinset, (1 : ℝ) / (edgeGirth G e : ℝ) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset G.Dart))
    (t := G.edgeFinset) (g := fun d : G.Dart ↦ d.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.adj)
    (fun d ↦ (1 : ℝ) / (edgeGirth G d.edge : ℝ)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hconst : ∀ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
      (1 : ℝ) / (edgeGirth G d.edge : ℝ) = (1 : ℝ) / (edgeGirth G e : ℝ) := fun d hd ↦ by
    rw [(Finset.mem_filter.mp hd).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeFinset.mp he
  let d₁ : G.Dart := ⟨(u, v), huv⟩; let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
  have hne : d₁ ≠ d₂ := fun h ↦ huv.ne (congrArg (fun x : G.Dart ↦ x.fst) h)
  have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Dart.edge, Sym2.eq_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Dart.ext _ _ (Prod.ext h1 h2))
      · exact Or.inr (Dart.ext _ _ (Prod.ext h1 h2))
    · rintro (rfl | rfl)
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
  rw [hset, Finset.card_pair hne]; ring

private lemma sum_edgeGirth_eq_card_sub_two_mul {V : Type*} (G : SimpleGraph V)
    [Fintype G.edgeSet] :
    ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
      (G.edgeFinset.card : ℝ) - 2 * ∑ e ∈ G.edgeFinset, (1 : ℝ) / (edgeGirth G e : ℝ) := by
  have hterm : ∀ e ∈ G.edgeFinset,
      ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
        1 - 2 * ((1 : ℝ) / (edgeGirth G e : ℝ)) := by
    intro e _
    have hg_pos : (edgeGirth G e : ℝ) ≠ 0 := by
      have h2 := two_le_edgeGirth G e; exact_mod_cast (by omega : edgeGirth G e ≠ 0)
    field_simp [hg_pos]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.mul_sum]

private lemma girthlocal_two_connected [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hpl : G.IsTopologicallyPlanar) (h2 : G.IsVertexConnected 2) :
    ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤
      (Fintype.card V : ℝ) - 2 := by
  classical
  let _ : Fintype G.Dart := Fintype.ofFinite _
  obtain ⟨P⟩ := ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp
    hpl).hasPlanarRotation_of_isVertexConnected_two h2
  have hcard3 : 3 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact h2.add_one_le_natCard
  have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
    obtain ⟨p⟩ := (h2.connected (by decide)).preconnected v w
    cases p with | nil => exact (hw rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
  have hle_dart : ∀ d : G.Dart,
      (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ) ≤ (1 : ℝ) / (edgeGirth G d.edge : ℝ) := by
    intro d
    have hle := edgeGirth_le_minimalPeriod_of_injective P d
      (three_le_minimalPeriod_of_isVertexConnected_two P h2 d) (P.facePerm_pow_fst_injective h2 d)
    exact one_div_le_one_div_of_le
      (by exact_mod_cast (by have := two_le_edgeGirth G d.edge; omega : 0 < edgeGirth G d.edge))
      (by exact_mod_cast hle)
  have hsum_dart : (orbitCount P.facePerm : ℝ) ≤
      2 * ∑ e ∈ G.edgeFinset, (1 : ℝ) / (edgeGirth G e : ℝ) := by
    rw [← sum_inv_minimalPeriod_eq_orbitCount P, ← sum_inv_edgeGirth_eq_two_mul G]
    exact Finset.sum_le_sum fun d _ ↦ hle_dart d
  have heu := P.euler_formula hnoiso
  have hE : G.edgeSet.ncard = G.edgeFinset.card := by rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  have heuR : (Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) + (orbitCount P.facePerm : ℝ) = 2 := by
    exact_mod_cast hE ▸ heu
  rw [sum_edgeGirth_eq_card_sub_two_mul G]; linarith

private lemma edgeFinset_split_compl_of_no_cross {V : Type*} (G : SimpleGraph V) (S : Set V)
    [Fintype G.edgeSet] [Fintype (G.induce S).edgeSet] [Fintype (G.induce Sᶜ).edgeSet]
    (hno : ∀ ⦃a b : V⦄, G.Adj a b → (a ∈ S ↔ b ∈ S)) :
    G.edgeFinset.card = (G.induce S).edgeFinset.card + (G.induce Sᶜ).edgeFinset.card := by
  classical
  let fL := Sym2.map (Subtype.val : S → V); let fR := Sym2.map (Subtype.val : (Sᶜ : Set V) → V)
  have hfL := Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : S → V))
  have hfR := Sym2.map.injective
    (Subtype.val_injective : Function.Injective (Subtype.val : (Sᶜ : Set V) → V))
  have hdisj : Disjoint ((G.induce S).edgeFinset.image fL) ((G.induce Sᶜ).edgeFinset.image fR) := by
    rw [Finset.disjoint_left]; intro e hL hR
    rcases Finset.mem_image.mp hL with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hR with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with | _ x₁ y₁ =>
    induction e₂ using Sym2.ind with | _ x₂ y₂ =>
    rcases Sym2.eq_iff.mp heq with ⟨hx, _⟩ | ⟨_, hy⟩
    · exact x₂.2 (hx ▸ x₁.2)
    · exact y₂.2 (hy ▸ x₁.2)
  have heq : G.edgeFinset =
      (G.induce S).edgeFinset.image fL ∪ (G.induce Sᶜ).edgeFinset.image fR := by
    ext e; simp only [G.mem_edgeFinset, Finset.mem_union, Finset.mem_image]
    induction e using Sym2.ind with | _ x y =>
    constructor
    · intro hxy
      by_cases hx : x ∈ S
      · exact Or.inl ⟨s(⟨x, hx⟩, ⟨y, (hno hxy).mp hx⟩), (G.induce S).mem_edgeFinset.mpr hxy, rfl⟩
      · exact Or.inr ⟨s(⟨x, hx⟩, ⟨y, fun hy ↦ hx ((hno hxy).mpr hy)⟩),
          (G.induce Sᶜ).mem_edgeFinset.mpr hxy, rfl⟩
    · rintro (⟨e', he', heq'⟩ | ⟨e', he', heq'⟩)
      · induction e' using Sym2.ind with | _ x' y' =>
        rw [← heq']; exact (G.induce S).mem_edgeFinset.mp he'
      · induction e' using Sym2.ind with | _ x' y' =>
        rw [← heq']; exact (G.induce Sᶜ).mem_edgeFinset.mp he'
  rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hfL,
    Finset.card_image_of_injective _ hfR]

private lemma edgeFinset_erase_bridge_eq {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {u v : V} [Fintype G.edgeSet]
    (S : Set V) (hS_def : S = {w : V | (G.deleteEdges {s(u, v)}).Reachable u w})
    (huS : u ∈ S) (hvSc : v ∈ Sᶜ)
    [Fintype (G.induce S).edgeSet] [Fintype (G.induce Sᶜ).edgeSet] :
    let fL := Sym2.map (Subtype.val : S → V)
    let fR := Sym2.map (Subtype.val : (Sᶜ : Set V) → V)
    Disjoint ((G.induce S).edgeFinset.image fL) ((G.induce Sᶜ).edgeFinset.image fR) ∧
    G.edgeFinset.erase s(u, v) =
      (G.induce S).edgeFinset.image fL ∪ (G.induce Sᶜ).edgeFinset.image fR := by
  classical
  let fL := Sym2.map (Subtype.val : S → V); let fR := Sym2.map (Subtype.val : (Sᶜ : Set V) → V)
  refine ⟨?_, ?_⟩
  · rw [Finset.disjoint_left]; intro e hL hR
    rcases Finset.mem_image.mp hL with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp hR with ⟨e₂, _, heq⟩
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ =>
    rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
    · exact a₂.2 (ha ▸ a₁.2)
    · exact b₂.2 (hb ▸ a₁.2)
  · ext e; simp only [Finset.mem_erase, G.mem_edgeFinset, Finset.mem_union, Finset.mem_image]
    induction e using Sym2.ind with | _ a b =>
    constructor
    · rintro ⟨hne, hab⟩
      have habH : (G.deleteEdges {s(u, v)}).Adj a b := deleteEdges_adj.mpr ⟨hab, hne⟩
      subst hS_def
      by_cases haS : a ∈ {w : V | (G.deleteEdges {s(u, v)}).Reachable u w}
      · exact Or.inl ⟨s(⟨a, haS⟩, ⟨b, haS.trans habH.reachable⟩),
          (G.induce _).mem_edgeFinset.mpr hab, rfl⟩
      · exact Or.inr ⟨s(⟨a, haS⟩, ⟨b, fun hbS ↦ haS (hbS.trans habH.reachable.symm)⟩),
          (G.induce _).mem_edgeFinset.mpr hab, rfl⟩
    · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
      · induction e' using Sym2.ind with | _ a' b' =>
        have hne' : fL s(a', b') ≠ s(u, v) := fun h ↦ by
          change s(a'.1, b'.1) = s(u, v) at h
          rcases Sym2.eq_iff.mp h with ⟨_, hb⟩ | ⟨ha, _⟩
          · exact hvSc (hb ▸ b'.2)
          · exact hvSc (ha ▸ a'.2)
        exact ⟨heq ▸ hne', heq ▸ (G.induce S).mem_edgeFinset.mp he'⟩
      · induction e' using Sym2.ind with | _ a' b' =>
        have hne' : fR s(a', b') ≠ s(u, v) := fun h ↦ by
          change s(a'.1, b'.1) = s(u, v) at h
          rcases Sym2.eq_iff.mp h with ⟨ha, _⟩ | ⟨_, hb⟩
          · exact a'.2 (ha ▸ huS)
          · exact b'.2 (hb ▸ huS)
        exact ⟨heq ▸ hne', heq ▸ (G.induce Sᶜ).mem_edgeFinset.mp he'⟩

private lemma bridge_split_sum_eq (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) {u v : V} (he0 : s(u, v) ∈ G.edgeFinset) (hbr : G.IsBridge s(u, v)) :
    let H := G.deleteEdges {s(u, v)}
    let S : Set V := {w : V | H.Reachable u w}
    ∀ [Fintype (G.induce S).edgeSet] [Fintype (G.induce Sᶜ).edgeSet],
    (G.induce S).Connected ∧ (G.induce Sᶜ).Connected ∧ u ∈ S ∧ v ∈ Sᶜ ∧
    (∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
      ∑ e' ∈ (G.induce S).edgeFinset,
        ((edgeGirth (G.induce S) e' : ℝ) - 2) / (edgeGirth (G.induce S) e' : ℝ) +
      ∑ e' ∈ (G.induce Sᶜ).edgeFinset,
        ((edgeGirth (G.induce Sᶜ) e' : ℝ) - 2) / (edgeGirth (G.induce Sᶜ) e' : ℝ)) := by
  classical
  intro H S _ _
  have huS : u ∈ S := .rfl; have hvSc : v ∈ Sᶜ := hbr
  have hconnS : (G.induce S).Connected := by
    rw [connected_iff]; refine ⟨fun a b ↦ ?_, ⟨⟨u, huS⟩⟩⟩
    obtain ⟨p⟩ := a.2.symm.trans b.2
    exact ⟨(p.mapLe (G.deleteEdges_le _)).induce S fun x hx ↦ a.2.trans
      ⟨p.takeUntil x (by simpa [Walk.support_map] using hx)⟩⟩
  have hconnSc : (G.induce Sᶜ).Connected := by
    rw [connected_iff]; refine ⟨fun a b ↦ ?_, ⟨⟨v, hvSc⟩⟩⟩
    obtain ⟨p⟩ := (reachable_compl_of_isBridge hconn a.2).symm.trans
      (reachable_compl_of_isBridge hconn b.2)
    exact ⟨(p.mapLe (G.deleteEdges_le _)).induce Sᶜ fun x hx hxS ↦
      a.2 (hxS.trans ⟨(p.takeUntil x (by simpa [Walk.support_map] using hx)).reverse⟩)⟩
  refine ⟨hconnS, hconnSc, huS, hvSc, ?_⟩
  obtain ⟨hdisj, hsub⟩ := edgeFinset_erase_bridge_eq G S rfl huS hvSc
  have hzero : ((edgeGirth G s(u, v) : ℝ) - 2) / (edgeGirth G s(u, v) : ℝ) = 0 := by
    rw [edgeGirth_eq_two_of_isBridge hbr]; norm_num
  rw [← Finset.add_sum_erase G.edgeFinset _ he0, hzero, zero_add, hsub, Finset.sum_union hdisj]
  congr 1
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]
    exact Finset.sum_congr rfl fun e' _ ↦ by rw [edgeGirth_induce_bridge_left hbr]
  · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h)]
    exact Finset.sum_congr rfl fun e' _ ↦ by rw [edgeGirth_induce_bridge_right hbr]

private lemma reachable_induce_compl_to_v {G : SimpleGraph V} {v : V} {A : Set V}
    (hvA : v ∉ A) (hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v) :
    ∀ {x : V} (_ : G.Walk x v) (hxA : x ∉ A),
      (G.induce (Aᶜ : Set V)).Reachable ⟨x, hxA⟩ ⟨v, hvA⟩
  | _, .nil, _ => .rfl
  | x', @Walk.cons _ _ _ z' _ hxz q, hxA => by
    by_cases hxv : x' = v
    · subst hxv; exact .rfl
    · by_cases hzv : z' = v
      · subst hzv; exact Adj.reachable (induce_adj.mpr hxz)
      · exact (Adj.reachable (induce_adj.mpr hxz)).trans
          (reachable_induce_compl_to_v hvA hsep q fun hz ↦ hxv (hsep hz hxA hxz.symm))

private lemma cut_split_sum_eq (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) {v : V} (hv : G.IsCutVertex v) :
    ∃ (S T : Set V), S ∪ T = Set.univ ∧ S ∩ T = {v} ∧
      (∃ a ∈ S, a ∉ T) ∧ (∃ b ∈ T, b ∉ S) ∧
      ∀ [Fintype (G.induce S).edgeSet] [Fintype (G.induce T).edgeSet],
      (G.induce S).Connected ∧ (G.induce T).Connected ∧
      (∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
        ∑ e' ∈ (G.induce S).edgeFinset,
          ((edgeGirth (G.induce S) e' : ℝ) - 2) / (edgeGirth (G.induce S) e' : ℝ) +
        ∑ e' ∈ (G.induce T).edgeFinset,
          ((edgeGirth (G.induce T) e' : ℝ) - 2) / (edgeGirth (G.induce T) e' : ℝ)) := by
  classical
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, -, hall⟩ := hv
  let A : Set V := {z : V | ∃ (hz : z ≠ v), (G.induce ({v}ᶜ : Set V)).Reachable ⟨u, huv⟩ ⟨z, hz⟩}
  have hvA : v ∉ A := fun ⟨h, _⟩ ↦ h rfl
  have huA : u ∈ A := ⟨huv, .rfl⟩
  have hwA : w ∉ A := by
    rintro ⟨_, ⟨p⟩⟩
    have hv_not : v ∉ (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom).support := by
      rw [Walk.support_map, List.mem_map]; rintro ⟨z, _, hzv⟩; exact z.2 hzv
    exact hv_not (hall (p.map (Embedding.induce ({v}ᶜ : Set V)).toHom))
  have hsep : ∀ ⦃a b : V⦄, a ∈ A → b ∉ A → G.Adj a b → b = v := by
    intro a b ⟨_, hra⟩ hbA hab; by_contra hbv
    exact hbA ⟨hbv, hra.trans (Adj.reachable (induce_adj.mpr hab))⟩
  let S : Set V := A ∪ {v}; let T : Set V := Aᶜ
  have hST_union : S ∪ T = Set.univ := by
    ext z; simp only [S, T, Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  have hST_inter : S ∩ T = {v} := by
    ext z; simp only [S, T, Set.mem_inter_iff, Set.mem_union, Set.mem_singleton_iff,
      Set.mem_compl_iff]
    constructor
    · rintro ⟨hz | rfl, hz'⟩
      · exact (hz' hz).elim
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, hvA⟩
  refine ⟨S, T, hST_union, hST_inter, ⟨u, Or.inl huA, fun h ↦ h huA⟩, ⟨w, hwA, ?_⟩, ?_⟩
  · rintro (h | rfl)
    · exact hwA h
    · exact hwv rfl
  · intro _ _
    have hvS : v ∈ S := Or.inr rfl
    have hconnS : (G.induce S).Connected := by
      rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨⟨v, hvS⟩⟩⟩
      obtain ⟨a, haA, hva⟩ := walk_exit_set_to_singleton hvA hsep (hconn.preconnected u v).some huA
      have ha_v : (G.induce S).Reachable ⟨a, Or.inl haA⟩ ⟨v, hvS⟩ :=
        Adj.reachable (induce_adj.mpr hva.symm)
      have hto_u_A : ∀ {z : V} (hz : z ∈ A),
          (G.induce S).Reachable ⟨u, Or.inl huA⟩ ⟨z, Or.inl hz⟩ := by
        intro z ⟨hzv, ⟨p⟩⟩
        let f := (Embedding.induce (G := G) ({v}ᶜ : Set V)).toHom
        have hsub : ∀ qv ∈ (p.map f).support, qv ∈ S := fun qv hqv ↦ by
          rw [Walk.support_map, List.mem_map] at hqv
          obtain ⟨q₀, hq₀, rfl⟩ := hqv
          exact Or.inl ⟨q₀.2, ⟨p.takeUntil q₀ hq₀⟩⟩
        exact ((p.map f).induce S hsub).reachable
      have hto_u : ∀ z : S, (G.induce S).Reachable ⟨u, Or.inl huA⟩ z := fun ⟨z, hz⟩ ↦ by
        rcases hz with hz | rfl
        · exact hto_u_A hz
        · exact (hto_u_A haA).trans ha_v
      exact (hto_u x).symm.trans (hto_u y)
    have hconnT : (G.induce T).Connected := by
      rw [connected_iff]; refine ⟨fun x y ↦ ?_, ⟨⟨v, hvA⟩⟩⟩
      exact (reachable_induce_compl_to_v hvA hsep (hconn.preconnected x.1 v).some x.2).trans
        (reachable_induce_compl_to_v hvA hsep (hconn.preconnected y.1 v).some y.2).symm
    refine ⟨hconnS, hconnT, ?_⟩
    let fS : Sym2 S → Sym2 V := Sym2.map Subtype.val
    let fT : Sym2 T → Sym2 V := Sym2.map Subtype.val
    have hfS :=
      Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : S → V))
    have hfT :=
      Sym2.map.injective (Subtype.val_injective : Function.Injective (Subtype.val : T → V))
    have hdisj :
        Disjoint ((G.induce S).edgeFinset.image fS) ((G.induce T).edgeFinset.image fT) := by
      rw [Finset.disjoint_left]; intro e hS hT
      rcases Finset.mem_image.mp hS with ⟨e₁, he₁, rfl⟩
      rcases Finset.mem_image.mp hT with ⟨e₂, _, heq⟩
      induction e₁ using Sym2.ind with | _ a₁ b₁ =>
      induction e₂ using Sym2.ind with | _ a₂ b₂ =>
      have hne : a₁.1 ≠ b₁.1 := ((G.induce S).mem_edgeFinset.mp he₁).ne
      have ha₁T : a₁.1 ∈ T := by
        rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha ▸ a₂.2
        · exact hb ▸ b₂.2
      have hb₁T : b₁.1 ∈ T := by
        rcases Sym2.eq_iff.mp heq with ⟨_, hb⟩ | ⟨ha, _⟩
        · exact hb ▸ b₂.2
        · exact ha ▸ a₂.2
      have ha_eq : a₁.1 = v := by
        have : a₁.1 ∈ S ∩ T := ⟨a₁.2, ha₁T⟩; rwa [hST_inter, Set.mem_singleton_iff] at this
      have hb_eq : b₁.1 = v := by
        have : b₁.1 ∈ S ∩ T := ⟨b₁.2, hb₁T⟩; rwa [hST_inter, Set.mem_singleton_iff] at this
      exact hne (ha_eq.trans hb_eq.symm)
    have hsub : G.edgeFinset =
        (G.induce S).edgeFinset.image fS ∪ (G.induce T).edgeFinset.image fT := by
      ext e; simp only [G.mem_edgeFinset, Finset.mem_union, Finset.mem_image]
      induction e using Sym2.ind with | _ a b =>
      constructor
      · intro hab
        by_cases haA : a ∈ A
        · have hbS : b ∈ S := by
            by_cases hbA : b ∈ A
            · exact Or.inl hbA
            · exact Or.inr (hsep haA hbA hab)
          exact Or.inl ⟨s(⟨a, Or.inl haA⟩, ⟨b, hbS⟩), (G.induce S).mem_edgeFinset.mpr hab, rfl⟩
        · by_cases hbA : b ∈ A
          · exact Or.inl ⟨s(⟨a, Or.inr (hsep hbA haA hab.symm)⟩, ⟨b, Or.inl hbA⟩),
              (G.induce S).mem_edgeFinset.mpr hab, rfl⟩
          · exact Or.inr ⟨s(⟨a, haA⟩, ⟨b, hbA⟩), (G.induce T).mem_edgeFinset.mpr hab, rfl⟩
      · rintro (⟨e', he', heq⟩ | ⟨e', he', heq⟩)
        · induction e' using Sym2.ind with | _ a' b' =>
          rw [← heq]; exact (G.induce S).mem_edgeFinset.mp he'
        · induction e' using Sym2.ind with | _ a' b' =>
          rw [← heq]; exact (G.induce T).mem_edgeFinset.mp he'
    rw [hsub, Finset.sum_union hdisj]
    congr 1
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hfS h)]
      exact Finset.sum_congr rfl fun e' he' ↦ by
        rw [edgeGirth_induce_cut_left hsep ((G.induce S).mem_edgeFinset.mp he')]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hfT h)]
      exact Finset.sum_congr rfl fun e' he' ↦ by
        rw [edgeGirth_induce_cut_right hsep ((G.induce T).mem_edgeFinset.mp he')]

private lemma isBridge_of_card_two [Fintype V] {G : SimpleGraph V} (hcard : Fintype.card V = 2)
    {e : Sym2 V} (he : e ∈ G.edgeSet) : G.IsBridge e := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := G.ne_of_adj he
  rw [isBridge_iff]; rintro ⟨p⟩
  have hsub : (Finset.univ : Finset V) ⊆ {u, v} := fun z _ ↦ by
    by_contra hz
    have hzu : z ≠ u := fun h ↦ hz (by simp [h])
    have hzv : z ≠ v := fun h ↦ hz (by simp [h])
    have h3 : ({z, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hzu, hzv]), Finset.card_pair huv]
    have hle := Finset.card_le_univ ({z, u, v} : Finset V); rw [hcard] at hle; omega
  cases p with
  | nil => exact huv rfl
  | @cons _ z _ hadj _ =>
    have hz : z ∈ ({u, v} : Finset V) := hsub (Finset.mem_univ z)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hadj.1.ne rfl
    · exact hadj.2 ⟨rfl, huv⟩

private lemma card_subtype_add_compl {V : Type*} [Fintype V] (S : Set V)
    [Fintype S] [Fintype (Sᶜ : Set V)] :
    Fintype.card S + Fintype.card (Sᶜ : Set V) = Fintype.card V := by
  classical
  have h1 := Fintype.card_subtype_le (fun w : V ↦ w ∈ S)
  have hc := Fintype.card_subtype_compl (fun w : V ↦ w ∈ S)
  change Fintype.card (Sᶜ : Set V) = Fintype.card V - Fintype.card S at hc
  have hS : Fintype.card {w : V // w ∈ S} = Fintype.card S := Fintype.card_congr (Equiv.refl _)
  omega

private lemma girthlocal_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet],
      Fintype.card V = n → G.Connected → G.IsTopologicallyPlanar →
        (2 ≤ n →
          ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤ (n : ℝ) - 2) ∧
        (3 ≤ n → ¬ G.IsVertexConnected 2 →
          ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤ (n : ℝ) - 3) := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro V _ G _ hcard hconn hpl
  classical
  by_cases hn2 : n ≤ 2
  · refine ⟨fun hn2' ↦ ?_, fun hn3 _ ↦ by omega⟩
    have hn_eq : Fintype.card V = 2 := by omega
    have hzero : ∀ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) = 0 := by
      intro e he
      rw [edgeGirth_eq_two_of_isBridge (isBridge_of_card_two hn_eq (G.mem_edgeFinset.mp he))]
      norm_num
    rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
    have : n = 2 := by omega
    subst this; norm_num
  · have hn3 : 3 ≤ n := by omega
    by_cases h2 : G.IsVertexConnected 2
    · exact ⟨fun _ ↦ by simpa [hcard] using girthlocal_two_connected G hpl h2,
        fun _ hn2' ↦ (hn2' h2).elim⟩
    · have hstrict : ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤
          (n : ℝ) - 3 := by
        by_cases hbr_ex : ∃ e ∈ G.edgeFinset, G.IsBridge e
        · obtain ⟨e₀, he₀, hbr⟩ := hbr_ex
          induction e₀ using Sym2.ind with | _ u v =>
          let H := G.deleteEdges {s(u, v)}; let S : Set V := {w : V | H.Reachable u w}
          obtain ⟨hconnS, hconnSc, huS, hvSc, hsum⟩ := bridge_split_sum_eq G hconn he₀ hbr
          have hcard_sum : Fintype.card S + Fintype.card (Sᶜ : Set V) = n :=
            (card_subtype_add_compl S).trans hcard
          have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨u, huS⟩⟩
          have hSc_pos : 1 ≤ Fintype.card (Sᶜ : Set V) := Fintype.card_pos_iff.mpr ⟨⟨v, hvSc⟩⟩
          have hS_lt : Fintype.card S < n := by omega
          have hSc_lt : Fintype.card (Sᶜ : Set V) < n := by omega
          have hle_side : ∀ (A : Set V) [Fintype A] [Fintype (G.induce A).edgeSet],
              (G.induce A).Connected → Fintype.card A < n → 1 ≤ Fintype.card A →
                ∑ e' ∈ (G.induce A).edgeFinset,
                  ((edgeGirth (G.induce A) e' : ℝ) - 2) / (edgeGirth (G.induce A) e' : ℝ) ≤
                  if Fintype.card A = 1 then 0 else (Fintype.card A : ℝ) - 2 := by
            intro A _ _ hcA hlt hpos
            split_ifs with h1
            · have hemp : (G.induce A).edgeFinset = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
                fun e he ↦ by
                  induction e using Sym2.ind with | _ a b =>
                  have hsub : Subsingleton A := Fintype.card_le_one_iff_subsingleton.mp (by omega)
                  have hab : a.1 = b.1 := congrArg Subtype.val (Subsingleton.elim a b)
                  exact ((G.induce A).mem_edgeFinset.mp he).ne hab
              rw [hemp, Finset.sum_empty]
            · exact (ih (Fintype.card A) hlt (G.induce A) rfl hcA (hpl.induce A)).1 (by omega)
          have h1 := hle_side S hconnS hS_lt hS_pos
          have h2' := hle_side Sᶜ hconnSc hSc_lt hSc_pos
          rw [hsum]
          split_ifs at h1 h2' with hS1 hSc1
          · omega
          · have hSc_eq : Fintype.card (Sᶜ : Set V) = n - 1 := by omega
            have hScR : (Fintype.card (Sᶜ : Set V) : ℝ) - 2 = (n : ℝ) - 3 := by
              rw [hSc_eq, Nat.cast_sub (by omega)]; norm_num; ring
            linarith
          · have hS_eq : Fintype.card S = n - 1 := by omega
            have hSR : (Fintype.card S : ℝ) - 2 = (n : ℝ) - 3 := by
              rw [hS_eq, Nat.cast_sub (by omega)]; norm_num; ring
            linarith
          · have hR : (Fintype.card S : ℝ) + (Fintype.card (Sᶜ : Set V) : ℝ) = (n : ℝ) := by
              exact_mod_cast hcard_sum
            linarith
        · push Not at hbr_ex
          have hcut_ex : ∃ v : V, G.IsCutVertex v := by
            by_contra hno; push Not at hno; apply h2
            rw [isVertexConnected_two_iff, ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card,
              hcard]
            exact ⟨by exact_mod_cast hn3, hconn, hno⟩
          obtain ⟨v, hv⟩ := hcut_ex
          obtain ⟨S, T, hST_u, hST_i, ⟨a, haS, haT⟩, ⟨b, hbT, hbS⟩, hsplit⟩ :=
            cut_split_sum_eq G hconn hv
          obtain ⟨hconnS, hconnT, hsum⟩ := hsplit
          have hcard_ST : Fintype.card S + Fintype.card T = n + 1 := by
            have h1 := Finset.card_union_add_card_inter S.toFinset T.toFinset
            have hu : (S.toFinset ∪ T.toFinset).card = n := by
              have : S.toFinset ∪ T.toFinset = Finset.univ := by
                ext z; simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
                have := Set.ext_iff.mp hST_u z; simpa using this
              rw [this, Finset.card_univ, hcard]
            have hi : (S.toFinset ∩ T.toFinset).card = 1 := by
              have : S.toFinset ∩ T.toFinset = {v} := by
                ext z; simp only [Finset.mem_inter, Set.mem_toFinset, Finset.mem_singleton]
                have := Set.ext_iff.mp hST_i z; simpa using this
              rw [this, Finset.card_singleton]
            simp only [Set.toFinset_card] at h1; omega
          have hS_lt : Fintype.card S < n := by
            have hss : S.toFinset ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr
              (fun heq ↦ (by simpa using hbS : b ∉ S.toFinset) (heq ▸ Finset.mem_univ b))
            simpa [Set.toFinset_card, Finset.card_univ, hcard] using Finset.card_lt_card hss
          have hT_lt : Fintype.card T < n := by
            have hss : T.toFinset ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr
              (fun heq ↦ (by simpa using haT : a ∉ T.toFinset) (heq ▸ Finset.mem_univ a))
            simpa [Set.toFinset_card, Finset.card_univ, hcard] using Finset.card_lt_card hss
          have hS_le :=
            (ih (Fintype.card S) hS_lt (G.induce S) rfl hconnS (hpl.induce S)).1 (by omega)
          have hT_le :=
            (ih (Fintype.card T) hT_lt (G.induce T) rfl hconnT (hpl.induce T)).1 (by omega)
          have hR : (Fintype.card S : ℝ) + (Fintype.card T : ℝ) = (n : ℝ) + 1 := by
            exact_mod_cast hcard_ST
          rw [hsum]; linarith
      exact ⟨fun _ ↦ by linarith, fun _ _ ↦ hstrict⟩

/-- **Localized Planar Girth Inequality** (Theorem 7, inequality part): for every
finite connected topologically planar simple graph `G` on `n ≥ 2` vertices,
`∑ e ∈ G.edgeFinset, (g(e) - 2) / g(e) ≤ n - 2`. -/
theorem girthlocal_ineq [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hn : 2 ≤ Fintype.card V) (hconn : G.Connected) (hpl : G.IsTopologicallyPlanar) :
    ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤
      (Fintype.card V : ℝ) - 2 :=
  (girthlocal_aux (Fintype.card V) G rfl hconn hpl).1 hn

/-- Any connected planar graph on `n ≥ 3` vertices that is not `2`-vertex-connected satisfies the
strict bound `∑ e ∈ G.edgeFinset, (g(e) - 2) / g(e) ≤ n - 3`. -/
theorem girthlocal_strict_of_not_isVertexConnected_two [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hn : 3 ≤ Fintype.card V) (hconn : G.Connected)
    (hpl : G.IsTopologicallyPlanar) (hnot2 : ¬ G.IsVertexConnected 2) :
    ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤
      (Fintype.card V : ℝ) - 3 :=
  (girthlocal_aux (Fintype.card V) G rfl hconn hpl).2 hn hnot2

/-- **Localized Planar Girth Equality Characterization** (Theorem 7, equality part):
for a finite connected topologically planar simple graph `G` on `n ≥ 2` vertices, equality holds
in `girthlocal_ineq` iff `G ≃g K_2` or `G` is a `k`-angulation of girth `k` for some `k ≥ 3`. -/
theorem girthlocal_eq_iff [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hn : 2 ≤ Fintype.card V) (hconn : G.Connected) (hpl : G.IsTopologicallyPlanar) :
    (∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
        (Fintype.card V : ℝ) - 2) ↔
      Nonempty (G ≃g completeGraph (Fin 2)) ∨
        (∃ k : ℕ, IsKAngulation G k ∧ G.girth = k) := by
  classical
  constructor
  · intro heq
    by_cases hn2 : Fintype.card V = 2
    · left
      let φ := Fintype.equivFinOfCardEq hn2
      have hne01 : φ.symm 0 ≠ φ.symm 1 := fun h ↦ by
        have := congrArg φ h; simp at this
      have hadj01 : G.Adj (φ.symm 0) (φ.symm 1) := by
        have hstep : ∀ {a b : V}, G.Walk a b → a ≠ b → ∃ z, G.Adj a z := by
          intro a b p hab
          cases p with
          | nil => exact (hab rfl).elim
          | cons hadj _ => exact ⟨_, hadj⟩
        obtain ⟨z, hz⟩ := hstep (hconn.preconnected (φ.symm 0) (φ.symm 1)).some hne01
        have hne : z ≠ φ.symm 0 := hz.ne.symm
        have hz1 : φ z = 1 := by
          have := Fin.is_lt (φ z)
          have h0 : φ z ≠ 0 := fun h ↦ hne (φ.injective (by simp [h]))
          omega
        exact (φ.injective (by simp [hz1]) : z = φ.symm 1) ▸ hz
      refine ⟨⟨φ, fun {a b} ↦ ?_⟩⟩
      change (φ a ≠ φ b) ↔ G.Adj a b
      constructor
      · intro hne
        have ha01 : φ a = 0 ∨ φ a = 1 := by omega
        have hb01 : φ b = 0 ∨ φ b = 1 := by omega
        rcases ha01 with ha | ha <;> rcases hb01 with hb | hb
        · exact (hne (ha.trans hb.symm)).elim
        · simp [φ.injective (by simp [ha] : φ a = φ (φ.symm 0)),
            φ.injective (by simp [hb] : φ b = φ (φ.symm 1)), hadj01]
        · simp [φ.injective (by simp [ha] : φ a = φ (φ.symm 1)),
            φ.injective (by simp [hb] : φ b = φ (φ.symm 0)), hadj01.symm]
        · exact (hne (ha.trans hb.symm)).elim
      · intro hab h; exact hab.ne (φ.injective h)
    · right
      have hn3 : 3 ≤ Fintype.card V := by omega
      have h2 : G.IsVertexConnected 2 := by
        by_contra hnot2
        have hlt := girthlocal_strict_of_not_isVertexConnected_two G hn3 hconn hpl hnot2; linarith
      obtain ⟨P⟩ := ((isTopologicallyPlanar_iff_isWagnerPlanar G).mp
        hpl).hasPlanarRotation_of_isVertexConnected_two h2
      have hnoiso : ∀ v : V, ∃ w : V, G.Adj v w := fun v ↦ by
        obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega) v
        obtain ⟨p⟩ := hconn.preconnected v w
        cases p with | nil => exact (hw rfl).elim | cons hadj _ => exact ⟨_, hadj⟩
      let _ : Fintype G.Dart := Fintype.ofFinite _
      have hle_dart : ∀ d ∈ (Finset.univ : Finset G.Dart),
          (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ) ≤
            (1 : ℝ) / (edgeGirth G d.edge : ℝ) := by
        intro d _
        have hle := edgeGirth_le_minimalPeriod_of_injective P d
          (three_le_minimalPeriod_of_isVertexConnected_two P h2 d)
          (P.facePerm_pow_fst_injective h2 d)
        exact one_div_le_one_div_of_le
          (by exact_mod_cast (by have := two_le_edgeGirth G d.edge; omega : 0 < edgeGirth G d.edge))
          (by exact_mod_cast hle)
      have heu := P.euler_formula hnoiso
      have hE : G.edgeSet.ncard = G.edgeFinset.card := by
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
      have heuR :
          (Fintype.card V : ℝ) - (G.edgeFinset.card : ℝ) + (orbitCount P.facePerm : ℝ) = 2 := by
        exact_mod_cast hE ▸ heu
      have hsum_eq : ∑ d : G.Dart, (1 : ℝ) / (Function.minimalPeriod P.facePerm d : ℝ) =
          ∑ d : G.Dart, (1 : ℝ) / (edgeGirth G d.edge : ℝ) := by
        rw [sum_inv_minimalPeriod_eq_orbitCount P, sum_inv_edgeGirth_eq_two_mul G]
        have := sum_edgeGirth_eq_card_sub_two_mul G; linarith
      have hpt :
          ∀ d : G.Dart, Function.minimalPeriod P.facePerm d = edgeGirth G d.edge := fun d ↦ by
        have hd_eq := (Finset.sum_eq_sum_iff_of_le hle_dart).mp hsum_eq d (Finset.mem_univ d)
        have hm_pos : (0 : ℝ) < (Function.minimalPeriod P.facePerm d : ℝ) := by
          exact_mod_cast Function.minimalPeriod_pos_of_mem_periodicPts
            (P.facePerm.injective.mem_periodicPts d)
        have hg_pos : (0 : ℝ) < (edgeGirth G d.edge : ℝ) := by
          exact_mod_cast (by have := two_le_edgeGirth G d.edge; omega : 0 < edgeGirth G d.edge)
        have hR : (Function.minimalPeriod P.facePerm d : ℝ) = (edgeGirth G d.edge : ℝ) := by
          field_simp at hd_eq; exact hd_eq.symm
        exact_mod_cast hR
      have hconst : ∀ d₁ d₂ : G.Dart,
          Function.minimalPeriod P.facePerm d₁ = Function.minimalPeriod P.facePerm d₂ := by
        have hinv_gen : ∀ (g : Perm G.Dart), g ∈ ({P.rot, dartRev G} : Set (Perm G.Dart)) →
            ∀ d : G.Dart,
              Function.minimalPeriod P.facePerm (g d) = Function.minimalPeriod P.facePerm d := by
          rintro g (rfl | rfl) d
          · have hrot_eq : P.rot d = dartRev G (P.facePerm d) := by simp
            rw [hrot_eq, hpt, show (dartRev G (P.facePerm d)).edge = (P.facePerm d).edge from
              Sym2.eq_swap, ← hpt]
            have hsc : P.facePerm.SameCycle (P.facePerm d) d := Perm.SameCycle.symm ⟨1, rfl⟩
            rw [← P.facePerm.ncard_setOf_sameCycle, ← P.facePerm.ncard_setOf_sameCycle d]
            congr 1; ext z; exact ⟨fun hz ↦ hsc.symm.trans hz, fun hz ↦ hsc.trans hz⟩
          · rw [hpt, show (dartRev G d).edge = d.edge from Sym2.eq_swap, ← hpt]
        have hinv_H : ∀ g ∈ Subgroup.closure ({P.rot, dartRev G} : Set (Perm G.Dart)),
            ∀ d : G.Dart, Function.minimalPeriod P.facePerm (g • d) =
              Function.minimalPeriod P.facePerm d := by
          intro g hg; induction hg using Subgroup.closure_induction with
          | mem x hx => exact hinv_gen x hx
          | one => intro d; rfl
          | mul x y _ _ hx hy => intro d; rw [mul_smul, hx, hy]
          | inv x _ hx => intro d; simpa [hx] using (hx (x⁻¹ • d)).symm
        intro d₁ d₂; obtain ⟨g, hg⟩ := (P.isPretransitive hconn).exists_smul_eq d₁ d₂
        rw [← hg]; exact (hinv_H g.1 g.2 d₁).symm
      obtain ⟨d₀⟩ := nonempty_dart_of_planarRotation P
      let k := Function.minimalPeriod P.facePerm d₀
      have hk3 : 3 ≤ k := three_le_minimalPeriod_of_isVertexConnected_two P h2 d₀
      have hk_ang : IsKAngulation G k := isKAngulation_iff.mpr ⟨hk3, hconn, P, fun d ↦ by
        refine ⟨hconst d d₀, fun i j hij ↦ ?_⟩
        have hconst_d := hconst d d₀
        have hi : i.1 < Function.minimalPeriod P.facePerm d := by omega
        have hj : j.1 < Function.minimalPeriod P.facePerm d := by omega
        have hinj_d := P.facePerm_pow_fst_injective h2 d
        exact Fin.ext
          (congrArg (Fin.val : Fin (Function.minimalPeriod P.facePerm d) → ℕ)
            (@hinj_d ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij))⟩
      have hper_d₀ : (P.facePerm ^ k) d₀ = d₀ := by
        simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod
      obtain ⟨c₀, hc₀, _, hclen₀⟩ := exists_faceCycle_of_injective P d₀ hk3 hper_d₀
        (P.facePerm_pow_fst_injective h2 d₀)
      have hnot_acyc : ¬ G.IsAcyclic := fun h ↦ h _ hc₀
      have hg_le : G.girth ≤ k := hclen₀ ▸ hc₀.girth_le_length
      obtain ⟨_, c, hc, hlen⟩ := exists_girth_eq_length.mpr hnot_acyc
      have hne_edges : c.edges ≠ [] := fun hemp ↦ by
        have := congrArg List.length hemp; simp only [Walk.length_edges, List.length_nil] at this
        exact hc.ne_nil (Walk.length_eq_zero_iff.mp this).eq_nil
      obtain ⟨e, he_mem⟩ := List.exists_mem_of_ne_nil c.edges hne_edges
      have he_set : e ∈ G.edgeSet := c.edges_subset_edgeSet he_mem
      induction e using Sym2.ind with | _ a b =>
      let de : G.Dart := ⟨(a, b), he_set⟩
      have hk_le_eg : k ≤ edgeGirth G s(a, b) := by
        change k ≤ edgeGirth G de.edge; rw [← hpt de, hconst de d₀]
      have heg_le_c : edgeGirth G s(a, b) ≤ c.length := by
        rw [edgeGirth_eq_sInf ⟨_, c, hc, he_mem⟩]; exact Nat.sInf_le ⟨_, c, hc, he_mem, rfl⟩
      exact ⟨k, hk_ang, by omega⟩
  · rintro (hiso | ⟨k, hk_ang, hg_eq⟩)
    · obtain ⟨iso⟩ := hiso
      have hn2 : Fintype.card V = 2 := by simpa using Fintype.card_congr iso.toEquiv
      have hzero : ∀ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) = 0 := by
        intro e he
        rw [edgeGirth_eq_two_of_isBridge (isBridge_of_card_two hn2 (G.mem_edgeFinset.mp he))]
        norm_num
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, hn2]; norm_num
    · have h2 := hk_ang.isVertexConnected_two
      have hnob : ∀ e, ¬ G.IsBridge e :=
        isEdgeConnected_two_iff_forall_not_isBridge.mp h2.isEdgeConnected
      have hnot_acyc : ¬ G.IsAcyclic := by
        rw [← girth_eq_zero]; have := hk_ang.three_le; omega
      have hconst_e : ∀ e ∈ G.edgeFinset, edgeGirth G e = k := fun e he ↦ by
        have hle := hk_ang.edgeGirth_le (G.mem_edgeFinset.mp he)
        have hge := hg_eq ▸ girth_le_edgeGirth hnot_acyc (G.mem_edgeFinset.mp he) (hnob e)
        omega
      have hterm : ∀ e ∈ G.edgeFinset,
          ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) = ((k : ℝ) - 2) / (k : ℝ) := fun e he ↦ by
        rw [hconst_e e he]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      have hmul := hk_ang.ncard_edgeSet_mul_eq
      rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hmul
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        exact_mod_cast (by have := hk_ang.three_le; omega : 0 < k)
      have hcast :
          ((k : ℝ) - 2) * (G.edgeFinset.card : ℝ) = (k : ℝ) * ((Fintype.card V : ℝ) - 2) := by
        have := (by exact_mod_cast hmul : (((k - 2) * G.edgeFinset.card : ℕ) : ℝ) =
          ((k * (Fintype.card V - 2) : ℕ) : ℝ))
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by have := hk_ang.three_le; omega),
          Nat.cast_sub hn] at this
        simpa using this
      field_simp [hk_pos.ne']; linarith

/-- **Localized Planar Girth Theorem** (Theorem 7): combined inequality and sharp
equality characterization for finite connected topologically planar graphs on `n ≥ 2` vertices. -/
theorem girthlocal [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hn : 2 ≤ Fintype.card V) (hconn : G.Connected) (hpl : G.IsTopologicallyPlanar) :
    (∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) ≤
        (Fintype.card V : ℝ) - 2) ∧
      ((∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
          (Fintype.card V : ℝ) - 2) ↔
        Nonempty (G ≃g completeGraph (Fin 2)) ∨
          (∃ k : ℕ, IsKAngulation G k ∧ G.girth = k)) :=
  ⟨girthlocal_ineq G hn hconn hpl, girthlocal_eq_iff G hn hconn hpl⟩

end LocalizedPlanarGirth

/-! ### 2. Classical Planar Girth Bound (`§2.1`, Theorem 2) -/

section ClassicalPlanarGirthBound

variable {V : Type*}

/-- **Section 2.1 Deduction** (`2`-connected case): deducing the classical planar girth bound
and equality characterization from `girthlocal` when `G` is `2`-vertex-connected. -/
theorem planar_girth_bound_of_girthlocal_two_connected [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (hpl : G.IsTopologicallyPlanar) (h2 : G.IsVertexConnected 2)
    {g : ℕ} (hg : G.girth = g) (hg_pos : 0 < g) :
    (G.edgeFinset.card : ℝ) ≤ ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) ∧
      ((G.edgeFinset.card : ℝ) = ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) ↔
        IsKAngulation G g) := by
  have hconn := h2.connected (by decide)
  have hcard3 : 3 ≤ Fintype.card V := by
    rw [← Nat.card_eq_fintype_card]; exact h2.add_one_le_natCard
  have hnot_acyc : ¬ G.IsAcyclic := by rw [← girth_eq_zero]; omega
  have hg3 : 3 ≤ g := hg ▸ three_le_girth hnot_acyc
  have hnob : ∀ e, ¬ G.IsBridge e :=
    isEdgeConnected_two_iff_forall_not_isBridge.mp h2.isEdgeConnected
  have hterm_le : ∀ e ∈ G.edgeFinset,
      ((g : ℝ) - 2) / (g : ℝ) ≤ ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) := fun e he ↦ by
    have hge : g ≤ edgeGirth G e :=
      hg ▸ girth_le_edgeGirth hnot_acyc (G.mem_edgeFinset.mp he) (hnob e)
    have hgp : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
    have hegp : (0 : ℝ) < edgeGirth G e := by exact_mod_cast (by omega : 0 < edgeGirth G e)
    rw [show ((g : ℝ) - 2) / (g : ℝ) = 1 - 2 / (g : ℝ) from by field_simp [hgp.ne'],
      show ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) = 1 - 2 / (edgeGirth G e : ℝ) from
        by field_simp [hegp.ne']]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hgp
      (by exact_mod_cast hge : (g : ℝ) ≤ edgeGirth G e)]
  have hsum_le : (G.edgeFinset.card : ℝ) * (((g : ℝ) - 2) / (g : ℝ)) ≤
      ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_le
  obtain ⟨hgl_le, hgl_eq⟩ := girthlocal G (by omega) hconn hpl
  have hg2_pos : (0 : ℝ) < (g : ℝ) - 2 := by
    have h2g : (2 : ℝ) < g := by exact_mod_cast (by omega : 2 < g)
    linarith
  have hg_posR : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg_pos
  have hineq :
      (G.edgeFinset.card : ℝ) ≤ ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) := by
    have h1 := hsum_le.trans hgl_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hg2_pos, mul_div_assoc'] at *
    have h2' := (div_le_iff₀ hg_posR).mp h1; linarith
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun hka ↦ ?_⟩⟩
  · have heq_sum : ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) =
        (Fintype.card V : ℝ) - 2 := by
      have h1 : (G.edgeFinset.card : ℝ) * (((g : ℝ) - 2) / (g : ℝ)) = (Fintype.card V : ℝ) - 2 := by
        rw [heq]; field_simp [hg_posR.ne', hg2_pos.ne']
      linarith
    rcases hgl_eq.mp heq_sum with hiso | ⟨k, hka, hkg⟩
    · obtain ⟨iso⟩ := hiso
      have : Fintype.card V = 2 := by simpa using Fintype.card_congr iso.toEquiv
      omega
    · rwa [← hg, hkg]
  · have hmul := hka.ncard_edgeSet_mul_eq
    rw [Nat.card_eq_fintype_card, ← G.coe_edgeFinset, Set.ncard_coe_finset] at hmul
    have hcast :
        ((g : ℝ) - 2) * (G.edgeFinset.card : ℝ) = (g : ℝ) * ((Fintype.card V : ℝ) - 2) := by
      have := (by exact_mod_cast hmul : (((g - 2) * G.edgeFinset.card : ℕ) : ℝ) =
        ((g * (Fintype.card V - 2) : ℕ) : ℝ))
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      simpa using this
    field_simp [hg2_pos.ne']; linarith

private lemma length_le_fintype_card_of_isCycle [Fintype V] {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : c.length ≤ Fintype.card V := by
  have hlen : c.support.tail.length = c.length := by
    rw [List.length_tail, Walk.length_support]; omega
  rw [← hlen]; simpa using hc.support_nodup.length_le_card

private lemma euler_girth_bound_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet] {g : ℕ},
      Fintype.card V = n → 3 ≤ g → G.IsTopologicallyPlanar →
        (∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → g ≤ c.length) →
        (¬ G.IsAcyclic → (g - 2) * G.edgeFinset.card ≤ g * (n - 2)) ∧
        (G.Connected → ¬ G.IsAcyclic → ¬ G.IsVertexConnected 2 →
          (g - 2) * G.edgeFinset.card < g * (n - 2)) := by
  intro n
  induction n using Nat.strong_induction_on with | ind n ih =>
  intro V _ G _ g hcard hg3 hpl hcyc
  classical
  have hgen : ∀ {W : Type _} [Fintype W] (K : SimpleGraph W) [Fintype K.edgeSet],
      (¬ K.IsAcyclic → (g - 2) * K.edgeFinset.card ≤ g * (Fintype.card W - 2)) →
      1 ≤ Fintype.card W → (g - 2) * K.edgeFinset.card + g ≤ g * Fintype.card W := by
    intro W _ K _ hK hW1
    by_cases hKa : K.IsAcyclic
    · have hne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      have hle := hKa.ncard_edgeSet_add_one_le_card
      rw [Nat.card_eq_fintype_card, ← K.coe_edgeFinset, Set.ncard_coe_finset] at hle
      have h1 : (g - 2) * K.edgeFinset.card ≤ g * K.edgeFinset.card :=
        Nat.mul_le_mul_right _ (Nat.sub_le g 2)
      have h2 : g * (K.edgeFinset.card + 1) ≤ g * Fintype.card W :=
        Nat.mul_le_mul_left g hle
      nlinarith
    · obtain ⟨w, c, hc⟩ := (not_isAcyclic_iff_exists_isCycle).mp hKa
      have h2 : 2 ≤ Fintype.card W := le_trans (by omega : 2 ≤ 3)
        (hc.three_le_length.trans (length_le_fintype_card_of_isCycle hc))
      have hK' := hK hKa
      zify [h2, show 2 ≤ g by omega] at hK' ⊢; nlinarith
  have hcyc_ind : ∀ (A : Set V) ⦃u : A⦄ (c : (G.induce A).Walk u u),
      c.IsCycle → g ≤ c.length := fun A u c hc ↦ by
    have h := hcyc (c.map (Embedding.induce (G := G) A).toHom) (hc.map Subtype.val_injective)
    rwa [Walk.length_map] at h
  by_cases hconn : G.Connected
  · by_cases hbr_ex : ∃ e ∈ G.edgeFinset, G.IsBridge e
    · have hstrict : ¬ G.IsAcyclic → (g - 2) * G.edgeFinset.card < g * (n - 2) := by
        intro hnot
        obtain ⟨v, c, hc⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnot
        have hg_le_n : g ≤ n := (hcyc c hc).trans (hcard ▸ length_le_fintype_card_of_isCycle hc)
        obtain ⟨e₀, he₀, hbr⟩ := hbr_ex
        induction e₀ using Sym2.ind with | _ a b =>
        let H := G.deleteEdges {s(a, b)}; let S : Set V := {w : V | H.Reachable a w}
        obtain ⟨_, _, haS, hbSc, _⟩ := bridge_split_sum_eq G hconn he₀ hbr
        have hcard_sum : Fintype.card S + Fintype.card (Sᶜ : Set V) = n :=
          (card_subtype_add_compl S).trans hcard
        have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨a, haS⟩⟩
        have hSc_pos : 1 ≤ Fintype.card (Sᶜ : Set V) := Fintype.card_pos_iff.mpr ⟨⟨b, hbSc⟩⟩
        obtain ⟨hdisj, heq_set⟩ := edgeFinset_erase_bridge_eq G S rfl haS hbSc
        have hE_split : G.edgeFinset.card =
            (G.induce S).edgeFinset.card + (G.induce Sᶜ).edgeFinset.card + 1 := by
          have hc1 := Finset.card_erase_add_one he₀
          rw [heq_set, Finset.card_union_of_disjoint hdisj,
            Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
            Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)] at hc1
          omega
        have hnot_both : ¬ (G.induce S).IsAcyclic ∨ ¬ (G.induce Sᶜ).IsAcyclic := by
          by_contra hboth; push Not at hboth
          obtain ⟨w, c', hc'⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnot
          by_cases hwS : w ∈ S
          · exact hboth.1 _ (isCycle_induce hc' fun x hx ↦
              hwS.trans (reachable_deleteEdges_of_cycle_mem hbr hc' c'.start_mem_support hx))
          · exact hboth.2 _ (isCycle_induce hc' fun x hx hxS ↦ hwS
              (hxS.trans (reachable_deleteEdges_of_cycle_mem hbr hc' c'.start_mem_support hx).symm))
        have hbdS :=
          (ih (Fintype.card S) (by omega) (G.induce S) rfl hg3 (hpl.induce S) (hcyc_ind S)).1
        have hbdSc := (ih (Fintype.card (Sᶜ : Set V)) (by omega) (G.induce Sᶜ) rfl hg3
          (hpl.induce Sᶜ) (hcyc_ind Sᶜ)).1
        rcases hnot_both with hS | hSc
        · obtain ⟨w, c', hc'⟩ := (not_isAcyclic_iff_exists_isCycle).mp hS
          have hS2 : 2 ≤ Fintype.card S := le_trans (by omega : 2 ≤ 3)
            (hc'.three_le_length.trans (length_le_fintype_card_of_isCycle hc'))
          have b1 := hbdS hS; have b2 := hgen (G.induce Sᶜ) hbdSc hSc_pos
          zify [hS2, show 2 ≤ n by omega, show 2 ≤ g by omega] at b1 b2 hcard_sum hE_split ⊢
          nlinarith
        · obtain ⟨w, c', hc'⟩ := (not_isAcyclic_iff_exists_isCycle).mp hSc
          have hSc2 : 2 ≤ Fintype.card (Sᶜ : Set V) := le_trans (by omega : 2 ≤ 3)
            (hc'.three_le_length.trans (length_le_fintype_card_of_isCycle hc'))
          have b2 := hbdSc hSc; have b1 := hgen (G.induce S) hbdS hS_pos
          zify [hSc2, show 2 ≤ n by omega, show 2 ≤ g by omega] at b1 b2 hcard_sum hE_split ⊢
          nlinarith
      exact ⟨fun hnot ↦ (hstrict hnot).le, fun _ hnot _ ↦ hstrict hnot⟩
    · push Not at hbr_ex
      have hmain : ∀ (hnot : ¬ G.IsAcyclic),
          ((g - 2) * G.edgeFinset.card ≤ g * (n - 2)) ∧
          (¬ G.IsVertexConnected 2 → (g - 2) * G.edgeFinset.card < g * (n - 2)) := fun hnot ↦ by
        obtain ⟨v, c, hc⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnot
        have hg_le_n : g ≤ n := (hcyc c hc).trans (hcard ▸ length_le_fintype_card_of_isCycle hc)
        have hn3 : 3 ≤ Fintype.card V := by omega
        have hterm : ∀ e ∈ G.edgeFinset,
            ((g : ℝ) - 2) / (g : ℝ) ≤
              ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) := fun e he ↦ by
          have heg3 := three_le_edgeGirth_of_not_isBridge (G.mem_edgeFinset.mp he) (hbr_ex e he)
          obtain ⟨_, c', hc', _, hlen⟩ := exists_isCycle_length_eq_edgeGirth heg3
          have hle_eg : g ≤ edgeGirth G e := hlen ▸ hcyc c' hc'
          have hgp : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
          have hegp : (0 : ℝ) < edgeGirth G e := by exact_mod_cast (by omega : 0 < edgeGirth G e)
          rw [show ((g : ℝ) - 2) / (g : ℝ) = 1 - 2 / (g : ℝ) from by field_simp [hgp.ne'],
            show ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) = 1 - 2 / (edgeGirth G e : ℝ) from
              by field_simp [hegp.ne']]
          linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hgp
            (by exact_mod_cast hle_eg : (g : ℝ) ≤ edgeGirth G e)]
        have hsum_le : (G.edgeFinset.card : ℝ) * (((g : ℝ) - 2) / (g : ℝ)) ≤
            ∑ e ∈ G.edgeFinset, ((edgeGirth G e : ℝ) - 2) / (edgeGirth G e : ℝ) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm
        have hgp : (0 : ℝ) < g := by exact_mod_cast (by omega : 0 < g)
        have h1R : ((g : ℝ) - 2) * (G.edgeFinset.card : ℝ) ≤ (g : ℝ) * ((n : ℝ) - 2) := by
          have h' := hsum_le.trans (girthlocal_ineq G (by omega) hconn hpl)
          rw [hcard, mul_div_assoc'] at h'; linarith [(div_le_iff₀ hgp).mp h']
        have h1 : (g - 2) * G.edgeFinset.card ≤ g * (n - 2) := by
          exact_mod_cast (by rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
            Nat.cast_sub (by omega)] :
              (((g - 2) * G.edgeFinset.card : ℕ) : ℝ) ≤ ((g * (n - 2) : ℕ) : ℝ))
        refine ⟨h1, fun hnot2 ↦ ?_⟩
        have hltR : ((g : ℝ) - 2) * (G.edgeFinset.card : ℝ) < (g : ℝ) * ((n : ℝ) - 2) := by
          have h' :=
            hsum_le.trans (girthlocal_strict_of_not_isVertexConnected_two G hn3 hconn hpl hnot2)
          rw [hcard, mul_div_assoc'] at h'; have := (div_le_iff₀ hgp).mp h'; linarith
        exact_mod_cast (by rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega),
          Nat.cast_sub (by omega)] :
            (((g - 2) * G.edgeFinset.card : ℕ) : ℝ) < ((g * (n - 2) : ℕ) : ℝ))
      exact ⟨fun hnot ↦ (hmain hnot).1, fun _ hnot h2 ↦ (hmain hnot).2 h2⟩
  · refine ⟨fun hnot ↦ ?_, fun hc _ _ ↦ (hconn hc).elim⟩
    obtain ⟨v, c, hc⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnot
    have hg_le_n : g ≤ n := (hcyc c hc).trans (hcard ▸ length_le_fintype_card_of_isCycle hc)
    let S : Set V := {w : V | G.Reachable v w}
    have hSc_ne : (Sᶜ : Set V).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hemp
      apply hconn; rw [connected_iff]
      refine ⟨fun x y ↦
        (hemp ▸ Set.mem_univ x : x ∈ S).symm.trans (hemp ▸ Set.mem_univ y : y ∈ S), ⟨v⟩⟩
    obtain ⟨w₀, hw₀⟩ := hSc_ne
    have hcard_sum : Fintype.card S + Fintype.card (Sᶜ : Set V) = n :=
      (card_subtype_add_compl S).trans hcard
    have hS_pos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨⟨v, .rfl⟩⟩
    have hSc_pos : 1 ≤ Fintype.card (Sᶜ : Set V) := Fintype.card_pos_iff.mpr ⟨⟨w₀, hw₀⟩⟩
    have hE_split := edgeFinset_split_compl_of_no_cross G S
      (fun a b hab ↦ ⟨fun ha ↦ ha.trans hab.reachable, fun hb ↦ hb.trans hab.reachable.symm⟩)
    have hbdS := (ih (Fintype.card S) (by omega) (G.induce S) rfl hg3 (hpl.induce S) (hcyc_ind S)).1
    have hbdSc := (ih (Fintype.card (Sᶜ : Set V)) (by omega) (G.induce Sᶜ) rfl hg3
      (hpl.induce Sᶜ) (hcyc_ind Sᶜ)).1
    have b1 := hgen (G.induce S) hbdS hS_pos; have b2 := hgen (G.induce Sᶜ) hbdSc hSc_pos
    zify [show 2 ≤ n by omega, show 2 ≤ g by omega] at b1 b2 hcard_sum hE_split ⊢; nlinarith

/-- **Classical Planar Girth Inequality** (Theorem 2, inequality part):
for a finite connected topologically planar simple graph `G` with finite girth `g = G.girth`
(`0 < g`), `|E(G)| ≤ (g / (g - 2)) * (n - 2)`. -/
theorem planar_girth_ineq [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (hpl : G.IsTopologicallyPlanar) {g : ℕ} (hg : G.girth = g)
    (hg_pos : 0 < g) :
    (G.edgeFinset.card : ℝ) ≤ ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) := by
  have _ := hconn
  have hnot : ¬ G.IsAcyclic := by rw [← girth_eq_zero]; omega
  have hg3 : 3 ≤ g := hg ▸ three_le_girth hnot
  have hcyc : ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → g ≤ c.length := fun _ c hc ↦
    hg ▸ hc.girth_le_length
  have hnat := (euler_girth_bound_aux (Fintype.card V) G rfl hg3 hpl hcyc).1 hnot
  obtain ⟨v, c, hc⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnot
  have hn3 : 3 ≤ Fintype.card V := hc.three_le_length.trans (length_le_fintype_card_of_isCycle hc)
  have hg2_pos : (0 : ℝ) < (g : ℝ) - 2 := by
    have h2g : (2 : ℝ) < g := by exact_mod_cast (by omega : 2 < g)
    linarith
  have hcast : ((g : ℝ) - 2) * (G.edgeFinset.card : ℝ) ≤ (g : ℝ) * ((Fintype.card V : ℝ) - 2) := by
    have := (by exact_mod_cast hnat : (((g - 2) * G.edgeFinset.card : ℕ) : ℝ) ≤
      ((g * (Fintype.card V - 2) : ℕ) : ℝ))
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
    simpa using this
  rw [div_mul_eq_mul_div, le_div_iff₀ hg2_pos]; linarith

/-- **Classical Planar Girth Equality Characterization** (Theorem 2, equality part):
for a finite connected topologically planar simple graph `G` with finite girth `g = G.girth`,
`|E(G)| = (g / (g - 2)) * (n - 2)` if and only if `G` is a `g`-angulation. -/
theorem planar_girth_eq_iff [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (hpl : G.IsTopologicallyPlanar) {g : ℕ} (hg : G.girth = g)
    (hg_pos : 0 < g) :
    (G.edgeFinset.card : ℝ) = ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) ↔
      IsKAngulation G g := by
  have hnot : ¬ G.IsAcyclic := by rw [← girth_eq_zero]; omega
  have hg3 : 3 ≤ g := hg ▸ three_le_girth hnot
  have hcyc : ∀ ⦃v : V⦄ (c : G.Walk v v), c.IsCycle → g ≤ c.length := fun _ c hc ↦
    hg ▸ hc.girth_le_length
  obtain ⟨v, c, hc⟩ := (not_isAcyclic_iff_exists_isCycle).mp hnot
  have hn3 : 3 ≤ Fintype.card V := hc.three_le_length.trans (length_le_fintype_card_of_isCycle hc)
  have hg2_pos : (0 : ℝ) < (g : ℝ) - 2 := by
    have h2g : (2 : ℝ) < g := by exact_mod_cast (by omega : 2 < g)
    linarith
  by_cases h2 : G.IsVertexConnected 2
  · exact (planar_girth_bound_of_girthlocal_two_connected G hpl h2 hg hg_pos).2
  · have hlt := (euler_girth_bound_aux (Fintype.card V) G rfl hg3 hpl hcyc).2 hconn hnot h2
    have hltR : ((g : ℝ) - 2) * (G.edgeFinset.card : ℝ) < (g : ℝ) * ((Fintype.card V : ℝ) - 2) := by
      have := (by exact_mod_cast hlt : (((g - 2) * G.edgeFinset.card : ℕ) : ℝ) <
        ((g * (Fintype.card V - 2) : ℕ) : ℝ))
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
      simpa using this
    refine ⟨fun heq ↦ False.elim ?_, fun hka ↦ (h2 hka.isVertexConnected_two).elim⟩
    have hmul_eq :
        ((g : ℝ) - 2) * (G.edgeFinset.card : ℝ) = (g : ℝ) * ((Fintype.card V : ℝ) - 2) := by
      rw [heq]; field_simp [hg2_pos.ne']
    linarith

/-- **Classical Planar Girth Bound** (Theorem 2): combined inequality and `g`-angulation
equality characterization for finite connected topologically planar simple graphs with finite
girth. -/
theorem planar_girth_bound [Fintype V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (hconn : G.Connected) (hpl : G.IsTopologicallyPlanar) {g : ℕ} (hg : G.girth = g)
    (hg_pos : 0 < g) :
    (G.edgeFinset.card : ℝ) ≤ ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) ∧
      ((G.edgeFinset.card : ℝ) = ((g : ℝ) / ((g : ℝ) - 2)) * ((Fintype.card V : ℝ) - 2) ↔
        IsKAngulation G g) :=
  ⟨planar_girth_ineq G hconn hpl hg hg_pos, planar_girth_eq_iff G hconn hpl hg hg_pos⟩

end ClassicalPlanarGirthBound

/-! ### 3. Boundary-Case and Equality Counterexamples -/

section SourceErrataWitnesses

/-- **Boundary Witness 1** (`n = 1`): for `G = K_1`, `∑ e, (g(e) - 2)/g(e) = 0 > -1 = n - 2`,
showing why `2 ≤ n` is required in `girthlocal_ineq`. -/
theorem completeGraph_fin1_girthlocal_counterexample :
    (completeGraph (Fin 1)).Connected ∧ (completeGraph (Fin 1)).IsTopologicallyPlanar ∧
      (Fintype.card (Fin 1) : ℝ) - 2 <
        ∑ e ∈ (completeGraph (Fin 1)).edgeFinset,
          ((edgeGirth (completeGraph (Fin 1)) e : ℝ) - 2) /
            (edgeGirth (completeGraph (Fin 1)) e : ℝ) := by
  refine ⟨⟨fun x y ↦ by rw [Fin.eq_zero x, Fin.eq_zero y]⟩, ?_, ?_⟩
  · exact (isTopologicallyPlanar_iff_isKuratowskiPlanar (completeGraph (Fin 1))).mpr
      (isKuratowskiPlanar_of_card_le_four (G := completeGraph (Fin 1)) (by decide))
  · have hemp : (completeGraph (Fin 1)).edgeFinset = ∅ := by decide
    rw [hemp, Finset.sum_empty]; norm_num

/-- Directed edge list of `pentangulation8`. -/
def pentAdjList : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2), (3, 4), (4, 3), (4, 0), (0, 4),
    (0, 5), (5, 0), (5, 2), (2, 5), (1, 6), (6, 1), (6, 7), (7, 6), (7, 5), (5, 7)]

/-- A `2`-connected planar `5`-angulation on `8` vertices (`10` edges) containing the separating
`4`-cycle `0 - 1 - 2 - 5 - 0`. -/
def pentangulation8 : SimpleGraph (Fin 8) where
  Adj u v := (u, v) ∈ pentAdjList
  symm := ⟨fun u v ↦ by revert u v; decide⟩
  loopless := ⟨fun u ↦ by revert u; decide⟩

/-- Decidable adjacency instance for `pentangulation8`. -/
instance : DecidableRel pentangulation8.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ pentAdjList))

private def pentNext (u v : Fin 8) : Fin 8 :=
  match u.1, v.1 with
  | 0, 1 => 4 | 0, 4 => 5 | 0, 5 => 1 | 1, 0 => 6 | 1, 6 => 2 | 1, 2 => 0
  | 2, 1 => 5 | 2, 5 => 3 | 2, 3 => 1 | 3, 2 => 4 | 3, 4 => 2 | 4, 3 => 0 | 4, 0 => 3
  | 5, 0 => 2 | 5, 2 => 7 | 5, 7 => 0 | 6, 1 => 7 | 6, 7 => 1 | 7, 6 => 5 | 7, 5 => 6 | _, _ => v

private def pentPrev (u v : Fin 8) : Fin 8 :=
  match u.1, v.1 with
  | 0, 4 => 1 | 0, 5 => 4 | 0, 1 => 5 | 1, 6 => 0 | 1, 2 => 6 | 1, 0 => 2
  | 2, 5 => 1 | 2, 3 => 5 | 2, 1 => 3 | 3, 4 => 2 | 3, 2 => 4 | 4, 0 => 3 | 4, 3 => 0
  | 5, 2 => 0 | 5, 7 => 2 | 5, 0 => 7 | 6, 7 => 1 | 6, 1 => 7 | 7, 5 => 6 | 7, 6 => 5 | _, _ => v

private def pentFaceId (d : pentangulation8.Dart) : Fin 4 :=
  match d.fst.1, d.snd.1 with
  | 0, 1 | 4, 0 | 3, 4 | 2, 3 | 1, 2 => 0 | 1, 0 | 6, 1 | 7, 6 | 5, 7 | 0, 5 => 1
  | 2, 1 | 5, 2 | 7, 5 | 6, 7 | 1, 6 => 2 | _, _ => 3

private lemma pentNext_adj (d : pentangulation8.Dart) :
    pentangulation8.Adj d.fst (pentNext d.fst d.snd) := by
  rcases d with ⟨⟨u, v⟩, huv⟩; revert u v huv; decide

private lemma pentPrev_adj (d : pentangulation8.Dart) :
    pentangulation8.Adj d.fst (pentPrev d.fst d.snd) := by
  rcases d with ⟨⟨u, v⟩, huv⟩; revert u v huv; decide

private def pentRot : Perm pentangulation8.Dart where
  toFun d := ⟨(d.fst, pentNext d.fst d.snd), pentNext_adj d⟩
  invFun d := ⟨(d.fst, pentPrev d.fst d.snd), pentPrev_adj d⟩
  left_inv d := by rcases d with ⟨⟨u, v⟩, huv⟩; apply Dart.ext; revert u v huv; decide
  right_inv d := by rcases d with ⟨⟨u, v⟩, huv⟩; apply Dart.ext; revert u v huv; decide

private def pentFacePerm : Perm pentangulation8.Dart := dartRev pentangulation8 * pentRot

/-- `pentangulation8` is a `5`-angulation (hence `2`-connected and topologically planar). -/
theorem pentangulation8_isKAngulation : IsKAngulation pentangulation8 5 := by
  have hconn : pentangulation8.Connected := by
    rw [connected_iff]; refine ⟨fun u v ↦ ?_, ⟨0⟩⟩
    have hto0 : ∀ x : Fin 8, pentangulation8.Reachable 0 x := fun x ↦ by
      fin_cases x
      · exact .rfl
      · exact Adj.reachable (by decide : pentangulation8.Adj 0 1)
      · exact (Adj.reachable (by decide : pentangulation8.Adj 0 1)).trans
          (Adj.reachable (by decide : pentangulation8.Adj 1 2))
      · exact (Adj.reachable (by decide : pentangulation8.Adj 0 4)).trans
          (Adj.reachable (by decide : pentangulation8.Adj 4 3))
      · exact Adj.reachable (by decide : pentangulation8.Adj 0 4)
      · exact Adj.reachable (by decide : pentangulation8.Adj 0 5)
      · exact (Adj.reachable (by decide : pentangulation8.Adj 0 1)).trans
          (Adj.reachable (by decide : pentangulation8.Adj 1 6))
      · exact (Adj.reachable (by decide : pentangulation8.Adj 0 5)).trans
          (Adj.reachable (by decide : pentangulation8.Adj 5 7))
    exact (hto0 u).symm.trans (hto0 v)
  have hsame : ∀ d₁ d₂ : pentangulation8.Dart, d₁.fst = d₂.fst → pentRot.SameCycle d₁ d₂ := by
    have hfin : ∀ (u₁ v₁ u₂ v₂ : Fin 8) (h₁ : pentangulation8.Adj u₁ v₁)
        (h₂ : pentangulation8.Adj u₂ v₂), u₁ = u₂ →
        ∃ k : Fin 3, (pentRot ^ k.1) ⟨(u₁, v₁), h₁⟩ = ⟨(u₂, v₂), h₂⟩ := by
      intro u₁ v₁ u₂ v₂ h₁ h₂; revert u₁ v₁ u₂ v₂ h₁ h₂; decide
    intro d₁ d₂ h12; obtain ⟨k, hk⟩ := hfin d₁.fst d₁.snd d₂.fst d₂.snd d₁.adj d₂.adj h12
    exact ⟨k.1, by simpa using hk⟩
  have hrot_orb : orbitCount pentRot = 8 :=
    orbitCount_eq_of_surj_same pentRot (fun d ↦ d.fst) (fun _ ↦ rfl)
      (fun v ↦ by fin_cases v <;> first
        | exact ⟨⟨(_, 1), by decide⟩, rfl⟩ | exact ⟨⟨(_, 0), by decide⟩, rfl⟩
        | exact ⟨⟨(_, 2), by decide⟩, rfl⟩ | exact ⟨⟨(_, 5), by decide⟩, rfl⟩)
      fun d₁ d₂ h12 ↦ (hsame d₁ d₂ h12).exists_nat_pow_eq
  have hcard_dart : Nat.card pentangulation8.Dart = 20 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hrev_orb : orbitCount (dartRev pentangulation8) = 10 := by
    have h2 := (dartRev_isPerfectMatching pentangulation8).two_mul_orbitCount; omega
  have hface_step : ∀ d : pentangulation8.Dart, pentFaceId (pentFacePerm d) = pentFaceId d := by
    intro ⟨⟨u, v⟩, huv⟩; revert u v huv; decide
  have hface_surj : Function.Surjective pentFaceId := fun c ↦ by
    fin_cases c
    · exact ⟨⟨(0, 1), by decide⟩, rfl⟩
    · exact ⟨⟨(1, 0), by decide⟩, rfl⟩
    · exact ⟨⟨(2, 1), by decide⟩, rfl⟩
    · exact ⟨⟨(5, 0), by decide⟩, rfl⟩
  have hface_same : ∀ d₁ d₂ : pentangulation8.Dart, pentFaceId d₁ = pentFaceId d₂ →
      ∃ k : ℕ, (pentFacePerm ^ k) d₁ = d₂ := by
    have hfin : ∀ (u₁ v₁ u₂ v₂ : Fin 8) (h₁ : pentangulation8.Adj u₁ v₁)
        (h₂ : pentangulation8.Adj u₂ v₂),
        pentFaceId ⟨(u₁, v₁), h₁⟩ = pentFaceId ⟨(u₂, v₂), h₂⟩ →
        ∃ k : Fin 5, (pentFacePerm ^ k.1) ⟨(u₁, v₁), h₁⟩ = ⟨(u₂, v₂), h₂⟩ := by
      intro u₁ v₁ u₂ v₂ h₁ h₂; revert u₁ v₁ u₂ v₂ h₁ h₂; decide
    intro d₁ d₂ h12; obtain ⟨k, hk⟩ := hfin d₁.fst d₁.snd d₂.fst d₂.snd d₁.adj d₂.adj h12
    exact ⟨k.1, hk⟩
  have hface_orb : orbitCount pentFacePerm = 4 :=
    orbitCount_eq_of_surj_same pentFacePerm pentFaceId hface_step hface_surj hface_same
  let P : pentangulation8.PlanarRotation :=
    { rot := pentRot, fst_rot := fun _ ↦ rfl, sameCycle_of_fst_eq := hsame
      euler_eq_two := by
        have hfp : dartRev pentangulation8 * pentRot = pentFacePerm := rfl
        change (orbitCount pentRot : ℤ) + orbitCount (dartRev pentangulation8) +
          orbitCount (dartRev pentangulation8 * pentRot) = Nat.card pentangulation8.Dart + 2
        rw [hrot_orb, hrev_orb, hfp, hface_orb, hcard_dart]; norm_num }
  have hper5 : ∀ d : pentangulation8.Dart, (pentFacePerm ^ 5) d = d := by
    intro ⟨⟨u, v⟩, huv⟩; revert u v huv; decide
  have hinj5 : ∀ d : pentangulation8.Dart, ∀ i j : Fin 5,
      ((pentFacePerm ^ i.1) d).fst = ((pentFacePerm ^ j.1) d).fst → i = j := by
    intro ⟨⟨u, v⟩, huv⟩; revert u v huv; decide
  refine isKAngulation_iff.mpr ⟨by decide, hconn, P, fun d ↦ ?_⟩
  have hper : Function.minimalPeriod P.facePerm d = 5 := by
    refine le_antisymm ((by change (pentFacePerm ^ 5) d = d; exact hper5 d :
      Function.IsPeriodicPt P.facePerm 5 d).minimalPeriod_le (by omega)) ?_
    by_contra hlt
    have hpos : 0 < Function.minimalPeriod P.facePerm d :=
      Function.minimalPeriod_pos_of_mem_periodicPts (P.facePerm.injective.mem_periodicPts d)
    have hfix : (P.facePerm ^ Function.minimalPeriod P.facePerm d) d = d := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod
    have hfix' : (pentFacePerm ^ Function.minimalPeriod P.facePerm d) d = d := hfix
    have hij := hinj5 d ⟨Function.minimalPeriod P.facePerm d, by omega⟩ ⟨0, by omega⟩
      (by simpa using congrArg (fun x : pentangulation8.Dart ↦ x.fst) hfix')
    have hv := congrArg Fin.val hij; simp at hv; omega
  refine ⟨hper, fun i j hij ↦ ?_⟩
  have hi : i.1 < 5 := by omega
  have hj : j.1 < 5 := by omega
  exact Fin.ext (congrArg Fin.val (hinj5 d ⟨i.1, hi⟩ ⟨j.1, hj⟩ hij))

/-- **Equality Witness 2** (`k = 5`): `pentangulation8` is a connected, `2`-vertex-connected,
topologically planar `5`-angulation on `8` vertices (`10` edges) whose girth is `4 < 5`, so
equality in `girthlocal` fails strictly (`∑ (g(e) - 2)/g(e) < 8 - 2 = 6`). -/
theorem pentangulation8_girthlocal_counterexample :
    IsKAngulation pentangulation8 5 ∧ pentangulation8.IsVertexConnected 2 ∧
      pentangulation8.IsTopologicallyPlanar ∧ pentangulation8.girth = 4 ∧
      ∑ e ∈ pentangulation8.edgeFinset,
          ((edgeGirth pentangulation8 e : ℝ) - 2) / (edgeGirth pentangulation8 e : ℝ) <
        (Fintype.card (Fin 8) : ℝ) - 2 := by
  have hka := pentangulation8_isKAngulation
  have h2 := hka.isVertexConnected_two; have hpl := hka.isTopologicallyPlanar
  let c4 : pentangulation8.Walk 0 0 :=
    Walk.cons (by decide : pentangulation8.Adj 0 1)
      (Walk.cons (by decide : pentangulation8.Adj 1 2)
        (Walk.cons (by decide : pentangulation8.Adj 2 5)
          (Walk.cons (by decide : pentangulation8.Adj 5 0) Walk.nil)))
  have hc4 : c4.IsCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    simp only [c4, Walk.edges_cons, Walk.edges_nil, Walk.support_cons, Walk.support_nil]
    refine ⟨by decide, by simp, by decide⟩
  have hg_le4 : pentangulation8.girth ≤ 4 := hc4.girth_le_length
  have hno3 : ∀ u v w : Fin 8,
      ¬ (pentangulation8.Adj u v ∧ pentangulation8.Adj v w ∧ pentangulation8.Adj w u) := by decide
  have hg_ge4 : 4 ≤ pentangulation8.girth := by
    obtain ⟨u, c, hc, hlen⟩ :=
      exists_girth_eq_length.mpr (fun h ↦ h _ hc4 : ¬ pentangulation8.IsAcyclic)
    have h3 := hc.three_le_length; by_contra hlt; have hc3 : c.length = 3 := by omega
    cases c with | nil => simp at hc3 | @cons _ x _ hux q =>
    cases q with | nil => simp at hc3 | @cons _ y _ hxy r =>
    cases r with | nil => simp at hc3 | @cons _ z _ hyz s =>
    cases s with | nil => exact hno3 u x y ⟨hux, hxy, hyz⟩ | cons _ _ => simp at hc3
  have hg4 : pentangulation8.girth = 4 := by omega
  have heg_le5 : ∀ e ∈ pentangulation8.edgeFinset, edgeGirth pentangulation8 e ≤ 5 :=
    fun e he ↦ hka.edgeGirth_le (pentangulation8.mem_edgeFinset.mp he)
  have h01_c4 : s(0, 1) ∈ c4.edges := by simp [c4]
  have heg_01 : edgeGirth pentangulation8 s(0, 1) ≤ 4 := by
    rw [edgeGirth_eq_sInf ⟨0, c4, hc4, h01_c4⟩]; exact Nat.sInf_le ⟨0, c4, hc4, h01_c4, rfl⟩
  have h01_mem : s(0, 1) ∈ pentangulation8.edgeFinset := by
    rw [pentangulation8.mem_edgeFinset]; decide
  have hterm_le : ∀ e ∈ pentangulation8.edgeFinset,
      ((edgeGirth pentangulation8 e : ℝ) - 2) / (edgeGirth pentangulation8 e : ℝ) ≤ 3 / 5 := by
    intro e he; have he2 := two_le_edgeGirth pentangulation8 e; have he5 := heg_le5 e he
    have hep : (0 : ℝ) < edgeGirth pentangulation8 e := by
      exact_mod_cast (by omega : 0 < edgeGirth pentangulation8 e)
    rw [show ((edgeGirth pentangulation8 e : ℝ) - 2) / (edgeGirth pentangulation8 e : ℝ) =
      1 - 2 / (edgeGirth pentangulation8 e : ℝ) from by field_simp [hep.ne']]
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hep
      (by exact_mod_cast he5 : (edgeGirth pentangulation8 e : ℝ) ≤ 5)]
  have h01_lt : ((edgeGirth pentangulation8 s(0, 1) : ℝ) - 2) /
      (edgeGirth pentangulation8 s(0, 1) : ℝ) < 3 / 5 := by
    have he2 := two_le_edgeGirth pentangulation8 s(0, 1)
    have hep : (0 : ℝ) < edgeGirth pentangulation8 s(0, 1) := by
      exact_mod_cast (by omega : 0 < edgeGirth pentangulation8 s(0, 1))
    rw [show ((edgeGirth pentangulation8 s(0, 1) : ℝ) - 2) /
      (edgeGirth pentangulation8 s(0, 1) : ℝ) =
      1 - 2 / (edgeGirth pentangulation8 s(0, 1) : ℝ) from by field_simp [hep.ne']]
    linarith [div_lt_div_of_pos_left (by norm_num : (0 : ℝ) < 2) hep
      (by exact_mod_cast (by omega : edgeGirth pentangulation8 s(0, 1) < 5) :
        (edgeGirth pentangulation8 s(0, 1) : ℝ) < 5)]
  have hsum_lt := Finset.sum_lt_sum hterm_le ⟨s(0, 1), h01_mem, h01_lt⟩
  have hcardE : pentangulation8.edgeFinset.card = 10 := by
    have hsub : pentangulation8.edgeFinset =
        {s(0, 1), s(1, 2), s(2, 3), s(3, 4), s(4, 0),
          s(0, 5), s(5, 2), s(1, 6), s(6, 7), s(7, 5)} := by
      ext e; rw [pentangulation8.mem_edgeFinset]
      induction e using Sym2.ind with | _ a b => revert a b; decide
    rw [hsub]; decide
  rw [Finset.sum_const, hcardE, nsmul_eq_mul] at hsum_lt
  refine ⟨hka, h2, hpl, hg4, ?_⟩
  have hcard8 : (Fintype.card (Fin 8) : ℝ) - 2 = 6 := by norm_num
  linarith

end SourceErrataWitnesses

end Papers.arxiv_2508_20946
