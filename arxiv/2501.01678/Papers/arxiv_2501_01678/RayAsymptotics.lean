/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengyu Li, Zhigang Wang, "Combinatorial
   Calabi flow for ideal circle pattern", arXiv:2501.01678v1, https://arxiv.org/abs/2501.01678,
   DOI: https://doi.org/10.1007/s12220-025-01993-7. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.DiscreteConformal.SurfaceCurvature

import Papers.arxiv_2501_01678.Preliminaries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Degenerating Ray Asymptotics for Ideal Circle Pattern Triangles and Surfaces

This module establishes the layer-cake decomposition and degenerating ray-limit estimates for
hyperbolic and Euclidean ideal circle-pattern triangles and subset curvature sums used in the
variational proof of Theorem A (Bobenko--Springborn in Shengyu Li and Zhigang Wang,
*Combinatorial Calabi flow for ideal circle pattern*, `arXiv:2501.01678v1`), under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2501_01678.layer_cake_decomp`: finite positive superlevel decomposition of a
  nonnegative nonzero vertex weight vector $c : V \to \mathbb{R}$.
* `Papers.arxiv_2501_01678.hyper_face_term_tendsto_zero`,
  `Papers.arxiv_2501_01678.euclid_face_term_tendsto_zero`: vanishing of per-face polytope
  defects along degenerating logarithmic conformal rays $t \mapsto u_0 - t c$.
* `Papers.arxiv_2501_01678.tendsto_sum_idealCurvatureU_ray`: convergence of subset curvature
  sums $\sum_{i \in A} K_i(u_0 - t c)$ to the Bobenko--Springborn boundary value
  $2\pi |A| - 2 \sum_{\partial e \cap A \neq \emptyset} \Theta(e)$ as $t \to +\infty$.

## Source correspondence

Read against `ideal-circle-pattern.tex` (`arXiv:2501.01678v1`):
* Section 1.2 (`Theorem A`, Eq. (1.2), Eq. (1.3)): asymptotic ray
  infrastructure for variational surjectivity of the curvature map `Th`.
-/

public section

namespace Papers.arxiv_2501_01678

open DiscreteConformal Filter Set
open scoped Topology

/-! ### 1. Layer-Cake Decomposition and Surface Face Decomposition -/

/-- Finite positive superlevel (layer-cake) decomposition of a nonnegative nonzero vertex weight
vector `c : V → ℝ` into strictly separated nonempty level sets. -/
lemma layer_cake_decomp {V : Type*} [Fintype V] (c : V → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hpos : ∃ i, 0 < c i) :
    ∃ L : List (ℝ × Finset V), L ≠ [] ∧
      (∀ p ∈ L, 0 < p.1 ∧ p.2.Nonempty ∧ (∀ i ∈ p.2, 0 < c i) ∧
        (∀ i ∈ p.2, ∀ j ∉ p.2, c j < c i)) ∧
      ∀ g : V → ℝ, ∑ i : V, g i * c i = (L.map fun p ↦ p.1 * ∑ i ∈ p.2, g i).sum := by
  classical
  have hz_of : ∀ (c : V → ℝ), (∀ i, 0 ≤ c i) →
      (Finset.univ.filter fun i : V ↦ (0 : ℝ) < c i) = ∅ → ∀ i, c i = 0 := fun c hc h i ↦
    le_antisymm (not_lt.mp fun hi ↦
      (Finset.notMem_empty i) (h ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)) (hc i)
  have main : ∀ (n : ℕ) (c : V → ℝ), (∀ i, 0 ≤ c i) →
      (Finset.univ.filter fun i : V ↦ (0 : ℝ) < c i).card ≤ n →
      ∃ L : List (ℝ × Finset V),
        (∀ p ∈ L, 0 < p.1 ∧ p.2.Nonempty ∧ (∀ i ∈ p.2, 0 < c i) ∧
          (∀ i ∈ p.2, ∀ j ∉ p.2, c j < c i)) ∧
        ∀ g : V → ℝ, ∑ i : V, g i * c i = (L.map fun p ↦ p.1 * ∑ i ∈ p.2, g i).sum := by
    intro n; induction n with
    | zero =>
      intro c hc hcard
      have hz := hz_of c hc (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard))
      exact ⟨[], fun _ hp ↦ (List.not_mem_nil hp).elim, fun g ↦ by simp [hz]⟩
    | succ n ih =>
      intro c hc hcard
      let A : Finset V := Finset.univ.filter (fun i : V ↦ (0 : ℝ) < c i)
      have hcardA : A.card ≤ n + 1 := hcard
      by_cases hA : A.Nonempty
      · let a : ℝ := A.inf' hA c
        obtain ⟨i₀, hi₀, ha_eq⟩ := Finset.exists_mem_eq_inf' hA c
        have ha_pos : 0 < a := by
          dsimp only [a]; rw [ha_eq]; exact (Finset.mem_filter.mp hi₀).2
        let c' : V → ℝ := fun i ↦ if i ∈ A then c i - a else 0
        have hc' : ∀ i, 0 ≤ c' i := fun i ↦ by
          dsimp only [c']; split_ifs with hi
          · exact sub_nonneg.mpr (Finset.inf'_le c hi)
          · exact le_rfl
        have hsub : Finset.univ.filter (fun i : V ↦ (0 : ℝ) < c' i) ⊆ A.erase i₀ := fun i hi ↦ by
          have hp := (Finset.mem_filter.mp hi).2
          have hiA : i ∈ A := by
            by_contra hnot; dsimp only [c'] at hp
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hp; exact lt_irrefl 0 hp
          refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, hiA⟩
          simp only [c', heq, hi₀, ↓reduceIte, a, ha_eq, sub_self] at hp; exact lt_irrefl 0 hp
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hi₀
        obtain ⟨L', hL', hsum'⟩ := ih c' hc' (by omega)
        have hz_nA : ∀ j ∉ A, c j = 0 := fun j hj ↦ le_antisymm
          (not_lt.mp fun hp ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp⟩)) (hc j)
        refine ⟨(a, A) :: L', fun p hp ↦ ?_, fun g ↦ ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp'
          · refine ⟨ha_pos, hA, fun i hi ↦ (Finset.mem_filter.mp hi).2, fun i hi j hj ↦ ?_⟩
            rw [hz_nA j hj]; exact (Finset.mem_filter.mp hi).2
          · obtain ⟨hp1, hp2, hp3, hp4⟩ := hL' p hp'
            have hpA : ∀ i ∈ p.2, i ∈ A := fun i hi ↦ by
              by_contra hnot; have h' := hp3 i hi; dsimp only [c'] at h'
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at h'; exact lt_irrefl 0 h'
            refine ⟨hp1, hp2, fun i hi ↦ (Finset.mem_filter.mp (hpA i hi)).2,
              fun i hi j hj ↦ ?_⟩
            have hci : c i = a + c' i := by simp [c', hpA i hi]
            by_cases hjA : j ∈ A
            · have hcj : c j = a + c' j := by simp [c', hjA]
              linarith [hp4 i hi j hj]
            · rw [hz_nA j hjA]; linarith [hp3 i hi]
        · rw [List.map_cons, List.sum_cons, ← hsum']
          have hdecomp : ∀ i : V, g i * c i = (if i ∈ A then g i * a else 0) + g i * c' i :=
            fun i ↦ by
              by_cases hi : i ∈ A
              · simp [c', hi]; ring
              · simp [c', hi, hz_nA i hi]
          simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.sum_filter,
            Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_mul, mul_comm _ a]
      · have hz := hz_of c hc (Finset.not_nonempty_iff_eq_empty.mp hA)
        exact ⟨[], fun _ hp ↦ (List.not_mem_nil hp).elim, fun g ↦ by simp [hz]⟩
  obtain ⟨L, hL, hsum⟩ := main (Finset.univ.filter (fun i : V ↦ (0 : ℝ) < c i)).card c hc le_rfl
  refine ⟨L, fun hnil ↦ ?_, hL, hsum⟩
  subst hnil
  have h0 := hsum (fun _ ↦ 1); simp only [one_mul, List.map_nil, List.sum_nil] at h0
  obtain ⟨i₀, hi₀⟩ := hpos
  linarith [lt_of_lt_of_le hi₀ (Finset.single_le_sum (fun i _ ↦ hc i) (Finset.mem_univ i₀))]

private lemma two_mul_sum_edges_meeting_eq_sum_faces {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ) (A : Finset V) :
    2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e =
      ∑ f ∈ T.faces.attach,
        ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.1) ∧ ∃ v ∈ e, v ∈ A), Θ e := by
  let E_A := T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A)
  have hleft : 2 * ∑ e ∈ E_A, Θ e =
      ∑ e ∈ E_A, ∑ _f ∈ T.faces.attach.filter (fun f ↦ ∀ v ∈ e, v ∈ f.1), Θ e := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e he ↦ ?_
    have hcard : (T.faces.attach.filter (fun f ↦ ∀ v ∈ e, v ∈ f.1)).card = 2 := by
      rw [← T.card_incidentFaces (Finset.mem_filter.mp he).1, TriangulatedSurface.incidentFaces_def]
      refine Finset.card_bij (fun f _ ↦ f.1)
        (fun f hf ↦ Finset.mem_filter.mpr ⟨f.2, (Finset.mem_filter.mp hf).2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) fun f hf ↦ ?_
      rcases Finset.mem_filter.mp hf with ⟨hfF, hsub⟩
      exact ⟨⟨f, hfF⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hsub⟩, rfl⟩
    rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hleft]; simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_; simp_rw [E_A, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ ↦ ?_; split_ifs <;> simp_all

private lemma sum_subset_curvature_eq_faces {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (ang : {f // f ∈ T.faces} → (V → ℝ) → Fin 3 → ℝ) (K : (V → ℝ) → V → ℝ)
    (hK : ∀ u i, K u i = 2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
      if faceVerts f.1 (T.face_card f.1 f.2) a = i then ang f u a else 0)
    (A : Finset V) (u : V → ℝ) :
    ∑ i ∈ A, K u i - (2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e) =
      ∑ f ∈ T.faces.attach,
        (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.1) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ a : Fin 3, if faceVerts f.1 (T.face_card f.1 f.2) a ∈ A then ang f u a else 0) := by
  have hcurv : ∑ i ∈ A, K u i = 2 * Real.pi * (A.card : ℝ) -
      ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
        if faceVerts f.1 (T.face_card f.1 f.2) a ∈ A then ang f u a else 0 := by
    simp_rw [hK, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm (A.card : ℝ)]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hite : ∀ i ∈ A, (if faceVerts f.1 (T.face_card f.1 f.2) a = i then ang f u a else 0) =
        if i = faceVerts f.1 (T.face_card f.1 f.2) a then ang f u a else 0 :=
      fun i _ ↦ by simp only [eq_comm]
    rw [Finset.sum_congr rfl hite, Finset.sum_ite_eq']
  rw [hcurv, two_mul_sum_edges_meeting_eq_sum_faces, Finset.sum_sub_distrib]; ring

private lemma filter_edges_in_face_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {f : Finset V} (hf : f ∈ T.faces) :
    let g := faceVerts f (T.face_card f hf)
    T.edges.filter (fun e ↦ ∀ v ∈ e, v ∈ f) = {s(g 1, g 2), s(g 0, g 2), s(g 0, g 1)} := by
  intro g
  have hm := fun a ↦ faceVerts_mem f (T.face_card f hf) a
  have hmem3 : ∀ x ∈ f, x = g 0 ∨ x = g 1 ∨ x = g 2 := fun x hx ↦ by
    rw [face_eq_triple_faceVerts f (T.face_card f hf)] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp hx))
  ext e; induction e using Sym2.ind with
  | _ x y =>
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨he, hsub⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hxy := T.ne_of_mem_edges he
      rcases hmem3 x (hsub x (Sym2.mem_mk_left x y)) with hx | hx | hx <;>
        rcases hmem3 y (hsub y (Sym2.mem_mk_right x y)) with hy | hy | hy <;>
        (rw [hx, hy] at hxy ⊢
         first | exact absurd rfl hxy | exact Or.inl rfl | exact Or.inl Sym2.eq_swap |
           exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inl Sym2.eq_swap) |
           exact Or.inr (Or.inr rfl) | exact Or.inr (Or.inr Sym2.eq_swap))
    · rcases h with heq | heq | heq <;> rw [heq]
      · exact ⟨T.edge_mem_of_face f hf (g 1) (hm 1) (g 2) (hm 2) (g.injective.ne (by decide)),
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hm _⟩
      · exact ⟨T.edge_mem_of_face f hf (g 0) (hm 0) (g 2) (hm 2) (g.injective.ne (by decide)),
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hm _⟩
      · exact ⟨T.edge_mem_of_face f hf (g 0) (hm 0) (g 1) (hm 1) (g.injective.ne (by decide)),
          fun v hv ↦ by rcases Sym2.mem_iff.mp hv with rfl | rfl <;> exact hm _⟩

private lemma face_edge_sums {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ)
    {f : Finset V} (hf : f ∈ T.faces) (A : Finset V) :
    let g := faceVerts f (T.face_card f hf)
    (triEdge g Θ 0 + triEdge g Θ 1 + triEdge g Θ 2 = Real.pi) ∧
    (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f) ∧ ∃ v ∈ e, v ∈ A), Θ e =
      (if g 1 ∈ A ∨ g 2 ∈ A then triEdge g Θ 0 else 0) +
      (if g 0 ∈ A ∨ g 2 ∈ A then triEdge g Θ 1 else 0) +
      (if g 0 ∈ A ∨ g 1 ∈ A then triEdge g Θ 2 else 0)) := by
  intro g
  have hn1 : s(g 1, g 2) ∉ ({s(g 0, g 2), s(g 0, g 1)} : Finset (Sym2 V)) := by
    simp [g.injective.eq_iff]
  have hn2 : s(g 0, g 2) ∉ ({s(g 0, g 1)} : Finset (Sym2 V)) := by
    simp [g.injective.eq_iff]
  have hsum := hΘ.2 f hf
  rw [filter_edges_in_face_eq T hf, Finset.sum_insert hn1, Finset.sum_insert hn2,
    Finset.sum_singleton] at hsum
  have ht0 : triEdge g Θ 0 = Θ s(g 1, g 2) := by simp [triEdge_apply]
  have ht1 : triEdge g Θ 1 = Θ s(g 0, g 2) := by simp [triEdge_apply, Sym2.eq_swap]
  have ht2 : triEdge g Θ 2 = Θ s(g 0, g 1) := by simp [triEdge_apply]
  refine ⟨by linarith, ?_⟩
  rw [← Finset.filter_filter, filter_edges_in_face_eq T hf, Finset.sum_filter,
    Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton]
  simp only [Sym2.mem_iff, exists_eq_or_imp, exists_eq_left, ht0, ht1, ht2]; ring

/-! ### 2. Single-Triangle Asymptotic Limits Along Rays -/

private lemma tendsto_sub_mul_atBot {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ a - t * b) atTop atBot :=
  Filter.tendsto_atBot.mpr fun B ↦ Filter.eventually_atTop.mpr
    ⟨(a - B) / b, fun _ ht ↦ by linarith [(div_le_iff₀ hb).mp ht]⟩

private lemma tendsto_exp_sub_mul_atTop {a b : ℝ} (hb : 0 < b) :
    Tendsto (fun t : ℝ ↦ Real.exp (a - t * b)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_sub_mul_atBot hb)

private lemma tendsto_zero_mul_abs_bdd {f g : ℝ → ℝ} (M : ℝ)
    (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ᶠ t in atTop, |g t| ≤ M) :
    Tendsto (fun t ↦ f t * g t) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hf.abs.mul_const M) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hg] with t hgt
  rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hgt (abs_nonneg _)

private lemma hyperVertexSinh_one_pos {t : ℝ} (ht : t < 0) : 0 < hyperVertexSinh 1 t :=
  hyperVertexSinh_pos (Or.inr rfl) fun _ ↦ ht

private lemma hyperVertexCosh_one_pos {t : ℝ} (ht : t < 0) : 0 < hyperVertexCosh 1 t :=
  hyperVertexCosh_pos (Or.inr rfl) fun _ ↦ ht

private lemma hyperVertexCosh_sq_sub_sinh_sq_one {t : ℝ} (ht : t < 0) :
    hyperVertexCosh 1 t ^ 2 - hyperVertexSinh 1 t ^ 2 = 1 := by
  simpa using hyperVertexCosh_sq_sub_mul_sinh_sq (t := t) (Or.inr rfl)
    (one_sub_mul_exp_two_pos (t := t) (Or.inr rfl) fun _ ↦ ht).ne'

private lemma tendsto_hyperVertexCosh_one_ray {u₀ c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ hyperVertexCosh 1 (u₀ - t * c)) atTop (𝓝 1) := by
  have he : Tendsto (fun t : ℝ ↦ Real.exp (2 * (u₀ - t * c))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot zero_lt_two (tendsto_sub_mul_atBot hc))
  simp_rw [hyperVertexCosh_one]
  simpa only [Pi.div_def, add_zero, sub_zero, div_one] using
    (tendsto_const_nhds (x := (1 : ℝ)).add he).div
      (tendsto_const_nhds (x := (1 : ℝ)).sub he) (by norm_num)

private lemma tendsto_hyperVertexSinh_one_ray {u₀ c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ hyperVertexSinh 1 (u₀ - t * c)) atTop (𝓝 0) := by
  have he1 := tendsto_exp_sub_mul_atTop (a := u₀) hc
  have he2 : Tendsto (fun t : ℝ ↦ Real.exp (2 * (u₀ - t * c))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot zero_lt_two (tendsto_sub_mul_atBot hc))
  simp_rw [hyperVertexSinh_one]
  simpa only [Pi.div_def, mul_zero, sub_zero, zero_div] using
    (tendsto_const_nhds (x := (2 : ℝ)).mul he1).div
      (tendsto_const_nhds (x := (1 : ℝ)).sub he2) (by norm_num)

private lemma hyperVertexCosh_one_le_of_le {u u₀ : ℝ} (hu : u ≤ u₀) (hu₀ : u₀ < 0) :
    hyperVertexCosh 1 u ≤ (2 : ℝ) / (1 - Real.exp (2 * u₀)) := by
  rw [hyperVertexCosh_one]
  exact div_le_div₀ (by norm_num)
    (by linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * u < 0)])
    (by linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * u₀ < 0)])
    (by linarith [Real.exp_le_exp.mpr (by linarith : 2 * u ≤ 2 * u₀)])

private lemma tendsto_hyperVertexSinh_div_ray {u₀₁ u₀₂ c₁ c₂ : ℝ} (hu₀₁ : u₀₁ < 0) (hu₀₂ : u₀₂ < 0)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlt : c₂ < c₁) :
    Tendsto (fun t : ℝ ↦
      hyperVertexSinh 1 (u₀₁ - t * c₁) / hyperVertexSinh 1 (u₀₂ - t * c₂)) atTop (𝓝 0) := by
  have hden₁ : 0 < 1 - Real.exp (2 * u₀₁) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith : 2 * u₀₁ < 0)]
  have hupp : Tendsto (fun t : ℝ ↦
      (1 / (1 - Real.exp (2 * u₀₁))) * Real.exp ((u₀₁ - u₀₂) - t * (c₁ - c₂))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_sub_mul_atTop (a := u₀₁ - u₀₂) (sub_pos.mpr hlt)).const_mul
      (1 / (1 - Real.exp (2 * u₀₁)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupp
    (eventually_atTop.mpr ⟨0, fun t ht ↦ div_nonneg
      (hyperVertexSinh_one_pos (by nlinarith)).le (hyperVertexSinh_one_pos (by nlinarith)).le⟩)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  have h1 : 0 < 1 - Real.exp (2 * (u₀₁ - t * c₁)) := by
    simpa using one_sub_mul_exp_two_pos (t := u₀₁ - t * c₁) (Or.inr rfl) fun _ ↦ by nlinarith
  have h2 : 0 < 1 - Real.exp (2 * (u₀₂ - t * c₂)) := by
    simpa using one_sub_mul_exp_two_pos (t := u₀₂ - t * c₂) (Or.inr rfl) fun _ ↦ by nlinarith
  have hquo : (1 - Real.exp (2 * (u₀₂ - t * c₂))) / (1 - Real.exp (2 * (u₀₁ - t * c₁))) ≤
      1 / (1 - Real.exp (2 * u₀₁)) :=
    div_le_div₀ zero_le_one (by linarith [Real.exp_pos (2 * (u₀₂ - t * c₂))]) hden₁
      (by linarith [Real.exp_le_exp.mpr (by nlinarith : 2 * (u₀₁ - t * c₁) ≤ 2 * u₀₁)])
  rw [hyperVertexSinh_one, hyperVertexSinh_one, show
    2 * Real.exp (u₀₁ - t * c₁) / (1 - Real.exp (2 * (u₀₁ - t * c₁))) /
      (2 * Real.exp (u₀₂ - t * c₂) / (1 - Real.exp (2 * (u₀₂ - t * c₂)))) =
      ((1 - Real.exp (2 * (u₀₂ - t * c₂))) / (1 - Real.exp (2 * (u₀₁ - t * c₁)))) *
        Real.exp ((u₀₁ - u₀₂) - t * (c₁ - c₂)) by
    rw [show Real.exp ((u₀₁ - u₀₂) - t * (c₁ - c₂)) =
      Real.exp (u₀₁ - t * c₁) / Real.exp (u₀₂ - t * c₂) by rw [← Real.exp_sub]; congr 1; ring]
    field_simp [h1.ne', h2.ne']]
  exact mul_le_mul_of_nonneg_right hquo (Real.exp_pos _).le

private lemma tendsto_hyperVertexSinh_div_mul_cosh_ray {u₀₁ u₀₂ c₁ c₂ : ℝ}
    (hu₀₁ : u₀₁ < 0) (hu₀₂ : u₀₂ < 0) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hlt : c₂ < c₁) :
    Tendsto (fun t : ℝ ↦
      (hyperVertexSinh 1 (u₀₁ - t * c₁) / hyperVertexSinh 1 (u₀₂ - t * c₂)) *
        hyperVertexCosh 1 (u₀₂ - t * c₂)) atTop (𝓝 0) := by
  refine tendsto_zero_mul_abs_bdd (2 / (1 - Real.exp (2 * u₀₂)))
    (tendsto_hyperVertexSinh_div_ray hu₀₁ hu₀₂ hc₁ hc₂ hlt)
    (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  rw [abs_of_pos (hyperVertexCosh_one_pos (by nlinarith))]
  exact hyperVertexCosh_one_le_of_le (by nlinarith) hu₀₂

private lemma tendsto_coshEdge_sq_sub_one_div_sinh_sq {u₀₁ u₀₂ c₁ c₂ η : ℝ}
    (hu₀₁ : u₀₁ < 0) (hu₀₂ : u₀₂ < 0) (hc₁ : 0 < c₁) (hc₂ : 0 ≤ c₂) (hlt : c₂ < c₁) :
    Tendsto (fun t : ℝ ↦
      ((hyperVertexCosh 1 (u₀₁ - t * c₁) * hyperVertexCosh 1 (u₀₂ - t * c₂) +
        η * hyperVertexSinh 1 (u₀₁ - t * c₁) * hyperVertexSinh 1 (u₀₂ - t * c₂)) ^ 2 - 1) /
        hyperVertexSinh 1 (u₀₂ - t * c₂) ^ 2) atTop (𝓝 1) := by
  have hev : ∀ᶠ t in atTop,
      (hyperVertexSinh 1 (u₀₁ - t * c₁) / hyperVertexSinh 1 (u₀₂ - t * c₂)) ^ 2 +
        hyperVertexCosh 1 (u₀₁ - t * c₁) ^ 2 +
        2 * η * hyperVertexCosh 1 (u₀₁ - t * c₁) *
          ((hyperVertexSinh 1 (u₀₁ - t * c₁) / hyperVertexSinh 1 (u₀₂ - t * c₂)) *
            hyperVertexCosh 1 (u₀₂ - t * c₂)) +
        η ^ 2 * hyperVertexSinh 1 (u₀₁ - t * c₁) ^ 2 =
      ((hyperVertexCosh 1 (u₀₁ - t * c₁) * hyperVertexCosh 1 (u₀₂ - t * c₂) +
        η * hyperVertexSinh 1 (u₀₁ - t * c₁) * hyperVertexSinh 1 (u₀₂ - t * c₂)) ^ 2 - 1) /
        hyperVertexSinh 1 (u₀₂ - t * c₂) ^ 2 := by
    refine eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩
    have hY2_ne := (hyperVertexSinh_one_pos (by nlinarith : u₀₂ - t * c₂ < 0)).ne'
    have hsq1 := hyperVertexCosh_sq_sub_sinh_sq_one (by nlinarith : u₀₁ - t * c₁ < 0)
    have hsq2 := hyperVertexCosh_sq_sub_sinh_sq_one (by nlinarith : u₀₂ - t * c₂ < 0)
    have hnum : (hyperVertexCosh 1 (u₀₁ - t * c₁) * hyperVertexCosh 1 (u₀₂ - t * c₂) +
        η * hyperVertexSinh 1 (u₀₁ - t * c₁) * hyperVertexSinh 1 (u₀₂ - t * c₂)) ^ 2 - 1 =
        hyperVertexSinh 1 (u₀₁ - t * c₁) ^ 2 +
        (hyperVertexCosh 1 (u₀₁ - t * c₁) ^ 2 + η ^ 2 * hyperVertexSinh 1 (u₀₁ - t * c₁) ^ 2) *
          hyperVertexSinh 1 (u₀₂ - t * c₂) ^ 2 +
        2 * η * hyperVertexCosh 1 (u₀₁ - t * c₁) * hyperVertexCosh 1 (u₀₂ - t * c₂) *
          hyperVertexSinh 1 (u₀₁ - t * c₁) * hyperVertexSinh 1 (u₀₂ - t * c₂) := by
      linear_combination (hyperVertexCosh 1 (u₀₁ - t * c₁) ^ 2) * hsq2 + hsq1
    rw [hnum]; field_simp [hY2_ne]; ring
  refine Tendsto.congr' hev ?_
  have hX1 := tendsto_hyperVertexCosh_one_ray (u₀ := u₀₁) hc₁
  have hY1 := tendsto_hyperVertexSinh_one_ray (u₀ := u₀₁) hc₁
  have hq := tendsto_hyperVertexSinh_div_ray hu₀₁ hu₀₂ hc₁.le hc₂ hlt
  have hqX := tendsto_hyperVertexSinh_div_mul_cosh_ray hu₀₁ hu₀₂ hc₁.le hc₂ hlt
  simpa using (((hq.pow 2).add (hX1.pow 2)).add ((hX1.const_mul (2 * η)).mul hqX)).add
    ((hY1.pow 2).const_mul (η ^ 2))

private lemma cos_hyperArea_eq {η u : Fin 3 → ℝ} (hu : IsHyperTriAdmissible (fun _ ↦ 1) η u) :
    Real.cos (hyperArea (fun _ ↦ 1) η u) =
      1 - hyperGramDet (fun _ ↦ 1) η u /
        ((1 + hyperCoshEdgeLen (fun _ ↦ 1) η u 0) *
          (1 + hyperCoshEdgeLen (fun _ ↦ 1) η u 1) *
          (1 + hyperCoshEdgeLen (fun _ ↦ 1) η u 2)) := by
  set c := hyperCoshEdgeLen (fun _ ↦ 1) η u
  set D := hyperGramDet (fun _ ↦ 1) η u
  set θ := hyperAngle (fun _ ↦ 1) η u
  set s0 := Real.sqrt (c 0 ^ 2 - 1); set s1 := Real.sqrt (c 1 ^ 2 - 1)
  set s2 := Real.sqrt (c 2 ^ 2 - 1)
  have hc0 := hu.2.1 0; have hc1 := hu.2.1 1; have hc2 := hu.2.1 2
  have hs0 : 0 < s0 := Real.sqrt_pos.mpr (by nlinarith)
  have hs1 : 0 < s1 := Real.sqrt_pos.mpr (by nlinarith)
  have hs2 : 0 < s2 := Real.sqrt_pos.mpr (by nlinarith)
  have hcos0 : Real.cos (θ 0) = (c 1 * c 2 - c 0) / (s1 * s2) := by
    simpa [θ, c, s1, s2, triNext_zero, triPrev_zero] using
      (hu.cos_hyperAngle 0).trans (hu.hyperCosAngle_eq_coshEdge 0)
  have hcos1 : Real.cos (θ 1) = (c 2 * c 0 - c 1) / (s2 * s0) := by
    simpa [θ, c, s2, s0, triNext_one, triPrev_one] using
      (hu.cos_hyperAngle 1).trans (hu.hyperCosAngle_eq_coshEdge 1)
  have hcos2 : Real.cos (θ 2) = (c 0 * c 1 - c 2) / (s0 * s1) := by
    simpa [θ, c, s0, s1, triNext_two, triPrev_two] using
      (hu.cos_hyperAngle 2).trans (hu.hyperCosAngle_eq_coshEdge 2)
  have hsin0 : Real.sin (θ 0) = Real.sqrt D / (s1 * s2) := by
    simpa [θ, c, D, s1, s2, triNext_zero, triPrev_zero] using hu.sin_hyperAngle 0
  have hsin1 : Real.sin (θ 1) = Real.sqrt D / (s2 * s0) := by
    simpa [θ, c, D, s2, s0, triNext_one, triPrev_one] using hu.sin_hyperAngle 1
  have hsin2 : Real.sin (θ 2) = Real.sqrt D / (s0 * s1) := by
    simpa [θ, c, D, s0, s1, triNext_two, triPrev_two] using hu.sin_hyperAngle 2
  rw [hyperArea_def, Fin.sum_univ_three, Real.cos_pi_sub, Real.cos_add, Real.cos_add,
    Real.sin_add, hcos0, hcos1, hcos2, hsin0, hsin1, hsin2]
  have hden2 : (1 + c 0) * (1 + c 1) * (1 + c 2) ≠ 0 := by positivity
  have hsq : s0 ^ 2 * s1 ^ 2 * s2 ^ 2 = (c 0 ^ 2 - 1) * (c 1 ^ 2 - 1) * (c 2 ^ 2 - 1) := by
    rw [Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
  have hsqD : Real.sqrt D ^ 2 = D := Real.sq_sqrt hu.hyperGramDet_pos.le
  have hnum : (-( (c 1 * c 2 - c 0) * (c 2 * c 0 - c 1) * (c 0 * c 1 - c 2) -
      ((c 1 * c 2 - c 0) + (c 2 * c 0 - c 1) + (c 0 * c 1 - c 2)) * D )) =
      ((c 0 ^ 2 - 1) * (c 1 ^ 2 - 1) * (c 2 ^ 2 - 1) -
        (c 0 - 1) * (c 1 - 1) * (c 2 - 1) * D) := by
    dsimp only [D, hyperGramDet_def, c]; ring
  have hr : -(((c 1 * c 2 - c 0) / (s1 * s2) * ((c 2 * c 0 - c 1) / (s2 * s0)) -
      Real.sqrt D / (s1 * s2) * (Real.sqrt D / (s2 * s0))) * ((c 0 * c 1 - c 2) / (s0 * s1)) -
      (Real.sqrt D / (s1 * s2) * ((c 2 * c 0 - c 1) / (s2 * s0)) +
        (c 1 * c 2 - c 0) / (s1 * s2) * (Real.sqrt D / (s2 * s0))) *
        (Real.sqrt D / (s0 * s1))) =
      -((c 1 * c 2 - c 0) * (c 2 * c 0 - c 1) * (c 0 * c 1 - c 2) -
        ((c 1 * c 2 - c 0) + (c 2 * c 0 - c 1) + (c 0 * c 1 - c 2)) * D) /
        (s0 ^ 2 * s1 ^ 2 * s2 ^ 2) := by
    field_simp [hs0.ne', hs1.ne', hs2.ne']
    rw [show Real.sqrt D ^ 2 = D from hsqD]; ring
  rw [hr, hnum, hsq, one_sub_div hden2]
  have hfac : (c 0 ^ 2 - 1) * (c 1 ^ 2 - 1) * (c 2 ^ 2 - 1) =
      ((c 0 - 1) * (c 1 - 1) * (c 2 - 1)) * ((1 + c 0) * (1 + c 1) * (1 + c 2)) := by ring
  have hfac_ne : (c 0 - 1) * (c 1 - 1) * (c 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)
  rw [hfac, show (c 0 - 1) * (c 1 - 1) * (c 2 - 1) * ((1 + c 0) * (1 + c 1) * (1 + c 2)) -
      (c 0 - 1) * (c 1 - 1) * (c 2 - 1) * D =
      ((c 0 - 1) * (c 1 - 1) * (c 2 - 1)) * ((1 + c 0) * (1 + c 1) * (1 + c 2) - D) by ring]
  exact mul_div_mul_left _ _ hfac_ne

private lemma hyper_tri_ray_adm {Θ u₀ c : Fin 3 → ℝ} (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : HyperTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hu₀ : ∀ a, u₀ a < 0) (hc : ∀ a, 0 ≤ c a) :
    ∀ t ≥ (0 : ℝ), (∀ a, u₀ a - t * c a < 0) ∧
      IsHyperTriAdmissible (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a) := by
  have hη : ∀ k, -1 < Real.cos (Θ k) ∧ Real.cos (Θ k) ≤ 1 := fun k ↦
    ⟨Real.cos_pi.symm.trans_lt (Real.strictAntiOn_cos ⟨(hΘ k).1.le, (hΘ k).2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (hΘ k).2), Real.cos_le_one (Θ k)⟩
  intro t ht
  have hneg : ∀ a, u₀ a - t * c a < 0 := fun a ↦ by nlinarith [hu₀ a, hc a]
  exact ⟨hneg, isHyperTriAdmissible_of_thurston hη hstruct hneg⟩

private lemma hyper_tri_ray_adm_of_coords {Θ u₀ c : Fin 3 → ℝ}
    (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : HyperTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hu₀ : ∀ a, u₀ a < 0) (hc0 : 0 ≤ c 0) (hc1 : 0 ≤ c 1) (hc2 : 0 ≤ c 2) :
    ∀ t ≥ (0 : ℝ), (∀ a, u₀ a - t * c a < 0) ∧
      IsHyperTriAdmissible (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a) :=
  hyper_tri_ray_adm hΘ hstruct hu₀ (fun a ↦ by fin_cases a <;> assumption)

private lemma hyperCoshEdgeLen_one_eq (η u : Fin 3 → ℝ) :
    hyperCoshEdgeLen (fun _ ↦ 1) η u 0 =
      hyperVertexCosh 1 (u 1) * hyperVertexCosh 1 (u 2) +
        η 0 * hyperVertexSinh 1 (u 1) * hyperVertexSinh 1 (u 2) ∧
    hyperCoshEdgeLen (fun _ ↦ 1) η u 1 =
      hyperVertexCosh 1 (u 0) * hyperVertexCosh 1 (u 2) +
        η 1 * hyperVertexSinh 1 (u 0) * hyperVertexSinh 1 (u 2) ∧
    hyperCoshEdgeLen (fun _ ↦ 1) η u 2 =
      hyperVertexCosh 1 (u 0) * hyperVertexCosh 1 (u 1) +
        η 2 * hyperVertexSinh 1 (u 0) * hyperVertexSinh 1 (u 1) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    simp [hyperCoshEdgeLen_def, triNext_zero, triPrev_zero,
      triNext_one, triPrev_one, triNext_two, triPrev_two]
  ring

private lemma hyperCoshEdgeLen_one_0 (η u : Fin 3 → ℝ) :
    hyperCoshEdgeLen (fun _ ↦ 1) η u 0 =
      hyperVertexCosh 1 (u 1) * hyperVertexCosh 1 (u 2) +
        η 0 * hyperVertexSinh 1 (u 1) * hyperVertexSinh 1 (u 2) :=
  (hyperCoshEdgeLen_one_eq η u).1

private lemma hyperCoshEdgeLen_one_1 (η u : Fin 3 → ℝ) :
    hyperCoshEdgeLen (fun _ ↦ 1) η u 1 =
      hyperVertexCosh 1 (u 0) * hyperVertexCosh 1 (u 2) +
        η 1 * hyperVertexSinh 1 (u 0) * hyperVertexSinh 1 (u 2) :=
  (hyperCoshEdgeLen_one_eq η u).2.1

private lemma hyperCoshEdgeLen_one_2 (η u : Fin 3 → ℝ) :
    hyperCoshEdgeLen (fun _ ↦ 1) η u 2 =
      hyperVertexCosh 1 (u 0) * hyperVertexCosh 1 (u 1) +
        η 2 * hyperVertexSinh 1 (u 0) * hyperVertexSinh 1 (u 1) :=
  (hyperCoshEdgeLen_one_eq η u).2.2

private lemma tendsto_hyperCosAngle_of_quot {η : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    {D₁ D₂ : ℝ → ℝ} {a : Fin 3} {L : ℝ}
    (hadm : ∀ t ≥ (0 : ℝ), IsHyperTriAdmissible (fun _ ↦ 1) η (u t))
    (hD₁ : ∀ t ≥ (0 : ℝ), 0 < D₁ t) (hD₂ : ∀ t ≥ (0 : ℝ), 0 < D₂ t)
    (hnum : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) (triNext a) *
        hyperCoshEdgeLen (fun _ ↦ 1) η (u t) (triPrev a) -
        hyperCoshEdgeLen (fun _ ↦ 1) η (u t) a) / (D₁ t * D₂ t)) atTop (𝓝 L))
    (hden₁ : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) (triNext a) ^ 2 - 1) / D₁ t ^ 2)
      atTop (𝓝 1))
    (hden₂ : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) (triPrev a) ^ 2 - 1) / D₂ t ^ 2)
      atTop (𝓝 1)) :
    Tendsto (fun t ↦ hyperCosAngle (fun _ ↦ 1) η (u t) a) atTop (𝓝 L) := by
  refine Tendsto.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    (by simpa only [Real.sqrt_one, mul_one, Pi.div_def, div_one] using
      hnum.div (hden₁.sqrt.mul hden₂.sqrt) (by positivity))
  have ha := hadm t ht
  dsimp only
  rw [ha.hyperCosAngle_eq_coshEdge a]
  set c₁ := hyperCoshEdgeLen (fun _ ↦ 1) η (u t) (triNext a)
  set c₂ := hyperCoshEdgeLen (fun _ ↦ 1) η (u t) (triPrev a)
  set c₀ := hyperCoshEdgeLen (fun _ ↦ 1) η (u t) a
  have h1 : 0 < c₁ ^ 2 - 1 := by nlinarith [ha.2.1 (triNext a)]
  have h2 : 0 < c₂ ^ 2 - 1 := by nlinarith [ha.2.1 (triPrev a)]
  rw [Real.sqrt_div h1.le, Real.sqrt_div h2.le,
    Real.sqrt_sq (hD₁ t ht).le, Real.sqrt_sq (hD₂ t ht).le]
  field_simp [(hD₁ t ht).ne', (hD₂ t ht).ne',
    (Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']

private lemma hyperArea_tendsto_zero {Θ u₀ c : Fin 3 → ℝ}
    (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : HyperTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hu₀ : ∀ a, u₀ a < 0) (hc0 : 0 < c 0) (hc1 : 0 < c 1) (hc2 : 0 ≤ c 2) :
    Tendsto (fun t : ℝ ↦
      hyperArea (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a)) atTop (𝓝 0) := by
  let η : Fin 3 → ℝ := fun k ↦ Real.cos (Θ k)
  let u : ℝ → Fin 3 → ℝ := fun t a ↦ u₀ a - t * c a
  have hadm := hyper_tri_ray_adm_of_coords hΘ hstruct hu₀ hc0.le hc1.le hc2
  let X₀ := fun t ↦ hyperVertexCosh 1 (u t 0); let X₁ := fun t ↦ hyperVertexCosh 1 (u t 1)
  let X₂ := fun t ↦ hyperVertexCosh 1 (u t 2); let Y₀ := fun t ↦ hyperVertexSinh 1 (u t 0)
  let Y₁ := fun t ↦ hyperVertexSinh 1 (u t 1); let Y₂ := fun t ↦ hyperVertexSinh 1 (u t 2)
  have hX0 := tendsto_hyperVertexCosh_one_ray (u₀ := u₀ 0) hc0
  have hX1 := tendsto_hyperVertexCosh_one_ray (u₀ := u₀ 1) hc1
  have hY0 := tendsto_hyperVertexSinh_one_ray (u₀ := u₀ 0) hc0
  have hY1 := tendsto_hyperVertexSinh_one_ray (u₀ := u₀ 1) hc1
  let M2 : ℝ := 2 / (1 - Real.exp (2 * u₀ 2))
  have hden2 : 0 < 1 - Real.exp (2 * u₀ 2) := by
    linarith [Real.exp_lt_one_iff.mpr (by linarith [hu₀ 2] : 2 * u₀ 2 < 0)]
  have hX2_bdd : ∀ᶠ t in atTop, |X₂ t| ≤ M2 := eventually_atTop.mpr ⟨0, fun t ht ↦ by
    rw [abs_of_pos (hyperVertexCosh_one_pos ((hadm t ht).1 2))]
    exact hyperVertexCosh_one_le_of_le (by nlinarith) (hu₀ 2)⟩
  have hY2_bdd : ∀ᶠ t in atTop, |Y₂ t| ≤ M2 := eventually_atTop.mpr ⟨0, fun t ht ↦ by
    rw [abs_of_pos (hyperVertexSinh_one_pos ((hadm t ht).1 2)), hyperVertexSinh_one]
    have hle : 2 * u t 2 ≤ 2 * u₀ 2 := by dsimp only [u]; nlinarith
    exact div_le_div₀ (by norm_num) (by linarith [Real.exp_lt_one_iff.mpr ((hadm t ht).1 2)])
      hden2 (by linarith [Real.exp_le_exp.mpr hle])⟩
  let cc₀ := fun t ↦ hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 0
  let cc₁ := fun t ↦ hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 1
  let cc₂ := fun t ↦ hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 2
  have hc2_lim : Tendsto cc₂ atTop (𝓝 1) := by
    rw [show cc₂ = fun t ↦ X₀ t * X₁ t + η 2 * (Y₀ t * Y₁ t) from
      funext fun t ↦ by dsimp only [cc₂]; rw [hyperCoshEdgeLen_one_2]; ring]
    simpa using (hX0.mul hX1).add ((hY0.mul hY1).const_mul (η 2))
  have hsub0 : Tendsto (fun t ↦ cc₀ t - X₂ t) atTop (𝓝 0) := by
    rw [show (fun t ↦ cc₀ t - X₂ t) = fun t ↦ (X₁ t - 1) * X₂ t + (η 0 * Y₁ t) * Y₂ t from
      funext fun t ↦ by dsimp only [cc₀]; rw [hyperCoshEdgeLen_one_0]; ring]
    simpa using (tendsto_zero_mul_abs_bdd M2 (by simpa using hX1.sub_const 1) hX2_bdd).add
      (tendsto_zero_mul_abs_bdd M2 (by simpa using hY1.const_mul (η 0)) hY2_bdd)
  have hsub1 : Tendsto (fun t ↦ cc₁ t - X₂ t) atTop (𝓝 0) := by
    rw [show (fun t ↦ cc₁ t - X₂ t) = fun t ↦ (X₀ t - 1) * X₂ t + (η 1 * Y₀ t) * Y₂ t from
      funext fun t ↦ by dsimp only [cc₁]; rw [hyperCoshEdgeLen_one_1]; ring]
    simpa using (tendsto_zero_mul_abs_bdd M2 (by simpa using hX0.sub_const 1) hX2_bdd).add
      (tendsto_zero_mul_abs_bdd M2 (by simpa using hY0.const_mul (η 1)) hY2_bdd)
  have bdd_of : ∀ f : ℝ → ℝ, Tendsto (fun t ↦ f t - X₂ t) atTop (𝓝 0) →
      ∀ᶠ t in atTop, |f t| ≤ M2 + 1 := fun f hf ↦ by
    filter_upwards [hf.eventually (Metric.ball_mem_nhds 0 zero_lt_one), hX2_bdd] with t hst hxt
    rw [Real.dist_eq, sub_zero] at hst
    have htri := abs_add_le (f t - X₂ t) (X₂ t)
    rw [sub_add_cancel] at htri
    linarith
  have hD : Tendsto (fun t ↦ hyperGramDet (fun _ ↦ 1) η (u t)) atTop (𝓝 0) := by
    rw [show (fun t ↦ hyperGramDet (fun _ ↦ 1) η (u t)) = fun t ↦
      (1 - cc₂ t ^ 2) + (2 * (cc₂ t - 1)) * (cc₀ t * cc₁ t) - (cc₀ t - cc₁ t) ^ 2 from
      funext fun t ↦ by dsimp only [hyperGramDet_def, cc₀, cc₁, cc₂]; ring]
    have h1 : Tendsto (fun t ↦ 1 - cc₂ t ^ 2) atTop (𝓝 0) := by
      simpa using (hc2_lim.pow 2).const_sub 1
    have h2 : Tendsto (fun t ↦ (2 * (cc₂ t - 1)) * (cc₀ t * cc₁ t)) atTop (𝓝 0) := by
      refine tendsto_zero_mul_abs_bdd ((M2 + 1) ^ 2)
        (by simpa using (hc2_lim.sub_const 1).const_mul 2) ?_
      filter_upwards [bdd_of cc₀ hsub0, bdd_of cc₁ hsub1] with t h0 h1'
      rw [abs_mul, sq]; exact mul_le_mul h0 h1' (abs_nonneg _) (by linarith [abs_nonneg (cc₀ t)])
    have h3 : Tendsto (fun t ↦ (cc₀ t - cc₁ t) ^ 2) atTop (𝓝 0) := by
      have hd := hsub0.sub hsub1; rw [sub_zero] at hd
      simpa using (hd.congr fun t ↦ by ring).pow 2
    simpa using (h1.add h2).sub h3
  have hcos : Tendsto (fun t ↦ Real.cos (hyperArea (fun _ ↦ 1) η (u t))) atTop (𝓝 1) := by
    have hQ : Tendsto (fun t ↦ hyperGramDet (fun _ ↦ 1) η (u t) /
        ((1 + cc₀ t) * (1 + cc₁ t) * (1 + cc₂ t))) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using hD.div_const 8)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ div_nonneg (hadm t ht).2.hyperGramDet_pos.le
          (by have := (hadm t ht).2.2.1; exact mul_nonneg (mul_nonneg (by linarith [this 0])
            (by linarith [this 1])) (by linarith [this 2]))⟩)
        (eventually_atTop.mpr ⟨0, fun t ht ↦ by
          have ha := (hadm t ht).2
          have h12 : (4 : ℝ) ≤ (1 + cc₀ t) * (1 + cc₁ t) := by nlinarith [ha.2.1 0, ha.2.1 1]
          exact div_le_div_of_nonneg_left ha.hyperGramDet_pos.le (by norm_num)
            (by nlinarith [ha.2.1 2])⟩)
    have h1Q : Tendsto (fun t ↦ 1 - hyperGramDet (fun _ ↦ 1) η (u t) /
        ((1 + cc₀ t) * (1 + cc₁ t) * (1 + cc₂ t))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hQ
    exact h1Q.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ (cos_hyperArea_eq (hadm t ht).2).symm⟩)
  have hlim := (Real.continuous_arccos.tendsto 1).comp hcos
  rw [Real.arccos_one] at hlim
  refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
  have ha := (hadm t ht).2
  refine Real.arccos_cos (hyperArea_pos ha).le ?_
  rw [hyperArea_def, Fin.sum_univ_three]
  linarith [hyperAngle_pos ha 0, hyperAngle_pos ha 1, hyperAngle_pos ha 2]

private lemma hyperAngle_tendsto_of_one {Θ u₀ c : Fin 3 → ℝ}
    (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : HyperTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hu₀ : ∀ a, u₀ a < 0) (hc0 : 0 < c 0) (hc1 : 0 ≤ c 1) (hc2 : 0 ≤ c 2)
    (hlt1 : c 1 < c 0) (hlt2 : c 2 < c 0) :
    Tendsto (fun t : ℝ ↦
      hyperAngle (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a) 0)
      atTop (𝓝 (Real.pi - Θ 0)) := by
  let η : Fin 3 → ℝ := fun k ↦ Real.cos (Θ k)
  let u : ℝ → Fin 3 → ℝ := fun t a ↦ u₀ a - t * c a
  have hadm := hyper_tri_ray_adm_of_coords hΘ hstruct hu₀ hc0.le hc1 hc2
  let X₀ := fun t ↦ hyperVertexCosh 1 (u t 0); let X₁ := fun t ↦ hyperVertexCosh 1 (u t 1)
  let X₂ := fun t ↦ hyperVertexCosh 1 (u t 2); let Y₀ := fun t ↦ hyperVertexSinh 1 (u t 0)
  let Y₁ := fun t ↦ hyperVertexSinh 1 (u t 1); let Y₂ := fun t ↦ hyperVertexSinh 1 (u t 2)
  have hden1 : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 1 ^ 2 - 1) / Y₂ t ^ 2) atTop (𝓝 1) := by
    simp_rw [hyperCoshEdgeLen_one_1]
    exact tendsto_coshEdge_sq_sub_one_div_sinh_sq (hu₀ 0) (hu₀ 2) hc0 hc2 hlt2
  have hden2 : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 2 ^ 2 - 1) / Y₁ t ^ 2) atTop (𝓝 1) := by
    simp_rw [hyperCoshEdgeLen_one_2]
    exact tendsto_coshEdge_sq_sub_one_div_sinh_sq (hu₀ 0) (hu₀ 1) hc0 hc1 hlt1
  have hnum : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 1 *
        hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 2 -
        hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 0) / (Y₁ t * Y₂ t)) atTop (𝓝 (-η 0)) := by
    have hX0 := tendsto_hyperVertexCosh_one_ray (u₀ := u₀ 0) hc0
    have hY0 := tendsto_hyperVertexSinh_one_ray (u₀ := u₀ 0) hc0
    have hq1 := tendsto_hyperVertexSinh_div_mul_cosh_ray (hu₀ 0) (hu₀ 1) hc0.le hc1 hlt1
    have hq2 := tendsto_hyperVertexSinh_div_mul_cosh_ray (hu₀ 0) (hu₀ 2) hc0.le hc2 hlt2
    have hlim : Tendsto (fun t ↦
        ((Y₀ t / Y₁ t) * X₁ t) * ((Y₀ t / Y₂ t) * X₂ t) +
          (η 1 * X₀ t) * ((Y₀ t / Y₁ t) * X₁ t) +
          (η 2 * X₀ t) * ((Y₀ t / Y₂ t) * X₂ t) +
          (η 1 * η 2) * Y₀ t ^ 2 - η 0) atTop (𝓝 (-η 0)) := by
      simpa [X₀, X₁, X₂, Y₀, Y₁, Y₂, u] using
        ((((hq1.mul hq2).add ((hX0.const_mul (η 1)).mul hq1)).add
          ((hX0.const_mul (η 2)).mul hq2)).add ((hY0.pow 2).const_mul (η 1 * η 2))).sub_const (η 0)
    refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    have hY1_ne := (hyperVertexSinh_one_pos ((hadm t ht).1 1)).ne'
    have hY2_ne := (hyperVertexSinh_one_pos ((hadm t ht).1 2)).ne'
    have hsq0 := hyperVertexCosh_sq_sub_sinh_sq_one ((hadm t ht).1 0)
    dsimp only []
    rw [hyperCoshEdgeLen_one_0, hyperCoshEdgeLen_one_1, hyperCoshEdgeLen_one_2]
    dsimp only [X₀, X₁, X₂, Y₀, Y₁, Y₂, u]
    field_simp [hY1_ne, hY2_ne]
    linear_combination -(hyperVertexCosh 1 (u₀ 1 - t * c 1) *
      hyperVertexCosh 1 (u₀ 2 - t * c 2)) * hsq0
  have hcos : Tendsto (fun t ↦ hyperCosAngle (fun _ ↦ 1) η (u t) 0) atTop (𝓝 (-η 0)) :=
    tendsto_hyperCosAngle_of_quot (fun t ht ↦ (hadm t ht).2)
      (fun t ht ↦ hyperVertexSinh_one_pos ((hadm t ht).1 2))
      (fun t ht ↦ hyperVertexSinh_one_pos ((hadm t ht).1 1))
      (by simpa only [triNext_zero, triPrev_zero] using
        hnum.congr fun t ↦ by rw [mul_comm (Y₁ t) (Y₂ t)])
      (by simpa only [triNext_zero] using hden1)
      (by simpa only [triPrev_zero] using hden2)
  have harccos : Real.arccos (-η 0) = Real.pi - Θ 0 := by
    rw [Real.arccos_neg, show η 0 = Real.cos (Θ 0) from rfl,
      Real.arccos_cos (hΘ 0).1.le (hΘ 0).2.le]
  simpa only [Function.comp_def, hyperAngle_def, harccos] using
    (Real.continuous_arccos.tendsto (-η 0)).comp hcos

private lemma hyperAngle_tendsto_zero_of_two {Θ u₀ c : Fin 3 → ℝ}
    (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : HyperTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hu₀ : ∀ a, u₀ a < 0) (hc0 : 0 < c 0) (hc1 : 0 < c 1) (hc2 : 0 ≤ c 2)
    (hlt0 : c 2 < c 0) (hlt1 : c 2 < c 1) :
    Tendsto (fun t : ℝ ↦
      hyperAngle (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a) 2)
      atTop (𝓝 0) := by
  let η : Fin 3 → ℝ := fun k ↦ Real.cos (Θ k)
  let u : ℝ → Fin 3 → ℝ := fun t a ↦ u₀ a - t * c a
  have hadm := hyper_tri_ray_adm_of_coords hΘ hstruct hu₀ hc0.le hc1.le hc2
  let X₀ := fun t ↦ hyperVertexCosh 1 (u t 0); let X₁ := fun t ↦ hyperVertexCosh 1 (u t 1)
  let X₂ := fun t ↦ hyperVertexCosh 1 (u t 2); let Y₀ := fun t ↦ hyperVertexSinh 1 (u t 0)
  let Y₁ := fun t ↦ hyperVertexSinh 1 (u t 1); let Y₂ := fun t ↦ hyperVertexSinh 1 (u t 2)
  have hden0 : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 0 ^ 2 - 1) / Y₂ t ^ 2) atTop (𝓝 1) := by
    simp_rw [hyperCoshEdgeLen_one_0]
    exact tendsto_coshEdge_sq_sub_one_div_sinh_sq (hu₀ 1) (hu₀ 2) hc1 hc2 hlt1
  have hden1 : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 1 ^ 2 - 1) / Y₂ t ^ 2) atTop (𝓝 1) := by
    simp_rw [hyperCoshEdgeLen_one_1]
    exact tendsto_coshEdge_sq_sub_one_div_sinh_sq (hu₀ 0) (hu₀ 2) hc0 hc2 hlt0
  have hnum : Tendsto (fun t ↦
      (hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 0 *
        hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 1 -
        hyperCoshEdgeLen (fun _ ↦ 1) η (u t) 2) / Y₂ t ^ 2) atTop (𝓝 1) := by
    have hX0 := tendsto_hyperVertexCosh_one_ray (u₀ := u₀ 0) hc0
    have hX1 := tendsto_hyperVertexCosh_one_ray (u₀ := u₀ 1) hc1
    have hY0 := tendsto_hyperVertexSinh_one_ray (u₀ := u₀ 0) hc0
    have hY1 := tendsto_hyperVertexSinh_one_ray (u₀ := u₀ 1) hc1
    have hq0 := tendsto_hyperVertexSinh_div_ray (hu₀ 0) (hu₀ 2) hc0.le hc2 hlt0
    have hq1 := tendsto_hyperVertexSinh_div_ray (hu₀ 1) (hu₀ 2) hc1.le hc2 hlt1
    have hq0X2 := tendsto_hyperVertexSinh_div_mul_cosh_ray (hu₀ 0) (hu₀ 2) hc0.le hc2 hlt0
    have hq1X2 := tendsto_hyperVertexSinh_div_mul_cosh_ray (hu₀ 1) (hu₀ 2) hc1.le hc2 hlt1
    have hlim : Tendsto (fun t ↦
        X₀ t * X₁ t + (η 1 * X₁ t) * ((Y₀ t / Y₂ t) * X₂ t) +
          (η 0 * X₀ t) * ((Y₁ t / Y₂ t) * X₂ t) +
          ((η 0 * η 1) * Y₀ t) * Y₁ t - (η 2 * (Y₀ t / Y₂ t)) * (Y₁ t / Y₂ t))
        atTop (𝓝 1) := by
      simpa [X₀, X₁, X₂, Y₀, Y₁, Y₂, u] using
        ((((hX0.mul hX1).add ((hX1.const_mul (η 1)).mul hq0X2)).add
          ((hX0.const_mul (η 0)).mul hq1X2)).add ((hY0.const_mul (η 0 * η 1)).mul hY1)).sub
          ((hq0.const_mul (η 2)).mul hq1)
    refine hlim.congr' (eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩)
    have hY2_ne := (hyperVertexSinh_one_pos ((hadm t ht).1 2)).ne'
    have hsq2 := hyperVertexCosh_sq_sub_sinh_sq_one ((hadm t ht).1 2)
    dsimp only []
    rw [hyperCoshEdgeLen_one_0, hyperCoshEdgeLen_one_1, hyperCoshEdgeLen_one_2]
    dsimp only [X₀, X₁, X₂, Y₀, Y₁, Y₂, u]
    have hpoly : (hyperVertexCosh 1 (u₀ 1 - t * c 1) * hyperVertexCosh 1 (u₀ 2 - t * c 2) +
        η 0 * hyperVertexSinh 1 (u₀ 1 - t * c 1) * hyperVertexSinh 1 (u₀ 2 - t * c 2)) *
        (hyperVertexCosh 1 (u₀ 0 - t * c 0) * hyperVertexCosh 1 (u₀ 2 - t * c 2) +
        η 1 * hyperVertexSinh 1 (u₀ 0 - t * c 0) * hyperVertexSinh 1 (u₀ 2 - t * c 2)) -
        (hyperVertexCosh 1 (u₀ 0 - t * c 0) * hyperVertexCosh 1 (u₀ 1 - t * c 1) +
        η 2 * hyperVertexSinh 1 (u₀ 0 - t * c 0) * hyperVertexSinh 1 (u₀ 1 - t * c 1)) =
        (hyperVertexCosh 1 (u₀ 0 - t * c 0) * hyperVertexCosh 1 (u₀ 1 - t * c 1) +
          η 0 * η 1 * hyperVertexSinh 1 (u₀ 0 - t * c 0) * hyperVertexSinh 1 (u₀ 1 - t * c 1)) *
          hyperVertexSinh 1 (u₀ 2 - t * c 2) ^ 2 +
        (η 1 * hyperVertexCosh 1 (u₀ 1 - t * c 1) * hyperVertexSinh 1 (u₀ 0 - t * c 0) +
          η 0 * hyperVertexCosh 1 (u₀ 0 - t * c 0) * hyperVertexSinh 1 (u₀ 1 - t * c 1)) *
          hyperVertexCosh 1 (u₀ 2 - t * c 2) * hyperVertexSinh 1 (u₀ 2 - t * c 2) -
        η 2 * hyperVertexSinh 1 (u₀ 0 - t * c 0) * hyperVertexSinh 1 (u₀ 1 - t * c 1) := by
      linear_combination (hyperVertexCosh 1 (u₀ 0 - t * c 0) *
        hyperVertexCosh 1 (u₀ 1 - t * c 1)) * hsq2
    rw [hpoly]; field_simp [hY2_ne]; ring
  have hcos : Tendsto (fun t ↦ hyperCosAngle (fun _ ↦ 1) η (u t) 2) atTop (𝓝 1) :=
    tendsto_hyperCosAngle_of_quot (fun t ht ↦ (hadm t ht).2)
      (fun t ht ↦ hyperVertexSinh_one_pos ((hadm t ht).1 2))
      (fun t ht ↦ hyperVertexSinh_one_pos ((hadm t ht).1 2))
      (by simpa only [triNext_two, triPrev_two] using
        hnum.congr fun t ↦ by rw [sq (Y₂ t)])
      (by simpa only [triNext_two] using hden0)
      (by simpa only [triPrev_two] using hden1)
  simpa only [Function.comp_def, hyperAngle_def, Real.arccos_one] using
    (Real.continuous_arccos.tendsto 1).comp hcos

private lemma tendsto_euclidEdgeLenSq_div_sq {u₀₁ u₀₂ c₁ c₂ η : ℝ} (hlt : c₂ < c₁) :
    Tendsto (fun t : ℝ ↦
      Real.sqrt ((Real.exp (u₀₁ - t * c₁) ^ 2 + Real.exp (u₀₂ - t * c₂) ^ 2 +
        2 * η * Real.exp (u₀₁ - t * c₁) * Real.exp (u₀₂ - t * c₂)) /
        Real.exp (u₀₂ - t * c₂) ^ 2)) atTop (𝓝 1) := by
  let q : ℝ → ℝ := fun t ↦ Real.exp ((u₀₁ - u₀₂) - t * (c₁ - c₂))
  have hq : Tendsto q atTop (𝓝 0) := tendsto_exp_sub_mul_atTop (sub_pos.mpr hlt)
  have heq : ∀ t : ℝ,
      (Real.exp (u₀₁ - t * c₁) ^ 2 + Real.exp (u₀₂ - t * c₂) ^ 2 +
        2 * η * Real.exp (u₀₁ - t * c₁) * Real.exp (u₀₂ - t * c₂)) /
        Real.exp (u₀₂ - t * c₂) ^ 2 = q t ^ 2 + 1 + 2 * η * q t := fun t ↦ by
    have hqeq : q t = Real.exp (u₀₁ - t * c₁) / Real.exp (u₀₂ - t * c₂) := by
      dsimp only [q]; rw [← Real.exp_sub]; congr 1; ring
    rw [hqeq]; field_simp [(Real.exp_pos (u₀₂ - t * c₂)).ne']
  simp_rw [heq]; simpa using (((hq.pow 2).add_const 1).add (hq.const_mul (2 * η))).sqrt

private lemma euclidAngle_tendsto_of_one {Θ u₀ c : Fin 3 → ℝ}
    (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : EuclidTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hlt1 : c 1 < c 0) (hlt2 : c 2 < c 0) :
    Tendsto (fun t : ℝ ↦
      euclidAngle (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a) 0)
      atTop (𝓝 (Real.pi - Θ 0)) := by
  let η : Fin 3 → ℝ := fun k ↦ Real.cos (Θ k)
  let u : ℝ → Fin 3 → ℝ := fun t a ↦ u₀ a - t * c a
  let r₀ := fun t ↦ Real.exp (u t 0); let r₁ := fun t ↦ Real.exp (u t 1)
  let r₂ := fun t ↦ Real.exp (u t 2)
  let s₀ := fun t ↦ euclidEdgeLenSq (fun _ ↦ 1) η (u t) 0
  let s₁ := fun t ↦ euclidEdgeLenSq (fun _ ↦ 1) η (u t) 1
  let s₂ := fun t ↦ euclidEdgeLenSq (fun _ ↦ 1) η (u t) 2
  have hs0 : ∀ t, s₀ t = r₁ t ^ 2 + r₂ t ^ 2 + 2 * η 0 * r₁ t * r₂ t := fun t ↦ by
    simpa [s₀, r₁, r₂] using euclidEdgeLenSq_eq_exp (fun _ ↦ 1) η (u t) 0
  have hs1 : ∀ t, s₁ t = r₀ t ^ 2 + r₂ t ^ 2 + 2 * η 1 * r₀ t * r₂ t := fun t ↦ by
    rw [show s₁ t = euclidEdgeLenSq (fun _ ↦ 1) η (u t) 1 from rfl, euclidEdgeLenSq_eq_exp,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    dsimp only [r₀, r₂]; ring
  have hs2 : ∀ t, s₂ t = r₀ t ^ 2 + r₁ t ^ 2 + 2 * η 2 * r₀ t * r₁ t := fun t ↦ by
    simpa [s₂, r₀, r₁] using euclidEdgeLenSq_eq_exp (fun _ ↦ 1) η (u t) 2
  have hden1 : Tendsto (fun t ↦ Real.sqrt (s₁ t / r₂ t ^ 2)) atTop (𝓝 1) := by
    simp_rw [hs1]; exact tendsto_euclidEdgeLenSq_div_sq hlt2
  have hden2 : Tendsto (fun t ↦ Real.sqrt (s₂ t / r₁ t ^ 2)) atTop (𝓝 1) := by
    simp_rw [hs2]; exact tendsto_euclidEdgeLenSq_div_sq hlt1
  let q₁ := fun t ↦ Real.exp ((u₀ 0 - u₀ 1) - t * (c 0 - c 1))
  let q₂ := fun t ↦ Real.exp ((u₀ 0 - u₀ 2) - t * (c 0 - c 2))
  have hq1 := tendsto_exp_sub_mul_atTop (a := u₀ 0 - u₀ 1) (sub_pos.mpr hlt1)
  have hq2 := tendsto_exp_sub_mul_atTop (a := u₀ 0 - u₀ 2) (sub_pos.mpr hlt2)
  have hnum : Tendsto (fun t ↦ (s₁ t + s₂ t - s₀ t) / (2 * r₁ t * r₂ t)) atTop (𝓝 (-η 0)) := by
    have hq1_e : ∀ t, q₁ t = r₀ t / r₁ t := fun t ↦ by
      dsimp only [q₁, r₀, r₁, u]; rw [← Real.exp_sub]; congr 1; ring
    have hq2_e : ∀ t, q₂ t = r₀ t / r₂ t := fun t ↦ by
      dsimp only [q₂, r₀, r₂, u]; rw [← Real.exp_sub]; congr 1; ring
    simp_rw [show ∀ t, (s₁ t + s₂ t - s₀ t) / (2 * r₁ t * r₂ t) =
        q₁ t * q₂ t + η 1 * q₁ t + η 2 * q₂ t - η 0 from fun t ↦ by
      rw [hs0, hs1, hs2, hq1_e, hq2_e]; dsimp only [r₀, r₁, r₂, u]
      field_simp [(Real.exp_pos _).ne', (Real.exp_pos _).ne']; ring]
    simpa using (((hq1.mul hq2).add (hq1.const_mul (η 1))).add
      (hq2.const_mul (η 2))).sub_const (η 0)
  have hη : ∀ k, -1 < η k ∧ η k ≤ 1 := fun k ↦
    ⟨Real.cos_pi.symm.trans_lt (Real.strictAntiOn_cos ⟨(hΘ k).1.le, (hΘ k).2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (hΘ k).2), Real.cos_le_one (Θ k)⟩
  have heq : ∀ t, euclidAngle (fun _ ↦ 1) η (u t) 0 =
      Real.arccos (((s₁ t + s₂ t - s₀ t) / (2 * r₁ t * r₂ t)) /
        (Real.sqrt (s₁ t / r₂ t ^ 2) * Real.sqrt (s₂ t / r₁ t ^ 2))) := fun t ↦ by
    have hadm := isEuclidTriAdmissible_of_thurston hη hstruct (u t)
    have hr1 : 0 < r₁ t := Real.exp_pos _; have hr2 : 0 < r₂ t := Real.exp_pos _
    rw [euclidAngle_eq_arccos hadm 0, show (0 : Fin 3) + 1 = 1 from rfl,
      show (0 : Fin 3) + 2 = 2 from rfl, sq_euclidEdgeLen (hadm.1 1).le,
      sq_euclidEdgeLen (hadm.1 2).le, sq_euclidEdgeLen (hadm.1 0).le,
      euclidEdgeLen_def, euclidEdgeLen_def]
    dsimp only [s₀, s₁, s₂]; congr 1
    rw [Real.sqrt_div (hadm.1 1).le, Real.sqrt_div (hadm.1 2).le, Real.sqrt_sq hr2.le,
      Real.sqrt_sq hr1.le]
    dsimp only [r₁, r₂, u]
    field_simp [hr1.ne', hr2.ne', (Real.sqrt_pos.mpr (hadm.1 1)).ne',
      (Real.sqrt_pos.mpr (hadm.1 2)).ne']
  have harccos : Real.arccos (-η 0) = Real.pi - Θ 0 := by
    rw [Real.arccos_neg, show η 0 = Real.cos (Θ 0) from rfl,
      Real.arccos_cos (hΘ 0).1.le (hΘ 0).2.le]
  have hlim := (Real.continuous_arccos.tendsto (-η 0)).comp
    (by simpa only [Pi.div_def, mul_one, div_one] using hnum.div (hden1.mul hden2) (by norm_num))
  rw [harccos] at hlim; exact hlim.congr fun t ↦ (heq t).symm

private lemma euclidAngle_tendsto_of_two {Θ u₀ c : Fin 3 → ℝ}
    (hΘ : ∀ k, 0 < Θ k ∧ Θ k < Real.pi)
    (hstruct : EuclidTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)))
    (hlt0 : c 2 < c 0) (hlt1 : c 2 < c 1) :
    Tendsto (fun t : ℝ ↦
      euclidAngle (fun _ ↦ 1) (fun k ↦ Real.cos (Θ k)) (fun a ↦ u₀ a - t * c a) 2)
      atTop (𝓝 0) := by
  let η : Fin 3 → ℝ := fun k ↦ Real.cos (Θ k)
  let u : ℝ → Fin 3 → ℝ := fun t a ↦ u₀ a - t * c a
  let r₀ := fun t ↦ Real.exp (u t 0); let r₁ := fun t ↦ Real.exp (u t 1)
  let r₂ := fun t ↦ Real.exp (u t 2)
  let s₀ := fun t ↦ euclidEdgeLenSq (fun _ ↦ 1) η (u t) 0
  let s₁ := fun t ↦ euclidEdgeLenSq (fun _ ↦ 1) η (u t) 1
  let s₂ := fun t ↦ euclidEdgeLenSq (fun _ ↦ 1) η (u t) 2
  have hs0 : ∀ t, s₀ t = r₁ t ^ 2 + r₂ t ^ 2 + 2 * η 0 * r₁ t * r₂ t := fun t ↦ by
    simpa [s₀, r₁, r₂] using euclidEdgeLenSq_eq_exp (fun _ ↦ 1) η (u t) 0
  have hs1 : ∀ t, s₁ t = r₀ t ^ 2 + r₂ t ^ 2 + 2 * η 1 * r₀ t * r₂ t := fun t ↦ by
    rw [show s₁ t = euclidEdgeLenSq (fun _ ↦ 1) η (u t) 1 from rfl, euclidEdgeLenSq_eq_exp,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    dsimp only [r₀, r₂]; ring
  have hs2 : ∀ t, s₂ t = r₀ t ^ 2 + r₁ t ^ 2 + 2 * η 2 * r₀ t * r₁ t := fun t ↦ by
    simpa [s₂, r₀, r₁] using euclidEdgeLenSq_eq_exp (fun _ ↦ 1) η (u t) 2
  have hden0 : Tendsto (fun t ↦ Real.sqrt (s₀ t / r₂ t ^ 2)) atTop (𝓝 1) := by
    simp_rw [hs0]; exact tendsto_euclidEdgeLenSq_div_sq hlt1
  have hden1 : Tendsto (fun t ↦ Real.sqrt (s₁ t / r₂ t ^ 2)) atTop (𝓝 1) := by
    simp_rw [hs1]; exact tendsto_euclidEdgeLenSq_div_sq hlt0
  let q₀ := fun t ↦ Real.exp ((u₀ 0 - u₀ 2) - t * (c 0 - c 2))
  let q₁ := fun t ↦ Real.exp ((u₀ 1 - u₀ 2) - t * (c 1 - c 2))
  have hq0 := tendsto_exp_sub_mul_atTop (a := u₀ 0 - u₀ 2) (sub_pos.mpr hlt0)
  have hq1 := tendsto_exp_sub_mul_atTop (a := u₀ 1 - u₀ 2) (sub_pos.mpr hlt1)
  have hnum : Tendsto (fun t ↦ (s₀ t + s₁ t - s₂ t) / (2 * r₂ t ^ 2)) atTop (𝓝 1) := by
    have hq0_e : ∀ t, q₀ t = r₀ t / r₂ t := fun t ↦ by
      dsimp only [q₀, r₀, r₂, u]; rw [← Real.exp_sub]; congr 1; ring
    have hq1_e : ∀ t, q₁ t = r₁ t / r₂ t := fun t ↦ by
      dsimp only [q₁, r₁, r₂, u]; rw [← Real.exp_sub]; congr 1; ring
    simp_rw [show ∀ t, (s₀ t + s₁ t - s₂ t) / (2 * r₂ t ^ 2) =
        1 + η 0 * q₁ t + η 1 * q₀ t - η 2 * q₀ t * q₁ t from fun t ↦ by
      rw [hs0, hs1, hs2, hq0_e, hq1_e]; dsimp only [r₀, r₁, r₂, u]
      field_simp [(Real.exp_pos _).ne']; ring]
    simpa using (((hq1.const_mul (η 0)).const_add 1).add (hq0.const_mul (η 1))).sub
      ((hq0.const_mul (η 2)).mul hq1)
  have hη : ∀ k, -1 < η k ∧ η k ≤ 1 := fun k ↦
    ⟨Real.cos_pi.symm.trans_lt (Real.strictAntiOn_cos ⟨(hΘ k).1.le, (hΘ k).2.le⟩
      ⟨Real.pi_pos.le, le_rfl⟩ (hΘ k).2), Real.cos_le_one (Θ k)⟩
  have heq : ∀ t, euclidAngle (fun _ ↦ 1) η (u t) 2 =
      Real.arccos (((s₀ t + s₁ t - s₂ t) / (2 * r₂ t ^ 2)) /
        (Real.sqrt (s₀ t / r₂ t ^ 2) * Real.sqrt (s₁ t / r₂ t ^ 2))) := fun t ↦ by
    have hadm := isEuclidTriAdmissible_of_thurston hη hstruct (u t)
    have hr2 : 0 < r₂ t := Real.exp_pos _
    rw [euclidAngle_eq_arccos hadm 2, show (2 : Fin 3) + 1 = 0 from rfl,
      show (2 : Fin 3) + 2 = 1 from rfl, sq_euclidEdgeLen (hadm.1 0).le,
      sq_euclidEdgeLen (hadm.1 1).le, sq_euclidEdgeLen (hadm.1 2).le,
      euclidEdgeLen_def, euclidEdgeLen_def]
    dsimp only [s₀, s₁, s₂]; congr 1
    rw [Real.sqrt_div (hadm.1 0).le, Real.sqrt_div (hadm.1 1).le, Real.sqrt_sq hr2.le]
    dsimp only [r₂, u]
    field_simp [hr2.ne', (Real.sqrt_pos.mpr (hadm.1 0)).ne',
      (Real.sqrt_pos.mpr (hadm.1 1)).ne']
  have hlim := (Real.continuous_arccos.tendsto 1).comp
    (by simpa only [Pi.div_def, mul_one, div_one] using hnum.div (hden0.mul hden1) (by norm_num))
  rw [Real.arccos_one] at hlim; exact hlim.congr fun t ↦ (heq t).symm

/-! ### 3. Face and Subset Curvature Ray Limits -/

private lemma face_cases_tendsto_zero {V : Type*} [DecidableEq V] {g : Fin 3 ↪ V} {A : Finset V}
    {θ : Fin 3 → ℝ} {ang : ℝ → Fin 3 → ℝ} {area : ℝ → ℝ}
    (hΘsum : θ 0 + θ 1 + θ 2 = Real.pi)
    (harea : ∀ t, area t = Real.pi - (ang t 0 + ang t 1 + ang t 2))
    (hall : g 0 ∈ A → g 1 ∈ A → g 2 ∈ A → Tendsto area atTop (𝓝 0))
    (hone : ∀ a : Fin 3, g a ∈ A → (∀ b, b ≠ a → g b ∉ A) →
      Tendsto (fun t ↦ (Real.pi - θ a) - ang t a) atTop (𝓝 0))
    (htwo : ∀ b : Fin 3, g b ∉ A → (∀ a, a ≠ b → g a ∈ A) →
      Tendsto (fun t ↦ ang t b + area t) atTop (𝓝 0)) :
    Tendsto (fun t ↦
      ((if g 1 ∈ A ∨ g 2 ∈ A then θ 0 else 0) + (if g 0 ∈ A ∨ g 2 ∈ A then θ 1 else 0) +
        (if g 0 ∈ A ∨ g 1 ∈ A then θ 2 else 0)) -
      ((if g 0 ∈ A then ang t 0 else 0) + (if g 1 ∈ A then ang t 1 else 0) +
        (if g 2 ∈ A then ang t 2 else 0))) atTop (𝓝 0) := by
  by_cases h0 : g 0 ∈ A <;> by_cases h1 : g 1 ∈ A <;> by_cases h2 : g 2 ∈ A
  · simp only [h0, h1, h2, true_or, ↓reduceIte]
    exact (hall h0 h1 h2).congr fun t ↦ by rw [harea t, ← hΘsum]
  · simp only [h0, h1, h2, true_or, or_false, ↓reduceIte, add_zero]
    exact (htwo 2 h2 fun a _ ↦ by fin_cases a <;> tauto).congr fun t ↦ by
      rw [harea t, ← hΘsum]; ring
  · simp only [h0, h1, h2, true_or, or_true, ↓reduceIte, add_zero]
    exact (htwo 1 h1 fun a _ ↦ by fin_cases a <;> tauto).congr fun t ↦ by
      rw [harea t, ← hΘsum]; ring
  · simp only [h0, h1, h2, or_false, ↓reduceIte, add_zero]
    exact (hone 0 h0 fun b _ ↦ by fin_cases b <;> tauto).congr fun t ↦ by rw [← hΘsum]; ring
  · simp only [h0, h1, h2, or_true, ↓reduceIte, zero_add]
    exact (htwo 0 h0 fun a _ ↦ by fin_cases a <;> tauto).congr fun t ↦ by
      rw [harea t, ← hΘsum]; ring
  · simp only [h0, h1, h2, false_or, or_false, ↓reduceIte, zero_add, add_zero]
    exact (hone 1 h1 fun b _ ↦ by fin_cases b <;> tauto).congr fun t ↦ by rw [← hΘsum]; ring
  · simp only [h0, h1, h2, false_or, or_true, ↓reduceIte, zero_add]
    exact (hone 2 h2 fun b _ ↦ by fin_cases b <;> tauto).congr fun t ↦ by rw [← hΘsum]; ring
  · simp only [h0, h1, h2, or_self, ↓reduceIte, add_zero, sub_zero]; exact tendsto_const_nhds

private lemma face_perm_cos {V : Type*} (g : Fin 3 ↪ V) (Θ : Sym2 V → ℝ)
    (σ : Equiv.Perm (Fin 3)) :
    (fun k ↦ Real.cos ((triEdge g Θ ∘ σ) k)) = triEdge g (fun e ↦ Real.cos (Θ e)) ∘ σ := by
  ext k; simp [triEdge_apply]

private lemma face_perm_ray {V : Type*} (g : Fin 3 ↪ V) (u₀ c : V → ℝ)
    (σ : Equiv.Perm (Fin 3)) (t : ℝ) :
    (fun k ↦ (triVert g u₀ ∘ σ) k - t * (triVert g c ∘ σ) k) =
      triVert g (fun v ↦ u₀ v - t * c v) ∘ σ := by
  ext k; simp [triVert_apply]

/-- Vanishing of a single face's hyperbolic polytope defect along a degenerating conformal ray
$t \mapsto u_0 - t c$ with strictly separated weights across $A$. -/
lemma hyper_face_term_tendsto_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ)
    (f : {f // f ∈ T.faces}) (A : Finset V) {u₀ c : V → ℝ} (hu₀ : u₀ ∈ hyperSurfaceUDom V)
    (hc_nn : ∀ i, 0 ≤ c i) (hc_pos : ∀ i ∈ A, 0 < c i)
    (hc_sep : ∀ i ∈ A, ∀ j ∉ A, c j < c i) :
    Tendsto (fun t : ℝ ↦
      ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.1) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        ∑ a : Fin 3, if faceVerts f.1 (T.face_card f.1 f.2) a ∈ A then
          hyperAngle (fun _ ↦ 1) (triEdge (faceVerts f.1 (T.face_card f.1 f.2))
            (fun e ↦ Real.cos (Θ e))) (triVert (faceVerts f.1 (T.face_card f.1 f.2))
              (fun v ↦ u₀ v - t * c v)) a
        else 0) atTop (𝓝 0) := by
  let g := faceVerts f.1 (T.face_card f.1 f.2)
  have hstruct := (idealAngleCond_isStructCond hΘ).hyperTriStructCond f.2 g (image_faceVerts f.1 _)
  have hΘf : ∀ k : Fin 3, 0 < triEdge g Θ k ∧ triEdge g Θ k < Real.pi := fun k ↦
    hΘ.1 _ (face_triEdge_mem_edges T f.2 k)
  obtain ⟨hΘsum, hEsum⟩ := face_edge_sums T hΘ f.2 A
  have hu₀f : ∀ a : Fin 3, triVert g u₀ a < 0 := fun a ↦ hu₀ (g a)
  let η : Fin 3 → ℝ := triEdge g (fun e ↦ Real.cos (Θ e))
  let ang : ℝ → Fin 3 → ℝ := fun t a ↦
    hyperAngle (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v)) a
  let area : ℝ → ℝ := fun t ↦ hyperArea (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v))
  have harea : ∀ t, area t = Real.pi - (ang t 0 + ang t 1 + ang t 2) := fun t ↦ by
    dsimp only [area, ang]; rw [hyperArea_def, Fin.sum_univ_three]
  have hone : ∀ a : Fin 3, g a ∈ A → (∀ b, b ≠ a → g b ∉ A) →
      Tendsto (fun t ↦ (Real.pi - triEdge g Θ a) - ang t a) atTop (𝓝 0) := fun a ha ho ↦ by
    let σ := Equiv.swap 0 a
    have h0 : σ 0 = a := Equiv.swap_apply_left 0 a
    have h1 : σ 1 ≠ a := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have h2 : σ 2 ≠ a := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have hlim := hyperAngle_tendsto_of_one (Θ := triEdge g Θ ∘ σ) (u₀ := triVert g u₀ ∘ σ)
      (c := triVert g c ∘ σ) (fun k ↦ hΘf (σ k))
      (by rw [face_perm_cos]; exact (hyperTriStructCond_perm σ).mpr hstruct)
      (fun k ↦ hu₀f (σ k)) (by simpa [triVert_apply, h0] using hc_pos (g a) ha)
      (hc_nn (g (σ 1))) (hc_nn (g (σ 2)))
      (by simpa [triVert_apply, h0] using hc_sep (g a) ha (g (σ 1)) (ho (σ 1) h1))
      (by simpa [triVert_apply, h0] using hc_sep (g a) ha (g (σ 2)) (ho (σ 2) h2))
    have hlim' : Tendsto (fun t ↦ ang t a) atTop (𝓝 (Real.pi - triEdge g Θ a)) := by
      have hc : Tendsto (fun t ↦ ang t a) atTop (𝓝 (Real.pi - (triEdge g Θ ∘ σ) 0)) :=
        hlim.congr fun t ↦ by
          rw [face_perm_cos, face_perm_ray]
          have hp := hyperAngle_perm σ (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v)) 0
          rw [h0] at hp; exact hp
      simpa [h0] using hc
    simpa using (tendsto_const_nhds (x := Real.pi - triEdge g Θ a)).sub hlim'
  have htwo : ∀ b : Fin 3, g b ∉ A → (∀ a, a ≠ b → g a ∈ A) →
      Tendsto (fun t ↦ ang t b + area t) atTop (𝓝 0) := fun b hb ho ↦ by
    let σ := Equiv.swap 2 b
    have h2 : σ 2 = b := Equiv.swap_apply_left 2 b
    have h0 : σ 0 ≠ b := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
    have h1 : σ 1 ≠ b := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
    have hst : HyperTriStructCond (fun _ ↦ 1) (fun k ↦ Real.cos ((triEdge g Θ ∘ σ) k)) := by
      rw [face_perm_cos]; exact (hyperTriStructCond_perm σ).mpr hstruct
    have ha := hyperAngle_tendsto_zero_of_two (Θ := triEdge g Θ ∘ σ) (u₀ := triVert g u₀ ∘ σ)
      (c := triVert g c ∘ σ) (fun k ↦ hΘf (σ k)) hst (fun k ↦ hu₀f (σ k))
      (hc_pos (g (σ 0)) (ho (σ 0) h0)) (hc_pos (g (σ 1)) (ho (σ 1) h1)) (hc_nn (g (σ 2)))
      (by simpa [triVert_apply, h2] using hc_sep (g (σ 0)) (ho (σ 0) h0) (g b) hb)
      (by simpa [triVert_apply, h2] using hc_sep (g (σ 1)) (ho (σ 1) h1) (g b) hb)
    have hr := hyperArea_tendsto_zero (Θ := triEdge g Θ ∘ σ) (u₀ := triVert g u₀ ∘ σ)
      (c := triVert g c ∘ σ) (fun k ↦ hΘf (σ k)) hst (fun k ↦ hu₀f (σ k))
      (hc_pos (g (σ 0)) (ho (σ 0) h0)) (hc_pos (g (σ 1)) (ho (σ 1) h1)) (hc_nn (g (σ 2)))
    simpa [add_zero] using (ha.add hr).congr fun t ↦ by
      rw [face_perm_cos, face_perm_ray]
      have hp := hyperAngle_perm σ (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v)) 2
      have ha' := hyperArea_perm σ (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v))
      rw [h2] at hp; exact congrArg₂ (· + ·) hp ha'
  rw [hEsum]; simp_rw [Fin.sum_univ_three]
  refine face_cases_tendsto_zero hΘsum harea (fun h0 h1 _ ↦ ?_) hone htwo
  have hl := hyperArea_tendsto_zero (c := triVert g c) hΘf hstruct hu₀f
    (hc_pos (g 0) h0) (hc_pos (g 1) h1) (hc_nn (g 2))
  exact hl.congr fun t ↦ by
    dsimp only [area, η]
    rw [show (fun k ↦ Real.cos (triEdge g Θ k)) = triEdge g (fun e ↦ Real.cos (Θ e)) by
      ext k; simp [triEdge_apply]]
    rw [show (fun a ↦ triVert g u₀ a - t * triVert g c a) =
      triVert g (fun v ↦ u₀ v - t * c v) by ext a; simp [triVert_apply]]

/-- Vanishing of a single face's Euclidean polytope defect along a degenerating conformal ray
$t \mapsto u_0 - t c$ with strictly separated weights across $A$. -/
lemma euclid_face_term_tendsto_zero {V : Type*} [Fintype V] [DecidableEq V]
    {T : TriangulatedSurface V} {Θ : Sym2 V → ℝ} (hΘ : IsIdealAngleCond T Θ)
    (f : {f // f ∈ T.faces}) (A : Finset V) (u₀ : V → ℝ) {c : V → ℝ}
    (hc_sep : ∀ i ∈ A, ∀ j ∉ A, c j < c i) :
    Tendsto (fun t : ℝ ↦
      ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.1) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        ∑ a : Fin 3, if faceVerts f.1 (T.face_card f.1 f.2) a ∈ A then
          euclidAngle (fun _ ↦ 1) (triEdge (faceVerts f.1 (T.face_card f.1 f.2))
            (fun e ↦ Real.cos (Θ e))) (triVert (faceVerts f.1 (T.face_card f.1 f.2))
              (fun v ↦ u₀ v - t * c v)) a
        else 0) atTop (𝓝 0) := by
  let g := faceVerts f.1 (T.face_card f.1 f.2)
  have hstruct := (idealAngleCond_isStructCond hΘ).euclidTriStructCond f.2 g (image_faceVerts f.1 _)
  have hη : ∀ k : Fin 3, -1 < triEdge g (fun e ↦ Real.cos (Θ e)) k ∧
      triEdge g (fun e ↦ Real.cos (Θ e)) k ≤ 1 := fun k ↦
    ⟨(idealAngleCond_cosine_bounds hΘ _ (face_triEdge_mem_edges T f.2 k)).1,
      (idealAngleCond_cosine_bounds hΘ _ (face_triEdge_mem_edges T f.2 k)).2.le⟩
  have hΘf : ∀ k : Fin 3, 0 < triEdge g Θ k ∧ triEdge g Θ k < Real.pi := fun k ↦
    hΘ.1 _ (face_triEdge_mem_edges T f.2 k)
  obtain ⟨hΘsum, hEsum⟩ := face_edge_sums T hΘ f.2 A
  let η : Fin 3 → ℝ := triEdge g (fun e ↦ Real.cos (Θ e))
  let ang : ℝ → Fin 3 → ℝ := fun t a ↦
    euclidAngle (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v)) a
  have harea : ∀ t, (0 : ℝ) = Real.pi - (ang t 0 + ang t 1 + ang t 2) := fun t ↦ by
    have hsum : ang t 0 + ang t 1 + ang t 2 = Real.pi := by
      simpa [Fin.sum_univ_three, ang] using
        euclidAngleSum_eq_pi (isEuclidTriAdmissible_of_thurston hη hstruct _)
    linarith
  have hone : ∀ a : Fin 3, g a ∈ A → (∀ b, b ≠ a → g b ∉ A) →
      Tendsto (fun t ↦ (Real.pi - triEdge g Θ a) - ang t a) atTop (𝓝 0) := fun a ha ho ↦ by
    let σ := Equiv.swap 0 a
    have h0 : σ 0 = a := Equiv.swap_apply_left 0 a
    have h1 : σ 1 ≠ a := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have h2 : σ 2 ≠ a := fun h ↦ absurd (σ.injective (h.trans h0.symm)) (by decide)
    have hlim := euclidAngle_tendsto_of_one (Θ := triEdge g Θ ∘ σ) (u₀ := triVert g u₀ ∘ σ)
      (c := triVert g c ∘ σ) (fun k ↦ hΘf (σ k))
      (by rw [face_perm_cos]; exact (euclidTriStructCond_comp_perm_iff _ _ σ).mpr hstruct)
      (by simpa [triVert_apply, h0] using hc_sep (g a) ha (g (σ 1)) (ho (σ 1) h1))
      (by simpa [triVert_apply, h0] using hc_sep (g a) ha (g (σ 2)) (ho (σ 2) h2))
    have hlim' : Tendsto (fun t ↦ ang t a) atTop (𝓝 (Real.pi - triEdge g Θ a)) := by
      have hc : Tendsto (fun t ↦ ang t a) atTop (𝓝 (Real.pi - (triEdge g Θ ∘ σ) 0)) :=
        hlim.congr fun t ↦ by
          rw [face_perm_cos, face_perm_ray]
          have hp := euclidAngle_comp_perm (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v)) σ 0
          rw [h0] at hp; exact hp
      simpa [h0] using hc
    simpa using (tendsto_const_nhds (x := Real.pi - triEdge g Θ a)).sub hlim'
  have htwo : ∀ b : Fin 3, g b ∉ A → (∀ a, a ≠ b → g a ∈ A) →
      Tendsto (fun t ↦ ang t b + (0 : ℝ)) atTop (𝓝 0) := fun b hb ho ↦ by
    let σ := Equiv.swap 2 b
    have h2 : σ 2 = b := Equiv.swap_apply_left 2 b
    have h0 : σ 0 ≠ b := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
    have h1 : σ 1 ≠ b := fun h ↦ absurd (σ.injective (h.trans h2.symm)) (by decide)
    have hlim := euclidAngle_tendsto_of_two (Θ := triEdge g Θ ∘ σ) (u₀ := triVert g u₀ ∘ σ)
      (c := triVert g c ∘ σ) (fun k ↦ hΘf (σ k))
      (by rw [face_perm_cos]; exact (euclidTriStructCond_comp_perm_iff _ _ σ).mpr hstruct)
      (by simpa [triVert_apply, h2] using hc_sep (g (σ 0)) (ho (σ 0) h0) (g b) hb)
      (by simpa [triVert_apply, h2] using hc_sep (g (σ 1)) (ho (σ 1) h1) (g b) hb)
    simpa only [add_zero] using hlim.congr fun t ↦ by
      rw [face_perm_cos, face_perm_ray]
      have hp := euclidAngle_comp_perm (fun _ ↦ 1) η (triVert g (fun v ↦ u₀ v - t * c v)) σ 2
      rw [h2] at hp; exact hp
  rw [hEsum]; simp_rw [Fin.sum_univ_three]
  exact face_cases_tendsto_zero hΘsum harea (fun _ _ _ ↦ tendsto_const_nhds) hone htwo

/-- Subset curvature ray limit: when each face defect vanishes as $t \to +\infty$, the subset
curvature sum $\sum_{i \in A} K_i(u_0 - t c)$ converges to
$2\pi |A| - 2 \sum_{\partial e \cap A \neq \emptyset} \Theta(e)$. -/
lemma tendsto_sum_idealCurvatureU_ray {V : Type*} [Fintype V] [DecidableEq V]
    (T : TriangulatedSurface V) (Θ : Sym2 V → ℝ)
    (ang : {f // f ∈ T.faces} → (V → ℝ) → Fin 3 → ℝ) (K : (V → ℝ) → V → ℝ)
    (hK : ∀ u i, K u i = 2 * Real.pi - ∑ f ∈ T.faces.attach, ∑ a : Fin 3,
      if faceVerts f.1 (T.face_card f.1 f.2) a = i then ang f u a else 0)
    (A : Finset V) (u₀ c : V → ℝ)
    (hface : ∀ f ∈ T.faces.attach, Tendsto (fun t : ℝ ↦
      ∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.1) ∧ ∃ v ∈ e, v ∈ A), Θ e -
        ∑ a : Fin 3, if faceVerts f.1 (T.face_card f.1 f.2) a ∈ A then
          ang f (fun v ↦ u₀ v - t * c v) a else 0) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦ ∑ i ∈ A, K (fun v ↦ u₀ v - t * c v) i) atTop
      (𝓝 (2 * Real.pi * (A.card : ℝ) -
        2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e)) := by
  have hzero : Tendsto (fun t : ℝ ↦
      ∑ f ∈ T.faces.attach,
        (∑ e ∈ T.edges.filter (fun e ↦ (∀ v ∈ e, v ∈ f.1) ∧ ∃ v ∈ e, v ∈ A), Θ e -
          ∑ a : Fin 3, if faceVerts f.1 (T.face_card f.1 f.2) a ∈ A then
            ang f (fun v ↦ u₀ v - t * c v) a else 0)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T.faces.attach hface
  have hsub : Tendsto (fun t : ℝ ↦
      ∑ i ∈ A, K (fun v ↦ u₀ v - t * c v) i -
        (2 * Real.pi * (A.card : ℝ) -
          2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e)) atTop (𝓝 0) := by
    simpa only [sum_subset_curvature_eq_faces T Θ ang K hK A _] using hzero
  simpa using hsub.add_const (2 * Real.pi * (A.card : ℝ) -
    2 * ∑ e ∈ T.edges.filter (fun e ↦ ∃ v ∈ e, v ∈ A), Θ e)

end Papers.arxiv_2501_01678
