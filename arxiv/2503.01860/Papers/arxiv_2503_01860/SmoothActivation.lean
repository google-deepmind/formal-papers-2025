module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinesha Peiris, Nadezda Sukhorukova,
   "Nonsmooth Optimisation and neural networks", arXiv:2503.01860,
   https://arxiv.org/abs/2503.01860. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Quasidifferential.Minimax
public import Papers.arxiv_2503_01860.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Inf-Stationarity for Smooth Activation Functions

Formalization of Section 5.2 (`Smooth activation function`, `Theorem 5.1`,
`main.tex:258-329`) of Peiris and Sukhorukova (`arXiv:2503.01860`), characterizing Demyanov–Rubinov
inf-stationarity of the single-piece uniform approximation loss `maxDeviation σ T f` for `C¹`
activation functions `σ : ℝ → ℝ`:

1. `Papers.arxiv_2503_01860.hasQuasidifferentialAt_maxDeviation_of_contDiff`: exact
   quasidifferential of `maxDeviation σ T f` at `W` via the Chebyshev envelope rule
   `Optimization.HasQuasidifferentialAt.compact_abs_max`.
2. `Papers.arxiv_2503_01860.isInfStationaryAt_maxDeviation_smooth_iff_zero_mem`: zero-in-hull
   inf-stationarity criterion (`Eq. (8)` / `Eq. (9)`).
3. `Papers.arxiv_2503_01860.isInfStationaryAt_maxDeviation_smooth_iff_exists_nonneg_weights`:
   nonnegative active-multiplier characterization (`Eq. (11)`).
4. `Papers.arxiv_2503_01860.thm_smooth`: convex-hull intersection characterization of
   inf-stationarity for `C¹` activations with positive derivative on active points (`Theorem
   5.1`, repaired from the paper's literal scaled-gradient hulls to unscaled augmented feature
   hulls), together with `thm_smooth_grad_sufficient` and
   `thm_smooth_grad_iff_of_const_deriv`.
5. `Papers.arxiv_2503_01860.thm_smooth_of_pos_maxDeviation`,
   `Papers.arxiv_2503_01860.thm_smooth_necessary_of_localMin`, and
   `Papers.arxiv_2503_01860.thm_smooth_necessary_of_localMin_of_pos`: strict-sign active set
   specialization under `0 < maxDeviation σ T f W` and necessary optimality conditions at local
   minimizers.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_01860

open Filter Set
open scoped BigOperators RealInnerProductSpace Topology

/-! ### Private Convex-Combination and Coordinate Helpers -/

private lemma finset_sum_apply_zero {ι : Type*} {d : ℕ} (s : Finset ι)
    (u : ι → EuclideanSpace ℝ (Fin (d + 1))) :
    (∑ i ∈ s, u i) 0 = ∑ i ∈ s, u i 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih => rw [Finset.sum_insert hat, Finset.sum_insert hat, PiLp.add_apply, ih]

private lemma exists_weights_of_mem_convexHull_image {N : ℕ} {E : Type*} [AddCommGroup E]
    [Module ℝ E] {s : Finset (Fin N)} {g : Fin N → E} {v : E}
    (hv : v ∈ convexHull ℝ (g '' (s : Set (Fin N)))) :
    ∃ θ : Fin N → ℝ, (∀ i ∈ s, 0 ≤ θ i) ∧ ∑ i ∈ s, θ i = 1 ∧ ∑ i ∈ s, θ i • g i = v := by
  classical
  rw [convexHull_eq_union] at hv
  simp only [Set.mem_iUnion, exists_prop] at hv
  obtain ⟨t, ht_sub, _, hut⟩ := hv
  rw [t.convexHull_eq, Set.mem_ofPred_eq] at hut
  obtain ⟨w, hw0, hw1, hcenter⟩ := hut
  have hsum_v : ∑ x ∈ t, w x • x = v := by
    rw [Finset.centerMass, hw1, inv_one, one_smul] at hcenter
    exact hcenter
  have hex_idx : ∀ x : t, ∃ i ∈ s, g i = x.1 := by
    rintro ⟨x, hx⟩
    simpa [Set.mem_image] using ht_sub hx
  choose idx hidx_mem hidx_eq using hex_idx
  refine ⟨fun i ↦ ∑ x ∈ t.attach.filter (fun x : t ↦ idx x = i), w x.1, ?_, ?_, ?_⟩
  · intro i _
    exact Finset.sum_nonneg fun x _ ↦ hw0 x.1 x.2
  · have hfib := Finset.sum_fiberwise_of_maps_to (s := t.attach) (t := s)
      (g := fun x : t ↦ idx x) (f := fun x : t ↦ w x.1) (fun x _ ↦ hidx_mem x)
    rw [hfib, Finset.sum_attach t w]
    exact hw1
  · have hterm : ∀ i ∈ s,
        (∑ x ∈ t.attach.filter (fun x : t ↦ idx x = i), w x.1) • g i =
          ∑ x ∈ t.attach.filter (fun x : t ↦ idx x = i), w x.1 • x.1 := by
      intro i _
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxi : idx x = i := (Finset.mem_filter.1 hx).2
      rw [← hxi, hidx_eq x]
    rw [Finset.sum_congr rfl hterm]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := t.attach) (t := s)
      (g := fun x : t ↦ idx x) (f := fun x : t ↦ w x.1 • x.1) (fun x _ ↦ hidx_mem x)
    rw [hfib, Finset.sum_attach t (fun x ↦ w x • x)]
    exact hsum_v

/-! ### Quasidifferential and Zero-in-Hull Inf-Stationarity (`Eq. (8)`, `Eq. (9)`) -/

/-- Exact Demyanov–Rubinov quasidifferential `[∂̲ Δ(W), {0}]` of the single-piece uniform
approximation objective `maxDeviation σ T f` for a `C¹` activation function `σ : ℝ → ℝ` on a
nonempty dataset (`0 < N`). -/
theorem hasQuasidifferentialAt_maxDeviation_of_contDiff {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Optimization.HasQuasidifferentialAt Set.univ (maxDeviation σ T f) W
      (convexHull ℝ
        (((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
            (posActiveSet σ T f W : Set (Fin N))) ∪
          ((fun j ↦ -(deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j))) ''
            (negActiveSet σ T f W : Set (Fin N)))))
      {0} := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  let r : EuclideanSpace ℝ (Fin (d + 1)) → Fin N → ℝ := fun W' j ↦ deviation σ T f W' j
  let gradR : EuclideanSpace ℝ (Fin (d + 1)) → Fin N → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun W' j ↦ deriv σ ⟪W', augFeature (T j)⟫ • augFeature (T j)
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (d + 1)) × Fin N ↦ r p.1 p.2)
      (Set.univ ×ˢ Set.univ) := by
    refine Continuous.continuousOn (continuous_prod_of_discrete_right.mpr fun j ↦ ?_)
    have hinner : Continuous (fun W' : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ⟪W', augFeature (T j)⟫) :=
      continuous_id.inner continuous_const
    have hsub : Continuous (fun W' : EuclideanSpace ℝ (Fin (d + 1)) ↦
        σ ⟪W', augFeature (T j)⟫ - f j) :=
      (hσ.continuous.comp hinner).sub continuous_const
    simpa only [r, deviation_apply] using hsub
  have hgrad : ∀ W' ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin (d + 1)))), ∀ j : Fin N,
      HasGradientAt (fun z ↦ r z j) (gradR W' j) W' := by
    intro W' _ j
    let u : EuclideanSpace ℝ (Fin (d + 1)) := augFeature (T j)
    have hr_eq : (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ r z j) =
        fun z ↦ σ ⟪z, u⟫ - f j :=
      funext fun z ↦ deviation_apply σ T f z j
    have hinner_eq : (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪z, u⟫) = innerSL ℝ u := by
      ext z; simp [real_inner_comm]
    have hinner_fderiv : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ ⟪z, u⟫)
        (innerSL ℝ u) W' := by
      rw [hinner_eq]; exact (innerSL ℝ u).hasFDerivAt
    have hσ_deriv : HasDerivAt σ (deriv σ ⟪W', u⟫) ⟪W', u⟫ :=
      (hσ.differentiable one_ne_zero ⟪W', u⟫).hasDerivAt
    have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ σ ⟪z, u⟫ - f j)
        (deriv σ ⟪W', u⟫ • innerSL ℝ u) W' :=
      (hσ_deriv.comp_hasFDerivAt W' hinner_fderiv).sub_const (f j)
    rw [hr_eq, hasGradientAt_iff_hasFDerivAt]
    have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (d + 1)))
        (deriv σ ⟪W', u⟫ • u) = deriv σ ⟪W', u⟫ • innerSL ℝ u := by
      ext v; simp [InnerProductSpace.toDual_apply_apply]
    rw [hdual]
    exact hcomp
  have hgrad_cont : ContinuousOn
      (fun p : EuclideanSpace ℝ (Fin (d + 1)) × Fin N ↦ gradR p.1 p.2)
      (Set.univ ×ˢ Set.univ) := by
    refine Continuous.continuousOn (continuous_prod_of_discrete_right.mpr fun j ↦ ?_)
    have hinner : Continuous (fun W' : EuclideanSpace ℝ (Fin (d + 1)) ↦
        ⟪W', augFeature (T j)⟫) :=
      continuous_id.inner continuous_const
    exact ((hσ.continuous_deriv le_rfl).comp hinner).smul (continuous_const (y := augFeature (T j)))
  have hmain := Optimization.HasQuasidifferentialAt.compact_abs_max
    isOpen_univ hcont hgrad hgrad_cont (Set.mem_univ W)
  dsimp only at hmain
  have henv_eq : Optimization.compactMaxEnv (fun z j ↦ |r z j|) = maxDeviation σ T f := by
    ext W'
    rw [Optimization.compactMaxEnv_def, maxDeviation_def, Set.image_univ]
  rw [henv_eq] at hmain
  have hpos_eq : {j : Fin N | r W j = maxDeviation σ T f W} =
      (posActiveSet σ T f W : Set (Fin N)) := by
    ext j
    simp [r, mem_posActiveSet_iff]
  have hneg_eq : {j : Fin N | r W j = -maxDeviation σ T f W} =
      (negActiveSet σ T f W : Set (Fin N)) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, mem_negActiveSet_iff, r]
    constructor <;> intro h <;> linarith
  rw [hpos_eq, hneg_eq] at hmain
  exact hmain

/-- Zero-in-convex-hull inf-stationarity characterization (`Eq. (8)` / `Eq. (9)`):
`W` is inf-stationary for `maxDeviation σ T f` if and only if `0` lies in the convex hull of the
active positive-branch gradients `{σ'(⟪W, E_j⟫) E_j : j ∈ 𝓡(W)}` and negated active
negative-branch gradients `{-σ'(⟪W, E_j⟫) E_j : j ∈ 𝒬(W)}`. -/
theorem isInfStationaryAt_maxDeviation_smooth_iff_zero_mem {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ↔
      (0 : EuclideanSpace ℝ (Fin (d + 1))) ∈
        convexHull ℝ
          (((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
              (posActiveSet σ T f W : Set (Fin N))) ∪
            ((fun j ↦ -(deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j))) ''
              (negActiveSet σ T f W : Set (Fin N)))) := by
  rw [(hasQuasidifferentialAt_maxDeviation_of_contDiff hN hσ T f W).isInfStationaryAt_iff]
  simp

/-! ### Nonnegative Active-Multiplier Characterization (`Eq. (11)`) -/

/-- Nonnegative active-multiplier characterization (`Eq. (11)`): `W` is
inf-stationary for `maxDeviation σ T f` if and only if there exist nonnegative weights `α` on
`posActiveSet σ T f W` and `β` on `negActiveSet σ T f W`, not all zero, balancing the weighted
positive-branch and negative-branch gradients. -/
theorem isInfStationaryAt_maxDeviation_smooth_iff_exists_nonneg_weights {N d : ℕ} (hN : 0 < N)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ↔
      ∃ α β : Fin N → ℝ,
        (∀ i ∈ posActiveSet σ T f W, 0 ≤ α i) ∧
        (∀ j ∈ negActiveSet σ T f W, 0 ≤ β j) ∧
        0 < (∑ i ∈ posActiveSet σ T f W, α i) + (∑ j ∈ negActiveSet σ T f W, β j) ∧
        (∑ i ∈ posActiveSet σ T f W,
          α i • (deriv σ ⟪W, augFeature (T i)⟫ • augFeature (T i))) -
          (∑ j ∈ negActiveSet σ T f W,
            β j • (deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j))) = 0 := by
  classical
  rw [isInfStationaryAt_maxDeviation_smooth_iff_zero_mem hN hσ T f W]
  set R := posActiveSet σ T f W
  set Q := negActiveSet σ T f W
  let g : Fin N → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)
  set S : Set (EuclideanSpace ℝ (Fin (d + 1))) :=
    (g '' (R : Set (Fin N))) ∪ ((fun j ↦ -g j) '' (Q : Set (Fin N)))
  constructor
  · intro h0
    rw [convexHull_eq_union] at h0
    simp only [Set.mem_iUnion, exists_prop] at h0
    obtain ⟨t, ht_sub, _, hut⟩ := h0
    rw [t.convexHull_eq, Set.mem_ofPred_eq] at hut
    obtain ⟨w, hw0, hw1, hcenter⟩ := hut
    have hsum_zero : ∑ x ∈ t, w x • x = 0 := by
      rw [Finset.centerMass, hw1, inv_one, one_smul] at hcenter
      exact hcenter
    let t₁ := t.filter fun x ↦ ∃ i ∈ R, g i = x
    let t₂ := t \ t₁
    have ht₁_spec : ∀ x : t₁, ∃ i ∈ R, g i = x.1 := by
      rintro ⟨x, hx⟩
      exact (Finset.mem_filter.1 hx).2
    have ht₂_spec : ∀ x : t₂, ∃ j ∈ Q, -g j = x.1 := by
      rintro ⟨x, hx⟩
      obtain ⟨hxt, hnot₁⟩ := Finset.mem_sdiff.1 hx
      have hnot_ex : ¬∃ i ∈ R, g i = x := fun h ↦ hnot₁ (Finset.mem_filter.2 ⟨hxt, h⟩)
      rcases ht_sub hxt with hmem | hmem
      · exfalso; exact hnot_ex (by simpa [Set.mem_image] using hmem)
      · simpa [Set.mem_image] using hmem
    choose idx₁ hidx₁_mem hidx₁_eq using ht₁_spec
    choose idx₂ hidx₂_mem hidx₂_eq using ht₂_spec
    refine ⟨fun i ↦ ∑ x ∈ t₁.attach.filter (fun x : t₁ ↦ idx₁ x = i), w x.1,
      fun j ↦ ∑ x ∈ t₂.attach.filter (fun x : t₂ ↦ idx₂ x = j), w x.1, ?_, ?_, ?_, ?_⟩
    · intro i _
      exact Finset.sum_nonneg fun x _ ↦ hw0 x.1 (Finset.mem_of_mem_filter x.1 x.2)
    · intro j _
      exact Finset.sum_nonneg fun x _ ↦ hw0 x.1 (Finset.mem_sdiff.1 x.2).1
    · have hfib₁ := Finset.sum_fiberwise_of_maps_to (s := t₁.attach) (t := R)
        (g := fun x : t₁ ↦ idx₁ x) (f := fun x : t₁ ↦ w x.1) (fun x _ ↦ hidx₁_mem x)
      have hfib₂ := Finset.sum_fiberwise_of_maps_to (s := t₂.attach) (t := Q)
        (g := fun x : t₂ ↦ idx₂ x) (f := fun x : t₂ ↦ w x.1) (fun x _ ↦ hidx₂_mem x)
      rw [hfib₁, hfib₂, Finset.sum_attach t₁ w, Finset.sum_attach t₂ w,
        Finset.sum_sdiff_eq_sub (Finset.filter_subset _ t), add_sub_cancel, hw1]
      exact zero_lt_one
    · have hterm₁ : ∀ i ∈ R,
          (∑ x ∈ t₁.attach.filter (fun x : t₁ ↦ idx₁ x = i), w x.1) • g i =
            ∑ x ∈ t₁.attach.filter (fun x : t₁ ↦ idx₁ x = i), w x.1 • x.1 := by
        intro i _
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxi : idx₁ x = i := (Finset.mem_filter.1 hx).2
        rw [← hxi, hidx₁_eq x]
      have hterm₂ : ∀ j ∈ Q,
          (∑ x ∈ t₂.attach.filter (fun x : t₂ ↦ idx₂ x = j), w x.1) • g j =
            ∑ x ∈ t₂.attach.filter (fun x : t₂ ↦ idx₂ x = j), -(w x.1 • x.1) := by
        intro j _
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hxj : idx₂ x = j := (Finset.mem_filter.1 hx).2
        have hgx : g (idx₂ x) = -x.1 := neg_eq_iff_eq_neg.1 (hidx₂_eq x)
        rw [← hxj, hgx, smul_neg]
      rw [Finset.sum_congr rfl hterm₁, Finset.sum_congr rfl hterm₂]
      have hfib₁ := Finset.sum_fiberwise_of_maps_to (s := t₁.attach) (t := R)
        (g := fun x : t₁ ↦ idx₁ x) (f := fun x : t₁ ↦ w x.1 • x.1) (fun x _ ↦ hidx₁_mem x)
      have hfib₂ := Finset.sum_fiberwise_of_maps_to (s := t₂.attach) (t := Q)
        (g := fun x : t₂ ↦ idx₂ x) (f := fun x : t₂ ↦ -(w x.1 • x.1)) (fun x _ ↦ hidx₂_mem x)
      rw [hfib₁, hfib₂, Finset.sum_attach t₁ (fun x ↦ w x • x),
        Finset.sum_attach t₂ (fun x ↦ -(w x • x)), Finset.sum_neg_distrib, sub_neg_eq_add,
        Finset.sum_sdiff_eq_sub (Finset.filter_subset _ t), add_sub_cancel]
      exact hsum_zero
  · rintro ⟨α, β, hα, hβ, hsum_pos, hcomb⟩
    set Z := (∑ i ∈ R, α i) + (∑ j ∈ Q, β j)
    let w : R ⊕ Q → ℝ := Sum.elim (fun i : R ↦ α i.1 / Z) (fun j : Q ↦ β j.1 / Z)
    let v : R ⊕ Q → EuclideanSpace ℝ (Fin (d + 1)) :=
      Sum.elim (fun i : R ↦ g i.1) (fun j : Q ↦ -g j.1)
    have hw_nonneg : ∀ u ∈ (Finset.univ : Finset (R ⊕ Q)), 0 ≤ w u := by
      rintro (i | j) _
      · exact div_nonneg (hα i.1 i.2) hsum_pos.le
      · exact div_nonneg (hβ j.1 j.2) hsum_pos.le
    have hw_sum : ∑ u ∈ (Finset.univ : Finset (R ⊕ Q)), w u = 1 := by
      rw [Fintype.sum_sum_type]
      simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_coe_sort, ← Finset.sum_div, ← add_div]
      exact div_self hsum_pos.ne'
    have hv_mem : ∀ u ∈ (Finset.univ : Finset (R ⊕ Q)), v u ∈ S := by
      rintro (i | j) _
      · exact Or.inl ⟨i.1, i.2, rfl⟩
      · exact Or.inr ⟨j.1, j.2, rfl⟩
    have hmem := (convex_convexHull ℝ S).sum_mem hw_nonneg hw_sum
      fun u hu ↦ subset_convexHull ℝ S (hv_mem u hu)
    have hsum_eq_zero : ∑ u ∈ (Finset.univ : Finset (R ⊕ Q)), w u • v u = 0 := by
      rw [Fintype.sum_sum_type]
      simp only [w, v, Sum.elim_inl, Sum.elim_inr, div_eq_inv_mul, mul_smul, smul_neg,
        Finset.sum_neg_distrib, ← Finset.smul_sum, ← sub_eq_add_neg, ← smul_sub]
      rw [Finset.sum_coe_sort R (fun i ↦ α i • g i), Finset.sum_coe_sort Q (fun j ↦ β j • g j)]
      change Z⁻¹ • ((∑ i ∈ R, α i • g i) - (∑ j ∈ Q, β j • g j)) = 0
      rw [hcomb, smul_zero]
    rwa [hsum_eq_zero] at hmem

/-! ### Convex-Hull Intersection Theorem (`Theorem 5.1`) -/

/-- **Theorem 5.1** (repaired statement): for a `C¹` activation function `σ : ℝ → ℝ` with
strictly positive derivative `0 < deriv σ ⟪W, augFeature (T j)⟫` on all active maximal-deviation
points `j ∈ activeMaxSet σ T f W`, `W` is inf-stationary in the sense of Demyanov–Rubinov if and
only if the convex hulls of the active positive-branch and negative-branch augmented feature
vectors `augFeature (T j) = (1, T_j)^T` intersect. (In `main.tex:305-312`, the literal statement
uses scaled gradients `deriv σ ... • augFeature (T j)`, which can be disjoint at an
inf-stationary point even for strictly increasing `σ` when `deriv σ` varies across active points;
the proof in `main.tex:314-315` absorbs `deriv σ` into the weights to yield the unscaled hulls
here, while `thm_smooth_grad_iff_of_const_deriv` covers the constant-derivative case.) -/
theorem thm_smooth {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1)))
    (hpos_deriv : ∀ j ∈ activeMaxSet σ T f W, 0 < deriv σ ⟪W, augFeature (T j)⟫) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ↔
      ¬Disjoint
        (convexHull ℝ ((fun i ↦ augFeature (T i)) '' (posActiveSet σ T f W : Set (Fin N))))
        (convexHull ℝ ((fun j ↦ augFeature (T j)) '' (negActiveSet σ T f W : Set (Fin N)))) := by
  set R := posActiveSet σ T f W
  set Q := negActiveSet σ T f W
  have hRQ : R ∪ Q = activeMaxSet σ T f W := posActiveSet_union_negActiveSet σ T f W
  have hpos_R : ∀ i ∈ R, 0 < deriv σ ⟪W, augFeature (T i)⟫ :=
    fun i hi ↦ hpos_deriv i (hRQ ▸ Finset.mem_union_left Q hi)
  have hpos_Q : ∀ j ∈ Q, 0 < deriv σ ⟪W, augFeature (T j)⟫ :=
    fun j hj ↦ hpos_deriv j (hRQ ▸ Finset.mem_union_right R hj)
  rw [isInfStationaryAt_maxDeviation_smooth_iff_exists_nonneg_weights hN hσ T f W,
    Set.not_disjoint_iff]
  constructor
  · rintro ⟨α, β, hα, hβ, hsum_pos, hcomb⟩
    have hvec_eq :
        ∑ i ∈ R, (α i * deriv σ ⟪W, augFeature (T i)⟫) • augFeature (T i) =
          ∑ j ∈ Q, (β j * deriv σ ⟪W, augFeature (T j)⟫) • augFeature (T j) := by
      have hsub0 := sub_eq_zero.1 hcomb
      simpa only [mul_smul] using hsub0
    have hcoord0 :
        ∑ i ∈ R, α i * deriv σ ⟪W, augFeature (T i)⟫ =
          ∑ j ∈ Q, β j * deriv σ ⟪W, augFeature (T j)⟫ := by
      have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z 0) hvec_eq
      rw [finset_sum_apply_zero, finset_sum_apply_zero] at h0
      simpa only [PiLp.smul_apply, smul_eq_mul, augFeature_zero, mul_one] using h0
    set K := ∑ i ∈ R, α i * deriv σ ⟪W, augFeature (T i)⟫
    have hK_nonneg : 0 ≤ K :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hα i hi) (hpos_R i hi).le
    have hK_pos : 0 < K := by
      refine lt_of_le_of_ne hK_nonneg fun hK0 ↦ ?_
      have hK_eq0 : ∑ i ∈ R, α i * deriv σ ⟪W, augFeature (T i)⟫ = 0 := hK0.symm
      have hKQ_eq0 : ∑ j ∈ Q, β j * deriv σ ⟪W, augFeature (T j)⟫ = 0 := hcoord0.symm.trans hK_eq0
      have hα0 : ∀ i ∈ R, α i = 0 := by
        intro i hi
        have hmul0 : α i * deriv σ ⟪W, augFeature (T i)⟫ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
            mul_nonneg (hα k hk) (hpos_R k hk).le).1 hK_eq0 i hi
        exact (mul_eq_zero.1 hmul0).resolve_right (hpos_R i hi).ne'
      have hβ0 : ∀ j ∈ Q, β j = 0 := by
        intro j hj
        have hmul0 : β j * deriv σ ⟪W, augFeature (T j)⟫ = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
            mul_nonneg (hβ k hk) (hpos_Q k hk).le).1 hKQ_eq0 j hj
        exact (mul_eq_zero.1 hmul0).resolve_right (hpos_Q j hj).ne'
      have hsum0 : (∑ i ∈ R, α i) + (∑ j ∈ Q, β j) = 0 := by
        rw [Finset.sum_eq_zero hα0, Finset.sum_eq_zero hβ0, add_zero]
      linarith
    let v : EuclideanSpace ℝ (Fin (d + 1)) :=
      ∑ i ∈ R, ((α i * deriv σ ⟪W, augFeature (T i)⟫) / K) • augFeature (T i)
    refine ⟨v, ?_, ?_⟩
    · refine (convex_convexHull ℝ _).sum_mem
        (fun i hi ↦ div_nonneg (mul_nonneg (hα i hi) (hpos_R i hi).le) hK_pos.le)
        ?_ (fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩)
      rw [← Finset.sum_div]
      exact div_self hK_pos.ne'
    · have hv_eq : v =
          ∑ j ∈ Q, ((β j * deriv σ ⟪W, augFeature (T j)⟫) / K) • augFeature (T j) := by
        simp only [v, div_eq_inv_mul, mul_smul, ← Finset.smul_sum]
        exact congrArg (K⁻¹ • ·) (sub_eq_zero.1 hcomb)
      rw [hv_eq]
      refine (convex_convexHull ℝ _).sum_mem
        (fun j hj ↦ div_nonneg (mul_nonneg (hβ j hj) (hpos_Q j hj).le) hK_pos.le)
        ?_ (fun j hj ↦ subset_convexHull ℝ _ ⟨j, hj, rfl⟩)
      rw [← Finset.sum_div, ← hcoord0]
      exact div_self hK_pos.ne'
  · rintro ⟨v, hvR, hvQ⟩
    obtain ⟨θ, hθ0, hθ1, hθ_comb⟩ := exists_weights_of_mem_convexHull_image hvR
    obtain ⟨η, hη0, hη1, hη_comb⟩ := exists_weights_of_mem_convexHull_image hvQ
    let α : Fin N → ℝ := fun i ↦ θ i / deriv σ ⟪W, augFeature (T i)⟫
    let β : Fin N → ℝ := fun j ↦ η j / deriv σ ⟪W, augFeature (T j)⟫
    refine ⟨α, β, ?_, ?_, ?_, ?_⟩
    · intro i hi
      exact div_nonneg (hθ0 i hi) (hpos_R i hi).le
    · intro j hj
      exact div_nonneg (hη0 j hj) (hpos_Q j hj).le
    · have hα_nonneg : 0 ≤ ∑ i ∈ R, α i :=
        Finset.sum_nonneg fun i hi ↦ div_nonneg (hθ0 i hi) (hpos_R i hi).le
      have hβ_nonneg : 0 ≤ ∑ j ∈ Q, β j :=
        Finset.sum_nonneg fun j hj ↦ div_nonneg (hη0 j hj) (hpos_Q j hj).le
      have hα_pos : 0 < ∑ i ∈ R, α i := by
        refine lt_of_le_of_ne hα_nonneg fun hα0 ↦ ?_
        have hα_eq0 : ∑ i ∈ R, α i = 0 := hα0.symm
        have hθ_eq0 : ∀ i ∈ R, θ i = 0 := by
          intro i hi
          have hdiv0 : θ i / deriv σ ⟪W, augFeature (T i)⟫ = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
              div_nonneg (hθ0 k hk) (hpos_R k hk).le).1 hα_eq0 i hi
          exact (div_eq_zero_iff.1 hdiv0).resolve_right (hpos_R i hi).ne'
        have hsum0 : ∑ i ∈ R, θ i = 0 := Finset.sum_eq_zero hθ_eq0
        linarith
      linarith
    · have htermR : ∀ i ∈ R,
          α i • (deriv σ ⟪W, augFeature (T i)⟫ • augFeature (T i)) = θ i • augFeature (T i) := by
        intro i hi
        rw [smul_smul, div_mul_cancel₀ _ (hpos_R i hi).ne']
      have htermQ : ∀ j ∈ Q,
          β j • (deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) = η j • augFeature (T j) := by
        intro j hj
        rw [smul_smul, div_mul_cancel₀ _ (hpos_Q j hj).ne']
      rw [Finset.sum_congr rfl htermR, Finset.sum_congr rfl htermQ, hθ_comb, hη_comb, sub_self]

/-- Unconditional sufficient condition for inf-stationarity: if the convex hulls of the active
positive-branch gradients `{σ'(⟪W, E_i⟫) E_i : i ∈ 𝓡(W)}` and active negative-branch gradients
`{σ'(⟪W, E_j⟫) E_j : j ∈ 𝒬(W)}` intersect, then `W` is inf-stationary for `maxDeviation σ T f`
(requiring neither monotonicity nor positivity of `σ'`). -/
theorem thm_smooth_grad_sufficient {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1)))
    (hinter : ¬Disjoint
      (convexHull ℝ
        ((fun i ↦ deriv σ ⟪W, augFeature (T i)⟫ • augFeature (T i)) ''
          (posActiveSet σ T f W : Set (Fin N))))
      (convexHull ℝ
        ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
          (negActiveSet σ T f W : Set (Fin N))))) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W := by
  rw [isInfStationaryAt_maxDeviation_smooth_iff_zero_mem hN hσ T f W]
  let g : Fin N → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)
  set A := g '' (posActiveSet σ T f W : Set (Fin N))
  set B := (fun j ↦ -g j) '' (negActiveSet σ T f W : Set (Fin N))
  obtain ⟨v, hv_pos, hv_neg⟩ := Set.not_disjoint_iff.1 hinter
  have hv_mem : v ∈ convexHull ℝ (A ∪ B) :=
    convexHull_mono Set.subset_union_left hv_pos
  have hnegv_mem : -v ∈ convexHull ℝ (A ∪ B) := by
    let negMap : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
      (LinearEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin (d + 1)) ≃ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1))).toAffineEquiv.toAffineMap
    have hmap := AffineMap.image_convexHull negMap
      (g '' (negActiveSet σ T f W : Set (Fin N)))
    have hv_img : (-v) ∈ negMap '' convexHull ℝ (g '' (negActiveSet σ T f W : Set (Fin N))) :=
      ⟨v, hv_neg, rfl⟩
    rw [hmap] at hv_img
    have himg_eq : negMap '' (g '' (negActiveSet σ T f W : Set (Fin N))) = B := by
      ext z
      simp only [B, negMap, LinearEquiv.coe_toAffineEquiv, AffineEquiv.coe_toAffineMap,
        LinearEquiv.neg_apply, Set.mem_image]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨g j, ⟨j, hj, rfl⟩, rfl⟩
    rw [himg_eq] at hv_img
    exact convexHull_mono Set.subset_union_right hv_img
  have hzero : (0 : EuclideanSpace ℝ (Fin (d + 1))) = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • (-v) := by
    module
  rw [hzero]
  exact (convex_convexHull ℝ (A ∪ B)) hv_mem hnegv_mem (by norm_num) (by norm_num) (by norm_num)

/-- When `deriv σ ⟪W, augFeature (T j)⟫` takes a common positive value `c > 0` across all active
points `j ∈ activeMaxSet σ T f W`, inf-stationarity is equivalent to intersection of the convex
hulls of the active positive-branch and negative-branch gradients. -/
theorem thm_smooth_grad_iff_of_const_deriv {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) {c : ℝ} (hc : 0 < c)
    (hconst : ∀ j ∈ activeMaxSet σ T f W, deriv σ ⟪W, augFeature (T j)⟫ = c) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ↔
      ¬Disjoint
        (convexHull ℝ
          ((fun i ↦ deriv σ ⟪W, augFeature (T i)⟫ • augFeature (T i)) ''
            (posActiveSet σ T f W : Set (Fin N))))
        (convexHull ℝ
          ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
            (negActiveSet σ T f W : Set (Fin N)))) := by
  have hpos_deriv : ∀ j ∈ activeMaxSet σ T f W, 0 < deriv σ ⟪W, augFeature (T j)⟫ :=
    fun j hj ↦ hconst j hj ▸ hc
  rw [thm_smooth hN hσ T f W hpos_deriv]
  have hRQ : posActiveSet σ T f W ∪ negActiveSet σ T f W = activeMaxSet σ T f W :=
    posActiveSet_union_negActiveSet σ T f W
  let scale : EuclideanSpace ℝ (Fin (d + 1)) →ᵃ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (c • (LinearMap.id :
      EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)))).toAffineMap
  have hscale_apply : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), scale x = c • x := fun _ ↦ rfl
  have himgR :
      ((fun i ↦ deriv σ ⟪W, augFeature (T i)⟫ • augFeature (T i)) ''
        (posActiveSet σ T f W : Set (Fin N))) =
        scale '' ((fun i ↦ augFeature (T i)) '' (posActiveSet σ T f W : Set (Fin N))) := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, hscale_apply]
    constructor
    · rintro ⟨i, hi, rfl⟩
      refine ⟨augFeature (T i), ⟨i, hi, rfl⟩, ?_⟩
      rw [hconst i (hRQ ▸ Finset.mem_union_left _ hi)]
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      refine ⟨i, hi, ?_⟩
      rw [hconst i (hRQ ▸ Finset.mem_union_left _ hi)]
  have himgQ :
      ((fun j ↦ deriv σ ⟪W, augFeature (T j)⟫ • augFeature (T j)) ''
        (negActiveSet σ T f W : Set (Fin N))) =
        scale '' ((fun j ↦ augFeature (T j)) '' (negActiveSet σ T f W : Set (Fin N))) := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, hscale_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨augFeature (T j), ⟨j, hj, rfl⟩, ?_⟩
      rw [hconst j (hRQ ▸ Finset.mem_union_right _ hj)]
    · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨j, hj, ?_⟩
      rw [hconst j (hRQ ▸ Finset.mem_union_right _ hj)]
  rw [himgR, himgQ, ← AffineMap.image_convexHull, ← AffineMap.image_convexHull]
  have hinj : Function.Injective scale := fun x y hxy ↦ by
    rw [hscale_apply, hscale_apply] at hxy
    exact smul_right_injective _ hc.ne' hxy
  exact (Set.disjoint_image_iff hinj).not.symm

/-! ### Strict-Sign Active Sets (`0 < Δ(W)`) and Local Minimizer Necessary Conditions -/

/-- When `0 < maxDeviation σ T f W`, `posActiveSet` and `negActiveSet` coincide with the strict-sign
active sets `posActiveStrictSet` (`ℙ(W)`) and `negActiveStrictSet` (`ℕ(W)`), so inf-stationarity
is equivalent to intersection of the convex hulls of the active augmented feature vectors over
`ℙ(W)` and `ℕ(W)`. -/
theorem thm_smooth_of_pos_maxDeviation {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (hpos : 0 < maxDeviation σ T f W)
    (hpos_deriv : ∀ j ∈ activeMaxSet σ T f W, 0 < deriv σ ⟪W, augFeature (T j)⟫) :
    Optimization.IsInfStationaryAt Set.univ (maxDeviation σ T f) W ↔
      ¬Disjoint
        (convexHull ℝ
          ((fun i ↦ augFeature (T i)) '' (posActiveStrictSet σ T f W : Set (Fin N))))
        (convexHull ℝ
          ((fun j ↦ augFeature (T j)) '' (negActiveStrictSet σ T f W : Set (Fin N)))) := by
  rw [thm_smooth hN hσ T f W hpos_deriv,
    posActiveSet_eq_posActiveStrictSet_of_pos σ T f W hpos,
    negActiveSet_eq_negActiveStrictSet_of_pos σ T f W hpos]

/-- Necessary optimality condition at an unconstrained local minimizer (`main.tex:243, 305-312`):
if `W` is a local minimizer of `maxDeviation σ T f` for a `C¹` activation `σ` with
`0 < deriv σ ⟪W, augFeature (T j)⟫` on active points, then the convex hulls of the active
positive-branch and negative-branch augmented feature vectors intersect. -/
theorem thm_smooth_necessary_of_localMin {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ)
    (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1)))
    (hpos_deriv : ∀ j ∈ activeMaxSet σ T f W, 0 < deriv σ ⟪W, augFeature (T j)⟫)
    (hmin : IsLocalMin (maxDeviation σ T f) W) :
    ¬Disjoint
      (convexHull ℝ ((fun i ↦ augFeature (T i)) '' (posActiveSet σ T f W : Set (Fin N))))
      (convexHull ℝ ((fun j ↦ augFeature (T j)) '' (negActiveSet σ T f W : Set (Fin N)))) := by
  have hqd := (hasQuasidifferentialAt_maxDeviation_of_contDiff hN hσ T f W).isQuasidifferentiableAt
  exact (thm_smooth hN hσ T f W hpos_deriv).1 (hmin.isInfStationaryAt hqd)

/-- Strict-sign local minimizer necessary condition when `0 < maxDeviation σ T f W`: at any
non-interpolating local minimizer `W`, the convex hulls of the augmented feature vectors over
`ℙ(W)` (`posActiveStrictSet`) and `ℕ(W)` (`negActiveStrictSet`) intersect. -/
theorem thm_smooth_necessary_of_localMin_of_pos {N d : ℕ} (hN : 0 < N) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (T : Fin N → EuclideanSpace ℝ (Fin d)) (f : Fin N → ℝ)
    (W : EuclideanSpace ℝ (Fin (d + 1))) (hpos : 0 < maxDeviation σ T f W)
    (hpos_deriv : ∀ j ∈ activeMaxSet σ T f W, 0 < deriv σ ⟪W, augFeature (T j)⟫)
    (hmin : IsLocalMin (maxDeviation σ T f) W) :
    ¬Disjoint
      (convexHull ℝ ((fun i ↦ augFeature (T i)) '' (posActiveStrictSet σ T f W : Set (Fin N))))
      (convexHull ℝ
        ((fun j ↦ augFeature (T j)) '' (negActiveStrictSet σ T f W : Set (Fin N)))) := by
  rw [← posActiveSet_eq_posActiveStrictSet_of_pos σ T f W hpos,
    ← negActiveSet_eq_negActiveStrictSet_of_pos σ T f W hpos]
  exact thm_smooth_necessary_of_localMin hN hσ T f W hpos_deriv hmin

end Papers.arxiv_2503_01860
