module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2512_24218.Defs

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Karush-Kuhn-Tucker Theory for Quasiconvex Regular Solutions to Total Differential Equations

Necessary and sufficient Karush-Kuhn-Tucker optimality conditions for constrained minimization of
quasiconvex regular solutions to total differential equations (`∇u = λ g`) under Slater's
constraint qualification, together with the linear-objective convex programming KKT theorem,
sublevel and level-set geometry of regular solutions, and half-space minimization corollaries for
Yuhki Hosoya's "An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`).

## Main declarations

- **Linear-objective convex programming KKT under Slater's condition**:
  `TotalDiffEq.mem_sum_smul_subdiffOn_iff`,
  `TotalDiffEq.linear_convex_kkt_iff_of_slater`,
  `TotalDiffEq.linear_convex_kkt_exists_subgradient_iff_of_slater`,
  `TotalDiffEq.linear_convex_max_inner_iff_of_slater`.
- **Sublevel topology and level-set normality of regular solutions**:
  `TotalDiffEq.IsRegularSolution.of_domain_self`,
  `TotalDiffEq.isOpen_strictSublevel_of_isNormalSolution`,
  `TotalDiffEq.exists_ray_step_of_isRegularSolution`,
  `TotalDiffEq.sublevel_subset_closure_strictSublevel_of_isRegularSolution`,
  `TotalDiffEq.inter_closure_strictSublevel_eq_sublevel_of_isRegularSolution`,
  `TotalDiffEq.strictSublevel_nonempty_of_isRegularSolution`,
  `TotalDiffEq.notMem_interior_sublevel_of_isRegularSolution`,
  `TotalDiffEq.interior_sublevel_eq_strictSublevel_of_isRegularSolution`,
  `TotalDiffEq.mem_frontier_sublevel_of_isRegularSolution`,
  `TotalDiffEq.mem_frontier_strictSublevel_of_isRegularSolution`,
  `TotalDiffEq.exists_pos_neg_smul_of_forall_strictSublevel_inner_le`.
- **KKT equivalence for quasiconvex regular solutions and half-space corollaries**:
  `TotalDiffEq.quasiconvex_tde_kkt_iff`,
  `TotalDiffEq.quasiconvex_tde_kkt_exists_subgradient_iff`,
  `TotalDiffEq.isMinOn_halfspace_of_quasiconvex_regularSolution`,
  `TotalDiffEq.le_of_inner_ge_of_quasiconvex_regularSolution`,
  `TotalDiffEq.lt_of_inner_ge_of_strictQuasiconvex_regularSolution`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 4, Theorem 2 (`\label{KKT}`, lines 481-541): KKT theorem for minimizing a quasiconvex
  regular solution `u : U → ℝ` subject to convex constraints `h_1(x) ≤ 0, ..., h_k(x) ≤ 0`
  under Slater's condition, including the sublevel closure/interior geometry (lines 498-504),
  reduction to linear-objective convex programming (`\label{CONV}`, lines 510-520, 533), and
  codimension-1 tangent-space proportionality (lines 521-527, 533-540).
- Section 4, Theorem 3 (`\label{QC}`, lines 567-574) and Proposition 3 (`\label{QC2}`,
  lines 634-641): single-affine-constraint specialization minimizing `u` on the half-space
  `{y ∈ V | ⟪g x, x⟫ ≤ ⟪g x, y⟫}` under quasiconvexity and strict quasiconvexity.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. Pointwise Subdifferential Sums and Linear Convex Programming KKT -/

section LinearConvexKKT

/-- Finset helper characterizing membership in a finite Minkowski sum of scaled subdifferentials. -/
private lemma mem_finset_sum_smul_subdiffOn_iff {n : ℕ} {ι : Type*} (s : Finset ι)
    {U : Set (EuclideanSpace ℝ (Fin n))} {h : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar p : EuclideanSpace ℝ (Fin n)} {μ : ι → ℝ} :
    p ∈ (∑ i ∈ s, μ i • subdiffOn U (h i) xStar) ↔
      ∃ q : ι → EuclideanSpace ℝ (Fin n),
        (∀ i ∈ s, q i ∈ subdiffOn U (h i) xStar) ∧ p = ∑ i ∈ s, μ i • q i := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty =>
    simp only [Finset.sum_empty, Set.mem_zero, Finset.notMem_empty, IsEmpty.forall_iff,
      implies_true, true_and]
    exact ⟨fun hp ↦ ⟨0, hp⟩, fun ⟨_, hp⟩ ↦ hp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Set.mem_add]
    constructor
    · rintro ⟨p₁, hp₁, p₂, hp₂, rfl⟩
      obtain ⟨qa, hqa, rfl⟩ := Set.mem_smul_set.1 hp₁
      obtain ⟨qs, hqs, rfl⟩ := ih.1 hp₂
      refine ⟨Function.update qs a qa, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.1 hi with rfl | his
        · simpa using hqa
        · have hia : i ≠ a := fun hEq ↦ ha (hEq ▸ his)
          simpa [Function.update_of_ne hia] using hqs i his
      · rw [Finset.sum_insert ha, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun i his ↦ ?_
        have hia : i ≠ a := fun hEq ↦ ha (hEq ▸ his)
        rw [Function.update_of_ne hia]
    · rintro ⟨q, hq, rfl⟩
      rw [Finset.sum_insert ha]
      refine ⟨μ a • q a, Set.smul_mem_smul_set (hq a (Finset.mem_insert_self a s)),
        ∑ i ∈ s, μ i • q i, ?_, rfl⟩
      exact ih.2 ⟨q, fun i his ↦ hq i (Finset.mem_insert_of_mem his), rfl⟩

/-- Membership in the finite Minkowski sum `∑ i : ι, μ i • subdiffOn U (h i) xStar` is equivalent
to the existence of a family of subgradients `q i ∈ subdiffOn U (h i) xStar` whose `μ`-weighted
linear combination equals `p`. -/
theorem mem_sum_smul_subdiffOn_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {U : Set (EuclideanSpace ℝ (Fin n))} {h : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar p : EuclideanSpace ℝ (Fin n)} {μ : ι → ℝ} :
    p ∈ (∑ i : ι, μ i • subdiffOn U (h i) xStar) ↔
      ∃ q : ι → EuclideanSpace ℝ (Fin n),
        (∀ i, q i ∈ subdiffOn U (h i) xStar) ∧ p = ∑ i : ι, μ i • q i := by
  simpa using mem_finset_sum_smul_subdiffOn_iff (s := Finset.univ) (U := U) (h := h)
    (xStar := xStar) (p := p) (μ := μ)

/-- Helper decomposing any continuous linear functional on `ℝ × (Fin k → ℝ)` in the standard
coordinates. -/
private lemma clm_prod_pi_eval {k : ℕ} (L : ℝ × (Fin k → ℝ) →L[ℝ] ℝ)
    (t : ℝ) (w : Fin k → ℝ) :
    L (t, w) = L (1, 0) * t - ∑ i : Fin k, (-L (0, Pi.single i 1)) * w i := by
  have hw : w = ∑ i : Fin k, w i • (Pi.single i (1 : ℝ) : Fin k → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hdecomp : (t, w) =
      t • ((1 : ℝ), (0 : Fin k → ℝ)) +
        ∑ i : Fin k, w i • ((0 : ℝ), (Pi.single i (1 : ℝ) : Fin k → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simpa [Prod.snd_sum] using hw
  rw [hdecomp, map_add, map_smul, map_sum, smul_eq_mul]
  have hsum : (∑ i : Fin k, L (w i • (0, Pi.single i 1))) =
      -∑ i : Fin k, (-L (0, Pi.single i 1)) * w i := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul]
    ring
  rw [hsum]
  ring

/-- If a finite sum of nonpositive real numbers is nonnegative, every summand is zero. -/
private lemma eq_zero_of_sum_nonneg_of_forall_nonpos {k : ℕ} {f : Fin k → ℝ}
    (hsum : 0 ≤ ∑ i : Fin k, f i) (hle : ∀ i : Fin k, f i ≤ 0) (i : Fin k) :
    f i = 0 := by
  have hsum_zero : ∑ j : Fin k, -f j = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ ↦ neg_nonneg.2 (hle j))
    rw [Finset.sum_neg_distrib]
    linarith
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    neg_nonneg.2 (hle j)).1 hsum_zero i (Finset.mem_univ i)
  linarith

/-- Forward Hahn-Banach separation step for `TotalDiffEq.linear_convex_kkt_iff_of_slater`. -/
private lemma linear_convex_kkt_of_isMinOn_of_slater {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i, ConvexOn ℝ U (h i))
    (hSlater : ∃ xPlus ∈ U, ∀ i, h i xPlus < 0)
    (pStar : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U)
    (hfeas : ∀ i, h i xStar ≤ 0)
    (hmin : IsMinOn (fun z ↦ -⟪pStar, z⟫) {z ∈ U | ∀ i, h i z ≤ 0} xStar) :
    ∃ μ : Fin k → ℝ, (∀ i, 0 ≤ μ i) ∧
      pStar ∈ (∑ i : Fin k, μ i • subdiffOn U (h i) xStar) ∧
      ∀ i, μ i * h i xStar = 0 := by
  let A : Set (ℝ × (Fin k → ℝ)) :=
    {p | ∃ z ∈ U, p.1 < ⟪pStar, z - xStar⟫ ∧ ∀ i, h i z < p.2 i}
  have hA_eq : A = ⋃ z ∈ U, Iio ⟪pStar, z - xStar⟫ ×ˢ Set.pi univ fun i ↦ Ioi (h i z) := by
    ext ⟨t, w⟩
    simp only [A, mem_ofPred_eq, mem_iUnion, exists_prop, mem_prod, mem_Iio, mem_univ_pi, mem_Ioi]
  have hA_open : IsOpen A := by
    rw [hA_eq]
    exact isOpen_biUnion fun _ _ ↦
      isOpen_Iio.prod (isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioi)
  have hA_conv : Convex ℝ A := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hp₂
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hp₁
    obtain ⟨z₁, hz₁, ht₁, hw₁⟩ := hp₁
    obtain ⟨z₂, hz₂, ht₂, hw₂⟩ := hp₂
    refine ⟨a • z₁ + b • z₂, hU_conv hz₁ hz₂ ha hb hab, ?_, fun i ↦ ?_⟩
    · have hsub : a • z₁ + b • z₂ - xStar = a • (z₁ - xStar) + b • (z₂ - xStar) := by
        calc a • z₁ + b • z₂ - xStar
            = a • z₁ + b • z₂ - (a + b) • xStar := by rw [hab, one_smul]
          _ = a • (z₁ - xStar) + b • (z₂ - xStar) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [hsub, inner_add_right, inner_smul_right, inner_smul_right]
      exact add_lt_add (mul_lt_mul_of_pos_left ht₁ ha_pos) (mul_lt_mul_of_pos_left ht₂ hb_pos)
    · calc h i (a • z₁ + b • z₂)
          ≤ a * h i z₁ + b * h i z₂ := (hh i).2 hz₁ hz₂ ha hb hab
        _ < a * p₁.2 i + b * p₂.2 i :=
            add_lt_add (mul_lt_mul_of_pos_left (hw₁ i) ha_pos)
              (mul_lt_mul_of_pos_left (hw₂ i) hb_pos)
  have h0_not_mem : (0 : ℝ × (Fin k → ℝ)) ∉ A := by
    rintro ⟨z, hzU, ht, hw⟩
    have hle : -⟪pStar, xStar⟫ ≤ -⟪pStar, z⟫ := hmin ⟨hzU, fun i ↦ (hw i).le⟩
    simp only [Prod.fst_zero, inner_sub_right] at ht
    linarith
  obtain ⟨L, hsep⟩ := geometric_hahn_banach_open_point hA_conv hA_open h0_not_mem
  let μ₀ : ℝ := L (1, 0)
  let μ : Fin k → ℝ := fun i ↦ -L (0, Pi.single i 1)
  have hL_lt {t : ℝ} {w : Fin k → ℝ} (hmem : (t, w) ∈ A) :
      μ₀ * t - ∑ i : Fin k, μ i * w i < 0 := by
    have hlt := hsep (t, w) hmem
    rw [map_zero, clm_prod_pi_eval] at hlt
    exact hlt
  have hpt_mem : ((-1 : ℝ), fun i ↦ h i xStar + 1) ∈ A :=
    ⟨xStar, hxStar, by simp, fun i ↦ lt_add_one (h i xStar)⟩
  have hμ₀_nonneg : 0 ≤ μ₀ := by
    by_contra! hμ₀_neg
    let w₀ : Fin k → ℝ := fun i ↦ h i xStar + 1
    let S : ℝ := ∑ i : Fin k, μ i * w₀ i
    let t : ℝ := min (-1) ((S + 1) / μ₀)
    have ht_neg : t < 0 := (min_le_left _ _).trans_lt neg_one_lt_zero
    have htA : (t, w₀) ∈ A :=
      ⟨xStar, hxStar, by simpa using ht_neg, fun i ↦ lt_add_one (h i xStar)⟩
    have hge : S + 1 ≤ μ₀ * t := by
      have h1 := mul_le_mul_of_nonpos_left (min_le_right (-1) ((S + 1) / μ₀)) hμ₀_neg.le
      rwa [mul_div_cancel₀ _ hμ₀_neg.ne] at h1
    linarith [hL_lt htA]
  have hμ_nonneg : ∀ j : Fin k, 0 ≤ μ j := by
    intro j
    by_contra! hμj_neg
    let S₀ : ℝ := μ₀ * (-1) - ∑ i : Fin k, μ i * (h i xStar + 1)
    let R : ℝ := max 0 (S₀ / μ j)
    let w : Fin k → ℝ := fun i ↦ (h i xStar + 1) + (Pi.single j R : Fin k → ℝ) i
    have hwA : ((-1 : ℝ), w) ∈ A := by
      refine ⟨xStar, hxStar, by simp, fun i ↦ ?_⟩
      have hpi : 0 ≤ (Pi.single j R : Fin k → ℝ) i := by
        by_cases hij : i = j
        · subst hij; simp [R]
        · simp [hij]
      dsimp [w]
      linarith
    have hsum_w : (∑ i : Fin k, μ i * w i) =
        (∑ i : Fin k, μ i * (h i xStar + 1)) + μ j * R := by
      simp only [w, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hle_R : μ j * R ≤ S₀ := by
      have h1 := mul_le_mul_of_nonpos_left (le_max_right 0 (S₀ / μ j)) hμj_neg.le
      rwa [mul_div_cancel₀ _ hμj_neg.ne] at h1
    linarith [hL_lt hwA]
  have h_ineq : ∀ z ∈ U, μ₀ * ⟪pStar, z - xStar⟫ ≤ ∑ i : Fin k, μ i * h i z := by
    intro z hz
    by_contra! hgt
    let D : ℝ := μ₀ * ⟪pStar, z - xStar⟫ - ∑ i : Fin k, μ i * h i z
    have hD_pos : 0 < D := sub_pos.2 hgt
    let C : ℝ := μ₀ + ∑ i : Fin k, μ i
    have hC_nonneg : 0 ≤ C :=
      add_nonneg hμ₀_nonneg (Finset.sum_nonneg fun i _ ↦ hμ_nonneg i)
    have hC1_pos : 0 < C + 1 := by linarith
    let ε : ℝ := D / (C + 1)
    have hε_pos : 0 < ε := div_pos hD_pos hC1_pos
    have hmem : (⟪pStar, z - xStar⟫ - ε, fun i ↦ h i z + ε) ∈ A :=
      ⟨z, hz, by linarith, fun i ↦ by linarith⟩
    have hexpand : μ₀ * (⟪pStar, z - xStar⟫ - ε) - ∑ i : Fin k, μ i * (h i z + ε) =
        D - ε * C := by
      simp only [D, C, mul_sub, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      ring
    have hεC : ε * C < D := by
      calc ε * C < ε * (C + 1) := mul_lt_mul_of_pos_left (lt_add_one C) hε_pos
        _ = D := div_mul_cancel₀ D hC1_pos.ne'
    linarith [hL_lt hmem]
  have hcomp : ∀ i : Fin k, μ i * h i xStar = 0 :=
    eq_zero_of_sum_nonneg_of_forall_nonpos (by simpa using h_ineq xStar hxStar)
      (fun i ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i) (hfeas i))
  have hμ₀_pos : 0 < μ₀ := by
    rcases eq_or_lt_of_le hμ₀_nonneg with hμ₀_zero | hpos
    · exfalso
      obtain ⟨xPlus, hxPlus_U, hxPlus_neg⟩ := hSlater
      have hsum_nonneg : 0 ≤ ∑ i : Fin k, μ i * h i xPlus := by
        have h1 := h_ineq xPlus hxPlus_U
        rwa [← hμ₀_zero, zero_mul] at h1
      have hμ_zero : ∀ i : Fin k, μ i = 0 := fun i ↦
        (mul_eq_zero.1 (eq_zero_of_sum_nonneg_of_forall_nonpos hsum_nonneg
          (fun j ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg j) (hxPlus_neg j).le) i)).resolve_right
          (hxPlus_neg i).ne
      have hbad := hL_lt hpt_mem
      simp [← hμ₀_zero, hμ_zero] at hbad
    · exact hpos
  let lam : Fin k → ℝ := fun i ↦ μ i / μ₀
  have hlam_nonneg : ∀ i : Fin k, 0 ≤ lam i := fun i ↦ div_nonneg (hμ_nonneg i) hμ₀_pos.le
  refine ⟨lam, hlam_nonneg, ?_, fun i ↦ ?_⟩
  · rw [← subdiffOn_finset_sum_smul hU Finset.univ (fun i _ ↦ hlam_nonneg i)
      (fun i _ ↦ hh i) hxStar, mem_subdiffOn_iff]
    intro y hy
    have hx_sum : ∑ i : Fin k, lam i * h i xStar = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [lam, div_mul_eq_mul_div, hcomp i]
    rw [hx_sum, sub_zero]
    refine ((le_div_iff₀' hμ₀_pos).2 (h_ineq y hy)).trans_eq ?_
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ ↦ (div_mul_eq_mul_div (μ i) μ₀ (h i y)).symm
  · simp only [lam, div_mul_eq_mul_div, hcomp i, zero_div]

/-- Karush-Kuhn-Tucker theorem for minimizing a linear objective `z ↦ -⟪pStar, z⟫` over a convex
inequality system `{z ∈ U | ∀ i, h i z ≤ 0}` on an open convex domain `U` under Slater's condition:
a feasible point `xStar ∈ U` is optimal if and only if there exist nonnegative multipliers `μ`
satisfying the Minkowski subdifferential inclusion `pStar ∈ ∑ i, μ i • subdiffOn U (h i) xStar`
and complementary slackness `∀ i, μ i * h i xStar = 0`. -/
theorem linear_convex_kkt_iff_of_slater {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i, ConvexOn ℝ U (h i))
    (hSlater : ∃ xPlus ∈ U, ∀ i, h i xPlus < 0)
    (pStar : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U)
    (hfeas : ∀ i, h i xStar ≤ 0) :
    IsMinOn (fun z ↦ -⟪pStar, z⟫) {z ∈ U | ∀ i, h i z ≤ 0} xStar ↔
      ∃ μ : Fin k → ℝ, (∀ i, 0 ≤ μ i) ∧
        pStar ∈ (∑ i : Fin k, μ i • subdiffOn U (h i) xStar) ∧
        ∀ i, μ i * h i xStar = 0 := by
  refine ⟨linear_convex_kkt_of_isMinOn_of_slater hU hU_conv hh hSlater pStar hxStar hfeas, ?_⟩
  rintro ⟨μ, hμ_nonneg, hpStar_mem, hcomp⟩ z ⟨hzU, hz_feas⟩
  rw [← subdiffOn_finset_sum_smul hU Finset.univ (fun i _ ↦ hμ_nonneg i)
    (fun i _ ↦ hh i) hxStar, mem_subdiffOn_iff] at hpStar_mem
  have hsub := hpStar_mem z hzU
  have hx_zero : ∑ i : Fin k, μ i * h i xStar = 0 :=
    Finset.sum_eq_zero fun i _ ↦ hcomp i
  have hz_nonpos : ∑ i : Fin k, μ i * h i z ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hμ_nonneg i) (hz_feas i)
  rw [inner_sub_right, hx_zero, sub_zero] at hsub
  change -⟪pStar, xStar⟫ ≤ -⟪pStar, z⟫
  linarith

/-- Explicit subgradient-tuple formulation of `TotalDiffEq.linear_convex_kkt_iff_of_slater`. -/
theorem linear_convex_kkt_exists_subgradient_iff_of_slater {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i, ConvexOn ℝ U (h i))
    (hSlater : ∃ xPlus ∈ U, ∀ i, h i xPlus < 0)
    (pStar : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U)
    (hfeas : ∀ i, h i xStar ≤ 0) :
    IsMinOn (fun z ↦ -⟪pStar, z⟫) {z ∈ U | ∀ i, h i z ≤ 0} xStar ↔
      ∃ μ : Fin k → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, μ i * h i xStar = 0) ∧
        ∃ q : Fin k → EuclideanSpace ℝ (Fin n),
          (∀ i, q i ∈ subdiffOn U (h i) xStar) ∧ pStar = ∑ i : Fin k, μ i • q i := by
  rw [linear_convex_kkt_iff_of_slater hU hU_conv hh hSlater pStar hxStar hfeas]
  refine exists_congr fun μ ↦ and_congr_right fun _ ↦ ?_
  rw [mem_sum_smul_subdiffOn_iff, and_comm]

/-- Inner-product maximization phrasing of `TotalDiffEq.linear_convex_kkt_iff_of_slater`:
`⟪pStar, z⟫ ≤ ⟪pStar, xStar⟫` holds for all feasible `z ∈ U` if and only if the KKT conditions
hold at `xStar`. -/
theorem linear_convex_max_inner_iff_of_slater {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i, ConvexOn ℝ U (h i))
    (hSlater : ∃ xPlus ∈ U, ∀ i, h i xPlus < 0)
    (pStar : EuclideanSpace ℝ (Fin n))
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U)
    (hfeas : ∀ i, h i xStar ≤ 0) :
    (∀ z ∈ U, (∀ i, h i z ≤ 0) → ⟪pStar, z⟫ ≤ ⟪pStar, xStar⟫) ↔
      ∃ μ : Fin k → ℝ, (∀ i, 0 ≤ μ i) ∧
        pStar ∈ (∑ i : Fin k, μ i • subdiffOn U (h i) xStar) ∧
        ∀ i, μ i * h i xStar = 0 := by
  rw [← linear_convex_kkt_iff_of_slater hU hU_conv hh hSlater pStar hxStar hfeas]
  constructor
  · intro h z hz
    exact neg_le_neg (h z hz.1 hz.2)
  · intro h z hzU hz_feas
    exact neg_le_neg_iff.1 (h ⟨hzU, hz_feas⟩)

end LinearConvexKKT

/-! ### 2. Sublevel Geometry and Level-Set Normality of Regular Solutions -/

section SublevelGeometry

/-- Any regular solution `u` on `V` relative to an ambient set `U` is also a regular solution on
`V` relative to `V` itself. -/
theorem IsRegularSolution.of_domain_self {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u) :
    IsRegularSolution V g V u := by
  obtain ⟨hnorm, hconn, hmono⟩ := isRegularSolution_iff.1 hu
  obtain ⟨hV, _, hLip, hman, hnvf, hext, hgrad⟩ := isNormalSolution_iff.1 hnorm
  exact isRegularSolution_iff.2
    ⟨isNormalSolution_iff.2 ⟨hV, Subset.rfl, hLip, hman, hnvf, hext, hgrad⟩, hconn, hmono⟩

/-- For a normal solution `u` on `V`, every strict sublevel set `{x ∈ V | u x < c}` is open. -/
theorem isOpen_strictSublevel_of_isNormalSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsNormalSolution U g V u) (c : ℝ) :
    IsOpen {x ∈ V | u x < c} := by
  have heq : {x ∈ V | u x < c} = V ∩ u ⁻¹' Iio c := rfl
  rw [heq]
  exact hu.continuousOn.isOpen_inter_preimage hu.isOpen isOpen_Iio

/-- For a regular solution `u` on `V` and any `x ∈ V`, moving by small `t > 0` in direction `-g x`
stays in `V` and strictly decreases `u`, while moving in direction `+g x` stays in `V` and strictly
increases `u`. -/
theorem exists_ray_step_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      x - t • g x ∈ V ∧ u (x - t • g x) < u x ∧
      x + t • g x ∈ V ∧ u x < u (x + t • g x) := by
  obtain ⟨hnorm, _, hreg⟩ := isRegularSolution_iff.1 hu
  obtain ⟨δ, hδ, hmono⟩ := hreg x hx
  have hcont : Continuous (fun t : ℝ ↦ x + t • g x) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hnhds : (fun t : ℝ ↦ x + t • g x) ⁻¹' V ∈ 𝓝 (0 : ℝ) := by
    refine hcont.continuousAt.tendsto.eventually (hnorm.isOpen.mem_nhds ?_)
    simpa using hx
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 hnhds
  let ε : ℝ := min δ r
  have hε : 0 < ε := lt_min hδ hr
  refine ⟨ε, hε, fun t ht ↦ ?_⟩
  have ht_lt_δ : t < δ := ht.2.trans_le (min_le_left _ _)
  have ht_lt_r : t < r := ht.2.trans_le (min_le_right _ _)
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hneg_mem : -t ∈ Ioo (-δ) δ := ⟨neg_lt_neg ht_lt_δ, (neg_lt_zero.2 ht.1).trans hδ⟩
  have hpos_mem : t ∈ Ioo (-δ) δ := ⟨(neg_lt_zero.2 hδ).trans ht.1, ht_lt_δ⟩
  have hsub_eq : x - t • g x = x + (-t) • g x := by rw [neg_smul, sub_eq_add_neg]
  have hneg_V : x - t • g x ∈ V := by
    rw [hsub_eq]
    exact hrV (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht_lt_r)
  have hpos_V : x + t • g x ∈ V :=
    hrV (by simpa [Real.dist_eq, abs_of_pos ht.1] using ht_lt_r)
  have hlt_neg : u (x - t • g x) < u x := by
    rw [hsub_eq]
    simpa using hmono hneg_mem h0_mem (neg_lt_zero.2 ht.1)
  have hlt_pos : u x < u (x + t • g x) := by
    simpa using hmono h0_mem hpos_mem ht.1
  exact ⟨hneg_V, hlt_neg, hpos_V, hlt_pos⟩

/-- Every nonstrict sublevel set `{x ∈ V | u x ≤ c}` of a regular solution `u` is contained in the
closure of the strict sublevel set `{x ∈ V | u x < c}`. -/
theorem sublevel_subset_closure_strictSublevel_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u) (c : ℝ) :
    {x ∈ V | u x ≤ c} ⊆ closure {x ∈ V | u x < c} := by
  rintro x ⟨hxV, hux⟩
  obtain ⟨ε, hε, hray⟩ := exists_ray_step_of_isRegularSolution hu hxV
  rw [Metric.mem_closure_iff]
  intro r hr
  have hden_pos : 0 < 2 * (‖g x‖ + 1) := by positivity
  let t : ℝ := min (ε / 2) (r / (2 * (‖g x‖ + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hε) (div_pos hr hden_pos)
  have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨hyV, huy, -, -⟩ := hray t ⟨ht_pos, ht_lt⟩
  refine ⟨x - t • g x, ⟨hyV, huy.trans_le hux⟩, ?_⟩
  rw [dist_eq_norm, show x - (x - t • g x) = t • g x by abel, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht_pos]
  calc t * ‖g x‖
      ≤ (r / (2 * (‖g x‖ + 1))) * (‖g x‖ + 1) :=
        mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
          (norm_nonneg _) (div_pos hr hden_pos).le
    _ = r / 2 := by field_simp
    _ < r := half_lt_self hr

/-- Inside `V`, the closure of `{x ∈ V | u x < c}` coincides with `{x ∈ V | u x ≤ c}` for any
regular solution `u`. -/
theorem inter_closure_strictSublevel_eq_sublevel_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u) (c : ℝ) :
    V ∩ closure {x ∈ V | u x < c} = {x ∈ V | u x ≤ c} := by
  refine Subset.antisymm ?_ fun x hx ↦
    ⟨hx.1, sublevel_subset_closure_strictSublevel_of_isRegularSolution hu c hx⟩
  rintro x ⟨hxV, hxcl⟩
  refine ⟨hxV, ?_⟩
  have hnorm := (isRegularSolution_iff.1 hu).1
  have hcont : ContinuousAt u x :=
    (hnorm.continuousOn x hxV).continuousAt (hnorm.isOpen.mem_nhds hxV)
  rw [mem_closure_iff_nhdsWithin_neBot] at hxcl
  have hev : ∀ᶠ y in 𝓝[{y ∈ V | u y < c}] x, u y ≤ c :=
    eventually_nhdsWithin_of_forall fun _ hy ↦ hy.2.le
  exact le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- For any `xStar ∈ V`, the strict sublevel set `{x ∈ V | u x < u xStar}` of a regular solution is
nonempty. -/
theorem strictSublevel_nonempty_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ V) :
    {x ∈ V | u x < u xStar}.Nonempty := by
  obtain ⟨ε, hε, hray⟩ := exists_ray_step_of_isRegularSolution hu hxStar
  obtain ⟨hyV, huy, -, -⟩ := hray (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  exact ⟨xStar - (ε / 2) • g xStar, hyV, huy⟩

/-- No point `xStar ∈ V` lies in the interior of its own lower contour set
`{x ∈ V | u x ≤ u xStar}` for a regular solution `u`. -/
theorem notMem_interior_sublevel_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ V) :
    xStar ∉ interior {x ∈ V | u x ≤ u xStar} := by
  intro hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hint)
  obtain ⟨ε, hε, hray⟩ := exists_ray_step_of_isRegularSolution hu hxStar
  have hden_pos : 0 < 2 * (‖g xStar‖ + 1) := by positivity
  let t : ℝ := min (ε / 2) (r / (2 * (‖g xStar‖ + 1)))
  have ht_pos : 0 < t := lt_min (half_pos hε) (div_pos hr hden_pos)
  have ht_lt : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  obtain ⟨-, -, -, hgt⟩ := hray t ⟨ht_pos, ht_lt⟩
  have hmem_ball : xStar + t • g xStar ∈ ball xStar r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht_pos]
    calc t * ‖g xStar‖
        ≤ (r / (2 * (‖g xStar‖ + 1))) * (‖g xStar‖ + 1) :=
          mul_le_mul (min_le_right _ _) (le_add_of_nonneg_right zero_le_one)
            (norm_nonneg _) (div_pos hr hden_pos).le
      _ = r / 2 := by field_simp
      _ < r := half_lt_self hr
  exact not_le_of_gt hgt (hball hmem_ball).2

/-- For a regular solution `u` on `V`, the interior of `{x ∈ V | u x ≤ c}` equals the strict
sublevel set `{x ∈ V | u x < c}`. -/
theorem interior_sublevel_eq_strictSublevel_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u) (c : ℝ) :
    interior {x ∈ V | u x ≤ c} = {x ∈ V | u x < c} := by
  refine Subset.antisymm ?_
    (interior_maximal (fun _ hx ↦ ⟨hx.1, hx.2.le⟩)
      (isOpen_strictSublevel_of_isNormalSolution (isRegularSolution_iff.1 hu).1 c))
  intro x hx
  obtain ⟨hxV, hux⟩ := interior_subset hx
  refine ⟨hxV, lt_of_le_of_ne hux fun heq ↦ ?_⟩
  subst heq
  exact notMem_interior_sublevel_of_isRegularSolution hu hxV hx

/-- Every `xStar ∈ V` lies in the frontier of its lower contour set `{x ∈ V | u x ≤ u xStar}` for a
regular solution `u`. -/
theorem mem_frontier_sublevel_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ V) :
    xStar ∈ frontier {x ∈ V | u x ≤ u xStar} :=
  ⟨subset_closure ⟨hxStar, le_rfl⟩, notMem_interior_sublevel_of_isRegularSolution hu hxStar⟩

/-- Every `xStar ∈ V` lies in the frontier of its strict sublevel set `{x ∈ V | u x < u xStar}` for
a regular solution `u`. -/
theorem mem_frontier_strictSublevel_of_isRegularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ V) :
    xStar ∈ frontier {x ∈ V | u x < u xStar} := by
  refine ⟨sublevel_subset_closure_strictSublevel_of_isRegularSolution hu (u xStar)
    ⟨hxStar, le_rfl⟩, fun hint ↦ ?_⟩
  exact lt_irrefl (u xStar) (interior_subset hint).2

/-- Any nonzero vector `p` satisfying `⟪p, xStar⟫ ≤ ⟪p, y⟫` across the strict sublevel set
`{y ∈ V | u y < u xStar}` of a regular solution `u` is a negative scalar multiple `(-b) • g xStar`
with `b > 0`. -/
theorem exists_pos_neg_smul_of_forall_strictSublevel_inner_le {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ V)
    (hg_ne : g xStar ≠ 0)
    {p : EuclideanSpace ℝ (Fin n)} (hp_ne : p ≠ 0)
    (hp_supp : ∀ y ∈ V, u y < u xStar → ⟪p, xStar⟫ ≤ ⟪p, y⟫) :
    ∃ b : ℝ, 0 < b ∧ p = (-b) • g xStar := by
  have hcl_supp : closure {y ∈ V | u y < u xStar} ⊆ {z | ⟪p, xStar⟫ ≤ ⟪p, z⟫} :=
    closure_minimal (fun y hy ↦ hp_supp y hy.1 hy.2)
      (isClosed_le continuous_const (continuous_const.inner continuous_id))
  let X : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ V | u y = u xStar}
  have hxStarX : xStar ∈ X := ⟨hxStar, rfl⟩
  have hX_supp : ∀ z ∈ X, ⟪p, xStar⟫ ≤ ⟪p, z⟫ := fun z hz ↦
    hcl_supp (sublevel_subset_closure_strictSublevel_of_isRegularSolution hu (u xStar)
      ⟨hz.1, hz.2.le⟩)
  obtain ⟨hnorm, _, _⟩ := isRegularSolution_iff.1 hu
  obtain ⟨_, _, _, hman, hnvf, _, _⟩ := isNormalSolution_iff.1 hnorm
  have hX_sub : IsEuclideanSubmanifold 1 (n - 1) X := hman (u xStar)
  have hg_orth : ∀ v ∈ euclideanTangentSpace X xStar, ⟪g xStar, v⟫ = 0 :=
    (isNormalVectorField_iff.1 (hnvf (u xStar))) xStar hxStarX
  have hp_orth : ∀ v ∈ euclideanTangentSpace X xStar, ⟪p, v⟫ = 0 := by
    intro v hv
    obtain ⟨ε, c, hε, hc_cd, hc_maps, hc0, hderiv⟩ :=
      exists_c1_curve_of_mem_euclideanTangentSpace hX_sub hxStarX hv
    have hc_diff : DifferentiableAt ℝ c 0 :=
      (hc_cd.contDiffAt (Ioo_mem_nhds (neg_lt_zero.2 hε) hε)).differentiableAt one_ne_zero
    have hc_hd : HasDerivAt c v 0 := hderiv ▸ hc_diff.hasDerivAt
    have hφ_hd : HasDerivAt (fun t : ℝ ↦ ⟪p, c t⟫) ⟪p, v⟫ 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p).inner ℝ hc_hd
    have hmin : IsLocalMin (fun t : ℝ ↦ ⟪p, c t⟫) 0 := by
      refine Filter.eventually_of_mem (Ioo_mem_nhds (neg_lt_zero.2 hε) hε) fun t ht ↦ ?_
      change ⟪p, c 0⟫ ≤ ⟪p, c t⟫
      rw [hc0]
      exact hX_supp (c t) (hc_maps ht)
    exact hmin.hasDerivAt_eq_zero hφ_hd
  obtain ⟨a, rfl⟩ := exists_smul_of_orthogonal_codim_one hX_sub hxStarX hg_ne hg_orth hp_orth
  have ha_ne : a ≠ 0 := fun ha0 ↦ hp_ne (by simp [ha0])
  obtain ⟨ε, hε, hray⟩ := exists_ray_step_of_isRegularSolution hu hxStar
  obtain ⟨hyV, huy, -, -⟩ := hray (ε / 2) ⟨half_pos hε, half_lt_self hε⟩
  have hle := hp_supp (xStar - (ε / 2) • g xStar) hyV huy
  simp only [inner_sub_right, inner_smul_right, inner_smul_left, real_inner_self_eq_norm_sq,
    starRingEnd_apply, star_trivial] at hle
  have hprod_nonpos : (ε / 2) * (a * ‖g xStar‖ ^ 2) ≤ 0 := by linarith
  have hgnorm_pos : 0 < ‖g xStar‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hg_ne)
  have ha_nonpos : a ≤ 0 := by
    by_contra! ha_pos
    linarith [mul_pos (half_pos hε) (mul_pos ha_pos hgnorm_pos)]
  have ha_neg : a < 0 := lt_of_le_of_ne ha_nonpos ha_ne
  exact ⟨-a, neg_pos.2 ha_neg, by simp⟩

end SublevelGeometry

/-! ### 3. Quasiconvex Regular TDE KKT Theorem and Half-Space Minimization Corollaries -/

section QuasiconvexKKT

/-- Karush-Kuhn-Tucker theorem for minimizing a quasiconvex regular solution `u` to the total
differential equation on an open convex set `U` subject to convex inequality constraints
`h i x ≤ 0` under Slater's condition: `xStar ∈ U` is a feasible minimizer if and only if
`∀ i, h i xStar ≤ 0` and there exist multipliers `lam i ≥ 0` with
`-g xStar ∈ ∑ i, lam i • subdiffOn U (h i) xStar` and `∀ i, lam i * h i xStar = 0`. -/
theorem quasiconvex_tde_kkt_iff {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i, ConvexOn ℝ U (h i))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg0 : ∀ x ∈ U, g x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g U u)
    (hu_qc : QuasiconvexOn ℝ U u)
    (hSlater : ∃ xPlus ∈ U, ∀ i, h i xPlus < 0)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ((∀ i, h i xStar ≤ 0) ∧ IsMinOn u {x ∈ U | ∀ i, h i x ≤ 0} xStar) ↔
      (∀ i, h i xStar ≤ 0) ∧
        ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧
          -g xStar ∈ (∑ i : Fin k, lam i • subdiffOn U (h i) xStar) ∧
          ∀ i, lam i * h i xStar = 0 := by
  let C₁ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | u x < u xStar}
  let C₂ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | ∀ i, h i x ≤ 0}
  let L : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ U | u x ≤ u xStar}
  have hC₁_open : IsOpen C₁ :=
    isOpen_strictSublevel_of_isNormalSolution (isRegularSolution_iff.1 hu).1 (u xStar)
  have hC₁_ne : C₁.Nonempty := strictSublevel_nonempty_of_isRegularSolution hu hxStar
  have hC₁_conv : Convex ℝ C₁ := hu_qc.convex_lt (u xStar)
  have hL_conv : Convex ℝ L := hu_qc (u xStar)
  have hC₂_conv : Convex ℝ C₂ := by
    intro x hx y hy a b ha hb hab
    refine ⟨hU_conv hx.1 hy.1 ha hb hab, fun i ↦ ?_⟩
    calc h i (a • x + b • y)
        ≤ a * h i x + b * h i y := (hh i).2 hx.1 hy.1 ha hb hab
      _ ≤ 0 := add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 i))
          (mul_nonpos_of_nonneg_of_nonpos hb (hy.2 i))
  constructor
  · rintro ⟨hfeas, hmin⟩
    refine ⟨hfeas, ?_⟩
    have hxStar_C₂ : xStar ∈ C₂ := ⟨hxStar, hfeas⟩
    have hdisj : Disjoint C₂ C₁ := Set.disjoint_left.2 fun z hz hy ↦
      not_lt_of_ge (hmin hz) hy.2
    obtain ⟨pStar, M, hpStar_ne, hle_C₂, hge_C₁⟩ :=
      exists_hyperplane_sep_of_disjoint_convex ⟨xStar, hxStar_C₂⟩ hC₁_ne hC₂_conv hC₁_conv hdisj
    have hle_M : ⟪pStar, xStar⟫ ≤ M := hle_C₂ xStar hxStar_C₂
    have hcl_C₁ : closure C₁ ⊆ {y | M ≤ ⟪pStar, y⟫} :=
      closure_minimal (fun y hy ↦ hge_C₁ y hy)
        (isClosed_le continuous_const (continuous_const.inner continuous_id))
    have hge_M : M ≤ ⟪pStar, xStar⟫ :=
      hcl_C₁ (sublevel_subset_closure_strictSublevel_of_isRegularSolution hu (u xStar)
        ⟨hxStar, le_rfl⟩)
    have hM_eq : ⟪pStar, xStar⟫ = M := le_antisymm hle_M hge_M
    have hlin_min : IsMinOn (fun z ↦ -⟪pStar, z⟫) C₂ xStar := fun z hz ↦
      neg_le_neg (hM_eq ▸ hle_C₂ z hz)
    obtain ⟨μ, hμ_nonneg, hpStar_sub, hμ_comp⟩ :=
      (linear_convex_kkt_iff_of_slater hU hU_conv hh hSlater pStar hxStar hfeas).1 hlin_min
    obtain ⟨b, hb_pos, hpStar_eq⟩ :=
      exists_pos_neg_smul_of_forall_strictSublevel_inner_le hu hxStar (hg0 xStar hxStar) hpStar_ne
        fun y hyU huy ↦ hM_eq.le.trans (hge_C₁ y ⟨hyU, huy⟩)
    obtain ⟨q, hq_mem, hpStar_sum⟩ := mem_sum_smul_subdiffOn_iff.1 hpStar_sub
    let lam : Fin k → ℝ := fun i ↦ b⁻¹ * μ i
    refine ⟨lam, fun i ↦ mul_nonneg (inv_nonneg.2 hb_pos.le) (hμ_nonneg i), ?_, fun i ↦ ?_⟩
    · refine mem_sum_smul_subdiffOn_iff.2 ⟨q, hq_mem, ?_⟩
      have hgx : -g xStar = b⁻¹ • pStar := by
        rw [hpStar_eq, neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hb_pos.ne', one_smul]
      rw [hgx, hpStar_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ smul_smul _ _ _
    · dsimp [lam]
      rw [mul_assoc, hμ_comp i, mul_zero]
  · rintro ⟨hfeas, lam, hlam_nonneg, hg_sub, hlam_comp⟩
    refine ⟨hfeas, ?_⟩
    let pStar : EuclideanSpace ℝ (Fin n) := -g xStar
    have hpStar_ne : pStar ≠ 0 := neg_ne_zero.2 (hg0 xStar hxStar)
    have hlin_min : IsMinOn (fun z ↦ -⟪pStar, z⟫) C₂ xStar :=
      (linear_convex_kkt_iff_of_slater hU hU_conv hh hSlater pStar hxStar hfeas).2
        ⟨lam, hlam_nonneg, hg_sub, hlam_comp⟩
    obtain ⟨qStar, hqStar_ne, hqStar_supp⟩ :=
      exists_supporting_hyperplane_of_mem_frontier (C := L) ⟨xStar, hxStar, le_rfl⟩ hL_conv
        (mem_frontier_sublevel_of_isRegularSolution hu hxStar)
    obtain ⟨b, hb_pos, hqStar_eq⟩ :=
      exists_pos_neg_smul_of_forall_strictSublevel_inner_le hu hxStar (hg0 xStar hxStar) hqStar_ne
        fun y hyU huy ↦ hqStar_supp y ⟨hyU, huy.le⟩
    have hqStar_p : qStar = b • pStar := by
      simp [pStar, hqStar_eq, neg_smul]
    have hpStar_L : ∀ x ∈ L, ⟪pStar, xStar⟫ ≤ ⟪pStar, x⟫ := by
      intro x hxL
      have hle := hqStar_supp x hxL
      rw [hqStar_p, inner_smul_left, inner_smul_left] at hle
      exact le_of_mul_le_mul_left hle hb_pos
    have hpStar_C₁ : ∀ y ∈ C₁, ⟪pStar, xStar⟫ < ⟪pStar, y⟫ := by
      intro y hyC₁
      have hle : ⟪pStar, xStar⟫ ≤ ⟪pStar, y⟫ := hpStar_L y ⟨hyC₁.1, hyC₁.2.le⟩
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hC₁_open y hyC₁
      have hpnorm_pos : 0 < ‖pStar‖ := norm_pos_iff.2 hpStar_ne
      let s : ℝ := (r / 2) / ‖pStar‖
      have hs_pos : 0 < s := div_pos (half_pos hr) hpnorm_pos
      let w : EuclideanSpace ℝ (Fin n) := y - s • pStar
      have hw_C₁ : w ∈ C₁ := hball <| by
        rw [mem_ball, dist_eq_norm, show w - y = -(s • pStar) by simp [w], norm_neg,
          norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, div_mul_cancel₀ _ hpnorm_pos.ne']
        exact half_lt_self hr
      have hw_ge : ⟪pStar, xStar⟫ ≤ ⟪pStar, w⟫ := hpStar_L w ⟨hw_C₁.1, hw_C₁.2.le⟩
      rw [show ⟪pStar, w⟫ = ⟪pStar, y⟫ - s * ‖pStar‖ ^ 2 by
        simp [w, inner_sub_right, inner_smul_right]] at hw_ge
      have hpos : 0 < s * ‖pStar‖ ^ 2 := mul_pos hs_pos (sq_pos_of_pos hpnorm_pos)
      linarith
    intro z hzC₂
    change u xStar ≤ u z
    by_contra! hlt
    have hz_le : ⟪pStar, z⟫ ≤ ⟪pStar, xStar⟫ := neg_le_neg_iff.1 (hlin_min hzC₂)
    have hz_gt : ⟪pStar, xStar⟫ < ⟪pStar, z⟫ := hpStar_C₁ z ⟨hzC₂.1, hlt⟩
    linarith

/-- Explicit subgradient-tuple corollary of `TotalDiffEq.quasiconvex_tde_kkt_iff`. -/
theorem quasiconvex_tde_kkt_exists_subgradient_iff {n k : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hU_conv : Convex ℝ U)
    {h : Fin k → EuclideanSpace ℝ (Fin n) → ℝ} (hh : ∀ i, ConvexOn ℝ U (h i))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg0 : ∀ x ∈ U, g x ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g U u)
    (hu_qc : QuasiconvexOn ℝ U u)
    (hSlater : ∃ xPlus ∈ U, ∀ i, h i xPlus < 0)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ((∀ i, h i xStar ≤ 0) ∧ IsMinOn u {x ∈ U | ∀ i, h i x ≤ 0} xStar) ↔
      (∀ i, h i xStar ≤ 0) ∧
        ∃ lam : Fin k → ℝ, (∀ i, 0 ≤ lam i) ∧ (∀ i, lam i * h i xStar = 0) ∧
          ∃ q : Fin k → EuclideanSpace ℝ (Fin n),
            (∀ i, q i ∈ subdiffOn U (h i) xStar) ∧
            -g xStar = ∑ i : Fin k, lam i • q i := by
  rw [quasiconvex_tde_kkt_iff hU hU_conv hh hg0 hu hu_qc hSlater hxStar]
  refine and_congr_right fun _ ↦ exists_congr fun lam ↦ and_congr_right fun _ ↦ ?_
  rw [mem_sum_smul_subdiffOn_iff, and_comm]

/-- Single-affine-constraint optimality corollary of `TotalDiffEq.quasiconvex_tde_kkt_iff`:
if `u` is a quasiconvex regular solution on an open convex set `V`, then every `x ∈ V` minimizes
`u` over the supporting half-space `{y ∈ V | ⟪g x, x⟫ ≤ ⟪g x, y⟫}`. -/
theorem isMinOn_halfspace_of_quasiconvex_regularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_conv : Convex ℝ V)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg0 : ∀ z ∈ U, g z ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    (hu_qc : QuasiconvexOn ℝ V u)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) :
    IsMinOn u {y ∈ V | ⟪g x, x⟫ ≤ ⟪g x, y⟫} x := by
  have hVU : V ⊆ U := (isRegularSolution_iff.1 hu).1.subset
  have hgV : ∀ z ∈ V, g z ≠ 0 := fun z hz ↦ hg0 z (hVU hz)
  have hg_ne : g x ≠ 0 := hgV x hx
  let h₁ : Fin 1 → EuclideanSpace ℝ (Fin n) → ℝ := fun _ z ↦ ⟪-g x, z - x⟫
  have hh₁_conv : ∀ i : Fin 1, ConvexOn ℝ V (h₁ i) := by
    intro _
    refine ⟨hV_conv, fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
    have hcomb : a • z₁ + b • z₂ - x = a • (z₁ - x) + b • (z₂ - x) := by
      calc a • z₁ + b • z₂ - x
          = a • z₁ + b • z₂ - (a + b) • x := by rw [hab, one_smul]
        _ = a • (z₁ - x) + b • (z₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
    dsimp [h₁]
    rw [hcomb, inner_add_right, inner_smul_right, inner_smul_right]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x hx
  have hgnorm_pos : 0 < ‖g x‖ := norm_pos_iff.2 hg_ne
  let t : ℝ := (r / 2) / ‖g x‖
  have ht_pos : 0 < t := div_pos (half_pos hr) hgnorm_pos
  have hxPlus_V : x + t • g x ∈ V := hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos, div_mul_cancel₀ _ hgnorm_pos.ne']
    exact half_lt_self hr
  have hSlater : ∃ xPlus ∈ V, ∀ i : Fin 1, h₁ i xPlus < 0 := by
    refine ⟨x + t • g x, hxPlus_V, fun _ ↦ ?_⟩
    dsimp [h₁]
    rw [add_sub_cancel_left, inner_neg_left, inner_smul_right, real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (mul_pos ht_pos (sq_pos_of_pos hgnorm_pos))
  have hkkt := (quasiconvex_tde_kkt_iff hV hV_conv hh₁_conv hgV hu.of_domain_self hu_qc
    hSlater hx).2
  have hsub : subdiffOn V (h₁ 0) x = {-g x} :=
    subdiffOn_inner_sub_const hV (-g x) x hx
  have hmin : IsMinOn u {z ∈ V | ∀ i : Fin 1, h₁ i z ≤ 0} x := by
    refine (hkkt ⟨fun _ ↦ by simp [h₁], fun _ ↦ 1, fun _ ↦ zero_le_one, ?_,
      fun _ ↦ by simp [h₁]⟩).2
    refine mem_sum_smul_subdiffOn_iff.2 ⟨fun _ ↦ -g x, fun i ↦ ?_, by simp⟩
    rw [Fin.eq_zero i, hsub]
    exact mem_singleton (-g x)
  intro y ⟨hyV, hy_in⟩
  refine hmin ⟨hyV, fun _ ↦ ?_⟩
  dsimp [h₁]
  rw [inner_neg_left, inner_sub_right]
  linarith

/-- Half-space monotonicity of a quasiconvex regular solution `u` on an open convex domain `V`:
if `x, y ∈ V` satisfy `⟪g x, x⟫ ≤ ⟪g x, y⟫`, then `u x ≤ u y`. -/
theorem le_of_inner_ge_of_quasiconvex_regularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_conv : Convex ℝ V)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg0 : ∀ z ∈ U, g z ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    (hu_qc : QuasiconvexOn ℝ V u)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (hy : y ∈ V)
    (hinner : ⟪g x, x⟫ ≤ ⟪g x, y⟫) :
    u x ≤ u y :=
  isMinOn_halfspace_of_quasiconvex_regularSolution hV hV_conv hg0 hu hu_qc hx ⟨hy, hinner⟩

/-- Strict half-space monotonicity of a strictly quasiconvex regular solution `u` on an open
convex domain `V`: if distinct points `x ≠ y` in `V` satisfy `⟪g x, x⟫ ≤ ⟪g x, y⟫`, then
`u x < u y`. -/
theorem lt_of_inner_ge_of_strictQuasiconvex_regularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg0 : ∀ z ∈ U, g z ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    (hu_sqc : StrictQuasiconvexOn ℝ V u)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ V) (hy : y ∈ V)
    (hne : x ≠ y) (hinner : ⟪g x, x⟫ ≤ ⟪g x, y⟫) :
    u x < u y := by
  have hV_conv : Convex ℝ V := (strictQuasiconvexOn_def ℝ V u).1 hu_sqc |>.1
  let C : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ V | ⟪g x, x⟫ ≤ ⟪g x, z⟫}
  have hC_conv : Convex ℝ C := by
    intro z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨hV_conv hz₁.1 hz₂.1 ha hb hab, ?_⟩
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    calc ⟪g x, x⟫ = (a + b) * ⟪g x, x⟫ := by rw [hab, one_mul]
      _ = a * ⟪g x, x⟫ + b * ⟪g x, x⟫ := add_mul a b _
      _ ≤ a * ⟪g x, z₁⟫ + b * ⟪g x, z₂⟫ :=
          add_le_add (mul_le_mul_of_nonneg_left hz₁.2 ha) (mul_le_mul_of_nonneg_left hz₂.2 hb)
  have hmin_x : IsMinOn u C x :=
    isMinOn_halfspace_of_quasiconvex_regularSolution hV hV_conv hg0 hu hu_sqc.quasiconvexOn hx
  have hxC : x ∈ C := ⟨hx, le_rfl⟩
  have hyC : y ∈ C := ⟨hy, hinner⟩
  refine lt_of_le_of_ne (hmin_x hyC) fun heq ↦ hne ?_
  have hmin_y : IsMinOn u C y := fun z hz ↦ heq ▸ hmin_x hz
  exact hu_sqc.eq_of_isMinOn (C := C) (fun _ hz ↦ hz.1) hC_conv hxC hyC hmin_x hmin_y

end QuasiconvexKKT

end TotalDiffEq

end Papers.arxiv_2512_24218
