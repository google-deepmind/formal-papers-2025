module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon,
   "Bounding User Contributions for User-Level Differentially Private Mean Estimation",
   arXiv:2502.04749 (v5), https://arxiv.org/abs/2502.04749v5. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04749.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\ell_1$-Projections Onto $\Delta_\alpha$ and $\mathsf{A}_{\alpha,\beta}$

This module formalizes Section III-A (through `\label{eq:maxclip}`) and Appendix A
(`app-projection.tex`) of V. Arvind Rameshwar and Anshoo Tandon,
*Bounding User Contributions for User-Level Differentially Private Mean Estimation*
(`arXiv:2502.04749v5`):

1. **Characterization of $\ell_1$-projections onto $\Delta_\alpha$**
   (Lemma III.1 `\label{lem:proj1}` and Appendix A Proposition A.1 `\label{prop:proj1}`):
   - for $\mathbf{a} \in \Delta_\alpha$, the unique $\ell_1$-projection onto $\Delta_\alpha$ is
     $\mathbf{a}$ (`isL1Projection_simplex_of_mem_iff`);
   - for $\mathbf{a} \in \Delta_U \setminus \Delta_\alpha$ ($0 \le \alpha \le U$), any
     $\ell_1$-projection $\mathbf{y}$ onto $\Delta_\alpha$ satisfies $\lVert \mathbf{y}\rVert_1 =
     \alpha$ and $y_i \le a_i$ for all $i \in [d]$ (`isL1Projection_simplex_of_not_mem`);
   - the set $\mathcal{S} = \{\mathbf{z} \in \delta_\alpha : \forall i, z_i \le a_i\}$
     (`simplexProjSet`) is convex (`convex_simplexProjSet`), equals $\delta_\alpha$ when
     $a_i \ge \alpha$ for all $i$ (`simplexProjSet_eq_simplexBoundary`), admits a Carathéodory
     $d$-point representation (`caratheodory_simplexProjSet`), has constant $\ell_1$-distance
     $\lVert \mathbf{a} - \mathbf{z}\rVert_1 = \lVert \mathbf{a}\rVert_1 - \alpha$
     (`l1Norm_sub_eq_of_mem_simplexProjSet`), and is necessary and sufficient for
     $\ell_1$-projection onto $\Delta_\alpha$ (`isL1Projection_simplex_iff_mem_simplexProjSet`),
     with the radial projection $\frac{\alpha}{\lVert \mathbf{a}\rVert_1}\mathbf{a}$
     (`radialSimplexProj`) as an explicit canonical witness (`isL1Projection_radialSimplexProj`).
2. **$\ell_1$-projections onto the annulus $\mathsf{A}_{\alpha,\beta}$ and Figure 1**:
   - explicit canonical annulus projection `canonicalAnnulusProj`
     (`isL1Projection_canonicalAnnulusProj`);
   - worst-case single-sample clipping error over $\Delta_U$,
     $\sup_{\mathbf{x} \in \Delta_U} \lVert \mathsf{A}_{\alpha,\beta}(\mathbf{x}) -
     \mathbf{x}\rVert_1 = \max\{\alpha, U - \beta\}$ (`sSup_l1Norm_canonicalAnnulusProj_sub`);
   - verification of the two-dimensional annulus projection example in Figure 1
     (`fig_proj_point_one`, `fig_proj_point_two`).

## Main declarations

- `Papers.arxiv_2502_04749.simplexProjSet`,
  `Papers.arxiv_2502_04749.caratheodory_simplexProjSet`,
  `Papers.arxiv_2502_04749.l1Norm_sub_eq_of_mem_simplexProjSet`,
  `Papers.arxiv_2502_04749.radialSimplexProj`,
  `Papers.arxiv_2502_04749.isL1Projection_simplex_of_not_mem`,
  `Papers.arxiv_2502_04749.isL1Projection_simplex_iff_mem_simplexProjSet`
- `Papers.arxiv_2502_04749.canonicalAnnulusProj`,
  `Papers.arxiv_2502_04749.isL1Projection_canonicalAnnulusProj`,
  `Papers.arxiv_2502_04749.isL1Projection_annulus_dim_one_iff`,
  `Papers.arxiv_2502_04749.sSup_l1Norm_canonicalAnnulusProj_sub`,
  `Papers.arxiv_2502_04749.sSup_l1Norm_isL1Projection_annulus_sub`,
  `Papers.arxiv_2502_04749.fig_proj_point_one`, `Papers.arxiv_2502_04749.fig_proj_point_two`

## Source correspondence

- `bounding.tex:84-90` (Lemma III.1 `\label{lem:proj1}`): `isL1Projection_simplex_of_mem_iff`,
  `isL1Projection_simplex_of_not_mem`.
- `app-projection.tex:4-22` (Proposition A.1 `\label{prop:proj1}`): `simplexProjSet`,
  `convex_simplexProjSet`, `simplexProjSet_eq_simplexBoundary`, `caratheodory_simplexProjSet`,
  `l1Norm_sub_convexComb_eq`, `l1Norm_sub_eq_of_mem_simplexProjSet`,
  `isL1Projection_simplex_iff_mem_simplexProjSet`, `radialSimplexProj`,
  `isL1Projection_radialSimplexProj`.
- `bounding.tex:8-62, 97-100` (Figure 1 `\label{fig:proj}` and `\label{eq:maxclip}`):
  `canonicalAnnulusProj`, `isL1Projection_canonicalAnnulusProj`,
  `isL1Projection_annulus_dim_one_iff`, `sSup_l1Norm_canonicalAnnulusProj_sub`,
  `sSup_l1Norm_isL1Projection_annulus_sub`, `fig_proj_point_one`, `fig_proj_point_two`.

## Formalization Notes

None in the projection characterization of Subsection III-A and Appendix A.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2502_04749

/-! ### Appendix A & Lemma III.1: Characterizing $\ell_1$-projections onto $\Delta_\alpha$ -/

/-- The subset $\mathcal{S} := \{\mathbf{z} \in \delta_\alpha : z_i \le a_i \text{ for all }
i \in [d]\}$ of the simplex boundary $\delta_\alpha$ consisting of vectors dominated coordinatewise
by $\mathbf{a}$. -/
def simplexProjSet (d : ℕ) (α : ℝ) (a : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {z ∈ simplexBoundary d α | ∀ i : Fin d, z i ≤ a i}

/-- Unfolding formula for `simplexProjSet`. -/
lemma simplexProjSet_def (d : ℕ) (α : ℝ) (a : Fin d → ℝ) :
    simplexProjSet d α a = {z ∈ simplexBoundary d α | ∀ i : Fin d, z i ≤ a i} := by
  unfold simplexProjSet; rfl

/-- Membership characterization for `simplexProjSet`. -/
@[simp, grind =]
lemma mem_simplexProjSet_iff {d : ℕ} {α : ℝ} {a z : Fin d → ℝ} :
    z ∈ simplexProjSet d α a ↔
      (∀ i : Fin d, 0 ≤ z i) ∧ ∑ i : Fin d, z i = α ∧ ∀ i : Fin d, z i ≤ a i := by
  simp [simplexProjSet_def, and_assoc]

/-- The set $\mathcal{S} = \mathrm{simplexProjSet}\ d\ \alpha\ \mathbf{a}$ is a convex subset of
$\mathbb{R}^d$. -/
lemma convex_simplexProjSet (d : ℕ) (α : ℝ) (a : Fin d → ℝ) :
    Convex ℝ (simplexProjSet d α a) := by
  intro x hx y hy u v hu hv huv
  rw [mem_simplexProjSet_iff] at hx hy ⊢
  have hbd := convex_simplexBoundary d α (mem_simplexBoundary_mk hx.1 hx.2.1)
    (mem_simplexBoundary_mk hy.1 hy.2.1) hu hv huv
  refine ⟨simplexBoundary_nonneg hbd, simplexBoundary_sum_eq hbd, fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    u * x i + v * y i ≤ u * a i + v * a i :=
      add_le_add (mul_le_mul_of_nonneg_left (hx.2.2 i) hu)
        (mul_le_mul_of_nonneg_left (hy.2.2 i) hv)
    _ = (u + v) * a i := by ring
    _ = a i := by rw [huv, one_mul]

/-- When $a_i \ge \alpha$ for all $i \in [d]$, $\mathcal{S} = \delta_\alpha$. -/
lemma simplexProjSet_eq_simplexBoundary {d : ℕ} {α : ℝ} {a : Fin d → ℝ}
    (ha : ∀ i : Fin d, α ≤ a i) :
    simplexProjSet d α a = simplexBoundary d α := by
  ext z
  simp only [mem_simplexProjSet_iff, mem_simplexBoundary_iff]
  refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, fun i ↦ ?_⟩⟩
  have hle : z i ≤ ∑ j : Fin d, z j :=
    Finset.single_le_sum (fun j _ ↦ h.1 j) (Finset.mem_univ i)
  exact (hle.trans_eq h.2).trans (ha i)

/-- Carathéodory $d$-point representation on $\mathcal{S} \subseteq \delta_\alpha$ ($d \ge 1$):
because $\mathcal{S}$ lies in the $(d - 1)$-dimensional affine hyperplane
$\{\mathbf{z} \in \mathbb{R}^d : \sum_{i=1}^d z_i = \alpha\}$, every point
$\mathbf{z} \in \mathcal{S}$ can be written as a convex combination
$\mathbf{z} = \sum_{k=1}^d \lambda_k \mathbf{z}_k$ of $d$ points
$\mathbf{z}_1, \ldots, \mathbf{z}_d \in \mathcal{S}$. -/
theorem caratheodory_simplexProjSet {d : ℕ} [NeZero d] {α : ℝ} {a z : Fin d → ℝ}
    (hz : z ∈ simplexProjSet d α a) :
    ∃ (Z : Fin d → (Fin d → ℝ)) (lam : Fin d → ℝ),
      (∀ k : Fin d, Z k ∈ simplexProjSet d α a) ∧
      (∀ k : Fin d, 0 ≤ lam k) ∧
      ∑ k : Fin d, lam k = 1 ∧
      ∑ k : Fin d, lam k • Z k = z := by
  classical
  have hz_hull : z ∈ convexHull ℝ (simplexProjSet d α a) := subset_convexHull ℝ _ hz
  rw [convexHull_eq_union] at hz_hull
  simp only [mem_iUnion, exists_prop] at hz_hull
  rcases hz_hull with ⟨t, ht_sub, ht_ind, hz_t⟩
  have ht_ne : t.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [h] at hz_t
  obtain ⟨z₀, hz₀⟩ := ht_ne
  let φ : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i : Fin d, x i
      map_add' := fun x y ↦ Finset.sum_add_distrib
      map_smul' := fun c x ↦ by simp [Finset.mul_sum] }
  have hker : vectorSpan ℝ (Set.range ((↑) : t → (Fin d → ℝ))) ≤ LinearMap.ker φ := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr ?_
    rintro v ⟨y₁, ⟨x₁, rfl⟩, y₂, ⟨x₂, rfl⟩, rfl⟩
    have hy₁S : (x₁ : Fin d → ℝ) ∈ simplexProjSet d α a := ht_sub x₁.2
    have hy₂S : (x₂ : Fin d → ℝ) ∈ simplexProjSet d α a := ht_sub x₂.2
    rw [mem_simplexProjSet_iff] at hy₁S hy₂S
    change ∑ i : Fin d, ((x₁ : Fin d → ℝ) i - (x₂ : Fin d → ℝ) i) = 0
    rw [Finset.sum_sub_distrib, hy₁S.2.1, hy₂S.2.1, sub_self]
  have hrange : LinearMap.range φ = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro r
    refine ⟨fun i : Fin d ↦ if i = 0 then r else 0, ?_⟩
    simp [φ]
  have hfinrank_ker : Module.finrank ℝ (LinearMap.ker φ) + 1 = d := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin,
      add_comm] at h
    exact h
  have hcard_le : t.card ≤ d := by
    have h1 := ht_ind.card_le_finrank_succ
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → (Fin d → ℝ)))) ≤
        Module.finrank ℝ (LinearMap.ker φ) := Submodule.finrank_mono hker
    simp only [Fintype.card_coe] at h1
    omega
  rw [Finset.mem_convexHull'] at hz_t
  rcases hz_t with ⟨w, hw_nonneg, hw_sum, hw_eq⟩
  let e : Fin t.card ≃ t := t.equivFin.symm
  let Z : Fin d → (Fin d → ℝ) := fun k ↦
    if hk : k.1 < t.card then (e ⟨k.1, hk⟩ : Fin d → ℝ) else z₀
  let lam : Fin d → ℝ := fun k ↦
    if hk : k.1 < t.card then w (e ⟨k.1, hk⟩ : Fin d → ℝ) else 0
  have hZ_mem : ∀ k : Fin d, Z k ∈ simplexProjSet d α a := by
    intro k
    dsimp only [Z]
    split_ifs with hk
    · exact ht_sub (e ⟨k.1, hk⟩).2
    · exact ht_sub hz₀
  have hlam_nonneg : ∀ k : Fin d, 0 ≤ lam k := by
    intro k
    dsimp only [lam]
    split_ifs with hk
    · exact hw_nonneg _ (e ⟨k.1, hk⟩).2
    · exact le_rfl
  let fCast : Fin t.card → Fin d := fun j ↦ ⟨j.1, j.2.trans_le hcard_le⟩
  have hfCast_inj : Function.Injective fCast := by
    intro j₁ j₂ h
    dsimp only [fCast] at h
    exact Fin.ext (Fin.mk.inj h)
  let S : Finset (Fin d) := Finset.univ.image fCast
  have hnot_mem_S : ∀ k : Fin d, k ∉ S → ¬ k.1 < t.card := by
    intro k hk hlt
    exact hk (Finset.mem_image.mpr ⟨⟨k.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
  have hlam_sum : ∑ k : Fin d, lam k = 1 := by
    have hsub : ∑ k : Fin d, lam k = ∑ k ∈ S, lam k := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_).symm
      simp [lam, hnot_mem_S k hk]
    rw [hsub, Finset.sum_image fun j₁ _ j₂ _ h ↦ hfCast_inj h]
    have hsimp : ∑ j : Fin t.card, lam (fCast j) = ∑ j : Fin t.card, w (e j : Fin d → ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [lam, fCast, j.2]
    rw [hsimp]
    have he_eq : (∑ j : Fin t.card, w (e j : Fin d → ℝ)) = ∑ y ∈ t, w y := by
      rw [← Finset.sum_coe_sort t w]
      exact Equiv.sum_comp e fun y : t ↦ w (y : Fin d → ℝ)
    rw [he_eq, hw_sum]
  have hZ_comb : ∑ k : Fin d, lam k • Z k = z := by
    have hsub : ∑ k : Fin d, lam k • Z k = ∑ k ∈ S, lam k • Z k := by
      refine (Finset.sum_subset (Finset.subset_univ S) fun k _ hk ↦ ?_).symm
      simp [lam, hnot_mem_S k hk]
    rw [hsub, Finset.sum_image fun j₁ _ j₂ _ h ↦ hfCast_inj h]
    have hsimp :
        (∑ j : Fin t.card, lam (fCast j) • Z (fCast j)) =
          ∑ j : Fin t.card, w (e j : Fin d → ℝ) • (e j : Fin d → ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [lam, Z, fCast, j.2]
    rw [hsimp]
    have he_eq :
        (∑ j : Fin t.card, w (e j : Fin d → ℝ) • (e j : Fin d → ℝ)) =
          ∑ y ∈ t, w y • y := by
      rw [← Finset.sum_coe_sort t (fun y ↦ w y • y)]
      exact Equiv.sum_comp e fun y : t ↦ w (y : Fin d → ℝ) • (y : Fin d → ℝ)
    rw [he_eq, hw_eq]
  exact ⟨Z, lam, hZ_mem, hlam_nonneg, hlam_sum, hZ_comb⟩

/-- For any points $\mathbf{z}_1, \ldots, \mathbf{z}_m \in \mathcal{S}$ and convex weights
$\lambda_k \ge 0$ with $\sum_{k=1}^m \lambda_k = 1$, the convex combination
$\mathbf{z} = \sum_{k=1}^m \lambda_k \mathbf{z}_k$ satisfies
$\lVert \mathbf{a} - \mathbf{z}\rVert_1 = \lVert \mathbf{a}\rVert_1 - \alpha$. -/
theorem l1Norm_sub_convexComb_eq {d m : ℕ} {U α : ℝ} {a : Fin d → ℝ}
    (ha : a ∈ simplex d U) {z : Fin m → (Fin d → ℝ)}
    (hz : ∀ k : Fin m, z k ∈ simplexProjSet d α a)
    {lam : Fin m → ℝ} (hlam_nonneg : ∀ k : Fin m, 0 ≤ lam k)
    (hlam_sum : ∑ k : Fin m, lam k = 1) :
    l1Norm (a - ∑ k : Fin m, lam k • z k) = l1Norm a - α := by
  have hmem : (∑ k : Fin m, lam k • z k) ∈ simplexProjSet d α a :=
    (convex_simplexProjSet d α a).sum_mem (fun k _ ↦ hlam_nonneg k) hlam_sum (fun k _ ↦ hz k)
  rw [mem_simplexProjSet_iff] at hmem
  rw [l1Norm_def, l1Norm_eq_sum_of_mem_simplex ha]
  have hpt : ∀ i : Fin d,
      |a i - (∑ k : Fin m, lam k • z k) i| = a i - (∑ k : Fin m, lam k • z k) i :=
    fun i ↦ abs_of_nonneg (sub_nonneg.mpr (hmem.2.2 i))
  simp_rw [Pi.sub_apply, hpt, Finset.sum_sub_distrib, hmem.2.1]

/-- For any $\mathbf{z} \in \mathcal{S}$, the $\ell_1$-distance
$\lVert \mathbf{a} - \mathbf{z}\rVert_1$ equals the constant
$\lVert \mathbf{a}\rVert_1 - \alpha$ (Appendix A, Proposition A.1 `\label{prop:proj1}`). -/
theorem l1Norm_sub_eq_of_mem_simplexProjSet {d : ℕ} {U α : ℝ} {a z : Fin d → ℝ}
    (ha : a ∈ simplex d U) (hz : z ∈ simplexProjSet d α a) :
    l1Norm (a - z) = l1Norm a - α := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have ha0 : a = 0 := Subsingleton.elim a 0
    have hz0 : z = 0 := Subsingleton.elim z 0
    have hα : α = 0 := by simpa [hz0] using (mem_simplexProjSet_iff.mp hz).2.1.symm
    simp [ha0, hz0, hα]
  · have _ : NeZero d := ⟨hd.ne'⟩
    obtain ⟨Z, lam, hZ, hlam_nonneg, hlam_sum, rfl⟩ := caratheodory_simplexProjSet hz
    exact l1Norm_sub_convexComb_eq ha hZ hlam_nonneg hlam_sum

/-- The canonical radial projection onto $\Delta_\alpha$: returns $\mathbf{a}$ if
$\mathbf{a} \in \Delta_\alpha$, and $\frac{\alpha}{\lVert \mathbf{a}\rVert_1} \mathbf{a}$ if
$\mathbf{a} \notin \Delta_\alpha$. -/
noncomputable def radialSimplexProj {d : ℕ} (α : ℝ) (a : Fin d → ℝ) : Fin d → ℝ :=
  if l1Norm a ≤ α then a else (α / l1Norm a) • a

/-- Unfolding formula for `radialSimplexProj`. -/
lemma radialSimplexProj_def {d : ℕ} (α : ℝ) (a : Fin d → ℝ) :
    radialSimplexProj α a = if l1Norm a ≤ α then a else (α / l1Norm a) • a := by
  unfold radialSimplexProj; rfl

/-- When $\mathbf{a} \in \Delta_\alpha$, `radialSimplexProj α a = a`. -/
@[simp]
lemma radialSimplexProj_of_mem {d : ℕ} {α : ℝ} {a : Fin d → ℝ} (ha : a ∈ simplex d α) :
    radialSimplexProj α a = a := by
  rw [radialSimplexProj_def,
    ite_eq_left_iff.mpr fun h ↦ False.elim (h (l1Norm_le_of_mem_simplex ha))]

/-- When $\mathbf{a} \in \Delta_U \setminus \Delta_\alpha$ and $0 \le \alpha$, the radial
projection $\frac{\alpha}{\lVert \mathbf{a}\rVert_1}\mathbf{a}$ belongs to
$\mathcal{S} = \mathrm{simplexProjSet}\ d\ \alpha\ \mathbf{a}$. -/
lemma radialSimplexProj_mem_simplexProjSet {d : ℕ} {U α : ℝ} {a : Fin d → ℝ}
    (hα : 0 ≤ α) (haU : a ∈ simplex d U) (haα : a ∉ simplex d α) :
    radialSimplexProj α a ∈ simplexProjSet d α a := by
  have hsum_eq : l1Norm a = ∑ i : Fin d, a i := l1Norm_eq_sum_of_mem_simplex haU
  have hgt : α < l1Norm a := by
    rw [hsum_eq]
    by_contra hle
    exact haα (mem_simplex_mk (simplex_nonneg haU) (not_lt.mp hle))
  have hpos : 0 < l1Norm a := hα.trans_lt hgt
  rw [radialSimplexProj_def, ite_eq_right_iff.mpr fun h ↦ False.elim (hgt.not_ge h),
    mem_simplexProjSet_iff]
  refine ⟨fun i ↦ mul_nonneg (div_nonneg hα hpos.le) (simplex_nonneg haU i), ?_, fun i ↦ ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hsum_eq]
    exact div_mul_cancel₀ α hpos.ne'
  · simp only [Pi.smul_apply, smul_eq_mul]
    have hdiv_le : α / l1Norm a ≤ 1 := (div_le_one hpos).mpr hgt.le
    calc
      (α / l1Norm a) * a i ≤ 1 * a i := mul_le_mul_of_nonneg_right hdiv_le (simplex_nonneg haU i)
      _ = a i := one_mul (a i)

/-- Every $\mathbf{b} \in \Delta_\alpha$ satisfies
$\lVert \mathbf{a}\rVert_1 - \alpha \le \lVert \mathbf{a} - \mathbf{b}\rVert_1$ for
$\mathbf{a} \in \Delta_U$. -/
lemma l1Norm_sub_ge_of_mem_simplex {d : ℕ} {U α : ℝ} {a b : Fin d → ℝ}
    (ha : a ∈ simplex d U) (hb : b ∈ simplex d α) :
    l1Norm a - α ≤ l1Norm (a - b) := by
  rw [l1Norm_eq_sum_of_mem_simplex ha, l1Norm_def]
  have h1 : ∑ i : Fin d, a i - α ≤ ∑ i : Fin d, (a i - b i) := by
    rw [Finset.sum_sub_distrib]
    linarith [simplex_sum_le hb]
  have h2 : ∑ i : Fin d, (a i - b i) ≤ ∑ i : Fin d, |a i - b i| :=
    Finset.sum_le_sum fun i _ ↦ le_abs_self (a i - b i)
  exact h1.trans h2

/-- If $\mathbf{a} \in \Delta_\alpha$, then $\mathbf{y}$ is an $\ell_1$-projection of $\mathbf{a}$
onto $\Delta_\alpha$ if and only if $\mathbf{y} = \mathbf{a}$. -/
theorem isL1Projection_simplex_of_mem_iff {d : ℕ} {α : ℝ} {a y : Fin d → ℝ}
    (ha : a ∈ simplex d α) :
    IsL1Projection (simplex d α) a y ↔ y = a :=
  isL1Projection_of_mem_iff ha

/-- If $\mathbf{a} \in \Delta_U \setminus \Delta_\alpha$ with $0 \le \alpha \le U$, then any
$\ell_1$-projection $\mathbf{y}$ of $\mathbf{a}$ onto $\Delta_\alpha$ must satisfy
$\lVert \mathbf{y}\rVert_1 = \alpha$ and $y_i \le a_i$ for all $i \in [d]$
(Lemma III.1 `\label{lem:proj1}`). -/
theorem isL1Projection_simplex_of_not_mem {d : ℕ} {U α : ℝ} {a y : Fin d → ℝ}
    (hα : 0 ≤ α) (haU : a ∈ simplex d U) (haα : a ∉ simplex d α)
    (hy : IsL1Projection (simplex d α) a y) :
    l1Norm y = α ∧ ∀ i : Fin d, y i ≤ a i := by
  have hrad_mem : radialSimplexProj α a ∈ simplexProjSet d α a :=
    radialSimplexProj_mem_simplexProjSet hα haU haα
  have hrad_simplex : radialSimplexProj α a ∈ simplex d α :=
    simplexBoundary_subset_simplex (mem_simplexBoundary_mk (mem_simplexProjSet_iff.mp hrad_mem).1
      (mem_simplexProjSet_iff.mp hrad_mem).2.1)
  have hle_rad : l1Norm (a - y) ≤ l1Norm a - α := by
    calc
      l1Norm (a - y) ≤ l1Norm (a - radialSimplexProj α a) := isL1Projection_le hy hrad_simplex
      _ = l1Norm a - α := l1Norm_sub_eq_of_mem_simplexProjSet haU hrad_mem
  have hge : l1Norm a - α ≤ l1Norm (a - y) :=
    l1Norm_sub_ge_of_mem_simplex haU (isL1Projection_mem hy)
  have hEq_dist : l1Norm (a - y) = l1Norm a - α := le_antisymm hle_rad hge
  have hy_mem := isL1Projection_mem hy
  have hsum_y_le : ∑ i : Fin d, y i ≤ α := simplex_sum_le hy_mem
  have hsum_sub_le : ∑ i : Fin d, (a i - y i) ≤ ∑ i : Fin d, |a i - y i| :=
    Finset.sum_le_sum fun i _ ↦ le_abs_self (a i - y i)
  have hsum_a : l1Norm a = ∑ i : Fin d, a i := l1Norm_eq_sum_of_mem_simplex haU
  have hchain : ∑ i : Fin d, a i - α ≤ ∑ i : Fin d, (a i - y i) := by
    rw [Finset.sum_sub_distrib]
    linarith
  have hdef : ∑ i : Fin d, |a i - y i| = l1Norm (a - y) := (l1Norm_def (a - y)).symm
  have hchain_eq : ∑ i : Fin d, (a i - y i) = ∑ i : Fin d, a i - α := by
    have h1 : ∑ i : Fin d, |a i - y i| = ∑ i : Fin d, a i - α := by
      rw [hdef, hEq_dist, hsum_a]
    linarith
  have hsum_y_eq : ∑ i : Fin d, y i = α := by
    rw [Finset.sum_sub_distrib] at hchain_eq
    linarith
  have habs_sum_eq : ∑ i : Fin d, |a i - y i| = ∑ i : Fin d, (a i - y i) := by
    rw [hdef, hEq_dist, hsum_a, hchain_eq]
  have hpt : ∀ i ∈ (Finset.univ : Finset (Fin d)), a i - y i = |a i - y i| :=
    (Finset.sum_eq_sum_iff_of_le fun i _ ↦ le_abs_self (a i - y i)).mp habs_sum_eq.symm
  refine ⟨by rw [l1Norm_eq_sum_of_mem_simplex hy_mem, hsum_y_eq], fun i ↦ ?_⟩
  have hi := hpt i (Finset.mem_univ i)
  have hnonneg : 0 ≤ a i - y i := by
    rw [hi]
    exact abs_nonneg (a i - y i)
  linarith

/-- For $\mathbf{a} \in \Delta_U \setminus \Delta_\alpha$ and $0 \le \alpha \le U$, $\mathbf{y}$
is an $\ell_1$-projection of $\mathbf{a}$ onto $\Delta_\alpha$ if and only if
$\mathbf{y} \in \mathcal{S} = \mathrm{simplexProjSet}\ d\ \alpha\ \mathbf{a}$. -/
theorem isL1Projection_simplex_iff_mem_simplexProjSet {d : ℕ} {U α : ℝ} {a y : Fin d → ℝ}
    (hα : 0 ≤ α) (haU : a ∈ simplex d U) (haα : a ∉ simplex d α) :
    IsL1Projection (simplex d α) a y ↔ y ∈ simplexProjSet d α a := by
  constructor
  · intro hy
    obtain ⟨hnorm, hle⟩ := isL1Projection_simplex_of_not_mem hα haU haα hy
    rw [mem_simplexProjSet_iff]
    exact ⟨simplex_nonneg (isL1Projection_mem hy),
      by rwa [← l1Norm_eq_sum_of_mem_simplex (isL1Projection_mem hy)], hle⟩
  · intro hy
    rw [mem_simplexProjSet_iff] at hy
    refine isL1Projection_mk (mem_simplex_mk hy.1 hy.2.1.le) fun b hb ↦ ?_
    rw [l1Norm_sub_eq_of_mem_simplexProjSet haU (mem_simplexProjSet_iff.mpr hy)]
    exact l1Norm_sub_ge_of_mem_simplex haU hb

/-- For every $\mathbf{a} \in \Delta_U$ and $0 \le \alpha \le U$, the canonical radial projection
`radialSimplexProj α a` is an $\ell_1$-projection of $\mathbf{a}$ onto $\Delta_\alpha$. -/
theorem isL1Projection_radialSimplexProj {d : ℕ} {U α : ℝ} {a : Fin d → ℝ}
    (hα : 0 ≤ α) (haU : a ∈ simplex d U) :
    IsL1Projection (simplex d α) a (radialSimplexProj α a) := by
  by_cases haα : a ∈ simplex d α
  · rw [radialSimplexProj_of_mem haα, isL1Projection_simplex_of_mem_iff haα]
  · rw [isL1Projection_simplex_iff_mem_simplexProjSet hα haU haα]
    exact radialSimplexProj_mem_simplexProjSet hα haU haα

/-! ### $\ell_1$-Projections onto the annulus $\mathsf{A}_{\alpha,\beta}$ and Figure 1 -/

/-- Last coordinate index in `Fin d` for $d \ge 1$. -/
def lastIdx (d : ℕ) [NeZero d] : Fin d :=
  ⟨d - 1, Nat.sub_lt (NeZero.pos d) zero_lt_one⟩

/-- For $d \ge 2$, the first coordinate $0$ and last coordinate `lastIdx d` are distinct. -/
lemma zero_ne_lastIdx {d : ℕ} [NeZero d] (hd : 2 ≤ d) : (0 : Fin d) ≠ lastIdx d := by
  unfold lastIdx
  intro hEq
  have hv : (0 : ℕ) = d - 1 := congrArg Fin.val hEq
  omega

/-- Coordinate basis vector at coordinate `k` with weight `c`. -/
def singleVec {d : ℕ} (k : Fin d) (c : ℝ) : Fin d → ℝ :=
  fun i ↦ if i = k then c else 0

/-- Coordinate evaluation of `singleVec`. -/
@[simp]
lemma singleVec_apply {d : ℕ} (k : Fin d) (c : ℝ) (i : Fin d) :
    singleVec k c i = if i = k then c else 0 := by
  unfold singleVec; rfl

/-- For $c \ge 0$, `singleVec k c` lies on the simplex boundary $\delta_c$. -/
lemma singleVec_mem_simplexBoundary {d : ℕ} (k : Fin d) {c : ℝ} (hc : 0 ≤ c) :
    singleVec k c ∈ simplexBoundary d c := by
  rw [mem_simplexBoundary_iff]
  refine ⟨fun i ↦ by simp only [singleVec_apply]; split_ifs <;> linarith, ?_⟩
  simp [singleVec_apply]

/-- For $0 \le c \le M$, `singleVec k c` lies in the simplex $\Delta_M$. -/
lemma singleVec_mem_simplex {d : ℕ} (k : Fin d) {c M : ℝ} (hc : 0 ≤ c) (hcM : c ≤ M) :
    singleVec k c ∈ simplex d M :=
  simplex_mono hcM (simplexBoundary_subset_simplex (singleVec_mem_simplexBoundary k hc))

/-- The $\ell_1$-norm of `singleVec k c` is $|c|$. -/
@[simp]
lemma l1Norm_singleVec {d : ℕ} (k : Fin d) (c : ℝ) :
    l1Norm (singleVec k c) = |c| := by
  rw [l1Norm_def, Finset.sum_eq_single k]
  · simp [singleVec_apply]
  · intro i _ hik
    simp [singleVec_apply, hik]
  · simp

/-- For any $\mathbf{x} \in \Delta_U$ and $\mathbf{y} \in \mathsf{A}_{\alpha,\beta}$ with
$0 \le \alpha \le \beta \le U$,
$\max\{\alpha - \lVert \mathbf{x}\rVert_1, 0, \lVert \mathbf{x}\rVert_1 - \beta\} \le
\lVert \mathbf{x} - \mathbf{y}\rVert_1$. -/
lemma max_sub_le_l1Norm_sub_of_mem_annulus {d : ℕ} {U α β : ℝ} (hαβ : α ≤ β)
    {x y : Fin d → ℝ} (hx : x ∈ simplex d U) (hy : y ∈ annulus d α β) :
    max (α - l1Norm x) (max 0 (l1Norm x - β)) ≤ l1Norm (x - y) := by
  rw [mem_annulus_iff hαβ] at hy
  have hx_sum : l1Norm x = ∑ i : Fin d, x i := l1Norm_eq_sum_of_mem_simplex hx
  have h_upper : l1Norm x - β ≤ l1Norm (x - y) :=
    l1Norm_sub_ge_of_mem_simplex hx (mem_simplex_mk hy.1 hy.2.2)
  have h_lower : α - l1Norm x ≤ l1Norm (x - y) := by
    rw [hx_sum, l1Norm_sub_comm, l1Norm_def]
    have h1 : α - ∑ i : Fin d, x i ≤ ∑ i : Fin d, (y i - x i) := by
      rw [Finset.sum_sub_distrib]
      linarith [hy.2.1]
    have h2 : ∑ i : Fin d, (y i - x i) ≤ ∑ i : Fin d, |y i - x i| :=
      Finset.sum_le_sum fun i _ ↦ le_abs_self (y i - x i)
    exact h1.trans h2
  exact max_le h_lower (max_le (l1Norm_nonneg (x - y)) h_upper)

/-- Explicit canonical $\ell_1$-projection of $\mathbf{x} \in \mathbb{R}^d$ onto the annulus
$\mathsf{A}_{\alpha,\beta}$ ($d \ge 1$):
- if $\mathbf{x} = 0$, returns `singleVec (lastIdx d) α`;
- if $0 < \lVert \mathbf{x}\rVert_1 < \alpha$, returns
  $(\alpha / \lVert \mathbf{x}\rVert_1) \mathbf{x}$;
- if $\alpha \le \lVert \mathbf{x}\rVert_1 \le \beta$, returns $\mathbf{x}$;
- if $\lVert \mathbf{x}\rVert_1 > \beta$, returns
  $(\beta / \lVert \mathbf{x}\rVert_1) \mathbf{x}$. -/
noncomputable def canonicalAnnulusProj {d : ℕ} [NeZero d] (α β : ℝ) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  if l1Norm x < α then
    if l1Norm x = 0 then
      singleVec (lastIdx d) α
    else
      (α / l1Norm x) • x
  else if l1Norm x ≤ β then
    x
  else
    (β / l1Norm x) • x

/-- Unfolding formula for `canonicalAnnulusProj`. -/
lemma canonicalAnnulusProj_def {d : ℕ} [NeZero d] (α β : ℝ) (x : Fin d → ℝ) :
    canonicalAnnulusProj α β x =
      if l1Norm x < α then
        if l1Norm x = 0 then singleVec (lastIdx d) α else (α / l1Norm x) • x
      else if l1Norm x ≤ β then x else (β / l1Norm x) • x := by
  unfold canonicalAnnulusProj; rfl

/-- For $0 \le \alpha \le \beta \le U$ and $\mathbf{x} \in \Delta_U$,
`canonicalAnnulusProj α β x` lies in $\mathsf{A}_{\alpha,\beta}$. -/
lemma canonicalAnnulusProj_mem_annulus {d : ℕ} [NeZero d] {U α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) {x : Fin d → ℝ} (hx : x ∈ simplex d U) :
    canonicalAnnulusProj α β x ∈ annulus d α β := by
  have hx_sum : l1Norm x = ∑ i : Fin d, x i := l1Norm_eq_sum_of_mem_simplex hx
  rw [canonicalAnnulusProj_def]
  split_ifs with hlt hzero hle
  · exact simplexBoundary_left_subset_annulus (singleVec_mem_simplexBoundary (lastIdx d) hα)
  · have hpos : 0 < l1Norm x := lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm hzero)
    refine simplexBoundary_left_subset_annulus (mem_simplexBoundary_mk (fun i ↦ ?_) ?_)
    · exact mul_nonneg (div_nonneg hα hpos.le) (simplex_nonneg hx i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hx_sum]
      exact div_mul_cancel₀ α hpos.ne'
  · rw [mem_annulus_iff hαβ]
    exact ⟨simplex_nonneg hx, by linarith [not_lt.mp hlt], by linarith⟩
  · have hgt : β < l1Norm x := not_le.mp hle
    have hpos : 0 < l1Norm x := (hα.trans hαβ).trans_lt hgt
    refine simplexBoundary_right_subset_annulus hαβ (mem_simplexBoundary_mk (fun i ↦ ?_) ?_)
    · exact mul_nonneg (div_nonneg (hα.trans hαβ) hpos.le) (simplex_nonneg hx i)
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hx_sum]
      exact div_mul_cancel₀ β hpos.ne'

/-- Exact $\ell_1$-distance formula for `canonicalAnnulusProj`: for $0 \le \alpha \le \beta$
and any $\mathbf{x} \in \mathbb{R}^d$,
$\lVert \mathbf{x} - \mathrm{canonicalAnnulusProj}\ \alpha\ \beta\ \mathbf{x}\rVert_1 =
\max\{\alpha - \lVert \mathbf{x}\rVert_1, \max\{0, \lVert \mathbf{x}\rVert_1 - \beta\}\}$. -/
lemma l1Norm_sub_canonicalAnnulusProj {d : ℕ} [NeZero d] {α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (x : Fin d → ℝ) :
    l1Norm (x - canonicalAnnulusProj α β x) =
      max (α - l1Norm x) (max 0 (l1Norm x - β)) := by
  rw [canonicalAnnulusProj_def]
  split_ifs with hlt hzero hle
  · have hx0 : x = 0 := (l1Norm_eq_zero_iff x).mp hzero
    rw [hzero, hx0, zero_sub, l1Norm_neg, l1Norm_singleVec, abs_of_nonneg hα, sub_zero]
    have hmax1 : max (0 : ℝ) (0 - β) = 0 := max_eq_left (by linarith)
    rw [hmax1, max_eq_left hα]
  · have hpos : 0 < l1Norm x := lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm hzero)
    have hsub : x - (α / l1Norm x) • x = (1 - α / l1Norm x) • x := by
      ext i; simp [sub_mul, one_mul]
    have h1_lt : 1 < α / l1Norm x := (one_lt_div hpos).mpr hlt
    rw [hsub, l1Norm_smul, abs_of_neg (by linarith), neg_sub, sub_mul, one_mul,
      div_mul_cancel₀ α hpos.ne']
    have hmax1 : max (0 : ℝ) (l1Norm x - β) = 0 := max_eq_left (by linarith)
    rw [hmax1, max_eq_left (by linarith)]
  · rw [sub_self, l1Norm_zero]
    have hge : α ≤ l1Norm x := not_lt.mp hlt
    have hmax1 : max (0 : ℝ) (l1Norm x - β) = 0 := max_eq_left (by linarith)
    rw [hmax1, max_eq_right (by linarith)]
  · have hgt : β < l1Norm x := not_le.mp hle
    have hpos : 0 < l1Norm x := (hα.trans hαβ).trans_lt hgt
    have hsub : x - (β / l1Norm x) • x = (1 - β / l1Norm x) • x := by
      ext i; simp [sub_mul, one_mul]
    have hdiv_lt : β / l1Norm x < 1 := (div_lt_one hpos).mpr hgt
    rw [hsub, l1Norm_smul, abs_of_pos (by linarith), sub_mul, one_mul,
      div_mul_cancel₀ β hpos.ne']
    have hmax1 : max (0 : ℝ) (l1Norm x - β) = l1Norm x - β := max_eq_right (by linarith)
    rw [hmax1, max_eq_right (by linarith)]

/-- For every $\mathbf{x} \in \Delta_U$ and $0 \le \alpha \le \beta \le U$,
`canonicalAnnulusProj α β x` is an $\ell_1$-projection of $\mathbf{x}$ onto
$\mathsf{A}_{\alpha,\beta}$. -/
theorem isL1Projection_canonicalAnnulusProj {d : ℕ} [NeZero d] {U α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) {x : Fin d → ℝ} (hx : x ∈ simplex d U) :
    IsL1Projection (annulus d α β) x (canonicalAnnulusProj α β x) := by
  refine isL1Projection_mk (canonicalAnnulusProj_mem_annulus hα hαβ hx) fun b hb ↦ ?_
  rw [l1Norm_sub_canonicalAnnulusProj hα hαβ x]
  exact max_sub_le_l1Norm_sub_of_mem_annulus hαβ hx hb

/-- Every $\ell_1$-projection $\mathbf{y}$ of $\mathbf{x} \in \Delta_U$ onto
$\mathsf{A}_{\alpha,\beta}$ ($0 \le \alpha \le \beta \le U$) has exact $\ell_1$-distance
$\lVert \mathbf{x} - \mathbf{y}\rVert_1 =
\max\{\alpha - \lVert \mathbf{x}\rVert_1, \max\{0, \lVert \mathbf{x}\rVert_1 - \beta\}\}$,
independent of the choice of $\ell_1$-projection. -/
theorem l1Norm_sub_eq_of_isL1Projection_annulus {d : ℕ} [NeZero d] {U α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) {x y : Fin d → ℝ} (hx : x ∈ simplex d U)
    (hy : IsL1Projection (annulus d α β) x y) :
    l1Norm (x - y) = max (α - l1Norm x) (max 0 (l1Norm x - β)) := by
  apply le_antisymm
  · calc
      l1Norm (x - y) ≤ l1Norm (x - canonicalAnnulusProj α β x) :=
        isL1Projection_le hy (canonicalAnnulusProj_mem_annulus hα hαβ hx)
      _ = max (α - l1Norm x) (max 0 (l1Norm x - β)) :=
        l1Norm_sub_canonicalAnnulusProj hα hαβ x
  · exact max_sub_le_l1Norm_sub_of_mem_annulus hαβ hx (isL1Projection_mem hy)

/-- On `singleVec k U` ($U > 0$), `canonicalAnnulusProj α β (singleVec k U)` equals
`singleVec k β`. -/
lemma canonicalAnnulusProj_singleVec_top {d : ℕ} [NeZero d] {U α β : ℝ}
    (hαβ : α ≤ β) (hβU : β ≤ U) (hU : 0 < U) (k : Fin d) :
    canonicalAnnulusProj α β (singleVec k U) = singleVec k β := by
  rw [canonicalAnnulusProj_def, l1Norm_singleVec, abs_of_pos hU]
  have hnot_lt : ¬ U < α := not_lt.mpr (hαβ.trans hβU)
  rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot_lt h)]
  by_cases hle : U ≤ β
  · have hEq : β = U := le_antisymm hβU hle
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hle), hEq]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hle h)]
    ext i
    simp only [Pi.smul_apply, singleVec_apply, smul_eq_mul]
    split_ifs
    · exact div_mul_cancel₀ β hU.ne'
    · ring

/-- Uniqueness of the $\ell_1$-projection of `singleVec k U` onto $\mathsf{A}_{\alpha,\beta}$
when $0 \le \alpha \le \beta \le U$ and $U > 0$: every $\ell_1$-projection of
`singleVec k U` onto $\mathsf{A}_{\alpha,\beta}$ equals `singleVec k β`. -/
lemma isL1Projection_annulus_singleVec_top {d : ℕ} [NeZero d] {U α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβU : β ≤ U) (hU : 0 < U) (k : Fin d) {y : Fin d → ℝ}
    (hy : IsL1Projection (annulus d α β) (singleVec k U) y) :
    y = singleVec k β := by
  have hx : singleVec k U ∈ simplex d U := singleVec_mem_simplex k hU.le le_rfl
  have hmem := (mem_annulus_iff hαβ).mp (isL1Projection_mem hy)
  have hdist := l1Norm_sub_eq_of_isL1Projection_annulus hα hαβ hx hy
  rw [l1Norm_singleVec, abs_of_pos hU] at hdist
  have hmax1 : max (0 : ℝ) (U - β) = U - β := max_eq_right (sub_nonneg.mpr hβU)
  have hmax2 : max (α - U) (U - β) = U - β := max_eq_right (by linarith [hα, hαβ, hβU])
  rw [hmax1, hmax2] at hdist
  have hsum_le : ∑ i : Fin d, y i ≤ β := hmem.2.2
  have hyk_sub : U - y k ≤ U - β := by
    have h1 : ∑ i : Fin d, |singleVec k U i - y i| = U - β := by
      simpa [l1Norm_def] using hdist
    have h2 : |singleVec k U k - y k| ≤ ∑ i : Fin d, |singleVec k U i - y i| :=
      Finset.single_le_sum (f := fun i : Fin d ↦ |singleVec k U i - y i|)
        (fun i _ ↦ abs_nonneg _) (Finset.mem_univ k)
    have h3 : singleVec k U k - y k = U - y k := by simp [singleVec_apply]
    have h4 : U - y k ≤ |singleVec k U k - y k| := by
      rw [h3]
      exact le_abs_self (U - y k)
    rw [h1] at h2
    exact h4.trans h2
  have hβ_le_yk : β ≤ y k := (sub_le_sub_iff_left U).mp hyk_sub
  have hyk_le_sum : y k ≤ ∑ i : Fin d, y i :=
    Finset.single_le_sum (fun i _ ↦ hmem.1 i) (Finset.mem_univ k)
  have hyk_eq : y k = β := le_antisymm (hyk_le_sum.trans hsum_le) hβ_le_yk
  ext i
  rw [singleVec_apply]
  split_ifs with hik
  · exact hik ▸ hyk_eq
  · have hzero : ∑ j ∈ Finset.univ.erase k, y j = 0 := by
      have hsplit := Finset.add_sum_erase Finset.univ y (Finset.mem_univ k)
      linarith
    have hnonneg : ∀ j ∈ Finset.univ.erase k, 0 ≤ y j := fun j _ ↦ hmem.1 j
    exact (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i
      (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩)

/-- On $0 \in \Delta_U$, `canonicalAnnulusProj α β 0` equals `singleVec (lastIdx d) α`. -/
lemma canonicalAnnulusProj_zero {d : ℕ} [NeZero d] {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) :
    canonicalAnnulusProj α β (0 : Fin d → ℝ) = singleVec (lastIdx d) α := by
  rw [canonicalAnnulusProj_def, l1Norm_zero]
  rcases eq_or_lt_of_le hα with rfl | hpos
  · simp only [lt_irrefl, ↓reduceIte, hαβ]
    ext i
    simp [singleVec_apply]
  · simp [hpos]

/-- In dimension $d = 1$, for any $x \in \Delta_U$ (so $x_0 \in [0, U]$) and
$0 \le \alpha \le \beta \le U$, `canonicalAnnulusProj α β x 0 = intervalProj α β (x 0)`. -/
lemma canonicalAnnulusProj_dim_one_apply {U α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {x : Fin 1 → ℝ} (hx : x ∈ simplex 1 U) :
    canonicalAnnulusProj α β x 0 = intervalProj α β (x 0) := by
  have hx0_nonneg : 0 ≤ x 0 := simplex_nonneg hx 0
  have hl1 : l1Norm x = x 0 := by
    simp [l1Norm_def, abs_of_nonneg hx0_nonneg]
  have hlast : lastIdx 1 = 0 := rfl
  rw [canonicalAnnulusProj_def, hl1]
  split_ifs with hlt hzero hle
  · rw [hzero, hlast, singleVec_apply]
    simp [intervalProj_of_le_left hαβ hα]
  · have hpos : 0 < x 0 := lt_of_le_of_ne hx0_nonneg (Ne.symm hzero)
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ α hpos.ne',
      intervalProj_of_le_left hαβ hlt.le]
  · exact (intervalProj_eq_self ⟨not_lt.mp hlt, hle⟩).symm
  · have hgt : β < x 0 := not_le.mp hle
    have hpos : 0 < x 0 := (hα.trans hαβ).trans_lt hgt
    simp only [Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ β hpos.ne',
      intervalProj_of_right_le hgt.le]

/-- Uniqueness of the $\ell_1$-projection onto $\mathsf{A}_{\alpha,\beta}$ in dimension $d = 1$:
for $0 \le \alpha \le \beta$ and $x \in \Delta_U$, `y` is an $\ell_1$-projection of `x` onto
`annulus 1 α β` if and only if `y = canonicalAnnulusProj α β x`. -/
theorem isL1Projection_annulus_dim_one_iff {U α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β)
    {x y : Fin 1 → ℝ} (hx : x ∈ simplex 1 U) :
    IsL1Projection (annulus 1 α β) x y ↔ y = canonicalAnnulusProj α β x := by
  constructor
  · intro hy
    have hmem := (mem_annulus_iff hαβ).mp (isL1Projection_mem hy)
    have hy0_lo : α ≤ y 0 := by simpa [Fin.sum_univ_one] using hmem.2.1
    have hy0_hi : y 0 ≤ β := by simpa [Fin.sum_univ_one] using hmem.2.2
    have hx0_nonneg : 0 ≤ x 0 := simplex_nonneg hx 0
    have hl1x : l1Norm x = x 0 := by simp [l1Norm_def, abs_of_nonneg hx0_nonneg]
    have hdist := l1Norm_sub_eq_of_isL1Projection_annulus hα hαβ hx hy
    rw [l1Norm_def, Fin.sum_univ_one, Pi.sub_apply, hl1x] at hdist
    ext i
    fin_cases i
    simp only [Fin.zero_eta]
    rw [canonicalAnnulusProj_dim_one_apply hα hαβ hx]
    rcases lt_or_ge (x 0) α with hlt | hge
    · rw [intervalProj_of_le_left hαβ hlt.le]
      have hmax : max (α - x 0) (max 0 (x 0 - β)) = α - x 0 := by
        rw [max_eq_left (by linarith : x 0 - β ≤ 0), max_eq_left (by linarith)]
      rw [hmax, abs_of_nonpos (by linarith)] at hdist
      linarith
    · rcases le_or_gt (x 0) β with hle | hgt
      · rw [intervalProj_eq_self ⟨hge, hle⟩]
        have hmax : max (α - x 0) (max 0 (x 0 - β)) = 0 := by
          rw [max_eq_left (by linarith : x 0 - β ≤ 0), max_eq_right (by linarith)]
        rw [hmax, abs_eq_zero] at hdist
        linarith
      · rw [intervalProj_of_right_le hgt.le]
        have hmax : max (α - x 0) (max 0 (x 0 - β)) = x 0 - β := by
          rw [max_eq_right (by linarith : 0 ≤ x 0 - β), max_eq_right (by linarith)]
        rw [hmax, abs_of_nonneg (by linarith)] at hdist
        linarith
  · rintro rfl
    exact isL1Projection_canonicalAnnulusProj hα hαβ hx

/-- For $d \ge 1$ and $0 \le \alpha \le \beta \le U$, the worst-case single-sample clipping error
over $\Delta_U$ equals $\max\{\alpha, U - \beta\}$. -/
theorem sSup_l1Norm_canonicalAnnulusProj_sub {d : ℕ} [NeZero d] {U α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβU : β ≤ U) :
    sSup ((fun x : Fin d → ℝ ↦ l1Norm (canonicalAnnulusProj α β x - x)) '' simplex d U) =
      max α (U - β) := by
  have hU : 0 ≤ U := (hα.trans hαβ).trans hβU
  have hUpper :
      ∀ r ∈ (fun x : Fin d → ℝ ↦ l1Norm (canonicalAnnulusProj α β x - x)) '' simplex d U,
        r ≤ max α (U - β) := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [l1Norm_sub_comm, l1Norm_sub_canonicalAnnulusProj hα hαβ x]
    have hx_nonneg : 0 ≤ l1Norm x := l1Norm_nonneg x
    have hx_le : l1Norm x ≤ U := l1Norm_le_of_mem_simplex hx
    exact max_le ((sub_le_self α hx_nonneg).trans (le_max_left α (U - β)))
      (max_le (hα.trans (le_max_left α (U - β)))
        ((sub_le_sub_right hx_le β).trans (le_max_right α (U - β))))
  have hBdd :
      BddAbove
        ((fun x : Fin d → ℝ ↦ l1Norm (canonicalAnnulusProj α β x - x)) '' simplex d U) :=
    ⟨max α (U - β), hUpper⟩
  apply le_antisymm
  · exact csSup_le (Set.Nonempty.image _ ⟨0, zero_mem_simplex hU⟩) hUpper
  · refine max_le ?_ ?_
    · have h0_mem : (0 : Fin d → ℝ) ∈ simplex d U := zero_mem_simplex hU
      have h0_le :
          l1Norm (canonicalAnnulusProj α β (0 : Fin d → ℝ) - 0) ≤
            sSup ((fun x : Fin d → ℝ ↦ l1Norm (canonicalAnnulusProj α β x - x)) ''
              simplex d U) :=
        le_csSup hBdd ⟨0, h0_mem, rfl⟩
      have h0_val : l1Norm (canonicalAnnulusProj α β (0 : Fin d → ℝ) - 0) = α := by
        rw [l1Norm_sub_comm, l1Norm_sub_canonicalAnnulusProj hα hαβ 0, l1Norm_zero, sub_zero,
          zero_sub]
        have h1 : max (0 : ℝ) (-β) = 0 := max_eq_left (by linarith)
        rw [h1, max_eq_left hα]
      linarith
    · let xU : Fin d → ℝ := singleVec 0 U
      have hxU_mem : xU ∈ simplex d U := singleVec_mem_simplex 0 hU le_rfl
      have hxU_le :
          l1Norm (canonicalAnnulusProj α β xU - xU) ≤
            sSup ((fun x : Fin d → ℝ ↦ l1Norm (canonicalAnnulusProj α β x - x)) ''
              simplex d U) :=
        le_csSup hBdd ⟨xU, hxU_mem, rfl⟩
      have hxU_val : l1Norm (canonicalAnnulusProj α β xU - xU) = U - β := by
        rw [l1Norm_sub_comm, l1Norm_sub_canonicalAnnulusProj hα hαβ xU, l1Norm_singleVec,
          abs_of_nonneg hU]
        have h1 : max (0 : ℝ) (U - β) = U - β := max_eq_right (by linarith)
        rw [h1, max_eq_right (by linarith)]
      linarith

/-- Selector-independent single-sample clipping error: for any
$\ell_1$-projection selector `proj` onto $\mathsf{A}_{\alpha,\beta}$,
$\sup_{\mathbf{x} \in \Delta_U} \lVert \mathrm{proj}(\mathbf{x}) - \mathbf{x}\rVert_1 =
\max\{\alpha, U - \beta\}$. -/
theorem sSup_l1Norm_isL1Projection_annulus_sub {d : ℕ} [NeZero d] {U α β : ℝ}
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβU : β ≤ U) {proj : (Fin d → ℝ) → (Fin d → ℝ)}
    (hproj : ∀ x ∈ simplex d U, IsL1Projection (annulus d α β) x (proj x)) :
    sSup ((fun x : Fin d → ℝ ↦ l1Norm (proj x - x)) '' simplex d U) = max α (U - β) := by
  have himg :
      ((fun x : Fin d → ℝ ↦ l1Norm (proj x - x)) '' simplex d U) =
        ((fun x : Fin d → ℝ ↦ l1Norm (canonicalAnnulusProj α β x - x)) '' simplex d U) := by
    ext r
    simp only [Set.mem_image]
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [l1Norm_sub_comm (proj x) x, l1Norm_sub_comm (canonicalAnnulusProj α β x) x,
        l1Norm_sub_eq_of_isL1Projection_annulus hα hαβ hx (hproj x hx),
        l1Norm_sub_canonicalAnnulusProj hα hαβ x]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨x, hx, ?_⟩
      rw [l1Norm_sub_comm (proj x) x, l1Norm_sub_comm (canonicalAnnulusProj α β x) x,
        l1Norm_sub_eq_of_isL1Projection_annulus hα hαβ hx (hproj x hx),
        l1Norm_sub_canonicalAnnulusProj hα hαβ x]
  rw [himg, sSup_l1Norm_canonicalAnnulusProj_sub hα hαβ hβU]

/-- Verification of Figure 1 (`\label{fig:proj}`, `bounding.tex:8-62`), inner projection point:
in $d = 2$ with $a = 1$, $b = 2$, $U = 3$, the interior point $p_1 = (0.1, 0.1) \in \Delta_3$
projects via `canonicalAnnulusProj` to $q_1 = (0.5, 0.5) \in \mathsf{A}_{1,2}$, which is an
exact $\ell_1$-projection of $p_1$ onto $\mathsf{A}_{1,2}$. -/
theorem fig_proj_point_one :
    let p₁ : Fin 2 → ℝ := ![0.1, 0.1]
    let q₁ : Fin 2 → ℝ := ![0.5, 0.5]
    p₁ ∈ simplex 2 3 ∧
    canonicalAnnulusProj 1 2 p₁ = q₁ ∧
    IsL1Projection (annulus 2 1 2) p₁ q₁ := by
  intro p₁ q₁
  have hp₁ : p₁ ∈ simplex 2 3 := by
    rw [mem_simplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p₁], by norm_num [p₁, Fin.sum_univ_two]⟩
  have hq₁ : canonicalAnnulusProj 1 2 p₁ = q₁ := by
    have hl1 : l1Norm p₁ = 0.2 := by norm_num [l1Norm_def, Fin.sum_univ_two, p₁]
    rw [canonicalAnnulusProj_def, hl1]
    have hlt : (0.2 : ℝ) < 1 := by norm_num
    have hne : (0.2 : ℝ) ≠ 0 := by norm_num
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hlt),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
    ext i
    fin_cases i <;> norm_num [p₁, q₁]
  refine ⟨hp₁, hq₁, ?_⟩
  rw [← hq₁]
  exact isL1Projection_canonicalAnnulusProj (by norm_num) (by norm_num) hp₁

/-- Verification of Figure 1 (`\label{fig:proj}`, `bounding.tex:8-62`), outer projection point:
in $d = 2$ with $a = 1$, $b = 2$, $U = 3$, the outer point $p_2 = (1.1, 1.3) \in \Delta_3$
projects via `canonicalAnnulusProj` to $q_2 = (1.1 / 1.2, 1.3 / 1.2) \in \mathsf{A}_{1,2}$, which
is an exact $\ell_1$-projection of $p_2$ onto $\mathsf{A}_{1,2}$. -/
theorem fig_proj_point_two :
    let p₂ : Fin 2 → ℝ := ![1.1, 1.3]
    let q₂ : Fin 2 → ℝ := ![1.1 / 1.2, 1.3 / 1.2]
    p₂ ∈ simplex 2 3 ∧
    canonicalAnnulusProj 1 2 p₂ = q₂ ∧
    IsL1Projection (annulus 2 1 2) p₂ q₂ := by
  intro p₂ q₂
  have hp₂ : p₂ ∈ simplex 2 3 := by
    rw [mem_simplex_iff]
    exact ⟨fun i ↦ by fin_cases i <;> norm_num [p₂], by norm_num [p₂, Fin.sum_univ_two]⟩
  have hq₂ : canonicalAnnulusProj 1 2 p₂ = q₂ := by
    have hl1 : l1Norm p₂ = 2.4 := by norm_num [l1Norm_def, Fin.sum_univ_two, p₂]
    rw [canonicalAnnulusProj_def, hl1]
    have hlt : ¬ (2.4 : ℝ) < 1 := by norm_num
    have hle : ¬ (2.4 : ℝ) ≤ 2 := by norm_num
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hlt h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hle h)]
    ext i
    fin_cases i <;> norm_num [p₂, q₂]
  refine ⟨hp₂, hq₂, ?_⟩
  rw [← hq₂]
  exact isL1Projection_canonicalAnnulusProj (by norm_num) (by norm_num) hp₂

end Papers.arxiv_2502_04749
