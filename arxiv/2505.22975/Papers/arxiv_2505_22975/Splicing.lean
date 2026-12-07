module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Goldstein, Piotr Hajłasz,
   "$C^2$-Lusin approximation of convex functions: one variable case",
   arXiv:2505.22975 (v2), https://arxiv.org/abs/2505.22975v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.WhitneyOneDim
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Order.Filter.Cofinite
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Disjoint-Interval $C^2$ Convex Splicing

This module formalizes Lemma 2.4 of Paweł Goldstein and Piotr Hajłasz,
*"$C^2$-Lusin approximation of convex functions: one variable case"* (`arXiv:2505.22975v2`),
together with its global extension (`lemmaT8_univ`) used in the proof of Lemma 2.1
and a genuinely curved infinite-family non-vacuity benchmark (`lemmaT8_nonvacuity`).

## Main declarations

* `Papers.arxiv_2505_22975.splicedApprox`, `Papers.arxiv_2505_22975.splicedApprox_def`,
  `Papers.arxiv_2505_22975.splicedApprox_of_mem`,
  `Papers.arxiv_2505_22975.splicedApprox_of_notMem`.
* `Papers.arxiv_2505_22975.lemmaT8`, `Papers.arxiv_2505_22975.lemmaT8_univ`.
* `Papers.arxiv_2505_22975.lemmaT8_nonvacuity`.

## Source correspondence

Corresponds to `GHN_v3_May_2025.tex`, Section 2.1:
* `\label{T8}` (lines 708–735): `splicedApprox`, `lemmaT8`, `lemmaT8_univ`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2505_22975

/-- Spliced approximation obtained by replacing `u` with `u_i i` on each compact subinterval
`Set.Icc (a_i i) (b_i i)` and keeping `u` outside `⋃ i, Set.Icc (a_i i) (b_i i)`. -/
noncomputable def splicedApprox {ι : Type*} (u : ℝ → ℝ) (a_i b_i : ι → ℝ)
    (u_i : ι → ℝ → ℝ) (x : ℝ) : ℝ :=
  @dite ℝ (∃ i : ι, x ∈ Set.Icc (a_i i) (b_i i)) (Classical.propDecidable _)
    (fun h ↦ u_i (Classical.choose h) x) (fun _ ↦ u x)

/-- Definitional unfolding of `splicedApprox`. -/
theorem splicedApprox_def {ι : Type*} (u : ℝ → ℝ) (a_i b_i : ι → ℝ)
    (u_i : ι → ℝ → ℝ) (x : ℝ) :
    splicedApprox u a_i b_i u_i x =
      @dite ℝ (∃ i : ι, x ∈ Set.Icc (a_i i) (b_i i)) (Classical.propDecidable _)
        (fun h ↦ u_i (Classical.choose h) x) (fun _ ↦ u x) := by
  rw [splicedApprox]

/-- Evaluation of `splicedApprox` on `Set.Icc (a_i i) (b_i i)` when the intervals are pairwise
disjoint. -/
theorem splicedApprox_of_mem {ι : Type*} (u : ℝ → ℝ) {a_i b_i : ι → ℝ}
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    (u_i : ι → ℝ → ℝ) {i : ι} {x : ℝ} (hx : x ∈ Set.Icc (a_i i) (b_i i)) :
    splicedApprox u a_i b_i u_i x = u_i i x := by
  rw [splicedApprox_def]
  split_ifs with h
  · have hchoose : Classical.choose h = i := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (Classical.choose_spec h) hx
    rw [hchoose]
  · exact absurd ⟨i, hx⟩ h

/-- Evaluation of `splicedApprox` outside `⋃ i, Set.Icc (a_i i) (b_i i)`. -/
@[simp]
theorem splicedApprox_of_notMem {ι : Type*} (u : ℝ → ℝ) {a_i b_i : ι → ℝ}
    (u_i : ι → ℝ → ℝ) {x : ℝ} (hx : ∀ i, x ∉ Set.Icc (a_i i) (b_i i)) :
    splicedApprox u a_i b_i u_i x = u x := by
  rw [splicedApprox_def]
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    exact absurd hi (hx i)
  · rfl

private lemma contDiffOn_two_open_derivs {U : Set ℝ} (hU : IsOpen U) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f U) :
    (∀ x ∈ U, DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (deriv f) x) ∧
    ContinuousOn (deriv f) U ∧ ContinuousOn (deriv^[2] f) U := by
  have h1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have h2 : ContDiffOn ℝ 0 (deriv (deriv f)) U := h1.deriv_of_isOpen hU (by norm_num)
  refine ⟨fun x hx ↦ ⟨?_, ?_⟩, h1.continuousOn, h2.continuousOn⟩
  · exact ((hf.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)
  · exact ((h1.differentiableOn (by norm_num)) x hx).differentiableAt (hU.mem_nhds hx)

private lemma eqOn_Icc_of_eqOn_Ioo {p q : ℝ} (hpq : p < q) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc p q)) (hg : ContinuousOn g (Set.Icc p q))
    (heq : Set.EqOn f g (Set.Ioo p q)) : Set.EqOn f g (Set.Icc p q) := by
  intro x hx
  have hcl : x ∈ closure (Set.Ioo p q) := by rw [closure_Ioo hpq.ne]; exact hx
  by_contra hne
  obtain ⟨δ₁, hδ₁, hf_cont⟩ := Metric.continuousOn_iff.mp hf x hx
    (dist (f x) (g x) / 3) (div_pos (dist_pos.mpr hne) (by norm_num))
  obtain ⟨δ₂, hδ₂, hg_cont⟩ := Metric.continuousOn_iff.mp hg x hx
    (dist (f x) (g x) / 3) (div_pos (dist_pos.mpr hne) (by norm_num))
  obtain ⟨y, hy_Ioo, hy_dist⟩ := Metric.mem_closure_iff.mp hcl (min δ₁ δ₂) (lt_min hδ₁ hδ₂)
  have hy_Icc : y ∈ Set.Icc p q := Set.Ioo_subset_Icc_self hy_Ioo
  have h1 := hf_cont y hy_Icc (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_left _ _))
  have h2 := hg_cont y hy_Icc (lt_of_lt_of_le (by rwa [dist_comm]) (min_le_right _ _))
  rw [dist_comm] at h1 h2
  have hpos : 0 < dist (f x) (g x) := dist_pos.mpr hne
  have htri : dist (f x) (g x) ≤ dist (f x) (f y) + dist (f y) (g x) := dist_triangle _ _ _
  rw [heq hy_Ioo] at h1 htri
  rw [dist_comm (g y) (g x)] at htri
  linarith

/-- **Disjoint-interval $C^2$ convex splicing**: if `[a_i i, b_i i]` are pairwise disjoint compact
subintervals of `(a, b)`, `u ∈ C^2(a, b)`, each `u_i i ∈ C^2(a, b)` is convex on `[a_i i, b_i i]`
and matches `(u, u', u'')` at `a_i i` and `b_i i`, the $C^2$ difference sup-norms tend to `0` along
`Filter.cofinite`, and `0 ≤ u''` outside `⋃ i, (a_i i, b_i i)`, then
`g := splicedApprox u a_i b_i u_i` satisfies `ContDiffOn ℝ 2 g (Set.Ioo a b)` and
`ConvexOn ℝ (Set.Ioo a b) g`. -/
theorem lemmaT8 {ι : Type*} {a b : ℝ}
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Ioo a b)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ 2 u (Set.Ioo a b))
    {u_i : ι → ℝ → ℝ} (hu_i : ∀ i, ContDiffOn ℝ 2 (u_i i) (Set.Ioo a b))
    (h0_left : ∀ i, u_i i (a_i i) = u (a_i i))
    (h1_left : ∀ i, deriv (u_i i) (a_i i) = deriv u (a_i i))
    (h2_left : ∀ i, deriv^[2] (u_i i) (a_i i) = deriv^[2] u (a_i i))
    (h0_right : ∀ i, u_i i (b_i i) = u (b_i i))
    (h1_right : ∀ i, deriv (u_i i) (b_i i) = deriv u (b_i i))
    (h2_right : ∀ i, deriv^[2] (u_i i) (b_i i) = deriv^[2] u (b_i i))
    (hlim : Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |u_i i x - u x| + |deriv (u_i i) x - deriv u x| +
        |deriv^[2] (u_i i) x - deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0))
    (hu_conv : ∀ x ∈ Set.Ioo a b, (∀ i, x ∉ Set.Ioo (a_i i) (b_i i)) → 0 ≤ deriv^[2] u x)
    (hu_i_conv : ∀ i, ConvexOn ℝ (Set.Icc (a_i i) (b_i i)) (u_i i)) :
    let g := splicedApprox u a_i b_i u_i
    ContDiffOn ℝ 2 g (Set.Ioo a b) ∧ ConvexOn ℝ (Set.Ioo a b) g := by
  classical
  intro g
  obtain ⟨hu_diff, _, hu2_cont⟩ := contDiffOn_two_open_derivs isOpen_Ioo hu
  let v : ι → ℝ → ℝ := fun i ↦ Real.patchIcc (a_i i) (b_i i) 0 (fun x ↦ u_i i x - u x)
  have h0d1 : ∀ z : ℝ, deriv (0 : ℝ → ℝ) z = 0 := fun _ ↦ deriv_const _ 0
  have h0d2 : ∀ z : ℝ, deriv^[2] (0 : ℝ → ℝ) z = 0 := fun z ↦ by
    change deriv (deriv (0 : ℝ → ℝ)) z = 0
    rw [funext h0d1, deriv_const]
  have hv_cd : ∀ i, ContDiff ℝ 2 (v i) := by
    intro i
    obtain ⟨hui_diff, _, _⟩ := contDiffOn_two_open_derivs isOpen_Ioo (hu_i i)
    have hIcc_ud : UniqueDiffOn ℝ (Set.Icc (a_i i) (b_i i)) := uniqueDiffOn_Icc (hab_i i)
    have hsub_diff : Set.EqOn (derivWithin (fun x ↦ u_i i x - u x) (Set.Icc (a_i i) (b_i i)))
        (fun x ↦ deriv (u_i i) x - deriv u x) (Set.Icc (a_i i) (b_i i)) := fun x hx ↦
      ((hui_diff x (hsub i hx)).1.hasDerivAt.sub
        (hu_diff x (hsub i hx)).1.hasDerivAt).hasDerivWithinAt.derivWithin
        (hIcc_ud x hx)
    have hsub_diff2 : Set.EqOn
        (derivWithin (derivWithin (fun x ↦ u_i i x - u x) (Set.Icc (a_i i) (b_i i)))
          (Set.Icc (a_i i) (b_i i)))
        (fun x ↦ deriv^[2] (u_i i) x - deriv^[2] u x) (Set.Icc (a_i i) (b_i i)) := by
      intro x hx
      have hd := ((hui_diff x (hsub i hx)).2.hasDerivAt.sub
        (hu_diff x (hsub i hx)).2.hasDerivAt).hasDerivWithinAt.congr hsub_diff (hsub_diff hx)
      exact hd.derivWithin (hIcc_ud x hx)
    have ha_mem : a_i i ∈ Set.Icc (a_i i) (b_i i) := left_mem_Icc.mpr (hab_i i).le
    have hb_mem : b_i i ∈ Set.Icc (a_i i) (b_i i) := right_mem_Icc.mpr (hab_i i).le
    refine Real.contDiff_two_patchIcc (hab_i i) contDiff_const
      (((hu_i i).sub hu).mono (hsub i))
      (by simp [h0_left i])
      (by simp only [hsub_diff ha_mem, h0d1, h1_left i, sub_self])
      (by simp only [hsub_diff2 ha_mem, h0d2, h2_left i, sub_self])
      (by simp [h0_right i])
      (by simp only [hsub_diff hb_mem, h0d1, h1_right i, sub_self])
      (by simp only [hsub_diff2 hb_mem, h0d2, h2_right i, sub_self])
  have hv_supp : ∀ i, ∀ x ∉ Set.Icc (a_i i) (b_i i), v i x = 0 :=
    fun i x hx ↦ Real.patchIcc_of_notMem hx
  have hv_deriv_Icc : ∀ i, ∀ x ∈ Set.Icc (a_i i) (b_i i),
      deriv (v i) x = deriv (u_i i) x - deriv u x ∧
      deriv^[2] (v i) x = deriv^[2] (u_i i) x - deriv^[2] u x := by
    intro i x hx
    obtain ⟨hui_diff, hui1_cont, hui2_cont⟩ := contDiffOn_two_open_derivs isOpen_Ioo (hu_i i)
    obtain ⟨_, hu1_cont, _⟩ := contDiffOn_two_open_derivs isOpen_Ioo hu
    have hv1_cont : Continuous (deriv (v i)) := (hv_cd i).continuous_deriv (by norm_num)
    have hv2_cont : Continuous (deriv^[2] (v i)) :=
      ((contDiff_succ_iff_deriv.mp
        (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (v i) from hv_cd i)).2.2).continuous_deriv (by simp)
    have heq1_Ioo : Set.EqOn (deriv (v i)) (fun z ↦ deriv (u_i i) z - deriv u z)
        (Set.Ioo (a_i i) (b_i i)) := by
      intro z hz
      have hz' : z ∈ Set.Ioo a b := hsub i (Set.Ioo_subset_Icc_self hz)
      have hev : v i =ᶠ[nhds z] fun t ↦ u_i i t - u t :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)
          fun t ht ↦ Real.patchIcc_of_mem (Set.Ioo_subset_Icc_self ht)
      have hd := ((hui_diff z hz').1.hasDerivAt.sub (hu_diff z hz').1.hasDerivAt).deriv
      exact hev.deriv.eq_of_nhds.trans hd
    have heq2_Ioo : Set.EqOn (deriv^[2] (v i)) (fun z ↦ deriv^[2] (u_i i) z - deriv^[2] u z)
        (Set.Ioo (a_i i) (b_i i)) := by
      intro z hz
      have hz' : z ∈ Set.Ioo a b := hsub i (Set.Ioo_subset_Icc_self hz)
      have hev : deriv (v i) =ᶠ[nhds z] fun t ↦ deriv (u_i i) t - deriv u t :=
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz) fun t ht ↦ heq1_Ioo ht
      have hd2 := ((hui_diff z hz').2.hasDerivAt.sub (hu_diff z hz').2.hasDerivAt).deriv
      change deriv (deriv (v i)) z = deriv^[2] (u_i i) z - deriv^[2] u z
      exact hev.deriv.eq_of_nhds.trans hd2
    refine ⟨?_, ?_⟩
    · exact eqOn_Icc_of_eqOn_Ioo (hab_i i) hv1_cont.continuousOn
        ((hui1_cont.sub hu1_cont).mono (hsub i)) heq1_Ioo hx
    · exact eqOn_Icc_of_eqOn_Ioo (hab_i i) hv2_cont.continuousOn
        ((hui2_cont.sub hu2_cont).mono (hsub i)) heq2_Ioo hx
  have hv_lim : Filter.Tendsto (fun i ↦ sSup ((fun x ↦
      |v i x| + |deriv (v i) x| + |deriv^[2] (v i) x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0) := by
    refine hlim.congr fun i ↦ ?_
    congr 1
    refine Set.image_congr fun x hx ↦ ?_
    have hvx : v i x = u_i i x - u x := Real.patchIcc_of_mem hx
    obtain ⟨h1, h2⟩ := hv_deriv_Icc i x hx
    rw [hvx, h1, h2]
  have hsum_cd : ContDiff ℝ 2 (fun x ↦ ∑' i, v i x) :=
    Real.contDiff_two_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
  have hsum_d1 : ∀ x, deriv (fun z ↦ ∑' i, v i z) x = ∑' i, deriv (v i) x :=
    Real.deriv_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
  have hsum_d2 : ∀ x, deriv^[2] (fun z ↦ ∑' i, v i z) x = ∑' i, deriv^[2] (v i) x :=
    Real.deriv2_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
  have hg_eq : g = fun x ↦ u x + ∑' i, v i x := by
    ext x
    by_cases hex : ∃ i : ι, x ∈ Set.Icc (a_i i) (b_i i)
    · obtain ⟨i, hi⟩ := hex
      have htsum : ∑' j : ι, v j x = v i x :=
        tsum_eq_single i fun j hj ↦ hv_supp j x (Set.disjoint_right.mp (hdisj hj) hi)
      have hvi : v i x = u_i i x - u x := Real.patchIcc_of_mem hi
      dsimp only [g]
      rw [splicedApprox_of_mem u hdisj u_i hi, htsum, hvi]
      ring
    · push Not at hex
      have htsum : ∑' j : ι, v j x = 0 := by
        simp only [fun j ↦ hv_supp j x (hex j), tsum_zero]
      dsimp only [g]
      rw [splicedApprox_of_notMem u u_i hex, htsum, add_zero]
  have hg_cd : ContDiffOn ℝ 2 g (Set.Ioo a b) := by
    rw [hg_eq]
    exact hu.add hsum_cd.contDiffOn
  refine ⟨hg_cd, ?_⟩
  obtain ⟨hg_diff, _, _⟩ := contDiffOn_two_open_derivs isOpen_Ioo hg_cd
  refine convexOn_of_deriv2_nonneg' (convex_Ioo a b) (hg_cd.differentiableOn (by norm_num))
    (fun x hx ↦ (hg_diff x hx).2.differentiableWithinAt) fun x hx ↦ ?_
  have hg_d2 : deriv (deriv g) x = deriv^[2] u x + ∑' i, deriv^[2] (v i) x := by
    have hev : deriv g =ᶠ[nhds x] fun z ↦ deriv u z + ∑' i, deriv (v i) z := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
      have hev_g : g =ᶠ[nhds z] fun t ↦ u t + ∑' i, v i t :=
        Eventually.of_forall (congrFun hg_eq)
      have hd : HasDerivAt (fun t ↦ u t + ∑' i, v i t)
          (deriv u z + deriv (fun t ↦ ∑' i, v i t) z) z :=
        (hu_diff z hz).1.hasDerivAt.add (hsum_cd.differentiable (by norm_num) z).hasDerivAt
      rw [hev_g.deriv.eq_of_nhds, hd.deriv, hsum_d1 z]
    have hfun2 : (fun z ↦ ∑' i, deriv (v i) z) = deriv (fun z ↦ ∑' i, v i z) :=
      funext fun z ↦ (hsum_d1 z).symm
    have hd_sum : DifferentiableAt ℝ (fun z ↦ ∑' i, deriv (v i) z) x := by
      rw [hfun2]
      exact hsum_cd.differentiable_deriv_two x
    have hd2 := ((hu_diff x hx).2.hasDerivAt.add hd_sum.hasDerivAt).deriv
    have hd2_sum : deriv (fun z ↦ ∑' i, deriv (v i) z) x = ∑' i, deriv^[2] (v i) x := by
      rw [hfun2]
      exact hsum_d2 x
    rw [hev.deriv.eq_of_nhds]
    convert hd2 using 1
    rw [hd2_sum]
    rfl
  change 0 ≤ deriv (deriv g) x
  rw [hg_d2]
  by_cases hex : ∃ i : ι, x ∈ Set.Icc (a_i i) (b_i i)
  · obtain ⟨i, hi⟩ := hex
    have hv_out : ∀ j ≠ i, deriv^[2] (v j) x = 0 := fun j hj ↦ by
      have hnot : x ∉ Set.Icc (a_i j) (b_i j) := Set.disjoint_right.mp (hdisj hj) hi
      have hev : deriv (v j) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(Filter.eventuallyEq_of_mem
          (isClosed_Icc.isOpen_compl.mem_nhds hnot) (hv_supp j)).deriv] with y hy
        simpa using hy
      change deriv (deriv (v j)) x = 0
      rw [hev.deriv.eq_of_nhds, deriv_const]
    rw [tsum_eq_single i hv_out, (hv_deriv_Icc i x hi).2, add_sub_cancel]
    obtain ⟨hui_diff, _, hui2_cont⟩ := contDiffOn_two_open_derivs isOpen_Ioo (hu_i i)
    have hnonneg_Ioo : ∀ z ∈ Set.Ioo (a_i i) (b_i i), 0 ≤ deriv^[2] (u_i i) z := by
      intro z hz
      have hconv_Ioo : ConvexOn ℝ (Set.Ioo (a_i i) (b_i i)) (u_i i) :=
        (hu_i_conv i).subset Set.Ioo_subset_Icc_self (convex_Ioo (a_i i) (b_i i))
      have hmono : MonotoneOn (deriv (u_i i)) (Set.Ioo (a_i i) (b_i i)) := by
        intro p hp q hq hpq
        have h1 := hconv_Ioo.monotoneOn_rightDeriv
          (by rwa [isOpen_Ioo.interior_eq]) (by rwa [isOpen_Ioo.interior_eq]) hpq
        have hp' := (hui_diff p (hsub i (Set.Ioo_subset_Icc_self hp))).1
        have hq' := (hui_diff q (hsub i (Set.Ioo_subset_Icc_self hq))).1
        change derivWithin (u_i i) (Set.Ioi p) p ≤ derivWithin (u_i i) (Set.Ioi q) q at h1
        rwa [hp'.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi p),
          hq'.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi q)] at h1
      have hda : HasDerivWithinAt (deriv (u_i i)) (deriv^[2] (u_i i) z)
          (Set.Ioo (a_i i) (b_i i)) z :=
        (hui_diff z (hsub i (Set.Ioo_subset_Icc_self hz))).2.hasDerivAt.hasDerivWithinAt
      have hnn := hmono.derivWithin_nonneg (x := z)
      rwa [hda.derivWithin (isOpen_Ioo.uniqueDiffWithinAt hz)] at hnn
    have hcl : x ∈ closure (Set.Ioo (a_i i) (b_i i)) := by
      rw [closure_Ioo (hab_i i).ne]
      exact hi
    by_contra! hneg
    obtain ⟨δ, hδ_pos, hcont⟩ := Metric.continuousOn_iff.mp (hui2_cont.mono (hsub i)) x hi
      (-(deriv^[2] (u_i i) x) / 2) (by linarith)
    obtain ⟨y, hy_Ioo, hy_dist⟩ := Metric.mem_closure_iff.mp hcl δ hδ_pos
    have hy_nonneg : 0 ≤ deriv^[2] (u_i i) y := hnonneg_Ioo y hy_Ioo
    have hy_lt := hcont y (Set.Ioo_subset_Icc_self hy_Ioo) (by rwa [dist_comm])
    rw [Real.dist_eq, abs_lt] at hy_lt
    linarith
  · push Not at hex
    have hv_out : ∀ i, deriv^[2] (v i) x = 0 := fun i ↦ by
      have hev : deriv (v i) =ᶠ[nhds x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(Filter.eventuallyEq_of_mem
          (isClosed_Icc.isOpen_compl.mem_nhds (hex i)) (hv_supp i)).deriv] with y hy
        simpa using hy
      change deriv (deriv (v i)) x = 0
      rw [hev.deriv.eq_of_nhds, deriv_const]
    simp only [hv_out, tsum_zero, add_zero]
    exact hu_conv x hx fun i hIoo ↦ hex i (Set.Ioo_subset_Icc_self hIoo)

/-- **Global disjoint-interval $C^2$ convex splicing**: when `u : ℝ → ℝ` and each `u_i i : ℝ → ℝ`
are globally `ContDiff ℝ 2`, `[a_i i, b_i i]` are pairwise disjoint compact subintervals of a
bounded interval `[α, β]`, `u_i i` is convex on `[a_i i, b_i i]` and matches `(u, u', u'')` at
`a_i i` and `b_i i`, the $C^2$ difference sup-norms tend to `0` along `Filter.cofinite`, and
`0 ≤ u'' x` for every `x` outside `⋃ i, (a_i i, b_i i)`, the spliced function
`g := splicedApprox u a_i b_i u_i` is globally `ContDiff ℝ 2`, globally convex on `ℝ`, and agrees
in value and first derivative with `u` outside `⋃ i, (a_i i, b_i i)`. -/
theorem lemmaT8_univ {ι : Type*} {α β : ℝ}
    {a_i b_i : ι → ℝ} (hab_i : ∀ i, a_i i < b_i i)
    (hsub : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Icc α β)
    (hdisj : Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))))
    {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u)
    {u_i : ι → ℝ → ℝ} (hu_i : ∀ i, ContDiff ℝ 2 (u_i i))
    (h0_left : ∀ i, u_i i (a_i i) = u (a_i i))
    (h1_left : ∀ i, deriv (u_i i) (a_i i) = deriv u (a_i i))
    (h2_left : ∀ i, deriv^[2] (u_i i) (a_i i) = deriv^[2] u (a_i i))
    (h0_right : ∀ i, u_i i (b_i i) = u (b_i i))
    (h1_right : ∀ i, deriv (u_i i) (b_i i) = deriv u (b_i i))
    (h2_right : ∀ i, deriv^[2] (u_i i) (b_i i) = deriv^[2] u (b_i i))
    (hlim : Filter.Tendsto (fun i ↦
      sSup ((fun x ↦ |u_i i x - u x| + |deriv (u_i i) x - deriv u x| +
        |deriv^[2] (u_i i) x - deriv^[2] u x|) '' Set.Icc (a_i i) (b_i i)))
      Filter.cofinite (nhds 0))
    (hu_conv : ∀ x : ℝ, (∀ i, x ∉ Set.Ioo (a_i i) (b_i i)) → 0 ≤ deriv^[2] u x)
    (hu_i_conv : ∀ i, ConvexOn ℝ (Set.Icc (a_i i) (b_i i)) (u_i i)) :
    let g := splicedApprox u a_i b_i u_i
    ContDiff ℝ 2 g ∧ ConvexOn ℝ Set.univ g ∧
      ∀ x : ℝ, (∀ i, x ∉ Set.Ioo (a_i i) (b_i i)) → g x = u x ∧ deriv g x = deriv u x := by
  intro g
  have hlocal : ∀ R : ℝ, max |α| |β| < R →
      ContDiffOn ℝ 2 g (Set.Ioo (-R) R) ∧ ConvexOn ℝ (Set.Ioo (-R) R) g := fun R hR ↦ by
    have hαR : -R < α := by linarith [(abs_le.mp (le_max_left |α| |β|)).1]
    have hβR : β < R := (le_abs_self β).trans (le_max_right |α| |β|) |>.trans_lt hR
    have hsubR : ∀ i, Set.Icc (a_i i) (b_i i) ⊆ Set.Ioo (-R) R := fun i z hz ↦
      ⟨hαR.trans_le (hsub i hz).1, (hsub i hz).2.trans_lt hβR⟩
    exact lemmaT8 hab_i hsubR hdisj hu.contDiffOn (fun i ↦ (hu_i i).contDiffOn)
      h0_left h1_left h2_left h0_right h1_right h2_right hlim
      (fun x _ hx ↦ hu_conv x hx) hu_i_conv
  have hg_cd : ContDiff ℝ 2 g := by
    rw [contDiff_iff_contDiffAt]
    intro x
    set R : ℝ := max (max |α| |β|) |x| + 1
    have hR : max |α| |β| < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hxR : x ∈ Set.Ioo (-R) R := by
      have hx_le : |x| < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
      exact abs_lt.mp hx_le
    exact ((hlocal R hR).1 x hxR).contDiffAt (isOpen_Ioo.mem_nhds hxR)
  have hg_conv : ConvexOn ℝ Set.univ g := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    set R : ℝ := max (max |α| |β|) (max |x| |y|) + 1
    have hR : max |α| |β| < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
    have hxR : x ∈ Set.Ioo (-R) R :=
      abs_lt.mp (lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) (lt_add_one _))
    have hyR : y ∈ Set.Ioo (-R) R :=
      abs_lt.mp (lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) (lt_add_one _))
    exact (hlocal R hR).2.2 hxR hyR ha hb hab
  refine ⟨hg_cd, hg_conv, fun x hx_out ↦ ?_⟩
  have hg_val : ∀ z : ℝ, (∀ i, z ∉ Set.Ioo (a_i i) (b_i i)) → g z = u z := fun z hz_out ↦ by
    by_cases hex : ∃ i : ι, z ∈ Set.Icc (a_i i) (b_i i)
    · obtain ⟨i, hzi⟩ := hex
      dsimp only [g]
      rw [splicedApprox_of_mem u hdisj u_i hzi]
      rcases hzi.1.eq_or_lt with rfl | h1
      · exact h0_left i
      · rcases hzi.2.eq_or_lt with rfl | h2
        · exact h0_right i
        · exact False.elim (hz_out i ⟨h1, h2⟩)
    · push Not at hex
      exact splicedApprox_of_notMem u u_i hex
  refine ⟨hg_val x hx_out, ?_⟩
  by_cases hex : ∃ i : ι, x ∈ Set.Icc (a_i i) (b_i i)
  · obtain ⟨i, hxi⟩ := hex
    rcases hxi.1.eq_or_lt with rfl | h1
    · have hmem : Set.Ioo (a_i i) (b_i i) ∈ 𝓝[>] (a_i i) := Ioo_mem_nhdsGT (hab_i i)
      have hev : g =ᶠ[𝓝[>] (a_i i)] u_i i := Filter.eventually_of_mem hmem fun z hz ↦
        splicedApprox_of_mem u hdisj u_i (Set.Ioo_subset_Icc_self hz)
      have hdg := (hg_cd.differentiable (by norm_num) (a_i i)).hasDerivAt.hasDerivWithinAt
        (s := Set.Ioi (a_i i))
      have hdui := (((hu_i i).differentiable (by norm_num) (a_i i)).hasDerivAt.hasDerivWithinAt
        (s := Set.Ioi (a_i i))).congr_of_eventuallyEq hev
        ((hg_val _ hx_out).trans (h0_left i).symm)
      exact ((hdg.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
        (hdui.derivWithin (uniqueDiffWithinAt_Ioi _))).trans (h1_left i)
    · rcases hxi.2.eq_or_lt with rfl | h2
      · have hmem : Set.Ioo (a_i i) (b_i i) ∈ 𝓝[<] (b_i i) := Ioo_mem_nhdsLT (hab_i i)
        have hev : g =ᶠ[𝓝[<] (b_i i)] u_i i := Filter.eventually_of_mem hmem fun z hz ↦
          splicedApprox_of_mem u hdisj u_i (Set.Ioo_subset_Icc_self hz)
        have hdg := (hg_cd.differentiable (by norm_num) (b_i i)).hasDerivAt.hasDerivWithinAt
          (s := Set.Iio (b_i i))
        have hdui := (((hu_i i).differentiable (by norm_num) (b_i i)).hasDerivAt.hasDerivWithinAt
          (s := Set.Iio (b_i i))).congr_of_eventuallyEq hev
          ((hg_val _ hx_out).trans (h0_right i).symm)
        exact ((hdg.derivWithin (uniqueDiffWithinAt_Iio _)).symm.trans
          (hdui.derivWithin (uniqueDiffWithinAt_Iio _))).trans (h1_right i)
      · exact False.elim (hx_out i ⟨h1, h2⟩)
  · push Not at hex
    let zf : ℝ → ℝ := fun _ ↦ 0
    let v : ι → ℝ → ℝ := fun i ↦ Real.patchIcc (a_i i) (b_i i) zf (fun z ↦ u_i i z - u z)
    have h0d1 : ∀ z : ℝ, deriv zf z = 0 := fun _ ↦ deriv_const _ 0
    have h0d2 : ∀ z : ℝ, deriv^[2] zf z = 0 := fun z ↦ by
      change deriv (deriv zf) z = 0; rw [funext h0d1, deriv_const]
    have hv_cd : ∀ i, ContDiff ℝ 2 (v i) := fun i ↦ by
      have hd1 : ∀ z, HasDerivAt (fun t ↦ u_i i t - u t) (deriv (u_i i) z - deriv u z) z :=
        fun z ↦ (((hu_i i).differentiable (by norm_num) z).hasDerivAt.sub
          (hu.differentiable (by norm_num) z).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      have hd2 : ∀ z, HasDerivAt (deriv (fun t ↦ u_i i t - u t))
          (deriv^[2] (u_i i) z - deriv^[2] u z) z := fun z ↦
        (((hu_i i).differentiable_deriv_two z).hasDerivAt.sub
          (hu.differentiable_deriv_two z).hasDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ (hd1 t).deriv)
      exact Real.contDiff_two_patchIcc_of_contDiff (hab_i i) contDiff_const ((hu_i i).sub hu)
        (by simp [zf, h0_left i]) (by rw [(hd1 _).deriv, h0d1, h1_left i, sub_self])
        (by rw [h0d2]; change deriv (deriv (fun t ↦ u_i i t - u t)) (a_i i) = 0
            rw [(hd2 _).deriv, h2_left i, sub_self])
        (by simp [zf, h0_right i]) (by rw [(hd1 _).deriv, h0d1, h1_right i, sub_self])
        (by rw [h0d2]; change deriv (deriv (fun t ↦ u_i i t - u t)) (b_i i) = 0
            rw [(hd2 _).deriv, h2_right i, sub_self])
    have hv_supp : ∀ i, ∀ z ∉ Set.Icc (a_i i) (b_i i), v i z = 0 :=
      fun i z hz ↦ Real.patchIcc_of_notMem hz
    have hv_mem : ∀ i, ∀ z ∈ Set.Icc (a_i i) (b_i i), v i z = u_i i z - u z :=
      fun i z hz ↦ Real.patchIcc_of_mem hz
    have hv_deriv_Icc : ∀ i, ∀ z ∈ Set.Icc (a_i i) (b_i i),
        deriv (v i) z = deriv (u_i i) z - deriv u z ∧
        deriv^[2] (v i) z = deriv^[2] (u_i i) z - deriv^[2] u z := fun i z hz ↦ by
      have hv1_c : Continuous (deriv (v i)) := (hv_cd i).continuous_deriv (by norm_num)
      have hv2_c : Continuous (deriv^[2] (v i)) :=
        ((contDiff_succ_iff_deriv.mp
          (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (v i) from hv_cd i)).2.2).continuous_deriv (by simp)
      have hw1_c : Continuous (fun t ↦ deriv (u_i i) t - deriv u t) :=
        ((hu_i i).continuous_deriv (by norm_num)).sub (hu.continuous_deriv (by norm_num))
      have hw2_c : Continuous (fun t ↦ deriv^[2] (u_i i) t - deriv^[2] u t) :=
        (((contDiff_succ_iff_deriv.mp
          (show ContDiff ℝ ((1 : ℕ∞ω) + 1) (u_i i) from hu_i i)).2.2).continuous_deriv
          (by simp)).sub
        (((contDiff_succ_iff_deriv.mp
          (show ContDiff ℝ ((1 : ℕ∞ω) + 1) u from hu)).2.2).continuous_deriv (by simp))
      have heq1 : Set.EqOn (deriv (v i)) (fun t ↦ deriv (u_i i) t - deriv u t)
          (Set.Ioo (a_i i) (b_i i)) := fun t ht ↦
        (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun y hy ↦
          Real.patchIcc_of_mem (Set.Ioo_subset_Icc_self hy)).deriv.eq_of_nhds.trans
          ((((hu_i i).differentiable (by norm_num) t).hasDerivAt.sub
            (hu.differentiable (by norm_num) t).hasDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).deriv
      have heq2 : Set.EqOn (deriv^[2] (v i)) (fun t ↦ deriv^[2] (u_i i) t - deriv^[2] u t)
          (Set.Ioo (a_i i) (b_i i)) := fun t ht ↦ by
        change deriv (deriv (v i)) t = _
        exact (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) heq1).deriv.eq_of_nhds.trans
          ((((hu_i i).differentiable_deriv_two t).hasDerivAt.sub
            (hu.differentiable_deriv_two t).hasDerivAt).congr_of_eventuallyEq
            (Eventually.of_forall fun _ ↦ rfl)).deriv
      exact ⟨eqOn_Icc_of_eqOn_Ioo (hab_i i) hv1_c.continuousOn hw1_c.continuousOn heq1 hz,
        eqOn_Icc_of_eqOn_Ioo (hab_i i) hv2_c.continuousOn hw2_c.continuousOn heq2 hz⟩
    have hv_lim : Filter.Tendsto (fun i ↦ sSup ((fun z ↦
        |v i z| + |deriv (v i) z| + |deriv^[2] (v i) z|) '' Set.Icc (a_i i) (b_i i)))
        Filter.cofinite (nhds 0) := hlim.congr fun i ↦ by
      congr 1; refine Set.image_congr fun z hz ↦ ?_
      rw [hv_mem i z hz, (hv_deriv_Icc i z hz).1, (hv_deriv_Icc i z hz).2]
    have hsum_cd := Real.contDiff_two_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
    have hsum_d1 := Real.deriv_tsum_disjoint_Icc hab_i hdisj hv_cd hv_supp hv_lim
    have hg_eq : g = fun z ↦ u z + ∑' i, v i z := by
      ext z
      by_cases hexz : ∃ i : ι, z ∈ Set.Icc (a_i i) (b_i i)
      · obtain ⟨i, hzi⟩ := hexz
        dsimp only [g]
        rw [splicedApprox_of_mem u hdisj u_i hzi,
          tsum_eq_single i (fun j hj ↦ hv_supp j z (Set.disjoint_right.mp (hdisj hj) hzi)),
          hv_mem i z hzi]
        ring
      · push Not at hexz
        dsimp only [g]
        rw [splicedApprox_of_notMem u u_i hexz]
        simp [fun j ↦ hv_supp j z (hexz j)]
    have hv_d1_x : ∀ i, deriv (v i) x = 0 := fun i ↦ by
      rw [(Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds (hex i))
        (hv_supp i)).deriv.eq_of_nhds, deriv_const]
    have hd_add : deriv (fun z ↦ u z + ∑' i, v i z) x =
        deriv u x + deriv (fun z ↦ ∑' i, v i z) x :=
      (((hu.differentiable (by norm_num) x).hasDerivAt.add
        (hsum_cd.differentiable (by norm_num) x).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    rw [hg_eq, hd_add, hsum_d1 x]
    simp [hv_d1_x]

/-- Non-vacuity benchmark for `lemmaT8` on an infinite pairwise disjoint family of compact
intervals `[a_i n, b_i n] ⊆ (-1, 1)` with genuinely curved ambient function `u` and strictly
convex local replacements `u_i n = fun x ↦ x ^ 2` satisfying
`splicedApprox u a_i b_i u_i (7 / 24) ≠ u (7 / 24)`. -/
theorem lemmaT8_nonvacuity :
    let a_i : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ) + 4)
    let b_i : ℕ → ℝ := fun n ↦ 1 / (2 * (n : ℝ) + 3)
    let u : ℝ → ℝ := Real.patchIcc (1 / 4) (1 / 3) (fun x ↦ x ^ 2)
      (fun x ↦ x ^ 2 + (x - 1 / 4) ^ 3 * (1 / 3 - x) ^ 3)
    let u_i : ℕ → ℝ → ℝ := fun _ x ↦ x ^ 2
    ContDiffOn ℝ 2 (splicedApprox u a_i b_i u_i) (Set.Ioo (-1) 1) ∧
      ConvexOn ℝ (Set.Ioo (-1) 1) (splicedApprox u a_i b_i u_i) ∧
      splicedApprox u a_i b_i u_i (7 / 24) ≠ u (7 / 24) := by
  intro a_i b_i u u_i
  have hab_i : ∀ n, a_i n < b_i n := fun n ↦
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have hsub : ∀ n, Set.Icc (a_i n) (b_i n) ⊆ Set.Icc (0 : ℝ) (1 / 3) := fun n x hx ↦
    ⟨le_trans (by positivity) hx.1,
      hx.2.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))⟩
  have hsub_Ioo : ∀ n, Set.Icc (a_i n) (b_i n) ⊆ Set.Ioo (-1 : ℝ) 1 := fun n x hx ↦
    ⟨by linarith [(hsub n hx).1], by linarith [(hsub n hx).2]⟩
  have hdisj :
      Pairwise (fun i j ↦ Disjoint (Set.Icc (a_i i) (b_i i)) (Set.Icc (a_i j) (b_i j))) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)).symm
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hbj_ai : b_i j < a_i i :=
      one_div_lt_one_div_of_lt (by positivity) (by
        have hij' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt
        linarith)
    linarith [hxi.1, hxj.2]
  set q : ℝ → ℝ := fun x ↦ x ^ 2
  set p : ℝ → ℝ := fun x ↦ (x - 1 / 4) ^ 3 * (1 / 3 - x) ^ 3
  set w₀ : ℝ → ℝ := fun x ↦ q x + p x
  have hq_d1 : ∀ x, HasDerivAt q (2 * x) x := fun x ↦
    (hasDerivAt_pow 2 x).congr_deriv (by ring)
  have hq_d2_at : ∀ x, HasDerivAt (deriv q) 2 x := fun x ↦ by
    rw [funext fun z ↦ (hq_d1 z).deriv]
    simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
  have hq_d2 : ∀ x, deriv^[2] q x = 2 := fun x ↦ (hq_d2_at x).deriv
  have hp_d1 : ∀ x, HasDerivAt p
      (3 * (x - 1 / 4) ^ 2 * (1 / 3 - x) ^ 3 - 3 * (x - 1 / 4) ^ 3 * (1 / 3 - x) ^ 2) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun z : ℝ ↦ (z - 1 / 4) ^ 3) (3 * (x - 1 / 4) ^ 2) x := by
        convert ((hasDerivAt_id' x).sub_const (1 / 4 : ℝ)).pow 3 using 1; ring
      have h2 : HasDerivAt (fun z : ℝ ↦ (1 / 3 - z) ^ 3) (-3 * (1 / 3 - x) ^ 2) x := by
        convert ((hasDerivAt_id' x).const_sub (1 / 3 : ℝ)).pow 3 using 1; ring
      convert h1.mul h2 using 1; ring
  have hp_d2_at : ∀ x, HasDerivAt (deriv p)
      ((6 * (x - 1 / 4) * (1 / 3 - x) ^ 3 - 9 * (x - 1 / 4) ^ 2 * (1 / 3 - x) ^ 2) -
        (9 * (x - 1 / 4) ^ 2 * (1 / 3 - x) ^ 2 - 6 * (x - 1 / 4) ^ 3 * (1 / 3 - x))) x :=
    fun x ↦ by
      rw [funext fun z ↦ (hp_d1 z).deriv]
      have ha2 : HasDerivAt (fun z : ℝ ↦ (z - 1 / 4) ^ 2) (2 * (x - 1 / 4)) x := by
        convert ((hasDerivAt_id' x).sub_const (1 / 4 : ℝ)).pow 2 using 1; ring
      have ha3 : HasDerivAt (fun z : ℝ ↦ (z - 1 / 4) ^ 3) (3 * (x - 1 / 4) ^ 2) x := by
        convert ((hasDerivAt_id' x).sub_const (1 / 4 : ℝ)).pow 3 using 1; ring
      have hb2 : HasDerivAt (fun z : ℝ ↦ (1 / 3 - z) ^ 2) (-2 * (1 / 3 - x)) x := by
        convert ((hasDerivAt_id' x).const_sub (1 / 3 : ℝ)).pow 2 using 1; ring
      have hb3 : HasDerivAt (fun z : ℝ ↦ (1 / 3 - z) ^ 3) (-3 * (1 / 3 - x) ^ 2) x := by
        convert ((hasDerivAt_id' x).const_sub (1 / 3 : ℝ)).pow 3 using 1; ring
      convert ((ha2.const_mul 3).mul hb3).sub ((ha3.const_mul 3).mul hb2) using 1; ring
  have hw₀_d1 : ∀ x, deriv w₀ x = deriv q x + deriv p x := fun x ↦ by
    rw [(hq_d1 x).deriv, (hp_d1 x).deriv]
    exact (((hq_d1 x).add (hp_d1 x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hw₀_d2 : ∀ x, deriv^[2] w₀ x = deriv^[2] q x + deriv (deriv p) x := fun x ↦ by
    change deriv (deriv w₀) x = deriv^[2] q x + deriv (deriv p) x
    rw [funext hw₀_d1, hq_d2 x, (hp_d2_at x).deriv]
    exact (((hq_d2_at x).add (hp_d2_at x)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)).deriv
  have hp0_l : p (1 / 4) = 0 := by dsimp [p]; norm_num
  have hp1_l : deriv p (1 / 4) = 0 := by rw [(hp_d1 _).deriv]; norm_num
  have hp2_l : deriv (deriv p) (1 / 4) = 0 := by rw [(hp_d2_at _).deriv]; norm_num
  have hp0_r : p (1 / 3) = 0 := by dsimp [p]; norm_num
  have hp1_r : deriv p (1 / 3) = 0 := by rw [(hp_d1 _).deriv]; norm_num
  have hp2_r : deriv (deriv p) (1 / 3) = 0 := by rw [(hp_d2_at _).deriv]; norm_num
  have hu_eq_patch : u = Real.patchIcc (1 / 4) (1 / 3) q w₀ := rfl
  have hu_cd : ContDiff ℝ 2 u := by
    rw [hu_eq_patch]
    exact Real.contDiff_two_patchIcc_of_contDiff (by norm_num)
      (by fun_prop) (by fun_prop)
      (by dsimp [w₀]; rw [hp0_l, add_zero])
      (by rw [hw₀_d1, hp1_l, add_zero])
      (by rw [hw₀_d2, hp2_l, add_zero])
      (by dsimp [w₀]; rw [hp0_r, add_zero])
      (by rw [hw₀_d1, hp1_r, add_zero])
      (by rw [hw₀_d2, hp2_r, add_zero])
  have ha0 : a_i 0 = 1 / 4 := by dsimp [a_i]; norm_num
  have hb0 : b_i 0 = 1 / 3 := by dsimp [b_i]; norm_num
  have hu_outside_0 : ∀ x ∉ Set.Ioo (1 / 4 : ℝ) (1 / 3),
      u x = q x ∧ deriv u x = deriv q x ∧ deriv^[2] u x = deriv^[2] q x := by
    let zf : ℝ → ℝ := fun _ ↦ 0
    have hzf_d1 : ∀ z, deriv zf z = 0 := fun _ ↦ deriv_const _ 0
    have hzf_d2 : ∀ z, deriv^[2] zf z = 0 := fun z ↦ by
      change deriv (deriv zf) z = 0; rw [funext hzf_d1, deriv_const]
    set v₀ := Real.patchIcc (1 / 4) (1 / 3) zf p
    have hv : ContDiff ℝ 2 v₀ :=
      Real.contDiff_two_patchIcc_of_contDiff (by norm_num) contDiff_const (by fun_prop)
        hp0_l (by rw [hp1_l, hzf_d1]) (by rw [hzf_d2]; exact hp2_l)
        hp0_r (by rw [hp1_r, hzf_d1]) (by rw [hzf_d2]; exact hp2_r)
    have hu_decomp : u = fun z ↦ q z + v₀ z := by
      ext z; dsimp [u, v₀, zf, q, p]
      by_cases hz : z ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)
      · rw [Real.patchIcc_of_mem hz, Real.patchIcc_of_mem hz]
      · rw [Real.patchIcc_of_notMem hz, Real.patchIcc_of_notMem hz]; simp
    have hv_out_Icc : ∀ z ∉ Set.Icc (1 / 4 : ℝ) (1 / 3),
        v₀ z = 0 ∧ deriv v₀ z = 0 ∧ deriv^[2] v₀ z = 0 := fun z hz ↦ by
      have h0 : v₀ z = 0 := Real.patchIcc_of_notMem hz
      have hd1 : ∀ y ∉ Set.Icc (1 / 4 : ℝ) (1 / 3), deriv v₀ y = 0 := fun y hy ↦ by
        rw [(Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hy)
          fun t ht ↦ Real.patchIcc_of_notMem ht).deriv.eq_of_nhds]
        simp [zf]
      have hd2 : deriv^[2] v₀ z = 0 := by
        change deriv (deriv v₀) z = 0
        rw [(Filter.eventuallyEq_of_mem (isClosed_Icc.isOpen_compl.mem_nhds hz)
          hd1).deriv.eq_of_nhds, deriv_const]
      exact ⟨h0, hd1 z hz, hd2⟩
    have hv_end : ∀ z : ℝ, z = 1 / 4 ∨ z = 1 / 3 →
        v₀ z = 0 ∧ deriv v₀ z = 0 ∧ deriv^[2] v₀ z = 0 := by
      have hlimL : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ y < (1 / 4 : ℝ), φ y = 0) → φ (1 / 4) = 0 :=
        fun hφ h0 ↦ tendsto_nhds_unique
          (hφ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 / 4))))
          (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy
                                         exact (h0 y hy).symm))
      have hlimR : ∀ {φ : ℝ → ℝ}, Continuous φ → (∀ y > (1 / 3 : ℝ), φ y = 0) → φ (1 / 3) = 0 :=
        fun hφ h0 ↦ tendsto_nhds_unique
          (hφ.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 / 3))))
          (tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with y hy
                                         exact (h0 y hy).symm))
      have hv2_c : Continuous (deriv^[2] v₀) :=
        ((contDiff_succ_iff_deriv.mp
          (show ContDiff ℝ ((1 : ℕ∞ω) + 1) v₀ from hv)).2.2).continuous_deriv (by simp)
      rintro z (rfl | rfl)
      · exact ⟨hlimL hv.continuous fun y hy ↦ (hv_out_Icc y fun h ↦ hy.not_ge h.1).1,
          hlimL (hv.continuous_deriv (by norm_num)) fun y hy ↦
            (hv_out_Icc y fun h ↦ hy.not_ge h.1).2.1,
          hlimL hv2_c fun y hy ↦ (hv_out_Icc y fun h ↦ hy.not_ge h.1).2.2⟩
      · exact ⟨hlimR hv.continuous fun y hy ↦ (hv_out_Icc y fun h ↦ hy.not_ge h.2).1,
          hlimR (hv.continuous_deriv (by norm_num)) fun y hy ↦
            (hv_out_Icc y fun h ↦ hy.not_ge h.2).2.1,
          hlimR hv2_c fun y hy ↦ (hv_out_Icc y fun h ↦ hy.not_ge h.2).2.2⟩
    have hv_zero : ∀ z ∉ Set.Ioo (1 / 4 : ℝ) (1 / 3),
        v₀ z = 0 ∧ deriv v₀ z = 0 ∧ deriv^[2] v₀ z = 0 := fun z hz ↦ by
      by_cases hzIcc : z ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)
      · rcases hzIcc.1.eq_or_lt with rfl | h1
        · exact hv_end _ (Or.inl rfl)
        · rcases hzIcc.2.eq_or_lt with rfl | h2
          · exact hv_end _ (Or.inr rfl)
          · exact False.elim (hz ⟨h1, h2⟩)
      · exact hv_out_Icc z hzIcc
    intro x hx
    obtain ⟨h0, h1, h2⟩ := hv_zero x hx
    have hdu : ∀ z, deriv u z = deriv q z + deriv v₀ z := fun z ↦ by
      rw [hu_decomp, (hq_d1 z).deriv]
      exact (((hq_d1 z).add (hv.differentiable (by norm_num) z).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    have hd2u : deriv^[2] u x = deriv^[2] q x + deriv^[2] v₀ x := by
      change deriv (deriv u) x = deriv^[2] q x + deriv (deriv v₀) x
      rw [funext hdu, hq_d2 x]
      exact (((hq_d2_at x).add (hv.differentiable_deriv_two x).hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)).deriv
    exact ⟨by rw [hu_decomp]; simp [h0], by rw [hdu, h1, add_zero], by rw [hd2u, h2, add_zero]⟩
  have hmatch_end : ∀ (n : ℕ) (z : ℝ), z = a_i n ∨ z = b_i n →
      u_i n z = u z ∧ deriv (u_i n) z = deriv u z ∧ deriv^[2] (u_i n) z = deriv^[2] u z := by
    intro n z hz
    have hz_not : z ∉ Set.Ioo (1 / 4 : ℝ) (1 / 3) := by
      rw [← ha0, ← hb0]
      rcases eq_or_ne n 0 with rfl | hn
      · rcases hz with rfl | rfl <;> simp
      · have hzIcc : z ∈ Set.Icc (a_i n) (b_i n) := by
          rcases hz with rfl | rfl
          · exact left_mem_Icc.mpr (hab_i n).le
          · exact right_mem_Icc.mpr (hab_i n).le
        exact fun hIoo ↦ Set.disjoint_left.mp (hdisj hn) hzIcc (Set.Ioo_subset_Icc_self hIoo)
    obtain ⟨e0, e1, e2⟩ := hu_outside_0 z hz_not
    exact ⟨e0.symm, e1.symm, e2.symm⟩
  have hlim : Filter.Tendsto (fun n ↦
      sSup ((fun x ↦ |u_i n x - u x| + |deriv (u_i n) x - deriv u x| +
        |deriv^[2] (u_i n) x - deriv^[2] u x|) '' Set.Icc (a_i n) (b_i n)))
      Filter.cofinite (nhds 0) := by
    refine tendsto_nhds_of_eventually_eq ?_
    have hcof : ∀ᶠ n : ℕ in Filter.cofinite, n ≠ 0 := by simp [Filter.eventually_cofinite]
    refine hcof.mono fun n hn ↦ ?_
    have himg : ((fun x ↦ |u_i n x - u x| + |deriv (u_i n) x - deriv u x| +
        |deriv^[2] (u_i n) x - deriv^[2] u x|) '' Set.Icc (a_i n) (b_i n)) = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_singleton_iff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hx_not : x ∉ Set.Ioo (1 / 4 : ℝ) (1 / 3) := by
          rw [← ha0, ← hb0]
          exact fun hIoo ↦ Set.disjoint_left.mp (hdisj hn) hx (Set.Ioo_subset_Icc_self hIoo)
        obtain ⟨e0, e1, e2⟩ := hu_outside_0 x hx_not
        have hui_eq : u_i n = q := rfl
        rw [hui_eq, e0, e1, e2]; simp
      · rintro rfl
        refine ⟨a_i n, left_mem_Icc.mpr (hab_i n).le, ?_⟩
        obtain ⟨e0, e1, e2⟩ := hmatch_end n (a_i n) (Or.inl rfl)
        rw [e0, e1, e2]; simp
    rw [himg, csSup_singleton]
  have hq_conv : ∀ n, ConvexOn ℝ (Set.Icc (a_i n) (b_i n)) (u_i n) := fun n ↦
    (Monotone.convexOn_univ_of_deriv (fun z ↦ (hq_d1 z).differentiableAt)
      fun x y hxy ↦ by rw [(hq_d1 x).deriv, (hq_d1 y).deriv]; linarith).subset
      (Set.subset_univ _) (convex_Icc _ _)
  obtain ⟨hg_cd, hg_conv⟩ := lemmaT8 hab_i hsub_Ioo hdisj hu_cd.contDiffOn
    (fun _ ↦ (by fun_prop : ContDiff ℝ 2 q).contDiffOn)
    (fun n ↦ (hmatch_end n _ (Or.inl rfl)).1)
    (fun n ↦ (hmatch_end n _ (Or.inl rfl)).2.1)
    (fun n ↦ (hmatch_end n _ (Or.inl rfl)).2.2)
    (fun n ↦ (hmatch_end n _ (Or.inr rfl)).1)
    (fun n ↦ (hmatch_end n _ (Or.inr rfl)).2.1)
    (fun n ↦ (hmatch_end n _ (Or.inr rfl)).2.2)
    hlim
    (fun x _ hx ↦ by
      have hx0 : x ∉ Set.Ioo (1 / 4 : ℝ) (1 / 3) := by rw [← ha0, ← hb0]; exact hx 0
      rw [(hu_outside_0 x hx0).2.2, hq_d2 x]; norm_num)
    hq_conv
  refine ⟨hg_cd, hg_conv, ?_⟩
  have hmem0 : (7 / 24 : ℝ) ∈ Set.Icc (a_i 0) (b_i 0) := by rw [ha0, hb0]; norm_num
  have hmem0' : (7 / 24 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := by norm_num
  rw [splicedApprox_of_mem u hdisj u_i hmem0]
  dsimp [u_i, u]
  rw [Real.patchIcc_of_mem hmem0']
  norm_num

end Papers.arxiv_2505_22975
