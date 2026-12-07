/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Maximiliano Lioi,
   Emilio Vilches, "Inexact Catching-Up Algorithm for Moreau's Sweeping Processes",
   arXiv:2501.04781, https://arxiv.org/abs/2501.04781. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04781.Defs

import Papers.arxiv_2501_04781.CatchingUpGrid
import Papers.arxiv_2501_04781.CatchingUpScheme
import Papers.arxiv_2501_04781.ProxRegularConvergence
import Papers.arxiv_2501_04781.WeakCompactConvergence
import Papers.arxiv_2501_04781.WeakDerivCompact
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Subsequence Convergence for Equi-Uniformly Subsmooth and Fixed Sets

Formalization of Sections 5 and 6 of Garrido–Lioi–Vilches
(`arXiv:2501.04781`):

- **Theorem 5.1 (`inexactCatchingUp_subseq_tendsto_of_isEquiUniformlySubsmooth`)**: When the moving
  sets `(C(t))_{t \in [0, T]}` are equi-uniformly subsmooth and ball-compact, the inexact
  catching-up sequence `(x_n)` converges uniformly (up to a subsequence) to a Lipschitz continuous
  solution $x(\cdot)$ of Eq. (6).
- **Theorem 6.1 (`inexactCatchingUp_subseq_tendsto_fixedSet`)**: When the moving set is fixed
  $C(t) \equiv C_0$ with $C_0$ closed and ball-compact (with no regularity assumption on $C_0$),
  `(x_n)` converges uniformly (up to a subsequence) to a Lipschitz solution $x(\cdot)$ of
  Eq. (18) satisfying $\|\dot{x}(t)\| \le 2(h(x(t)) + \sqrt{\gamma})$ a.e. on
  $[0, T]$.

## Main declarations

- `Papers.arxiv_2501_04781.inexactCatchingUp_subseq_tendsto_of_isEquiUniformlySubsmooth`
- `Papers.arxiv_2501_04781.inexactCatchingUp_subseq_tendsto_fixedSet`

## Source correspondence

- `Inexact_Catching-Up_Algorithm_for_Moreau_s_Sweeping_Processes_arxiv.tex` (`arXiv:2501.04781`):
  - Section 5, Theorem 5.1.
  - Section 6, Theorem 6.1.

## Formalization Notes

None.
-/

public section

open Filter intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2501_04781

/-! ### Variational, Compactness, and Mazur Subsequence Helpers -/

section SharedConvergenceHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma surjective_inclusionInDoubleDual_hilbert [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let Φ' : StrongDual ℝ H :=
    { toLinearMap := Φ.toLinearMap.comp (InnerProductSpace.toDual ℝ H).toLinearMap
      cont := Φ.continuous.comp (InnerProductSpace.toDual ℝ H).continuous }
  refine ⟨(InnerProductSpace.toDual ℝ H).symm Φ', ?_⟩
  ext ψ
  let y : H := (InnerProductSpace.toDual ℝ H).symm ψ
  have hy : InnerProductSpace.toDual ℝ H y = ψ := (InnerProductSpace.toDual ℝ H).apply_symm_apply ψ
  change ψ ((InnerProductSpace.toDual ℝ H).symm Φ') = Φ ψ
  rw [← hy, InnerProductSpace.toDual_apply_apply, real_inner_comm,
    ← InnerProductSpace.toDual_apply_apply, (InnerProductSpace.toDual ℝ H).apply_symm_apply]
  rfl

private lemma exists_mem_closedBall_inter_F_of_tendsto [CompleteSpace H]
    {F_t : H → Set H}
    (hF_cl : ∀ y : H, IsClosed (F_t y)) (hF_conv : ∀ y : H, Convex ℝ (F_t y))
    (hF_usc : ∀ K : Set (WeakSpace ℝ H), IsClosed K →
      IsClosed {y : H | (F_t y ∩ (toWeakSpace ℝ H ⁻¹' K)).Nonempty})
    {x : H} {R₀ : ℝ} {b w : ℕ → H} {R : ℕ → ℝ}
    (hb_mem : ∀ j : ℕ, b j ∈ Metric.closedBall (0 : H) (R j) ∩ F_t (w j))
    (hw_lim : Tendsto w atTop (𝓝 x)) (hR_lim : Tendsto R atTop (𝓝 R₀)) :
    (Metric.closedBall (0 : H) R₀ ∩ F_t x).Nonempty := by
  have hcl_ball : ∀ r : ℝ, IsClosed {y : H | (F_t y ∩ Metric.closedBall (0 : H) r).Nonempty} := by
    intro r
    have hK_comp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) :=
      TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
        surjective_inclusionInDoubleDual_hilbert isClosed_closedBall
        (convex_closedBall (0 : H) r) isBounded_closedBall
    have hK_pre : toWeakSpace ℝ H ⁻¹' (toWeakSpace ℝ H '' Metric.closedBall (0 : H) r) =
        Metric.closedBall (0 : H) r := (toWeakSpace ℝ H).injective.preimage_image _
    simpa only [hK_pre] using hF_usc _ hK_comp.isClosed
  let S : ℕ → Set (WeakSpace ℝ H) := fun m ↦
    toWeakSpace ℝ H '' (Metric.closedBall (0 : H) (R₀ + 1 / ((m : ℝ) + 1)) ∩ F_t x)
  have hS_ne : ∀ m : ℕ, (S m).Nonempty := fun m ↦ by
    have hx_mem :
        x ∈ {y : H | (F_t y ∩ Metric.closedBall (0 : H) (R₀ + 1 / ((m : ℝ) + 1))).Nonempty} := by
      refine (hcl_ball _).mem_of_tendsto hw_lim ?_
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hR_lim (1 / ((m : ℝ) + 1)) (by positivity)
      refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
      have hRj : R j ≤ R₀ + 1 / ((m : ℝ) + 1) := by
        have hd := hN j hj; rw [Real.dist_eq] at hd
        linarith [le_abs_self (R j - R₀)]
      exact ⟨b j, (hb_mem j).2, Metric.closedBall_subset_closedBall hRj (hb_mem j).1⟩
    obtain ⟨y, hyF, hyB⟩ := hx_mem
    exact ⟨toWeakSpace ℝ H y, y, ⟨hyB, hyF⟩, rfl⟩
  have hS_comp : ∀ m : ℕ, IsCompact (S m) := fun m ↦
    TauCeti.isCompact_toWeakSpace_of_isClosed_of_convex_of_isBounded
      surjective_inclusionInDoubleDual_hilbert
      (isClosed_closedBall.inter (hF_cl x))
      ((convex_closedBall (0 : H) _).inter (hF_conv x))
      (isBounded_closedBall.subset Set.inter_subset_left)
  have hS_anti : Antitone S := by
    intro m n hmn
    refine Set.image_mono (Set.inter_subset_inter_left _ (Metric.closedBall_subset_closedBall ?_))
    have hmn' : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (m : ℝ) + 1) hmn']
  obtain ⟨w₀, hw₀⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S (fun m n ↦ ⟨max m n, hS_anti (le_max_left m n), hS_anti (le_max_right m n)⟩)
    hS_ne hS_comp (fun m ↦ (hS_comp m).isClosed)
  have hw₀_m : ∀ m : ℕ, (toWeakSpace ℝ H).symm w₀ ∈
      Metric.closedBall (0 : H) (R₀ + 1 / ((m : ℝ) + 1)) ∩ F_t x := fun m ↦ by
    obtain ⟨y, hy, rfl⟩ := Set.mem_iInter.mp hw₀ m
    simpa using hy
  refine ⟨(toWeakSpace ℝ H).symm w₀, Metric.mem_closedBall.mpr ?_, (hw₀_m 0).2⟩
  rw [dist_zero_right]
  refine ge_of_tendsto'
    (by simpa only [add_zero] using
      (tendsto_const_nhds (x := R₀)).add tendsto_one_div_add_atTop_nhds_zero_nat)
    fun m ↦ ?_
  have hm := (hw₀_m m).1
  rwa [Metric.mem_closedBall, dist_zero_right] at hm

private lemma clarkeGradSubdiff_infDist_subset_clarkeNormalCone {S : Set H} {x : H} (hx : x ∈ S) :
    VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z S) x ⊆
      VariationalAnalysis.clarkeNormalCone S x := by
  intro g hg
  rw [VariationalAnalysis.mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff]
  refine ⟨hx, fun d hd ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  rw [VariationalAnalysis.mem_clarkeTangentCone_iff] at hd
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 (hd.2 (ε / 2) (half_pos hε))
  obtain ⟨δ, hδ_pos, hδP⟩ := mem_nhdsWithin_iff.mp hP
  have hdir_le :
      VariationalAnalysis.clarkeDirDeriv (fun z ↦ Metric.infDist z S) x d ≤ (ε : EReal) := by
    rw [VariationalAnalysis.clarkeDirDeriv_def, Filter.limsup_eq]
    refine sInf_le (Filter.mem_of_superset
      (Filter.prod_mem_prod (Metric.ball_mem_nhds x (by positivity : 0 < δ / 3))
        (Filter.inter_mem hQ self_mem_nhdsWithin)) ?_)
    rintro ⟨y, t⟩ ⟨hy_ball, htQ, ht_pos⟩
    dsimp only at hy_ball htQ ht_pos
    have hyx : dist y x < δ / 3 := Metric.mem_ball.mp hy_ball
    let r : ℝ := min (δ / 3) (t * (ε / 2))
    have hr_pos : 0 < r := lt_min (by positivity) (mul_pos ht_pos (half_pos hε))
    obtain ⟨y', hy'S, hyy'⟩ :=
      (Metric.infDist_lt_iff ⟨x, hx⟩).1 (lt_add_of_pos_right (Metric.infDist y S) hr_pos)
    have hdy_le : Metric.infDist y S ≤ dist y x := Metric.infDist_le_dist_of_mem hx
    have hy'_ball : y' ∈ Metric.ball x δ ∩ S := by
      refine ⟨Metric.mem_ball.mpr ?_, hy'S⟩
      have htri := dist_triangle y' y x; rw [dist_comm y' y] at htri
      linarith [min_le_left (δ / 3) (t * (ε / 2))]
    obtain ⟨w, hw_norm, hy'wS⟩ := hPQ (hδP hy'_ball) htQ
    dsimp only at hy'wS
    have hdist_le : Metric.infDist (y + t • d) S ≤ dist (y + t • d) (y' + t • w) :=
      Metric.infDist_le_dist_of_mem hy'wS
    have hsplit : (y + t • d) - (y' + t • w) = (y - y') + t • (d - w) := by rw [smul_sub]; abel
    have hstep : dist (y + t • d) (y' + t • w) ≤ dist y y' + t * ‖w - d‖ := by
      rw [dist_eq_norm, hsplit, dist_eq_norm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le, norm_sub_rev d w]
    have hquot : (Metric.infDist (y + t • d) S - Metric.infDist y S) / t ≤ ε := by
      rw [div_le_iff₀ ht_pos]
      linarith [min_le_right (δ / 3) (t * (ε / 2)),
        mul_le_mul_of_nonneg_left hw_norm.le ht_pos.le]
    exact EReal.coe_le_coe_iff.mpr hquot
  have hle_ereal : (inner ℝ g d : EReal) ≤ (ε : EReal) :=
    (VariationalAnalysis.mem_clarkeGradSubdiff_iff_forall_inner_le.mp hg d).trans hdir_le
  simpa using EReal.coe_le_coe_iff.mp hle_ereal

private lemma tendsto_tolerances_zero {T : ℝ} {ε η : ℕ → ℝ} (hT : 0 < T)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0)) :
    Tendsto (fun n ↦ Real.sqrt (ε (n + 1))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ η (n + 1)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ T / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  let μ : ℕ → ℝ := fun n ↦ T / (n : ℝ)
  have hμ_lim : Tendsto μ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsqrt_div : Tendsto (fun n ↦ Real.sqrt (ε n) / μ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using Real.continuous_sqrt.continuousAt.tendsto.comp hε_lim)
    by_cases hn : n = 0
    · subst hn; simp [μ]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
      have hμp : 0 < μ n := div_pos hT (Nat.cast_pos.mpr hn_pos)
      dsimp only [Function.comp_apply]
      rw [Real.norm_of_nonneg (by positivity),
        ← Real.sqrt_sq (div_nonneg (Real.sqrt_nonneg _) hμp.le),
        div_pow, Real.sq_sqrt (h_tol n hn_pos).1.le]
  have hmul_zero : ∀ {a : ℕ → ℝ}, Tendsto (fun n ↦ a n / μ n) atTop (𝓝 0) →
      Tendsto a atTop (𝓝 0) := fun {a} ha ↦ by
    refine (by simpa using ha.mul hμ_lim :
      Tendsto (fun n ↦ (a n / μ n) * μ n) atTop (𝓝 0)).congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with n hn
    exact div_mul_cancel₀ (a n) (div_pos hT (Nat.cast_pos.mpr hn)).ne'
  exact ⟨(hmul_zero hsqrt_div).comp (tendsto_add_atTop_nat 1),
    (hmul_zero hη_lim).comp (tendsto_add_atTop_nat 1),
    hμ_lim.comp (tendsto_add_atTop_nat 1)⟩

omit [InnerProductSpace ℝ H] in
private lemma isCompact_closure_range_of_tendsto_infDist {S : Set H}
    (hS_ne : S.Nonempty) (hS_bc : isBallCompact S) {u : ℕ → H} {R : ℝ}
    (hu_bdd : ∀ n, ‖u n‖ ≤ R) {d : ℕ → ℝ} (hd_lim : Tendsto d atTop (𝓝 0))
    (hu_dist : ∀ n, Metric.infDist (u n) S ≤ d n) :
    IsCompact (closure (Set.range u)) := by
  obtain ⟨D₀, hD₀⟩ := hd_lim.bddAbove_range
  let D : ℝ := max 0 D₀
  let B : ℝ := max 0 R + D + 1
  have hB_pos : 0 < B := by dsimp [B, D]; positivity
  choose y hyS hy_dist using fun n : ℕ ↦
    (Metric.infDist_lt_iff hS_ne).1
      (lt_add_of_le_of_pos (hu_dist n) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hy_ball : ∀ n : ℕ, y n ∈ S ∩ Metric.closedBall (0 : H) B := fun n ↦ by
    refine ⟨hyS n, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right]
    have h1 := hy_dist n; rw [dist_eq_norm] at h1
    have h2 : d n ≤ D := (hD₀ ⟨n, rfl⟩).trans (le_max_right _ _)
    have h3 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    have h4 : ‖y n‖ ≤ ‖u n‖ + ‖u n - y n‖ := by
      have : y n = u n - (u n - y n) := by abel
      conv_lhs => rw [this]
      exact norm_sub_le (u n) (u n - y n)
    dsimp [B]; linarith [hu_bdd n, le_max_right (0 : ℝ) R]
  rw [isCompact_iff_isSeqCompact]
  intro z hz
  have hex_m : ∀ k : ℕ, ∃ m : ℕ, dist (z k) (u m) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨_, ⟨m, rfl⟩, hzw⟩ :=
      Metric.mem_closure_iff.mp (hz k) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨m, hzw⟩
  choose m hm_dist using hex_m
  obtain ⟨y₀, _, ψ, hψ_mono, hyψ_lim⟩ :=
    (hS_bc B hB_pos).tendsto_subseq (fun k ↦ hy_ball (m k))
  by_cases hfin : ∃ N : ℕ, ∃ᶠ k in atTop, m (ψ k) = N
  · obtain ⟨N, hN⟩ := hfin
    obtain ⟨α, hα_mono, hα_eq⟩ := extraction_of_frequently_atTop hN
    refine ⟨u N, subset_closure (mem_range_self N), ψ ∘ α, hψ_mono.comp hα_mono,
      Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun j hj ↦ ?_⟩
    have h1 := hm_dist (ψ (α j)); rw [hα_eq j] at h1
    have hK_le : (K : ℝ) + 1 ≤ ((ψ (α j) : ℕ) : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hj.trans ((hψ_mono.comp hα_mono).id_le j)) 1
    exact h1.trans ((one_div_le_one_div_of_le (by positivity) hK_le).trans_lt hK)
  · push Not at hfin
    have hm_tendsto : Tendsto (fun k ↦ m (ψ k)) atTop atTop := by
      rw [Filter.tendsto_atTop]; intro M
      filter_upwards [(eventually_all_finset (Finset.range M)).mpr fun N _ ↦ hfin N] with k hk
      by_contra hlt; exact hk (m (ψ k)) (Finset.mem_range.mpr (not_le.mp hlt)) rfl
    have hlim_uy : Tendsto (fun k ↦ dist (u (m (ψ k))) (y (m (ψ k)))) atTop (𝓝 0) := by
      have hsum : Tendsto (fun k ↦ d (m (ψ k)) + 1 / ((m (ψ k) : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, add_zero] using
          (hd_lim.comp hm_tendsto).add (tendsto_one_div_add_atTop_nhds_zero_nat.comp hm_tendsto)
      exact squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hy_dist (m (ψ k))).le) hsum
    have hlim_uy₀ : Tendsto (fun k ↦ u (m (ψ k))) atTop (𝓝 y₀) :=
      tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (g := fun k ↦ dist (u (m (ψ k))) (y (m (ψ k))) + dist (y (m (ψ k))) y₀)
        (fun k ↦ dist_triangle _ (y (m (ψ k))) _)
        (by simpa only [Function.comp_apply, add_zero] using
          hlim_uy.add (tendsto_iff_dist_tendsto_zero.mp hyψ_lim)))
    have hlim_zu : Tendsto (fun k ↦ dist (z (ψ k)) (u (m (ψ k)))) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ (hm_dist (ψ k)).le)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
    refine ⟨y₀, isClosed_closure.mem_of_tendsto hlim_uy₀
      (Filter.Eventually.of_forall fun k ↦ subset_closure (mem_range_self (m (ψ k)))),
      ψ, hψ_mono, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ dist_triangle _ (u (m (ψ k))) _)
        (by simpa using hlim_zu.add (tendsto_iff_dist_tendsto_zero.mp hlim_uy₀)))⟩

omit [InnerProductSpace ℝ H] in
private lemma h_bound_of_norm_le {h : H → ℝ} {L_h K₂ : ℝ} (x₀ : H)
    (hLh : 0 ≤ L_h) (hh_lip : LipschitzWith (Real.toNNReal L_h) h) {z : H} (hz : ‖z‖ ≤ K₂) :
    h z ≤ h x₀ + L_h * (K₂ + ‖x₀‖) := by
  have hd := hh_lip.dist_le_mul z x₀
  rw [Real.coe_toNNReal L_h hLh, Real.dist_eq, dist_eq_norm] at hd
  have h1 : h z - h x₀ ≤ L_h * ‖z - x₀‖ := (le_abs_self _).trans hd
  have h2 : ‖z - x₀‖ ≤ K₂ + ‖x₀‖ := (norm_sub_le z x₀).trans (by linarith)
  nlinarith

private lemma catchingUp_subseq_mazur_data [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H} {h : H → ℝ} {T L_h γ L_C : ℝ} {x₀ : H}
    {ε η : ℕ → ℝ} {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hF1 : HypF1 F T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hLC : 0 ≤ L_C) (hx₀ : x₀ ∈ C 0)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (hC_bc : ∀ t ∈ Set.Icc 0 T, isBallCompact (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    ∃ (x : ℝ → H) (φ : ℕ → ℕ) (v : ℝ → H) (K₂ K₇ : ℝ) (σ : ℕ → ℝ)
        (lam_n : ℕ → ℝ → ℝ) (v_piece : ℕ → ℝ → H),
      StrictMono φ ∧ 0 ≤ K₂ ∧ 0 < K₇ ∧
      (∀ j : ℕ, 0 < φ j) ∧
      (∀ ε' > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc 0 T, ‖xCurve (φ j) t - x t‖ < ε') ∧
      LipschitzOnWith (Real.toNNReal K₇) x (Set.Icc 0 T) ∧
      x 0 = x₀ ∧
      (∀ t ∈ Set.Icc 0 T, x t ∈ C t) ∧
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      Tendsto (fun n ↦ (4 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) atTop (𝓝 0) ∧
      (∀ n > 0, 0 ≤ σ n) ∧
      (∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ K₂) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : ℕ,
        lam_n (φ j) t = 4 * Real.sqrt (σ (φ j)) +
          (L_C + h (xCurve (φ j) (gridStepLeft T (φ j) t)) + Real.sqrt γ) *
            (T / ((φ j : ℕ) : ℝ)) + η (φ j)) ∧
      (∀ t ∈ Set.Icc 0 T, Tendsto (fun j ↦ xCurve (φ j) (gridStepLeft T (φ j) t)) atTop (𝓝 (x t))) ∧
      (∀ t ∈ Set.Icc 0 T, Tendsto (fun j ↦ v_piece (φ j) t) atTop (𝓝 (x t))) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ j : ℕ,
        v_piece (φ j) t ∈ C (gridStepRight T (φ j) t) ∧
        ‖xCurve (φ j) (gridStepLeft T (φ j) t)‖ ≤ K₂) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
        HasDerivAt x (v t) t ∧
        (∀ j : ℕ,
          f t (xCurve (φ j) (gridStepLeft T (φ j) t)) ∈
            F t (xCurve (φ j) (gridStepLeft T (φ j) t)) ∧
          ‖f t (xCurve (φ j) (gridStepLeft T (φ j) t))‖ ≤
            h (xCurve (φ j) (gridStepLeft T (φ j) t)) + Real.sqrt γ ∧
          inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t ∈
            (-(lam_n (φ j) t / (T / ((φ j : ℕ) : ℝ)))) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T (φ j) t)))
                (v_piece (φ j) t) +
            {f t (xCurve (φ j) (gridStepLeft T (φ j) t))} +
            Metric.closedBall 0 ((3 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ)))) ∧
        ∀ m : ℕ, v t ∈ closure (convexHull ℝ
          {y : H | ∃ j ≥ m, inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t = y}) := by
  obtain ⟨⟨_, _, K₂, hK₂, _, _, _, _, _, _, hpart_a⟩, ⟨K₆, _, hpart_b⟩,
    ⟨K₇, hK₇, hpart_c⟩, ⟨K₃, _, hsqrt_σ_lim, hpart_d⟩⟩ :=
    inexactCatchingUp_properties (h := h) (γ := γ) hT hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl
      hC_fin hC_lip h_tol hε_lim hη_lim hseq
  dsimp only at hsqrt_σ_lim hpart_d
  set σ : ℕ → ℝ := fun n ↦ 2 * ε n + 2 * K₃ * η n * (T / (n : ℝ)) + 4 * η n ^ 2
  set lam_n : ℕ → ℝ → ℝ := fun n t ↦
    4 * Real.sqrt (σ n) +
      (L_C + h (xCurve n (gridStepLeft T n t)) + Real.sqrt γ) * (T / (n : ℝ)) + η n
  have hf_norm_ae : ∀ z : H,
      ∀ᵐ s ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)), ‖f s z‖ ≤ h z + Real.sqrt γ := by
    intro z; rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hF2.2.2.2 z)] with s hds hs
    have hsel := (hF3.2 z).2 s hs
    rw [mem_approxProj_iff, zero_sub, norm_neg] at hsel
    have hd_nonneg : 0 ≤ Metric.infDist 0 (F s z) := Metric.infDist_nonneg
    have hsq : ‖f s z‖ ^ 2 < (Metric.infDist 0 (F s z) + Real.sqrt γ) ^ 2 := by
      have : Real.sqrt γ ^ 2 = γ := Real.sq_sqrt hF3.1.le
      nlinarith [Real.sqrt_nonneg γ]
    have hle : ‖f s z‖ ≤ Metric.infDist 0 (F s z) + Real.sqrt γ := by
      nlinarith [norm_nonneg (f s z), Real.sqrt_nonneg γ]
    linarith [hds hs]
  have hf_int : ∀ z : H, IntervalIntegrable (fun s ↦ f s z) volume 0 T := fun z ↦ by
    have hae_uIoc : ∀ᵐ s ∂(volume.restrict (Set.uIoc 0 T)), ‖f s z‖ ≤ h z + Real.sqrt γ := by
      rw [Set.uIoc_of_le hT.le, ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_iff' measurableSet_Icc |>.mp (hf_norm_ae z)] with s hs hmem
      exact hs (Set.Ioc_subset_Icc_self hmem)
    have : Fact (volume (Set.uIoc 0 T) < ⊤) := ⟨measure_Ioc_lt_top⟩
    exact intervalIntegrable_iff.mpr
      (Integrable.of_bound
        ((hF3.2 z).1.mono_set (by rw [Set.uIoc_of_le hT.le]; exact Set.Ioc_subset_Icc_self))
        (h z + Real.sqrt γ) hae_uIoc)
  have hcurve_ac_props : ∀ n > 0,
      IntervalIntegrable (inexactCatchingUpDeriv T n f (xGrid n)) volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T,
        xCurve n t = xCurve n 0 + ∫ s in (0 : ℝ)..t, inexactCatchingUpDeriv T n f (xGrid n) s) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        HasDerivAt (xCurve n) (inexactCatchingUpDeriv T n f (xGrid n) t) t) ∧
      (∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖inexactCatchingUpDeriv T n f (xGrid n) t‖ ≤ K₇) ∧
      LipschitzOnWith (Real.toNNReal K₇) (xCurve n) (Set.Icc 0 T) := by
    intro n hn
    obtain ⟨hx0_n, _, hcurve_eq⟩ := hseq n hn
    obtain ⟨hdx_int, hinterp_rep⟩ :=
      inexactCatchingUpInterp_isAbsolutelyContinuousOn hT hn f (xGrid n)
        fun k _ ↦ hf_int (xGrid n k)
    have hcurve_0 : xCurve n 0 = x₀ := by
      rw [hcurve_eq 0 (Set.left_mem_Icc.mpr hT.le), ← gridTime_zero T n,
        inexactCatchingUpInterp_gridTime hT hn (Nat.zero_le n), hx0_n]
    have hcurve_rep : ∀ t ∈ Set.Icc 0 T,
        xCurve n t = xCurve n 0 + ∫ s in (0 : ℝ)..t, inexactCatchingUpDeriv T n f (xGrid n) s :=
      fun t ht ↦ by rw [hcurve_eq t ht, hinterp_rep t ht, hcurve_0, hx0_n]
    have hae_deriv := ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt hT.le hdx_int hcurve_rep
    have hae_bdd :
        ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ‖inexactCatchingUpDeriv T n f (xGrid n) t‖ ≤ K₇ := by
      filter_upwards [hae_deriv, hpart_c n hn] with t hdt ⟨dx', hdx', hnorm⟩
      rwa [hdt.unique hdx']
    have hae_bdd' : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
        ‖inexactCatchingUpDeriv T n f (xGrid n) t‖ ≤ (Real.toNNReal K₇ : ℝ) := by
      simpa [Real.coe_toNNReal K₇ hK₇.le] using hae_bdd
    exact ⟨hdx_int, hcurve_rep, hae_deriv, hae_bdd,
      ODE.IsAbsolutelyContinuousOn.lipschitzOnWith_of_ae_norm_le hdx_int hcurve_rep hae_bdd'⟩
  obtain ⟨hsqrt_eps_lim, hη1_lim, hμ1_lim⟩ := tendsto_tolerances_zero hT h_tol hε_lim hη_lim
  let d_seq : ℕ → ℝ := fun n ↦
    (K₆ + 2 * L_C) * (T / ((n + 1 : ℕ) : ℝ)) + 2 * Real.sqrt (ε (n + 1)) + 3 * η (n + 1)
  have hd_seq_lim : Tendsto d_seq atTop (𝓝 0) := by
    simpa [d_seq] using ((hμ1_lim.const_mul (K₆ + 2 * L_C)).add (hsqrt_eps_lim.const_mul 2)).add
      (hη1_lim.const_mul 3)
  have hcurve_infDist : ∀ n : ℕ, ∀ t ∈ Set.Icc 0 T,
      Metric.infDist (xCurve (n + 1) t) (C t) ≤ d_seq n := by
    intro n t ht
    have hn : 0 < n + 1 := Nat.succ_pos n
    have hR_mem : gridStepRight T (n + 1) t ∈ Set.Icc 0 T := gridStepRight_mem_Icc hT hn ht
    have hhaus := Metric.infDist_le_infDist_add_hausdorffDist
      (x := xCurve (n + 1) t) (hC_fin _ hR_mem t ht)
    have hpartb := hpart_b (n + 1) hn (n + 1) hn t ht
    have hmul : Metric.hausdorffDist (C (gridStepRight T (n + 1) t)) (C t) ≤
        L_C * (T / ((n + 1 : ℕ) : ℝ)) :=
      (hC_lip _ hR_mem t ht).trans
        (mul_le_mul_of_nonneg_left (abs_gridStepRight_sub_le hT hn ht) hLC)
    dsimp [d_seq]; linarith
  let G : ℕ → C(↥(Set.Icc 0 T), H) := fun n ↦
    ⟨Set.domRestrict (Set.Icc 0 T) (xCurve (n + 1)),
      (hcurve_ac_props (n + 1) (Nat.succ_pos n)).2.2.2.2.continuousOn.domRestrict⟩
  have hG_eq : Equicontinuous fun n ↦ ⇑(G n) := by
    refine Metric.equicontinuous_of_continuity_modulus (fun r ↦ K₇ * r)
      (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul K₇) _ fun t₁ t₂ n ↦ ?_
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp
      (hcurve_ac_props (n + 1) (Nat.succ_pos n)).2.2.2.2) t₁ t₁.2 t₂ t₂.2
    rw [Real.coe_toNNReal K₇ hK₇.le] at h1
    dsimp [G, Set.domRestrict_apply]; simpa [Subtype.dist_eq, Real.dist_eq] using h1
  have hG_pt : ∀ t : ↥(Set.Icc 0 T), ∃ Q, IsCompact Q ∧ ∀ n : ℕ, G n t ∈ Q := fun t ↦
    ⟨closure (Set.range fun n ↦ G n t),
      isCompact_closure_range_of_tendsto_infDist (hC_ne t.1 t.2) (hC_bc t.1 t.2)
        (fun n ↦ (hpart_a (n + 1) (Nat.succ_pos n) t.1 t.2).2.2.1) hd_seq_lim
        (fun n ↦ hcurve_infDist n t.1 t.2),
      fun n ↦ subset_closure (mem_range_self n)⟩
  obtain ⟨g, _, ψ, hψ_mono, hGψ_lim⟩ :=
    (ArzelaAscoli.isCompact_closure_range_of_equicontinuous hG_eq hG_pt).tendsto_subseq
      (fun n ↦ subset_closure (mem_range_self n))
  have hunif : TendstoUniformly (fun j ↦ ⇑(G (ψ j))) ⇑g atTop :=
    ContinuousMap.tendsto_iff_tendstoUniformly.1 hGψ_lim
  let φ : ℕ → ℕ := fun j ↦ ψ j + 1
  let x : ℝ → H := fun t ↦ if ht : t ∈ Set.Icc 0 T then g ⟨t, ht⟩ else 0
  have hφ_mono : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ_mono hab) 1
  have hφ_pos : ∀ j : ℕ, 0 < φ j := fun j ↦ Nat.succ_pos (ψ j)
  have hunif_Icc :
      ∀ ε' > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc 0 T, ‖xCurve (φ j) t - x t‖ < ε' := by
    intro ε' hε'
    obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε' hε')
    refine ⟨J, fun j hj t ht ↦ ?_⟩
    have h1 := hJ j hj ⟨t, ht⟩; rw [dist_comm, dist_eq_norm] at h1
    dsimp [G, φ, x, Set.domRestrict_apply] at h1 ⊢; simp only [ht, ↓reduceDIte]; exact h1
  have hpt_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun j ↦ xCurve (φ j) t) atTop (𝓝 (x t)) := by
    intro t ht; rw [Metric.tendsto_atTop]; intro ε' hε'
    obtain ⟨J, hJ⟩ := hunif_Icc ε' hε'
    exact ⟨J, fun j hj ↦ by rw [dist_eq_norm]; exact hJ j hj t ht⟩
  have hx_0 : x 0 = x₀ := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := Set.left_mem_Icc.mpr hT.le
    have hconst : (fun j : ℕ ↦ xCurve (φ j) 0) = fun _ ↦ x₀ := by
      ext j; obtain ⟨hx0_j, _, hcurve_j⟩ := hseq (φ j) (hφ_pos j)
      rw [hcurve_j 0 h0_mem, ← gridTime_zero T (φ j),
        inexactCatchingUpInterp_gridTime hT (hφ_pos j) (Nat.zero_le _), hx0_j]
    have hlim := hpt_lim 0 h0_mem; rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hx_C : ∀ t ∈ Set.Icc 0 T, x t ∈ C t := fun t ht ↦ by
    rw [← (hC_cl t ht).closure_eq, Metric.mem_closure_iff_infDist_zero (hC_ne t ht)]
    exact tendsto_nhds_unique
      ((Metric.continuous_infDist_pt (C t)).continuousAt.tendsto.comp (hpt_lim t ht))
      (squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun j ↦ hcurve_infDist (ψ j) t ht)
        (hd_seq_lim.comp hψ_mono.tendsto_atTop))
  have hx_lip : LipschitzOnWith (Real.toNNReal K₇) x (Set.Icc 0 T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]; intro t₁ ht₁ t₂ ht₂
    refine le_of_tendsto ((hpt_lim t₁ ht₁).dist (hpt_lim t₂ ht₂))
      (Filter.Eventually.of_forall fun j ↦ ?_)
    exact (lipschitzOnWith_iff_dist_le_mul.mp
      (hcurve_ac_props (φ j) (hφ_pos j)).2.2.2.2) t₁ ht₁ t₂ ht₂
  obtain ⟨v, hv_int, hv_rep, hae_v_deriv, hae_v_mazur⟩ :=
    exists_intervalIntegrable_deriv_mazur_of_tendsto hT hK₇.le hpt_lim
      (fun j ↦ (hcurve_ac_props (φ j) (hφ_pos j)).1)
      (fun j ↦ (hcurve_ac_props (φ j) (hφ_pos j)).2.1)
      (fun j ↦ (hcurve_ac_props (φ j) (hφ_pos j)).2.2.2.1)
  have hv_rep₀ : ∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s := fun t ht ↦ by
    rw [← hx_0]; exact hv_rep t ht
  let v_piece : ℕ → ℝ → H := fun n t ↦
    if hn : 0 < n then
      let k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
      if hk : k < n then Classical.choose (hpart_d n hn k hk) else x₀
    else x₀
  have hv_piece_props : ∀ t ∈ Set.Icc 0 T, ∀ n > 0,
      v_piece n t ∈ C (gridStepRight T n t) ∧
      ‖v_piece n t - xCurve n (gridStepRight T n t)‖ < 2 * Real.sqrt (σ n) + η n := by
    intro t ht n hn
    obtain ⟨hk, _, hR, _⟩ := grid_index_spec hT hn ht
    set k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    have hv_eq : v_piece n t = Classical.choose (hpart_d n hn k hk) := by simp [v_piece, hn, k, hk]
    have hspec := Classical.choose_spec (hpart_d n hn k hk)
    rw [hv_eq, hR]; exact ⟨hspec.1, hspec.2.1⟩
  have h4_lim : Tendsto (fun n ↦ (4 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n ↦ (4 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) =
        fun n ↦ 4 * (Real.sqrt (σ n) / (T / (n : ℝ))) + η n / (T / (n : ℝ)) := by ext n; ring
    rw [heq]; simpa using (hsqrt_σ_lim.const_mul 4).add hη_lim
  have h3_lim : Tendsto (fun n ↦ (3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) atTop (𝓝 0) := by
    have heq : (fun n ↦ (3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) =
        fun n ↦ 3 * (Real.sqrt (σ n) / (T / (n : ℝ))) + η n / (T / (n : ℝ)) := by ext n; ring
    rw [heq]; simpa using (hsqrt_σ_lim.const_mul 3).add hη_lim
  have hσ1_lim : Tendsto (fun n ↦ Real.sqrt (σ (n + 1))) atTop (𝓝 0) := by
    have heq : ∀ n : ℕ, Real.sqrt (σ (n + 1)) =
        (Real.sqrt (σ (n + 1)) / (T / ((n + 1 : ℕ) : ℝ))) * (T / ((n + 1 : ℕ) : ℝ)) := fun n ↦
      (div_mul_cancel₀ _ (div_pos hT (by positivity)).ne').symm
    simpa only [← heq, σ, Function.comp_apply, mul_zero] using
      (hsqrt_σ_lim.comp (tendsto_add_atTop_nat 1)).mul hμ1_lim
  have hL_lim : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun j ↦ xCurve (φ j) (gridStepLeft T (φ j) t)) atTop (𝓝 (x t)) := by
    intro t ht
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (g := fun j ↦ K₇ * (T / ((φ j : ℕ) : ℝ)) + dist (xCurve (φ j) t) (x t)) (fun j ↦ ?_) ?_)
    · have htri := dist_triangle (xCurve (φ j) (gridStepLeft T (φ j) t)) (xCurve (φ j) t) (x t)
      have hlip := (lipschitzOnWith_iff_dist_le_mul.mp
        (hcurve_ac_props (φ j) (hφ_pos j)).2.2.2.2)
        (gridStepLeft T (φ j) t) (gridStepLeft_mem_Icc hT (hφ_pos j) ht) t ht
      rw [Real.coe_toNNReal K₇ hK₇.le, Real.dist_eq] at hlip
      have hmul : (K₇ : ℝ) * |gridStepLeft T (φ j) t - t| ≤ K₇ * (T / ((φ j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_gridStepLeft_sub_le hT (hφ_pos j) ht) hK₇.le
      exact htri.trans (by linarith)
    · simpa [φ] using ((hμ1_lim.comp hψ_mono.tendsto_atTop).const_mul K₇).add
        (tendsto_iff_dist_tendsto_zero.mp (hpt_lim t ht))
  have hv_piece_lim : ∀ t ∈ Set.Icc 0 T, Tendsto (fun j ↦ v_piece (φ j) t) atTop (𝓝 (x t)) := by
    intro t ht
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg)
      (g := fun j ↦ 2 * Real.sqrt (σ (φ j)) + η (φ j) + K₇ * (T / ((φ j : ℕ) : ℝ)) +
        dist (xCurve (φ j) t) (x t)) (fun j ↦ ?_) ?_)
    · have htri := dist_triangle (v_piece (φ j) t) (xCurve (φ j) (gridStepRight T (φ j) t)) (x t)
      have htri2 := dist_triangle (xCurve (φ j) (gridStepRight T (φ j) t)) (xCurve (φ j) t) (x t)
      have hv1 := (hv_piece_props t ht (φ j) (hφ_pos j)).2.le; rw [← dist_eq_norm] at hv1
      have hlip := (lipschitzOnWith_iff_dist_le_mul.mp
        (hcurve_ac_props (φ j) (hφ_pos j)).2.2.2.2)
        (gridStepRight T (φ j) t) (gridStepRight_mem_Icc hT (hφ_pos j) ht) t ht
      rw [Real.coe_toNNReal K₇ hK₇.le, Real.dist_eq] at hlip
      have hmul : (K₇ : ℝ) * |gridStepRight T (φ j) t - t| ≤ K₇ * (T / ((φ j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left (abs_gridStepRight_sub_le hT (hφ_pos j) ht) hK₇.le
      linarith
    · simpa [φ] using ((((hσ1_lim.comp hψ_mono.tendsto_atTop).const_mul 2).add
        (hη1_lim.comp hψ_mono.tendsto_atTop)).add
        ((hμ1_lim.comp hψ_mono.tendsto_atTop).const_mul K₇)).add
        (tendsto_iff_dist_tendsto_zero.mp (hpt_lim t ht))
  have hae_subdiff : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ∀ j : ℕ,
      inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t ∈
        (-(lam_n (φ j) t / (T / ((φ j : ℕ) : ℝ)))) •
          proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T (φ j) t)))
            (v_piece (φ j) t) +
        {f t (xCurve (φ j) (gridStepLeft T (φ j) t))} +
        Metric.closedBall 0 ((3 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ))) := by
    rw [ae_all_iff]; intro j
    set n : ℕ := φ j; have hn : 0 < n := hφ_pos j
    have hae_k : ∀ᵐ t ∂volume, ∀ k : ℕ, (hk : k < n) →
        t ∈ Set.Ioo (gridTime T n k) (gridTime T n (k + 1)) →
          ∃ dx' : H, HasDerivAt (xCurve n) dx' t ∧
            dx' ∈ (-(lam_n n t / (T / (n : ℝ)))) •
              proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T n t)))
                (Classical.choose (hpart_d n hn k hk)) +
              {f t (xCurve n (gridStepLeft T n t))} +
              Metric.closedBall 0 ((3 * Real.sqrt (σ n) + η n) / (T / (n : ℝ))) := by
      rw [ae_all_iff]; intro k
      by_cases hk : k < n
      · filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp
          (Classical.choose_spec (hpart_d n hn k hk)).2.2] with t ht hk' ht_ioo
        exact ht ht_ioo
      · exact Filter.Eventually.of_forall fun _ hk' ↦ absurd hk' hk
    have hae_not_grid : ∀ᵐ t ∂volume, t ∉ (Finset.range (n + 1)).image (gridTime T n) := by
      rw [ae_iff]
      have hset : {t : ℝ | ¬ t ∉ (Finset.range (n + 1)).image (gridTime T n)} =
          ((Finset.range (n + 1)).image (gridTime T n) : Set ℝ) := by ext t; simp
      rw [hset]; exact (Finset.finite_toSet _).measure_zero volume
    have hae_dx := (ae_restrict_iff' measurableSet_Icc).mp (hcurve_ac_props n hn).2.2.1
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hae_k, hae_not_grid, hae_dx] with t ht_k ht_ng ht_dx ht_Icc
    obtain ⟨hk, _, _, ht_sub⟩ := grid_index_spec hT hn ht_Icc
    set k : ℕ := if t = T then n - 1 else ⌊t / (T / (n : ℝ))⌋₊
    have hne_l : t ≠ gridTime T n k := fun h ↦
      ht_ng (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hk), h.symm⟩)
    have hne_r : t ≠ gridTime T n (k + 1) := fun h ↦
      ht_ng (Finset.mem_image.mpr ⟨k + 1, Finset.mem_range.mpr (Nat.succ_lt_succ hk), h.symm⟩)
    obtain ⟨dx', hdx', hmem_dx'⟩ := ht_k k hk
      ⟨lt_of_le_of_ne ht_sub.1 hne_l.symm, lt_of_le_of_ne ht_sub.2 hne_r⟩
    have hv_eq : v_piece n t = Classical.choose (hpart_d n hn k hk) := by simp [v_piece, hn, k, hk]
    rw [hv_eq, (ht_dx ht_Icc).unique hdx']; exact hmem_dx'
  have hae_f_grid : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      ∀ j : ℕ, ∀ k < φ j, ‖f t (xGrid (φ j) k)‖ ≤ h (xGrid (φ j) k) + Real.sqrt γ := by
    rw [ae_all_iff]; intro j
    filter_upwards [(eventually_all_finset (Finset.range (φ j))).mpr fun k _ ↦
      hf_norm_ae (xGrid (φ j) k)] with t ht k hk
    exact ht k (Finset.mem_range.mpr hk)
  refine ⟨x, φ, v, K₂, K₇, σ, lam_n, v_piece, hφ_mono, hK₂, hK₇, hφ_pos, hunif_Icc, hx_lip,
    hx_0, hx_C, hv_int, hv_rep₀, h4_lim, h3_lim,
    (fun n hn ↦ by
      have hεp := (h_tol n hn).1; have hηp := (h_tol n hn).2
      have hμnn : 0 ≤ T / (n : ℝ) := by positivity
      dsimp [σ]; positivity),
    (fun t ht ↦ le_of_tendsto (hpt_lim t ht).norm (Filter.Eventually.of_forall fun j ↦
      (hpart_a (φ j) (hφ_pos j) t ht).2.2.1)),
    fun _ _ _ ↦ rfl, hL_lim, hv_piece_lim,
    fun t ht j ↦ ⟨(hv_piece_props t ht (φ j) (hφ_pos j)).1,
      (hpart_a (φ j) (hφ_pos j) _ (gridStepLeft_mem_Icc hT (hφ_pos j) ht)).2.2.1⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_v_deriv,
    hae_f_grid, hae_subdiff, hae_v_mazur] with t ht hdt hf_g hsub_d hmaz
  refine ⟨hdt.1, fun j ↦ ?_, hmaz⟩
  obtain ⟨hk, _, _, _⟩ := grid_index_spec hT (hφ_pos j) ht
  obtain ⟨_, _, hcurve_j⟩ := hseq (φ j) (hφ_pos j)
  have hcurve_L : xCurve (φ j) (gridStepLeft T (φ j) t) =
      xGrid (φ j) (if t = T then φ j - 1 else ⌊t / (T / ((φ j : ℕ) : ℝ))⌋₊) := by
    rw [hcurve_j _ (gridStepLeft_mem_Icc hT (hφ_pos j) ht),
      (interp_at_grid_endpoints hT (hφ_pos j) f (xGrid (φ j)) ht).1]
  refine ⟨((hF3.2 _).2 t ht).1, ?_, hsub_d j⟩
  rw [hcurve_L]
  exact hf_g j _ hk

end SharedConvergenceHelpers

/-! ### Section 5: Convergence for Equi-Uniformly Subsmooth Moving Sets -/

section SubsmoothConvergence

/-- **Theorem 5.1 (`arXiv:2501.04781`, Section 5)**: if `(C(t))_{t ∈ [0, T]}` is
equi-uniformly subsmooth and each `C(t)` is ball-compact, then the inexact catching-up sequence
`(x_n)` converges uniformly on `[0, T]` (up to a subsequence) to a Lipschitz continuous solution
`x` of the perturbed sweeping process (Eq. (6)). -/
theorem inexactCatchingUp_subseq_tendsto_of_isEquiUniformlySubsmooth {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C : ℝ → Set H} {F : ℝ → H → Set H} {f : ℝ → H → H} {h : H → ℝ} {T L_h γ L_C : ℝ} {x₀ : H}
    {ε η : ℕ → ℝ} {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hF1 : HypF1 F T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hLC : 0 ≤ L_C) (hx₀ : x₀ ∈ C 0)
    (hC_ne : ∀ t ∈ Set.Icc 0 T, (C t).Nonempty)
    (hC_cl : ∀ t ∈ Set.Icc 0 T, IsClosed (C t))
    (hC_bc : ∀ t ∈ Set.Icc 0 T, isBallCompact (C t))
    (hC_fin : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, Metric.hausdorffEDist (C t) (C s) ≠ ⊤)
    (hC_lip : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T,
      Metric.hausdorffDist (C t) (C s) ≤ L_C * |t - s|)
    (hC_sub : IsEquiUniformlySubsmooth (Set.Icc 0 T) C)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hseq : IsInexactCatchingUpSeq C f T x₀ ε η xGrid xCurve) :
    ∃ (x : ℝ → H) (φ : ℕ → ℕ) (K : ℝ),
      StrictMono φ ∧ 0 ≤ K ∧
      (∀ ε' > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc 0 T, ‖xCurve (φ j) t - x t‖ < ε') ∧
      LipschitzOnWith (Real.toNNReal K) x (Set.Icc 0 T) ∧
      IsSweepingProcessSol C F T x₀ x := by
  obtain ⟨x, φ, v, K₂, K₇, σ, lam_n, v_piece, hφ_mono, _, hK₇, hφ_pos, hunif_Icc, hx_lip,
    hx_0, hx_C, hv_int, hv_rep₀, h4_lim, h3_lim, hσ_nn, _, hlam_eq, hL_lim, hv_piece_lim,
    hv_piece_mem, hae_all⟩ :=
    catchingUp_subseq_mazur_data hT hF1 hF2 hF3 hLC hx₀ hC_ne hC_cl hC_bc hC_fin hC_lip
      h_tol hε_lim hη_lim hseq
  obtain ⟨ν₀, hν₀⟩ := h4_lim.bddAbove_range
  let ν : ℝ := max 0 ν₀
  have hν_nn : 0 ≤ ν := le_max_left 0 ν₀
  have hLh : 0 ≤ L_h := hF2.1.le
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hF3.1
  let M : ℝ := ν + L_C + h x₀ + L_h * (K₂ + ‖x₀‖) + Real.sqrt γ + 1
  have hM_pos : 0 < M := by have hh₀ := hF2.2.1 x₀; dsimp [M]; positivity
  refine ⟨x, φ, K₇, hφ_mono, hK₇.le, hunif_Icc, hx_lip, hx_0, hx_C,
    ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, fun t ht ↦ hx_0 ▸ hv_rep₀ t ht⟩, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc, hae_all] with t ht ⟨hdt, hstep_j, hmaz⟩
  let c : ℕ → ℝ := fun j ↦ lam_n (φ j) t / (T / ((φ j : ℕ) : ℝ))
  let w : ℕ → H := fun j ↦ xCurve (φ j) (gridStepLeft T (φ j) t)
  let b : ℕ → H := fun j ↦ f t (w j)
  let r : ℕ → ℝ := fun j ↦ (3 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ))
  have hc_bounds : ∀ j : ℕ, 0 ≤ c j ∧ c j ≤ M := fun j ↦ by
    have hμp : 0 < T / ((φ j : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (hφ_pos j))
    have hσnn : 0 ≤ Real.sqrt (σ (φ j)) := Real.sqrt_nonneg _
    have hη_nn : 0 ≤ η (φ j) := (h_tol (φ j) (hφ_pos j)).2.le
    have hh_wj : 0 ≤ h (w j) ∧ h (w j) ≤ h x₀ + L_h * (K₂ + ‖x₀‖) :=
      ⟨hF2.2.1 (w j), h_bound_of_norm_le x₀ hLh hF2.2.2.1 (hv_piece_mem t ht j).2⟩
    have hhnn : 0 ≤ h (w j) := hh_wj.1
    have hlam := hlam_eq t ht j
    refine ⟨by dsimp [c]; rw [hlam]; positivity, ?_⟩
    have hν_j : (4 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ)) ≤ ν :=
      (hν₀ ⟨φ j, rfl⟩).trans (le_max_right _ _)
    have hdiv : c j = (4 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ)) +
        (L_C + h (w j) + Real.sqrt γ) := by
      dsimp [c, w]; rw [hlam, add_assoc, add_div, add_div, mul_div_cancel_right₀ _ hμp.ne']
      ring
    dsimp [M]; linarith
  have hex_decomp : ∀ j : ℕ,
      ∃ g ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T (φ j) t)))
          (v_piece (φ j) t),
      ∃ e ∈ Metric.closedBall (0 : H) (r j),
        (-c j) • g + b j + e = inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t := by
    intro j
    obtain ⟨u₁, hu₁, e, he, hsum⟩ := Set.mem_add.mp (hstep_j j).2.2
    obtain ⟨a, ⟨g, hg, rfl⟩, b', hb', rfl⟩ := Set.mem_add.mp hu₁
    rw [Set.mem_singleton_iff] at hb'; subst hb'
    exact ⟨g, hg, e, he, hsum⟩
  choose g hg e he hdecomp using hex_decomp
  let g' : ℕ → H := fun j ↦ (c j / M) • g j
  let a : ℕ → H := fun j ↦ (-M) • g' j
  have hg'_sub : ∀ j : ℕ,
      g' j ∈ proximalSubdiff (fun z ↦ Metric.infDist z (C (gridStepRight T (φ j) t)))
        (v_piece (φ j) t) := fun j ↦ by
    have hgj := hg j
    rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist
      (hv_piece_mem t ht j).1] at hgj ⊢
    have hr0 : 0 ≤ c j / M := div_nonneg (hc_bounds j).1 hM_pos.le
    refine ⟨smul_mem_proximalNormalCone hr0 hgj.1, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hr0]
    have hgn : ‖g j‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgj.2
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((div_le_one hM_pos).mpr (hc_bounds j).2)).trans hgn
  have ha_eq : ∀ j : ℕ, a j = (-c j) • g j := fun j ↦ by
    dsimp [a, g']; rw [smul_smul]; congr 1; field_simp [hM_pos.ne']
  have ha_bdd : ∀ j : ℕ, a j ∈ Metric.closedBall (0 : H) M := fun j ↦ by
    rw [ha_eq j, Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
      Real.norm_of_nonneg (hc_bounds j).1]
    have hgj := hg j
    rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist
      (hv_piece_mem t ht j).1] at hgj
    have hgn : ‖g j‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgj.2
    exact (mul_le_of_le_one_right (hc_bounds j).1 hgn).trans (hc_bounds j).2
  have hb_mem : ∀ j : ℕ, b j ∈ Metric.closedBall (0 : H) M ∩ F t (w j) := fun j ↦ by
    refine ⟨Metric.mem_closedBall.mpr ?_, (hstep_j j).1⟩
    rw [dist_zero_right]
    have h1 := (hstep_j j).2.1
    have h2 := h_bound_of_norm_le x₀ hLh hF2.2.2.1 (hv_piece_mem t ht j).2
    dsimp [b, w, M] at *; linarith
  have hC_step_lim : Tendsto (fun j ↦ Metric.hausdorffDist (C (gridStepRight T (φ j) t)) (C t))
      atTop (𝓝 0) := by
    have hmul0 : Tendsto (fun j ↦ L_C * (T / ((φ j : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, mul_zero] using (tendsto_const_nhds (x := L_C)).mul
        (((tendsto_const_nhds (x := T)).div_atTop tendsto_natCast_atTop_atTop).comp
          hφ_mono.tendsto_atTop)
    exact squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg)
      (fun j ↦ (hC_lip _ (gridStepRight_mem_Icc hT (hφ_pos j) ht) t ht).trans
        (mul_le_mul_of_nonneg_left (abs_gridStepRight_sub_le hT (hφ_pos j) ht) hLC)) hmul0
  let G_t : Set H :=
    (-M) • (VariationalAnalysis.clarkeNormalCone (C t) (x t) ∩ Metric.closedBall (0 : H) 1)
  have hG_ne : G_t.Nonempty :=
    ⟨0, ⟨0, ⟨VariationalAnalysis.mem_clarkeNormalCone_iff.mpr
      ⟨hx_C t ht, Metric.mem_polarCone_iff.mpr fun _ _ ↦ by simp⟩,
      Metric.mem_closedBall.mpr (by simp)⟩, by simp⟩⟩
  have hG_cl : IsClosed G_t :=
    (Homeomorph.smulOfNeZero (-M) (neg_ne_zero.mpr hM_pos.ne')).isClosed_image.mpr
      ((VariationalAnalysis.isClosed_clarkeNormalCone (C t) (x t)).inter isClosed_closedBall)
  have hG_conv : Convex ℝ G_t :=
    ((VariationalAnalysis.convex_clarkeNormalCone (C t) (x t)).inter
      (convex_closedBall (0 : H) 1)).smul (-M)
  have hG_bdd : Bornology.IsBounded G_t := by
    refine (isBounded_closedBall (x := (0 : H)) (r := M)).subset ?_
    rintro _ ⟨g₀, ⟨_, hg₀⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
      Real.norm_of_nonneg hM_pos.le] at *
    nlinarith [norm_nonneg g₀]
  have hR₀_ne : (Metric.closedBall (0 : H) M ∩ F t (x t)).Nonempty :=
    exists_mem_closedBall_inter_F_of_tendsto
      (fun z ↦ ((hF1 t ht).1 z).2.1) (fun z ↦ ((hF1 t ht).1 z).2.2) ((hF1 t ht).2)
      hb_mem (hL_lim t ht) tendsto_const_nhds
  have hmaz_a : ∀ m : ℕ, v t ∈ closure (convexHull ℝ {y : H | ∃ j ≥ m, a j + b j + e j = y}) := by
    intro m
    have heq : {y : H | ∃ j ≥ m, a j + b j + e j = y} =
        {y : H | ∃ j ≥ m, inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t = y} := by
      ext y; simp only [Set.mem_ofPred_eq, ha_eq, hdecomp]
    rw [heq]; exact hmaz m
  have hv_mem := mem_target_add_F_of_mazur hG_ne hG_cl hG_conv hG_bdd
    (fun z ↦ ((hF1 t ht).1 z).2.1) (fun z ↦ ((hF1 t ht).1 z).2.2) ((hF1 t ht).2)
    hM_pos.le hR₀_ne ha_bdd hb_mem he (hL_lim t ht) tendsto_const_nhds
    (h3_lim.comp hφ_mono.tendsto_atTop)
    (fun a₀ hclust ↦ clusterPt_mem_clarkeNormalCone_of_isEquiUniformlySubsmooth hC_sub ht
      (hC_ne t ht) (hC_cl t ht) (fun j ↦ gridStepRight_mem_Icc hT (hφ_pos j) ht)
      (fun j ↦ hC_ne _ (gridStepRight_mem_Icc hT (hφ_pos j) ht))
      (fun j ↦ hC_fin _ (gridStepRight_mem_Icc hT (hφ_pos j) ht) t ht)
      hC_step_lim (fun j ↦ (hv_piece_mem t ht j).1) (hv_piece_lim t ht) hg'_sub
      (fun _ ↦ hM_pos.le) tendsto_const_nhds hclust)
    hmaz_a
  obtain ⟨_, ⟨g₀, ⟨hg₀_nc, _⟩, rfl⟩, w₀, ⟨_, hw₀_F⟩, hv_eq⟩ := Set.mem_add.mp hv_mem
  dsimp only at hv_eq
  have hMg₀ : M • g₀ ∈ VariationalAnalysis.clarkeNormalCone (C t) (x t) := by
    rw [VariationalAnalysis.mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff] at hg₀_nc ⊢
    exact ⟨hg₀_nc.1, fun d hd ↦ by
      rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hM_pos.le (hg₀_nc.2 d hd)⟩
  refine ⟨M • g₀, hMg₀, w₀, hw₀_F, ?_⟩
  have heq_v : -(M • g₀) + w₀ = v t := by rw [← hv_eq, neg_smul]
  rwa [heq_v]

end SubsmoothConvergence

/-! ### Section 6: Convergence for a Fixed Set Without Regularity Assumptions -/

section FixedSetConvergence

/-- **Theorem 6.1 (`arXiv:2501.04781`, Section 6)**: if `C₀ : Set H` is closed and ball-compact
(with no regularity assumption on `C₀`), then the inexact catching-up sequence `(x_n)` for the
fixed-set sweeping process (Eq. (18)) converges uniformly on `[0, T]` (up to a
subsequence) to a Lipschitz solution `x` satisfying
`‖deriv x t‖ ≤ 2 * (h (x t) + Real.sqrt γ)` almost everywhere on `[0, T]`. -/
theorem inexactCatchingUp_subseq_tendsto_fixedSet {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {C₀ : Set H} {F : ℝ → H → Set H} {f : ℝ → H → H} {h : H → ℝ} {T L_h γ : ℝ} {x₀ : H}
    {ε η : ℕ → ℝ} {xGrid : ℕ → ℕ → H} {xCurve : ℕ → ℝ → H}
    (hT : 0 < T) (hF1 : HypF1 F T) (hF2 : HypF2 F T h L_h) (hF3 : HypF3 F T γ f)
    (hx₀ : x₀ ∈ C₀) (hC₀_cl : IsClosed C₀) (hC₀_bc : isBallCompact C₀)
    (h_tol : ∀ n > 0, 0 < ε n ∧ 0 < η n)
    (hε_lim : Tendsto (fun n ↦ ε n / (T / (n : ℝ)) ^ 2) atTop (𝓝 0))
    (hη_lim : Tendsto (fun n ↦ η n / (T / (n : ℝ))) atTop (𝓝 0))
    (hseq : IsInexactCatchingUpSeq (fun _ ↦ C₀) f T x₀ ε η xGrid xCurve) :
    ∃ (x : ℝ → H) (φ : ℕ → ℕ) (v : ℝ → H) (K : ℝ),
      StrictMono φ ∧ 0 ≤ K ∧
      (∀ ε' > 0, ∃ J : ℕ, ∀ j ≥ J, ∀ t ∈ Set.Icc 0 T, ‖xCurve (φ j) t - x t‖ < ε') ∧
      LipschitzOnWith (Real.toNNReal K) x (Set.Icc 0 T) ∧
      IsSweepingProcessSol (fun _ ↦ C₀) F T x₀ x ∧
      IntervalIntegrable v volume 0 T ∧
      (∀ t ∈ Set.Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, v s) ∧
      ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T)),
        HasDerivAt x (v t) t ∧ ‖v t‖ ≤ 2 * (h (x t) + Real.sqrt γ) := by
  obtain ⟨x, φ, v, K₂, K₇, σ, lam_n, v_piece, hφ_mono, _, hK₇, hφ_pos, hunif_Icc, hx_lip,
    hx_0, hx_C, hv_int, hv_rep₀, h4_lim, h3_lim, hσ_nn, _, hlam_eq, hL_lim, hv_piece_lim,
    hv_piece_mem, hae_all⟩ :=
    catchingUp_subseq_mazur_data (C := fun _ ↦ C₀) (L_C := 0) hT hF1 hF2 hF3 le_rfl hx₀
      (fun _ _ ↦ ⟨x₀, hx₀⟩) (fun _ _ ↦ hC₀_cl) (fun _ _ ↦ hC₀_bc)
      (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp) h_tol hε_lim hη_lim hseq
  obtain ⟨ν₀, hν₀⟩ := h4_lim.bddAbove_range
  let ν : ℝ := max 0 ν₀
  have hν_nn : 0 ≤ ν := le_max_left 0 ν₀
  have hLh : 0 ≤ L_h := hF2.1.le
  have hsqrtγ_pos : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hF3.1
  let M_a : ℝ := ν + h x₀ + L_h * (K₂ + ‖x₀‖) + Real.sqrt γ + 1
  have hMa_pos : 0 < M_a := by have hh₀ := hF2.2.1 x₀; dsimp [M_a]; positivity
  have hae_sol_and_bound : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)),
      (∃ n_v ∈ VariationalAnalysis.clarkeNormalCone C₀ (x t),
        ∃ w_v ∈ F t (x t), HasDerivAt x (-n_v + w_v) t) ∧
      HasDerivAt x (v t) t ∧ ‖v t‖ ≤ 2 * (h (x t) + Real.sqrt γ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae_all] with t ht ⟨hdt, hstep_j, hmaz⟩
    let c : ℕ → ℝ := fun j ↦ lam_n (φ j) t / (T / ((φ j : ℕ) : ℝ))
    let w : ℕ → H := fun j ↦ xCurve (φ j) (gridStepLeft T (φ j) t)
    let b : ℕ → H := fun j ↦ f t (w j)
    let R : ℕ → ℝ := fun j ↦ h (w j) + Real.sqrt γ
    let r : ℕ → ℝ := fun j ↦ (3 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ))
    let c₀ : ℝ := h (x t) + Real.sqrt γ
    have hc₀_pos : 0 < c₀ := by have hhx := hF2.2.1 (x t); dsimp [c₀]; positivity
    have hc_bounds : ∀ j : ℕ, 0 ≤ c j ∧ c j ≤ M_a := fun j ↦ by
      have hμp : 0 < T / ((φ j : ℕ) : ℝ) := div_pos hT (Nat.cast_pos.mpr (hφ_pos j))
      have hσnn : 0 ≤ Real.sqrt (σ (φ j)) := Real.sqrt_nonneg _
      have hη_nn : 0 ≤ η (φ j) := (h_tol (φ j) (hφ_pos j)).2.le
      have hh_wj : 0 ≤ h (w j) ∧ h (w j) ≤ h x₀ + L_h * (K₂ + ‖x₀‖) :=
        ⟨hF2.2.1 (w j), h_bound_of_norm_le x₀ hLh hF2.2.2.1 (hv_piece_mem t ht j).2⟩
      have hhnn : 0 ≤ h (w j) := hh_wj.1
      have hlam := hlam_eq t ht j
      refine ⟨by dsimp [c]; rw [hlam]; positivity, ?_⟩
      have hν_j : (4 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ)) ≤ ν :=
        (hν₀ ⟨φ j, rfl⟩).trans (le_max_right _ _)
      have hdiv : c j = (4 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ)) +
          (h (w j) + Real.sqrt γ) := by
        dsimp [c, w]
        rw [hlam, zero_add, add_assoc, add_div, add_div, mul_div_cancel_right₀ _ hμp.ne']
        ring
      dsimp [M_a]; linarith
    have hR_lim : Tendsto R atTop (𝓝 c₀) :=
      (hF2.2.2.1.continuous.tendsto (x t) |>.comp (hL_lim t ht)).add tendsto_const_nhds
    have hc_lim : Tendsto c atTop (𝓝 c₀) := by
      have heq : c = fun j ↦
          (4 * Real.sqrt (σ (φ j)) + η (φ j)) / (T / ((φ j : ℕ) : ℝ)) + R j := by
        ext j
        have hμp : T / ((φ j : ℕ) : ℝ) ≠ 0 := (div_pos hT (Nat.cast_pos.mpr (hφ_pos j))).ne'
        dsimp [c, R, w]
        rw [hlam_eq t ht j, zero_add, add_assoc, add_div, add_div, mul_div_cancel_right₀ _ hμp]
        ring
      rw [heq]; simpa using (h4_lim.comp hφ_mono.tendsto_atTop).add hR_lim
    have hex_decomp : ∀ j : ℕ,
        ∃ g ∈ proximalSubdiff (fun z ↦ Metric.infDist z C₀) (v_piece (φ j) t),
        ∃ e ∈ Metric.closedBall (0 : H) (r j),
          (-c j) • g + b j + e = inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t := by
      intro j
      obtain ⟨u₁, hu₁, e, he, hsum⟩ := Set.mem_add.mp (hstep_j j).2.2
      obtain ⟨a, ⟨g, hg, rfl⟩, b', hb', rfl⟩ := Set.mem_add.mp hu₁
      rw [Set.mem_singleton_iff] at hb'; subst hb'
      exact ⟨g, hg, e, he, hsum⟩
    choose g hg e he hdecomp using hex_decomp
    let a : ℕ → H := fun j ↦ (-c j) • g j
    have ha_bdd : ∀ j : ℕ, a j ∈ Metric.closedBall (0 : H) M_a := fun j ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      dsimp [a]; rw [norm_smul, norm_neg, Real.norm_of_nonneg (hc_bounds j).1]
      have hgj := hg j
      rw [← proximalNormalCone_inter_closedBall_eq_proximalSubdiff_infDist
        (hv_piece_mem t ht j).1] at hgj
      have hgn : ‖g j‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hgj.2
      exact (mul_le_of_le_one_right (hc_bounds j).1 hgn).trans (hc_bounds j).2
    have hb_mem : ∀ j : ℕ, b j ∈ Metric.closedBall (0 : H) (R j) ∩ F t (w j) := fun j ↦
      ⟨Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hstep_j j).2.1), (hstep_j j).1⟩
    have hflip_x : VariationalAnalysis.IsLocallyLipschitzWithAt 1
        (fun z : H ↦ Metric.infDist z C₀) (x t) :=
      ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
        simpa [one_mul, dist_eq_norm, Real.dist_eq] using
          (Metric.lipschitz_infDist_pt C₀).dist_le_mul y z⟩
    let G_t : Set H :=
      (-c₀) • VariationalAnalysis.clarkeGradSubdiff (fun z ↦ Metric.infDist z C₀) (x t)
    have hG_ne : G_t.Nonempty := hflip_x.nonempty_clarkeGradSubdiff.smul_set
    have hG_cl : IsClosed G_t :=
      (Homeomorph.smulOfNeZero (-c₀) (neg_ne_zero.mpr hc₀_pos.ne')).isClosed_image.mpr
        (VariationalAnalysis.isClosed_clarkeGradSubdiff _ _)
    have hG_conv : Convex ℝ G_t := (VariationalAnalysis.convex_clarkeGradSubdiff _ _).smul (-c₀)
    have hG_bdd : Bornology.IsBounded G_t := by
      refine (isBounded_closedBall (x := (0 : H)) (r := c₀)).subset ?_
      rintro _ ⟨g₀, hg₀, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_neg,
        Real.norm_of_nonneg hc₀_pos.le]
      exact mul_le_of_le_one_right hc₀_pos.le (hflip_x.norm_le_of_mem_clarkeGradSubdiff hg₀)
    have hR₀_ne : (Metric.closedBall (0 : H) c₀ ∩ F t (x t)).Nonempty :=
      exists_mem_closedBall_inter_F_of_tendsto
        (fun z ↦ ((hF1 t ht).1 z).2.1) (fun z ↦ ((hF1 t ht).1 z).2.2) ((hF1 t ht).2)
        hb_mem (hL_lim t ht) hR_lim
    have hmaz_a : ∀ m : ℕ, v t ∈ closure (convexHull ℝ {y : H | ∃ j ≥ m, a j + b j + e j = y}) := by
      intro m
      have heq : {y : H | ∃ j ≥ m, a j + b j + e j = y} =
          {y : H | ∃ j ≥ m, inexactCatchingUpDeriv T (φ j) f (xGrid (φ j)) t = y} := by
        ext y; simp only [Set.mem_ofPred_eq, a, hdecomp]
      rw [heq]; exact hmaz m
    have hv_mem := mem_target_add_F_of_mazur hG_ne hG_cl hG_conv hG_bdd
      (fun z ↦ ((hF1 t ht).1 z).2.1) (fun z ↦ ((hF1 t ht).1 z).2.2) ((hF1 t ht).2)
      hMa_pos.le hR₀_ne ha_bdd hb_mem he (hL_lim t ht) hR_lim
      (h3_lim.comp hφ_mono.tendsto_atTop)
      (fun a₀ hclust ↦ clusterPt_mem_clarkeGradSubdiff_infDist_of_fixed (hx_C t ht)
        (hv_piece_lim t ht)
        (fun j ↦ proximalSubdiff_infDist_subset_clarkeGradSubdiff C₀ (v_piece (φ j) t) (hg j))
        (fun j ↦ (hc_bounds j).1) hc_lim hclust)
      hmaz_a
    obtain ⟨_, ⟨g₀, hg₀_sub, rfl⟩, w₀, ⟨hw₀_ball, hw₀_F⟩, hv_eq⟩ := Set.mem_add.mp hv_mem
    dsimp only at hv_eq
    have hg₀_nc : g₀ ∈ VariationalAnalysis.clarkeNormalCone C₀ (x t) :=
      clarkeGradSubdiff_infDist_subset_clarkeNormalCone (hx_C t ht) hg₀_sub
    have hc₀g₀_nc : c₀ • g₀ ∈ VariationalAnalysis.clarkeNormalCone C₀ (x t) := by
      rw [VariationalAnalysis.mem_clarkeNormalCone_iff, Metric.mem_polarCone_iff] at hg₀_nc ⊢
      exact ⟨hg₀_nc.1, fun d hd ↦ by
        rw [real_inner_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc₀_pos.le (hg₀_nc.2 d hd)⟩
    have hsol_t : ∃ n_v ∈ VariationalAnalysis.clarkeNormalCone C₀ (x t),
        ∃ w_v ∈ F t (x t), HasDerivAt x (-n_v + w_v) t := by
      refine ⟨c₀ • g₀, hc₀g₀_nc, w₀, hw₀_F, ?_⟩
      have heq_v : -(c₀ • g₀) + w₀ = v t := by rw [← hv_eq, neg_smul]
      rwa [heq_v]
    have hv_norm : ‖v t‖ ≤ 2 * (h (x t) + Real.sqrt γ) := by
      rw [← hv_eq]
      have hg₀_n : ‖g₀‖ ≤ 1 := hflip_x.norm_le_of_mem_clarkeGradSubdiff hg₀_sub
      have hw₀_n : ‖w₀‖ ≤ c₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hw₀_ball
      have htri := norm_add_le ((-c₀) • g₀) w₀
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hc₀_pos.le] at htri
      have hmul : c₀ * ‖g₀‖ ≤ c₀ := mul_le_of_le_one_right hc₀_pos.le hg₀_n
      dsimp [c₀] at *; linarith
    exact ⟨hsol_t, hdt, hv_norm⟩
  refine ⟨x, φ, v, K₇, hφ_mono, hK₇.le, hunif_Icc, hx_lip,
    ⟨hx_0, hx_C, ODE.isAbsolutelyContinuousOn_iff.mpr ⟨v, hv_int, fun t ht ↦ hx_0 ▸ hv_rep₀ t ht⟩,
      ?_⟩,
    hv_int, hv_rep₀, ?_⟩
  · filter_upwards [hae_sol_and_bound] with _ h; exact h.1
  · filter_upwards [hae_sol_and_bound] with _ h; exact h.2

end FixedSetConvergence

end Papers.arxiv_2501_04781
