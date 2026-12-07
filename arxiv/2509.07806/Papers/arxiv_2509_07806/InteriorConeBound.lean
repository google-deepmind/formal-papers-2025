module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiana Camattari, Sabrina Guastavino,
   Francesco Marchetti, and Emma Perracchione, "Feature Understanding and Sparsity Enhancement
   via 2-Layered kernel machines (2L-FUSE)", arXiv:2509.07806 (v1),
   https://arxiv.org/abs/2509.07806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod

/-!
# Interior-Cone Power-Function Fill-Distance Bounds

Extension of `PaperLib.NumericalAnalysis.ScatteredData.PowerFunctionBound` to general bounded and
compact domains satisfying `Metric.HasInteriorConeCondition R θ Ψ` (without requiring global
convexity of `Ψ`), via cone-contained local polynomial reproduction inside each interior cone
$C(y, \xi, \theta, r) \subseteq \Psi$.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806
open Set RadialBasis
open scoped BigOperators InnerProductSpace Topology

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    Real.cos θ < 1 := by
  simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith [hθ.2, Real.pi_pos]) hθ.1

lemma uniqueDiffOn_of_hasInteriorConeCondition {d : ℕ} {R θ : ℝ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hcone : Metric.HasInteriorConeCondition R θ Ψ) :
    UniqueDiffOn ℝ Ψ := fun x hx ↦ by
  obtain ⟨ξ, hξ, hsub⟩ := hcone.2.2 x hx
  have hK_ud : UniqueDiffOn ℝ (Metric.euclideanCone x ξ θ R) :=
    uniqueDiffOn_convex (Metric.convex_euclideanCone x ξ hcone.2.1 R)
      (Metric.nonempty_interior_euclideanCone x hcone.1 hcone.2.1 hξ)
  exact (hK_ud x (Metric.self_mem_euclideanCone x ξ θ hcone.1.le)).mono hsub

private lemma iteratedFDerivWithin_eq_of_subset {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {K Ψ : Set E} (hsub : K ⊆ Ψ)
    (hUK : UniqueDiffOn ℝ K) (hUΨ : UniqueDiffOn ℝ Ψ) {m : ℕ} {g : E → F}
    (hg : ContDiffOn ℝ m g Ψ) :
    ∀ k ≤ m, ∀ x ∈ K, iteratedFDerivWithin ℝ k g K x = iteratedFDerivWithin ℝ k g Ψ x := by
  intro k hk
  induction k with
  | zero =>
      intro x hx
      ext v
      simp [iteratedFDerivWithin_zero_apply]
  | succ k ih =>
      intro x hx
      have hkm : (k : WithTop ℕ∞) < m := by exact_mod_cast hk
      have hdiff := hg.differentiableOn_iteratedFDerivWithin hkm hUΨ x (hsub hx)
      have hcongr : Set.EqOn (iteratedFDerivWithin ℝ k g K) (iteratedFDerivWithin ℝ k g Ψ) K :=
        fun y hy ↦ ih (Nat.le_of_succ_le hk) y hy
      have hfderiv : fderivWithin ℝ (iteratedFDerivWithin ℝ k g K) K x =
          fderivWithin ℝ (iteratedFDerivWithin ℝ k g Ψ) Ψ x := by
        rw [fderivWithin_congr hcongr (hcongr hx)]
        exact (hdiff.hasFDerivWithinAt.mono hsub).fderivWithin (hUK x hx)
      rw [iteratedFDerivWithin_succ_eq_comp_left, iteratedFDerivWithin_succ_eq_comp_left,
        Function.comp_apply, Function.comp_apply, hfderiv]

private lemma multiDerivWithin_eq_of_subset {d m : ℕ} {K Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : K ⊆ Ψ) (hUK : UniqueDiffOn ℝ K) (hUΨ : UniqueDiffOn ℝ Ψ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContDiffOn ℝ m g Ψ) (β : MultiIndex d m)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ K) :
    multiDerivWithin K β g x = multiDerivWithin Ψ β g x := by
  rw [multiDerivWithin_def, multiDerivWithin_def,
    iteratedFDerivWithin_eq_of_subset hsub hUK hUΨ hg m le_rfl x hx]

/-- Preservation of `Metric.HasInteriorConeCondition` under topological closure. -/
theorem hasInteriorConeCondition_closure {d : ℕ} {R θ : ℝ}
    {Ψ : Set (EuclideanSpace ℝ (Fin d))} (hcone : Metric.HasInteriorConeCondition R θ Ψ) :
    Metric.HasInteriorConeCondition R θ (closure Ψ) := by
  refine ⟨hcone.1, hcone.2.1, fun x hx ↦ ?_⟩
  obtain ⟨u, hu_mem, hu_lim⟩ := mem_closure_iff_seq_limit.mp hx
  choose ξ hξ_norm hξ_cone using fun n ↦ hcone.2.2 (u n) (hu_mem n)
  have hsphere : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    isCompact_sphere 0 1
  obtain ⟨ξ₀, hξ₀_mem, φ, hφ_mono, hφ_lim⟩ :=
    hsphere.tendsto_subseq (fun n ↦ mem_sphere_zero_iff_norm.mpr (hξ_norm n))
  have hξ₀_norm : ‖ξ₀‖ = 1 := mem_sphere_zero_iff_norm.mp hξ₀_mem
  refine ⟨ξ₀, hξ₀_norm, ?_⟩
  let K : Set (EuclideanSpace ℝ (Fin d)) := Metric.euclideanCone x ξ₀ θ R
  have hK_conv : Convex ℝ K := Metric.convex_euclideanCone x ξ₀ hcone.2.1 R
  have hK_int : (interior K).Nonempty :=
    Metric.nonempty_interior_euclideanCone x hcone.1 hcone.2.1 hξ₀_norm
  have hint_sub : interior K ⊆ closure Ψ := fun y hy ↦ by
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
    have hball_K : Metric.ball y δ ⊆ K := hball.trans interior_subset
    have hy_ne : y ≠ x := by
      intro hyx
      subst hyx
      have hneg : y + (-(δ / 2)) • ξ₀ ∈ K := hball_K <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          hξ₀_norm, mul_one, abs_of_neg (neg_lt_zero.mpr (half_pos hδ_pos)), neg_neg]
        exact half_lt_self hδ_pos
      have hangle := hneg.2
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hξ₀_norm, mul_one,
        abs_of_neg (neg_lt_zero.mpr (half_pos hδ_pos)), neg_neg, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hξ₀_norm, one_pow, mul_one] at hangle
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hcone.2.1.1, Real.pi_pos], hcone.2.1.2⟩
      linarith [mul_pos (half_pos hδ_pos) hcos_pos]
    have hyx_pos : 0 < ‖y - x‖ := norm_sub_pos_iff.mpr hy_ne
    have hy_rad : ‖y - x‖ < R := by
      let dir := ‖y - x‖⁻¹ • (y - x)
      have hdir_norm : ‖dir‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hyx_pos),
          inv_mul_cancel₀ hyx_pos.ne']
      have hmem : y + (δ / 2) • dir ∈ K := hball_K <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          hdir_norm, mul_one, abs_of_pos (half_pos hδ_pos)]
        exact half_lt_self hδ_pos
      have hle := hmem.1
      have hadd : y + (δ / 2) • dir - x = (1 + (δ / 2) * ‖y - x‖⁻¹) • (y - x) := by
        dsimp [dir]; rw [add_sub_right_comm, smul_smul, add_smul, one_smul]
      rw [hadd, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity), add_mul, one_mul, mul_assoc,
        inv_mul_cancel₀ hyx_pos.ne', mul_one] at hle
      linarith [half_pos hδ_pos]
    have hy_cone : ‖y - x‖ * Real.cos θ < ⟪y - x, ξ₀⟫_ℝ := by
      have hle := (hball_K (Metric.mem_ball_self hδ_pos)).2
      refine lt_of_le_of_ne hle ?_
      intro heq
      let ε := δ / 2
      have hε_pos : 0 < ε := half_pos hδ_pos
      have hmem : y - ε • ξ₀ ∈ K := hball_K <| by
        rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_eq_abs, abs_of_pos hε_pos, hξ₀_norm, mul_one]
        exact half_lt_self hδ_pos
      have h2 := hmem.2
      have hsub_eq : y - ε • ξ₀ - x = (y - x) - ε • ξ₀ := sub_right_comm y (ε • ξ₀) x
      rw [hsub_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hξ₀_norm,
        one_pow, mul_one, ← heq] at h2
      have hcos_lt : Real.cos θ < 1 := cos_lt_one_of_mem_Ioo hcone.2.1
      have hcos_nn : 0 ≤ Real.cos θ :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hcone.2.1.1, Real.pi_pos], hcone.2.1.2⟩).le
      have hnorm_sq : (‖y - x‖ - ε * Real.cos θ) ^ 2 < ‖(y - x) - ε • ξ₀‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_smul_right, ← heq, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos, hξ₀_norm, mul_one]
        have hsin_pos : 0 < ε ^ 2 * (1 - Real.cos θ ^ 2) := by
          have : Real.cos θ ^ 2 < 1 := by nlinarith
          nlinarith [sq_pos_of_pos hε_pos]
        linarith
      have hsub_pos : 0 < ‖y - x‖ - ε * Real.cos θ := by
        by_contra hle0
        push Not at hle0
        have hneg2 : ‖y - x‖ * Real.cos θ - ε < ‖(y - x) - ε • ξ₀‖ * Real.cos θ := by
          have h1 : ‖y - x‖ * Real.cos θ - ε < 0 := by
            have hle1 : ‖y - x‖ * Real.cos θ ≤ ε * Real.cos θ ^ 2 := by
              calc ‖y - x‖ * Real.cos θ ≤ (ε * Real.cos θ) * Real.cos θ :=
                    mul_le_mul_of_nonneg_right (sub_nonpos.mp hle0) hcos_nn
                _ = ε * Real.cos θ ^ 2 := by ring
            have : Real.cos θ ^ 2 < 1 := by nlinarith
            nlinarith
          exact lt_of_lt_of_le h1 (mul_nonneg (norm_nonneg _) hcos_nn)
        linarith
      have hnorm_lt : ‖y - x‖ - ε * Real.cos θ < ‖(y - x) - ε • ξ₀‖ :=
        (sq_lt_sq₀ hsub_pos.le (norm_nonneg _)).mp hnorm_sq
      have hcos_mul :
          (‖y - x‖ - ε * Real.cos θ) * Real.cos θ ≤ ‖(y - x) - ε • ξ₀‖ * Real.cos θ :=
        mul_le_mul_of_nonneg_right hnorm_lt.le hcos_nn
      have hsin_strict : 0 < ε * (1 - Real.cos θ ^ 2) := by
        have : Real.cos θ ^ 2 < 1 := by nlinarith
        nlinarith
      linarith
    have hlim_rad : Filter.Tendsto (fun n ↦ ‖y - u (φ n)‖) Filter.atTop (nhds ‖y - x‖) :=
      (continuous_const.sub continuous_id).norm.continuousAt.tendsto.comp
        (hu_lim.comp hφ_mono.tendsto_atTop)
    have hlim_cone : Filter.Tendsto (fun n ↦ ⟪y - u (φ n), ξ (φ n)⟫_ℝ -
        ‖y - u (φ n)‖ * Real.cos θ) Filter.atTop
        (nhds (⟪y - x, ξ₀⟫_ℝ - ‖y - x‖ * Real.cos θ)) := by
      refine Filter.Tendsto.sub ?_ (hlim_rad.mul_const _)
      exact ((tendsto_const_nhds.sub (hu_lim.comp hφ_mono.tendsto_atTop)).inner hφ_lim)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hlim_rad.eventually (gt_mem_nhds hy_rad)).and
        (hlim_cone.eventually (lt_mem_nhds (sub_pos.mpr hy_cone))))
    have hy_in_cone : y ∈ Metric.euclideanCone (u (φ N)) (ξ (φ N)) θ R :=
      ⟨(hN N le_rfl).1.le, by linarith [(hN N le_rfl).2]⟩
    exact subset_closure (hξ_cone (φ N) hy_in_cone)
  exact (subset_closure.trans_eq
      (hK_conv.closure_interior_eq_closure_of_nonempty_interior hK_int).symm).trans
    (isClosed_closure.closure_subset_iff.mpr hint_sub)

/-- Boundedness of second-argument partial derivatives on `S ×ˢ S` (`S ⊆ Ψ`) for a bounded
interior-cone domain `Ψ` when `Function.uncurry κ` is $C^m$ on `closure Ψ ×ˢ closure Ψ`. -/
theorem bddAbove_multiDerivWithin_secondArg_of_isBounded_interiorCone {d m : ℕ}
    {R θ : ℝ} {Ψ S : Set (EuclideanSpace ℝ (Fin d))} (hbdd : Bornology.IsBounded Ψ)
    (hcone : Metric.HasInteriorConeCondition R θ Ψ) (hS : S ⊆ Ψ) (β : MultiIndex d m)
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ : ContDiffOn ℝ m (Function.uncurry κ) (closure Ψ ×ˢ closure Ψ)) :
    BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |multiDerivWithin Ψ β (κ p.1) p.2|) '' (S ×ˢ S)) := by
  have hU_cl : UniqueDiffOn ℝ (closure Ψ) :=
    uniqueDiffOn_of_hasInteriorConeCondition (hasInteriorConeCondition_closure hcone)
  have hU_Ψ : UniqueDiffOn ℝ Ψ := uniqueDiffOn_of_hasInteriorConeCondition hcone
  have hcomp_cl : IsCompact (closure Ψ) := hbdd.isCompact_closure
  have hcont : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      |multiDerivWithin (closure Ψ) β (κ p.1) p.2|) (closure Ψ ×ˢ closure Ψ) := by
    have hcont0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        iteratedFDerivWithin ℝ m (κ p.1) (closure Ψ) p.2
          (fun r ↦ EuclideanSpace.single (multiIndexWord β r) 1)) (closure Ψ ×ˢ closure Ψ) :=
      (hκ.continuousOn_iteratedFDerivWithin_prod_right (UniqueDiffOn.prod hU_cl hU_cl)
        m le_rfl).eval_const (fun r ↦ EuclideanSpace.single (multiIndexWord β r) 1)
    exact continuous_abs.comp_continuousOn <|
      hcont0.congr fun p _ ↦ multiDerivWithin_def (closure Ψ) β (κ p.1) p.2
  obtain ⟨M, hM⟩ := ((hcomp_cl.prod hcomp_cl).image_of_continuousOn hcont).bddAbove
  refine ⟨M, ?_⟩
  rintro _ ⟨⟨v, w⟩, ⟨hv, hw⟩, rfl⟩
  dsimp only
  have hκ_v : ContDiffOn ℝ m (κ v) (closure Ψ) :=
    hκ.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun z hz ↦ ⟨subset_closure (hS hv), hz⟩
  rw [multiDerivWithin_eq_of_subset subset_closure hU_Ψ hU_cl hκ_v β (hS hw)]
  exact hM ⟨⟨v, w⟩, ⟨subset_closure (hS hv), subset_closure (hS hw)⟩, rfl⟩

private lemma analyticOnNhd_of_mem_euclideanPolySubspace_local {d deg : ℕ}
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg) :
    AnalyticOnNhd ℝ p Set.univ := by
  rw [euclideanPolySubspace_def] at hp
  induction hp using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨α, rfl⟩ := hu
      dsimp only
      rw [show euclideanMonomial d α.1 =
          fun x : EuclideanSpace ℝ (Fin d) ↦
            ∏ j ∈ Finset.univ, (EuclideanSpace.proj (𝕜 := ℝ) j x) ^ (α.1 j) by
        ext x; rw [euclideanMonomial_def]; rfl]
      exact Finset.analyticOnNhd_fun_prod Finset.univ fun j _ ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) j).analyticOnNhd Set.univ).pow (α.1 j)
  | zero => exact analyticOnNhd_const
  | add _ _ _ _ hu hv => exact hu.add hv
  | smul _ _ _ hu => exact analyticOnNhd_const.mul hu

private lemma eq_zero_of_eqOn_zero_euclideanPolySubspace_local {d deg : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : (interior K).Nonempty)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ euclideanPolySubspace d deg)
    (hzero : ∀ x ∈ K, p x = 0) :
    p = 0 := by
  obtain ⟨x₀, hx₀⟩ := hK
  exact (analyticOnNhd_of_mem_euclideanPolySubspace_local hp).eq_of_eventuallyEq
    analyticOnNhd_const
    (Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hx₀) fun x hx ↦ hzero x hx)

private lemma supNormOn_eq_norm_continuousMap_compact_local {E : Type*} [TopologicalSpace E]
    {K : Set E} [CompactSpace K] (hK : K.Nonempty) {g : E → ℝ} (f : C(K, ℝ))
    (hg : ∀ x : K, g x.1 = f x) :
    Shepard.supNormOn K g = ‖f‖ := by
  have : Nonempty K := hK.to_subtype
  refine le_antisymm ?_ ?_
  · rw [Shepard.supNormOn_def]
    refine csSup_le (hK.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [hg ⟨x, hx⟩]
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨x, hx⟩
  · refine (ContinuousMap.norm_le f (Shepard.supNormOn_nonneg K g)).mpr fun x ↦ ?_
    have hbdd : BddAbove ((fun y ↦ |g y|) '' K) := by
      refine ⟨‖f‖, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      dsimp only; rw [hg ⟨y, hy⟩]
      simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f ⟨y, hy⟩
    simpa [hg x, Real.norm_eq_abs] using Shepard.abs_le_supNormOn hbdd x.2

private lemma exists_supNormOn_referenceCone_le_subBall (d deg : ℕ) [NeZero d] {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    let c₀ : EuclideanSpace ℝ (Fin d) := (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) 1
    let ρ₁ : ℝ := (1 / 8 : ℝ) * (1 - Real.cos θ)
    ∃ C_K ≥ (1 : ℝ), ∀ q ∈ euclideanPolySubspace d deg,
      Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q ≤
        C_K * Shepard.supNormOn (Metric.closedBall c₀ ρ₁) q := by
  intro c₀ ρ₁
  let CHat : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1
  let BHat₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.closedBall c₀ ρ₁
  have hcos_lt : Real.cos θ < 1 := cos_lt_one_of_mem_Ioo hθ
  have hρ₁_pos : 0 < ρ₁ := mul_pos (by norm_num) (sub_pos.mpr hcos_lt)
  have _ : CompactSpace CHat :=
    isCompact_iff_compactSpace.mp (Metric.isCompact_euclideanCone 0 _ θ 1)
  have _ : CompactSpace BHat₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hCHat_ne : CHat.Nonempty := ⟨0, Metric.self_mem_euclideanCone 0 _ θ zero_le_one⟩
  have hBHat₁_ne : BHat₁.Nonempty := ⟨c₀, Metric.mem_closedBall_self hρ₁_pos.le⟩
  have hBHat₁_int : (interior BHat₁).Nonempty :=
    ⟨c₀, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hρ₁_pos)⟩
  let P := euclideanPolySubspace d deg
  let e : (MvPolynomial.PrincipalLattice d deg → ℝ) ≃ₗ[ℝ] P :=
    (euclideanPolyBasis d deg).equivFun.symm
  have hcont : ∀ p : P, Continuous p.1 := fun p ↦
    (contDiff_of_mem_euclideanPolySubspace p.2 (1 : ℕ∞)).continuous
  let ιVal₁ : (MvPolynomial.PrincipalLattice d deg → ℝ) →ₗ[ℝ] C(BHat₁, ℝ) :=
    { toFun := fun v ↦ ⟨fun x ↦ (e v).1 x.1, (hcont (e v)).comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let ιValK : (MvPolynomial.PrincipalLattice d deg → ℝ) →ₗ[ℝ] C(CHat, ℝ) :=
    { toFun := fun v ↦ ⟨fun x ↦ (e v).1 x.1, (hcont (e v)).comp continuous_subtype_val⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hιVal₁_inj : Function.Injective ιVal₁ := fun v₁ v₂ hv ↦ e.injective <| sub_eq_zero.mp <|
    Subtype.ext <| eq_zero_of_eqOn_zero_euclideanPolySubspace_local hBHat₁_int (e v₁ - e v₂).2
      fun x hx ↦ sub_eq_zero.mpr (DFunLike.congr_fun hv ⟨x, hx⟩)
  obtain ⟨c, _, hc_anti⟩ := ιVal₁.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hιVal₁_inj)
  obtain ⟨M₀, hM₀_pos, hM₀_bound⟩ := ιValK.toContinuousLinearMap.bound
  let C_K : ℝ := max (M₀ * (c : ℝ)) 1
  refine ⟨C_K, le_max_right _ _, fun q hq ↦ ?_⟩
  let v := e.symm ⟨q, hq⟩
  have hev : e v = ⟨q, hq⟩ := e.apply_symm_apply ⟨q, hq⟩
  have hK_eq : ‖ιValK v‖ = Shepard.supNormOn CHat q :=
    (supNormOn_eq_norm_continuousMap_compact_local hCHat_ne (ιValK v) fun x ↦ by
      simp [ιValK, hev]).symm
  have h1_eq : ‖ιVal₁ v‖ = Shepard.supNormOn BHat₁ q :=
    (supNormOn_eq_norm_continuousMap_compact_local hBHat₁_ne (ιVal₁ v) fun x ↦ by
      simp [ιVal₁, hev]).symm
  have hval_ge : ‖v‖ ≤ (c : ℝ) * ‖ιVal₁ v‖ := by
    simpa [dist_zero_right, map_zero] using hc_anti.le_mul_dist v 0
  calc Shepard.supNormOn CHat q = ‖ιValK v‖ := hK_eq.symm
    _ ≤ M₀ * ‖v‖ := hM₀_bound v
    _ ≤ M₀ * ((c : ℝ) * ‖ιVal₁ v‖) := mul_le_mul_of_nonneg_left hval_ge hM₀_pos.le
    _ = (M₀ * (c : ℝ)) * Shepard.supNormOn BHat₁ q := by rw [h1_eq]; ring
    _ ≤ C_K * Shepard.supNormOn BHat₁ q :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Shepard.supNormOn_nonneg _ _)

private lemma exists_localPolyReproduction_cone_of_interiorCone (d deg : ℕ) [NeZero d]
    {R θ : ℝ} (hR : 0 < R) (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    ∃ h₀ > 0, ∃ C₁ ≥ (1 : ℝ), ∃ C₂ > 0, ∃ rScale > 0,
      ∀ {Ψ : Set (EuclideanSpace ℝ (Fin d))},
        Metric.HasInteriorConeCondition R θ Ψ → Bornology.IsBounded Ψ →
        ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → EuclideanSpace ℝ (Fin d)),
          Metric.fillDistance (Set.range x) Ψ ≤ h₀ →
          ∀ z ∈ Ψ, ∃ ξ : EuclideanSpace ℝ (Fin d), ‖ξ‖ = 1 ∧
            Metric.euclideanCone z ξ θ (rScale * Metric.fillDistance (Set.range x) Ψ) ⊆
              Ψ ∩ Metric.ball z (C₂ * Metric.fillDistance (Set.range x) Ψ) ∧
            ∃ u : ι → ℝ,
              (∀ p ∈ euclideanPolySubspace d deg, ∑ j, u j * p (x j) = p z) ∧
              (∑ j, |u j| ≤ C₁) ∧
              (∀ j, u j ≠ 0 →
                x j ∈ Metric.euclideanCone z ξ θ
                  (rScale * Metric.fillDistance (Set.range x) Ψ)) := by
  obtain ⟨M, hM_pos, hM_ref⟩ := exists_fderiv_norm_le_supNormOn_referenceCone d deg hθ
  obtain ⟨C_K, hCK_ge, hCK_bound⟩ := exists_supNormOn_referenceCone_le_subBall d deg hθ
  have hcos_lt : Real.cos θ < 1 := cos_lt_one_of_mem_Ioo hθ
  let ρ₀ : ℝ := (1 / 4 : ℝ) * (1 - Real.cos θ)
  let ρ₁ : ℝ := (1 / 8 : ℝ) * (1 - Real.cos θ)
  have hρ₁_pos : 0 < ρ₁ := mul_pos (by norm_num) (sub_pos.mpr hcos_lt)
  have hρ₀_eq : ρ₀ = 2 * ρ₁ := by dsimp [ρ₀, ρ₁]; ring
  let rScale : ℝ := max (2 * M * C_K) (ρ₁⁻¹)
  have hrScale_ge_inv : ρ₁⁻¹ ≤ rScale := le_max_right _ _
  have hrScale_pos : 0 < rScale := (inv_pos.mpr hρ₁_pos).trans_le hrScale_ge_inv
  let h₀ : ℝ := R / rScale
  let C₁ : ℝ := 2 * C_K
  let C₂ : ℝ := rScale + 1
  refine ⟨h₀, div_pos hR hrScale_pos, C₁, by linarith, C₂, by positivity, rScale, hrScale_pos, ?_⟩
  intro Ψ hΨ hbdd ι _ _ x hh_le z hz
  classical
  set h := Metric.fillDistance (Set.range x) Ψ
  have hh_pos : 0 < h := Metric.fillDistance_pos_of_hasInteriorConeCondition hΨ hbdd ⟨z, hz⟩ x
  set r := rScale * h
  have hr_pos : 0 < r := mul_pos hrScale_pos hh_pos
  have hr_le_R : r ≤ R :=
    (mul_le_mul_of_nonneg_left hh_le hrScale_pos.le).trans_eq (mul_div_cancel₀ R hrScale_pos.ne')
  obtain ⟨ξ, hξ, hcone_R⟩ := hΨ.2.2 z hz
  let K := Metric.euclideanCone z ξ θ r
  have hK_sub_Ψ : K ⊆ Ψ := (Metric.euclideanCone_mono_radius z ξ θ hr_le_R).trans hcone_R
  have hK_sub_ball : K ⊆ Metric.ball z (C₂ * h) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_eq_norm]
    exact hw.1.trans_lt (by dsimp [C₂, r]; linarith)
  have hz_mem_K : z ∈ K := Metric.self_mem_euclideanCone z ξ θ hr_pos.le
  have hK_ne : K.Nonempty := ⟨z, hz_mem_K⟩
  have hK_comp : IsCompact K := Metric.isCompact_euclideanCone z ξ θ r
  let center : EuclideanSpace ℝ (Fin d) := z + (r / 2) • ξ
  let B₀ := Metric.closedBall center (r * ρ₀)
  let B₁ := Metric.closedBall center (r * ρ₁)
  have hρ_le : r * ρ₁ ≤ r * ρ₀ :=
    mul_le_mul_of_nonneg_left (by rw [hρ₀_eq]; linarith [hρ₁_pos]) hr_pos.le
  have hB₀_sub_K : B₀ ⊆ K := by
    simpa [B₀, center, ρ₀, mul_assoc, div_eq_mul_inv, mul_comm, mul_left_comm] using
      Metric.closedBall_subset_euclideanCone z hr_pos hθ hξ
  have hB₁_ne : B₁.Nonempty := ⟨center, Metric.mem_closedBall_self (mul_pos hr_pos hρ₁_pos).le⟩
  have hB₁_comp : IsCompact B₁ := isCompact_closedBall center (r * ρ₁)
  have hB₀_sub_ball2r : B₀ ⊆ Metric.closedBall z (2 * r) := fun w hw ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hB₀_sub_K hw).1.trans (by linarith)
  have hexists_near : ∀ w ∈ Ψ, ∃ j : ι, ‖x j - w‖ ≤ h := fun w hw ↦ by
    obtain ⟨_, ⟨j, rfl⟩, hy_dist⟩ :=
      (Set.finite_range x).isCompact.exists_infDist_eq_dist (Set.range_nonempty x) w
    refine ⟨j, ?_⟩
    rw [norm_sub_rev, ← dist_eq_norm, ← hy_dist]
    exact Metric.le_fillDistance_of_mem hbdd hw
  let S₀ : Finset ι := Finset.univ.filter fun j : ι ↦ x j ∈ B₀
  have h_le_rρ₁ : h ≤ r * ρ₁ := by
    have h1 : 1 ≤ rScale * ρ₁ := (inv_le_iff_one_le_mul₀ hρ₁_pos).mp hrScale_ge_inv
    calc h = 1 * h := (one_mul h).symm
      _ ≤ (rScale * ρ₁) * h := mul_le_mul_of_nonneg_right h1 hh_pos.le
      _ = r * ρ₁ := by dsimp [r]; ring
  have hS₀_ne : S₀.Nonempty := by
    obtain ⟨j₀, hj₀⟩ := hexists_near center (hK_sub_Ψ (hB₀_sub_K (Metric.mem_closedBall_self
      (mul_pos hr_pos (mul_pos (by norm_num) (sub_pos.mpr hcos_lt))).le)))
    refine ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hj₀.trans (h_le_rρ₁.trans hρ_le)
  have _ : Nonempty S₀ := hS₀_ne.to_subtype
  have hnorm_K : (euclideanPolySubspace d deg).IsNormingOn K (fun j : S₀ ↦ x j.1) C₁ := by
    refine ⟨by positivity, fun p hp ↦ ?_⟩
    have hp_cont : Continuous p := continuous_of_mem_euclideanPolySubspace hp
    have hbdd_K : BddAbove ((fun y ↦ |p y|) '' K) := (hK_comp.image hp_cont.abs).bddAbove
    refine ⟨hbdd_K, ?_⟩
    let Q := Metric.coneAxisIsometry (0 : Fin d) ξ
    let q : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ p (r • Q u + z)
    have hq_mem : q ∈ euclideanPolySubspace d deg :=
      comp_linearMap_add_mem_euclideanPolySubspace hp (r • Q.toLinearEquiv.toLinearMap) z
    have hQ_center : ∀ u, r • Q u + z - center = r • Q (u - (1 / 2 : ℝ) •
        EuclideanSpace.single 0 1) := fun u ↦ by
      rw [map_sub, map_smul, Metric.coneAxisIsometry_single 0 hξ, smul_sub, smul_smul,
        mul_one_div]
      dsimp [center]; abel
    have hB₁_sup : Shepard.supNormOn (Metric.closedBall ((1 / 2 : ℝ) •
        EuclideanSpace.single (0 : Fin d) 1) ρ₁) q = Shepard.supNormOn B₁ p := by
      have himg : (fun u ↦ r • Q u + z) ''
          Metric.closedBall ((1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) 1) ρ₁ = B₁ := by
        ext w; constructor
        · rintro ⟨u, hu, rfl⟩
          rw [Metric.mem_closedBall, dist_eq_norm, hQ_center, norm_smul,
            Real.norm_of_nonneg hr_pos.le, Q.norm_map]
          rw [Metric.mem_closedBall, dist_eq_norm] at hu
          exact mul_le_mul_of_nonneg_left hu hr_pos.le
        · intro hw
          refine ⟨r⁻¹ • Q.symm (w - z), ?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_eq_norm] at hw ⊢
            have hinv : r⁻¹ • Q.symm (w - z) - (1 / 2 : ℝ) • EuclideanSpace.single 0 1 =
                r⁻¹ • Q.symm (w - center) := by
              have hQξ : Q.symm ξ = EuclideanSpace.single (0 : Fin d) 1 :=
                (Q.symm_apply_eq).mpr (Metric.coneAxisIsometry_single (0 : Fin d) hξ).symm
              have hc : (1 / 2 : ℝ) • EuclideanSpace.single (0 : Fin d) 1 =
                  r⁻¹ • Q.symm ((r / 2) • ξ) := by
                rw [map_smul, smul_smul, hQξ]
                congr 1; field_simp [hr_pos.ne']
              rw [hc, ← smul_sub, ← map_sub]
              congr 1; dsimp [center]; abel_nf
            rw [hinv, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), Q.symm.norm_map]
            exact (mul_le_mul_of_nonneg_left hw (inv_nonneg.mpr hr_pos.le)).trans_eq
              (by field_simp [hr_pos.ne'])
          · simp only [map_smul, Q.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr_pos.ne',
              one_smul, sub_add_cancel]
      rw [← himg, Shepard.supNormOn_def, Shepard.supNormOn_def, Set.image_image]
    have hK_sup : Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q =
        Shepard.supNormOn K p := by
      dsimp only [K]
      rw [← Metric.image_euclideanCone_coneAxisIsometry z 0 hξ θ hr_pos, Shepard.supNormOn_def,
        Shepard.supNormOn_def, Set.image_image]
      congr 1; ext u; dsimp only [Q, q]; simp [add_comm]
    have hK_le_B₁ : Shepard.supNormOn K p ≤ C_K * Shepard.supNormOn B₁ p := by
      rw [← hK_sup, ← hB₁_sup]; exact hCK_bound q hq_mem
    obtain ⟨wstar, hwstar_B₁, hwstar_max⟩ :=
      hB₁_comp.exists_isMaxOn hB₁_ne hp_cont.abs.continuousOn
    have hB₁_eq : Shepard.supNormOn B₁ p = |p wstar| := by
      refine le_antisymm ?_ (Shepard.abs_le_supNormOn (hB₁_comp.image hp_cont.abs).bddAbove
        hwstar_B₁)
      rw [Shepard.supNormOn_def]
      refine csSup_le (hB₁_ne.image _) ?_
      rintro _ ⟨y, hy, rfl⟩; exact hwstar_max hy
    obtain ⟨jstar, hjstar_dist⟩ := hexists_near wstar
      (hK_sub_Ψ (hB₀_sub_K (Metric.closedBall_subset_closedBall hρ_le hwstar_B₁)))
    have hjstar_B₀ : x jstar ∈ B₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hwstar_B₁ ⊢
      calc ‖x jstar - center‖ = ‖(x jstar - wstar) + (wstar - center)‖ := by congr 1; abel
        _ ≤ ‖x jstar - wstar‖ + ‖wstar - center‖ := norm_add_le _ _
        _ ≤ h + r * ρ₁ := add_le_add hjstar_dist hwstar_B₁
        _ ≤ r * ρ₁ + r * ρ₁ := by linarith
        _ = r * ρ₀ := by rw [hρ₀_eq]; ring
    let jS : S₀ := ⟨jstar, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjstar_B₀⟩⟩
    have hgrad : ∀ w ∈ B₀, ‖fderiv ℝ p w‖ ≤ ((M * C_K) / r) * Shepard.supNormOn B₁ p := by
      intro w hw
      have hA_norm : ‖(r⁻¹ • Q.symm.toLinearIsometry.toContinuousLinearMap :
          EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))‖ ≤ r⁻¹ :=
        ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hr_pos.le) fun v ↦ by
          simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
      let A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        r⁻¹ • Q.symm.toLinearIsometry.toContinuousLinearMap
      let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ A y - A z
      have hgy : ∀ y, g y = r⁻¹ • Q.symm (y - z) := fun y ↦ by simp [g, A, map_sub, smul_sub]
      have hp_eq : p = q ∘ g := by
        ext y; simp only [Function.comp_apply, q, hgy y, map_smul, Q.apply_symm_apply, smul_smul,
          mul_inv_cancel₀ hr_pos.ne', one_smul, sub_add_cancel]
      have hq_diff : DifferentiableAt ℝ q (g w) :=
        ((contDiff_of_mem_euclideanPolySubspace hq_mem (1 : ℕ∞)).differentiable (by decide)) (g w)
      have hfderiv : fderiv ℝ p w = (fderiv ℝ q (g w)).comp A := by
        conv_lhs => rw [hp_eq]
        exact (hq_diff.hasFDerivAt.comp w ((A.hasFDerivAt (x := w)).sub_const (A z))).fderiv
      have hgw_mem : g w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 2 := by
        rw [Metric.mem_closedBall, dist_zero_right, hgy w, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), Q.symm.norm_map]
        have hw2 : ‖w - z‖ ≤ 2 * r := by
          have := hB₀_sub_ball2r hw
          rwa [Metric.mem_closedBall, dist_eq_norm] at this
        exact (mul_le_mul_of_nonneg_left hw2 (inv_nonneg.mpr hr_pos.le)).trans_eq
          (by field_simp [hr_pos.ne'])
      calc ‖fderiv ℝ p w‖ = ‖(fderiv ℝ q (g w)).comp A‖ := by rw [hfderiv]
        _ ≤ ‖fderiv ℝ q (g w)‖ * ‖A‖ := ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (M * Shepard.supNormOn (Metric.euclideanCone 0 (EuclideanSpace.single 0 1) θ 1) q) *
              r⁻¹ :=
            mul_le_mul (hM_ref q hq_mem (g w) hgw_mem) hA_norm (norm_nonneg _)
              (mul_nonneg hM_pos.le (Shepard.supNormOn_nonneg _ _))
        _ = (M / r) * Shepard.supNormOn K p := by rw [hK_sup]; ring
        _ ≤ (M / r) * (C_K * Shepard.supNormOn B₁ p) :=
            mul_le_mul_of_nonneg_left hK_le_B₁ (div_nonneg hM_pos.le hr_pos.le)
        _ = ((M * C_K) / r) * Shepard.supNormOn B₁ p := by ring
    have hp_diff : ∀ y ∈ B₀, DifferentiableAt ℝ p y := fun y _ ↦
      ((contDiff_of_mem_euclideanPolySubspace hp (1 : ℕ∞)).differentiable (by decide)) y
    have hmvt : ‖p wstar - p (x jstar)‖ ≤
        (((M * C_K) / r) * Shepard.supNormOn B₁ p) * ‖wstar - x jstar‖ :=
      (convex_closedBall center (r * ρ₀)).norm_image_sub_le_of_norm_fderiv_le hp_diff hgrad
        hjstar_B₀ (Metric.closedBall_subset_closedBall hρ_le hwstar_B₁)
    rw [Real.norm_eq_abs, norm_sub_rev] at hmvt
    have hMCr_le : (M * C_K) / rScale ≤ 1 / 2 := by
      rw [div_le_iff₀ hrScale_pos]; linarith [le_max_left (2 * M * C_K) (ρ₁⁻¹)]
    have hdiff_le : |p wstar - p (x jstar)| ≤ (1 / 2) * Shepard.supNormOn B₁ p := by
      calc |p wstar - p (x jstar)|
          ≤ (((M * C_K) / r) * Shepard.supNormOn B₁ p) * ‖x jstar - wstar‖ := hmvt
        _ ≤ (((M * C_K) / r) * Shepard.supNormOn B₁ p) * h :=
            mul_le_mul_of_nonneg_left hjstar_dist
              (mul_nonneg (div_nonneg (mul_nonneg hM_pos.le (by linarith)) hr_pos.le)
                (Shepard.supNormOn_nonneg _ _))
        _ = ((M * C_K) / rScale) * Shepard.supNormOn B₁ p := by
            dsimp [r]; field_simp [hrScale_pos.ne', hh_pos.ne']
        _ ≤ (1 / 2) * Shepard.supNormOn B₁ p :=
            mul_le_mul_of_nonneg_right hMCr_le (Shepard.supNormOn_nonneg _ _)
    have hB₁_le_node : Shepard.supNormOn B₁ p ≤ 2 * |p (x jstar)| := by
      have htri : |p wstar| ≤ |p (x jstar)| + |p wstar - p (x jstar)| := by
        simpa using abs_add_le (p (x jstar)) (p wstar - p (x jstar))
      rw [← hB₁_eq] at htri; linarith
    have hnode_le : |p (x jstar)| ≤ sSup (Set.range fun j : S₀ ↦ |p (x j.1)|) :=
      le_csSup (Set.finite_range _).bddAbove ⟨jS, rfl⟩
    calc Shepard.supNormOn K p ≤ C_K * Shepard.supNormOn B₁ p := hK_le_B₁
      _ ≤ C_K * (2 * |p (x jstar)|) := mul_le_mul_of_nonneg_left hB₁_le_node (by linarith)
      _ ≤ C₁ * sSup (Set.range fun j : S₀ ↦ |p (x j.1)|) := by
          dsimp [C₁]; linarith [mul_le_mul_of_nonneg_left hnode_le (by linarith : 0 ≤ 2 * C_K)]
  obtain ⟨uS, huS_repro, huS_l1⟩ :=
    Submodule.exists_reproducing_weights_of_isNormingOn hnorm_K hz_mem_K
  let u : ι → ℝ := fun j ↦ if hj : j ∈ S₀ then uS ⟨j, hj⟩ else 0
  have hsum_S : ∀ F : S₀ → ℝ,
      (∑ j : ι, if hj : j ∈ S₀ then F ⟨j, hj⟩ else 0) = ∑ j : S₀, F j := fun F ↦ by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S₀)]
    have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ j ∉ S₀),
        (if hj : j ∈ S₀ then F ⟨j, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    rw [h2, add_zero]
    refine Finset.sum_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
      (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])
  refine ⟨ξ, hξ, Set.subset_inter hK_sub_Ψ hK_sub_ball, u, fun p hp ↦ ?_, ?_, fun j huj ↦ ?_⟩
  · calc ∑ j : ι, u j * p (x j)
        = ∑ j : ι, if hj : j ∈ S₀ then uS ⟨j, hj⟩ * p (x j) else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
      _ = ∑ j : S₀, uS j * p (x j.1) := hsum_S fun j ↦ uS j * p (x j.1)
      _ = p z := huS_repro p hp
  · have hl1 : (∑ j : ι, |u j|) = ∑ j : S₀, |uS j| := by
      calc ∑ j : ι, |u j|
          = ∑ j : ι, if hj : j ∈ S₀ then |uS ⟨j, hj⟩| else 0 :=
            Finset.sum_congr rfl fun j _ ↦ by dsimp [u]; split_ifs <;> simp
        _ = ∑ j : S₀, |uS j| := hsum_S fun j ↦ |uS j|
    exact hl1.trans_le huS_l1
  · have hjS : j ∈ S₀ := by by_contra hnot; exact huj (by simp [u, hnot])
    exact hB₀_sub_K (Finset.mem_filter.mp hjS).2

private lemma powerFunction_sq_le_of_cone {d m : ℕ} (hm : 1 ≤ m)
    {Ψ K : Set (EuclideanSpace ℝ (Fin d))} (hK_sub : K ⊆ Ψ) (hK_conv : Convex ℝ K)
    (hK_int : (interior K).Nonempty) (hU_Ψ : UniqueDiffOn ℝ Ψ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.1 b.1)
    {ι : Type*} [Fintype ι] (x : ι → Ψ) (y : Ψ) (hy_K : y.1 ∈ K)
    {u : ι → ℝ} {C₁ r : ℝ} (hC₁ : 0 ≤ C₁) (hr : 0 < r)
    (hrepro : ∀ p ∈ euclideanPolySubspace d (m - 1), ∑ j, u j * p (x j).1 = p y.1)
    (hl1 : ∑ j, |u j| ≤ C₁) (hsupp_K : ∀ j, u j ≠ 0 → (x j).1 ∈ K)
    (hK_ball : K ⊆ Metric.ball y.1 r)
    (hκ_sec : ∀ v ∈ K, ContDiffOn ℝ m (κ v) Ψ)
    (hbdd : ∀ β : MultiIndex d m,
      BddAbove ((fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        |multiDerivWithin Ψ β (κ p.1) p.2|) ''
        ((Ψ ∩ Metric.ball y.1 r) ×ˢ (Ψ ∩ Metric.ball y.1 r)))) :
    (RKHS.powerFunction H x y) ^ 2 ≤ C₁ * (1 + C₁) * (((Real.sqrt d) ^ m / (m.factorial : ℝ)) *
      r ^ m * secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.1 r) κ) := by
  let S := Ψ ∩ Metric.ball y.1 r
  let Mκ := secondArgDerivMax m Ψ S κ
  have hMκ_nonneg : 0 ≤ Mκ := secondArgDerivMax_nonneg m Ψ S κ
  set B : ℝ := ((Real.sqrt d) ^ m / (m.factorial : ℝ)) * r ^ m * Mκ
  have hB_nonneg : 0 ≤ B := by positivity
  have hκ_symm : ∀ a b : Ψ, κ a.1 b.1 = κ b.1 a.1 := fun a b ↦ by
    rw [← hκ_eq a b, ← hκ_eq b a]
    simpa [RKHS.kernel_inner] using (real_inner_comm (RKHS.kerFun H b 1) (RKHS.kerFun H a 1)).symm
  have hU_K : UniqueDiffOn ℝ K := uniqueDiffOn_convex hK_conv hK_int
  have hK_sub_S : K ⊆ S := Set.subset_inter hK_sub hK_ball
  have hres_le : ∀ v ∈ K, |κ v y.1 - ∑ j : ι, u j * κ v (x j).1| ≤ C₁ * B := fun v hv ↦ by
    let P := taylorPolyWithin (m - 1) K y.1 (κ v)
    have hP_repro : ∑ j : ι, u j * P (x j).1 = κ v y.1 := by
      rw [hrepro P (taylorPolyWithin_mem_euclideanPolySubspace _ _ _ _)]
      exact taylorPolyWithin_self (m - 1) K y.1 (κ v)
    have hrewrite : κ v y.1 - ∑ j : ι, u j * κ v (x j).1 =
        -∑ j : ι, u j * (κ v (x j).1 - P (x j).1) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, hP_repro]; ring
    rw [hrewrite, abs_neg]
    have habs_sum : ∀ a : ι → ℝ, (∀ j, u j ≠ 0 → |a j| ≤ B) → |∑ j, u j * a j| ≤ C₁ * B := by
      intro a ha
      calc |∑ j, u j * a j| ≤ ∑ j, |u j * a j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j, |u j| * |a j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j, |u j| * B := Finset.sum_le_sum fun j _ ↦ by
            by_cases huj : u j = 0
            · simp [huj]
            · exact mul_le_mul_of_nonneg_left (ha j huj) (abs_nonneg _)
        _ = (∑ j, |u j|) * B := (Finset.sum_mul _ _ _).symm
        _ ≤ C₁ * B := mul_le_mul_of_nonneg_right hl1 hB_nonneg
    refine habs_sum _ fun j huj ↦ ?_
    have hxj_K : (x j).1 ∈ K := hsupp_K j huj
    have hxj_ball : (x j).1 ∈ Metric.ball y.1 r := hK_ball hxj_K
    have hxj_norm : ‖(x j).1 - y.1‖ ≤ r := by
      rw [Metric.mem_ball, dist_eq_norm] at hxj_ball; exact hxj_ball.le
    have hκ_v_K : ContDiffOn ℝ m (κ v) K := (hκ_sec v hv).mono hK_sub
    have htay := abs_sub_taylorPolyWithin_le hm hK_conv hK_int hκ_v_K hy_K hxj_K hMκ_nonneg
      fun β t ht ↦ by
      have hseg : y.1 + t • ((x j).1 - y.1) ∈ K :=
        hK_conv.add_smul_sub_mem hy_K hxj_K ht
      rw [multiDerivWithin_eq_of_subset hK_sub hU_K hU_Ψ (hκ_sec v hv) β hseg]
      exact abs_multiDerivWithin_le_secondArgDerivMax hbdd β (hK_sub_S hv) (hK_sub_S hseg)
    exact htay.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) hxj_norm m) (by positivity)) hMκ_nonneg)
  have hp_le_norm : RKHS.powerFunction H x y ≤
      ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ := by
    rw [RKHS.powerFunction_def]
    exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨u, rfl⟩
  have hnorm_sq : ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ ^ 2 =
      (κ y.1 y.1 - ∑ j : ι, u j * κ y.1 (x j).1) -
        ∑ i : ι, u i * (κ (x i).1 y.1 - ∑ j : ι, u j * κ (x i).1 (x j).1) := by
    have hq := RKHS.norm_quadratureErrorCLM_sq (RKHS.kerFun H y 1) x u
    rw [RKHS.norm_quadratureErrorCLM_eq, RKHS.quadratureRepresenter_def] at hq
    have hyy : ‖RKHS.kerFun H y 1‖ ^ 2 = κ y.1 y.1 := by
      rw [← real_inner_self_eq_norm_sq]
      have hi := RKHS.kernel_inner H y y (1 : ℝ) (1 : ℝ)
      rw [hκ_eq y y] at hi; simpa using hi.symm
    have hyx : ∀ j : ι, (RKHS.kerFun H y 1) (x j) = κ y.1 (x j).1 := fun j ↦ by
      rw [RKHS.kerFun_apply]
      calc RKHS.kernel H (x j) y 1 = RKHS.kernel H y (x j) 1 := by
            simpa [RKHS.kernel_inner] using
              (real_inner_comm (RKHS.kerFun H y 1) (RKHS.kerFun H (x j) 1)).symm
        _ = κ y.1 (x j).1 := hκ_eq y (x j)
    simp_rw [hyy, hyx, hκ_eq] at hq
    have hsym_sum : (∑ i : ι, u i * κ (x i).1 y.1) = ∑ j : ι, u j * κ y.1 (x j).1 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hκ_symm (x i) y]
    have hsplit : (∑ i : ι, u i * (κ (x i).1 y.1 - ∑ j : ι, u j * κ (x i).1 (x j).1)) =
        (∑ i : ι, u i * κ (x i).1 y.1) - ∑ i : ι, ∑ j : ι, u i * u j * κ (x i).1 (x j).1 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_sub, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hq, hsplit, hsym_sum]; ring
  have hsum2_le : |∑ i : ι, u i * (κ (x i).1 y.1 - ∑ j : ι, u j * κ (x i).1 (x j).1)| ≤
      C₁ * (C₁ * B) := by
    calc |∑ i : ι, u i * (κ (x i).1 y.1 - ∑ j : ι, u j * κ (x i).1 (x j).1)|
        ≤ ∑ i : ι, |u i * (κ (x i).1 y.1 - ∑ j : ι, u j * κ (x i).1 (x j).1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : ι, |u i| * |κ (x i).1 y.1 - ∑ j : ι, u j * κ (x i).1 (x j).1| :=
          Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
      _ ≤ ∑ i : ι, |u i| * (C₁ * B) := Finset.sum_le_sum fun i _ ↦ by
          by_cases hui : u i = 0
          · simp [hui]
          · exact mul_le_mul_of_nonneg_left (hres_le (x i).1 (hsupp_K i hui)) (abs_nonneg _)
      _ = (∑ i : ι, |u i|) * (C₁ * B) := (Finset.sum_mul _ _ _).symm
      _ ≤ C₁ * (C₁ * B) := mul_le_mul_of_nonneg_right hl1 (mul_nonneg hC₁ hB_nonneg)
  have hsq_le := pow_le_pow_left₀ (RKHS.powerFunction_nonneg x y) hp_le_norm 2
  have hrhs_le : ‖RKHS.kerFun H y 1 - ∑ j : ι, u j • RKHS.kerFun H (x j) 1‖ ^ 2 ≤
      C₁ * B + C₁ * (C₁ * B) := by
    rw [hnorm_sq]
    exact (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add (hres_le y.1 hy_K) hsum2_le))
  exact hsq_le.trans (hrhs_le.trans_eq (by ring))

/-- Power-function fill-distance bound on arbitrary bounded interior-cone domains `Ψ` when `κ` is
$C^m$ on `closure Ψ ×ˢ closure Ψ`. -/
theorem exists_powerFunction_le_fillDistance_rpow_of_isBounded_interiorCone {d m : ℕ}
    [NeZero d] (hm : 1 ≤ m) {R θ : ℝ} {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ψ) (hcone : Metric.HasInteriorConeCondition R θ Ψ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ m (Function.uncurry κ) (closure Ψ ×ˢ closure Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ ≤ h₀ → ∀ y : Ψ,
        RKHS.powerFunction H x y ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^ ((m : ℝ) / 2) *
            Real.sqrt (secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.1
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ)) κ) := by
  obtain ⟨h₀, hh₀, C₁, hC₁, C₂, hC₂, rScale, hrScale, hrepro_cone⟩ :=
    exists_localPolyReproduction_cone_of_interiorCone d (m - 1) hcone.1 hcone.2.1
  have hsqrt_d_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos d))
  let A : ℝ := C₁ * (1 + C₁) * ((Real.sqrt d) ^ m / (m.factorial : ℝ)) * C₂ ^ m
  have hA_pos : 0 < A := by positivity
  let C : ℝ := Real.sqrt A
  refine ⟨h₀, hh₀, C₂, hC₂, C, Real.sqrt_pos.mpr hA_pos, ?_⟩
  intro ι _ _ x hh_le y
  set h := Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ
  have hh_pos : 0 < h := Metric.fillDistance_pos_of_hasInteriorConeCondition hcone hbdd ⟨y.1, y.2⟩
    (fun j ↦ (x j).1)
  obtain ⟨ξ, hξ, hK_sub, u, hrepro, hl1, hsupp_K⟩ :=
    hrepro_cone hcone hbdd (fun j ↦ (x j).1) hh_le y.1 y.2
  let K := Metric.euclideanCone y.1 ξ θ (rScale * h)
  have hK_sub_Ψ : K ⊆ Ψ := hK_sub.trans Set.inter_subset_left
  have hK_sub_ball : K ⊆ Metric.ball y.1 (C₂ * h) := hK_sub.trans Set.inter_subset_right
  have hK_conv : Convex ℝ K := Metric.convex_euclideanCone y.1 ξ hcone.2.1 (rScale * h)
  have hK_int : (interior K).Nonempty :=
    Metric.nonempty_interior_euclideanCone y.1 (mul_pos hrScale hh_pos) hcone.2.1 hξ
  have hy_K : y.1 ∈ K := Metric.self_mem_euclideanCone y.1 ξ θ (mul_pos hrScale hh_pos).le
  have hκ_Ψ : ContDiffOn ℝ m (Function.uncurry κ) (Ψ ×ˢ Ψ) :=
    hκ_smooth.mono (Set.prod_mono subset_closure subset_closure)
  have hκ_sec : ∀ v ∈ K, ContDiffOn ℝ m (κ v) Ψ := fun v hv ↦
    hκ_Ψ.comp ((contDiff_const.prodMk contDiff_id).contDiffOn) fun w hw ↦ ⟨hK_sub_Ψ hv, hw⟩
  have hbdd_deriv := fun β ↦ bddAbove_multiDerivWithin_secondArg_of_isBounded_interiorCone
    hbdd hcone (Set.inter_subset_left : Ψ ∩ Metric.ball y.1 (C₂ * h) ⊆ Ψ) β hκ_smooth
  have hsq := powerFunction_sq_le_of_cone hm hK_sub_Ψ hK_conv hK_int
    (uniqueDiffOn_of_hasInteriorConeCondition hcone) hκ_eq x y hy_K (by linarith)
    (mul_pos hC₂ hh_pos) hrepro hl1 hsupp_K hK_sub_ball hκ_sec hbdd_deriv
  set Mκ := secondArgDerivMax m Ψ (Ψ ∩ Metric.ball y.1 (C₂ * h)) κ
  have hMκ_nonneg : 0 ≤ Mκ := secondArgDerivMax_nonneg _ _ _ _
  have hrpow_sq : (h ^ ((m : ℝ) / 2)) ^ 2 = h ^ m := by
    rw [← Real.rpow_natCast (h ^ ((m : ℝ) / 2)) 2, ← Real.rpow_mul hh_pos.le]
    push_cast; rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  have hrhs_eq : C₁ * (1 + C₁) * (((Real.sqrt d) ^ m / (m.factorial : ℝ)) * (C₂ * h) ^ m * Mκ) =
      (C * h ^ ((m : ℝ) / 2) * Real.sqrt Mκ) ^ 2 := by
    calc C₁ * (1 + C₁) * (((Real.sqrt d) ^ m / (m.factorial : ℝ)) * (C₂ * h) ^ m * Mκ)
        = A * h ^ m * Mκ := by dsimp [A]; rw [mul_pow]; ring
      _ = C ^ 2 * (h ^ ((m : ℝ) / 2)) ^ 2 * (Real.sqrt Mκ) ^ 2 := by
          rw [Real.sq_sqrt hA_pos.le, hrpow_sq, Real.sq_sqrt hMκ_nonneg]
      _ = (C * h ^ ((m : ℝ) / 2) * Real.sqrt Mκ) ^ 2 := by ring
  exact (sq_le_sq₀ (RKHS.powerFunction_nonneg x y) (by positivity)).mp (hsq.trans_eq hrhs_eq)

/-- Even-order $C^{2\gamma}$ power-function fill-distance bound on bounded interior-cone domains `Ψ`
when `κ` is $C^{2\gamma}$ on `closure Ψ ×ˢ closure Ψ`. -/
theorem exists_powerFunction_le_fillDistance_pow_of_isBounded_interiorCone {d γ : ℕ}
    [NeZero d] (hγ : 1 ≤ γ) {R θ : ℝ} {Ψ : Set (EuclideanSpace ℝ (Fin d))}
    (hbdd : Bornology.IsBounded Ψ) (hcone : Metric.HasInteriorConeCondition R θ Ψ)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ψ ℝ]
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hκ_eq : ∀ a b : Ψ, RKHS.kernel H a b 1 = κ a.1 b.1)
    (hκ_smooth : ContDiffOn ℝ (2 * γ : ℕ) (Function.uncurry κ) (closure Ψ ×ˢ closure Ψ)) :
    ∃ h₀ > 0, ∃ C₂ > 0, ∃ C > 0, ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → Ψ),
      Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ ≤ h₀ → ∀ y : Ψ,
        RKHS.powerFunction H x y ≤
          C * (Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ) ^ γ *
            Real.sqrt (secondArgDerivMax (2 * γ) Ψ (Ψ ∩ Metric.ball y.1
              (C₂ * Metric.fillDistance (Set.range fun j ↦ (x j).1) Ψ)) κ) := by
  obtain ⟨h₀, hh₀, C₂, hC₂, C, hC, hpow⟩ :=
    exists_powerFunction_le_fillDistance_rpow_of_isBounded_interiorCone (by omega : 1 ≤ 2 * γ)
      hbdd hcone hκ_eq hκ_smooth
  refine ⟨h₀, hh₀, C₂, hC₂, C, hC, fun {ι} _ _ x hh y ↦ (hpow x hh y).trans_eq ?_⟩
  rw [show ((2 * γ : ℕ) : ℝ) / 2 = (γ : ℝ) by push_cast; ring, Real.rpow_natCast]

end Papers.arxiv_2509_07806
end
