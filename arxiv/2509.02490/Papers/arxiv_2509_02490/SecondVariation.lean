module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arian L. von Blanckenburg, Domenico
   Giulini, Philip K. Schwartz, "The trace-free Einstein tensor is not variational for the
   metric as field variable", arXiv:2509.02490 (v2), https://arxiv.org/abs/2509.02490v2, DOI:
   https://doi.org/10.1088/1361-6382/ae4709. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_02490.JetCalculus

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Fundamental Lemma and Second-Variation Symmetry

Proves the fundamental lemma of the calculus of variations on an open subset of a
finite-dimensional real normed space and the Clairaut symmetry of the second variation along
a scaling ray.

## Main declarations

* `fundamental_lemma_variational`: vanishing against all smooth compactly supported variations on
  `Ω` implies pointwise vanishing on `Ω`.
* `secondVariation_symm`: formal self-adjointness of the linearization `P.linearize` for any
  operator `P` locally variational along a scaling ray.

## Source correspondence

* `arXiv:2509.02490v2`, `trace-free_Einstein_not_variational.tex`, lines 300--306 (second-variation
  symmetry ingredient in Hohmann--Pfeifer--Voicu 2021, Theorem 1).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_02490

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace

noncomputable section

section SecondVariation

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Fundamental lemma of the calculus of variations on an open subset `Ω` of a finite-dimensional
real normed space `E` with respect to an open-positive, locally finite Borel measure. -/
theorem fundamental_lemma_variational [FiniteDimensional ℝ E] [BorelSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] {Ω : Set E} (hΩ : IsOpen Ω) {F : E → V}
    (hF : ContinuousOn F Ω)
    (hvan : ∀ η : E → V, IsCompactSupportVariation Ω η → ∫ x in Ω, ⟪F x, η x⟫_ℝ = 0) :
    ∀ x ∈ Ω, F x = 0 := by
  intro x₀ hx₀; by_contra hne
  have hinner_pos : 0 < ⟪F x₀, F x₀⟫_ℝ := real_inner_self_pos.mpr hne
  have hnhds : {x ∈ Ω | 0 < ⟪F x, F x₀⟫_ℝ} ∈ 𝓝 x₀ := by
    have hmem := ((hF x₀ hx₀).inner (𝕜 := ℝ) continuousWithinAt_const).preimage_mem_nhdsWithin
      (isOpen_Ioi.mem_nhds hinner_pos)
    rw [nhdsWithin_eq_nhds.mpr (hΩ.mem_nhds hx₀)] at hmem
    exact Filter.inter_mem (hΩ.mem_nhds hx₀) hmem
  obtain ⟨φ, hφ_supp, hφ_comp, hφ_cd, hφ_range, hφ_one⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) hnhds
  let η : E → V := fun x ↦ φ x • F x₀
  have hη_var : IsCompactSupportVariation Ω η := isCompactSupportVariation_iff.mpr
    ⟨hφ_cd.smul_const _, hφ_comp.smul_right,
      (tsupport_smul_subset_left φ (fun _ : E ↦ F x₀)).trans (hφ_supp.trans fun _ hx ↦ hx.1)⟩
  let g : E → ℝ := fun x ↦ φ x * ⟪F x, F x₀⟫_ℝ
  have hg_int : IntegrableOn g Ω := ((integrableOn_iff_integrable_of_support_subset fun x hx ↦
    subset_tsupport φ (Function.mem_support.mpr fun h0 ↦ by simp [h0] at hx)).mp
    ((hφ_cd.continuous.continuousOn.mul ((hF.mono (hφ_supp.trans fun _ hx ↦ hx.1)).inner
      continuousOn_const)).integrableOn_compact hφ_comp)).integrableOn
  have hg_zero : ∫ x in Ω, g x = 0 := (setIntegral_congr_fun hΩ.measurableSet fun x _ ↦ by
    simp [g, η, real_inner_smul_right]).symm.trans (hvan η hη_var)
  have h_pos_int : 0 < ∫ x in Ω, g x := (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hΩ.measurableSet fun x _ ↦ by
      by_cases hxt : x ∈ tsupport φ
      · exact mul_nonneg (hφ_range (mem_range_self x)).1 (hφ_supp hxt).2.le
      · simp [g, image_eq_zero_of_notMem_tsupport hxt]) hg_int).2
    ((((hφ_cd.continuous.continuousOn.mul (hF.inner continuousOn_const)).isOpen_inter_preimage
      hΩ isOpen_Ioi).measure_pos volume ⟨x₀, hx₀, by simpa [g, hφ_one] using hinner_pos⟩).trans_le
      (measure_mono fun x hx ↦ ⟨Function.mem_support.mpr hx.2.ne', hx.1⟩))
  linarith

private lemma second_variation_action_smooth_ball [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : Set V} (hW : IsOpen W) {k : ℕ} (L : LocalLagrangian E V Ω W k) {y ξ ζ : E → V}
    (hy : ContDiffOn ℝ ∞ y Ω) (hξ : IsCompactSupportVariation Ω ξ)
    (hζ : IsCompactSupportVariation Ω ζ) (hyW : ∀ x ∈ Ω, y x ∈ W) :
    ∃ r > 0, let K : Set E := tsupport ξ ∪ tsupport ζ
      (∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r, ∀ x ∈ Ω, y x + p.1 • ξ x + p.2 • ζ x ∈ W) ∧
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ∫ x in K,
        (L.eval (fun z ↦ y z + p.1 • ξ z + p.2 • ζ z) x - L.eval y x))
        (Metric.ball ((0 : ℝ), (0 : ℝ)) r) := by
  let K : Set E := tsupport ξ ∪ tsupport ζ
  have hK_comp : IsCompact K := hξ.hasCompactSupport.union hζ.hasCompactSupport
  have hK_sub : K ⊆ Ω := union_subset hξ.tsupport_subset hζ.tsupport_subset
  have hG_cont : ContinuousOn (fun q : (ℝ × ℝ) × E ↦ y q.2 + q.1.1 • ξ q.2 + q.1.2 • ζ q.2)
      (univ ×ˢ Ω) := ((hy.continuousOn.comp continuousOn_snd mapsTo_snd_prod).add
    ((continuous_fst.comp continuous_fst).continuousOn.smul
      (hξ.contDiff.continuous.comp continuous_snd).continuousOn)).add
    ((continuous_snd.comp continuous_fst).continuousOn.smul
      (hζ.contDiff.continuous.comp continuous_snd).continuousOn)
  obtain ⟨U, _, hu_open, _, h0U, hK_U, hU_sub⟩ := generalized_tube_lemma
    (s := {((0 : ℝ), (0 : ℝ))}) isCompact_singleton hK_comp
    (hG_cont.isOpen_inter_preimage (isOpen_univ.prod hΩ) hW) (by
      rintro ⟨p, x⟩ ⟨hp, hx⟩; rw [mem_singleton_iff] at hp; subst hp
      exact ⟨⟨trivial, hK_sub hx⟩, by simpa using hyW x (hK_sub hx)⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hu_open (0, 0) (h0U (mem_singleton (0, 0)))
  refine ⟨r, hr, fun p hp x hx ↦ ?_, ?_⟩
  · by_cases hxK : x ∈ K
    · exact (@hU_sub (p, x) ⟨hball hp, hK_U hxK⟩).2
    · simpa [image_eq_zero_of_notMem_tsupport fun h ↦ hxK (Or.inl h),
        image_eq_zero_of_notMem_tsupport fun h ↦ hxK (Or.inr h)] using hyW x hx
  · have hjp_ξ :=
      contDiffOn_univ.mp (contDiffOn_jetProlong_infty isOpen_univ (k := k) hξ.contDiff.contDiffOn)
    have hjp_ζ :=
      contDiffOn_univ.mp (contDiffOn_jetProlong_infty isOpen_univ (k := k) hζ.contDiff.contDiffOn)
    let J : (ℝ × ℝ) × E → E × JetFiber E V k := fun q ↦
      (q.2, jetProlong E V k y q.2 + q.1.1 • jetProlong E V k ξ q.2 +
        q.1.2 • jetProlong E V k ζ q.2)
    have hJ_cd : ContDiffOn ℝ ∞ J (Metric.ball (0, 0) r ×ˢ Ω) :=
      contDiffOn_snd.prodMk ((((contDiffOn_jetProlong_infty hΩ hy).comp contDiffOn_snd
        mapsTo_snd_prod).add ((contDiff_fst.comp contDiff_fst).contDiffOn.smul
        (hjp_ξ.comp contDiff_snd).contDiffOn)).add
        ((contDiff_snd.comp contDiff_fst).contDiffOn.smul (hjp_ζ.comp contDiff_snd).contDiffOn))
    let G : (ℝ × ℝ) → E → ℝ := fun p x ↦ L.toFun (J (p, x)) - L.eval y x
    have hG_cd : ContDiffOn ℝ ∞ G.uncurry (Metric.ball (0, 0) r ×ˢ K) :=
      (L.contDiffOn.comp (hJ_cd.mono (prod_mono_right hK_sub)) (by
        rintro ⟨p, x⟩ ⟨hp, hx⟩; refine ⟨hK_sub hx, ?_⟩
        simp only [J, mem_jetDomain_iff, map_add, map_smul, jetZeroProj_jetProlong]
        exact (@hU_sub (p, x) ⟨hball hp, hK_U hx⟩).2)).sub
      (((L.contDiffOn_eval hΩ (isSmoothFieldOn_iff.mpr ⟨hy, hyW⟩)).comp
        contDiffOn_snd mapsTo_snd_prod).mono (prod_mono_right hK_sub))
    refine (hG_cd.parametric_integral Metric.isOpen_ball hK_comp Subset.rfl
      hK_comp.measure_ne_top).congr fun p _ ↦
        setIntegral_congr_fun hK_comp.measurableSet fun x hx ↦ ?_
    have hyx : ContDiffAt ℝ k y x := (hy.contDiffAt (hΩ.mem_nhds (hK_sub hx))).of_le (by simp)
    have hξx : ContDiffAt ℝ k ξ x := hξ.contDiff.contDiffAt.of_le (by simp)
    have hζx : ContDiffAt ℝ k ζ x := hζ.contDiff.contDiffAt.of_le (by simp)
    simp only [G, LocalLagrangian.eval_apply, J,
      jetProlong_add (hyx.add (hξx.const_smul p.1)) (hζx.const_smul p.2),
      jetProlong_add hyx (hξx.const_smul p.1),
      jetProlong_const_smul_fun p.1 hξx, jetProlong_const_smul_fun p.2 hζx]

private lemma second_variation_partial_deriv [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : Set V} (hW : IsOpen W) {m : ℕ} (P : LocalDiffOp E V Ω W m) {y ξ ζ : E → V}
    (hy : ContDiffOn ℝ ∞ y Ω) (hyW : ∀ x ∈ Ω, y x ∈ W) {r : ℝ} (hr : 0 < r)
    (hballW : ∀ s ∈ Metric.ball (0 : ℝ) r, ∀ x ∈ Ω, y x + s • ξ x ∈ W)
    (hξ : IsCompactSupportVariation Ω ξ) (hζ : IsCompactSupportVariation Ω ζ) :
    HasDerivAt (fun s : ℝ ↦ ∫ x in Ω, ⟪P.eval (fun z ↦ y z + s • ξ z) x, ζ x⟫_ℝ)
      (∫ x in Ω, ⟪P.linearize y ξ x, ζ x⟫_ℝ) 0 := by
  let F : ℝ → E → ℝ := fun s x ↦ ⟪P.eval (fun z ↦ y z + s • ξ z) x, ζ x⟫_ℝ
  have hjp_ξ :=
    contDiffOn_univ.mp (contDiffOn_jetProlong_infty isOpen_univ (k := m) hξ.contDiff.contDiffOn)
  let J : ℝ × E → E × JetFiber E V m := fun p ↦
    (p.2, jetProlong E V m y p.2 + p.1 • jetProlong E V m ξ p.2)
  have hJ_cd : ContDiffOn ℝ ∞ J (Metric.ball (0 : ℝ) r ×ˢ Ω) := contDiffOn_snd.prodMk
    (((contDiffOn_jetProlong_infty hΩ hy).comp contDiffOn_snd mapsTo_snd_prod).add
      (contDiffOn_fst.smul (hjp_ξ.comp contDiff_snd).contDiffOn))
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (Metric.ball (0 : ℝ) r ×ˢ tsupport ζ) := by
    refine (((P.contDiffOn.comp (hJ_cd.mono (prod_mono_right hζ.tsupport_subset)) (by
      rintro ⟨s, x⟩ ⟨hs, hx⟩; refine ⟨hζ.tsupport_subset hx, ?_⟩
      simp only [J, mem_jetDomain_iff, map_add, map_smul, jetZeroProj_jetProlong]
      exact hballW s hs x (hζ.tsupport_subset hx))).inner ℝ
      (hζ.contDiff.comp contDiff_snd).contDiffOn).of_le (by simp)).congr fun p hp ↦ ?_
    simp only [Function.uncurry, Function.comp_apply, F, LocalDiffOp.eval_apply, J,
      jetProlong_add ((hy.contDiffAt (hΩ.mem_nhds (hζ.tsupport_subset hp.2))).of_le (by simp))
        (hξ.contDiff.contDiffAt.of_le (m := m) (by simp) |>.const_smul p.1),
      jetProlong_const_smul_fun p.1 (hξ.contDiff.contDiffAt.of_le (by simp))]
  have h_deriv := (hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (Metric.ball_mem_nhds (0 : ℝ) hr) hζ.hasCompactSupport hζ.hasCompactSupport.measure_ne_top
    Subset.rfl hF_cd).hasDerivAt
  have hext (G : E → V) : ∫ x in Ω, ⟪G x, ζ x⟫_ℝ = ∫ x in tsupport ζ, ⟪G x, ζ x⟫_ℝ :=
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hζ.tsupport_subset fun x hx ↦
      by simp [image_eq_zero_of_notMem_tsupport hx.2]
  rw [hext _]
  refine (h_deriv.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ hext _)
  have hint_fd : IntegrableOn (fun x ↦ fderiv ℝ (fun y' ↦ F y' x) 0) (tsupport ζ) :=
    (((hF_cd.fderiv_left Metric.isOpen_ball (n := 0)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨Metric.mem_ball_self hr, hx⟩)).integrableOn_compact
      hζ.hasCompactSupport).congr_fun
      (fun _ _ ↦ rfl) hζ.hasCompactSupport.measurableSet
  rw [ContinuousLinearMap.integral_apply hint_fd]
  refine setIntegral_congr_fun hζ.hasCompactSupport.measurableSet fun x hx ↦ ?_
  have hd_eval := P.hasDerivAt_eval_add_smul hΩ hW (hζ.tsupport_subset hx)
    ((hy.contDiffAt (hΩ.mem_nhds (hζ.tsupport_subset hx))).of_le (by simp))
    (hξ.contDiff.contDiffAt.of_le (by simp)) (ε₀ := 0)
    (by simpa using hyW x (hζ.tsupport_subset hx))
  rw [(show HasDerivAt (fun s ↦ F s x) ⟪P.linearize y ξ x, ζ x⟫_ℝ 0 by
    simpa [F] using hd_eval.inner ℝ (hasDerivAt_const (0 : ℝ) (ζ x))).hasFDerivAt.fderiv]; simp

/-- Symmetry of the second variation (Clairaut symmetry): if `P` is locally variational along a
scaling ray `a` of `y₀`, then the linearization `P.linearize (fun z ↦ u • y₀ z)` is formally
self-adjoint against smooth compactly supported variations `ξ, ζ` inside `Ω`. -/
theorem secondVariation_symm [OpensMeasurableSpace E]
    [IsFiniteMeasureOnCompacts (volume : Measure E)] {Ω : Set E} (hΩ : IsOpen Ω)
    {W : Set V} (hW : IsOpen W) {m : ℕ} (a : ScalingRay) (P : LocalDiffOp E V Ω W m) {y₀ : E → V}
    (hy₀ : ContDiffOn ℝ ∞ y₀ Ω) (hP : IsLocallyVariationalAlongRay Ω W a P y₀) {u : ℝ}
    (hu : u ∈ a.interval) (huW : ∀ x ∈ Ω, u • y₀ x ∈ W)
    {ξ ζ : E → V} (hξ : IsCompactSupportVariation Ω ξ) (hζ : IsCompactSupportVariation Ω ζ) :
    ∫ x in Ω, ⟪P.linearize (fun z ↦ u • y₀ z) ξ x, ζ x⟫_ℝ =
      ∫ x in Ω, ⟪P.linearize (fun z ↦ u • y₀ z) ζ x, ξ x⟫_ℝ := by
  obtain ⟨k, L, hL⟩ := (isLocallyVariationalAlongRay_def Ω W a P y₀).mp hP
  let K : Set E := tsupport ξ ∪ tsupport ζ
  have hK_comp : IsCompact K := hξ.hasCompactSupport.union hζ.hasCompactSupport
  have hK_sub : K ⊆ Ω := union_subset hξ.tsupport_subset hζ.tsupport_subset
  let y : E → V := fun z ↦ u • y₀ z; have hy_cd : ContDiffOn ℝ ∞ y Ω := hy₀.const_smul u
  obtain ⟨r, hr, hW_ball, hΦ_cd⟩ := second_variation_action_smooth_ball hΩ hW L hy_cd hξ hζ huW
  let Φ : ℝ × ℝ → ℝ := fun p ↦
    ∫ x in K, (L.eval (fun z ↦ y z + p.1 • ξ z + p.2 • ζ z) x - L.eval y x)
  have hdiff_int {y₁ y₂ : E → V} (hy₁ : IsSmoothFieldOn Ω W y₁) (hy₂ : IsSmoothFieldOn Ω W y₂) :
      IntegrableOn (fun x ↦ L.eval y₁ x - L.eval y₂ x) K :=
    (((L.contDiffOn_eval hΩ hy₁).sub (L.contDiffOn_eval hΩ hy₂)).mono
      hK_sub).continuousOn.integrableOn_compact hK_comp
  have hΦ_dir (ξ₁ ξ₂ : E → V) (hξ₁ : IsCompactSupportVariation Ω ξ₁)
      (hξ₂ : IsCompactSupportVariation Ω ξ₂) (hK₁₂ : tsupport ξ₁ ∪ tsupport ξ₂ ⊆ K)
      (s : ℝ) (hW_s : ∀ x ∈ Ω, y x + s • ξ₁ x ∈ W)
      (hW_st : ∀ t ∈ Metric.ball (0 : ℝ) r, ∀ x ∈ Ω, y x + s • ξ₁ x + t • ξ₂ x ∈ W) :
      HasDerivAt
        (fun t : ℝ ↦ ∫ x in K, (L.eval (fun z ↦ y z + s • ξ₁ z + t • ξ₂ z) x - L.eval y x))
        (∫ x in Ω, ⟪P.eval (fun z ↦ y z + s • ξ₁ z) x, ξ₂ x⟫_ℝ) 0 := by
    refine ((hL u (fun z ↦ s • ξ₁ z) ξ₂ hu (hξ₁.smul s) hW_s hξ₂).add_const
      (∫ x in K, (L.eval (fun z ↦ y z + s • ξ₁ z) x - L.eval y x))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr) fun t ht ↦ ?_)
    have h_sdiff : ∀ x ∈ Ω \ K,
        L.eval (fun z ↦ y z + s • ξ₁ z + t • ξ₂ z) x - L.eval (fun z ↦ y z + s • ξ₁ z) x = 0 :=
      fun x hx ↦ by
        have heq : (fun z ↦ y z + s • ξ₁ z + t • ξ₂ z) =ᶠ[𝓝 x] fun z ↦ y z + s • ξ₁ z := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp fun h ↦
            hx.2 (hK₁₂ (Or.inr h))] with z hz; simp [hz]
        simp [LocalLagrangian.eval_apply, jetProlong_congr_of_eventuallyEq (k := k) heq]
    dsimp only
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.measurableSet hK_sub h_sdiff,
      ← integral_add (hdiff_int
          (isSmoothFieldOn_iff.mpr ⟨(hy_cd.add (hξ₁.contDiff.contDiffOn.const_smul s)).add
            (hξ₂.contDiff.contDiffOn.const_smul t), hW_st t ht⟩)
          (isSmoothFieldOn_iff.mpr ⟨hy_cd.add (hξ₁.contDiff.contDiffOn.const_smul s), hW_s⟩))
        (hdiff_int
          (isSmoothFieldOn_iff.mpr ⟨hy_cd.add (hξ₁.contDiff.contDiffOn.const_smul s), hW_s⟩)
          (isSmoothFieldOn_iff.mpr ⟨hy_cd, huW⟩))]
    exact setIntegral_congr_fun hK_comp.measurableSet fun x _ ↦ by simp only [sub_add_sub_cancel]
  have hΦ_d1 (s : ℝ) (hs : |s| < r) :
      HasDerivAt (fun t : ℝ ↦ Φ (s, t)) (∫ x in Ω, ⟪P.eval (fun z ↦ y z + s • ξ z) x, ζ x⟫_ℝ) 0 :=
    hΦ_dir ξ ζ hξ hζ Subset.rfl s
      (fun x hx ↦ by
        simpa using hW_ball (s, 0) (by simpa [Metric.mem_ball, Prod.dist_eq] using hs) x hx)
      (fun t ht x hx ↦ hW_ball (s, t) (by simpa [Metric.mem_ball, Prod.dist_eq] using
        ⟨hs, by simpa [Metric.mem_ball, Real.dist_eq] using ht⟩) x hx)
  have hΦ_d2 (t : ℝ) (ht : |t| < r) :
      HasDerivAt (fun s : ℝ ↦ Φ (s, t)) (∫ x in Ω, ⟪P.eval (fun z ↦ y z + t • ζ z) x, ξ x⟫_ℝ) 0 :=
    (hΦ_dir ζ ξ hζ hξ (union_comm (tsupport ζ) (tsupport ξ) ▸ Subset.rfl) t
      (fun x hx ↦ by
        simpa using hW_ball (0, t) (by simpa [Metric.mem_ball, Prod.dist_eq] using ht) x hx)
      (fun s hs x hx ↦ by
        simpa [add_right_comm] using hW_ball (s, t)
          (by simpa [Metric.mem_ball, Prod.dist_eq] using
            ⟨by simpa [Metric.mem_ball, Real.dist_eq] using hs, ht⟩) x hx)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦
        setIntegral_congr_fun hK_comp.measurableSet fun _ _ ↦ by congr 2; ext; abel)
  have hΦ_diff {q : ℝ × ℝ} (hq : q ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r) :
      HasFDerivAt Φ (fderiv ℝ Φ q) q :=
    ((hΦ_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hf_snd_fderiv : HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (0, 0)) (0, 0) :=
    ((hΦ_cd.contDiffAt (Metric.ball_mem_nhds (0, 0) hr)).fderiv_right (m := ∞)
      (by simp) |>.differentiableAt (by simp)).hasFDerivAt
  have h_axis (u v : ℝ × ℝ) {g : ℝ → ℝ}
      (hu_ball : ∀ s ∈ Metric.ball (0 : ℝ) r, s • u ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) r)
      (hg_d : ∀ s, |s| < r → HasDerivAt (fun t : ℝ ↦ Φ (s • u + t • v)) (g s) 0) :
      HasDerivAt g (fderiv ℝ (fderiv ℝ Φ) (0, 0) u v) 0 := by
    have hg_eq : ∀ s ∈ Metric.ball (0 : ℝ) r, fderiv ℝ Φ (s • u) v = g s := fun s hs ↦ by
      have hd_tv : HasDerivAt (fun t : ℝ ↦ s • u + t • v) v 0 := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (s • u)
      have hΦ_at : HasFDerivAt Φ (fderiv ℝ Φ (s • u)) (s • u + (0 : ℝ) • v) := by
        simpa [zero_smul, add_zero] using hΦ_diff (hu_ball s hs)
      exact (show HasDerivAt (fun t : ℝ ↦ Φ (s • u + t • v)) (fderiv ℝ Φ (s • u) v) 0 by
        simpa only [Function.comp_def] using hΦ_at.comp_hasDerivAt (0 : ℝ) hd_tv).unique
        (hg_d s (by simpa [Real.dist_eq] using hs))
    have hd_su : HasDerivAt (fun s : ℝ ↦ s • u) u 0 := by
      simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const u
    have hd_fd : HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ (s • u))
        (fderiv ℝ (fderiv ℝ Φ) (0, 0) u) 0 := by
      simpa only [Function.comp_def] using
        (show HasFDerivAt (fderiv ℝ Φ) (fderiv ℝ (fderiv ℝ Φ) (0, 0)) ((0 : ℝ) • u) by
          rw [zero_smul]; exact hf_snd_fderiv).comp_hasDerivAt (0 : ℝ) hd_su
    exact (show HasDerivAt (fun s : ℝ ↦ fderiv ℝ Φ (s • u) v)
        (fderiv ℝ (fderiv ℝ Φ) (0, 0) u v) 0 by
      simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using
        (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          hd_fd).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hr) fun s hs ↦ (hg_eq s hs).symm)
  calc
    ∫ x in Ω, ⟪P.linearize y ξ x, ζ x⟫_ℝ = fderiv ℝ (fderiv ℝ Φ) (0, 0) (1, 0) (0, 1) :=
      (second_variation_partial_deriv hΩ hW P hy_cd huW hr (fun s hs x hx ↦ by
        simpa using hW_ball (s, 0) (by simpa [Metric.mem_ball, Prod.dist_eq] using hs) x hx)
        hξ hζ).unique (h_axis (1, 0) (0, 1)
          (fun s hs ↦ by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hs)
          (fun s hs ↦ by simpa [Prod.smul_mk, smul_eq_mul] using hΦ_d1 s hs))
    _ = fderiv ℝ (fderiv ℝ Φ) (0, 0) (0, 1) (1, 0) :=
      second_derivative_symmetric_of_eventually
        (Filter.eventually_of_mem (Metric.ball_mem_nhds (0, 0) hr) fun _ hq ↦ hΦ_diff hq)
        hf_snd_fderiv (1, 0) (0, 1)
    _ = ∫ x in Ω, ⟪P.linearize y ζ x, ξ x⟫_ℝ :=
      ((second_variation_partial_deriv hΩ hW P hy_cd huW hr (fun t ht x hx ↦ by
        simpa using hW_ball (0, t) (by simpa [Metric.mem_ball, Prod.dist_eq] using ht) x hx)
        hζ hξ).unique (h_axis (0, 1) (1, 0)
          (fun t ht ↦ by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using ht)
          (fun t ht ↦ by simpa [Prod.smul_mk, smul_eq_mul] using hΦ_d2 t ht))).symm

end SecondVariation

end

end Papers.arxiv_2509_02490
