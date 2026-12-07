module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Barthwal, Christian Rohde, "A
   hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant",
   arXiv:2502.17205, https://arxiv.org/abs/2502.17205, DOI: https://doi.org/10.1137/25m1736992.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2502_17205.ThinFilmProfiles

/-!
# Two-Layer Thin Film Depth-Integrated Kinematic Evolution

Formalization of the Leibniz-rule derivation of the depth-integrated kinematic thickness evolution
equations in Section 2 (`sec:2`, `main.tex:774–781`) of Rahul Barthwal and Christian Rohde, *A
hyperbolic model for two-layer thin film flow with a perfectly soluble anti-surfactant*
(`arXiv:2502.17205v2`, DOI `10.1137/25m1736992`), proved under standard Lean axioms.

## Main results

* `kinematic_evolution_lower`, `kinematic_evolution_upper`,
  `kinematic_evolution_nonvacuous_witness`: depth-integrated fourth-order kinematic evolution
  equations (`eq: 2.24main`, `eq: 2.24second`) via the Leibniz integral rule and incompressibility.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17205

/-! ### Depth-integrated kinematic evolution via the Leibniz rule -/

private lemma integral_add_eq_zero {a b : ℝ} {u dw : ℝ → ℝ}
    (hint : IntervalIntegrable dw MeasureTheory.volume a b)
    (hincomp : ∀ z ∈ Set.uIcc a b, u z + dw z = 0) :
    (∫ z in a..b, u z) + (∫ z in a..b, dw z) = 0 := by
  have hint_u : IntervalIntegrable u MeasureTheory.volume a b :=
    hint.neg.congr (fun z hz ↦ by
      have h0 := hincomp z (Set.uIoc_subset_uIcc hz)
      simp only [Pi.neg_apply]
      linarith)
  rw [← intervalIntegral.integral_add hint_u hint, intervalIntegral.integral_congr hincomp,
    intervalIntegral.integral_const]
  simp

private lemma hasDerivAt_integral_upper_endpoint
    {b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x₀ b' : ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : IsOpen V) (hb₀ : b x₀ ∈ V)
    (hb : HasDerivAt b b' x₀) (hu : ContinuousOn (Function.uncurry u) (U ×ˢ V)) :
    HasDerivAt (fun x ↦ ∫ z in b x₀..b x, u x z) (u x₀ (b x₀) * b') x₀ := by
  have h_littleO : Asymptotics.IsLittleO (nhds x₀)
      (fun x ↦ (∫ z in b x₀..b x, u x z) - u x₀ (b x₀) * (b x - b x₀))
      (fun x ↦ x - x₀) := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let C : ℝ := |b'| + 1
    have hC : 0 < C := by positivity
    let ε' : ℝ := ε / C
    have hε' : 0 < ε' := div_pos hε hC
    have hcontAt : ContinuousAt (Function.uncurry u) (x₀, b x₀) :=
      hu.continuousAt ((hU.prod hV).mem_nhds ⟨hx₀, hb₀⟩)
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.continuousAt_iff.mp hcontAt ε' hε'
    obtain ⟨δU, hδU, hsubU⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    obtain ⟨δV, hδV, hsubV⟩ := Metric.isOpen_iff.mp hV (b x₀) hb₀
    have hbigO : ∀ᶠ x in nhds x₀, ‖b x - b x₀‖ ≤ C * ‖x - x₀‖ := by
      have h1 := (Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hb)) zero_lt_one
      filter_upwards [h1] with x hx
      calc ‖b x - b x₀‖
          = ‖(b x - b x₀ - (x - x₀) • b') + (x - x₀) • b'‖ := by ring_nf
        _ ≤ ‖b x - b x₀ - (x - x₀) • b'‖ + ‖(x - x₀) • b'‖ := norm_add_le _ _
        _ ≤ 1 * ‖x - x₀‖ + ‖x - x₀‖ * ‖b'‖ := by
            rw [norm_smul, mul_comm ‖x - x₀‖]
            exact add_le_add hx le_rfl
        _ = C * ‖x - x₀‖ := by simp only [C, Real.norm_eq_abs]; ring
    have hnhds : ∀ᶠ x in nhds x₀, dist x x₀ < min δ₁ δU :=
      Metric.ball_mem_nhds x₀ (lt_min hδ₁ hδU)
    have hb_nhds : ∀ᶠ x in nhds x₀, dist (b x) (b x₀) < min δ₁ δV :=
      hb.continuousAt (Metric.ball_mem_nhds (b x₀) (lt_min hδ₁ hδV))
    filter_upwards [hnhds, hb_nhds, hbigO] with x hx hb_x hx_lip
    have hxU : x ∈ U := hsubU (lt_of_lt_of_le hx (min_le_right _ _))
    have hz_dist_le : ∀ z ∈ Set.uIcc (b x₀) (b x), dist z (b x₀) ≤ dist (b x) (b x₀) := by
      intro z hz
      rw [Real.dist_eq, Real.dist_eq]
      rw [Set.mem_uIcc] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_le] <;> constructor <;>
        linarith [abs_nonneg (b x - b x₀), le_abs_self (b x - b x₀), neg_le_abs (b x - b x₀)]
    have hsub_uIcc_V : Set.uIcc (b x₀) (b x) ⊆ V := fun z hz ↦
      hsubV (lt_of_le_of_lt (hz_dist_le z hz) (lt_of_lt_of_le hb_x (min_le_right _ _)))
    have hu_int : IntervalIntegrable (u x) MeasureTheory.volume (b x₀) (b x) :=
      (hu.comp (continuousOn_const.prodMk continuousOn_id)
        (fun z hz ↦ ⟨hxU, hsub_uIcc_V hz⟩)).intervalIntegrable
    have hbound : ∀ z ∈ Set.uIcc (b x₀) (b x), ‖u x z - u x₀ (b x₀)‖ ≤ ε' := by
      intro z hz
      have hdist_prod : dist (x, z) (x₀, b x₀) < δ₁ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨lt_of_lt_of_le hx (min_le_left _ _),
          lt_of_le_of_lt (hz_dist_le z hz) (lt_of_lt_of_le hb_x (min_le_left _ _))⟩
      exact (hball₁ hdist_prod).le
    have hdiff_eq : (∫ z in b x₀..b x, u x z) - u x₀ (b x₀) * (b x - b x₀) =
        ∫ z in b x₀..b x, (u x z - u x₀ (b x₀)) := by
      rw [intervalIntegral.integral_sub hu_int intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm (b x - b x₀)]
    rw [Real.norm_eq_abs, hdiff_eq, ← Real.norm_eq_abs]
    calc ‖∫ z in b x₀..b x, (u x z - u x₀ (b x₀))‖
        ≤ ε' * |b x - b x₀| :=
          intervalIntegral.norm_integral_le_of_norm_le_const
            fun z hz ↦ hbound z (Set.uIoc_subset_uIcc hz)
      _ = ε' * ‖b x - b x₀‖ := by rw [Real.norm_eq_abs]
      _ ≤ ε' * (C * ‖x - x₀‖) := mul_le_mul_of_nonneg_left hx_lip hε'.le
      _ = ε * ‖x - x₀‖ := by simp only [ε']; field_simp [hC.ne']
  have hlin : HasDerivAt (fun x ↦ u x₀ (b x₀) * (b x - b x₀)) (u x₀ (b x₀) * b') x₀ :=
    (hb.sub_const (b x₀)).const_mul (u x₀ (b x₀))
  have hzero : HasDerivAt
      (fun x ↦ (∫ z in b x₀..b x, u x z) - u x₀ (b x₀) * (b x - b x₀)) 0 x₀ := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [intervalIntegral.integral_same, sub_self, mul_zero, smul_zero, sub_zero]
      using h_littleO
  have hsum_fn : (fun x ↦ ∫ z in b x₀..b x, u x z) = fun x ↦
      ((∫ z in b x₀..b x, u x z) - u x₀ (b x₀) * (b x - b x₀)) +
        u x₀ (b x₀) * (b x - b x₀) :=
    funext fun x ↦ by ring
  rw [hsum_fn]
  simpa only [zero_add] using hzero.fun_add hlin

private lemma hasDerivAt_intervalIntegral_leibniz
    {a b : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {x₀ a' b' : ℝ} {U V : Set ℝ}
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : IsOpen V) (hsub : Set.uIcc (a x₀) (b x₀) ⊆ V)
    (ha : HasDerivAt a a' x₀) (hb : HasDerivAt b b' x₀)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (U ×ˢ V)) :
    HasDerivAt (fun x ↦ ∫ z in a x..b x, u x z)
      ((∫ z in a x₀..b x₀, deriv (fun y ↦ u y z) x₀) +
        u x₀ (b x₀) * b' - u x₀ (a x₀) * a') x₀ := by
  have hUV : IsOpen (U ×ˢ V) := hU.prod hV
  have ha₀ : a x₀ ∈ V := hsub Set.left_mem_uIcc
  have hb₀ : b x₀ ∈ V := hsub Set.right_mem_uIcc
  have hterm1 : HasDerivAt (fun x ↦ ∫ z in a x₀..b x₀, u x z)
      (∫ z in a x₀..b x₀, deriv (fun y ↦ u y z) x₀) x₀ := by
    have hu_sub : ContDiffOn ℝ 1 (Function.uncurry u) (U ×ˢ Set.uIcc (a x₀) (b x₀)) :=
      hu.mono (Set.prod_mono_right hsub)
    have hfderiv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
      (μ := MeasureTheory.volume) (hU.mem_nhds hx₀) hu_sub).hasDerivAt
    let L₀ : ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.id ℝ ℝ).prod 0
    have heq_fd : ∀ z ∈ Set.uIcc (a x₀) (b x₀),
        fderiv ℝ (fun y ↦ u y z) x₀ = (fderiv ℝ (Function.uncurry u) (x₀, z)).comp L₀ := by
      intro z hz
      have hdiff : DifferentiableAt ℝ (Function.uncurry u) (x₀, z) :=
        (hu.differentiableOn one_ne_zero (x₀, z) ⟨hx₀, hsub hz⟩).differentiableAt
          (hUV.mem_nhds ⟨hx₀, hsub hz⟩)
      have hinj : HasFDerivAt (fun y : ℝ ↦ (y, z)) L₀ x₀ :=
        (hasFDerivAt_id x₀).prodMk (hasFDerivAt_const z x₀)
      exact (hdiff.hasFDerivAt.comp x₀ hinj).fderiv
    have hcont_fd : ContinuousOn (fun z ↦ fderiv ℝ (fun y ↦ u y z) x₀)
        (Set.uIcc (a x₀) (b x₀)) := by
      have hbase : ContinuousOn (fun z ↦ (fderiv ℝ (Function.uncurry u) (x₀, z)).comp L₀)
          (Set.uIcc (a x₀) (b x₀)) :=
        ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip L₀).continuous.comp_continuousOn
          ((hu.continuousOn_fderiv_of_isOpen hUV le_rfl).comp
            (continuousOn_const.prodMk continuousOn_id) (fun z hz ↦ ⟨hx₀, hsub hz⟩))
      exact hbase.congr fun z hz ↦ heq_fd z hz
    have hint_fd : IntervalIntegrable (fun z ↦ fderiv ℝ (fun y ↦ u y z) x₀)
        MeasureTheory.volume (a x₀) (b x₀) := hcont_fd.intervalIntegrable
    have hcomm := (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_fd
    have happly : (∫ z in a x₀..b x₀, fderiv ℝ (fun y ↦ u y z) x₀) 1 =
        ∫ z in a x₀..b x₀, deriv (fun y ↦ u y z) x₀ := by
      change ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
          (∫ z in a x₀..b x₀, fderiv ℝ (fun y ↦ u y z) x₀) = _
      rw [← hcomm]
      refine intervalIntegral.integral_congr fun z _ ↦ ?_
      change fderiv ℝ (fun y ↦ u y z) x₀ 1 = deriv (fun y ↦ u y z) x₀
      rw [fderiv_eq_smul_deriv, one_smul]
    rwa [happly] at hfderiv
  have hterm2 := hasDerivAt_integral_upper_endpoint hU hx₀ hV hb₀ hb hu.continuousOn
  have hterm3 := hasDerivAt_integral_upper_endpoint hU hx₀ hV ha₀ ha hu.continuousOn
  have hev_eq : (fun x ↦ ∫ z in a x..b x, u x z) =ᶠ[nhds x₀]
      (fun x ↦ (∫ z in a x₀..b x₀, u x z) + (∫ z in b x₀..b x, u x z) -
        (∫ z in a x₀..a x, u x z)) := by
    obtain ⟨δa, hδa, hsub_a⟩ := Metric.isOpen_iff.mp hV (a x₀) ha₀
    obtain ⟨δb, hδb, hsub_b⟩ := Metric.isOpen_iff.mp hV (b x₀) hb₀
    have ha_nhds : ∀ᶠ x in nhds x₀, dist (a x) (a x₀) < δa :=
      ha.continuousAt (Metric.ball_mem_nhds (a x₀) hδa)
    have hb_nhds : ∀ᶠ x in nhds x₀, dist (b x) (b x₀) < δb :=
      hb.continuousAt (Metric.ball_mem_nhds (b x₀) hδb)
    filter_upwards [hU.mem_nhds hx₀, ha_nhds, hb_nhds] with x hxU hax hbx
    have ha_seg : Set.uIcc (a x) (a x₀) ⊆ V := fun z hz ↦ by
      apply hsub_a
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Set.mem_uIcc] at hz
      rw [Real.dist_eq] at hax
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] <;> constructor <;>
        linarith [abs_nonneg (a x - a x₀), le_abs_self (a x - a x₀), neg_le_abs (a x - a x₀)]
    have hb_seg : Set.uIcc (b x₀) (b x) ⊆ V := fun z hz ↦ by
      apply hsub_b
      rw [Metric.mem_ball, Real.dist_eq]
      rw [Set.mem_uIcc] at hz
      rw [Real.dist_eq] at hbx
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [abs_lt] <;> constructor <;>
        linarith [abs_nonneg (b x - b x₀), le_abs_self (b x - b x₀), neg_le_abs (b x - b x₀)]
    have hint_a : IntervalIntegrable (u x) MeasureTheory.volume (a x) (a x₀) :=
      (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun z hz ↦ ⟨hxU, ha_seg hz⟩)).intervalIntegrable
    have hint_mid : IntervalIntegrable (u x) MeasureTheory.volume (a x₀) (b x₀) :=
      (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun z hz ↦ ⟨hxU, hsub hz⟩)).intervalIntegrable
    have hint_b : IntervalIntegrable (u x) MeasureTheory.volume (b x₀) (b x) :=
      (hu.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun z hz ↦ ⟨hxU, hb_seg hz⟩)).intervalIntegrable
    have hsplit1 : (∫ z in a x..b x, u x z) =
        (∫ z in a x..a x₀, u x z) + ∫ z in a x₀..b x, u x z :=
      (intervalIntegral.integral_add_adjacent_intervals hint_a
        (hint_mid.trans hint_b)).symm
    have hsplit2 : (∫ z in a x₀..b x, u x z) =
        (∫ z in a x₀..b x₀, u x z) + ∫ z in b x₀..b x, u x z :=
      (intervalIntegral.integral_add_adjacent_intervals hint_mid hint_b).symm
    rw [hsplit1, hsplit2, intervalIntegral.integral_symm (a x₀) (a x)]
    ring
  exact ((hterm1.fun_add hterm2).fun_sub hterm3).congr_of_eventuallyEq hev_eq

/-- Lower-layer thickness conservation $\partial_t f + \partial_x Q_{1,\mathrm{tot}} = 0$
(`eq: 2.24main`), derived by differentiating $Q_{1,\mathrm{tot}}(x) = \int_0^{f(x)} u_1(x, z)\,dz$
via the Leibniz rule and integrating incompressibility $\partial_x u_1 + \partial_z w_1 = 0$
(`eq: 2.3a`) over $z \in [0, f(x_0)]$ using substrate impermeability $w_1|_{z=0} = 0$ (`eq: 2.4a`)
and the interface kinematic boundary condition $\partial_t f + u_1|_{z=f}\partial_x f = w_1|_{z=f}$
(`eq: 2.4c`). -/
theorem kinematic_evolution_lower
    {U V : Set ℝ} {x₀ ft fx : ℝ} (f : ℝ → ℝ) (u1 : ℝ → ℝ → ℝ) (w1 dw1 : ℝ → ℝ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : IsOpen V) (hsub : Set.uIcc (0 : ℝ) (f x₀) ⊆ V)
    (hf : HasDerivAt f fx x₀) (hu : ContDiffOn ℝ 1 (Function.uncurry u1) (U ×ˢ V))
    (hw : ∀ z ∈ Set.uIcc (0 : ℝ) (f x₀), HasDerivAt w1 (dw1 z) z)
    (hint_w : IntervalIntegrable dw1 MeasureTheory.volume 0 (f x₀))
    (hincomp : ∀ z ∈ Set.uIcc (0 : ℝ) (f x₀), deriv (fun y ↦ u1 y z) x₀ + dw1 z = 0)
    (hbot : w1 0 = 0)
    (hkin : ft + u1 x₀ (f x₀) * fx = w1 (f x₀)) :
    let Q1 : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..(f x), u1 x z
    HasDerivAt Q1 (-ft) x₀ ∧ ft + deriv Q1 x₀ = 0 := by
  have hleib := hasDerivAt_intervalIntegral_leibniz hU hx₀ hV hsub
    (hasDerivAt_const x₀ (0 : ℝ)) hf hu
  have hftc : (∫ z in (0 : ℝ)..(f x₀), dw1 z) = w1 (f x₀) - w1 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hw hint_w
  have hsum := integral_add_eq_zero hint_w hincomp
  have hderiv_val : (∫ z in (0 : ℝ)..(f x₀), deriv (fun y ↦ u1 y z) x₀) +
      u1 x₀ (f x₀) * fx - u1 x₀ 0 * 0 = -ft := by
    linarith
  have hQ1 : HasDerivAt (fun x ↦ ∫ z in (0 : ℝ)..(f x), u1 x z) (-ft) x₀ := by
    simpa only [hderiv_val] using hleib
  exact ⟨hQ1, by rw [hQ1.deriv]; ring⟩

/-- Upper-layer thickness conservation $\partial_t g + \partial_x Q_{2,\mathrm{tot}} = 0$
(`eq: 2.24second`), derived by differentiating
$Q_{2,\mathrm{tot}}(x) = \int_{f(x)}^{f(x) + g(x)} u_2(x, z)\,dz$ via the Leibniz rule and
integrating $\partial_x u_2 + \partial_z w_2 = 0$ (`eq: 2.3a`) over
$z \in [f(x_0), f(x_0) + g(x_0)]$ using interface velocity continuity (`eq: 2.4b`), the interface
kinematic BC (`eq: 2.4c`), and the repaired free-surface kinematic BC
$\partial_t(f + g) + u_2 \partial_x(f + g) = w_2$ (`eq: 2.4d`). -/
theorem kinematic_evolution_upper
    {U V : Set ℝ} {x₀ ft gt fx gx : ℝ} (f g : ℝ → ℝ) (u2 : ℝ → ℝ → ℝ) (u1 w1 w2 dw2 : ℝ → ℝ)
    (hU : IsOpen U) (hx₀ : x₀ ∈ U) (hV : IsOpen V)
    (hsub : Set.uIcc (f x₀) (f x₀ + g x₀) ⊆ V)
    (hf : HasDerivAt f fx x₀) (hg : HasDerivAt g gx x₀)
    (hu2 : ContDiffOn ℝ 1 (Function.uncurry u2) (U ×ˢ V))
    (hw2 : ∀ z ∈ Set.uIcc (f x₀) (f x₀ + g x₀), HasDerivAt w2 (dw2 z) z)
    (hint_w2 : IntervalIntegrable dw2 MeasureTheory.volume (f x₀) (f x₀ + g x₀))
    (hincomp : ∀ z ∈ Set.uIcc (f x₀) (f x₀ + g x₀), deriv (fun y ↦ u2 y z) x₀ + dw2 z = 0)
    (hu_cont : u1 (f x₀) = u2 x₀ (f x₀)) (hw_cont : w1 (f x₀) = w2 (f x₀))
    (hkin1 : ft + u1 (f x₀) * fx = w1 (f x₀))
    (hkin2 : (ft + gt) + u2 x₀ (f x₀ + g x₀) * (fx + gx) = w2 (f x₀ + g x₀)) :
    let Q2 : ℝ → ℝ := fun x ↦ ∫ z in (f x)..(f x + g x), u2 x z
    HasDerivAt Q2 (-gt) x₀ ∧ gt + deriv Q2 x₀ = 0 := by
  have hleib := hasDerivAt_intervalIntegral_leibniz hU hx₀ hV hsub hf (hf.fun_add hg) hu2
  have hftc : (∫ z in (f x₀)..(f x₀ + g x₀), dw2 z) = w2 (f x₀ + g x₀) - w2 (f x₀) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hw2 hint_w2
  have hsum := integral_add_eq_zero hint_w2 hincomp
  rw [hu_cont, hw_cont] at hkin1
  have hderiv_val : (∫ z in (f x₀)..(f x₀ + g x₀), deriv (fun y ↦ u2 y z) x₀) +
      u2 x₀ (f x₀ + g x₀) * (fx + gx) - u2 x₀ (f x₀) * fx = -gt := by
    linarith
  have hQ2 : HasDerivAt (fun x ↦ ∫ z in (f x)..(f x + g x), u2 x z) (-gt) x₀ := by
    simpa only [hderiv_val] using hleib
  exact ⟨hQ2, by rw [hQ2.deriv]; ring⟩

/-- Joint non-vacuity witness for `kinematic_evolution_lower` and `kinematic_evolution_upper`:
the smooth positive non-constant profiles $f(x) = 1 + x$, $g(x) = 1$,
$u_1(x, z) = (1 + x) z$, $w_1(z) = -\frac{1}{2} z^2$, $u_2(x, z) = 1 + x$,
$w_2(z) = -z + \frac{1}{2}$ satisfy every smoothness, incompressibility, continuity, and
kinematic boundary condition at $(x_0, f_t, g_t) = (0, -3/2, -1)$, yielding
$\partial_x Q_{1,\mathrm{tot}}(0) = 3/2 = -f_t$ and
$\partial_x Q_{2,\mathrm{tot}}(0) = 1 = -g_t$. -/
theorem kinematic_evolution_nonvacuous_witness :
    let f : ℝ → ℝ := fun x ↦ 1 + x
    let g : ℝ → ℝ := fun _ ↦ 1
    let u1 : ℝ → ℝ → ℝ := fun x z ↦ (1 + x) * z
    let u2 : ℝ → ℝ → ℝ := fun x _ ↦ 1 + x
    let Q1 : ℝ → ℝ := fun x ↦ ∫ z in (0 : ℝ)..(f x), u1 x z
    let Q2 : ℝ → ℝ := fun x ↦ ∫ z in (f x)..(f x + g x), u2 x z
    HasDerivAt Q1 (3 / 2 : ℝ) 0 ∧ HasDerivAt Q2 (1 : ℝ) 0 ∧
      (-(3 / 2 : ℝ)) + deriv Q1 0 = 0 ∧ (-1 : ℝ) + deriv Q2 0 = 0 := by
  let f : ℝ → ℝ := fun x ↦ 1 + x
  let g : ℝ → ℝ := fun _ ↦ 1
  let u1 : ℝ → ℝ → ℝ := fun x z ↦ (1 + x) * z
  let w1 : ℝ → ℝ := fun z ↦ -(1 / 2 : ℝ) * z ^ 2
  let dw1 : ℝ → ℝ := fun z ↦ -z
  let u2 : ℝ → ℝ → ℝ := fun x _ ↦ 1 + x
  let w2 : ℝ → ℝ := fun z ↦ -z + (1 / 2 : ℝ)
  let dw2 : ℝ → ℝ := fun _ ↦ -1
  have hf : HasDerivAt f 1 0 := by
    simpa [f] using (hasDerivAt_const (0 : ℝ) 1).fun_add (hasDerivAt_id 0)
  have hg : HasDerivAt g 0 0 := hasDerivAt_const (0 : ℝ) 1
  have hu1 : ContDiffOn ℝ 1 (Function.uncurry u1) (Set.univ ×ˢ Set.univ) :=
    ((contDiff_const.add contDiff_fst).mul contDiff_snd).contDiffOn
  have hu2 : ContDiffOn ℝ 1 (Function.uncurry u2) (Set.univ ×ˢ Set.univ) :=
    (contDiff_const.add contDiff_fst).contDiffOn
  have hw1 : ∀ z ∈ Set.uIcc (0 : ℝ) (f 0), HasDerivAt w1 (dw1 z) z := fun z _ ↦ by
    simpa [w1, dw1] using (((hasDerivAt_id z).pow 2).const_mul (-(1 / 2 : ℝ))).congr_deriv
      (by simp [id])
  have hw2 : ∀ z ∈ Set.uIcc (f 0) (f 0 + g 0), HasDerivAt w2 (dw2 z) z := fun z _ ↦ by
    simpa [w2, dw2] using ((hasDerivAt_id z).fun_neg.fun_add (hasDerivAt_const z (1 / 2 : ℝ)))
  have hdu1 : ∀ z, deriv (fun y ↦ u1 y z) 0 = z := fun z ↦ by
    have hd : HasDerivAt (fun y ↦ u1 y z) (1 * z) 0 := by
      simpa [u1] using ((hasDerivAt_const (0 : ℝ) 1).fun_add (hasDerivAt_id 0)).mul_const z
    simpa using hd.deriv
  have hdu2 : ∀ z, deriv (fun y ↦ u2 y z) 0 = 1 := fun z ↦ by
    have hd : HasDerivAt (fun y ↦ u2 y z) 1 0 := by
      simpa [u2] using (hasDerivAt_const (0 : ℝ) 1).fun_add (hasDerivAt_id 0)
    exact hd.deriv
  have hlow := kinematic_evolution_lower (ft := -(3 / 2 : ℝ)) (fx := 1) f u1 w1 dw1
    isOpen_univ (Set.mem_univ 0) isOpen_univ (Set.subset_univ _) hf hu1 hw1
    (continuous_neg.intervalIntegrable _ _)
    (fun z _ ↦ by rw [hdu1 z]; simp [dw1])
    (by norm_num [w1]) (by norm_num [f, u1, w1])
  have hupp := kinematic_evolution_upper (ft := -(3 / 2 : ℝ)) (gt := (-1 : ℝ)) (fx := 1) (gx := 0)
    f g u2 (fun z ↦ u1 0 z) w1 w2 dw2 isOpen_univ (Set.mem_univ 0) isOpen_univ (Set.subset_univ _)
    hf hg hu2 hw2 (continuous_const.intervalIntegrable _ _)
    (fun z _ ↦ by rw [hdu2 z]; norm_num [dw2])
    (by norm_num [f, u1, u2]) (by norm_num [f, w1, w2])
    (by norm_num [f, u1, w1]) (by norm_num [f, g, u2, w2])
  exact ⟨by simpa only [neg_neg] using hlow.1, by simpa only [neg_neg] using hupp.1,
    hlow.2, hupp.2⟩

end Papers.arxiv_2502_17205
