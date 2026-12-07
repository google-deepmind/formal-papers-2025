module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Scattering of transient waves by an interface with
   time-modulated jump conditions", arXiv:2503.23129 (v2), https://arxiv.org/abs/2503.23129.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2503_23129.Defs
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.OrderClosed
public import Papers.arxiv_2503_23129.Characteristics

/-!
# Distributional Point-Source Equivalence and Three-Strip Characteristic Transport

Weak distributional formulation of the point-source wave system
`ρ ∂_t v - ∂_x σ = δ(x - x_s) S(t)`, `∂_t σ - ρ c² ∂_x v = 0` on `(-∞, x₀)` and exact
three-strip method-of-characteristics transport on `(-∞, x_s)`, `(x_s, x₀)`, and `(x₀, +∞)` for
`arXiv:2503.23129v2` (Proposition 2 and Appendix C) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_23129.HasPointSourceJumpAt`: jump condition `⟦v(·, t)⟧_{x_s} = 0` and
  `⟦σ(·, t)⟧_{x_s} = -S(t)` induced by a point source `δ(x - x_s) S(t)`.
- `Papers.arxiv_2503_23129.pointSource_distributional_eq_iff`: exact equivalence between the
  distributional point-source PDE against `C_c^1(Iio x₀)` test functions and
  `HasPointSourceJumpAt`.
- `Papers.arxiv_2503_23129.three_strip_char_transport`: three-strip Riemann-invariant transport
  for causal piecewise-smooth solutions driven by `δ(x - x_s) S(t)` with `x_s < x₀`.
- `Papers.arxiv_2503_23129.outWave`, `Papers.arxiv_2503_23129.outWave_apply`,
  `Papers.arxiv_2503_23129.two_outWave_pointSource_hypotheses`,
  `Papers.arxiv_2503_23129.three_strip_pointSource_recon_and_bounds`: outgoing wave helpers,
  3-strip distributional verification, and field reconstruction/bounds.

## Source correspondence

- `crmeca-V2_clean.tex`, Section 2.1 (Eq. (2.1)), Section 2.3 (Proposition 2),
  and Appendix C.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2503_23129

open Filter Topology MeasureTheory Set

/-- Point-source interface jump condition at `x_s` for `F(x, t) = δ(x - x_s) S(t)`:
continuity of velocity `⟦v(·, t)⟧_{x_s} = 0` and stress jump `⟦σ(·, t)⟧_{x_s} = -S(t)`. -/
def HasPointSourceJumpAt (x_s : ℝ) (S : ℝ → ℝ) (v σ : ℝ → ℝ → ℝ) (t : ℝ) : Prop :=
  HasSideLimitsAt (fun x ↦ v x t) x_s ∧
  HasSideLimitsAt (fun x ↦ σ x t) x_s ∧
  jumpAt (fun x ↦ v x t) x_s = 0 ∧
  jumpAt (fun x ↦ σ x t) x_s = -S t

theorem hasPointSourceJumpAt_def (x_s : ℝ) (S : ℝ → ℝ) (v σ : ℝ → ℝ → ℝ) (t : ℝ) :
    HasPointSourceJumpAt x_s S v σ t =
      (HasSideLimitsAt (fun x ↦ v x t) x_s ∧
       HasSideLimitsAt (fun x ↦ σ x t) x_s ∧
       jumpAt (fun x ↦ v x t) x_s = 0 ∧
       jumpAt (fun x ↦ σ x t) x_s = -S t) := by rfl

private theorem ite_true_eq {α : Type*} {p : Prop} [Decidable p] (hp : p) (a b : α) :
    (if p then a else b) = a := ite_eq_left_iff.mpr fun h ↦ absurd hp h

private theorem ite_false_eq {α : Type*} {p : Prop} [Decidable p] (hp : ¬ p) (a b : α) :
    (if p then a else b) = b := ite_eq_right_iff.mpr fun h ↦ absurd h hp

private theorem continuousOn_left_ext {x_s a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x < x_s, ContinuousAt f x) (hlim : HasSideLimitsAt f x_s) :
    ContinuousOn (fun x ↦ if x < x_s then f x else leftLimit f x_s) (Icc a x_s) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hEq | hlt
  · subst x
    have hsub : Icc a x_s ⊆ insert x_s (Iio x_s) := fun y hy ↦ (eq_or_lt_of_le hy.2).imp id id
    have hL : Tendsto (fun y ↦ if y < x_s then f y else leftLimit f x_s)
        (𝓝[<] x_s) (𝓝 (leftLimit f x_s)) :=
      hlim.tendsto_left.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < x_s); exact (ite_true_eq hy _ _).symm)
    have hsup : Tendsto (fun y ↦ if y < x_s then f y else leftLimit f x_s)
        (pure x_s ⊔ 𝓝[Iio x_s] x_s) (𝓝 (leftLimit f x_s)) :=
      tendsto_sup.mpr ⟨(tendsto_pure_nhds _ _).trans (by simp), hL⟩
    rw [← nhdsWithin_insert] at hsup
    simpa [ContinuousWithinAt, lt_irrefl] using hsup.mono_left (nhdsWithin_mono x_s hsub)
  · have hev : (fun y ↦ if y < x_s then f y else leftLimit f x_s) =ᶠ[𝓝 x] f := by
      filter_upwards [Iio_mem_nhds hlt] with y hy; exact ite_true_eq hy _ _
    exact ((hf x hlt).continuousWithinAt (s := Icc a x_s)).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) (ite_true_eq hlt _ _)

private theorem continuousOn_right_ext {x_s x₀ b : ℝ} (hb : b < x₀) {f : ℝ → ℝ}
    (hf : ∀ x, x_s < x → x < x₀ → ContinuousAt f x) (hlim : HasSideLimitsAt f x_s) :
    ContinuousOn (fun x ↦ if x_s < x then f x else rightLimit f x_s) (Icc x_s b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hEq | hgt
  · subst x
    have hsub : Icc x_s b ⊆ insert x_s (Ioi x_s) := fun y hy ↦ (eq_or_lt_of_le hy.1).imp Eq.symm id
    have hR : Tendsto (fun y ↦ if x_s < y then f y else rightLimit f x_s)
        (𝓝[>] x_s) (𝓝 (rightLimit f x_s)) :=
      hlim.tendsto_right.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : x_s < y); exact (ite_true_eq hy _ _).symm)
    have hsup : Tendsto (fun y ↦ if x_s < y then f y else rightLimit f x_s)
        (pure x_s ⊔ 𝓝[Ioi x_s] x_s) (𝓝 (rightLimit f x_s)) :=
      tendsto_sup.mpr ⟨(tendsto_pure_nhds _ _).trans (by simp), hR⟩
    rw [← nhdsWithin_insert] at hsup
    simpa [ContinuousWithinAt, lt_irrefl] using hsup.mono_left (nhdsWithin_mono x_s hsub)
  · have hev : (fun y ↦ if x_s < y then f y else rightLimit f x_s) =ᶠ[𝓝 x] f := by
      filter_upwards [Ioi_mem_nhds hgt] with y hy; exact ite_true_eq hy _ _
    exact ((hf x hgt (hx.2.trans_lt hb)).continuousWithinAt
      (s := Icc x_s b)).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
      (ite_true_eq hgt _ _)

private theorem ibp_across_pointSource {x_s x₀ : ℝ} (hxs : x_s < x₀) {f df : ℝ → ℝ}
    (hderiv : ∀ x < x₀, x ≠ x_s → HasDerivAt f (df x) x) (hlim : HasSideLimitsAt f x_s)
    (hdf_int : ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable df volume a x_s ∧ IntervalIntegrable df volume x_s b)
    {φ : ℝ → ℝ} (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_sub : tsupport φ ⊆ Iio x₀) :
    ∫ x : ℝ, (df x * φ x + f x * deriv φ x) = -jumpAt f x_s * φ x_s := by
  have hφ_c : Continuous φ := hφ_diff.continuous
  have hdφ_c : Continuous (deriv φ) := hφ_diff.continuous_deriv le_rfl
  have hφ_d : Differentiable ℝ φ := hφ_diff.differentiable (by decide)
  obtain ⟨a, b, hax, hxb, hbx0, hzero⟩ :
      ∃ a b : ℝ, a < x_s ∧ x_s < b ∧ b < x₀ ∧ ∀ x ∉ Ioo a b, φ x = 0 ∧ deriv φ x = 0 := by
    have hvan : ∀ x ∉ tsupport φ, φ x = 0 ∧ deriv φ x = 0 := fun x hx ↦ by
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (f := φ)).isOpen_compl.mem_nhds hx] with y hy
        by_contra hny; exact hy (subset_tsupport φ hny)
      exact ⟨hev.eq_of_nhds, ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev).deriv⟩
    by_cases hne : (tsupport φ).Nonempty
    · let K := tsupport φ
      have hKc : IsCompact K := hφ_supp
      have hsup_lt : sSup K < x₀ := hφ_sub (hKc.isClosed.csSup_mem hne hKc.bddAbove)
      refine ⟨min (x_s - 1) (sInf K - 1), max ((x_s + x₀) / 2) ((sSup K + x₀) / 2),
        min_lt_of_left_lt (by linarith), lt_max_of_lt_left (by linarith),
        max_lt (by linarith) (by linarith), fun x hx ↦ hvan x fun hxK ↦ hx ⟨?_, ?_⟩⟩
      · have := csInf_le hKc.bddBelow hxK; linarith [min_le_right (x_s - 1) (sInf K - 1)]
      · have := le_csSup hKc.bddAbove hxK
        linarith [le_max_right ((x_s + x₀) / 2) ((sSup K + x₀) / 2)]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨x_s - 1, (x_s + x₀) / 2, by linarith, by linarith, by linarith,
        fun x _ ↦ hvan x (by simp [hne])⟩
  have ha0 : φ a = 0 := (hzero a fun h ↦ absurd h.1 (lt_irrefl a)).1
  have hb0 : φ b = 0 := (hzero b fun h ↦ absurd h.2 (lt_irrefl b)).1
  let F : ℝ → ℝ := fun x ↦ df x * φ x + f x * deriv φ x
  have hF_supp : ∫ x : ℝ, F x = ∫ x in a..b, F x := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc a b) (f := F)
        fun x hx ↦ by
          have hx' : x ∉ Ioo a b := fun h ↦ hx ⟨h.1, h.2.le⟩
          rcases hzero x hx' with ⟨h1, h2⟩; simp [F, h1, h2],
      ← intervalIntegral.integral_of_le (by linarith : a ≤ b)]
  let fL : ℝ → ℝ := fun x ↦ if x < x_s then f x else leftLimit f x_s
  let fR : ℝ → ℝ := fun x ↦ if x_s < x then f x else rightLimit f x_s
  have hf_cont : ∀ x < x₀, x ≠ x_s → ContinuousAt f x :=
    fun x hx0 hne ↦ (hderiv x hx0 hne).continuousAt
  have hfL_c : ContinuousOn fL (Icc a x_s) :=
    continuousOn_left_ext (fun x hx ↦ hf_cont x (hx.trans hxs) hx.ne) hlim
  have hfR_c : ContinuousOn fR (Icc x_s b) :=
    continuousOn_right_ext hbx0 (fun x hgt hx0 ↦ hf_cont x hx0 hgt.ne') hlim
  have hae : ∀ᵐ x ∂volume, x ≠ x_s := compl_mem_ae_iff.mpr (measure_singleton x_s)
  have haeL : ∀ᵐ x ∂(volume.restrict (Ioc a x_s)), fL x * deriv φ x = f x * deriv φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with x hx hne
    simp [fL, lt_of_le_of_ne hx.2 hne]
  have haeR : ∀ᵐ x ∂(volume.restrict (Ioc x_s b)), fR x * deriv φ x = f x * deriv φ x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hae] with x hx _
    simp [fR, hx.1]
  have hint_L : IntervalIntegrable F volume a x_s := by
    have hi1 := (hdf_int a b hax hxb hbx0).1.mul_continuousOn hφ_c.continuousOn
    have hi2 : IntervalIntegrable (fun x ↦ f x * deriv φ x) volume a x_s :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hax.le).mpr
        (((hfL_c.mul hdφ_c.continuousOn).intervalIntegrable_of_Icc hax.le).1.congr haeL)
    exact hi1.add hi2
  have hint_R : IntervalIntegrable F volume x_s b := by
    have hi1 := (hdf_int a b hax hxb hbx0).2.mul_continuousOn hφ_c.continuousOn
    have hi2 : IntervalIntegrable (fun x ↦ f x * deriv φ x) volume x_s b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxb.le).mpr
        (((hfR_c.mul hdφ_c.continuousOn).intervalIntegrable_of_Icc hxb.le).1.congr haeR)
    exact hi1.add hi2
  let FL : ℝ → ℝ := fun x ↦ df x * φ x + fL x * deriv φ x
  let FR : ℝ → ℝ := fun x ↦ df x * φ x + fR x * deriv φ x
  have hFL_int : IntervalIntegrable FL volume a x_s :=
    ((hdf_int a b hax hxb hbx0).1.mul_continuousOn hφ_c.continuousOn).add
      ((hfL_c.mul hdφ_c.continuousOn).intervalIntegrable_of_Icc hax.le)
  have hFR_int : IntervalIntegrable FR volume x_s b :=
    ((hdf_int a b hax hxb hbx0).2.mul_continuousOn hφ_c.continuousOn).add
      ((hfR_c.mul hdφ_c.continuousOn).intervalIntegrable_of_Icc hxb.le)
  have hI_L : ∫ x in a..x_s, F x = leftLimit f x_s * φ x_s := by
    have hcongr : ∫ x in a..x_s, F x = ∫ x in a..x_s, FL x :=
      intervalIntegral.integral_congr_ae (hae.mono fun x hne hx ↦ by
        rw [uIoc_of_le hax.le] at hx
        simp [F, FL, fL, lt_of_le_of_ne hx.2 hne])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hax.le
      (hfL_c.mul hφ_c.continuousOn) (fun x hx ↦ by
        have hfl_x : HasDerivAt fL (df x) x :=
          (hderiv x (hx.2.trans hxs) hx.2.ne).congr_of_eventuallyEq
            (by filter_upwards [Iio_mem_nhds hx.2] with y hy; exact ite_true_eq hy _ _)
        exact hfl_x.mul (hφ_d x).hasDerivAt) hFL_int
    rw [hcongr, hftc]; simp [fL, hax, ha0]
  have hI_R : ∫ x in x_s..b, F x = -(rightLimit f x_s * φ x_s) := by
    have hcongr : ∫ x in x_s..b, F x = ∫ x in x_s..b, FR x :=
      intervalIntegral.integral_congr_ae (hae.mono fun x _ hx ↦ by
        rw [uIoc_of_le hxb.le] at hx; simp [F, FR, fR, hx.1])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxb.le
      (hfR_c.mul hφ_c.continuousOn) (fun x hx ↦ by
        have hfr_x : HasDerivAt fR (df x) x :=
          (hderiv x (hx.2.trans hbx0) hx.1.ne').congr_of_eventuallyEq
            (by filter_upwards [Ioi_mem_nhds hx.1] with y hy; exact ite_true_eq hy _ _)
        exact hfr_x.mul (hφ_d x).hasDerivAt) hFR_int
    rw [hcongr, hftc]; simp [fR, hxb, hb0]
  rw [hF_supp, ← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R, hI_L, hI_R,
    jumpAt_def]
  ring

/-- Distributional equivalence on `(-∞, x₀)` for a body force `F(x, t) = δ(x - x_s) S(t)`:
the weak velocity-stress PDE against all `C_c^1(Iio x₀)` test functions holds iff
`HasPointSourceJumpAt x_s S v σ t`. -/
theorem pointSource_distributional_eq_iff {ρ c x_s x₀ t : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hxs : x_s < x₀) {S : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ}
    (hpdeL : ∀ x < x₀, x ≠ x_s →
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧ DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (hlim : HasSideLimitsAt (fun x ↦ v x t) x_s ∧ HasSideLimitsAt (fun x ↦ σ x t) x_s)
    (hvt_int : ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume x_s b)
    (hσt_int : ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume x_s b) :
    (∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      (∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
      (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x)) = 0) ↔
    HasPointSourceJumpAt x_s S v σ t := by
  have h1 : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      ∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x) =
        -jumpAt (fun x ↦ σ x t) x_s * φ x_s := fun φ h1 h2 h3 ↦
    ibp_across_pointSource hxs (fun x hx0 hne ↦ by
        obtain ⟨_, hdσ, hp1, _⟩ := hpdeL x hx0 hne
        exact hp1.symm ▸ hdσ.hasDerivAt)
      hlim.2 (fun a b ha hb hx0 ↦ ⟨(hvt_int a b ha hb hx0).1.const_mul ρ,
        (hvt_int a b ha hb hx0).2.const_mul ρ⟩) h1 h2 h3
  have h2 : ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      ∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x) =
        -(ρ * c ^ 2) * jumpAt (fun x ↦ v x t) x_s * φ x_s := fun φ h1 h2 h3 ↦ by
    have hlim' : HasSideLimitsAt (fun x ↦ (ρ * c ^ 2) • v x t) x_s :=
      hlim.1.const_smul (ρ * c ^ 2)
    have hj' : jumpAt (fun x ↦ (ρ * c ^ 2) • v x t) x_s =
        ρ * c ^ 2 * jumpAt (fun x ↦ v x t) x_s := by
      simpa [smul_eq_mul] using jumpAt_const_smul (ρ * c ^ 2) hlim.1
    have hibp := ibp_across_pointSource hxs (fun x hx0 hne ↦ by
        obtain ⟨hdv, _, _, hp2⟩ := hpdeL x hx0 hne
        exact hp2.symm ▸ (hdv.hasDerivAt.const_mul (ρ * c ^ 2)))
      hlim' hσt_int h1 h2 h3
    rw [hj'] at hibp
    have hibp' : ∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x) =
        -(ρ * c ^ 2 * jumpAt (fun x ↦ v x t) x_s) * φ x_s := by
      simpa [smul_eq_mul] using hibp
    rw [hibp']; ring
  constructor
  · intro hweak
    let rIn : ℝ := (x₀ - x_s) / 4
    let rOut : ℝ := (x₀ - x_s) / 2
    have hrIn : 0 < rIn := by dsimp [rIn]; linarith
    have hrlt : rIn < rOut := by dsimp [rIn, rOut]; linarith
    let ψ : ContDiffBump x_s := ⟨rIn, rOut, hrIn, hrlt⟩
    have hsub : tsupport (ψ : ℝ → ℝ) ⊆ Iio x₀ := by
      rw [ψ.tsupport_eq]
      intro x hx
      rw [Metric.mem_closedBall, Real.dist_eq] at hx
      dsimp [ψ, rOut] at hx
      change x < x₀
      linarith [(abs_le.mp hx).2]
    have hψc : ContDiff ℝ 1 (ψ : ℝ → ℝ) := by simpa using ψ.contDiff (n := (1 : ℕ∞))
    obtain ⟨hw1, hw2⟩ := hweak ψ hψc ψ.hasCompactSupport hsub
    have hψ1 : ψ x_s = 1 :=
      ψ.one_of_mem_closedBall (Metric.mem_closedBall.mpr (by simpa using hrIn.le))
    rw [h1 ψ hψc ψ.hasCompactSupport hsub, hψ1, mul_one] at hw1
    rw [h2 ψ hψc ψ.hasCompactSupport hsub, hψ1, mul_one] at hw2
    have hrc2 : ρ * c ^ 2 ≠ 0 := mul_ne_zero hρ.ne' (pow_ne_zero 2 hc.ne')
    refine ⟨hlim.1, hlim.2, ?_, by linarith⟩
    exact (mul_eq_zero.mp hw2).resolve_left (neg_ne_zero.mpr hrc2)
  · intro hj φ hc1 hsupp hsub
    refine ⟨(h1 φ hc1 hsupp hsub).trans ?_, (h2 φ hc1 hsupp hsub).trans ?_⟩
    · rw [hj.2.2.2]; ring
    · rw [hj.2.2.1]; ring

private theorem hasDerivAt_pair {f g : ℝ → ℝ} {f' g' t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ (f s, g s)) (f', g') t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ f').prod
      (ContinuousLinearMap.toSpanSingleton ℝ g') =
      ContinuousLinearMap.toSpanSingleton ℝ (f', g') := by ext <;> simp
  rw [← heq]; exact hf.hasFDerivAt.prodMk hg.hasFDerivAt

private theorem hasDerivAt_uncurry_char {f : ℝ → ℝ → ℝ} {x₀ sgn c t : ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x₀ + sgn * c * t, t)) :
    HasDerivAt (fun s ↦ f (x₀ + sgn * c * s) s)
      ((sgn * c) * deriv (fun y ↦ f y t) (x₀ + sgn * c * t) +
        deriv (fun s ↦ f (x₀ + sgn * c * t) s) t) t := by
  have hlin1 : HasDerivAt (fun s : ℝ ↦ x₀ + sgn * c * s) (sgn * c) t := by
    have hfn : (fun s : ℝ ↦ (sgn * c) * s + x₀) = fun s : ℝ ↦ x₀ + sgn * c * s := by ext s; ring
    simpa [hfn] using ((hasDerivAt_id t).const_mul (sgn * c)).add_const x₀
  have hcomp := hf.hasFDerivAt.comp_hasDerivAt_of_eq t (hasDerivAt_pair hlin1 (hasDerivAt_id t)) rfl
  have hfst := hf.hasFDerivAt.comp_hasDerivAt_of_eq (x₀ + sgn * c * t)
    (hasDerivAt_pair (hasDerivAt_id _) (hasDerivAt_const _ t)) rfl
  have hsnd := hf.hasFDerivAt.comp_hasDerivAt_of_eq t
    (hasDerivAt_pair (hasDerivAt_const t _) (hasDerivAt_id t)) rfl
  have hvec : (sgn * c, (1 : ℝ)) = (sgn * c) • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hlin : fderiv ℝ (Function.uncurry f) (x₀ + sgn * c * t, t) (sgn * c, (1 : ℝ)) =
      (sgn * c) * deriv (fun y ↦ f y t) (x₀ + sgn * c * t) +
        deriv (fun s ↦ f (x₀ + sgn * c * t) s) t := by
    rw [hvec, map_add, map_smul, smul_eq_mul, ← hfst.deriv, ← hsnd.deriv]; rfl
  rwa [hlin] at hcomp

private theorem const_on_Icc_of_hasDerivAt_zero {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn g (Icc a b)) (hzero : ∀ s ∈ Ioo a b, HasDerivAt g 0 s) :
    g b = g a := by
  rcases hab.eq_or_lt with rfl | hlt; · rfl
  have hconst : ∀ s ∈ Ioo a b, g s = g ((a + b) / 2) := fun s hs ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu ↦ (hzero u hu).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ (hzero u hu).deriv) hs ⟨by linarith, by linarith⟩
  have : NeBot (𝓝[>] a) := nhdsGT_neBot_of_exists_gt ⟨b, hlt⟩
  have : NeBot (𝓝[<] b) := nhdsLT_neBot_of_exists_lt ⟨a, hlt⟩
  have hlim_a : Tendsto g (𝓝[>] a) (𝓝 (g a)) := (hcont a (left_mem_Icc.mpr hab)).mono_left
    ((nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hlt)).trans (nhdsWithin_mono a Ioo_subset_Icc_self))
  have hlim_b : Tendsto g (𝓝[<] b) (𝓝 (g b)) := (hcont b (right_mem_Icc.mpr hab)).mono_left
    ((nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hlt)).trans (nhdsWithin_mono b Ioo_subset_Icc_self))
  have hca : Tendsto g (𝓝[>] a) (𝓝 (g ((a + b) / 2))) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsGT hlt] with s hs; exact (hconst s hs).symm
  have hcb : Tendsto g (𝓝[<] b) (𝓝 (g ((a + b) / 2))) := tendsto_const_nhds.congr' <| by
    filter_upwards [Ioo_mem_nhdsLT hlt] with s hs; exact (hconst s hs).symm
  exact (tendsto_nhds_unique hlim_b hcb).trans (tendsto_nhds_unique hlim_a hca).symm

private theorem char3_const_segment {ρ c x_s x₀ sgn xInit a b : ℝ} {v σ : ℝ → ℝ → ℝ}
    {extV extσ : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} (hρ : 0 < ρ) (hc : 0 < c) (hab : a ≤ b)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (hcv : ContinuousOn extV S) (hcσ : ContinuousOn extσ S)
    (hmap : MapsTo (fun s ↦ (xInit + sgn * c * s, s)) (Icc a b) S)
    (hint : ∀ s ∈ Ioo a b, 0 < s ∧ xInit + sgn * c * s ≠ x_s ∧ xInit + sgn * c * s ≠ x₀ ∧
      extV (xInit + sgn * c * s, s) = v (xInit + sgn * c * s) s ∧
      extσ (xInit + sgn * c * s, s) = σ (xInit + sgn * c * s) s) :
    (1 / 2 : ℝ) * (extV (xInit + sgn * c * b, b) - sgn * extσ (xInit + sgn * c * b, b) / (ρ * c)) =
    (1 / 2 : ℝ) * (extV (xInit + sgn * c * a, a) - sgn * extσ (xInit + sgn * c * a, a) / (ρ * c))
    := by
  let g := fun s ↦ (1 / 2 : ℝ) *
    (extV (xInit + sgn * c * s, s) - sgn * extσ (xInit + sgn * c * s, s) / (ρ * c))
  have hline : Continuous (fun s : ℝ ↦ (xInit + sgn * c * s, s)) :=
    (continuous_const.add (continuous_const.mul continuous_id)).prodMk continuous_id
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_const.mul ((hcv.comp hline.continuousOn hmap).sub
      ((continuousOn_const.mul (hcσ.comp hline.continuousOn hmap)).div_const _))
  suffices hzero : ∀ s ∈ Ioo a b, HasDerivAt g 0 s from
    const_on_Icc_of_hasDerivAt_zero (g := g) hab hg_cont hzero
  intro s hs
  obtain ⟨hs0, hnes, hne0, _, _⟩ := hint s hs
  obtain ⟨hdv, hdσ, hp1, hp2⟩ := hpde (xInit + sgn * c * s) hnes hne0 s hs0
  have hgv := hasDerivAt_uncurry_char hdv
  have hgσ := hasDerivAt_uncurry_char hdσ
  have hd_eq : HasDerivAt (fun u ↦ (1 / 2 : ℝ) *
      (v (xInit + sgn * c * u) u - sgn * σ (xInit + sgn * c * u) u / (ρ * c))) 0 s := by
    refine ((hgv.sub ((hgσ.const_mul sgn).div_const (ρ * c))).const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rcases hsgn with rfl | rfl
    · simp only [one_mul] at hp1 hp2 ⊢
      field_simp [hρ.ne', hc.ne']
      linear_combination c * hp1 - hp2
    · simp only [neg_one_mul] at hp1 hp2 ⊢
      rw [show xInit + -c * s = xInit - c * s by ring] at hp1 hp2 ⊢
      field_simp [hρ.ne', hc.ne']
      rw [← hp1, hp2]; ring
  refine hd_eq.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with u hu
  obtain ⟨_, _, _, hvE, hσE⟩ := hint u hu
  simp [g, hvE, hσE]

private theorem strip1_side_limits {x_s : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then f p.1 p.2 else leftLimit (fun y ↦ f y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h0 : ∀ x < x_s, f x 0 = 0) :
    (∀ s ≥ 0, Tendsto (fun y ↦ f y s) (𝓝[<] x_s) (𝓝 (leftLimit (fun y ↦ f y s) x_s))) ∧
    leftLimit (fun y ↦ f y 0) x_s = 0 := by
  have hlim : ∀ s ≥ 0,
      Tendsto (fun y ↦ f y s) (𝓝[<] x_s) (𝓝 (leftLimit (fun y ↦ f y s) x_s)) := fun s hs ↦ by
    have hm : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[<] x_s) (𝓝[Iic x_s ×ˢ Ici 0] (x_s, s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with y hy; exact ⟨hy.le, hs⟩⟩
    have ht := (hf (x_s, s) ⟨le_rfl, hs⟩).tendsto.comp hm
    simp only [lt_irrefl, ↓reduceIte] at ht
    exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < x_s); simp [hy])
  refine ⟨hlim, tendsto_nhds_unique (hlim 0 le_rfl) ?_⟩
  exact tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < x_s); exact (h0 y hy).symm)

private theorem strip2_side_limits {x_s x₀ : ℝ} (hxs : x_s < x₀) {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ f y p.2) x_s else
      if p.1 < x₀ then f p.1 p.2 else leftLimit (fun y ↦ f y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h0 : ∀ x ∈ Ioo x_s x₀, f x 0 = 0) :
    (∀ s ≥ 0, Tendsto (fun y ↦ f y s) (𝓝[>] x_s) (𝓝 (rightLimit (fun y ↦ f y s) x_s))) ∧
    (∀ s ≥ 0, Tendsto (fun y ↦ f y s) (𝓝[<] x₀) (𝓝 (leftLimit (fun y ↦ f y s) x₀))) ∧
    rightLimit (fun y ↦ f y 0) x_s = 0 ∧ leftLimit (fun y ↦ f y 0) x₀ = 0 := by
  have hR : ∀ s ≥ 0,
      Tendsto (fun y ↦ f y s) (𝓝[>] x_s) (𝓝 (rightLimit (fun y ↦ f y s) x_s)) := fun s hs ↦ by
    have hm : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[>] x_s) (𝓝[Icc x_s x₀ ×ˢ Ici 0] (x_s, s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsGT hxs] with y hy; exact ⟨⟨hy.1.le, hy.2.le⟩, hs⟩⟩
    have ht := (hf (x_s, s) ⟨⟨le_rfl, hxs.le⟩, hs⟩).tendsto.comp hm
    simp only [le_rfl, ↓reduceIte] at ht
    exact ht.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hxs] with y hy
      simp [not_le_of_gt hy.1, hy.2])
  have hL : ∀ s ≥ 0,
      Tendsto (fun y ↦ f y s) (𝓝[<] x₀) (𝓝 (leftLimit (fun y ↦ f y s) x₀)) := fun s hs ↦ by
    have hm : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[<] x₀) (𝓝[Icc x_s x₀ ×ˢ Ici 0] (x₀, s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [Ioo_mem_nhdsLT hxs] with y hy; exact ⟨⟨hy.1.le, hy.2.le⟩, hs⟩⟩
    have ht := (hf (x₀, s) ⟨⟨hxs.le, le_rfl⟩, hs⟩).tendsto.comp hm
    simp only [not_le_of_gt hxs, lt_irrefl, ↓reduceIte] at ht
    exact ht.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hxs] with y hy
      simp [not_le_of_gt hy.1, hy.2])
  refine ⟨hR, hL, tendsto_nhds_unique (hR 0 le_rfl) (tendsto_const_nhds.congr' ?_),
    tendsto_nhds_unique (hL 0 le_rfl) (tendsto_const_nhds.congr' ?_)⟩
  · filter_upwards [Ioo_mem_nhdsGT hxs] with y hy; exact (h0 y hy).symm
  · filter_upwards [Ioo_mem_nhdsLT hxs] with y hy; exact (h0 y hy).symm

private theorem strip3_side_limits {x₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then f p.1 p.2 else rightLimit (fun y ↦ f y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (h0 : ∀ x > x₀, f x 0 = 0) :
    (∀ s ≥ 0, Tendsto (fun y ↦ f y s) (𝓝[>] x₀) (𝓝 (rightLimit (fun y ↦ f y s) x₀))) ∧
    rightLimit (fun y ↦ f y 0) x₀ = 0 := by
  have hlim : ∀ s ≥ 0,
      Tendsto (fun y ↦ f y s) (𝓝[>] x₀) (𝓝 (rightLimit (fun y ↦ f y s) x₀)) := fun s hs ↦ by
    have hm : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[>] x₀) (𝓝[Ici x₀ ×ˢ Ici 0] (x₀, s)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto
        |>.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with y hy; exact ⟨hy.le, hs⟩⟩
    have ht := (hf (x₀, s) ⟨le_rfl, hs⟩).tendsto.comp hm
    simp only [lt_irrefl, ↓reduceIte] at ht
    exact ht.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : x₀ < y); simp [hy])
  refine ⟨hlim, tendsto_nhds_unique (hlim 0 le_rfl) ?_⟩
  exact tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with y (hy : x₀ < y); exact (h0 y hy).symm)

/-- Three-strip method-of-characteristics transport on `(-∞, x_s)`, `(x_s, x₀)`, `(x₀, +∞)`
for any causal wave solution driven by `δ(x - x_s) S(t)`. -/
theorem three_strip_char_transport {ρ c x_s x₀ : ℝ} {S : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hxs : x_s < x₀)
    (hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (h1v : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h1σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h2v : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h2σ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h3v : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then v p.1 p.2 else rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (h3σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then σ p.1 p.2 else rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinit : ∀ x, x ≠ x_s → x ≠ x₀ → v x 0 = 0 ∧ σ x 0 = 0)
    (hjs : ∀ t > 0, HasPointSourceJumpAt x_s S v σ t) :
    let S_pos : ℝ → ℝ := fun τ ↦ if 0 < τ then S τ else 0
    let τ₀ : ℝ := (x₀ - x_s) / c
    let jL0 : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) *
      (leftLimit (fun y ↦ v y s) x₀ + leftLimit (fun y ↦ σ y s) x₀ / (ρ * c))
    (∀ x < x_s, ∀ t ≥ 0, riemannRight ρ c v σ x t = 0) ∧
    (∀ x ∈ Ioo x_s x₀, ∀ t ≥ 0,
      riemannRight ρ c v σ x t = S_pos (t - (x - x_s) / c) / (2 * (ρ * c))) ∧
    (∀ s ≥ 0, (1 / 2 : ℝ) * (leftLimit (fun y ↦ v y s) x₀ -
      leftLimit (fun y ↦ σ y s) x₀ / (ρ * c)) = S_pos (s - τ₀) / (2 * (ρ * c))) ∧
    (∀ x ∈ Ioo x_s x₀, ∀ t ≥ 0, riemannLeft ρ c v σ x t =
      if 0 ≤ t - (x₀ - x) / c then jL0 (t - (x₀ - x) / c) else 0) ∧
    (∀ x < x_s, ∀ t ≥ 0, riemannLeft ρ c v σ x t =
      S_pos (t - (x_s - x) / c) / (2 * (ρ * c)) +
        if 0 ≤ t - (x₀ - x) / c then jL0 (t - (x₀ - x) / c) else 0) ∧
    (∀ x > x₀, ∀ t ≥ 0, riemannLeft ρ c v σ x t = 0) ∧
    (∀ s ≥ 0, rightLimit (fun y ↦ σ y s) x₀ = -(ρ * c) * rightLimit (fun y ↦ v y s) x₀) ∧
    (∀ x > x₀, ∀ t ≥ 0, riemannRight ρ c v σ x t =
      if 0 ≤ t - (x - x₀) / c then rightLimit (fun y ↦ v y (t - (x - x₀) / c)) x₀ else 0) ∧
    (rightLimit (fun y ↦ v y 0) x₀ = 0 ∧ rightLimit (fun y ↦ σ y 0) x₀ = 0) ∧
    (leftLimit (fun y ↦ v y 0) x₀ = 0 ∧ leftLimit (fun y ↦ σ y 0) x₀ = 0) := by
  intro S_pos τ₀ jL0
  have hZ : 0 < ρ * c := mul_pos hρ hc
  obtain ⟨h1v_lim, hv1_0⟩ := strip1_side_limits h1v fun x hx ↦ (hinit x hx.ne (hx.trans hxs).ne).1
  obtain ⟨h1σ_lim, hσ1_0⟩ := strip1_side_limits h1σ fun x hx ↦ (hinit x hx.ne (hx.trans hxs).ne).2
  obtain ⟨h2v_R, h2v_L, hv2s_0, hv20_0⟩ :=
    strip2_side_limits hxs h2v fun x hx ↦ (hinit x hx.1.ne' hx.2.ne).1
  obtain ⟨h2σ_R, h2σ_L, hσ2s_0, hσ20_0⟩ :=
    strip2_side_limits hxs h2σ fun x hx ↦ (hinit x hx.1.ne' hx.2.ne).2
  obtain ⟨h3v_lim, hv3_0⟩ :=
    strip3_side_limits h3v fun x hx ↦ (hinit x (hxs.trans hx).ne' hx.ne').1
  obtain ⟨h3σ_lim, hσ3_0⟩ :=
    strip3_side_limits h3σ fun x hx ↦ (hinit x (hxs.trans hx).ne' hx.ne').2
  have hJR1 : ∀ x < x_s, ∀ t ≥ 0, riemannRight ρ c v σ x t = 0 := fun x hx t ht ↦ by
    have h := char3_const_segment (xInit := x - c * t) hρ hc ht (Or.inl rfl) hpde h1v h1σ
      (fun s hs ↦ ⟨show x - c * t + 1 * c * s ≤ x_s by
        linarith [hx, mul_le_mul_of_nonneg_left hs.2 hc.le], hs.1⟩)
      fun s hs ↦ by
        have hlt : x - c * t + 1 * c * s < x_s := by linarith [hx, mul_lt_mul_of_pos_left hs.2 hc]
        exact ⟨hs.1, hlt.ne, (hlt.trans hxs).ne, ite_true_eq hlt _ _, ite_true_eq hlt _ _⟩
    have hlt0 : x - c * t < x_s := by linarith [hx, mul_nonneg hc.le ht]
    have h0 := hinit (x - c * t) hlt0.ne (hlt0.trans hxs).ne
    simp only [one_mul, sub_add_cancel, mul_zero, add_zero, hx, hlt0, ↓reduceIte,
      h0.1, h0.2] at h
    simpa [riemannRight_apply] using h
  have hJR1_tr : ∀ s ≥ 0, (1 / 2 : ℝ) * (leftLimit (fun y ↦ v y s) x_s -
      leftLimit (fun y ↦ σ y s) x_s / (ρ * c)) = 0 := fun s hs ↦
    tendsto_nhds_unique (((h1v_lim s hs).sub ((h1σ_lim s hs).div_const _)).const_mul (1 / 2 : ℝ))
      (tendsto_const_nhds (x := (0 : ℝ)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : y < x_s)
        exact (by simpa [riemannRight_apply] using hJR1 y hy s hs :
          (1 / 2 : ℝ) * (v y s - σ y s / (ρ * c)) = 0).symm))
  have hJR2_tr : ∀ s ≥ 0, (1 / 2 : ℝ) * (rightLimit (fun y ↦ v y s) x_s -
      rightLimit (fun y ↦ σ y s) x_s / (ρ * c)) = S_pos s / (2 * (ρ * c)) := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hs0
    · simp [hv2s_0, hσ2s_0, S_pos]
    · obtain ⟨_, _, hjv, hjσ⟩ := hjs s hs0
      have hv_eq : rightLimit (fun y ↦ v y s) x_s = leftLimit (fun y ↦ v y s) x_s :=
        sub_eq_zero.mp (by rwa [jumpAt_def] at hjv)
      have hσ_eq : rightLimit (fun y ↦ σ y s) x_s = leftLimit (fun y ↦ σ y s) x_s - S s := by
        rw [jumpAt_def] at hjσ; linarith
      rw [hv_eq, hσ_eq]
      dsimp only [S_pos]; rw [ite_true_eq hs0]
      linear_combination hJR1_tr s hs
  have hJR2_gen : ∀ x ∈ Ioc x_s x₀, ∀ t ≥ 0,
      (1 / 2 : ℝ) * ((if x ≤ x_s then rightLimit (fun y ↦ v y t) x_s else
          if x < x₀ then v x t else leftLimit (fun y ↦ v y t) x₀) -
        (if x ≤ x_s then rightLimit (fun y ↦ σ y t) x_s else
          if x < x₀ then σ x t else leftLimit (fun y ↦ σ y t) x₀) / (ρ * c)) =
      S_pos (t - (x - x_s) / c) / (2 * (ρ * c)) := fun x hx t ht ↦ by
    by_cases hτ : 0 < t - (x - x_s) / c
    · let a := t - (x - x_s) / c
      have hca : c * a = c * t - (x - x_s) := by dsimp [a]; field_simp [hc.ne']
      have ha_le : a ≤ t := by dsimp [a]; linarith [div_nonneg (sub_nonneg.mpr hx.1.le) hc.le]
      have h := char3_const_segment (xInit := x - c * t) hρ hc ha_le (Or.inl rfl) hpde h2v h2σ
        (fun s hs ↦ ⟨⟨by
              dsimp only; rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hca, show c * a ≤ c * s from mul_le_mul_of_nonneg_left hs.1 hc.le],
            by
              dsimp only; rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hx.2, show c * s ≤ c * t from mul_le_mul_of_nonneg_left hs.2 hc.le]⟩,
          hτ.le.trans hs.1⟩)
        (fun s hs ↦ by
          have hgt : x_s < x - c * t + 1 * c * s := by
            rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
            linarith [hca, mul_lt_mul_of_pos_left hs.1 hc]
          have hlt : x - c * t + 1 * c * s < x₀ := by
            rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
            linarith [hx.2, mul_lt_mul_of_pos_left hs.2 hc]
          exact ⟨hτ.trans hs.1, hgt.ne', hlt.ne,
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt],
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt]⟩)
      simp only [one_mul, sub_add_cancel] at h
      rw [h, show x - c * t + c * a = x_s by linarith [hca],
        ite_true_eq (le_refl x_s) _ _, ite_true_eq (le_refl x_s) _ _, hJR2_tr a hτ.le]
    · have hc_le : c * t ≤ x - x_s := (le_div_iff₀' hc).mp (by linarith [not_lt.mp hτ])
      have h := char3_const_segment (xInit := x - c * t) hρ hc ht (Or.inl rfl) hpde h2v h2σ
        (fun s hs ↦ ⟨⟨by
              dsimp only; rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hc_le, mul_nonneg hc.le hs.1],
            by
              dsimp only; rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hx.2, mul_le_mul_of_nonneg_left hs.2 hc.le]⟩, hs.1⟩)
        (fun s hs ↦ by
          have hgt : x_s < x - c * t + 1 * c * s := by
            rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
            linarith [hc_le, mul_pos hc hs.1]
          have hlt : x - c * t + 1 * c * s < x₀ := by
            rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
            linarith [hx.2, mul_lt_mul_of_pos_left hs.2 hc]
          exact ⟨hs.1, hgt.ne', hlt.ne,
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt],
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt]⟩)
      simp only [one_mul, sub_add_cancel, mul_zero, add_zero] at h
      have h0_val : (if x - c * t ≤ x_s then rightLimit (fun y ↦ v y 0) x_s else
            if x - c * t < x₀ then v (x - c * t) 0 else leftLimit (fun y ↦ v y 0) x₀) = 0 ∧
          (if x - c * t ≤ x_s then rightLimit (fun y ↦ σ y 0) x_s else
            if x - c * t < x₀ then σ (x - c * t) 0 else leftLimit (fun y ↦ σ y 0) x₀) = 0 := by
        split_ifs with h1 h2
        · exact ⟨hv2s_0, hσ2s_0⟩
        · exact hinit _ (not_le.mp h1).ne' h2.ne
        · exact ⟨hv20_0, hσ20_0⟩
      rw [h, h0_val.1, h0_val.2]
      dsimp only [S_pos]; rw [ite_false_eq hτ]; ring
  have hJL2_gen : ∀ x ∈ Ico x_s x₀, ∀ t ≥ 0,
      (1 / 2 : ℝ) * ((if x ≤ x_s then rightLimit (fun y ↦ v y t) x_s else
          if x < x₀ then v x t else leftLimit (fun y ↦ v y t) x₀) +
        (if x ≤ x_s then rightLimit (fun y ↦ σ y t) x_s else
          if x < x₀ then σ x t else leftLimit (fun y ↦ σ y t) x₀) / (ρ * c)) =
      if 0 ≤ t - (x₀ - x) / c then jL0 (t - (x₀ - x) / c) else 0 := fun x hx t ht ↦ by
    by_cases hτ : 0 ≤ t - (x₀ - x) / c
    · let a := t - (x₀ - x) / c
      have hca : c * a = c * t - (x₀ - x) := by dsimp [a]; field_simp [hc.ne']
      have ha_le : a ≤ t := by dsimp [a]; linarith [div_nonneg (sub_nonneg.mpr hx.2.le) hc.le]
      have h := char3_const_segment (xInit := x + c * t) hρ hc ha_le (Or.inr rfl) hpde h2v h2σ
        (fun s hs ↦ ⟨⟨by
              dsimp only; rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
              linarith [hx.1, show c * s ≤ c * t from mul_le_mul_of_nonneg_left hs.2 hc.le],
            by
              dsimp only; rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
              linarith [hca, show c * a ≤ c * s from mul_le_mul_of_nonneg_left hs.1 hc.le]⟩,
          hτ.trans hs.1⟩)
        (fun s hs ↦ by
          have hgt : x_s < x + c * t + -1 * c * s := by
            rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hx.1, show c * s < c * t from mul_lt_mul_of_pos_left hs.2 hc]
          have hlt : x + c * t + -1 * c * s < x₀ := by
            rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hca, show c * a < c * s from mul_lt_mul_of_pos_left hs.1 hc]
          exact ⟨hτ.trans_lt hs.1, hgt.ne', hlt.ne,
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt],
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt]⟩)
      rw [show x + c * t + -1 * c * t = x by ring] at h
      rw [ite_true_eq hτ]; simp only [neg_one_mul, neg_div, sub_neg_eq_add] at h
      rw [show x + c * t + -c * a = x₀ by linarith [hca],
        ite_false_eq (not_le_of_gt hxs) _ _, ite_false_eq (not_le_of_gt hxs) _ _,
        ite_false_eq (lt_irrefl x₀) _ _, ite_false_eq (lt_irrefl x₀) _ _] at h
      rw [h]
    · have hc_lt : c * t < x₀ - x := (lt_div_iff₀' hc).mp (by linarith [not_le.mp hτ])
      have h := char3_const_segment (xInit := x + c * t) hρ hc ht (Or.inr rfl) hpde h2v h2σ
        (fun s hs ↦ ⟨⟨by
              dsimp only
              rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
              linarith [hx.1, show c * s ≤ c * t from mul_le_mul_of_nonneg_left hs.2 hc.le],
            by
              dsimp only
              rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
              linarith [hc_lt, mul_nonneg hc.le hs.1]⟩, hs.1⟩)
        (fun s hs ↦ by
          have hgt : x_s < x + c * t + -1 * c * s := by
            rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hx.1, show c * s < c * t from mul_lt_mul_of_pos_left hs.2 hc]
          have hlt : x + c * t + -1 * c * s < x₀ := by
            rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hc_lt, mul_pos hc hs.1]
          exact ⟨hs.1, hgt.ne', hlt.ne,
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt],
            by rw [ite_false_eq (not_le_of_gt hgt), ite_true_eq hlt]⟩)
      rw [show x + c * t + -1 * c * t = x by ring, mul_zero, add_zero] at h
      have h0_val : (if x + c * t ≤ x_s then rightLimit (fun y ↦ v y 0) x_s else
            if x + c * t < x₀ then v (x + c * t) 0 else leftLimit (fun y ↦ v y 0) x₀) = 0 ∧
          (if x + c * t ≤ x_s then rightLimit (fun y ↦ σ y 0) x_s else
            if x + c * t < x₀ then σ (x + c * t) 0 else leftLimit (fun y ↦ σ y 0) x₀) = 0 := by
        have hlt : x + c * t < x₀ := by linarith [hc_lt]
        split_ifs with h1
        · exact ⟨hv2s_0, hσ2s_0⟩
        · exact hinit _ (not_le.mp h1).ne' hlt.ne
      rw [ite_false_eq hτ]; simp only [neg_one_mul, neg_div, sub_neg_eq_add] at h
      rw [h, h0_val.1, h0_val.2]; ring
  have hJL1 : ∀ x < x_s, ∀ t ≥ 0, riemannLeft ρ c v σ x t =
      S_pos (t - (x_s - x) / c) / (2 * (ρ * c)) +
        if 0 ≤ t - (x₀ - x) / c then jL0 (t - (x₀ - x) / c) else 0 := fun x hx t ht ↦ by
    by_cases hτ : 0 < t - (x_s - x) / c
    · let a := t - (x_s - x) / c
      have hca : c * a = c * t - (x_s - x) := by dsimp [a]; field_simp [hc.ne']
      have ha_le : a ≤ t := by dsimp [a]; linarith [div_nonneg (sub_nonneg.mpr hx.le) hc.le]
      have h := char3_const_segment (xInit := x + c * t) hρ hc ha_le (Or.inr rfl) hpde h1v h1σ
        (fun s hs ↦ ⟨by
            dsimp only; rw [Set.mem_Iic, show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hca, show c * a ≤ c * s from mul_le_mul_of_nonneg_left hs.1 hc.le],
          hτ.le.trans hs.1⟩)
        (fun s hs ↦ by
          have hlt : x + c * t + -1 * c * s < x_s := by
            rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hca, show c * a < c * s from mul_lt_mul_of_pos_left hs.1 hc]
          exact ⟨hτ.trans hs.1, hlt.ne, (hlt.trans hxs).ne,
            ite_true_eq hlt _ _, ite_true_eq hlt _ _⟩)
      rw [show x + c * t + -1 * c * t = x by ring] at h
      simp only [neg_one_mul, neg_div, sub_neg_eq_add] at h
      rw [ite_true_eq hx _ _, ite_true_eq hx _ _, show x + c * t + -c * a = x_s by linarith [hca],
        ite_false_eq (lt_irrefl x_s) _ _, ite_false_eq (lt_irrefl x_s) _ _] at h
      obtain ⟨_, _, hjv, hjσ⟩ := hjs a hτ
      have hv_eq : leftLimit (fun y ↦ v y a) x_s = rightLimit (fun y ↦ v y a) x_s :=
        (sub_eq_zero.mp (by rwa [jumpAt_def] at hjv)).symm
      have hσ_eq : leftLimit (fun y ↦ σ y a) x_s = rightLimit (fun y ↦ σ y a) x_s + S a := by
        rw [jumpAt_def] at hjσ; linarith
      have h2 := hJL2_gen x_s ⟨le_rfl, hxs⟩ a hτ.le
      simp only [le_rfl, ↓reduceIte] at h2
      have haτ : a - τ₀ = t - (x₀ - x) / c := by dsimp [a, τ₀]; ring
      rw [riemannLeft_apply, h, hv_eq, hσ_eq]
      dsimp only [S_pos]; rw [ite_true_eq hτ, ← haτ]
      linear_combination h2
    · have hc_le : c * t ≤ x_s - x := (le_div_iff₀' hc).mp (by linarith [not_lt.mp hτ])
      have h := char3_const_segment (xInit := x + c * t) hρ hc ht (Or.inr rfl) hpde h1v h1σ
        (fun s hs ↦ by
          refine ⟨?_, hs.1⟩
          dsimp only; rw [Set.mem_Iic, show x + c * t + -1 * c * s = x + c * t - c * s by ring]
          linarith [hc_le, mul_nonneg hc.le hs.1])
        (fun s hs ↦ by
          have hlt : x + c * t + -1 * c * s < x_s := by
            rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
            linarith [hc_le, mul_pos hc hs.1]
          exact ⟨hs.1, hlt.ne, (hlt.trans hxs).ne, ite_true_eq hlt _ _, ite_true_eq hlt _ _⟩)
      rw [show x + c * t + -1 * c * t = x by ring, mul_zero, add_zero] at h
      have h0_val : (if x + c * t < x_s then v (x + c * t) 0 else leftLimit (fun y ↦ v y 0) x_s) =
            0 ∧ (if x + c * t < x_s then σ (x + c * t) 0 else
              leftLimit (fun y ↦ σ y 0) x_s) = 0 := by
        split_ifs with h1
        · exact hinit _ h1.ne (h1.trans hxs).ne
        · exact ⟨hv1_0, hσ1_0⟩
      simp only [neg_one_mul, neg_div, sub_neg_eq_add, h0_val.1, h0_val.2] at h
      rw [ite_true_eq hx _ _, ite_true_eq hx _ _] at h
      have hnt : ¬ 0 ≤ t - (x₀ - x) / c := by
        have h1 : (x_s - x) / c < (x₀ - x) / c := div_lt_div_of_pos_right (by linarith) hc
        linarith [not_lt.mp hτ]
      rw [riemannLeft_apply, h, ite_false_eq hnt]; dsimp only [S_pos]; rw [ite_false_eq hτ]; ring
  have hJL3 : ∀ x > x₀, ∀ t ≥ 0, riemannLeft ρ c v σ x t = 0 := fun x hx t ht ↦ by
    have h := char3_const_segment (xInit := x + c * t) hρ hc ht (Or.inr rfl) hpde h3v h3σ
      (fun s hs ↦ ⟨by
          dsimp only; rw [Set.mem_Ici, show x + c * t + -1 * c * s = x + c * t - c * s by ring]
          linarith [hx, show c * s ≤ c * t from mul_le_mul_of_nonneg_left hs.2 hc.le],
        hs.1⟩)
      fun s hs ↦ by
        have hgt : x₀ < x + c * t + -1 * c * s := by
          rw [show x + c * t + -1 * c * s = x + c * t - c * s by ring]
          linarith [hx, show c * s < c * t from mul_lt_mul_of_pos_left hs.2 hc]
        exact ⟨hs.1, (hxs.trans hgt).ne', hgt.ne', ite_true_eq hgt _ _, ite_true_eq hgt _ _⟩
    have hgt0 : x₀ < x + c * t := by linarith [hx, mul_nonneg hc.le ht]
    have h0 := hinit (x + c * t) (hxs.trans hgt0).ne' hgt0.ne'
    rw [show x + c * t + -1 * c * t = x by ring, mul_zero, add_zero] at h
    simp only [neg_one_mul, neg_div, sub_neg_eq_add] at h
    rw [ite_true_eq hx _ _, ite_true_eq hx _ _, ite_true_eq hgt0 _ _, ite_true_eq hgt0 _ _,
      h0.1, h0.2] at h
    simpa [riemannLeft_apply] using h
  have hJL3_tr : ∀ s ≥ 0, rightLimit (fun y ↦ σ y s) x₀ =
      -(ρ * c) * rightLimit (fun y ↦ v y s) x₀ := fun s hs ↦ by
    have h0 := tendsto_nhds_unique (((h3v_lim s hs).add ((h3σ_lim s hs).div_const _)).const_mul
        (1 / 2 : ℝ))
      (tendsto_const_nhds (x := (0 : ℝ)).congr' (by
        filter_upwards [self_mem_nhdsWithin] with y (hy : x₀ < y)
        exact (by simpa [riemannLeft_apply] using hJL3 y hy s hs :
          (1 / 2 : ℝ) * (v y s + σ y s / (ρ * c)) = 0).symm))
    field_simp [hZ.ne'] at h0 ⊢; linarith
  have hJR3 : ∀ x > x₀, ∀ t ≥ 0, riemannRight ρ c v σ x t =
      if 0 ≤ t - (x - x₀) / c then rightLimit (fun y ↦ v y (t - (x - x₀) / c)) x₀ else 0 :=
    fun x hx t ht ↦ by
      by_cases hτ : 0 ≤ t - (x - x₀) / c
      · let a := t - (x - x₀) / c
        have hca : c * a = c * t - (x - x₀) := by dsimp [a]; field_simp [hc.ne']
        have ha_le : a ≤ t := by dsimp [a]; linarith [div_nonneg (sub_nonneg.mpr hx.le) hc.le]
        have h := char3_const_segment (xInit := x - c * t) hρ hc ha_le (Or.inl rfl) hpde h3v h3σ
          (fun s hs ↦ ⟨by
              dsimp only; rw [Set.mem_Ici, show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hca, show c * a ≤ c * s from mul_le_mul_of_nonneg_left hs.1 hc.le],
            hτ.trans hs.1⟩)
          fun s hs ↦ by
            have hgt : x₀ < x - c * t + 1 * c * s := by
              rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hca, show c * a < c * s from mul_lt_mul_of_pos_left hs.1 hc]
            exact ⟨hτ.trans_lt hs.1, (hxs.trans hgt).ne', hgt.ne',
              ite_true_eq hgt _ _, ite_true_eq hgt _ _⟩
        simp only [one_mul, sub_add_cancel] at h
        rw [ite_true_eq hx _ _, ite_true_eq hx _ _, show x - c * t + c * a = x₀ by linarith [hca],
          ite_false_eq (lt_irrefl x₀) _ _, ite_false_eq (lt_irrefl x₀) _ _] at h
        rw [ite_true_eq hτ, riemannRight_apply, h, hJL3_tr a hτ]
        have hcalc : (1 / 2 : ℝ) * (rightLimit (fun y ↦ v y a) x₀ -
            -(ρ * c) * rightLimit (fun y ↦ v y a) x₀ / (ρ * c)) =
            rightLimit (fun y ↦ v y a) x₀ := by
          field_simp [hZ.ne']; ring
        exact hcalc
      · have hc_lt : c * t < x - x₀ := (lt_div_iff₀' hc).mp (by linarith [not_le.mp hτ])
        have h := char3_const_segment (xInit := x - c * t) hρ hc ht (Or.inl rfl) hpde h3v h3σ
          (fun s hs ↦ by
            refine ⟨?_, hs.1⟩
            dsimp only; rw [Set.mem_Ici, show x - c * t + 1 * c * s = x - c * t + c * s by ring]
            linarith [hc_lt, mul_nonneg hc.le hs.1])
          fun s hs ↦ by
            have hgt : x₀ < x - c * t + 1 * c * s := by
              rw [show x - c * t + 1 * c * s = x - c * t + c * s by ring]
              linarith [hc_lt, mul_pos hc hs.1]
            exact ⟨hs.1, (hxs.trans hgt).ne', hgt.ne', ite_true_eq hgt _ _, ite_true_eq hgt _ _⟩
        simp only [one_mul, sub_add_cancel, mul_zero, add_zero] at h
        rw [ite_true_eq hx _ _, ite_true_eq hx _ _] at h
        have h0_val : (if x₀ < x - c * t then v (x - c * t) 0 else
              rightLimit (fun y ↦ v y 0) x₀) = 0 ∧ (if x₀ < x - c * t then σ (x - c * t) 0 else
              rightLimit (fun y ↦ σ y 0) x₀) = 0 := by
          split_ifs with h1
          · exact hinit _ (hxs.trans h1).ne' h1.ne'
          · exact ⟨hv3_0, hσ3_0⟩
        rw [ite_false_eq hτ, riemannRight_apply, h, h0_val.1, h0_val.2]; ring
  refine ⟨hJR1, fun x hx t ht ↦ ?_, fun s hs ↦ ?_, fun x hx t ht ↦ ?_, hJL1, hJL3, hJL3_tr, hJR3,
    ⟨hv3_0, hσ3_0⟩, ⟨hv20_0, hσ20_0⟩⟩
  · have h := hJR2_gen x ⟨hx.1, hx.2.le⟩ t ht
    simpa [riemannRight_apply, not_le_of_gt hx.1, hx.2] using h
  · have h := hJR2_gen x₀ ⟨hxs, le_rfl⟩ s hs
    simpa [not_le_of_gt hxs, τ₀] using h
  · have h := hJL2_gen x ⟨hx.1.le, hx.2⟩ t ht
    simpa [riemannLeft_apply, not_le_of_gt hx.1, hx.2] using h

/-- Existence of one-sided limits at `x_s` from left/middle continuous 3-strip extensions. -/
theorem hasSideLimitsAt_x_s_of_strips {x_s x₀ : ℝ} (hxs : x_s < x₀) {f : ℝ → ℝ → ℝ}
    (h1 : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then f p.1 p.2 else leftLimit (fun y ↦ f y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h2 : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ f y p.2) x_s else
      if p.1 < x₀ then f p.1 p.2 else leftLimit (fun y ↦ f y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0)) :
    ∀ s ≥ 0, HasSideLimitsAt (fun y ↦ f y s) x_s := fun s hs ↦ by
  have hmL : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[<] x_s) (𝓝[Iic x_s ×ˢ Ici 0] (x_s, s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with y hy; exact ⟨hy.le, hs⟩⟩
  have hL := (h1 (x_s, s) ⟨le_rfl, hs⟩).tendsto.comp hmL
  simp only [lt_irrefl, ↓reduceIte] at hL
  have hL' : Tendsto (fun y ↦ f y s) (𝓝[<] x_s) (𝓝 (leftLimit (fun y ↦ f y s) x_s)) :=
    hL.congr' (by filter_upwards [self_mem_nhdsWithin] with y (hy : y < x_s); simp [hy])
  have hmR : Tendsto (fun y : ℝ ↦ (y, s)) (𝓝[>] x_s) (𝓝[Icc x_s x₀ ×ˢ Ici 0] (x_s, s)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds,
      by filter_upwards [Ioo_mem_nhdsGT hxs] with y hy; exact ⟨⟨hy.1.le, hy.2.le⟩, hs⟩⟩
  have hR := (h2 (x_s, s) ⟨⟨le_rfl, hxs.le⟩, hs⟩).tendsto.comp hmR
  simp only [le_rfl, ↓reduceIte] at hR
  have hR' : Tendsto (fun y ↦ f y s) (𝓝[>] x_s) (𝓝 (rightLimit (fun y ↦ f y s) x_s)) :=
    hR.congr' (by filter_upwards [Ioo_mem_nhdsGT hxs] with y hy; simp [not_le_of_gt hy.1, hy.2])
  exact hasSideLimitsAt_iff.mpr ⟨⟨_, hR'⟩, ⟨_, hL'⟩⟩

/-- Continuity on `[0, +∞)` of `s ↦ rightLimit (fun y ↦ f y s) x₀` from the right strip
extension. -/
theorem continuousOn_rightLimit_of_strip3 {x₀ : ℝ} {f : ℝ → ℝ → ℝ}
    (h3 : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then f p.1 p.2 else rightLimit (fun y ↦ f y p.2) x₀) (Ici x₀ ×ˢ Ici 0)) :
    ContinuousOn (fun s ↦ rightLimit (fun y ↦ f y s) x₀) (Ici 0) := by
  have hc := h3.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs ↦ ⟨le_rfl, hs⟩)
  exact hc.congr fun s _ ↦ by simp

/-- Outgoing piecewise traveling wave radiating from `x₀` at speed `c` with profiles `wL`, `wR`. -/
noncomputable def outWave (c x₀ : ℝ) (wL wR : ℝ → ℝ) (x t : ℝ) : ℝ :=
  if x < x₀ then wL (t - (x₀ - x) / c) else wR (t - (x - x₀) / c)

/-- Pointwise evaluation of `outWave`. -/
@[simp] theorem outWave_apply (c x₀ : ℝ) (wL wR : ℝ → ℝ) (x t : ℝ) :
    outWave c x₀ wL wR x t =
      if x < x₀ then wL (t - (x₀ - x) / c) else wR (t - (x - x₀) / c) := by rfl

/-- Side limits, jump, and mean at `x₀` of the sum of an incident `outWave` from `x_s < x₀` and
an outgoing `outWave` at `x₀`. -/
theorem outWave_sum_limits {c x_s x₀ : ℝ} (hxs : x_s < x₀) (uL uR wL wR : ℝ → ℝ)
    (huR : Continuous uR) (hwL : Continuous wL) (hwR : Continuous wR) (t : ℝ) :
    HasSideLimitsAt (fun x ↦ outWave c x_s uL uR x t + outWave c x₀ wL wR x t) x₀ ∧
      rightLimit (fun x ↦ outWave c x_s uL uR x t + outWave c x₀ wL wR x t) x₀ =
        uR (t - (x₀ - x_s) / c) + wR t ∧
      jumpAt (fun x ↦ outWave c x_s uL uR x t + outWave c x₀ wL wR x t) x₀ = wR t - wL t ∧
      meanAt (fun x ↦ outWave c x_s uL uR x t + outWave c x₀ wL wR x t) x₀ =
        uR (t - (x₀ - x_s) / c) + (wR t + wL t) / 2 := by
  have hev : (fun x ↦ outWave c x_s uL uR x t) =ᶠ[𝓝 x₀] fun x ↦ uR (t - (x - x_s) / c) := by
    filter_upwards [Ioi_mem_nhds hxs] with x hx; simp [outWave, not_lt_of_gt hx]
  have hc0 : Continuous fun x ↦ uR (t - (x - x_s) / c) := huR.comp (by fun_prop)
  have hinc : ContinuousAt (fun x ↦ outWave c x_s uL uR x t) x₀ :=
    hc0.continuousAt.congr_of_eventuallyEq hev
  have hinc0 : outWave c x_s uL uR x₀ t = uR (t - (x₀ - x_s) / c) := by
    simp [outWave, not_lt_of_gt hxs]
  have hR0 : Continuous fun x ↦ wR (t - (x - x₀) / c) := hwR.comp (by fun_prop)
  have hL0 : Continuous fun x ↦ wL (t - (x₀ - x) / c) := hwL.comp (by fun_prop)
  have hR : Tendsto (fun x ↦ wR (t - (x - x₀) / c)) (𝓝[>] x₀) (𝓝 (wR t)) := by
    simpa using (hR0.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hL : Tendsto (fun x ↦ wL (t - (x₀ - x) / c)) (𝓝[<] x₀) (𝓝 (wL t)) := by
    simpa using (hL0.continuousAt (x := x₀)).tendsto.mono_left nhdsWithin_le_nhds
  have hsc := hasSideLimitsAt_piecewise (gL := fun x ↦ wL (t - (x₀ - x) / c))
    (gR := fun x ↦ wR (t - (x - x₀) / c)) hR hL
  have htr : Tendsto (fun x ↦ outWave c x_s uL uR x t + outWave c x₀ wL wR x t) (𝓝[>] x₀)
      (𝓝 (uR (t - (x₀ - x_s) / c) + wR t)) := (hinc0 ▸ hinc.tendsto.mono_left nhdsWithin_le_nhds)
    |>.add (rightLimit_piecewise (gL := fun x ↦ wL (t - (x₀ - x) / c)) hR ▸ hsc.tendsto_right)
  have htl : Tendsto (fun x ↦ outWave c x_s uL uR x t + outWave c x₀ wL wR x t) (𝓝[<] x₀)
      (𝓝 (uR (t - (x₀ - x_s) / c) + wL t)) := (hinc0 ▸ hinc.tendsto.mono_left nhdsWithin_le_nhds)
    |>.add (leftLimit_piecewise (gR := fun x ↦ wR (t - (x - x₀) / c)) hL ▸ hsc.tendsto_left)
  refine ⟨hasSideLimitsAt_iff.mpr ⟨⟨_, htr⟩, ⟨_, htl⟩⟩, rightLimit_eq_of_tendsto htr,
    (jumpAt_eq_of_tendsto htr htl).trans (by ring),
    (meanAt_eq_of_tendsto htr htl).trans (by rw [smul_eq_mul]; ring)⟩

/-- Any simple traveling-wave branch solves the homogeneous 1D acoustic PDE locally. -/
theorem traveling_branch_pde {ρ c : ℝ} (hc : 0 < c) {a x₀ x t : ℝ} (ha : a ^ 2 = 1)
    {w : ℝ → ℝ} (hw : Differentiable ℝ w) {v σ : ℝ → ℝ → ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x)
    (hvU : ∀ y ∈ U, ∀ s, v y s = w (s + a * (y - x₀) / c))
    (hσU : ∀ y ∈ U, ∀ s, σ y s = a * (ρ * c) * w (s + a * (y - x₀) / c)) :
    DifferentiableAt ℝ (fun s ↦ v x s) t ∧ DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
      DifferentiableAt ℝ (fun y ↦ v y t) x ∧ DifferentiableAt ℝ (fun s ↦ σ x s) t ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x + 0 ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x := by
  let ξ := t + a * (x - x₀) / c; have hdw := (hw ξ).hasDerivAt; have hxU := mem_of_mem_nhds hU
  have hlt : HasDerivAt (fun s : ℝ ↦ s + a * (x - x₀) / c) 1 t := (hasDerivAt_id t).add_const _
  have hlx : HasDerivAt (fun y : ℝ ↦ t + a * (y - x₀) / c) (a / c) x :=
    (((((hasDerivAt_id x).sub_const x₀).const_mul a).div_const c).const_add t).congr_deriv (by ring)
  have hvt : HasDerivAt (fun s ↦ v x s) (deriv w ξ) t := by
    simp_rw [hvU x hxU]; exact (hdw.comp t hlt).congr_deriv (mul_one _)
  have hσt : HasDerivAt (fun s ↦ σ x s) (a * (ρ * c) * deriv w ξ) t := by
    simp_rw [hσU x hxU]; exact ((hdw.comp t hlt).const_mul (a * (ρ * c))).congr_deriv (by ring)
  have hvx := (hdw.comp x hlx).congr_of_eventuallyEq
    (by filter_upwards [hU] with y hy; exact hvU y hy t)
  have hσx := ((hdw.comp x hlx).const_mul (a * (ρ * c))).congr_of_eventuallyEq
    (by filter_upwards [hU] with y hy; exact hσU y hy t)
  refine ⟨hvt.differentiableAt, hσx.differentiableAt, hvx.differentiableAt, hσt.differentiableAt,
    by rw [hvt.deriv, hσx.deriv]; field_simp [hc.ne']; linear_combination -ρ * deriv w ξ * ha,
    by rw [hσt.deriv, hvx.deriv]; field_simp [hc.ne']⟩

/-- Initial vanishing, off-interface wave-equation, and uniform bounds for an `outWave` pair. -/
theorem outgoing_pair_props {ρ c x₀ Mv : ℝ} (hρ : 0 < ρ) (hc : 0 < c) {wL wR : ℝ → ℝ}
    (hwL : Differentiable ℝ wL) (hwR : Differentiable ℝ wR) (hwL0 : ∀ τ ≤ 0, wL τ = 0)
    (hwR0 : ∀ τ ≤ 0, wR τ = 0) (hwLb : ∀ τ, |wL τ| ≤ Mv) (hwRb : ∀ τ, |wR τ| ≤ Mv) :
    (∀ x : ℝ, outWave c x₀ wL wR x 0 = 0 ∧
      outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x 0 = 0) ∧
    IsWaveFieldOffOn (homogeneousMedium ρ c hρ hc) x₀ (Ioi 0) (fun _ _ ↦ 0) (outWave c x₀ wL wR)
      (outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ)) ∧
    (∀ x ≠ x₀, ∀ t ≥ 0, |outWave c x₀ wL wR x t| ≤ Mv ∧
      |outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x t| ≤ (ρ * c) * Mv) := by
  have hZ : 0 < ρ * c := mul_pos hρ hc; refine ⟨fun x ↦ ?_, ?_, fun x _ t _ ↦ ?_⟩
  · unfold outWave; split_ifs with hx <;> dsimp only
    · rw [hwL0 _ (by linarith [div_pos (sub_pos.mpr hx) hc]), mul_zero]; exact ⟨rfl, rfl⟩
    · rw [hwR0 _ (by linarith [div_nonneg (sub_nonneg.mpr (not_lt.mp hx)) hc.le]), mul_zero]
      exact ⟨rfl, rfl⟩
  · rw [isWaveFieldOffOn_def]; intro x hx t _
    rw [homogeneousMedium_density, homogeneousMedium_youngModulus]
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · exact traveling_branch_pde hc (a := 1) (x₀ := x₀) (by norm_num) hwL (Iio_mem_nhds hlt)
        (fun y (hy : y < x₀) s ↦ by simp only [outWave, hy, ↓reduceIte]; congr 1; ring)
        (fun y (hy : y < x₀) s ↦ by simp only [outWave, hy, ↓reduceIte, one_mul]; congr 2; ring)
    · exact traveling_branch_pde hc (a := -1) (x₀ := x₀) (by norm_num) hwR (Ioi_mem_nhds hgt)
        (fun y (hy : x₀ < y) s ↦ by simp only [outWave, not_lt_of_gt hy, ↓reduceIte]; congr 1; ring)
        (fun y (hy : x₀ < y) s ↦ by
          simp only [outWave, not_lt_of_gt hy, ↓reduceIte, neg_one_mul]; congr 2; ring)
  · unfold outWave; split_ifs <;> dsimp only
    · rw [abs_mul, abs_of_pos hZ]; exact ⟨hwLb _, mul_le_mul_of_nonneg_left (hwLb _) hZ.le⟩
    · rw [abs_mul, abs_neg, abs_of_pos hZ]; exact ⟨hwRb _, mul_le_mul_of_nonneg_left (hwRb _) hZ.le⟩

/-- Any pair `(v, σ)` formed by adding an incident point-source `outWave` at `x_s` and a
scattered `outWave` pair `(wL, wR)` at `x₀` (`x_s < x₀`, causal `C^1` profiles) satisfies all
3-strip PDE, continuity, initial, integrability, and distributional hypotheses. -/
theorem two_outWave_pointSource_hypotheses {ρ c x_s x₀ : ℝ} (hρ : 0 < ρ) (hc : 0 < c)
    (hxs : x_s < x₀) {S wL wR : ℝ → ℝ}
    (hS : Differentiable ℝ S) (hdS : Continuous (deriv S)) (hS0 : ∀ τ ≤ 0, S τ = 0)
    (hwL : Differentiable ℝ wL) (hdwL : Continuous (deriv wL)) (hwL0 : ∀ τ ≤ 0, wL τ = 0)
    (hwR : Differentiable ℝ wR) (hwR0 : ∀ τ ≤ 0, wR τ = 0) :
    let uV : ℝ → ℝ := fun τ ↦ S τ / (2 * (ρ * c))
    let v : ℝ → ℝ → ℝ := fun x t ↦ outWave c x_s uV uV x t + outWave c x₀ wL wR x t
    let σ : ℝ → ℝ → ℝ := fun x t ↦
      outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) x t +
      outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x t
    (∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then v p.1 p.2 else rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then σ p.1 p.2 else rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0) ∧
    (∀ x, x ≠ x_s → x ≠ x₀ → v x 0 = 0 ∧ σ x 0 = 0) ∧
    (∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume x_s b) ∧
    (∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume x_s b) ∧
    (∀ t > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      (∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
      (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x)) = 0) := by
  intro uV v σ
  have hZ : 0 < ρ * c := mul_pos hρ hc
  have huV_d : Differentiable ℝ uV := hS.div_const _
  have hduV_c : Continuous (deriv uV) := by
    have : deriv uV = fun τ ↦ deriv S τ / (2 * (ρ * c)) := funext fun τ ↦
      ((hS τ).hasDerivAt.div_const (2 * (ρ * c))).deriv
    rw [this]; exact hdS.div_const _
  have huV_c : Continuous uV := huV_d.continuous
  have hSc : Continuous S := hS.continuous
  have hwLc : Continuous wL := hwL.continuous
  have hwRc : Continuous wR := hwR.continuous
  have h_out1 : ∀ (x₀' x t : ℝ) (fL fR : ℝ → ℝ), Differentiable ℝ fL → Differentiable ℝ fR →
      x ≠ x₀' → DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ outWave c x₀' fL fR p.1 p.2) (x, t) :=
    fun x₀' x t fL fR hfL hfR hx ↦ by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · refine ((hfL _).comp (x, t)
            (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 - (x₀' - p.1) / c) (x, t)))
            |>.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_fst continuous_const).mem_nhds hlt] with p hp
        simp [outWave, hp]
      · refine ((hfR _).comp (x, t)
            (by fun_prop : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.2 - (p.1 - x₀') / c) (x, t)))
            |>.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hgt] with p hp
        simp [outWave, not_lt_of_gt hp]
  have h_pde1 : ∀ {x₀' x t : ℝ} {fL fR : ℝ → ℝ} (hfL : Differentiable ℝ fL)
      (hfR : Differentiable ℝ fR) (hx : x ≠ x₀'),
      let vf := outWave c x₀' fL fR
      let σf := outWave c x₀' (fun τ ↦ (ρ * c) * fL τ) (fun τ ↦ -(ρ * c) * fR τ)
      DifferentiableAt ℝ (Function.uncurry vf) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σf) (x, t) ∧
      ρ * deriv (fun s ↦ vf x s) t = deriv (fun y ↦ σf y t) x ∧
      deriv (fun s ↦ σf x s) t = ρ * c ^ 2 * deriv (fun y ↦ vf y t) x :=
    fun {x₀' x t fL fR} hfL hfR hx ↦ by
      refine ⟨h_out1 x₀' x t fL fR hfL hfR hx,
        h_out1 x₀' x t _ _ (hfL.const_mul _) (hfR.const_mul _) hx, ?_⟩
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · have hp := traveling_branch_pde hc (a := 1) (x₀ := x₀') (x := x) (t := t) (by norm_num) hfL
          (v := outWave c x₀' fL fR)
          (σ := outWave c x₀' (fun τ ↦ (ρ * c) * fL τ) (fun τ ↦ -(ρ * c) * fR τ))
          (Iio_mem_nhds hlt)
          (fun y (hy : y < x₀') s ↦ by simp only [outWave, hy, ↓reduceIte]; congr 1; ring)
          (fun y (hy : y < x₀') s ↦ by
            simp only [outWave, hy, ↓reduceIte, one_mul]; congr 2; ring)
        exact ⟨by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩
      · have hp := traveling_branch_pde hc (a := -1) (x₀ := x₀') (x := x) (t := t) (by norm_num) hfR
          (v := outWave c x₀' fL fR)
          (σ := outWave c x₀' (fun τ ↦ (ρ * c) * fL τ) (fun τ ↦ -(ρ * c) * fR τ))
          (Ioi_mem_nhds hgt)
          (fun y (hy : x₀' < y) s ↦ by
            simp only [outWave, not_lt_of_gt hy, ↓reduceIte]; congr 1; ring)
          (fun y (hy : x₀' < y) s ↦ by
            simp only [outWave, not_lt_of_gt hy, ↓reduceIte, neg_one_mul]; congr 2; ring)
        exact ⟨by linarith [hp.2.2.2.2.1], hp.2.2.2.2.2⟩
  have hσ_inc_eq : outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) =
      outWave c x_s (fun τ ↦ (ρ * c) * uV τ) (fun τ ↦ -(ρ * c) * uV τ) := by
    ext x t; simp only [outWave, uV]; split_ifs <;> field_simp [hZ.ne']
  have hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x := fun x hxs_ne hx0_ne t _ ↦ by
    obtain ⟨h1a, h1b, h1c, h1d⟩ := h_pde1 (x₀' := x_s) (x := x) (t := t) huV_d huV_d hxs_ne
    obtain ⟨h2a, h2b, h2c, h2d⟩ := h_pde1 (x₀' := x₀) (x := x) (t := t) hwL hwR hx0_ne
    have h1a' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ outWave c x_s uV uV p.1 p.2) (x, t) := h1a
    have h2a' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ outWave c x₀ wL wR p.1 p.2) (x, t) := h2a
    have h1b' : DifferentiableAt ℝ
        (fun p : ℝ × ℝ ↦ outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) p.1 p.2) (x, t) := by
      rw [hσ_inc_eq]; exact h1b
    have h2b' : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦
        outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) p.1 p.2) (x, t) := h2b
    have hx_t : DifferentiableAt ℝ (fun s : ℝ ↦ (x, s)) t := by fun_prop
    have h_xt : DifferentiableAt ℝ (fun y : ℝ ↦ (y, t)) x := by fun_prop
    refine ⟨h1a'.add h2a', h1b'.add h2b', ?_, ?_⟩
    · have d1 : DifferentiableAt ℝ (fun s ↦ outWave c x_s uV uV x s) t := h1a'.comp t hx_t
      have d2 : DifferentiableAt ℝ (fun s ↦ outWave c x₀ wL wR x s) t := h2a'.comp t hx_t
      have d3 : DifferentiableAt ℝ
          (fun y ↦ outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) y t) x := by
        simpa [Function.comp_def] using h1b'.comp x h_xt
      have d4 : DifferentiableAt ℝ
          (fun y ↦ outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) y t) x := by
        simpa [Function.comp_def] using h2b'.comp x h_xt
      rw [show (fun s ↦ v x s) = fun s ↦ outWave c x_s uV uV x s + outWave c x₀ wL wR x s by rfl,
        show (fun y ↦ σ y t) = fun y ↦ outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) y t +
          outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) y t by rfl,
        (d1.hasDerivAt.fun_add d2.hasDerivAt).deriv, (d3.hasDerivAt.fun_add d4.hasDerivAt).deriv]
      rw [← hσ_inc_eq] at h1c; linarith [h1c, h2c]
    · have d1 : DifferentiableAt ℝ
          (fun s ↦ outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) x s) t := h1b'.comp t hx_t
      have d2 : DifferentiableAt ℝ
          (fun s ↦ outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x s) t :=
        h2b'.comp t hx_t
      have d3 : DifferentiableAt ℝ (fun y ↦ outWave c x_s uV uV y t) x := by
        simpa [Function.comp_def] using h1a'.comp x h_xt
      have d4 : DifferentiableAt ℝ (fun y ↦ outWave c x₀ wL wR y t) x := by
        simpa [Function.comp_def] using h2a'.comp x h_xt
      rw [show (fun s ↦ σ x s) = fun s ↦ outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) x s +
          outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x s by rfl,
        show (fun y ↦ v y t) = fun y ↦ outWave c x_s uV uV y t + outWave c x₀ wL wR y t by rfl,
        (d1.hasDerivAt.fun_add d2.hasDerivAt).deriv, (d3.hasDerivAt.fun_add d4.hasDerivAt).deriv]
      rw [← hσ_inc_eq] at h1d; linarith [h1d, h2d]
  have hxs_v : ∀ t, leftLimit (fun x ↦ v x t) x_s = uV t + wL (t - (x₀ - x_s) / c) ∧
      rightLimit (fun x ↦ v x t) x_s = uV t + wL (t - (x₀ - x_s) / c) ∧
      HasSideLimitsAt (fun x ↦ v x t) x_s := fun t ↦ by
    have hL : Tendsto (fun x ↦ v x t) (𝓝[<] x_s) (𝓝 (uV t + wL (t - (x₀ - x_s) / c))) := by
      have hcL : Continuous fun x ↦ uV (t - (x_s - x) / c) + wL (t - (x₀ - x) / c) := by fun_prop
      refine (hcL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < x_s)
      simp [v, outWave, hx, hx.trans hxs]
    have hR : Tendsto (fun x ↦ v x t) (𝓝[>] x_s) (𝓝 (uV t + wL (t - (x₀ - x_s) / c))) := by
      have hcR : Continuous fun x ↦ uV (t - (x - x_s) / c) + wL (t - (x₀ - x) / c) := by fun_prop
      refine (hcR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
      filter_upwards [Ioo_mem_nhdsGT hxs] with x hx
      simp [v, outWave, not_lt_of_gt hx.1, hx.2]
    exact ⟨leftLimit_eq_of_tendsto hL, rightLimit_eq_of_tendsto hR,
      hasSideLimitsAt_iff.mpr ⟨⟨_, hR⟩, ⟨_, hL⟩⟩⟩
  have hxs_σ : ∀ t, leftLimit (fun x ↦ σ x t) x_s = S t / 2 + (ρ * c) * wL (t - (x₀ - x_s) / c) ∧
      rightLimit (fun x ↦ σ x t) x_s = -S t / 2 + (ρ * c) * wL (t - (x₀ - x_s) / c) ∧
      HasSideLimitsAt (fun x ↦ σ x t) x_s := fun t ↦ by
    have hL : Tendsto (fun x ↦ σ x t) (𝓝[<] x_s)
        (𝓝 (S t / 2 + (ρ * c) * wL (t - (x₀ - x_s) / c))) := by
      have hcL : Continuous fun x ↦ S (t - (x_s - x) / c) / 2 +
          (ρ * c) * wL (t - (x₀ - x) / c) := by fun_prop
      refine (hcL.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
      filter_upwards [self_mem_nhdsWithin] with x (hx : x < x_s)
      simp [σ, outWave, hx, hx.trans hxs]
    have hR : Tendsto (fun x ↦ σ x t) (𝓝[>] x_s)
        (𝓝 (-S t / 2 + (ρ * c) * wL (t - (x₀ - x_s) / c))) := by
      have hcR : Continuous fun x ↦ -S (t - (x - x_s) / c) / 2 +
          (ρ * c) * wL (t - (x₀ - x) / c) := by fun_prop
      refine (hcR.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_ |>.trans (by simp)
      filter_upwards [Ioo_mem_nhdsGT hxs] with x hx
      simp [σ, outWave, not_lt_of_gt hx.1, hx.2]
    exact ⟨leftLimit_eq_of_tendsto hL, rightLimit_eq_of_tendsto hR,
      hasSideLimitsAt_iff.mpr ⟨⟨_, hR⟩, ⟨_, hL⟩⟩⟩
  have hx0_v := outWave_sum_limits (c := c) hxs uV uV wL wR huV_c hwLc hwRc
  have hx0_vL : ∀ t, leftLimit (fun x ↦ v x t) x₀ = uV (t - (x₀ - x_s) / c) + wL t := fun t ↦ by
    have h := (hx0_v t).1.tendsto_left
    have hsum : leftLimit (fun x ↦ outWave c x_s uV uV x t + outWave c x₀ wL wR x t) x₀ =
        uV (t - (x₀ - x_s) / c) + wL t := by
      have := (hx0_v t).2.1; have := (hx0_v t).2.2.1; simp only [jumpAt_def] at *; linarith
    exact (leftLimit_eq_of_tendsto h).trans hsum
  have hx0_σ := fun t ↦ outWave_sum_limits (c := c) hxs (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2)
    (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ)
    (hSc.neg.div_const 2) (continuous_const.mul hwLc) (continuous_const.mul hwRc) t
  have hx0_σL : ∀ t, leftLimit (fun x ↦ σ x t) x₀ =
      -S (t - (x₀ - x_s) / c) / 2 + (ρ * c) * wL t := fun t ↦ by
    have h := (hx0_σ t).1.tendsto_left
    have hsum : leftLimit (fun x ↦ σ x t) x₀ =
        -S (t - (x₀ - x_s) / c) / 2 + (ρ * c) * wL t := by
      have := (hx0_σ t).2.1; have := (hx0_σ t).2.2.1; simp only [jumpAt_def] at *; linarith
    exact (leftLimit_eq_of_tendsto h).trans hsum
  have h1v : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        uV (p.2 - (x_s - p.1) / c) + wL (p.2 - (x₀ - p.1) / c)) (by fun_prop) fun p hp ↦ by
      rcases eq_or_lt_of_le hp.1 with hEq | hlt
      · simp [hEq, (hxs_v p.2).1]
      · simp [hlt, hlt.trans hxs, v, outWave]
  have h1σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        S (p.2 - (x_s - p.1) / c) / 2 + (ρ * c) * wL (p.2 - (x₀ - p.1) / c))
      (by fun_prop) fun p hp ↦ by
      rcases eq_or_lt_of_le hp.1 with hEq | hlt
      · simp [hEq, (hxs_σ p.2).1]
      · simp [hlt, hlt.trans hxs, σ, outWave]
  have h2v : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        uV (p.2 - (p.1 - x_s) / c) + wL (p.2 - (x₀ - p.1) / c)) (by fun_prop) fun p hp ↦ by
      rcases eq_or_lt_of_le hp.1.1 with hEq | hgt
      · simp [← hEq, (hxs_v p.2).2.1]
      · rcases eq_or_lt_of_le hp.1.2 with hEq0 | hlt0
        · simp [hEq0, not_le_of_gt hxs, hx0_vL p.2]
        · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hlt0, v, outWave]
  have h2σ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        -S (p.2 - (p.1 - x_s) / c) / 2 + (ρ * c) * wL (p.2 - (x₀ - p.1) / c))
      (by fun_prop) fun p hp ↦ by
      rcases eq_or_lt_of_le hp.1.1 with hEq | hgt
      · simp [← hEq, (hxs_σ p.2).2.1]
      · rcases eq_or_lt_of_le hp.1.2 with hEq0 | hlt0
        · simp [hEq0, not_le_of_gt hxs, hx0_σL p.2]
        · simp [not_le_of_gt hgt, not_lt_of_gt hgt, hlt0, σ, outWave]
  have h3v : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then v p.1 p.2 else rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        uV (p.2 - (p.1 - x₀) / c - (x₀ - x_s) / c) + wR (p.2 - (p.1 - x₀) / c))
      (by fun_prop) fun p hp ↦ by
      rcases eq_or_lt_of_le hp.1 with hEq | hgt
      · dsimp only; rw [← hEq, ite_eq_right (lt_irrefl x₀), sub_self, zero_div, sub_zero]
        dsimp only [v]; rw [(hx0_v p.2).2.1]
      · dsimp only; rw [show p.2 - (p.1 - x₀) / c - (x₀ - x_s) / c = p.2 - (p.1 - x_s) / c by ring]
        simp [hgt, not_lt_of_gt (hxs.trans hgt), not_lt_of_gt hgt, v, outWave]
  have h3σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then σ p.1 p.2 else rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0) :=
    ContinuousOn.congr (f := fun p : ℝ × ℝ ↦
        -S (p.2 - (p.1 - x₀) / c - (x₀ - x_s) / c) / 2 + -(ρ * c) * wR (p.2 - (p.1 - x₀) / c))
      (by fun_prop) fun p hp ↦ by
      rcases eq_or_lt_of_le hp.1 with hEq | hgt
      · dsimp only; rw [← hEq, ite_eq_right (lt_irrefl x₀), sub_self, zero_div, sub_zero]
        dsimp only [σ]; rw [(hx0_σ p.2).2.1]
      · dsimp only; rw [show p.2 - (p.1 - x₀) / c - (x₀ - x_s) / c = p.2 - (p.1 - x_s) / c by ring]
        simp [hgt, not_lt_of_gt (hxs.trans hgt), not_lt_of_gt hgt, σ, outWave]
  have hinit : ∀ x, x ≠ x_s → x ≠ x₀ → v x 0 = 0 ∧ σ x 0 = 0 := fun x _ _ ↦ by
    have hi : outWave c x_s uV uV x 0 = 0 ∧
        outWave c x_s (fun τ ↦ S τ / 2) (fun τ ↦ -S τ / 2) x 0 = 0 := by
      simp only [outWave]; split_ifs with h
      · have h0 : 0 - (x_s - x) / c ≤ 0 := by linarith [div_pos (sub_pos.mpr h) hc]
        dsimp only [uV]; rw [hS0 _ h0]; norm_num
      · have h0 : 0 - (x - x_s) / c ≤ 0 := by
          linarith [div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hc.le]
        dsimp only [uV]; rw [hS0 _ h0]; norm_num
    have hs : outWave c x₀ wL wR x 0 = 0 ∧
        outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x 0 = 0 := by
      simp only [outWave]; split_ifs with h
      · have h0 : 0 - (x₀ - x) / c ≤ 0 := by linarith [div_pos (sub_pos.mpr h) hc]
        rw [hwL0 _ h0, mul_zero]; exact ⟨rfl, rfl⟩
      · have h0 : 0 - (x - x₀) / c ≤ 0 := by
          linarith [div_nonneg (sub_nonneg.mpr (not_lt.mp h)) hc.le]
        rw [hwR0 _ h0, mul_zero]; exact ⟨rfl, rfl⟩
    exact ⟨by dsimp only [v]; rw [hi.1, hs.1, zero_add],
      by dsimp only [σ]; rw [hi.2, hs.2, zero_add]⟩
  have hae : ∀ x₀' : ℝ, ∀ᵐ x ∂volume, x ≠ x₀' :=
    fun x₀' ↦ compl_mem_ae_iff.mpr (measure_singleton x₀')
  have hvt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume x_s b :=
    fun t _ a b ha hb hb0 ↦ by
      let fL : ℝ → ℝ := fun x ↦ deriv uV (t - (x_s - x) / c) + deriv wL (t - (x₀ - x) / c)
      let fR : ℝ → ℝ := fun x ↦ deriv uV (t - (x - x_s) / c) + deriv wL (t - (x₀ - x) / c)
      have hfL : Continuous fL := (hduV_c.comp (by fun_prop)).add (hdwL.comp (by fun_prop))
      have hfR : Continuous fR := (hduV_c.comp (by fun_prop)).add (hdwL.comp (by fun_prop))
      refine ⟨(hfL.intervalIntegrable a x_s).congr_ae ?_,
        (hfR.intervalIntegrable x_s b).congr_ae ?_⟩
      · filter_upwards [ae_restrict_of_ae (hae x_s), ae_restrict_mem measurableSet_uIoc] with
          x hx hmem
        rw [uIoc_of_le ha.le] at hmem
        have hxs_lt : x < x_s := lt_of_le_of_ne hmem.2 hx
        have hd : HasDerivAt (fun s ↦ v x s) (fL x) t := by
          simpa [v, outWave, hxs_lt, hxs_lt.trans hxs] using
            ((huV_d _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).fun_add
              ((hwL _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _))
        exact hd.deriv.symm
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hmem
        rw [uIoc_of_le hb.le] at hmem
        have hlt0 : x < x₀ := hmem.2.trans_lt hb0
        have hd : HasDerivAt (fun s ↦ v x s) (fR x) t := by
          simpa [v, outWave, not_lt_of_gt hmem.1, hlt0] using
            ((huV_d _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).fun_add
              ((hwL _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _))
        exact hd.deriv.symm
  have hσt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume x_s b :=
    fun t _ a b ha hb hb0 ↦ by
      let gL : ℝ → ℝ :=
        fun x ↦ deriv S (t - (x_s - x) / c) / 2 + (ρ * c) * deriv wL (t - (x₀ - x) / c)
      let gR : ℝ → ℝ :=
        fun x ↦ -deriv S (t - (x - x_s) / c) / 2 + (ρ * c) * deriv wL (t - (x₀ - x) / c)
      have hgL : Continuous gL :=
        ((hdS.comp (by fun_prop)).div_const 2).add (continuous_const.mul (hdwL.comp (by fun_prop)))
      have hgR : Continuous gR :=
        ((hdS.comp (by fun_prop)).neg.div_const 2).add
          (continuous_const.mul (hdwL.comp (by fun_prop)))
      refine ⟨(hgL.intervalIntegrable a x_s).congr_ae ?_,
        (hgR.intervalIntegrable x_s b).congr_ae ?_⟩
      · filter_upwards [ae_restrict_of_ae (hae x_s), ae_restrict_mem measurableSet_uIoc] with
          x hx hmem
        rw [uIoc_of_le ha.le] at hmem
        have hxs_lt : x < x_s := lt_of_le_of_ne hmem.2 hx
        have hd : HasDerivAt (fun s ↦ σ x s) (gL x) t := by
          simpa [σ, outWave, hxs_lt, hxs_lt.trans hxs] using
            (((hS _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).div_const 2).fun_add
              (((hwL _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).const_mul (ρ * c))
        exact hd.deriv.symm
      · filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hmem
        rw [uIoc_of_le hb.le] at hmem
        have hlt0 : x < x₀ := hmem.2.trans_lt hb0
        have hd : HasDerivAt (fun s ↦ σ x s) (gR x) t := by
          simpa [σ, outWave, not_lt_of_gt hmem.1, hlt0] using
            ((((hS _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).fun_neg).div_const 2
              ).fun_add
              (((hwL _).hasDerivAt.comp t ((hasDerivAt_id t).sub_const _)).const_mul (ρ * c))
        exact hd.deriv.symm
  have hdist : ∀ t > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      (∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
      (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x)) = 0 :=
    fun t ht ↦ by
      have hpdeL : ∀ x < x₀, x ≠ x_s →
          DifferentiableAt ℝ (fun y ↦ v y t) x ∧ DifferentiableAt ℝ (fun y ↦ σ y t) x ∧
          ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
          deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x := fun x hx0 hnes ↦ by
        obtain ⟨hdv, hdσ, hp1, hp2⟩ := hpde x hnes hx0.ne t ht
        have h_xt : DifferentiableAt ℝ (fun y : ℝ ↦ (y, t)) x := by fun_prop
        have hdv_x : DifferentiableAt ℝ (fun y ↦ v y t) x := by
          simpa [Function.comp_def] using hdv.comp x h_xt
        have hdσ_x : DifferentiableAt ℝ (fun y ↦ σ y t) x := by
          simpa [Function.comp_def] using hdσ.comp x h_xt
        exact ⟨hdv_x, hdσ_x, hp1, hp2⟩
      have hjv : jumpAt (fun x ↦ v x t) x_s = 0 := by
        rw [jumpAt_def, (hxs_v t).1, (hxs_v t).2.1, sub_self]
      have hjσ : jumpAt (fun x ↦ σ x t) x_s = -S t := by
        rw [jumpAt_def, (hxs_σ t).1, (hxs_σ t).2.1]; ring
      exact (pointSource_distributional_eq_iff hρ hc hxs hpdeL ⟨(hxs_v t).2.2, (hxs_σ t).2.2⟩
        (hvt_int t ht) (hσt_int t ht)).mpr ⟨(hxs_v t).2.2, (hxs_σ t).2.2, hjv, hjσ⟩
  exact ⟨hpde, h1v, h1σ, h2v, h2σ, h3v, h3σ, hinit, hvt_int, hσt_int, hdist⟩

/-- Reconstructs any causal 3-strip solution `(v, σ)` driven by `δ(x - x_s) S(t)` from canonical
left- and right-going outgoing scattered profiles `(wL, wR)` at `x₀`, and derives uniform
scattered and total field bounds. -/
theorem three_strip_pointSource_recon_and_bounds {ρ c x₀ x_s B Mw : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hxs : x_s < x₀) {S wL wR : ℝ → ℝ}
    (hSB : ∀ t ≥ 0, |S t| ≤ B) (hwL_neg : ∀ τ ≤ 0, wL τ = 0) (hwR_neg : ∀ τ ≤ 0, wR τ = 0)
    (hwLb : ∀ τ : ℝ, |wL τ| ≤ Mw) (hwRb : ∀ τ : ℝ, |wR τ| ≤ Mw)
    {v σ : ℝ → ℝ → ℝ}
    (hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (h1v : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h1σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h2v : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h2σ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h3v : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then v p.1 p.2 else rightLimit (fun y ↦ v y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (h3σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if x₀ < p.1 then σ p.1 p.2 else rightLimit (fun y ↦ σ y p.2) x₀) (Ici x₀ ×ˢ Ici 0))
    (hinit : ∀ x, x ≠ x_s → x ≠ x₀ → v x 0 = 0 ∧ σ x 0 = 0)
    (hjs : ∀ t > 0, HasPointSourceJumpAt x_s S v σ t)
    (hjL0 : ∀ s ≥ 0, (1 / 2 : ℝ) *
      (leftLimit (fun y ↦ v y s) x₀ + leftLimit (fun y ↦ σ y s) x₀ / (ρ * c)) = wL s)
    (hvR_eq : ∀ s ≥ 0, rightLimit (fun y ↦ v y s) x₀ =
      (if 0 < s - (x₀ - x_s) / c then S (s - (x₀ - x_s) / c) else 0) / (2 * (ρ * c)) + wR s) :
    let S_pos : ℝ → ℝ := fun τ ↦ if 0 < τ then S τ else 0
    let uV : ℝ → ℝ := fun τ ↦ S_pos τ / (2 * (ρ * c))
    (∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      v x t = outWave c x_s uV uV x t + outWave c x₀ wL wR x t ∧
      σ x t = outWave c x_s (fun τ ↦ S_pos τ / 2) (fun τ ↦ -S_pos τ / 2) x t +
        outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x t) ∧
    (∃ Mv Mσ MtV Mtσ : ℝ, ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      |v x t - outWave c x_s uV uV x t| ≤ Mv ∧
      |σ x t - outWave c x_s (fun τ ↦ S_pos τ / 2) (fun τ ↦ -S_pos τ / 2) x t| ≤ Mσ ∧
      |v x t| ≤ MtV ∧ |σ x t| ≤ Mtσ) := by
  intro S_pos uV
  have hZ : 0 < ρ * c := mul_pos hρ hc
  obtain ⟨hJR1, hJR2, _, hJL2, hJL1, hJL3, _, hJR3, _, _⟩ :=
    three_strip_char_transport hρ hc hxs hpde h1v h1σ h2v h2σ h3v h3σ hinit hjs
  have hrecon : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t ≥ 0,
      v x t = outWave c x_s uV uV x t + outWave c x₀ wL wR x t ∧
      σ x t = outWave c x_s (fun τ ↦ S_pos τ / 2) (fun τ ↦ -S_pos τ / 2) x t +
        outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x t :=
    fun x hxs_ne hx0_ne t ht ↦ by
      have hV := vel_eq_riemannRight_add_riemannLeft ρ c v σ x t
      have hSig := stress_eq_riemannLeft_sub_riemannRight hρ.ne' hc.ne' v σ x t
      rcases lt_or_gt_of_ne hx0_ne with hx0_lt | hx0_gt
      · have hsc_eq : (if 0 ≤ t - (x₀ - x) / c then (1 / 2 : ℝ) *
              (leftLimit (fun y ↦ v y (t - (x₀ - x) / c)) x₀ +
                leftLimit (fun y ↦ σ y (t - (x₀ - x) / c)) x₀ / (ρ * c)) else 0) =
            wL (t - (x₀ - x) / c) := by
          split_ifs with hτ
          · exact hjL0 _ hτ
          · exact (hwL_neg _ (le_of_not_ge hτ)).symm
        rcases lt_or_gt_of_ne hxs_ne with hxs_lt | hxs_gt
        · rw [hJR1 x hxs_lt t ht, hJL1 x hxs_lt t ht, hsc_eq] at hV hSig
          refine ⟨?_, ?_⟩
          · simp only [outWave, ite_true_eq hxs_lt, ite_true_eq hx0_lt]
            rw [hV]; dsimp only [S_pos, uV]; field_simp [hZ.ne']; ring
          · simp only [outWave, ite_true_eq hxs_lt, ite_true_eq hx0_lt]
            rw [hSig]; dsimp only [S_pos]; field_simp [hZ.ne']; ring
        · rw [hJR2 x ⟨hxs_gt, hx0_lt⟩ t ht, hJL2 x ⟨hxs_gt, hx0_lt⟩ t ht, hsc_eq] at hV hSig
          refine ⟨?_, ?_⟩
          · simp only [outWave, ite_false_eq (not_lt_of_gt hxs_gt), ite_true_eq hx0_lt]
            rw [hV]
          · simp only [outWave, ite_false_eq (not_lt_of_gt hxs_gt), ite_true_eq hx0_lt]
            rw [hSig]; dsimp only [S_pos]; field_simp [hZ.ne']
      · have hr_eq : (if 0 ≤ t - (x - x₀) / c then
              rightLimit (fun y ↦ v y (t - (x - x₀) / c)) x₀ else 0) =
            uV (t - (x - x_s) / c) + wR (t - (x - x₀) / c) := by
          have harg : t - (x - x₀) / c - (x₀ - x_s) / c = t - (x - x_s) / c := by ring
          split_ifs with hτ
          · rw [hvR_eq _ hτ, harg]
          · have hnt : t - (x - x_s) / c ≤ 0 := by
              have hle : (x₀ - x_s) / c ≥ 0 := div_nonneg (sub_nonneg.mpr hxs.le) hc.le
              linarith [not_le.mp hτ]
            have hS0 : uV (t - (x - x_s) / c) = 0 := by
              dsimp only [uV, S_pos]
              rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hnt)), zero_div]
            rw [hS0, hwR_neg _ (le_of_not_ge hτ), zero_add]
        rw [hJR3 x hx0_gt t ht, hJL3 x hx0_gt t ht, hr_eq] at hV hSig
        refine ⟨?_, ?_⟩
        · simp only [outWave, ite_false_eq (not_lt_of_gt (hxs.trans hx0_gt)),
            ite_false_eq (not_lt_of_gt hx0_gt)]
          rw [hV]; dsimp only [S_pos, uV]; field_simp [hZ.ne']; ring
        · simp only [outWave, ite_false_eq (not_lt_of_gt (hxs.trans hx0_gt)),
            ite_false_eq (not_lt_of_gt hx0_gt)]
          rw [hSig]; dsimp only [S_pos, uV]; field_simp [hZ.ne']; ring
  let B₀ := max B 0
  have hS_pos_b : ∀ τ : ℝ, |S_pos τ| ≤ B₀ := fun τ ↦ by
    dsimp only [S_pos, B₀]; split_ifs with hτ
    · exact (hSB τ hτ.le).trans (le_max_left B 0)
    · rw [abs_zero]; exact le_max_right B 0
  let Bi := B₀ / (2 * (ρ * c))
  refine ⟨hrecon, Mw, (ρ * c) * Mw, Bi + Mw, B₀ / 2 + (ρ * c) * Mw,
      fun x hxs_ne hx0_ne t ht ↦ ?_⟩
  obtain ⟨hv_eq_x, hσ_eq_x⟩ := hrecon x hxs_ne hx0_ne t ht
  have hsc_v : |outWave c x₀ wL wR x t| ≤ Mw := by
    dsimp only [outWave]; split_ifs <;> [exact hwLb _; exact hwRb _]
  have hsc_σ : |outWave c x₀ (fun τ ↦ (ρ * c) * wL τ) (fun τ ↦ -(ρ * c) * wR τ) x t| ≤
      (ρ * c) * Mw := by
    dsimp only [outWave]; split_ifs
    · rw [abs_mul, abs_of_pos hZ]; exact mul_le_mul_of_nonneg_left (hwLb _) hZ.le
    · rw [abs_mul, abs_neg, abs_of_pos hZ]; exact mul_le_mul_of_nonneg_left (hwRb _) hZ.le
  have hinc_v : |outWave c x_s uV uV x t| ≤ Bi := by
    dsimp only [outWave, uV, Bi]; split_ifs <;>
      · rw [abs_div, abs_of_pos (mul_pos two_pos hZ)]
        exact div_le_div_of_nonneg_right (hS_pos_b _) (mul_pos two_pos hZ).le
  have hinc_σ : |outWave c x_s (fun τ ↦ S_pos τ / 2) (fun τ ↦ -S_pos τ / 2) x t| ≤ B₀ / 2 := by
    dsimp only [outWave]; split_ifs
    · rw [abs_div, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (hS_pos_b _) two_pos.le
    · rw [abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num]
      exact div_le_div_of_nonneg_right (hS_pos_b _) two_pos.le
  refine ⟨by rw [hv_eq_x, add_sub_cancel_left]; exact hsc_v,
    by rw [hσ_eq_x, add_sub_cancel_left]; exact hsc_σ,
    by rw [hv_eq_x]; exact (abs_add_le _ _).trans (add_le_add hinc_v hsc_v),
    by rw [hσ_eq_x]; exact (abs_add_le _ _).trans (add_le_add hinc_σ hsc_σ)⟩

/-- Three-strip regularity and distributional point-source forcing `δ(x - x_s) S(t)` imply
the point-source jump condition `HasPointSourceJumpAt x_s S v σ t` for all `t > 0`. -/
theorem pointSource_strips_hasPointSourceJump {ρ c x₀ x_s : ℝ}
    (hρ : 0 < ρ) (hc : 0 < c) (hxs : x_s < x₀) {S : ℝ → ℝ} {v σ : ℝ → ℝ → ℝ}
    (hpde : ∀ x, x ≠ x_s → x ≠ x₀ → ∀ t > 0,
      DifferentiableAt ℝ (Function.uncurry v) (x, t) ∧
      DifferentiableAt ℝ (Function.uncurry σ) (x, t) ∧
      ρ * deriv (fun s ↦ v x s) t = deriv (fun y ↦ σ y t) x ∧
      deriv (fun s ↦ σ x s) t = ρ * c ^ 2 * deriv (fun y ↦ v y t) x)
    (h1v : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h1σ : ContinuousOn (fun p : ℝ × ℝ ↦
      if p.1 < x_s then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x_s) (Iic x_s ×ˢ Ici 0))
    (h2v : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ v y p.2) x_s else
      if p.1 < x₀ then v p.1 p.2 else leftLimit (fun y ↦ v y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (h2σ : ContinuousOn (fun p : ℝ × ℝ ↦ if p.1 ≤ x_s then rightLimit (fun y ↦ σ y p.2) x_s else
      if p.1 < x₀ then σ p.1 p.2 else leftLimit (fun y ↦ σ y p.2) x₀) (Icc x_s x₀ ×ˢ Ici 0))
    (hvt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ v x s) t) volume x_s b)
    (hσt_int : ∀ t > 0, ∀ a b : ℝ, a < x_s → x_s < b → b < x₀ →
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume a x_s ∧
      IntervalIntegrable (fun x ↦ deriv (fun s ↦ σ x s) t) volume x_s b)
    (hdist : ∀ t > 0, ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Iio x₀ →
      (∫ x : ℝ, (ρ * deriv (fun s ↦ v x s) t * φ x + σ x t * deriv φ x)) = S t * φ x_s ∧
      (∫ x : ℝ, (deriv (fun s ↦ σ x s) t * φ x + ρ * c ^ 2 * v x t * deriv φ x)) = 0) :
    ∀ t > 0, HasPointSourceJumpAt x_s S v σ t := fun t ht ↦ by
  refine (pointSource_distributional_eq_iff hρ hc hxs (fun x hx0 hnes ↦ ?_)
    ⟨hasSideLimitsAt_x_s_of_strips hxs h1v h2v t ht.le,
      hasSideLimitsAt_x_s_of_strips hxs h1σ h2σ t ht.le⟩
    (hvt_int t ht) (hσt_int t ht)).mp (hdist t ht)
  obtain ⟨hdv, hdσ, hp1, hp2⟩ := hpde x hnes hx0.ne t ht
  have h_xt : DifferentiableAt ℝ (fun y : ℝ ↦ (y, t)) x := by fun_prop
  exact ⟨by simpa [Function.comp_def] using hdv.comp x h_xt,
    by simpa [Function.comp_def] using hdσ.comp x h_xt, hp1, hp2⟩

end Papers.arxiv_2503_23129
