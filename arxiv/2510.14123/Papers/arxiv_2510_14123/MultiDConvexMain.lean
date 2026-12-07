module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Carrillo, Young-Pil Choi, Dowan Koo,
   Oliver Tse, "Exponential and algebraic decay in Euler--alignment system with nonlocal
   interaction forces", arXiv:2510.14123, https://arxiv.org/abs/2510.14123v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Papers.arxiv_2510_14123.Defs
public import Papers.arxiv_2510_14123.MultiDConvex
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Order.Monotone
import Papers.arxiv_2510_14123.LagrangianBridgeMultiD
import Papers.arxiv_2510_14123.WassersteinBridge

/-!
# Multi-Dimensional Singular Decay and Main Eulerian Convergence (`Theorem 1.3`)

Algebraic decay in arbitrary spatial dimension `d ≥ 1` for weakly singular radial communication
weights (`Proposition 6.1(ii)`, `LT_hydro_final_v2.tex:2467-2481`) and the main multi-dimensional
Eulerian convergence theorem (`Theorem 1.3`) of José A. Carrillo, Young-Pil Choi,
Dowan Koo, and Oliver Tse, *Exponential and algebraic decay in Euler--alignment system with
nonlocal interaction forces* (`arXiv:2510.14123`, Sections 1.1.3, 6.2, and 6.3).

## Main declarations

- `phiWeightEnergyMultiD`, `phiWeightEnergyMultiD_def`, `phiWeightEnergyMultiD_apply`:
  the singular radial weight potential functional `E_ψ(t) = ∬ (∫_0^{‖Δη‖} s φ(s) ds) dμ₀ dμ₀`.
- `prop_6_1_ii`: Proposition 6.1(ii) (`LT_hydro_final_v2.tex:2467-2481`), algebraic decay
  `L(t) ≤ C (1 + t)^{-(2 - α)/α}` for weakly singular communication weights `φ(r) ≤ B r^{-α}`
  near `0` (`0 < α < 2`) with positive lower bound `ψ_m`.
- `thm_1_3_i`, `thm_1_3_ii`: Theorem 1.3(i)–(ii), linear center-of-mass
  motion and exponential / algebraic convergence of `W_2(ρ(t), δ_{η_c(t)}) + ‖u(t) - u_∞‖_{L^2}`
  for classical multi-dimensional Eulerian solutions.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2510_14123

/-! ### Section 1: Singular radial weight potential and its regularity -/

/-- Multi-dimensional singular communication weight energy functional `E_ψ(t)` (Section 6.2):
`E_ψ(t) = ∬ (∫_0^{‖η(t, x) - η(t, y)‖} s φ(s) ds) dμ₀(x) dμ₀(y)`. -/
noncomputable def phiWeightEnergyMultiD {d : ℕ} (φ : ℝ → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) : ℝ :=
  ∫ p, phiWeightIntegral φ ‖η t p.1 - η t p.2‖ ∂(μ₀.prod μ₀)

/-- Unfolding identity for `phiWeightEnergyMultiD`. -/
theorem phiWeightEnergyMultiD_def {d : ℕ} (φ : ℝ → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    phiWeightEnergyMultiD φ μ₀ η =
      fun t ↦ ∫ p, phiWeightIntegral φ ‖η t p.1 - η t p.2‖ ∂(μ₀.prod μ₀) := by
  rfl

/-- Pointwise evaluation of `phiWeightEnergyMultiD`. -/
@[simp]
theorem phiWeightEnergyMultiD_apply {d : ℕ} (φ : ℝ → ℝ)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
    (η : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    phiWeightEnergyMultiD φ μ₀ η t =
      ∫ p, phiWeightIntegral φ ‖η t p.1 - η t p.2‖ ∂(μ₀.prod μ₀) := by
  rfl

private lemma aestronglyMeasurable_mul_phi_Ioc {φ : ℝ → ℝ} (hφ : IsCommWeight φ) {a b : ℝ}
    (ha : 0 ≤ a) :
    AEStronglyMeasurable (fun s : ℝ ↦ s * φ s) (volume.restrict (Set.Ioc a b)) := by
  refine (measurable_id.mul (hφ.measurable_comp_norm (E := ℝ))).aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  dsimp only [Pi.mul_apply, id_eq]
  rw [Real.norm_of_nonneg (ha.trans hs.1.le)]

private lemma intervalIntegrable_mul_phi {φ : ℝ → ℝ} (hφ : IsCommWeight φ) {α R B : ℝ}
    (hα2 : α < 2) (hR : 0 < R)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) {r : ℝ} (hr : 0 ≤ r) :
    IntervalIntegrable (fun s ↦ s * φ s) volume 0 r := by
  have hφ' := (isCommWeight_iff φ).mp hφ
  set u := min r R
  have hu0 : 0 ≤ u := le_min hr hR.le
  have h1 : IntervalIntegrable (fun s ↦ s * φ s) volume 0 u := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hu0]
    have hdom : IntegrableOn (fun s : ℝ ↦ B * s ^ (1 - α)) (Set.Ioc 0 u) volume :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul B
    refine hdom.mono' (aestronglyMeasurable_mul_phi_Ioc hφ le_rfl) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [Real.norm_of_nonneg (mul_nonneg hs.1.le (hφ'.1 s hs.1.le))]
    calc s * φ s ≤ s * (B * s ^ (-α)) :=
          mul_le_mul_of_nonneg_left (hup s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) hs.1.le
      _ = B * (s ^ (1 : ℝ) * s ^ (-α)) := by rw [Real.rpow_one]; ring
      _ = B * s ^ (1 - α) := by rw [← Real.rpow_add hs.1, sub_eq_add_neg]
  have h2 : IntervalIntegrable (fun s ↦ s * φ s) volume u r := by
    by_cases hrR : r ≤ R
    · rw [show u = r from min_eq_left hrR]
    · have hRr : R ≤ r := le_of_not_ge hrR
      rw [show u = R from min_eq_right hRr, intervalIntegrable_iff_integrableOn_Ioc_of_le hRr]
      refine (integrableOn_const (C := r * φ R) (hs := measure_Ioc_lt_top.ne)).mono'
        (aestronglyMeasurable_mul_phi_Ioc hφ hR.le) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hR.trans hs.1
      rw [Real.norm_of_nonneg (mul_nonneg hs0.le (hφ'.1 s hs0.le))]
      exact mul_le_mul hs.2 (hφ'.2 hR hs0 hs.1.le) (hφ'.1 s hs0.le) hr
  exact h1.trans h2

private lemma phiWeightIntegral_bounds {φ : ℝ → ℝ} (hφ : IsCommWeight φ) {α R B : ℝ}
    (hα2 : α < 2) (hR : 0 < R) (hB : 0 < B)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ phiWeightIntegral φ r ∧
      phiWeightIntegral φ r ≤ (B / (2 - α)) * r ^ (2 - α) + (φ R / 2) * r ^ 2 := by
  have hφ' := (isCommWeight_iff φ).mp hφ
  have h2α : 0 < 2 - α := by linarith
  refine ⟨?_, ?_⟩
  · rw [phiWeightIntegral_apply]
    exact intervalIntegral.integral_nonneg hr fun s hs ↦ mul_nonneg hs.1 (hφ'.1 s hs.1)
  · set u := min r R
    have hu0 : 0 ≤ u := le_min hr hR.le
    have hi1 := intervalIntegrable_mul_phi hφ hα2 hR hup hu0
    have hi2 : IntervalIntegrable (fun s ↦ s * φ s) volume u r :=
      hi1.symm.trans (intervalIntegrable_mul_phi hφ hα2 hR hup hr)
    rw [phiWeightIntegral_apply, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
    have hpart1 : ∫ s in (0 : ℝ)..u, s * φ s ≤ (B / (2 - α)) * r ^ (2 - α) := by
      have hdom : IntervalIntegrable (fun s : ℝ ↦ B * s ^ (1 - α)) volume 0 u :=
        (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul B
      have hle : ∫ s in (0 : ℝ)..u, s * φ s ≤ ∫ s in (0 : ℝ)..u, B * s ^ (1 - α) := by
        rw [intervalIntegral.integral_of_le hu0, intervalIntegral.integral_of_le hu0]
        refine integral_mono_ae ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mp hi1)
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).mp hdom) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        calc s * φ s ≤ s * (B * s ^ (-α)) :=
              mul_le_mul_of_nonneg_left (hup s ⟨hs.1, hs.2.trans (min_le_right _ _)⟩) hs.1.le
          _ = B * (s ^ (1 : ℝ) * s ^ (-α)) := by rw [Real.rpow_one]; ring
          _ = B * s ^ (1 - α) := by rw [← Real.rpow_add hs.1, sub_eq_add_neg]
      have heval : ∫ s in (0 : ℝ)..u, B * s ^ (1 - α) = (B / (2 - α)) * u ^ (2 - α) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 1 - α)),
          Real.zero_rpow (by linarith), sub_zero, show 1 - α + 1 = 2 - α by ring]; ring
      exact hle.trans (heval.le.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hu0 (min_le_left r R) h2α.le) (by positivity)))
    have hpart2 : ∫ s in u..r, s * φ s ≤ (φ R / 2) * r ^ 2 := by
      by_cases hrR : r ≤ R
      · rw [show u = r from min_eq_left hrR, intervalIntegral.integral_same]
        exact mul_nonneg (div_nonneg (hφ'.1 R hR.le) (by norm_num)) (sq_nonneg r)
      · have hRr : R ≤ r := le_of_not_ge hrR
        have huR : u = R := min_eq_right hRr
        rw [huR]
        have hle : ∫ s in R..r, s * φ s ≤ ∫ s in R..r, s * φ R := by
          rw [intervalIntegral.integral_of_le hRr, intervalIntegral.integral_of_le hRr]
          refine integral_mono_ae
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hRr).mp (huR ▸ hi2))
            ((continuous_id.mul continuous_const).integrableOn_Ioc) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact mul_le_mul_of_nonneg_left (hφ'.2 hR (hR.trans hs.1) hs.1.le) (hR.trans hs.1).le
        have heval : ∫ s in R..r, s * φ R = (φ R / 2) * (r ^ 2 - R ^ 2) := by
          rw [intervalIntegral.integral_mul_const, integral_id]; ring
        exact hle.trans (heval.le.trans (by nlinarith [hφ'.1 R hR.le, sq_nonneg R]))
    exact add_le_add hpart1 hpart2

private lemma phiWeightIntegral_lipschitzOn {φ : ℝ → ℝ} (hφ : IsCommWeight φ) {α R B : ℝ}
    (hα2 : α < 2) (hR : 0 < R)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) {m M : ℝ} (hm : 0 < m) :
    LipschitzOnWith ⟨max (M * φ m) 0, le_max_right _ _⟩ (phiWeightIntegral φ) (Set.Icc m M) := by
  have hφ' := (isCommWeight_iff φ).mp hφ
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun a ha b hb ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, phiWeightIntegral_apply, phiWeightIntegral_apply]
  have hia := intervalIntegrable_mul_phi hφ hα2 hR hup (hm.le.trans ha.1)
  have hib := intervalIntegrable_mul_phi hφ hα2 hR hup (hm.le.trans hb.1)
  have hsub : (∫ s in (0 : ℝ)..a, s * φ s) - (∫ s in (0 : ℝ)..b, s * φ s) =
      ∫ s in b..a, s * φ s := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hib (hib.symm.trans hia)]; ring
  rw [hsub]
  have hbd : ∀ s ∈ Set.uIoc b a, ‖s * φ s‖ ≤ M * φ m := fun s hs ↦ by
    have ⟨hsm, hsM⟩ : m ≤ s ∧ s ≤ M := by
      rcases le_total b a with hba | hab
      · rw [Set.uIoc_of_le hba] at hs; exact ⟨hb.1.trans hs.1.le, hs.2.trans ha.2⟩
      · rw [Set.uIoc_of_ge hab] at hs; exact ⟨ha.1.trans hs.1.le, hs.2.trans hb.2⟩
    have hs0 : 0 < s := hm.trans_le hsm
    rw [Real.norm_of_nonneg (mul_nonneg hs0.le (hφ'.1 s hs0.le))]
    exact mul_le_mul hsM (hφ'.2 hm hs0 hsm) (hφ'.1 s hs0.le) (hm.le.trans (hsm.trans hsM))
  calc |∫ s in b..a, s * φ s| ≤ (M * φ m) * |a - b| := by
        simpa [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_of_norm_le_const hbd
    _ ≤ max (M * φ m) 0 * |a - b| := mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)

private lemma continuousOn_phiWeightIntegral {φ : ℝ → ℝ} (hφ : IsCommWeight φ) {α R B : ℝ}
    (hα2 : α < 2) (hR : 0 < R)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) :
    ContinuousOn (phiWeightIntegral φ) (Set.Ici 0) := fun r hr ↦ by
  have hT : 0 ≤ r + 1 := by linarith [show (0 : ℝ) ≤ r from hr]
  have hint : IntegrableOn (fun s ↦ s * φ s) (Set.uIcc 0 (r + 1)) volume := by
    rw [Set.uIcc_of_le hT]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp
      (intervalIntegrable_mul_phi hφ hα2 hR hup hT)
  have hc : ContinuousOn (phiWeightIntegral φ) (Set.Icc 0 (r + 1)) := by
    rw [phiWeightIntegral_def, ← Set.uIcc_of_le hT]
    exact intervalIntegral.continuousOn_primitive_interval hint
  exact (hc r ⟨hr, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (r + 1), Iio_mem_nhds (by linarith), fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩)

/-! ### Section 2: Exact FTC for `Φ(‖η(t, x) - η(t, y)‖)` and energy integral bounds -/

private lemma countable_not_continuousAt_commWeight {φ : ℝ → ℝ} (hφ : IsCommWeight φ) :
    Set.Countable {r : ℝ | 0 < r ∧ ¬ ContinuousAt φ r} := by
  have hφ' := (isCommWeight_iff φ).mp hφ
  let g : ℝ → ℝ := fun u ↦ φ (Real.exp u)
  have hg_anti : Antitone g := fun u v huv ↦
    hφ'.2 (Real.exp_pos u) (Real.exp_pos v) (Real.exp_le_exp.mpr huv)
  refine (hg_anti.countable_not_continuousAt.image Real.exp).mono ?_
  intro r hr
  refine ⟨Real.log r, fun hcont ↦ hr.2 ?_, Real.exp_log hr.1⟩
  refine (hcont.comp (Real.continuousAt_log hr.1.ne')).congr ?_
  filter_upwards [Ioi_mem_nhds hr.1] with x hx
  simp only [g, Function.comp_apply, Real.exp_log hx]

private lemma countable_isolated_points (S : Set ℝ) :
    Set.Countable {t : ℝ | t ∈ S ∧ ∃ ε > 0, ∀ u ∈ S, |u - t| < ε → u = t} := by
  set I := {t : ℝ | t ∈ S ∧ ∃ ε > 0, ∀ u ∈ S, |u - t| < ε → u = t}
  have hchoice : ∀ t : I, ∃ q : ℚ × ℚ, (q.1 : ℝ) < t.1 ∧ (t.1 : ℝ) < q.2 ∧
      ∀ u ∈ S, (q.1 : ℝ) < u → u < q.2 → u = t.1 := fun ⟨t, _, ε, hε, hiso⟩ ↦ by
    obtain ⟨q₁, _, hq1⟩ := exists_rat_btwn (sub_lt_self t hε)
    obtain ⟨q₂, hq2, _⟩ := exists_rat_btwn (lt_add_of_pos_right t hε)
    exact ⟨(q₁, q₂), hq1, hq2, fun u hu h1 h2 ↦
      hiso u hu (abs_lt.mpr ⟨by linarith, by linarith⟩)⟩
  refine Set.countable_coe_iff.mp (Function.Injective.countable
    (f := fun t : I ↦ (hchoice t).choose) fun t₁ t₂ hEq ↦ ?_)
  have h1 := (hchoice t₁).choose_spec
  have h2 := (hchoice t₂).choose_spec
  rw [show (hchoice t₁).choose = (hchoice t₂).choose from hEq] at h1
  exact Subtype.ext (h2.2.2 t₁.1 t₁.2.1 h1.1 h1.2.1)

private lemma hasDerivAt_norm_diff {d : ℕ} {γ γ' : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hγ : HasDerivAt γ (γ' t) t) (hne : γ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖γ s‖) (inner ℝ (γ t) (γ' t) / ‖γ t‖) t := by
  have hsq : HasDerivAt (fun s ↦ ‖γ s‖ ^ 2) (2 * inner ℝ (γ t) (γ' t)) t := by
    convert HasDerivAt.inner ℝ hγ hγ using 1
    · ext s; exact (real_inner_self_eq_norm_sq _).symm
    · rw [real_inner_comm (γ' t) (γ t), two_mul]
  have hpos : 0 < ‖γ t‖ := norm_pos_iff.mpr hne
  convert (Real.hasDerivAt_sqrt (sq_pos_of_pos hpos).ne').comp t hsq using 1
  · ext s; exact (Real.sqrt_sq (norm_nonneg _)).symm
  · rw [Real.sqrt_sq hpos.le]; field_simp [hpos.ne']

private lemma phiWeightIntegral_comp_sub_eq_integral {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hφ : IsCommWeight φ) {α R B : ℝ}
    (hα2 : α < 2) (hR : 0 < R)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α))
    {x y : EuclideanSpace ℝ (Fin d)} (hxy : x ≠ y) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    phiWeightIntegral φ ‖η b x - η b y‖ - phiWeightIntegral φ ‖η a x - η a y‖ =
      ∫ s in a..b, φ ‖η s x - η s y‖ * inner ℝ (η s x - η s y) (v s x - v s y) := by
  set Δη : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ η s x - η s y
  set Δv : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ v s x - v s y
  set r : ℝ → ℝ := fun s ↦ ‖Δη s‖
  set f : ℝ → ℝ := fun s ↦ phiWeightIntegral φ (r s)
  have hΔη_cont : Continuous Δη :=
    (h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
      (h.eta_cont.comp (continuous_id.prodMk continuous_const))
  have hΔv_cont : Continuous Δv :=
    (h.v_cont.comp (continuous_id.prodMk continuous_const)).sub
      (h.v_cont.comp (continuous_id.prodMk continuous_const))
  have hr_pos : ∀ s ∈ Set.Icc a b, 0 < r s := fun s hs ↦
    norm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hxy (h.eta_injective s (ha.trans hs.1) heq))
  have hr_deriv : ∀ s ∈ Set.Icc a b, HasDerivAt r (inner ℝ (Δη s) (Δv s) / r s) s := fun s hs ↦
    hasDerivAt_norm_diff ((h.hasDerivAt_eta s (ha.trans hs.1) x).fun_sub
      (h.hasDerivAt_eta s (ha.trans hs.1) y)) (norm_pos_iff.mp (hr_pos s hs))
  have hne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨tmin, htmin, hmin⟩ := isCompact_Icc.exists_isMinOn hne hΔη_cont.norm.continuousOn
  obtain ⟨tmax, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hΔη_cont.norm.continuousOn
  obtain ⟨tv, _, hmaxv⟩ := isCompact_Icc.exists_isMaxOn hne hΔv_cont.norm.continuousOn
  set m := r tmin
  set M := r tmax
  set Kv := ‖Δv tv‖
  have hm : 0 < m := hr_pos tmin htmin
  have hr_mem : Set.MapsTo r (Set.Icc a b) (Set.Icc m M) := fun s hs ↦ ⟨hmin hs, hmax hs⟩
  have hr_lip : LipschitzOnWith ⟨Kv, norm_nonneg _⟩ r (Set.Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun s hs ↦ (hr_deriv s hs).hasDerivWithinAt) (fun s hs ↦ ?_)
    change ‖inner ℝ (Δη s) (Δv s) / r s‖ ≤ Kv
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hr_pos s hs)]
    calc |inner ℝ (Δη s) (Δv s)| / r s
        ≤ (r s * ‖Δv s‖) / r s :=
          div_le_div_of_nonneg_right (abs_real_inner_le_norm (Δη s) (Δv s)) (hr_pos s hs).le
      _ = ‖Δv s‖ := mul_div_cancel_left₀ _ (hr_pos s hs).ne'
      _ ≤ Kv := hmaxv hs
  have hf_ac : AbsolutelyContinuousOnInterval f a b := by
    have hlip := (phiWeightIntegral_lipschitzOn hφ hα2 hR hup hm).comp hr_lip hr_mem
    rw [← Set.uIcc_of_le hab] at hlip
    exact hlip.absolutelyContinuousOnInterval
  set D := {c : ℝ | 0 < c ∧ ¬ ContinuousAt φ c}
  set I : ℝ → Set ℝ := fun c ↦
    {t : ℝ | t ∈ Set.Ioo a b ∩ r ⁻¹' {c} ∧
      ∃ ε > 0, ∀ u ∈ Set.Ioo a b ∩ r ⁻¹' {c}, |u - t| < ε → u = t}
  set E := ⋃ c ∈ D, I c
  have hE_cnt : E.Countable :=
    (countable_not_continuousAt_commWeight hφ).biUnion fun _ _ ↦ countable_isolated_points _
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioc a b),
      deriv f s = φ (r s) * inner ℝ (Δη s) (Δv s) := by
    have hmem_compl : ∀ᵐ s ∂volume.restrict (Set.Ioc a b), s ∉ E ∪ {b} := by
      rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
      refine measure_mono_null (fun s hs ↦ ?_)
        (measure_union_null (hE_cnt.measure_zero volume) (measure_singleton b))
      simp only [Set.mem_ofPred_eq, not_imp, not_not] at hs
      exact hs.2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hmem_compl] with s hs hnot
    have hs_oo : s ∈ Set.Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 fun hEq ↦ hnot (Or.inr hEq)⟩
    have hs_cc : s ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hs_oo
    have hrs_pos : 0 < r s := hr_pos s hs_cc
    by_cases hc : ContinuousAt φ (r s)
    · have hΦ_deriv : HasDerivAt (phiWeightIntegral φ) (r s * φ (r s)) (r s) := by
        rw [phiWeightIntegral_def]
        exact intervalIntegral.integral_hasDerivAt_right
          (intervalIntegrable_mul_phi hφ hα2 hR hup hrs_pos.le)
          (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
            (aestronglyMeasurable_mul_phi_Ioc hφ le_rfl (b := r s + 1))
            (Ioc_mem_nhds hrs_pos (by linarith)))
          (continuousAt_id.mul hc)
      change deriv (phiWeightIntegral φ ∘ r) s = _
      rw [(hΦ_deriv.comp s (hr_deriv s hs_cc)).deriv]
      field_simp [hrs_pos.ne']
    · have hnotI : s ∉ I (r s) := fun hI ↦ hnot (Or.inl (Set.mem_biUnion ⟨hrs_pos, hc⟩ hI))
      have hacc : ∀ ε > 0, ∃ u ∈ Set.Ioo a b, r u = r s ∧ u ≠ s ∧ |u - s| < ε := by
        by_contra hall; push Not at hall
        obtain ⟨ε, hε, hεp⟩ := hall
        refine hnotI ⟨⟨hs_oo, rfl⟩, ε, hε, fun u ⟨hu_oo, hu_eq⟩ hdist ↦ ?_⟩
        by_contra hne
        exact not_le_of_gt hdist (hεp u hu_oo hu_eq hne)
      have hseq : ∀ n : ℕ, ∃ u ∈ Set.Ioo a b,
          r u = r s ∧ u ≠ s ∧ |u - s| < (1 : ℝ) / ((n : ℝ) + 1) :=
        fun n ↦ hacc _ (by positivity)
      let u : ℕ → ℝ := fun n ↦ (hseq n).choose
      have hu_lim : Tendsto u atTop (𝓝 s) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        exact ⟨N, fun n hn ↦ by
          rw [Real.dist_eq]
          exact (hseq n).choose_spec.2.2.2.trans
            ((one_div_le_one_div_of_le (by positivity) (by gcongr)).trans_lt hN)⟩
      have hr'_zero : inner ℝ (Δη s) (Δv s) / r s = 0 := by
        have hslope := (hasDerivAt_iff_tendsto_slope.mp (hr_deriv s hs_cc)).comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
            (.of_forall fun n ↦ Set.mem_compl_singleton_iff.mpr (hseq n).choose_spec.2.2.1))
        have hconst : (fun n ↦ slope r s (u n)) = fun _ ↦ (0 : ℝ) := by
          ext n
          have hu_eq : r (u n) = r s := (hseq n).choose_spec.2.1
          simp [slope_def_field, hu_eq]
        rw [Function.comp_def, hconst] at hslope
        exact tendsto_nhds_unique hslope tendsto_const_nhds
      have hin_zero : inner ℝ (Δη s) (Δv s) = 0 := by
        simpa [div_mul_cancel₀ _ hrs_pos.ne'] using congrArg (· * r s) hr'_zero
      have hf_deriv0 : HasDerivAt f 0 s := by
        rw [hasDerivAt_iff_tendsto_slope_zero]
        have hr0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (r (s + t) - r s)) (𝓝[≠] 0) (𝓝 0) := by
          simpa [hr'_zero, smul_eq_mul] using
            hasDerivAt_iff_tendsto_slope_zero.mp (hr_deriv s hs_cc)
        set L : ℝ := max (M * φ m) 0
        have hshift : ((fun t : ℝ ↦ s + t) ⁻¹' Set.Ioo a b) ∈ 𝓝 (0 : ℝ) :=
          (continuousAt_const.add continuousAt_id).preimage_mem_nhds
            (by simpa using Ioo_mem_nhds hs_oo.1 hs_oo.2)
        refine squeeze_zero_norm' ?_ (by simpa using (tendsto_const_nhds (x := L)).mul hr0.abs)
        filter_upwards [nhdsWithin_le_nhds hshift] with t ht
        have hlip := (lipschitzOnWith_iff_dist_le_mul.mp
          (phiWeightIntegral_lipschitzOn hφ hα2 hR hup hm))
          (r (s + t)) (hr_mem (Set.Ioo_subset_Icc_self ht)) (r s) (hr_mem hs_cc)
        rw [Real.dist_eq, Real.dist_eq] at hlip
        simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
        calc |t|⁻¹ * |f (s + t) - f s| ≤ |t|⁻¹ * (L * |r (s + t) - r s|) :=
              mul_le_mul_of_nonneg_left hlip (by positivity)
          _ = L * (|t|⁻¹ * |r (s + t) - r s|) := by ring
      rw [hf_deriv0.deriv, hin_zero, mul_zero]
  rw [← hf_ac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact integral_congr_ae hae

private lemma ae_ne_prod_densityMeasure {d : ℕ} (hd : d ≠ 0)
    (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) [IsProbabilityMeasure (densityMeasure ρ₀)] :
    ∀ᵐ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)
      ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)), p.1 ≠ p.2 := by
  have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  have : NullSingletonClass (densityMeasure ρ₀) := noAtoms_densityMeasure ρ₀
  have hdiag : MeasurableSet
      {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} :=
    isClosed_diagonal.measurableSet
  rw [ae_iff]
  change ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) {p | ¬ p.1 ≠ p.2} = 0
  rw [show {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | ¬ p.1 ≠ p.2} =
      {p | p.1 = p.2} from by ext p; simp, Measure.prod_apply hdiag]
  have hzero : ∀ x : EuclideanSpace ℝ (Fin d),
      densityMeasure ρ₀ (Prod.mk x ⁻¹' {p | p.1 = p.2}) = 0 := fun x ↦ by
    rw [show Prod.mk x ⁻¹' {p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) | p.1 = p.2} =
        {x} from by ext y; simp [eq_comm], measure_singleton]
  simp_rw [hzero]; simp

private lemma norm_sub_sq_le_two {E : Type*} [SeminormedAddCommGroup E] (a b : E)
    {Ma Mb : ℝ} (ha : ‖a‖ ^ 2 ≤ Ma) (hb : ‖b‖ ^ 2 ≤ Mb) : ‖a - b‖ ^ 2 ≤ 2 * (Ma + Mb) := by
  nlinarith [norm_sub_le a b, sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b)]

private lemma continuousOn_sq_diff_Icc {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ContinuousOn (fun s ↦ ∫ p, ‖η s p.1 - η s p.2‖ ^ 2
      ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) (Set.Icc a b) ∧
    ContinuousOn (fun s ↦ ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
      ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) (Set.Icc a b) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  obtain ⟨M, hMint, hM⟩ := h.moment_bound b (ha.trans hab)
  have hdomM : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      2 * (M p.1 + M p.2)) ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) :=
    ((hMint.comp_fst (densityMeasure ρ₀)).add (hMint.comp_snd (densityMeasure ρ₀))).const_mul 2
  refine ⟨MeasureTheory.continuousOn_of_dominated
    (fun s hs ↦ (h.integrable_quadratics hW hφ (ha.trans hs.1)).1.aestronglyMeasurable)
    (fun s hs ↦ .of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_two _ _
        (by linarith [hM s ⟨ha.trans hs.1, hs.2⟩ p.1, sq_nonneg ‖v s p.1‖])
        (by linarith [hM s ⟨ha.trans hs.1, hs.2⟩ p.2, sq_nonneg ‖v s p.2‖]))
    hdomM (.of_forall fun _ ↦
      (((h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
        (h.eta_cont.comp (continuous_id.prodMk continuous_const))).norm.pow 2).continuousOn),
    MeasureTheory.continuousOn_of_dominated
    (fun s hs ↦ (h.integrable_quadratics hW hφ (ha.trans hs.1)).2.1.aestronglyMeasurable)
    (fun s hs ↦ .of_forall fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact norm_sub_sq_le_two _ _
        (by linarith [hM s ⟨ha.trans hs.1, hs.2⟩ p.1, sq_nonneg ‖η s p.1‖])
        (by linarith [hM s ⟨ha.trans hs.1, hs.2⟩ p.2, sq_nonneg ‖η s p.2‖]))
    hdomM (.of_forall fun _ ↦
      (((h.v_cont.comp (continuous_id.prodMk continuous_const)).sub
        (h.v_cont.comp (continuous_id.prodMk continuous_const))).norm.pow 2).continuousOn)⟩

private lemma integrable_align_prod_Ioc {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hφ : IsCommWeight φ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    Integrable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      φ ‖η q.1 q.2.1 - η q.1 q.2.2‖ * inner ℝ (η q.1 q.2.1 - η q.1 q.2.2)
        (v q.1 q.2.1 - v q.1 q.2.2))
      ((volume.restrict (Set.Ioc a b)).prod ((densityMeasure ρ₀).prod (densityMeasure ρ₀))) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hφ' := (isCommWeight_iff φ).mp hφ
  obtain ⟨G, hGint, hG⟩ := h.align_bound b (ha.trans hab)
  have hη_c : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      η q.1 q.2.1 - η q.1 q.2.2) :=
    (h.eta_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (h.eta_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hv_c : Continuous (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      v q.1 q.2.1 - v q.1 q.2.2) :=
    (h.v_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).sub
      (h.v_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
  have hg_meas : Measurable (fun q : ℝ × (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ↦
      φ ‖η q.1 q.2.1 - η q.1 q.2.2‖ * inner ℝ (η q.1 q.2.1 - η q.1 q.2.2)
        (v q.1 q.2.1 - v q.1 q.2.2)) :=
    (hφ.measurable_comp_norm.comp hη_c.measurable).mul (hη_c.inner hv_c).measurable
  have : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine ((hGint.add hGint.swap).comp_snd (volume.restrict (Set.Ioc a b))).mono'
    hg_meas.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_Ioc)] with ⟨s, p⟩ hs
  have hs0b : s ∈ Set.Icc 0 b := ⟨ha.trans hs.1.le, hs.2⟩
  have hφ0 := hφ'.1 _ (norm_nonneg (η s p.1 - η s p.2))
  have hw0 := mul_nonneg hφ0 (norm_nonneg (v s p.1 - v s p.2))
  have hle1 := hG s hs0b p.1 p.2
  have hle2 := hG s hs0b p.2 p.1
  rw [norm_sub_rev (η s p.2), norm_sub_rev (v s p.2)] at hle2
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hφ0]
  calc φ ‖η s p.1 - η s p.2‖ * |inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)|
      ≤ (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) * ‖η s p.1 - η s p.2‖ := by
        linarith [mul_le_mul_of_nonneg_left
          (abs_real_inner_le_norm (η s p.1 - η s p.2) (v s p.1 - v s p.2)) hφ0]
    _ ≤ (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) * (‖η s p.1‖ + ‖η s p.2‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw0
    _ ≤ G p + G p.swap := by
        have h1 : ‖η s p.1‖ * (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) ≤ G p :=
          (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (v s p.1)]) hw0).trans hle1
        have h2 : ‖η s p.2‖ * (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) ≤ G p.swap :=
          (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (v s p.2)]) hw0).trans hle2
        linarith

private lemma integrable_and_continuousOn_phiWeightEnergyMultiD {d : ℕ}
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {α R B : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 < R) (hB : 0 < B)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) :
    (∀ t ≥ 0, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phiWeightIntegral φ ‖η t p.1 - η t p.2‖)
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀))) ∧
    ContinuousOn (phiWeightEnergyMultiD φ (densityMeasure ρ₀) η) (Set.Ici 0) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hΦ_cont := continuousOn_phiWeightIntegral hφ hα2 hR hup
  have h2α_pos : 0 < 2 - α := by linarith
  have hpw_bd : ∀ t : ℝ, ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖phiWeightIntegral φ ‖η t p.1 - η t p.2‖‖ ≤
        (B / (2 - α)) + (B / (2 - α) + φ R / 2) * ‖η t p.1 - η t p.2‖ ^ 2 := fun t p ↦ by
    have hbd := phiWeightIntegral_bounds hφ hα2 hR hB hup (norm_nonneg (η t p.1 - η t p.2))
    rw [Real.norm_of_nonneg hbd.1]
    set r := ‖η t p.1 - η t p.2‖
    have hr_le : r ^ (2 - α) ≤ 1 + r ^ 2 := by
      by_cases hr1 : r ≤ 1
      · calc r ^ (2 - α) ≤ 1 ^ (2 - α) := Real.rpow_le_rpow (norm_nonneg _) hr1 h2α_pos.le
          _ = 1 := Real.one_rpow _
          _ ≤ 1 + r ^ 2 := by linarith [sq_nonneg r]
      · calc r ^ (2 - α) ≤ r ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hr1)
              (by linarith)
          _ = r ^ 2 := Real.rpow_two r
          _ ≤ 1 + r ^ 2 := by linarith
    have hB2 : 0 ≤ B / (2 - α) := by positivity
    nlinarith [hbd.2, hr_le]
  have hint : ∀ t ≥ 0, Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      phiWeightIntegral φ ‖η t p.1 - η t p.2‖)
      ((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := fun t ht ↦ by
    have hη_m : Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖η t p.1 - η t p.2‖) :=
      (((h.continuous_eta t).comp continuous_fst).sub
        ((h.continuous_eta t).comp continuous_snd)).norm
    exact ((integrable_const (B / (2 - α))).add ((h.integrable_quadratics hW hφ ht).1.const_mul
      (B / (2 - α) + φ R / 2))).mono'
      (hΦ_cont.comp_continuous hη_m fun _ ↦ norm_nonneg _).aestronglyMeasurable
      (.of_forall fun p ↦ hpw_bd t p)
  refine ⟨hint, fun t ht ↦ ?_⟩
  set T := t + 1
  obtain ⟨M, hMint, hM⟩ := h.moment_bound T (by linarith [show (0 : ℝ) ≤ t from ht])
  set c2 := B / (2 - α) + φ R / 2
  have hc2_nn : 0 ≤ c2 := add_nonneg (by positivity) (div_nonneg (hφ'.1 R hR.le) (by norm_num))
  have hcIcc : ContinuousOn (phiWeightEnergyMultiD φ (densityMeasure ρ₀) η) (Set.Icc 0 T) := by
    rw [phiWeightEnergyMultiD_def]
    refine MeasureTheory.continuousOn_of_dominated
      (fun s hs ↦ (hint s hs.1).aestronglyMeasurable) (fun s hs ↦ .of_forall fun p ↦ ?_)
      ((integrable_const (B / (2 - α))).add
        ((((hMint.comp_fst (densityMeasure ρ₀)).add (hMint.comp_snd (densityMeasure ρ₀))).const_mul
          2).const_mul c2))
      (.of_forall fun p ↦ (hΦ_cont.comp_continuous
        ((h.eta_cont.comp (continuous_id.prodMk continuous_const)).sub
          (h.eta_cont.comp (continuous_id.prodMk continuous_const))).norm
        fun _ ↦ norm_nonneg _).continuousOn)
    refine (hpw_bd s p).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ hc2_nn) _)
    dsimp only [Pi.add_apply]
    exact norm_sub_sq_le_two _ _ (by linarith [hM s hs p.1, sq_nonneg ‖v s p.1‖])
      (by linarith [hM s hs p.2, sq_nonneg ‖v s p.2‖])
  exact (hcIcc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin
    (mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio T, Iio_mem_nhds (by linarith), fun _ hu ↦ ⟨hu.2, le_of_lt hu.1⟩⟩)

private lemma phiWeightEnergyMultiD_sub_eq_integral {d : ℕ} (hd : d ≠ 0)
    {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {α R B : ℝ} (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 < R) (hB : 0 < B)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    phiWeightEnergyMultiD φ (densityMeasure ρ₀) η b -
        phiWeightEnergyMultiD φ (densityMeasure ρ₀) η a =
      ∫ s in a..b, ∫ p, φ ‖η s p.1 - η s p.2‖ * inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  set μ₂ := (densityMeasure ρ₀).prod (densityMeasure ρ₀)
  have hint_Φ := (integrable_and_continuousOn_phiWeightEnergyMultiD h hW hφ hα0 hα2 hR hB hup).1
  rw [phiWeightEnergyMultiD_apply, phiWeightEnergyMultiD_apply,
    ← integral_sub (hint_Φ b (ha.trans hab)) (hint_Φ a ha)]
  have hcongr : ∫ p, (phiWeightIntegral φ ‖η b p.1 - η b p.2‖ -
        phiWeightIntegral φ ‖η a p.1 - η a p.2‖) ∂μ₂ =
      ∫ p, (∫ s in Set.Ioc a b,
        φ ‖η s p.1 - η s p.2‖ * inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)) ∂μ₂ := by
    refine integral_congr_ae ((ae_ne_prod_densityMeasure hd ρ₀).mono fun p hp ↦ ?_)
    dsimp only
    rw [phiWeightIntegral_comp_sub_eq_integral h hφ hα2 hR hup hp ha hab,
      intervalIntegral.integral_of_le hab]
  rw [hcongr, intervalIntegral.integral_of_le hab]
  have hg_int := integrable_align_prod_Ioc h hφ ha hab
  exact (integral_prod_symm _ hg_int).symm.trans (integral_prod _ hg_int)

private lemma sub_le_integral_of_lipschitzOn {g h : ℝ → ℝ} {K : ℝ≥0} {a b : ℝ} (hab : a ≤ b)
    (hlip : LipschitzOnWith K g (Set.Icc a b)) (hh : IntervalIntegrable h volume a b)
    (hderiv : ∀ s ∈ Set.Ioo a b, ∃ d : ℝ, HasDerivAt g d s ∧ d ≤ h s) :
    g b - g a ≤ ∫ s in a..b, h s := by
  have hac : AbsolutelyContinuousOnInterval g a b := by
    rw [← Set.uIcc_of_le hab] at hlip
    exact hlip.absolutelyContinuousOnInterval
  rw [← hac.integral_deriv_eq_sub, intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  refine integral_mono_ae
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hac.intervalIntegrable_deriv)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hh) ?_
  have hb_null : ∀ᵐ s ∂volume.restrict (Set.Ioc a b), s ≠ b := by
    rw [ae_restrict_iff' measurableSet_Ioc, ae_iff]
    refine measure_mono_null (fun s hs ↦ ?_) (measure_singleton b)
    simp only [Set.mem_ofPred_eq, not_imp, not_not] at hs
    exact hs.2
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hb_null] with s hs hsb
  obtain ⟨d, hd, hle⟩ := hderiv s ⟨hs.1, lt_of_le_of_ne hs.2 hsb⟩
  rwa [hd.deriv]

private lemma freeEnergyMultiD_sub_le {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {ψ_m : ℝ} (hlow : ∀ r ≥ 0, ψ_m ≤ φ r)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    freeEnergyMultiD W (densityMeasure ρ₀) η v b -
        freeEnergyMultiD W (densityMeasure ρ₀) η v a ≤
      -ψ_m * ∫ s in a..b, ∫ p, ‖v s p.1 - v s p.2‖ ^ 2
        ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀)) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hφ' := (isCommWeight_iff φ).mp hφ
  set μ₂ := (densityMeasure ρ₀).prod (densityMeasure ρ₀)
  obtain ⟨G, hGint, hG⟩ := h.align_bound b (ha.trans hab)
  set K : ℝ := ∫ p, (G p + G p.swap) ∂μ₂
  have hG_nn : ∀ x y, 0 ≤ G (x, y) := fun x y ↦ le_trans
    (mul_nonneg (by linarith [norm_nonneg (η 0 x), norm_nonneg (v 0 x)])
      (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _)))
    (hG 0 ⟨le_rfl, ha.trans hab⟩ x y)
  have hK_nn : 0 ≤ K := integral_nonneg fun p ↦ add_nonneg (hG_nn p.1 p.2) (hG_nn p.2 p.1)
  have hlip : LipschitzOnWith ⟨K, hK_nn⟩ (freeEnergyMultiD W (densityMeasure ρ₀) η v)
      (Set.Icc a b) := by
    refine Convex.lipschitzOnWith_of_nnNorm_hasDerivWithin_le (convex_Icc a b)
      (fun s hs ↦ (hasDerivWithinAt_freeEnergyMultiD h hW hφ (ha.trans hs.1)).mono
        (fun _ (ht : _ ∈ Set.Icc a b) ↦ ha.trans ht.1))
      (fun s hs ↦ ?_)
    change ‖-(∫ p, φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2 ∂μ₂)‖ ≤ K
    rw [norm_neg, Real.norm_of_nonneg
      (integral_nonneg fun p ↦ mul_nonneg (hφ'.1 _ (norm_nonneg _)) (sq_nonneg _))]
    refine integral_mono (h.integrable_quadratics hW hφ (ha.trans hs.1)).2.2.2.2.1
      (hGint.add hGint.swap) fun p ↦ ?_
    have hs0b : s ∈ Set.Icc 0 b := ⟨ha.trans hs.1, hs.2⟩
    have hφ0 := hφ'.1 _ (norm_nonneg (η s p.1 - η s p.2))
    have hw0 := mul_nonneg hφ0 (norm_nonneg (v s p.1 - v s p.2))
    have hle1 := hG s hs0b p.1 p.2
    have hle2 := hG s hs0b p.2 p.1
    rw [norm_sub_rev (η s p.2), norm_sub_rev (v s p.2)] at hle2
    calc φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2
        = (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) * ‖v s p.1 - v s p.2‖ := by ring
      _ ≤ (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) * (‖v s p.1‖ + ‖v s p.2‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_le _ _) hw0
      _ ≤ G p + G p.swap := by
          have h1 : ‖v s p.1‖ * (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) ≤ G p :=
            (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (η s p.1)]) hw0).trans hle1
          have h2 : ‖v s p.2‖ * (φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖) ≤ G p.swap :=
            (mul_le_mul_of_nonneg_right (by linarith [norm_nonneg (η s p.2)]) hw0).trans hle2
          linarith
  rw [← intervalIntegral.integral_const_mul]
  refine sub_le_integral_of_lipschitzOn hab hlip
    ((continuousOn_const.mul (continuousOn_sq_diff_Icc h hW hφ ha hab).2).intervalIntegrable_of_Icc
      hab) fun s hs ↦ ?_
  have hs0 : 0 < s := ha.trans_lt hs.1
  refine ⟨_, (hasDerivWithinAt_freeEnergyMultiD h hW hφ hs0.le).hasDerivAt (Ici_mem_nhds hs0), ?_⟩
  have hmono : ψ_m * ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂μ₂ ≤
      ∫ p, φ ‖η s p.1 - η s p.2‖ * ‖v s p.1 - v s p.2‖ ^ 2 ∂μ₂ := by
    rw [← integral_const_mul]
    exact integral_mono ((h.integrable_quadratics hW hφ hs0.le).2.1.const_mul ψ_m)
      (h.integrable_quadratics hW hφ hs0.le).2.2.2.2.1
      fun p ↦ mul_le_mul_of_nonneg_right (hlow _ (norm_nonneg _)) (sq_nonneg _)
  linarith

private lemma crossTermMultiD_sub_le {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ}
    {φ : ℝ → ℝ} {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    crossTermMultiD (densityMeasure ρ₀) η v b - crossTermMultiD (densityMeasure ρ₀) η v a ≤
      ∫ s in a..b,
        ((∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
          lam * (∫ p, ‖η s p.1 - η s p.2‖ ^ 2 ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) -
          ∫ p, φ ‖η s p.1 - η s p.2‖ * inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2)
            ∂((densityMeasure ρ₀).prod (densityMeasure ρ₀))) := by
  have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
  have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
  have hφ' := (isCommWeight_iff φ).mp hφ
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hW'.1 hW'.2.1
  set μ₀ := densityMeasure ρ₀
  set μ₂ := μ₀.prod μ₀
  set acc : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun τ x ↦
    -(∫ z, gradient W (η τ x - η τ z) ∂μ₀) -
      ∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z) ∂μ₀
  obtain ⟨M, hMint, hM⟩ := h.moment_bound b (ha.trans hab)
  obtain ⟨G, hGint, hG⟩ := h.align_bound b (ha.trans hab)
  set CM : ℝ := ∫ z, (1 + M z) ∂μ₀
  have hM_nn : ∀ z, 0 ≤ M z := fun z ↦
    le_trans (add_nonneg (sq_nonneg _) (sq_nonneg _)) (hM 0 ⟨le_rfl, ha.trans hab⟩ z)
  have hCM_nn : 0 ≤ CM := integral_nonneg fun z ↦ add_nonneg zero_le_one (hM_nn z)
  set g1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ z, G (x, z) ∂μ₀
  have hg1_int : Integrable g1 μ₀ := hGint.integral_prod_left
  have hg1_nn : ∀ x, 0 ≤ g1 x := fun x ↦ integral_nonneg fun z ↦ le_trans
    (mul_nonneg (by linarith [norm_nonneg (η 0 x), norm_nonneg (v 0 x)])
      (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _)))
    (hG 0 ⟨le_rfl, ha.trans hab⟩ x z)
  set f1 : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Lam * (1 + M x + CM) + g1 x
  have hf1_int : Integrable f1 μ₀ :=
    ((((integrable_const (1 : ℝ)).add hMint).add (integrable_const CM)).const_mul Lam).add hg1_int
  set Bpair : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    2 * (M p.1 + M p.2) +
      (Lam * (M p.1 + (1 + M p.1) * CM) + g1 p.1 + (1 + M p.2) * f1 p.1) +
      (Lam * (M p.2 + (1 + M p.2) * CM) + g1 p.2 + (1 + M p.1) * f1 p.2)
  have hBpair_int : Integrable Bpair μ₂ := by
    have hM1 := hMint.comp_fst μ₀
    have hM2 := hMint.comp_snd μ₀
    have h1M : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + M x) μ₀ :=
      (integrable_const 1).add hMint
    exact (((hM1.add hM2).const_mul 2).add
      ((((hM1.add (((integrable_const (1 : ℝ)).add hM1).mul_const CM)).const_mul Lam).add
        (hg1_int.comp_fst μ₀)).add (by simpa [mul_comm] using hf1_int.mul_prod h1M))).add
      ((((hM2.add (((integrable_const (1 : ℝ)).add hM2).mul_const CM)).const_mul Lam).add
        (hg1_int.comp_snd μ₀)).add (h1M.mul_prod hf1_int))
  have hK_nn : 0 ≤ ∫ p, Bpair p ∂μ₂ := integral_nonneg fun p ↦ by
    change 0 ≤ Bpair p
    have hf1_nn : 0 ≤ f1 p.1 := by positivity [hM_nn p.1, hg1_nn p.1]
    have hf2_nn : 0 ≤ f1 p.2 := by positivity [hM_nn p.2, hg1_nn p.2]
    dsimp only [Bpair]
    positivity [hM_nn p.1, hM_nn p.2, hCM_nn, hg1_nn p.1, hg1_nn p.2]
  have hacc_bd : ∀ᵐ x ∂μ₀, ∀ τ ∈ Set.Icc a b,
      ‖acc τ x‖ ≤ f1 x ∧ ‖η τ x‖ * ‖acc τ x‖ ≤ Lam * (M x + (1 + M x) * CM) + g1 x := by
    filter_upwards [hGint.prod_right_ae] with x hGx τ hτ
    have hτ0b : τ ∈ Set.Icc 0 b := ⟨ha.trans hτ.1, hτ.2⟩
    have hη_le : ∀ z, ‖η τ z‖ ≤ 1 + M z := fun z ↦ by
      nlinarith [hM τ hτ0b z, sq_nonneg ‖v τ z‖, sq_nonneg (‖η τ z‖ - 1)]
    have hη2_le : ‖η τ x‖ ^ 2 ≤ M x := by linarith [hM τ hτ0b x, sq_nonneg ‖v τ x‖]
    have hint_rhs : Integrable (fun z ↦ Lam * (‖η τ x‖ + (1 + M z))) μ₀ :=
      ((integrable_const ‖η τ x‖).fun_add ((integrable_const (1 : ℝ)).fun_add hMint)).const_mul Lam
    have hdom_w : ∀ z, ‖gradient W (η τ x - η τ z)‖ ≤ Lam * (‖η τ x‖ + (1 + M z)) := fun z ↦
      (hW.norm_gradient_le _).trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (add_le_add_right (hη_le z) _)) hLam_pos.le)
    have hW_int : ‖∫ z, gradient W (η τ x - η τ z) ∂μ₀‖ ≤ Lam * (‖η τ x‖ + CM) :=
      (norm_integral_le_integral_norm _).trans ((integral_mono (hint_rhs.mono'
        (hW.continuous_gradient.comp
          (continuous_const.sub (h.continuous_eta τ))).norm.aestronglyMeasurable
        (.of_forall fun z ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hdom_w z))
        hint_rhs hdom_w).trans_eq (by
          rw [integral_const_mul,
            integral_add (integrable_const _) ((integrable_const (1 : ℝ)).fun_add hMint),
            integral_const, probReal_univ, one_smul]))
    have hmeas_a : AEStronglyMeasurable (fun z ↦ φ ‖η τ x - η τ z‖ • (v τ x - v τ z)) μ₀ :=
      ((hφ.measurable_comp_norm.comp
        (continuous_const.sub (h.continuous_eta τ)).measurable).aestronglyMeasurable).smul
        (continuous_const.sub (h.continuous_v τ)).aestronglyMeasurable
    have hA_scale : ∀ c : ℝ, 0 ≤ c → c ≤ 1 + ‖η τ x‖ + ‖v τ x‖ →
        c * ‖∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z) ∂μ₀‖ ≤ g1 x := fun c hc0 hcle ↦ by
      have hpw : ∀ z, c * ‖φ ‖η τ x - η τ z‖ • (v τ x - v τ z)‖ ≤ G (x, z) := fun z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hφ'.1 _ (norm_nonneg _))]
        exact (mul_le_mul_of_nonneg_right hcle
          (mul_nonneg (hφ'.1 _ (norm_nonneg _)) (norm_nonneg _))).trans (hG τ hτ0b x z)
      exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hc0).trans
        ((integral_const_mul _ _).symm.le.trans (integral_mono
          (hGx.mono' (hmeas_a.norm.const_mul c) (.of_forall fun z ↦ by
            rw [Real.norm_of_nonneg (mul_nonneg hc0 (norm_nonneg _))]; exact hpw z)) hGx hpw))
    have htri : ‖acc τ x‖ ≤ ‖∫ z, gradient W (η τ x - η τ z) ∂μ₀‖ +
        ‖∫ z, φ ‖η τ x - η τ z‖ • (v τ x - v τ z) ∂μ₀‖ := by
      simpa only [acc, norm_neg] using norm_sub_le (-(∫ z, gradient W (η τ x - η τ z) ∂μ₀)) _
    refine ⟨htri.trans (add_le_add
      (hW_int.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hη_le x) CM) hLam_pos.le))
      (by simpa using (hA_scale 1 zero_le_one
        (by linarith [norm_nonneg (η τ x), norm_nonneg (v τ x)])))), ?_⟩
    have hA2 := hA_scale ‖η τ x‖ (norm_nonneg _) (by linarith [norm_nonneg (v τ x)])
    calc ‖η τ x‖ * ‖acc τ x‖
        ≤ ‖η τ x‖ * (Lam * (‖η τ x‖ + CM)) + g1 x := by
          have := mul_le_mul_of_nonneg_left htri (norm_nonneg (η τ x))
          rw [mul_add] at this
          exact this.trans (add_le_add (mul_le_mul_of_nonneg_left hW_int (norm_nonneg _)) hA2)
      _ = Lam * (‖η τ x‖ ^ 2 + ‖η τ x‖ * CM) + g1 x := by ring
      _ ≤ Lam * (M x + (1 + M x) * CM) + g1 x := add_le_add (mul_le_mul_of_nonneg_left
          (add_le_add hη2_le (mul_le_mul_of_nonneg_right (hη_le x) hCM_nn)) hLam_pos.le) le_rfl
  have hlip : LipschitzOnWith ⟨∫ p, Bpair p ∂μ₂, hK_nn⟩
      (crossTermMultiD μ₀ η v) (Set.Icc a b) := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun t₁ ht₁ t₂ ht₂ ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, crossTermMultiD_apply, crossTermMultiD_apply,
      ← integral_sub (h.integrable_quadratics hW hφ (ha.trans ht₁.1)).2.2.2.1
        (h.integrable_quadratics hW hφ (ha.trans ht₂.1)).2.2.2.1]
    have hae_pos := ae_pos_of_densityMeasure h.rho0_nonneg h.rho0_cont
    have hae_lip : ∀ᵐ p ∂μ₂,
        |inner ℝ (η t₁ p.1 - η t₁ p.2) (v t₁ p.1 - v t₁ p.2) -
          inner ℝ (η t₂ p.1 - η t₂ p.2) (v t₂ p.1 - v t₂ p.2)| ≤ Bpair p * |t₁ - t₂| := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hae_pos,
        Measure.quasiMeasurePreserving_snd.ae hae_pos,
        Measure.quasiMeasurePreserving_fst.ae hacc_bd,
        Measure.quasiMeasurePreserving_snd.ae hacc_bd] with p hx1 hx2 hb1 hb2
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun τ ↦ inner ℝ (η τ p.1 - η τ p.2) (v τ p.1 - v τ p.2))
        (f' := fun τ ↦ ‖v τ p.1 - v τ p.2‖ ^ 2 +
          inner ℝ (η τ p.1 - η τ p.2) (acc τ p.1 - acc τ p.2))
        (C := Bpair p) (s := Set.Icc a b)
        (fun τ hτ ↦ by
          have hin := HasDerivAt.inner ℝ
            ((h.hasDerivAt_eta τ (ha.trans hτ.1) p.1).fun_sub
              (h.hasDerivAt_eta τ (ha.trans hτ.1) p.2))
            ((h.hasDerivAt_v τ (ha.trans hτ.1) p.1 hx1).fun_sub
              (h.hasDerivAt_v τ (ha.trans hτ.1) p.2 hx2))
          rw [real_inner_self_eq_norm_sq, add_comm] at hin
          exact hin.hasDerivWithinAt)
        (fun τ hτ ↦ by
          have hτ0b : τ ∈ Set.Icc 0 b := ⟨ha.trans hτ.1, hτ.2⟩
          have hv2 : ‖v τ p.1 - v τ p.2‖ ^ 2 ≤ 2 * (M p.1 + M p.2) := norm_sub_sq_le_two _ _
            (by linarith [hM τ hτ0b p.1, sq_nonneg ‖η τ p.1‖])
            (by linarith [hM τ hτ0b p.2, sq_nonneg ‖η τ p.2‖])
          have hη1_le : ‖η τ p.1‖ ≤ 1 + M p.1 := by
            nlinarith [hM τ hτ0b p.1, sq_nonneg ‖v τ p.1‖, sq_nonneg (‖η τ p.1‖ - 1)]
          have hη2_le : ‖η τ p.2‖ ≤ 1 + M p.2 := by
            nlinarith [hM τ hτ0b p.2, sq_nonneg ‖v τ p.2‖, sq_nonneg (‖η τ p.2‖ - 1)]
          have h12 : |inner ℝ (η τ p.1 - η τ p.2) (acc τ p.1 - acc τ p.2)| ≤
              ‖η τ p.1‖ * ‖acc τ p.1‖ + ‖η τ p.2‖ * ‖acc τ p.1‖ +
                (‖η τ p.2‖ * ‖acc τ p.2‖ + ‖η τ p.1‖ * ‖acc τ p.2‖) := by
            rw [inner_sub_right (η τ p.1 - η τ p.2) (acc τ p.1) (acc τ p.2)]
            have h1 := (abs_real_inner_le_norm (η τ p.1 - η τ p.2) (acc τ p.1)).trans
              (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
            have h2 := (abs_real_inner_le_norm (η τ p.1 - η τ p.2) (acc τ p.2)).trans
              (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
            linarith [abs_sub (inner ℝ (η τ p.1 - η τ p.2) (acc τ p.1))
              (inner ℝ (η τ p.1 - η τ p.2) (acc τ p.2))]
          rw [Real.norm_eq_abs]
          exact (abs_add_le _ _).trans (by
            rw [abs_of_nonneg (sq_nonneg _)]
            dsimp only [Bpair]
            linarith [hv2, h12, (hb1 τ hτ).2, (hb2 τ hτ).2,
              mul_le_mul hη2_le (hb1 τ hτ).1 (norm_nonneg _) (by linarith [hM_nn p.2]),
              mul_le_mul hη1_le (hb2 τ hτ).1 (norm_nonneg _) (by linarith [hM_nn p.1])]))
        (convex_Icc a b) ht₂ ht₁
      simpa only [Real.norm_eq_abs] using hmvt
    calc |∫ p, (inner ℝ (η t₁ p.1 - η t₁ p.2) (v t₁ p.1 - v t₁ p.2) -
            inner ℝ (η t₂ p.1 - η t₂ p.2) (v t₂ p.1 - v t₂ p.2)) ∂μ₂|
        ≤ ∫ p, |inner ℝ (η t₁ p.1 - η t₁ p.2) (v t₁ p.1 - v t₁ p.2) -
            inner ℝ (η t₂ p.1 - η t₂ p.2) (v t₂ p.1 - v t₂ p.2)| ∂μ₂ :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, Bpair p * |t₁ - t₂| ∂μ₂ :=
          integral_mono_ae
            (((h.integrable_quadratics hW hφ (ha.trans ht₁.1)).2.2.2.1.sub
              (h.integrable_quadratics hW hφ (ha.trans ht₂.1)).2.2.2.1).abs)
            (hBpair_int.mul_const _) hae_lip
      _ = (∫ p, Bpair p ∂μ₂) * |t₁ - t₂| := integral_mul_const _ _
  obtain ⟨hc_η2, hc_v2⟩ := continuousOn_sq_diff_Icc h hW hφ ha hab
  have halign_int : IntervalIntegrable (fun s ↦ ∫ p, φ ‖η s p.1 - η s p.2‖ *
      inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2) ∂μ₂) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (integrable_align_prod_Ioc h hφ ha hab).integral_prod_left
  refine sub_le_integral_of_lipschitzOn hab hlip
    (((hc_v2.sub (continuousOn_const.mul hc_η2)).intervalIntegrable_of_Icc hab).sub halign_int)
    fun s hs ↦ ?_
  have hs0 : 0 < s := ha.trans_lt hs.1
  obtain ⟨D, hD, hDle⟩ := hasDerivWithinAt_crossTermMultiD h hW hφ hs0.le
  exact ⟨D, hD.hasDerivAt (Ici_mem_nhds hs0), hDle⟩

/-! ### Section 3: Integral nonlinear Grönwall inequality -/

private lemma rpow_neg_sub_ge {p u v : ℝ} (hp : 1 < p) (hv : 0 < v) (hvu : v ≤ u) :
    (p - 1) * u ^ (-p) * (u - v) ≤ v ^ (1 - p) - u ^ (1 - p) := by
  rcases eq_or_lt_of_le hvu with rfl | hlt
  · simp
  · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (1 - p)) (Set.Icc v u) :=
      fun x hx ↦ (Real.continuousAt_rpow_const x (1 - p)
        (Or.inl (hv.trans_le hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo v u,
        HasDerivAt (fun y : ℝ ↦ y ^ (1 - p)) ((1 - p) * x ^ (-p)) x := fun x hx ↦ by
      simpa [show 1 - p - 1 = -p by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (hv.trans hx.1).ne')
    obtain ⟨w, hw, hw_eq⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ (1 - p))
      (fun x ↦ (1 - p) * x ^ (-p)) hlt hcont hderiv
    have hpow : u ^ (-p) ≤ w ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (hv.trans hw.1) hw.2.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_right
      (show (u ^ (1 - p) - v ^ (1 - p)) / (u - v) ≤ (1 - p) * u ^ (-p) by rw [← hw_eq]; nlinarith)
      (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hmul
    linarith

private lemma integral_rpow_decay {E : ℝ → ℝ} (hcont : ContinuousOn E (Set.Ici 0))
    (hnn : ∀ t ≥ 0, 0 ≤ E t) {p c : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hineq : ∀ a b, 0 ≤ a → a ≤ b → E b - E a ≤ -c * ∫ s in a..b, E s ^ p) :
    ∃ C > 0, ∀ t ≥ 0, E t ≤ C * (1 + t) ^ (-(1 / (p - 1))) := by
  have hanti : AntitoneOn E (Set.Ici 0) := fun a ha b _ hab ↦ by
    have hge : 0 ≤ ∫ s in a..b, E s ^ p :=
      intervalIntegral.integral_nonneg hab fun s hs ↦ Real.rpow_nonneg (hnn s (ha.trans hs.1)) p
    linarith [hineq a b ha hab, mul_nonneg hc.le hge]
  have hlower : ∀ t ≥ 0, 0 < E t → c * (p - 1) * t ≤ E t ^ (1 - p) - E 0 ^ (1 - p) := by
    intro t ht hEt
    rcases eq_or_lt_of_le ht with rfl | ht_pos
    · simp
    · have hη_bd : ∀ η ∈ Set.Ioo (0 : ℝ) 1,
          (1 - η) ^ p * (c * (p - 1) * t) ≤ E t ^ (1 - p) - E 0 ^ (1 - p) := fun η hη ↦ by
        have huc : UniformContinuousOn E (Set.Icc 0 t) :=
          isCompact_Icc.uniformContinuousOn_of_continuous (hcont.mono fun _ hs ↦ hs.1)
        obtain ⟨δ, hδ, hδp⟩ := Metric.uniformContinuousOn_iff.mp huc (η * E t)
          (mul_pos hη.1 hEt)
        obtain ⟨N, hN⟩ := exists_nat_gt (t / δ)
        have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le (div_pos ht_pos hδ) hN.le
        set hstep : ℝ := t / (N : ℝ)
        have hstep_lt : hstep < δ :=
          (div_lt_iff₀ hN_pos).mpr (((div_lt_iff₀ hδ).mp hN).trans_eq (mul_comm _ _))
        set tk : ℕ → ℝ := fun k ↦ (k : ℝ) * hstep
        have htk_mem : ∀ k ≤ N, tk k ∈ Set.Icc 0 t := fun k hk ↦
          ⟨mul_nonneg (Nat.cast_nonneg k) (by positivity),
            (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)).trans_eq
              (mul_div_cancel₀ t hN_pos.ne')⟩
        have hstep_ineq : ∀ k ∈ Finset.range N,
            (1 - η) ^ p * (c * (p - 1) * hstep) ≤
              E (tk (k + 1)) ^ (1 - p) - E (tk k) ^ (1 - p) := fun k hk ↦ by
          have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
          have htk_cc := htk_mem k (Nat.le_of_succ_le hkN)
          have htk1_cc := htk_mem (k + 1) hkN
          have hdiff_t : tk (k + 1) - tk k = hstep := by
            simp only [tk, Nat.cast_add, Nat.cast_one]; ring
          have hle_t : tk k ≤ tk (k + 1) := by linarith [show (0 : ℝ) ≤ hstep by positivity]
          have hE_k1_pos : 0 < E (tk (k + 1)) := lt_of_lt_of_le hEt (hanti htk1_cc.1 ht htk1_cc.2)
          have hE_le : E (tk (k + 1)) ≤ E (tk k) := hanti htk_cc.1 htk1_cc.1 hle_t
          have hE_k_pos : 0 < E (tk k) := lt_of_lt_of_le hE_k1_pos hE_le
          have hosc : E (tk k) - E (tk (k + 1)) < η * E t := by
            have h := hδp (tk (k + 1)) htk1_cc (tk k) htk_cc (by
              rw [Real.dist_eq, hdiff_t, abs_of_pos (by positivity)]; exact hstep_lt)
            rwa [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hE_le)] at h
          have hratio : 1 - η ≤ E (tk (k + 1)) / E (tk k) := by
            rw [le_div_iff₀ hE_k_pos]
            nlinarith [hη.1, hanti htk_cc.1 ht htk_cc.2]
          have hint_lb : E (tk (k + 1)) ^ p * hstep ≤ ∫ s in tk k..tk (k + 1), E s ^ p := by
            have hEp_cont : ContinuousOn (fun s ↦ E s ^ p) (Set.Icc (tk k) (tk (k + 1))) :=
              fun s hs ↦ (Real.continuousAt_rpow_const (E s) p
                (Or.inr (by linarith))).comp_continuousWithinAt
                (hcont.mono (fun _ (hu : _ ∈ Set.Icc (tk k) (tk (k + 1))) ↦
                  htk_cc.1.trans hu.1) s hs)
            have hmono := intervalIntegral.integral_mono_on hle_t
              (intervalIntegrable_const (μ := volume)) (hEp_cont.intervalIntegrable_of_Icc hle_t)
              fun s hs ↦ Real.rpow_le_rpow hE_k1_pos.le
                (hanti (htk_cc.1.trans hs.1) htk1_cc.1 hs.2) (by linarith)
            simpa only [intervalIntegral.integral_const, smul_eq_mul, hdiff_t, mul_comm] using hmono
          have hE_drop : c * E (tk (k + 1)) ^ p * hstep ≤ E (tk k) - E (tk (k + 1)) := by
            linarith [hineq (tk k) (tk (k + 1)) htk_cc.1 hle_t,
              mul_le_mul_of_nonneg_left hint_lb hc.le]
          have hdiv_pow : E (tk k) ^ (-p) * E (tk (k + 1)) ^ p =
              (E (tk (k + 1)) / E (tk k)) ^ p := by
            rw [Real.div_rpow hE_k1_pos.le hE_k_pos.le, div_eq_mul_inv,
              ← Real.rpow_neg hE_k_pos.le, mul_comm]
          calc (1 - η) ^ p * (c * (p - 1) * hstep)
              ≤ (E (tk (k + 1)) / E (tk k)) ^ p * (c * (p - 1) * hstep) :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (by linarith [hη.2]) hratio (by linarith)) (by positivity)
            _ = (p - 1) * E (tk k) ^ (-p) * (c * E (tk (k + 1)) ^ p * hstep) := by
                rw [← hdiv_pow]; ring
            _ ≤ (p - 1) * E (tk k) ^ (-p) * (E (tk k) - E (tk (k + 1))) :=
                mul_le_mul_of_nonneg_left hE_drop
                  (mul_nonneg (sub_pos.mpr hp).le (Real.rpow_nonneg hE_k_pos.le (-p)))
            _ ≤ E (tk (k + 1)) ^ (1 - p) - E (tk k) ^ (1 - p) :=
                rpow_neg_sub_ge hp hE_k1_pos hE_le
        have hsum := Finset.sum_le_sum hstep_ineq
        rw [Finset.sum_range_sub (fun k ↦ E (tk k) ^ (1 - p)) N,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          show tk 0 = 0 by simp [tk],
          show tk N = t by simp only [tk, hstep]; exact mul_div_cancel₀ t hN_pos.ne'] at hsum
        have hmulN : (N : ℝ) * ((1 - η) ^ p * (c * (p - 1) * hstep)) =
            (1 - η) ^ p * (c * (p - 1) * t) := by
          simp only [hstep]; field_simp [hN_pos.ne']
        linarith
      have htend : Tendsto (fun η : ℝ ↦ (1 - η) ^ p * (c * (p - 1) * t))
          (𝓝[>] (0 : ℝ)) (𝓝 (c * (p - 1) * t)) := by
        have hc0 : ContinuousAt (fun η : ℝ ↦ (1 - η) ^ p * (c * (p - 1) * t)) 0 :=
          ((Real.continuousAt_rpow_const (1 - (0 : ℝ)) p (Or.inl (by norm_num))).comp
            (continuousAt_const.sub continuousAt_id)).mul continuousAt_const
        simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
      refine le_of_tendsto htend ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with η hη
      exact hη_bd η hη
  rcases eq_or_lt_of_le (hnn 0 le_rfl) with hE0 | hE0
  · refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    rw [le_antisymm ((hanti le_rfl ht ht).trans_eq hE0.symm) (hnn t ht)]; positivity
  · set a₀ : ℝ := min (E 0 ^ (1 - p)) (c * (p - 1))
    have ha₀ : 0 < a₀ := lt_min (Real.rpow_pos_of_pos hE0 _) (mul_pos hc (sub_pos.mpr hp))
    refine ⟨a₀ ^ (-(1 / (p - 1))), Real.rpow_pos_of_pos ha₀ _, fun t ht ↦ ?_⟩
    rcases eq_or_lt_of_le (hnn t ht) with hEt | hEt
    · rw [← hEt]; positivity
    · have hge : a₀ * (1 + t) ≤ E t ^ (1 - p) := by
        nlinarith [hlower t ht hEt, min_le_left (E 0 ^ (1 - p)) (c * (p - 1)),
          min_le_right (E 0 ^ (1 - p)) (c * (p - 1)), ht]
      have hpow := Real.rpow_le_rpow_of_nonpos (z := -(1 / (p - 1)))
        (mul_pos ha₀ (by linarith)) hge
        (neg_nonpos.mpr (div_nonneg zero_le_one (sub_pos.mpr hp).le))
      rw [← Real.rpow_mul hEt.le,
        show (1 - p) * -(1 / (p - 1)) = 1 by field_simp [(sub_pos.mpr hp).ne']; ring,
        Real.rpow_one, Real.mul_rpow ha₀.le (by linarith)] at hpow
      exact hpow

/-! ### Section 4: Singular communication weights (`Proposition 6.1(ii)`) -/

/-- **Proposition 6.1(ii)** (`LT_hydro_final_v2.tex:2467-2481`): if `φ` is bounded below by
`ψ_m > 0` on `[0, ∞)` and satisfies the weak singularity bound `φ(r) ≤ B r^{-α}` on `(0, R]` with
`0 < α < 2`, then the multi-dimensional `L²` position--velocity deviation `l2DeviationMultiD`
decays algebraically at rate `(1 + t)^{-(2 - α)/α}`. -/
theorem prop_6_1_ii {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsLagrangianSolMultiD W φ ρ₀ η v) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {ψ_m α R B : ℝ} (hψm : 0 < ψ_m)
    (hlow : ∀ r ≥ 0, ψ_m ≤ φ r) (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 < R) (hB : 0 < B)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) :
    ∃ C > 0, ∀ t ≥ 0,
      l2DeviationMultiD (densityMeasure ρ₀) η v t ≤
        C * (1 + t) ^ (-((2 - α) / α)) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun t ht ↦ ?_⟩
    have hzero : l2DeviationMultiD (densityMeasure ρ₀) η v t = 0 := by
      rw [l2DeviationMultiD_apply]
      have : ∀ x y : EuclideanSpace ℝ (Fin 0),
          ‖η t x - η t y‖ ^ 2 + ‖v t x - v t y‖ ^ 2 = 0 := fun x y ↦ by
        rw [Subsingleton.elim (η t x) (η t y), Subsingleton.elim (v t x) (v t y)]; simp
      simp [this]
    rw [hzero]; positivity
  · have : IsProbabilityMeasure (densityMeasure ρ₀) := h.isProbabilityMeasure
    have hW' := (isLambdaLambdaConvex_iff W lam Lam).mp hW
    have hφ' := (isCommWeight_iff φ).mp hφ
    set μ₀ := densityMeasure ρ₀
    set μ₂ := μ₀.prod μ₀
    have : IsProbabilityMeasure μ₂ := inferInstance
    set ξ : ℝ := (1 / 2 : ℝ) * min (min lam 1) ψ_m
    have hξ_pos : 0 < ξ := by positivity [hW'.1]
    have hξ_lt : ξ < min (min lam 1) ψ_m :=
      mul_lt_of_lt_one_left (lt_min (lt_min hW'.1 one_pos) hψm) (by norm_num)
    have hξ_lt_lam : ξ < lam := hξ_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hξ_lt_one : ξ < 1 := hξ_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hξ_lt_ψm : ξ < ψ_m := hξ_lt.trans_le (min_le_right _ _)
    set E : ℝ → ℝ := fun t ↦
      freeEnergyMultiD W μ₀ η v t + ξ * crossTermMultiD μ₀ η v t +
        ξ * phiWeightEnergyMultiD φ μ₀ η t
    set c_diss : ℝ := min (ψ_m - ξ) (lam * ξ)
    have hc_diss : 0 < c_diss := lt_min (by linarith) (mul_pos hW'.1 hξ_pos)
    set c_low : ℝ := (1 / 2 : ℝ) * min (lam - ξ) (1 - ξ)
    have hc_low : 0 < c_low := mul_pos (by norm_num) (lt_min (by linarith) (by linarith))
    have hΦ_ic := integrable_and_continuousOn_phiWeightEnergyMultiD h hW hφ hα0 hα2 hR hB hup
    have hE_cont : ContinuousOn E (Set.Ici 0) :=
      ((h.continuousOn_observables hW hφ).1.add
        (continuousOn_const.mul (h.continuousOn_observables hW hφ).2.1)).add
        (continuousOn_const.mul hΦ_ic.2)
    have hE_coerc : ∀ t ≥ 0, c_low * l2DeviationMultiD μ₀ η v t ≤ E t := fun t ht ↦ by
      obtain ⟨h1, h2, h3, h4, _⟩ := h.integrable_quadratics hW hφ ht
      have hW_low : (lam / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ ≤
          ∫ p, (W (η t p.1 - η t p.2) - W 0) ∂μ₂ := by
        rw [← integral_const_mul]
        exact integral_mono (h1.const_mul (lam / 2)) h3 fun p ↦ (hW.quadratic_bounds _).1
      have hcr_low : -((1 / 2 : ℝ) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ +
            (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂μ₂) ≤ crossTermMultiD μ₀ η v t := by
        rw [crossTermMultiD_apply, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (h1.const_mul _) (h2.const_mul _), ← integral_neg]
        refine integral_mono ((h1.const_mul _).fun_add (h2.const_mul _)).neg h4 fun p ↦ ?_
        have hcs := abs_real_inner_le_norm (η t p.1 - η t p.2) (v t p.1 - v t p.2)
        have hsq := sq_nonneg (‖η t p.1 - η t p.2‖ - ‖v t p.1 - v t p.2‖)
        linarith [(abs_le.mp hcs).1]
      have hΦ_nn : 0 ≤ phiWeightEnergyMultiD φ μ₀ η t :=
        integral_nonneg fun _ ↦ (phiWeightIntegral_bounds hφ hα2 hR hB hup (norm_nonneg _)).1
      have hi1 : 0 ≤ ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
      have hi2 : 0 ≤ ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
      rw [h.l2DeviationMultiD_eq_prod hW hφ ht]
      have hmin : c_low * (∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ +
            ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂μ₂) ≤
          ((lam - ξ) / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ +
            ((1 - ξ) / 2) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂μ₂ := by
        rw [mul_add]
        exact add_le_add
          (mul_le_mul_of_nonneg_right
            (by dsimp only [c_low]; linarith [min_le_left (lam - ξ) (1 - ξ)]) hi1)
          (mul_le_mul_of_nonneg_right
            (by dsimp only [c_low]; linarith [min_le_right (lam - ξ) (1 - ξ)]) hi2)
      simp only [E, freeEnergyMultiD_apply]
      nlinarith [mul_le_mul_of_nonneg_left hcr_low hξ_pos.le, mul_nonneg hξ_pos.le hΦ_nn]
    have hL_nn : ∀ t ≥ 0, 0 ≤ l2DeviationMultiD μ₀ η v t := fun t ht ↦ by
      rw [h.l2DeviationMultiD_eq_prod hW hφ ht]
      exact add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hE_nn : ∀ t ≥ 0, 0 ≤ E t := fun t ht ↦
      le_trans (mul_nonneg hc_low.le (hL_nn t ht)) (hE_coerc t ht)
    have hE_diss : ∀ a b, 0 ≤ a → a ≤ b →
        E b - E a ≤ -c_diss * ∫ s in a..b, l2DeviationMultiD μ₀ η v s := fun a b ha hab ↦ by
      have hF := freeEnergyMultiD_sub_le h hW hφ hlow ha hab
      have hC := crossTermMultiD_sub_le h hW hφ ha hab
      have hΦ := phiWeightEnergyMultiD_sub_eq_integral hd h hW hφ hα0 hα2 hR hB hup ha hab
      obtain ⟨hc_η2, hc_v2⟩ := continuousOn_sq_diff_Icc h hW hφ ha hab
      have hi_η2 := hc_η2.intervalIntegrable_of_Icc (μ := volume) hab
      have hi_v2 := hc_v2.intervalIntegrable_of_Icc (μ := volume) hab
      have halign_int : IntervalIntegrable (fun s ↦ ∫ p, φ ‖η s p.1 - η s p.2‖ *
          inner ℝ (η s p.1 - η s p.2) (v s p.1 - v s p.2) ∂μ₂) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
        exact (integrable_align_prod_Ioc h hφ ha hab).integral_prod_left
      rw [intervalIntegral.integral_sub (hi_v2.sub (hi_η2.const_mul lam)) halign_int,
        intervalIntegral.integral_sub hi_v2 (hi_η2.const_mul lam),
        intervalIntegral.integral_const_mul] at hC
      have hIv_nn : 0 ≤ ∫ s in a..b, ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂μ₂ :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hIη_nn : 0 ≤ ∫ s in a..b, ∫ p, ‖η s p.1 - η s p.2‖ ^ 2 ∂μ₂ :=
        intervalIntegral.integral_nonneg hab fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have hL_int : ∫ s in a..b, l2DeviationMultiD μ₀ η v s =
          (∫ s in a..b, ∫ p, ‖η s p.1 - η s p.2‖ ^ 2 ∂μ₂) +
            ∫ s in a..b, ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂μ₂ := by
        rw [← intervalIntegral.integral_add hi_η2 hi_v2]
        exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [Set.uIcc_of_le hab] at hs
          exact h.l2DeviationMultiD_eq_prod hW hφ (ha.trans hs.1)
      have hcomb : E b - E a ≤ -(ψ_m - ξ) * (∫ s in a..b, ∫ p, ‖v s p.1 - v s p.2‖ ^ 2 ∂μ₂) -
          (lam * ξ) * (∫ s in a..b, ∫ p, ‖η s p.1 - η s p.2‖ ^ 2 ∂μ₂) := by
        have hCξ := mul_le_mul_of_nonneg_left hC hξ_pos.le
        have hΦξ := congrArg (ξ * ·) hΦ
        dsimp only [E]; linarith
      rw [hL_int]
      linarith [mul_le_mul_of_nonneg_right (min_le_left (ψ_m - ξ) (lam * ξ)) hIv_nn,
        mul_le_mul_of_nonneg_right (min_le_right (ψ_m - ξ) (lam * ξ)) hIη_nn]
    have hL_unif : ∀ t ≥ 0, l2DeviationMultiD μ₀ η v t ≤ E 0 / c_low := fun t ht ↦ by
      have hEt_le : E t ≤ E 0 := by
        have hI_nn : 0 ≤ ∫ s in (0 : ℝ)..t, l2DeviationMultiD μ₀ η v s :=
          intervalIntegral.integral_nonneg ht fun s hs ↦ hL_nn s hs.1
        linarith [hE_diss 0 t le_rfl ht, mul_nonneg hc_diss.le hI_nn]
      exact (le_div_iff₀ hc_low).mpr (by rw [mul_comm]; exact (hE_coerc t ht).trans hEt_le)
    set q : ℝ := (2 - α) / 2
    have hq_pos : 0 < q := by positivity [show 0 < 2 - α by linarith]
    have hq_lt1 : q < 1 := by simp only [q]; linarith
    set M₀ : ℝ := E 0 / c_low
    have hM₀_nn : 0 ≤ M₀ := div_nonneg (hE_nn 0 le_rfl) hc_low.le
    set C₁ : ℝ := max (Lam / 2 + ξ / 2) (1 / 2 + ξ / 2)
    have hC₁_pos : 0 < C₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    set C_E : ℝ := (C₁ + ξ * (φ R / 2)) * M₀ ^ (1 - q) + ξ * (B / (2 - α))
    have hφR_nn : 0 ≤ φ R / 2 := div_nonneg (hφ'.1 R hR.le) (by norm_num)
    have hCE_pos : 0 < C_E := by
      have h1 : 0 ≤ (C₁ + ξ * (φ R / 2)) * M₀ ^ (1 - q) :=
        mul_nonneg (add_nonneg hC₁_pos.le (mul_nonneg hξ_pos.le hφR_nn))
          (Real.rpow_nonneg hM₀_nn _)
      dsimp only [C_E]
      linarith [mul_pos hξ_pos (div_pos hB (by linarith : 0 < 2 - α))]
    have hE_upper : ∀ t ≥ 0, E t ≤ C_E * l2DeviationMultiD μ₀ η v t ^ q := fun t ht ↦ by
      obtain ⟨h1, h2, h3, h4, _⟩ := h.integrable_quadratics hW hφ ht
      have hW_up : ∫ p, (W (η t p.1 - η t p.2) - W 0) ∂μ₂ ≤
          (Lam / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ := by
        rw [← integral_const_mul]
        exact integral_mono h3 (h1.const_mul (Lam / 2)) fun p ↦ (hW.quadratic_bounds _).2
      have hcr_up : crossTermMultiD μ₀ η v t ≤
          (1 / 2 : ℝ) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ +
            (1 / 2 : ℝ) * ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂μ₂ := by
        rw [crossTermMultiD_apply, ← integral_const_mul, ← integral_const_mul,
          ← integral_add (h1.const_mul _) (h2.const_mul _)]
        exact integral_mono h4 ((h1.const_mul _).fun_add (h2.const_mul _)) fun p ↦
          (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by
            nlinarith [sq_nonneg (‖η t p.1 - η t p.2‖ - ‖v t p.1 - v t p.2‖)]))
      have hi1 : 0 ≤ ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
      have hi2 : 0 ≤ ∫ p, ‖v t p.1 - v t p.2‖ ^ 2 ∂μ₂ := integral_nonneg fun _ ↦ sq_nonneg _
      have hFC_le : freeEnergyMultiD W μ₀ η v t + ξ * crossTermMultiD μ₀ η v t ≤
          C₁ * l2DeviationMultiD μ₀ η v t := by
        rw [h.l2DeviationMultiD_eq_prod hW hφ ht, mul_add, freeEnergyMultiD_apply]
        nlinarith [mul_le_mul_of_nonneg_right (le_max_left (Lam / 2 + ξ / 2) (1 / 2 + ξ / 2)) hi1,
          mul_le_mul_of_nonneg_right (le_max_right (Lam / 2 + ξ / 2) (1 / 2 + ξ / 2)) hi2,
          mul_le_mul_of_nonneg_left hcr_up hξ_pos.le]
      have hrpow_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (‖η t p.1 - η t p.2‖ ^ 2) ^ q) μ₂ := by
        refine ((integrable_const (1 : ℝ)).add h1).mono'
          ((((((h.continuous_eta t).comp continuous_fst).sub
            ((h.continuous_eta t).comp continuous_snd)).norm.pow 2).rpow_const
            fun _ ↦ Or.inr hq_pos.le).aestronglyMeasurable) (.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (sq_nonneg _) q)]
        set u := ‖η t p.1 - η t p.2‖ ^ 2
        by_cases hu : u ≤ 1
        · calc u ^ q ≤ 1 ^ q := Real.rpow_le_rpow (sq_nonneg _) hu hq_pos.le
            _ = 1 := Real.one_rpow q
            _ ≤ 1 + u := by linarith [sq_nonneg ‖η t p.1 - η t p.2‖]
        · calc u ^ q ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu) hq_lt1.le
            _ = u := Real.rpow_one u
            _ ≤ 1 + u := by linarith
      have hjensen : ∫ p, (‖η t p.1 - η t p.2‖ ^ 2) ^ q ∂μ₂ ≤
          (∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂) ^ q :=
        (Real.concaveOn_rpow hq_pos.le hq_lt1.le).le_map_integral
          (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hq_pos.le)
          isClosed_Ici (.of_forall fun _ ↦ sq_nonneg _) h1 hrpow_int
      have hΦ_le : phiWeightEnergyMultiD φ μ₀ η t ≤
          (B / (2 - α)) * l2DeviationMultiD μ₀ η v t ^ q +
            (φ R / 2) * l2DeviationMultiD μ₀ η v t := by
        have h1step : ∫ p, phiWeightIntegral φ ‖η t p.1 - η t p.2‖ ∂μ₂ ≤
            (B / (2 - α)) * ∫ p, (‖η t p.1 - η t p.2‖ ^ 2) ^ q ∂μ₂ +
              (φ R / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ := by
          rw [← integral_const_mul, ← integral_const_mul,
            ← integral_add (hrpow_int.const_mul _) (h1.const_mul _)]
          refine integral_mono (hΦ_ic.1 t ht)
            ((hrpow_int.const_mul _).fun_add (h1.const_mul _)) fun p ↦ ?_
          have hbd := (phiWeightIntegral_bounds hφ hα2 hR hB hup
            (norm_nonneg (η t p.1 - η t p.2))).2
          have hpow_eq : ‖η t p.1 - η t p.2‖ ^ (2 - α) = (‖η t p.1 - η t p.2‖ ^ 2) ^ q := by
            rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _)]; congr 1; simp only [q]; ring
          rwa [← hpow_eq]
        have hη_le_L : ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ ≤ l2DeviationMultiD μ₀ η v t := by
          rw [h.l2DeviationMultiD_eq_prod hW hφ ht]; linarith
        have hB2 : 0 ≤ B / (2 - α) := by positivity
        rw [phiWeightEnergyMultiD_apply]
        calc ∫ p, phiWeightIntegral φ ‖η t p.1 - η t p.2‖ ∂μ₂
            ≤ (B / (2 - α)) * (∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂) ^ q +
                (φ R / 2) * ∫ p, ‖η t p.1 - η t p.2‖ ^ 2 ∂μ₂ :=
              h1step.trans (add_le_add (mul_le_mul_of_nonneg_left hjensen hB2) le_rfl)
          _ ≤ (B / (2 - α)) * l2DeviationMultiD μ₀ η v t ^ q +
                (φ R / 2) * l2DeviationMultiD μ₀ η v t :=
              add_le_add (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hi1 hη_le_L hq_pos.le) hB2)
                (mul_le_mul_of_nonneg_left hη_le_L hφR_nn)
      have hL_rpow : l2DeviationMultiD μ₀ η v t ≤
          M₀ ^ (1 - q) * l2DeviationMultiD μ₀ η v t ^ q := by
        rcases eq_or_lt_of_le (hL_nn t ht) with hL0 | hLpos
        · rw [← hL0, Real.zero_rpow hq_pos.ne', mul_zero]
        · calc l2DeviationMultiD μ₀ η v t
              = l2DeviationMultiD μ₀ η v t ^ (1 - q) * l2DeviationMultiD μ₀ η v t ^ q := by
                rw [← Real.rpow_add hLpos, sub_add_cancel, Real.rpow_one]
            _ ≤ M₀ ^ (1 - q) * l2DeviationMultiD μ₀ η v t ^ q :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow hLpos.le (hL_unif t ht) (by linarith))
                  (Real.rpow_nonneg hLpos.le q)
      have hcoeff_nn : 0 ≤ C₁ + ξ * (φ R / 2) :=
        add_nonneg hC₁_pos.le (mul_nonneg hξ_pos.le hφR_nn)
      calc E t
          ≤ (C₁ + ξ * (φ R / 2)) * l2DeviationMultiD μ₀ η v t +
              (ξ * (B / (2 - α))) * l2DeviationMultiD μ₀ η v t ^ q := by
            have hΦξ := mul_le_mul_of_nonneg_left hΦ_le hξ_pos.le
            dsimp only [E]; linarith
        _ ≤ (C₁ + ξ * (φ R / 2)) * (M₀ ^ (1 - q) * l2DeviationMultiD μ₀ η v t ^ q) +
              (ξ * (B / (2 - α))) * l2DeviationMultiD μ₀ η v t ^ q :=
            add_le_add (mul_le_mul_of_nonneg_left hL_rpow hcoeff_nn) le_rfl
        _ = C_E * l2DeviationMultiD μ₀ η v t ^ q := by simp only [C_E]; ring
    set p : ℝ := 1 / q
    have hp : 1 < p := by simp only [p, q]; rw [one_div_div, one_lt_div (by linarith)]; linarith
    set c_gron : ℝ := c_diss * C_E ^ (-p)
    have hc_gron : 0 < c_gron := mul_pos hc_diss (Real.rpow_pos_of_pos hCE_pos _)
    have hE_gron : ∀ a b, 0 ≤ a → a ≤ b → E b - E a ≤ -c_gron * ∫ s in a..b, E s ^ p := by
      intro a b ha hab
      have hEp_cont : ContinuousOn (fun s ↦ E s ^ p) (Set.Icc a b) := fun s hs ↦
        (Real.continuousAt_rpow_const (E s) p (Or.inr (by linarith))).comp_continuousWithinAt
          (hE_cont.mono (fun _ (hu : _ ∈ Set.Icc a b) ↦ ha.trans hu.1) s hs)
      have hmono : ∫ s in a..b, C_E ^ (-p) * E s ^ p ≤ ∫ s in a..b, l2DeviationMultiD μ₀ η v s := by
        refine intervalIntegral.integral_mono_on hab
          ((continuousOn_const.mul hEp_cont).intervalIntegrable_of_Icc hab)
          (((h.continuousOn_observables hW hφ).2.2.mono
            (fun _ (hu : _ ∈ Set.Icc a b) ↦ ha.trans hu.1)).intervalIntegrable_of_Icc hab)
          fun s hs ↦ ?_
        have hs0 : 0 ≤ s := ha.trans hs.1
        have hpow := Real.rpow_le_rpow (hE_nn s hs0) (hE_upper s hs0) (by linarith : (0 : ℝ) ≤ p)
        rw [Real.mul_rpow hCE_pos.le (Real.rpow_nonneg (hL_nn s hs0) q),
          ← Real.rpow_mul (hL_nn s hs0),
          show q * p = 1 by simp only [p]; exact mul_one_div_cancel hq_pos.ne',
          Real.rpow_one] at hpow
        have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hCE_pos.le (-p))
        rw [← mul_assoc, ← Real.rpow_add hCE_pos, neg_add_cancel, Real.rpow_zero, one_mul] at hmul
        exact hmul
      rw [intervalIntegral.integral_const_mul] at hmono
      simp only [c_gron]
      linarith [hE_diss a b ha hab, mul_le_mul_of_nonneg_left hmono hc_diss.le]
    obtain ⟨C_decay, hCd_pos, hCd⟩ := integral_rpow_decay hE_cont hE_nn hp hc_gron hE_gron
    have hexp : -(1 / (p - 1)) = -((2 - α) / α) := by
      simp only [p, q]; field_simp [hα0.ne', (show (2 : ℝ) - α ≠ 0 by linarith)]; ring
    refine ⟨C_decay / c_low, div_pos hCd_pos hc_low, fun t ht ↦ ?_⟩
    have h1 := (hE_coerc t ht).trans (hCd t ht)
    rw [hexp] at h1
    simpa only [div_mul_eq_mul_div] using
      (le_div_iff₀ hc_low).mpr (by rw [mul_comm]; exact h1)

/-! ### Section 5: Main multi-dimensional Eulerian convergence (`Theorem 1.3`) -/

private lemma eulerian_com_and_sum_le_sqrt_l2 {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {lam Lam : ℝ} {φ : ℝ → ℝ} {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalEulerAlignmentMultiD W φ ρ u) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) :
    ∃ η v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      IsLagrangianSolMultiD W φ (ρ 0) η v ∧
      (∀ t ≥ 0, centerOfMass (densityMeasure (ρ t)) =
        centerOfMass (densityMeasure (ρ 0)) + t • asympVelocity (densityMeasure (ρ 0)) (u 0)) ∧
      (∀ t ≥ 0,
        TauCeti.wassersteinEDist 2 (densityMeasure (ρ t))
            (Measure.dirac (centerOfMass (densityMeasure (ρ t)))) +
          eLpNorm (fun z ↦ u t z - asympVelocity (densityMeasure (ρ 0)) (u 0)) 2
            (densityMeasure (ρ t)) ≤
          ENNReal.ofReal (Real.sqrt (l2DeviationMultiD (densityMeasure (ρ 0)) η v t))) := by
  obtain ⟨η, v, hL, hv_eq, hmap, _⟩ := h.exists_lagrangian hW hφ
  have : IsProbabilityMeasure (densityMeasure (ρ 0)) := hL.isProbabilityMeasure
  set μ₀ := densityMeasure (ρ 0)
  have hv0 : v 0 = u 0 := funext fun x ↦ by rw [hv_eq 0 le_rfl x, hL.eta_zero x]
  have hcom_int : ∀ t ≥ 0, centerOfMass (densityMeasure (ρ t)) = ∫ x, η t x ∂μ₀ := fun t ht ↦ by
    rw [centerOfMass_def, hmap t ht]
    exact integral_map (hL.continuous_eta t).measurable.aemeasurable
      continuous_id.aestronglyMeasurable
  have hcom : ∀ t ≥ 0, centerOfMass (densityMeasure (ρ t)) =
      centerOfMass μ₀ + t • asympVelocity μ₀ (u 0) := fun t ht ↦ by
    rw [hcom_int t ht, hL.centerOfMass_linear hW hφ ht, hv0]
  refine ⟨η, v, hL, hcom, fun t ht ↦ ?_⟩
  set η_c := centerOfMass (densityMeasure (ρ t))
  set u_inf := asympVelocity μ₀ (u 0)
  have hW2 : TauCeti.wassersteinEDist 2 (densityMeasure (ρ t)) (Measure.dirac η_c) ≤
      ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) *
        ∫ x, ∫ y, ‖η t x - η t y‖ ^ 2 ∂μ₀ ∂μ₀)) := by
    have hdirac : μ₀.map (fun _ ↦ η_c) = Measure.dirac η_c := by
      rw [Measure.map_const, measure_univ, one_smul]
    have hmean : ∫ x, (η t x - η_c) ∂μ₀ = 0 := by
      rw [integral_sub ((hL.memLp_eta ht).integrable one_le_two) (integrable_const _),
        integral_const, probReal_univ, one_smul, ← hcom_int t ht, sub_self]
    have hle := lem_wst_two_symm (hL.continuous_eta t).measurable measurable_const
      ((hL.memLp_eta ht).sub (memLp_const η_c)) hmean
    rw [← hmap t ht, hdirac] at hle
    simpa only [sub_sub_sub_cancel_right] using hle
  have hvel : eLpNorm (fun z ↦ u t z - u_inf) 2 (densityMeasure (ρ t)) =
      ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) *
        ∫ x, ∫ y, ‖v t x - v t y‖ ^ 2 ∂μ₀ ∂μ₀)) :=
    eLpNorm_two_vel_sub_eq (hmap t ht) (hL.continuous_eta t).measurable
      (h.u_contDiff.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      (hv_eq t ht) (hL.memLp_v ht) (by rw [hL.momentum_conserved hW hφ ht, hv0])
  set A : ℝ := ∫ x, ∫ y, ‖η t x - η t y‖ ^ 2 ∂μ₀ ∂μ₀
  set B : ℝ := ∫ x, ∫ y, ‖v t x - v t y‖ ^ 2 ∂μ₀ ∂μ₀
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hAB : A + B = l2DeviationMultiD μ₀ η v t := by
    obtain ⟨h1, h2, _⟩ := hL.integrable_quadratics hW hφ ht
    rw [hL.l2DeviationMultiD_eq_prod hW hφ ht]
    exact congrArg₂ (· + ·) (integral_prod _ h1).symm (integral_prod _ h2).symm
  have hsqrt_add : Real.sqrt ((1 / 2 : ℝ) * A) + Real.sqrt ((1 / 2 : ℝ) * B) ≤
      Real.sqrt (A + B) := by
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    refine Real.sqrt_le_sqrt ?_
    nlinarith [Real.sq_sqrt (show 0 ≤ (1 / 2 : ℝ) * A by positivity),
      Real.sq_sqrt (show 0 ≤ (1 / 2 : ℝ) * B by positivity),
      sq_nonneg (Real.sqrt ((1 / 2 : ℝ) * A) - Real.sqrt ((1 / 2 : ℝ) * B))]
  calc TauCeti.wassersteinEDist 2 (densityMeasure (ρ t)) (Measure.dirac η_c) +
          eLpNorm (fun z ↦ u t z - u_inf) 2 (densityMeasure (ρ t))
      ≤ ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * A)) +
          ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * B)) := add_le_add hW2 hvel.le
    _ = ENNReal.ofReal (Real.sqrt ((1 / 2 : ℝ) * A) + Real.sqrt ((1 / 2 : ℝ) * B)) :=
        (ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).symm
    _ ≤ ENNReal.ofReal (Real.sqrt (l2DeviationMultiD μ₀ η v t)) :=
        ENNReal.ofReal_le_ofReal (hAB ▸ hsqrt_add)

/-- **Theorem 1.3(i)** (`LT_hydro_final_v2.tex:478-499`): for a classical multi-dimensional solution
`(ρ, u)` with a `(λ, Λ)`-convex interaction potential and a bounded radial communication weight
`0 < ψ_m ≤ φ ≤ ψ_M`, the center of mass moves linearly at velocity `u_∞`, and both the
`2`-Wasserstein distance `W_2(ρ(t), δ_{η_c(t)})` and velocity fluctuation `‖u(t) - u_∞‖_{L^2(ρ(t))}`
decay exponentially as `t → ∞`. -/
theorem thm_1_3_i {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalEulerAlignmentMultiD W φ ρ u) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {ψ_m ψ_M : ℝ} (hψm : 0 < ψ_m)
    (hlow : ∀ r ≥ 0, ψ_m ≤ φ r) (hup : ∀ r ≥ 0, φ r ≤ ψ_M) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    (∀ t ≥ 0, η_c t = centerOfMass (μ 0) + t • u_inf) ∧
      ∃ C > 0, ∃ γ > 0, ∀ t ≥ 0,
        TauCeti.wassersteinEDist 2 (μ t) (Measure.dirac (η_c t)) +
          eLpNorm (fun z ↦ u t z - u_inf) 2 (μ t) ≤
            ENNReal.ofReal (C * Real.exp (-γ * t)) := by
  obtain ⟨η, v, hL, hcom, hsum⟩ := eulerian_com_and_sum_le_sqrt_l2 h hW hφ
  obtain ⟨C, hC, γ, hγ, hdec⟩ := prop_6_1_i hL hW hφ hψm hlow hup
  refine ⟨hcom, Real.sqrt C, Real.sqrt_pos.mpr hC, γ / 2, half_pos hγ, fun t ht ↦ ?_⟩
  refine (hsum t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt (l2DeviationMultiD (densityMeasure (ρ 0)) η v t)
      ≤ Real.sqrt (C * Real.exp (-γ * t)) := Real.sqrt_le_sqrt (hdec t ht)
    _ = Real.sqrt C * Real.sqrt (Real.exp (-γ * t)) := Real.sqrt_mul hC.le _
    _ = Real.sqrt C * Real.exp (-(γ / 2) * t) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring

/-- **Theorem 1.3(ii)** (`LT_hydro_final_v2.tex:478-499`): for a classical multi-dimensional
solution `(ρ, u)` with a `(λ, Λ)`-convex interaction potential and a weakly singular radial
communication weight `φ(r) ≥ ψ_m > 0` satisfying `φ(r) ≤ B r^{-α}` on `(0, R]` with `0 < α < 2`,
the center of mass moves linearly at velocity `u_∞`, and both `W_2(ρ(t), δ_{η_c(t)})` and
`‖u(t) - u_∞‖_{L^2(ρ(t))}` decay algebraically at rate `(1 + t)^{-(1/α - 1/2)}`. -/
theorem thm_1_3_ii {d : ℕ} {W : EuclideanSpace ℝ (Fin d) → ℝ} {lam Lam : ℝ} {φ : ℝ → ℝ}
    {ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (h : IsClassicalEulerAlignmentMultiD W φ ρ u) (hW : IsLambdaLambdaConvex W lam Lam)
    (hφ : IsCommWeight φ) {ψ_m α R B : ℝ} (hψm : 0 < ψ_m)
    (hlow : ∀ r ≥ 0, ψ_m ≤ φ r) (hα0 : 0 < α) (hα2 : α < 2) (hR : 0 < R) (hB : 0 < B)
    (hup : ∀ r ∈ Set.Ioc 0 R, φ r ≤ B * r ^ (-α)) :
    let μ := fun t ↦ densityMeasure (ρ t)
    let η_c := fun t ↦ centerOfMass (μ t)
    let u_inf := asympVelocity (μ 0) (u 0)
    (∀ t ≥ 0, η_c t = centerOfMass (μ 0) + t • u_inf) ∧
      ∃ C > 0, ∀ t ≥ 0,
        TauCeti.wassersteinEDist 2 (μ t) (Measure.dirac (η_c t)) +
          eLpNorm (fun z ↦ u t z - u_inf) 2 (μ t) ≤
            ENNReal.ofReal (C * (1 + t) ^ (-(1 / α - 1 / 2))) := by
  obtain ⟨η, v, hL, hcom, hsum⟩ := eulerian_com_and_sum_le_sqrt_l2 h hW hφ
  obtain ⟨C, hC, hdec⟩ := prop_6_1_ii hL hW hφ hψm hlow hα0 hα2 hR hB hup
  refine ⟨hcom, Real.sqrt C, Real.sqrt_pos.mpr hC, fun t ht ↦ ?_⟩
  refine (hsum t ht).trans (ENNReal.ofReal_le_ofReal ?_)
  calc Real.sqrt (l2DeviationMultiD (densityMeasure (ρ 0)) η v t)
      ≤ Real.sqrt (C * (1 + t) ^ (-((2 - α) / α))) := Real.sqrt_le_sqrt (hdec t ht)
    _ = Real.sqrt C * Real.sqrt ((1 + t) ^ (-((2 - α) / α))) := Real.sqrt_mul hC.le _
    _ = Real.sqrt C * (1 + t) ^ (-(1 / α - 1 / 2)) := by
        congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by linarith)]
        congr 1; field_simp [hα0.ne']

end Papers.arxiv_2510_14123

end
