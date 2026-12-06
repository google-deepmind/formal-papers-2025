module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Hagel, "Tube Integrability in a
   Time-Dependent Nonlinear Oscillator", arXiv:2511.13740, https://arxiv.org/abs/2511.13740.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13740.Defs
public import PaperLib.Analysis.ODE.ErmakovPinney
public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.NumberTheory.Real.Irrational
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sections 2 & 3: Quadratic First Integral, Determining System, and Tube Integrability

Formalization of Sections 2 and 3 of `arXiv:2511.13740v1` under standard Lean axioms:
local Cauchy existence (`exists_local_isNonlinearOscillatorSolOn`), the determining system and
conservation of `(S4)` (`hasDerivAt_quadraticAnsatz`, `hasDerivAt_quadraticAnsatz_eq_zero`,
`isDeterminingSystemSolOn_of_quadraticAnsatz_conserved`, `harmonicAlpha1_eq_of_determining`,
`alpha2Coupling_of_determining_eq`, `isDeterminingSystemSol_harmonic_alpha2Coupling`,
`hasDerivAt_systemInvariant`, `systemInvariant_eq_const`, `mem_invariantSurface_of_isAlpha2SolOn`),
tube vs. torus integrability and the Definition 3.1 (`paper.tex:190`) `z`-independent
counterexample (`systemInvariant_eq_evalTimeBivarPoly`, `isTorusIntegrable_const_alpha2`,
`isTubeIntegrable_of_isAlpha2Sol_aperiodic`, `z_independent_poly_invariant_trivial`,
`not_exists_nontrivial_z_indep_invariant`), and Subsection 3.1 Ermakov–Pinney integrability with
the chaotic logistic driver (`lewisErmakov_eq_evalTimeBivarPoly`,
`isOscillatorTorusIntegrable_linear_of_periodic_ep`,
`periodic_freq_not_implies_periodic_ep_counterexample`,
`isOscillatorTubeIntegrable_linear_of_aperiodic_ep`, `chaoticLogisticSeed`,
`injective_iterate_fullLogisticMap_chaoticLogisticSeed`, `logisticDriverInterp`,
`isOscillatorTubeIntegrable_logisticDriverInterp`).
-/

public section

namespace Papers.arxiv_2511_13740

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### 1. Local Existence for `z'' + ω^2 z + g(t) z^2 = 0` -/

section LocalExistence

private lemma lipschitz_bump_mul {x₀ : ℝ × ℝ} (χ : ContDiffBump x₀) (f : ℝ × ℝ → ℝ)
    (hf : ContDiff ℝ 1 f) : ∃ K : ℝ≥0, LipschitzWith K (fun x ↦ χ x * f x) :=
  ((χ.contDiff (n := 1)).mul hf).lipschitzWith_of_hasCompactSupport
    χ.hasCompactSupport.mul_right one_ne_zero

/-- Local `C²` existence with prescribed Cauchy data `(z₀, p₀)` at `t₀` for
`z'' + ω^2 z + g(t) z^2 = 0` with continuous `g`. -/
theorem exists_local_isNonlinearOscillatorSolOn {g : ℝ → ℝ} (hg : Continuous g)
    (ω t₀ z₀ p₀ : ℝ) :
    ∃ δ > 0, ∃ z : ℝ → ℝ, IsNonlinearOscillatorSolOn (Ioo (t₀ - δ) (t₀ + δ)) ω g z ∧
      z t₀ = z₀ ∧ deriv z t₀ = p₀ := by
  let x₀ : ℝ × ℝ := (z₀, p₀)
  let χ : ContDiffBump x₀ := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let F : ℝ → ℝ × ℝ → ℝ × ℝ := fun t x ↦
    (χ x * x.2, -(ω ^ 2 * (χ x * x.1) + g t * (χ x * x.1 ^ 2)))
  have ht₀ : t₀ ∈ Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith, by linarith⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc (t₀ - 1) (t₀ + 1) ×ˢ univ) := by
    refine Continuous.continuousOn ?_
    have hχ : Continuous χ := χ.continuous
    exact ((hχ.comp continuous_snd).mul continuous_snd.snd).prodMk
      ((continuous_const.mul ((hχ.comp continuous_snd).mul continuous_snd.fst)).add
        ((hg.comp continuous_fst).mul
          ((hχ.comp continuous_snd).mul (continuous_snd.fst.pow 2)))).neg
  obtain ⟨K₁, hK₁⟩ := lipschitz_bump_mul χ (fun x : ℝ × ℝ ↦ x.2) contDiff_snd
  obtain ⟨K₂, hK₂⟩ := lipschitz_bump_mul χ (fun x : ℝ × ℝ ↦ x.1) contDiff_fst
  obtain ⟨K₃, hK₃⟩ := lipschitz_bump_mul χ (fun x : ℝ × ℝ ↦ x.1 ^ 2) (contDiff_fst.pow 2)
  obtain ⟨t_max, _, hM⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hg.abs.continuousOn
  let M₀ : ℝ := |g t_max|
  let K : ℝ := max (K₁ : ℝ) (ω ^ 2 * (K₂ : ℝ) + M₀ * (K₃ : ℝ))
  have hF_lip : ∀ t ∈ Icc (t₀ - 1) (t₀ + 1), ∀ x y : ℝ × ℝ, ‖F t x - F t y‖ ≤ K * ‖x - y‖ := by
    intro t ht x y
    have h1 : ‖(F t x).1 - (F t y).1‖ ≤ (K₁ : ℝ) * ‖x - y‖ := by
      simpa only [F, Real.dist_eq, dist_eq_norm] using hK₁.dist_le_mul x y
    have h2' : ‖χ x * x.1 - χ y * y.1‖ ≤ (K₂ : ℝ) * ‖x - y‖ := by
      simpa only [Real.dist_eq, dist_eq_norm] using hK₂.dist_le_mul x y
    have h3' : ‖χ x * x.1 ^ 2 - χ y * y.1 ^ 2‖ ≤ (K₃ : ℝ) * ‖x - y‖ := by
      simpa only [Real.dist_eq, dist_eq_norm] using hK₃.dist_le_mul x y
    have h2 : ‖(F t x).2 - (F t y).2‖ ≤ (ω ^ 2 * (K₂ : ℝ) + M₀ * (K₃ : ℝ)) * ‖x - y‖ := by
      rw [show (F t x).2 - (F t y).2 =
          -(ω ^ 2 * (χ x * x.1 - χ y * y.1) + g t * (χ x * x.1 ^ 2 - χ y * y.1 ^ 2)) by
        simp only [F]; ring, norm_neg]
      calc ‖ω ^ 2 * (χ x * x.1 - χ y * y.1) + g t * (χ x * x.1 ^ 2 - χ y * y.1 ^ 2)‖
          ≤ ω ^ 2 * ‖χ x * x.1 - χ y * y.1‖ + ‖g t‖ * ‖χ x * x.1 ^ 2 - χ y * y.1 ^ 2‖ := by
            refine (norm_add_le _ _).trans_eq ?_
            rw [norm_mul, norm_mul, Real.norm_of_nonneg (sq_nonneg ω)]
        _ ≤ (ω ^ 2 * (K₂ : ℝ) + M₀ * (K₃ : ℝ)) * ‖x - y‖ := by
            have hgt : ‖g t‖ ≤ M₀ := hM ht
            linarith [mul_le_mul_of_nonneg_left h2' (sq_nonneg ω),
              mul_le_mul hgt h3' (norm_nonneg _) (abs_nonneg (g t_max))]
    rw [Prod.norm_def]
    exact max_le (h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
      (h2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)))
  let γ : ℝ → ℝ × ℝ := ODE.nonautFlow F (t₀ - 1) (t₀ + 1) t₀ x₀
  have hγ_cont : ContinuousOn γ (Icc (t₀ - 1) (t₀ + 1)) :=
    ODE.continuousOn_nonautFlow ht₀ hF_cont hF_lip x₀
  have hγ_init : γ t₀ = x₀ := ODE.nonautFlow_init F ht₀ x₀
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    ((hγ_cont.continuousAt (Icc_mem_nhds (a := t₀ - 1) (b := t₀ + 1) (by linarith)
      (by linarith))).preimage_mem_nhds
      (by rw [hγ_init]; exact isOpen_ball.mem_nhds (mem_ball_self zero_lt_one)))
    ((isOpen_Ioo : IsOpen (Ioo (t₀ - 1) (t₀ + 1))).mem_nhds ⟨by linarith, by linarith⟩)
  rw [Real.ball_eq_Ioo] at hball
  let U := Ioo (t₀ - δ) (t₀ + δ)
  let z : ℝ → ℝ := fun s ↦ (γ s).1
  let p : ℝ → ℝ := fun s ↦ (γ s).2
  have hχ_one : ∀ s ∈ U, χ (γ s) = 1 := fun s hs ↦
    χ.one_of_mem_closedBall (ball_subset_closedBall (hball hs).1)
  have hγ_deriv : ∀ s ∈ U, HasDerivAt γ (F s (γ s)) s := fun s hs ↦
    ODE.hasDerivAt_nonautFlow ht₀ hF_cont hF_lip x₀ (hball hs).2
  have hz_deriv : ∀ s ∈ U, HasDerivAt z (p s) s := fun s hs ↦ by
    refine (hasFDerivAt_fst.comp_hasDerivAt s (hγ_deriv s hs)).congr_deriv ?_
    change (F s (γ s)).1 = p s
    simp only [F, hχ_one s hs, one_mul]; rfl
  have hp_deriv : ∀ s ∈ U, HasDerivAt p (-(ω ^ 2 * z s + g s * z s ^ 2)) s := fun s hs ↦ by
    refine (hasFDerivAt_snd.comp_hasDerivAt s (hγ_deriv s hs)).congr_deriv ?_
    change (F s (γ s)).2 = -(ω ^ 2 * z s + g s * z s ^ 2)
    simp only [F, hχ_one s hs, one_mul]; rfl
  have hdz_eq : ∀ s ∈ U, deriv z s = p s := fun s hs ↦ (hz_deriv s hs).deriv
  have hz_contOn : ContinuousOn z U :=
    continuous_fst.comp_continuousOn (hγ_cont.mono fun s hs ↦ Ioo_subset_Icc_self (hball hs).2)
  have hp_cd1 : ContDiffOn ℝ 1 p U := by
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs ↦ (hp_deriv s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [show ((0 : ℕ∞) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    exact (((continuousOn_const.mul hz_contOn).add
      (hg.continuousOn.mul (hz_contOn.pow 2))).neg).congr fun s hs ↦ (hp_deriv s hs).deriv
  have hz_cd2 : ContDiffOn ℝ 2 z U := by
    rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun s hs ↦ (hz_deriv s hs).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), hp_cd1.congr hdz_eq⟩
  refine ⟨δ, hδ, z, ?_, congrArg Prod.fst hγ_init, ?_⟩
  · rw [isNonlinearOscillatorSolOn_iff]; intro s hs
    refine ⟨(hz_cd2 s hs).contDiffAt (isOpen_Ioo.mem_nhds hs), ?_⟩
    rw [((hp_deriv s hs).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hdz_eq)).deriv]; ring
  · rw [hdz_eq t₀ ⟨by linarith, by linarith⟩]; exact congrArg Prod.snd hγ_init

end LocalExistence

/-! ### 2. Section 2 Determining System and Quadratic Invariant Conservation -/

section DeterminingSystem

private lemma hasDerivAt_of_cd2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt f (deriv f t) t := (hf.differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_deriv_of_cd2 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t :=
  ((hf.derivWithin (m := 1) le_rfl).differentiableAt (by simp)).hasDerivAt

private lemma hasDerivAt_deriv2_of_cd3 {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 3 f t) :
    HasDerivAt (deriv (deriv f)) (deriv (deriv (deriv f)) t) t :=
  (((hf.derivWithin (m := 2) (by norm_num)).derivWithin (m := 1)
    (by norm_num)).differentiableAt (by simp)).hasDerivAt

/-- Exact derivative identity `(d/dt) I(z(t), z'(t), t)` along any solution `z` of
`z'' + ω^2 z + g(t) z^2 = 0` for the Section 2 quadratic ansatz. -/
theorem hasDerivAt_quadraticAnsatz {U : Set ℝ} {ω : ℝ} {α₀ α₁ α₂ g z : ℝ → ℝ} {t : ℝ}
    (hα₀ : DifferentiableAt ℝ α₀ t) (hα₁ : ContDiffAt ℝ 2 α₁ t)
    (hα₂ : ContDiffAt ℝ 3 α₂ t) (hg : DifferentiableAt ℝ g t)
    (hz : IsNonlinearOscillatorSolOn U ω g z) (ht : t ∈ U) :
    HasDerivAt
      (fun s ↦ quadraticAnsatz (ansatzCoeffA0 ω α₀ α₁ α₂ g) (ansatzCoeffA1 α₁ α₂)
        (ansatzCoeffA2 α₂) (z s) (deriv z s) s)
      (-(deriv (deriv α₁) t + ω ^ 2 * α₁ t) * z t +
        1 / 2 * (deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t) *
          z t ^ 2 +
        1 / 3 * (5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t) * z t ^ 3 + deriv α₀ t) t := by
  rw [isNonlinearOscillatorSolOn_iff] at hz
  have hdα₀ := hα₀.hasDerivAt; have hdα₁ := hasDerivAt_of_cd2 hα₁
  have hd2α₁ := hasDerivAt_deriv_of_cd2 hα₁
  have hα₂_cd2 : ContDiffAt ℝ 2 α₂ t := hα₂.of_le (by norm_num)
  have hdα₂ := hasDerivAt_of_cd2 hα₂_cd2; have hd2α₂ := hasDerivAt_deriv_of_cd2 hα₂_cd2
  have hd3α₂ := hasDerivAt_deriv2_of_cd3 hα₂; have hdg := hg.hasDerivAt
  have hdz := hasDerivAt_of_cd2 (hz t ht).1; have hd2z := hasDerivAt_deriv_of_cd2 (hz t ht).1
  have hzeq : deriv (deriv z) t = -(ω ^ 2 * z t + g t * z t ^ 2) := by linarith [(hz t ht).2]
  have hsum := (((((((hdα₂.const_mul (ω ^ 2)).fun_mul (hdz.fun_pow 2)).fun_add
      (((hdα₂.const_mul (2 / 3)).fun_mul hdg).fun_mul (hdz.fun_pow 3))).fun_sub
      (hd2α₁.fun_mul hdz)).fun_add
      ((hd3α₂.const_mul (1 / 2)).fun_mul (hdz.fun_pow 2))).fun_add hdα₀).fun_add
      (((hd2α₂.fun_neg.fun_mul hdz).fun_add hdα₁).fun_mul hd2z)).fun_add
      (hdα₂.fun_mul (hd2z.fun_pow 2))
  simp only [quadraticAnsatz_apply, ansatzCoeffA0_apply, ansatzCoeffA1_apply,
    ansatzCoeffA2_apply] at hsum ⊢
  refine hsum.congr_deriv ?_
  rw [hzeq]; ring

/-- Forward conservation: if `(α₁, α₂, g)` solves the determining system on `U` and `α₀'(t) = 0`,
then the quadratic ansatz has zero time derivative along every solution of
`z'' + ω^2 z + g(t) z^2 = 0`. -/
theorem hasDerivAt_quadraticAnsatz_eq_zero {U : Set ℝ} {ω : ℝ} {α₀ α₁ α₂ g z : ℝ → ℝ} {t : ℝ}
    (hdet : IsDeterminingSystemSolOn U ω α₁ α₂ g)
    (hα₀ : DifferentiableAt ℝ α₀ t) (hα₀' : deriv α₀ t = 0)
    (hz : IsNonlinearOscillatorSolOn U ω g z) (ht : t ∈ U) :
    HasDerivAt
      (fun s ↦ quadraticAnsatz (ansatzCoeffA0 ω α₀ α₁ α₂ g) (ansatzCoeffA1 α₁ α₂)
        (ansatzCoeffA2 α₂) (z s) (deriv z s) s) 0 t := by
  rw [isDeterminingSystemSolOn_iff] at hdet
  obtain ⟨hα₁, hα₂, hg, h1, h2, h3⟩ := hdet t ht
  refine (hasDerivAt_quadraticAnsatz hα₀ hα₁ hα₂ hg hz ht).congr_deriv ?_
  rw [h1, h2, h3, hα₀']; ring

/-- Converse derivation of the determining system `(2.1)`–`(2.3)` from conservation along all local
open-set solutions inside an open set `U`. -/
theorem isDeterminingSystemSolOn_of_quadraticAnsatz_conserved {U : Set ℝ} (hU : IsOpen U)
    {ω : ℝ} {α₀ α₁ α₂ g : ℝ → ℝ}
    (hα₀ : ContDiffOn ℝ 1 α₀ U) (hα₁ : ContDiffOn ℝ 2 α₁ U) (hα₂ : ContDiffOn ℝ 3 α₂ U)
    (hg : DifferentiableOn ℝ g U)
    (hcons : ∀ V : Set ℝ, IsOpen V → V ⊆ U → ∀ z : ℝ → ℝ,
      IsNonlinearOscillatorSolOn V ω g z →
        ∀ t ∈ V, HasDerivAt (fun s ↦
          quadraticAnsatz (ansatzCoeffA0 ω α₀ α₁ α₂ g) (ansatzCoeffA1 α₁ α₂)
            (ansatzCoeffA2 α₂) (z s) (deriv z s) s) 0 t) :
    IsDeterminingSystemSolOn U ω α₁ α₂ g ∧ ∀ t ∈ U, deriv α₀ t = 0 := by
  have hpoint : ∀ t ∈ U,
      (deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0 ∧
       deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t = 0 ∧
       5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) ∧ deriv α₀ t = 0 := by
    intro t ht
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t ht
    set r := ε / 2 with hr_eq
    have hr : 0 < r := half_pos hε
    have hab : t - r ≤ t + r := by linarith
    have hIcc : Icc (t - r) (t + r) ⊆ U := fun s hs ↦
      hball (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1, hr_eq], by linarith [hs.2, hr_eq]⟩)
    let g1 : ℝ → ℝ := fun s ↦ g (projIcc (t - r) (t + r) hab s)
    have hg1 : Continuous g1 := (hg.continuousOn.mono hIcc).comp_continuous
      (continuous_subtype_val.comp (continuous_projIcc (h := hab))) fun s ↦ (projIcc _ _ _ s).2
    have hzero_eval : ∀ z₀ : ℝ,
        -(deriv (deriv α₁) t + ω ^ 2 * α₁ t) * z₀ +
          1 / 2 * (deriv (deriv (deriv α₂)) t + 4 * ω ^ 2 * deriv α₂ t - 2 * α₁ t * g t) *
            z₀ ^ 2 +
          1 / 3 * (5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t) * z₀ ^ 3 + deriv α₀ t = 0 := by
      intro z₀
      obtain ⟨δ, hδ, z, hz_sol, hz0, _⟩ := exists_local_isNonlinearOscillatorSolOn hg1 ω t z₀ 0
      set d := min δ r
      have hd : 0 < d := lt_min hδ hr
      let V := Ioo (t - d) (t + d)
      have hV_r : V ⊆ Icc (t - r) (t + r) := fun s hs ↦
        ⟨by linarith [hs.1, min_le_right δ r], by linarith [hs.2, min_le_right δ r]⟩
      have hV_δ : V ⊆ Ioo (t - δ) (t + δ) := fun s hs ↦
        ⟨by linarith [hs.1, min_le_left δ r], by linarith [hs.2, min_le_left δ r]⟩
      have hzV : IsNonlinearOscillatorSolOn V ω g z := by
        rw [isNonlinearOscillatorSolOn_iff] at hz_sol ⊢
        intro s hs; have hgs := hz_sol s (hV_δ hs)
        rwa [show g1 s = g s from by simp only [g1, projIcc_of_mem hab (hV_r hs)]] at hgs
      have htV : t ∈ V := ⟨by linarith, by linarith⟩
      have heq := (hasDerivAt_quadraticAnsatz
        ((hα₀.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp))
        (hα₁.contDiffAt (hU.mem_nhds ht)) (hα₂.contDiffAt (hU.mem_nhds ht))
        (hg.differentiableAt (hU.mem_nhds ht)) hzV htV).unique
        (hcons V isOpen_Ioo (hV_r.trans hIcc) z hzV t htV)
      rwa [hz0] at heq
    have e0 := hzero_eval 0; have e1 := hzero_eval 1
    have em1 := hzero_eval (-1); have e2 := hzero_eval 2
    refine ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  rw [isDeterminingSystemSolOn_iff]
  exact ⟨fun t ht ↦ ⟨hα₁.contDiffAt (hU.mem_nhds ht), hα₂.contDiffAt (hU.mem_nhds ht),
    hg.differentiableAt (hU.mem_nhds ht), (hpoint t ht).1⟩, fun t ht ↦ (hpoint t ht).2⟩

private lemma hasDerivAt_cos_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (ω * s)) (-Real.sin (ω * t) * ω) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_cos (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)

private lemma hasDerivAt_sin_mul (ω t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (ω * s)) (Real.cos (ω * t) * ω) t := by
  simpa [Function.comp_def] using
    (Real.hasDerivAt_sin (ω * t)).comp t (by simpa using (hasDerivAt_id t).const_mul ω)

private lemma contDiff_harmonicAlpha1 (ω C₁ C₂ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (harmonicAlpha1 ω C₁ C₂) := by
  rw [harmonicAlpha1_def]
  have hc : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.cos (ω * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ Real.sin (ω * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_const.mul hc).add (contDiff_const.mul hs)

private lemma deriv2_harmonicAlpha1 (ω C₁ C₂ t : ℝ) :
    deriv (deriv (harmonicAlpha1 ω C₁ C₂)) t = -(ω ^ 2 * harmonicAlpha1 ω C₁ C₂ t) := by
  have hd1 : ∀ x, HasDerivAt (harmonicAlpha1 ω C₁ C₂)
      (-(1 / 2 * C₁ * ω * Real.sin (ω * x)) + 1 / 2 * C₂ * ω * Real.cos (ω * x)) x := fun x ↦ by
    simpa only [harmonicAlpha1_def] using (((hasDerivAt_cos_mul ω x).const_mul
      (1 / 2 * C₁)).fun_add ((hasDerivAt_sin_mul ω x).const_mul (1 / 2 * C₂))).congr_deriv
      (by ring)
  rw [show deriv (harmonicAlpha1 ω C₁ C₂) = fun s ↦
      -(1 / 2 * C₁ * ω * Real.sin (ω * s)) + 1 / 2 * C₂ * ω * Real.cos (ω * s) from
    funext fun s ↦ (hd1 s).deriv]
  rw [((((hasDerivAt_sin_mul ω t).const_mul (1 / 2 * C₁ * ω)).fun_neg).fun_add
    ((hasDerivAt_cos_mul ω t).const_mul (1 / 2 * C₂ * ω))).deriv, harmonicAlpha1_apply]
  ring

private lemma hasDerivAt_alpha2Coupling {α₂ : ℝ → ℝ} {t : ℝ}
    (hcd : ContDiffAt ℝ 3 α₂ t) (hpos : 0 < α₂ t) :
    HasDerivAt (alpha2Coupling α₂) (-5 / 2 * (α₂ t) ^ (-7 / 2 : ℝ) * deriv α₂ t) t := by
  have hcomp := (Real.hasDerivAt_rpow_const (p := (-5 / 2 : ℝ)) (Or.inl hpos.ne')).comp t
    (hasDerivAt_of_cd2 (hcd.of_le (by norm_num)))
  simp only [Function.comp_def, alpha2Coupling_def] at hcomp ⊢
  refine hcomp.congr_deriv ?_
  rw [show (-5 / 2 - 1 : ℝ) = -7 / 2 by norm_num]

/-- Every local solution of `(S3)` gives a solution of the determining system `(2.1)`–`(2.3)`
with `α₁ = harmonicAlpha1 ω C₁ C₂` and `g = alpha2Coupling α₂`. -/
theorem isDeterminingSystemSol_harmonic_alpha2Coupling {U : Set ℝ} {ω C₁ C₂ : ℝ}
    {α₂ : ℝ → ℝ} (hα₂ : IsAlpha2SolOn U ω C₁ C₂ α₂) :
    IsDeterminingSystemSolOn U ω (harmonicAlpha1 ω C₁ C₂) α₂ (alpha2Coupling α₂) := by
  rw [isAlpha2SolOn_iff] at hα₂; rw [isDeterminingSystemSolOn_iff]
  intro t ht
  obtain ⟨hcd, hpos, hode⟩ := hα₂ t ht
  have hdg := hasDerivAt_alpha2Coupling hcd hpos
  refine ⟨(contDiff_harmonicAlpha1 ω C₁ C₂).contDiffAt.of_le (by simp), hcd,
    hdg.differentiableAt, ?_, ?_, ?_⟩
  · rw [deriv2_harmonicAlpha1]; ring
  · simpa only [harmonicAlpha1_apply, alpha2Coupling_apply,
      show 2 * (1 / 2 * C₁ * Real.cos (ω * t) + 1 / 2 * C₂ * Real.sin (ω * t)) =
        C₁ * Real.cos (ω * t) + C₂ * Real.sin (ω * t) by ring] using hode
  · rw [hdg.deriv, alpha2Coupling_apply]
    have hpow : α₂ t * (α₂ t) ^ (-7 / 2 : ℝ) = (α₂ t) ^ (-5 / 2 : ℝ) := by
      calc α₂ t * (α₂ t) ^ (-7 / 2 : ℝ)
          = (α₂ t) ^ (1 : ℝ) * (α₂ t) ^ (-7 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (α₂ t) ^ ((1 : ℝ) + -7 / 2) := (Real.rpow_add hpos 1 (-7 / 2)).symm
        _ = (α₂ t) ^ (-5 / 2 : ℝ) := by norm_num
    linear_combination -5 * deriv α₂ t * hpow

/-- Global version of `isDeterminingSystemSol_harmonic_alpha2Coupling`. -/
theorem isDeterminingSystemSol_harmonic_alpha2Coupling_global {ω C₁ C₂ : ℝ} {α₂ : ℝ → ℝ}
    (hα₂ : IsAlpha2Sol ω C₁ C₂ α₂) :
    IsDeterminingSystemSol ω (harmonicAlpha1 ω C₁ C₂) α₂ (alpha2Coupling α₂) := by
  rw [isAlpha2Sol_iff] at hα₂
  have hdet := isDeterminingSystemSol_harmonic_alpha2Coupling
    ((isAlpha2SolOn_iff univ ω C₁ C₂ α₂).mpr fun t _ ↦ ⟨hα₂.1.contDiffAt, hα₂.2 t⟩)
  rw [isDeterminingSystemSolOn_iff] at hdet; rw [isDeterminingSystemSol_iff]
  exact ⟨(contDiff_harmonicAlpha1 ω C₁ C₂).of_le (by simp), hα₂.1,
    fun t ↦ (hdet t (mem_univ t)).2.2.1, fun t ↦ (hdet t (mem_univ t)).2.2.2⟩

/-- Integrating Eq. `(2.1)` (`α₁'' + ω² α₁ = 0`, `ω ≠ 0`) yields the oscillatory form `(2.5)`
`α₁(t) = (1/2) C₁ cos(ω t) + (1/2) C₂ sin(ω t)`. -/
theorem harmonicAlpha1_eq_of_determining {ω : ℝ} (hω : ω ≠ 0) {α₁ : ℝ → ℝ}
    (hα₁ : ∀ t : ℝ, ContDiffAt ℝ 2 α₁ t ∧ deriv (deriv α₁) t + ω ^ 2 * α₁ t = 0) :
    ∃ C₁ C₂ : ℝ, ∀ t : ℝ, α₁ t = harmonicAlpha1 ω C₁ C₂ t := by
  let C₁ := 2 * α₁ 0
  let C₂ := 2 * deriv α₁ 0 / ω
  refine ⟨C₁, C₂, fun t ↦ ?_⟩
  let h : ℝ → ℝ := fun s ↦ α₁ s - harmonicAlpha1 ω C₁ C₂ s
  have hh0 : h 0 = 0 := by simp [h, C₁]
  have hhd1 (s : ℝ) : HasDerivAt (harmonicAlpha1 ω C₁ C₂)
      (-(1 / 2 * C₁ * ω * Real.sin (ω * s)) + 1 / 2 * C₂ * ω * Real.cos (ω * s)) s := by
    simpa only [harmonicAlpha1_def] using (((hasDerivAt_cos_mul ω s).const_mul
      (1 / 2 * C₁)).fun_add ((hasDerivAt_sin_mul ω s).const_mul (1 / 2 * C₂))).congr_deriv
      (by ring)
  have hdh (s : ℝ) : deriv h s =
      deriv α₁ s - (-(1 / 2 * C₁ * ω * Real.sin (ω * s)) +
        1 / 2 * C₂ * ω * Real.cos (ω * s)) :=
    ((hasDerivAt_of_cd2 (hα₁ s).1).sub (hhd1 s)).deriv
  have hdh0 : deriv h 0 = 0 := by
    rw [hdh 0]; simp only [mul_zero, Real.sin_zero, neg_zero, Real.cos_zero, mul_one, zero_add, C₂]
    field_simp [hω]; ring
  have hcd_h : ∀ s : ℝ, ContDiffAt ℝ 2 h s := fun s ↦
    (hα₁ s).1.sub ((contDiff_harmonicAlpha1 ω C₁ C₂).contDiffAt.of_le (by simp))
  have hode_h (s : ℝ) : deriv (deriv h) s + ω ^ 2 * h s = 0 := by
    have hd2 : deriv (deriv h) s =
        deriv (deriv α₁) s - deriv (deriv (harmonicAlpha1 ω C₁ C₂)) s := by
      have ha1 := hasDerivAt_deriv_of_cd2 (hα₁ s).1
      have hc1 := hasDerivAt_deriv_of_cd2 (show ContDiffAt ℝ 2 (harmonicAlpha1 ω C₁ C₂) s from
        (contDiff_harmonicAlpha1 ω C₁ C₂).contDiffAt.of_le (by simp))
      have hsub := ha1.sub hc1
      rw [show deriv α₁ - deriv (harmonicAlpha1 ω C₁ C₂) = deriv h from funext fun u ↦ by
        have hcd : ContDiffAt ℝ 2 (harmonicAlpha1 ω C₁ C₂) u :=
          (contDiff_harmonicAlpha1 ω C₁ C₂).contDiffAt.of_le (by simp)
        exact ((hasDerivAt_of_cd2 (hα₁ u).1).sub (hasDerivAt_of_cd2 hcd)).deriv.symm] at hsub
      exact hsub.deriv
    rw [hd2, deriv2_harmonicAlpha1]
    dsimp [h]; linarith [(hα₁ s).2]
  let E : ℝ → ℝ := fun s ↦ deriv h s ^ 2 + ω ^ 2 * h s ^ 2
  have hE0 : E 0 = 0 := by simp [E, hh0, hdh0]
  have hdE (s : ℝ) : HasDerivAt E 0 s := by
    have h1 := hasDerivAt_of_cd2 (hcd_h s)
    have h2 := hasDerivAt_deriv_of_cd2 (hcd_h s)
    exact ((h2.pow 2).add ((h1.pow 2).const_mul (ω ^ 2))).congr_deriv (by
      linear_combination 2 * deriv h s * hode_h s)
  have hEt := is_const_of_deriv_eq_zero (fun s ↦ (hdE s).differentiableAt)
    (fun s ↦ (hdE s).deriv) t 0
  rw [hE0] at hEt
  have hsq0 : ω ^ 2 * h t ^ 2 = 0 := by nlinarith [sq_nonneg (deriv h t)]
  have hht : h t = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq0).resolve_left (pow_ne_zero 2 hω))
  linarith [show h t = α₁ t - harmonicAlpha1 ω C₁ C₂ t from rfl]

/-- Integrating Eq. `(2.3)` (`5 g α₂' + 2 α₂ g' = 0`) for differentiable positive `α₂` gives
`g(t) = c α₂(t)^(-5/2)`, reducing `(2.3)` to `(2.4)` up to a constant factor. -/
theorem alpha2Coupling_of_determining_eq_of_differentiable {α₂ g : ℝ → ℝ}
    (hα₂ : Differentiable ℝ α₂) (hpos : ∀ t : ℝ, 0 < α₂ t) (hg : Differentiable ℝ g)
    (heq : ∀ t : ℝ, 5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) :
    ∃ c : ℝ, ∀ t : ℝ, g t = c * alpha2Coupling α₂ t := by
  let F : ℝ → ℝ := fun t ↦ g t * (α₂ t) ^ (5 / 2 : ℝ)
  refine ⟨F 0, fun t ↦ ?_⟩
  have hdF (s : ℝ) : HasDerivAt F 0 s := by
    have hdp : HasDerivAt (fun u ↦ (α₂ u) ^ (5 / 2 : ℝ))
        ((5 / 2 : ℝ) * (α₂ s) ^ (3 / 2 : ℝ) * deriv α₂ s) s := by
      have hc := (Real.hasDerivAt_rpow_const (p := (5 / 2 : ℝ)) (Or.inl (hpos s).ne')).comp s
        (hα₂ s).hasDerivAt
      simpa only [Function.comp_def, show (5 / 2 - 1 : ℝ) = 3 / 2 by norm_num] using hc
    refine ((hg s).hasDerivAt.mul hdp).congr_deriv ?_
    have hpow : (α₂ s) ^ (5 / 2 : ℝ) = α₂ s * (α₂ s) ^ (3 / 2 : ℝ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one (α₂ s)]
      rw [← Real.rpow_add (hpos s)]; norm_num
    rw [hpow]
    linear_combination (1 / 2 : ℝ) * (α₂ s) ^ (3 / 2 : ℝ) * heq s
  have hFt := is_const_of_deriv_eq_zero (fun s ↦ (hdF s).differentiableAt)
    (fun s ↦ (hdF s).deriv) t 0
  have hinv : (α₂ t) ^ (5 / 2 : ℝ) * alpha2Coupling α₂ t = 1 := by
    rw [alpha2Coupling_apply, ← Real.rpow_add (hpos t)]
    norm_num
  calc g t = (g t * (α₂ t) ^ (5 / 2 : ℝ)) * alpha2Coupling α₂ t := by
        rw [mul_assoc, hinv, mul_one]
    _ = F 0 * alpha2Coupling α₂ t := by
        rw [show F t = g t * (α₂ t) ^ (5 / 2 : ℝ) from rfl] at hFt; rw [hFt]

/-- Integrating Eq. `(2.3)` (`5 g α₂' + 2 α₂ g' = 0`) for positive `α₂` gives
`g(t) = c α₂(t)^(-5/2)`, reducing `(2.3)` to `(2.4)` up to a constant factor. -/
theorem alpha2Coupling_of_determining_eq {α₂ g : ℝ → ℝ} (hα₂ : ContDiff ℝ 1 α₂)
    (hpos : ∀ t : ℝ, 0 < α₂ t) (hg : Differentiable ℝ g)
    (heq : ∀ t : ℝ, 5 * g t * deriv α₂ t + 2 * α₂ t * deriv g t = 0) :
    ∃ c : ℝ, ∀ t : ℝ, g t = c * alpha2Coupling α₂ t :=
  alpha2Coupling_of_determining_eq_of_differentiable (hα₂.differentiable one_ne_zero) hpos hg heq

/-- Exact conservation of `(S4)` along every trajectory of `(S1)` whenever `α₂` solves `(S3)` on
`U`. -/
theorem hasDerivAt_systemInvariant {U : Set ℝ} {ω C₁ C₂ : ℝ} {α₂ z : ℝ → ℝ} {t : ℝ}
    (hα₂ : IsAlpha2SolOn U ω C₁ C₂ α₂)
    (hz : IsNonlinearOscillatorSolOn U ω (alpha2Coupling α₂) z) (ht : t ∈ U) :
    HasDerivAt (fun s ↦ systemInvariant ω C₁ C₂ α₂ (z s) (deriv z s) s) 0 t := by
  rw [show (fun s ↦ systemInvariant ω C₁ C₂ α₂ (z s) (deriv z s) s) =
      (fun s ↦ quadraticAnsatz (ansatzCoeffA0 ω (fun _ ↦ 0) (harmonicAlpha1 ω C₁ C₂) α₂
        (alpha2Coupling α₂)) (ansatzCoeffA1 (harmonicAlpha1 ω C₁ C₂) α₂)
        (ansatzCoeffA2 α₂) (z s) (deriv z s) s) from funext fun s ↦ by
      simp only [systemInvariant_apply, quadraticInvariant_apply, quadraticAnsatz_apply,
        ansatzCoeffA0_apply, ansatzCoeffA1_apply, ansatzCoeffA2_apply]; ring]
  exact hasDerivAt_quadraticAnsatz_eq_zero (isDeterminingSystemSol_harmonic_alpha2Coupling hα₂)
    (differentiableAt_const 0) (deriv_const t 0) hz ht

/-- Constancy of the exact invariant `(S4)` across any subinterval `uIcc t₀ t₁ ⊆ U`. -/
theorem systemInvariant_eq_const {U : Set ℝ} {ω C₁ C₂ : ℝ} {α₂ z : ℝ → ℝ} {t₀ t₁ : ℝ}
    (hα₂ : IsAlpha2SolOn U ω C₁ C₂ α₂)
    (hz : IsNonlinearOscillatorSolOn U ω (alpha2Coupling α₂) z) (hsub : uIcc t₀ t₁ ⊆ U) :
    systemInvariant ω C₁ C₂ α₂ (z t₁) (deriv z t₁) t₁ =
      systemInvariant ω C₁ C₂ α₂ (z t₀) (deriv z t₀) t₀ := by
  let I : ℝ → ℝ := fun s ↦ systemInvariant ω C₁ C₂ α₂ (z s) (deriv z s) s
  have hder : ∀ s ∈ Icc (min t₀ t₁) (max t₀ t₁), HasDerivAt I 0 s :=
    fun s hs ↦ hasDerivAt_systemInvariant hα₂ hz (hsub hs)
  have hconst : ∀ s ∈ Icc (min t₀ t₁) (max t₀ t₁), I s = I (min t₀ t₁) :=
    constant_of_has_deriv_right_zero (fun s hs ↦ (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hder s (mem_Icc_of_Ico hs)).hasDerivWithinAt)
  exact (hconst t₁ ⟨min_le_right _ _, le_max_right _ _⟩).trans
    (hconst t₀ ⟨min_le_left _ _, le_max_left _ _⟩).symm

/-- Confinement of trajectories of `(S1)` to the invariant level surface `invariantSurface`
in extended phase space `(z, p, t)`. -/
theorem mem_invariantSurface_of_isAlpha2SolOn {U : Set ℝ} {ω C₁ C₂ : ℝ} {α₂ z : ℝ → ℝ}
    {t₀ t : ℝ} (hα₂ : IsAlpha2SolOn U ω C₁ C₂ α₂)
    (hz : IsNonlinearOscillatorSolOn U ω (alpha2Coupling α₂) z) (hsub : uIcc t₀ t ⊆ U) :
    (z t, deriv z t, t) ∈ invariantSurface (systemInvariant ω C₁ C₂ α₂)
      (systemInvariant ω C₁ C₂ α₂ (z t₀) (deriv z t₀) t₀) := by
  rw [mem_invariantSurface_iff]; exact systemInvariant_eq_const hα₂ hz hsub

end DeterminingSystem

/-! ### 3. Section 3 Tube vs. Torus Integrability and Definition 3.1 Erratum Counterexample -/

section TubeVsTorus

/-- Explicit bivariate polynomial coefficient array `(j, k) ↦ c j k` for `systemInvariant`. -/
noncomputable def systemInvariantCoeffs (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (j k : ℕ) (t : ℝ) : ℝ :=
  match j, k with
  | 0, 2 => α₂ t | 1, 1 => -deriv α₂ t | 0, 1 => harmonicAlpha1 ω C₁ C₂ t
  | 2, 0 => ω ^ 2 * α₂ t + 1 / 2 * deriv (deriv α₂) t
  | 1, 0 => -deriv (harmonicAlpha1 ω C₁ C₂) t
  | 3, 0 => 2 / 3 * α₂ t * alpha2Coupling α₂ t | _, _ => 0

/-- Defining equality for `systemInvariantCoeffs`. -/
theorem systemInvariantCoeffs_def (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) :
    systemInvariantCoeffs ω C₁ C₂ α₂ = fun j k t ↦ match j, k with
      | 0, 2 => α₂ t | 1, 1 => -deriv α₂ t | 0, 1 => harmonicAlpha1 ω C₁ C₂ t
      | 2, 0 => ω ^ 2 * α₂ t + 1 / 2 * deriv (deriv α₂) t
      | 1, 0 => -deriv (harmonicAlpha1 ω C₁ C₂) t
      | 3, 0 => 2 / 3 * α₂ t * alpha2Coupling α₂ t | _, _ => 0 := by rfl

/-- Pointwise evaluation equality for `systemInvariantCoeffs`. -/
@[simp]
theorem systemInvariantCoeffs_apply (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (j k : ℕ) (t : ℝ) :
    systemInvariantCoeffs ω C₁ C₂ α₂ j k t = match j, k with
      | 0, 2 => α₂ t | 1, 1 => -deriv α₂ t | 0, 1 => harmonicAlpha1 ω C₁ C₂ t
      | 2, 0 => ω ^ 2 * α₂ t + 1 / 2 * deriv (deriv α₂) t
      | 1, 0 => -deriv (harmonicAlpha1 ω C₁ C₂) t
      | 3, 0 => 2 / 3 * α₂ t * alpha2Coupling α₂ t | _, _ => 0 := by rfl

/-- Exact representation of `systemInvariant` as `evalTimeBivarPoly 3 2`. -/
theorem systemInvariant_eq_evalTimeBivarPoly (ω C₁ C₂ : ℝ) (α₂ : ℝ → ℝ) (z p t : ℝ) :
    systemInvariant ω C₁ C₂ α₂ z p t =
      evalTimeBivarPoly 3 2 (systemInvariantCoeffs ω C₁ C₂ α₂) z p t := by
  simp only [systemInvariant_apply, quadraticInvariant_apply, evalTimeBivarPoly_apply,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add, systemInvariantCoeffs_apply]; ring

private lemma contDiff_systemInvariantCoeffs {ω C₁ C₂ : ℝ} {α₂ : ℝ → ℝ}
    (hα₂ : IsAlpha2Sol ω C₁ C₂ α₂) :
    ∀ j ≤ 3, ∀ k ≤ 2, ContDiff ℝ 1 (systemInvariantCoeffs ω C₁ C₂ α₂ j k) := by
  rw [isAlpha2Sol_iff] at hα₂
  have hcd3 : ContDiff ℝ 3 α₂ := hα₂.1
  have hcd1 : ContDiff ℝ 1 α₂ := hcd3.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv α₂) := (hcd3.of_le (by norm_num) : ContDiff ℝ 2 α₂).deriv'
  have hd2 : ContDiff ℝ 1 (deriv (deriv α₂)) := (hcd3.deriv' : ContDiff ℝ 2 (deriv α₂)).deriv'
  have hh1 : ContDiff ℝ 1 (harmonicAlpha1 ω C₁ C₂) :=
    (contDiff_harmonicAlpha1 ω C₁ C₂).of_le (by simp)
  have hhd1 : ContDiff ℝ 1 (deriv (harmonicAlpha1 ω C₁ C₂)) :=
    ((contDiff_harmonicAlpha1 ω C₁ C₂).of_le (by simp) :
      ContDiff ℝ 2 (harmonicAlpha1 ω C₁ C₂)).deriv'
  have hcoup : ContDiff ℝ 1 (alpha2Coupling α₂) := by
    rw [alpha2Coupling_def, contDiff_iff_contDiffAt]
    exact fun t ↦ (Real.contDiffAt_rpow_const_of_ne (hα₂.2 t).1.ne').comp t hcd1.contDiffAt
  intro j hj k hk
  interval_cases j <;> interval_cases k <;> rw [systemInvariantCoeffs_def]
  all_goals try exact contDiff_const
  · exact hh1
  · exact hcd1
  · exact hhd1.neg
  · exact hd1.neg
  · exact (contDiff_const.mul hcd1).add (contDiff_const.mul hd2)
  · exact (contDiff_const.mul hcd1).mul hcoup

private lemma hasDerivAt_systemInvariantCoeffs {ω C₁ C₂ : ℝ} {α₂ : ℝ → ℝ}
    (hα₂ : IsAlpha2Sol ω C₁ C₂ α₂) :
    ∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ,
      IsGeneralOscillatorSolOn U (fun x t ↦ ω ^ 2 * x + alpha2Coupling α₂ t * x ^ 2) z →
        ∀ t ∈ U, HasDerivAt
          (fun s ↦ evalTimeBivarPoly 3 2 (systemInvariantCoeffs ω C₁ C₂ α₂) (z s) (deriv z s) s)
          0 t := by
  intro U _ z hz t ht
  rw [isAlpha2Sol_iff] at hα₂
  have hz' := (isNonlinearOscillatorSolOn_iff_general U ω (alpha2Coupling α₂) z).mpr hz
  have hα₂_on : IsAlpha2SolOn U ω C₁ C₂ α₂ :=
    (isAlpha2SolOn_iff U ω C₁ C₂ α₂).mpr fun s _ ↦ ⟨hα₂.1.contDiffAt, hα₂.2 s⟩
  rw [show (fun s ↦ evalTimeBivarPoly 3 2 (systemInvariantCoeffs ω C₁ C₂ α₂) (z s)
      (deriv z s) s) = (fun s ↦ systemInvariant ω C₁ C₂ α₂ (z s) (deriv z s) s) from
    funext fun s ↦ (systemInvariant_eq_evalTimeBivarPoly ω C₁ C₂ α₂ (z s) (deriv z s) s).symm]
  exact hasDerivAt_systemInvariant hα₂_on hz' ht

private lemma isAlpha2Sol_const (ω : ℝ) {m : ℝ} (hm : 0 < m) :
    IsAlpha2Sol ω 0 0 (fun _ ↦ m) := by
  rw [isAlpha2Sol_iff]
  refine ⟨contDiff_const, fun t ↦ ⟨hm, ?_⟩⟩
  have hd1 : deriv (fun _ : ℝ ↦ m) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ m
  have hd2 : deriv (deriv (fun _ : ℝ ↦ m)) = fun _ ↦ 0 := by
    rw [hd1]; exact funext fun _ ↦ deriv_const _ 0
  rw [hd2, hd1, deriv_const]; ring

/-- Constant positive `α₂ ≡ m` yields torus integrability (`T = 1` periodic coefficients) for
`z'' + ω^2 z + m^(-5/2) z^2 = 0`. -/
theorem isTorusIntegrable_const_alpha2 (ω : ℝ) {m : ℝ} (hm : 0 < m) :
    IsTorusIntegrable ω (alpha2Coupling (fun _ ↦ m)) := by
  rw [isTorusIntegrable_iff, isOscillatorTorusIntegrable_iff]
  let α₂ : ℝ → ℝ := fun _ ↦ m
  have hα₂ : IsAlpha2Sol ω 0 0 α₂ := isAlpha2Sol_const ω hm
  refine ⟨3, 2, systemInvariantCoeffs ω 0 0 α₂, contDiff_systemInvariantCoeffs hα₂,
    ⟨0, 0, by decide, 2, by decide, Or.inr (by decide), by
      simp only [systemInvariantCoeffs_apply, α₂, hm.ne', ne_eq, not_false_eq_true]⟩,
    hasDerivAt_systemInvariantCoeffs hα₂, ?_⟩
  have hh0 : harmonicAlpha1 ω 0 0 = fun _ ↦ 0 := funext fun s ↦ by
    simp only [harmonicAlpha1_apply, mul_zero, zero_mul, add_zero]
  have hd0 : deriv α₂ = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ m
  refine ⟨1, zero_lt_one, fun j hj k hk t ↦ ?_⟩
  interval_cases j <;> interval_cases k <;>
    simp only [systemInvariantCoeffs_apply, hh0, hd0, α₂, alpha2Coupling_apply, deriv_const]

/-- Any globally aperiodic positive solution `α₂` of `(S3)` renders
`z'' + ω^2 z + α₂(t)^(-5/2) z^2 = 0` tube integrable. -/
theorem isTubeIntegrable_of_isAlpha2Sol_aperiodic {ω C₁ C₂ : ℝ} {α₂ : ℝ → ℝ}
    (hα₂ : IsAlpha2Sol ω C₁ C₂ α₂) (haper : ¬ ∃ T > 0, Function.Periodic α₂ T) :
    IsTubeIntegrable ω (alpha2Coupling α₂) := by
  rw [isTubeIntegrable_iff, isOscillatorTubeIntegrable_iff]
  have hα₂_0 : α₂ 0 ≠ 0 := (((isAlpha2Sol_iff ω C₁ C₂ α₂).mp hα₂).2 0).1.ne'
  refine ⟨3, 2, systemInvariantCoeffs ω C₁ C₂ α₂, contDiff_systemInvariantCoeffs hα₂,
    ⟨0, 0, by decide, 2, by decide, Or.inr (by decide), by
      simpa only [systemInvariantCoeffs_apply] using hα₂_0⟩,
    hasDerivAt_systemInvariantCoeffs hα₂, ?_⟩
  rintro ⟨T, hT, hper⟩
  refine haper ⟨T, hT, fun t ↦ ?_⟩
  have h02 := hper 0 (by decide) 2 (by decide) t
  simpa only [systemInvariantCoeffs_apply] using h02

/-- **Definition 3.1 (`paper.tex:190`) erratum counterexample**: if a `z`-independent polynomial
`∑_{k=0}^N a_k(t) p^k` (`M = 0`) with `C¹` coefficients is conserved along all local open-set
solutions of `z'' + ω^2 z + g(t) z^2 = 0` (`g` continuous), then `a₀` is globally constant and at
every `t₀` where `ω ≠ 0 ∨ g t₀ ≠ 0`, all momentum coefficients `a_k(t₀)` (`1 ≤ k ≤ N`) vanish. -/
theorem z_independent_poly_invariant_trivial {ω : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    {N : ℕ} {a : ℕ → ℝ → ℝ} (ha : ∀ k ≤ N, ContDiff ℝ 1 (a k))
    (hcons : ∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsNonlinearOscillatorSolOn U ω g z →
      ∀ t ∈ U, HasDerivAt (fun s ↦ ∑ k ∈ Finset.range (N + 1), a k s * deriv z s ^ k) 0 t) :
    (∀ t₁ t₂ : ℝ, a 0 t₁ = a 0 t₂) ∧
      ∀ t₀ : ℝ, ω ≠ 0 ∨ g t₀ ≠ 0 → ∀ k ∈ Finset.Icc 1 N, a k t₀ = 0 := by
  have hderiv_id : ∀ t z₀ p₀ : ℝ,
      (deriv (a 0) t + ∑ k ∈ Finset.Icc 1 N, deriv (a k) t * p₀ ^ k) -
        (ω ^ 2 * z₀ + g t * z₀ ^ 2) *
          (∑ k ∈ Finset.Icc 1 N, (k : ℝ) * a k t * p₀ ^ (k - 1)) = 0 := by
    intro t z₀ p₀
    obtain ⟨δ, hδ, z, hz_sol, hz0, hp0⟩ :=
      exists_local_isNonlinearOscillatorSolOn hg ω t z₀ p₀
    have htU : t ∈ Ioo (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
    have hcons_t := hcons (Ioo (t - δ) (t + δ)) isOpen_Ioo z hz_sol t htU
    rw [isNonlinearOscillatorSolOn_iff] at hz_sol
    have hd2z := hasDerivAt_deriv_of_cd2 (hz_sol t htU).1
    have hzeq : deriv (deriv z) t = -(ω ^ 2 * z₀ + g t * z₀ ^ 2) := by
      have hode := (hz_sol t htU).2; rw [hz0] at hode; linarith
    have hsum : HasDerivAt (fun s ↦ ∑ k ∈ Finset.range (N + 1), a k s * deriv z s ^ k)
        (∑ k ∈ Finset.range (N + 1), (deriv (a k) t * p₀ ^ k +
          a k t * (if k = 0 then 0 else (k : ℝ) * p₀ ^ (k - 1) * deriv (deriv z) t))) t := by
      refine HasDerivAt.fun_sum fun k hk ↦ ?_
      have hka := ((ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).differentiable
        one_ne_zero t).hasDerivAt
      rcases eq_or_ne k 0 with rfl | hk0
      · simpa only [pow_zero, mul_one, ↓reduceIte, mul_zero, add_zero] using hka
      · have hprod := hka.fun_mul (hd2z.fun_pow k)
        simpa only [hp0, hk0, ↓reduceIte] using hprod
    have heq := hsum.unique hcons_t
    have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by ext k; simp; omega
    rw [hsplit, Finset.sum_insert (by simp)] at heq
    simp only [pow_zero, mul_one, ↓reduceIte, mul_zero, add_zero, Finset.sum_add_distrib] at heq
    have hIcc : ∑ k ∈ Finset.Icc 1 N, a k t *
          (if k = 0 then 0 else (k : ℝ) * p₀ ^ (k - 1) * deriv (deriv z) t) =
        (-(ω ^ 2 * z₀ + g t * z₀ ^ 2)) *
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * a k t * p₀ ^ (k - 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by have := (Finset.mem_Icc.mp hk).1; omega),
        hzeq]; ring
    rw [hIcc] at heq; linarith
  have ha0_deriv : ∀ t : ℝ, deriv (a 0) t = 0 := fun t ↦ by
    have h0 : ∑ k ∈ Finset.Icc 1 N, deriv (a k) t * (0 : ℝ) ^ k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        simp [zero_pow (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 0)]
    linarith [hderiv_id t 0 0]
  refine ⟨fun t₁ t₂ ↦ is_const_of_deriv_eq_zero
    ((ha 0 (Nat.zero_le N)).differentiable one_ne_zero) ha0_deriv t₁ t₂, ?_⟩
  intro t₀ hnz k hk
  have hB : ∀ p₀ : ℝ, ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * a j t₀ * p₀ ^ (j - 1) = 0 := fun p₀ ↦ by
    have hz0 := hderiv_id t₀ 0 p₀; have hz1 := hderiv_id t₀ 1 p₀; have hzm1 := hderiv_id t₀ (-1) p₀
    rcases hnz with hω | hg0
    · exact (mul_eq_zero.mp (by linarith)).resolve_left
        (mul_ne_zero two_ne_zero (pow_ne_zero 2 hω))
    · exact (mul_eq_zero.mp (by linarith)).resolve_left (mul_ne_zero two_ne_zero hg0)
  let P : Polynomial ℝ := ∑ j ∈ Finset.range N,
    Polynomial.C (((j + 1 : ℕ) : ℝ) * a (j + 1) t₀) * Polynomial.X ^ j
  have hP0 : P = 0 := Polynomial.funext fun p₀ ↦ by
    rw [← Polynomial.coe_evalRingHom, map_sum, map_zero]
    have hshift : ∑ j ∈ Finset.range N, (Polynomial.evalRingHom p₀)
          (Polynomial.C (((j + 1 : ℕ) : ℝ) * a (j + 1) t₀) * Polynomial.X ^ j) =
        ∑ j ∈ Finset.Icc 1 N, (j : ℝ) * a j t₀ * p₀ ^ (j - 1) := by
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [show Finset.Icc 1 N = Finset.Ico 1 (N + 1) from rfl, Finset.sum_Ico_eq_sum_range,
        show N + 1 - 1 = N by omega]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm 1 j, Nat.add_sub_cancel]
    exact hshift.trans (hB p₀)
  obtain ⟨hk1, hkN⟩ := Finset.mem_Icc.mp hk
  have hcoeff := congrArg (Polynomial.lcoeff ℝ (k - 1)) hP0
  rw [map_sum, map_zero] at hcoeff
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow] at hcoeff
  rw [Finset.sum_eq_single (k - 1) (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj.symm)
    (fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (by omega))))] at hcoeff
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), show (k - 1) + 1 = k by omega] at hcoeff
  exact (mul_eq_zero.mp hcoeff).resolve_left (Nat.cast_ne_zero.mpr (by omega))

/-- No nontrivial `z`-independent (`M = 0`) polynomial invariant exists for
`z'' + ω^2 z + g(t) z^2 = 0` when `ω ≠ 0` and `g` is continuous. -/
theorem not_exists_nontrivial_z_indep_invariant {ω : ℝ} (hω : ω ≠ 0) {g : ℝ → ℝ}
    (hg : Continuous g) :
    ¬ ∃ (N : ℕ) (c : ℕ → ℕ → ℝ → ℝ),
      (∀ k ≤ N, ContDiff ℝ 1 (c 0 k)) ∧
      (∃ t₀ : ℝ, ∃ j ≤ 0, ∃ k ≤ N, (j ≠ 0 ∨ k ≠ 0) ∧ c j k t₀ ≠ 0) ∧
      (∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsNonlinearOscillatorSolOn U ω g z →
        ∀ t ∈ U, HasDerivAt (fun s ↦ evalTimeBivarPoly 0 N c (z s) (deriv z s) s) 0 t) := by
  rintro ⟨N, c, hcd, ⟨t₀, j, hj, k, hk, hjk, hne⟩, hcons⟩
  obtain rfl : j = 0 := Nat.le_zero.mp hj
  have hcons' : ∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsNonlinearOscillatorSolOn U ω g z →
      ∀ t ∈ U, HasDerivAt
        (fun s ↦ ∑ k ∈ Finset.range (N + 1), c 0 k s * deriv z s ^ k) 0 t := by
    intro U hU z hz t ht
    rw [show (fun s ↦ ∑ k ∈ Finset.range (N + 1), c 0 k s * deriv z s ^ k) =
        (fun s ↦ evalTimeBivarPoly 0 N c (z s) (deriv z s) s) from funext fun s ↦ by
      simp only [evalTimeBivarPoly_apply, show (0 + 1 : ℕ) = 1 from rfl, Finset.sum_range_one,
        pow_zero, mul_one]]
    exact hcons U hU z hz t ht
  exact hne ((z_independent_poly_invariant_trivial hg hcd hcons').2 t₀ (Or.inl hω) k
    (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (hjk.resolve_left (fun h ↦ h rfl)), hk⟩))

end TubeVsTorus

/-! ### 4. Subsection 3.1: Ermakov–Pinney Construction and Chaotic Logistic Driver -/

section ErmakovPinneyAndLogistic

/-- Linear oscillator equation `z'' + f(t) z = 0` matches `IsGeneralOscillatorSolOn` with
`F(z, t) = f(t) * z`. -/
theorem isGeneralOscillatorSolOn_linear_iff (U : Set ℝ) (f z : ℝ → ℝ) :
    IsGeneralOscillatorSolOn U (fun x t ↦ f t * x) z ↔
      ∀ t ∈ U, ContDiffAt ℝ 2 z t ∧ deriv (deriv z) t + f t * z t = 0 := by
  simp only [isGeneralOscillatorSolOn_iff]

/-- Polynomial coefficient array `(j, k) ↦ c j k` of bidegree `(2, 2)` representing the
Lewis–Ermakov invariant `ODE.lewisErmakovInvariant 1 w`. -/
noncomputable def lewisErmakovCoeffs (w : ℝ → ℝ) (j k : ℕ) (t : ℝ) : ℝ :=
  match j, k with
  | 2, 0 => 1 / 2 * ((w t)⁻¹ ^ 2 + deriv w t ^ 2)
  | 1, 1 => -(w t * deriv w t) | 0, 2 => 1 / 2 * w t ^ 2 | _, _ => 0

/-- Defining equality for `lewisErmakovCoeffs`. -/
theorem lewisErmakovCoeffs_def (w : ℝ → ℝ) :
    lewisErmakovCoeffs w = fun j k t ↦ match j, k with
      | 2, 0 => 1 / 2 * ((w t)⁻¹ ^ 2 + deriv w t ^ 2)
      | 1, 1 => -(w t * deriv w t) | 0, 2 => 1 / 2 * w t ^ 2 | _, _ => 0 := by rfl

/-- Pointwise evaluation equality for `lewisErmakovCoeffs`. -/
@[simp]
theorem lewisErmakovCoeffs_apply (w : ℝ → ℝ) (j k : ℕ) (t : ℝ) :
    lewisErmakovCoeffs w j k t = match j, k with
      | 2, 0 => 1 / 2 * ((w t)⁻¹ ^ 2 + deriv w t ^ 2)
      | 1, 1 => -(w t * deriv w t) | 0, 2 => 1 / 2 * w t ^ 2 | _, _ => 0 := by rfl

/-- Exact representation of `ODE.lewisErmakovInvariant 1 w` as `evalTimeBivarPoly 2 2`. -/
theorem lewisErmakov_eq_evalTimeBivarPoly (w : ℝ → ℝ) (z p t : ℝ) :
    ODE.lewisErmakovInvariant 1 w z p t =
      evalTimeBivarPoly 2 2 (lewisErmakovCoeffs w) z p t := by
  simp only [ODE.lewisErmakovInvariant_apply, evalTimeBivarPoly_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, lewisErmakovCoeffs_apply, div_eq_mul_inv]; ring

private lemma contDiff_lewisErmakovCoeffs {f w : ℝ → ℝ} (hw : ODE.IsErmakovPinneySol f 1 w) :
    ∀ j ≤ 2, ∀ k ≤ 2, ContDiff ℝ 1 (lewisErmakovCoeffs w j k) := by
  have hcd2 : ContDiff ℝ 2 w := hw.contDiff
  have hcd1 : ContDiff ℝ 1 w := hcd2.of_le (by norm_num)
  have hd1 : ContDiff ℝ 1 (deriv w) := hcd2.deriv'
  have hinv : ContDiff ℝ 1 (fun t ↦ (w t)⁻¹) :=
    contDiff_iff_contDiffAt.mpr fun t ↦ hcd1.contDiffAt.inv (hw.ne_zero t)
  intro j hj k hk
  interval_cases j <;> interval_cases k <;> rw [lewisErmakovCoeffs_def]
  all_goals try exact contDiff_const
  · exact contDiff_const.mul (hcd1.pow 2)
  · exact (hcd1.mul hd1).neg
  · exact contDiff_const.mul ((hinv.pow 2).add (hd1.pow 2))

private lemma hasDerivAt_lewisErmakovCoeffs {f w : ℝ → ℝ} (hw : ODE.IsErmakovPinneySol f 1 w) :
    ∀ U : Set ℝ, IsOpen U → ∀ z : ℝ → ℝ, IsGeneralOscillatorSolOn U (fun x t ↦ f t * x) z →
      ∀ t ∈ U, HasDerivAt
        (fun s ↦ evalTimeBivarPoly 2 2 (lewisErmakovCoeffs w) (z s) (deriv z s) s) 0 t := by
  intro U _ z hz t ht
  obtain ⟨hz_cd, hzeq⟩ := (isGeneralOscillatorSolOn_linear_iff U f z).mp hz t ht
  rw [show (fun s ↦ evalTimeBivarPoly 2 2 (lewisErmakovCoeffs w) (z s) (deriv z s) s) =
      (fun s ↦ ODE.lewisErmakovInvariant 1 w (z s) (deriv z s) s) from
    funext fun s ↦ (lewisErmakov_eq_evalTimeBivarPoly w (z s) (deriv z s) s).symm]
  exact ODE.hasDerivAt_lewisErmakovInvariant (hw.contDiffAt t) (hw.pos t) (hw.ode t) hz_cd hzeq

/-- Any `T`-periodic Ermakov–Pinney solution (`T > 0`) induces torus integrability of the linear
oscillator `z'' + f(t) z = 0`. -/
theorem isOscillatorTorusIntegrable_linear_of_periodic_ep {f w : ℝ → ℝ}
    (hw : ODE.IsErmakovPinneySol f 1 w) {T : ℝ} (hT : 0 < T) (hper : Function.Periodic w T) :
    IsOscillatorTorusIntegrable (fun z t ↦ f t * z) := by
  rw [isOscillatorTorusIntegrable_iff]
  refine ⟨2, 2, lewisErmakovCoeffs w, contDiff_lewisErmakovCoeffs hw,
    ⟨0, 0, by decide, 2, by decide, Or.inr (by decide), by
      simp only [lewisErmakovCoeffs_apply]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hw.ne_zero 0))⟩,
    hasDerivAt_lewisErmakovCoeffs hw, ?_⟩
  have hdw : Function.Periodic (deriv w) T := fun t ↦ by
    have hshift : (fun s ↦ w (s + T)) = w := funext hper
    calc deriv w (t + T) = deriv (fun s ↦ w (s + T)) t := (deriv_comp_add_const w T t).symm
      _ = deriv w t := by rw [hshift]
  refine ⟨T, hT, fun j hj k hk t ↦ ?_⟩
  interval_cases j <;> interval_cases k <;> simp only [lewisErmakovCoeffs_apply, hper t, hdw t]

/-- Explicit torus-integrable witness `f ≡ 1`, `w ≡ 1`, `T = 1` for `z'' + z = 0`. -/
theorem isOscillatorTorusIntegrable_const_one :
    IsOscillatorTorusIntegrable (fun z _ ↦ (1 : ℝ) * z) :=
  isOscillatorTorusIntegrable_linear_of_periodic_ep
    (by simpa only [one_pow, Real.sqrt_one, inv_one] using ODE.const_isErmakovPinneySol zero_lt_one)
    zero_lt_one fun _ ↦ rfl

/-- Counterexample for Subsection 3.1 (`paper.tex:288`): `T`-periodicity of `f` alone does not
make Ermakov–Pinney solutions or Lewis–Ermakov coefficients `T`-periodic (`f ≡ 1` is
`π/2`-periodic yet admits a global solution whose `(3.3)` coefficient `lewisErmakovCoeffs w 0 2`
is not `π/2`-periodic; and `f ≡ -1` is `T`-periodic for every `T > 0` yet admits no `T`-periodic
global Ermakov–Pinney solution or `T`-periodic `lewisErmakovCoeffs w 0 2`). -/
theorem periodic_freq_not_implies_periodic_ep_counterexample :
    (Function.Periodic (fun _ : ℝ ↦ (1 : ℝ)) (Real.pi / 2) ∧ ∃ w : ℝ → ℝ,
      ODE.IsErmakovPinneySol (fun _ ↦ 1) 1 w ∧
      ¬ Function.Periodic (lewisErmakovCoeffs w 0 2) (Real.pi / 2)) ∧
    ((∀ T : ℝ, Function.Periodic (fun _ : ℝ ↦ (-1 : ℝ)) T) ∧
      ∀ w : ℝ → ℝ, ODE.IsErmakovPinneySol (fun _ ↦ -1) 1 w →
      ∀ T > 0, ¬ Function.Periodic (lewisErmakovCoeffs w 0 2) T) := by
  let u : ℝ → ℝ := fun t ↦ 2 * Real.cos t
  let u' : ℝ → ℝ := fun t ↦ -2 * Real.sin t
  let v : ℝ → ℝ := fun t ↦ 1 / 2 * Real.sin t
  let v' : ℝ → ℝ := fun t ↦ 1 / 2 * Real.cos t
  let w : ℝ → ℝ := fun t ↦ Real.sqrt (u t ^ 2 + 1 * v t ^ 2)
  have hu : ∀ t, HasDerivAt u (u' t) t := fun t ↦ by
    simpa [u, u'] using (Real.hasDerivAt_cos t).const_mul 2
  have hu' : ∀ t, HasDerivAt u' (-(fun _ ↦ (1 : ℝ)) t * u t) t := fun t ↦ by
    convert (Real.hasDerivAt_sin t).const_mul (-2) using 1; simp [u]
  have hv : ∀ t, HasDerivAt v (v' t) t := fun t ↦
    (Real.hasDerivAt_sin t).const_mul (1 / 2)
  have hv' : ∀ t, HasDerivAt v' (-(fun _ ↦ (1 : ℝ)) t * v t) t := fun t ↦ by
    convert (Real.hasDerivAt_cos t).const_mul (1 / 2) using 1; dsimp [v]; ring
  have hW : u 0 * v' 0 - u' 0 * v 0 = 1 := by simp [u, u', v, v']
  have hw_ep : ODE.IsErmakovPinneySol (fun _ ↦ 1) 1 w :=
    (ODE.isErmakovPinneySol_sqrt_sq_add_mul_sq continuous_const zero_lt_one hu hu' hv hv' hW).1
  refine ⟨⟨fun _ ↦ rfl, w, hw_ep, fun hper ↦ ?_⟩, ⟨fun _ _ ↦ rfl, fun w' hw' T hT hper ↦ ?_⟩⟩
  · have h0 := hper 0
    simp only [lewisErmakovCoeffs_apply, zero_add] at h0
    have hsq0 : w 0 ^ 2 = 4 := by
      rw [Real.sq_sqrt (by positivity)]; simp [u, v]; norm_num
    have hsqpi : w (Real.pi / 2) ^ 2 = 1 / 4 := by
      rw [Real.sq_sqrt (by positivity)]; simp [u, v, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num
    linarith
  · have hsq : Function.Periodic (fun t ↦ w' t ^ 2) T := fun t ↦ by
      have ht := hper t; simp only [lewisErmakovCoeffs_apply] at ht; linarith
    have hwper := (ODE.periodic_of_periodic_sq_isErmakovPinneySol hw' hsq).1
    have hdwper : deriv w' (0 + T) = deriv w' 0 := by
      rw [← deriv_comp_add_const w' T 0, show (fun s ↦ w' (s + T)) = w' from funext hwper]
    have hmono : StrictMono (deriv w') := by
      refine strictMono_of_deriv_pos fun t ↦ ?_
      have hode := hw'.ode t
      have hpos := hw'.pos t
      have hd2 : deriv (deriv w') t = w' t + 1 / w' t ^ 3 := by linarith
      rw [hd2]; positivity
    exact (hmono (by linarith : (0 : ℝ) < 0 + T)).ne hdwper.symm

/-- Any continuous coefficient `f` with no positive period `T > 0` renders `z'' + f(t) z = 0`
tube integrable via Pinney global existence and `ODE.periodic_of_periodic_sq_isErmakovPinneySol`. -/
theorem isOscillatorTubeIntegrable_linear_of_aperiodic_ep {f : ℝ → ℝ} (hf : Continuous f)
    (haper : ¬ ∃ T > 0, Function.Periodic f T) :
    IsOscillatorTubeIntegrable (fun z t ↦ f t * z) := by
  obtain ⟨w, hw, _, _⟩ := ODE.exists_isErmakovPinneySol hf zero_lt_one zero_lt_one 0
  rw [isOscillatorTubeIntegrable_iff]
  refine ⟨2, 2, lewisErmakovCoeffs w, contDiff_lewisErmakovCoeffs hw,
    ⟨0, 0, by decide, 2, by decide, Or.inr (by decide), by
      simp only [lewisErmakovCoeffs_apply]
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hw.ne_zero 0))⟩,
    hasDerivAt_lewisErmakovCoeffs hw, ?_⟩
  rintro ⟨T, hT, hper⟩
  have hsq : Function.Periodic (fun t ↦ w t ^ 2) T := fun t ↦ by
    have h02 := hper 0 (by decide) 2 (by decide) t
    simp only [lewisErmakovCoeffs_apply] at h02; linarith
  exact haper ⟨T, hT, (ODE.periodic_of_periodic_sq_isErmakovPinneySol hw hsq).2⟩

/-- Chaotic initial seed `h_UvN(1 / √2) = sin^2(π / (2 √2))` for the full logistic map. -/
noncomputable def chaoticLogisticSeed : ℝ :=
  Dynamics.ulamVonNeumannMap (1 / Real.sqrt 2)

/-- Defining equality for `chaoticLogisticSeed`. -/
theorem chaoticLogisticSeed_def :
    chaoticLogisticSeed = Dynamics.ulamVonNeumannMap (1 / Real.sqrt 2) := by rfl

/-- The tent seed `1 / √2` lies strictly inside `(0, 1)`. -/
theorem one_div_sqrt_two_mem_Ioo : (1 / Real.sqrt 2 : ℝ) ∈ Ioo 0 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  exact ⟨div_pos zero_lt_one (zero_lt_one.trans h1), (div_lt_one (zero_lt_one.trans h1)).mpr h1⟩

private lemma irrational_one_div_sqrt_two : Irrational (1 / Real.sqrt 2) := by
  simpa only [one_div] using irrational_sqrt_two.inv

private lemma irrational_iterate_tentMap {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Irrational ((Dynamics.tentMap^[n]) x) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rcases le_total ((Dynamics.tentMap^[n]) x) (1 / 2) with h | h
    · rw [Dynamics.tentMap_of_le_half h]; exact ih.natCast_mul (by decide)
    · rw [Dynamics.tentMap_of_half_le h, mul_sub, mul_one]
      exact (ih.natCast_mul (by decide)).natCast_sub 2

private lemma iterate_tentMap_eq_int_add_pow (k : ℕ) (y : ℝ) :
    ∃ a s : ℤ, (s = 1 ∨ s = -1) ∧ (Dynamics.tentMap^[k]) y = (a : ℝ) + (s : ℝ) * 2 ^ k * y := by
  induction k with
  | zero => exact ⟨0, 1, Or.inl rfl, by simp⟩
  | succ k ih =>
    obtain ⟨a, s, hs, hy⟩ := ih
    rw [Function.iterate_succ_apply']
    rcases le_total ((Dynamics.tentMap^[k]) y) (1 / 2) with h | h
    · refine ⟨2 * a, s, hs, ?_⟩; rw [Dynamics.tentMap_of_le_half h, hy]; push_cast; ring
    · refine ⟨2 - 2 * a, -s, hs.elim (fun h1 ↦ Or.inr (by simp [h1]))
        (fun h1 ↦ Or.inl (by simp [h1])), ?_⟩
      rw [Dynamics.tentMap_of_half_le h, hy]; push_cast; ring

private lemma not_isPeriodicPt_tentMap_of_irrational {y : ℝ} (hy : Irrational y)
    {k : ℕ} (hk : 1 ≤ k) : (Dynamics.tentMap^[k]) y ≠ y := by
  intro heq
  obtain ⟨a, s, hs, hform⟩ := iterate_tentMap_eq_int_add_pow k y
  have hpow : (2 : ℤ) ≤ 2 ^ k := by exact_mod_cast Nat.le_self_pow (by omega : k ≠ 0) 2
  have hd : (1 - s * (2 : ℤ) ^ k) ≠ 0 := by rcases hs with rfl | rfl <;> omega
  have hmul : y * ((1 - s * (2 : ℤ) ^ k : ℤ) : ℝ) = (a : ℝ) := by
    push_cast; linarith [hform, heq]
  exact hy.ne_rational a (1 - s * 2 ^ k) (eq_div_of_mul_eq (Int.cast_ne_zero.mpr hd) hmul)

/-- Every iterate `Dynamics.tentMap^[n] (1 / √2)` stays in `[0, 1]`. -/
theorem iterate_tentMap_one_div_sqrt_two_mem_Icc (n : ℕ) :
    (Dynamics.tentMap^[n]) (1 / Real.sqrt 2) ∈ Icc (0 : ℝ) 1 :=
  (Dynamics.mapsTo_tentMap_Icc.iterate n) (Ioo_subset_Icc_self one_div_sqrt_two_mem_Ioo)

/-- All iterates of `chaoticLogisticSeed` under `Dynamics.fullLogisticMap` are strictly
distinct (`Function.Injective`). -/
theorem injective_iterate_fullLogisticMap_chaoticLogisticSeed :
    Function.Injective (fun n : ℕ ↦ (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed) := by
  have htent_inj : Function.Injective (fun n : ℕ ↦ (Dynamics.tentMap^[n]) (1 / Real.sqrt 2)) := by
    intro m n hmn; dsimp only at hmn
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact False.elim (not_isPeriodicPt_tentMap_of_irrational
        (irrational_iterate_tentMap irrational_one_div_sqrt_two m) (Nat.sub_pos_of_lt hlt)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le, hmn]))
    · rfl
    · exact False.elim (not_isPeriodicPt_tentMap_of_irrational
        (irrational_iterate_tentMap irrational_one_div_sqrt_two n) (Nat.sub_pos_of_lt hgt)
        (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hgt.le, hmn]))
  intro m n hmn; dsimp only at hmn
  rw [chaoticLogisticSeed_def, ← Dynamics.ulamVonNeumannMap_iterate_tentMap,
    ← Dynamics.ulamVonNeumannMap_iterate_tentMap] at hmn
  exact htent_inj (Dynamics.injOn_ulamVonNeumannMap_unitInterval
    (iterate_tentMap_one_div_sqrt_two_mem_Icc m)
    (iterate_tentMap_one_div_sqrt_two_mem_Icc n) hmn)

/-- Every iterate `(Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed` lies strictly inside
`(0, 1)`. -/
theorem iterate_fullLogisticMap_chaoticLogisticSeed_mem_Ioo (n : ℕ) :
    (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed ∈ Ioo (0 : ℝ) 1 := by
  rw [chaoticLogisticSeed_def, ← Dynamics.ulamVonNeumannMap_iterate_tentMap]
  have hx_mem := iterate_tentMap_one_div_sqrt_two_mem_Icc n
  have hx_irr := irrational_iterate_tentMap irrational_one_div_sqrt_two n
  refine ⟨?_, ?_⟩
  · simpa only [Dynamics.ulamVonNeumannMap_zero] using
      Dynamics.strictMonoOn_ulamVonNeumannMap ⟨le_rfl, zero_le_one⟩ hx_mem
        (lt_of_le_of_ne hx_mem.1 hx_irr.ne_zero.symm)
  · simpa only [Dynamics.ulamVonNeumannMap_one] using
      Dynamics.strictMonoOn_ulamVonNeumannMap hx_mem ⟨zero_le_one, le_rfl⟩
        (lt_of_le_of_ne hx_mem.2 hx_irr.ne_one)

private noncomputable def unitBump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- Smooth `C^∞` bump interpolation of the chaotic logistic orbit `ℓ_n = L_4^n(chaoticLogisticSeed)`
at grid points `t = n * T_s`. -/
noncomputable def logisticDriverInterp (T_s f₀ Δf t : ℝ) : ℝ :=
  f₀ + ∑' n : ℕ,
    Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
      unitBump ((t - n * T_s) / T_s)

private lemma logisticDriverInterp_eq_tsum (T_s f₀ Δf t : ℝ) :
    logisticDriverInterp T_s f₀ Δf t =
      f₀ + ∑' n : ℕ,
        Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
          unitBump ((t - n * T_s) / T_s) := by rfl

private lemma unitBump_eq_zero_of_lt {T_s : ℝ} (hTs : 0 < T_s) {t : ℝ} {n : ℕ}
    (ht : t - n * T_s ≤ -(T_s / 2)) : unitBump ((t - n * T_s) / T_s) = 0 := by
  refine unitBump.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hTs, abs_of_nonpos (by linarith)]
  change 1 / 2 ≤ -(t - n * T_s) / T_s; rw [le_div_iff₀ hTs]; linarith

/-- Smoothness (`C^∞`, hence `C^2`) of `logisticDriverInterp T_s f₀ Δf` for `T_s > 0`. -/
theorem contDiff_logisticDriverInterp {T_s : ℝ} (hTs : 0 < T_s) (f₀ Δf : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (logisticDriverInterp T_s f₀ Δf) := by
  rw [contDiff_iff_contDiffAt]; intro t₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((t₀ + T_s) / T_s)
  have hNt : t₀ < (N : ℝ) * T_s - T_s / 2 := by
    have h1 : t₀ + T_s < (N : ℝ) * T_s := (div_lt_iff₀ hTs).mp hN; linarith
  have hEv : logisticDriverInterp T_s f₀ Δf =ᶠ[𝓝 t₀]
      fun t ↦ f₀ + ∑ n ∈ Finset.range N,
        Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
          unitBump ((t - n * T_s) / T_s) := by
    filter_upwards [isOpen_Iio.mem_nhds hNt] with t ht
    rw [logisticDriverInterp_eq_tsum]; congr 1
    refine tsum_eq_sum fun n hn ↦ ?_
    have hnN : N ≤ n := not_lt.mp (Finset.mem_range.not.mp hn)
    have hle : t - n * T_s ≤ -(T_s / 2) := by
      have : (N : ℝ) * T_s ≤ (n : ℝ) * T_s := by gcongr
      linarith [mem_Iio.mp ht]
    rw [unitBump_eq_zero_of_lt hTs hle, mul_zero]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hEv
  refine contDiffAt_const.add (ContDiffAt.sum fun n _ ↦ ?_)
  exact contDiffAt_const.mul ((unitBump.contDiffAt (n := (⊤ : ℕ∞))).comp t₀
    ((contDiffAt_id.sub contDiffAt_const).div_const T_s))

/-- Grid interpolation property at `t = n * T_s`. -/
theorem logisticDriverInterp_grid {T_s : ℝ} (hTs : 0 < T_s) (f₀ Δf : ℝ) (n : ℕ) :
    logisticDriverInterp T_s f₀ Δf (n * T_s) =
      f₀ + Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) := by
  rw [logisticDriverInterp_eq_tsum, tsum_eq_single n]
  · have h0 : ((n * T_s - n * T_s) / T_s : ℝ) = 0 := by ring
    rw [h0, unitBump.one_of_mem_closedBall (mem_closedBall_self unitBump.rIn_pos.le), mul_one]
  · intro m hm
    have hzero : unitBump (((n : ℝ) * T_s - m * T_s) / T_s) = 0 := by
      refine unitBump.zero_of_le_dist ?_
      rw [Real.dist_eq, sub_zero, show ((n : ℝ) * T_s - m * T_s) / T_s = (n : ℝ) - m by
        field_simp [hTs.ne']]
      change (1 / 2 : ℝ) ≤ |(n : ℝ) - m|
      rcases lt_or_gt_of_ne hm with h | h
      · have hle' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonneg (by linarith)]; linarith
      · have hle' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
        rw [abs_of_nonpos (by linarith)]; linarith
    rw [hzero, mul_zero]

/-- `logisticDriverInterp T_s f₀ Δf` is strictly aperiodic (`¬ ∃ T > 0, Periodic`) whenever
`T_s > 0` and `Δf ≠ 0`. -/
theorem not_periodic_logisticDriverInterp {T_s : ℝ} (hTs : 0 < T_s) (f₀ : ℝ) {Δf : ℝ}
    (hΔf : Δf ≠ 0) : ¬ ∃ T > 0, Function.Periodic (logisticDriverInterp T_s f₀ Δf) T := by
  rintro ⟨T, hT, hper⟩
  have hneg_half : ∀ t ≤ -(T_s / 2), logisticDriverInterp T_s f₀ Δf t = f₀ := fun t ht ↦ by
    rw [logisticDriverInterp_eq_tsum]
    have h0 : ∀ n : ℕ,
        Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
          unitBump ((t - n * T_s) / T_s) = 0 := fun n ↦ by
      have hnt : 0 ≤ (n : ℝ) * T_s := mul_nonneg n.cast_nonneg hTs.le
      rw [unitBump_eq_zero_of_lt hTs (by linarith), mul_zero]
    simp only [h0, tsum_zero, add_zero]
  have hconst : ∀ t : ℝ, logisticDriverInterp T_s f₀ Δf t = f₀ := fun t ↦ by
    obtain ⟨k, hk⟩ := exists_nat_gt ((t + T_s / 2) / T)
    have hkt : t - (k : ℝ) * T ≤ -(T_s / 2) := by
      have h1 : t + T_s / 2 < (k : ℝ) * T := (div_lt_iff₀ hT).mp hk; linarith
    have hshift := hper.nsmul k (t - k * T)
    rw [nsmul_eq_mul, sub_add_cancel] at hshift
    exact hshift.trans (hneg_half _ hkt)
  have h0 := (logisticDriverInterp_grid hTs f₀ Δf 0).symm.trans (by
    simpa only [Nat.cast_zero, zero_mul] using hconst 0)
  have h1 := (logisticDriverInterp_grid hTs f₀ Δf 1).symm.trans (by
    simpa only [Nat.cast_one, one_mul] using hconst T_s)
  apply injective_iterate_fullLogisticMap_chaoticLogisticSeed.ne (zero_ne_one' ℕ)
  have h2 := mul_left_cancel₀ hΔf (show Δf * (2 * (Dynamics.fullLogisticMap^[0])
      chaoticLogisticSeed - 1) = Δf * (2 * (Dynamics.fullLogisticMap^[1])
      chaoticLogisticSeed - 1) by linarith)
  linarith

/-- Tube integrability of the linear oscillator `z'' + logisticDriverInterp(t) z = 0` for
`T_s > 0`, `f₀ > 0`, and `Δf ∈ (0, f₀)` (yielding `ContDiff ℝ 2`, global strict positivity,
grid interpolation, and aperiodicity). -/
theorem isOscillatorTubeIntegrable_logisticDriverInterp {T_s f₀ Δf : ℝ} (hTs : 0 < T_s)
    (hf₀ : 0 < f₀) (hΔf : Δf ∈ Ioo 0 f₀) :
    ContDiff ℝ 2 (logisticDriverInterp T_s f₀ Δf) ∧
      (∀ t : ℝ, 0 < logisticDriverInterp T_s f₀ Δf t) ∧
      (∀ n : ℕ, logisticDriverInterp T_s f₀ Δf (n * T_s) =
        f₀ + Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1)) ∧
      (¬ ∃ T > 0, Function.Periodic (logisticDriverInterp T_s f₀ Δf) T) ∧
      IsOscillatorTubeIntegrable (fun z t ↦ logisticDriverInterp T_s f₀ Δf t * z) := by
  have hcd_top := contDiff_logisticDriverInterp hTs f₀ Δf
  have haper := not_periodic_logisticDriverInterp hTs f₀ hΔf.1.ne'
  have hpos : ∀ t : ℝ, 0 < logisticDriverInterp T_s f₀ Δf t := fun t ↦ by
    rw [logisticDriverInterp_eq_tsum]
    by_cases hzero : ∀ n : ℕ, unitBump ((t - n * T_s) / T_s) = 0
    · simpa [hzero] using hf₀
    · push Not at hzero
      obtain ⟨n, hn⟩ := hzero
      have hdist : |(t - n * T_s) / T_s| < 1 / 2 := by
        by_contra hge
        push Not at hge
        exact hn (unitBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hge))
      have htsum : ∑' m : ℕ,
          Δf * (2 * (Dynamics.fullLogisticMap^[m]) chaoticLogisticSeed - 1) *
            unitBump ((t - m * T_s) / T_s) =
          Δf * (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
            unitBump ((t - n * T_s) / T_s) := by
        refine tsum_eq_single n fun m hm ↦ ?_
        have hdiff : (1 : ℝ) ≤ |(n : ℝ) - m| := by
          rcases lt_or_gt_of_ne hm with h | h
          · have hle' : (m : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt h
            rw [abs_of_nonneg (by linarith)]; linarith
          · have hle' : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
            rw [abs_of_nonpos (by linarith)]; linarith
        have hsub_eq : (t - m * T_s) / T_s = (t - n * T_s) / T_s + ((n : ℝ) - m) := by
          field_simp [hTs.ne']; ring
        have hge_half : (1 / 2 : ℝ) ≤ |(t - m * T_s) / T_s| := by
          have htri := abs_add_le ((t - m * T_s) / T_s) (-((t - n * T_s) / T_s))
          have hnm : (t - m * T_s) / T_s + -((t - n * T_s) / T_s) = (n : ℝ) - m := by
            rw [hsub_eq]; ring
          rw [hnm, abs_neg] at htri
          linarith
        rw [unitBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hge_half), mul_zero]
      rw [htsum]
      have hℓ := iterate_fullLogisticMap_chaoticLogisticSeed_mem_Ioo n
      have hb_ge : 0 ≤ unitBump ((t - n * T_s) / T_s) := unitBump.nonneg
      have hb_le : unitBump ((t - n * T_s) / T_s) ≤ 1 := unitBump.le_one
      have hcoef : -1 ≤ (2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
          unitBump ((t - n * T_s) / T_s) := by
        nlinarith [hℓ.1, hℓ.2]
      have hmul : -Δf ≤ Δf * ((2 * (Dynamics.fullLogisticMap^[n]) chaoticLogisticSeed - 1) *
          unitBump ((t - n * T_s) / T_s)) := by
        nlinarith [hΔf.1]
      linarith [hΔf.2]
  exact ⟨hcd_top.of_le (by simp), hpos, logisticDriverInterp_grid hTs f₀ Δf, haper,
    isOscillatorTubeIntegrable_linear_of_aperiodic_ep hcd_top.continuous haper⟩

end ErmakovPinneyAndLogistic

end Papers.arxiv_2511_13740
