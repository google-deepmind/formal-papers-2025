module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, Le Xuan Dong, Vu Trong
   Luong, Nguyen Duong Toan, "Traveling waves in nonclassical diffusion equations",
   arXiv:2510.22349, https://arxiv.org/abs/2510.22349. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22349.DelayedCharacteristic
public import Papers.arxiv_2510_22349.UpperLowerSolutions

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Green's Kernel Sign Counterexample for `(c, D, β) = (2, 1, 6)`

Constructs the explicit `(C1)`–`(C3)` reaction and `BC^3(ℝ, [0, 1])` upper solution showing
that Lemma 3.5 fails when `-G` changes sign.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_22349

open Filter MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ContDiff ENNReal Interval Topology

/-- Roots of `charPoly 2 1 6`: real root `3 / 2` and complex conjugate roots `-1 ± I`. -/
lemma charPoly_2_1_6_roots :
    charPoly 2 1 6 ((3 / 2 : ℝ) : ℂ) = 0 ∧
    charPoly 2 1 6 (-1 + Complex.I) = 0 ∧
    charPoly 2 1 6 (-1 - Complex.I) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [charPoly_apply]
    norm_num
  · apply Complex.ext <;> simp [charPoly_apply, pow_succ] <;> norm_num
  · apply Complex.ext <;> simp [charPoly_apply, pow_succ] <;> norm_num

private noncomputable def greenKernel216 (ξ : ℝ) : ℝ :=
  if ξ < 0 then -(2 / 29) * Real.exp ((3 / 2) * ξ)
  else -(2 / 29) * Real.exp (-ξ) * (Real.cos ξ + (5 / 2) * Real.sin ξ)

private lemma abs_greenKernel216_le_one (ξ : ℝ) : |greenKernel216 ξ| ≤ 1 := by
  dsimp only [greenKernel216]
  split_ifs with hξ
  · rw [abs_mul, abs_neg, abs_of_pos (by norm_num), Real.abs_exp]
    have hexp : Real.exp ((3 / 2) * ξ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith
  · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num), Real.abs_exp]
    have hexp : Real.exp (-ξ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have htrig : |Real.cos ξ + (5 / 2) * Real.sin ξ| ≤ 7 / 2 := by
      have h1 := abs_add_le (Real.cos ξ) ((5 / 2) * Real.sin ξ)
      have h2 : |(5 / 2 : ℝ) * Real.sin ξ| = (5 / 2) * |Real.sin ξ| := by
        rw [abs_mul, abs_of_pos (by norm_num)]
      linarith [Real.abs_cos_le_one ξ, Real.abs_sin_le_one ξ]
    have hnonneg : 0 ≤ (2 / 29 : ℝ) * Real.exp (-ξ) := by positivity
    calc (2 / 29 : ℝ) * Real.exp (-ξ) * |Real.cos ξ + (5 / 2) * Real.sin ξ|
        ≤ (2 / 29 : ℝ) * Real.exp (-ξ) * (7 / 2) := mul_le_mul_of_nonneg_left htrig hnonneg
      _ ≤ (2 / 29 : ℝ) * 1 * (7 / 2) := by gcongr
      _ ≤ 1 := by norm_num

private lemma greenKernel216_lower_near_pi {s : ℝ}
    (hs1 : -Real.pi - 1 / 5 ≤ s) (hs2 : s ≤ -Real.pi + 1 / 5) :
    (1 / 12000 : ℝ) ≤ greenKernel216 (-s) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hpos : 0 < -s := by linarith
  have hnotlt : ¬ (-s < 0) := not_lt.2 hpos.le
  simp only [greenKernel216, hnotlt, ↓reduceIte]
  set δ : ℝ := -s - Real.pi with hδ_def
  have hδ_abs : |δ| ≤ 1 / 5 := abs_le.2 ⟨by linarith, by linarith⟩
  have hcos_eq : Real.cos (-s) = -Real.cos δ := by
    rw [show -s = δ + Real.pi by ring, Real.cos_add_pi]
  have hsin_eq : Real.sin (-s) = -Real.sin δ := by
    rw [show -s = δ + Real.pi by ring, Real.sin_add_pi]
  have hcos_ge : 4 / 5 ≤ Real.cos δ := by
    have h := Real.abs_cos_sub_cos_le δ 0
    simp only [Real.cos_zero, sub_zero] at h
    linarith [(abs_le.1 h).1]
  have hsin_abs : |Real.sin δ| ≤ 1 / 5 := by
    have h := Real.abs_sin_sub_sin_le δ 0
    simp only [Real.sin_zero, sub_zero] at h
    exact h.trans hδ_abs
  have htrig : 3 / 10 ≤ -(Real.cos (-s) + (5 / 2) * Real.sin (-s)) := by
    rw [hcos_eq, hsin_eq]
    have hs_ge : -(1 / 5 : ℝ) ≤ Real.sin δ := (abs_le.1 hsin_abs).1
    have hs_le : Real.sin δ ≤ 1 / 5 := (abs_le.1 hsin_abs).2
    linarith
  have hexp_ge : (1 / 243 : ℝ) ≤ Real.exp (-(-s)) := by
    have he1 : Real.exp 1 < 3 := Real.exp_one_lt_three
    have hle : (-5 : ℝ) ≤ -(-s) := by linarith
    have hexp5 : Real.exp (-5 : ℝ) ≤ Real.exp (-(-s)) := Real.exp_le_exp.2 hle
    have h5 : (1 / 243 : ℝ) < Real.exp (-5 : ℝ) := by
      rw [show (-5 : ℝ) = -((5 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
      have hpow : Real.exp 1 ^ 5 < 243 := by
        calc Real.exp 1 ^ 5 < 3 ^ 5 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by decide)
          _ = 243 := by norm_num
      rw [show (1 / 243 : ℝ) = (243 : ℝ)⁻¹ by norm_num]
      exact (inv_lt_inv₀ (by positivity) (by positivity)).2 hpow
    linarith
  have heq : -(2 / 29 : ℝ) * Real.exp (-(-s)) * (Real.cos (-s) + (5 / 2) * Real.sin (-s)) =
      (2 / 29 : ℝ) * Real.exp (-(-s)) * -(Real.cos (-s) + (5 / 2) * Real.sin (-s)) := by ring
  rw [heq]
  nlinarith

private noncomputable def sig5 (t : ℝ) : ℝ :=
  (1 + Real.exp (-t / 5))⁻¹

private lemma sig5_pos (t : ℝ) : 0 < sig5 t :=
  inv_pos.2 (by positivity)

private lemma sig5_lt_one (t : ℝ) : sig5 t < 1 :=
  inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-t / 5)])

private lemma sig5_mem_Icc (t : ℝ) : sig5 t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(sig5_pos t).le, (sig5_lt_one t).le⟩

private lemma sig5_hasDerivAt (t : ℝ) :
    HasDerivAt sig5 ((1 / 5) * sig5 t * (1 - sig5 t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ 1 + Real.exp (-x / 5)) (Real.exp (-t / 5) * (-1 / 5)) t :=
    ((hasDerivAt_id t).neg.div_const 5).exp.const_add 1
  have hne : 1 + Real.exp (-t / 5) ≠ 0 := by positivity
  refine (h1.inv hne).congr_deriv ?_
  simp only [sig5]
  field_simp
  ring

private lemma sig5_continuous : Continuous sig5 :=
  continuous_iff_continuousAt.2 fun t ↦ (sig5_hasDerivAt t).continuousAt

private lemma memBCk_three_sig5 :
    MemBCk 3 sig5 ∧
    (∀ t, deriv sig5 t = (1 / 5) * sig5 t * (1 - sig5 t)) ∧
    (∀ t, iteratedDeriv 2 sig5 t = (1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)) ∧
    (∀ t, iteratedDeriv 3 sig5 t =
      (1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) := by
  let P₁ : ℝ → ℝ := fun u ↦ (1 / 5) * u * (1 - u)
  let P₂ : ℝ → ℝ := fun u ↦ (1 / 25) * u * (1 - u) * (1 - 2 * u)
  let P₃ : ℝ → ℝ := fun u ↦ (1 / 125) * u * (1 - u) * (1 - 6 * u + 6 * u ^ 2)
  have hd1 : ∀ t, HasDerivAt sig5 (P₁ (sig5 t)) t := sig5_hasDerivAt
  have hd1_eq : deriv sig5 = fun t ↦ P₁ (sig5 t) := funext fun t ↦ (hd1 t).deriv
  have hd2 : ∀ t, HasDerivAt (fun x ↦ P₁ (sig5 x)) (P₂ (sig5 t)) t := fun t ↦ by
    have hP : HasDerivAt P₁ ((1 / 5) * (1 - 2 * sig5 t)) (sig5 t) := by
      have heq : ∀ u, P₁ u = (1 / 5) * (id u - u ^ 2) := fun u ↦ by simp only [P₁, id_eq]; ring
      exact (((hasDerivAt_id (sig5 t)).sub (hasDerivAt_pow 2 (sig5 t))).const_mul (1 / 5)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv (by norm_num)
    refine (hP.comp t (sig5_hasDerivAt t)).congr_deriv ?_
    dsimp [P₂]; ring
  have hd2_eq : iteratedDeriv 2 sig5 = fun t ↦ P₂ (sig5 t) :=
    funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_eq, (hd2 t).deriv]
  have hd3 : ∀ t, HasDerivAt (fun x ↦ P₂ (sig5 x)) (P₃ (sig5 t)) t := fun t ↦ by
    have hP : HasDerivAt P₂ ((1 / 25) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) (sig5 t) := by
      have heq : ∀ u, P₂ u = (1 / 25) * (id u - 3 * u ^ 2 + 2 * u ^ 3) := fun u ↦ by
        simp only [P₂, id_eq]; ring
      exact ((((hasDerivAt_id (sig5 t)).sub ((hasDerivAt_pow 2 (sig5 t)).const_mul 3)).add
        ((hasDerivAt_pow 3 (sig5 t)).const_mul 2)).const_mul (1 / 25)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
        (by norm_num; ring)
    refine (hP.comp t (sig5_hasDerivAt t)).congr_deriv ?_
    dsimp [P₃]; ring
  have hd3_eq : iteratedDeriv 3 sig5 = fun t ↦ P₃ (sig5 t) :=
    funext fun t ↦ by rw [iteratedDeriv_succ, hd2_eq, (hd3 t).deriv]
  have hcd2 : ContDiff ℝ (1 : ℕ) (iteratedDeriv 2 sig5) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ ?_, ?_⟩
    · rw [hd2_eq]; exact (hd3 t).differentiableAt
    · have h : deriv (iteratedDeriv 2 sig5) = iteratedDeriv 3 sig5 := by
        conv_rhs => rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [h, hd3_eq]
      exact (by fun_prop : Continuous P₃).comp sig5_continuous
  have hcd1 : ContDiff ℝ (2 : ℕ) (deriv sig5) := by
    refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).2
      ⟨fun t ↦ ?_, fun hω ↦ absurd hω (by decide), ?_⟩
    · rw [hd1_eq]; exact (hd2 t).differentiableAt
    · have h : deriv (deriv sig5) = iteratedDeriv 2 sig5 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h]; exact hcd2
  have hcd3 : ContDiff ℝ 3 sig5 :=
    (contDiff_succ_iff_deriv (n := (2 : ℕ))).2
      ⟨fun t ↦ (hd1 t).differentiableAt, fun hω ↦ absurd hω (by decide), hcd1⟩
  have hbdd : ∀ R : ℝ → ℝ, Continuous R → BddAbove (Set.range fun t : ℝ ↦ ‖R (sig5 t)‖) := by
    intro R hR
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hR.continuousOn
    exact ⟨C, Set.forall_mem_range.2 fun t ↦ hC (sig5 t) (sig5_mem_Icc t)⟩
  refine ⟨⟨hcd3, fun k hk ↦ ?_⟩,
    fun t ↦ congrFun hd1_eq t, fun t ↦ congrFun hd2_eq t, fun t ↦ congrFun hd3_eq t⟩
  rcases Nat.le_succ_iff.mp hk with hk2 | rfl
  · rcases Nat.le_succ_iff.mp hk2 with hk1 | rfl
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk1 with rfl | rfl
      · simpa using hbdd id continuous_id
      · simpa [iteratedDeriv_one, hd1_eq] using hbdd P₁ (by fun_prop)
    · simpa [hd2_eq] using hbdd P₂ (by fun_prop)
  · simpa [hd3_eq] using hbdd P₃ (by fun_prop)

private noncomputable def ce216LogTerm (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then
    u * (1 - u) * Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2)
  else 0

private lemma ce216LogTerm_at_sig5 (t : ℝ) :
    ce216LogTerm (sig5 t) = sig5 t * (1 - sig5 t) * Real.exp (-1000 * (t + Real.pi) ^ 2) := by
  have hpos : 0 < sig5 t := sig5_pos t
  have hlt : sig5 t < 1 := sig5_lt_one t
  simp only [ce216LogTerm, hpos, hlt, and_self, ↓reduceIte]
  have hratio : sig5 t / (1 - sig5 t) = Real.exp (t / 5) := by
    simp only [sig5]
    have hne : 1 + Real.exp (-t / 5) ≠ 0 := by positivity
    field_simp
    ring_nf
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero.symm
  rw [hratio, Real.log_exp]
  ring_nf

private lemma ce216LogTerm_continuous : Continuous ce216LogTerm := by
  rw [continuous_iff_continuousAt]
  intro u₀
  by_cases h01 : 0 < u₀ ∧ u₀ < 1
  · have hopen : IsOpen {u : ℝ | 0 < u ∧ u < 1} := isOpen_Ioo
    have hmem : {u : ℝ | 0 < u ∧ u < 1} ∈ nhds u₀ := hopen.mem_nhds h01
    have heq : ce216LogTerm =ᶠ[nhds u₀] fun u : ℝ ↦
        u * (1 - u) * Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2) :=
      Filter.eventuallyEq_of_mem hmem fun u hu ↦ by simp [ce216LogTerm, hu.1, hu.2]
    refine ContinuousAt.congr ?_ heq.symm
    have hdiv : ContinuousAt (fun u : ℝ ↦ u / (1 - u)) u₀ :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) (sub_ne_zero.2 h01.2.ne')
    have hlog : ContinuousAt (fun u : ℝ ↦ Real.log (u / (1 - u))) u₀ :=
      hdiv.log (div_pos h01.1 (sub_pos.2 h01.2)).ne'
    fun_prop
  · have hval0 : ce216LogTerm u₀ = 0 := by simp [ce216LogTerm, h01]
    rw [Metric.continuousAt_iff, hval0]
    intro ε hε
    refine ⟨min (ε / 2) (1 / 2), lt_min (half_pos hε) (by norm_num), fun u hu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases hu01 : 0 < u ∧ u < 1
    · have hexp_le : Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2) ≤ 1 := by
        have hpos : 0 ≤ 1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2 := by positivity
        exact Real.exp_le_one_iff.2 (by linarith)
      have habs : |ce216LogTerm u| ≤ u * (1 - u) := by
        simp only [ce216LogTerm, hu01.1, hu01.2, and_self, ↓reduceIte, abs_mul,
          abs_of_pos hu01.1, abs_of_pos (sub_pos.2 hu01.2), Real.abs_exp]
        exact mul_le_of_le_one_right (mul_pos hu01.1 (sub_pos.2 hu01.2)).le hexp_le
      rcases not_and_or.1 h01 with hu₀_le | hu₀_ge
      · have hle0 : u₀ ≤ 0 := not_lt.1 hu₀_le
        have hu_lt : u < ε / 2 := by
          have hd : |u - u₀| < ε / 2 := lt_of_lt_of_le hu (min_le_left _ _)
          linarith [(abs_lt.1 hd).2]
        have h1u : 1 - u ≤ 1 := by linarith
        calc |ce216LogTerm u| ≤ u * (1 - u) := habs
          _ ≤ u * 1 := mul_le_mul_of_nonneg_left h1u hu01.1.le
          _ < ε := by linarith
      · have hge1 : 1 ≤ u₀ := not_lt.1 hu₀_ge
        have h1u_lt : 1 - u < ε / 2 := by
          have hd : |u - u₀| < ε / 2 := lt_of_lt_of_le hu (min_le_left _ _)
          linarith [(abs_lt.1 hd).1]
        calc |ce216LogTerm u| ≤ u * (1 - u) := habs
          _ ≤ 1 * (1 - u) := mul_le_mul_of_nonneg_right hu01.2.le (sub_pos.2 hu01.2).le
          _ < ε := by linarith
    · simp [ce216LogTerm, hu01, hε]

private lemma ce216LogTerm_lipschitz : LipschitzWith 251 ce216LogTerm := by
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt ce216LogTerm
        ((1 - 2 * u - 10000 * (5 * Real.log (u / (1 - u)) + Real.pi)) *
          Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2)) u := by
    intro u hu
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhds u := isOpen_Ioo.mem_nhds hu
    have heq : (fun x : ℝ ↦
        x * (1 - x) * Real.exp (-1000 * (5 * Real.log (x / (1 - x)) + Real.pi) ^ 2)) =ᶠ[nhds u]
        ce216LogTerm :=
      Filter.eventuallyEq_of_mem hmem fun x hx ↦ by simp [ce216LogTerm, hx.1, hx.2]
    refine HasDerivAt.congr_of_eventuallyEq ?_ heq.symm
    have hpoly : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 - 2 * u) u := by
      have heq1 : ∀ x : ℝ, x * (1 - x) = id x - x ^ 2 := fun x ↦ by simp only [id_eq]; ring
      exact ((hasDerivAt_id u).sub (hasDerivAt_pow 2 u)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall heq1) |>.congr_deriv (by norm_num)
    have hu_ne : u ≠ 0 := hu.1.ne'
    have h1u_ne : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
    have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) (1 / (1 - u) ^ 2) u := by
      have hd := (hasDerivAt_id u).div ((hasDerivAt_const u 1).sub (hasDerivAt_id u)) h1u_ne
      refine hd.congr_deriv ?_
      simp only [Pi.sub_apply, id_eq]
      field_simp
      ring
    have hlog' : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) (1 / (u * (1 - u))) u := by
      refine (hdiv.log (div_pos hu.1 (sub_pos.2 hu.2)).ne').congr_deriv ?_
      field_simp
    have hz : HasDerivAt (fun x : ℝ ↦ 5 * Real.log (x / (1 - x)) + Real.pi)
        (5 / (u * (1 - u))) u := by
      refine ((hlog'.const_mul 5).add_const Real.pi).congr_deriv ?_
      ring
    set z : ℝ := 5 * Real.log (u / (1 - u)) + Real.pi
    have hexp_in : HasDerivAt (fun x : ℝ ↦ -1000 * (5 * Real.log (x / (1 - x)) + Real.pi) ^ 2)
        (-1000 * (2 * z * (5 / (u * (1 - u))))) u := by
      have hsq : HasDerivAt (fun x : ℝ ↦ (5 * Real.log (x / (1 - x)) + Real.pi) ^ 2)
          (2 * z * (5 / (u * (1 - u)))) u := by
        refine (hz.pow 2).congr_deriv ?_
        simp only [z, Nat.cast_ofNat]
        ring
      exact hsq.const_mul (-1000)
    have hexp : HasDerivAt
        (fun x : ℝ ↦ Real.exp (-1000 * (5 * Real.log (x / (1 - x)) + Real.pi) ^ 2))
        (Real.exp (-1000 * z ^ 2) * (-1000 * (2 * z * (5 / (u * (1 - u)))))) u :=
      hexp_in.exp.congr_deriv (by ring)
    refine (hpoly.mul hexp).congr_deriv ?_
    change (1 - 2 * u) * Real.exp (-1000 * z ^ 2) +
        u * (1 - u) * (Real.exp (-1000 * z ^ 2) * (-1000 * (2 * z * (5 / (u * (1 - u)))))) =
      (1 - 2 * u - 10000 * z) * Real.exp (-1000 * z ^ 2)
    field_simp
    ring
  have hbound_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      |(1 - 2 * u - 10000 * (5 * Real.log (u / (1 - u)) + Real.pi)) *
        Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2)| ≤ 251 := by
    intro u hu
    set z : ℝ := 5 * Real.log (u / (1 - u)) + Real.pi
    have hexp_le : Real.exp (-1000 * z ^ 2) ≤ 1 := by
      have hpos : 0 ≤ 1000 * z ^ 2 := by positivity
      exact Real.exp_le_one_iff.2 (by linarith)
    have hz_exp : |z| * Real.exp (-1000 * z ^ 2) ≤ 1 / 40 := by
      have h1 : 40 * |z| ≤ 1 + 1000 * z ^ 2 := by
        have hsq : 0 ≤ (1 - 20 * |z|) ^ 2 := sq_nonneg _
        have habs2 : |z| ^ 2 = z ^ 2 := sq_abs z
        nlinarith
      have h2 : 1 + 1000 * z ^ 2 ≤ Real.exp (1000 * z ^ 2) := by
        linarith [Real.add_one_le_exp (1000 * z ^ 2)]
      have hpos : 0 < Real.exp (1000 * z ^ 2) := Real.exp_pos _
      rw [show (-1000 * z ^ 2 : ℝ) = -(1000 * z ^ 2) by ring, Real.exp_neg]
      calc |z| * (Real.exp (1000 * z ^ 2))⁻¹
          ≤ ((1 + 1000 * z ^ 2) / 40) * (Real.exp (1000 * z ^ 2))⁻¹ := by
            gcongr; linarith
        _ ≤ (Real.exp (1000 * z ^ 2) / 40) * (Real.exp (1000 * z ^ 2))⁻¹ := by gcongr
        _ = 1 / 40 := by field_simp
    have h12u : |1 - 2 * u| ≤ 1 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h10k : |(10000 : ℝ)| = 10000 := abs_of_pos (by norm_num)
    have habs_sub : |1 - 2 * u - 10000 * z| ≤ |1 - 2 * u| + 10000 * |z| := by
      calc |1 - 2 * u - 10000 * z| ≤ |1 - 2 * u| + |10000 * z| := abs_sub _ _
        _ = |1 - 2 * u| + 10000 * |z| := by rw [abs_mul, h10k]
    rw [abs_mul, Real.abs_exp]
    calc |1 - 2 * u - 10000 * z| * Real.exp (-1000 * z ^ 2)
        ≤ (|1 - 2 * u| + 10000 * |z|) * Real.exp (-1000 * z ^ 2) :=
          mul_le_mul_of_nonneg_right habs_sub (Real.exp_pos _).le
      _ = |1 - 2 * u| * Real.exp (-1000 * z ^ 2) + 10000 * (|z| * Real.exp (-1000 * z ^ 2)) := by
          ring
      _ ≤ 1 * 1 + 10000 * (1 / 40) := add_le_add
          (mul_le_mul h12u hexp_le (Real.exp_pos _).le zero_le_one)
          (mul_le_mul_of_nonneg_left hz_exp (by norm_num))
      _ = 251 := by norm_num
  have hIcc_lt : ∀ {x y : ℝ}, 0 ≤ x → x < y → y ≤ 1 →
      |ce216LogTerm y - ce216LogTerm x| ≤ 251 * |y - x| := by
    intro x y hx0 hxy hy1
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope ce216LogTerm
      (fun u ↦ (1 - 2 * u - 10000 * (5 * Real.log (u / (1 - u)) + Real.pi)) *
        Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2)) hxy
      ce216LogTerm_continuous.continuousOn
      (fun u hu ↦ hderiv u ⟨lt_of_le_of_lt hx0 hu.1, lt_of_lt_of_le hu.2 hy1⟩)
    have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt hx0 hc.1, lt_of_lt_of_le hc.2 hy1⟩
    have hyx : 0 < y - x := sub_pos.2 hxy
    have hdiv_eq : ce216LogTerm y - ce216LogTerm x =
        ((1 - 2 * c - 10000 * (5 * Real.log (c / (1 - c)) + Real.pi)) *
          Real.exp (-1000 * (5 * Real.log (c / (1 - c)) + Real.pi) ^ 2)) * (y - x) :=
      (div_eq_iff hyx.ne').1 hslope.symm
    rw [hdiv_eq, abs_mul]
    exact mul_le_mul_of_nonneg_right (hbound_deriv c hc01) (abs_nonneg _)
  have hIcc : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |ce216LogTerm x - ce216LogTerm y| ≤ 251 * |x - y| := by
    intro x hx y hy
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [abs_sub_comm (ce216LogTerm x), abs_sub_comm x y]
      exact hIcc_lt hx.1 hxy hy.2
    · simp
    · exact hIcc_lt hy.1 hyx hx.2
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hclamp_mem : ∀ x, clamp x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hclamp_eq : ∀ x, ce216LogTerm (clamp x) = ce216LogTerm x := by
    intro x
    rcases le_total x 0 with hx0 | hx0
    · have hc0 : clamp x = 0 := by
        dsimp [clamp]
        rw [min_eq_right (hx0.trans zero_le_one), max_eq_left hx0]
      rw [hc0]
      simp [ce216LogTerm, hx0]
    · rcases le_total 1 x with hx1 | hx1
      · have hc1 : clamp x = 1 := by
          dsimp [clamp]
          rw [min_eq_left hx1, max_eq_right zero_le_one]
        rw [hc1]
        have hnot : ¬ (0 < x ∧ x < 1) := fun h ↦ not_le_of_gt h.2 hx1
        simp [ce216LogTerm, hnot]
      · have hcx : clamp x = x := by
          dsimp [clamp]
          rw [min_eq_right hx1, max_eq_right hx0]
        rw [hcx]
  have hclamp_lip : ∀ x y : ℝ, |clamp x - clamp y| ≤ |x - y| := fun x y ↦ by
    have hmin : |min 1 x - min 1 y| ≤ |x - y| := by
      rcases le_total y 1 with hy | hy <;> rcases le_total x 1 with hx | hx
      · simp [min_eq_right hx, min_eq_right hy]
      · rw [min_eq_right hy, min_eq_left hx, abs_of_nonneg (sub_nonneg.2 hy),
          abs_of_nonneg (sub_nonneg.2 (hy.trans hx))]
        linarith
      · rw [min_eq_left hy, min_eq_right hx, abs_sub_comm x 1, abs_sub_comm x y,
          abs_of_nonneg (sub_nonneg.2 hx), abs_of_nonneg (sub_nonneg.2 (hx.trans hy))]
        linarith
      · simp [min_eq_left hx, min_eq_left hy]
    refine le_trans ?_ hmin
    dsimp [clamp]
    rcases le_total 0 (min 1 y) with hy | hy <;> rcases le_total 0 (min 1 x) with hx | hx
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hy, max_eq_left hx, abs_of_nonpos (sub_nonpos.2 hy),
        abs_of_nonpos (sub_nonpos.2 (hx.trans hy))]
      linarith
    · rw [max_eq_left hy, max_eq_right hx, abs_of_nonneg (sub_nonneg.2 hx),
        abs_of_nonneg (sub_nonneg.2 (hy.trans hx))]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, ← hclamp_eq x, ← hclamp_eq y]
  exact (hIcc (clamp x) (hclamp_mem x) (clamp y) (hclamp_mem y)).trans
    (mul_le_mul_of_nonneg_left (hclamp_lip x y) (by norm_num))

private noncomputable def ce216ReactionFun (u : ℝ) : ℝ :=
  let clampU := max 0 (min 1 u)
  clampU * (1 - clampU) * (43 / 125 + (22 / 125) * clampU - (12 / 125) * clampU ^ 2) -
    (4 / 1000) * ce216LogTerm u

private noncomputable def ce216HistFun : HistorySpace 0 → ℝ :=
  fun ψ ↦ ce216ReactionFun (ψ ⟨0, right_mem_Icc.2 (neg_nonpos.2 le_rfl)⟩)

private lemma ce216HistFun_conds :
    CondC1 (τ := 0) le_rfl 1 ce216HistFun ∧
    CondC2 2 (by norm_num) le_rfl 1 6 ce216HistFun ∧
    CondC3 2 (by norm_num) le_rfl 1 6 ce216HistFun := by
  let z₀ : Set.Icc (-(0 : ℝ)) 0 := ⟨0, right_mem_Icc.2 (neg_nonpos.2 le_rfl)⟩
  let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 x)
  have hcl_mem : ∀ x, clamp x ∈ Set.Icc (0 : ℝ) 1 := fun x ↦
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 x)⟩
  have hcl_lip : ∀ x y : ℝ, |clamp y - clamp x| ≤ |y - x| := fun x y ↦ by
    have hmin : |min 1 y - min 1 x| ≤ |y - x| := by
      rcases le_total x 1 with hx | hx <;> rcases le_total y 1 with hy | hy
      · simp [min_eq_right hx, min_eq_right hy]
      · rw [min_eq_right hx, min_eq_left hy, abs_of_nonneg (sub_nonneg.2 hx),
          abs_of_nonneg (sub_nonneg.2 (hx.trans hy))]
        linarith
      · rw [min_eq_left hx, min_eq_right hy, abs_sub_comm y 1, abs_sub_comm y x,
          abs_of_nonneg (sub_nonneg.2 hy), abs_of_nonneg (sub_nonneg.2 (hy.trans hx))]
        linarith
      · simp [min_eq_left hx, min_eq_left hy]
    refine le_trans ?_ hmin
    dsimp [clamp]
    rcases le_total 0 (min 1 x) with hx | hx <;> rcases le_total 0 (min 1 y) with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (sub_nonpos.2 hx),
        abs_of_nonpos (sub_nonpos.2 (hy.trans hx))]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (sub_nonneg.2 hy),
        abs_of_nonneg (sub_nonneg.2 (hx.trans hy))]
      linarith
    · simp [max_eq_left hx, max_eq_left hy]
  let P : ℝ → ℝ := fun x ↦ x * (1 - x) * (43 / 125 + (22 / 125) * x - (12 / 125) * x ^ 2)
  have hP_lip : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |P v - P u| ≤ 1 * |v - u| := by
    have hderiv : ∀ x, HasDerivAt P
        (43 / 125 - (42 / 125) * x - (102 / 125) * x ^ 2 + (48 / 125) * x ^ 3) x := fun x ↦ by
      have heq : ∀ y : ℝ, P y =
          (43 / 125) * id y - (21 / 125) * y ^ 2 - (34 / 125) * y ^ 3 + (12 / 125) * y ^ 4 :=
        fun y ↦ by simp only [P, id_eq]; ring
      have hd := ((((hasDerivAt_id x).const_mul (43 / 125)).sub
        ((hasDerivAt_pow 2 x).const_mul (21 / 125))).sub
        ((hasDerivAt_pow 3 x).const_mul (34 / 125))).add
        ((hasDerivAt_pow 4 x).const_mul (12 / 125))
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall heq)).congr_deriv
        (by norm_num; ring)
    have hgb : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖deriv P x‖ ≤ 1 := fun x hx ↦ by
      obtain ⟨hx0, hx1⟩ := hx
      have x2u : x ^ 2 ≤ 1 := by nlinarith
      have x3u : x ^ 3 ≤ 1 := by nlinarith
      have x2l : 0 ≤ x ^ 2 := sq_nonneg x
      have x3l : 0 ≤ x ^ 3 := pow_nonneg hx0 3
      rw [Real.norm_eq_abs, (hderiv x).deriv]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    intro u hu v hv
    simpa [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x _ ↦ (hderiv x).differentiableAt) hgb (convex_Icc (0 : ℝ) 1) hu hv
  have hlip_f : ∀ a b : HistorySpace 0, |ce216HistFun a - ce216HistFun b| ≤ 3 * |a z₀ - b z₀| := by
    intro a b
    have h1 : |P (clamp (a z₀)) - P (clamp (b z₀))| ≤ |a z₀ - b z₀| := by
      have h := hP_lip (clamp (b z₀)) (hcl_mem _) (clamp (a z₀)) (hcl_mem _)
      rw [one_mul] at h
      exact h.trans (hcl_lip _ _)
    have h2 : |ce216LogTerm (a z₀) - ce216LogTerm (b z₀)| ≤ 251 * |a z₀ - b z₀| := by
      simpa [Real.dist_eq] using ce216LogTerm_lipschitz.dist_le_mul (a z₀) (b z₀)
    have hsub : ce216HistFun a - ce216HistFun b =
        (P (clamp (a z₀)) - P (clamp (b z₀))) -
          (4 / 1000) * (ce216LogTerm (a z₀) - ce216LogTerm (b z₀)) := by
      dsimp [ce216HistFun, ce216ReactionFun, P, clamp]
      ring
    have h4k : |(4 / 1000 : ℝ)| = 4 / 1000 := abs_of_pos (by norm_num)
    rw [hsub]
    calc |(P (clamp (a z₀)) - P (clamp (b z₀))) -
            (4 / 1000) * (ce216LogTerm (a z₀) - ce216LogTerm (b z₀))|
        ≤ |P (clamp (a z₀)) - P (clamp (b z₀))| +
            |(4 / 1000) * (ce216LogTerm (a z₀) - ce216LogTerm (b z₀))| := abs_sub _ _
      _ = |P (clamp (a z₀)) - P (clamp (b z₀))| +
            (4 / 1000) * |ce216LogTerm (a z₀) - ce216LogTerm (b z₀)| := by
          rw [abs_mul, h4k]
      _ ≤ |a z₀ - b z₀| + (4 / 1000) * (251 * |a z₀ - b z₀|) :=
          add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))
      _ ≤ 3 * |a z₀ - b z₀| := by linarith [abs_nonneg (a z₀ - b z₀)]
  have hC1 : CondC1 (τ := 0) le_rfl 1 ce216HistFun := by
    refine ⟨zero_lt_one, ?_, ?_, ?_⟩
    · simp [ce216HistFun, ce216ReactionFun, ce216LogTerm]
    · simp [ce216HistFun, ce216ReactionFun, ce216LogTerm]
    · intro u hu0 hu1
      have hfu : ce216HistFun (ContinuousMap.const _ u) = ce216ReactionFun u := rfl
      rw [hfu]
      have hcu : max 0 (min 1 u) = u := by
        rw [min_eq_right hu1.le, max_eq_right hu0.le]
      dsimp only [ce216ReactionFun]
      rw [hcu]
      have hlog_le : ce216LogTerm u ≤ u * (1 - u) := by
        simp only [ce216LogTerm, hu0, hu1, and_self, ↓reduceIte]
        have hexp : Real.exp (-1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2) ≤ 1 := by
          have hpos : 0 ≤ 1000 * (5 * Real.log (u / (1 - u)) + Real.pi) ^ 2 := by positivity
          exact Real.exp_le_one_iff.2 (by linarith)
        exact mul_le_of_le_one_right (mul_pos hu0 (sub_pos.2 hu1)).le hexp
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      have hu2_le : u ^ 2 ≤ 1 := by nlinarith
      have hpoly : 43 / 125 ≤ 43 / 125 + (22 / 125) * u - (12 / 125) * u ^ 2 := by nlinarith
      have hprod_pos : 0 < u * (1 - u) := mul_pos hu0 (sub_pos.2 hu1)
      nlinarith
  have hc2 : (0 : ℝ) < 2 := by norm_num
  have hC2 : CondC2 2 hc2 le_rfl 1 6 ce216HistFun := by
    refine ⟨⟨3, by norm_num, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩, by norm_num, ?_⟩
    · rw [Real.dist_eq]
      refine (hlip_f ψ₁ ψ₂).trans ?_
      rw [← Real.dist_eq]
      exact mul_le_mul_of_nonneg_left
        ((ContinuousMap.dist_le (f := ψ₁) (g := ψ₂) dist_nonneg).1 le_rfl z₀) (by norm_num)
    · intro φ ψ hord
      let z₁ : Set.Icc (-(2 * (0 : ℝ))) 0 :=
        ⟨0, right_mem_Icc.2 (neg_nonpos.2 (mul_nonneg (by norm_num) le_rfl))⟩
      have hseg_eq : ∀ χ : HistorySpace (2 * (0 : ℝ)),
          scaledHistory 2 hc2 χ z₀ = χ z₁ := fun χ ↦ by
        rw [scaledHistory_apply]
        exact congrArg χ (Subtype.ext (by simp [z₁, z₀]))
      have hdiff := hlip_f (scaledHistory 2 hc2 φ) (scaledHistory 2 hc2 ψ)
      rw [hseg_eq φ, hseg_eq ψ] at hdiff
      have hsub := (abs_le.1 hdiff).1
      have hpos_sub : 0 ≤ φ z₁ - ψ z₁ := sub_nonneg.2 (hord z₁).2.1
      have habs_eq : |φ z₁ - ψ z₁| = φ z₁ - ψ z₁ := abs_of_nonneg hpos_sub
      rw [scaledReaction_apply, scaledReaction_apply]
      change 0 ≤ ce216HistFun (scaledHistory 2 hc2 φ) -
        ce216HistFun (scaledHistory 2 hc2 ψ) + 6 * (φ z₁ - ψ z₁)
      linarith
  exact ⟨hC1, hC2, condC3_of_condC1_condC2 hc2 le_rfl hC1 hC2⟩

private noncomputable def ce216Sol (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  let I₁ := ∫ s : ℝ in Set.Iic t, Real.exp s * Real.cos s * w s
  let I₂ := ∫ s : ℝ in Set.Iic t, Real.exp s * Real.sin s * w s
  let I₃ := ∫ s : ℝ in Set.Ioi t, Real.exp (-(3 / 2) * s) * w s
  (-(2 / 29) * Real.exp (-t) * Real.cos t - (5 / 29) * Real.exp (-t) * Real.sin t) * I₁ +
  (-(2 / 29) * Real.exp (-t) * Real.sin t + (5 / 29) * Real.exp (-t) * Real.cos t) * I₂ +
  (-(2 / 29) * Real.exp ((3 / 2) * t)) * I₃

private lemma ce216Sol_memBC3_and_eq {w : ℝ → ℝ} (hw_cont : Continuous w) {M : ℝ} (hM : 0 ≤ M)
    (hw_bdd : ∀ s : ℝ, |w s| ≤ M) :
    MemBC3_mu 0 (ce216Sol w) ∧
    (∀ t : ℝ, diffOp 2 1 6 (ce216Sol w) t = w t) ∧
    (∀ t : ℝ, ce216Sol w t = ∫ s : ℝ, greenKernel216 (t - s) * w s) ∧
    (∀ t : ℝ, Integrable (fun s : ℝ ↦ greenKernel216 (t - s) * w s)) := by
  let f₁ : ℝ → ℝ := fun s ↦ Real.exp s * Real.cos s * w s
  let f₂ : ℝ → ℝ := fun s ↦ Real.exp s * Real.sin s * w s
  let f₃ : ℝ → ℝ := fun s ↦ Real.exp (-(3 / 2) * s) * w s
  have hf₁_cont : Continuous f₁ :=
    ((Real.continuous_exp.mul Real.continuous_cos).mul hw_cont)
  have hf₂_cont : Continuous f₂ :=
    ((Real.continuous_exp.mul Real.continuous_sin).mul hw_cont)
  have hf₃_cont : Continuous f₃ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hw_cont)
  have hf₁_int : ∀ t : ℝ, IntegrableOn f₁ (Set.Iic t) := fun t ↦ by
    refine ((integrableOn_exp_mul_Iic one_pos t).const_mul M).mono'
      (hf₁_cont.continuousOn.aestronglyMeasurable measurableSet_Iic)
      ((ae_restrict_mem measurableSet_Iic).mono fun s _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, one_mul]
    calc Real.exp s * |Real.cos s| * |w s|
        ≤ Real.exp s * 1 * M := by gcongr <;> [exact Real.abs_cos_le_one s; exact hw_bdd s]
      _ = M * Real.exp s := by ring
  have hf₂_int : ∀ t : ℝ, IntegrableOn f₂ (Set.Iic t) := fun t ↦ by
    refine ((integrableOn_exp_mul_Iic one_pos t).const_mul M).mono'
      (hf₂_cont.continuousOn.aestronglyMeasurable measurableSet_Iic)
      ((ae_restrict_mem measurableSet_Iic).mono fun s _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, one_mul]
    calc Real.exp s * |Real.sin s| * |w s|
        ≤ Real.exp s * 1 * M := by gcongr <;> [exact Real.abs_sin_le_one s; exact hw_bdd s]
      _ = M * Real.exp s := by ring
  have hf₃_int : ∀ t : ℝ, IntegrableOn f₃ (Set.Ioi t) := fun t ↦ by
    refine ((integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) t).const_mul M).mono'
      (hf₃_cont.continuousOn.aestronglyMeasurable measurableSet_Ioi)
      ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    calc Real.exp (-(3 / 2) * s) * |w s|
        ≤ Real.exp (-(3 / 2) * s) * M := by gcongr; exact hw_bdd s
      _ = M * Real.exp (-(3 / 2) * s) := by ring
  let I₁ : ℝ → ℝ := fun t ↦ ∫ s in Set.Iic t, f₁ s
  let I₂ : ℝ → ℝ := fun t ↦ ∫ s in Set.Iic t, f₂ s
  let I₃ : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioi t, f₃ s
  have hdI₁ : ∀ t, HasDerivAt I₁ (f₁ t) t := fun t ↦ by
    have heq : I₁ = fun u ↦ (∫ s in Set.Iic (0 : ℝ), f₁ s) + ∫ s in (0 : ℝ)..u, f₁ s :=
      funext fun u ↦ by
        rw [← intervalIntegral.integral_Iic_sub_Iic (hf₁_int 0) (hf₁_int u), add_sub_cancel]
    rw [heq]
    convert (hasDerivAt_const t (∫ s in Set.Iic (0 : ℝ), f₁ s)).add
      (intervalIntegral.integral_hasDerivAt_right (hf₁_cont.intervalIntegrable 0 t)
        (hf₁_cont.stronglyMeasurableAtFilter _ _) hf₁_cont.continuousAt) using 1
    ring
  have hdI₂ : ∀ t, HasDerivAt I₂ (f₂ t) t := fun t ↦ by
    have heq : I₂ = fun u ↦ (∫ s in Set.Iic (0 : ℝ), f₂ s) + ∫ s in (0 : ℝ)..u, f₂ s :=
      funext fun u ↦ by
        rw [← intervalIntegral.integral_Iic_sub_Iic (hf₂_int 0) (hf₂_int u), add_sub_cancel]
    rw [heq]
    convert (hasDerivAt_const t (∫ s in Set.Iic (0 : ℝ), f₂ s)).add
      (intervalIntegral.integral_hasDerivAt_right (hf₂_cont.intervalIntegrable 0 t)
        (hf₂_cont.stronglyMeasurableAtFilter _ _) hf₂_cont.continuousAt) using 1
    ring
  have hdI₃ : ∀ t, HasDerivAt I₃ (-f₃ t) t := fun t ↦ by
    have heq : I₃ = fun u ↦ (∫ s in Set.Ioi (0 : ℝ), f₃ s) - ∫ s in (0 : ℝ)..u, f₃ s :=
      funext fun u ↦ by
        rw [← intervalIntegral.integral_Ioi_sub_Ioi' (hf₃_int 0) (hf₃_int u), sub_sub_cancel]
    rw [heq]
    convert (hasDerivAt_const t (∫ s in Set.Ioi (0 : ℝ), f₃ s)).sub
      (intervalIntegral.integral_hasDerivAt_right (hf₃_cont.intervalIntegrable 0 t)
        (hf₃_cont.stronglyMeasurableAtFilter _ _) hf₃_cont.continuousAt) using 1
    ring
  let c₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (-(2 / 29) * Real.cos t + -(5 / 29) * Real.sin t)
  let c₂ : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((5 / 29) * Real.cos t + -(2 / 29) * Real.sin t)
  let c₃ : ℝ → ℝ := fun t ↦ -(2 / 29) * Real.exp ((3 / 2) * t)
  let d₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (-(3 / 29) * Real.cos t + (7 / 29) * Real.sin t)
  let d₂ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (-(7 / 29) * Real.cos t + -(3 / 29) * Real.sin t)
  let d₃ : ℝ → ℝ := fun t ↦ -(3 / 29) * Real.exp ((3 / 2) * t)
  let e₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((10 / 29) * Real.cos t + -(4 / 29) * Real.sin t)
  let e₂ : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((4 / 29) * Real.cos t + (10 / 29) * Real.sin t)
  let e₃ : ℝ → ℝ := fun t ↦ -(9 / 58) * Real.exp ((3 / 2) * t)
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (-(14 / 29) * Real.cos t + -(6 / 29) * Real.sin t)
  let g₂ : ℝ → ℝ := fun t ↦ Real.exp (-t) * ((6 / 29) * Real.cos t + -(14 / 29) * Real.sin t)
  let g₃ : ℝ → ℝ := fun t ↦ -(27 / 116) * Real.exp ((3 / 2) * t)
  have hd_trig : ∀ (a b t : ℝ),
      HasDerivAt (fun x : ℝ ↦ Real.exp (-x) * (a * Real.cos x + b * Real.sin x))
        (Real.exp (-t) * ((b - a) * Real.cos t + (-a - b) * Real.sin t)) t := by
    intro a b t
    have h := (hasDerivAt_neg t).exp.mul
      (((Real.hasDerivAt_cos t).const_mul a).add ((Real.hasDerivAt_sin t).const_mul b))
    refine h.congr_deriv ?_
    simp only [Pi.add_apply]
    ring
  have hdc₁ : ∀ t, HasDerivAt c₁ (d₁ t) t := fun t ↦
    (hd_trig (-(2 / 29)) (-(5 / 29)) t).congr_deriv (by dsimp [d₁]; ring)
  have hdc₂ : ∀ t, HasDerivAt c₂ (d₂ t) t := fun t ↦
    (hd_trig (5 / 29) (-(2 / 29)) t).congr_deriv (by dsimp [d₂]; ring)
  have hdc₃ : ∀ t, HasDerivAt c₃ (d₃ t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (3 / 2)).exp.const_mul (-(2 / 29))).congr_deriv
      (by dsimp [d₃]; ring)
  have hdd₁ : ∀ t, HasDerivAt d₁ (e₁ t) t := fun t ↦
    (hd_trig (-(3 / 29)) (7 / 29) t).congr_deriv (by dsimp [e₁]; ring)
  have hdd₂ : ∀ t, HasDerivAt d₂ (e₂ t) t := fun t ↦
    (hd_trig (-(7 / 29)) (-(3 / 29)) t).congr_deriv (by dsimp [e₂]; ring)
  have hdd₃ : ∀ t, HasDerivAt d₃ (e₃ t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (3 / 2)).exp.const_mul (-(3 / 29))).congr_deriv
      (by dsimp [e₃]; ring)
  have hde₁ : ∀ t, HasDerivAt e₁ (g₁ t) t := fun t ↦
    (hd_trig (10 / 29) (-(4 / 29)) t).congr_deriv (by dsimp [g₁]; ring)
  have hde₂ : ∀ t, HasDerivAt e₂ (g₂ t) t := fun t ↦
    (hd_trig (4 / 29) (10 / 29) t).congr_deriv (by dsimp [g₂]; ring)
  have hde₃ : ∀ t, HasDerivAt e₃ (g₃ t) t := fun t ↦
    (((hasDerivAt_id t).const_mul (3 / 2)).exp.const_mul (-(9 / 58))).congr_deriv
      (by dsimp [g₃]; ring)
  let u₁ : ℝ → ℝ := fun t ↦ d₁ t * I₁ t + d₂ t * I₂ t + d₃ t * I₃ t
  let u₂ : ℝ → ℝ := fun t ↦ e₁ t * I₁ t + e₂ t * I₂ t + e₃ t * I₃ t
  let u₃ : ℝ → ℝ := fun t ↦ g₁ t * I₁ t + g₂ t * I₂ t + g₃ t * I₃ t + (1 / 2) * w t
  have hsol_fn : ce216Sol w = fun t ↦ c₁ t * I₁ t + c₂ t * I₂ t + c₃ t * I₃ t :=
    funext fun t ↦ by dsimp [ce216Sol, c₁, c₂, c₃, I₁, I₂, I₃]; ring
  have hdu0 : ∀ t, HasDerivAt (ce216Sol w) (u₁ t) t := fun t ↦ by
    rw [hsol_fn]
    have h := (((hdc₁ t).mul (hdI₁ t)).add ((hdc₂ t).mul (hdI₂ t))).add ((hdc₃ t).mul (hdI₃ t))
    refine h.congr_deriv ?_
    have hexp1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    dsimp [u₁, c₁, c₂, c₃, f₁, f₂, f₃]
    calc d₁ t * I₁ t +
          Real.exp (-t) * (-(2 / 29) * Real.cos t + -(5 / 29) * Real.sin t) *
            (Real.exp t * Real.cos t * w t) +
          (d₂ t * I₂ t +
            Real.exp (-t) * ((5 / 29) * Real.cos t + -(2 / 29) * Real.sin t) *
              (Real.exp t * Real.sin t * w t)) +
          (d₃ t * I₃ t + -(2 / 29) * Real.exp ((3 / 2) * t) * -(Real.exp (-(3 / 2) * t) * w t))
        = d₁ t * I₁ t + d₂ t * I₂ t + d₃ t * I₃ t -
            (2 / 29) * w t * (Real.exp (-t) * Real.exp t) * (Real.cos t ^ 2 + Real.sin t ^ 2) +
            (2 / 29) * w t * (Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t)) := by ring
      _ = d₁ t * I₁ t + d₂ t * I₂ t + d₃ t * I₃ t := by rw [hexp1, hexp2, htrig]; ring
  have hdu0_eq : deriv (ce216Sol w) = u₁ := funext fun t ↦ (hdu0 t).deriv
  have hdu1 : ∀ t, HasDerivAt u₁ (u₂ t) t := fun t ↦ by
    have h := (((hdd₁ t).mul (hdI₁ t)).add ((hdd₂ t).mul (hdI₂ t))).add ((hdd₃ t).mul (hdI₃ t))
    refine h.congr_deriv ?_
    have hexp1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    dsimp [u₂, d₁, d₂, d₃, f₁, f₂, f₃]
    calc e₁ t * I₁ t +
          Real.exp (-t) * (-(3 / 29) * Real.cos t + (7 / 29) * Real.sin t) *
            (Real.exp t * Real.cos t * w t) +
          (e₂ t * I₂ t +
            Real.exp (-t) * (-(7 / 29) * Real.cos t + -(3 / 29) * Real.sin t) *
              (Real.exp t * Real.sin t * w t)) +
          (e₃ t * I₃ t + -(3 / 29) * Real.exp ((3 / 2) * t) * -(Real.exp (-(3 / 2) * t) * w t))
        = e₁ t * I₁ t + e₂ t * I₂ t + e₃ t * I₃ t -
            (3 / 29) * w t * (Real.exp (-t) * Real.exp t) * (Real.cos t ^ 2 + Real.sin t ^ 2) +
            (3 / 29) * w t * (Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t)) := by ring
      _ = e₁ t * I₁ t + e₂ t * I₂ t + e₃ t * I₃ t := by rw [hexp1, hexp2, htrig]; ring
  have hdu2_eq : iteratedDeriv 2 (ce216Sol w) = u₂ :=
    funext fun t ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, hdu0_eq, (hdu1 t).deriv]
  have hdu2 : ∀ t, HasDerivAt u₂ (u₃ t) t := fun t ↦ by
    have h := (((hde₁ t).mul (hdI₁ t)).add ((hde₂ t).mul (hdI₂ t))).add ((hde₃ t).mul (hdI₃ t))
    refine h.congr_deriv ?_
    have hexp1 : Real.exp (-t) * Real.exp t = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hexp2 : Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have htrig : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := Real.cos_sq_add_sin_sq t
    dsimp [u₃, e₁, e₂, e₃, f₁, f₂, f₃]
    calc g₁ t * I₁ t +
          Real.exp (-t) * ((10 / 29) * Real.cos t + -(4 / 29) * Real.sin t) *
            (Real.exp t * Real.cos t * w t) +
          (g₂ t * I₂ t +
            Real.exp (-t) * ((4 / 29) * Real.cos t + (10 / 29) * Real.sin t) *
              (Real.exp t * Real.sin t * w t)) +
          (g₃ t * I₃ t + -(9 / 58) * Real.exp ((3 / 2) * t) * -(Real.exp (-(3 / 2) * t) * w t))
        = g₁ t * I₁ t + g₂ t * I₂ t + g₃ t * I₃ t +
            (10 / 29) * w t * (Real.exp (-t) * Real.exp t) * (Real.cos t ^ 2 + Real.sin t ^ 2) +
            (9 / 58) * w t * (Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t)) := by ring
      _ = g₁ t * I₁ t + g₂ t * I₂ t + g₃ t * I₃ t + (1 / 2) * w t := by
          rw [hexp1, hexp2, htrig]; ring
  have hdu3_eq : iteratedDeriv 3 (ce216Sol w) = u₃ :=
    funext fun t ↦ by rw [iteratedDeriv_succ, hdu2_eq, (hdu2 t).deriv]
  have hI₁_cont : Continuous I₁ := continuous_iff_continuousAt.2 fun t ↦ (hdI₁ t).continuousAt
  have hI₂_cont : Continuous I₂ := continuous_iff_continuousAt.2 fun t ↦ (hdI₂ t).continuousAt
  have hI₃_cont : Continuous I₃ := continuous_iff_continuousAt.2 fun t ↦ (hdI₃ t).continuousAt
  have hcont3 : Continuous (iteratedDeriv 3 (ce216Sol w)) := by
    rw [hdu3_eq]
    dsimp [u₃, g₁, g₂, g₃]
    fun_prop
  have hcd2 : ContDiff ℝ (1 : ℕ) (iteratedDeriv 2 (ce216Sol w)) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ ?_, ?_⟩
    · rw [hdu2_eq]; exact (hdu2 t).differentiableAt
    · have h : deriv (iteratedDeriv 2 (ce216Sol w)) = iteratedDeriv 3 (ce216Sol w) := by
        conv_rhs => rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
      rw [h]; exact hcont3
  have hcd1 : ContDiff ℝ (2 : ℕ) (deriv (ce216Sol w)) := by
    refine (contDiff_succ_iff_deriv (n := (1 : ℕ))).2
      ⟨fun t ↦ ?_, fun hω ↦ absurd hω (by decide), ?_⟩
    · rw [hdu0_eq]; exact (hdu1 t).differentiableAt
    · have h : deriv (deriv (ce216Sol w)) = iteratedDeriv 2 (ce216Sol w) := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [h]; exact hcd2
  have hcd3 : ContDiff ℝ 3 (ce216Sol w) :=
    (contDiff_succ_iff_deriv (n := (2 : ℕ))).2
      ⟨fun t ↦ (hdu0 t).differentiableAt, fun hω ↦ absurd hω (by decide), hcd1⟩
  have hbI_trig : ∀ (trig : ℝ → ℝ), (∀ s, |trig s| ≤ 1) →
      ∀ t : ℝ, Real.exp (-t) * |∫ s in Set.Iic t, Real.exp s * trig s * w s| ≤ M := by
    intro trig htrig t
    have hle : |∫ s in Set.Iic t, Real.exp s * trig s * w s| ≤
        ∫ s in Set.Iic t, M * Real.exp (1 * s) := by
      calc |∫ s in Set.Iic t, Real.exp s * trig s * w s|
          ≤ ∫ s in Set.Iic t, ‖Real.exp s * trig s * w s‖ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun s ↦ Real.exp s * trig s * w s)
        _ ≤ ∫ s in Set.Iic t, M * Real.exp (1 * s) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrableOn_exp_mul_Iic one_pos t).const_mul M)
              ((ae_restrict_mem measurableSet_Iic).mono fun s _ ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.abs_exp, one_mul]
            calc Real.exp s * |trig s| * |w s|
                ≤ Real.exp s * 1 * M := by gcongr <;> [exact htrig s; exact hw_bdd s]
              _ = M * Real.exp s := by ring
    rw [integral_const_mul, integral_exp_mul_Iic one_pos t, div_one, one_mul] at hle
    have hprod : Real.exp (-t) * (M * Real.exp t) = M := by
      rw [mul_comm M, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    calc Real.exp (-t) * |∫ s in Set.Iic t, Real.exp s * trig s * w s|
        ≤ Real.exp (-t) * (M * Real.exp t) := by gcongr
      _ = M := hprod
  have hbI₁ : ∀ t : ℝ, Real.exp (-t) * |I₁ t| ≤ M :=
    hbI_trig Real.cos Real.abs_cos_le_one
  have hbI₂ : ∀ t : ℝ, Real.exp (-t) * |I₂ t| ≤ M :=
    hbI_trig Real.sin Real.abs_sin_le_one
  have hbI₃ : ∀ t : ℝ, Real.exp ((3 / 2) * t) * |I₃ t| ≤ (2 / 3) * M := fun t ↦ by
    have hle : |I₃ t| ≤ ∫ s in Set.Ioi t, M * Real.exp (-(3 / 2) * s) := by
      calc |∫ s in Set.Ioi t, f₃ s|
          ≤ ∫ s in Set.Ioi t, ‖f₃ s‖ := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f₃
        _ ≤ ∫ s in Set.Ioi t, M * Real.exp (-(3 / 2) * s) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              ((integrableOn_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) t).const_mul M)
              ((ae_restrict_mem measurableSet_Ioi).mono fun s _ ↦ ?_)
            dsimp only
            rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
            calc Real.exp (-(3 / 2) * s) * |w s|
                ≤ Real.exp (-(3 / 2) * s) * M := by gcongr; exact hw_bdd s
              _ = M * Real.exp (-(3 / 2) * s) := by ring
    have hle2 : Real.exp ((3 / 2) * t) * |I₃ t| ≤
        Real.exp ((3 / 2) * t) * ∫ s in Set.Ioi t, M * Real.exp (-(3 / 2) * s) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(3 / 2 : ℝ) < 0) t] at hle2
    have hexp : Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have heq : Real.exp ((3 / 2) * t) * (M * (-Real.exp (-(3 / 2) * t) / -(3 / 2))) =
        (2 / 3) * M := by
      calc Real.exp ((3 / 2) * t) * (M * (-Real.exp (-(3 / 2) * t) / -(3 / 2)))
          = (2 / 3) * M * (Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * t)) := by ring
        _ = (2 / 3) * M := by rw [hexp, mul_one]
    linarith
  have hcombo_bdd : ∀ (a₁ b₁ a₂ b₂ a₃ : ℝ),
      ∃ C : ℝ, ∀ t : ℝ,
        |(Real.exp (-t) * (a₁ * Real.cos t + b₁ * Real.sin t)) * I₁ t +
         (Real.exp (-t) * (a₂ * Real.cos t + b₂ * Real.sin t)) * I₂ t +
         (a₃ * Real.exp ((3 / 2) * t)) * I₃ t| ≤ C := by
    intro a₁ b₁ a₂ b₂ a₃
    refine ⟨(|a₁| + |b₁| + |a₂| + |b₂| + |a₃|) * M, fun t ↦ ?_⟩
    have h1 : |(Real.exp (-t) * (a₁ * Real.cos t + b₁ * Real.sin t)) * I₁ t| ≤
        (|a₁| + |b₁|) * M := by
      rw [show (Real.exp (-t) * (a₁ * Real.cos t + b₁ * Real.sin t)) * I₁ t =
          (a₁ * Real.cos t + b₁ * Real.sin t) * (Real.exp (-t) * I₁ t) by ring, abs_mul]
      have htr : |a₁ * Real.cos t + b₁ * Real.sin t| ≤ |a₁| + |b₁| := by
        calc |a₁ * Real.cos t + b₁ * Real.sin t|
            ≤ |a₁ * Real.cos t| + |b₁ * Real.sin t| := abs_add_le _ _
          _ = |a₁| * |Real.cos t| + |b₁| * |Real.sin t| := by rw [abs_mul, abs_mul]
          _ ≤ |a₁| * 1 + |b₁| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg a₁))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg b₁))
          _ = |a₁| + |b₁| := by ring
      have hex : |Real.exp (-t) * I₁ t| ≤ M := by
        rw [abs_mul, Real.abs_exp]; exact hbI₁ t
      exact mul_le_mul htr hex (abs_nonneg _) (by positivity)
    have h2 : |(Real.exp (-t) * (a₂ * Real.cos t + b₂ * Real.sin t)) * I₂ t| ≤
        (|a₂| + |b₂|) * M := by
      rw [show (Real.exp (-t) * (a₂ * Real.cos t + b₂ * Real.sin t)) * I₂ t =
          (a₂ * Real.cos t + b₂ * Real.sin t) * (Real.exp (-t) * I₂ t) by ring, abs_mul]
      have htr : |a₂ * Real.cos t + b₂ * Real.sin t| ≤ |a₂| + |b₂| := by
        calc |a₂ * Real.cos t + b₂ * Real.sin t|
            ≤ |a₂ * Real.cos t| + |b₂ * Real.sin t| := abs_add_le _ _
          _ = |a₂| * |Real.cos t| + |b₂| * |Real.sin t| := by rw [abs_mul, abs_mul]
          _ ≤ |a₂| * 1 + |b₂| * 1 := add_le_add
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg a₂))
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg b₂))
          _ = |a₂| + |b₂| := by ring
      have hex : |Real.exp (-t) * I₂ t| ≤ M := by
        rw [abs_mul, Real.abs_exp]; exact hbI₂ t
      exact mul_le_mul htr hex (abs_nonneg _) (by positivity)
    have h3 : |(a₃ * Real.exp ((3 / 2) * t)) * I₃ t| ≤ |a₃| * M := by
      rw [show (a₃ * Real.exp ((3 / 2) * t)) * I₃ t =
          a₃ * (Real.exp ((3 / 2) * t) * I₃ t) by ring, abs_mul]
      have hex : |Real.exp ((3 / 2) * t) * I₃ t| ≤ M := by
        rw [abs_mul, Real.abs_exp]; linarith [hbI₃ t]
      exact mul_le_mul_of_nonneg_left hex (abs_nonneg a₃)
    calc |(Real.exp (-t) * (a₁ * Real.cos t + b₁ * Real.sin t)) * I₁ t +
            (Real.exp (-t) * (a₂ * Real.cos t + b₂ * Real.sin t)) * I₂ t +
            (a₃ * Real.exp ((3 / 2) * t)) * I₃ t|
        ≤ |(Real.exp (-t) * (a₁ * Real.cos t + b₁ * Real.sin t)) * I₁ t +
            (Real.exp (-t) * (a₂ * Real.cos t + b₂ * Real.sin t)) * I₂ t| +
          |(a₃ * Real.exp ((3 / 2) * t)) * I₃ t| := abs_add_le _ _
      _ ≤ |(Real.exp (-t) * (a₁ * Real.cos t + b₁ * Real.sin t)) * I₁ t| +
          |(Real.exp (-t) * (a₂ * Real.cos t + b₂ * Real.sin t)) * I₂ t| +
          |(a₃ * Real.exp ((3 / 2) * t)) * I₃ t| := by gcongr; exact abs_add_le _ _
      _ ≤ (|a₁| + |b₁|) * M + (|a₂| + |b₂|) * M + |a₃| * M := add_le_add (add_le_add h1 h2) h3
      _ = (|a₁| + |b₁| + |a₂| + |b₂| + |a₃|) * M := by ring
  have hmem0 : Dynamics.MemExpWeighted 0 (ce216Sol w) := by
    obtain ⟨C, hC⟩ := hcombo_bdd (-(2 / 29)) (-(5 / 29)) (5 / 29) (-(2 / 29)) (-(2 / 29))
    refine ⟨hcd3.continuous, C, fun t ↦ ?_⟩
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
    have hct := hC t
    dsimp [ce216Sol, I₁, I₂, I₃, f₁, f₂, f₃] at hct ⊢
    convert hct using 2
    ring
  have hmem1 : Dynamics.MemExpWeighted 0 (deriv (ce216Sol w)) := by
    obtain ⟨C, hC⟩ := hcombo_bdd (-(3 / 29)) (7 / 29) (-(7 / 29)) (-(3 / 29)) (-(3 / 29))
    refine ⟨(hcd3.continuous_iteratedDeriv 1 (by norm_num)).congr
      (fun t ↦ congrFun (iteratedDeriv_one (f := ce216Sol w)) t), C, fun t ↦ ?_⟩
    rw [hdu0_eq]
    simpa [u₁, d₁, d₂, d₃] using hC t
  have hmem2 : Dynamics.MemExpWeighted 0 (iteratedDeriv 2 (ce216Sol w)) := by
    obtain ⟨C, hC⟩ := hcombo_bdd (10 / 29) (-(4 / 29)) (4 / 29) (10 / 29) (-(9 / 58))
    refine ⟨hcd3.continuous_iteratedDeriv 2 (by norm_num), C, fun t ↦ ?_⟩
    rw [hdu2_eq]
    simpa [u₂, e₁, e₂, e₃] using hC t
  have hmem3 : Dynamics.MemExpWeighted 0 (iteratedDeriv 3 (ce216Sol w)) := by
    obtain ⟨C, hC⟩ := hcombo_bdd (-(14 / 29)) (-(6 / 29)) (6 / 29) (-(14 / 29)) (-(27 / 116))
    refine ⟨hcont3, C + (1 / 2) * M, fun t ↦ ?_⟩
    rw [hdu3_eq]
    simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
    calc |g₁ t * I₁ t + g₂ t * I₂ t + g₃ t * I₃ t + (1 / 2) * w t|
        ≤ |g₁ t * I₁ t + g₂ t * I₂ t + g₃ t * I₃ t| + |(1 / 2) * w t| := abs_add_le _ _
      _ ≤ C + (1 / 2) * M := by
          refine add_le_add (by simpa [g₁, g₂, g₃] using hC t) ?_
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          exact mul_le_mul_of_nonneg_left (hw_bdd t) (by norm_num)
  have hleft_int : ∀ t : ℝ, IntegrableOn (fun s ↦ greenKernel216 (t - s) * w s) (Set.Iic t) :=
    fun t ↦ by
      refine IntegrableOn.congr_fun
        (((hf₁_int t).const_mul (c₁ t)).add ((hf₂_int t).const_mul (c₂ t)))
        (fun s hs ↦ ?_) measurableSet_Iic
      have hts : 0 ≤ t - s := sub_nonneg.2 (Set.mem_Iic.1 hs)
      simp only [greenKernel216, not_lt.2 hts, ↓reduceIte, Pi.add_apply]
      have hexp : Real.exp (-(t - s)) = Real.exp (-t) * Real.exp s := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp, Real.cos_sub, Real.sin_sub]
      dsimp [c₁, c₂, f₁, f₂]
      ring
  have hright_int : ∀ t : ℝ, IntegrableOn (fun s ↦ greenKernel216 (t - s) * w s) (Set.Ioi t) :=
    fun t ↦ by
      refine IntegrableOn.congr_fun ((hf₃_int t).const_mul (c₃ t)) (fun s hs ↦ ?_) measurableSet_Ioi
      have hts : t - s < 0 := sub_neg.2 (Set.mem_Ioi.1 hs)
      simp only [greenKernel216, hts, ↓reduceIte]
      have hexp : Real.exp ((3 / 2) * (t - s)) =
          Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * s) := by
        rw [← Real.exp_add]; ring_nf
      rw [hexp]
      dsimp [c₃, f₃]
      ring
  refine ⟨⟨hcd3, hmem0, hmem1, hmem2, hmem3⟩, fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [diffOp_apply, hdu0_eq, hdu2_eq, hdu3_eq]
    dsimp [u₃, u₂, u₁, ce216Sol, g₁, g₂, g₃, e₁, e₂, e₃, d₁, d₂, d₃, I₁, I₂, I₃]
    ring
  · rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
      setIntegral_union (@Iic_disjoint_Ioi ℝ _ t t le_rfl) measurableSet_Ioi
        (hleft_int t) (hright_int t)]
    have hL : (∫ s in Set.Iic t, greenKernel216 (t - s) * w s) = c₁ t * I₁ t + c₂ t * I₂ t := by
      have heq : (∫ s in Set.Iic t, greenKernel216 (t - s) * w s) =
          ∫ s in Set.Iic t, c₁ t * f₁ s + c₂ t * f₂ s := by
        refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
        have hts : 0 ≤ t - s := sub_nonneg.2 (Set.mem_Iic.1 hs)
        simp only [greenKernel216, not_lt.2 hts, ↓reduceIte]
        have hexp : Real.exp (-(t - s)) = Real.exp (-t) * Real.exp s := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp, Real.cos_sub, Real.sin_sub]
        dsimp [c₁, c₂, f₁, f₂]
        ring
      rw [heq, integral_add ((hf₁_int t).const_mul (c₁ t)) ((hf₂_int t).const_mul (c₂ t)),
        integral_const_mul, integral_const_mul]
    have hR : (∫ s in Set.Ioi t, greenKernel216 (t - s) * w s) = c₃ t * I₃ t := by
      have heq : (∫ s in Set.Ioi t, greenKernel216 (t - s) * w s) =
          ∫ s in Set.Ioi t, c₃ t * f₃ s := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hts : t - s < 0 := sub_neg.2 (Set.mem_Ioi.1 hs)
        simp only [greenKernel216, hts, ↓reduceIte]
        have hexp : Real.exp ((3 / 2) * (t - s)) =
            Real.exp ((3 / 2) * t) * Real.exp (-(3 / 2) * s) := by
          rw [← Real.exp_add]; ring_nf
        rw [hexp]
        dsimp [c₃, f₃]
        ring
      rw [heq, integral_const_mul]
    rw [hL, hR]
    dsimp [ce216Sol, c₁, c₂, c₃, I₁, I₂, I₃]
    ring
  · rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
    exact (hleft_int t).union (hright_int t)

/-- Even when `(C1)`–`(C3)` hold and `0 < c, D, β`, Lemma 3.5 fails if
`-G` is not nonnegative: for `(c, D, β) = (2, 1, 6)` (whose characteristic polynomial has real root
`3 / 2` and complex roots `-1 ± I`), there exist `(C1)`–`(C3)` reaction `f` and an upper solution
`ϕ ∈ BC^3(ℝ, [0, 1])` with `ϕ(0) < F(ϕ)(0)`. -/
theorem erratum_upperSolution_without_green_sign :
    ∃ (τ K : ℝ) (hτ : 0 ≤ τ), 0 < K ∧
      ∃ f : HistorySpace τ → ℝ,
        CondC1 hτ K f ∧
        CondC2 2 (by norm_num) hτ K 6 f ∧
        ∃ (hC3 : CondC3 2 (by norm_num) hτ K 6 f)
          (ϕ : ℝ → ℝ) (hmem : MemBCk 3 ϕ) (hbound : ∀ t : ℝ, 0 ≤ ϕ t ∧ ϕ t ≤ K),
          IsUpperSolution 2 1 (by norm_num) hτ f ϕ ∧
          ϕ 0 < F_op 2 1 6 (by norm_num) zero_lt_one (by norm_num) hτ K f hC3
            ϕ hmem.1.continuous hbound 0 := by
  obtain ⟨hC1, hC2, hC3⟩ := ce216HistFun_conds
  obtain ⟨hmem, hd1, hd2, hd3⟩ := memBCk_three_sig5
  have hbound : ∀ t : ℝ, 0 ≤ sig5 t ∧ sig5 t ≤ 1 := fun t ↦ sig5_mem_Icc t
  let w : ℝ → ℝ := fun t ↦ (4 / 1000) * sig5 t * (1 - sig5 t) * Real.exp (-1000 * (t + Real.pi) ^ 2)
  have hw_cont : Continuous w := by
    dsimp [w]
    exact (((continuous_const.mul sig5_continuous).mul (continuous_const.sub sig5_continuous)).mul
      (Real.continuous_exp.comp
        (continuous_const.mul ((continuous_id.add continuous_const).pow 2))))
  have hw_nonneg : ∀ s : ℝ, 0 ≤ w s := fun s ↦ by
    have h1 := (sig5_pos s).le
    have h2 : 0 ≤ 1 - sig5 s := sub_nonneg.2 (sig5_lt_one s).le
    positivity
  have hw_bdd : ∀ s : ℝ, |w s| ≤ 1 := fun s ↦ by
    rw [abs_of_nonneg (hw_nonneg s)]
    dsimp [w]
    have h1 : sig5 s ≤ 1 := (sig5_lt_one s).le
    have h2 : 1 - sig5 s ≤ 1 := by linarith [sig5_pos s]
    have hexp : Real.exp (-1000 * (s + Real.pi) ^ 2) ≤ 1 := by
      have hpos : 0 ≤ 1000 * (s + Real.pi) ^ 2 := by positivity
      exact Real.exp_le_one_iff.2 (by linarith)
    have hp1 : 0 ≤ sig5 s := (sig5_pos s).le
    have hp2 : 0 ≤ 1 - sig5 s := sub_nonneg.2 h1
    have hprod1 : sig5 s * (1 - sig5 s) ≤ 1 := by nlinarith
    have hprod2 : (4 / 1000 : ℝ) * sig5 s * (1 - sig5 s) ≤ 1 := by linarith
    have hexp0 : 0 ≤ Real.exp (-1000 * (s + Real.pi) ^ 2) := (Real.exp_pos _).le
    nlinarith
  have hode : ∀ t : ℝ,
      2 * iteratedDeriv 3 sig5 t + 1 * iteratedDeriv 2 sig5 t - 2 * deriv sig5 t +
        scaledReaction 2 (by norm_num) le_rfl ce216HistFun
          (historySegment (2 * 0) (mul_nonneg (by norm_num) le_rfl) sig5 hmem.1.continuous t) =
        -w t := by
    intro t
    rw [scaledReaction_apply]
    change 2 * iteratedDeriv 3 sig5 t + 1 * iteratedDeriv 2 sig5 t - 2 * deriv sig5 t +
        ce216ReactionFun (sig5 (t + 2 * 0)) = -w t
    rw [mul_zero, add_zero]
    have hcl : max 0 (min 1 (sig5 t)) = sig5 t := by
      rw [min_eq_right (sig5_lt_one t).le, max_eq_right (sig5_pos t).le]
    dsimp only [ce216ReactionFun]
    rw [hcl, ce216LogTerm_at_sig5 t, hd1 t, hd2 t, hd3 t]
    dsimp [w]
    ring
  have hup : IsUpperSolution 2 1 (by norm_num) le_rfl ce216HistFun sig5 :=
    ⟨hmem, fun t ↦ by linarith [hode t, hw_nonneg t]⟩
  obtain ⟨hw_sol_mem, hw_sol_ode, hw_sol_int, hint_all⟩ :=
    ce216Sol_memBC3_and_eq hw_cont zero_le_one hw_bdd
  let ϕ_bc : BC3_mu 0 := ⟨sig5, memBCk_three_memBC3_mu le_rfl hmem⟩
  let w_bc : BC3_mu 0 := ⟨ce216Sol w, hw_sol_mem⟩
  let Hϕ : B_mu 0 := ⟨H_op 2 6 (by norm_num) le_rfl ce216HistFun sig5 hmem.1.continuous,
    by
      have hcont : Continuous
          (H_op 2 6 (by norm_num) le_rfl ce216HistFun sig5 hmem.1.continuous) := by
        have heq : H_op 2 6 (by norm_num) le_rfl ce216HistFun sig5 hmem.1.continuous =
            fun t ↦ -(2 * iteratedDeriv 3 sig5 t + 1 * iteratedDeriv 2 sig5 t -
              2 * deriv sig5 t - 6 * sig5 t) - w t := funext fun t ↦ by
          rw [H_op_apply]
          linarith [hode t]
        rw [heq]
        exact ((hmem.1.continuous_iteratedDeriv 3 le_rfl |>.const_mul 2).add
          (hmem.1.continuous_iteratedDeriv 2 (by norm_num) |>.const_mul 1) |>.sub
          ((hmem.1.continuous_deriv (by norm_num)).const_mul 2) |>.sub
          (hmem.1.continuous.const_mul 6)).neg.sub hw_cont
      exact hcont,
    by
      refine ⟨100, fun t ↦ ?_⟩
      simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, Real.norm_eq_abs]
      have heq : H_op 2 6 (by norm_num) le_rfl ce216HistFun sig5 hmem.1.continuous t =
          -(2 * iteratedDeriv 3 sig5 t + 1 * iteratedDeriv 2 sig5 t -
            2 * deriv sig5 t - 6 * sig5 t) - w t := by
        rw [H_op_apply]; linarith [hode t]
      rw [heq, hd1 t, hd2 t, hd3 t]
      have hs0 : 0 ≤ sig5 t := (sig5_pos t).le
      have hs1 : sig5 t ≤ 1 := (sig5_lt_one t).le
      have h1s : 0 ≤ 1 - sig5 t := sub_nonneg.2 hs1
      have h1s_le : 1 - sig5 t ≤ 1 := by linarith
      have hs2 : sig5 t ^ 2 ≤ 1 := by nlinarith
      have hw1 : |w t| ≤ 1 := hw_bdd t
      have hpoly : |-(2 * ((1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) +
          1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)) -
          2 * ((1 / 5) * sig5 t * (1 - sig5 t)) - 6 * sig5 t)| ≤ 99 := by
        have hp1 : |sig5 t * (1 - sig5 t)| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
        have hp2 : |1 - 6 * sig5 t + 6 * sig5 t ^ 2| ≤ 13 :=
          abs_le.2 ⟨by nlinarith [sq_nonneg (sig5 t)], by nlinarith [sq_nonneg (sig5 t)]⟩
        have hp3 : |1 - 2 * sig5 t| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        have ht1 :
            |2 * ((1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2))| ≤ 1 := by
          rw [show 2 * ((1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) =
              (2 / 125) * (sig5 t * (1 - sig5 t)) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2) by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 125)]
          nlinarith [abs_nonneg (sig5 t * (1 - sig5 t)),
            abs_nonneg (1 - 6 * sig5 t + 6 * sig5 t ^ 2)]
        have ht2 : |1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t))| ≤ 1 := by
          rw [show 1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)) =
              (1 / 25) * (sig5 t * (1 - sig5 t)) * (1 - 2 * sig5 t) by ring,
            abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 25)]
          nlinarith [abs_nonneg (sig5 t * (1 - sig5 t)), abs_nonneg (1 - 2 * sig5 t)]
        have ht3 : |2 * ((1 / 5) * sig5 t * (1 - sig5 t))| ≤ 1 := by
          rw [show 2 * ((1 / 5) * sig5 t * (1 - sig5 t)) =
              (2 / 5) * (sig5 t * (1 - sig5 t)) by ring, abs_mul,
            abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]
          linarith
        have ht4 : |6 * sig5 t| ≤ 6 := abs_le.2 ⟨by linarith, by linarith⟩
        linarith [abs_neg (2 * ((1 / 125) * sig5 t * (1 - sig5 t) *
            (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) +
          1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)) -
          2 * ((1 / 5) * sig5 t * (1 - sig5 t)) - 6 * sig5 t),
          abs_sub (2 * ((1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) +
            1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)) -
            2 * ((1 / 5) * sig5 t * (1 - sig5 t))) (6 * sig5 t),
          abs_sub (2 * ((1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) +
            1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)))
            (2 * ((1 / 5) * sig5 t * (1 - sig5 t))),
          abs_add_le (2 * ((1 / 125) * sig5 t * (1 - sig5 t) * (1 - 6 * sig5 t + 6 * sig5 t ^ 2)))
            (1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)))]
      linarith [abs_sub (-(2 * ((1 / 125) * sig5 t * (1 - sig5 t) *
          (1 - 6 * sig5 t + 6 * sig5 t ^ 2)) +
        1 * ((1 / 25) * sig5 t * (1 - sig5 t) * (1 - 2 * sig5 t)) -
        2 * ((1 / 5) * sig5 t * (1 - sig5 t)) - 6 * sig5 t)) (w t)]⟩
  have hH_eq : Hϕ = diffOpWeighted 2 1 6 0 (-ϕ_bc - w_bc) := by
    ext t
    rw [map_sub, map_neg, Dynamics.ExpWeightedMap.sub_apply, Dynamics.ExpWeightedMap.neg_apply,
      diffOpWeighted_apply, diffOpWeighted_apply]
    dsimp [Hϕ, ϕ_bc, w_bc]
    change H_op 2 6 (by norm_num) le_rfl ce216HistFun sig5 hmem.1.continuous t =
      -diffOp 2 1 6 sig5 t - diffOp 2 1 6 (ce216Sol w) t
    rw [hw_sol_ode t, diffOp_apply, H_op_apply, scaledReaction_apply]
    have hode_t := hode t
    rw [scaledReaction_apply] at hode_t
    linarith
  have hF_val : F_op 2 1 6 (by norm_num) zero_lt_one (by norm_num) le_rfl 1 ce216HistFun hC3
      sig5 hmem.1.continuous hbound 0 = sig5 0 + ∫ s : ℝ, greenKernel216 (0 - s) * w s := by
    have hF0 := @F_op_eq_neg_diffOpInvWeighted 2 1 6 (by norm_num) zero_lt_one (by norm_num)
      0 le_rfl 1 ce216HistFun hC3 sig5 hmem.1.continuous hbound Hϕ (fun _ ↦ rfl) 0
    rw [hF0, hH_eq, diffOpInvWeighted_left_inv, BC3_mu.sub_apply, BC3_mu.neg_apply]
    change -(-sig5 0 - ce216Sol w 0) = _
    rw [hw_sol_int 0]
    ring
  let g : ℝ → ℝ := fun s ↦ greenKernel216 (0 - s) * w s
  have hg_int : Integrable g := hint_all 0
  let A : Set ℝ := Set.Icc (-Real.pi - 1 / 5) (-Real.pi + 1 / 5)
  let B : Set ℝ := Set.Icc (-Real.pi - 1 / 20) (-Real.pi + 1 / 20)
  have hB_sub_A : B ⊆ A := fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hA_meas : MeasurableSet A := measurableSet_Icc
  have hB_meas : MeasurableSet B := measurableSet_Icc
  have hg_nonneg_A : ∀ s ∈ A, 0 ≤ g s := fun s hs ↦
    mul_nonneg (by
      rw [zero_sub]
      exact le_trans (by norm_num) (greenKernel216_lower_near_pi hs.1 hs.2))
      (hw_nonneg s)
  have hg_lower_B : ∀ s ∈ B, (1 / 648000000 : ℝ) ≤ g s := by
    intro s hs
    have hsA := hB_sub_A hs
    have hG : (1 / 12000 : ℝ) ≤ greenKernel216 (0 - s) := by
      simpa using greenKernel216_lower_near_pi hsA.1 hsA.2
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    have hs_neg : s < 0 := by linarith [hs.2]
    have hexp_gt : 1 < Real.exp (-s / 5) := Real.one_lt_exp_iff.2 (by linarith)
    have hexp_lt : Real.exp (-s / 5) < 3 := by
      have hle : -s / 5 ≤ 1 := by linarith [hs.1]
      exact (Real.exp_le_exp.2 hle).trans_lt Real.exp_one_lt_three
    have hsig_ge : (1 / 4 : ℝ) ≤ sig5 s := by
      dsimp [sig5]
      rw [le_inv_comm₀ (by positivity) (by positivity)]
      linarith
    have h1sig_ge : (1 / 2 : ℝ) ≤ 1 - sig5 s := by
      dsimp [sig5]
      have hpos : 0 < 1 + Real.exp (-s / 5) := by positivity
      have hdiv : (1 + Real.exp (-s / 5))⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div (1 + Real.exp (-s / 5)), div_le_iff₀ hpos]
        linarith
      linarith
    have hexp_gauss : (1 / 27 : ℝ) ≤ Real.exp (-1000 * (s + Real.pi) ^ 2) := by
      have hsq : (s + Real.pi) ^ 2 ≤ (1 / 20) ^ 2 := by
        rw [sq_le_sq, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 20)]
        exact abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hle : (-3 : ℝ) ≤ -1000 * (s + Real.pi) ^ 2 := by nlinarith
      have h3 : (1 / 27 : ℝ) < Real.exp (-3 : ℝ) := by
        rw [show (-3 : ℝ) = -((3 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
        have hpow : Real.exp 1 ^ 3 < 27 := by
          calc Real.exp 1 ^ 3 < 3 ^ 3 :=
              pow_lt_pow_left₀ Real.exp_one_lt_three (Real.exp_pos 1).le (by decide)
            _ = 27 := by norm_num
        rw [show (1 / 27 : ℝ) = (27 : ℝ)⁻¹ by norm_num]
        exact (inv_lt_inv₀ (by positivity) (by positivity)).2 hpow
      exact h3.le.trans (Real.exp_le_exp.2 hle)
    have hw_ge : (1 / 54000 : ℝ) ≤ w s := by
      dsimp [w]
      have hp1 : 0 ≤ (4 / 1000 : ℝ) * sig5 s * (1 - sig5 s) := by
        have := (sig5_pos s).le
        have := sub_nonneg.2 (sig5_lt_one s).le
        positivity
      calc (1 / 54000 : ℝ) = (4 / 1000) * (1 / 4) * (1 / 2) * (1 / 27) := by norm_num
        _ ≤ (4 / 1000) * sig5 s * (1 - sig5 s) * Real.exp (-1000 * (s + Real.pi) ^ 2) := by
            gcongr
    dsimp [g]
    calc (1 / 648000000 : ℝ) = (1 / 12000) * (1 / 54000) := by norm_num
      _ ≤ greenKernel216 (0 - s) * w s := by gcongr
  have hint_A : (1 / 6480000000 : ℝ) ≤ ∫ s in A, g s := by
    have hB_int : (1 / 6480000000 : ℝ) ≤ ∫ s in B, g s := by
      have hconst : ∫ _ in B, (1 / 648000000 : ℝ) = (1 / 6480000000 : ℝ) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
        ring
      rw [← hconst]
      refine setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (hg_int.integrableOn) hB_meas fun s hs ↦ hg_lower_B s hs
    have hAB : ∫ s in B, g s ≤ ∫ s in A, g s :=
      setIntegral_mono_set hg_int.integrableOn
        ((ae_restrict_mem hA_meas).mono fun s hs ↦ hg_nonneg_A s hs) hB_sub_A.eventuallySubset
    linarith
  have hint_compl : |∫ s in Aᶜ, g s| ≤ 2 * Real.exp (-39) := by
    have hshift : Integrable (fun y : ℝ ↦ Real.exp (-|y|)) := by
      simpa [one_mul] using TauCeti.integrable_exp_neg_mul_abs one_pos
    have hdom_int : Integrable (fun s : ℝ ↦ Real.exp (-39) * Real.exp (-|s + Real.pi|)) :=
      (hshift.comp_add_right Real.pi).const_mul (Real.exp (-39))
    have hbound_compl : ∀ s ∈ Aᶜ, ‖g s‖ ≤ Real.exp (-39) * Real.exp (-|s + Real.pi|) := by
      intro s hs
      have hnot : ¬ (-Real.pi - 1 / 5 ≤ s ∧ s ≤ -Real.pi + 1 / 5) := hs
      have habs_ge : 1 / 5 ≤ |s + Real.pi| := by
        rcases not_and_or.1 hnot with h1 | h2
        · have hlt : s + Real.pi < -1 / 5 := by linarith
          rw [abs_of_neg (by linarith)]
          linarith
        · have hgt : 1 / 5 < s + Real.pi := by linarith
          rw [abs_of_pos (by linarith)]
          linarith
      have hexp_ineq : 39 + |s + Real.pi| ≤ 1000 * (s + Real.pi) ^ 2 := by
        have hsq1 : (1 / 25 : ℝ) ≤ (s + Real.pi) ^ 2 := by
          rw [← sq_abs]
          nlinarith
        have hsq2 : |s + Real.pi| ≤ 5 * (s + Real.pi) ^ 2 := by
          rw [← sq_abs]
          have h1 : 0 ≤ |s + Real.pi| * (5 * |s + Real.pi| - 1) :=
            mul_nonneg (abs_nonneg _) (by linarith)
          linarith
        linarith
      rw [Real.norm_eq_abs]
      dsimp [g]
      rw [abs_mul]
      have hG1 : |greenKernel216 (0 - s)| ≤ 1 := abs_greenKernel216_le_one (0 - s)
      have hw_le : |w s| ≤ Real.exp (-39) * Real.exp (-|s + Real.pi|) := by
        rw [abs_of_nonneg (hw_nonneg s)]
        have hs0 : 0 ≤ sig5 s := (sig5_pos s).le
        have hs1 : sig5 s ≤ 1 := (sig5_lt_one s).le
        have h1s : 0 ≤ 1 - sig5 s := sub_nonneg.2 hs1
        have h1s_le : 1 - sig5 s ≤ 1 := by linarith
        have hcoeff : (4 / 1000 : ℝ) * sig5 s * (1 - sig5 s) ≤ 1 := by nlinarith
        have hexp_pos : 0 ≤ Real.exp (-1000 * (s + Real.pi) ^ 2) := Real.exp_pos _ |>.le
        calc (4 / 1000 : ℝ) * sig5 s * (1 - sig5 s) * Real.exp (-1000 * (s + Real.pi) ^ 2)
            ≤ 1 * Real.exp (-1000 * (s + Real.pi) ^ 2) :=
              mul_le_mul_of_nonneg_right hcoeff hexp_pos
          _ = Real.exp (-1000 * (s + Real.pi) ^ 2) := one_mul _
          _ ≤ Real.exp (-(39 + |s + Real.pi|)) := Real.exp_le_exp.2 (by linarith)
          _ = Real.exp (-39) * Real.exp (-|s + Real.pi|) := by
              rw [← Real.exp_add]; ring_nf
      calc |greenKernel216 (0 - s)| * |w s|
          ≤ 1 * (Real.exp (-39) * Real.exp (-|s + Real.pi|)) :=
            mul_le_mul hG1 hw_le (abs_nonneg _) zero_le_one
        _ = Real.exp (-39) * Real.exp (-|s + Real.pi|) := one_mul _
    calc |∫ s in Aᶜ, g s|
        ≤ ∫ s in Aᶜ, ‖g s‖ := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm g
      _ ≤ ∫ s in Aᶜ, Real.exp (-39) * Real.exp (-|s + Real.pi|) :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hdom_int.integrableOn
            ((ae_restrict_mem hA_meas.compl).mono hbound_compl)
      _ ≤ ∫ s : ℝ, Real.exp (-39) * Real.exp (-|s + Real.pi|) :=
          setIntegral_le_integral hdom_int (ae_of_all _ fun _ ↦ by positivity)
      _ = 2 * Real.exp (-39) := by
          rw [integral_const_mul]
          have hshift_eq : (∫ s : ℝ, Real.exp (-|s + Real.pi|)) = ∫ y : ℝ, Real.exp (-|y|) :=
            integral_add_right_eq_self (fun y : ℝ ↦ Real.exp (-|y|)) Real.pi
          rw [hshift_eq]
          have hint1 : (∫ y : ℝ, Real.exp (-|y|)) = 2 := by
            have hi1 : (∫ y in Set.Iic 0, Real.exp (-|y|)) = 1 := by
              rw [setIntegral_congr_fun measurableSet_Iic (fun y hy ↦ by
                rw [abs_of_nonpos (Set.mem_Iic.1 hy), neg_neg])]
              simpa using integral_exp_mul_Iic one_pos 0
            have hi2 : (∫ y in Set.Ioi 0, Real.exp (-|y|)) = 1 := by
              rw [setIntegral_congr_fun measurableSet_Ioi (fun y hy ↦ by
                rw [abs_of_pos (Set.mem_Ioi.1 hy)])]
              simpa using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
            rw [← setIntegral_univ, ← Set.Iic_union_Ioi,
              setIntegral_union (@Iic_disjoint_Ioi ℝ _ 0 0 le_rfl) measurableSet_Ioi
                hshift.integrableOn hshift.integrableOn, hi1, hi2]
            norm_num
          rw [hint1]
          ring
  have hexp39 : 2 * Real.exp (-39) < (1 / 10000000000 : ℝ) := by
    have he2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    rw [show (-39 : ℝ) = -((39 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg, Real.exp_nat_mul]
    have hpow : (20000000000 : ℝ) < Real.exp 1 ^ 39 := by
      have h1 : (20000000000 : ℝ) < 2 ^ 39 := by norm_num
      have h2 : (2 : ℝ) ^ 39 < Real.exp 1 ^ 39 := pow_lt_pow_left₀ he2 (by positivity) (by decide)
      linarith
    have hinv : (Real.exp 1 ^ 39)⁻¹ < (1 / 20000000000 : ℝ) := by
      rw [one_div]
      exact (inv_lt_inv₀ (by positivity) (by positivity)).2 hpow
    linarith
  have hint_pos : 0 < ∫ s : ℝ, g s := by
    rw [← integral_add_compl hA_meas hg_int]
    have hcompl_ge : -(2 * Real.exp (-39)) ≤ ∫ s in Aᶜ, g s := (abs_le.1 hint_compl).1
    linarith
  refine ⟨0, 1, le_rfl, zero_lt_one, ce216HistFun, hC1, hC2, hC3, sig5, hmem, hbound, hup, ?_⟩
  rw [hF_val]
  linarith

end Papers.arxiv_2510_22349

end
