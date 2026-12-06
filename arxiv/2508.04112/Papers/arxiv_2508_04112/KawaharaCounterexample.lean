module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04112.Kawahara

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Papers.arxiv_2508_04112.PeriodicAnalyticPDE
import Papers.arxiv_2508_04112.PeriodicWaveWitnesses

/-!
# Nonlinear Kawahara Well-Prepared Convergence Witness and Unmodified-Data Counterexample

Constructs genuine non-constant smooth `2π`-periodic solutions of the nonlinear Kawahara equation
and `τ`-uniform families of smooth `2π`-periodic entropy solutions of its five-component hyperbolic
relaxation system under standard Lean axioms, establishing:
1. `exists_nonconst_kawahara_wellPrepared_witness`: non-vacuity of
   `convergence_kawahara_wellPrepared` on a non-constant nonlinear steady Kawahara wave with
   well-prepared initial data `(u₀, ∂_x u₀, ∂_x^2 u₀, ∂_x^3 u₀, ∂_x^4 u₀ - ∂_x^2 u₀)`.
2. `not_convergence_kawahara_unmodified_init`: failure of `O(τ)` convergence when the hyperbolic
   Kawahara system is initialized with the unmodified derivative tuple
   `(u₀, ∂_x u₀, ∂_x^2 u₀, ∂_x^3 u₀, ∂_x^4 u₀)`, proving sharpness of the `O(√τ)` rate in
   `convergence_kawahara_unmodified_sqrt` and necessity of the well-prepared fourth component.

## Source correspondence
* Section 3.2 of `arXiv:2508.04112v2` (lines 1288–1298): Theorem 3.3.

## Formalization notes
* Theorem 3.3 states `q|_{t=0} = (u_0, \partial_x u_0, \dots,
  \partial_x^4 u_0)` with rate `O(τ)`. Because `\bar q_4 = \partial_x^4 u - \partial_x^2 u + O(τ)`
  (line 1242), unmodified initial data creates an `O(1)` mismatch `e_4(0) = \partial_x^2 u_0`
  that drives `e_1` to `Ω(1)` (`√τ ‖e_1‖ = Ω(√τ)`) by time `t = τ`, falsifying `O(τ)` on genuine
  smooth periodic Kawahara solutions.
-/

public section
noncomputable section
namespace Papers.arxiv_2508_04112

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Matrix NNReal Topology

/-! ### Section 1: Periodic lifting helpers for smooth Kawahara waves and hyperbolic jets -/

private lemma periodic_iteratedDeriv_kaw {ϕ : ℝ → ℝ} {L : ℝ} (hper : Function.Periodic ϕ L) :
    ∀ k : ℕ, Function.Periodic (iteratedDeriv k ϕ) L
  | 0 => by simpa using hper
  | k + 1 => fun x ↦ by
    have ih : (fun y ↦ iteratedDeriv k ϕ (y + L)) = iteratedDeriv k ϕ :=
      funext (periodic_iteratedDeriv_kaw hper k)
    simpa [iteratedDeriv_succ, deriv_comp_add_const] using congrFun (congrArg deriv ih) x

private lemma iteratedPeriodicPartial_steady_lift_kaw {L : ℝ} {ϕ : ℝ → ℝ}
    (hper : Function.Periodic ϕ L) : ∀ (β : ℕ) (t y : ℝ),
      iteratedPeriodicPartial 0 β (fun _ : ℝ ↦ hper.lift) t (y : AddCircle L) = iteratedDeriv β ϕ y
  | 0, _, y => by rw [iteratedPeriodicPartial_zero_zero]; exact hper.lift_coe y
  | β + 1, t, y => by
    rw [iteratedPeriodicPartial_succ_right]; dsimp; rw [periodicSpaceDeriv_coe, spaceCover_def,
      show (fun x : ℝ ↦ iteratedPeriodicPartial 0 β (fun _ ↦ hper.lift) t (x : AddCircle L)) =
        iteratedDeriv β ϕ from funext (iteratedPeriodicPartial_steady_lift_kaw hper β t),
      ← iteratedDeriv_succ]

private lemma contDiff_one_iteratedDeriv_kaw {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (k : ℕ) :
    ContDiff ℝ 1 (iteratedDeriv k ψ) :=
  contDiff_one_iff_deriv.2 ⟨fun y ↦
    (hψ.differentiable_iteratedDeriv k
      (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top k))).differentiableAt,
    by rw [← iteratedDeriv_succ]; exact hψ.continuous_iteratedDeriv (k + 1) (by simp)⟩

private lemma spaceWeakDeriv_periodic_lift_kaw {L : ℝ} [Fact (0 < L)] {ϕ : ℝ → ℝ}
    (hper : Function.Periodic ϕ L) (hsm : ContDiff ℝ (⊤ : ℕ∞) ϕ) :
    ∀ β : ℕ, spaceWeakDeriv β hper.lift = (periodic_iteratedDeriv_kaw hper β).lift
  | 0 => by
    ext x; induction x using QuotientAddGroup.induction_on with | H y => simp [hper.lift_coe]
  | β + 1 => by
    have hcov : (fun r : ℝ ↦ (periodic_iteratedDeriv_kaw hper β).lift (r : AddCircle L)) =
        iteratedDeriv β ϕ := funext (periodic_iteratedDeriv_kaw hper β).lift_coe
    rw [spaceWeakDeriv_succ, spaceWeakDeriv_periodic_lift_kaw hper hsm β,
      spaceWeakDeriv_eq_periodicSpaceDeriv_of_contDiff]
    · ext x; induction x using QuotientAddGroup.induction_on with
      | H y => rw [periodicSpaceDeriv_coe, (periodic_iteratedDeriv_kaw hper (β + 1)).lift_coe,
          iteratedDeriv_succ, spaceCover_def, hcov]
    · rw [spaceCover_def, hcov]; exact contDiff_one_iteratedDeriv_kaw hsm β

private lemma integral_addCircle_eq_interval_kaw {L : ℝ} [hL : Fact (0 < L)]
    (g : AddCircle L → ℝ) :
    ∫ x : AddCircle L, g x = ∫ y in (0 : ℝ)..L, g (y : AddCircle L) := by
  have hmp : MeasurePreserving (fun x : AddCircle L ↦ (AddCircle.equivIoc L 0 x : ℝ))
      volume (volume.restrict (Ioc 0 (0 + L))) := by
    simpa only [Function.comp_def] using (measurePreserving_subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurePreserving_equivIoc L (a := 0))
  have hemb : MeasurableEmbedding (fun x : AddCircle L ↦ (AddCircle.equivIoc L 0 x : ℝ)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comp
      (AddCircle.measurableEquivIoc L 0).measurableEmbedding
  calc ∫ x : AddCircle L, g x
      = ∫ x : AddCircle L, g ((AddCircle.equivIoc L 0 x : ℝ) : AddCircle L) :=
          integral_congr_ae (.of_forall fun x ↦
            (congrArg g ((AddCircle.measurableEquivIoc L 0).symm_apply_apply x)).symm)
    _ = ∫ y in Ioc 0 (0 + L), g (y : AddCircle L) := hmp.integral_comp hemb fun y ↦ g y
    _ = ∫ y in (0 : ℝ)..L, g (y : AddCircle L) := by
          rw [zero_add, intervalIntegral.integral_of_le hL.out.le]

private lemma steady_kawahara_lift_props {L T : ℝ} [Fact (0 < L)] {ϕ : ℝ → ℝ}
    (hϕ_per : Function.Periodic ϕ L) (hϕ_sm : ContDiff ℝ (⊤ : ℕ∞) ϕ)
    (hode : ∀ x : ℝ, ϕ x * deriv ϕ x + iteratedDeriv 3 ϕ x - iteratedDeriv 5 ϕ x = 0) :
    ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover (fun _ : ℝ ↦ hϕ_per.lift)) ∧
      MemPeriodicWkp L T ⊤ 5 (fun _ : ℝ ↦ hϕ_per.lift) ∧
      MemPeriodicSpaceWkp L ⊤ 5 hϕ_per.lift ∧
      IsKawaharaLimitSolution L T hϕ_per.lift (fun _ : ℝ ↦ hϕ_per.lift) := by
  let u₀ : AddCircle L → ℝ := hϕ_per.lift
  let u : ℝ → AddCircle L → ℝ := fun _ ↦ u₀
  have hu_cov : ContDiff ℝ (⊤ : ℕ∞) (spacetimeCover u) := by
    rw [show spacetimeCover u = fun z : WithLp 2 (ℝ × ℝ) ↦ ϕ (WithLp.ofLp z).2 by
      ext z; simp [spacetimeCover_apply, u, u₀, hϕ_per.lift_coe]]
    exact hϕ_sm.comp ((ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff.comp
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).contDiff)
  refine ⟨hu_cov, memPeriodicWkp_of_contDiff hu_cov (by simp),
    memPeriodicSpaceWkp_zero_of_contDiff hu_cov (by simp), ?_⟩
  rw [isKawaharaLimitSolution_iff]
  refine isGenKawaharaLimitSolution_of_classical hu_cov (by simp) (fun _ ↦ rfl) fun t _ x ↦ ?_
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    have ht0 : iteratedPeriodicPartial 1 0 u t (y : AddCircle L) = 0 := by
      rw [iteratedPeriodicPartial_succ_left hu_cov (by simp), iteratedPeriodicPartial_zero_zero,
        periodicTimeDeriv_apply]; exact deriv_const t _
    rw [ht0, zero_add, deriv_burgersFlux, hϕ_per.lift_coe y,
      iteratedPeriodicPartial_steady_lift_kaw hϕ_per 1 t y,
      iteratedPeriodicPartial_steady_lift_kaw hϕ_per 3 t y,
      iteratedPeriodicPartial_steady_lift_kaw hϕ_per 5 t y, iteratedDeriv_one]
    exact hode y

private lemma isKawaharaEntropySolution_of_smooth_raw {L T τ : ℝ} [Fact (0 < L)]
    (hT : 0 < T) (hτ : 0 < τ) {qInit : Fin 5 → AddCircle L → ℝ}
    {qRaw : Fin 5 → ℝ → ℝ → ℝ}
    (hq_sm : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ qRaw j p.1 p.2))
    (hq_per : ∀ (j : Fin 5) (t : ℝ), Function.Periodic (qRaw j t) L)
    (hq_init : ∀ (j : Fin 5) (x : ℝ), qRaw j 0 x = qInit j (x : AddCircle L))
    (hpde0 : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      deriv (fun s ↦ qRaw 0 s x) t + qRaw 0 t x * deriv (fun y ↦ qRaw 0 t y) x -
        deriv (fun y ↦ qRaw 4 t y) x = 0)
    (hpde1 : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      τ * deriv (fun s ↦ qRaw 1 s x) t - deriv (fun y ↦ qRaw 1 t y) x +
        deriv (fun y ↦ qRaw 3 t y) x = qRaw 4 t x)
    (hpde2 : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      τ * deriv (fun s ↦ qRaw 2 s x) t - deriv (fun y ↦ qRaw 2 t y) x = -qRaw 3 t x)
    (hpde3 : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      τ * deriv (fun s ↦ qRaw 3 s x) t + deriv (fun y ↦ qRaw 1 t y) x = qRaw 2 t x)
    (hpde4 : ∀ t ∈ Icc 0 T, ∀ x : ℝ,
      τ * deriv (fun s ↦ qRaw 4 s x) t - deriv (fun y ↦ qRaw 0 t y) x = -qRaw 1 t x) :
    IsKawaharaEntropySolution L T τ qInit (fun j t ↦ (hq_per j t).lift) := by
  have hdx (j : Fin 5) (t x : ℝ) : HasDerivAt (fun y ↦ qRaw j t y)
      (deriv (fun y ↦ qRaw j t y) x) x :=
    (((hq_sm j).of_le (by simp)).comp
      ((contDiff_const (c := t)).prodMk contDiff_id) |>.differentiable one_ne_zero x).hasDerivAt
  rw [isKawaharaEntropySolution_iff]
  refine isGenKawaharaEntropySolution_of_classical hT hτ.ne' contDiff_burgersFlux
    (fun j ↦ ?_) (fun j z ↦ ?_) (fun j t ht x ↦ ?_)
  · rw [show (fun z : ℝ × ℝ ↦ (hq_per j z.1).lift (z.2 : AddCircle L)) =
      fun z : ℝ × ℝ ↦ qRaw j z.1 z.2 from funext fun ⟨s, y⟩ ↦ (hq_per j s).lift_coe y]
    exact (hq_sm j).of_le (by simp)
  · induction z using QuotientAddGroup.induction_on with
    | H y => rw [(hq_per j 0).lift_coe y, hq_init j y]
  · rw [show (fun s ↦ (hq_per j s).lift (x : AddCircle L)) = fun s ↦ qRaw j s x from
      funext fun s ↦ (hq_per j s).lift_coe x]
    have hτ_ne : τ ≠ 0 := hτ.ne'
    fin_cases j
    · simp only [Fin.zero_eta, kawaharaFlux_zero, kawaharaSource_zero, Function.Periodic.lift_coe]
      have hd0 : HasDerivAt (fun y : ℝ ↦ burgersFlux (qRaw 0 t y) - qRaw 4 t y)
          (qRaw 0 t x * deriv (fun y ↦ qRaw 0 t y) x - deriv (fun y ↦ qRaw 4 t y) x) x := by
        have hbf := (contDiff_burgersFlux (n := 1).differentiable one_ne_zero
          (qRaw 0 t x)).hasDerivAt.comp x (hdx 0 t x)
        rw [deriv_burgersFlux] at hbf; exact hbf.sub (hdx 4 t x)
      rw [hd0.deriv]; linarith [hpde0 t ht x]
    · simp only [Fin.mk_one, kawaharaFlux_one, kawaharaSource_one, Function.Periodic.lift_coe]
      have hd1 : HasDerivAt (fun y : ℝ ↦ -τ⁻¹ * qRaw 1 t y + τ⁻¹ * qRaw 3 t y)
          (-τ⁻¹ * deriv (fun y ↦ qRaw 1 t y) x + τ⁻¹ * deriv (fun y ↦ qRaw 3 t y) x) x :=
        ((hdx 1 t x).const_mul (-τ⁻¹)).add ((hdx 3 t x).const_mul τ⁻¹)
      rw [hd1.deriv]
      have h := hpde1 t ht x; field_simp; linarith
    · simp only [Fin.reduceFinMk, kawaharaFlux_two, kawaharaSource_two, Function.Periodic.lift_coe]
      have hd2 : HasDerivAt (fun y : ℝ ↦ -τ⁻¹ * qRaw 2 t y)
          (-τ⁻¹ * deriv (fun y ↦ qRaw 2 t y) x) x := (hdx 2 t x).const_mul (-τ⁻¹)
      rw [hd2.deriv]
      have h := hpde2 t ht x; field_simp; linarith
    · simp only [Fin.reduceFinMk, kawaharaFlux_three, kawaharaSource_three,
        Function.Periodic.lift_coe]
      have hd3 : HasDerivAt (fun y : ℝ ↦ τ⁻¹ * qRaw 1 t y)
          (τ⁻¹ * deriv (fun y ↦ qRaw 1 t y) x) x := (hdx 1 t x).const_mul τ⁻¹
      rw [hd3.deriv]
      have h := hpde3 t ht x; field_simp; linarith
    · simp only [Fin.reduceFinMk, kawaharaFlux_four, kawaharaSource_four,
        Function.Periodic.lift_coe]
      have hd4 : HasDerivAt (fun y : ℝ ↦ -τ⁻¹ * qRaw 0 t y)
          (-τ⁻¹ * deriv (fun y ↦ qRaw 0 t y) x) x := (hdx 0 t x).const_mul (-τ⁻¹)
      rw [hd4.deriv]
      have h := hpde4 t ht x; field_simp; linarith

/-! ### Section 2: Non-constant nonlinear well-prepared `O(τ)` convergence witness -/

private lemma pow_le_four_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) {m : ℕ} (hm : m ≤ 4) (y : ℝ)
    (hy : 0 ≤ y) :
    y ^ m * Real.exp (-(2 * δ) * y) ≤ (1 + (4 / δ) ^ 4) * Real.exp (-δ * y) := by
  have hy4 : (δ / 4) ^ 4 * y ^ 4 ≤ Real.exp (δ * y) := by
    have h1 : δ * y / 4 ≤ Real.exp (δ * y / 4) :=
      (by linarith : δ * y / 4 ≤ δ * y / 4 + 1).trans (Real.add_one_le_exp (δ * y / 4))
    calc (δ / 4) ^ 4 * y ^ 4 = (δ * y / 4) ^ 4 := by ring
      _ ≤ (Real.exp (δ * y / 4)) ^ 4 := pow_le_pow_left₀ (by positivity) h1 4
      _ = Real.exp (δ * y) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hy4' : y ^ 4 ≤ (4 / δ) ^ 4 * Real.exp (δ * y) := by
    have hpos : 0 < (δ / 4) ^ 4 := by positivity
    calc y ^ 4 = (4 / δ) ^ 4 * ((δ / 4) ^ 4 * y ^ 4) := by field_simp [hδ.ne']
      _ ≤ (4 / δ) ^ 4 * Real.exp (δ * y) := mul_le_mul_of_nonneg_left hy4 (by positivity)
  have hym : y ^ m ≤ (1 + (4 / δ) ^ 4) * Real.exp (δ * y) := by
    have h1_exp : 1 ≤ Real.exp (δ * y) := Real.one_le_exp (by positivity)
    rcases le_or_gt y 1 with hy1 | hy1
    · have hpow1 : y ^ m ≤ 1 := pow_le_one₀ hy hy1
      nlinarith [ (by positivity : 0 ≤ (4 / δ) ^ 4 * Real.exp (δ * y)) ]
    · have hpow4 : y ^ m ≤ y ^ 4 := pow_le_pow_right₀ hy1.le hm
      nlinarith
  calc y ^ m * Real.exp (-(2 * δ) * y)
      ≤ ((1 + (4 / δ) ^ 4) * Real.exp (δ * y)) * Real.exp (-(2 * δ) * y) :=
        mul_le_mul_of_nonneg_right hym (Real.exp_nonneg _)
    _ = (1 + (4 / δ) ^ 4) * (Real.exp (δ * y) * Real.exp (-(2 * δ) * y)) := by ring
    _ = (1 + (4 / δ) ^ 4) * Real.exp (-δ * y) := by
        rw [← Real.exp_add]; congr 2; ring

private def cosHat (c : ℕ → ℝ) (k : ℤ) : ℂ :=
  if k = 0 then (c 0 : ℂ) else ((c k.natAbs / 2 : ℝ) : ℂ)

private lemma cos_fourier_expansion {c : ℕ → ℝ} {M : ℝ}
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) :
    (∀ k : ℤ, star (cosHat c (-k)) = cosHat c k) ∧
    (∀ k : ℤ, ‖cosHat c k‖ ≤ M * Real.exp (-Real.log 2 * |(k : ℝ)|)) ∧
    (∀ x : ℝ, (∑' n : ℕ, c n * Real.cos ((n : ℝ) * x)) =
      ∑' k : ℤ, (cosHat c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re) := by
  have hconj : ∀ k : ℤ, star (cosHat c (-k)) = cosHat c k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [cosHat]
    · simp [cosHat, hk, neg_ne_zero.2 hk]
  have hdec : ∀ k : ℤ, ‖cosHat c k‖ ≤ M * Real.exp (-Real.log 2 * |(k : ℝ)|) := fun k ↦ by
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hexp : Real.exp (-Real.log 2 * |(k : ℝ)|) = (1 / 2 : ℝ) ^ k.natAbs := by
      rw [habs, show -Real.log 2 * (k.natAbs : ℝ) = (k.natAbs : ℝ) * (-Real.log 2) by ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [hexp]
    by_cases hk : k = 0
    · subst hk; simpa [cosHat, Complex.norm_real, Real.norm_eq_abs] using hc 0
    · simp only [cosHat, hk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div,
        Nat.abs_ofNat]
      linarith [hc k.natAbs, abs_nonneg (c k.natAbs)]
  refine ⟨hconj, hdec, fun x ↦ ?_⟩
  let termZ : ℤ → ℝ := fun k ↦ (cosHat c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re
  have hre_exp (r : ℝ) : (Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))).re = Real.cos (r * x) := by
    rw [show Complex.I * (r : ℂ) * (x : ℂ) = (((r * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_ofReal_mul_I_re (r * x)
  have hpos (n : ℕ) : termZ ((n + 1 : ℕ) : ℤ) =
      (c (n + 1) / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
    simp only [termZ, cosHat, hne, ↓reduceIte, Int.natAbs_natCast, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa using congrArg ((c (n + 1) / 2) * ·) (hre_exp (n + 1 : ℕ))
  have hneg (n : ℕ) : termZ (-((n + 1 : ℕ) : ℤ)) =
      (c (n + 1) / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
    have hne : (-((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    simp only [termZ, cosHat, hne, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg,
      Int.cast_natCast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hcos := hre_exp (-((n + 1 : ℕ) : ℝ))
    rw [Complex.ofReal_neg, Complex.ofReal_natCast] at hcos
    rw [hcos, neg_mul, Real.cos_neg]
  have hs_full : Summable fun n : ℕ ↦ c n * Real.cos ((n : ℝ) * x) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left M)
      fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hc n)
  have hs_pos : Summable fun n : ℕ ↦ termZ (n : ℤ) := by
    rw [← summable_nat_add_iff 1]
    exact (((summable_nat_add_iff 1).2 hs_full).mul_left (1 / 2 : ℝ)).congr fun n ↦ by
      rw [hpos n]; ring
  have hs_neg : Summable fun n : ℕ ↦ termZ (-((n : ℤ) + 1)) := by
    refine (((summable_nat_add_iff 1).2 hs_full).mul_left (1 / 2 : ℝ)).congr fun n ↦ ?_
    change (1 / 2 : ℝ) * (c (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) = termZ (-((n : ℤ) + 1))
    rw [show (-((n : ℤ) + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, hneg n]; ring
  change (∑' n : ℕ, c n * Real.cos ((n : ℝ) * x)) = ∑' k : ℤ, termZ k
  rw [tsum_of_nat_of_neg_add_one hs_pos hs_neg, hs_pos.tsum_eq_zero_add,
    hs_full.tsum_eq_zero_add, show termZ ((0 : ℕ) : ℤ) = c 0 * Real.cos ((0 : ℝ) * x) by
      simp [termZ, cosHat], Nat.cast_zero, add_assoc]
  congr 1
  rw [← ((summable_nat_add_iff 1).2 hs_pos).tsum_add hs_neg]
  refine tsum_congr fun n ↦ ?_
  change c (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
    termZ (((n + 1 : ℕ) : ℤ)) + termZ (-((n : ℤ) + 1))
  rw [show (-((n : ℤ) + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, hpos n, hneg n]; ring

private lemma summable_exp_neg_abs_int {δ : ℝ} (hδ : 0 < δ) :
    Summable fun k : ℤ ↦ Real.exp (-δ * |(k : ℝ)|) := by
  let f : ℤ → ℝ := fun k ↦ Real.exp (-δ * |(k : ℝ)|)
  have hr0 : 0 ≤ Real.exp (-δ) := Real.exp_nonneg _
  have hr1 : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : Summable fun n : ℕ ↦ (Real.exp (-δ)) ^ n := summable_geometric_of_lt_one hr0 hr1
  have hs_p : Summable fun n : ℕ ↦ f n := hgeom.congr fun n ↦ by
    dsimp only [f]
    rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg n),
      show -δ * (n : ℝ) = (n : ℝ) * (-δ) by ring, Real.exp_nat_mul]
  have hs_n : Summable fun n : ℕ ↦ f (-(n + 1)) :=
    ((summable_nat_add_iff 1).2 hgeom).congr fun n ↦ by
      dsimp only [f]
      rw [show ((-((n : ℤ) + 1) : ℤ) : ℝ) = -((n + 1 : ℕ) : ℝ) by push_cast; ring, abs_neg,
        abs_of_nonneg (Nat.cast_nonneg _),
        show -δ * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (-δ) by ring, Real.exp_nat_mul]
  exact Summable.of_nat_of_neg_add_one hs_p hs_n

/-- Non-constant smooth `2π`-periodic witness for the nonlinear Kawahara equation
(`f = burgersFlux`) satisfying all hypotheses and the full five-component `O(τ)` convergence
conclusion of `convergence_kawahara_wellPrepared`. -/
theorem exists_nonconst_kawahara_wellPrepared_witness :
    have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
    ∃ (T : ℝ) (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (u : ℝ → AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 5 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      0 < T ∧
      MemPeriodicWkp (2 * Real.pi) T ⊤ 5 u ∧
      MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 5 u₀ ∧
      Continuous u₀ ∧ (∃ x : AddCircle (2 * Real.pi), u₀ x ≠ u₀ 0) ∧
      IsKawaharaLimitSolution (2 * Real.pi) T u₀ u ∧
      (∀ τ > 0, IsKawaharaEntropySolution (2 * Real.pi) T τ (kawaharaWellPreparedInit u₀) (q τ)) ∧
      Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
          (∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
            weakPartial (2 * Real.pi) T ⊤ 5 0 (j.val + 1) u t x -
              q τ ⟨j.val + 1, by omega⟩ t x)) +
          Real.sqrt τ * linfL2Norm T (fun t x ↦
            (weakPartial (2 * Real.pi) T ⊤ 5 0 4 u t x -
              weakPartial (2 * Real.pi) T ⊤ 5 0 2 u t x) - q τ 4 t x)) id := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
  obtain ⟨ϕ, c, hϕ_per, hϕ_sm, hode, _, ⟨M, hM_pos, hc_dec, hϕ_cos⟩, ⟨x₀, hx₀⟩, _, _⟩ :=
    WaveWitnesses.exists_steady_kawahara_wave
  obtain ⟨hc_conj, hc_exp, hc_sum⟩ := cos_fourier_expansion hc_dec
  let δ : ℝ := Real.log 2 / 2
  have hδ : 0 < δ := half_pos (Real.log_pos one_lt_two)
  let dCoeff (m : ℕ) (k : ℤ) : ℂ := (Complex.I * (k : ℂ)) ^ m * cosHat c k
  let C_d : ℝ := M * (1 + (4 / δ) ^ 4)
  have hC_d_pos : 0 < C_d := by positivity
  have hd_conj (m : ℕ) (k : ℤ) : star (dCoeff m (-k)) = dCoeff m k := by
    have hc_k : (starRingEnd ℂ) (cosHat c (-k)) = cosHat c k := hc_conj k
    simp only [dCoeff, Complex.star_def, map_mul, hc_k, map_pow, Complex.conj_I, Int.cast_neg,
      map_neg, map_intCast, neg_mul_neg]
  have hd_dec {m : ℕ} (hm : m ≤ 4) (k : ℤ) :
      ‖dCoeff m k‖ ≤ C_d * Real.exp (-δ * |(k : ℝ)|) := by
    simp only [dCoeff, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_intCast]
    calc |(k : ℝ)| ^ m * ‖cosHat c k‖
        ≤ |(k : ℝ)| ^ m * (M * Real.exp (-Real.log 2 * |(k : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hc_exp k) (by positivity)
      _ = M * (|(k : ℝ)| ^ m * Real.exp (-(2 * δ) * |(k : ℝ)|)) := by
          rw [show -Real.log 2 = -(2 * δ) by dsimp [δ]; ring]; ring
      _ ≤ M * ((1 + (4 / δ) ^ 4) * Real.exp (-δ * |(k : ℝ)|)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_four_mul_exp_neg hδ hm |(k : ℝ)| (abs_nonneg _)) hM_pos.le
      _ = C_d * Real.exp (-δ * |(k : ℝ)|) := by dsimp [C_d]; ring
  let eBasis (k : ℤ) (x : ℝ) : ℂ := Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  have hnorm_e (k : ℤ) (x : ℝ) : ‖eBasis k x‖ = 1 := by
    rw [show eBasis k x = Complex.exp ((((k : ℝ) * x : ℝ) : ℂ) * Complex.I) by
      dsimp [eBasis]; congr 1; push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hd_e (k : ℤ) (y : ℝ) : HasDerivAt (eBasis k) (Complex.I * (k : ℂ) * eBasis k y) y := by
    have hlin : HasDerivAt (fun z : ℝ ↦ Complex.I * (k : ℂ) * (z : ℂ)) (Complex.I * (k : ℂ)) y := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (Complex.I * (k : ℂ))
    simpa [eBasis, mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  have hsum_d {m : ℕ} (hm : m ≤ 4) (x : ℝ) :
      Summable fun k : ℤ ↦ (dCoeff m k * eBasis k x).re := by
    refine Summable.of_norm_bounded ((summable_exp_neg_abs_int hδ).mul_left C_d) fun k ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, hnorm_e, mul_one]; exact hd_dec hm k)
  have hiter_eq : ∀ (m : ℕ), m ≤ 4 → ∀ x : ℝ,
      iteratedDeriv m ϕ x = ∑' k : ℤ, (dCoeff m k * eBasis k x).re := by
    intro m
    induction m with
    | zero =>
      intro _ x
      simp only [iteratedDeriv_zero, hϕ_cos x, hc_sum x, dCoeff, pow_zero, one_mul, eBasis]
    | succ m ihm =>
      intro hm1 x
      rw [iteratedDeriv_succ, funext (ihm (by omega))]
      have hterm_d (k : ℤ) (y : ℝ) :
          HasDerivAt (fun z ↦ (dCoeff m k * eBasis k z).re)
            ((dCoeff (m + 1) k * eBasis k y).re) y :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
          (((hd_e k y).const_mul (dCoeff m k)).congr_deriv (by dsimp [dCoeff]; rw [pow_succ]; ring))
      have hterm_le (k : ℤ) (y : ℝ) :
          ‖(dCoeff (m + 1) k * eBasis k y).re‖ ≤ C_d * Real.exp (-δ * |(k : ℝ)|) := by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans
          (by rw [norm_mul, hnorm_e, mul_one]; exact hd_dec hm1 k)
      exact (hasDerivAt_tsum ((summable_exp_neg_abs_int hδ).mul_left C_d) hterm_d hterm_le
        (hsum_d (m := m) (by omega) x) x).deriv
  let q₀ : Fin 5 → ℝ → ℝ := ![ϕ, iteratedDeriv 1 ϕ, iteratedDeriv 2 ϕ, iteratedDeriv 3 ϕ,
    fun x ↦ iteratedDeriv 4 ϕ x - iteratedDeriv 2 ϕ x]
  let qHat₀ : Fin 5 → ℤ → ℂ := ![dCoeff 0, dCoeff 1, dCoeff 2, dCoeff 3,
    fun k ↦ dCoeff 4 k - dCoeff 2 k]
  obtain ⟨T₀, hT₀, hsol⟩ := AnalyticPDE.exists_uniform_smooth_kawahara_hyperbolic_solution q₀
    ⟨qHat₀, 2 * C_d, δ, by positivity, hδ, fun j k ↦ by
      fin_cases j <;> simp [qHat₀, hd_conj],
      fun j k ↦ by
        fin_cases j
        · exact (hd_dec (by decide) k).trans (by nlinarith [Real.exp_nonneg (-δ * |(k : ℝ)|)])
        · exact (hd_dec (by decide) k).trans (by nlinarith [Real.exp_nonneg (-δ * |(k : ℝ)|)])
        · exact (hd_dec (by decide) k).trans (by nlinarith [Real.exp_nonneg (-δ * |(k : ℝ)|)])
        · exact (hd_dec (by decide) k).trans (by nlinarith [Real.exp_nonneg (-δ * |(k : ℝ)|)])
        · change ‖dCoeff 4 k - dCoeff 2 k‖ ≤ 2 * C_d * Real.exp (-δ * |(k : ℝ)|)
          exact (norm_sub_le _ _).trans
            ((add_le_add (hd_dec (by decide) k) (hd_dec (by decide) k)).trans_eq (by ring)),
      fun j x ↦ by
        fin_cases j
        · simpa [q₀, qHat₀] using hiter_eq 0 (by decide) x
        · simpa [q₀, qHat₀] using hiter_eq 1 (by decide) x
        · simpa [q₀, qHat₀] using hiter_eq 2 (by decide) x
        · simpa [q₀, qHat₀] using hiter_eq 3 (by decide) x
        · change iteratedDeriv 4 ϕ x - iteratedDeriv 2 ϕ x =
            ∑' k : ℤ, ((dCoeff 4 k - dCoeff 2 k) * eBasis k x).re
          rw [hiter_eq 4 (by decide) x, hiter_eq 2 (by decide) x,
            ← (hsum_d (m := 4) (by decide) x).tsum_sub (hsum_d (m := 2) (by decide) x)]
          exact tsum_congr fun k ↦ by rw [sub_mul, Complex.sub_re]⟩
  let u₀ : AddCircle (2 * Real.pi) → ℝ := hϕ_per.lift
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun _ ↦ u₀
  obtain ⟨_, hu_wkp, hu₀_wkp, hlim⟩ := steady_kawahara_lift_props hϕ_per hϕ_sm hode
  have hper_sol (τ : ℝ) (hτ : 0 < τ) (j : Fin 5) (t : ℝ) :
      Function.Periodic ((hsol τ hτ).choose j t) (2 * Real.pi) :=
    (hsol τ hτ).choose_spec.2.1 j t
  let q : ℝ → Fin 5 → ℝ → AddCircle (2 * Real.pi) → ℝ := fun τ ↦
    if hτ : 0 < τ then fun j t ↦ (hper_sol τ hτ j t).lift else 0
  have hq_ent : ∀ τ > 0,
      IsKawaharaEntropySolution (2 * Real.pi) T₀ τ (kawaharaWellPreparedInit u₀) (q τ) := by
    intro τ hτ
    simp only [q, hτ, ↓reduceDIte]
    obtain ⟨hsm, _, hinit, hp0, hp1, hp2, hp3, hp4⟩ := (hsol τ hτ).choose_spec
    refine isKawaharaEntropySolution_of_smooth_raw hT₀ hτ hsm (hper_sol τ hτ) (fun j y ↦ ?_)
      hp0 hp1 hp2 hp3 hp4
    rw [hinit j y]
    fin_cases j <;> simp [q₀, u₀, spaceWeakDeriv_periodic_lift_kaw hϕ_per hϕ_sm]
  have hu₀_cont : Continuous u₀ := by
    rw [continuous_coinduced_dom]
    convert hϕ_sm.continuous
    ext y
    exact (hϕ_per.lift_coe y).symm
  refine ⟨T₀, u₀, u, q, hT₀, hu_wkp, hu₀_wkp, hu₀_cont, ⟨(x₀ : AddCircle (2 * Real.pi)), by
    dsimp only [u₀]; rw [← QuotientAddGroup.mk_zero, hϕ_per.lift_coe, hϕ_per.lift_coe]; exact hx₀⟩,
    hlim, hq_ent, convergence_kawahara_wellPrepared hT₀ hu_wkp hu₀_wkp hlim hq_ent⟩

/-! ### Section 3: Nonlinear counterexample to `O(τ)` under unmodified derivative initial data -/

private lemma hasDerivAt_intervalIntegral_c1 {b : ℝ} (hb : 0 ≤ b) {G : ℝ → ℝ → ℝ}
    (hG : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ G z.1 z.2)) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ ∫ y in (0 : ℝ)..b, G t y)
      (∫ y in (0 : ℝ)..b, deriv (fun s ↦ G s y) t₀) t₀ := by
  simp only [intervalIntegral.integral_of_le hb]
  let μ : Measure ℝ := volume.restrict (Ioc 0 b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Ioc]⟩
  let G' : ℝ → ℝ → ℝ := fun t y ↦ deriv (fun s ↦ G s y) t
  have hG'_cont : Continuous (fun z : ℝ × ℝ ↦ G' z.1 z.2) := by
    rw [show (fun z : ℝ × ℝ ↦ G' z.1 z.2) =
        fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ G w.1 w.2) z (1, 0) from
      funext fun ⟨s, y⟩ ↦ by
        dsimp only [G']
        exact (((hG.differentiable one_ne_zero (s, y)).hasFDerivAt).comp_hasDerivAt s
          ((hasDerivAt_id' s).prodMk (hasDerivAt_const s y))).deriv]
    exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
      (hG.continuous_fderiv one_ne_zero)
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc (t₀ - 1) (t₀ + 1) ×ˢ Icc 0 b) hG'_cont.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (s := Icc (t₀ - 1) (t₀ + 1)) (bound := fun _ ↦ C) (Icc_mem_nhds (by linarith) (by linarith))
    (.of_forall fun s ↦ (hG.continuous.comp (continuous_const.prodMk continuous_id))
      |>.aestronglyMeasurable)
    ((hG.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_Icc
      |>.mono_set Ioc_subset_Icc_self)
    (hG'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun y hy s hs ↦
      hC (s, y) ⟨hs, Ioc_subset_Icc_self hy⟩))
    (integrable_const C)
    (.of_forall fun y s _ ↦ ((hG.comp (contDiff_id.prodMk (contDiff_const (c := y))))
      |>.differentiable one_ne_zero s).hasDerivAt)).2

private lemma abs_trig_proj_le_of_sq_integral_le {f trig : ℝ → ℝ} (hf : Continuous f)
    (htrig : Continuous trig) (htrig_bd : ∀ x, |trig x| ≤ 1) {B : ℝ} (hB : 0 < B)
    (hsq : ∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2 ≤ B ^ 2) :
    |∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x| ≤ Real.sqrt (2 * Real.pi) * B := by
  have h2pi : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let s : ℝ := Real.sqrt (2 * Real.pi)
  have hs_pos : 0 < s := Real.sqrt_pos.2 h2pi
  have hs_sq : s ^ 2 = 2 * Real.pi := Real.sq_sqrt h2pi.le
  have hpt_abs (x : ℝ) : (2 * B / s) * |f x * trig x| ≤ (f x) ^ 2 + B ^ 2 / (2 * Real.pi) := by
    have hft : |f x * trig x| ≤ |f x| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (htrig_bd x)
    have hsq0 : 0 ≤ (|f x| - B / s) ^ 2 := sq_nonneg _
    have hexp : (|f x| - B / s) ^ 2 = (f x) ^ 2 - (2 * B / s) * |f x| + B ^ 2 / (2 * Real.pi) := by
      rw [sub_sq, sq_abs, div_pow, hs_sq]; ring
    linarith [mul_le_mul_of_nonneg_left hft (by positivity : 0 ≤ 2 * B / s)]
  have hf2 : Continuous fun x ↦ (f x) ^ 2 := hf.pow 2
  have hft_cont : Continuous fun x ↦ f x * trig x := hf.mul htrig
  have hint_pos : (2 * B / s) * (∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x) ≤ 2 * B ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    calc ∫ x in (0 : ℝ)..(2 * Real.pi), (2 * B / s) * (f x * trig x)
        ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ((f x) ^ 2 + B ^ 2 / (2 * Real.pi)) :=
          intervalIntegral.integral_mono_on h2pi.le
            ((hft_cont.const_mul _).intervalIntegrable 0 (2 * Real.pi))
            ((hf2.add continuous_const).intervalIntegrable 0 (2 * Real.pi))
            fun x _ ↦ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans
              (hpt_abs x)
      _ = (∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2) + B ^ 2 := by
          rw [intervalIntegral.integral_add (hf2.intervalIntegrable 0 (2 * Real.pi))
              intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          congr 1; field_simp [h2pi.ne']
      _ ≤ 2 * B ^ 2 := by linarith
  have hint_neg : (2 * B / s) * (-(∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x)) ≤ 2 * B ^ 2 := by
    rw [mul_neg, ← neg_mul, ← intervalIntegral.integral_const_mul]
    calc ∫ x in (0 : ℝ)..(2 * Real.pi), (-(2 * B / s)) * (f x * trig x)
        ≤ ∫ x in (0 : ℝ)..(2 * Real.pi), ((f x) ^ 2 + B ^ 2 / (2 * Real.pi)) :=
          intervalIntegral.integral_mono_on h2pi.le
            ((hft_cont.const_mul _).intervalIntegrable 0 (2 * Real.pi))
            ((hf2.add continuous_const).intervalIntegrable 0 (2 * Real.pi))
            fun x _ ↦ by
              have := neg_le_abs (f x * trig x)
              nlinarith [(by positivity : 0 ≤ 2 * B / s), hpt_abs x]
      _ = (∫ x in (0 : ℝ)..(2 * Real.pi), (f x) ^ 2) + B ^ 2 := by
          rw [intervalIntegral.integral_add (hf2.intervalIntegrable 0 (2 * Real.pi))
              intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_eq_mul]
          congr 1; field_simp [h2pi.ne']
      _ ≤ 2 * B ^ 2 := by linarith
  have habs_mul : (2 * B / s) * |∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x| ≤ 2 * B ^ 2 := by
    rcases le_or_gt 0 (∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x) with h0 | h0
    · rwa [abs_of_nonneg h0]
    · rwa [abs_of_neg h0]
  calc |∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x|
      = (s / (2 * B)) * ((2 * B / s) * |∫ x in (0 : ℝ)..(2 * Real.pi), f x * trig x|) := by
        field_simp [hB.ne', hs_pos.ne']
    _ ≤ (s / (2 * B)) * (2 * B ^ 2) := mul_le_mul_of_nonneg_left habs_mul (by positivity)
    _ = s * B := by field_simp [hB.ne']

private lemma integral_deriv_mul_cos_eq_sin {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), deriv g x * Real.cos x) =
      ∫ x in (0 : ℝ)..(2 * Real.pi), g x * Real.sin x := by
  have hd (x : ℝ) : HasDerivAt (fun y ↦ g y * Real.cos y)
      (deriv g x * Real.cos x - g x * Real.sin x) x :=
    (((hg.differentiable one_ne_zero x).hasDerivAt.mul (Real.hasDerivAt_cos x)).congr_deriv
      (by ring))
  have hc1 : Continuous fun x ↦ deriv g x * Real.cos x :=
    (hg.continuous_deriv le_rfl).mul Real.continuous_cos
  have hc2 : Continuous fun x ↦ g x * Real.sin x := hg.continuous.mul Real.continuous_sin
  have hsub : Continuous fun x ↦ deriv g x * Real.cos x - g x * Real.sin x := hc1.sub hc2
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 2 * Real.pi)
    (fun x _ ↦ hd x) (hsub.intervalIntegrable 0 (2 * Real.pi))
  have h0 : g (2 * Real.pi) * Real.cos (2 * Real.pi) - g 0 * Real.cos 0 = 0 := by
    have hp := hper 0; simp only [zero_add] at hp; simp [hp]
  rw [h0, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 (2 * Real.pi))
    (hc2.intervalIntegrable 0 (2 * Real.pi))] at hint
  linarith

private lemma abs_intervalIntegral_le_of_Icc {s B : ℝ} (hs : 0 ≤ s) {f : ℝ → ℝ} (hf : Continuous f)
    (hbd : ∀ t ∈ Icc 0 s, |f t| ≤ B) : |∫ t in (0 : ℝ)..s, f t| ≤ s * B := by
  refine abs_le.2 ⟨?_, ?_⟩
  · calc -(s * B) = ∫ _ in (0 : ℝ)..s, (-B) := by
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
      _ ≤ ∫ t in (0 : ℝ)..s, f t := intervalIntegral.integral_mono_on hs intervalIntegrable_const
          (hf.intervalIntegrable 0 s) fun t ht ↦ (abs_le.1 (hbd t ht)).1
  · calc ∫ t in (0 : ℝ)..s, f t ≤ ∫ _ in (0 : ℝ)..s, B :=
          intervalIntegral.integral_mono_on hs (hf.intervalIntegrable 0 s) intervalIntegrable_const
            fun t ht ↦ (abs_le.1 (hbd t ht)).2
      _ = s * B := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

private lemma memLinfL2_weakPartial_kaw {L T : ℝ} [Fact (0 < L)] {u : ℝ → AddCircle L → ℝ}
    (hu : MemPeriodicWkp L T ⊤ 5 u) {β : ℕ} (hβ : β ≤ 5) :
    MemLinfL2 T (weakPartial L T ⊤ 5 0 β u) := by
  simpa [evalJetPoly_single] using
    memLinfL2_evalJetPoly hu 1
      (JetPoly.maxOrder_single (d := 0) (α := 0) (β := β) 1 (by simpa using hβ))

private lemma abs_sub_le_add_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
  simpa [sub_eq_add_neg] using abs_add_le x (-y)

private lemma ii_of_cont (a b : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    IntervalIntegrable f volume a b :=
  hf.intervalIntegrable a b

/-- Failure of `O(τ)` convergence on a non-constant smooth `2π`-periodic steady solution of the
nonlinear Kawahara equation (`f = burgersFlux`) when the hyperbolic Kawahara system is initialized
with the unmodified derivative tuple `kawaharaUnmodifiedInit u₀`. -/
theorem not_convergence_kawahara_unmodified_init :
    have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
    ∃ (T : ℝ) (u₀ : AddCircle (2 * Real.pi) → ℝ)
      (u : ℝ → AddCircle (2 * Real.pi) → ℝ)
      (q : ℝ → Fin 5 → ℝ → AddCircle (2 * Real.pi) → ℝ),
      0 < T ∧
      MemPeriodicWkp (2 * Real.pi) T ⊤ 5 u ∧
      MemPeriodicSpaceWkp (2 * Real.pi) ⊤ 5 u₀ ∧
      Continuous u₀ ∧ (∃ x : AddCircle (2 * Real.pi), u₀ x ≠ u₀ 0) ∧
      IsKawaharaLimitSolution (2 * Real.pi) T u₀ u ∧
      (∀ τ > 0, IsKawaharaEntropySolution (2 * Real.pi) T τ (kawaharaUnmodifiedInit u₀) (q τ)) ∧
      ¬ Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
        (fun τ ↦ linfL2Norm T (fun t x ↦ u t x - q τ 0 t x) +
          ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T (fun t x ↦
            weakPartial (2 * Real.pi) T ⊤ 5 0 (j.val + 1) u t x -
              q τ ⟨j.val + 1, by omega⟩ t x)) id := by
  have : Fact (0 < 2 * Real.pi) := ⟨mul_pos zero_lt_two Real.pi_pos⟩
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨ϕ, c, hϕ_per, hϕ_sm, hode, _, ⟨M, hM_pos, hc_dec, hϕ_cos⟩, ⟨x₀, hx₀⟩, _, hmode1_ne⟩ :=
    WaveWitnesses.exists_steady_kawahara_wave
  obtain ⟨T₀, hT₀, hsol⟩ :=
    AnalyticPDE.exists_uniform_smooth_kawahara_hyperbolic_jet_of_cos c M hM_pos hc_dec
  have hϕ_eq_cos : (fun x ↦ ∑' n : ℕ, c n * Real.cos ((n : ℝ) * x)) = ϕ :=
    funext fun x ↦ (hϕ_cos x).symm
  let u₀ : AddCircle (2 * Real.pi) → ℝ := hϕ_per.lift
  let u : ℝ → AddCircle (2 * Real.pi) → ℝ := fun _ ↦ u₀
  obtain ⟨hu_cov, hu_wkp, hu₀_wkp, hlim⟩ := steady_kawahara_lift_props hϕ_per hϕ_sm hode
  have hper_sol (τ : ℝ) (hτ : 0 < τ) (j : Fin 5) (t : ℝ) :
      Function.Periodic ((hsol τ hτ).choose j t) (2 * Real.pi) :=
    (hsol τ hτ).choose_spec.2.1 j t
  let q : ℝ → Fin 5 → ℝ → AddCircle (2 * Real.pi) → ℝ := fun τ ↦
    if hτ : 0 < τ then fun j t ↦ (hper_sol τ hτ j t).lift else 0
  have hq_ent : ∀ τ > 0,
      IsKawaharaEntropySolution (2 * Real.pi) T₀ τ (kawaharaUnmodifiedInit u₀) (q τ) := by
    intro τ hτ
    simp only [q, hτ, ↓reduceDIte]
    obtain ⟨hsm, _, hinit, hp0, hp1, hp2, hp3, hp4⟩ := (hsol τ hτ).choose_spec
    refine isKawaharaEntropySolution_of_smooth_raw hT₀ hτ hsm (hper_sol τ hτ) (fun j y ↦ ?_)
      hp0 hp1 hp2 hp3 hp4
    rw [hinit j y, hϕ_eq_cos]
    fin_cases j <;> simp [u₀, spaceWeakDeriv_periodic_lift_kaw hϕ_per hϕ_sm]
  have hu₀_cont : Continuous u₀ := by
    rw [continuous_coinduced_dom]
    convert hϕ_sm.continuous
    ext y
    exact (hϕ_per.lift_coe y).symm
  refine ⟨T₀, u₀, u, q, hT₀, hu_wkp, hu₀_wkp, hu₀_cont, ⟨(x₀ : AddCircle (2 * Real.pi)), by
    dsimp only [u₀]; rw [← QuotientAddGroup.mk_zero, hϕ_per.lift_coe, hϕ_per.lift_coe]; exact hx₀⟩,
    hlim, hq_ent, ?_⟩
  intro hBigO
  obtain ⟨C₀, hC₀⟩ := hBigO.bound
  have hmem : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ‖linfL2Norm T₀ (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T₀ (fun t x ↦
          weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u t x -
            q τ ⟨j.val + 1, by omega⟩ t x)‖ ≤ C₀ * ‖id τ‖ := hC₀
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨δ, hδ_pos, hball⟩ := hmem
  let C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right C₀ 1)
  let A₀ : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), iteratedDeriv 2 ϕ x * Real.cos x
  have hA₀_pos : 0 < |A₀| := abs_pos.2 hmode1_ne
  let s2p : ℝ := Real.sqrt (2 * Real.pi)
  have hs2p_pos : 0 < s2p := Real.sqrt_pos.2 h2pi_pos
  let τ : ℝ := (1 / 2 : ℝ) * min (min δ (min (T₀ / 2) 1)) ((|A₀| / (10 * s2p * C)) ^ 2)
  have hτ_pos : 0 < τ := by positivity
  have hτ_lt_min : τ < min (min δ (min (T₀ / 2) 1)) ((|A₀| / (10 * s2p * C)) ^ 2) := by
    have hm : 0 < min (min δ (min (T₀ / 2) 1)) ((|A₀| / (10 * s2p * C)) ^ 2) := by positivity
    dsimp [τ]; linarith
  have hτ_δ : τ < δ := hτ_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hτ_T₀ : τ < T₀ / 2 :=
    hτ_lt_min.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hτ_le1 : τ ≤ 1 :=
    (hτ_lt_min.trans_le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))).le
  have hτ_amp : τ < (|A₀| / (10 * s2p * C)) ^ 2 := hτ_lt_min.trans_le (min_le_right _ _)
  have hE_le : linfL2Norm T₀ (fun t x ↦ u t x - q τ 0 t x) +
      ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T₀ (fun t x ↦
        weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u t x -
          q τ ⟨j.val + 1, by omega⟩ t x) ≤ C * τ := by
    have hb := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hτ_pos]; exact hτ_δ) hτ_pos
    have hnn : 0 ≤ linfL2Norm T₀ (fun t x ↦ u t x - q τ 0 t x) +
        ∑ j : Fin 3, Real.sqrt τ * linfL2Norm T₀ (fun t x ↦
          weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u t x -
            q τ ⟨j.val + 1, by omega⟩ t x) :=
      add_nonneg (linfL2Norm_nonneg _ _)
        (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (linfL2Norm_nonneg _ _))
    rw [Real.norm_of_nonneg hnn, id_eq, Real.norm_of_nonneg hτ_pos.le] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C₀ 1) hτ_pos.le)
  let qR : Fin 5 → ℝ → ℝ → ℝ := (hsol τ hτ_pos).choose
  obtain ⟨hq_sm, hq_per, hq_init, _, hpde1, _, _, hpde4⟩ := (hsol τ hτ_pos).choose_spec
  have hq_coe (j : Fin 5) (t y : ℝ) :
      q τ j t (y : AddCircle (2 * Real.pi)) = qR j t y := by
    simp only [q, hτ_pos, ↓reduceDIte]; exact (hper_sol τ hτ_pos j t).lift_coe y
  let e0 (t x : ℝ) : ℝ := qR 0 t x - ϕ x
  let e1 (t x : ℝ) : ℝ := qR 1 t x - iteratedDeriv 1 ϕ x
  let e3 (t x : ℝ) : ℝ := qR 3 t x - iteratedDeriv 3 ϕ x
  let e4 (t x : ℝ) : ℝ := qR 4 t x - (iteratedDeriv 4 ϕ x - iteratedDeriv 2 ϕ x)
  have he_c1_0 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e0 z.1 z.2) :=
    ((hq_sm 0).of_le (by simp)).sub ((hϕ_sm.of_le (by simp)).comp contDiff_snd)
  have he_c1_1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e1 z.1 z.2) :=
    ((hq_sm 1).of_le (by simp)).sub ((contDiff_one_iteratedDeriv_kaw hϕ_sm 1).comp contDiff_snd)
  have he_c1_3 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e3 z.1 z.2) :=
    ((hq_sm 3).of_le (by simp)).sub ((contDiff_one_iteratedDeriv_kaw hϕ_sm 3).comp contDiff_snd)
  have he_c1_4 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e4 z.1 z.2) :=
    ((hq_sm 4).of_le (by simp)).sub (((contDiff_one_iteratedDeriv_kaw hϕ_sm 4).sub
      (contDiff_one_iteratedDeriv_kaw hϕ_sm 2)).comp contDiff_snd)
  have hqτ_ent := (isKawaharaEntropySolution_iff.1 (hq_ent τ hτ_pos)) |>
    isGenKawaharaEntropySolution_iff.1
  have hsq_e0 (t : ℝ) (ht : t ∈ Icc 0 τ) :
      ∫ x in (0 : ℝ)..(2 * Real.pi), (e0 t x) ^ 2 ≤ (C * τ) ^ 2 := by
    let w0 : ℝ → AddCircle (2 * Real.pi) → ℝ := fun s z ↦ q τ 0 s z - u s z
    have hw0_mem : MemLinfL2 T₀ w0 :=
      memLinfL2_sub (hqτ_ent.memLinfL2 0) (by
        simpa [weakPartial_zero_zero] using memLinfL2_weakPartial_kaw hu_wkp (β := 0) (by omega))
    have hint_eq (s : ℝ) : (∫ z : AddCircle (2 * Real.pi), (w0 s z) ^ 2) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), (e0 s y) ^ 2 := by
      rw [integral_addCircle_eq_interval_kaw]
      exact intervalIntegral.integral_congr fun y _ ↦ by dsimp [w0, e0, u, u₀]; rw [hq_coe 0 s y]
    have hc0 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ (e0 z.1 z.2) ^ 2) := he_c1_0.pow 2
    have hcont : ContinuousAt (fun s ↦ ∫ z : AddCircle (2 * Real.pi), (w0 s z) ^ 2) t := by
      rw [funext hint_eq]; exact (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hc0 t).continuousAt
    have hlow := sqrt_integral_sq_le_linfL2Norm_of_continuousWithinAt_Ioi hw0_mem
      ⟨ht.1, ht.2.trans_lt (by linarith)⟩ hcont.continuousWithinAt
    rw [hint_eq t, linfL2Norm_sub_comm] at hlow
    have hle : Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi), (e0 t y) ^ 2) ≤ C * τ := by
      linarith [Finset.sum_nonneg (s := Finset.univ) fun (j : Fin 3) _ ↦
        mul_nonneg (Real.sqrt_nonneg τ) (linfL2Norm_nonneg T₀ (fun s z ↦
          weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u s z - q τ ⟨j.val + 1, by omega⟩ s z))]
    exact (Real.sq_sqrt (intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ ↦ sq_nonneg _)).symm
      ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  have hsq_ej (j : Fin 3) (t : ℝ) (ht : t ∈ Icc 0 τ) :
      ∫ x in (0 : ℝ)..(2 * Real.pi),
        (qR ⟨j.val + 1, by omega⟩ t x - iteratedDeriv (j.val + 1) ϕ x) ^ 2 ≤
        (C * Real.sqrt τ) ^ 2 := by
    let idx : Fin 5 := ⟨j.val + 1, by omega⟩
    let wj : ℝ → AddCircle (2 * Real.pi) → ℝ := fun s z ↦
      q τ idx s z - weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u s z
    have hwj_mem : MemLinfL2 T₀ wj :=
      memLinfL2_sub (hqτ_ent.memLinfL2 idx) (memLinfL2_weakPartial_kaw hu_wkp (by omega))
    have hwp_eq : weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u =
        iteratedPeriodicPartial 0 (j.val + 1) u :=
      weakPartial_eq_iteratedPeriodicPartial_of_contDiff (p := ⊤) hu_cov (by simp) (by omega)
    have hint_eq (s : ℝ) : (∫ z : AddCircle (2 * Real.pi), (wj s z) ^ 2) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), (qR idx s y - iteratedDeriv (j.val + 1) ϕ y) ^ 2 := by
      rw [integral_addCircle_eq_interval_kaw]
      exact intervalIntegral.integral_congr fun y _ ↦ by
        dsimp only [wj]; rw [hwp_eq, hq_coe idx s y,
          iteratedPeriodicPartial_steady_lift_kaw hϕ_per (j.val + 1) s y]
    have hcj : ContDiff ℝ 1
        (fun z : ℝ × ℝ ↦ (qR idx z.1 z.2 - iteratedDeriv (j.val + 1) ϕ z.2) ^ 2) :=
      (((hq_sm idx).of_le (by simp)).sub
        ((contDiff_one_iteratedDeriv_kaw hϕ_sm (j.val + 1)).comp contDiff_snd)).pow 2
    have hcont : ContinuousAt (fun s ↦ ∫ z : AddCircle (2 * Real.pi), (wj s z) ^ 2) t := by
      rw [funext hint_eq]; exact (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hcj t).continuousAt
    have hlow := sqrt_integral_sq_le_linfL2Norm_of_continuousWithinAt_Ioi hwj_mem
      ⟨ht.1, ht.2.trans_lt (by linarith)⟩ hcont.continuousWithinAt
    rw [hint_eq t, linfL2Norm_sub_comm] at hlow
    have hterm_le : Real.sqrt τ * linfL2Norm T₀ (fun s z ↦
        weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u s z - q τ idx s z) ≤ C * τ := by
      have hsingle := Finset.single_le_sum (f := fun i : Fin 3 ↦ Real.sqrt τ * linfL2Norm T₀
        (fun s z ↦ weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (i.val + 1) u s z -
          q τ ⟨i.val + 1, by omega⟩ s z))
        (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg τ) (linfL2Norm_nonneg _ _)) (Finset.mem_univ j)
      linarith [linfL2Norm_nonneg T₀ (fun s z ↦ u s z - q τ 0 s z)]
    have hmul_le : Real.sqrt τ * Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi),
        (qR idx t y - iteratedDeriv (j.val + 1) ϕ y) ^ 2) ≤ Real.sqrt τ * (C * Real.sqrt τ) := by
      calc _ ≤ Real.sqrt τ * linfL2Norm T₀ (fun s z ↦
            weakPartial (2 * Real.pi) T₀ ⊤ 5 0 (j.val + 1) u s z - q τ idx s z) :=
            mul_le_mul_of_nonneg_left hlow (Real.sqrt_nonneg τ)
        _ ≤ C * τ := hterm_le
        _ = Real.sqrt τ * (C * Real.sqrt τ) := by
            conv_lhs => rw [← Real.mul_self_sqrt hτ_pos.le]
            ring
    have hle : Real.sqrt (∫ y in (0 : ℝ)..(2 * Real.pi),
        (qR idx t y - iteratedDeriv (j.val + 1) ϕ y) ^ 2) ≤ C * Real.sqrt τ :=
      le_of_mul_le_mul_left hmul_le (Real.sqrt_pos.2 hτ_pos)
    exact (Real.sq_sqrt (intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ ↦ sq_nonneg _)).symm
      ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2
  let a1 (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), e1 t x * Real.cos x
  let a4 (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), e4 t x * Real.cos x
  let b0 (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), e0 t x * Real.sin x
  let b1 (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), e1 t x * Real.sin x
  let b3 (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi), e3 t x * Real.sin x
  have ha4_zero : a4 0 = A₀ := intervalIntegral.integral_congr fun x _ ↦ by
    dsimp [a4, e4, A₀, qR]
    rw [hq_init 4 x, show (4 : Fin 5).val = 4 from rfl, hϕ_eq_cos]; ring
  have ha1_zero : a1 0 = 0 := by
    have h0 : ∀ x, e1 0 x * Real.cos x = 0 := fun x ↦ by
      dsimp [e1, qR]
      rw [hq_init 1 x, show (1 : Fin 5).val = 1 from rfl, hϕ_eq_cos]; ring
    simp [a1, h0]
  have htau_le_sqrt : τ ≤ Real.sqrt τ := by
    conv_lhs => rw [← Real.mul_self_sqrt hτ_pos.le]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg τ) (by simpa using Real.sqrt_le_sqrt hτ_le1)
  have hb0_bd (t : ℝ) (ht : t ∈ Icc 0 τ) : |b0 t| ≤ s2p * C * Real.sqrt τ := by
    have h := abs_trig_proj_le_of_sq_integral_le (f := e0 t)
      (he_c1_0.continuous.comp (continuous_const.prodMk continuous_id)) Real.continuous_sin
      Real.abs_sin_le_one (mul_pos hC_pos hτ_pos) (hsq_e0 t ht)
    change |b0 t| ≤ s2p * (C * τ) at h
    nlinarith [mul_pos hs2p_pos hC_pos, htau_le_sqrt]
  have ha1_bd (t : ℝ) (ht : t ∈ Icc 0 τ) : |a1 t| ≤ s2p * C * Real.sqrt τ :=
    (abs_trig_proj_le_of_sq_integral_le (f := e1 t)
      (he_c1_1.continuous.comp (continuous_const.prodMk continuous_id)) Real.continuous_cos
      Real.abs_cos_le_one (mul_pos hC_pos (Real.sqrt_pos.2 hτ_pos)) (hsq_ej 0 t ht)).trans_eq
      (by dsimp [s2p]; ring)
  have hb1_bd (t : ℝ) (ht : t ∈ Icc 0 τ) : |b1 t| ≤ s2p * C * Real.sqrt τ :=
    (abs_trig_proj_le_of_sq_integral_le (f := e1 t)
      (he_c1_1.continuous.comp (continuous_const.prodMk continuous_id)) Real.continuous_sin
      Real.abs_sin_le_one (mul_pos hC_pos (Real.sqrt_pos.2 hτ_pos)) (hsq_ej 0 t ht)).trans_eq
      (by dsimp [s2p]; ring)
  have hb3_bd (t : ℝ) (ht : t ∈ Icc 0 τ) : |b3 t| ≤ s2p * C * Real.sqrt τ :=
    (abs_trig_proj_le_of_sq_integral_le (f := e3 t)
      (he_c1_3.continuous.comp (continuous_const.prodMk continuous_id)) Real.continuous_sin
      Real.abs_sin_le_one (mul_pos hC_pos (Real.sqrt_pos.2 hτ_pos)) (hsq_ej 2 t ht)).trans_eq
      (by dsimp [s2p]; ring)
  have hc1_e4_cos : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e4 z.1 z.2 * Real.cos z.2) :=
    he_c1_4.mul (Real.contDiff_cos.comp contDiff_snd)
  have hc1_e1_cos : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e1 z.1 z.2 * Real.cos z.2) :=
    he_c1_1.mul (Real.contDiff_cos.comp contDiff_snd)
  have hc1_e0_sin : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e0 z.1 z.2 * Real.sin z.2) :=
    he_c1_0.mul (Real.contDiff_sin.comp contDiff_snd)
  have hc1_e1_sin : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e1 z.1 z.2 * Real.sin z.2) :=
    he_c1_1.mul (Real.contDiff_sin.comp contDiff_snd)
  have hc1_e3_sin : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ e3 z.1 z.2 * Real.sin z.2) :=
    he_c1_3.mul (Real.contDiff_sin.comp contDiff_snd)
  have hd_a4 (t : ℝ) (ht : t ∈ Icc 0 τ) :
      HasDerivAt (fun s ↦ τ * a4 s) (b0 t - a1 t) t := by
    have htT : t ∈ Icc 0 T₀ := ⟨ht.1, ht.2.trans (by linarith)⟩
    have hd_int := (hasDerivAt_intervalIntegral_c1 h2pi_pos.le
      (G := fun s y ↦ e4 s y * Real.cos y) hc1_e4_cos t).const_mul τ
    refine hd_int.congr_deriv ?_
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ y in (0 : ℝ)..(2 * Real.pi),
        τ * deriv (fun s ↦ e4 s y * Real.cos y) t) =
        ∫ y in (0 : ℝ)..(2 * Real.pi), (deriv (e0 t) y * Real.cos y - e1 t y * Real.cos y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hdt4 : deriv (fun s ↦ e4 s y * Real.cos y) t =
          deriv (fun s ↦ qR 4 s y) t * Real.cos y := by
        have hdq : HasDerivAt (fun s ↦ qR 4 s y) (deriv (fun s ↦ qR 4 s y) t) t :=
          (((hq_sm 4).of_le (by simp)).comp
            (contDiff_id.prodMk (contDiff_const (c := y)))
            |>.differentiable one_ne_zero t).hasDerivAt
        exact ((hdq.sub_const (iteratedDeriv 4 ϕ y - iteratedDeriv 2 ϕ y)).mul_const
          (Real.cos y)).congr_deriv (by ring) |>.deriv
      have hdx0 : deriv (e0 t) y = deriv (fun r ↦ qR 0 t r) y - iteratedDeriv 1 ϕ y := by
        have hdq : HasDerivAt (fun r ↦ qR 0 t r) (deriv (fun r ↦ qR 0 t r) y) y :=
          (((hq_sm 0).of_le (by simp)).comp
            ((contDiff_const (c := t)).prodMk contDiff_id)
            |>.differentiable one_ne_zero y).hasDerivAt
        have hdϕ : HasDerivAt ϕ (iteratedDeriv 1 ϕ y) y := by
          rw [iteratedDeriv_one]; exact (hϕ_sm.differentiable (by simp) y).hasDerivAt
        exact (hdq.sub hdϕ).deriv
      rw [hdt4, hdx0]; dsimp [e1]; linear_combination Real.cos y * hpde4 t htT y
    have he0_c1 : ContDiff ℝ 1 (e0 t) := he_c1_0.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have he0_per : Function.Periodic (e0 t) (2 * Real.pi) := fun y ↦ by
      dsimp [e0, qR]; rw [hq_per 0 t y, hϕ_per y]
    rw [hcongr, intervalIntegral.integral_sub
      (ii_of_cont 0 (2 * Real.pi) (f := fun y ↦ deriv (e0 t) y * Real.cos y)
        ((he0_c1.continuous_deriv le_rfl).mul Real.continuous_cos))
      (ii_of_cont 0 (2 * Real.pi) (f := fun y ↦ e1 t y * Real.cos y)
        ((he_c1_1.continuous.comp (continuous_const.prodMk continuous_id)).mul
          Real.continuous_cos)),
      integral_deriv_mul_cos_eq_sin he0_c1 he0_per]
  have hd_a1 (t : ℝ) (ht : t ∈ Icc 0 τ) :
      HasDerivAt (fun s ↦ τ * a1 s) (a4 t + b1 t - b3 t) t := by
    have htT : t ∈ Icc 0 T₀ := ⟨ht.1, ht.2.trans (by linarith)⟩
    have hd_int := (hasDerivAt_intervalIntegral_c1 h2pi_pos.le
      (G := fun s y ↦ e1 s y * Real.cos y) hc1_e1_cos t).const_mul τ
    refine hd_int.congr_deriv ?_
    rw [← intervalIntegral.integral_const_mul]
    have hcongr : (∫ y in (0 : ℝ)..(2 * Real.pi),
        τ * deriv (fun s ↦ e1 s y * Real.cos y) t) =
        ∫ y in (0 : ℝ)..(2 * Real.pi),
          ((e4 t y * Real.cos y + deriv (e1 t) y * Real.cos y) - deriv (e3 t) y * Real.cos y) := by
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hdt1 : deriv (fun s ↦ e1 s y * Real.cos y) t =
          deriv (fun s ↦ qR 1 s y) t * Real.cos y := by
        have hdq : HasDerivAt (fun s ↦ qR 1 s y) (deriv (fun s ↦ qR 1 s y) t) t :=
          (((hq_sm 1).of_le (by simp)).comp
            (contDiff_id.prodMk (contDiff_const (c := y)))
            |>.differentiable one_ne_zero t).hasDerivAt
        exact ((hdq.sub_const (iteratedDeriv 1 ϕ y)).mul_const (Real.cos y)).congr_deriv
          (by ring) |>.deriv
      have hdx1 : deriv (e1 t) y = deriv (fun r ↦ qR 1 t r) y - iteratedDeriv 2 ϕ y := by
        have hdq : HasDerivAt (fun r ↦ qR 1 t r) (deriv (fun r ↦ qR 1 t r) y) y :=
          (((hq_sm 1).of_le (by simp)).comp
            ((contDiff_const (c := t)).prodMk contDiff_id)
            |>.differentiable one_ne_zero y).hasDerivAt
        have hdϕ : HasDerivAt (iteratedDeriv 1 ϕ) (iteratedDeriv 2 ϕ y) y := by
          rw [iteratedDeriv_succ (n := 1)]
          exact (hϕ_sm.differentiable_iteratedDeriv 1
            (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top 1))).differentiableAt.hasDerivAt
        exact (hdq.sub hdϕ).deriv
      have hdx3 : deriv (e3 t) y = deriv (fun r ↦ qR 3 t r) y - iteratedDeriv 4 ϕ y := by
        have hdq : HasDerivAt (fun r ↦ qR 3 t r) (deriv (fun r ↦ qR 3 t r) y) y :=
          (((hq_sm 3).of_le (by simp)).comp
            ((contDiff_const (c := t)).prodMk contDiff_id)
            |>.differentiable one_ne_zero y).hasDerivAt
        have hdϕ : HasDerivAt (iteratedDeriv 3 ϕ) (iteratedDeriv 4 ϕ y) y := by
          rw [iteratedDeriv_succ (n := 3)]
          exact (hϕ_sm.differentiable_iteratedDeriv 3
            (WithTop.coe_lt_coe.2 (WithTop.coe_lt_top 3))).differentiableAt.hasDerivAt
        exact (hdq.sub hdϕ).deriv
      rw [hdt1, hdx1, hdx3]; dsimp [e4]; linear_combination Real.cos y * hpde1 t htT y
    have he1_c1 : ContDiff ℝ 1 (e1 t) := he_c1_1.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have he3_c1 : ContDiff ℝ 1 (e3 t) := he_c1_3.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have he1_per : Function.Periodic (e1 t) (2 * Real.pi) := fun y ↦ by
      dsimp [e1, qR]; rw [hq_per 1 t y, periodic_iteratedDeriv_kaw hϕ_per 1 y]
    have he3_per : Function.Periodic (e3 t) (2 * Real.pi) := fun y ↦ by
      dsimp [e3, qR]; rw [hq_per 3 t y, periodic_iteratedDeriv_kaw hϕ_per 3 y]
    have ci4 := ii_of_cont 0 (2 * Real.pi) (f := fun y ↦ e4 t y * Real.cos y)
      ((he_c1_4.continuous.comp (continuous_const.prodMk continuous_id)).mul Real.continuous_cos)
    have ci1 := ii_of_cont 0 (2 * Real.pi) (f := fun y ↦ deriv (e1 t) y * Real.cos y)
      ((he1_c1.continuous_deriv le_rfl).mul Real.continuous_cos)
    have ci3 := ii_of_cont 0 (2 * Real.pi) (f := fun y ↦ deriv (e3 t) y * Real.cos y)
      ((he3_c1.continuous_deriv le_rfl).mul Real.continuous_cos)
    have ci41 : IntervalIntegrable (fun y ↦ e4 t y * Real.cos y + deriv (e1 t) y * Real.cos y)
        volume 0 (2 * Real.pi) := ci4.add ci1
    rw [hcongr, intervalIntegral.integral_sub ci41 ci3,
      intervalIntegral.integral_add ci4 ci1, integral_deriv_mul_cos_eq_sin he1_c1 he1_per,
      integral_deriv_mul_cos_eq_sin he3_c1 he3_per]
  have hcont_b0 : Continuous b0 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hc1_e0_sin s).continuousAt
  have hcont_a1 : Continuous a1 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hc1_e1_cos s).continuousAt
  have hcont_a4 : Continuous a4 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hc1_e4_cos s).continuousAt
  have hcont_b1 : Continuous b1 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hc1_e1_sin s).continuousAt
  have hcont_b3 : Continuous b3 := continuous_iff_continuousAt.2 fun s ↦
    (hasDerivAt_intervalIntegral_c1 h2pi_pos.le hc1_e3_sin s).continuousAt
  have ha4_diff (s : ℝ) (hs : s ∈ Icc 0 τ) :
      |a4 s - A₀| ≤ 2 * s2p * C * Real.sqrt τ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := s)
      (fun t ht ↦ hd_a4 t (by rw [uIcc_of_le hs.1] at ht; exact ⟨ht.1, ht.2.trans hs.2⟩))
      (ii_of_cont 0 s (f := fun t ↦ b0 t - a1 t) (hcont_b0.sub hcont_a1))
    rw [ha4_zero] at hftc
    have hbd := abs_intervalIntegral_le_of_Icc (B := 2 * s2p * C * Real.sqrt τ) hs.1
      (f := fun t ↦ b0 t - a1 t) (hcont_b0.sub hcont_a1) fun t ht ↦ by
        have htτ : t ∈ Icc 0 τ := ⟨ht.1, ht.2.trans hs.2⟩
        linarith [abs_sub_le_add_abs (b0 t) (a1 t), hb0_bd t htτ, ha1_bd t htτ]
    have hmul : τ * |a4 s - A₀| ≤ τ * (2 * s2p * C * Real.sqrt τ) := by
      have h1 : |τ * a4 s - τ * A₀| = τ * |a4 s - A₀| := by
        rw [← mul_sub, abs_mul, abs_of_pos hτ_pos]
      rw [← h1, ← hftc]
      exact hbd.trans (mul_le_mul_of_nonneg_right hs.2 (by positivity))
    exact le_of_mul_le_mul_left hmul hτ_pos
  have hint_a4 : |∫ t in (0 : ℝ)..τ, a4 t| ≤ 3 * s2p * C * τ * Real.sqrt τ := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := τ)
      (fun t ht ↦ hd_a1 t (by rwa [uIcc_of_le hτ_pos.le] at ht))
      (ii_of_cont 0 τ (f := fun t ↦ a4 t + b1 t - b3 t) ((hcont_a4.add hcont_b1).sub hcont_b3))
    rw [ha1_zero, mul_zero, sub_zero, show (fun t ↦ a4 t + b1 t - b3 t) =
        fun t ↦ a4 t + (b1 t - b3 t) by ext; ring,
      intervalIntegral.integral_add (hcont_a4.intervalIntegrable 0 τ)
        (ii_of_cont 0 τ (f := fun t ↦ b1 t - b3 t) (hcont_b1.sub hcont_b3))] at hftc
    have hrem_bd := abs_intervalIntegral_le_of_Icc (B := 2 * s2p * C * Real.sqrt τ) hτ_pos.le
      (f := fun t ↦ b1 t - b3 t) (hcont_b1.sub hcont_b3) fun t ht ↦ by
        linarith [abs_sub_le_add_abs (b1 t) (b3 t), hb1_bd t ht, hb3_bd t ht]
    have ha1_τ : |τ * a1 τ| ≤ s2p * C * τ * Real.sqrt τ := by
      rw [abs_mul, abs_of_pos hτ_pos]
      nlinarith [ha1_bd τ ⟨hτ_pos.le, le_rfl⟩]
    have heq : (∫ t in (0 : ℝ)..τ, a4 t) =
        τ * a1 τ - ∫ t in (0 : ℝ)..τ, (b1 t - b3 t) := by linarith
    rw [heq]
    linarith [abs_sub_le_add_abs (τ * a1 τ) (∫ t in (0 : ℝ)..τ, (b1 t - b3 t))]
  have hint_diff : |∫ t in (0 : ℝ)..τ, (a4 t - A₀)| ≤ 2 * s2p * C * τ * Real.sqrt τ :=
    (abs_intervalIntegral_le_of_Icc hτ_pos.le (f := fun t ↦ a4 t - A₀)
      (hcont_a4.sub continuous_const) ha4_diff).trans_eq (by ring)
  have htau_A0_eq : τ * A₀ =
      (∫ t in (0 : ℝ)..τ, a4 t) - ∫ t in (0 : ℝ)..τ, (a4 t - A₀) := by
    rw [intervalIntegral.integral_sub (hcont_a4.intervalIntegrable 0 τ) intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have htau_A0_le : τ * |A₀| ≤ 5 * s2p * C * τ * Real.sqrt τ := by
    have h1 : |τ * A₀| = τ * |A₀| := by rw [abs_mul, abs_of_pos hτ_pos]
    rw [← h1, htau_A0_eq]
    linarith [abs_sub_le_add_abs (∫ t in (0 : ℝ)..τ, a4 t) (∫ t in (0 : ℝ)..τ, (a4 t - A₀)),
      hint_a4, hint_diff]
  have hA0_le : |A₀| ≤ 5 * s2p * C * Real.sqrt τ :=
    le_of_mul_le_mul_left (htau_A0_le.trans_eq (by ring)) hτ_pos
  have hsqrt_amp : Real.sqrt τ < |A₀| / (10 * s2p * C) :=
    (Real.sqrt_lt_sqrt hτ_pos.le hτ_amp).trans_eq (Real.sqrt_sq (by positivity))
  have h5_lt : 5 * s2p * C * Real.sqrt τ < |A₀| / 2 := by
    calc 5 * s2p * C * Real.sqrt τ
        < 5 * s2p * C * (|A₀| / (10 * s2p * C)) :=
          mul_lt_mul_of_pos_left hsqrt_amp (by positivity)
      _ = |A₀| / 2 := by field_simp [hs2p_pos.ne', hC_pos.ne']; ring
  linarith

end Papers.arxiv_2508_04112
