module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.Flows

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Square Loss and Single-Neuron Squared-ReLU Zero-KKT Trapping (`ex_not_escape`)

Formalization of the canonical square loss `sqLoss` verifying `IsSmoothConvexLoss` and pointwise
lower boundedness, together with Lemma `\label{ex_not_escape}` from Appendix
`\label{additonal_results}` of Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `sqLoss`, `sqLoss_hasDerivAt`, `deriv_sqLoss`, `isSmoothConvexLoss_sqLoss`, `sqLoss_bddBelow`:
  square loss $\ell(p, q) = (p - q)^2$ satisfying `IsSmoothConvexLoss` and lower boundedness.
* `squaredReLU`, `squaredReLU_hasGradientAt`, `squaredReLU_gradient_eq`,
  `squaredReLU_isPosHomogNetwork`: single-neuron squared-ReLU network
  $\mathcal{H}(z; w) = \max(0, \langle w, z \rangle)^2$.
* `ex_not_escape`, `ex_not_escape_witness`: stationary origin-trapping at a zero-KKT direction
  and its 2D intended-domain witness.

## Source correspondence

* `sample.tex`:
  - Square loss: `sqLoss`, `isSmoothConvexLoss_sqLoss`.
  - Lem. `\label{ex_not_escape}` (lines 2569–2576): `ex_not_escape`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

section SquareLossAndZeroKKT

/-- Square loss $\ell(p, q) = (p - q)^2$. -/
def sqLoss (p q : ℝ) : ℝ := (p - q) ^ 2

theorem sqLoss_def (p q : ℝ) : sqLoss p q = (p - q) ^ 2 := rfl

@[simp, grind =]
theorem sqLoss_apply (p q : ℝ) : sqLoss p q = (p - q) ^ 2 := rfl

theorem sqLoss_hasDerivAt (p q : ℝ) : HasDerivAt (fun u ↦ sqLoss u q) (2 * (p - q)) p := by
  have hd : HasDerivAt (fun u : ℝ ↦ (u - q) ^ 2) (((2 : ℕ) : ℝ) * (p - q) ^ (2 - 1) * 1) p :=
    ((hasDerivAt_id' p).sub_const q).pow 2
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  norm_num

theorem deriv_sqLoss (p q : ℝ) : deriv (fun u ↦ sqLoss u q) p = 2 * (p - q) :=
  (sqLoss_hasDerivAt p q).deriv

theorem isSmoothConvexLoss_sqLoss {n : ℕ} (y : Fin n → ℝ) :
    IsSmoothConvexLoss sqLoss y := by
  refine IsSmoothConvexLoss.of_contDiff_two (K := 2) zero_lt_two ?_ ?_ ?_
  · intro i
    have hcd : ContDiff ℝ 2 (fun u : ℝ ↦ (u - y i) ^ 2) := (contDiff_id.sub contDiff_const).pow 2
    simpa only [sqLoss_def] using hcd
  · intro i p
    have hfun : (deriv fun u ↦ sqLoss u (y i)) = fun u : ℝ ↦ 2 * (u - y i) := by
      funext u; exact deriv_sqLoss u (y i)
    rw [hfun]
    have hd : HasDerivAt (fun u : ℝ ↦ 2 * (u - y i)) 2 p := by
      simpa only [mul_one] using ((hasDerivAt_id' p).sub_const (y i)).const_mul 2
    rw [hd.deriv, abs_of_pos zero_lt_two]
  · intro i p q
    simp only [deriv_sqLoss]
    nlinarith [sq_nonneg (p - q)]

theorem sqLoss_bddBelow (q : ℝ) : BddBelow (Set.range fun p ↦ sqLoss p q) :=
  ⟨0, by rintro _ ⟨p, rfl⟩; exact sq_nonneg _⟩

/-- Single-neuron squared-ReLU network $\mathcal{H}(z; w) = \max(0, \langle w, z \rangle)^2$. -/
noncomputable def squaredReLU {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (max 0 ⟪w, z⟫_ℝ) ^ 2

theorem squaredReLU_def {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    squaredReLU z w = (max 0 ⟪w, z⟫_ℝ) ^ 2 := rfl

@[simp, grind =]
theorem squaredReLU_apply {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    squaredReLU z w = (max 0 ⟪w, z⟫_ℝ) ^ 2 := rfl

private lemma hasDerivAt_max_zero_sq (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max 0 t) ^ 2) (2 * max 0 u) u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ 2) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.mem_of_superset (Iio_mem_nhds hlt) fun t ht ↦ by
        change (max 0 t) ^ 2 = 0
        rw [max_eq_left (Set.mem_Iio.mp ht).le, zero_pow two_ne_zero]
    rw [max_eq_left hlt.le, mul_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hbd : ∀ y : ℝ, y ≠ 0 → ‖slope (fun t : ℝ ↦ (max 0 t) ^ 2) 0 y‖ ≤ |y| := fun y hy ↦ by
      rw [slope_def_field, max_self, zero_pow two_ne_zero, sub_zero, sub_zero, Real.norm_eq_abs,
        abs_div, abs_pow]
      by_cases hy0 : 0 ≤ y
      · rw [max_eq_right hy0, abs_of_nonneg hy0, sq, mul_div_cancel_right₀ y hy]
      · rw [max_eq_left (le_of_not_ge hy0), abs_zero, zero_pow two_ne_zero, zero_div]
        exact abs_nonneg _
    have hlim : Tendsto (fun y : ℝ ↦ |y|) (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun y : ℝ ↦ |y|) (𝓝[≠] 0) (𝓝 |(0 : ℝ)|) :=
        (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      rwa [abs_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (mem_of_superset self_mem_nhdsWithin hbd)
  · have hev : (fun t : ℝ ↦ (max 0 t) ^ 2) =ᶠ[𝓝 u] fun t ↦ t ^ 2 :=
      Filter.mem_of_superset (Ioi_mem_nhds hgt) fun t ht ↦ by
        change (max 0 t) ^ 2 = t ^ 2
        rw [max_eq_right (Set.mem_Ioi.mp ht).le]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u :=
      (hasDerivAt_pow 2 u).congr_deriv (by norm_num)
    rw [max_eq_right hgt.le]
    exact hd.congr_of_eventuallyEq hev

theorem squaredReLU_hasGradientAt {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (squaredReLU z) ((2 * max 0 ⟪w, z⟫_ℝ) • z) w := by
  have hlin : (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ) =
      (innerSL ℝ z : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) := by
    ext u; exact real_inner_comm z u
  have hdot : HasGradientAt (fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ) z w := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hf : HasFDerivAt (innerSL ℝ z : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
        (innerSL ℝ z : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) w :=
      (innerSL ℝ z).hasFDerivAt
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) z = innerSL ℝ z := by
      ext v; simp
    rw [hlin, ← hdual]; exact hf
  have hc := (hasDerivAt_max_zero_sq ⟪w, z⟫_ℝ).comp_hasGradientAt
    (g := fun u : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z⟫_ℝ) hdot
  change HasGradientAt (fun u ↦ (max 0 ⟪u, z⟫_ℝ) ^ 2) ((2 * max 0 ⟪w, z⟫_ℝ) • z) w
  simpa only [Function.comp_def] using hc

theorem squaredReLU_gradient_eq {d : ℕ} (z w : EuclideanSpace ℝ (Fin d)) :
    ∇ (squaredReLU z) w = (2 * max 0 ⟪w, z⟫_ℝ) • z :=
  (squaredReLU_hasGradientAt z w).gradient

theorem squaredReLU_isPosHomogNetwork {d : ℕ} :
    IsPosHomogNetwork (squaredReLU (d := d)) 2 where
  deg_ge_two := le_rfl
  posHomog z c hc w := by
    simp only [squaredReLU_apply, real_inner_smul_left, Real.rpow_two]
    have hmax : max 0 (c * ⟪w, z⟫_ℝ) = c * max 0 ⟪w, z⟫_ℝ := by
      by_cases h : 0 ≤ ⟪w, z⟫_ℝ
      · rw [max_eq_right h, max_eq_right (mul_nonneg hc.le h)]
      · rw [max_eq_left (le_of_not_ge h),
          max_eq_left (mul_nonpos_of_nonneg_of_nonpos hc.le (le_of_not_ge h)), mul_zero]
    rw [hmax, mul_pow]
  differentiable z w := (squaredReLU_hasGradientAt z w).differentiableAt
  locallyLipschitz_grad z := by
    have heq : (fun w ↦ ∇ (squaredReLU z) w) = fun w ↦ (2 * max 0 ⟪w, z⟫_ℝ) • z :=
      funext (squaredReLU_gradient_eq z)
    rw [heq]
    have hlip : LipschitzWith ⟨2 * ‖z‖ ^ 2, by positivity⟩
        (fun w : EuclideanSpace ℝ (Fin d) ↦ (2 * max 0 ⟪w, z⟫_ℝ) • z) :=
      LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
        have hmax : |max 0 ⟪w₁, z⟫_ℝ - max 0 ⟪w₂, z⟫_ℝ| ≤ |⟪w₁, z⟫_ℝ - ⟪w₂, z⟫_ℝ| := by
          rcases le_total 0 ⟪w₁, z⟫_ℝ with h1 | h1 <;> rcases le_total 0 ⟪w₂, z⟫_ℝ with h2 | h2
          · rw [max_eq_right h1, max_eq_right h2]
          · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1,
              abs_of_nonneg (by linarith)]
            linarith
          · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
              abs_of_nonpos (by linarith)]
            linarith
          · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
            exact abs_nonneg _
        have hinner : |⟪w₁, z⟫_ℝ - ⟪w₂, z⟫_ℝ| ≤ ‖w₁ - w₂‖ * ‖z‖ := by
          rw [← inner_sub_left]; exact abs_real_inner_le_norm (w₁ - w₂) z
        calc |2 * max 0 ⟪w₁, z⟫_ℝ - 2 * max 0 ⟪w₂, z⟫_ℝ| * ‖z‖
            = 2 * |max 0 ⟪w₁, z⟫_ℝ - max 0 ⟪w₂, z⟫_ℝ| * ‖z‖ := by
                rw [← mul_sub, abs_mul, abs_of_pos zero_lt_two]
          _ ≤ 2 * (‖w₁ - w₂‖ * ‖z‖) * ‖z‖ := by gcongr; exact hmax.trans hinner
          _ = 2 * ‖z‖ ^ 2 * ‖w₁ - w₂‖ := by ring
    exact hlip.locallyLipschitz

/-- **Lemma `ex_not_escape`** (`sample.tex` `\label{ex_not_escape}`): for the single-neuron
squared-ReLU network, any unit vector `w_*` with `⟪w_*, x_i⟫ < 0` for all `i` is a first-order
zero KKT point (`N(w_*) = 0`), and `gfSol (δ • w_*)` remains constant at `δ • w_*` for all `t ≥ 0`.
-/
theorem ex_not_escape {d n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    {ℓ : ℝ → ℝ → ℝ} (hℓ : IsSmoothConvexLoss ℓ y)
    {wstar : EuclideanSpace ℝ (Fin d)} (hwstar : ‖wstar‖ = 1)
    (hneg : ∀ i : Fin n, ⟪wstar, x i⟫_ℝ < 0) :
    IsFirstOrderKKT (neuralCorrelation (squaredReLU (d := d)) x y ℓ) wstar ∧
      neuralCorrelation (squaredReLU (d := d)) x y ℓ wstar = 0 ∧
      ∀ {δ : ℝ}, 0 ≤ δ →
        gfMaxTime (squaredReLU (d := d)) x y ℓ (δ • wstar) = ⊤ ∧
          ∀ {t : ℝ}, 0 ≤ t →
            gfSol (squaredReLU (d := d)) x y ℓ (δ • wstar) t = δ • wstar := by
  have hH : IsPosHomogNetwork (squaredReLU (d := d)) 2 := squaredReLU_isPosHomogNetwork
  have hN0 : neuralCorrelation (squaredReLU (d := d)) x y ℓ wstar = 0 := by
    rw [neuralCorrelation_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp only [squaredReLU_apply, max_eq_left (hneg i).le, zero_pow two_ne_zero, mul_zero]
  have hg0 : ∇ (neuralCorrelation (squaredReLU (d := d)) x y ℓ) wstar = 0 := by
    rw [neuralCorrelation_gradient_eq hH x y ℓ wstar]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [squaredReLU_gradient_eq, max_eq_left (hneg i).le, mul_zero, zero_smul, smul_zero]
  refine ⟨⟨hwstar, 0, by rw [hg0, mul_zero, zero_smul]⟩, hN0, fun {δ} hδ ↦ ?_⟩
  have hstat : -trainingLossGrad (squaredReLU (d := d)) x y ℓ (δ • wstar) = 0 := by
    rw [neg_eq_zero, trainingLossGrad_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hinner : ⟪δ • wstar, x i⟫_ℝ ≤ 0 := by
      rw [real_inner_smul_left]
      exact mul_nonpos_of_nonneg_of_nonpos hδ (hneg i).le
    rw [squaredReLU_gradient_eq, max_eq_left hinner, mul_zero, zero_smul, smul_zero]
  have hv := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  have hloc : ∀ T : ℝ, 0 ≤ T →
      ODE.IsLocalForwardODESol (fun w ↦ -trainingLossGrad (squaredReLU (d := d)) x y ℓ w)
        univ (δ • wstar) T (fun _ ↦ δ • wstar) := fun T hT ↦
    ⟨hT, rfl, fun _ _ ↦ mem_univ _, fun s _ ↦ by
      simpa only [hstat] using (hasDerivWithinAt_const s (Icc 0 T) (δ • wstar))⟩
  have hmax : gfMaxTime (squaredReLU (d := d)) x y ℓ (δ • wstar) = ⊤ := by
    by_contra hne
    cases hm : gfMaxTime (squaredReLU (d := d)) x y ℓ (δ • wstar) with
    | top => exact hne hm
    | coe Tm =>
      have hpos := (maximalForwardSol_isIco hv (δ • wstar) hm).1
      have hlt := (maximalForwardSol_eqOn_of_isLocalForwardODESol hv (hloc Tm hpos.le)).1
      change (Tm : WithTop ℝ) < gfMaxTime (squaredReLU (d := d)) x y ℓ (δ • wstar) at hlt
      rw [hm] at hlt
      exact (lt_irrefl (Tm : WithTop ℝ)) hlt
  refine ⟨hmax, fun {t} ht ↦ ?_⟩
  have heq := (maximalForwardSol_eqOn_of_isLocalForwardODESol hv (hloc t ht)).2 ⟨ht, le_rfl⟩
  exact heq.symm

/-- Non-degenerate 2D intended-domain witness inhabiting `ex_not_escape`. -/
theorem ex_not_escape_witness :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![-1, 1]]
    let y : Fin 1 → ℝ := ![1]
    let wstar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    IsFirstOrderKKT (neuralCorrelation (squaredReLU (d := 2)) x y sqLoss) wstar ∧
      neuralCorrelation (squaredReLU (d := 2)) x y sqLoss wstar = 0 ∧
      ∀ {δ : ℝ}, 0 ≤ δ → ∀ {t : ℝ}, 0 ≤ t →
        gfSol (squaredReLU (d := 2)) x y sqLoss (δ • wstar) t = δ • wstar := by
  intro x y wstar
  have hwstar : ‖wstar‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [wstar]
  have hneg : ∀ i : Fin 1, ⟪wstar, x i⟫_ℝ < 0 := fun i ↦ by
    fin_cases i
    simp [wstar, x, PiLp.inner_apply]
  obtain ⟨hkkt, hN0, hflow⟩ := ex_not_escape x y (isSmoothConvexLoss_sqLoss y) hwstar hneg
  exact ⟨hkkt, hN0, fun {δ} hδ {t} ht ↦ (hflow hδ).2 ht⟩

end SquareLossAndZeroKKT

end Papers.arxiv_2502_15952
