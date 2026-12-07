module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingliang Du, Hua Wang, "Homogeneous
   fractional integral operators on weighted Lebesgue, Morrey and Campanato spaces",
   arXiv:2510.00426v1, https://arxiv.org/abs/2510.00426. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00426.Defs

import Papers.arxiv_2510_00426.OperatorBounds
import Papers.arxiv_2510_00426.WeightLemmas
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Counterexamples and Joint Intended-Domain Witnesses

Concrete counterexamples on $\mathbb{R}^2$ documenting three global-integrability discrepancies in
the source paper, together with non-vacuous joint intended-domain witnesses (using a non-constant
angular kernel $\Omega \in \mathfrak{D}_{4;\beta}$ and non-constant Euclidean power weights)
satisfying all hypotheses of Theorem 2.3 and Theorem 2.5 simultaneously, proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2510_00426.memWeightedLp_one_add_norm_inv`,
  `Papers.arxiv_2510_00426.memWeightedMorrey_one_add_norm_inv`,
  `Papers.arxiv_2510_00426.not_integrable_one_add_norm_inv`,
  `Papers.arxiv_2510_00426.not_integrable_unmodified_kernel_one_add_norm_inv`:
  the function $f(y) = (1 + |y|)^{-1}$ lies in $L^3(\mathbb{R}^2)$ and
  $\mathcal{M}^{3/2, 1/3}(\mathbb{R}^2)$ (though not in $L^1(\mathbb{R}^2)$), yet the unmodified
  kernel integral defining $T_{1,1} f(x)$ diverges at every point $x \in \mathbb{R}^2$.
* `Papers.arxiv_2510_00426.counterexample_thm1_unmodified_everywhere_divergent` and
  `Papers.arxiv_2510_00426.counterexample_thm2_unmodified_everywhere_divergent`:
  full hypothesis bundles of Theorems 2.3 and 2.5 paired with everywhere divergence of the
  unmodified integral $T_{\Omega,\alpha} f(x)$.
* `Papers.arxiv_2510_00426.counterexample_homogFracIntegral_ball_not_integrable`:
  for $f = \mathbf{1}_{B(0, 1)}$ and $\Omega \equiv 1$ on $\mathbb{R}^2$,
  $T_{1,1} f \notin L^1(\mathbb{R}^2)$, showing that global $L^1$ integrability fails in
  Definitions 1.4--1.5 (`Yang2.tex:175, 184`).
* `Papers.arxiv_2510_00426.coordKernel`,
  `Papers.arxiv_2510_00426.satisfiesLsBetaDini_coordKernel`,
  `Papers.arxiv_2510_00426.thm1_intendedDomain_joint_witness`,
  `Papers.arxiv_2510_00426.thm2_intendedDomain_joint_witness`:
  non-constant kernel $\Omega(x) = x_0 / |x| \in \mathfrak{D}_{4;\beta}$ and non-constant power
  weights $|x|^\eta$ satisfying all hypotheses of Theorems 2.3 and 2.5 simultaneously.

## Source correspondence

* `Yang2.tex`, `Yang2.tex:151` ($\mathcal{M}^{p,\kappa}(\omega, \nu)$), Definitions 1.4--1.5
  (`Yang2.tex:174--190`), Definition 2.1 (`Yang2.tex:200--222`), Theorem 2.3 (`Yang2.tex:234`),
  and Theorem 2.5 (`Yang2.tex:246`).

## Formalization Notes

* Global $L^1(\mathbb{R}^n)$ integrability in `Yang2.tex:151` and Definitions 1.4--1.5
  (`Yang2.tex:175, 184`) fails for $f(y) = (1 + |y|)^{-1} \in \mathcal{M}^{3/2, 1/3}(\mathbb{R}^2)$
  (`not_integrable_one_add_norm_inv`) and for $\hbar = T_{1,1}(\mathbf{1}_{B(0, 1)})$ on
  $\mathbb{R}^2$ (`counterexample_homogFracIntegral_ball_not_integrable`).
* Unmodified Lebesgue integrability of $T_{\Omega,\alpha} f(x)$ in Theorems 2.3 and 2.5
  (`Yang2.tex:234, 246`) fails everywhere on $\mathbb{R}^2$ for $f(y) = (1 + |y|)^{-1}$
  (`counterexample_thm1_unmodified_everywhere_divergent`,
  `counterexample_thm2_unmodified_everywhere_divergent`), requiring the Ding--Lu modification
  $\widetilde{T}_{\Omega,\alpha}$ or a bounded-support hypothesis.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2510_00426

/-! ### 1. Constant-Kernel and Constant-Weight Helpers -/

private lemma nontrivial_r2 : Nontrivial (EuclideanSpace ℝ (Fin 2)) :=
  Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; norm_num)

private lemma vol_ball_r2_pos :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  exact ENNReal.toReal_pos
    (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin 2)) one_pos).ne'
    measure_ball_lt_top.ne

private lemma volume_ball_r2 (x₀ : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x₀ r) =
      ENNReal.ofReal (r ^ 2 * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)) := by
  rw [Measure.addHaar_ball_of_pos volume x₀ hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr.le 2), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

private lemma eLpNorm_restrict_weightMeasure_eq {n : ℕ} {p : ℝ} (hp : 0 < p)
    {g f : EuclideanSpace ℝ (Fin n) → ℝ} (hg : AEMeasurable g volume)
    (hf : AEStronglyMeasurable f (weightMeasure g))
    (x₀ : EuclideanSpace ℝ (Fin n)) (R : ℝ) :
    eLpNorm f (ENNReal.ofReal p) ((weightMeasure g).restrict (Metric.ball x₀ R)) =
      (∫⁻ z in Metric.ball x₀ R, ‖f z‖ₑ ^ p * ENNReal.ofReal (g z) ∂volume) ^ (1 / p) := by
  have hf' : AEStronglyMeasurable f ((volume.restrict (Metric.ball x₀ R)).withDensity
      (fun x ↦ ENNReal.ofReal (g x))) := by
    rw [← restrict_withDensity measurableSet_ball, ← weightMeasure_def]; exact hf.restrict
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top
      hf.restrict,
    ENNReal.toReal_ofReal hp.le, weightMeasure_def, restrict_withDensity measurableSet_ball,
    lintegral_withDensity_eq_lintegral_mul₀' hg.ennreal_ofReal.restrict (hf'.eNorm.pow_const p)]
  congr 1; exact lintegral_congr fun z ↦ by simp [Pi.mul_apply, mul_comm]

/-- Every constant function $\Omega \equiv 1$ satisfies `SatisfiesLsBetaDini s β`. -/
theorem satisfiesLsBetaDini_const_one {n : ℕ} (s : ℝ≥0∞) (β : ℝ) :
    SatisfiesLsBetaDini s β (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) := by
  rw [satisfiesLsBetaDini_iff]
  refine ⟨isHomogeneousDegZero_const 1, memLp_const (1 : ℝ), ?_⟩
  have hmod : ∀ δ : ℝ,
      rotationModulus s (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) δ = 0 := fun δ ↦ by
    rw [rotationModulus_def]
    exact nonpos_iff_eq_zero.mp (iSup₂_le fun ρ _ ↦ by
      simp only [sub_self, show (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) = 0 from rfl,
        eLpNorm_zero, le_rfl])
  simp [hmod]

/-- On $\mathbb{R}^n$ ($n \ge 1$), the constant function $\omega \equiv 1$ belongs to
$A(r, \infty)$ for every $r > 1$. -/
theorem isMuckenhouptWheedenInfty_const_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 1 < r) :
    IsMuckenhouptWheedenInfty r (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) := by
  have hr' : 0 < r.conjExponent :=
    (Real.holderConjugate_iff_eq_conjExponent hr).mpr rfl |>.symm.pos
  have h := isMuckenhouptWheedenInfty_norm_rpow hn hr le_rfl (div_pos (by exact_mod_cast hn) hr')
  rwa [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (0 : ℝ)) = fun _ ↦ 1 from
    funext fun x ↦ Real.rpow_zero ‖x‖] at h

/-- On $\mathbb{R}^n$, the constant function $\omega \equiv 1$ belongs to $A(p, q)$ under standard
Sobolev exponents $0 < \alpha < n$, $1 \le p < n / \alpha$, and $1 / q = 1 / p - \alpha / n$. -/
theorem isMuckenhouptWheeden_const_one {n : ℕ} {α p q : ℝ} (hα0 : 0 < α) (hαn : α < n)
    (hp1 : 1 ≤ p) (hpn : p < (n : ℝ) / α) (hq : 1 / q = 1 / p - α / (n : ℝ)) :
    IsMuckenhouptWheeden p q (fun _ : EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ)) := by
  obtain ⟨hq0, _, _⟩ := one_le_div_and_one_lt_div_of_sobolev hα0 hαn le_rfl hp1 hpn hq
  have hn_pos : (0 : ℝ) < n := hα0.trans hαn
  have hθ_hi : if 1 < p then (0 : ℝ) < (n : ℝ) / p.conjExponent else (0 : ℝ) ≤ 0 := by
    split_ifs with hp
    · exact div_pos hn_pos ((Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl |>.symm.pos)
    · exact le_rfl
  have h := isMuckenhouptWheeden_norm_rpow hα0 hαn hp1 hpn hq
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr hn_pos) hq0) hθ_hi
  rwa [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ (0 : ℝ)) = fun _ ↦ 1 from
    funext fun x ↦ Real.rpow_zero ‖x‖] at h

/-! ### 2. Discrepancy Counterexamples on $\mathbb{R}^2$ -/

private lemma continuous_one_add_norm_inv :
    Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖)⁻¹) :=
  (continuous_const.add continuous_norm).inv₀ fun y ↦ (by positivity : (0 : ℝ) < 1 + ‖y‖).ne'

private lemma integrableOn_one_add_norm_inv_rpow {p : ℝ} (hp : 0 ≤ p)
    {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : volume s ≠ ∞) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖(1 + ‖y‖)⁻¹‖ ^ p) s volume := by
  refine (integrableOn_const (C := (1 : ℝ)) hs).mono'
    (continuous_one_add_norm_inv.norm.measurable.pow_const p).aestronglyMeasurable.restrict
    (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle1 : ‖(1 + ‖y‖)⁻¹‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [norm_nonneg y])
  exact Real.rpow_le_one (norm_nonneg _) hle1 hp

private lemma norm_one_add_norm_inv_rpow_le {p : ℝ} (hp : 0 ≤ p)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : 0 < ‖y‖) :
    ‖(1 + ‖y‖)⁻¹‖ ^ p ≤ ‖y‖ ^ (-p) := by
  have hle : ‖(1 + ‖y‖)⁻¹‖ ≤ ‖y‖⁻¹ := by
    rw [Real.norm_of_nonneg (by positivity)]
    exact inv_anti₀ hy (by linarith)
  calc ‖(1 + ‖y‖)⁻¹‖ ^ p ≤ (‖y‖⁻¹) ^ p := Real.rpow_le_rpow (norm_nonneg _) hle hp
    _ = ‖y‖ ^ (-p) := by rw [Real.inv_rpow hy.le, Real.rpow_neg hy.le]

/-- The function $y \mapsto (1 + |y|)^{-1}$ on $\mathbb{R}^2$ belongs to $L^3(\mathbb{R}^2)$. -/
theorem memWeightedLp_one_add_norm_inv :
    MemWeightedLp 3 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (3 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖)⁻¹) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (3 : ℝ)) = fun _ ↦ 1 from
        funext fun _ ↦ by norm_num, memWeightedLp_const_one]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 + ‖y‖)⁻¹
  have hf_meas : AEStronglyMeasurable f volume := continuous_one_add_norm_inv.aestronglyMeasurable
  have hf3_meas : AEStronglyMeasurable (fun y ↦ ‖f y‖ ^ (3 : ℝ)) volume :=
    (continuous_one_add_norm_inv.norm.measurable.pow_const 3).aestronglyMeasurable
  have hin : IntegrableOn (fun y ↦ ‖f y‖ ^ (3 : ℝ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) volume :=
    integrableOn_one_add_norm_inv_rpow (by norm_num) measure_closedBall_lt_top.ne
  have hout : IntegrableOn (fun y ↦ ‖f y‖ ^ (3 : ℝ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ volume := by
    have hdom := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
      (E := EuclideanSpace ℝ (Fin 2)) (mu := volume) (s := (-3 : ℝ)) one_pos).mpr
      (by rw [finrank_euclideanSpace_fin]; norm_num)
    refine hdom.mono' hf3_meas.restrict ?_
    filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
    have hy1 : 1 < ‖y‖ := by simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
    rw [Real.norm_of_nonneg (by positivity)]
    exact norm_one_add_norm_inv_rpow_le (by norm_num) (zero_lt_one.trans hy1)
  have hint : Integrable (fun y ↦ ‖f y‖ ^ (ENNReal.ofReal 3).toReal) volume := by
    rw [ENNReal.toReal_ofReal (by norm_num), ← integrableOn_univ,
      ← Set.union_compl_self (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)]
    exact hin.union hout
  exact (integrable_norm_rpow_iff hf_meas (by norm_num) ENNReal.ofReal_ne_top).mp hint

/-- The function $y \mapsto (1 + |y|)^{-1}$ on $\mathbb{R}^2$ belongs to the Morrey space
$\mathcal{M}^{3/2, 1/3}(1, 1)$. -/
theorem memWeightedMorrey_one_add_norm_inv :
    MemWeightedMorrey (3 / 2) (1 / 3)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (3 / 2 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (6 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖)⁻¹) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  rw [show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (3 / 2 : ℝ)) = fun _ ↦ 1 from
        funext fun _ ↦ by norm_num,
      show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (6 : ℝ)) = fun _ ↦ 1 from
        funext fun _ ↦ by norm_num,
      memWeightedMorrey_iff]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (1 + ‖y‖)⁻¹
  refine ⟨continuous_one_add_norm_inv.locallyIntegrable, ?_⟩
  let v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hv₁ : 0 < v₁ := vol_ball_r2_pos
  let C : ℝ := 5 ^ (2 / 3 : ℝ) * v₁ ^ (4 / 9 : ℝ)
  refine lt_of_le_of_lt ((weightedMorreySeminorm_le_iff (C := ENNReal.ofReal C)).mpr
    fun x₀ {r} hr ↦ ?_) ENNReal.ofReal_lt_top
  rw [weightMeasure_const_one]
  let B := Metric.ball x₀ r
  have hvolB : volume B = ENNReal.ofReal (r ^ 2 * v₁) := volume_ball_r2 x₀ hr
  have hden_eq : (volume B) ^ ((1 / 3 : ℝ) / (3 / 2 : ℝ)) =
      ENNReal.ofReal (v₁ ^ (2 / 9 : ℝ) * r ^ (4 / 9 : ℝ)) := by
    rw [show (1 / 3 : ℝ) / (3 / 2 : ℝ) = 2 / 9 by norm_num, hvolB,
      ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr 2) hv₁),
      Real.mul_rpow (pow_nonneg hr.le 2) hv₁.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1; rw [mul_comm]; norm_num
  have hp0 : ENNReal.ofReal (3 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hden_pos : ENNReal.ofReal (v₁ ^ (2 / 9 : ℝ) * r ^ (4 / 9 : ℝ)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [hden_eq]
  refine (ENNReal.div_le_iff hden_pos ENNReal.ofReal_ne_top).mpr ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hf_meas : AEStronglyMeasurable f (volume.restrict B) :=
    continuous_one_add_norm_inv.aestronglyMeasurable.restrict
  have hv_eq : v₁ ^ (4 / 9 : ℝ) * v₁ ^ (2 / 9 : ℝ) = v₁ ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_add hv₁]; norm_num
  rcases le_or_gt r 1 with hr1 | hr1
  · have hnorm_le1 : ∀ y, ‖f y‖ₑ ^ (3 / 2 : ℝ) ≤ 1 := fun y ↦ by
      have h1 : ‖f y‖ₑ ≤ 1 := by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by dsimp [f]; positivity)]
        exact ENNReal.ofReal_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [norm_nonneg y]))
      simpa only [ENNReal.one_rpow] using ENNReal.rpow_le_rpow h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hnum_le : eLpNorm f (ENNReal.ofReal (3 / 2)) (volume.restrict B) ≤
        ENNReal.ofReal (v₁ ^ (2 / 3 : ℝ) * r ^ (4 / 3 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf_meas,
        ENNReal.toReal_ofReal (by norm_num)]
      have hint_le : ∫⁻ y in B, ‖f y‖ₑ ^ (3 / 2 : ℝ) ∂volume ≤ volume B :=
        (lintegral_mono hnorm_le1).trans_eq (by simp)
      refine (ENNReal.rpow_le_rpow hint_le (by norm_num)).trans_eq ?_
      rw [hvolB, ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr 2) hv₁),
        Real.mul_rpow (pow_nonneg hr.le 2) hv₁.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      congr 1; rw [mul_comm]; norm_num
    refine hnum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hrpow : r ^ (4 / 3 : ℝ) ≤ r ^ (4 / 9 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
    have h5 : (1 : ℝ) ≤ 5 ^ (2 / 3 : ℝ) := Real.one_le_rpow (by norm_num) (by norm_num)
    calc v₁ ^ (2 / 3 : ℝ) * r ^ (4 / 3 : ℝ) ≤ v₁ ^ (2 / 3 : ℝ) * r ^ (4 / 9 : ℝ) := by gcongr
      _ = 1 * (v₁ ^ (4 / 9 : ℝ) * v₁ ^ (2 / 9 : ℝ)) * r ^ (4 / 9 : ℝ) := by rw [hv_eq, one_mul]
      _ ≤ C * (v₁ ^ (2 / 9 : ℝ) * r ^ (4 / 9 : ℝ)) := by
          dsimp [C]
          nlinarith [h5, show (0 : ℝ) ≤ (v₁ ^ (4 / 9 : ℝ) * v₁ ^ (2 / 9 : ℝ)) * r ^ (4 / 9 : ℝ)
            by positivity]
  · have hsplit : B ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ∪
        (B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) := fun y hy ↦ by
      by_cases hy0 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r
      · exact Or.inl hy0
      · exact Or.inr ⟨hy, hy0⟩
    have hB0_int :
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖f y‖ₑ ^ (3 / 2 : ℝ) ∂volume ≤
          ENNReal.ofReal (4 * v₁ * r ^ (1 / 2 : ℝ)) := by
      have hint_f : IntegrableOn (fun y ↦ ‖f y‖ ^ (3 / 2 : ℝ))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) volume :=
        integrableOn_one_add_norm_inv_rpow (by norm_num) measure_ball_lt_top.ne
      have heq_int : ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            ‖f y‖ₑ ^ (3 / 2 : ℝ) ∂volume = ENNReal.ofReal
          (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖f y‖ ^ (3 / 2 : ℝ) ∂volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_f (.of_forall fun _ ↦ by positivity)]
        exact lintegral_congr fun y ↦ by
          rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
            (by norm_num), ← Real.norm_eq_abs]
      have hint_rpow : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-(3 / 2 : ℝ)))
          (Metric.ball 0 r) volume :=
        TauCeti.integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; norm_num)
      have hle_ball : ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            ‖f y‖ ^ (3 / 2 : ℝ) ∂volume ≤
          ∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r, ‖y‖ ^ (-(3 / 2 : ℝ)) ∂volume := by
        refine setIntegral_mono_ae_restrict hint_f hint_rpow ?_
        filter_upwards [ae_restrict_of_ae
          (compl_mem_ae_iff.mpr (measure_singleton (0 : EuclideanSpace ℝ (Fin 2))))] with y hy
        exact norm_one_add_norm_inv_rpow_le (by norm_num) (norm_pos_iff.mpr hy)
      have hval := TauCeti.integral_norm_rpow_ball (E := EuclideanSpace ℝ (Fin 2)) (mu := volume)
        (s := -(3 / 2 : ℝ)) (by rw [finrank_euclideanSpace_fin]; norm_num) hr.le
      rw [finrank_euclideanSpace_fin] at hval; rw [heq_int]
      exact ENNReal.ofReal_le_ofReal (hle_ball.trans_eq (by rw [hval]; dsimp [v₁]; ring_nf))
    have hBout_int :
        ∫⁻ y in B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
            ‖f y‖ₑ ^ (3 / 2 : ℝ) ∂volume ≤
          ENNReal.ofReal (v₁ * r ^ (1 / 2 : ℝ)) := by
      have hpw : ∀ y ∈ B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
          ‖f y‖ₑ ^ (3 / 2 : ℝ) ≤ ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) := fun y hy ↦ by
        have hyr : r ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy.2
        have hf_le : ‖f y‖ ≤ r⁻¹ := by
          rw [Real.norm_of_nonneg (by dsimp [f]; positivity)]; exact inv_anti₀ hr (by linarith)
        rw [Real.eNorm_eq_ofReal_abs, ← Real.norm_eq_abs,
          ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
          Real.rpow_neg hr.le, ← Real.inv_rpow hr.le]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (norm_nonneg _) hf_le (by norm_num))
      calc ∫⁻ y in B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
              ‖f y‖ₑ ^ (3 / 2 : ℝ) ∂volume
          ≤ ∫⁻ _y in B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r,
              ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) ∂volume :=
            setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) hpw
        _ ≤ ENNReal.ofReal (r ^ (-(3 / 2 : ℝ))) * volume B := by
            rw [setLIntegral_const]; gcongr; exact Set.sdiff_subset
        _ = ENNReal.ofReal (v₁ * r ^ (1 / 2 : ℝ)) := by
            rw [hvolB, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
            congr 1; rw [← Real.rpow_natCast r 2]
            calc r ^ (-(3 / 2 : ℝ)) * (r ^ (2 : ℝ) * v₁)
                = v₁ * (r ^ (-(3 / 2 : ℝ)) * r ^ (2 : ℝ)) := by ring
              _ = v₁ * r ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hr]; norm_num
    have hsum_int : ∫⁻ y in B, ‖f y‖ₑ ^ (3 / 2 : ℝ) ∂volume ≤
        ENNReal.ofReal (5 * v₁ * r ^ (1 / 2 : ℝ)) := by
      refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
      refine (add_le_add hB0_int hBout_int).trans_eq ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    have hnum_le : eLpNorm f (ENNReal.ofReal (3 / 2)) (volume.restrict B) ≤
        ENNReal.ofReal (5 ^ (2 / 3 : ℝ) * v₁ ^ (2 / 3 : ℝ) * r ^ (1 / 3 : ℝ)) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hf_meas,
        ENNReal.toReal_ofReal (by norm_num)]
      refine (ENNReal.rpow_le_rpow hsum_int (by norm_num)).trans_eq ?_
      rw [show (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 by norm_num,
        ENNReal.ofReal_rpow_of_pos (by positivity),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
        Real.mul_rpow (by norm_num) hv₁.le, ← Real.rpow_mul hr.le]
      congr 1; norm_num
    refine hnum_le.trans (ENNReal.ofReal_le_ofReal ?_)
    calc 5 ^ (2 / 3 : ℝ) * v₁ ^ (2 / 3 : ℝ) * r ^ (1 / 3 : ℝ)
        ≤ 5 ^ (2 / 3 : ℝ) * v₁ ^ (2 / 3 : ℝ) * r ^ (4 / 9 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr1.le (by norm_num))
            (by positivity)
      _ = C * (v₁ ^ (2 / 9 : ℝ) * r ^ (4 / 9 : ℝ)) := by dsimp [C]; rw [← hv_eq]; ring

/-- The function $y \mapsto (1 + |y|)^{-1} \in \mathcal{M}^{3/2, 1/3}(\mathbb{R}^2)$ fails to
belong to $L^1(\mathbb{R}^2)$, showing that weighted Morrey spaces (`Yang2.tex:151`) require local
integrability $L^1_{\mathrm{loc}}(\mathbb{R}^n)$ rather than global $L^1(\mathbb{R}^n)$
integrability. -/
theorem not_integrable_one_add_norm_inv :
    ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖)⁻¹) volume := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  intro hint
  have hcomp : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-1 : ℝ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ volume := by
    have hsm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-1 : ℝ))
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)ᶜ) :=
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable.restrict
    have h2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ‖y‖ ^ (-1 : ℝ)) (Metric.closedBall 0 1)ᶜ volume := by
      refine hint.integrableOn.mono' (hsm.const_mul (1 / 2 : ℝ)) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      have hy1 : 1 < ‖y‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
      rw [Real.norm_of_nonneg (by positivity), Real.rpow_neg (by positivity), Real.rpow_one]
      have h2y : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
      calc (1 / 2 : ℝ) * ‖y‖⁻¹ = (2 * ‖y‖)⁻¹ := by ring
        _ ≤ (1 + ‖y‖)⁻¹ := inv_anti₀ (by positivity) h2y
    exact (h2.const_mul (2 : ℝ)).congr
      (ae_of_all _ fun y ↦ by dsimp; rw [← mul_assoc]; norm_num)
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := EuclideanSpace ℝ (Fin 2)) (mu := volume) (s := (-1 : ℝ)) one_pos).mp hcomp
  rw [finrank_euclideanSpace_fin] at hlt; norm_num at hlt

/-- For every $x \in \mathbb{R}^2$, the unmodified homogeneous fractional kernel against
$f(y) = (1 + |y|)^{-1}$ fails to be Lebesgue integrable on $\mathbb{R}^2$. -/
theorem not_integrable_unmodified_kernel_one_add_norm_inv (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  intro hint
  let R : ℝ := max (2 * ‖x‖) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcomp : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ volume := by
    have hsm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (-2 : ℝ))
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R)ᶜ) :=
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable.restrict
    have h3 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 3 : ℝ) * ‖y‖ ^ (-2 : ℝ)) (Metric.closedBall 0 R)ᶜ volume := by
      refine hint.integrableOn.mono' (hsm.const_mul (1 / 3 : ℝ)) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with y hy
      have hyR : R < ‖y‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hy
      have hy1 : 1 < ‖y‖ := (le_max_right _ _).trans_lt hyR
      have h2x : 2 * ‖x‖ < ‖y‖ := (le_max_left _ _).trans_lt hyR
      have hxy_pos : 0 < ‖x - y‖ := by
        have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; linarith
      have hxy_up : ‖x - y‖ ≤ (3 / 2 : ℝ) * ‖y‖ := (norm_sub_le x y).trans (by linarith)
      have h1y_up : 1 + ‖y‖ ≤ 2 * ‖y‖ := by linarith
      rw [Real.norm_of_nonneg (by positivity),
        show ‖x - y‖ ^ ((2 : ℝ) - 1) = ‖x - y‖ by norm_num, one_div ‖x - y‖]
      calc (1 / 3 : ℝ) * ‖y‖ ^ (-2 : ℝ)
          = ((3 / 2 : ℝ) * ‖y‖)⁻¹ * (2 * ‖y‖)⁻¹ := by
            rw [Real.rpow_neg (by positivity), Real.rpow_two]; ring
        _ ≤ ‖x - y‖⁻¹ * (1 + ‖y‖)⁻¹ :=
            mul_le_mul (inv_anti₀ hxy_pos hxy_up) (inv_anti₀ (by positivity) h1y_up)
              (by positivity) (by positivity)
    exact (h3.const_mul (3 : ℝ)).congr
      (ae_of_all _ fun y ↦ by dsimp; rw [← mul_assoc]; norm_num)
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := EuclideanSpace ℝ (Fin 2)) (mu := volume) (s := (-2 : ℝ)) hR_pos).mp hcomp
  rw [finrank_euclideanSpace_fin] at hlt; norm_num at hlt

/-- On $\mathbb{R}^2$ with $\alpha = 1$, $s = \infty$, $\beta = 1$, $\ell = 1$, $p = 3$,
$\Omega \equiv 1$, $\omega \equiv 1$, and $f(y) = (1 + |y|)^{-1}$, all weighted
Lebesgue-to-Campanato hypotheses hold while the unmodified integral $T_{1,1} f(x)$ diverges
everywhere on $\mathbb{R}^2$. -/
theorem counterexample_thm1_unmodified_everywhere_divergent :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℕ) ∧ (1 : ℝ) < 1 + (2 : ℝ) / 3 ∧
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < (2 : ℝ) / ((2 : ℝ) - 1) ∧
    ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)) ≤ ∞ ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧ (2 : ℝ) / 1 < 3 ∧ (1 : ℝ) - (2 : ℝ) / 3 < 1 ∧
    SatisfiesLsBetaDini ∞ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∧
    IsWeight (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∧
    IsMuckenhouptWheedenInfty (3 / (∞ : ℝ≥0∞).conjExponent.toReal)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (∞ : ℝ≥0∞).conjExponent.toReal) ∧
    MemWeightedLp 3 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (3 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖)⁻¹) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ¬ Integrable (fun y ↦ (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume) := by
  have hconj : (∞ : ℝ≥0∞).conjExponent.toReal = 1 := by rw [ENNReal.conjExponent]; simp
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, le_top, by norm_num, le_rfl,
    by norm_num, by norm_num, satisfiesLsBetaDini_const_one ∞ 1, isWeight_const one_pos, ?_,
    memWeightedLp_one_add_norm_inv, not_integrable_unmodified_kernel_one_add_norm_inv⟩
  rw [hconj]
  simpa only [div_one, Real.one_rpow] using isMuckenhouptWheedenInfty_const_one (n := 2)
    (by norm_num) (r := 3) (by norm_num)

/-- On $\mathbb{R}^2$ with $\alpha = 1$, $s = \infty$, $\beta = 1$, $\ell = 1$, $p = 3 / 2$,
$q = 6$, $\kappa = 1 / 3$, $\Omega \equiv 1$, $\omega \equiv 1$, and $f(y) = (1 + |y|)^{-1}$, all
weighted Morrey-to-Campanato hypotheses hold while the unmodified integral $T_{1,1} f(x)$ diverges
everywhere on $\mathbb{R}^2$. -/
theorem counterexample_thm2_unmodified_everywhere_divergent :
    (0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℕ) ∧ (1 : ℝ) < 1 + (2 : ℝ) / (3 / 2) ∧
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < (2 : ℝ) / ((2 : ℝ) - 1) ∧
    ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1)) < ∞ ∧
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ 1 ∧
    1 ≤ (∞ : ℝ≥0∞).conjExponent.toReal ∧ (∞ : ℝ≥0∞).conjExponent.toReal ≤ 3 / 2 ∧
    (3 / 2 : ℝ) < (2 : ℝ) / 1 ∧ (1 / 6 : ℝ) = 1 / (3 / 2) - 1 / (2 : ℝ) ∧
    (3 / 2 : ℝ) / 6 < 1 / 3 ∧ (1 / 3 : ℝ) < 1 ∧
    (if (∞ : ℝ≥0∞).conjExponent.toReal < 3 / 2 then
      1 + (6 / (∞ : ℝ≥0∞).conjExponent.toReal) /
        ((3 / 2) / (∞ : ℝ≥0∞).conjExponent.toReal).conjExponent
      else 1) * (1 - (1 - 1 / 3 : ℝ) * (2 : ℝ) / (3 / 2)) < 1 ∧
    SatisfiesLsBetaDini ∞ 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∧
    IsWeight (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) ∧
    IsMuckenhouptWheeden ((3 / 2 : ℝ) / (∞ : ℝ≥0∞).conjExponent.toReal)
      (6 / (∞ : ℝ≥0∞).conjExponent.toReal)
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (∞ : ℝ≥0∞).conjExponent.toReal) ∧
    MemWeightedMorrey (3 / 2) (1 / 3) (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (3 / 2 : ℝ))
      (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ) ^ (6 : ℝ))
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 + ‖y‖)⁻¹) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2),
      ¬ Integrable (fun y ↦ (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1) * (1 + ‖y‖)⁻¹) volume) := by
  have hconj : (∞ : ℝ≥0∞).conjExponent.toReal = 1 := by rw [ENNReal.conjExponent]; simp
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ENNReal.ofReal_lt_top,
    by norm_num, le_rfl, by rw [hconj], by rw [hconj]; norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, satisfiesLsBetaDini_const_one ∞ 1, isWeight_const one_pos, ?_,
    memWeightedMorrey_one_add_norm_inv, not_integrable_unmodified_kernel_one_add_norm_inv⟩
  · rw [hconj]; split_ifs <;> simp [Real.conjExponent] <;> norm_num
  · rw [hconj]
    simpa only [div_one, Real.one_rpow] using isMuckenhouptWheeden_const_one (n := 2) (α := 1)
      (p := 3 / 2) (q := 6) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For $f = \mathbf{1}_{B(0, 1)}$ and $\Omega \equiv 1$ on $\mathbb{R}^2$, the Riesz potential
$T_{1,1} f$ fails to belong to $L^1(\mathbb{R}^2)$, showing that fractional integrals of
compactly supported functions lie in $L^1_{\mathrm{loc}}(\mathbb{R}^2)$ rather than
$L^1(\mathbb{R}^2)$. -/
theorem counterexample_homogFracIntegral_ball_not_integrable :
    ¬ Integrable
      (homogFracIntegral (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 1
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1)) volume := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  intro hint
  let B₁ : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1
  let v₁ : ℝ := volume.real B₁
  have hv₁ : 0 < v₁ := vol_ball_r2_pos
  have hcomp : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-1 : ℝ))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)ᶜ volume := by
    have hsm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ (-1 : ℝ))
        (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)ᶜ) :=
      (continuous_norm.measurable.pow_const _).aestronglyMeasurable.restrict
    have hc_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦
        (2 / 3 * v₁) * ‖x‖ ^ (-1 : ℝ)) (Metric.closedBall 0 2)ᶜ volume := by
      refine hint.integrableOn.mono' (hsm.const_mul (2 / 3 * v₁)) ?_
      filter_upwards [ae_restrict_mem isClosed_closedBall.measurableSet.compl] with x hx
      have hx2 : 2 < ‖x‖ := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hx
      have hx_pos : 0 < ‖x‖ := by linarith
      have hint_ker : IntegrableOn (fun y : EuclideanSpace ℝ (Fin 2) ↦
          (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1)) B₁ volume := by
        have hm : Measurable (fun y : EuclideanSpace ℝ (Fin 2) ↦
            (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1)) :=
          measurable_const.div ((measurable_const.sub measurable_id).norm.pow_const _)
        refine (integrableOn_const (C := (1 : ℝ)) measure_ball_lt_top.ne).mono'
          hm.aestronglyMeasurable.restrict ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        have hy1 : ‖y‖ < 1 := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hy
        have hxy1 : 1 < ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
        rw [Real.norm_of_nonneg (by positivity), show (2 : ℝ) - 1 = 1 by norm_num,
          Real.rpow_one, one_div]
        exact inv_le_one_of_one_le₀ hxy1.le
      have hT_lb : (2 / 3 * v₁) * ‖x‖ ^ (-1 : ℝ) ≤
          homogFracIntegral (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) 1
            (B₁.indicator 1) x := by
        rw [homogFracIntegral_def,
          integral_congr_ae (g := B₁.indicator (fun y ↦ (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1)))
            (.of_forall fun y ↦ by by_cases hy : y ∈ B₁ <;> simp [hy, B₁]),
          integral_indicator measurableSet_ball]
        have hmono : ∫ y in B₁, ((3 / 2 : ℝ) * ‖x‖)⁻¹ ∂volume ≤
            ∫ y in B₁, (1 : ℝ) / ‖x - y‖ ^ ((2 : ℝ) - 1) ∂volume := by
          refine setIntegral_mono_ae_restrict
            (integrableOn_const measure_ball_lt_top.ne) hint_ker ?_
          filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
          have hy1 : ‖y‖ < 1 := by simpa [B₁, Metric.mem_ball, dist_zero_right] using hy
          have hxy_pos : 0 < ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
          rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, one_div]
          exact inv_anti₀ hxy_pos ((norm_sub_le x y).trans (by linarith))
        refine le_trans ?_ hmono
        rw [setIntegral_const, smul_eq_mul, Real.rpow_neg hx_pos.le, Real.rpow_one]
        dsimp [v₁]; field_simp [hx_pos.ne']; rfl
      rw [Real.norm_of_nonneg (by positivity)]; exact hT_lb
    have hc_ne : (2 / 3 * v₁) ≠ 0 := by positivity
    exact (hc_int.const_mul (2 / 3 * v₁)⁻¹).congr
      (ae_of_all _ fun x ↦ by dsimp; rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul])
  have hlt := (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff
    (E := EuclideanSpace ℝ (Fin 2)) (mu := volume) (s := (-1 : ℝ)) (by norm_num)).mp hcomp
  rw [finrank_euclideanSpace_fin] at hlt; norm_num at hlt

/-! ### 3. Non-Constant Kernel `coordKernel` and $\mathfrak{D}_{4;\beta}$ Smoothness -/

/-- Non-constant degree-zero homogeneous kernel $\Omega(x) = x_0 / |x|$ on $\mathbb{R}^2$,
extended by $0$ at the origin. -/
@[expose] noncomputable def coordKernel (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if x = 0 then 0 else x 0 / ‖x‖

/-- Definitional unfolding of `coordKernel`. -/
theorem coordKernel_def (x : EuclideanSpace ℝ (Fin 2)) :
    coordKernel x = if x = 0 then 0 else x 0 / ‖x‖ := rfl

@[simp]
theorem coordKernel_zero : coordKernel 0 = 0 := by
  rw [coordKernel_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

@[simp]
theorem coordKernel_apply_of_ne_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : x ≠ 0) :
    coordKernel x = x 0 / ‖x‖ := by
  rw [coordKernel_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- `coordKernel` is homogeneous of degree zero on $\mathbb{R}^2$. -/
theorem isHomogeneousDegZero_coordKernel : IsHomogeneousDegZero coordKernel := by
  intro t ht x
  by_cases hx : x = 0
  · simp [hx]
  · rw [coordKernel_apply_of_ne_zero (smul_ne_zero ht.ne' hx), coordKernel_apply_of_ne_zero hx,
      PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht.le,
      mul_div_mul_left _ _ ht.ne']

/-- `coordKernel` is non-constant on $\mathbb{S}^1$. -/
theorem coordKernel_nonconstant :
    coordKernel (EuclideanSpace.single 0 1) ≠ coordKernel (-EuclideanSpace.single 0 1) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  rw [coordKernel_apply_of_ne_zero he₀_ne, coordKernel_apply_of_ne_zero (neg_ne_zero.mpr he₀_ne),
    PiLp.neg_apply, show e₀ 0 = 1 by simp [e₀], norm_neg, he₀_norm]
  norm_num

private lemma measurable_coordKernel : Measurable coordKernel := by
  rw [show coordKernel = fun x ↦ if x = 0 then 0 else x 0 / ‖x‖ from funext coordKernel_def]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable.div measurable_norm)

private lemma norm_coordKernel_le_one (x : EuclideanSpace ℝ (Fin 2)) : ‖coordKernel x‖ ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [coordKernel_apply_of_ne_zero hx, Real.norm_eq_abs, abs_div,
      abs_of_pos (norm_pos_iff.mpr hx)]
    exact (div_le_one (norm_pos_iff.mpr hx)).mpr
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)

private lemma rotationModulus_coordKernel_le {δ : ℝ} (hδ : 0 < δ) :
    rotationModulus 4 coordKernel δ ≤
      (sphereMeasure 2 Set.univ) ^ (1 / 4 : ℝ) * ENNReal.ofReal δ := by
  rw [rotationModulus_def]
  refine iSup₂_le fun ρ hρ ↦ ?_
  let E := EuclideanSpace ℝ (Fin 2)
  let T : E →L[ℝ] E := ((ρ : unitary (E →L[ℝ] E)) : E →L[ℝ] E)
  have hmeas_diff : AEStronglyMeasurable (fun x' : E ↦ coordKernel (T x') - coordKernel x')
      (sphereMeasure 2) :=
    ((measurable_coordKernel.comp T.continuous.measurable).sub
      measurable_coordKernel).aestronglyMeasurable
  have hbound : ∀ᵐ x' ∂sphereMeasure 2, ‖coordKernel (T x') - coordKernel x'‖ ≤ δ := by
    rw [sphereMeasure_def]
    filter_upwards [ae_restrict_mem isClosed_sphere.measurableSet] with x' hx'
    have hx'_norm : ‖x'‖ = 1 := mem_sphere_zero_iff_norm.mp hx'
    have hTx'_norm : ‖T x'‖ = 1 := by
      rw [Unitary.norm_map (ρ : unitary (E →L[ℝ] E)), hx'_norm]
    have hdiff_eq : coordKernel (T x') - coordKernel x' = (T x' - x') 0 := by
      rw [coordKernel_apply_of_ne_zero (fun h ↦ by simp [h] at hTx'_norm),
        coordKernel_apply_of_ne_zero (fun h ↦ by simp [h] at hx'_norm),
        hTx'_norm, hx'_norm, div_one, div_one, PiLp.sub_apply]
    have hdist : ‖T x' - x'‖ ≤ rotationDist ρ := by
      rw [rotationDist_def]
      calc ‖T x' - x'‖ = ‖(T - ContinuousLinearMap.id ℝ E) x'‖ := rfl
        _ ≤ ‖T - ContinuousLinearMap.id ℝ E‖ * ‖x'‖ := ContinuousLinearMap.le_opNorm _ _
        _ = ‖T - ContinuousLinearMap.id ℝ E‖ := by rw [hx'_norm, mul_one]
    exact (hdiff_eq ▸ PiLp.norm_apply_le (T x' - x') 0).trans (hdist.trans hρ.le)
  have hmono : eLpNorm (fun x' : E ↦ coordKernel (T x') - coordKernel x') 4 (sphereMeasure 2) ≤
      eLpNorm (fun _ : E ↦ δ) 4 (sphereMeasure 2) :=
    eLpNorm_mono_ae hmeas_diff (hbound.mono fun x' hx' ↦ by rwa [Real.norm_of_nonneg hδ.le])
  refine hmono.trans_eq ?_
  rw [eLpNorm_const' δ (by norm_num) (by norm_num), Real.eNorm_eq_ofReal hδ.le,
    show (4 : ℝ≥0∞).toReal = 4 by simp, mul_comm]

/-- For every $\beta < 1$ (in particular every $\beta \in (0, 1)$), `coordKernel` satisfies the
$L^{4;\beta}$-Dini smoothness condition $\mathfrak{D}_{4;\beta}$ on $\mathbb{R}^2$. -/
theorem satisfiesLsBetaDini_coordKernel {β : ℝ} (hβ1 : β < 1) :
    SatisfiesLsBetaDini 4 β coordKernel := by
  rw [satisfiesLsBetaDini_iff]
  refine ⟨isHomogeneousDegZero_coordKernel, MemLp.of_bound
    measurable_coordKernel.aestronglyMeasurable 1 (.of_forall norm_coordKernel_le_one), ?_⟩
  let C : ℝ≥0∞ := (sphereMeasure 2 Set.univ) ^ (1 / 4 : ℝ)
  have hC_lt : C < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  have hmono : ∫⁻ δ in Set.Ioo (0 : ℝ) 1,
        rotationModulus 4 coordKernel δ / ENNReal.ofReal (δ ^ (1 + β)) ∂volume ≤
      C * ∫⁻ δ in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (δ ^ (-β)) ∂volume := by
    rw [← lintegral_const_mul' _ _ hC_lt.ne]
    refine setLIntegral_mono' measurableSet_Ioo fun δ hδ ↦ ?_
    have hδ0 : 0 < δ := hδ.1
    have heq_rpow : ENNReal.ofReal δ / ENNReal.ofReal (δ ^ (1 + β)) =
        ENNReal.ofReal (δ ^ (-β)) := by
      rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hδ0 _)]
      congr 1
      calc δ / δ ^ (1 + β) = δ ^ (1 : ℝ) / δ ^ (1 + β) := by rw [Real.rpow_one]
        _ = δ ^ ((1 : ℝ) - (1 + β)) := (Real.rpow_sub hδ0 1 (1 + β)).symm
        _ = δ ^ (-β) := by ring_nf
    calc rotationModulus 4 coordKernel δ / ENNReal.ofReal (δ ^ (1 + β))
        ≤ (C * ENNReal.ofReal δ) / ENNReal.ofReal (δ ^ (1 + β)) :=
          ENNReal.div_le_div_right (rotationModulus_coordKernel_le hδ0) _
      _ = C * ENNReal.ofReal (δ ^ (-β)) := by
          rw [ENNReal.div_eq_inv_mul, mul_left_comm, ← ENNReal.div_eq_inv_mul, heq_rpow]
  refine hmono.trans_lt ?_
  rw [TauCeti.lintegral_ofReal_rpow_Ioo (s := -β) (by linarith) zero_le_one]
  exact ENNReal.mul_lt_top hC_lt ENNReal.ofReal_lt_top

/-! ### 4. Joint Intended-Domain Non-Vacuity Witnesses -/

private lemma four_conjExponent_toReal :
    (4 : ℝ≥0∞).conjExponent.toReal = 4 / 3 := by
  have hhc : Real.HolderConjugate 4 (4 / 3 : ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, hhc.ennrealOfReal.conjExponent_eq,
    ENNReal.toReal_ofReal (by norm_num)]

private lemma lintegral_ball_indicator_norm_rpow_le {η p : ℝ} (hη : 0 ≤ η) (hp : 0 < p)
    (S : Set (EuclideanSpace ℝ (Fin 2))) (hS : MeasurableSet S) :
    ∫⁻ x in S,
        ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ₑ ^ p *
          ENNReal.ofReal ((‖x‖ ^ η) ^ p) ∂volume ≤
      volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  calc ∫⁻ x in S,
        ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (1 : EuclideanSpace ℝ (Fin 2) → ℝ) x‖ₑ ^ p *
          ENNReal.ofReal ((‖x‖ ^ η) ^ p) ∂volume
      ≤ ∫⁻ x in S, (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator
          (fun _ ↦ (1 : ℝ≥0∞)) x ∂volume := by
        refine setLIntegral_mono' hS fun x _ ↦ ?_
        by_cases hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1
        · have hx1 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
          have hg1 : (‖x‖ ^ η) ^ p ≤ 1 :=
            Real.rpow_le_one (Real.rpow_nonneg (norm_nonneg x) _)
              (Real.rpow_le_one (norm_nonneg x) hx1.le hη) hp.le
          simp [hx, ENNReal.ofReal_le_one.mpr hg1]
        · simp [hx, ENNReal.zero_rpow_of_pos hp]
    _ = volume (S ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
        rw [lintegral_indicator measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
          setLIntegral_one, Set.inter_comm]

/-- Joint intended-domain witness for weighted Lebesgue-to-Campanato boundedness on
$\mathbb{R}^2$ with non-constant $\Omega = \mathrm{coordKernel} \in \mathfrak{D}_{4; 1/2}$
($s = 4 < \infty$), non-constant power weight $\omega(x) = |x|^{1/2}$
($\omega^{4/3} \in A(6, \infty)$), and nonzero compactly supported
$f = \mathbf{1}_{B(0, 1)} \in L^8(\omega^8)$. -/
theorem thm1_intendedDomain_joint_witness :
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ (1 / 2 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < (2 : ℕ) ∧ (1 / 2 : ℝ) < 1 + (2 : ℝ) / 8 ∧
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < (2 : ℝ) / ((2 : ℝ) - 1 / 2) ∧
    ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1 / 2)) ≤ (4 : ℝ≥0∞) ∧
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 ∧ (2 : ℝ) / (1 / 2 : ℝ) < 8 ∧
    (1 / 2 : ℝ) - (2 : ℝ) / 8 < 1 / 2 ∧
    SatisfiesLsBetaDini 4 (1 / 2) coordKernel ∧
    coordKernel (EuclideanSpace.single 0 1) ≠ coordKernel (-EuclideanSpace.single 0 1) ∧
    IsWeight ω ∧ ω 0 ≠ ω (EuclideanSpace.single 0 1) ∧
    IsMuckenhouptWheedenInfty (8 / (4 : ℝ≥0∞).conjExponent.toReal)
      (fun x ↦ ω x ^ (4 : ℝ≥0∞).conjExponent.toReal) ∧
    MemWeightedLp 8 (fun x ↦ ω x ^ (8 : ℝ)) f ∧
    f 0 ≠ 0 ∧ (∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f y = 0) := by
  dsimp only
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ (1 / 2 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1
  have hω_nonconst : ω 0 ≠ ω (EuclideanSpace.single 0 1) := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0]
    simp [ω, h1]
  have hA : IsMuckenhouptWheedenInfty (8 / (4 : ℝ≥0∞).conjExponent.toReal)
      (fun x ↦ ω x ^ (4 : ℝ≥0∞).conjExponent.toReal) := by
    rw [four_conjExponent_toReal, show (8 : ℝ) / (4 / 3 : ℝ) = 6 by norm_num,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ (1 / 2 : ℝ)) ^ (4 / 3 : ℝ)) =
        fun x ↦ ‖x‖ ^ (2 / 3 : ℝ) from funext fun x ↦ by
          rw [← Real.rpow_mul (norm_nonneg x)]; norm_num]
    have h6' : (6 : ℝ).conjExponent = 6 / 5 := by rw [Real.conjExponent]; norm_num
    refine isMuckenhouptWheedenInfty_norm_rpow (n := 2) (by norm_num) (by norm_num)
      (by norm_num) (by rw [h6']; norm_num)
  have hf_lp : MemWeightedLp 8 (fun x ↦ ω x ^ (8 : ℝ)) f := by
    rw [memWeightedLp_iff, memLp_iff]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ω x ^ (8 : ℝ)
    have hg_meas : Measurable g := (measurable_norm.pow_const _).pow_const _
    have hf_meas : Measurable f := measurable_const.indicator measurableSet_ball
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) ENNReal.ofReal_ne_top
        hf_meas.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num), weightMeasure_def,
      lintegral_withDensity_eq_lintegral_mul₀' hg_meas.ennreal_ofReal.aemeasurable
        (hf_meas.eNorm.pow_const 8).aemeasurable]
    have hint_le : ∫⁻ x, ENNReal.ofReal (g x) * ‖f x‖ₑ ^ (8 : ℝ) ∂volume ≤
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
      have h := lintegral_ball_indicator_norm_rpow_le (η := 1 / 2) (p := 8)
        (by norm_num) (by norm_num) Set.univ MeasurableSet.univ
      rw [Measure.restrict_univ, Set.univ_inter] at h
      refine (lintegral_congr fun x ↦ ?_).trans_le h
      dsimp [f, g, ω]; rw [mul_comm]
    exact (ENNReal.rpow_le_rpow hint_le (by norm_num)).trans_lt
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_ball_lt_top.ne)
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ?_, by norm_num,
    by norm_num, by norm_num, by norm_num, satisfiesLsBetaDini_coordKernel (by norm_num),
    coordKernel_nonconstant, isWeight_norm_rpow (n := 2) (by norm_num) (by norm_num),
    hω_nonconst, hA, hf_lp, by simp, fun y hy ↦ Set.indicator_of_notMem hy _⟩
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

/-- Joint intended-domain witness for weighted Morrey-to-Campanato boundedness on
$\mathbb{R}^2$ with non-constant $\Omega = \mathrm{coordKernel} \in \mathfrak{D}_{4; 3/4}$
($s = 4 < \infty$), non-constant power weight $\omega(x) = |x|^{1/8}$
($\omega^{4/3} \in A(2, 6)$), and nonzero compactly supported
$f = \mathbf{1}_{B(0, 1)} \in \mathcal{M}^{8/3, 1/2}(\omega^{8/3}, \omega^8)$. -/
theorem thm2_intendedDomain_joint_witness :
    let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ (1 / 8 : ℝ)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1
    (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < (2 : ℕ) ∧ (1 / 2 : ℝ) < 1 + (2 : ℝ) / (8 / 3) ∧
    (1 : ℝ) ≤ 1 ∧ (1 : ℝ) < (2 : ℝ) / ((2 : ℝ) - 1 / 2) ∧
    ENNReal.ofReal ((2 : ℝ) / ((2 : ℝ) - 1 / 2)) < (4 : ℝ≥0∞) ∧
    (0 : ℝ) < 3 / 4 ∧ (3 / 4 : ℝ) ≤ 1 ∧
    1 ≤ (4 : ℝ≥0∞).conjExponent.toReal ∧ (4 : ℝ≥0∞).conjExponent.toReal ≤ 8 / 3 ∧
    (8 / 3 : ℝ) < (2 : ℝ) / (1 / 2 : ℝ) ∧
    (1 / 8 : ℝ) = 1 / (8 / 3) - (1 / 2 : ℝ) / (2 : ℝ) ∧
    (8 / 3 : ℝ) / 8 < 1 / 2 ∧ (1 / 2 : ℝ) < 1 ∧
    (if (4 : ℝ≥0∞).conjExponent.toReal < 8 / 3 then
      1 + (8 / (4 : ℝ≥0∞).conjExponent.toReal) /
        ((8 / 3) / (4 : ℝ≥0∞).conjExponent.toReal).conjExponent
      else 1) * ((1 / 2 : ℝ) - (1 - 1 / 2 : ℝ) * (2 : ℝ) / (8 / 3)) < 3 / 4 ∧
    SatisfiesLsBetaDini 4 (3 / 4) coordKernel ∧
    coordKernel (EuclideanSpace.single 0 1) ≠ coordKernel (-EuclideanSpace.single 0 1) ∧
    IsWeight ω ∧ ω 0 ≠ ω (EuclideanSpace.single 0 1) ∧
    IsMuckenhouptWheeden ((8 / 3 : ℝ) / (4 : ℝ≥0∞).conjExponent.toReal)
      (8 / (4 : ℝ≥0∞).conjExponent.toReal) (fun x ↦ ω x ^ (4 : ℝ≥0∞).conjExponent.toReal) ∧
    MemWeightedMorrey (8 / 3) (1 / 2) (fun x ↦ ω x ^ (8 / 3 : ℝ)) (fun x ↦ ω x ^ (8 : ℝ)) f ∧
    f 0 ≠ 0 ∧ (∀ y ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, f y = 0) := by
  dsimp only
  have _ : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_r2
  let ω : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ (1 / 8 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
    (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator 1
  have hω_nonconst : ω 0 ≠ ω (EuclideanSpace.single 0 1) := by
    have h1 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
      simp [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0]
    simp [ω, h1]
  have hA : IsMuckenhouptWheeden ((8 / 3 : ℝ) / (4 : ℝ≥0∞).conjExponent.toReal)
      (8 / (4 : ℝ≥0∞).conjExponent.toReal) (fun x ↦ ω x ^ (4 : ℝ≥0∞).conjExponent.toReal) := by
    rw [four_conjExponent_toReal, show (8 / 3 : ℝ) / (4 / 3 : ℝ) = 2 by norm_num,
      show (8 : ℝ) / (4 / 3 : ℝ) = 6 by norm_num,
      show (fun x : EuclideanSpace ℝ (Fin 2) ↦ (‖x‖ ^ (1 / 8 : ℝ)) ^ (4 / 3 : ℝ)) =
        fun x ↦ ‖x‖ ^ (1 / 6 : ℝ) from funext fun x ↦ by
          rw [← Real.rpow_mul (norm_nonneg x)]; norm_num]
    have h2' : (2 : ℝ).conjExponent = 2 := by rw [Real.conjExponent]; norm_num
    refine isMuckenhouptWheeden_norm_rpow (n := 2) (α := 2 / 3) (p := 2) (q := 6) (θ := 1 / 6)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    simp only [one_lt_two, ↓reduceIte, h2']; norm_num
  have hf_morrey : MemWeightedMorrey (8 / 3) (1 / 2)
      (fun x ↦ ω x ^ (8 / 3 : ℝ)) (fun x ↦ ω x ^ (8 : ℝ)) f := by
    rw [memWeightedMorrey_iff]
    have hf_meas : Measurable f := measurable_const.indicator measurableSet_ball
    refine ⟨Integrable.locallyIntegrable ((integrable_indicator_iff measurableSet_ball).mpr
      (integrableOn_const measure_ball_lt_top.ne)), ?_⟩
    let v₁ : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
    have hv₁ : 0 < v₁ := vol_ball_r2_pos
    let C : ℝ := v₁ ^ (3 / 8 : ℝ) / ((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ)
    refine lt_of_le_of_lt ((weightedMorreySeminorm_le_iff (C := ENNReal.ofReal C)).mpr
      fun x₀ {r} hr ↦ ?_) ENNReal.ofReal_lt_top
    let B := Metric.ball x₀ r
    have hvolB : volume B = ENNReal.ofReal (r ^ 2 * v₁) := volume_ball_r2 x₀ hr
    have hden_lb : ENNReal.ofReal (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ)) ≤
        (weightMeasure (fun x ↦ ω x ^ (8 : ℝ)) B) ^ ((1 / 2 : ℝ) / (8 / 3 : ℝ)) := by
      have hsub : B ⊆ (B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)) ∪
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2) := fun y hy ↦ by
        by_cases hy0 : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)
        · exact Or.inr hy0
        · exact Or.inl ⟨hy, hy0⟩
      have hvol_half : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)) =
          ENNReal.ofReal ((1 / 4 : ℝ) * r ^ 2 * v₁) := by
        rw [volume_ball_r2 0 (half_pos hr)]; congr 1; ring
      have hvol_sdiff : ENNReal.ofReal ((3 / 4 : ℝ) * r ^ 2 * v₁) ≤
          volume (B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)) := by
        refine (ENNReal.add_le_add_iff_right
          (a := ENNReal.ofReal ((1 / 4 : ℝ) * r ^ 2 * v₁)) ENNReal.ofReal_ne_top).mp ?_
        calc ENNReal.ofReal ((3 / 4 : ℝ) * r ^ 2 * v₁) + ENNReal.ofReal ((1 / 4 : ℝ) * r ^ 2 * v₁)
            = volume B := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity), hvolB]; congr 1; ring
          _ ≤ volume (B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2)) +
              ENNReal.ofReal ((1 / 4 : ℝ) * r ^ 2 * v₁) := by
              rw [← hvol_half]; exact (measure_mono hsub).trans (measure_union_le _ _)
      have hwt_lb : ENNReal.ofReal ((3 / 8 : ℝ) * v₁ * r ^ 3) ≤
          weightMeasure (fun x ↦ ω x ^ (8 : ℝ)) B := by
        rw [weightMeasure_apply _ measurableSet_ball]
        simp_rw [show ∀ x : EuclideanSpace ℝ (Fin 2), ω x ^ (8 : ℝ) = ‖x‖ from fun x ↦ by
          dsimp [ω]; rw [← Real.rpow_mul (norm_nonneg x)]; norm_num]
        calc ENNReal.ofReal ((3 / 8 : ℝ) * v₁ * r ^ 3)
            = ENNReal.ofReal (r / 2) * ENNReal.ofReal ((3 / 4 : ℝ) * r ^ 2 * v₁) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
          _ ≤ ∫⁻ _x in B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2),
                ENNReal.ofReal (r / 2) ∂volume := by
              rw [setLIntegral_const]; exact mul_le_mul_right hvol_sdiff _
          _ ≤ ∫⁻ x in B \ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (r / 2),
                ENNReal.ofReal ‖x‖ ∂volume :=
              setLIntegral_mono' (measurableSet_ball.diff measurableSet_ball) fun x hx ↦
                ENNReal.ofReal_le_ofReal (by simpa [Metric.mem_ball, dist_zero_right] using hx.2)
          _ ≤ ∫⁻ x in B, ENNReal.ofReal ‖x‖ ∂volume := lintegral_mono_set Set.sdiff_subset
      rw [show (1 / 2 : ℝ) / (8 / 3 : ℝ) = 3 / 16 by norm_num]
      refine (ENNReal.rpow_le_rpow hwt_lb (by norm_num)).trans_eq' ?_
      rw [ENNReal.ofReal_rpow_of_pos (by positivity),
        Real.mul_rpow (by positivity) (pow_nonneg hr.le 3), ← Real.rpow_natCast r 3,
        ← Real.rpow_mul hr.le]
      congr 1; norm_num
    have hden_pos : ENNReal.ofReal (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ)) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hnum_le : eLpNorm f (ENNReal.ofReal (8 / 3))
          ((weightMeasure (fun x ↦ ω x ^ (8 / 3 : ℝ))).restrict B) ≤
        ENNReal.ofReal (C * (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ))) := by
      let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ω x ^ (8 / 3 : ℝ)
      have hg_meas : Measurable g := (measurable_norm.pow_const _).pow_const _
      rw [eLpNorm_restrict_weightMeasure_eq (by norm_num) hg_meas.aemeasurable
        hf_meas.aestronglyMeasurable x₀ r, show (1 : ℝ) / (8 / 3 : ℝ) = 3 / 8 by norm_num]
      have hint_le : ∫⁻ x in B, ‖f x‖ₑ ^ (8 / 3 : ℝ) * ENNReal.ofReal (g x) ∂volume ≤
          volume (B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
        lintegral_ball_indicator_norm_rpow_le (η := 1 / 8) (p := 8 / 3) (by norm_num)
          (by norm_num) B measurableSet_ball
      have hmul_C : v₁ ^ (3 / 8 : ℝ) * r ^ (9 / 16 : ℝ) =
          C * (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ)) := by
        dsimp [C]; have hne : ((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) ≠ 0 := by positivity
        field_simp [hne]
      rcases le_or_gt r 1 with hr1 | hr1
      · have hvol_le : volume (B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
            ENNReal.ofReal (r ^ 2 * v₁) := (measure_mono Set.inter_subset_left).trans_eq hvolB
        have hrpow_le :=
          ENNReal.rpow_le_rpow (hint_le.trans hvol_le) (by norm_num : (0 : ℝ) ≤ 3 / 8)
        rw [ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hr 2) hv₁),
          Real.mul_rpow (pow_nonneg hr.le 2) hv₁.le, ← Real.rpow_natCast r 2,
          ← Real.rpow_mul hr.le] at hrpow_le
        refine hrpow_le.trans (ENNReal.ofReal_le_ofReal ?_)
        calc r ^ ((2 : ℝ) * (3 / 8)) * v₁ ^ (3 / 8 : ℝ)
            ≤ r ^ (9 / 16 : ℝ) * v₁ ^ (3 / 8 : ℝ) :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num))
                (Real.rpow_nonneg hv₁.le _)
          _ = C * (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ)) := by
              rw [mul_comm, hmul_C]
      · have hvol_le : volume (B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ≤
            ENNReal.ofReal v₁ := (measure_mono Set.inter_subset_right).trans_eq (by
          dsimp [v₁]; rw [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne])
        have hrpow_le :=
          ENNReal.rpow_le_rpow (hint_le.trans hvol_le) (by norm_num : (0 : ℝ) ≤ 3 / 8)
        rw [ENNReal.ofReal_rpow_of_pos hv₁] at hrpow_le
        refine hrpow_le.trans (ENNReal.ofReal_le_ofReal ?_)
        calc v₁ ^ (3 / 8 : ℝ) ≤ v₁ ^ (3 / 8 : ℝ) * r ^ (9 / 16 : ℝ) :=
              le_mul_of_one_le_right (Real.rpow_nonneg hv₁.le _)
                (Real.one_le_rpow hr1.le (by norm_num))
          _ = C * (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ)) := hmul_C
    calc eLpNorm f (ENNReal.ofReal (8 / 3))
            ((weightMeasure (fun x ↦ ω x ^ (8 / 3 : ℝ))).restrict B) /
          (weightMeasure (fun x ↦ ω x ^ (8 : ℝ)) B) ^ ((1 / 2 : ℝ) / (8 / 3 : ℝ))
        ≤ ENNReal.ofReal (C * (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ))) /
            ENNReal.ofReal (((3 / 8 : ℝ) * v₁) ^ (3 / 16 : ℝ) * r ^ (9 / 16 : ℝ)) :=
          ENNReal.div_le_div hnum_le hden_lb
      _ ≤ ENNReal.ofReal C := by
          rw [ENNReal.div_le_iff hden_pos ENNReal.ofReal_ne_top,
            ← ENNReal.ofReal_mul (by positivity)]
  refine ⟨by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, ?_, by norm_num,
    by norm_num, by rw [four_conjExponent_toReal]; norm_num,
    by rw [four_conjExponent_toReal]; norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, satisfiesLsBetaDini_coordKernel (by norm_num), coordKernel_nonconstant,
    isWeight_norm_rpow (n := 2) (by norm_num) (by norm_num), hω_nonconst, hA, hf_morrey,
    by simp, fun y hy ↦ Set.indicator_of_notMem hy _⟩
  · norm_num
  · rw [four_conjExponent_toReal,
      show ((8 / 3 : ℝ) / (4 / 3 : ℝ)).conjExponent = 2 by rw [Real.conjExponent]; norm_num]
    split_ifs <;> simp <;> norm_num

end Papers.arxiv_2510_00426

end
