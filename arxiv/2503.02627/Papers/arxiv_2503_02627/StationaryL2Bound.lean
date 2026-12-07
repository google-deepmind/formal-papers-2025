module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.StationaryExpectation

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Moments.Variance
import Papers.arxiv_2503_02627.Cumulants

/-!
# Uniform-in-Shift Stationary $L^2$ Difference Bound

Formalizes the weighted characteristic-function integrability helpers, uniform-in-shift
mean/variance/remainder estimates, the master uniform $L^2$-difference bound between
non-stationary and stationary perturbed lattice linear statistics, and its $d \le 2$ convergence
corollary from the stationary-lattice section of Gabriel Mastrilli,
*Asymptotic fluctuations of smooth linear statistics of independently perturbed lattices*,
`arXiv:2503.02627v1`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.integrable_fourier_sq_mul_one_sub_charFun_stat`: integrability of
  $k \mapsto \|\mathcal{F}[g](k)\|^2 (1 - |\varphi(k / r)|^2)$.
- `Papers.arxiv_2503_02627.integrable_fourier_sq_mul_norm_sq_mul_one_sub_charFun_stat`:
  integrability of $k \mapsto \|\mathcal{F}[f](k)\|^2 \|k\|^2 (1 - |\varphi(k / r)|^2)$.
- `Papers.arxiv_2503_02627.integral_sq_sub_nonStat_stat_le`: uniform-in-shift $L^2$ upper bound
  on $\mathbb{E}[(T_r^0 - T_r^1)^2]$ for any square-integrable shift $U$ independent of $\xi$.
- `Papers.arxiv_2503_02627.tendsto_weighted_fourier_integral_zero`: dominated convergence of
  $\int \|\mathcal{F}[f](k)\|^2 \|k\|^2 (1 - |\varphi(k / r)|^2)\,\mathrm{d}k \to 0$.
- `Papers.arxiv_2503_02627.tendsto_integral_sq_sub_nonStat_stat_zero_of_dim_le_two`:
  convergence $\mathbb{E}[(T_r^0 - T_r^1)^2] \to 0$ as $r \to \infty$ for $d \le 2$.

## Source correspondence

- `main.tex`:
  - Section 5, Eq. (44):
    `integral_sq_sub_nonStat_stat_le`, `tendsto_weighted_fourier_integral_zero`,
    `tendsto_integral_sq_sub_nonStat_stat_zero_of_dim_le_two`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Weighted Characteristic-Function Integrability and Convolution Tail Bounds -/

private theorem integrable_mul_charFun_sq_of_integrable {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEMeasurable X P) (r : ℝ) {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_cont : Continuous w) (hw_nn : ∀ k, 0 ≤ w k) (hw_int : Integrable w volume) :
    Integrable (fun k ↦ w k * ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2) volume := by
  have hφ := stat_continuous_perturbationCharFun hX
  have hasm : AEStronglyMeasurable
      (fun k ↦ w k * ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2) volume :=
    (hw_cont.mul ((hφ.comp (continuous_const_smul r⁻¹)).norm.pow 2)).aestronglyMeasurable
  refine hw_int.mono' hasm (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hw_nn k) (sq_nonneg _))]
  exact mul_le_of_le_one_right (hw_nn k)
    (pow_le_one₀ (norm_nonneg _) (norm_perturbationCharFun_le X P _))

private theorem integrable_fourier_sq_mul_charFun_sq_stat {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (r : ℝ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal g k‖ ^ 2 * ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2) volume :=
  integrable_mul_charFun_sq_of_integrable hX r
    ((continuous_fourierPaperReal_schwartz g).norm.pow 2) (fun _ ↦ sq_nonneg _)
    (integrable_norm_sq_fourierPaperReal g)

/-- Integrability of $k \mapsto \|\mathcal{F}[g](k)\|^2 (1 - |\varphi(k / r)|^2)$. -/
theorem integrable_fourier_sq_mul_one_sub_charFun_stat {d : ℕ}
    (g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (r : ℝ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal g k‖ ^ 2 * (1 - ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2))
      volume := by
  have hint := (integrable_norm_sq_fourierPaperReal g).sub
    (integrable_fourier_sq_mul_charFun_sq_stat g hX r)
  exact hint.congr (Filter.Eventually.of_forall fun k ↦ by dsimp only; rw [Pi.sub_apply]; ring)

/-- Integrability of $k \mapsto \|\mathcal{F}[f](k)\|^2 \|k\|^2 (1 - |\varphi(k / r)|^2)$. -/
theorem integrable_fourier_sq_mul_norm_sq_mul_one_sub_charFun_stat {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    (r : ℝ) :
    Integrable (fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
        (1 - ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2)) volume := by
  have hcont : Continuous fun k : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 :=
    ((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul (continuous_norm.pow 2)
  have hint := (stat_integrable_norm_sq_fourierPaperReal_mul_norm_sq f).sub
    (integrable_mul_charFun_sq_of_integrable hX r hcont (fun _ ↦ by positivity)
      (stat_integrable_norm_sq_fourierPaperReal_mul_norm_sq f))
  exact hint.congr (Filter.Eventually.of_forall fun k ↦ by dsimp only; rw [Pi.sub_apply]; ring)

private theorem norm_one_sub_exp_mul_I_sq_le (θ : ℝ) :
    ‖1 - Complex.exp (-(θ * Complex.I))‖ ^ 2 ≤ θ ^ 2 := by
  have hexp : 1 - Complex.exp (-(θ * Complex.I)) =
      ((1 - Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
    rw [show -(θ * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast; ring
  rw [hexp, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  have htrig : (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
    have hcos : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring, Real.cos_sq'] at this; linarith
    have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2); rwa [show 2 * (θ / 2) = θ by ring] at this
    rw [hcos, hsin]
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith [sq_nonneg (Real.sin (θ / 2)), sq_nonneg (Real.cos (θ / 2))]
  rw [htrig]
  have hle : |Real.sin (θ / 2)| ≤ |θ / 2| := Real.abs_sin_le_abs
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  linarith

private theorem uniform_conv_norm_tail_bound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {β : ℝ} (hβ : 0 < β) :
    ∃ C ≥ 0, ∀ {r : ℝ} (hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d))
      {φ : EuclideanSpace ℝ (Fin d) → ℂ} (_hφ : ∀ y, ‖φ y‖ ≤ 1),
      Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        ‖starRingEnd ℂ (fourierPaperReal
          (dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u)))
            (zero_lt_one.trans_le hr).ne')
          (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖) ∧
      (∑' x : {x : Fin d → ℤ // x ≠ 0},
        ‖starRingEnd ℂ (fourierPaperReal
          (dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u)))
            (zero_lt_one.trans_le hr).ne')
          (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖) ≤ C * r ^ (-β) := by
  let K : ℕ := ⌈(d : ℝ) + β⌉₊
  have hK : (d : ℝ) + β ≤ K := Nat.le_ceil _
  rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le f K with ⟨M_K, hM_K0, hM_K⟩
  have hF_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal f y‖) volume :=
    (integrable_fourierPaperReal_schwartz f).norm
  let I_F : ℝ := ∫ y : EuclideanSpace ℝ (Fin d), ‖fourierPaperReal f y‖
  have hI_F0 : 0 ≤ I_F := integral_nonneg fun _ ↦ norm_nonneg _
  have hsum_nz : Summable fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) :=
    (summable_norm_intLatticeVec_rpow (by linarith : -((d : ℝ) + β) < -(d : ℝ))).subtype _
  let C_conv : ℝ := 2 ^ (K + 1) * M_K * I_F
  have hC_conv0 : 0 ≤ C_conv := by positivity
  refine ⟨C_conv * ∑' x : {x : Fin d → ℤ // x ≠ 0}, ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)),
    mul_nonneg hC_conv0 (tsum_nonneg fun _ ↦ by positivity), fun {r} hr1 u {φ} hφ ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  have hconv_bound : ∀ x : {x : Fin d → ℤ // x ≠ 0},
      ‖starRingEnd ℂ (fourierPaperReal
        (dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u))) hr.ne')
        (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖ ≤
      C_conv * r ^ (-β) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by
    intro x
    have hmul_dil : dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u))) hr.ne' =
        mulSchwartz (dilateSchwartz f hr.ne')
          (dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne') := by
      ext z; simp [dilateSchwartz_apply, mulSchwartz_apply]
    rw [hmul_dil]
    have hconv := congrFun (conj_fourierPaperReal_mul_schwartz (dilateSchwartz f hr.ne')
      (dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne')) (intLatticeVec x.1)
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hφ _)).trans ?_
    rw [← hconv, MeasureTheory.convolution_mul]
    have hpt_int : ∀ t : EuclideanSpace ℝ (Fin d),
        ‖starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') t) *
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne')
            (intLatticeVec x.1 - t))‖ =
        r ^ d * r ^ d *
          (‖fourierPaperReal f (r • t)‖ *
            ‖fourierPaperReal f (r • (intLatticeVec x.1 - t))‖) := fun t ↦ by
      rw [norm_mul, conj_fourierPaperReal_dilate_shiftSchwartz f hr u _, norm_mul,
        show 2 * Real.pi * Complex.I * (⟪u, intLatticeVec x.1 - t⟫ : ℂ) =
          ((2 * Real.pi * ⟪u, intLatticeVec x.1 - t⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, RCLike.norm_conj, RCLike.norm_conj,
        fourierPaperReal_dilateSchwartz f hr, fourierPaperReal_dilateSchwartz f hr,
        norm_mul, norm_mul, Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le]
      ring
    have hnorm_le : ‖∫ t, starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') t) *
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne')
            (intLatticeVec x.1 - t))‖ ≤
        r ^ d * ∫ s, ‖fourierPaperReal f s‖ *
          ‖fourierPaperReal f (r • intLatticeVec x.1 - s)‖ := by
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp_rw [hpt_int, integral_const_mul]
      have hchg := Measure.integral_comp_smul
        (fun s : EuclideanSpace ℝ (Fin d) ↦
          ‖fourierPaperReal f s‖ * ‖fourierPaperReal f (r • intLatticeVec x.1 - s)‖) r
        (μ := volume)
      rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_of_pos (pow_pos hr d),
        smul_eq_mul] at hchg
      simp_rw [smul_sub]
      rw [hchg]
      have hpow_ne : r ^ d ≠ 0 := pow_ne_zero d hr.ne'
      field_simp [hpow_ne]
    refine hnorm_le.trans ?_
    let w : EuclideanSpace ℝ (Fin d) := r • intLatticeVec x.1
    have hw_norm : ‖w‖ = r * ‖intLatticeVec x.1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
    have hx_ge1 : 1 ≤ ‖intLatticeVec x.1‖ := by
      have h1 : (1 : ℝ) ≤ ‖x.1‖ := by
        obtain ⟨j, hj⟩ : ∃ j : Fin d, x.1 j ≠ 0 := by
          by_contra! h; exact x.2 (funext h)
        have hj1 : (1 : ℝ) ≤ ‖x.1 j‖ := by
          rw [← Int.norm_cast_real, Real.norm_eq_abs]; exact_mod_cast Int.one_le_abs hj
        exact hj1.trans (norm_le_pi_norm x.1 j)
      exact h1.trans (norm_pi_int_le_intLatticeVec x.1)
    have hw_ge1 : 1 ≤ ‖w‖ := by rw [hw_norm]; nlinarith
    have hw_pos : 0 < ‖w‖ := zero_lt_one.trans_le hw_ge1
    have hpt_decay : ∀ s : EuclideanSpace ℝ (Fin d),
        ‖w‖ ^ K * (‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖) ≤
          2 ^ K * M_K * (‖fourierPaperReal f (w - s)‖ + ‖fourierPaperReal f s‖) := fun s ↦ by
      have htri : ‖w‖ ≤ ‖s‖ + ‖w - s‖ := by
        simpa [add_sub_cancel] using norm_add_le s (w - s)
      rcases le_total ‖w - s‖ ‖s‖ with hle | hle
      · have hw_le : ‖w‖ ≤ 2 * ‖s‖ := by linarith
        have hpow : ‖w‖ ^ K ≤ 2 ^ K * ‖s‖ ^ K := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw_le K
        calc ‖w‖ ^ K * (‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖)
            ≤ (2 ^ K * ‖s‖ ^ K) * (‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = 2 ^ K * (‖s‖ ^ K * ‖fourierPaperReal f s‖) * ‖fourierPaperReal f (w - s)‖ := by
              ring
          _ ≤ 2 ^ K * M_K * ‖fourierPaperReal f (w - s)‖ := by gcongr; exact hM_K s
          _ ≤ 2 ^ K * M_K * (‖fourierPaperReal f (w - s)‖ + ‖fourierPaperReal f s‖) := by
              gcongr; linarith [norm_nonneg (fourierPaperReal f s)]
      · have hw_le : ‖w‖ ≤ 2 * ‖w - s‖ := by linarith
        have hpow : ‖w‖ ^ K ≤ 2 ^ K * ‖w - s‖ ^ K := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hw_le K
        calc ‖w‖ ^ K * (‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖)
            ≤ (2 ^ K * ‖w - s‖ ^ K) * (‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖) :=
              mul_le_mul_of_nonneg_right hpow (by positivity)
          _ = 2 ^ K * (‖w - s‖ ^ K * ‖fourierPaperReal f (w - s)‖) *
                ‖fourierPaperReal f s‖ := by ring
          _ ≤ 2 ^ K * M_K * ‖fourierPaperReal f s‖ := by gcongr; exact hM_K (w - s)
          _ ≤ 2 ^ K * M_K * (‖fourierPaperReal f (w - s)‖ + ‖fourierPaperReal f s‖) := by
              gcongr; linarith [norm_nonneg (fourierPaperReal f (w - s))]
    have hint_prod : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦
        ‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖) volume := by
      rcases exists_pow_mul_norm_fourierPaperReal_schwartz_le f 0 with ⟨M₀, _, hM₀⟩
      refine (hF_int.mul_const M₀).mono'
        ((continuous_fourierPaperReal_schwartz f).norm.mul
          ((continuous_fourierPaperReal_schwartz f).comp
            (continuous_const.sub continuous_id)).norm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (by simpa using hM₀ (w - s)) (norm_nonneg _))
    have hint_rhs : Integrable (fun s : EuclideanSpace ℝ (Fin d) ↦
        2 ^ K * M_K * (‖fourierPaperReal f (w - s)‖ + ‖fourierPaperReal f s‖)) volume :=
      ((hF_int.comp_sub_left w).add hF_int).const_mul _
    have hint_decay : ‖w‖ ^ K * ∫ s, ‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖ ≤
        C_conv := by
      rw [← integral_const_mul]
      refine (integral_mono (hint_prod.const_mul _) hint_rhs hpt_decay).trans_eq ?_
      rw [integral_const_mul, integral_add (hF_int.comp_sub_left w) hF_int,
        integral_sub_left_eq_self (fun s ↦ ‖fourierPaperReal f s‖) volume w]
      dsimp only [C_conv, I_F]; rw [pow_succ]; ring
    have hint_le : ∫ s, ‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖ ≤
        C_conv * ‖w‖ ^ (-((d : ℝ) + β)) := by
      calc ∫ s, ‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖
          ≤ C_conv * (‖w‖ ^ K)⁻¹ := by
            rw [← div_eq_mul_inv, le_div_iff₀' (pow_pos hw_pos K)]; exact hint_decay
        _ = C_conv * ‖w‖ ^ (-(K : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_neg hw_pos.le]
        _ ≤ C_conv * ‖w‖ ^ (-((d : ℝ) + β)) := by
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hw_ge1 (by linarith)) hC_conv0
    calc r ^ d * ∫ s, ‖fourierPaperReal f s‖ * ‖fourierPaperReal f (w - s)‖
        ≤ r ^ d * (C_conv * ‖w‖ ^ (-((d : ℝ) + β))) := by gcongr
      _ = C_conv * r ^ (-β) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by
          rw [hw_norm, Real.mul_rpow hr.le (zero_le_one.trans hx_ge1), ← Real.rpow_natCast r d]
          have hpow_r : r ^ (d : ℝ) * r ^ (-((d : ℝ) + β)) = r ^ (-β) := by
            rw [← Real.rpow_add hr]; congr 1; ring
          calc r ^ (d : ℝ) * (C_conv * (r ^ (-((d : ℝ) + β)) *
                  ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β))))
              = C_conv * (r ^ (d : ℝ) * r ^ (-((d : ℝ) + β))) *
                  ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by ring
            _ = C_conv * r ^ (-β) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) := by rw [hpow_r]
  have hsum_lhs : Summable fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      ‖starRingEnd ℂ (fourierPaperReal
        (dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u))) hr.ne')
        (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hconv_bound
      (hsum_nz.mul_left (C_conv * r ^ (-β)))
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' x : {x : Fin d → ℤ // x ≠ 0},
        ‖starRingEnd ℂ (fourierPaperReal
          (dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u))) hr.ne')
          (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖
      ≤ ∑' x : {x : Fin d → ℤ // x ≠ 0},
          (C_conv * r ^ (-β)) * ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β)) :=
        hsum_lhs.tsum_le_tsum hconv_bound (hsum_nz.mul_left (C_conv * r ^ (-β)))
    _ = (C_conv * ∑' x : {x : Fin d → ℤ // x ≠ 0},
          ‖intLatticeVec x.1‖ ^ (-((d : ℝ) + β))) * r ^ (-β) := by
        rw [tsum_mul_left]; ring

private theorem tsum_sub_zero_eq_tsum_ne_zero_loc {d : ℕ} {s : (Fin d → ℤ) → ℂ} (hs : Summable s) :
    (∑' x : Fin d → ℤ, s x) - s 0 = ∑' x : {x : Fin d → ℤ // x ≠ 0}, s x.1 := by
  classical
  have hsub : (∑' x : {x : Fin d → ℤ // x ≠ 0}, s x.1) =
      ∑' x : Fin d → ℤ, ite (x = 0) 0 (s x) := by
    rw [show (∑' x : {x : Fin d → ℤ // x ≠ 0}, s x.1) =
        ∑' x : ({x : Fin d → ℤ | x ≠ 0} : Set (Fin d → ℤ)), s x.1 from rfl,
      tsum_subtype ({x : Fin d → ℤ | x ≠ 0}) s]
    refine tsum_congr fun x ↦ ?_; by_cases hx : x = 0 <;> simp [Set.indicator, hx]
  rw [hs.tsum_eq_add_tsum_ite (0 : Fin d → ℤ), hsub, add_sub_cancel_left]

/-! ### 2. Fixed-Shift Mean, Variance, and Integral Estimates -/

private noncomputable def shiftedCharWeight {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    (u y : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((1 - Complex.exp (2 * Real.pi * Complex.I * ⟪u, y⟫)) / 2) * perturbationCharFun X P y

private theorem norm_shiftedCharWeight_le {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (X : Ω → EuclideanSpace ℝ (Fin d))
    (u y : EuclideanSpace ℝ (Fin d)) :
    ‖shiftedCharWeight P X u y‖ ≤ 1 := by
  dsimp only [shiftedCharWeight]; rw [norm_mul, norm_div, Complex.norm_ofNat]
  have h1 : ‖1 - Complex.exp (2 * Real.pi * Complex.I * (⟪u, y⟫ : ℂ))‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, show 2 * Real.pi * Complex.I * (⟪u, y⟫ : ℂ) =
      ((2 * Real.pi * ⟪u, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  exact (mul_le_of_le_one_right (by positivity) (norm_perturbationCharFun_le X P y)).trans
    ((div_le_one zero_lt_two).mpr h1)

private theorem fourier_dilate_sub_shift_mul {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → EuclideanSpace ℝ (Fin d))
    {r : ℝ} (hr : 0 < r) (u y : EuclideanSpace ℝ (Fin d)) :
    starRingEnd ℂ (fourierPaperReal (dilateSchwartz (f - shiftSchwartz f (r⁻¹ • u)) hr.ne') y) *
        perturbationCharFun X P y =
      2 * (starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') y) *
        shiftedCharWeight P X u y) := by
  have hdg : dilateSchwartz (f - shiftSchwartz f (r⁻¹ • u)) hr.ne' =
      dilateSchwartz f hr.ne' - dilateSchwartz (shiftSchwartz f (r⁻¹ • u)) hr.ne' := by
    ext z; simp [dilateSchwartz_apply]
  rw [hdg, fourierPaperReal_sub, map_sub, conj_fourierPaperReal_dilate_shiftSchwartz f hr u y]
  dsimp only [shiftedCharWeight]; ring

private theorem fixed_shift_mean_bound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C_mean ≥ 0, ∀ {r : ℝ}, 1 ≤ r → ∀ u : EuclideanSpace ℝ (Fin d),
      |∫ ω, nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r ω ∂P| ≤
        C_mean * r ^ (-β) := by
  rcases lemma_tail_of_norm_le_one (le_refl 1) (fun _ : Fin 1 ↦ f) hβ with ⟨C₁, hC₁0, hC₁⟩
  refine ⟨2 * C₁, mul_nonneg zero_le_two hC₁0, fun {r} hr1 u ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := f - shiftSchwartz f (r⁻¹ • u)
  let ψ_u := shiftedCharWeight P (ξ 0) u
  have hψ_u : ∀ y, ‖ψ_u y‖ ≤ 1 := norm_shiftedCharWeight_le (ξ 0) u
  have h1 := diagCumulant_nonStatLinearStat_eq_tsum (le_refl 1) g hξ_indep hξ_id hr
  rw [diagCumulant_one, Finset.Icc_self, Finset.sum_singleton,
    finpartition_filter_card_one_stat (le_refl 1), Finset.sum_singleton] at h1
  have hc1 : (-1 : ℂ) ^ (1 - 1) * ((1 - 1).factorial : ℂ) = 1 := by norm_num
  have hparts_top := finpartition_univ_parts_top_stat (le_refl 1)
  have hcard1 : (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.card = 1 := by
    rw [hparts_top, Finset.card_singleton]
  rw [hc1, one_mul] at h1
  have hsimp_term : ∀ x : Fin d → ℤ,
      iteratedConv (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.card
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (fun z ↦ g (r⁻¹ • z) ^
          ((⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.equivFin.symm i).1.card) y) *
          perturbationCharFun (ξ 0) P y) (intLatticeVec x) =
      2 * (starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') (intLatticeVec x)) *
        ψ_u (intLatticeVec x)) := fun x ↦ by
    rw [iteratedConv_eq_one_apply_stat hcard1]
    have hcard_mem : ∀ b ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts,
        b.card = 1 := fun b hb ↦ by rw [hparts_top, Finset.mem_singleton] at hb; simp [hb]
    rw [hcard_mem _ ((⊤ : Finpartition (Finset.univ : Finset (Fin 1))).parts.equivFin.symm _).2]
    have hdil : (fun z ↦ g (r⁻¹ • z) ^ 1) =
        (dilateSchwartz g hr.ne' : EuclideanSpace ℝ (Fin d) → ℝ) :=
      funext fun z ↦ by rw [pow_one, dilateSchwartz_apply]
    rw [hdil]
    exact fourier_dilate_sub_shift_mul f P (ξ 0) hr u (intLatticeVec x)
  simp_rw [hsimp_term] at h1
  have h0_zero : 2 * (starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne')
      (intLatticeVec (0 : Fin d → ℤ))) * ψ_u (intLatticeVec (0 : Fin d → ℤ))) = 0 := by
    dsimp only [ψ_u, shiftedCharWeight]; simp
  have htail1 := hC₁ hr hψ_u
  have hnorm_sum : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      ‖starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') (intLatticeVec x.1)) *
        ψ_u (intLatticeVec x.1)‖) :=
    htail1.1.congr fun x ↦ by rw [iteratedConv_one]
  have hsum1 : Summable (fun x : Fin d → ℤ ↦
      2 * (starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') (intLatticeVec x)) *
        ψ_u (intLatticeVec x))) := by
    have hnz_base : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') (intLatticeVec x.1)) *
          ψ_u (intLatticeVec x.1)) := hnorm_sum.of_norm
    have hnz : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
        2 * (starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') (intLatticeVec x.1)) *
          ψ_u (intLatticeVec x.1))) := hnz_base.mul_left 2
    have hind : Summable (({0} : Set (Fin d → ℤ))ᶜ.indicator fun x ↦
        2 * (starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') (intLatticeVec x)) *
          ψ_u (intLatticeVec x))) :=
      summable_subtype_iff_indicator.mp hnz
    exact (hind.add (hasSum_ite_eq (0 : Fin d → ℤ) (0 : ℂ)).summable).congr fun x ↦ by
      by_cases hx : x = 0
      · subst hx; simp [Set.indicator, ψ_u, shiftedCharWeight]
      · simp [Set.indicator, hx]
  have hsub := tsum_sub_zero_eq_tsum_ne_zero_loc hsum1
  rw [h0_zero, sub_zero] at hsub
  rw [hsub] at h1
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1, tsum_mul_left, norm_mul, Complex.norm_ofNat,
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hnorm_sum).trans ?_) zero_le_two
  simpa only [iteratedConv_one] using htail1.2

private theorem fixed_shift_var_s1_tail_bound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} {β : ℝ} (hβ : 0 < β) :
    ∃ C_s1 ≥ 0, ∀ {r : ℝ} (hr1 : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d)),
      ‖∑' x : {x : Fin d → ℤ // x ≠ 0},
        starRingEnd ℂ (fourierPaperReal
          (dilateSchwartz (powSchwartz (f - shiftSchwartz f (r⁻¹ • u)) 2 (by decide))
            (zero_lt_one.trans_le hr1).ne')
          (intLatticeVec x.1)) *
          perturbationCharFun X P (intLatticeVec x.1)‖ ≤ C_s1 * r ^ (-β) := by
  rcases lemma_tail_of_norm_le_one (le_refl 1) (fun _ : Fin 1 ↦ powSchwartz f 2 (by decide)) hβ
    with ⟨C_sq, hC_sq0, hC_sq⟩
  rcases uniform_conv_norm_tail_bound f hβ with ⟨C_cr, hC_cr0, hC_cr⟩
  refine ⟨2 * C_sq + 2 * C_cr, by positivity, fun {r} hr1 u ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := f - shiftSchwartz f (r⁻¹ • u)
  let φ := perturbationCharFun X P
  have hpow_g : powSchwartz g 2 (by decide) =
      powSchwartz f 2 (by decide) +
        shiftSchwartz (powSchwartz f 2 (by decide)) (r⁻¹ • u) -
        (2 : ℝ) • mulSchwartz f (shiftSchwartz f (r⁻¹ • u)) := by
    ext z
    simp only [g, powSchwartz_apply, sub_apply, add_apply, smul_apply, shiftSchwartz_apply,
      mulSchwartz_apply, smul_eq_mul]
    ring
  have hdil_g : dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne' =
      dilateSchwartz (powSchwartz f 2 (by decide)) hr.ne' +
        dilateSchwartz (shiftSchwartz (powSchwartz f 2 (by decide)) (r⁻¹ • u)) hr.ne' -
        (2 : ℝ) • dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u))) hr.ne' := by
    ext z
    simp only [dilateSchwartz_apply, hpow_g, sub_apply, add_apply, smul_apply, smul_eq_mul]
  let a₁ : {x : Fin d → ℤ // x ≠ 0} → ℂ := fun x ↦
    starRingEnd ℂ (fourierPaperReal (dilateSchwartz (powSchwartz f 2 (by decide)) hr.ne')
      (intLatticeVec x.1)) * φ (intLatticeVec x.1)
  let a₂ : {x : Fin d → ℤ // x ≠ 0} → ℂ := fun x ↦
    starRingEnd ℂ (fourierPaperReal (dilateSchwartz (powSchwartz f 2 (by decide)) hr.ne')
      (intLatticeVec x.1)) *
      (Complex.exp (2 * Real.pi * Complex.I * ⟪u, intLatticeVec x.1⟫) * φ (intLatticeVec x.1))
  let a₃ : {x : Fin d → ℤ // x ≠ 0} → ℂ := fun x ↦
    starRingEnd ℂ (fourierPaperReal
      (dilateSchwartz (mulSchwartz f (shiftSchwartz f (r⁻¹ • u))) hr.ne')
      (intLatticeVec x.1)) * φ (intLatticeVec x.1)
  have hs₁_split : ∀ x : {x : Fin d → ℤ // x ≠ 0},
      starRingEnd ℂ (fourierPaperReal (dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne')
        (intLatticeVec x.1)) * φ (intLatticeVec x.1) = a₁ x + a₂ x - 2 * a₃ x := fun x ↦ by
    dsimp only [a₁, a₂, a₃]
    rw [hdil_g, fourierPaperReal_sub, fourierPaperReal_add, fourierPaperReal_smul_real,
      map_sub, map_add, map_mul, Complex.conj_ofReal, Complex.ofReal_ofNat,
      conj_fourierPaperReal_dilate_shiftSchwartz (powSchwartz f 2 (by decide)) hr u _]
    ring
  have ht₁ := hC_sq hr (φ := φ) (fun y ↦ norm_perturbationCharFun_le X P y)
  have ht₂ := hC_sq hr
    (φ := fun y ↦ Complex.exp (2 * Real.pi * Complex.I * ⟪u, y⟫) * φ y) fun y ↦ by
      rw [norm_mul, show 2 * Real.pi * Complex.I * (⟪u, y⟫ : ℂ) =
        ((2 * Real.pi * ⟪u, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
      exact norm_perturbationCharFun_le X P y
  have ht₃ := hC_cr hr1 u (φ := φ) (fun y ↦ norm_perturbationCharFun_le X P y)
  have hna₁ : Summable (fun x ↦ ‖a₁ x‖) :=
    ht₁.1.congr fun x ↦ by dsimp only [a₁]; rw [iteratedConv_one]
  have hna₂ : Summable (fun x ↦ ‖a₂ x‖) :=
    ht₂.1.congr fun x ↦ by dsimp only [a₂]; rw [iteratedConv_one]
  have hna₃ : Summable (fun x ↦ ‖a₃ x‖) := ht₃.1
  have hpt_le : ∀ x : {x : Fin d → ℤ // x ≠ 0},
      ‖starRingEnd ℂ (fourierPaperReal (dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne')
        (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖ ≤
      ‖a₁ x‖ + ‖a₂ x‖ + 2 * ‖a₃ x‖ := fun x ↦ by
    rw [hs₁_split x]
    calc ‖a₁ x + a₂ x - 2 * a₃ x‖ ≤ ‖a₁ x + a₂ x‖ + ‖2 * a₃ x‖ := norm_sub_le _ _
      _ ≤ ‖a₁ x‖ + ‖a₂ x‖ + 2 * ‖a₃ x‖ := by
          rw [norm_mul, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
  have hsum_norm : Summable (fun x : {x : Fin d → ℤ // x ≠ 0} ↦
      ‖starRingEnd ℂ (fourierPaperReal (dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne')
        (intLatticeVec x.1)) * φ (intLatticeVec x.1)‖) :=
    ((hna₁.add hna₂).add (hna₃.mul_left 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt_le
  refine (norm_tsum_le_tsum_norm hsum_norm).trans ?_
  have hle_sum := hsum_norm.tsum_le_tsum hpt_le ((hna₁.add hna₂).add (hna₃.mul_left 2))
  rw [(hna₁.add hna₂).tsum_add (hna₃.mul_left 2), hna₁.tsum_add hna₂, tsum_mul_left] at hle_sum
  have hb₁ : (∑' x, ‖a₁ x‖) ≤ C_sq * r ^ (-β) := by
    simpa only [a₁, iteratedConv_one] using ht₁.2
  have hb₂ : (∑' x, ‖a₂ x‖) ≤ C_sq * r ^ (-β) := by
    simpa only [a₂, iteratedConv_one] using ht₂.2
  have hb₃ : (∑' x, ‖a₃ x‖) ≤ C_cr * r ^ (-β) := ht₃.2
  linarith

private theorem fixed_shift_var_rem_bound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C_var ≥ 0, ∀ {r : ℝ}, 1 ≤ r → ∀ u : EuclideanSpace ℝ (Fin d),
      |variance (nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r) P -
        r ^ d * ∫ k, ‖fourierPaperReal (f - shiftSchwartz f (r⁻¹ • u)) k‖ ^ 2 *
          (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)| ≤
      C_var * r ^ (-β) := by
  rcases fixed_shift_var_s1_tail_bound f (X := ξ 0) (P := P) hβ with ⟨C_s1, hC_s1, hs1_ub⟩
  rcases lemma_tail_of_norm_le_one (by decide : 1 ≤ 2) (fun _ : Fin 2 ↦ f) hβ with ⟨C₂, hC₂0, hC₂⟩
  refine ⟨C_s1 + 4 * C₂, by positivity, fun {r} hr1 u ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := f - shiftSchwartz f (r⁻¹ • u)
  let φ := perturbationCharFun (ξ 0) P
  let ψ_u := shiftedCharWeight P (ξ 0) u
  have hψ_u : ∀ y, ‖ψ_u y‖ ≤ 1 := norm_shiftedCharWeight_le (ξ 0) u
  have h2 := diagCumulant_nonStatLinearStat_eq_tsum (by decide : 1 ≤ 2) g hξ_indep hξ_id hr
  rw [diagCumulant_two_nonStatLinearStat g hξ_indep hξ_id hr,
    show Finset.Icc (1 : ℕ) 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    finpartition_filter_card_one_stat (by decide : 1 ≤ 2)] at h2
  have hparts_top := finpartition_univ_parts_top_stat (by decide : 1 ≤ 2)
  have h2_filter : ((Finset.univ : Finset (Finpartition (Finset.univ : Finset (Fin 2)))).filter
      fun Q ↦ Q.parts.card = 2) = {⊥} := by
    ext Q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hcard ↦ ?_, fun h ↦ h ▸ by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]⟩
    have hmem_card1 : ∀ T ∈ Q.parts, T.card = 1 := fun T hT ↦ by
      have hge1 : ∀ S ∈ Q.parts, 1 ≤ S.card :=
        fun S hS ↦ Finset.one_le_card.mpr (Q.nonempty_of_mem_parts hS)
      have hsum := Q.sum_card_parts; rw [Finset.card_univ, Fintype.card_fin] at hsum
      have hrest : (Q.parts.erase T).card ≤ ∑ S ∈ Q.parts.erase T, S.card :=
        (by simp : (Q.parts.erase T).card = ∑ _S ∈ Q.parts.erase T, 1).trans_le
          (Finset.sum_le_sum fun S hS ↦ hge1 S (Finset.mem_of_mem_erase hS))
      rw [Finset.card_erase_of_mem hT, hcard] at hrest
      have hsplit := Finset.add_sum_erase Q.parts Finset.card hT
      have hT_pos := hge1 T hT; omega
    ext S; rw [Finpartition.mem_bot_iff]; constructor
    · intro hS; obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (hmem_card1 S hS)
      exact ⟨a, Finset.mem_univ a, rfl⟩
    · rintro ⟨a, _, rfl⟩
      obtain ⟨T, hT, haT⟩ := Q.exists_mem (Finset.mem_univ a)
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (hmem_card1 T hT)
      rwa [Finset.mem_singleton.mp haT]
  rw [h2_filter, Finset.sum_singleton, Finset.sum_singleton] at h2
  have hc1 : (-1 : ℂ) ^ (1 - 1) * ((1 - 1).factorial : ℂ) = 1 := by norm_num
  have hc2 : (-1 : ℂ) ^ (2 - 1) * ((2 - 1).factorial : ℂ) = -1 := by norm_num
  rw [hc1, hc2, one_mul, neg_one_mul] at h2
  let s₁ : (Fin d → ℤ) → ℂ := fun x ↦
    starRingEnd ℂ (fourierPaperReal (dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne')
      (intLatticeVec x)) * φ (intLatticeVec x)
  let s₂ : (Fin d → ℤ) → ℂ := fun x ↦
    iteratedConv 2 (fun _ y ↦
      starRingEnd ℂ (fourierPaperReal (dilateSchwartz g hr.ne') y) * φ y) (intLatticeVec x)
  have hs₁_eq : (∑' x : Fin d → ℤ,
      iteratedConv (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (fun z ↦ g (r⁻¹ • z) ^
          ((⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm i).1.card) y) *
          φ y) (intLatticeVec x)) = ∑' x : Fin d → ℤ, s₁ x := by
    have hcard₁ : (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card = 1 := by
      rw [hparts_top, Finset.card_singleton]
    refine tsum_congr fun x ↦ ?_
    rw [iteratedConv_eq_one_apply_stat hcard₁]
    have hcard_mem1 : ∀ b ∈ (⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
        b.card = 2 := fun b hb ↦ by rw [hparts_top, Finset.mem_singleton] at hb; simp [hb]
    rw [hcard_mem1 _ ((⊤ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm _).2]
    have hdil : (fun z ↦ g (r⁻¹ • z) ^ 2) =
        (dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne' : EuclideanSpace ℝ (Fin d) → ℝ) :=
      funext fun z ↦ by rw [dilateSchwartz_apply, powSchwartz_apply]
    rw [hdil]
  have hs₂_eq : (∑' x : Fin d → ℤ,
      iteratedConv (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card
        (fun i y ↦ starRingEnd ℂ (fourierPaperReal (fun z ↦ g (r⁻¹ • z) ^
          ((⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm i).1.card) y) *
          φ y) (intLatticeVec x)) = ∑' x : Fin d → ℤ, s₂ x := by
    have hcard₂ : (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.card = 2 := by
      rw [Finpartition.card_bot, Finset.card_univ, Fintype.card_fin]
    have hbot_card : ∀ b ∈ (⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts,
        b.card = 1 := fun b hb ↦ by
      rw [Finpartition.mem_bot_iff] at hb; obtain ⟨a, _, ha⟩ := hb; rw [← ha, Finset.card_singleton]
    refine tsum_congr fun x ↦ ?_
    have hrew : ∀ (k : ℕ) (hk : k = 2) (G : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
        (H : Fin 2 → EuclideanSpace ℝ (Fin d) → ℂ),
        (∀ (i : Fin k), G i = H (Fin.cast hk i)) →
        iteratedConv k G (intLatticeVec x) = iteratedConv 2 H (intLatticeVec x) := by
      rintro _ rfl G H hGH; congr 1; exact funext hGH
    refine hrew _ hcard₂ _ _ fun i ↦ ?_
    rw [hbot_card _ ((⊥ : Finpartition (Finset.univ : Finset (Fin 2))).parts.equivFin.symm i).2]
    ext y; congr 2
    have hdil : (fun z ↦ g (r⁻¹ • z) ^ 1) =
        (dilateSchwartz g hr.ne' : EuclideanSpace ℝ (Fin d) → ℝ) :=
      funext fun z ↦ by rw [pow_one, dilateSchwartz_apply]
    rw [hdil]
  rw [hs₁_eq, hs₂_eq] at h2
  have hs₁_sum : Summable s₁ := by
    have hpk := (lemma_poisson_k_0 (le_refl 1)
      (fun _ : Fin 1 ↦ dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne')
      (hξ_id 0).aemeasurable_snd).2.1
    exact hpk.congr fun x ↦ by dsimp only [s₁]; rw [iteratedConv_one]
  have hs₂_sum : Summable s₂ :=
    (lemma_poisson_k_0 (by decide : 1 ≤ 2) (fun _ : Fin 2 ↦ dilateSchwartz g hr.ne')
      (hξ_id 0).aemeasurable_snd).2.1
  have hs₁_0 : s₁ 0 = ((r ^ d * ∫ k, ‖fourierPaperReal g k‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [s₁, φ]
    rw [intLatticeVec_zero, perturbationCharFun_zero, mul_one, fourierPaperReal_zero]
    have hcov := Measure.integral_comp_smul
      (fun x : EuclideanSpace ℝ (Fin d) ↦ g x ^ 2) r⁻¹ (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_pos (pow_pos hr d), smul_eq_mul, ← integral_norm_sq_fourierPaperReal] at hcov
    have heq : (fun x ↦ (dilateSchwartz (powSchwartz g 2 (by decide)) hr.ne' x : ℂ)) =
        fun x ↦ ((g (r⁻¹ • x) ^ 2 : ℝ) : ℂ) :=
      funext fun x ↦ by rw [dilateSchwartz_apply, powSchwartz_apply]
    rw [heq, integral_complex_ofReal, Complex.conj_ofReal, hcov]
  have hs₂_0 : s₂ 0 = ((r ^ d * ∫ k, ‖fourierPaperReal g k‖ ^ 2 * ‖φ (r⁻¹ • k)‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [s₂]; rw [intLatticeVec_zero, iteratedConv_two, MeasureTheory.convolution_mul]
    have hpt : ∀ y : EuclideanSpace ℝ (Fin d),
        (starRingEnd ℂ (fourierPaperReal (dilateSchwartz g hr.ne') y) * φ y) *
        (starRingEnd ℂ (fourierPaperReal (dilateSchwartz g hr.ne') (0 - y)) * φ (0 - y)) =
        ((r ^ d * (r ^ d * (‖fourierPaperReal g (r • y)‖ ^ 2 * ‖φ y‖ ^ 2)) : ℝ) : ℂ) := by
      intro y
      rw [zero_sub, fourierPaperReal_neg, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hφ_neg : φ (-y) = starRingEnd ℂ (φ y) := perturbationCharFun_neg (ξ 0) P y
      rw [hφ_neg]
      have hmc :
          (starRingEnd ℂ (fourierPaperReal (dilateSchwartz g hr.ne') y) * φ y) *
          (fourierPaperReal (dilateSchwartz g hr.ne') y * starRingEnd ℂ (φ y)) =
          ((‖fourierPaperReal (dilateSchwartz g hr.ne') y‖ ^ 2 * ‖φ y‖ ^ 2 : ℝ) : ℂ) := by
        calc _ = (fourierPaperReal (dilateSchwartz g hr.ne') y *
                  starRingEnd ℂ (fourierPaperReal (dilateSchwartz g hr.ne') y)) *
                (φ y * starRingEnd ℂ (φ y)) := by ring
          _ = _ := by
                rw [Complex.mul_conj, Complex.mul_conj, ← Complex.normSq_eq_norm_sq,
                  ← Complex.normSq_eq_norm_sq, Complex.ofReal_mul]
      rw [hmc]; congr 1
      rw [fourierPaperReal_dilateSchwartz g hr y, norm_mul, Complex.norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hr.le]; ring
    simp_rw [hpt]; rw [integral_complex_ofReal]; congr 1
    have hchg := Measure.integral_comp_smul
      (fun k : EuclideanSpace ℝ (Fin d) ↦ ‖fourierPaperReal g k‖ ^ 2 * ‖φ (r⁻¹ • k)‖ ^ 2)
      r (μ := volume)
    rw [finrank_euclideanSpace, Fintype.card_fin, abs_inv, abs_of_pos (pow_pos hr d),
      smul_eq_mul] at hchg
    simp_rw [inv_smul_smul₀ hr.ne'] at hchg
    rw [integral_const_mul, integral_const_mul, hchg]
    have hpow_ne : r ^ d ≠ 0 := pow_ne_zero d hr.ne'; field_simp [hpow_ne]
  have hmain_eq : s₁ 0 + -s₂ 0 =
      ((r ^ d * ∫ k, ‖fourierPaperReal g k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) : ℝ) : ℂ) := by
    have hint_sq := integrable_norm_sq_fourierPaperReal g
    have hint_phi := integrable_fourier_sq_mul_charFun_sq_stat g (hξ_id 0).aemeasurable_snd r
    rw [hs₁_0, hs₂_0, ← sub_eq_add_neg, ← Complex.ofReal_sub, ← mul_sub,
      ← integral_sub hint_sq hint_phi]
    congr 2; exact integral_congr_ae (Filter.Eventually.of_forall fun k ↦ by ring)
  have hdiff_c : ((variance (nonStatLinearStat g ξ r) P -
      r ^ d * ∫ k, ‖fourierPaperReal g k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) : ℝ) : ℂ) =
      (∑' x : {x : Fin d → ℤ // x ≠ 0}, s₁ x.1) - (∑' x : {x : Fin d → ℤ // x ≠ 0}, s₂ x.1) := by
    rw [Complex.ofReal_sub, h2, ← hmain_eq,
      ← tsum_sub_zero_eq_tsum_ne_zero_loc hs₁_sum, ← tsum_sub_zero_eq_tsum_ne_zero_loc hs₂_sum]
    ring
  have hs₁_tail : ‖∑' x : {x : Fin d → ℤ // x ≠ 0}, s₁ x.1‖ ≤ C_s1 * r ^ (-β) :=
    hs1_ub hr1 u
  have hs₂_tail : ‖∑' x : {x : Fin d → ℤ // x ≠ 0}, s₂ x.1‖ ≤ 4 * C₂ * r ^ (-β) := by
    have ht₂ := hC₂ hr hψ_u
    have hs₂_rew : ∀ x : {x : Fin d → ℤ // x ≠ 0},
        s₂ x.1 = 4 * iteratedConv 2 (fun _ y ↦
          starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') y) * ψ_u y)
          (intLatticeVec x.1) := fun x ↦ by
      dsimp only [s₂]
      rw [iteratedConv_two, iteratedConv_two, MeasureTheory.convolution_mul,
        MeasureTheory.convolution_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [fourier_dilate_sub_shift_mul f P (ξ 0) hr u y,
        fourier_dilate_sub_shift_mul f P (ξ 0) hr u (intLatticeVec x.1 - y)]
      dsimp only [ψ_u]; ring
    simp_rw [hs₂_rew, tsum_mul_left]
    rw [norm_mul, Complex.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm ht₂.1).trans ht₂.2) (by norm_num)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hdiff_c]
  refine (norm_sub_le _ _).trans ?_
  linarith

private theorem fixed_shift_main_integral_bound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P)
    {r : ℝ} (hr : 0 < r) (u : EuclideanSpace ℝ (Fin d)) :
    r ^ d * ∫ k, ‖fourierPaperReal (f - shiftSchwartz f (r⁻¹ • u)) k‖ ^ 2 *
        (1 - ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2) ≤
      4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ ((d : ℝ) - 2) *
        ∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
          (1 - ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2) := by
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := f - shiftSchwartz f (r⁻¹ • u)
  let φ := perturbationCharFun X P
  have h1_nn : ∀ k, 0 ≤ 1 - ‖φ (r⁻¹ • k)‖ ^ 2 := fun k ↦
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_perturbationCharFun_le X P _))
  have hint_lhs := integrable_fourier_sq_mul_one_sub_charFun_stat g hX r
  have hint_rhs := integrable_fourier_sq_mul_norm_sq_mul_one_sub_charFun_stat f hX r
  have hpt : ∀ k : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal g k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) ≤
      (4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ (-(2 : ℝ))) *
        (‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)) := fun k ↦ by
    have hfg : fourierPaperReal g k =
        (1 - Complex.exp (-(2 * Real.pi * Complex.I * ⟪k, r⁻¹ • u⟫))) *
          fourierPaperReal f k := by
      dsimp only [g]; rw [fourierPaperReal_sub, fourierPaperReal_shiftSchwartz]; ring
    rw [hfg, norm_mul, mul_pow]
    have hexp_le : ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (⟪k, r⁻¹ • u⟫ : ℂ)))‖ ^ 2 ≤
        4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ (-(2 : ℝ)) * ‖k‖ ^ 2 := by
      have h1 := norm_one_sub_exp_mul_I_sq_le (2 * Real.pi * ⟪k, r⁻¹ • u⟫)
      rw [show -(2 * Real.pi * Complex.I * (⟪k, r⁻¹ • u⟫ : ℂ)) =
        -(((2 * Real.pi * ⟪k, r⁻¹ • u⟫ : ℝ) : ℂ) * Complex.I) by push_cast; ring]
      refine h1.trans ?_
      have hcs : ⟪k, r⁻¹ • u⟫ ^ 2 ≤ (r⁻¹ * (‖k‖ * ‖u‖)) ^ 2 := by
        rw [inner_smul_right, ← sq_abs (r⁻¹ * ⟪k, u⟫), abs_mul, abs_of_pos (inv_pos.mpr hr)]
        exact pow_le_pow_left₀ (by positivity)
          (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm k u) (inv_nonneg.mpr hr.le)) 2
      have hinv2 : (r⁻¹) ^ 2 = r ^ (-(2 : ℝ)) := by
        rw [Real.rpow_neg hr.le, Real.rpow_two, inv_pow]
      calc (2 * Real.pi * ⟪k, r⁻¹ • u⟫) ^ 2 = 4 * Real.pi ^ 2 * ⟪k, r⁻¹ • u⟫ ^ 2 := by ring
        _ ≤ 4 * Real.pi ^ 2 * (r⁻¹ * (‖k‖ * ‖u‖)) ^ 2 := by gcongr
        _ = 4 * Real.pi ^ 2 * ‖u‖ ^ 2 * (r⁻¹) ^ 2 * ‖k‖ ^ 2 := by ring
        _ = 4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ (-(2 : ℝ)) * ‖k‖ ^ 2 := by rw [hinv2]
    calc ‖1 - Complex.exp (-(2 * Real.pi * Complex.I * (⟪k, r⁻¹ • u⟫ : ℂ)))‖ ^ 2 *
          ‖fourierPaperReal f k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)
        ≤ (4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ (-(2 : ℝ)) * ‖k‖ ^ 2) *
            ‖fourierPaperReal f k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) := by
          gcongr; exact h1_nn k
      _ = (4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ (-(2 : ℝ))) *
            (‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)) := by ring
  have hint_mono := integral_mono hint_lhs (hint_rhs.const_mul _) hpt
  rw [integral_const_mul] at hint_mono
  have hrpow : r ^ d * r ^ (-(2 : ℝ)) = r ^ ((d : ℝ) - 2) := by
    rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, ← sub_eq_add_neg]
  calc r ^ d * ∫ k, ‖fourierPaperReal g k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)
      ≤ r ^ d * ((4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ (-(2 : ℝ))) *
          ∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2)) := by gcongr
    _ = 4 * Real.pi ^ 2 * ‖u‖ ^ 2 * (r ^ d * r ^ (-(2 : ℝ))) *
          ∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) := by ring
    _ = 4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ ((d : ℝ) - 2) *
          ∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 * (1 - ‖φ (r⁻¹ • k)‖ ^ 2) := by rw [hrpow]

private theorem fixed_shift_sq_bound {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C_rem ≥ 0, ∀ {r : ℝ} (_hr : 1 ≤ r) (u : EuclideanSpace ℝ (Fin d)),
      ∫ ω, nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r ω ^ 2 ∂P ≤
        4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ ((d : ℝ) - 2) *
          (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
            (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) +
        C_rem * r ^ (-β) := by
  rcases fixed_shift_mean_bound f hξ_indep hξ_id hβ with ⟨C_m, hC_m0, hmean⟩
  rcases fixed_shift_var_rem_bound f hξ_indep hξ_id hβ with ⟨C_v, hC_v0, hvar⟩
  refine ⟨C_m ^ 2 + C_v, by positivity, fun {r} hr1 u ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ) := f - shiftSchwartz f (r⁻¹ • u)
  have hint1 : Integrable (nonStatLinearStat g ξ r) P := by
    simpa using integrable_pow_nonStatLinearStat g hξ_indep hξ_id hr 1
  have hmem2 : MemLp (nonStatLinearStat g ξ r) 2 P :=
    (memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).mpr
      (integrable_pow_nonStatLinearStat g hξ_indep hξ_id hr 2)
  have hEsq : ∫ ω, nonStatLinearStat g ξ r ω ^ 2 ∂P =
      (∫ ω, nonStatLinearStat g ξ r ω ∂P) ^ 2 + variance (nonStatLinearStat g ξ r) P := by
    have hv := variance_eq_sub hmem2; dsimp only [Pi.pow_apply] at hv; linarith
  have hmean_sq : (∫ ω, nonStatLinearStat g ξ r ω ∂P) ^ 2 ≤ C_m ^ 2 * r ^ (-β) := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (hmean hr1 u) 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast (r ^ (-β)) 2, ← Real.rpow_mul hr.le] at hsq
    have hr_le : r ^ (-β * (2 : ℕ)) ≤ r ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_le hr1 (by push_cast; linarith)
    exact hsq.trans (mul_le_mul_of_nonneg_left hr_le (sq_nonneg _))
  have hvar_ub : variance (nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r) P ≤
      (r ^ d * ∫ k, ‖fourierPaperReal (f - shiftSchwartz f (r⁻¹ • u)) k‖ ^ 2 *
        (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) + C_v * r ^ (-β) :=
    sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (hvar hr1 u)).1
  have hmain_le := fixed_shift_main_integral_bound f (hξ_id 0).aemeasurable_snd hr u
  dsimp only [g] at hEsq hmean_sq
  calc ∫ ω, nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r ω ^ 2 ∂P
      = (∫ ω, nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r ω ∂P) ^ 2 +
          variance (nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r) P := hEsq
    _ ≤ C_m ^ 2 * r ^ (-β) +
          (4 * Real.pi ^ 2 * ‖u‖ ^ 2 * r ^ ((d : ℝ) - 2) *
            (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
              (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) + C_v * r ^ (-β)) :=
        add_le_add hmean_sq (hvar_ub.trans (add_le_add hmain_le le_rfl))
    _ = _ := by ring

/-! ### 3. Master Uniform $L^2$-Difference Bound and $d \le 2$ Convergence -/

/-- Uniform-in-shift $L^2$-difference bound between $T_r^0$ and $T_r^1$: for any Schwartz test
function $f$, i.i.d. perturbations $\xi$, and exponent $\beta > 0$, there exists $C_{\mathrm{rem}}
\ge 0$ (independent of $U$ and $r$) such that for every square-integrable shift $U$ independent
of $\xi$ and every $r \ge 1$,
$\mathbb{E}[(T_r^0 - T_r^1)^2] \le 4\pi^2 \mathbb{E}[\|U\|^2] r^{d-2}
\int_{\mathbb{R}^d} |\mathcal{F}[f](k)|^2 \|k\|^2 (1 - |\varphi(k/r)|^2)\,\mathrm{d}k
+ C_{\mathrm{rem}} r^{-\beta}$. -/
theorem integral_sq_sub_nonStat_stat_le {d : ℕ} (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {β : ℝ} (hβ : 0 < β) :
    ∃ C_rem ≥ 0, ∀ {U : Ω → EuclideanSpace ℝ (Fin d)}
      (_hU_meas : AEMeasurable U P)
      (_hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
      (_hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
      {r : ℝ} (_hr : 1 ≤ r),
      Integrable (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P ∧
      ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P ≤
        4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) * r ^ ((d : ℝ) - 2) *
          (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
            (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) +
        C_rem * r ^ (-β) := by
  rcases fixed_shift_sq_bound f hξ_indep hξ_id hβ with ⟨C_rem, hC_rem0, hbound⟩
  refine ⟨C_rem, hC_rem0, fun {U} hU_meas hU_int hU_indep {r} hr1 ↦ ?_⟩
  have hr : 0 < r := zero_lt_one.trans_le hr1
  let Ξ : Ω → ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) := fun ω x ↦ ξ x ω
  have hΞ_meas : AEMeasurable Ξ P := aemeasurable_pi_iff.2 fun x ↦ (hξ_id x).aemeasurable_fst
  have : IsProbabilityMeasure (P.map U) := (Measure.isProbabilityMeasure_map_iff hU_meas).mpr
    inferInstance
  have : IsProbabilityMeasure (P.map Ξ) := (Measure.isProbabilityMeasure_map_iff hΞ_meas).mpr
    inferInstance
  have hU_law : HasLaw U (P.map U) P := ⟨hU_meas, rfl⟩
  have hΞ_law : HasLaw Ξ (P.map Ξ) P := ⟨hΞ_meas, rfl⟩
  have hpair : HasLaw (fun ω ↦ (U ω, Ξ ω)) ((P.map U).prod (P.map Ξ)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hU_law hΞ_law).mp hU_indep
  let G₀ : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + p.2 x))
  let G₁ : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + p.1 + p.2 x))
  let G : EuclideanSpace ℝ (Fin d) × ((Fin d → ℤ) → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun p ↦ (G₀ p - G₁ p) ^ 2
  have h0_map : AEStronglyMeasurable
      (fun η : (Fin d → ℤ) → EuclideanSpace ℝ (Fin d) ↦
        ∑' x : Fin d → ℤ, f (r⁻¹ • (intLatticeVec x + η x))) (P.map Ξ) := by
    simpa only [add_zero] using aestronglyMeasurable_shifted_tsum_map f hξ_id hr 0
  have hG₁_asm : AEStronglyMeasurable G₁ ((P.map U).prod (P.map Ξ)) :=
    (ae_summable_and_aestronglyMeasurable_prod_stat f hξ_id hU_meas hr).2
  have hG₀_asm : AEStronglyMeasurable G₀ ((P.map U).prod (P.map Ξ)) :=
    h0_map.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hG_asm : AEStronglyMeasurable G ((P.map U).prod (P.map Ξ)) := (hG₀_asm.sub hG₁_asm).pow 2
  have hdiff_asm : AEStronglyMeasurable
      (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P :=
    (((show AEMeasurable (nonStatLinearStat f ξ r) P from by
        simpa only [pow_one] using
          (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1).aemeasurable).sub
      (aemeasurable_statLinearStat f hξ_id hU_meas hU_indep r)).pow_const 2).aestronglyMeasurable
  let H_val : ℝ := ∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
    (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)
  have hH_nn : 0 ≤ H_val := integral_nonneg fun k ↦ mul_nonneg (by positivity)
    (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_perturbationCharFun_le (ξ 0) P _)))
  let A : ℝ := 4 * Real.pi ^ 2 * r ^ ((d : ℝ) - 2) * H_val
  have hA_nn : 0 ≤ A := by positivity
  let B : ℝ := C_rem * r ^ (-β)
  have hB_nn : 0 ≤ B := by positivity
  have hlint_le : (∫⁻ ω, ENNReal.ofReal
      ((nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) ∂P) ≤
      ENNReal.ofReal (A * (∫ ω, ‖U ω‖ ^ 2 ∂P) + B) := by
    have hstat_eq : ∀ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 =
        G (U ω, Ξ ω) := fun ω ↦ by
      dsimp only [G, G₀, G₁, Ξ]
      rw [nonStatLinearStat_def, statLinearStat_def]
    simp_rw [hstat_eq]
    rw [hpair.lintegral_comp hG_asm.aemeasurable.ennreal_ofReal,
      lintegral_prod _ hG_asm.aemeasurable.ennreal_ofReal]
    have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
        (∫⁻ η, ENNReal.ofReal (G (u, η)) ∂(P.map Ξ)) ≤ ENNReal.ofReal (A * ‖u‖ ^ 2 + B) := by
      intro u
      have hGu_asm : AEStronglyMeasurable (fun η ↦ G (u, η)) (P.map Ξ) :=
        (h0_map.sub (aestronglyMeasurable_shifted_tsum_map f hξ_id hr u)).pow 2
      rw [← hΞ_law.lintegral_comp hGu_asm.aemeasurable.ennreal_ofReal]
      have hae_eq : (fun ω ↦ G (u, Ξ ω)) =ᵐ[P]
          fun ω ↦ nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) ξ r ω ^ 2 := by
        filter_upwards [summable_ae_nonStatLinearStat f hξ_indep hξ_id hr,
          summable_ae_nonStatLinearStat (shiftSchwartz f (r⁻¹ • u)) hξ_indep hξ_id hr]
          with ω hω0 hω1
        dsimp only [G, G₀, G₁, Ξ]
        rw [nonStatLinearStat_def]
        have hrew : (fun x : Fin d → ℤ ↦ f (r⁻¹ • (intLatticeVec x + u + ξ x ω))) =
            fun x ↦ shiftSchwartz f (r⁻¹ • u) (r⁻¹ • (intLatticeVec x + ξ x ω)) :=
          funext fun x ↦ by rw [shiftSchwartz_apply, smul_add, smul_add, smul_add]; congr 1; abel
        rw [hrew, ← hω0.tsum_sub hω1]
        congr 1
      rw [lintegral_congr_ae (hae_eq.mono fun ω hω ↦ congrArg ENNReal.ofReal hω),
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_pow_nonStatLinearStat (f - shiftSchwartz f (r⁻¹ • u)) hξ_indep hξ_id hr 2)
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := hbound hr1 u
      dsimp only [A, B, H_val]; linarith
    refine (lintegral_mono hinner).trans ?_
    have h2_asm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2)
        (P.map U) := (continuous_norm.pow 2).aestronglyMeasurable
    have h1 : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2) (P.map U) :=
      (integrable_map_measure h2_asm hU_law.aemeasurable).mpr hU_int
    have hint_u : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ A * ‖u‖ ^ 2 + B) (P.map U) :=
      (h1.const_mul A).add (integrable_const B)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_u
      (Filter.Eventually.of_forall fun _ ↦ add_nonneg (mul_nonneg hA_nn (sq_nonneg _)) hB_nn),
      integral_add (h1.const_mul A) (integrable_const B),
      integral_const_mul, integral_const, probReal_univ, one_smul,
      ← hU_law.integral_comp h2_asm]
    exact le_rfl
  have hint_sq : Integrable
      (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P := by
    refine ⟨hdiff_asm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint_sq, ?_⟩
  have hofReal := ofReal_integral_eq_lintegral_ofReal hint_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  rw [← hofReal] at hlint_le
  have hle := (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg hA_nn (integral_nonneg fun _ ↦ sq_nonneg _)) hB_nn)).mp hlint_le
  dsimp only [A, B, H_val] at hle
  linarith

/-- Dominated convergence to $0$ of the weighted Fourier integral
$\int_{\mathbb{R}^d} \|\mathcal{F}[f](k)\|^2 \|k\|^2 (1 - |\varphi(k / r)|^2)\,\mathrm{d}k$ as
$r \to \infty$. -/
theorem tendsto_weighted_fourier_integral_zero {d : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) :
    Tendsto (fun r : ℝ ↦ ∫ k : EuclideanSpace ℝ (Fin d),
      ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
        (1 - ‖perturbationCharFun X P (r⁻¹ • k)‖ ^ 2)) atTop (𝓝 0) := by
  let φ := perturbationCharFun X P
  have hφ_cont : Continuous φ := stat_continuous_perturbationCharFun hX
  have hbound_int := stat_integrable_norm_sq_fourierPaperReal_mul_norm_sq f
  rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun k ↦ ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2) ?_ ?_ hbound_int ?_
  · exact Filter.Eventually.of_forall fun r ↦
      (integrable_fourier_sq_mul_norm_sq_mul_one_sub_charFun_stat f hX r).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun r ↦ Filter.Eventually.of_forall fun k ↦ by
      have h1_nn : 0 ≤ 1 - ‖φ (r⁻¹ • k)‖ ^ 2 :=
        sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_perturbationCharFun_le X P _))
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h1_nn)]
      exact mul_le_of_le_one_right (by positivity) (by linarith [sq_nonneg ‖φ (r⁻¹ • k)‖])
  · refine Filter.Eventually.of_forall fun k ↦ ?_
    have hinv : Tendsto (fun r : ℝ ↦ r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have hsmul : Tendsto (fun r : ℝ ↦ r⁻¹ • k) atTop (𝓝 (0 : EuclideanSpace ℝ (Fin d))) := by
      simpa using hinv.smul_const k
    have hφ0 : Tendsto (fun r : ℝ ↦ 1 - ‖φ (r⁻¹ • k)‖ ^ 2) atTop (𝓝 0) := by
      have h1 := ((hφ_cont.tendsto 0).comp hsmul).norm.pow 2
      have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub h1
      simpa [φ, perturbationCharFun_zero] using hsub
    simpa using hφ0.const_mul (‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2)

/-- In dimension $d \le 2$, $\mathbb{E}[(T_r^0 - T_r^1)^2] \to 0$ as $r \to \infty$ for any
square-integrable shift $U$ independent of $\xi$ (used for the bounded-variance $d = 2$ CLT). -/
theorem tendsto_integral_sq_sub_nonStat_stat_zero_of_dim_le_two {d : ℕ} (hd : d ≤ 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)} (hU_meas : AEMeasurable U P)
    (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P) :
    Tendsto (fun r : ℝ ↦ ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨C_rem, _, hle⟩
  have hH_lim := tendsto_weighted_fourier_integral_zero f (hξ_id 0).aemeasurable_snd
  have hupper : Tendsto (fun r : ℝ ↦
      4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) *
        (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
          (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) +
      C_rem * r ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    simpa using (hH_lim.const_mul _).add ((tendsto_rpow_neg_atTop zero_lt_one).const_mul C_rem)
  refine squeeze_zero' (Filter.Eventually.of_forall fun r ↦
      integral_nonneg fun _ ↦ sq_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
  refine (hle hU_meas hU_int hU_indep hr1).2.trans ?_
  have hr_le : r ^ ((d : ℝ) - 2) ≤ 1 := by
    have hd2 : (d : ℝ) - 2 ≤ 0 := by
      have : (d : ℝ) ≤ 2 := by exact_mod_cast hd
      linarith
    exact Real.rpow_le_one_of_one_le_of_nonpos hr1 hd2
  have hH_nn : 0 ≤ ∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
      (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2) :=
    integral_nonneg fun k ↦ mul_nonneg (by positivity)
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_perturbationCharFun_le (ξ 0) P _)))
  have hU_nn : 0 ≤ ∫ ω, ‖U ω‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hmul : 4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) * r ^ ((d : ℝ) - 2) *
      (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
        (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) ≤
      4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) *
      (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
        (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2)) := by
    calc _ = (4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) *
              (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
                (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2))) * r ^ ((d : ℝ) - 2) := by
            ring
      _ ≤ (4 * Real.pi ^ 2 * (∫ ω, ‖U ω‖ ^ 2 ∂P) *
              (∫ k, ‖fourierPaperReal f k‖ ^ 2 * ‖k‖ ^ 2 *
                (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • k)‖ ^ 2))) * 1 :=
          mul_le_mul_of_nonneg_left hr_le (by positivity)
      _ = _ := mul_one _
  linarith

end Papers.arxiv_2503_02627
