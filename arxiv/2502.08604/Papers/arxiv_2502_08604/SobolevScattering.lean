module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.SobolevBridges

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Fourier.LpSpace

/-!
# $\dot{H}^{1/2}$ Formulas and Sobolev-Norm Scattering of Rational Solitons

Formalization under standard Lean axioms of the $\dot{H}^{1/2}$, $L^2$, $\dot{H}^k$, and
$H^{r}(\mathbb{R})$ scattering asymptotics from Section 2.2 and Appendix B of Gaspard Ohlmann,
"Scattering of Rational Solutions to the Half-Wave Maps Equation" (arXiv:2502.08604):
1. Exact $\dot{H}^{1/2}$ (`homSobolevNorm (1 / 2)`) formulas for `ratSolNegLp` and
   `ratSolPerturbLp`.
2. $L^2$ and $\dot{H}^k$ asymptotics (`corollary_L2_norm_tendsto`, `lemma_technical_Hk_tendsto`),
   derivative convergence (`lemma_sobo_L2_iteratedDeriv_tendsto`), and Sobolev-norm scattering for
   all $r \ge 0$ (`proposition_scattering_sobolev`).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open MeasureTheory Filter Topology Finset FourierTransform
open scoped ComplexConjugate ENNReal BesselPotentialSpace

/-! ### 1. Exact $\dot{H}^{1/2}$ Formulas -/

theorem integral_two_mul_pi_abs_mul_conj_cauchyFourier {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    ∫ ξ : ℝ, ((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier b ξ) * cauchyFourier a ξ) =
      -2 * Real.pi / (a - conj b) ^ 2 := by
  let c : ℂ := -2 * Real.pi * Complex.I * (a - conj b)
  have hcre : 0 < c.re := by simp [c, Complex.mul_re, Complex.mul_im]; nlinarith [Real.pi_pos]
  have hpt : (fun ξ : ℝ ↦
        ((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier b ξ) * cauchyFourier a ξ)) =
      Set.indicator (Set.Iio 0) (fun ξ : ℝ ↦
        (8 * (Real.pi : ℂ) ^ 3) * ((-(ξ : ℂ)) ^ 1 * Complex.exp (c * (ξ : ℂ)))) := funext fun ξ ↦ by
    rw [Set.indicator_apply]; split_ifs with h
    · have hlt : ξ < 0 := h
      simp only [cauchyFourier_def, hlt, ↓reduceIte, abs_of_neg hlt, Complex.star_def, map_mul,
        map_ofNat, Complex.conj_ofReal, Complex.conj_I, pow_one, ← Complex.exp_conj, map_neg]
      rw [mul_assoc _ (Complex.exp _) _, mul_comm (Complex.exp _) _, mul_assoc _ (Complex.exp _),
        ← Complex.exp_add, show (-2 * Real.pi * Complex.I * a * (ξ : ℂ)) +
          -2 * Real.pi * (-Complex.I) * conj b * (ξ : ℂ) = c * (ξ : ℂ) by dsimp only [c]; ring]
      push_cast; linear_combination 8 * (Real.pi : ℂ) ^ 3 * (ξ : ℂ) * Complex.exp (c * ξ) *
        Complex.I_sq
    · have hnlt : ¬ ξ < 0 := h; simp [cauchyFourier_def, hnlt]
  have hcomp : ∫ ξ in Set.Iic (0 : ℝ), (-(ξ : ℂ)) ^ 1 * Complex.exp (c * (ξ : ℂ)) =
      ∫ u in Set.Ioi (0 : ℝ), (u : ℂ) ^ 1 * Complex.exp (-c * (u : ℂ)) := by
    have h0 := integral_comp_neg_Iic (0 : ℝ)
      (fun u : ℝ ↦ (u : ℂ) ^ 1 * Complex.exp (-c * (u : ℂ)))
    simpa only [neg_zero, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg] using h0
  rw [hpt, integral_indicator measurableSet_Iio, ← MeasureTheory.integral_Iic_eq_integral_Iio,
    integral_const_mul, hcomp, integral_pow_mul_exp_neg_complex_Ioi 1 hcre]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hab : a - conj b ≠ 0 := fun h ↦ by have := congr_arg Complex.im h; simp at this; linarith
  have hc2 : c ^ 2 = -4 * (Real.pi : ℂ) ^ 2 * (a - conj b) ^ 2 := by
    dsimp only [c]; rw [mul_pow, mul_pow, mul_pow, Complex.I_sq]; ring
  rw [Nat.factorial_one, Nat.cast_one, one_add_one_eq_two, hc2]; field_simp [hpi, hab]; ring

theorem homSobolevNorm_ratSolNeg_half_sq {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp s x hx) ^ 2 =
      (∑ j : Fin N, ∑ k : Fin N,
        (-2 * Real.pi * dotProduct (s j) (vecConj (s k)) / (x j - conj (x k)) ^ 2)).re := by
  have hm := memHomSobolev_ratSolNegLp (show (0 : ℝ) ≤ 1 / 2 by norm_num) s x hx
  rw [MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hm]
  have hpt : (fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * (1 / 2 : ℝ)) *
        ‖(𝓕 (ratSolNegLp s x hx) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ ∑ j : Fin N, ∑ k : Fin N,
        (((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
          dotProduct (s j) (vecConj (s k))).re := by
    filter_upwards [fourier_ratSolNegLp s x hx] with ξ hξ
    rw [hξ, show (2 * (1 / 2 : ℝ)) = 1 by norm_num, Real.rpow_one, Real.norm_eq_abs,
      ← spinNorm_eq_euclideanNorm, spinNorm_sq]
    have hc : (((2 * Real.pi * |ξ|) * spinNormSq (∑ j : Fin N, cauchyFourier (x j) ξ • s j) :
        ℝ) : ℂ) = ∑ j : Fin N, ∑ k : Fin N,
          ((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
            dotProduct (s j) (vecConj (s k)) := by
      rw [Complex.ofReal_mul, ← dotProduct_vecConj_self, sum_dotProduct, mul_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [vecConj_def, show (fun i ↦ conj ((∑ k, cauchyFourier (x k) ξ • s k) i)) =
          ∑ k, vecConj (cauchyFourier (x k) ξ • s k) by ext i; simp [map_sum],
        dotProduct_sum, mul_sum]
      exact sum_congr rfl fun k _ ↦ by
        rw [vecConj_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          Complex.star_def]; ring
    simpa only [Complex.ofReal_re, Complex.re_sum] using congr_arg Complex.re hc
  have hint : ∀ j k : Fin N, Integrable (fun ξ : ℝ ↦
      (((2 * Real.pi * |ξ| : ℝ) : ℂ) * (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
        dotProduct (s j) (vecConj (s k)))) := fun j k ↦ by
    have hpr := (memLp_bessel_mul_cauchyFourier (1 / 2) (hx k)).star.integrable_mul
      (memLp_bessel_mul_cauchyFourier (1 / 2) (hx j))
    have hma : AEStronglyMeasurable (fun ξ : ℝ ↦ ((2 * Real.pi * |ξ| : ℝ) : ℂ) *
        (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
        dotProduct (s j) (vecConj (s k))) volume :=
      (((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_abs)).aestronglyMeasurable).mul
        ((memLp_cauchyFourier (hx k)).aestronglyMeasurable.star.mul
          (memLp_cauchyFourier (hx j)).aestronglyMeasurable)).mul_const _
    refine ((hpr.norm.const_mul (2 * Real.pi)).mul_const
      ‖dotProduct (s j) (vecConj (s k))‖).mono' hma (.of_forall fun ξ ↦ ?_)
    have hRHS : ‖((star fun ξ ↦ (((1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) *
          cauchyFourier (x k) ξ) * fun ξ ↦ (((1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) : ℝ) : ℂ) *
          cauchyFourier (x j) ξ) ξ‖ =
        (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) *
          (‖cauchyFourier (x k) ξ‖ * ‖cauchyFourier (x j) ξ‖) := by
      rw [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]; ring
    have hle : |ξ| ≤ (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) := by
      rw [← Real.rpow_add (by positivity), show (1 / 2 : ℝ) / 2 + (1 / 2 : ℝ) / 2 = 1 / 2 by ring,
        ← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_mul,
      norm_star, hRHS]
    calc 2 * Real.pi * |ξ| * (‖cauchyFourier (x k) ξ‖ * ‖cauchyFourier (x j) ξ‖) *
          ‖dotProduct (s j) (vecConj (s k))‖
        ≤ 2 * Real.pi * ((1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2) * (1 + ξ ^ 2) ^ ((1 / 2 : ℝ) / 2)) *
            (‖cauchyFourier (x k) ξ‖ * ‖cauchyFourier (x j) ξ‖) *
            ‖dotProduct (s j) (vecConj (s k))‖ := by gcongr
      _ = _ := by ring
  rw [integral_congr_ae hpt]; simp_rw [← Complex.reCLM_apply]
  rw [MeasureTheory.integral_finsetSum univ fun j _ ↦
      MeasureTheory.integrable_finsetSum univ fun k _ ↦ Complex.reCLM.integrable_comp (hint j k)]
  simp only [Complex.reCLM_apply, Complex.re_sum]; refine sum_congr rfl fun j _ ↦ ?_
  have hsub : ∀ k : Fin N, ∫ ξ : ℝ, (((2 * Real.pi * |ξ| : ℝ) : ℂ) *
      (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
      dotProduct (s j) (vecConj (s k))).re =
      (-2 * Real.pi * dotProduct (s j) (vecConj (s k)) / (x j - conj (x k)) ^ 2).re := fun k ↦ by
    rw [show (fun ξ : ℝ ↦ (((2 * Real.pi * |ξ| : ℝ) : ℂ) *
        (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
        dotProduct (s j) (vecConj (s k))).re) = fun ξ : ℝ ↦
        Complex.reCLM (((2 * Real.pi * |ξ| : ℝ) : ℂ) *
          (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
          dotProduct (s j) (vecConj (s k))) from rfl,
      ContinuousLinearMap.integral_comp_comm Complex.reCLM (hint j k), integral_mul_const,
      integral_two_mul_pi_abs_mul_conj_cauchyFourier (hx j) (hx k), Complex.reCLM_apply]
    ring_nf
  have hre : (∑ k : Fin N, (∫ ξ : ℝ, (((2 * Real.pi * |ξ| : ℝ) : ℂ) *
      (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
      dotProduct (s j) (vecConj (s k))).re)) = ∑ k : Fin N,
      (-2 * Real.pi * dotProduct (s j) (vecConj (s k)) / (x j - conj (x k)) ^ 2).re :=
    sum_congr rfl fun k _ ↦ hsub k
  have hsum_eq : (∫ ξ : ℝ, ∑ k : Fin N, (((2 * Real.pi * |ξ| : ℝ) : ℂ) *
      (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
      dotProduct (s j) (vecConj (s k))).re) =
      ∑ k : Fin N, ∫ ξ : ℝ, (((2 * Real.pi * |ξ| : ℝ) : ℂ) *
        (star (cauchyFourier (x k) ξ) * cauchyFourier (x j) ξ) *
        dotProduct (s j) (vecConj (s k))).re := by
    simp_rw [← Complex.reCLM_apply]
    exact MeasureTheory.integral_finsetSum univ fun k _ ↦
      Complex.reCLM.integrable_comp (hint j k)
  exact hsum_eq.trans hre

theorem homSobolevNorm_ratSolPerturb_sq {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    MeasureTheory.Lp.homSobolevNorm r (ratSolPerturbLp s x hx) ^ 2 =
      2 * MeasureTheory.Lp.homSobolevNorm r (ratSolNegLp s x hx) ^ 2 := by
  have hmp := memHomSobolev_ratSolPerturbLp hr s x hx
  have hmn := memHomSobolev_ratSolNegLp hr s x hx
  rw [MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hmp,
    MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hmn]
  let f : ℝ → ℝ := fun ξ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
    ‖WithLp.toLp 2 (∑ j : Fin N, cauchyFourier (x j) ξ • s j)‖ ^ 2
  have hfn : (fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
      ‖(𝓕 (ratSolNegLp s x hx) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ‖ ^ 2) =ᵐ[volume] f := by
    filter_upwards [fourier_ratSolNegLp s x hx] with ξ hξ; rw [hξ]
  have hint_f : Integrable f := (MeasureTheory.Lp.memHomSobolev_iff.1 hmn).congr hfn
  have hfp : (fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
      ‖(𝓕 (ratSolPerturbLp s x hx) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ f ξ + f (-ξ) := by
    filter_upwards [fourier_ratSolPerturbLp s x hx] with ξ hξ
    rw [hξ]; dsimp only [f]; rw [norm_neg, ← mul_add]; congr 1
    rcases lt_or_ge ξ 0 with hlt | hge
    · have h1 : ∀ j, cauchyFourierPos (x j) ξ = 0 := fun j ↦ by
        rw [cauchyFourierPos_def, ite_eq_right (fun h ↦ by linarith)]
      have h2 : ∀ j, cauchyFourier (x j) (-ξ) = 0 := fun j ↦ by
        rw [cauchyFourier_def, ite_eq_right (fun h ↦ by linarith)]
      simp [h1, h2]
    · have h1 : ∀ j, cauchyFourier (x j) ξ = 0 := fun j ↦ by
        rw [cauchyFourier_def, ite_eq_right (fun h ↦ by linarith)]
      have h2 : (∑ j : Fin N, cauchyFourierPos (x j) ξ • vecConj (s j)) =
          vecConj (∑ j : Fin N, cauchyFourier (x j) (-ξ) • s j) := by
        ext i; simp [cauchyFourierPos_eq_conj_neg, map_sum]
      simp only [h1, zero_smul, zero_add, h2, ← spinNorm_eq_euclideanNorm, spinNorm_conj]; simp
  rw [integral_congr_ae hfn, integral_congr_ae hfp, integral_add hint_f hint_f.comp_neg,
    MeasureTheory.integral_neg_eq_self f volume]; ring

theorem homSobolevNorm_ratSolPerturb_half_sq {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolPerturbLp s x hx) ^ 2 =
      2 * MeasureTheory.Lp.homSobolevNorm (1 / 2) (ratSolNegLp s x hx) ^ 2 :=
  homSobolevNorm_ratSolPerturb_sq (by norm_num) s x hx

/-! ### 2. Section 2.2 Asymptotics and Sobolev Scattering -/

private lemma tendsto_sum_finset {ι M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] (u : Finset ι) {f : ι → ℝ → M} {a : ι → M}
    (hf : ∀ i ∈ u, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t ↦ ∑ i ∈ u, f i t) atTop (𝓝 (∑ i ∈ u, a i)) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x u hx ih =>
    simp only [sum_insert hx]
    exact (hf x (mem_insert_self x u)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma tendsto_spinNormSq {s : ℝ → Fin 3 → ℂ} {s₀ : Fin 3 → ℂ}
    (hs : Tendsto s atTop (𝓝 s₀)) :
    Tendsto (fun t ↦ spinNormSq (s t)) atTop (𝓝 (spinNormSq s₀)) := by
  simp only [spinNormSq_def, Fin.sum_univ_three]
  exact (((((continuous_apply 0).continuousAt.tendsto.comp hs).norm.pow 2).add
    (((continuous_apply 1).continuousAt.tendsto.comp hs).norm.pow 2)).add
    (((continuous_apply 2).continuousAt.tendsto.comp hs).norm.pow 2))

private lemma tendsto_im {N : ℕ} {v : Fin N → ℝ} {xInf : Fin N → ℂ} {x : ℝ → Fin N → ℂ}
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) (j : Fin N) :
    Tendsto (fun t : ℝ ↦ (x t j).im) atTop (𝓝 (xInf j).im) := by
  simpa only [Function.comp_def, Complex.sub_im, Complex.ofReal_im, sub_zero] using
    Complex.continuous_im.continuousAt.tendsto.comp (hx j)

private def ratSolNegDerivLp {N : ℕ} (k : ℕ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ) :=
  ((-1 : ℂ) ^ k * (k.factorial : ℂ)) • ∑ j : Fin N, spanLp (s j) (invSubLp k (hx j).ne')

private lemma ratSolNegDerivLp_zero {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) : ratSolNegDerivLp 0 s x hx = ratSolNegLp s x hx := by
  simp [ratSolNegDerivLp, ratSolNegLp_def]

private lemma coeFn_ratSolNegDerivLp {N : ℕ} (k : ℕ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    (ratSolNegDerivLp k s x hx : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2 (iteratedDeriv k (fun r : ℝ ↦ ratSolNeg s x r) u) := by
  let c : ℂ := (-1 : ℂ) ^ k * (k.factorial : ℂ)
  rw [ratSolNegDerivLp]
  filter_upwards [Lp.coeFn_smul c (∑ j : Fin N, spanLp (s j) (invSubLp k (hx j).ne')),
    coeFn_sum_spanInvSub k s x (fun j ↦ (hx j).ne')] with u hsm hsum
  rw [hsm, Pi.smul_apply, hsum, iteratedDeriv_ratSolNeg k s x (fun j ↦ (hx j).ne') u,
    ← WithLp.toLp_smul, smul_sum]
  exact congr_arg (WithLp.toLp 2) (sum_congr rfl fun j _ ↦ by rw [smul_smul, div_eq_mul_inv])

private lemma fourier_ratSolNegDerivLp {N : ℕ} (k : ℕ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    (𝓕 (ratSolNegDerivLp k s x hx) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ))
      =ᵐ[volume] fun ξ : ℝ ↦
        WithLp.toLp 2 ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k •
          ∑ j : Fin N, cauchyFourier (x j) ξ • s j) := by
  let c : ℂ := (-1 : ℂ) ^ k * (k.factorial : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  rw [ratSolNegDerivLp, FourierTransform.fourier_smul]
  filter_upwards [Lp.coeFn_smul c (𝓕 (∑ j : Fin N, spanLp (s j) (invSubLp k (hx j).ne'))),
    fourier_sum_spanInvSub k s x hx] with ξ hsm hsum
  rw [hsm, Pi.smul_apply, hsum, ← WithLp.toLp_smul, smul_sum, smul_sum]
  exact congr_arg (WithLp.toLp 2) (sum_congr rfl fun j _ ↦ by
    rw [smul_smul, smul_smul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul])

private lemma contDiff_ratSolNeg_local {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, (x j).im ≠ 0) : ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ ratSolNeg s x r) := by
  simp only [ratSolNeg_def]
  exact ContDiff.sum fun j _ ↦ ((Complex.ofRealCLM.contDiff.sub contDiff_const).inv
    (fun r h ↦ hx j <| by simpa using congr_arg Complex.im h)).smul (contDiff_const (c := s j))

private lemma iteratedDeriv_ratSolPerturb {N : ℕ} (m₀ : Fin 3 → ℝ) (k : ℕ)
    (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) (u : ℝ) :
    iteratedDeriv k (fun r : ℝ ↦ ratSolSpin m₀ s x r - vecReal m₀) u =
      iteratedDeriv k (fun r : ℝ ↦ ratSolNeg s x r) u +
        vecConj (iteratedDeriv k (fun r : ℝ ↦ ratSolNeg s x r) u) := by
  have hfun : (fun r : ℝ ↦ ratSolSpin m₀ s x r - vecReal m₀) =
      (fun r : ℝ ↦ ratSolNeg s x r) +
        (fun r : ℝ ↦ ratSolNeg (fun j ↦ vecConj (s j)) (fun j ↦ conj (x j)) r) := by
    funext r; ext i; simp [ratSolSpin_def]; ring
  have hc1 : ContDiffAt ℝ k (fun r : ℝ ↦ ratSolNeg s x r) u :=
    (contDiff_ratSolNeg_local s x (fun j ↦ (hx j).ne')).contDiffAt.of_le (by simp)
  have hc2 : ContDiffAt ℝ k
      (fun r : ℝ ↦ ratSolNeg (fun j ↦ vecConj (s j)) (fun j ↦ conj (x j)) r) u :=
    (contDiff_ratSolNeg_local _ _ (fun j ↦ by
      simp only [Complex.conj_im, ne_eq, neg_eq_zero]; exact (hx j).ne')).contDiffAt.of_le (by simp)
  rw [hfun, iteratedDeriv_add hc1 hc2, iteratedDeriv_ratSolNeg k s x (fun j ↦ (hx j).ne') u,
    iteratedDeriv_ratSolNeg k _ _ (fun j ↦ by
      simp only [Complex.conj_im, ne_eq, neg_eq_zero]; exact (hx j).ne') u]
  congr 1; ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecConj_apply, map_sum, map_mul,
    map_div₀, map_pow, map_neg, map_one, map_natCast, map_sub, Complex.conj_ofReal]

private lemma coeFn_ratSolNegDerivLp_sub {N : ℕ} (k : ℕ) (s₁ s₂ : Fin N → Fin 3 → ℂ)
    (x₁ x₂ : Fin N → ℂ) (hx₁ : ∀ j, 0 < (x₁ j).im) (hx₂ : ∀ j, 0 < (x₂ j).im) :
    ((ratSolNegDerivLp k s₁ x₁ hx₁ - ratSolNegDerivLp k s₂ x₂ hx₂ :
        Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) : ℝ → EuclideanSpace ℂ (Fin 3))
      =ᵐ[volume] fun u : ℝ ↦ WithLp.toLp 2
      (iteratedDeriv k (fun r : ℝ ↦ ratSolNeg s₁ x₁ r - ratSolNeg s₂ x₂ r) u) := by
  filter_upwards [Lp.coeFn_sub (ratSolNegDerivLp k s₁ x₁ hx₁) (ratSolNegDerivLp k s₂ x₂ hx₂),
    coeFn_ratSolNegDerivLp k s₁ x₁ hx₁, coeFn_ratSolNegDerivLp k s₂ x₂ hx₂] with u hs h1 h2
  rw [hs, Pi.sub_apply, h1, h2, ← WithLp.toLp_sub,
    show (fun r : ℝ ↦ ratSolNeg s₁ x₁ r - ratSolNeg s₂ x₂ r) =
      (fun r : ℝ ↦ ratSolNeg s₁ x₁ r) - (fun r : ℝ ↦ ratSolNeg s₂ x₂ r) by rfl,
    iteratedDeriv_sub ((contDiff_ratSolNeg_local s₁ x₁ (fun j ↦ (hx₁ j).ne')).contDiffAt.of_le
      (by simp)) ((contDiff_ratSolNeg_local s₂ x₂ (fun j ↦ (hx₂ j).ne')).contDiffAt.of_le
        (by simp))]

private lemma integral_spinNormSq_iteratedDeriv_ratSolPerturb {N : ℕ} (m₀ : Fin 3 → ℝ) (k : ℕ)
    (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    ∫ u : ℝ, spinNormSq (iteratedDeriv k (fun r : ℝ ↦ ratSolSpin m₀ s x r - vecReal m₀) u) =
      2 * ∫ u : ℝ, spinNormSq (iteratedDeriv k (fun r : ℝ ↦ ratSolNeg s x r) u) := by
  have hfou : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 (ratSolNegDerivLp k s x hx) :
        Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ = 0 := by
    filter_upwards [fourier_ratSolNegDerivLp k s x hx] with ξ hξ hge
    rw [hξ]; simp [cauchyFourier_def, ite_eq_right (fun h ↦ (not_lt.mpr hge h).elim)]
  rw [← integral_spinNormSq_add_vecConj (ratSolNegDerivLp k s x hx) _
    (coeFn_ratSolNegDerivLp k s x hx) hfou]
  exact integral_congr_ae (.of_forall fun u ↦ by
    dsimp only; rw [iteratedDeriv_ratSolPerturb m₀ k s x hx u])

private lemma tendsto_eventually_im_pos {N : ℕ} {v : Fin N → ℝ} {xInf : Fin N → ℂ}
    (hxInf : ∀ j, 0 < (xInf j).im) {x : ℝ → Fin N → ℂ}
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j))) :
    ∀ᶠ t : ℝ in atTop, ∀ j : Fin N, 0 < (x t j).im :=
  eventually_all.2 fun j ↦ (tendsto_im hx j).eventually (Ioi_mem_nhds (hxInf j))

private lemma tendsto_abs_re_sub_atTop {N : ℕ} {v : Fin N → ℝ} (hv : Function.Injective v)
    {xInf : Fin N → ℂ} {x : ℝ → Fin N → ℂ}
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    {j m : Fin N} (hjm : j ≠ m) :
    Tendsto (fun t : ℝ ↦ |(x t j).re - (x t m).re|) atTop atTop := by
  have hre : Tendsto (fun t : ℝ ↦
      (x t j - ((v j * t : ℝ) : ℂ)).re - (x t m - ((v m * t : ℝ) : ℂ)).re)
      atTop (𝓝 ((xInf j).re - (xInf m).re)) :=
    (Complex.continuous_re.continuousAt.tendsto.comp (hx j)).sub
      (Complex.continuous_re.continuousAt.tendsto.comp (hx m))
  have hlin : Tendsto (fun t : ℝ ↦ |(v j - v m) * t|) atTop atTop := by
    simp_rw [abs_mul]; exact tendsto_abs_atTop_atTop.const_mul_atTop
      (abs_pos.mpr (sub_ne_zero.mpr (hv.ne hjm)))
  have hbd : ∀ᶠ t : ℝ in atTop,
      |(v j - v m) * t| + -(|(xInf j).re - (xInf m).re| + 1) ≤ |(x t j).re - (x t m).re| := by
    filter_upwards [Metric.tendsto_nhds.1 hre 1 one_pos] with t ht
    rw [Real.dist_eq] at ht
    rw [show (x t j).re - (x t m).re = (v j - v m) * t +
        ((x t j - ((v j * t : ℝ) : ℂ)).re - (x t m - ((v m * t : ℝ) : ℂ)).re) by
      simp [Complex.sub_re, Complex.ofReal_re]; ring]
    have htr := abs_sub_abs_le_abs_sub ((v j - v m) * t)
      (-((x t j - ((v j * t : ℝ) : ℂ)).re - (x t m - ((v m * t : ℝ) : ℂ)).re))
    rw [sub_neg_eq_add, abs_neg] at htr
    have h1 := abs_sub_abs_le_abs_sub ((x t j - ((v j * t : ℝ) : ℂ)).re -
      (x t m - ((v m * t : ℝ) : ℂ)).re) ((xInf j).re - (xInf m).re)
    linarith
  exact tendsto_atTop_mono' atTop hbd (hlin.atTop_add tendsto_const_nhds)

private def poleKernelRe (k : ℕ) (w : ℂ) : ℝ :=
  ((-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
    ((k.factorial : ℂ) ^ 2 * w ^ (2 * k + 1))).re

private lemma inner_invSubLp (k : ℕ) {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) :
    inner ℂ (invSubLp k ha.ne') (invSubLp k hb.ne') =
      (-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
        ((k.factorial : ℂ) ^ 2 * (b - conj a) ^ (2 * k + 1)) := by
  rw [L2.inner_def, ← integral_inv_sub_pow_mul_inv_sub_conj_pow k hb ha]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_invSubLp k ha.ne', coeFn_invSubLp k hb.ne'] with x hxa hxb
  rw [hxa, hxb, RCLike.inner_apply, map_inv₀, map_pow, map_sub, Complex.conj_ofReal]

private lemma norm_sq_invSubLp (k : ℕ) {a : ℂ} (ha : 0 < a.im) :
    ‖invSubLp k ha.ne'‖ ^ 2 = poleKernelRe k ((2 * a.im : ℝ) * Complex.I) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_invSubLp k ha ha, RCLike.re_to_complex,
    show a - conj a = (2 * a.im : ℝ) * Complex.I by apply Complex.ext <;> simp; ring]; rfl

private lemma inner_spanInvSub (k : ℕ) {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (s₁ s₂ : Fin 3 → ℂ) :
    inner ℂ (spanLp s₁ (invSubLp k ha.ne')) (spanLp s₂ (invSubLp k hb.ne')) =
      dotProduct s₂ (vecConj s₁) * inner ℂ (invSubLp k ha.ne') (invSubLp k hb.ne') := by
  rw [L2.inner_def, L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_spanInvSub k s₁ ha.ne', coeFn_spanInvSub k s₂ hb.ne',
    coeFn_invSubLp k ha.ne', coeFn_invSubLp k hb.ne'] with x h1 h2 ha0 hb0
  rw [h1, h2, ha0, hb0, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [RCLike.inner_apply, Pi.smul_def, smul_eq_mul, dotProduct, vecConj_apply,
    Finset.sum_mul, Pi.star_apply]
  exact sum_congr rfl fun i _ ↦ by rw [Complex.star_def, map_mul]; ring

private lemma tendsto_integral_spinNormSq_iteratedDeriv_ratSolNeg {N : ℕ} (k : ℕ) (v : Fin N → ℝ)
    (hv : Function.Injective v) (xInf : Fin N → ℂ) (hxInf : ∀ j, 0 < (xInf j).im)
    (sInf : Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    (s : ℝ → Fin N → Fin 3 → ℂ) (hs : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (sInf j))) :
    Tendsto (fun t : ℝ ↦
        ∫ u : ℝ, spinNormSq (iteratedDeriv k (fun r : ℝ ↦ ratSolNeg (s t) (x t) r) u))
      atTop (𝓝 (∑ j : Fin N, (k.factorial : ℝ) * spinNormSq (sInf j) *
        Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / (xInf j).im ^ (2 * k + 1))) := by
  let L j := (k.factorial : ℝ) * spinNormSq (sInf j) * Real.sqrt Real.pi *
    Real.Gamma ((k : ℝ) + 1 / 2) / (xInf j).im ^ (2 * k + 1)
  have hdiag : ∀ j : Fin N, Tendsto (fun t : ℝ ↦ (k.factorial : ℝ) * spinNormSq (s t j) *
      Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / (x t j).im ^ (2 * k + 1))
      atTop (𝓝 (L j)) := fun j ↦
    (((tendsto_const_nhds.mul (tendsto_spinNormSq (hs j))).mul tendsto_const_nhds).mul
      tendsto_const_nhds).div ((tendsto_im hx j).pow (2 * k + 1)) (pow_ne_zero _ (hxInf j).ne')
  have hoff : ∀ j : Fin N, ∀ m ∈ univ.erase j, Tendsto (fun t : ℝ ↦ (k.factorial : ℝ) ^ 2 *
      (dotProduct (s t m) (vecConj (s t j)) * ((-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) *
        ((2 * k).factorial : ℂ) / ((k.factorial : ℂ) ^ 2 *
          (x t m - conj (x t j)) ^ (2 * k + 1)))).re) atTop (𝓝 0) := fun j m hm ↦ by
    have hre := tendsto_abs_re_sub_atTop hv hx (ne_of_mem_erase hm)
    have hB : Tendsto (fun t : ℝ ↦ (2 * Real.pi * ((2 * k).factorial : ℝ) * spinNorm (s t m) *
        spinNorm (s t j)) / |(x t m).re - (x t j).re| ^ (2 * k + 1)) atTop (𝓝 0) :=
      (((tendsto_const_nhds.mul (tendsto_spinNormSq (hs m)).sqrt).mul
        (tendsto_spinNormSq (hs j)).sqrt).div_atTop
          ((tendsto_pow_atTop (by omega : 2 * k + 1 ≠ 0)).comp hre))
    refine squeeze_zero_norm' ?_ hB
    filter_upwards [hre.eventually (eventually_gt_atTop (0 : ℝ))] with t hgt
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hle : |(x t m).re - (x t j).re| ≤ ‖x t m - conj (x t j)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (x t m - conj (x t j))
    have hdot : ‖dotProduct (s t m) (vecConj (s t j))‖ ≤ spinNorm (s t m) * spinNorm (s t j) := by
      simpa [spinNorm_conj] using norm_dotProduct_le_spinNorm_mul (s t m) (vecConj (s t j))
    have hnorm : ‖dotProduct (s t m) (vecConj (s t j)) * ((-1 : ℂ) ^ k *
        (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
          ((k.factorial : ℂ) ^ 2 * (x t m - conj (x t j)) ^ (2 * k + 1)))‖ =
        ‖dotProduct (s t m) (vecConj (s t j))‖ * (2 * Real.pi * ((2 * k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ 2 * ‖x t m - conj (x t j)‖ ^ (2 * k + 1))) := by
      rw [norm_mul, norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_natCast,
        norm_mul, norm_pow, Complex.norm_natCast, norm_pow]
    have hquot : 2 * Real.pi * ((2 * k).factorial : ℝ) /
        ((k.factorial : ℝ) ^ 2 * ‖x t m - conj (x t j)‖ ^ (2 * k + 1)) ≤
        2 * Real.pi * ((2 * k).factorial : ℝ) /
          ((k.factorial : ℝ) ^ 2 * |(x t m).re - (x t j).re| ^ (2 * k + 1)) := by
      have : (0 : ℝ) < |(x t m).re - (x t j).re| := hgt
      gcongr
    calc ‖(k.factorial : ℝ) ^ 2 * (dotProduct (s t m) (vecConj (s t j)) * ((-1 : ℂ) ^ k *
          (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
            ((k.factorial : ℂ) ^ 2 * (x t m - conj (x t j)) ^ (2 * k + 1)))).re‖
        = (k.factorial : ℝ) ^ 2 * |(dotProduct (s t m) (vecConj (s t j)) * ((-1 : ℂ) ^ k *
            (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
              ((k.factorial : ℂ) ^ 2 * (x t m - conj (x t j)) ^ (2 * k + 1)))).re| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ (k.factorial : ℝ) ^ 2 * ‖dotProduct (s t m) (vecConj (s t j)) * ((-1 : ℂ) ^ k *
            (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
              ((k.factorial : ℂ) ^ 2 * (x t m - conj (x t j)) ^ (2 * k + 1)))‖ := by
          gcongr; exact Complex.abs_re_le_norm _
      _ ≤ (k.factorial : ℝ) ^ 2 * ((spinNorm (s t m) * spinNorm (s t j)) *
            (2 * Real.pi * ((2 * k).factorial : ℝ) /
              ((k.factorial : ℝ) ^ 2 * |(x t m).re - (x t j).re| ^ (2 * k + 1)))) := by
          rw [hnorm]; exact mul_le_mul_of_nonneg_left (mul_le_mul hdot hquot
            (div_nonneg (by positivity) (by positivity))
            (mul_nonneg (spinNorm_nonneg _) (spinNorm_nonneg _))) (sq_nonneg _)
      _ = _ := by field_simp [hfac]
  have hsum_tendsto : Tendsto (fun t : ℝ ↦ ∑ j : Fin N,
      ((k.factorial : ℝ) * spinNormSq (s t j) * Real.sqrt Real.pi *
        Real.Gamma ((k : ℝ) + 1 / 2) / (x t j).im ^ (2 * k + 1) +
       ∑ m ∈ univ.erase j, (k.factorial : ℝ) ^ 2 * (dotProduct (s t m) (vecConj (s t j)) *
        ((-1 : ℂ) ^ k * (2 * Real.pi * Complex.I) * ((2 * k).factorial : ℂ) /
          ((k.factorial : ℂ) ^ 2 * (x t m - conj (x t j)) ^ (2 * k + 1)))).re))
      atTop (𝓝 (∑ j : Fin N, L j)) := tendsto_sum_finset univ fun j _ ↦ by
    simpa only [add_zero, sum_const_zero] using (hdiag j).add (tendsto_sum_finset _ (hoff j))
  refine hsum_tendsto.congr' ?_
  filter_upwards [tendsto_eventually_im_pos hxInf hx] with t ht
  rw [← norm_sq_Lp_euclidean_eq_integral (ratSolNegDerivLp k (s t) (x t) ht) _
    (coeFn_ratSolNegDerivLp k (s t) (x t) ht), ratSolNegDerivLp]
  let f j := spanLp (s t j) (invSubLp k (ht j).ne')
  rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast,
    mul_pow, norm_sq_eq_re_inner (𝕜 := ℂ) (∑ j : Fin N, f j), sum_inner, RCLike.re_to_complex,
    Complex.re_sum, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [inner_sum, Complex.re_sum, mul_sum, ← add_sum_erase _ _ (mem_univ j)]
  congr 1
  · rw [← RCLike.re_to_complex, ← norm_sq_eq_re_inner (𝕜 := ℂ) (f j),
      norm_sq_Lp_euclidean_eq_integral _ _ (coeFn_spanInvSub k (s t j) (ht j).ne'),
      l2_norm_sq_inv_sub_pow k (x t j) (ht j) (s t j), Real.Gamma_nat_eq_factorial k]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac, (pow_pos (ht j) (2 * k + 1)).ne']
  · exact sum_congr rfl fun m _ ↦ by
      rw [inner_spanInvSub k (ht j) (ht m), inner_invSubLp k (ht j) (ht m)]

theorem corollary_L2_norm_tendsto {N : ℕ} (m₀ : Fin 3 → ℝ) (v : Fin N → ℝ)
    (hv : Function.Injective v) (xInf : Fin N → ℂ) (hxInf : ∀ j, 0 < (xInf j).im)
    (sInf : Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    (s : ℝ → Fin N → Fin 3 → ℂ)
    (hs : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (sInf j))) :
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, spinNormSq (ratSolNeg (s t) (x t) u)) atTop
      (𝓝 (∑ j : Fin N, Real.pi * spinNormSq (sInf j) / (xInf j).im)) ∧
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, spinNormSq (ratSolSpin m₀ (s t) (x t) u - vecReal m₀))
      atTop (𝓝 (2 * ∑ j : Fin N, Real.pi * spinNormSq (sInf j) / (xInf j).im)) := by
  have h0 := tendsto_integral_spinNormSq_iteratedDeriv_ratSolNeg 0 v hv xInf hxInf sInf x hx s hs
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul, mul_zero,
    pow_one, Real.Gamma_one_half_eq, iteratedDeriv_zero] at h0
  have hL : (∑ j : Fin N, spinNormSq (sInf j) * √Real.pi * √Real.pi / (xInf j).im) =
      ∑ j : Fin N, Real.pi * spinNormSq (sInf j) / (xInf j).im := sum_congr rfl fun j _ ↦ by
    rw [mul_assoc _ (√Real.pi), Real.mul_self_sqrt Real.pi_pos.le, mul_comm (spinNormSq _)]
  rw [hL] at h0; refine ⟨h0, (h0.const_mul 2).congr' ?_⟩
  filter_upwards [tendsto_eventually_im_pos hxInf hx] with t ht
  simpa only [iteratedDeriv_zero] using
    (integral_spinNormSq_iteratedDeriv_ratSolPerturb m₀ 0 (s t) (x t) ht).symm

theorem lemma_technical_Hk_tendsto {N : ℕ} (m₀ : Fin 3 → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (v : Fin N → ℝ) (hv : Function.Injective v) (xInf : Fin N → ℂ)
    (hxInf : ∀ j, 0 < (xInf j).im) (sInf : Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    (s : ℝ → Fin N → Fin 3 → ℂ)
    (hs : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (sInf j))) :
    Tendsto (fun t : ℝ ↦
        ∫ u : ℝ, spinNormSq (iteratedDeriv k (fun r : ℝ ↦ ratSolNeg (s t) (x t) r) u))
      atTop (𝓝 (∑ j : Fin N, (k.factorial : ℝ) * spinNormSq (sInf j) *
        Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / (xInf j).im ^ (2 * k + 1))) ∧
    Tendsto (fun t : ℝ ↦
        ∫ u : ℝ, spinNormSq (iteratedDeriv k (fun r : ℝ ↦ ratSolSpin m₀ (s t) (x t) r) u))
      atTop (𝓝 (2 * ∑ j : Fin N, (k.factorial : ℝ) * spinNormSq (sInf j) *
        Real.sqrt Real.pi * Real.Gamma ((k : ℝ) + 1 / 2) / (xInf j).im ^ (2 * k + 1))) := by
  have hk0 := tendsto_integral_spinNormSq_iteratedDeriv_ratSolNeg k v hv xInf hxInf sInf x hx s hs
  refine ⟨hk0, (hk0.const_mul 2).congr' ?_⟩
  filter_upwards [tendsto_eventually_im_pos hxInf hx] with t ht
  rw [← integral_spinNormSq_iteratedDeriv_ratSolPerturb m₀ k (s t) (x t) ht]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only; rw [show (fun r : ℝ ↦ ratSolSpin m₀ (s t) (x t) r) =
    fun r : ℝ ↦ vecReal m₀ + (ratSolSpin m₀ (s t) (x t) r - vecReal m₀) by ext; simp,
    iteratedDeriv_const_add (by omega : 0 < k)]

private lemma poleKernelRe_conj_swap (k : ℕ) (a b : ℂ) :
    poleKernelRe k (b - conj a) = poleKernelRe k (a - conj b) := by
  rw [poleKernelRe, poleKernelRe, ← Complex.conj_re]
  congr 1
  simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, map_natCast, map_sub, Complex.conj_conj, mul_neg, neg_mul]
  have hodd : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
    rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [show (conj b - a) ^ (2 * k + 1) = (-1 * (a - conj b)) ^ (2 * k + 1) by ring_nf,
    mul_pow, hodd, neg_one_mul, mul_neg, neg_div_neg_eq]

private lemma norm_spanInvSub_sub_le (k : ℕ) {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im)
    (s₁ s₂ : Fin 3 → ℂ) :
    ‖spanLp s₁ (invSubLp k ha.ne') - spanLp s₂ (invSubLp k hb.ne')‖ ≤
      spinNorm (s₁ - s₂) * √(max (poleKernelRe k ((2 * a.im : ℝ) * Complex.I)) 0) +
      spinNorm s₂ * √(max (poleKernelRe k ((2 * a.im : ℝ) * Complex.I) +
        poleKernelRe k ((2 * b.im : ℝ) * Complex.I) -
        2 * poleKernelRe k (a - conj b)) 0) := by
  have hn1 : ‖invSubLp k ha.ne'‖ = √(max (poleKernelRe k ((2 * a.im : ℝ) * Complex.I)) 0) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_invSubLp k ha,
      max_eq_left ((norm_sq_invSubLp k ha).symm ▸ sq_nonneg _)]
  have hn2 : ‖invSubLp k ha.ne' - invSubLp k hb.ne'‖ =
      √(max (poleKernelRe k ((2 * a.im : ℝ) * Complex.I) +
        poleKernelRe k ((2 * b.im : ℝ) * Complex.I) - 2 * poleKernelRe k (a - conj b)) 0) := by
    have hsq : ‖invSubLp k ha.ne' - invSubLp k hb.ne'‖ ^ 2 =
        poleKernelRe k ((2 * a.im : ℝ) * Complex.I) +
        poleKernelRe k ((2 * b.im : ℝ) * Complex.I) - 2 * poleKernelRe k (a - conj b) := by
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, norm_sq_invSubLp k ha, norm_sq_invSubLp k hb,
        inner_invSubLp k ha hb]
      change poleKernelRe k _ - 2 * poleKernelRe k (b - conj a) + poleKernelRe k _ = _
      rw [poleKernelRe_conj_swap k a b]; ring
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, max_eq_left (hsq ▸ sq_nonneg _)]
  rw [spanLp_sub_eq]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · exact (norm_spanLp_le (s₁ - s₂) (invSubLp k ha.ne')).trans_eq (by rw [hn1])
  · exact (norm_spanLp_le s₂ (invSubLp k ha.ne' - invSubLp k hb.ne')).trans_eq (by rw [hn2])

theorem lemma_sobo_L2_iteratedDeriv_tendsto {N : ℕ} (m₀ : Fin 3 → ℝ) (k : ℕ)
    (v : Fin N → ℝ) (xInf : Fin N → ℂ) (hxInf : ∀ j, 0 < (xInf j).im)
    (sInf : Fin N → Fin 3 → ℂ) (x : ℝ → Fin N → ℂ)
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    (s : ℝ → Fin N → Fin 3 → ℂ)
    (hs : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (sInf j))) :
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, spinNormSq (iteratedDeriv k
        (fun r : ℝ ↦ ratSolNeg (s t) (x t) r -
          ratSolNeg sInf (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j) r) u)) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ∫ u : ℝ, spinNormSq (iteratedDeriv k
        (fun r : ℝ ↦ ratSolSpin m₀ (s t) (x t) r -
          ratSolSpin m₀ sInf (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j) r) u)) atTop (𝓝 0) := by
  let z : ℝ → Fin N → ℂ := fun t j ↦ ((v j * t : ℝ) : ℂ) + xInf j
  have hz_im : ∀ t j, 0 < (z t j).im := fun t j ↦ by simpa [z] using hxInf j
  have hF_cont : ∀ j : Fin N, ContinuousAt (poleKernelRe k) ((2 * (xInf j).im : ℝ) * Complex.I) :=
    fun j ↦ Complex.continuous_re.continuousAt.comp <|
      continuousAt_const.div (continuousAt_const.mul (continuousAt_id.pow _))
        (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
          (pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [hxInf j]))
            Complex.I_ne_zero)))
  let B (j : Fin N) (t : ℝ) : ℝ :=
    spinNorm (s t j - sInf j) * √(max (poleKernelRe k ((2 * (x t j).im : ℝ) * Complex.I)) 0) +
    spinNorm (sInf j) * √(max (poleKernelRe k ((2 * (x t j).im : ℝ) * Complex.I) +
      poleKernelRe k ((2 * (xInf j).im : ℝ) * Complex.I) -
      2 * poleKernelRe k ((x t j - ((v j * t : ℝ) : ℂ)) - conj (xInf j))) 0)
  have hB : ∀ j : Fin N, Tendsto (B j) atTop (𝓝 0) := fun j ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ poleKernelRe k ((2 * (x t j).im : ℝ) * Complex.I)) atTop
        (𝓝 (poleKernelRe k ((2 * (xInf j).im : ℝ) * Complex.I))) :=
      (hF_cont j).tendsto.comp <| by
        simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
          ((tendsto_im hx j).const_mul 2)).mul tendsto_const_nhds
    have h3 : Tendsto (fun t : ℝ ↦
        poleKernelRe k ((x t j - ((v j * t : ℝ) : ℂ)) - conj (xInf j))) atTop
        (𝓝 (poleKernelRe k ((2 * (xInf j).im : ℝ) * Complex.I))) :=
      (hF_cont j).tendsto.comp <| by
        simpa only [show ((2 * (xInf j).im : ℝ) : ℂ) * Complex.I = xInf j - conj (xInf j) by
          apply Complex.ext <;> simp; ring] using (hx j).sub tendsto_const_nhds
    have hds : Tendsto (fun t : ℝ ↦ spinNorm (s t j - sInf j)) atTop (𝓝 0) := by
      rw [show (fun t : ℝ ↦ spinNorm (s t j - sInf j)) = fun t ↦ √(spinNormSq (s t j - sInf j))
        from rfl]
      simpa using (tendsto_spinNormSq ((hs j).sub (tendsto_const_nhds (x := sInf j)))).sqrt
    have hsub : Tendsto (fun t : ℝ ↦ √(max (poleKernelRe k ((2 * (x t j).im : ℝ) * Complex.I) +
        poleKernelRe k ((2 * (xInf j).im : ℝ) * Complex.I) -
        2 * poleKernelRe k ((x t j - ((v j * t : ℝ) : ℂ)) - conj (xInf j))) 0)) atTop (𝓝 0) := by
      let p₀ := poleKernelRe k ((2 * (xInf j).im : ℝ) * Complex.I)
      have hlim := ((h1.add (tendsto_const_nhds (x := p₀))).sub (h3.const_mul 2)).max
        (tendsto_const_nhds (x := (0 : ℝ))) |>.sqrt
      rwa [show √(max (p₀ + p₀ - 2 * p₀) 0) = 0 by
        rw [show p₀ + p₀ - 2 * p₀ = 0 by ring, max_self, Real.sqrt_zero]] at hlim
    simpa [B] using (hds.mul ((h1.max (tendsto_const_nhds (x := (0 : ℝ)))).sqrt)).add
      ((tendsto_const_nhds (x := spinNorm (sInf j))).mul hsub)
  have hB_tot : Tendsto (fun t : ℝ ↦ (k.factorial : ℝ) * ∑ j : Fin N, B j t) atTop (𝓝 0) := by
    simpa using (tendsto_sum_finset univ fun j _ ↦ hB j).const_mul (k.factorial : ℝ)
  have hneg : Tendsto (fun t : ℝ ↦ ∫ u : ℝ, spinNormSq (iteratedDeriv k
      (fun r : ℝ ↦ ratSolNeg (s t) (x t) r - ratSolNeg sInf (z t) r) u)) atTop (𝓝 0) := by
    have hn0 : Tendsto (fun t : ℝ ↦ if h : ∀ j, 0 < (x t j).im then
        ‖ratSolNegDerivLp k (s t) (x t) h - ratSolNegDerivLp k sInf (z t) (hz_im t)‖ else 0)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun t ↦ by split_ifs <;> positivity) (fun t ↦ ?_) hB_tot
      split_ifs with ht
      · have hGd : ratSolNegDerivLp k (s t) (x t) ht - ratSolNegDerivLp k sInf (z t) (hz_im t) =
            ((-1 : ℂ) ^ k * (k.factorial : ℂ)) • ∑ j : Fin N,
              (spanLp (s t j) (invSubLp k (ht j).ne') -
               spanLp (sInf j) (invSubLp k (hz_im t j).ne')) := by
          simp only [ratSolNegDerivLp, ← smul_sub, ← sum_sub_distrib]
        rw [hGd, norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ((norm_sum_le univ _).trans (sum_le_sum fun j _ ↦ ?_))
          (Nat.cast_nonneg _)
        refine (norm_spanInvSub_sub_le k (ht j) (hz_im t j) (s t j) (sInf j)).trans_eq ?_
        have him : x t j - conj (z t j) = (x t j - ((v j * t : ℝ) : ℂ)) - conj (xInf j) := by
          simp [z, Complex.conj_ofReal]; ring
        have hzim : (z t j).im = (xInf j).im := by simp [z]
        dsimp only [B]; rw [him, hzim]
      · exact mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun j _ ↦ add_nonneg
          (mul_nonneg (spinNorm_nonneg _) (Real.sqrt_nonneg _))
          (mul_nonneg (spinNorm_nonneg _) (Real.sqrt_nonneg _)))
    have hsq : Tendsto (fun t : ℝ ↦ (if h : ∀ j, 0 < (x t j).im then
        ‖ratSolNegDerivLp k (s t) (x t) h - ratSolNegDerivLp k sInf (z t) (hz_im t)‖ else 0) ^ 2)
        atTop (𝓝 0) := by simpa using hn0.pow 2
    refine hsq.congr' ?_
    filter_upwards [tendsto_eventually_im_pos hxInf hx] with t ht
    rw [dite_eq_left ht]
    exact norm_sq_Lp_euclidean_eq_integral _ _
      (coeFn_ratSolNegDerivLp_sub k (s t) sInf (x t) (z t) ht (hz_im t))
  have h2neg : Tendsto (fun t ↦ 2 * ∫ u : ℝ, spinNormSq (iteratedDeriv k
      (fun r : ℝ ↦ ratSolNeg (s t) (x t) r - ratSolNeg sInf (z t) r) u)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hneg.const_mul 2
  refine ⟨hneg, h2neg.congr' ?_⟩
  filter_upwards [tendsto_eventually_im_pos hxInf hx] with t ht
  let d := ratSolNegDerivLp k (s t) (x t) ht - ratSolNegDerivLp k sInf (z t) (hz_im t)
  have hfou : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 d : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ = 0 := by
    have hdF : 𝓕 d = 𝓕 (ratSolNegDerivLp k (s t) (x t) ht) -
        𝓕 (ratSolNegDerivLp k sInf (z t) (hz_im t)) :=
      (Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin 3))).map_sub _ _
    filter_upwards [Lp.coeFn_sub (𝓕 (ratSolNegDerivLp k (s t) (x t) ht))
        (𝓕 (ratSolNegDerivLp k sInf (z t) (hz_im t))),
      fourier_ratSolNegDerivLp k (s t) (x t) ht,
      fourier_ratSolNegDerivLp k sInf (z t) (hz_im t)] with ξ hsub h1 h2 hge
    rw [hdF, hsub, Pi.sub_apply, h1, h2]
    simp [cauchyFourier_def, ite_eq_right (fun h ↦ (not_lt.mpr hge h).elim)]
  rw [← integral_spinNormSq_add_vecConj d _
    (coeFn_ratSolNegDerivLp_sub k (s t) sInf (x t) (z t) ht (hz_im t)) hfou]
  refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only
  have hc1 : ContDiffAt ℝ k (fun r : ℝ ↦ ratSolNeg (s t) (x t) r +
      ratSolNeg (fun j ↦ vecConj (s t j)) (fun j ↦ conj (x t j)) r) u :=
    ((contDiff_ratSolNeg_local (s t) (x t) (fun j ↦ (ht j).ne')).add
      (contDiff_ratSolNeg_local (fun j ↦ vecConj (s t j)) (fun j ↦ conj (x t j))
        (fun j ↦ by simp only [Complex.conj_im, ne_eq, neg_eq_zero]; exact (ht j).ne'))).contDiffAt
      |>.of_le (by simp)
  have hc2 : ContDiffAt ℝ k (fun r : ℝ ↦ ratSolNeg sInf (z t) r +
      ratSolNeg (fun j ↦ vecConj (sInf j)) (fun j ↦ conj (z t j)) r) u :=
    ((contDiff_ratSolNeg_local sInf (z t) (fun j ↦ (hz_im t j).ne')).add
      (contDiff_ratSolNeg_local (fun j ↦ vecConj (sInf j)) (fun j ↦ conj (z t j))
        (fun j ↦ by
          simp only [Complex.conj_im, ne_eq, neg_eq_zero]; exact (hz_im t j).ne'))).contDiffAt
      |>.of_le (by simp)
  have hsp : ∀ (s' : Fin N → Fin 3 → ℂ) (x' : Fin N → ℂ),
      (fun r : ℝ ↦ ratSolSpin m₀ s' x' r - vecReal m₀) =
        fun r : ℝ ↦ ratSolNeg s' x' r +
          ratSolNeg (fun j ↦ vecConj (s' j)) (fun j ↦ conj (x' j)) r := fun s' x' ↦ by
    funext r; ext i; simp [ratSolSpin_def]; ring
  rw [show (fun r : ℝ ↦ ratSolSpin m₀ (s t) (x t) r - ratSolSpin m₀ sInf (z t) r) =
      (fun r : ℝ ↦ ratSolSpin m₀ (s t) (x t) r - vecReal m₀) -
        (fun r : ℝ ↦ ratSolSpin m₀ sInf (z t) r - vecReal m₀) from
      funext fun r ↦ by ext i; dsimp; ring,
    hsp (s t) (x t), hsp sInf (z t), iteratedDeriv_sub hc1 hc2, ← hsp (s t) (x t),
    ← hsp sInf (z t), iteratedDeriv_ratSolPerturb m₀ k (s t) (x t) ht u,
    iteratedDeriv_ratSolPerturb m₀ k sInf (z t) (hz_im t) u,
    show (fun r : ℝ ↦ ratSolNeg (s t) (x t) r - ratSolNeg sInf (z t) r) =
      (fun r : ℝ ↦ ratSolNeg (s t) (x t) r) - (fun r : ℝ ↦ ratSolNeg sInf (z t) r) by rfl,
    iteratedDeriv_sub ((contDiff_ratSolNeg_local (s t) (x t)
      (fun j ↦ (ht j).ne')).contDiffAt.of_le (by simp))
      ((contDiff_ratSolNeg_local sInf (z t) (fun j ↦ (hz_im t j).ne')).contDiffAt.of_le
        (by simp)), vecConj_sub]
  congr 1; abel

theorem proposition_scattering_sobolev {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (v : Fin N → ℝ)
    (xInf : Fin N → ℂ) (hxInf : ∀ j, 0 < (xInf j).im) (sInf : Fin N → Fin 3 → ℂ)
    (x : ℝ → Fin N → ℂ) (hx_im : ∀ t j, 0 < (x t j).im)
    (hx : ∀ j, Tendsto (fun t : ℝ ↦ x t j - ((v j * t : ℝ) : ℂ)) atTop (𝓝 (xInf j)))
    (s : ℝ → Fin N → Fin 3 → ℂ)
    (hs : ∀ j, Tendsto (fun t : ℝ ↦ s t j) atTop (𝓝 (sInf j))) :
    Tendsto (fun t : ℝ ↦ ‖ratSolNegBessel r hr (s t) (x t) (hx_im t) -
        ratSolNegBessel r hr sInf (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j)
          (fun j ↦ by simpa using hxInf j)‖) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r
        (ratSolNegLp (s t) (x t) (hx_im t) -
          ratSolNegLp sInf (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j)
            (fun j ↦ by simpa using hxInf j))) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (hx_im t) -
        ratSolPerturbBessel r hr sInf (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j)
          (fun j ↦ by simpa using hxInf j)‖) atTop (𝓝 0) ∧
    Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r
        (ratSolPerturbLp (s t) (x t) (hx_im t) -
          ratSolPerturbLp sInf (fun j ↦ ((v j * t : ℝ) : ℂ) + xInf j)
            (fun j ↦ by simpa using hxInf j))) atTop (𝓝 0) := by
  let z : ℝ → Fin N → ℂ := fun t j ↦ ((v j * t : ℝ) : ℂ) + xInf j
  have hz_im : ∀ t j, 0 < (z t j).im := fun t j ↦ by simpa [z] using hxInf j
  let m : ℕ := Nat.ceil r
  let f_diff t := ratSolNegLp (s t) (x t) (hx_im t) - ratSolNegLp sInf (z t) (hz_im t)
  let G_m t := ratSolNegDerivLp m (s t) (x t) (hx_im t) - ratSolNegDerivLp m sInf (z t) (hz_im t)
  have hf_r : ∀ t, MeasureTheory.Lp.MemHomSobolev r (f_diff t) := fun t ↦
    (memHomSobolev_ratSolNegLp hr (s t) (x t) (hx_im t)).sub
      (memHomSobolev_ratSolNegLp hr sInf (z t) (hz_im t))
  have hf_m : ∀ t, MeasureTheory.Lp.MemHomSobolev (m : ℝ) (f_diff t) := fun t ↦
    (memHomSobolev_ratSolNegLp (Nat.cast_nonneg m) (s t) (x t) (hx_im t)).sub
      (memHomSobolev_ratSolNegLp (Nat.cast_nonneg m) sInf (z t) (hz_im t))
  have hGm_hom : ∀ t, MeasureTheory.Lp.homSobolevNorm (m : ℝ) (f_diff t) = ‖G_m t‖ := fun t ↦ by
    have hF : (𝓕 (G_m t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) =ᵐ[volume]
        fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m •
          (𝓕 (f_diff t) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ := by
      have hFG : 𝓕 (G_m t) = 𝓕 (ratSolNegDerivLp m (s t) (x t) (hx_im t)) -
          𝓕 (ratSolNegDerivLp m sInf (z t) (hz_im t)) :=
        (Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin 3))).map_sub _ _
      have hFf : 𝓕 (f_diff t) = 𝓕 (ratSolNegLp (s t) (x t) (hx_im t)) -
          𝓕 (ratSolNegLp sInf (z t) (hz_im t)) :=
        (Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin 3))).map_sub _ _
      rw [hFG, hFf]
      filter_upwards [Lp.coeFn_sub (𝓕 (ratSolNegDerivLp m (s t) (x t) (hx_im t)))
          (𝓕 (ratSolNegDerivLp m sInf (z t) (hz_im t))),
        Lp.coeFn_sub (𝓕 (ratSolNegLp (s t) (x t) (hx_im t)))
          (𝓕 (ratSolNegLp sInf (z t) (hz_im t))),
        fourier_ratSolNegDerivLp m (s t) (x t) (hx_im t),
        fourier_ratSolNegDerivLp m sInf (z t) (hz_im t),
        fourier_ratSolNegLp (s t) (x t) (hx_im t),
        fourier_ratSolNegLp sInf (z t) (hz_im t)] with ξ hG hf hG1 hG2 hf1 hf2
      rw [hG, hf, Pi.sub_apply, Pi.sub_apply, hG1, hG2, hf1, hf2, ← WithLp.toLp_sub,
        ← WithLp.toLp_smul, ← WithLp.toLp_sub, smul_sub]
    have hsq : MeasureTheory.Lp.homSobolevNorm (m : ℝ) (f_diff t) ^ 2 = ‖G_m t‖ ^ 2 := by
      rw [MeasureTheory.Lp.homSobolevNorm_sq_eq_integral (hf_m t),
        ← Lp.norm_fourier_eq (G_m t), norm_sq_Lp_eq_integral (𝓕 (G_m t))]
      refine integral_congr_ae ?_; filter_upwards [hF] with ξ hξ
      rw [hξ, norm_smul, Complex.norm_pow, Complex.norm_mul, Complex.norm_mul, Complex.norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I,
        mul_one, Complex.norm_real, Real.norm_eq_abs, ← Real.norm_eq_abs, mul_pow, ← pow_mul,
        mul_comm m 2]
      norm_cast
    nlinarith [MeasureTheory.Lp.homSobolevNorm_nonneg (m : ℝ) (f_diff t), norm_nonneg (G_m t)]
  have hderiv_0 : ∀ k : ℕ, Tendsto (fun t : ℝ ↦
      ‖ratSolNegDerivLp k (s t) (x t) (hx_im t) - ratSolNegDerivLp k sInf (z t) (hz_im t)‖)
      atTop (𝓝 0) := fun k ↦ by
    have hsq : Tendsto (fun t : ℝ ↦
        ‖ratSolNegDerivLp k (s t) (x t) (hx_im t) - ratSolNegDerivLp k sInf (z t) (hz_im t)‖ ^ 2)
        atTop (𝓝 0) :=
      (lemma_sobo_L2_iteratedDeriv_tendsto 0 k v xInf hxInf sInf x hx s hs).1.congr fun t ↦
        (norm_sq_Lp_euclidean_eq_integral _ _
          (coeFn_ratSolNegDerivLp_sub k (s t) sInf (x t) (z t) (hx_im t) (hz_im t))).symm
    simpa using hsq.sqrt
  have hL2_0 : Tendsto (fun t : ℝ ↦ ‖f_diff t‖) atTop (𝓝 0) := by
    simpa only [ratSolNegDerivLp_zero] using hderiv_0 0
  have hBneg : Tendsto (fun t : ℝ ↦ ‖ratSolNegBessel r hr (s t) (x t) (hx_im t) -
      ratSolNegBessel r hr sInf (z t) (hz_im t)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ ((m : ℝ) / 2)).mul
        (hL2_0.add ((hderiv_0 m).congr fun t ↦ (hGm_hom t).symm))))
    rw [ratSolNegBessel_def, ratSolNegBessel_def, toBesselPotentialSpace_sub hr,
      show MeasureTheory.Lp.toBesselPotentialSpace hr (hf_r t) = BesselPotentialSpace.inclusion
        (Nat.le_ceil r) (MeasureTheory.Lp.toBesselPotentialSpace (Nat.cast_nonneg m) (hf_m t))
        from BesselPotentialSpace.ext <| by simp]
    exact (BesselPotentialSpace.norm_inclusion_apply_le (Nat.le_ceil r) _).trans
      (MeasureTheory.Lp.norm_toBesselPotentialSpace_le (Nat.cast_nonneg m) (hf_m t))
  have hHneg : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r (f_diff t)) atTop (𝓝 0) := by
    refine squeeze_zero (fun t ↦ MeasureTheory.Lp.homSobolevNorm_nonneg r (f_diff t))
      (fun t ↦ ?_) (by simpa using (tendsto_const_nhds (x := (2 * Real.pi) ^ r).mul hBneg))
    have hle := MeasureTheory.Lp.homSobolevNorm_le_mul_norm_toBesselPotentialSpace hr (hf_r t)
    rwa [← toBesselPotentialSpace_sub hr (memHomSobolev_ratSolNegLp hr (s t) (x t) (hx_im t))
      (memHomSobolev_ratSolNegLp hr sInf (z t) (hz_im t)), ← ratSolNegBessel_def,
      ← ratSolNegBessel_def] at hle
  have hpd : ∀ t, ratSolPerturbLp (s t) (x t) (hx_im t) - ratSolPerturbLp sInf (z t) (hz_im t) =
      f_diff t + conjVecCLM.compLp (f_diff t) := fun t ↦ by
    rw [ratSolPerturbLp_eq_add_conjVecL2, ratSolPerturbLp_eq_add_conjVecL2]
    have hsub : conjVecCLM.compLp (ratSolNegLp (s t) (x t) (hx_im t)) -
        conjVecCLM.compLp (ratSolNegLp sInf (z t) (hz_im t)) = conjVecCLM.compLp (f_diff t) :=
      (conjVecCLM.compLpL (2 : ℝ≥0∞) (volume : Measure ℝ)).map_sub _ _ |>.symm
    change _ + _ - (_ + _) = _; rw [add_sub_add_comm, hsub]
  have hHpert : Tendsto (fun t : ℝ ↦ MeasureTheory.Lp.homSobolevNorm r
      (ratSolPerturbLp (s t) (x t) (hx_im t) - ratSolPerturbLp sInf (z t) (hz_im t))) atTop
      (𝓝 0) := by
    refine squeeze_zero (fun t ↦ MeasureTheory.Lp.homSobolevNorm_nonneg r _) (fun t ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ)).mul hHneg))
    rw [hpd t]
    refine (MeasureTheory.Lp.homSobolevNorm_add_le (hf_r t)
      ((memHomSobolev_conjLinear conjVecCLM conjVecCLM_smul conjVecCLM_norm r _).2
        (hf_r t))).trans_eq ?_
    rw [homSobolevNorm_conjLinear conjVecCLM conjVecCLM_smul conjVecCLM_norm (hf_r t)]; ring
  have hBpert : Tendsto (fun t : ℝ ↦ ‖ratSolPerturbBessel r hr (s t) (x t) (hx_im t) -
      ratSolPerturbBessel r hr sInf (z t) (hz_im t)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
      (by simpa using (tendsto_const_nhds (x := (2 : ℝ) ^ (r / 2)).mul
        ((tendsto_const_nhds (x := (2 : ℝ)).mul hL2_0).add hHpert)))
    have hpn : ‖ratSolPerturbLp (s t) (x t) (hx_im t) - ratSolPerturbLp sInf (z t) (hz_im t)‖ ≤
        2 * ‖f_diff t‖ := by
      rw [hpd t]; exact (norm_add_le _ _).trans_eq (by rw [norm_conjVecCLM_compLp]; ring)
    rw [ratSolPerturbBessel_def, ratSolPerturbBessel_def, toBesselPotentialSpace_sub hr]
    exact (MeasureTheory.Lp.norm_toBesselPotentialSpace_le hr _).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left hpn (MeasureTheory.Lp.homSobolevNorm r
        (ratSolPerturbLp (s t) (x t) (hx_im t) - ratSolPerturbLp sInf (z t) (hz_im t))))
        (by positivity))
  exact ⟨hBneg, hHneg, hBpert, hHpert⟩

end Papers.arxiv_2502_08604
