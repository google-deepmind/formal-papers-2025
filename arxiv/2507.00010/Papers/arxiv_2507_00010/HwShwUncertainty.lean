module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia-Yin Peng, Bing-Zhao Li, "The 2p order
   Heisenberg-Pauli-Weyl uncertainty principles related to the offset linear canonical
   transform", arXiv:2507.00010 (v2), https://arxiv.org/abs/2507.00010. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00010.HpwUncertainty

import PaperLib.Analysis.LinearCanonicalTransform.Offset
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# OLCT Heisenberg–Weyl and Sharpened Heisenberg–Weyl Uncertainty Principles

This module formalizes Subsections 3.3 and 3.4 of Jia-Yin Peng and Bing-Zhao Li, *"The $2p$ order
Heisenberg–Pauli–Weyl uncertainty principles related to the offset linear canonical
transform"*, `arXiv:2507.00010v2`:

1. **$L^p$ Heisenberg–Weyl (HW) uncertainty principle of the OLCT** (Subsection 3.3, Theorem 3.3
   `\label{thm3.3}`, `\eqref{55}`, `\eqref{83}`–`\eqref{101}`): `olct_hw_lp` and
   `olct_schwartz_hw_lp` for $p \ge 2$.
2. **$2p$-order Sharpened Heisenberg–Weyl (SHW) uncertainty principle of the OLCT**
   (Subsection 3.4, Theorem 3.4 `\label{thm3.4}`, `\eqref{31}`–`\eqref{36}`): `olct_shw_2p`,
   `olct_schwartz_shw_2p`, `olct_hpw_lt_shw_of_shift_ne_zero`, `olct_shw_2p_eq_iff`,
   `olct_schwartz_shw_2p_eq_iff`, `olct_schwartz_shw_2p_eq_of_real_proportional`, and
   `exists_olct_shw_2p_eq_witness`.

## Main declarations

* `Papers.arxiv_2507_00010.olct_hw_lp`,
  `Papers.arxiv_2507_00010.olct_schwartz_hw_lp`: $L^p$ Heisenberg–Weyl uncertainty principle in
  the OLCT domain for $p \ge 2$ (`\eqref{55}`).
* `Papers.arxiv_2507_00010.olct_shw_2p`,
  `Papers.arxiv_2507_00010.olct_schwartz_shw_2p`: $2p$-order Sharpened Heisenberg–Weyl
  uncertainty principle in the OLCT domain (`\eqref{31}`).
* `Papers.arxiv_2507_00010.olct_hpw_lt_shw_of_shift_ne_zero`: strict dominance of the SHW
  lower bound over the HPW lower bound whenever $A \neq 0$ and $b \neq 0$.
* `Papers.arxiv_2507_00010.olct_shw_2p_eq_iff`,
  `Papers.arxiv_2507_00010.olct_schwartz_shw_2p_eq_iff`,
  `Papers.arxiv_2507_00010.olct_schwartz_shw_2p_eq_of_real_proportional`,
  `Papers.arxiv_2507_00010.exists_olct_shw_2p_eq_witness`: exact equality characterization of
  Theorem 3.4, sufficient real-proportionality condition, and Gaussian saturation witness.

## Source correspondence

* Section 3.3 (`\label{thm3.3}`, `\eqref{57}`, `\eqref{55}`, `\eqref{83}`–`\eqref{101}`):
  `olct_hw_lp`, `olct_schwartz_hw_lp`.
* Section 3.4 (`\label{thm3.4}`, `\eqref{31}`–`\eqref{36}`): `olct_shw_2p`,
  `olct_schwartz_shw_2p`, `olct_hpw_lt_shw_of_shift_ne_zero`, `olct_shw_2p_eq_iff`,
  `olct_schwartz_shw_2p_eq_iff`, `olct_schwartz_shw_2p_eq_of_real_proportional`,
  `exists_olct_shw_2p_eq_witness`.

## Formalization Notes

* In Theorem 3.4 (`\eqref{31}`), the sharpened functional $|E_{p, f}^*|$ inherits the
  chirp-modulated signal $g(t) = e^{i(a/(2b))t^2} f(t)$ and shifted frequency center
  $\sigma_m = (\xi_m - \tau)/(2\pi b)$ from Theorem 3.2. Moreover, setting
  $A = \|u\|_2 x_0 - \|v\|_2 y_0$ for a unit-norm $h \in L^2(\mathbb{R})$ ensures the universal
  lower bound (`olct_shw_2p`, `olct_schwartz_shw_2p`), whereas equality in `\eqref{31}` holds
  if and only if the underlying Cauchy–Schwarz and Gram bound saturates (`olct_shw_2p_eq_iff`),
  e.g. under real proportionality (`olct_schwartz_shw_2p_eq_of_real_proportional`), and fails in
  general even on Schwartz signals (`fourier_and_olct_shw_equality_counterexample` in
  `Papers.arxiv_2507_00010.ErrataCounterexamples`).
-/

public section

noncomputable section

open Filter MeasureTheory SchwartzMap
open scoped ENNReal FourierTransform InnerProductSpace MatrixGroups RealInnerProductSpace Real
  Topology

namespace Papers.arxiv_2507_00010

/-! ### Section 3.3: $L^p$ Heisenberg–Weyl Uncertainty Principle of the OLCT -/

section OlctHw

private lemma schwartz_integrable_abs_sub_pow_mul_norm_sq (φ : 𝓢(ℝ, ℂ)) (p : ℕ) (xₘ : ℝ) :
    Integrable (fun x : ℝ ↦ |x - xₘ| ^ p * ‖φ x‖ ^ 2) volume := by
  have htg : Function.HasTemperateGrowth (fun x : ℝ ↦ (x - xₘ) ^ p) :=
    (Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const xₘ)).pow p
  let ψ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x - xₘ) ^ p) φ
  have h1 := ((ψ.memLp 2 volume).norm).integrable_mul ((φ.memLp 2 volume).norm)
  refine h1.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.mul_apply, ψ]
  rw [SchwartzMap.smulLeftCLM_apply_apply htg, norm_smul, Real.norm_eq_abs, abs_pow, sq,
    mul_assoc]

-- Auxiliary step reducing the L^p OLCT HW bound (`p ≥ 2`) to the `p = 1` unweighted bound
-- `\eqref{86}`.
private lemma olct_hw_lp_of_order_one {M : SL(2, ℝ)} (τ η : ℝ) {p : ℕ} (hp : 2 ≤ p) (tₘ ξₘ : ℝ)
    {f : ℝ → ℂ} (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hF₂ : MemLp (olct M τ η f) 2 volume)
    (hf_mom : Integrable (fun t : ℝ ↦ |t - tₘ| ^ p * ‖f t‖ ^ 2) volume)
    (hF_mom : Integrable (fun ξ : ℝ ↦ |ξ - ξₘ| ^ p * ‖olct M τ η f ξ‖ ^ 2) volume)
    (hord1 : ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ 2 ≤
      weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f)) :
    (|M 0 1| / 2) * (signalEnergy f) ^ ((2 : ℝ) / (p : ℝ)) ≤
      (momentP p tₘ f) ^ ((1 : ℝ) / (p : ℝ)) *
        (momentP p ξₘ (olct M τ η f)) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hE_nn : 0 ≤ signalEnergy f := by
    rw [signalEnergy_def]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  have hmt_nn : 0 ≤ momentP p tₘ f := by
    rw [momentP_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hmξ_nn : 0 ≤ momentP p ξₘ (olct M τ η f) := by
    rw [momentP_def]
    exact integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · rw [← hE0, Real.zero_rpow (by positivity), mul_zero]
    positivity
  · have hholder_t :
        weightedMoment2p (fun _ ↦ 1) 1 tₘ f ≤
          (momentP p tₘ f) ^ ((2 : ℝ) / (p : ℝ)) *
            (signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ)) := by
      have h1 := hwMoment_two_le hp tₘ hf₂ hf_mom
      rw [weightedMoment2p_def, momentP_def, signalEnergy_def]
      refine (integral_congr_ae (.of_forall fun t ↦ ?_)).le.trans h1
      ring
    have hholder_ξ :
        momentP 2 ξₘ (olct M τ η f) ≤
          (momentP p ξₘ (olct M τ η f)) ^ ((2 : ℝ) / (p : ℝ)) *
            (signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ)) := by
      have h1 := hwMoment_two_le hp ξₘ hF₂ hF_mom
      have hpars : ∫ ξ : ℝ, ‖olct M τ η f ξ‖ ^ 2 = signalEnergy f := by
        rw [signalEnergy_def, olct_parseval M τ η hf₁ hf₂]
      rw [hpars] at h1
      rw [momentP_def, momentP_def]
      refine (integral_congr_ae (.of_forall fun ξ ↦ ?_)).le.trans h1
      rw [sq_abs]
    have hprod_le :
        ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ 2 ≤
          ((momentP p tₘ f) ^ ((2 : ℝ) / (p : ℝ)) *
            (momentP p ξₘ (olct M τ η f)) ^ ((2 : ℝ) / (p : ℝ))) *
            ((signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) ^ 2 := by
      calc ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ 2
          ≤ weightedMoment2p (fun _ ↦ 1) 1 tₘ f * momentP 2 ξₘ (olct M τ η f) := hord1
        _ ≤ ((momentP p tₘ f) ^ ((2 : ℝ) / (p : ℝ)) *
              (signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) *
            ((momentP p ξₘ (olct M τ η f)) ^ ((2 : ℝ) / (p : ℝ)) *
              (signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) :=
            mul_le_mul hholder_t hholder_ξ
              (by rw [momentP_def]; exact integral_nonneg fun _ ↦ by positivity)
              (by positivity)
        _ = ((momentP p tₘ f) ^ ((2 : ℝ) / (p : ℝ)) *
              (momentP p ξₘ (olct M τ η f)) ^ ((2 : ℝ) / (p : ℝ))) *
              ((signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) ^ 2 := by ring
    have hE_split :
        (signalEnergy f) ^ 2 =
          (signalEnergy f) ^ ((4 : ℝ) / (p : ℝ)) *
            ((signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) ^ 2 := by
      rw [← Real.rpow_natCast (signalEnergy f) 2,
        ← Real.rpow_natCast ((signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) 2,
        ← Real.rpow_mul hE_pos.le, ← Real.rpow_add hE_pos]
      congr 1
      norm_num
      ring
    have hrem_pos : 0 < ((signalEnergy f) ^ (1 - (2 : ℝ) / (p : ℝ))) ^ 2 :=
      pow_pos (Real.rpow_pos_of_pos hE_pos _) 2
    have hcancel :
        ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ ((4 : ℝ) / (p : ℝ)) ≤
          (momentP p tₘ f) ^ ((2 : ℝ) / (p : ℝ)) *
            (momentP p ξₘ (olct M τ η f)) ^ ((2 : ℝ) / (p : ℝ)) := by
      rw [hE_split, ← mul_assoc] at hprod_le
      exact le_of_mul_le_mul_right hprod_le hrem_pos
    have hsq_eq :
        ((|M 0 1| / 2) * (signalEnergy f) ^ ((2 : ℝ) / (p : ℝ))) ^ 2 =
          ((M 0 1) ^ 2 / 4) * (signalEnergy f) ^ ((4 : ℝ) / (p : ℝ)) := by
      rw [mul_pow, div_pow, sq_abs,
        ← Real.rpow_natCast ((signalEnergy f) ^ ((2 : ℝ) / (p : ℝ))) 2,
        ← Real.rpow_mul hE_pos.le]
      congr 1
      · norm_num
      · congr 1
        norm_num
        ring
    have hrhs_sq :
        ((momentP p tₘ f) ^ ((1 : ℝ) / (p : ℝ)) *
          (momentP p ξₘ (olct M τ η f)) ^ ((1 : ℝ) / (p : ℝ))) ^ 2 =
          (momentP p tₘ f) ^ ((2 : ℝ) / (p : ℝ)) *
            (momentP p ξₘ (olct M τ η f)) ^ ((2 : ℝ) / (p : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast ((momentP p tₘ f) ^ ((1 : ℝ) / (p : ℝ))) 2,
        ← Real.rpow_mul hmt_nn,
        ← Real.rpow_natCast ((momentP p ξₘ (olct M τ η f)) ^ ((1 : ℝ) / (p : ℝ))) 2,
        ← Real.rpow_mul hmξ_nn]
      congr 1 <;>
      · congr 1
        norm_num
        ring
    rw [← hsq_eq, ← hrhs_sq] at hcancel
    exact (abs_le_of_sq_le_sq' hcancel (by positivity)).2

private lemma integrable_sq_sub_mul_norm_sq_of_memLp_of_p {p : ℕ} (hp : 2 ≤ p) (xₘ : ℝ)
    {g : ℝ → ℂ} (hg₂ : MemLp g 2 volume)
    (hg_mom : Integrable (fun x : ℝ ↦ |x - xₘ| ^ p * ‖g x‖ ^ 2) volume) :
    Integrable (fun x : ℝ ↦ (x - xₘ) ^ 2 * ‖g x‖ ^ 2) volume := by
  have hdom : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2 + |x - xₘ| ^ p * ‖g x‖ ^ 2) volume :=
    (hg₂.integrable_norm_pow two_ne_zero).add hg_mom
  refine hdom.mono'
    (((continuous_id.sub continuous_const).pow 2).aestronglyMeasurable.mul
      (hg₂.aestronglyMeasurable.norm.pow 2))
    (Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)),
    ← sq_abs (x - xₘ)]
  rcases le_total |x - xₘ| 1 with hle | hge
  · have hpow : |x - xₘ| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hle
    have htail : 0 ≤ |x - xₘ| ^ p * ‖g x‖ ^ 2 :=
      mul_nonneg (pow_nonneg (abs_nonneg (x - xₘ)) p) (sq_nonneg ‖g x‖)
    nlinarith [sq_nonneg ‖g x‖, htail]
  · have hpow : |x - xₘ| ^ 2 ≤ |x - xₘ| ^ p := pow_le_pow_right₀ hge hp
    nlinarith [sq_nonneg ‖g x‖]

/-- **Theorem 3.3 (general $L^1 \cap L^2$ form)** (`\label{thm3.3}`, `\eqref{55}`): for $p \ge 2$
and `M 0 1 ≠ 0`, any signal $f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ with finite $p$-th spatial
and OLCT moments satisfies
$$\left((\mu_p)_{|f|^2}\right)^{1/p} \left((\mu_p)_{|O_f^J|^2}\right)^{1/p} \ge
\frac{|b|}{2} \left(E_{|f|^2}\right)^{2/p}.$$ -/
theorem olct_hw_lp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 2 ≤ p)
    (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_mom : Integrable (fun t : ℝ ↦ |t - tₘ| ^ p * ‖f t‖ ^ 2) volume)
    (hF_mom : Integrable (fun ξ : ℝ ↦ |ξ - ξₘ| ^ p * ‖olct M τ η f ξ‖ ^ 2) volume) :
    (|M 0 1| / 2) * (signalEnergy f) ^ ((2 : ℝ) / (p : ℝ)) ≤
      (momentP p tₘ f) ^ ((1 : ℝ) / (p : ℝ)) *
        (momentP p ξₘ (olct M τ η f)) ^ ((1 : ℝ) / (p : ℝ)) := by
  have hF₂ : MemLp (olct M τ η f) 2 volume := by
    rw [show olct M τ η f = olct1D M τ η f from funext (olct_eq_olct1D_of_ne_zero hb τ η f)]
    exact memLp_olct1D_two hb τ η hf₁ hf₂
  have ht_mom : Integrable (fun t : ℝ ↦ (t - tₘ) ^ 2 * ‖f t‖ ^ 2) volume :=
    integrable_sq_sub_mul_norm_sq_of_memLp_of_p hp tₘ hf₂ hf_mom
  have hF_mom₂ : Integrable (fun ξ : ℝ ↦ (ξ - ξₘ) ^ 2 * ‖olct M τ η f ξ‖ ^ 2) volume :=
    integrable_sq_sub_mul_norm_sq_of_memLp_of_p hp ξₘ hF₂ hF_mom
  have hord1 := olct_heisenberg_order_one hb τ η tₘ ξₘ hf₁ hf₂ ht_mom hF_mom₂
  exact olct_hw_lp_of_order_one τ η hp tₘ ξₘ hf₁ hf₂ hF₂ hf_mom hF_mom hord1

/-- **Theorem 3.3 (Schwartz-space form)** (`\label{thm3.3}`, `\eqref{55}`): for $p \ge 2$ and
`M 0 1 ≠ 0`, every Schwartz signal $f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ satisfies
$$\left((\mu_p)_{|f|^2}\right)^{1/p} \left((\mu_p)_{|O_f^J|^2}\right)^{1/p} \ge
\frac{|b|}{2} \left(E_{|f|^2}\right)^{2/p}.$$ -/
theorem olct_schwartz_hw_lp {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 2 ≤ p)
    (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ)) :
    (|M 0 1| / 2) * (signalEnergy f) ^ ((2 : ℝ) / (p : ℝ)) ≤
      (momentP p tₘ f) ^ ((1 : ℝ) / (p : ℝ)) *
        (momentP p ξₘ (olct M τ η f)) ^ ((1 : ℝ) / (p : ℝ)) := by
  have holct_eq : (olct M τ η f : ℝ → ℂ) = (olct1DSchwartz M τ η f : ℝ → ℂ) :=
    funext (olct_schwartz_eq_olct1DSchwartz M τ η f)
  have hF₂ : MemLp (olct M τ η f) 2 volume := by
    rw [holct_eq]
    exact (olct1DSchwartz M τ η f).memLp 2 volume
  have hF_mom : Integrable (fun ξ : ℝ ↦ |ξ - ξₘ| ^ p * ‖olct M τ η f ξ‖ ^ 2) volume := by
    simp_rw [holct_eq]
    exact schwartz_integrable_abs_sub_pow_mul_norm_sq (olct1DSchwartz M τ η f) p ξₘ
  exact olct_hw_lp_of_order_one τ η hp tₘ ξₘ f.integrable (f.memLp 2 volume) hF₂
    (schwartz_integrable_abs_sub_pow_mul_norm_sq f p tₘ) hF_mom
    (olct_schwartz_heisenberg_order_one hb τ η tₘ ξₘ f)

end OlctHw

/-! ### Section 3.4: $2p$-Order Sharpened Heisenberg–Weyl Uncertainty Principle of the OLCT -/

section OlctShw

private lemma rpow_uncertainty_of_sq_le {b B Mt Mξ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hMt : 0 ≤ Mt) (hMξ : 0 ≤ Mξ) (hsq : ((|b| ^ p / 2) * B) ^ 2 ≤ Mt * Mξ) :
    (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * B ^ (1 / (p : ℝ)) ≤
      Mt ^ (1 / (2 * (p : ℝ))) * Mξ ^ (1 / (2 * (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hlin : (|b| ^ p / 2) * B ≤ Mt ^ (1 / 2 : ℝ) * Mξ ^ (1 / 2 : ℝ) := by
    have hrhs_sq : (Mt ^ (1 / 2 : ℝ) * Mξ ^ (1 / 2 : ℝ)) ^ 2 = Mt * Mξ := by
      rw [mul_pow, ← Real.rpow_two (Mt ^ (1 / 2 : ℝ)), ← Real.rpow_mul hMt,
        ← Real.rpow_two (Mξ ^ (1 / 2 : ℝ)), ← Real.rpow_mul hMξ,
        one_div_mul_cancel two_ne_zero, Real.rpow_one, Real.rpow_one]
    rw [← hrhs_sq] at hsq
    exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
  have hrpow := Real.rpow_le_rpow (by positivity : 0 ≤ (|b| ^ p / 2) * B) hlin
    (by positivity : (0 : ℝ) ≤ 1 / (p : ℝ))
  rw [Real.mul_rpow (by positivity) hB, Real.div_rpow (by positivity) (by norm_num),
    ← Real.rpow_natCast |b| p, ← Real.rpow_mul (abs_nonneg _),
    mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul hMt, ← Real.rpow_mul hMξ,
    show (1 / 2 : ℝ) * (1 / (p : ℝ)) = 1 / (2 * (p : ℝ)) from by ring] at hrpow
  exact hrpow

private lemma weightedMoment2p_nonneg_hw (ω : ℝ → ℝ) (p : ℕ) (tₘ : ℝ) (f : ℝ → ℂ) :
    0 ≤ weightedMoment2p ω p tₘ f := by
  rw [weightedMoment2p_def]
  exact integral_nonneg fun t ↦
    mul_nonneg (mul_nonneg (sq_nonneg _) (Even.pow_nonneg (even_two_mul p) (t - tₘ))) (sq_nonneg _)

private lemma momentP_nonneg_hw (m : ℕ) (ξₘ : ℝ) (F : ℝ → ℂ) : 0 ≤ momentP m ξₘ F := by
  rw [momentP_def]
  exact integral_nonneg fun _ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)

/-- **Theorem 3.4 (general $C^p$ form)** (`\label{thm3.4}`, `\eqref{31}`): $2p$-order Sharpened
Heisenberg–Weyl (SHW) uncertainty principle in the OLCT domain for general $C^p$ signals
$f \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ and any unit-norm $h \in L^2(\mathbb{R}, \mathbb{C})$:
$$\left((\mu_{2p})_{\omega, |f|^2}\right)^{\frac{1}{2p}}
\left((\mu_{2p})_{|O_f^J|^2}\right)^{\frac{1}{2p}}
\ge \frac{|b|}{2^{1/p}} \left(|E_{p, g}^*|\right)^{1/p},$$
where $|E_{p, g}^*| = \sqrt{E_{p, g}(\sigma_m)^2 + 4 A^2}$ and
$A = \|u\|_2 x_0 - \|v\|_2 y_0$. -/
theorem olct_shw_2p {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ}
    (hf₁ : Integrable f volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (hg_cd : ContDiff ℝ p (olctChirp M f))
    (hg_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume)
    (hg_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦
          ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t)
      volume)
    (hg_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        ‖iteratedDeriv n (olctChirp M f) t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i (olctChirp M f) t *
          starRingEnd ℂ (iteratedDeriv z (olctChirp M f) t)).re)) volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let u : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t
    let v : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t
    let A : ℝ := shwAuxShift u v h
    (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ)) ≤
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) := by
  intro u v A
  have hsq := olct_shw_2p_sq_le hb τ η hp hω tₘ ξₘ hf₁ hwt_int hg_cd hg_memLp hg_ibp_int
    hg_bdry hdiag hcross hh hh_unit
  have hB : 0 ≤ shwLowerBoundNorm
      (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A := by
    rw [shwLowerBoundNorm_def]
    exact Real.sqrt_nonneg _
  dsimp only at hsq
  dsimp only [u, v, A]
  exact rpow_uncertainty_of_sq_le hp hB (weightedMoment2p_nonneg_hw ω p tₘ f)
    (momentP_nonneg_hw (2 * p) ξₘ (olct M τ η f)) hsq

/-- **Theorem 3.4 (Schwartz-space form)** (`\label{thm3.4}`, `\eqref{31}`): $2p$-order Sharpened
Heisenberg–Weyl uncertainty principle in the OLCT domain for every Schwartz signal
$f \in \mathcal{S}(\mathbb{R}, \mathbb{C})$, temperate-growth real weight $\omega$, and unit-norm
$h \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem olct_schwartz_shw_2p {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ))
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let u : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t
    let v : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t
    let A : ℝ := shwAuxShift u v h
    (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ)) ≤
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) := by
  intro u v A
  let gSch : 𝓢(ℝ, ℂ) := olctChirpSchwartz M f
  have hgSch_coe : (gSch : ℝ → ℂ) = olctChirp M f := olctChirpSchwartz_coe M f
  have hf_shw := schwartz_fourier_shw_2p hp hω tₘ (olctShiftFreq M τ ξₘ) gSch hh hh_unit
  dsimp only at hf_shw
  rw [hgSch_coe] at hf_shw
  have hmod_eq : (fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) *
        olctChirp M f s) = olctModChirp M τ ξₘ f :=
    funext fun s ↦ (olctModChirp_eq_fourierMod M τ ξₘ f s).symm
  rw [hmod_eq] at hf_shw
  have hwt_eq : weightedMoment2p ω p tₘ (olctChirp M f) = weightedMoment2p ω p tₘ f := by
    simp only [weightedMoment2p_def, norm_sq_olctChirp]
  have hppr_fourier := schwartz_integral_sub_pow_mul_norm_fourier_sq p (olctShiftFreq M τ ξₘ) gSch
  rw [hgSch_coe, hmod_eq] at hppr_fourier
  have hfreq_eq :
      momentP (2 * p) ξₘ (olct M τ η f) =
        (2 * Real.pi * |M 0 1|) ^ (2 * p) *
          momentP (2 * p) (olctShiftFreq M τ ξₘ) (𝓕 (olctChirp M f)) := by
    rw [← moment2p_eq_momentP, olct_schwartz_ppr_identity hb τ η ξₘ p f, ← moment2p_eq_momentP,
      hppr_fourier]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hpow_abs : |M 0 1| ^ (2 * p) = (M 0 1) ^ (2 * p) := by
      rw [pow_mul, sq_abs, ← pow_mul]
    rw [mul_pow, hpow_abs]
    field_simp [hpi]
  have hfmom_nn : 0 ≤ momentP (2 * p) (olctShiftFreq M τ ξₘ) (𝓕 (olctChirp M f)) := by
    rw [momentP_def]
    exact integral_nonneg fun ξ ↦ mul_nonneg (pow_nonneg (abs_nonneg _) _) (sq_nonneg _)
  have hfreq_rpow :
      (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) =
        (2 * Real.pi * |M 0 1|) *
          (momentP (2 * p) (olctShiftFreq M τ ξₘ) (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ))) := by
    rw [hfreq_eq, Real.mul_rpow (by positivity) hfmom_nn,
      ← Real.rpow_natCast (2 * Real.pi * |M 0 1|) (2 * p), ← Real.rpow_mul (by positivity),
      Nat.cast_mul, Nat.cast_ofNat, mul_one_div_cancel (by positivity : (2 : ℝ) * p ≠ 0),
      Real.rpow_one]
  rw [hwt_eq] at hf_shw
  rw [hfreq_rpow]
  have hshw_nn : 0 ≤ shwLowerBoundNorm
      (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A := by
    rw [shwLowerBoundNorm_def]
    exact Real.sqrt_nonneg _
  have hdiv :
      (shwLowerBoundNorm
        (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A / 2) ^
          (1 / (p : ℝ)) =
        (shwLowerBoundNorm
          (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ)) /
          (2 : ℝ) ^ (1 / (p : ℝ)) :=
    Real.div_rpow hshw_nn (by norm_num : (0 : ℝ) ≤ 2) (1 / (p : ℝ))
  have hu_eq : (fun t : ℝ ↦
      ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) *
        (Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * t : ℝ) : ℂ) * Complex.I) *
          olctChirp M (⇑f) t)) = u :=
    funext fun t ↦ by dsimp only [u]; rw [← olctModChirp_eq_fourierMod]
  rw [hu_eq] at hf_shw
  change (shwLowerBoundNorm
    (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A / 2) ^ (1 / (p : ℝ)) ≤
    2 * Real.pi * (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
      (momentP (2 * p) (olctShiftFreq M τ ξₘ)
        (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ))) at hf_shw
  rw [hdiv] at hf_shw
  calc (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
          (shwLowerBoundNorm
            (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ))
      = |M 0 1| *
          ((shwLowerBoundNorm
            (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ)) /
            (2 : ℝ) ^ (1 / (p : ℝ))) := by ring
    _ ≤ |M 0 1| *
          (2 * Real.pi * (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
            (momentP (2 * p) (olctShiftFreq M τ ξₘ)
              (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ)))) :=
        mul_le_mul_of_nonneg_left hf_shw (abs_nonneg _)
    _ = (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
          ((2 * Real.pi * |M 0 1|) *
            (momentP (2 * p) (olctShiftFreq M τ ξₘ)
              (𝓕 (olctChirp M f))) ^ (1 / (2 * (p : ℝ)))) := by ring

/-- **Strict sharpening of Theorem 3.2 by Theorem 3.4**: whenever `b ≠ 0`, `1 ≤ p`, and `A ≠ 0`,
the SHW lower bound strictly exceeds the HPW lower bound:
$$\frac{|b|}{2^{1/p}} |E|^{1/p} < \frac{|b|}{2^{1/p}} \left(\sqrt{E^2 + 4 A^2}\right)^{1/p}.$$ -/
theorem olct_hpw_lt_shw_of_shift_ne_zero {b E A : ℝ} (hb : b ≠ 0) {p : ℕ} (hp : 1 ≤ p)
    (hA : A ≠ 0) :
    (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * |E| ^ (1 / (p : ℝ)) <
      (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * (shwLowerBoundNorm E A) ^ (1 / (p : ℝ)) := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have habs_lt : |E| < shwLowerBoundNorm E A := by
    rw [← Real.sqrt_sq_eq_abs, shwLowerBoundNorm_def]
    refine Real.sqrt_lt_sqrt (sq_nonneg E) ?_
    have hA_sq : 0 < A ^ 2 := sq_pos_of_ne_zero hA
    linarith
  have hrpow_lt : |E| ^ (1 / (p : ℝ)) < (shwLowerBoundNorm E A) ^ (1 / (p : ℝ)) :=
    Real.rpow_lt_rpow (abs_nonneg E) habs_lt (by positivity)
  have hb_pos : 0 < |b| / (2 : ℝ) ^ (1 / (p : ℝ)) := by
    have : 0 < |b| := abs_pos.mpr hb
    positivity
  exact mul_lt_mul_of_pos_left hrpow_lt hb_pos

/-- **Collinear equality realization for Theorem 3.4**: whenever $v(t) = c \, u(t)$ pointwise for a
real scalar $c \in \mathbb{R}$, the SHW shift functional vanishes (`shwAuxShift u v h = 0`) for
every $h$, and the Gram-determinant bound holds with exact equality:
$$\left(\mathrm{Re}\int_{\mathbb{R}} u(t)\overline{v(t)}\,\mathrm{d}t\right)^2 +
\mathrm{shwAuxShift}(u, v, h)^2 =
\left(\int_{\mathbb{R}} \|u(t)\|^2\,\mathrm{d}t\right)
\left(\int_{\mathbb{R}} \|v(t)\|^2\,\mathrm{d}t\right).$$ -/
theorem olct_shw_2p_eq_of_collinear {u v : ℝ → ℂ} (h : ℝ → ℂ) (c : ℝ)
    (hcol : ∀ t : ℝ, v t = (c : ℂ) * u t) :
    shwAuxShift u v h = 0 ∧
      (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + shwAuxShift u v h ^ 2 =
        (∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ ^ 2) := by
  have hv_norm : ∀ t : ℝ, ‖v t‖ = |c| * ‖u t‖ := fun t ↦ by
    rw [hcol t, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hv_sq : ∫ t : ℝ, ‖v t‖ ^ 2 = c ^ 2 * ∫ t : ℝ, ‖u t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hv_norm t, mul_pow, sq_abs]
  have hshift0 : shwAuxShift u v h = 0 := by
    rw [shwAuxShift_def, hv_sq,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]
    have h1 : ∫ t : ℝ, ‖v t‖ * ‖h t‖ = |c| * ∫ t : ℝ, ‖u t‖ * ‖h t‖ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only
      rw [hv_norm t, mul_assoc]
    rw [h1]
    ring
  refine ⟨hshift0, ?_⟩
  simp only [hshift0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, hv_sq]
  have hre : ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re = c * ∫ t : ℝ, ‖u t‖ ^ 2 := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [hcol t, map_mul, Complex.conj_ofReal]
    have hmul : u t * ((c : ℂ) * starRingEnd ℂ (u t)) =
        (c : ℂ) * (u t * starRingEnd ℂ (u t)) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hre]
  ring

private lemma continuous_eq_zero_of_ae_zero_hw {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} (hg : Continuous g) (hae : g =ᵐ[volume] 0) (t : ℝ) : g t = 0 := by
  by_contra hne
  have hopen : IsOpen {s : ℝ | g s ≠ 0} := hg.isOpen_preimage _ isOpen_ne
  have hpos : 0 < volume {s : ℝ | g s ≠ 0} := hopen.measure_pos volume ⟨t, hne⟩
  have hnull : volume {s : ℝ | g s ≠ 0} = 0 := by
    rw [← ae_iff]
    exact hae
  exact hpos.ne' hnull

private lemma phase_align_eq_iff_hw {u v : ℝ → ℂ} (hu_cont : Continuous u)
    (hv_cont : Continuous v) (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 = (∫ t : ℝ, ‖u t‖ * ‖v t‖) ^ 2 ↔
      ∃ s : ℝ, |s| = 1 ∧ ∀ t : ℝ, (u t * starRingEnd ℂ (v t)).re = s * (‖u t‖ * ‖v t‖) := by
  constructor
  · intro heq
    set Ire : ℝ := ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re
    set Iabs : ℝ := ∫ t : ℝ, ‖u t‖ * ‖v t‖
    have hIabs_nn : 0 ≤ Iabs := integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have huv_int : Integrable (fun x : ℝ ↦ ‖u x‖ * ‖v x‖) volume :=
      (hu.norm.integrable_mul hv.norm).congr (.of_forall fun _ ↦ rfl)
    have hc_int : Integrable (fun x : ℝ ↦ u x * starRingEnd ℂ (v x)) volume := by
      refine huv_int.mono'
        (hu.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable
          hv.aestronglyMeasurable))
        (.of_forall fun _ ↦ by rw [norm_mul, Complex.norm_conj])
    have hre_int : Integrable (fun x : ℝ ↦ (u x * starRingEnd ℂ (v x)).re) volume := by
      simpa only [RCLike.re_to_complex] using hc_int.re
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp heq with hpos | hneg
    · refine ⟨1, by norm_num, fun t ↦ ?_⟩
      let d : ℝ → ℝ := fun x ↦ ‖u x‖ * ‖v x‖ - (u x * starRingEnd ℂ (v x)).re
      have hd_nn : ∀ x : ℝ, 0 ≤ d x := fun x ↦ by
        dsimp only [d]
        have h1 : (u x * starRingEnd ℂ (v x)).re ≤ ‖u x‖ * ‖v x‖ := by
          refine (Complex.re_le_norm _).trans_eq ?_
          rw [norm_mul, Complex.norm_conj]
        linarith
      have hd_cont : Continuous d :=
        (hu_cont.norm.mul hv_cont.norm).sub
          (Complex.reCLM.continuous.comp (hu_cont.mul (continuous_star.comp hv_cont)))
      have hd_int : Integrable d volume := huv_int.sub hre_int
      have hd_zero : ∫ x : ℝ, d x = 0 := by
        dsimp only [d]
        rw [integral_sub huv_int hre_int]
        change Iabs - Ire = 0
        linarith
      have hae : d =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hd_nn hd_int).mp hd_zero
      have ht := continuous_eq_zero_of_ae_zero_hw hd_cont hae t
      dsimp only [d] at ht
      linarith
    · refine ⟨-1, by norm_num, fun t ↦ ?_⟩
      let d : ℝ → ℝ := fun x ↦ ‖u x‖ * ‖v x‖ + (u x * starRingEnd ℂ (v x)).re
      have hd_nn : ∀ x : ℝ, 0 ≤ d x := fun x ↦ by
        dsimp only [d]
        have h1 : -(‖u x‖ * ‖v x‖) ≤ (u x * starRingEnd ℂ (v x)).re := by
          have h2 : |(u x * starRingEnd ℂ (v x)).re| ≤ ‖u x‖ * ‖v x‖ := by
            refine (Complex.abs_re_le_norm _).trans_eq ?_
            rw [norm_mul, Complex.norm_conj]
          exact (abs_le.mp h2).1
        linarith
      have hd_cont : Continuous d :=
        (hu_cont.norm.mul hv_cont.norm).add
          (Complex.reCLM.continuous.comp (hu_cont.mul (continuous_star.comp hv_cont)))
      have hd_int : Integrable d volume := huv_int.add hre_int
      have hd_zero : ∫ x : ℝ, d x = 0 := by
        dsimp only [d]
        rw [integral_add huv_int hre_int]
        change Iabs + Ire = 0
        linarith
      have hae : d =ᵐ[volume] 0 := (integral_eq_zero_iff_of_nonneg hd_nn hd_int).mp hd_zero
      have ht := continuous_eq_zero_of_ae_zero_hw hd_cont hae t
      dsimp only [d] at ht
      linarith
  · rintro ⟨s, hs, hpt⟩
    have hs2 : s ^ 2 = 1 := by
      rw [← sq_abs, hs, one_pow]
    have hint : ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re = s * ∫ t : ℝ, ‖u t‖ * ‖v t‖ := by
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall hpt)
    rw [hint, mul_pow, hs2, one_mul]

private lemma gram_three_vec_eq_iff_hw {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U V H : E) (hH : ‖H‖ = 1) (hUV_nn : 0 ≤ ⟪U, V⟫_ℝ) (hUH : 0 ≤ ⟪U, H⟫_ℝ)
    (hVH : 0 ≤ ⟪V, H⟫_ℝ) :
    ⟪U, V⟫_ℝ ^ 2 + (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 = ‖U‖ ^ 2 * ‖V‖ ^ 2 ↔
      (U = 0 ∨ ∃ c : ℝ, 0 ≤ c ∧ V = c • U) ∨
        ((∃ α β : ℝ, H = α • U + β • V) ∧ (⟪U, H⟫_ℝ = 0 ∨ ⟪V, H⟫_ℝ = 0)) := by
  set Δ : ℝ := ‖U‖ ^ 2 * ‖V‖ ^ 2 - ⟪U, V⟫_ℝ ^ 2
  set A : ℝ := ‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ
  have hcs : |⟪U, V⟫_ℝ| ≤ ‖U‖ * ‖V‖ := abs_real_inner_le_norm U V
  have hUV_le : ⟪U, V⟫_ℝ ≤ ‖U‖ * ‖V‖ := le_trans (le_abs_self _) hcs
  have hΔ_nn : 0 ≤ Δ := by
    dsimp only [Δ]
    nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V), abs_nonneg ⟪U, V⟫_ℝ,
      sq_abs ⟪U, V⟫_ℝ]
  constructor
  · intro heq
    have hA_sq : A ^ 2 = Δ := by
      dsimp only [Δ, A]
      linarith
    rcases eq_or_lt_of_le hΔ_nn with hΔ0 | hΔ_pos
    · left
      have hUV_eq : ⟪U, V⟫_ℝ = ‖U‖ * ‖V‖ := by
        have hsq : ⟪U, V⟫_ℝ ^ 2 = (‖U‖ * ‖V‖) ^ 2 := by
          dsimp only [Δ] at hΔ0
          linarith
        nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)]
      rcases eq_or_lt_of_le (norm_nonneg U) with hU0 | hU_pos
      · exact Or.inl (norm_eq_zero.mp hU0.symm)
      · refine Or.inr ⟨‖V‖ / ‖U‖, div_nonneg (norm_nonneg V) hU_pos.le, ?_⟩
        have hVU_eq : ⟪V, U⟫_ℝ = ‖U‖ * ‖V‖ := (real_inner_comm U V).trans hUV_eq
        have hcol : ‖V - (‖V‖ / ‖U‖) • U‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq]
          simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
            real_inner_self_eq_norm_sq, hUV_eq, hVU_eq, conj_trivial]
          field_simp [hU_pos.ne']
          ring
        rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hcol
        exact hcol
    · right
      set α : ℝ := (‖V‖ ^ 2 * ⟪U, H⟫_ℝ - ⟪U, V⟫_ℝ * ⟪V, H⟫_ℝ) / Δ
      set β : ℝ := (‖U‖ ^ 2 * ⟪V, H⟫_ℝ - ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ) / Δ
      have hnorm_sq : 0 ≤ ‖H - α • U - β • V‖ ^ 2 := sq_nonneg _
      have hexpand : ‖H - α • U - β • V‖ ^ 2 =
          ‖H‖ ^ 2 - 2 * α * ⟪U, H⟫_ℝ - 2 * β * ⟪V, H⟫_ℝ +
            α ^ 2 * ‖U‖ ^ 2 + 2 * α * β * ⟪U, V⟫_ℝ + β ^ 2 * ‖V‖ ^ 2 := by
        simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, real_inner_comm H U, real_inner_comm H V, real_inner_comm V U,
          conj_trivial]
        ring
      have hid : Δ * ‖H - α • U - β • V‖ ^ 2 =
          Δ - (‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
            2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2) := by
        rw [hexpand, hH, one_pow]
        dsimp only [α, β]
        field_simp [hΔ_pos.ne']
        ring
      have hsplit : ‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2 -
          2 * ⟪U, V⟫_ℝ * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ + ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2 =
          A ^ 2 + 2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ := by
        dsimp only [A]
        ring
      have hsum0 : Δ * ‖H - α • U - β • V‖ ^ 2 +
          2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ = 0 := by
        linarith
      have h1_nn : 0 ≤ Δ * ‖H - α • U - β • V‖ ^ 2 := mul_nonneg hΔ_nn hnorm_sq
      have hUV_strict : 0 < ‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ := by
        have hsq_lt : ⟪U, V⟫_ℝ ^ 2 < (‖U‖ * ‖V‖) ^ 2 := by
          dsimp only [Δ] at hΔ_pos
          linarith [mul_pow ‖U‖ ‖V‖ 2]
        have hlt : ⟪U, V⟫_ℝ < ‖U‖ * ‖V‖ := by
          nlinarith [mul_nonneg (norm_nonneg U) (norm_nonneg V)]
        linarith
      have h2_nn : 0 ≤ 2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ := by positivity
      have h1_0 : Δ * ‖H - α • U - β • V‖ ^ 2 = 0 := by linarith
      have h2_0 : 2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) * ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ = 0 := by linarith
      have hH_eq : H = α • U + β • V := by
        have h0 := (mul_eq_zero.mp h1_0).resolve_left hΔ_pos.ne'
        rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h0
        rw [← h0]
        abel
      have h_orth : ⟪U, H⟫_ℝ = 0 ∨ ⟪V, H⟫_ℝ = 0 := by
        have hprod0 : ⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ = 0 := by
          have hc_pos : 0 < 2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ) := by positivity
          have h2_0' : (2 * (‖U‖ * ‖V‖ - ⟪U, V⟫_ℝ)) * (⟪U, H⟫_ℝ * ⟪V, H⟫_ℝ) = 0 := by linarith
          exact (mul_eq_zero.mp h2_0').resolve_left hc_pos.ne'
        exact mul_eq_zero.mp hprod0
      exact ⟨⟨α, β, hH_eq⟩, h_orth⟩
  · rintro ((rfl | ⟨c, hc, rfl⟩) | ⟨⟨α, β, hH_eq⟩, h_orth⟩)
    · dsimp only [A]
      simp
    · have hc_norm : ‖c • U‖ = c * ‖U‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      dsimp only [A]
      rw [inner_smul_right, inner_smul_left, conj_trivial, real_inner_self_eq_norm_sq, hc_norm]
      ring
    · have hH_norm : α * ⟪U, H⟫_ℝ + β * ⟪V, H⟫_ℝ = 1 := by
        have h1 : ⟪H, H⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hH, one_pow]
        nth_rw 2 [hH_eq] at h1
        simpa only [inner_add_right, inner_smul_right, conj_trivial, real_inner_comm H U,
          real_inner_comm H V] using h1
      have hUH_rel : ⟪U, H⟫_ℝ = α * ‖U‖ ^ 2 + β * ⟪U, V⟫_ℝ := by
        nth_rw 1 [hH_eq]
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
      have hVH_rel : ⟪V, H⟫_ℝ = α * ⟪U, V⟫_ℝ + β * ‖V‖ ^ 2 := by
        nth_rw 1 [hH_eq]
        simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
          real_inner_comm V U]
      rcases h_orth with hUH0 | hVH0
      · rw [hUH0] at hH_norm hUH_rel
        have h1 : β * ⟪V, H⟫_ℝ = 1 := by linarith
        have hαU : α * ‖U‖ ^ 2 = -(β * ⟪U, V⟫_ℝ) := by linarith
        have hU2_VH : ‖U‖ ^ 2 * ⟪V, H⟫_ℝ = β * Δ := by
          calc ‖U‖ ^ 2 * ⟪V, H⟫_ℝ
              = ‖U‖ ^ 2 * (α * ⟪U, V⟫_ℝ + β * ‖V‖ ^ 2) := by rw [hVH_rel]
            _ = (α * ‖U‖ ^ 2) * ⟪U, V⟫_ℝ + β * (‖U‖ ^ 2 * ‖V‖ ^ 2) := by ring
            _ = -(β * ⟪U, V⟫_ℝ) * ⟪U, V⟫_ℝ + β * (‖U‖ ^ 2 * ‖V‖ ^ 2) := by rw [hαU]
            _ = β * Δ := by dsimp only [Δ]; ring
        have hAsq : (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 = Δ := by
          rw [hUH0, mul_zero, sub_zero, mul_pow]
          calc ‖U‖ ^ 2 * ⟪V, H⟫_ℝ ^ 2
              = (‖U‖ ^ 2 * ⟪V, H⟫_ℝ) * ⟪V, H⟫_ℝ := by ring
            _ = (β * Δ) * ⟪V, H⟫_ℝ := by rw [hU2_VH]
            _ = (β * ⟪V, H⟫_ℝ) * Δ := by ring
            _ = Δ := by rw [h1, one_mul]
        dsimp only [Δ] at hAsq
        linarith
      · rw [hVH0] at hH_norm hVH_rel
        have h1 : α * ⟪U, H⟫_ℝ = 1 := by linarith
        have hβV : β * ‖V‖ ^ 2 = -(α * ⟪U, V⟫_ℝ) := by linarith
        have hV2_UH : ‖V‖ ^ 2 * ⟪U, H⟫_ℝ = α * Δ := by
          calc ‖V‖ ^ 2 * ⟪U, H⟫_ℝ
              = ‖V‖ ^ 2 * (α * ‖U‖ ^ 2 + β * ⟪U, V⟫_ℝ) := by rw [hUH_rel]
            _ = α * (‖U‖ ^ 2 * ‖V‖ ^ 2) + (β * ‖V‖ ^ 2) * ⟪U, V⟫_ℝ := by ring
            _ = α * (‖U‖ ^ 2 * ‖V‖ ^ 2) + (-(α * ⟪U, V⟫_ℝ)) * ⟪U, V⟫_ℝ := by rw [hβV]
            _ = α * Δ := by dsimp only [Δ]; ring
        have hAsq : (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 = Δ := by
          rw [hVH0, mul_zero, zero_sub, neg_sq, mul_pow]
          calc ‖V‖ ^ 2 * ⟪U, H⟫_ℝ ^ 2
              = (‖V‖ ^ 2 * ⟪U, H⟫_ℝ) * ⟪U, H⟫_ℝ := by ring
            _ = (α * Δ) * ⟪U, H⟫_ℝ := by rw [hV2_UH]
            _ = (α * ⟪U, H⟫_ℝ) * Δ := by ring
            _ = Δ := by rw [h1, one_mul]
        dsimp only [Δ] at hAsq
        linarith

private lemma lp_norm_sq_real_hw (g : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ t : ℝ, (g t) ^ 2 := by
  have hre : ‖g‖ ^ 2 = ⟪g, g⟫_ℝ := (real_inner_self_eq_norm_sq g).symm
  rw [hre, L2.inner_def]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private lemma re_integral_sq_add_shwAuxShift_sq_eq_iff {u v h : ℝ → ℂ}
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hh : MemLp h 2 volume)
    (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + shwAuxShift u v h ^ 2 =
        (∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ ^ 2) ↔
      (∃ s : ℝ, |s| = 1 ∧ ∀ t : ℝ, (u t * starRingEnd ℂ (v t)).re = s * (‖u t‖ * ‖v t‖)) ∧
        (((∀ t : ℝ, u t = 0) ∨ ∃ c : ℝ, ∀ t : ℝ, v t = (c : ℂ) * u t) ∨
          ((∃ α β : ℝ, (fun t : ℝ ↦ ‖h t‖) =ᵐ[volume] fun t ↦ α * ‖u t‖ + β * ‖v t‖) ∧
            (∫ t : ℝ, ‖u t‖ * ‖h t‖ = 0 ∨ ∫ t : ℝ, ‖v t‖ * ‖h t‖ = 0))) := by
  have huR : MemLp (fun t : ℝ ↦ ‖u t‖) 2 volume := hu.norm
  have hvR : MemLp (fun t : ℝ ↦ ‖v t‖) 2 volume := hv.norm
  have hhR : MemLp (fun t : ℝ ↦ ‖h t‖) 2 volume := hh.norm
  let U : Lp ℝ 2 (volume : Measure ℝ) := huR.toLp (fun t ↦ ‖u t‖)
  let V : Lp ℝ 2 (volume : Measure ℝ) := hvR.toLp (fun t ↦ ‖v t‖)
  let H : Lp ℝ 2 (volume : Measure ℝ) := hhR.toLp (fun t ↦ ‖h t‖)
  have hU_sq : ‖U‖ ^ 2 = ∫ t : ℝ, ‖u t‖ ^ 2 := by
    rw [lp_norm_sq_real_hw]
    exact integral_congr_ae (huR.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hV_sq : ‖V‖ ^ 2 = ∫ t : ℝ, ‖v t‖ ^ 2 := by
    rw [lp_norm_sq_real_hw]
    exact integral_congr_ae (hvR.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht])
  have hH_norm : ‖H‖ = 1 := by
    have hH_sq : ‖H‖ ^ 2 = 1 := by
      rw [lp_norm_sq_real_hw]
      have hint : (fun t : ℝ ↦ (H t) ^ 2) =ᵐ[volume] fun t : ℝ ↦ ‖h t‖ ^ 2 :=
        hhR.coeFn_toLp.mono fun t ht ↦ by dsimp only; rw [ht]
      rw [integral_congr_ae hint, hh_unit]
    nlinarith [norm_nonneg H]
  have hUV_eq : ⟪U, V⟫_ℝ = ∫ t : ℝ, ‖u t‖ * ‖v t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [huR.coeFn_toLp, hvR.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hUH_eq : ⟪U, H⟫_ℝ = ∫ t : ℝ, ‖u t‖ * ‖h t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [huR.coeFn_toLp, hhR.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hVH_eq : ⟪V, H⟫_ℝ = ∫ t : ℝ, ‖v t‖ * ‖h t‖ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hvR.coeFn_toLp, hhR.coeFn_toLp] with t ht1 ht2
    rw [ht1, ht2, RCLike.inner_apply, conj_trivial, mul_comm]
  have hUV_nn : 0 ≤ ⟪U, V⟫_ℝ := by
    rw [hUV_eq]; exact integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hUH_nn : 0 ≤ ⟪U, H⟫_ℝ := by
    rw [hUH_eq]; exact integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hVH_nn : 0 ≤ ⟪V, H⟫_ℝ := by
    rw [hVH_eq]; exact integral_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hU_norm : ‖U‖ = Real.sqrt (∫ t : ℝ, ‖u t‖ ^ 2) := by
    rw [← hU_sq, Real.sqrt_sq (norm_nonneg U)]
  have hV_norm : ‖V‖ = Real.sqrt (∫ t : ℝ, ‖v t‖ ^ 2) := by
    rw [← hV_sq, Real.sqrt_sq (norm_nonneg V)]
  have hshift_eq : shwAuxShift u v h = ‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ := by
    rw [shwAuxShift_def, hU_norm, hV_norm, hVH_eq, hUH_eq]
  have hgram := gram_three_vec_nonneg_bound U V H hH_norm hUV_nn hUH_nn hVH_nn
  have hgram_iff := gram_three_vec_eq_iff_hw U V H hH_norm hUV_nn hUH_nn hVH_nn
  have hphase_iff := phase_align_eq_iff_hw hu_cont hv_cont hu hv
  have hint_prod : Integrable (fun t : ℝ ↦ ‖u t * starRingEnd ℂ (v t)‖) volume := by
    refine (huR.integrable_mul hvR).congr (.of_forall fun t ↦ ?_)
    dsimp only [Pi.mul_apply]; rw [norm_mul, Complex.norm_conj]
  have hint_c : Integrable (fun t : ℝ ↦ u t * starRingEnd ℂ (v t)) volume :=
    hint_prod.mono'
      (hu.aestronglyMeasurable.mul (continuous_star.comp_aestronglyMeasurable
        hv.aestronglyMeasurable))
      (.of_forall fun _ ↦ le_rfl)
  have hre_le : (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 ≤ ⟪U, V⟫_ℝ ^ 2 := by
    have h1 : |∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re| ≤ ⟪U, V⟫_ℝ := by
      rw [hUV_eq]
      have hre_int := integral_re hint_c
      simp only [RCLike.re_to_complex] at hre_int
      rw [hre_int]
      refine (Complex.abs_re_le_norm _).trans ((norm_integral_le_integral_norm _).trans_eq ?_)
      exact integral_congr_ae (.of_forall fun t ↦ by
        dsimp only; rw [norm_mul, Complex.norm_conj])
    rw [← sq_abs (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hlin_iff :
      (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + shwAuxShift u v h ^ 2 =
          (∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ ^ 2) ↔
        (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 = (∫ t : ℝ, ‖u t‖ * ‖v t‖) ^ 2 ∧
          ⟪U, V⟫_ℝ ^ 2 + (‖U‖ * ⟪V, H⟫_ℝ - ‖V‖ * ⟪U, H⟫_ℝ) ^ 2 = ‖U‖ ^ 2 * ‖V‖ ^ 2 := by
    rw [hshift_eq, ← hU_sq, ← hV_sq, ← hUV_eq]
    constructor
    · intro heq
      have h1 : (∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 = ⟪U, V⟫_ℝ ^ 2 := by linarith
      exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h2⟩
      linarith
  rw [hlin_iff, hphase_iff, hgram_iff]
  constructor
  · rintro ⟨⟨s, hs, hpt⟩, (hU0 | ⟨c, hc, hVc⟩) | ⟨⟨α, β, hH_eq⟩, h_orth⟩⟩
    · refine ⟨⟨s, hs, hpt⟩, Or.inl (Or.inl fun t ↦ ?_)⟩
      have hae : (fun x : ℝ ↦ ‖u x‖) =ᵐ[volume] 0 := by
        have h0 : ⇑U =ᵐ[volume] (0 : ℝ → ℝ) := by
          rw [hU0]; exact Lp.coeFn_zero ℝ 2 volume
        filter_upwards [huR.coeFn_toLp, h0] with x hx1 hx2
        dsimp only [U] at hx2
        rw [← hx1, hx2, Pi.zero_apply]
      exact norm_eq_zero.mp (continuous_eq_zero_of_ae_zero_hw hu_cont.norm hae t)
    · refine ⟨⟨s, hs, hpt⟩, Or.inl (Or.inr ⟨s * c, fun t ↦ ?_⟩)⟩
      have hae : (fun x : ℝ ↦ ‖v x‖ - c * ‖u x‖) =ᵐ[volume] 0 := by
        filter_upwards [hvR.coeFn_toLp, huR.coeFn_toLp, Lp.coeFn_smul c U] with x hvx hux hsm
        have heqx : V x = (c • U) x := by rw [hVc]
        dsimp only [U, V] at hvx hux hsm heqx
        rw [hsm, Pi.smul_apply, smul_eq_mul, hux, hvx] at heqx
        dsimp only [Pi.zero_apply]
        linarith
      have hpt_norm : ‖v t‖ = c * ‖u t‖ := by
        have h0 := continuous_eq_zero_of_ae_zero_hw
          (hv_cont.norm.sub (continuous_const.mul hu_cont.norm)) hae t
        dsimp only [Pi.sub_apply, Pi.mul_apply] at h0
        linarith
      have hsq0 : ‖v t - ((s * c : ℝ) : ℂ) * u t‖ ^ 2 = 0 := by
        have hsub : ‖v t - ((s * c : ℝ) : ℂ) * u t‖ ^ 2 =
            ‖v t‖ ^ 2 - 2 * (s * c) * (u t * starRingEnd ℂ (v t)).re +
              (s * c) ^ 2 * ‖u t‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq]
          simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
            Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero,
            Complex.conj_re, Complex.conj_im]
          ring
        have hs2 : s ^ 2 = 1 := by rw [← sq_abs, hs, one_pow]
        rw [hsub, hpt t, hpt_norm]
        ring_nf
        rw [hs2]
        ring
      rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hsq0
      exact hsq0
    · refine ⟨⟨s, hs, hpt⟩, Or.inr ⟨⟨α, β, ?_⟩, ?_⟩⟩
      · filter_upwards [hhR.coeFn_toLp, huR.coeFn_toLp, hvR.coeFn_toLp,
          Lp.coeFn_add (α • U) (β • V), Lp.coeFn_smul α U, Lp.coeFn_smul β V] with
          t hht hut hvt hadd hsa hsb
        have hEq : H t = (α • U + β • V) t := by rw [hH_eq]
        dsimp only [U, V, H] at hht hut hvt hadd hsa hsb hEq
        rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          hht, hut, hvt] at hEq
        exact hEq
      · simpa only [hUH_eq, hVH_eq] using h_orth
  · rintro ⟨⟨s, hs, hpt⟩, (hu0 | ⟨c, hv_eq⟩) | ⟨⟨α, β, hae⟩, h_orth⟩⟩
    · refine ⟨⟨s, hs, hpt⟩, Or.inl (Or.inl ?_)⟩
      ext
      filter_upwards [huR.coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with t ht1 ht2
      rw [ht1, hu0 t, norm_zero, ht2, Pi.zero_apply]
    · refine ⟨⟨s, hs, hpt⟩, Or.inl (Or.inr ⟨|c|, abs_nonneg c, ?_⟩)⟩
      ext
      filter_upwards [hvR.coeFn_toLp, huR.coeFn_toLp, Lp.coeFn_smul |c| U] with t hvt hut hsm
      dsimp only [U, V] at hvt hut hsm
      rw [hsm, Pi.smul_apply, smul_eq_mul, hvt, hut, hv_eq t, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
    · refine ⟨⟨s, hs, hpt⟩, Or.inr ⟨⟨α, β, ?_⟩, ?_⟩⟩
      · ext
        filter_upwards [hhR.coeFn_toLp, huR.coeFn_toLp, hvR.coeFn_toLp,
          Lp.coeFn_add (α • U) (β • V), Lp.coeFn_smul α U, Lp.coeFn_smul β V, hae] with
          t hht hut hvt hadd hsa hsb haet
        dsimp only [U, V, H] at hht hut hvt hadd hsa hsb
        rw [hadd, Pi.add_apply, hsa, hsb, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          hht, hut, hvt, haet]
      · simpa only [hUH_eq, hVH_eq] using h_orth

private lemma rpow_uncertainty_eq_iff_hw {b B Mt Mξ : ℝ} {p : ℕ} (hp : 1 ≤ p) (hB : 0 ≤ B)
    (hMt : 0 ≤ Mt) (hMξ : 0 ≤ Mξ) :
    (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * B ^ (1 / (p : ℝ)) =
        Mt ^ (1 / (2 * (p : ℝ))) * Mξ ^ (1 / (2 * (p : ℝ))) ↔
      ((|b| ^ p / 2) * B) ^ 2 = Mt * Mξ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h2p_ne : 2 * p ≠ 0 := by positivity
  have hL_nn : 0 ≤ (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * B ^ (1 / (p : ℝ)) := by positivity
  have hR_nn : 0 ≤ Mt ^ (1 / (2 * (p : ℝ))) * Mξ ^ (1 / (2 * (p : ℝ))) := by positivity
  rw [← pow_left_inj₀ hL_nn hR_nn h2p_ne]
  have hL_pow :
      ((|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * B ^ (1 / (p : ℝ))) ^ (2 * p) =
        ((|b| ^ p / 2) * B) ^ 2 := by
    rw [mul_comm 2 p, pow_mul, mul_pow, div_pow,
      ← Real.rpow_natCast ((2 : ℝ) ^ (1 / (p : ℝ))) p, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (B ^ (1 / (p : ℝ))) p, ← Real.rpow_mul hB,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one]
  have hR_pow :
      (Mt ^ (1 / (2 * (p : ℝ))) * Mξ ^ (1 / (2 * (p : ℝ)))) ^ (2 * p) = Mt * Mξ := by
    rw [mul_pow, ← Real.rpow_natCast (Mt ^ (1 / (2 * (p : ℝ)))) (2 * p), ← Real.rpow_mul hMt,
      ← Real.rpow_natCast (Mξ ^ (1 / (2 * (p : ℝ)))) (2 * p), ← Real.rpow_mul hMξ,
      Nat.cast_mul, Nat.cast_ofNat, one_div_mul_cancel (by positivity : (2 : ℝ) * p ≠ 0),
      Real.rpow_one, Real.rpow_one]
  rw [hL_pow, hR_pow]

private lemma schwartz_derivCLM_iterate_apply (m : ℕ) (φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ((SchwartzMap.derivCLM ℝ ℂ)^[m] φ) x = iteratedDeriv m (φ : ℝ → ℂ) x := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih (SchwartzMap.derivCLM ℝ ℂ φ), iteratedDeriv_succ']
    rfl

private lemma olct_shw_2p_eq_iff_aux {b : ℝ} (hb : b ≠ 0) {p : ℕ} (hp : 1 ≤ p)
    {E Mt Mξ : ℝ} (hMt : 0 ≤ Mt) (hMξ : 0 ≤ Mξ) {u v h : ℝ → ℂ}
    (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1)
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_mem : MemLp u 2 volume) (hv_mem : MemLp v 2 volume)
    (hE_eq : E = 2 * ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re)
    (hu_sq : (∫ t : ℝ, ‖u t‖ ^ 2) = Mt)
    (hv_sq : b ^ (2 * p) * (∫ t : ℝ, ‖v t‖ ^ 2) = Mξ) :
    (|b| / (2 : ℝ) ^ (1 / (p : ℝ))) * (shwLowerBoundNorm E (shwAuxShift u v h)) ^ (1 / (p : ℝ)) =
        Mt ^ (1 / (2 * (p : ℝ))) * Mξ ^ (1 / (2 * (p : ℝ))) ↔
      (∃ s : ℝ, |s| = 1 ∧ ∀ t : ℝ, (u t * starRingEnd ℂ (v t)).re = s * (‖u t‖ * ‖v t‖)) ∧
        (((∀ t : ℝ, u t = 0) ∨ ∃ c : ℝ, ∀ t : ℝ, v t = (c : ℂ) * u t) ∨
          ((∃ α β : ℝ, (fun t : ℝ ↦ ‖h t‖) =ᵐ[volume] fun t ↦ α * ‖u t‖ + β * ‖v t‖) ∧
            (∫ t : ℝ, ‖u t‖ * ‖h t‖ = 0 ∨ ∫ t : ℝ, ‖v t‖ * ‖h t‖ = 0))) := by
  have hB : 0 ≤ shwLowerBoundNorm E (shwAuxShift u v h) := by
    rw [shwLowerBoundNorm_def]; exact Real.sqrt_nonneg _
  rw [rpow_uncertainty_eq_iff_hw hp hB hMt hMξ]
  have hb_pow : (|b| ^ p) ^ 2 = b ^ (2 * p) := by
    rw [← pow_mul, mul_comm p 2, pow_mul, sq_abs, ← pow_mul]
  have hLHS_eq :
      ((|b| ^ p / 2) * shwLowerBoundNorm E (shwAuxShift u v h)) ^ 2 =
        b ^ (2 * p) * ((∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re) ^ 2 + shwAuxShift u v h ^ 2) := by
    rw [mul_pow, div_pow, hb_pow, shwLowerBoundNorm_def, Real.sq_sqrt (by positivity), hE_eq]
    ring
  have hRHS_eq : Mt * Mξ = b ^ (2 * p) * ((∫ t : ℝ, ‖u t‖ ^ 2) * (∫ t : ℝ, ‖v t‖ ^ 2)) := by
    rw [← hu_sq, ← hv_sq]
    ring
  rw [hLHS_eq, hRHS_eq, mul_right_inj' (pow_ne_zero (2 * p) hb)]
  exact re_integral_sq_add_shwAuxShift_sq_eq_iff hu_cont hv_cont hu_mem hv_mem hh hh_unit

/-- **Theorem 3.4 (exact `↔` equality characterization, general $C^p$ form)**
(`\label{thm3.4}`, `\eqref{31}`): equality holds in `olct_shw_2p` if and only if
`u` and `v` have pointwise real-aligned phases
`(u t * starRingEnd ℂ (v t)).re = s * (‖u t‖ * ‖v t‖)` ($|s| = 1$) and either `u = 0`, `v` is a
constant real multiple of `u`, or `t ↦ ‖h t‖` agrees a.e. with `α * ‖u t‖ + β * ‖v t‖` while
`∫ ‖u t‖ * ‖h t‖ = 0 ∨ ∫ ‖v t‖ * ‖h t‖ = 0`. -/
theorem olct_shw_2p_eq_iff {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : ContDiff ℝ p ω) (tₘ ξₘ : ℝ) {f : ℝ → ℂ} (hf₁ : Integrable f volume)
    (hwt_int : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖f t‖ ^ 2) volume)
    (hg_cd : ContDiff ℝ p (olctChirp M f))
    (hg_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k (olctChirp M f)) 2 volume)
    (hg_ibp_int : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      weightedPower ω p tₘ t *
        iteratedDeriv (p - 2 * l) (fun s : ℝ ↦
          ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t)
      volume)
    (hg_bdry : ∀ l ≤ p / 2, ∀ r < p - 2 * l,
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atTop (𝓝 0) ∧
      Tendsto (fun t : ℝ ↦
        iteratedDeriv r (weightedPower ω p tₘ) t *
          iteratedDeriv (p - 2 * l - 1 - r) (fun s : ℝ ↦
            ‖iteratedDeriv l (olctModChirp M τ ξₘ f) s‖ ^ 2) t) atBot (𝓝 0))
    (hdiag : ∀ q ≤ p / 2, ∀ n ≤ q, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        ‖iteratedDeriv n (olctChirp M f) t‖ ^ 2) volume)
    (hcross : ∀ q ≤ p / 2, ∀ i ≤ q, ∀ z ∈ Finset.Ioo i (q + 1), Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * q) (weightedPower ω p tₘ) t *
        (((-1 : ℂ) ^ ((q : ℂ) - ((i : ℂ) + (z : ℂ)) / 2) *
          iteratedDeriv i (olctChirp M f) t *
          starRingEnd ℂ (iteratedDeriv z (olctChirp M f) t)).re)) volume)
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let u : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t
    let v : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t
    let A : ℝ := shwAuxShift u v h
    ((|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ)) =
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ)))) ↔
      (∃ s : ℝ, |s| = 1 ∧ ∀ t : ℝ, (u t * starRingEnd ℂ (v t)).re = s * (‖u t‖ * ‖v t‖)) ∧
        (((∀ t : ℝ, u t = 0) ∨ ∃ c : ℝ, ∀ t : ℝ, v t = (c : ℂ) * u t) ∨
          ((∃ α β : ℝ, (fun t : ℝ ↦ ‖h t‖) =ᵐ[volume] fun t ↦ α * ‖u t‖ + β * ‖v t‖) ∧
            (∫ t : ℝ, ‖u t‖ * ‖h t‖ = 0 ∨ ∫ t : ℝ, ‖v t‖ * ‖h t‖ = 0))) := by
  intro u v A
  let g : ℝ → ℂ := olctChirp M f
  have hwp_eq : (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) = weightedPower ω p tₘ :=
    funext fun s ↦ by rw [weightedPower_def, mul_comm]
  have hmod_fun : olctModChirp M τ ξₘ f = fun s : ℝ ↦
      Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) * g s :=
    funext fun s ↦ olctModChirp_eq_fourierMod M τ ξₘ f s
  have hmod_cd : ContDiff ℝ p (olctModChirp M τ ξₘ f) := by
    rw [hmod_fun]
    exact contDiff_modulate_real (2 * Real.pi * olctShiftFreq M τ ξₘ) hg_cd
  have hmod_memLp : ∀ k ≤ p, MemLp (iteratedDeriv k (olctModChirp M τ ξₘ f)) 2 volume := by
    intro k hk
    rw [hmod_fun]
    exact memLp_iteratedDeriv_modulate_real (2 * Real.pi * olctShiftFreq M τ ξₘ) hg_cd
      hg_memLp k hk
  have hwt_g : Integrable (fun t : ℝ ↦ ω t ^ 2 * (t - tₘ) ^ (2 * p) * ‖g t‖ ^ 2) volume :=
    hwt_int.congr (Eventually.of_forall fun t ↦ by dsimp only [g]; rw [norm_sq_olctChirp])
  have h_rhs_g : ∀ l ≤ p / 2, Integrable (fun t : ℝ ↦
      iteratedDeriv (p - 2 * l) (fun s : ℝ ↦ ω s * (s - tₘ) ^ p) t *
        ‖iteratedDeriv l (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) * g s)
          t‖ ^ 2) volume :=
    fun _ hlp ↦ integrable_weighted_deriv_norm_sq_modulate hlp tₘ (olctShiftFreq M τ ξₘ)
      hg_cd hdiag hcross
  have hibp := MeasureTheory.weightedHpwFunctional_eq_two_mul_re_integral hp hω tₘ
    (olctShiftFreq M τ ξₘ) hg_cd hwt_g hg_memLp h_rhs_g
    (by simpa only [← hwp_eq, hmod_fun] using hg_ibp_int)
    (by simpa only [← hwp_eq, hmod_fun] using hg_bdry)
  rw [← hmod_fun] at hibp
  have hu_cont : Continuous u :=
    (Complex.ofRealCLM.continuous.comp
      (hω.continuous.mul ((continuous_id.sub continuous_const).pow p))).mul hmod_cd.continuous
  have hv_cont : Continuous v := hmod_cd.continuous_iteratedDeriv p le_rfl
  have hu_mem : MemLp u 2 volume := by
    refine (memLp_two_iff_integrable_sq_norm hu_cont.aestronglyMeasurable).mpr ?_
    refine hwt_int.congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul,
      mul_comm p 2, norm_sq_olctModChirp]
  have hv_mem : MemLp v 2 volume := hmod_memLp p le_rfl
  have hint_uv : Integrable (fun t : ℝ ↦ u t * starRingEnd ℂ (v t)) volume := by
    refine (hu_mem.norm.integrable_mul hv_mem.norm).mono'
      (hu_mem.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    rfl
  have hE_eq : lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) g =
      2 * ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re := by
    have hre_uv := integral_re hint_uv
    simp only [RCLike.re_to_complex] at hre_uv
    rw [lagrangeHpwSeries_eq_weightedHpwFunctional ω p tₘ (olctShiftFreq M τ ξₘ) hg_cd hdiag
      hcross, hibp, hre_uv]
    refine congrArg (2 * ·) (congrArg Complex.re (integral_congr_ae (.of_forall fun t ↦ ?_)))
    dsimp only [u, v, g]
    rw [← olctModChirp_eq_fourierMod]
    push_cast
    ring
  have hu_sq : (∫ t : ℝ, ‖u t‖ ^ 2) = weightedMoment2p ω p tₘ f := by
    rw [weightedMoment2p_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul,
      mul_comm p 2, norm_sq_olctModChirp]
  have hv_sq : (M 0 1) ^ (2 * p) * (∫ t : ℝ, ‖v t‖ ^ 2) =
      momentP (2 * p) ξₘ (olct M τ η f) := by
    rw [← moment2p_eq_momentP, olct_ppr_identity hb τ η ξₘ p hf₁ hmod_cd hmod_memLp]
  exact olct_shw_2p_eq_iff_aux hb hp (weightedMoment2p_nonneg_hw ω p tₘ f)
    (momentP_nonneg_hw (2 * p) ξₘ (olct M τ η f)) hh hh_unit hu_cont hv_cont hu_mem hv_mem
    hE_eq hu_sq hv_sq

/-- **Theorem 3.4 (exact `↔` equality characterization, Schwartz-space form)**
(`\label{thm3.4}`, `\eqref{31}`). -/
theorem olct_schwartz_shw_2p_eq_iff {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ) {p : ℕ} (hp : 1 ≤ p)
    {ω : ℝ → ℝ} (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ) (f : 𝓢(ℝ, ℂ))
    {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1) :
    let u : ℝ → ℂ := fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t
    let v : ℝ → ℂ := fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t
    let A : ℝ := shwAuxShift u v h
    ((|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^ (1 / (p : ℝ)) =
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ)))) ↔
      (∃ s : ℝ, |s| = 1 ∧ ∀ t : ℝ, (u t * starRingEnd ℂ (v t)).re = s * (‖u t‖ * ‖v t‖)) ∧
        (((∀ t : ℝ, u t = 0) ∨ ∃ c : ℝ, ∀ t : ℝ, v t = (c : ℂ) * u t) ∨
          ((∃ α β : ℝ, (fun t : ℝ ↦ ‖h t‖) =ᵐ[volume] fun t ↦ α * ‖u t‖ + β * ‖v t‖) ∧
            (∫ t : ℝ, ‖u t‖ * ‖h t‖ = 0 ∨ ∫ t : ℝ, ‖v t‖ * ‖h t‖ = 0))) := by
  intro u v A
  let gSch : 𝓢(ℝ, ℂ) := olctChirpSchwartz M f
  have hgSch_coe : (gSch : ℝ → ℂ) = olctChirp M f := olctChirpSchwartz_coe M f
  have hmod_tg : Function.HasTemperateGrowth
      (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) *
        Complex.I)) := by
    have hlin : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ ↦ -((2 * Real.pi * olctShiftFreq M τ ξₘ : ℂ) * (s : ℂ)) * Complex.I) :=
      ((contDiff_const.mul Complex.ofRealCLM.contDiff).neg).mul contDiff_const
    have hcd : ContDiff ℝ (⊤ : ℕ∞)
        (fun s : ℝ ↦ Complex.exp
          (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I)) := by
      rw [show (fun s : ℝ ↦
            Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I)) =
          Complex.exp ∘ fun s : ℝ ↦
            -((2 * Real.pi * olctShiftFreq M τ ξₘ : ℂ) * (s : ℂ)) * Complex.I from
        funext fun s ↦ by dsimp only [Function.comp_def]; push_cast; ring]
      exact Complex.contDiff_exp.comp hlin
    refine ⟨hcd, fun m ↦ ⟨0, |2 * Real.pi * olctShiftFreq M τ ξₘ| ^ m + 1, fun x ↦ ?_⟩⟩
    have hcexp_deriv : ∀ (c : ℂ) (k : ℕ) (s : ℝ),
        iteratedDeriv k (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) s =
          c ^ k * Complex.exp (c * (s : ℂ)) := by
      intro c k
      induction k with
      | zero => intro s; simp
      | succ k ih =>
        intro s
        rw [iteratedDeriv_succ,
          show iteratedDeriv k (fun y : ℝ ↦ Complex.exp (c * (y : ℂ))) =
            fun y : ℝ ↦ c ^ k * Complex.exp (c * (y : ℂ)) from funext ih]
        have hl : HasDerivAt (fun y : ℝ ↦ c * (y : ℂ)) (c * 1) s :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_id s)).const_mul c
        rw [mul_one] at hl
        rw [(hl.cexp.const_mul (c ^ k)).deriv, pow_succ]
        ring
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      show (fun s : ℝ ↦
          Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I)) =
        fun s : ℝ ↦
          Complex.exp ((-((2 * Real.pi * olctShiftFreq M τ ξₘ : ℝ) : ℂ) * Complex.I) *
            (s : ℂ)) from funext fun s ↦ congrArg Complex.exp (by push_cast; ring),
      hcexp_deriv, norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one,
      show -((2 * Real.pi * olctShiftFreq M τ ξₘ : ℝ) : ℂ) * Complex.I * (x : ℂ) =
        (((-(2 * Real.pi * olctShiftFreq M τ ξₘ * x) : ℝ) : ℂ) * Complex.I) from by
          push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, pow_zero, mul_one]
    linarith
  let modSch : 𝓢(ℝ, ℂ) :=
    SchwartzMap.smulLeftCLM ℂ
      (fun s : ℝ ↦ Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I))
      gSch
  have hmodSch_coe : (modSch : ℝ → ℂ) = olctModChirp M τ ξₘ f := funext fun s ↦ by
    dsimp only [modSch]
    rw [SchwartzMap.smulLeftCLM_apply_apply hmod_tg, smul_eq_mul, hgSch_coe,
      olctModChirp_eq_fourierMod]
  have htu_tg : Function.HasTemperateGrowth (fun t : ℝ ↦ ω t * (t - tₘ) ^ p) :=
    hω.mul ((Function.HasTemperateGrowth.id'.sub (Function.HasTemperateGrowth.const tₘ)).pow p)
  let uSch : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ ω t * (t - tₘ) ^ p) modSch
  let vSch : 𝓢(ℝ, ℂ) := (SchwartzMap.derivCLM ℝ ℂ)^[p] modSch
  have huSch_coe : (uSch : ℝ → ℂ) = u := funext fun t ↦ by
    dsimp only [uSch, u]
    rw [SchwartzMap.smulLeftCLM_apply_apply htu_tg, hmodSch_coe, Complex.real_smul]
  have hvSch_coe : (vSch : ℝ → ℂ) = v := funext fun t ↦ by
    dsimp only [vSch, v]
    rw [schwartz_derivCLM_iterate_apply, hmodSch_coe]
  have hu_cont : Continuous u := by rw [← huSch_coe]; exact uSch.continuous
  have hv_cont : Continuous v := by rw [← hvSch_coe]; exact vSch.continuous
  have hu_mem : MemLp u 2 volume := by rw [← huSch_coe]; exact uSch.memLp 2 volume
  have hv_mem : MemLp v 2 volume := by rw [← hvSch_coe]; exact vSch.memLp 2 volume
  have hint_uv : Integrable (fun t : ℝ ↦ u t * starRingEnd ℂ (v t)) volume := by
    refine (hu_mem.norm.integrable_mul hv_mem.norm).mono'
      (hu_mem.aestronglyMeasurable.mul
        (continuous_star.comp_aestronglyMeasurable hv_mem.aestronglyMeasurable))
      (.of_forall fun t ↦ ?_)
    rw [norm_mul, Complex.norm_conj]
    rfl
  have hE_eq : lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f) =
      2 * ∫ t : ℝ, (u t * starRingEnd ℂ (v t)).re := by
    have hibp := schwartz_weightedHpwFunctional_eq_two_mul_re_integral hp hω tₘ
      (olctShiftFreq M τ ξₘ) gSch
    have hre_uv := integral_re hint_uv
    simp only [RCLike.re_to_complex] at hre_uv
    have hmod_fun : (fun s : ℝ ↦
        Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * s : ℝ) : ℂ) * Complex.I) * gSch s) =
        olctModChirp M τ ξₘ f := funext fun s ↦ by
      rw [hgSch_coe, ← olctModChirp_eq_fourierMod]
    rw [← hgSch_coe, schwartz_lagrangeHpwSeries_eq_weightedHpwFunctional hω p tₘ
      (olctShiftFreq M τ ξₘ) gSch, hibp, hmod_fun, hre_uv]
    refine congrArg (2 * ·) (congrArg Complex.re (integral_congr_ae (.of_forall fun t ↦ ?_)))
    dsimp only [u, v]
    rw [show Complex.exp (-((2 * Real.pi * olctShiftFreq M τ ξₘ * t : ℝ) : ℂ) * Complex.I) *
        gSch t = olctModChirp M τ ξₘ f t from congrFun hmod_fun t]
    push_cast
    ring
  have hu_sq : (∫ t : ℝ, ‖u t‖ ^ 2) = weightedMoment2p ω p tₘ f := by
    rw [weightedMoment2p_def]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow, ← pow_mul,
      mul_comm p 2, norm_sq_olctModChirp]
  have hv_sq : (M 0 1) ^ (2 * p) * (∫ t : ℝ, ‖v t‖ ^ 2) =
      momentP (2 * p) ξₘ (olct M τ η f) := by
    rw [← moment2p_eq_momentP, olct_schwartz_ppr_identity hb τ η ξₘ p f]
  exact olct_shw_2p_eq_iff_aux hb hp (weightedMoment2p_nonneg_hw ω p tₘ f)
    (momentP_nonneg_hw (2 * p) ξₘ (olct M τ η f)) hh hh_unit hu_cont hv_cont hu_mem hv_mem
    hE_eq hu_sq hv_sq

/-- **Theorem 3.4 (real-proportionality sufficient condition)** (`\label{thm3.4}`, `\eqref{31}`):
whenever $v(t) = c \, u(t)$ pointwise for a real scalar $c \in \mathbb{R}$, exact equality holds in
`olct_schwartz_shw_2p` for every unit-norm $h \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem olct_schwartz_shw_2p_eq_of_real_proportional {M : SL(2, ℝ)} (hb : M 0 1 ≠ 0) (τ η : ℝ)
    {p : ℕ} (hp : 1 ≤ p) {ω : ℝ → ℝ} (hω : Function.HasTemperateGrowth ω) (tₘ ξₘ : ℝ)
    (f : 𝓢(ℝ, ℂ)) {h : ℝ → ℂ} (hh : MemLp h 2 volume) (hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1)
    (c : ℝ)
    (hprop : ∀ t : ℝ,
      iteratedDeriv p (olctModChirp M τ ξₘ f) t =
        (c : ℂ) * (((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t)) :
    (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
        (shwLowerBoundNorm
          (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f))
          (shwAuxShift
            (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t)
            (fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t) h)) ^ (1 / (p : ℝ)) =
      (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
        (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) := by
  refine (olct_schwartz_shw_2p_eq_iff hb τ η hp hω tₘ ξₘ f hh hh_unit).mpr ?_
  let s : ℝ := if 0 ≤ c then 1 else -1
  have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
  have hs_mul : s * |c| = c := by
    dsimp only [s]
    split_ifs with hc
    · rw [one_mul, abs_of_nonneg hc]
    · rw [abs_of_neg (lt_of_not_ge hc)]
      ring
  refine ⟨⟨s, hs_abs, fun t ↦ ?_⟩, Or.inl (Or.inr ⟨c, hprop⟩)⟩
  dsimp only
  rw [hprop t, map_mul, Complex.conj_ofReal]
  have hmul :
      (((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t) *
          ((c : ℂ) * starRingEnd ℂ (((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t)) =
        (c : ℂ) * ((((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t) *
          starRingEnd ℂ (((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t)) := by
    ring
  rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    norm_mul (c : ℂ), Complex.norm_real, Real.norm_eq_abs]
  calc c * ‖((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t‖ ^ 2
      = (s * |c|) * ‖((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t‖ ^ 2 := by
          rw [hs_mul]
    _ = s * (‖((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t‖ *
          (|c| * ‖((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t‖)) := by ring

/-- **Non-degenerate equality witness for Theorem 3.4**: on the unit Gaussian
$f(t) = e^{-t^2} \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ with
$M = \mathrm{Matrix.SpecialLinearGroup.fourierMatrix}$, $p = 1$, $\omega = 1$,
$\tau = \eta = t_m = \xi_m = 0$, and the normalized Gaussian helper
$h(t) = (2 / \pi)^{1/4} e^{-t^2}$, we have $0 < E_{|f|^2}$ and exact equality in
`olct_schwartz_shw_2p` with $A = 0$. -/
theorem exists_olct_shw_2p_eq_witness :
    ∃ M : SL(2, ℝ), M 0 1 ≠ 0 ∧ ∃ (τ η tₘ ξₘ : ℝ) (p : ℕ), 1 ≤ p ∧
      ∃ (ω : ℝ → ℝ), Function.HasTemperateGrowth ω ∧ ∃ f : 𝓢(ℝ, ℂ),
        0 < signalEnergy f ∧
        ∃ h : ℝ → ℂ, MemLp h 2 volume ∧ (∫ t : ℝ, ‖h t‖ ^ 2 = 1) ∧
          let A : ℝ := shwAuxShift
            (fun t : ℝ ↦ ((ω t * (t - tₘ) ^ p : ℝ) : ℂ) * olctModChirp M τ ξₘ f t)
            (fun t : ℝ ↦ iteratedDeriv p (olctModChirp M τ ξₘ f) t) h
          A = 0 ∧
          (|M 0 1| / (2 : ℝ) ^ (1 / (p : ℝ))) *
              (shwLowerBoundNorm
                (lagrangeHpwSeries ω p tₘ (olctShiftFreq M τ ξₘ) (olctChirp M f)) A) ^
                  (1 / (p : ℝ)) =
            (weightedMoment2p ω p tₘ f) ^ (1 / (2 * (p : ℝ))) *
              (momentP (2 * p) ξₘ (olct M τ η f)) ^ (1 / (2 * (p : ℝ))) := by
  let M : SL(2, ℝ) := Matrix.SpecialLinearGroup.fourierMatrix
  have hb : M 0 1 ≠ 0 := by
    rw [Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one]
    exact one_ne_zero
  have ha0 : M 0 0 = 0 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_zero
  have hb1 : M 0 1 = 1 := Matrix.SpecialLinearGroup.fourierMatrix_apply_zero_one
  let f : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  let c₀ : ℝ := (2 / Real.pi) ^ (1 / 4 : ℝ)
  let h : ℝ → ℂ := fun t ↦ ((c₀ * Real.exp (-t ^ 2) : ℝ) : ℂ)
  have hf_coe : (f : ℝ → ℂ) = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) :=
    funext gaussian_one_apply
  have hE_pos : 0 < signalEnergy (f : ℝ → ℂ) := by
    rw [signalEnergy_def]
    have hpt : (fun t : ℝ ↦ ‖(f : ℝ → ℂ) t‖ ^ 2) = fun t : ℝ ↦ Real.exp (-2 * t ^ 2) := by
      ext t
      rw [hf_coe, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
        ← Real.exp_nat_mul]
      ring_nf
    rw [hpt, integral_gaussian 2]
    positivity
  have hh_norm_sq : ∀ t : ℝ, ‖h t‖ ^ 2 = c₀ ^ 2 * Real.exp (-2 * t ^ 2) := fun t ↦ by
    dsimp only [h]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    ring_nf
  have hh_mem : MemLp h 2 volume := by
    have hcont : Continuous h :=
      Complex.ofRealCLM.continuous.comp
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.pow 2).neg))
    refine (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr ?_
    exact ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)).const_mul (c₀ ^ 2)).congr
      (.of_forall fun t ↦ (hh_norm_sq t).symm)
  have hh_unit : ∫ t : ℝ, ‖h t‖ ^ 2 = 1 := by
    simp_rw [hh_norm_sq]
    rw [integral_const_mul, show (fun t : ℝ ↦ Real.exp (-2 * t ^ 2)) =
        fun t : ℝ ↦ Real.exp (-(2 : ℝ) * t ^ 2) from funext fun t ↦ by ring_nf,
      integral_gaussian 2]
    have hc₀_sq : c₀ ^ 2 = Real.sqrt (2 / Real.pi) := by
      dsimp only [c₀]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((2 / Real.pi) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hc₀_sq, ← Real.sqrt_mul (by positivity),
      div_mul_div_cancel₀ (by positivity : Real.pi ≠ 0), div_self two_ne_zero, Real.sqrt_one]
  have hmod_eq : olctModChirp M 0 0 f = fun t : ℝ ↦ ((Real.exp (-t ^ 2) : ℝ) : ℂ) := by
    ext t
    rw [olctModChirp_def, olctChirp_def, ha0, hb1, hf_coe]
    simp
  have hprop : ∀ t : ℝ,
      iteratedDeriv 1 (olctModChirp M 0 0 f) t =
        ((-2 : ℝ) : ℂ) * (((1 * (t - 0) ^ 1 : ℝ) : ℂ) * olctModChirp M 0 0 f t) := fun t ↦ by
    rw [hmod_eq, iteratedDeriv_one, gaussian_deriv1_complex]
    push_cast
    ring
  refine ⟨M, hb, 0, 0, 0, 0, 1, le_rfl, fun _ ↦ 1, Function.HasTemperateGrowth.const 1,
    f, hE_pos, h, hh_mem, hh_unit, ?_⟩
  refine ⟨(olct_shw_2p_eq_of_collinear h (-2) hprop).1, ?_⟩
  exact olct_schwartz_shw_2p_eq_of_real_proportional hb 0 0 le_rfl
    (Function.HasTemperateGrowth.const 1) 0 0 f hh_mem hh_unit (-2) hprop

end OlctShw

end Papers.arxiv_2507_00010

end
