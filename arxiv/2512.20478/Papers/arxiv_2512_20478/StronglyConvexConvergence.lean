module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zepeng Wang, Juan Peypouquet, "Adaptive
   Accelerated Gradient Method for Smooth Convex Optimization", arXiv:2512.20478,
   https://arxiv.org/abs/2512.20478. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20478.ConvexConvergence
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.FirstOrder.StrongSmooth

/-!
# Adaptive Accelerated Gradient Method (AdaAGM): Strongly Convex Linear Convergence

Formalization of Section 5 of Zepeng Wang and Juan Peypouquet,
*Adaptive Accelerated Gradient Method for Smooth Convex Optimization* (`arXiv:2512.20478v1`),
together with a concrete non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

* `Papers.arxiv_2512_20478.energySeq_sub_le_half`: Lyapunov dissipation inequality for
  `ω = δ = 1/2` (Lemma 5.1, `main.tex:686-694`).
* `Papers.arxiv_2512_20478.energySeq_le_of_strongConvexOn`: quadratic energy upper bound
  (Lemma 5.2, `main.tex:704-713`).
* `Papers.arxiv_2512_20478.linearRateRho`,
  `Papers.arxiv_2512_20478.stronglyConvex_func_value_rate`,
  `Papers.arxiv_2512_20478.summable_sq_mul_norm_grad_sq`: linear convergence rate
  `f(x_k) - f(x^*) ≤ (D * L / t_k^2) * (1 - ρ)^k` (Theorem 5.3, `main.tex:738-746`) and
  summability of `k^2 * ‖g(x_k)‖^2` in the convex case (Remark 6, `main.tex:778-785`).
* `Papers.arxiv_2512_20478.stronglyConvex_rate_case_one`,
  `Papers.arxiv_2512_20478.stronglyConvex_rate_case_two`: explicit linear convergence rates for
  `(γ, β, t₀) = (1/2, 1, 2)` (Corollary 5.4, `main.tex:793-801`) and `(γ, β, t₀) = (1, 1/3, 3)`
  (Corollary 5.5, `main.tex:807-815`).
* `Papers.arxiv_2512_20478.exists_nontrivial_adaAgm_witness`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 2)` with a `μ`-strongly convex `L`-smooth quadratic objective
  (`μ = L = 1`).

## Source correspondence

Anchored to `main.tex` (`arXiv:2512.20478v1`, Section 5):
* Lemma 5.1 (`main.tex:686-694`): `energySeq_sub_le_half`.
* Lemma 5.2 (`main.tex:704-713`): `energySeq_le_of_strongConvexOn`.
* Theorem 5.3 (`main.tex:738-746`): `linearRateRho`, `stronglyConvex_func_value_rate`.
* Remark 6 (`main.tex:778-785`): `summable_sq_mul_norm_grad_sq`.
* Corollary 5.4 (`main.tex:793-801`), Corollary 5.5 (`main.tex:807-815`):
  `stronglyConvex_rate_case_one`, `stronglyConvex_rate_case_two`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2512_20478

/-! ### Strongly convex Lyapunov bounds (Lemmas 5.1–5.2, `main.tex:686-713`) -/

section StronglyConvexBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Lemma 5.1 (`main.tex:686-694`):** specialization of Lemma 3.2 to `ω = δ = 1/2`. -/
theorem energySeq_sub_le_half {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 ≤ μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ (1 / 2) (1 / 2) β γ s₀)
    (x₀ y₀ : H) {xStar : H} (hmin : IsMinOn f univ xStar) (k : ℕ) :
    energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar (k + 1) -
        energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k ≤
      -(μ * γ * tSeq m t₀ (k + 1) * (tSeq m t₀ (k + 1) - 1) *
          adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ (k + 1) / 4) *
        ‖adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ (k + 1) -
          adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k‖ ^ 2 -
      (μ * γ * tSeq m t₀ (k + 1) *
          adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ (k + 1) / 2) *
        ‖adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ (k + 1) - xStar‖ ^ 2 -
      (β * γ ^ 2 * tSeq m t₀ k ^ 2 *
          adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k ^ 2 / 4) *
        ‖g (adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k)‖ ^ 2 := by
  have h := energySeq_sub_le_of_hypo hμ hf hsmooth hhyp x₀ y₀ hmin k
  convert h using 2 <;> ring

private lemma norm_add_three_sq_le {η σ lam : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hlam : 0 < lam)
    (a b c : H) :
    ‖a + b + c‖ ^ 2 ≤
      (1 + η + σ) * ‖a‖ ^ 2 + (1 + 1 / η + 1 / lam) * ‖b‖ ^ 2 +
        (1 + 1 / σ + lam) * ‖c‖ ^ 2 := by
  have hbound : ∀ {t : ℝ} (ht : 0 < t) (u v : H),
      2 * ⟪u, v⟫_ℝ ≤ t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2 := by
    intro t ht u v
    have hsq : 0 ≤ (Real.sqrt t * ‖u‖ - (1 / Real.sqrt t) * ‖v‖) ^ 2 := sq_nonneg _
    have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
    have hid : Real.sqrt t * (1 / Real.sqrt t) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr ht).ne'
    have hsq1 : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hsq2 : (1 / Real.sqrt t) ^ 2 = 1 / t := by rw [one_div_pow, hsq1]
    have hquad : (Real.sqrt t * ‖u‖ - (1 / Real.sqrt t) * ‖v‖) ^ 2 =
        t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by
      calc (Real.sqrt t * ‖u‖ - (1 / Real.sqrt t) * ‖v‖) ^ 2
          = Real.sqrt t ^ 2 * ‖u‖ ^ 2 -
              2 * (Real.sqrt t * (1 / Real.sqrt t)) * (‖u‖ * ‖v‖) +
              (1 / Real.sqrt t) ^ 2 * ‖v‖ ^ 2 := by ring
        _ = t * ‖u‖ ^ 2 - 2 * 1 * (‖u‖ * ‖v‖) + (1 / t) * ‖v‖ ^ 2 := by
              rw [hsq1, hid, hsq2]
        _ = t * ‖u‖ ^ 2 + (1 / t) * ‖v‖ ^ 2 - 2 * (‖u‖ * ‖v‖) := by ring
    linarith
  have h1 := hbound hη a b
  have h2 := hbound hσ a c
  have h3 : 2 * ⟪b, c⟫_ℝ ≤ (1 / lam) * ‖b‖ ^ 2 + lam * ‖c‖ ^ 2 := by
    have h := hbound (one_div_pos.mpr hlam) b c
    rwa [one_div_one_div] at h
  have hexp : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + 2 * ⟪a, c⟫_ℝ + 2 * ⟪b, c⟫_ℝ := by
    rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
    ring
  linarith

/-- **Lemma 5.2 (`main.tex:704-713`):** quadratic upper bound on `E_k(x^*)` for a
`μ`-strongly convex (`0 < μ`) and `L`-smooth function `f`. -/
theorem energySeq_le_of_strongConvexOn {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ ω δ β γ s₀ : ℝ} (hγ : 0 ≤ γ)
    (x₀ y₀ xStar : H) (k : ℕ)
    (hsk : 0 < adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k)
    {η σ lam : ℝ} (hη : 0 < η) (hσ : 0 < σ) (hlam : 0 < lam) :
    energySeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k ≤
      (tSeq m t₀ (k + 1) - 1) ^ 2 * (1 + η + σ) / 2 *
        ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) -
          adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k‖ ^ 2 +
      (1 / 2 : ℝ) * (1 + 1 / σ + lam) *
        ‖adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1) - xStar‖ ^ 2 +
      (adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k ^ 2 / 2) *
        ((1 + 1 / η + 1 / lam) * (tSeq m t₀ (k + 1) - 1) ^ 2 +
          β * γ ^ 2 * tSeq m t₀ k ^ 2 +
          γ * tSeq m t₀ k ^ 2 / (μ * adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k)) *
        ‖g (adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k)‖ ^ 2 := by
  set x1 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set x0 := adaAgmX f g m t₀ ω δ β γ x₀ y₀ s₀ k
  set y1 := adaAgmY f g m t₀ ω δ β γ x₀ y₀ s₀ (k + 1)
  set t1 := tSeq m t₀ (k + 1)
  set t0 := tSeq m t₀ k
  set s0 := adaAgmS f g m t₀ ω δ β γ x₀ y₀ s₀ k
  have hphi : phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k =
      (t1 - 1) • (x1 - x0) + ((t1 - 1) * s0) • g x0 + (x1 - xStar) := by
    rw [phiSeq_def]
    have hy1 : y1 = x0 - s0 • g x0 := adaAgmY_succ f g m t₀ ω δ β γ x₀ y₀ s₀ k
    have hx1y1 : x1 - y1 = (x1 - x0) + s0 • g x0 := by rw [hy1]; abel
    have hy1x : y1 - xStar = (x1 - xStar) - (x1 - y1) := by abel
    change t1 • (x1 - y1) + (y1 - xStar) = _
    rw [hy1x, hx1y1]
    module
  have hphi_sq : (1 / 2 : ℝ) * ‖phiSeq f g m t₀ ω δ β γ x₀ y₀ s₀ xStar k‖ ^ 2 ≤
      (t1 - 1) ^ 2 * (1 + η + σ) / 2 * ‖x1 - x0‖ ^ 2 +
      (1 / 2 : ℝ) * (1 + 1 / σ + lam) * ‖x1 - xStar‖ ^ 2 +
      ((t1 - 1) ^ 2 / 2) * (1 + 1 / η + 1 / lam) * s0 ^ 2 * ‖g x0‖ ^ 2 := by
    rw [hphi]
    have h3 := norm_add_three_sq_le hη hσ hlam
      ((t1 - 1) • (x1 - x0)) (((t1 - 1) * s0) • g x0) (x1 - xStar)
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h3
    linarith
  have hf_grad : f x0 - f xStar ≤ ‖g x0‖ ^ 2 / (2 * μ) := by
    have hsc := hf.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt x0) xStar
    have hsq : 0 ≤ (Real.sqrt μ * ‖xStar - x0‖ - (1 / Real.sqrt μ) * ‖g x0‖) ^ 2 := sq_nonneg _
    have hcs : -⟪g x0, xStar - x0⟫_ℝ ≤ ‖g x0‖ * ‖xStar - x0‖ := by
      have := abs_real_inner_le_norm (g x0) (xStar - x0)
      linarith [(abs_le.mp this).1]
    have hid : Real.sqrt μ * (1 / Real.sqrt μ) = 1 :=
      mul_one_div_cancel (Real.sqrt_pos.mpr hμ).ne'
    have hsq1 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
    have hsq2 : (1 / Real.sqrt μ) ^ 2 = 1 / μ := by rw [one_div_pow, hsq1]
    have hquad_id : (1 / 2 : ℝ) * (Real.sqrt μ * ‖xStar - x0‖ - (1 / Real.sqrt μ) * ‖g x0‖) ^ 2 =
        μ / 2 * ‖xStar - x0‖ ^ 2 + (1 / (2 * μ)) * ‖g x0‖ ^ 2 - ‖g x0‖ * ‖xStar - x0‖ := by
      calc (1 / 2 : ℝ) * (Real.sqrt μ * ‖xStar - x0‖ - (1 / Real.sqrt μ) * ‖g x0‖) ^ 2
          = (1 / 2 : ℝ) * (Real.sqrt μ ^ 2 * ‖xStar - x0‖ ^ 2 -
              2 * (Real.sqrt μ * (1 / Real.sqrt μ)) * (‖g x0‖ * ‖xStar - x0‖) +
              (1 / Real.sqrt μ) ^ 2 * ‖g x0‖ ^ 2) := by ring
        _ = (1 / 2 : ℝ) * (μ * ‖xStar - x0‖ ^ 2 - 2 * 1 * (‖g x0‖ * ‖xStar - x0‖) +
              (1 / μ) * ‖g x0‖ ^ 2) := by rw [hsq1, hid, hsq2]
        _ = μ / 2 * ‖xStar - x0‖ ^ 2 + (1 / (2 * μ)) * ‖g x0‖ ^ 2 - ‖g x0‖ * ‖xStar - x0‖ := by
              ring
    linarith [show (1 / (2 * μ)) * ‖g x0‖ ^ 2 = ‖g x0‖ ^ 2 / (2 * μ) by ring]
  have hmul_f : γ * t0 ^ 2 * s0 * (f x0 - f xStar) ≤
      (s0 ^ 2 / 2) * (γ * t0 ^ 2 / (μ * s0)) * ‖g x0‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hf_grad (by positivity : 0 ≤ γ * t0 ^ 2 * s0)
    have hid : γ * t0 ^ 2 * s0 * (‖g x0‖ ^ 2 / (2 * μ)) =
        (s0 ^ 2 / 2) * (γ * t0 ^ 2 / (μ * s0)) * ‖g x0‖ ^ 2 := by
      field_simp [hμ.ne', hsk.ne']
    linarith
  rw [energySeq_def]
  have hid2 : (β / 2) * γ ^ 2 * t0 ^ 2 * s0 ^ 2 * ‖g x0‖ ^ 2 +
      (s0 ^ 2 / 2) * (γ * t0 ^ 2 / (μ * s0)) * ‖g x0‖ ^ 2 +
      ((t1 - 1) ^ 2 / 2) * (1 + 1 / η + 1 / lam) * s0 ^ 2 * ‖g x0‖ ^ 2 =
      (s0 ^ 2 / 2) * ((1 + 1 / η + 1 / lam) * (t1 - 1) ^ 2 +
        β * γ ^ 2 * t0 ^ 2 + γ * t0 ^ 2 / (μ * s0)) * ‖g x0‖ ^ 2 := by
    ring
  linarith

/-! ### Linear convergence rate (Theorem 5.3, `main.tex:738-746`) and concrete specializations -/

/-- Linear contraction factor `ρ` (Theorem 5.3, `main.tex:738-746`):
`ρ = min { μ * γ * q / (4 * L), μ * q / (2 * L / (β * γ) + (8 / (β * γ^2) + 2) * μ * q) }`. -/
def linearRateRho (L μ t₀ β γ : ℝ) : ℝ :=
  min (μ * γ * kappaQ t₀ (1 / 2) (1 / 2) β γ / (4 * L))
    (μ * kappaQ t₀ (1 / 2) (1 / 2) β γ /
      (2 * L / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * kappaQ t₀ (1 / 2) (1 / 2) β γ))

/-- Defining formula for `linearRateRho`. -/
theorem linearRateRho_def (L μ t₀ β γ : ℝ) :
    linearRateRho L μ t₀ β γ =
      min (μ * γ * kappaQ t₀ (1 / 2) (1 / 2) β γ / (4 * L))
        (μ * kappaQ t₀ (1 / 2) (1 / 2) β γ /
          (2 * L / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * kappaQ t₀ (1 / 2) (1 / 2) β γ)) := by rfl

/-- Positivity `0 < linearRateRho L μ t₀ β γ` and `linearRateRho L μ t₀ β γ < 1` when
`0 < μ ≤ L`, `0 < β`, `0 < γ < 2`, and `1 < t₀`. -/
theorem linearRateRho_pos_and_lt_one {L μ t₀ β γ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hβ : 0 < β) (hγ0 : 0 < γ) (hγ2 : γ < 2) (ht₀ : 1 < t₀) :
    0 < linearRateRho L μ t₀ β γ ∧ linearRateRho L μ t₀ β γ < 1 := by
  have hL : 0 < L := hμ.trans_le hμL
  have hq : 0 < kappaQ t₀ (1 / 2) (1 / 2) β γ :=
    kappaQ_pos (by norm_num) (by norm_num) hβ hγ0 ht₀
  have hq_lt_half : kappaQ t₀ (1 / 2) (1 / 2) β γ < 1 / 2 := by
    rw [kappaQ_def]
    have hden : 1 < (1 + β) * γ * t₀ / (t₀ - 1) + 1 / (β * γ * (1 - 1 / 2)) := by
      have ht0_sub : 0 < t₀ - 1 := sub_pos.mpr ht₀
      have h1 : 1 < (1 + β) * γ * t₀ / (t₀ - 1) + 2 / (β * γ) := by
        have ha_pos : 0 < (1 + β) * γ := by positivity
        have ht_gt_one : 1 < t₀ / (t₀ - 1) := by
          rw [one_lt_div ht0_sub]; linarith
        have hterm1 : (1 + β) * γ < (1 + β) * γ * t₀ / (t₀ - 1) := by
          rw [mul_div_assoc]; exact lt_mul_of_one_lt_right ha_pos ht_gt_one
        have hsum2 : 2 ≤ (1 + β) * γ + 2 / (β * γ) := by
          have hb_pos : 0 < β * γ := mul_pos hβ hγ0
          have hsq : 0 ≤ (β * γ - 1) ^ 2 := sq_nonneg _
          have hlt : 2 ≤ β * γ + 2 / (β * γ) := by
            rw [← sub_nonneg]
            have : β * γ + 2 / (β * γ) - 2 = ((β * γ - 1) ^ 2 + 1) / (β * γ) := by
              field_simp [hb_pos.ne']; ring
            rw [this]; positivity
          nlinarith [mul_pos one_pos hγ0]
        linarith
      have hterm2 : 1 / (β * γ * (1 - 1 / 2)) = 2 / (β * γ) := by ring
      rw [hterm2]; linarith
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨lt_min (by positivity) (by positivity), (min_le_left _ _).trans_lt ?_⟩
  rw [div_lt_one (by positivity)]
  have hμγ : μ * γ < 2 * L := by nlinarith
  nlinarith

/-- One-step energy contraction `E_{k+1} ≤ (1 - ρ) * E_k` (Theorem 5.3, `main.tex:738-746`). -/
theorem energySeq_succ_le_one_sub_rho {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ (1 / 2) (1 / 2) β γ s₀)
    {x₀ y₀ xStar : H} (hmin : IsMinOn f univ xStar) (k : ℕ) :
    energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar (k + 1) ≤
      (1 - linearRateRho L μ t₀ β γ) *
        energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k := by
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, _, _, _, _, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ.le)
  have ht0_gt : 1 < t₀ := one_lt_init_of_stepParamCond ht₀ hB
  have hq_pos : 0 < kappaQ t₀ (1 / 2) (1 / 2) β γ :=
    kappaQ_pos (by norm_num) (by norm_num) hβ hγ0 ht0_gt
  set q := kappaQ t₀ (1 / 2) (1 / 2) β γ
  set ρ := linearRateRho L μ t₀ β γ
  set x1 := adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ (k + 1)
  set x0 := adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k
  set t1 := tSeq m t₀ (k + 1)
  set t0 := tSeq m t₀ k
  set s1 := adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ (k + 1)
  set s0 := adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k
  have hs0_ge : q / L ≤ s0 :=
    adaAgmS_ge_div hL hf_conv hsmooth hm0 hm1.le (by norm_num) (by norm_num) hβ hγ0 ht₀ hB hs₀
      x₀ y₀ k
  have hs1_ge : q / L ≤ s1 :=
    adaAgmS_ge_div hL hf_conv hsmooth hm0 hm1.le (by norm_num) (by norm_num) hβ hγ0 ht₀ hB hs₀
      x₀ y₀ (k + 1)
  have hs0_pos : 0 < s0 := lt_of_lt_of_le (div_pos hq_pos hL) hs0_ge
  have hs1_pos : 0 < s1 := lt_of_lt_of_le (div_pos hq_pos hL) hs1_ge
  have ht0_pos : 0 < t0 :=
    zero_lt_one.trans_le (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
  have ht1_gt : 1 < t1 := lt_of_le_of_lt ht₀ (lt_of_le_of_lt
    (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k)
    (tSeq_lt_succ hm0 (zero_le_one.trans ht₀) k))
  have ht1_sub_pos : 0 < t1 - 1 := sub_pos.mpr ht1_gt
  have ht1_sub_lt : t1 - 1 < t0 := tSeq_succ_sub_one_lt hm0 hm1.le ht₀ k
  have hρ_nonneg : 0 ≤ ρ := (linearRateRho_pos_and_lt_one hμ hμL hβ hγ0 hγ2 ht0_gt).1.le
  -- Bound `E_k` using `η = 1/2`, `σ = 1/2`, `λ = 1`.
  have hEk_ub := energySeq_le_of_strongConvexOn hμ hf hsmooth hγ0.le x₀ y₀ xStar k
    hs0_pos (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one
  have hEk_simp : energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k ≤
      (t1 - 1) ^ 2 * ‖x1 - x0‖ ^ 2 + 2 * ‖x1 - xStar‖ ^ 2 +
        (s0 ^ 2 * t0 ^ 2 / 2) * (4 + β * γ ^ 2 + γ / (μ * s0)) * ‖g x0‖ ^ 2 := by
    have hcoeff1 : (t1 - 1) ^ 2 * (1 + (1 / 2 : ℝ) + 1 / 2) / 2 = (t1 - 1) ^ 2 := by ring
    have hcoeff2 : (1 / 2 : ℝ) * (1 + 1 / (1 / 2 : ℝ) + 1) = 2 := by norm_num
    have hcoeff3 : (1 + 1 / (1 / 2 : ℝ) + 1 / (1 : ℝ)) * (t1 - 1) ^ 2 +
        β * γ ^ 2 * t0 ^ 2 + γ * t0 ^ 2 / (μ * s0) ≤
        (4 + β * γ ^ 2 + γ / (μ * s0)) * t0 ^ 2 := by
      have hsq_le : (t1 - 1) ^ 2 ≤ t0 ^ 2 :=
        pow_le_pow_left₀ ht1_sub_pos.le ht1_sub_lt.le 2
      have h4 : (1 + 1 / (1 / 2 : ℝ) + 1 / (1 : ℝ)) = 4 := by norm_num
      rw [h4]
      have hid : (4 + β * γ ^ 2 + γ / (μ * s0)) * t0 ^ 2 =
          4 * t0 ^ 2 + β * γ ^ 2 * t0 ^ 2 + γ * t0 ^ 2 / (μ * s0) := by ring
      linarith
    rw [hcoeff1, hcoeff2] at hEk_ub
    have hmul3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hcoeff3 (by positivity : 0 ≤ s0 ^ 2 / 2)) (sq_nonneg ‖g x0‖)
    linarith [show (s0 ^ 2 / 2) * ((4 + β * γ ^ 2 + γ / (μ * s0)) * t0 ^ 2) * ‖g x0‖ ^ 2 =
        (s0 ^ 2 * t0 ^ 2 / 2) * (4 + β * γ ^ 2 + γ / (μ * s0)) * ‖g x0‖ ^ 2 by ring]
  -- Compare each of the 3 quadratic coefficients with `ρ * E_k`.
  have hρ_le1 : ρ ≤ μ * γ * q / (4 * L) := min_le_left _ _
  have hρ_le2 : ρ ≤ μ * q / (2 * L / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * q) := min_le_right _ _
  have hc1 : ρ * (t1 - 1) ^ 2 ≤ μ * γ * t1 * (t1 - 1) * s1 / 4 := by
    have h1 : ρ ≤ μ * γ * s1 / 4 := by
      calc ρ ≤ μ * γ * q / (4 * L) := hρ_le1
        _ = μ * γ * (q / L) / 4 := by ring
        _ ≤ μ * γ * s1 / 4 := by gcongr
    have h2 : t1 - 1 ≤ t1 := by linarith
    have h3 : ρ * (t1 - 1) ≤ (μ * γ * s1 / 4) * t1 :=
      mul_le_mul h1 h2 ht1_sub_pos.le (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 ht1_sub_pos.le
    linarith [show (μ * γ * s1 / 4) * t1 * (t1 - 1) = μ * γ * t1 * (t1 - 1) * s1 / 4 by ring]
  have hc2 : ρ * 2 ≤ μ * γ * t1 * s1 / 2 := by
    have h1 : ρ ≤ μ * γ * s1 / 4 := by
      calc ρ ≤ μ * γ * q / (4 * L) := hρ_le1
        _ = μ * γ * (q / L) / 4 := by ring
        _ ≤ μ * γ * s1 / 4 := by gcongr
    have h2 : (μ * γ * s1 / 4) * 2 ≤ (μ * γ * s1 / 2) * t1 := by
      nlinarith [mul_pos (mul_pos hμ hγ0) hs1_pos]
    linarith
  have hc3 : ρ * ((s0 ^ 2 * t0 ^ 2 / 2) * (4 + β * γ ^ 2 + γ / (μ * s0))) ≤
      β * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 4 := by
    have hden_s0 : 0 < 2 / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * s0 := by positivity
    have hden_q : 0 < 2 * L / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * q := by positivity
    have hmono : μ * q / (2 * L / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * q) ≤
        μ * s0 / (2 / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * s0) := by
      rw [div_le_div_iff₀ hden_q hden_s0]
      have hqs0 : q ≤ L * s0 := by linarith [(div_le_iff₀ hL).mp hs0_ge]
      have hid : μ * q * (2 / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * s0) -
          μ * s0 * (2 * L / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * q) =
          (2 * μ / (β * γ)) * (q - L * s0) := by ring
      have hnonpos : (2 * μ / (β * γ)) * (q - L * s0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hqs0)
      linarith
    have hρ_s0 : ρ ≤ μ * s0 / (2 / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * s0) :=
      hρ_le2.trans hmono
    rw [le_div_iff₀ hden_s0] at hρ_s0
    have hid_alg : (4 + β * γ ^ 2 + γ / (μ * s0)) * (μ * s0) =
        (β * γ ^ 2 / 2) * (2 / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * s0) := by
      field_simp [hμ.ne', hs0_pos.ne', hβ.ne', hγ0.ne']
      ring
    have h1 : ρ * (4 + β * γ ^ 2 + γ / (μ * s0)) * (μ * s0) ≤
        (β * γ ^ 2 / 2) * (μ * s0) := by
      calc ρ * (4 + β * γ ^ 2 + γ / (μ * s0)) * (μ * s0)
          = ρ * ((4 + β * γ ^ 2 + γ / (μ * s0)) * (μ * s0)) := by ring
        _ = (ρ * (2 / (β * γ) + (8 / (β * γ ^ 2) + 2) * μ * s0)) * (β * γ ^ 2 / 2) := by
            rw [hid_alg]; ring
        _ ≤ (μ * s0) * (β * γ ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hρ_s0 (by positivity)
        _ = (β * γ ^ 2 / 2) * (μ * s0) := by ring
    have h2 : ρ * (4 + β * γ ^ 2 + γ / (μ * s0)) ≤ β * γ ^ 2 / 2 :=
      le_of_mul_le_mul_right h1 (mul_pos hμ hs0_pos)
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ s0 ^ 2 * t0 ^ 2 / 2)
    linarith [show (s0 ^ 2 * t0 ^ 2 / 2) * (β * γ ^ 2 / 2) =
      β * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 4 by ring]
  have hdiff := energySeq_sub_le_half hμ.le hf hsmooth hhyp' x₀ y₀ hmin k
  have hρEk : ρ * energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k ≤
      (μ * γ * t1 * (t1 - 1) * s1 / 4) * ‖x1 - x0‖ ^ 2 +
      (μ * γ * t1 * s1 / 2) * ‖x1 - xStar‖ ^ 2 +
      (β * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 4) * ‖g x0‖ ^ 2 := by
    calc ρ * energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k
        ≤ ρ * ((t1 - 1) ^ 2 * ‖x1 - x0‖ ^ 2 + 2 * ‖x1 - xStar‖ ^ 2 +
            (s0 ^ 2 * t0 ^ 2 / 2) * (4 + β * γ ^ 2 + γ / (μ * s0)) * ‖g x0‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hEk_simp hρ_nonneg
      _ = (ρ * (t1 - 1) ^ 2) * ‖x1 - x0‖ ^ 2 + (ρ * 2) * ‖x1 - xStar‖ ^ 2 +
            (ρ * ((s0 ^ 2 * t0 ^ 2 / 2) * (4 + β * γ ^ 2 + γ / (μ * s0)))) * ‖g x0‖ ^ 2 := by ring
      _ ≤ (μ * γ * t1 * (t1 - 1) * s1 / 4) * ‖x1 - x0‖ ^ 2 +
            (μ * γ * t1 * s1 / 2) * ‖x1 - xStar‖ ^ 2 +
            (β * γ ^ 2 * t0 ^ 2 * s0 ^ 2 / 4) * ‖g x0‖ ^ 2 :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)))
            (mul_le_mul_of_nonneg_right hc3 (sq_nonneg _))
  dsimp only [x1, x0, t1, t0, s1, s0] at hρEk
  linarith

/-- **Theorem 5.3 (`main.tex:738-746`):** for a `μ`-strongly convex (`0 < μ ≤ L`) and
`L`-smooth function `f`, under `AdaAgmParamHypothesis` with `ω = δ = 1/2` and `x₀ = y₀`, we have
`f(x_k) - f(x^*) ≤ (D * L / t_k^2) * (1 - ρ)^k` for all `k ≥ 0`. -/
theorem stronglyConvex_func_value_rate {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ (1 / 2) (1 / 2) β γ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    f (adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k) - f xStar ≤
      (convexConstD L t₀ (1 / 2) (1 / 2) β γ s₀ f g x₀ xStar * L / tSeq m t₀ k ^ 2) *
        (1 - linearRateRho L μ t₀ β γ) ^ k := by
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, _, _, _, _, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ.le)
  have ht0_gt : 1 < t₀ := one_lt_init_of_stepParamCond ht₀ hB
  have hq_pos : 0 < kappaQ t₀ (1 / 2) (1 / 2) β γ :=
    kappaQ_pos (by norm_num) (by norm_num) hβ hγ0 ht0_gt
  have hρ_lt : linearRateRho L μ t₀ β γ < 1 :=
    (linearRateRho_pos_and_lt_one hμ hμL hβ hγ0 hγ2 ht0_gt).2
  have h1ρ_nonneg : 0 ≤ 1 - linearRateRho L μ t₀ β γ := sub_nonneg.mpr hρ_lt.le
  have hEk_geom : energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k ≤
      (1 - linearRateRho L μ t₀ β γ) ^ k *
        energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar 0 := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      calc energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar (n + 1)
          ≤ (1 - linearRateRho L μ t₀ β γ) *
              energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar n :=
            energySeq_succ_le_one_sub_rho hμ hμL hf hsmooth hhyp' hmin n
        _ ≤ (1 - linearRateRho L μ t₀ β γ) *
              ((1 - linearRateRho L μ t₀ β γ) ^ n *
                energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar 0) :=
            mul_le_mul_of_nonneg_left ih h1ρ_nonneg
        _ = (1 - linearRateRho L μ t₀ β γ) * (1 - linearRateRho L μ t₀ β γ) ^ n *
              energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar 0 := by ring
  have htk_pos : 0 < tSeq m t₀ k :=
    zero_lt_one.trans_le (ht₀.trans (tSeq_ge_init hm0.le (zero_le_one.trans ht₀) k))
  have hsk_ge : kappaQ t₀ (1 / 2) (1 / 2) β γ / L ≤
      adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k :=
    adaAgmS_ge_div hL hf_conv hsmooth hm0 hm1.le (by norm_num) (by norm_num) hβ hγ0 ht₀ hB hs₀
      x₀ y₀ k
  have hsk_pos : 0 < adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k :=
    lt_of_lt_of_le (div_pos hq_pos hL) hsk_ge
  have hs0_nonneg : 0 ≤ s₀ := (div_pos hq_pos hL).le.trans hs₀
  have hsub := sub_le_energySeq_div g hm0.le ht₀ (1 / 2) (1 / 2) hβ.le hγ0 x₀ y₀
    (xStar := xStar) hsk_pos
  have hE0 := energySeq_zero_le_mul_convexConstD hL hf_conv hsmooth hm0.le ht₀
    (ω := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num) hβ hγ0 hs0_nonneg hB hxy hmin
  have hEk_le : energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k ≤
      (1 - linearRateRho L μ t₀ β γ) ^ k *
        (γ * kappaQ t₀ (1 / 2) (1 / 2) β γ *
          convexConstD L t₀ (1 / 2) (1 / 2) β γ s₀ f g x₀ xStar) :=
    hEk_geom.trans (mul_le_mul_of_nonneg_left hE0 (pow_nonneg h1ρ_nonneg k))
  have hden_low : γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L) ≤
      γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k :=
    mul_le_mul_of_nonneg_left hsk_ge (by positivity)
  have hden_pos : 0 < γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L) := by positivity
  have hEk_nonneg : 0 ≤ energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k :=
    energySeq_nonneg g m t₀ (1 / 2) (1 / 2) hβ.le hγ0.le x₀ y₀ hmin hsk_pos.le
  calc f (adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k) - f xStar
      ≤ energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k /
          (γ * tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k) := hsub
    _ ≤ energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar k /
          (γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L)) :=
        div_le_div_of_nonneg_left hEk_nonneg hden_pos hden_low
    _ ≤ ((1 - linearRateRho L μ t₀ β γ) ^ k *
          (γ * kappaQ t₀ (1 / 2) (1 / 2) β γ *
            convexConstD L t₀ (1 / 2) (1 / 2) β γ s₀ f g x₀ xStar)) /
          (γ * tSeq m t₀ k ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L)) :=
        div_le_div_of_nonneg_right hEk_le hden_pos.le
    _ = (convexConstD L t₀ (1 / 2) (1 / 2) β γ s₀ f g x₀ xStar * L / tSeq m t₀ k ^ 2) *
          (1 - linearRateRho L μ t₀ β γ) ^ k := by
        field_simp [hγ0.ne', hq_pos.ne', hL.ne', htk_pos.ne']

/-- **Remark 6 (`main.tex:778-785`):** when `f` is convex and `L`-smooth and `ω = δ = 1/2`, the
gradient norms satisfy `∑_{k=0}^∞ k^2 * ‖g(x_k)‖^2 < ∞`. -/
theorem summable_sq_mul_norm_grad_sq {L : ℝ} {f : H → ℝ} {g : H → H}
    (hf : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m t₀ β γ s₀ : ℝ} (hhyp : AdaAgmParamHypothesis L m t₀ (1 / 2) (1 / 2) β γ s₀)
    {x₀ y₀ xStar : H} (hmin : IsMinOn f univ xStar) :
    Summable
      (fun k : ℕ ↦ (k : ℝ) ^ 2 * ‖g (adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k)‖ ^ 2) := by
  have hhyp' := hhyp
  rw [adaAgmParamHypothesis_iff] at hhyp
  rcases hhyp with ⟨hL, hm0, hm1, _, _, _, _, hβ, hγ0, hγ2, ht₀, hs₀, hB⟩
  have hsc0 : StrongConvexOn univ 0 f := strongConvexOn_zero.mpr hf
  have hq_pos : 0 < kappaQ t₀ (1 / 2) (1 / 2) β γ :=
    kappaQ_pos (by norm_num) (by norm_num) hβ hγ0 (one_lt_init_of_stepParamCond ht₀ hB)
  let E := energySeq f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ xStar
  let G := fun k : ℕ ↦ ‖g (adaAgmX f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k)‖ ^ 2
  set c : ℝ := (β * γ ^ 2 * (m / 2) ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L) ^ 2) / 4
  have hc_pos : 0 < c := by positivity
  have hstep : ∀ k : ℕ, c * ((k : ℝ) ^ 2 * G k) ≤ E k - E (k + 1) := by
    intro k
    have hd := energySeq_sub_le_half le_rfl hsc0 hsmooth hhyp' x₀ y₀ hmin k
    simp only [zero_mul, zero_div, zero_sub, neg_zero] at hd
    have hsk : kappaQ t₀ (1 / 2) (1 / 2) β γ / L ≤
        adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k :=
      adaAgmS_ge_div hL hf hsmooth hm0 hm1.le (by norm_num) (by norm_num) hβ hγ0 ht₀ hB hs₀ x₀ y₀ k
    have htk : (m / 2) * (k : ℝ) ≤ tSeq m t₀ k := by
      have h1 := tSeq_lower_bound hm0.le (zero_le_one.trans ht₀) k
      linarith
    have hsq1 : ((m / 2) * (k : ℝ)) ^ 2 ≤ tSeq m t₀ k ^ 2 :=
      pow_le_pow_left₀ (by positivity) htk 2
    have hsq2 : (kappaQ t₀ (1 / 2) (1 / 2) β γ / L) ^ 2 ≤
        adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsk 2
    have hprod : ((m / 2) * (k : ℝ)) ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L) ^ 2 ≤
        tSeq m t₀ k ^ 2 * adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k ^ 2 :=
      mul_le_mul hsq1 hsq2 (sq_nonneg _) (sq_nonneg _)
    have hG : 0 ≤ G k := sq_nonneg _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hprod (by positivity : 0 ≤ β * γ ^ 2 / 4)) hG
    have hid : β * γ ^ 2 / 4 * (((m / 2) * (k : ℝ)) ^ 2 * (kappaQ t₀ (1 / 2) (1 / 2) β γ / L) ^ 2) *
        G k = c * ((k : ℝ) ^ 2 * G k) := by
      dsimp only [c]; ring
    dsimp only [E, G] at hd ⊢
    linarith [show β * γ ^ 2 * tSeq m t₀ k ^ 2 *
        adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k ^ 2 / 4 * G k =
        β * γ ^ 2 / 4 * (tSeq m t₀ k ^ 2 *
          adaAgmS f g m t₀ (1 / 2) (1 / 2) β γ x₀ y₀ s₀ k ^ 2) * G k by ring]
  have hsum_c : Summable (fun k : ℕ ↦ c * ((k : ℝ) ^ 2 * G k)) := by
    refine summable_of_sum_range_le (fun k ↦ by positivity) (c := E 0) fun N ↦ ?_
    calc ∑ k ∈ Finset.range N, c * ((k : ℝ) ^ 2 * G k)
        ≤ ∑ k ∈ Finset.range N, (E k - E (k + 1)) := Finset.sum_le_sum fun k _ ↦ hstep k
      _ = E 0 - E N := Finset.sum_range_sub' E N
      _ ≤ E 0 := sub_le_self _ (energySeq_nonneg g m t₀ (1 / 2) (1 / 2) hβ.le hγ0.le x₀ y₀ hmin
            (adaAgmS_pos hL hf hsmooth hm0 hm1.le (by norm_num) (by norm_num) hβ hγ0 ht₀ hB hs₀
              x₀ y₀ N).le)
  have h1 := hsum_c.mul_left (1 / c)
  refine h1.congr fun k ↦ ?_
  dsimp only [G]
  field_simp [hc_pos.ne']

/-! ### Concrete strongly convex specializations (`main.tex:793-815`) -/

/-- Parameter specialization `(γ, β, t₀) = (1/2, 1, 2)` with `ω = δ = 1/2` gives `q = 1 / 12`. -/
theorem kappaQ_sc_case_one : kappaQ 2 (1 / 2) (1 / 2) 1 (1 / 2) = 1 / 12 := by
  rw [kappaQ_def]; norm_num

/-- **Corollary 5.4 (`main.tex:793-801`):** for `γ = 1/2`, `β = 1`, `t₀ = 2`,
`ω = δ = 1/2`, `m ∈ (0, 1)`, `s₀ ≥ 1 / (12 * L)`, and `x₀ = y₀`, we have `s_k ≥ 1 / (12 * L)` and
`f(x_k) - f(x^*) ≤ (12 * D_1 * L / t_k^2) * (1 - ρ)^k` with
`ρ = min { μ / (96 * L), μ / (48 * L + 34 * μ) }`. -/
theorem stronglyConvex_rate_case_one {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m s₀ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hs₀ : 1 / (12 * L) ≤ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    1 / (12 * L) ≤ adaAgmS f g m 2 (1 / 2) (1 / 2) 1 (1 / 2) x₀ y₀ s₀ k ∧
      f (adaAgmX f g m 2 (1 / 2) (1 / 2) 1 (1 / 2) x₀ y₀ s₀ k) - f xStar ≤
        (12 * (‖x₀ - xStar‖ ^ 2 + s₀ * (2 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          2 * s₀ * (f x₀ - f xStar)) * L / tSeq m 2 k ^ 2) *
          (1 - min (μ / (96 * L)) (μ / (48 * L + 34 * μ))) ^ k := by
  have hL : 0 < L := hμ.trans_le hμL
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ.le)
  have hq : kappaQ 2 (1 / 2) (1 / 2) 1 (1 / 2) / L = 1 / (12 * L) := by
    rw [kappaQ_sc_case_one]; ring
  have hhyp : AdaAgmParamHypothesis L m 2 (1 / 2) (1 / 2) 1 (1 / 2) s₀ := by
    rw [adaAgmParamHypothesis_iff]
    refine ⟨hL, hm0, hm1, by norm_num, by norm_num, by norm_num, by norm_num, zero_lt_one,
      by norm_num, by norm_num, by norm_num, ?_, stepParamCond_cvx_case_one⟩
    rw [hq]; exact hs₀
  refine ⟨?_, ?_⟩
  · have h := adaAgmS_ge_div hL hf_conv hsmooth hm0 hm1.le (ω := 1 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num) zero_lt_one (by norm_num) (by norm_num)
      stepParamCond_cvx_case_one (s₀ := s₀) (by rw [hq]; exact hs₀) x₀ y₀ k
    rwa [hq] at h
  · have hrate := stronglyConvex_func_value_rate hμ hμL hf hsmooth hhyp hxy hmin k
    have hD : convexConstD L 2 (1 / 2) (1 / 2) 1 (1 / 2) s₀ f g x₀ xStar =
        12 * (‖x₀ - xStar‖ ^ 2 + s₀ * (2 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          2 * s₀ * (f x₀ - f xStar)) := by
      rw [convexConstD_def, kappaQ_sc_case_one]
      field_simp [hL.ne']
      ring
    have hρ : linearRateRho L μ 2 1 (1 / 2) =
        min (μ / (96 * L)) (μ / (48 * L + 34 * μ)) := by
      rw [linearRateRho_def, kappaQ_sc_case_one]
      congr 1
      · ring
      · field_simp [hL.ne', hμ.ne']
        ring
    rwa [hD, hρ] at hrate

/-- Parameter specialization `(γ, β, t₀) = (1, 1/3, 3)` with `ω = δ = 1/2` gives `q = 1 / 16`. -/
theorem kappaQ_sc_case_two : kappaQ 3 (1 / 2) (1 / 2) (1 / 3) 1 = 1 / 16 := by
  rw [kappaQ_def]; norm_num

/-- **Corollary 5.5 (`main.tex:807-815`):** for `γ = 1`, `β = 1/3`, `t₀ = 3`,
`ω = δ = 1/2`, `m ∈ (0, 1)`, `s₀ ≥ 1 / (16 * L)`, and `x₀ = y₀`, we have `s_k ≥ 1 / (16 * L)` and
`f(x_k) - f(x^*) ≤ (8 * D_2 * L / t_k^2) * (1 - ρ)^k` with
`ρ = min { μ / (64 * L), μ / (96 * L + 26 * μ) }`. -/
theorem stronglyConvex_rate_case_two {L μ : ℝ} {f : H → ℝ} {g : H → H} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hf : StrongConvexOn univ μ f) (hsmooth : TauCeti.HasLipschitzGrad L f g)
    {m s₀ : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (hs₀ : 1 / (16 * L) ≤ s₀)
    {x₀ y₀ xStar : H} (hxy : x₀ = y₀) (hmin : IsMinOn f univ xStar) (k : ℕ) :
    1 / (16 * L) ≤ adaAgmS f g m 3 (1 / 2) (1 / 2) (1 / 3) 1 x₀ y₀ s₀ k ∧
      f (adaAgmX f g m 3 (1 / 2) (1 / 2) (1 / 3) 1 x₀ y₀ s₀ k) - f xStar ≤
        (8 * (‖x₀ - xStar‖ ^ 2 + 3 * s₀ * (4 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          12 * s₀ * (f x₀ - f xStar)) * L / tSeq m 3 k ^ 2) *
          (1 - min (μ / (64 * L)) (μ / (96 * L + 26 * μ))) ^ k := by
  have hL : 0 < L := hμ.trans_le hμL
  have hf_conv : ConvexOn ℝ univ f := strongConvexOn_zero.mp (hf.mono hμ.le)
  have hq : kappaQ 3 (1 / 2) (1 / 2) (1 / 3) 1 / L = 1 / (16 * L) := by
    rw [kappaQ_sc_case_two]; ring
  have hhyp : AdaAgmParamHypothesis L m 3 (1 / 2) (1 / 2) (1 / 3) 1 s₀ := by
    rw [adaAgmParamHypothesis_iff]
    refine ⟨hL, hm0, hm1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      zero_lt_one, by norm_num, by norm_num, ?_, stepParamCond_cvx_case_two⟩
    rw [hq]; exact hs₀
  refine ⟨?_, ?_⟩
  · have h := adaAgmS_ge_div hL hf_conv hsmooth hm0 hm1.le (ω := 1 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) zero_lt_one (by norm_num)
      stepParamCond_cvx_case_two (s₀ := s₀) (by rw [hq]; exact hs₀) x₀ y₀ k
    rwa [hq] at h
  · have hrate := stronglyConvex_func_value_rate hμ hμL hf hsmooth hhyp hxy hmin k
    have hD : convexConstD L 3 (1 / 2) (1 / 2) (1 / 3) 1 s₀ f g x₀ xStar =
        8 * (‖x₀ - xStar‖ ^ 2 + 3 * s₀ * (4 * s₀ - 1 / L) * ‖g x₀‖ ^ 2 +
          12 * s₀ * (f x₀ - f xStar)) := by
      rw [convexConstD_def, kappaQ_sc_case_two]
      field_simp [hL.ne']
      ring
    have hρ : linearRateRho L μ 3 (1 / 3) 1 =
        min (μ / (64 * L)) (μ / (96 * L + 26 * μ)) := by
      rw [linearRateRho_def, kappaQ_sc_case_two]
      congr 1
      · ring
      · field_simp [hL.ne', hμ.ne']
        ring
    rwa [hD, hρ] at hrate

end StronglyConvexBounds

/-! ### Non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- **Intended-domain non-vacuity witness:** on the 2-dimensional Euclidean Hilbert space
`EuclideanSpace ℝ (Fin 2)`, the quadratic function `f(x) = (1 / 2) * ‖x‖^2` (`μ = L = 1`) with
initial point `x₀ = y₀ ≠ 0` satisfies all standing hypotheses of AdaAGM (`AdaAgmParamHypothesis`,
`StrongConvexOn`, `TauCeti.HasLipschitzGrad`, `IsMinOn`) with a strictly positive initial
suboptimality gap `f(x₀) - f(0) > 0` and explicit linear decay at every step `k`. -/
theorem exists_nontrivial_adaAgm_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x₀ : EuclideanSpace ℝ (Fin 2)),
      x₀ ≠ 0 ∧
      StrongConvexOn univ 1 f ∧
      TauCeti.HasLipschitzGrad 1 f g ∧
      IsMinOn f univ 0 ∧
      0 < f x₀ - f 0 ∧
      AdaAgmParamHypothesis 1 (1 / 2) 2 (1 / 2) (1 / 2) 1 (1 / 2) (1 / 12) ∧
      ∀ k : ℕ,
        f (adaAgmX f g (1 / 2) 2 (1 / 2) (1 / 2) 1 (1 / 2) x₀ x₀ (1 / 12) k) - f 0 ≤
          (12 * (‖x₀‖ ^ 2 + (1 / 12 : ℝ) * (2 * (1 / 12 : ℝ) - 1) * ‖g x₀‖ ^ 2 +
            2 * (1 / 12 : ℝ) * (f x₀ - f 0)) / tSeq (1 / 2) 2 k ^ 2) *
            (1 - min (1 / 96 : ℝ) (1 / 82 : ℝ)) ^ k := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ x
  let x₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hx₀ : x₀ ≠ 0 := by
    intro h
    have h0 : x₀ 0 = (0 : ℝ) := by simp [h]
    simp [x₀] at h0
  have hsc : StrongConvexOn univ 1 f := by
    dsimp only [f]
    exact TauCeti.strongConvexOn_half_mul_norm_sq (E := EuclideanSpace ℝ (Fin 2)) (m := 1)
  have hsm : TauCeti.HasLipschitzGrad 1 f g := by
    dsimp only [f, g]
    convert TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 2)) using 1
    · ext x; ring
    · rfl
  have hmin : IsMinOn f univ 0 := by
    intro x _
    dsimp only [f]
    rw [norm_zero]
    norm_num
  have hgap : 0 < f x₀ - f 0 := by
    dsimp only [f]
    rw [norm_zero]
    norm_num
    have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
    positivity
  have hhyp : AdaAgmParamHypothesis 1 (1 / 2) 2 (1 / 2) (1 / 2) 1 (1 / 2) (1 / 12) := by
    rw [adaAgmParamHypothesis_iff]
    refine ⟨zero_lt_one, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num, ?_,
      stepParamCond_cvx_case_one⟩
    rw [kappaQ_sc_case_one]; norm_num
  refine ⟨f, g, x₀, hx₀, hsc, hsm, hmin, hgap, hhyp, fun k ↦ ?_⟩
  have hrate := (stronglyConvex_rate_case_one (L := 1) (μ := 1) zero_lt_one le_rfl hsc hsm
    (m := 1 / 2) (s₀ := 1 / 12) (by norm_num) (by norm_num) (by norm_num)
    (x₀ := x₀) (y₀ := x₀) rfl hmin k).2
  simpa only [sub_zero, div_one, mul_one,
    show (1 : ℝ) / (96 * 1) = 1 / 96 by norm_num,
    show (1 : ℝ) / (48 * 1 + 34 * 1) = 1 / 82 by norm_num,
    show (1 : ℝ) / (48 + 34) = 1 / 82 by norm_num] using hrate

end NonVacuityWitness

end Papers.arxiv_2512_20478
