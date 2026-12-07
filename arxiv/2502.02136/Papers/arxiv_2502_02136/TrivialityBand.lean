module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.Defs
public import Papers.arxiv_2502_02136.TimeDynamics
public import Papers.arxiv_2502_02136.SteadyStateFlat
public import Papers.arxiv_2502_02136.AprioriBounds
public import Papers.arxiv_2502_02136.FourierEstimates
public import Papers.arxiv_2502_02136.UniformLinftyBound
public import Papers.arxiv_2502_02136.ResonantProjection

public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Parameter-Band Triviality Outside $[\alpha_{\sigma\star}, \alpha_\sigma^\star]$ for the FP-LLE

This module formalizes Proposition `prop:1443` of the paper:

1. **Ring-shaped LLE ($\sigma = 0$) triviality outside $[\alpha_{0\star}, \alpha_0^\star]$**:
   for any $\beta \ne 0$ and $F > 0$, there exist $\alpha_{0\star} < 0 < \alpha_0^\star$ depending
   only on $\beta$ and $F$ such that every steady-state solution $\psi$ with
   $\mathrm{sign}(-\beta)\,\alpha_{RS} \notin [\alpha_{0\star}, \alpha_0^\star]$ is spatially
   constant (`IsFlatSolution`). The proof proceeds unconditionally via the uniform $L^\infty$
   bound (`uniform_rs_linfty_bound`), Wirtinger's inequality (`wirtinger_periodic`) on side 1,
   and resonant Fourier mode isolation on side 2.
2. **Generalized LLE ($\sigma \ge 0$) and Fabry-Perot ($\sigma = 1$) triviality bands**:
   using the detuning shift $\alpha_{RS} = \alpha - \frac{\sigma}{\pi}\|\psi\|^2$ and
   $0 \le \frac{\sigma}{\pi}\|\psi\|^2 \le 2\sigma F^2$, the triviality thresholds extend to
   $[\alpha_{\sigma\star}, \alpha_\sigma^\star]$ for all $\sigma \ge 0$ and in particular
   $\sigma = 1$.

## Main declarations

- `rs_lle_triviality_outside_band`: Proposition `prop:1443` for $\sigma = 0$.
- `exists_triviality_thresholds_outside_band`: Proposition `prop:1443` for general $\sigma \ge 0$.
- `exists_triviality_thresholds_outside_band_fp`: Proposition `prop:1443` for the Fabry-Perot
  resonator ($\sigma = 1$).

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:1443`.

## Formalization notes

Regarding the intermediate inequality in the proof of Proposition `prop:1443` for $\beta > 0$
(`article_1.tex:572`), the final merged thresholds $\alpha_{1\star} = \alpha_{0\star} - 2F^2$
and $\alpha_1^\star = \alpha_0^\star$ (`article_1.tex:578--580`) are exact; see
`Papers/arxiv_2502_02136/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2502_02136/Errata.lean`.
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory Set

/-! ### 1. Side-2 Triviality via Resonant Mode Isolation -/

private lemma rs_lle_side2_flat {β F M : ℝ} (hβ : β ≠ 0) (hF : 0 < F) (hM : 0 < M)
    (hunif : ∀ (α_RS : ℝ) (ψ : ℝ → ℂ), IsSteadyStateLLE β α_RS 0 F ψ → ∀ θ : ℝ, ‖ψ θ‖ ≤ M) :
    ∃ K₂ > 0, ∀ (α_RS : ℝ) (ψ : ℝ → ℂ),
      IsSteadyStateLLE β α_RS 0 F ψ → |β| * K₂ < β * α_RS → IsFlatSolution ψ := by
  let _ : Fact (0 < Real.pi - -Real.pi) := ⟨by linarith [Real.pi_pos]⟩
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  set C_res : ℝ := (M + 2 * F) * M + (2 * F) ^ 2
  have hC_pos : 0 < C_res := by positivity
  set δ_target : ℝ := min (1 / 4) (1 / (10 * C_res * F + 1))
  have hδ_pos : 0 < δ_target := by positivity
  set m_req : ℕ :=
    max 4 (max (Nat.ceil (Real.sqrt (4 * (M * F ^ 2 + F) / (|β| * δ_target))))
      (Nat.ceil ((132 * M * F ^ 2 / (|β| * δ_target)) ^ 2)))
  have hm_req_ge4 : 4 ≤ m_req := le_max_left _ _
  have hm_req_pos : (0 : ℝ) < (m_req : ℝ) := Nat.cast_pos.mpr (by omega)
  set K₂ : ℝ := (|β| / 2) * (m_req : ℝ) ^ 2 + 1
  refine ⟨K₂, by positivity, fun α_RS ψ hψ hside2 ↦ ?_⟩
  by_contra hnot_flat
  have hd_energy_pos : 0 < energyNormSq (deriv ψ) := by
    refine lt_of_le_of_ne (energyNormSq_nonneg _) fun h0 ↦ hnot_flat ?_
    exact isFlatSolution_of_energyNormSq_deriv_eq_zero hψ.1 hψ.2.1 h0.symm
  have hcont_norm : Continuous (fun θ : ℝ ↦ ‖ψ θ‖) := continuous_norm.comp hψ.2.1.continuous
  obtain ⟨θ_max, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩⟩ : (Set.Icc (-Real.pi) Real.pi).Nonempty)
    hcont_norm.continuousOn
  set M_sup : ℝ := ‖ψ θ_max‖
  have hM_nn : 0 ≤ M_sup := norm_nonneg _
  have hbound_all : ∀ θ : ℝ, ‖ψ θ‖ ≤ M_sup := by
    intro θ
    obtain ⟨θ₀, hθ₀, hsh⟩ := periodic_shift_Icc hψ.1 θ
    rw [hsh]; exact hmax hθ₀
  have hsup_ge1 : 1 ≤ M_sup := by
    have hdiff_est := (rs_lle_diff_ode_estimates hβ hM_nn hψ hbound_all).1
    by_contra hlt
    push Not at hlt
    have hM_sq : M_sup ^ 2 < 1 := by nlinarith only [hM_nn, hlt]
    have hstrict : M_sup ^ 2 * energyNormSq (deriv ψ) < energyNormSq (deriv ψ) := by
      nlinarith only [hM_sq, hd_energy_pos]
    linarith only [hdiff_est, hstrict]
  set μ : ℝ := 2 * α_RS / β
  have hμ_pos : 0 < μ := by
    have hβα : 0 < β * α_RS := lt_trans (by positivity) hside2
    dsimp only [μ]
    rcases lt_trichotomy β 0 with hβn | rfl | hβp
    · exact div_pos_of_neg_of_neg (by nlinarith only [hβα, hβn]) hβn
    · exact absurd rfl hβ
    · exact div_pos (by nlinarith only [hβα, hβp]) hβp
  have hμ_eq : |μ| = 2 * |α_RS| / |β| := by
    dsimp only [μ]; rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hα_ge : |β| * K₂ < |β| * |α_RS| := by
    have h1 : |β * α_RS| = |β| * |α_RS| := abs_mul β α_RS
    have h2 : β * α_RS ≤ |β * α_RS| := le_abs_self _
    linarith only [hside2, h1, h2]
  have hα_gt_K₂ : K₂ < |α_RS| := (mul_lt_mul_iff_right₀ hβ_pos).mp hα_ge
  have hμ_ge : (m_req : ℝ) ^ 2 ≤ μ := by
    have h1 : (|β| / 2) * (m_req : ℝ) ^ 2 ≤ |α_RS| := by
      dsimp only [K₂] at hα_gt_K₂
      linarith only [hα_gt_K₂]
    rw [← abs_of_pos hμ_pos, hμ_eq, le_div_iff₀ hβ_pos]
    linarith only [h1]
  have hμ_ge4 : 4 ≤ μ := by
    have : (4 : ℝ) ≤ (m_req : ℝ) := by exact_mod_cast hm_req_ge4
    nlinarith only [hμ_ge, this]
  obtain ⟨hm_ge2, hn₀_lo, _, hnonres⟩ := resonant_nonres_sum_bound hμ_ge4
  set m : ℕ := Nat.floor (Real.sqrt μ)
  set n₀ : ℤ := if μ ≤ (m : ℝ) ^ 2 + (m : ℝ) + 1 / 2 then (m : ℤ) else (m + 1 : ℤ)
  have hm_ge_req : m_req ≤ m := by
    rw [Nat.le_floor_iff (Real.sqrt_nonneg μ)]
    calc
      (m_req : ℝ) = Real.sqrt ((m_req : ℝ) ^ 2) := (Real.sqrt_sq hm_req_pos.le).symm
      _ ≤ Real.sqrt μ := Real.sqrt_le_sqrt hμ_ge
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrtm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  obtain ⟨hfc_nz, hfc_zero⟩ :=
    fourierCoeffOnPeriodic_rs_lle_norm_bounds hF hM.le hψ (hunif α_RS ψ hψ)
  have hα_ne : α_RS ≠ 0 := by
    intro h0; simp [h0] at hside2; linarith [mul_pos hβ_pos (show 0 < K₂ by positivity)]
  have hc0_le : ‖fourierCoeffOnPeriodic ψ 0‖ ≤ δ_target / 2 := by
    have h1 : Real.sqrt (4 * (M * F ^ 2 + F) / (|β| * δ_target)) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans
        (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans hm_ge_req)))
    have h2 : 4 * (M * F ^ 2 + F) / (|β| * δ_target) ≤ (m : ℝ) ^ 2 := by
      calc
        4 * (M * F ^ 2 + F) / (|β| * δ_target) =
            Real.sqrt (4 * (M * F ^ 2 + F) / (|β| * δ_target)) ^ 2 :=
              (Real.sq_sqrt (by positivity)).symm
        _ ≤ (m : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (4 * (M * F ^ 2 + F) / (|β| * δ_target))]
    have h3 : (|β| / 2) * (m : ℝ) ^ 2 ≤ |α_RS| := by
      have hm_fl : (m : ℝ) ≤ Real.sqrt μ := Nat.floor_le (Real.sqrt_nonneg μ)
      have hsq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have : (m : ℝ) ^ 2 ≤ μ := by nlinarith only [hm_fl, hsq, hm_nn]
      rw [← abs_of_pos hμ_pos, hμ_eq, le_div_iff₀ hβ_pos] at this
      linarith only [this]
    have h4 : 2 * (M * F ^ 2 + F) ≤ δ_target * |α_RS| := by
      have h5 : 4 * (M * F ^ 2 + F) ≤ (m : ℝ) ^ 2 * (|β| * δ_target) :=
        (div_le_iff₀ (by positivity)).mp h2
      nlinarith only [h3, h5, hδ_pos]
    calc
      ‖fourierCoeffOnPeriodic ψ 0‖ ≤ (M * F ^ 2 + F) / |α_RS| := hfc_zero hα_ne
      _ ≤ δ_target / 2 := by
          rw [div_le_div_iff₀ (abs_pos.mpr hα_ne) (by norm_num)]
          linarith
  have hsumm := summable_fourierCoeffOnPeriodic_norm hψ.1 (hψ.2.1.of_le one_le_two)
  let g : ℤ → ℝ := fun n ↦
    if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else ‖fourierCoeffOnPeriodic ψ n‖
  have hg_sum : Summable g :=
    Summable.of_nonneg_of_le
      (fun n ↦ by dsimp only [g]; split_ifs; · exact le_rfl
                  · exact norm_nonneg _)
      (fun n ↦ by dsimp only [g]; split_ifs; · exact norm_nonneg _
                  · exact le_rfl) hsumm
  have hnonres_le : ∑' n : ℤ, g n ≤ δ_target / 2 := by
    have hscale_div : ∀ n : ℤ, n ≠ 0 → n ≠ n₀ → n ≠ -n₀ →
        (‖fourierCoeffOnPeriodic ψ n‖ / (2 * M * F ^ 2 / |β|)) ≤ 1 / |μ - (n : ℝ) ^ 2| := by
      intro n hn0 hnp hnm
      have hdiff_eq : α_RS - β / 2 * (n : ℝ) ^ 2 = (β / 2) * (μ - (n : ℝ) ^ 2) := by
        dsimp only [μ]; field_simp [hβ]
      have habs_eq : |α_RS - β / 2 * (n : ℝ) ^ 2| = (|β| / 2) * |μ - (n : ℝ) ^ 2| := by
        rw [hdiff_eq, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hμ_ne : μ - (n : ℝ) ^ 2 ≠ 0 := by
        intro h0
        have heq : (n : ℝ) ^ 2 = μ := by linarith only [h0]
        have hm_fl : (m : ℝ) ≤ Real.sqrt μ := Nat.floor_le (Real.sqrt_nonneg μ)
        have hsqrt_sq : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ_pos.le
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hm1 : (m : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := by nlinarith only [hm_fl, hsqrt_sq, heq, hm_nn]
        have hm2 : (n : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
          have hlt_fl : Real.sqrt μ < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          nlinarith only [hlt_fl, hsqrt_sq, heq, Real.sqrt_nonneg μ, hm_nn]
        set k : ℕ := Int.natAbs n
        have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hnk : (n : ℝ) ^ 2 = (k : ℝ) ^ 2 := by
          have habs : |(n : ℝ)| = (k : ℝ) := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
          rw [← sq_abs (n : ℝ), habs]
        rw [hnk] at hm1 hm2
        have hk_cases : k = m ∨ k = m + 1 := by
          have hlo : m ≤ k := by
            exact_mod_cast (by nlinarith only [hm1, hm_nn, hk_nn] : (m : ℝ) ≤ (k : ℝ))
          have hhi : k < m + 2 := by
            exact_mod_cast (by nlinarith only [hm2, hm_nn, hk_nn] : (k : ℝ) < (m : ℝ) + 2)
          omega
        have hm2_r : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge2
        dsimp only [n₀] at hnp hnm
        split_ifs at hnp hnm with hle
        · rcases hk_cases with hkm | hkm
          · omega
          · have heq' : ((m + 1 : ℕ) : ℝ) ^ 2 = μ := by
              have : ((m + 1 : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkm.symm
              rw [this, ← hnk, ← heq]
            push_cast at hle heq'
            nlinarith only [hle, heq', hm2_r]
        · rcases hk_cases with hkm | hkm
          · have heq' : (m : ℝ) ^ 2 = μ := by
              have : (m : ℝ) = (k : ℝ) := by exact_mod_cast hkm.symm
              rw [this, ← hnk, ← heq]
            linarith only [hle, heq', hm2_r]
          · omega
      have hden_ge : (|β| / 2) * |μ - (n : ℝ) ^ 2| ≤
          ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ :=
        habs_eq ▸ (norm_one_add_I_mul_ge _).2
      have h1 := hfc_nz n hn0
      rw [div_le_iff₀ (by positivity)]
      calc
        ‖fourierCoeffOnPeriodic ψ n‖ ≤ M * F ^ 2 /
            ‖(1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n : ℝ) ^ 2 : ℝ) : ℂ)‖ := h1
        _ ≤ M * F ^ 2 / ((|β| / 2) * |μ - (n : ℝ) ^ 2|) :=
            div_le_div_of_nonneg_left (by positivity)
              (mul_pos (by positivity) (abs_pos.mpr hμ_ne)) hden_ge
        _ = 1 / |μ - (n : ℝ) ^ 2| * (2 * M * F ^ 2 / |β|) := by
            field_simp [hβ_pos.ne', hμ_ne]
    have hnr := hnonres (fun n ↦ ‖fourierCoeffOnPeriodic ψ n‖ / (2 * M * F ^ 2 / |β|))
      (fun _ ↦ by positivity) (hsumm.div_const _) hscale_div
    have hif_eq : (fun n : ℤ ↦
        if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0
        else ‖fourierCoeffOnPeriodic ψ n‖ / (2 * M * F ^ 2 / |β|)) =
        fun n ↦ g n / (2 * M * F ^ 2 / |β|) := by
      ext n; dsimp only [g]; split_ifs <;> ring
    rw [hif_eq, tsum_div_const] at hnr
    have hnr2 : ∑' n : ℤ, g n ≤ (33 / Real.sqrt (m : ℝ)) * (2 * M * F ^ 2 / |β|) :=
      (div_le_iff₀ (by positivity)).mp hnr
    have h1 : 132 * M * F ^ 2 / (|β| * δ_target) ≤ Real.sqrt (m : ℝ) := by
      have hc : (132 * M * F ^ 2 / (|β| * δ_target)) ^ 2 ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans
          (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hm_ge_req)))
      have hnn : 0 ≤ 132 * M * F ^ 2 / (|β| * δ_target) := by positivity
      calc
        132 * M * F ^ 2 / (|β| * δ_target) =
            Real.sqrt ((132 * M * F ^ 2 / (|β| * δ_target)) ^ 2) :=
              (Real.sqrt_sq hnn).symm
        _ ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hc
    have h2 : 132 * M * F ^ 2 ≤ δ_target * (|β| * Real.sqrt (m : ℝ)) := by
      have h3 := (div_le_iff₀ (by positivity)).mp h1
      linarith only [h3]
    calc
      ∑' n : ℤ, g n ≤ (33 / Real.sqrt (m : ℝ)) * (2 * M * F ^ 2 / |β|) := hnr2
      _ = (2 * M * F ^ 2 / |β|) * (33 / Real.sqrt (m : ℝ)) := by ring
      _ ≤ δ_target / 2 := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith only [h2]
  set a : ℂ := fourierCoeffOnPeriodic ψ n₀
  set b : ℂ := fourierCoeffOnPeriodic ψ (-n₀)
  let ψ_res : ℝ → ℂ := fun θ ↦
    a * fourier n₀ (θ : AddCircle (Real.pi - -Real.pi)) +
    b * fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi))
  have ha_le : ‖a‖ ≤ F := fourierCoeffOnPeriodic_norm_le_F hF hψ n₀
  have hb_le : ‖b‖ ≤ F := fourierCoeffOnPeriodic_norm_le_F hF hψ (-n₀)
  have hres_bound : ∀ θ : ℝ, ‖ψ_res θ‖ ≤ 2 * F := by
    intro θ
    dsimp only [ψ_res]
    calc
      ‖a * fourier n₀ (θ : AddCircle (Real.pi - -Real.pi)) +
          b * fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi))‖
        ≤ ‖a * fourier n₀ (θ : AddCircle (Real.pi - -Real.pi))‖ +
            ‖b * fourier (-n₀) (θ : AddCircle (Real.pi - -Real.pi))‖ :=
          norm_add_le _ _
      _ = ‖a‖ + ‖b‖ := by
          simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
      _ ≤ 2 * F := by linarith
  have hdiff_bound : ∀ θ : ℝ, ‖ψ θ - ψ_res θ‖ ≤ δ_target := by
    intro θ
    have hper' : Function.Periodic ψ (Real.pi - -Real.pi) := by
      simpa only [sub_neg_eq_add, ← two_mul] using hψ.1
    let f : C(AddCircle (Real.pi - -Real.pi), ℂ) :=
      ⟨hper'.lift, continuous_coinduced_dom.mpr hψ.2.1.continuous⟩
    have hcoeff : ∀ n : ℤ, fourierCoeff f n = fourierCoeffOnPeriodic ψ n := by
      intro n
      have hT' : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [fourierCoeff_eq_intervalIntegral f n (-Real.pi), fourierCoeffOnPeriodic_eq_integral,
        Complex.real_smul]
      congr 1
      · rw [hT']
      · have hadd : -Real.pi + (Real.pi - -Real.pi) = Real.pi := by ring
        rw [hadd]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp [f, Function.Periodic.lift_coe]
    have hsum_f : Summable (fourierCoeff f) :=
      (by simpa only [hcoeff] using hsumm : Summable (fun n ↦ ‖fourierCoeff f n‖)).of_norm
    have hpt := has_pointwise_sum_fourier_series_of_summable hsum_f
      (θ : AddCircle (Real.pi - -Real.pi))
    simp only [f, ContinuousMap.coe_mk, Function.Periodic.lift_coe, smul_eq_mul] at hpt
    let rem : ℤ → ℂ := fun n ↦
      if n = 0 ∨ n = n₀ ∨ n = -n₀ then 0 else
        fourierCoeffOnPeriodic ψ n * fourier n (θ : AddCircle (Real.pi - -Real.pi))
    have hrem_norm : ∀ n : ℤ, ‖rem n‖ = g n := by
      intro n; dsimp only [rem, g]; split_ifs
      · simp
      · simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have hrem_summ : Summable rem :=
      Summable.of_norm (by simpa only [hrem_norm] using hg_sum)
    have hfin_summ : Summable (fun n : ℤ ↦
        if n = 0 ∨ n = n₀ ∨ n = -n₀ then
          fourierCoeffOnPeriodic ψ n * fourier n (θ : AddCircle (Real.pi - -Real.pi)) else 0) :=
      summable_of_ne_finset_zero (s := {0, n₀, -n₀}) fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2.1, hn.2.2]
    have hsplit_pt :
        ψ θ = (fourierCoeffOnPeriodic ψ 0 + ψ_res θ) + ∑' n : ℤ, rem n := by
      have hts := hpt.tsum_eq
      change ∑' n : ℤ,
        fourierCoeff f n * fourier n (θ : AddCircle (Real.pi - -Real.pi)) = ψ θ at hts
      simp only [hcoeff] at hts
      rw [← hts]
      have hdec : (fun n : ℤ ↦
            fourierCoeffOnPeriodic ψ n * fourier n (θ : AddCircle (Real.pi - -Real.pi))) =
          fun n ↦ (if n = 0 ∨ n = n₀ ∨ n = -n₀ then
            fourierCoeffOnPeriodic ψ n * fourier n (θ : AddCircle (Real.pi - -Real.pi)) else 0) +
            rem n := by
        ext n; dsimp only [rem]; split_ifs <;> ring
      rw [hdec, hfin_summ.tsum_add hrem_summ]
      congr 1
      rw [tsum_eq_sum (s := {0, n₀, -n₀}) fun n hn ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
        simp [hn.1, hn.2.1, hn.2.2]]
      have h01 : (0 : ℤ) ∉ ({n₀, -n₀} : Finset ℤ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]; omega
      have h12 : n₀ ∉ ({-n₀} : Finset ℤ) := by
        simp only [Finset.mem_singleton]; omega
      rw [Finset.sum_insert h01, Finset.sum_insert h12, Finset.sum_singleton]
      simp only [true_or, or_true, ↓reduceIte, fourier_zero, mul_one]
      dsimp only [ψ_res, a, b]
    have hsub_eq : ψ θ - ψ_res θ = fourierCoeffOnPeriodic ψ 0 + ∑' n : ℤ, rem n := by
      linear_combination hsplit_pt
    rw [hsub_eq]
    calc
      ‖fourierCoeffOnPeriodic ψ 0 + ∑' n : ℤ, rem n‖
        ≤ ‖fourierCoeffOnPeriodic ψ 0‖ + ‖∑' n : ℤ, rem n‖ := norm_add_le _ _
      _ ≤ ‖fourierCoeffOnPeriodic ψ 0‖ + ∑' n : ℤ, ‖rem n‖ :=
          add_le_add_right (norm_tsum_le_tsum_norm hrem_summ.norm) _
      _ = ‖fourierCoeffOnPeriodic ψ 0‖ + ∑' n : ℤ, g n := by simp only [hrem_norm]
      _ ≤ δ_target := by linarith
  have hcub_diff_bound : ∀ k : ℤ,
      ‖fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) k -
        fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) k‖ ≤
        C_res * δ_target := by
    intro k
    have hcont1 : Continuous (fun θ : ℝ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) :=
      (Complex.continuous_ofReal.comp ((continuous_norm.comp hψ.2.1.continuous).pow 2)).mul
        hψ.2.1.continuous
    have hres_cont : Continuous ψ_res :=
      (continuous_const.mul ((map_continuous _).comp (AddCircle.continuous_mk' _))).add
        (continuous_const.mul ((map_continuous _).comp (AddCircle.continuous_mk' _)))
    have hcont2 : Continuous (fun θ : ℝ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) :=
      (Complex.continuous_ofReal.comp ((continuous_norm.comp hres_cont).pow 2)).mul hres_cont
    rw [← fourierCoeffOnPeriodic_sub hcont1 hcont2 k]
    refine fourierCoeffOnPeriodic_norm_le_bound (hcont1.sub hcont2) (fun θ _ ↦ ?_) k
    simp only [Pi.sub_apply]
    have hdecomp :
        ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ - ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ =
          ((‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ θ +
            ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * (ψ θ - ψ_res θ) := by
      push_cast; ring
    rw [hdecomp]
    have h1 : |‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2| ≤ δ_target * (M + 2 * F) := by
      have hfac : ‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2 =
          (‖ψ θ‖ - ‖ψ_res θ‖) * (‖ψ θ‖ + ‖ψ_res θ‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      have hd1 : |‖ψ θ‖ - ‖ψ_res θ‖| ≤ δ_target :=
        (abs_norm_sub_norm_le _ _).trans (hdiff_bound θ)
      have hd2 : ‖ψ θ‖ + ‖ψ_res θ‖ ≤ M + 2 * F := by
        linarith only [hunif α_RS ψ hψ θ, hres_bound θ]
      exact mul_le_mul hd1 hd2 (add_nonneg (norm_nonneg _) (norm_nonneg _)) hδ_pos.le
    calc
      ‖((‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ θ +
          ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * (ψ θ - ψ_res θ)‖
        ≤ ‖((‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ θ‖ +
            ‖((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * (ψ θ - ψ_res θ)‖ := norm_add_le _ _
      _ = |‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2| * ‖ψ θ‖ + ‖ψ_res θ‖ ^ 2 * ‖ψ θ - ψ_res θ‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sq_nonneg ‖ψ_res θ‖)]
      _ ≤ (δ_target * (M + 2 * F)) * M + (2 * F) ^ 2 * δ_target := by
          have h2 : |‖ψ θ‖ ^ 2 - ‖ψ_res θ‖ ^ 2| * ‖ψ θ‖ ≤ (δ_target * (M + 2 * F)) * M :=
            mul_le_mul h1 (hunif α_RS ψ hψ θ) (norm_nonneg _) (by positivity)
          have h3 : ‖ψ_res θ‖ ^ 2 * ‖ψ θ - ψ_res θ‖ ≤ (2 * F) ^ 2 * δ_target :=
            mul_le_mul (by nlinarith only [hres_bound θ, norm_nonneg (ψ_res θ)])
              (hdiff_bound θ) (norm_nonneg _) (by positivity)
          linarith only [h2, h3]
      _ = C_res * δ_target := by dsimp only [C_res]; ring
  have hCδF : C_res * δ_target * F ≤ 1 / 10 := by
    have h1 : δ_target ≤ 1 / (10 * C_res * F + 1) := min_le_right _ _
    have h2 : δ_target * (10 * C_res * F + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  have ha_small : ‖a‖ ≤ 1 / 3 := by
    have heq := fourierCoeffOnPeriodic_rs_lle_eq hψ n₀
    rw [ite_eq_right (by omega : n₀ ≠ 0), add_zero] at heq
    have hmul := congrArg (fun z : ℂ ↦ (z * star a).re) heq
    have ha_star : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hlhs :
        (((1 : ℂ) + Complex.I * ((α_RS - β / 2 * (n₀ : ℝ) ^ 2 : ℝ) : ℂ)) * a * star a).re =
          ‖a‖ ^ 2 := by
      rw [mul_assoc, ha_star]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_mul,
        Complex.add_im, Complex.one_im, zero_add]
      ring
    set Δp : ℂ := fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) n₀ -
      fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) n₀
    have hres_p := resonant_cubic_coeff_plus a b hn₀_lo
    have hrhs :
        (Complex.I * fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) n₀ *
          star a).re = (Complex.I * Δp * star a).re := by
      have hdecomp : fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) n₀ =
          (((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * a) + Δp := by
        dsimp only [Δp] at *
        have hres_p' :
            fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) n₀ =
              (((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * a) := hres_p
        linear_combination hres_p'
      rw [hdecomp]
      have hring :
          Complex.I * ((((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * a) + Δp) * star a =
            Complex.I * (((‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 : ℝ) : ℂ) * (a * star a)) +
              Complex.I * Δp * star a := by ring
      rw [hring, ha_star, Complex.add_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, zero_sub,
        zero_add]
    rw [hlhs, hrhs] at hmul
    have hΔp_le : (Complex.I * Δp * star a).re ≤ 1 / 10 := by
      calc
        (Complex.I * Δp * star a).re ≤ ‖Complex.I * Δp * star a‖ := Complex.re_le_norm _
        _ = ‖Δp‖ * ‖a‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul, norm_star]
        _ ≤ (C_res * δ_target) * F :=
            mul_le_mul (hcub_diff_bound n₀) ha_le (norm_nonneg _) (by positivity)
        _ ≤ 1 / 10 := hCδF
    nlinarith [norm_nonneg a]
  have hb_small : ‖b‖ ≤ 1 / 3 := by
    have heq := fourierCoeffOnPeriodic_rs_lle_eq hψ (-n₀)
    rw [ite_eq_right (by omega : -n₀ ≠ 0), add_zero] at heq
    have hmul := congrArg (fun z : ℂ ↦ (z * star b).re) heq
    have hb_star : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hlhs :
        (((1 : ℂ) + Complex.I * ((α_RS - β / 2 * ((-n₀ : ℤ) : ℝ) ^ 2 : ℝ) : ℂ)) * b *
          star b).re = ‖b‖ ^ 2 := by
      rw [mul_assoc, hb_star]
      simp only [Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, one_mul,
        Complex.add_im, Complex.one_im, zero_add]
      ring
    set Δm : ℂ := fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) (-n₀) -
      fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) (-n₀)
    have hres_m := resonant_cubic_coeff_minus a b hn₀_lo
    have hrhs :
        (Complex.I * fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) (-n₀) *
          star b).re = (Complex.I * Δm * star b).re := by
      have hdecomp : fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ θ‖ ^ 2 : ℝ) : ℂ) * ψ θ) (-n₀) =
          (((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * b) + Δm := by
        dsimp only [Δm] at *
        have hres_m' :
            fourierCoeffOnPeriodic (fun θ ↦ ((‖ψ_res θ‖ ^ 2 : ℝ) : ℂ) * ψ_res θ) (-n₀) =
              (((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * b) := hres_m
        linear_combination hres_m'
      rw [hdecomp]
      have hring :
          Complex.I * ((((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * b) + Δm) * star b =
            Complex.I * (((2 * ‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) * (b * star b)) +
              Complex.I * Δm * star b := by ring
      rw [hring, hb_star, Complex.add_re]
      simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, mul_zero, add_zero, sub_zero, zero_sub,
        zero_add]
    rw [hlhs, hrhs] at hmul
    have hΔm_le : (Complex.I * Δm * star b).re ≤ 1 / 10 := by
      calc
        (Complex.I * Δm * star b).re ≤ ‖Complex.I * Δm * star b‖ := Complex.re_le_norm _
        _ = ‖Δm‖ * ‖b‖ := by
            simp only [norm_mul, Complex.norm_I, one_mul, norm_star]
        _ ≤ (C_res * δ_target) * F :=
            mul_le_mul (hcub_diff_bound (-n₀)) hb_le (norm_nonneg _) (by positivity)
        _ ≤ 1 / 10 := hCδF
    nlinarith [norm_nonneg b]
  have hmax_lt1 : M_sup < 1 := by
    have h1 : ‖ψ θ_max‖ ≤ ‖ψ_res θ_max‖ + ‖ψ θ_max - ψ_res θ_max‖ := by
      calc
        ‖ψ θ_max‖ = ‖ψ_res θ_max + (ψ θ_max - ψ_res θ_max)‖ := by congr 1; ring
        _ ≤ ‖ψ_res θ_max‖ + ‖ψ θ_max - ψ_res θ_max‖ := norm_add_le _ _
    have h2 : ‖ψ_res θ_max‖ ≤ ‖a‖ + ‖b‖ := by
      dsimp only [ψ_res]
      calc
        ‖a * fourier n₀ (θ_max : AddCircle (Real.pi - -Real.pi)) +
            b * fourier (-n₀) (θ_max : AddCircle (Real.pi - -Real.pi))‖
          ≤ ‖a * fourier n₀ (θ_max : AddCircle (Real.pi - -Real.pi))‖ +
              ‖b * fourier (-n₀) (θ_max : AddCircle (Real.pi - -Real.pi))‖ :=
            norm_add_le _ _
        _ = ‖a‖ + ‖b‖ := by
            simp only [norm_mul, fourier_apply, Circle.norm_coe, mul_one]
    have h3 : δ_target ≤ 1 / 4 := min_le_left _ _
    linarith [hdiff_bound θ_max]
  linarith

/-! ### 2. Main Parameter-Band Triviality Theorems (`prop:1443`) -/

/-- Proposition `prop:1443` (ring-shaped LLE case $\sigma = 0$): for any dispersion $\beta \ne 0$
and driving amplitude $F > 0$, there exist thresholds $\alpha_{0\star} < 0 < \alpha_0^\star$
depending only on $\beta$ and $F$ such that every steady-state solution $\psi$ to the
ring-shaped LLE ($\sigma = 0$) with
$\mathrm{sign}(-\beta)\,\alpha_{RS} \notin [\alpha_{0\star}, \alpha_0^\star]$ is spatially
constant (`IsFlatSolution`). -/
theorem rs_lle_triviality_outside_band {β F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) :
    ∃ α₀_star > 0, ∃ α₀_substar < 0,
      ∀ (α_RS : ℝ) (ψ : ℝ → ℂ),
        IsSteadyStateLLE β α_RS 0 F ψ →
        (SignType.sign (-β) : ℝ) * α_RS ∉ Set.Icc α₀_substar α₀_star →
        IsFlatSolution ψ := by
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  obtain ⟨M, hM_pos, hunif⟩ := uniform_rs_linfty_bound hβ hF
  obtain ⟨K₂, hK₂_pos, hside2⟩ := rs_lle_side2_flat hβ hF hM_pos hunif
  set α₀_star : ℝ := 3 * M ^ 2 + 1
  set α₀_substar : ℝ := -K₂
  refine ⟨α₀_star, by positivity, α₀_substar, by linarith, fun α_RS ψ hψ hout ↦ ?_⟩
  simp only [Set.mem_Icc, not_and_or, not_le] at hout
  rcases hout with hlow | hhigh
  · have hprod : |β| * K₂ < β * α_RS := by
      rcases lt_trichotomy β 0 with hβn | rfl | hβp
      · have hsign : (SignType.sign (-β) : ℝ) = 1 := by
          rw [sign_pos (by linarith)]; norm_num
        rw [hsign, one_mul] at hlow
        rw [abs_of_neg hβn]
        dsimp only [α₀_substar] at hlow
        nlinarith
      · exact absurd rfl hβ
      · have hsign : (SignType.sign (-β) : ℝ) = -1 := by
          rw [sign_neg (by linarith)]; norm_num
        rw [hsign, neg_one_mul] at hlow
        rw [abs_of_pos hβp]
        dsimp only [α₀_substar] at hlow
        nlinarith
    exact hside2 α_RS ψ hψ hprod
  · have hwirt := wirtinger_periodic hψ.1 hψ.2.1
    have hest := rs_lle_diff_ode_estimates hβ hM_pos.le hψ (hunif α_RS ψ hψ)
    have hd_zero : energyNormSq (deriv ψ) = 0 := by
      refine le_antisymm ?_ (energyNormSq_nonneg _)
      rcases lt_trichotomy β 0 with hβn | rfl | hβp
      · have hsign : (SignType.sign (-β) : ℝ) = 1 := by
          rw [sign_pos (by linarith)]; norm_num
        rw [hsign, one_mul] at hhigh
        have h1 := hest.2.2
        have h2 : (-β / 2) * energyNormSq (deriv ψ) ≤
            -(β / 2) * energyNormSq (deriv (deriv ψ)) := by nlinarith
        have h3 : (3 * M ^ 2 + 1) * energyNormSq (deriv ψ) ≤
            α_RS * energyNormSq (deriv ψ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [α₀_star] at hhigh; linarith)
            (energyNormSq_nonneg _)
        nlinarith [energyNormSq_nonneg (deriv ψ)]
      · exact absurd rfl hβ
      · have hsign : (SignType.sign (-β) : ℝ) = -1 := by
          rw [sign_neg (by linarith)]; norm_num
        rw [hsign, neg_one_mul] at hhigh
        have h1 := hest.2.1
        have h2 : (β / 2) * energyNormSq (deriv ψ) ≤
            (β / 2) * energyNormSq (deriv (deriv ψ)) := by nlinarith
        have h3 : (3 * M ^ 2 + 1) * energyNormSq (deriv ψ) ≤
            -α_RS * energyNormSq (deriv ψ) :=
          mul_le_mul_of_nonneg_right (by dsimp only [α₀_star] at hhigh; linarith)
            (energyNormSq_nonneg _)
        nlinarith [energyNormSq_nonneg (deriv ψ)]
    exact isFlatSolution_of_energyNormSq_deriv_eq_zero hψ.1 hψ.2.1 hd_zero

/-- Proposition `prop:1443` (general $\sigma \ge 0$): for any dispersion $\beta \ne 0$, nonlocal
coupling $\sigma \ge 0$, and driving amplitude $F > 0$, there exist thresholds
$\alpha_{\sigma\star} < 0 < \alpha_\sigma^\star$ depending only on $\beta, \sigma, F$ such that
every steady-state solution $\psi$ to the generalized LLE with
$\mathrm{sign}(-\beta)\,\alpha \notin [\alpha_{\sigma\star}, \alpha_\sigma^\star]$ is
spatially constant (`IsFlatSolution`). -/
theorem exists_triviality_thresholds_outside_band {β σ F : ℝ} (hβ : β ≠ 0) (hσ : 0 ≤ σ)
    (hF : 0 < F) :
    ∃ α_star > 0, ∃ α_substar < 0,
      ∀ (α : ℝ) (ψ : ℝ → ℂ),
        IsSteadyStateLLE β α σ F ψ →
        (SignType.sign (-β) : ℝ) * α ∉ Set.Icc α_substar α_star →
        IsFlatSolution ψ := by
  obtain ⟨α₀_star, hα₀_pos, α₀_substar, hα₀_neg, hrs_triv⟩ :=
    rs_lle_triviality_outside_band hβ hF
  rcases lt_trichotomy β 0 with hβn | rfl | hβp
  · have hsign : (SignType.sign (-β) : ℝ) = 1 := by
      rw [sign_pos (by linarith)]; norm_num
    refine ⟨α₀_star + 2 * σ * F ^ 2, by positivity, α₀_substar, hα₀_neg, fun α ψ hψ hout ↦ ?_⟩
    have hnl : 0 ≤ σ / Real.pi * energyNormSq ψ ∧
        σ / Real.pi * energyNormSq ψ ≤ 2 * σ * F ^ 2 := by
      refine ⟨mul_nonneg (div_nonneg hσ Real.pi_pos.le) (energyNormSq_nonneg ψ), ?_⟩
      have hl2 := steady_state_l2_bound_sq hF hψ
      calc
        σ / Real.pi * energyNormSq ψ ≤ σ / Real.pi * (2 * Real.pi * F ^ 2) :=
          mul_le_mul_of_nonneg_left hl2 (div_nonneg hσ Real.pi_pos.le)
        _ = 2 * σ * F ^ 2 := by field_simp [Real.pi_ne_zero]
    refine hrs_triv (α - σ / Real.pi * energyNormSq ψ) ψ hψ.to_rs_lle ?_
    rw [hsign, one_mul] at hout ⊢
    simp only [Set.mem_Icc, not_and_or, not_le] at hout ⊢
    rcases hout with hlow | hhigh
    · left; linarith
    · right; linarith
  · exact absurd rfl hβ
  · have hsign : (SignType.sign (-β) : ℝ) = -1 := by
      rw [sign_neg (by linarith)]; norm_num
    refine ⟨α₀_star, hα₀_pos, α₀_substar - 2 * σ * F ^ 2,
      by linarith [show 0 ≤ 2 * σ * F ^ 2 by positivity], fun α ψ hψ hout ↦ ?_⟩
    have hnl : 0 ≤ σ / Real.pi * energyNormSq ψ ∧
        σ / Real.pi * energyNormSq ψ ≤ 2 * σ * F ^ 2 := by
      refine ⟨mul_nonneg (div_nonneg hσ Real.pi_pos.le) (energyNormSq_nonneg ψ), ?_⟩
      have hl2 := steady_state_l2_bound_sq hF hψ
      calc
        σ / Real.pi * energyNormSq ψ ≤ σ / Real.pi * (2 * Real.pi * F ^ 2) :=
          mul_le_mul_of_nonneg_left hl2 (div_nonneg hσ Real.pi_pos.le)
        _ = 2 * σ * F ^ 2 := by field_simp [Real.pi_ne_zero]
    refine hrs_triv (α - σ / Real.pi * energyNormSq ψ) ψ hψ.to_rs_lle ?_
    rw [hsign, neg_one_mul] at hout ⊢
    simp only [Set.mem_Icc, not_and_or, not_le] at hout ⊢
    rcases hout with hlow | hhigh
    · left; linarith
    · right; linarith

/-- Proposition `prop:1443` specialized to the Fabry-Perot resonator ($\sigma = 1$): for any
$\beta \ne 0$ and $F > 0$, there exist thresholds $\alpha_{1\star} < 0 < \alpha_1^\star$ depending
only on $\beta$ and $F$ such that every steady-state FP-LLE solution $\psi$ with
$\mathrm{sign}(-\beta)\,\alpha \notin [\alpha_{1\star}, \alpha_1^\star]$ is a flat
solution. -/
theorem exists_triviality_thresholds_outside_band_fp {β F : ℝ} (hβ : β ≠ 0) (hF : 0 < F) :
    ∃ α₁_star > 0, ∃ α₁_substar < 0,
      ∀ (α : ℝ) (ψ : ℝ → ℂ),
        IsSteadyStateLLE β α 1 F ψ →
        (SignType.sign (-β) : ℝ) * α ∉ Set.Icc α₁_substar α₁_star →
        IsFlatSolution ψ :=
  exists_triviality_thresholds_outside_band hβ zero_le_one hF

/-- Intended-domain non-vacuity sanity check: for $\beta = -0.2$, $\sigma = 1$, $F = 1.6$, and
$\alpha = (1 + 2\sigma) F^2$, the constant steady-state solution $\psi(\theta) = F$ satisfies the
energy identity and $L^2$ upper bound of Proposition `prop:2218`. -/
example :
    ∃ ψ : ℝ → ℂ,
      IsSteadyStateLLE (-0.2) ((1 + 2 * 1) * (1.6 : ℝ) ^ 2) 1 1.6 ψ ∧
      energyNormSq ψ = 1.6 * ∫ θ in (-Real.pi)..Real.pi, (ψ θ).re ∧
      energyNorm ψ ≤ Real.sqrt (2 * Real.pi) * 1.6 := by
  have hF : (0 : ℝ) < 1.6 := by norm_num
  have hss : IsSteadyStateLLE (-0.2) ((1 + 2 * 1) * (1.6 : ℝ) ^ 2) 1 1.6
      (fun _ ↦ (1.6 : ℂ)) := by
    refine ⟨fun _ ↦ rfl, contDiff_const, fun θ ↦ ?_⟩
    simp only [lleSpatialOperator_def, deriv_const', mul_zero,
      energyNormSq_def, intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
    have hnorm : ‖(1.6 : ℂ)‖ = 1.6 := by
      rw [show (1.6 : ℂ) = ((1.6 : ℝ) : ℂ) by norm_num, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hF]
    rw [hnorm]
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring
  exact ⟨fun _ ↦ (1.6 : ℂ), hss, steady_state_energy_identity hss,
    steady_state_l2_bound hF hss⟩

end Papers.arxiv_2502_02136
