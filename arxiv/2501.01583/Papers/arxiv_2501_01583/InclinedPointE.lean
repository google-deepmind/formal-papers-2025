module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keziban Saloglu, Ehsan Taheri,
   "Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
   Trajectories", arXiv:2501.01583 (v1), https://arxiv.org/abs/2501.01583v1. Original paper
   copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Kepler.InclinedTransfers

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Split-Inclination Equal-Radius Point-E Bracketing (`Methods.tex:99` Fig. 4)

Formalization of the split-inclination three-impulse equal-radius ($\beta = 1$) regimes around
Marec's Point E ($i_E \approx 60.185^\circ$) in Section III.A (`Methods.tex` line 99,
Fig. 4) of Keziban Saloglu and Ehsan Taheri,
*"Classification and Feasibility Assessment of Infinitely Many Iso-Impulse Three-Dimensional
Trajectories"* (`arXiv:2501.01583v1`), under standard Lean axioms.

## Main declarations

- `exists_nodalThreeImpulseSplitDeltaV_lt_biParabolic_above_pi_div_three`: proves that at
  inclination $60.1^\circ > \pi / 3$, a finite-apoapsis split-inclination transfer
  $(\theta_1, i - 2\theta_1, \theta_1)$ strictly beats the equal-radius bi-parabolic limit,
  showing that $i = \pi / 3$ applies only to the unsplit ($\theta_1 = \theta_3 = 0$) subfamily.
- `biParabolicDeltaV_lt_nodalThreeImpulseSplitDeltaV_of_le`: proves that for all inclinations
  $i \in [60.2^\circ, 180^\circ]$ and all symmetric splits $\theta_1 \in [0, i / 2]$, every
  finite-apoapsis three-impulse transfer has strictly higher $\Delta v$ than the bi-parabolic
  limit.
-/

public section

namespace Papers.arxiv_2501_01583

private lemma nodalThreeImpulseSplitDeltaV_eq_radius_split {mu r₀ r_b inc θ₁ : ℝ}
    (hmu : 0 ≤ mu) (hr₀ : 0 < r₀) (hrb : 0 < r_b) (hinc : inc ≤ Real.pi)
    (hθ₁ : θ₁ ∈ Set.Icc 0 (inc / 2)) :
    let γ := r_b / r₀
    let vp := Real.sqrt (2 * γ / (1 + γ))
    let va := Real.sqrt (2 / (γ * (1 + γ)))
    Dynamics.nodalThreeImpulseSplitDeltaV mu r₀ r₀ r_b θ₁ (inc - 2 * θ₁) θ₁ =
      Dynamics.circularOrbitalSpeed mu r₀ *
        (2 * Real.sqrt (1 + vp ^ 2 - 2 * vp * Real.cos θ₁) +
          2 * va * Real.sin (inc / 2 - θ₁)) := by
  intro γ vp va
  have hsum : 0 < r₀ + r_b := add_pos hr₀ hrb
  have h1γ : 0 < 1 + γ := by dsimp [γ]; positivity
  have h1γ_eq : 1 + γ = (r₀ + r_b) / r₀ := by dsimp [γ]; field_simp [hr₀.ne']
  have hrat_p : 2 * r_b / (r₀ + r_b) = 2 * γ / (1 + γ) := by
    rw [h1γ_eq]; dsimp [γ]; field_simp [hr₀.ne', hsum.ne']
  have hrat_a : 2 * r₀ / (r₀ + r_b) * (mu / r_b) =
      (mu / r₀) * (2 / (γ * (1 + γ))) := by
    rw [h1γ_eq]; dsimp [γ]; field_simp [hr₀.ne', hrb.ne', hsum.ne']
  set c := Real.sqrt (mu / r₀)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hva_eq : Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b) = c * va := by
    rw [← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two hr₀.le) hsum.le), hrat_a,
      Real.sqrt_mul (div_nonneg hmu hr₀.le)]
  have hcos_half : 1 - Real.cos (inc - 2 * θ₁) = 2 * Real.sin (inc / 2 - θ₁) ^ 2 := by
    have h := Real.cos_two_mul (inc / 2 - θ₁)
    have hsq := Real.cos_sq_add_sin_sq (inc / 2 - θ₁)
    rw [show 2 * (inc / 2 - θ₁) = inc - 2 * θ₁ by ring] at h
    linarith
  have hsin_nn : 0 ≤ Real.sin (inc / 2 - θ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ₁.2)
      (by linarith [hθ₁.1, hinc, Real.pi_pos])
  rw [Dynamics.nodalThreeImpulseSplitDeltaV_def, Dynamics.circularOrbitalSpeed_def]
  dsimp only
  change Real.sqrt (c ^ 2 + (Real.sqrt (2 * r_b / (r₀ + r_b)) * c) ^ 2 -
        2 * c * (Real.sqrt (2 * r_b / (r₀ + r_b)) * c) * Real.cos θ₁) +
      Real.sqrt ((Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 +
          (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 -
          2 * (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) *
            (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) *
            Real.cos (inc - 2 * θ₁)) +
      Real.sqrt (c ^ 2 + (Real.sqrt (2 * r_b / (r₀ + r_b)) * c) ^ 2 -
        2 * c * (Real.sqrt (2 * r_b / (r₀ + r_b)) * c) * Real.cos θ₁) =
    c * (2 * Real.sqrt (1 + vp ^ 2 - 2 * vp * Real.cos θ₁) + 2 * va * Real.sin (inc / 2 - θ₁))
  rw [hrat_p, hva_eq]
  have hp_term : Real.sqrt (c ^ 2 + (vp * c) ^ 2 - 2 * c * (vp * c) * Real.cos θ₁) =
      c * Real.sqrt (1 + vp ^ 2 - 2 * vp * Real.cos θ₁) := by
    rw [show c ^ 2 + (vp * c) ^ 2 - 2 * c * (vp * c) * Real.cos θ₁ =
        c ^ 2 * (1 + vp ^ 2 - 2 * vp * Real.cos θ₁) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
  have ha_term : Real.sqrt ((c * va) ^ 2 + (c * va) ^ 2 -
        2 * (c * va) * (c * va) * Real.cos (inc - 2 * θ₁)) =
      c * (2 * va * Real.sin (inc / 2 - θ₁)) := by
    have hfac : (c * va) ^ 2 + (c * va) ^ 2 -
        2 * (c * va) * (c * va) * Real.cos (inc - 2 * θ₁) =
        (c * (2 * va * Real.sin (inc / 2 - θ₁))) ^ 2 := by
      calc (c * va) ^ 2 + (c * va) ^ 2 - 2 * (c * va) * (c * va) * Real.cos (inc - 2 * θ₁)
          = 2 * (c * va) ^ 2 * (1 - Real.cos (inc - 2 * θ₁)) := by ring
        _ = 2 * (c * va) ^ 2 * (2 * Real.sin (inc / 2 - θ₁) ^ 2) := by rw [hcos_half]
        _ = (c * (2 * va * Real.sin (inc / 2 - θ₁))) ^ 2 := by ring
    rw [hfac, Real.sqrt_sq (mul_nonneg hc_nn (mul_nonneg (mul_nonneg zero_le_two
      (Real.sqrt_nonneg _)) hsin_nn))]
  rw [hp_term, ha_term]
  ring

private lemma biParabolicDeltaV_eq_radius_mul {mu r₀ : ℝ} (_hmu : 0 ≤ mu) (_hr₀ : 0 ≤ r₀) :
    Dynamics.biParabolicDeltaV mu r₀ r₀ =
      Dynamics.circularOrbitalSpeed mu r₀ * (2 * (Real.sqrt 2 - 1)) := by
  rw [Dynamics.biParabolicDeltaV_def, Dynamics.circularOrbitalSpeed_def]
  ring

/-- **Split-Inclination Superiority Strictly Above `π / 3` (`Methods.tex:99` Fig. 4 Point E)**:
at inclination $60.1^\circ > \pi / 3$ (below Marec's split-inclination equal-radius Point-E angle
$i_E \approx 60.185^\circ$), finite-apoapsis three-impulse transfers with symmetric split
$(\theta_1, i - 2\theta_1, \theta_1)$ strictly beat the equal-radius bi-parabolic limit. -/
theorem exists_nodalThreeImpulseSplitDeltaV_lt_biParabolic_above_pi_div_three
    {mu r₀ : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀) :
    let inc := (601 / 1800 : ℝ) * Real.pi
    Real.pi / 3 < inc ∧ ∃ r_b > r₀, ∃ θ₁ ∈ Set.Ioo 0 (inc / 2),
      Dynamics.nodalThreeImpulseSplitDeltaV mu r₀ r₀ r_b θ₁ (inc - 2 * θ₁) θ₁ <
        Dynamics.biParabolicDeltaV mu r₀ r₀ := by
  intro inc
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hinc_gt : Real.pi / 3 < inc := by dsimp [inc]; linarith
  have hinc_le : inc ≤ Real.pi := by dsimp [inc]; linarith
  have hθ₁_mem : (1 / 30 : ℝ) ∈ Set.Ioo 0 (inc / 2) := ⟨by norm_num, by dsimp [inc]; linarith⟩
  refine ⟨hinc_gt, 9 * r₀, by linarith, 1 / 30, hθ₁_mem, ?_⟩
  rw [nodalThreeImpulseSplitDeltaV_eq_radius_split hmu.le hr₀ (by linarith) hinc_le
      (Set.Ioo_subset_Icc_self hθ₁_mem),
    biParabolicDeltaV_eq_radius_mul hmu.le hr₀.le]
  refine mul_lt_mul_of_pos_left ?_ (Dynamics.circularOrbitalSpeed_pos hmu hr₀)
  have hγ : 9 * r₀ / r₀ = 9 := by field_simp [hr₀.ne']
  rw [hγ]
  have hvp_eq : Real.sqrt (2 * 9 / (1 + 9)) = 3 / Real.sqrt 5 := by
    rw [show (2 * (9 : ℝ) / (1 + 9)) = (3 ^ 2 / 5) by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  have hva_eq : Real.sqrt (2 / (9 * (1 + 9))) = 1 / (3 * Real.sqrt 5) := by
    rw [show (2 : ℝ) / (9 * (1 + 9)) = (3 ^ 2 * 5 : ℝ)⁻¹ by norm_num, Real.sqrt_inv,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), one_div]
  have hs5_lo : (2.236067 : ℝ) < Real.sqrt 5 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs5_hi : Real.sqrt 5 < (2.236068 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hs3_lo : (1.732050 : ℝ) < Real.sqrt 3 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lo : (1.41421 : ℝ) < Real.sqrt 2 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hcos_lb : (1799 / 1800 : ℝ) ≤ Real.cos (1 / 30) := by
    linarith [Real.one_sub_sq_div_two_le_cos (x := (1 / 30 : ℝ))]
  have hvp_lb : (3 : ℝ) / 2.236068 < Real.sqrt (2 * 9 / (1 + 9)) := by
    rw [hvp_eq]
    exact div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.mpr (by norm_num)) hs5_hi
  have hrad_lt : 1 + Real.sqrt (2 * 9 / (1 + 9)) ^ 2 -
      2 * Real.sqrt (2 * 9 / (1 + 9)) * Real.cos (1 / 30) < (0.34382 : ℝ) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]
    have hprod : (3 : ℝ) / 2.236068 * (1799 / 1800) ≤
        Real.sqrt (2 * 9 / (1 + 9)) * Real.cos (1 / 30) :=
      mul_le_mul hvp_lb.le hcos_lb (by norm_num) (Real.sqrt_nonneg _)
    linarith
  have hterm1 : Real.sqrt (1 + Real.sqrt (2 * 9 / (1 + 9)) ^ 2 -
      2 * Real.sqrt (2 * 9 / (1 + 9)) * Real.cos (1 / 30)) < 0.34382 :=
    (Real.sqrt_lt' (by norm_num)).mpr hrad_lt
  set η : ℝ := 1 / 30 - Real.pi / 3600
  have hη_lo : (0.03246 : ℝ) < η := by dsimp [η]; linarith
  have hη_hi : η < (0.032461 : ℝ) := by dsimp [η]; linarith
  have hη_pos : 0 < η := by linarith
  have hsin_η : (0.032454 : ℝ) < Real.sin η := by
    have hsub := Real.sin_gt_sub_cube hη_pos
    have hpoly : (0.032454 : ℝ) < η - η ^ 3 / 6 := by
      have h1 : η ^ 3 < (0.032461 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ hη_hi hη_pos.le (by decide)
      linarith [show (0.032461 : ℝ) ^ 3 / 6 < 0.000006 by norm_num]
    exact hpoly.trans hsub
  have hangle : inc / 2 - 1 / 30 = Real.pi / 6 - η := by dsimp [inc, η]; ring
  have hsin_ub : Real.sin (inc / 2 - 1 / 30) < 0.471895 := by
    rw [hangle, Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six]
    have hcos_le : Real.cos η ≤ 1 := Real.cos_le_one η
    have hprod : (1.732050 : ℝ) / 2 * 0.032454 < Real.sqrt 3 / 2 * Real.sin η :=
      mul_lt_mul' (by linarith) hsin_η (by norm_num) (by positivity)
    linarith
  have hva_ub : Real.sqrt (2 / (9 * (1 + 9))) < 1 / (3 * 2.236067) := by
    rw [hva_eq]
    exact div_lt_div_of_pos_left one_pos (by norm_num) (by linarith)
  have hsin_nn : 0 ≤ Real.sin (inc / 2 - 1 / 30) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by dsimp [inc]; linarith) (by dsimp [inc]; linarith)
  have hterm2 : Real.sqrt (2 / (9 * (1 + 9))) * Real.sin (inc / 2 - 1 / 30) <
      (1 / (3 * 2.236067)) * 0.471895 :=
    mul_lt_mul'' hva_ub hsin_ub (Real.sqrt_nonneg _) hsin_nn
  linarith

private lemma sin_cos_pointE_bounds :
    let a : ℝ := (301 / 1800 : ℝ) * Real.pi
    Real.sin a ∈ Set.Ioo (501510 / 1000000 : ℝ) (501511 / 1000000) ∧
      Real.cos a ∈ Set.Ioo (865151 / 1000000 : ℝ) (865152 / 1000000) := by
  intro a
  set δ : ℝ := Real.pi / 1800
  have ha_eq : a = Real.pi / 6 + δ := by dsimp [a, δ]; ring
  have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_lt : Real.pi < 3.141593 := Real.pi_lt_d6
  have hδ_lo : (0.0017453288 : ℝ) < δ := by dsimp [δ]; linarith
  have hδ_hi : δ < (0.0017453295 : ℝ) := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := by linarith
  have hsin_δ_lo : (0.001745327 : ℝ) < Real.sin δ := by
    have h1 := Real.sin_gt_sub_cube hδ_pos
    have h2 : δ ^ 3 < (0.0017453295 : ℝ) ^ 3 := pow_lt_pow_left₀ hδ_hi hδ_pos.le (by decide)
    have h3 : (0.0017453295 : ℝ) ^ 3 / 6 < 1e-9 := by norm_num
    linarith
  have hsin_δ_hi : Real.sin δ < (0.0017453295 : ℝ) := (Real.sin_lt hδ_pos).trans hδ_hi
  have hcos_δ_lo : (0.99999847 : ℝ) < Real.cos δ := by
    have h1 := Real.one_sub_sq_div_two_lt_cos hδ_pos.ne'
    have h2 : δ ^ 2 < (0.0017453295 : ℝ) ^ 2 := pow_lt_pow_left₀ hδ_hi hδ_pos.le (by decide)
    have h3 : (0.0017453295 : ℝ) ^ 2 / 2 < 1.53e-6 := by norm_num
    linarith
  have hcos_δ_hi : Real.cos δ < (0.99999848 : ℝ) := by
    have hcos_half : Real.cos δ = 1 - 2 * Real.sin (δ / 2) ^ 2 := by
      have h := Real.cos_two_mul (δ / 2)
      have hsq := Real.cos_sq_add_sin_sq (δ / 2)
      rw [show 2 * (δ / 2) = δ by ring] at h
      linarith
    have hsin_half_lo : (0.000872664 : ℝ) < Real.sin (δ / 2) := by
      have h1 := Real.sin_gt_sub_cube (by linarith : 0 < δ / 2)
      have h2 : (δ / 2) ^ 3 < (0.000872665 : ℝ) ^ 3 :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
      have h3 : (0.000872665 : ℝ) ^ 3 / 6 < 2e-10 := by norm_num
      linarith
    have hsq_lo : (0.000872664 : ℝ) ^ 2 < Real.sin (δ / 2) ^ 2 :=
      pow_lt_pow_left₀ hsin_half_lo (by norm_num) (by decide)
    linarith [show 2 * (0.000872664 : ℝ) ^ 2 > 1.523e-6 by norm_num]
  have hs3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs3_hi : Real.sqrt 3 < (1.7320509 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  rw [ha_eq, Real.sin_add, Real.cos_add, Real.sin_pi_div_six, Real.cos_pi_div_six]
  have hprod_lo : (1.7320508 : ℝ) / 2 * 0.001745327 < Real.sqrt 3 / 2 * Real.sin δ :=
    mul_lt_mul'' (by linarith) hsin_δ_lo (by norm_num) (by norm_num)
  have hprod_hi : Real.sqrt 3 / 2 * Real.sin δ < (1.7320509 : ℝ) / 2 * 0.0017453295 :=
    mul_lt_mul'' (by linarith) hsin_δ_hi (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi hδ_pos (by linarith)).le
  have hcos_prod_lo : (1.7320508 : ℝ) / 2 * 0.99999847 < Real.sqrt 3 / 2 * Real.cos δ :=
    mul_lt_mul'' (by linarith) hcos_δ_lo (by norm_num) (by norm_num)
  have hcos_prod_hi : Real.sqrt 3 / 2 * Real.cos δ < (1.7320509 : ℝ) / 2 * 0.99999848 :=
    mul_lt_mul'' (by linarith) hcos_δ_hi (by positivity) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma bernstein7_pos_of_coeffs {u c₀ c₁ c₂ c₃ c₄ c₅ c₆ c₇ : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1)
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (h₂ : 0 < c₂) (h₃ : 0 < c₃)
    (h₄ : 0 < c₄) (h₅ : 0 < c₅) (h₆ : 0 < c₆) (h₇ : 0 < c₇) :
    0 < c₀ * (1 - u) ^ 7 + c₁ * (7 * u * (1 - u) ^ 6) +
      c₂ * (21 * u ^ 2 * (1 - u) ^ 5) + c₃ * (35 * u ^ 3 * (1 - u) ^ 4) +
      c₄ * (35 * u ^ 4 * (1 - u) ^ 3) + c₅ * (21 * u ^ 5 * (1 - u) ^ 2) +
      c₆ * (7 * u ^ 6 * (1 - u)) + c₇ * u ^ 7 := by
  set m := min (min (min c₀ c₁) (min c₂ c₃)) (min (min c₄ c₅) (min c₆ c₇))
  have hm : 0 < m := lt_min (lt_min (lt_min h₀ h₁) (lt_min h₂ h₃))
    (lt_min (lt_min h₄ h₅) (lt_min h₆ h₇))
  have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
  have hb0 : m ≤ c₀ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb1 : m ≤ c₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb2 : m ≤ c₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb3 : m ≤ c₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hb4 : m ≤ c₄ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hb5 : m ≤ c₅ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hb6 : m ≤ c₆ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hb7 : m ≤ c₇ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsum :
      m * (1 - u) ^ 7 + m * (7 * u * (1 - u) ^ 6) +
        m * (21 * u ^ 2 * (1 - u) ^ 5) + m * (35 * u ^ 3 * (1 - u) ^ 4) +
        m * (35 * u ^ 4 * (1 - u) ^ 3) + m * (21 * u ^ 5 * (1 - u) ^ 2) +
        m * (7 * u ^ 6 * (1 - u)) + m * u ^ 7 = m := by ring
  have hle :
      m * (1 - u) ^ 7 + m * (7 * u * (1 - u) ^ 6) +
        m * (21 * u ^ 2 * (1 - u) ^ 5) + m * (35 * u ^ 3 * (1 - u) ^ 4) +
        m * (35 * u ^ 4 * (1 - u) ^ 3) + m * (21 * u ^ 5 * (1 - u) ^ 2) +
        m * (7 * u ^ 6 * (1 - u)) + m * u ^ 7 ≤
      c₀ * (1 - u) ^ 7 + c₁ * (7 * u * (1 - u) ^ 6) +
        c₂ * (21 * u ^ 2 * (1 - u) ^ 5) + c₃ * (35 * u ^ 3 * (1 - u) ^ 4) +
        c₄ * (35 * u ^ 4 * (1 - u) ^ 3) + c₅ * (21 * u ^ 5 * (1 - u) ^ 2) +
        c₆ * (7 * u ^ 6 * (1 - u)) + c₇ * u ^ 7 := by
    gcongr
  linarith

private noncomputable def pointEPoly (r s c x : ℝ) : ℝ :=
  let bp := r - 1
  let t := r - x
  let vat := x * (2 * r - x)
  let abtx := r * (2 * s - 1) + (1 - s) * x
  let apbt := (2 * bp - x) * t - vat * s
  let bt := bp * t - vat * s
  let dt := 2 * c * vat
  let et := 2 * s * vat
  let qt2 := 4 * t ^ 3 - dt ^ 2 - 2 * bt * et - (52 / 100 : ℝ) * dt * et - (7 / 100 : ℝ) * et ^ 2
  let bdsx := bt * (2 * c * (2 * r - x))
  abtx * apbt * qt2 - x * bdsx ^ 2

private lemma pointEPoly_simp_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    (1 / 2000 : ℝ) ≤
      (7081 / 125000 : ℝ) + (-962667 / 500000) * x + (10558949 / 500000) * x ^ 2 +
        (-37753803 / 500000) * x ^ 3 + (109403509 / 1000000) * x ^ 4 +
        (-74717119 / 1000000) * x ^ 5 + (12034093 / 500000) * x ^ 6 +
        (-2969131 / 1000000) * x ^ 7 := by
  set p := (7081 / 125000 : ℝ) + (-962667 / 500000) * x + (10558949 / 500000) * x ^ 2 +
    (-37753803 / 500000) * x ^ 3 + (109403509 / 1000000) * x ^ 4 +
    (-74717119 / 1000000) * x ^ 5 + (12034093 / 500000) * x ^ 6 +
    (-2969131 / 1000000) * x ^ 7
  by_cases h1 : x ≤ 2 / 25
  · set u : ℝ := x / (2 / 25)
    have hu0 : 0 ≤ u := by dsimp [u]; linarith
    have hu1 : u ≤ 1 := by dsimp [u]; linarith
    have hid : p - 1 / 2000 =
        (7081 / 125000 - 1 / 2000 : ℝ) * (1 - u) ^ 7 +
        (1515683 / 43750000 - 1 / 2000) * (7 * u * (1 - u) ^ 6) +
        (4471007 / 234375000 - 1 / 2000) * (21 * u ^ 2 * (1 - u) ^ 5) +
        (172651809 / 19531250000 - 1 / 2000) * (35 * u ^ 3 * (1 - u) ^ 4) +
        (5055305793 / 1708984375000 - 1 / 2000) * (35 * u ^ 4 * (1 - u) ^ 3) +
        (29277286373 / 51269531250000 - 1 / 2000) * (21 * u ^ 5 * (1 - u) ^ 2) +
        (197417764813 / 213623046875000 - 1 / 2000) * (7 * u ^ 6 * (1 - u)) +
        (5124686682833 / 1525878906250000 - 1 / 2000) * u ^ 7 := by
      dsimp [p, u]; ring
    have hpos : 0 < p - 1 / 2000 := by
      rw [hid]
      exact bernstein7_pos_of_coeffs hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  · push Not at h1
    by_cases h2 : x ≤ 1 / 5
    · set u : ℝ := (x - 2 / 25) / (3 / 25)
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ 1 := by dsimp [u]; linarith
      have hid : p - 1 / 2000 =
          (5124686682833 / 1525878906250000 - 1 / 2000 : ℝ) * (1 - u) ^ 7 +
          (29950273835441 / 4272460937500000 - 1 / 2000) * (7 * u * (1 - u) ^ 6) +
          (13111768684513 / 854492187500000 - 1 / 2000) * (21 * u ^ 2 * (1 - u) ^ 5) +
          (4466983640009 / 170898437500000 - 1 / 2000) * (35 * u ^ 3 * (1 - u) ^ 4) +
          (2573874887699 / 68359375000000 - 1 / 2000) * (35 * u ^ 4 * (1 - u) ^ 3) +
          (331927024391 / 6835937500000 - 1 / 2000) * (21 * u ^ 5 * (1 - u) ^ 2) +
          (158221540601 / 2734375000000 - 1 / 2000) * (7 * u ^ 6 * (1 - u)) +
          (5068341199 / 78125000000 - 1 / 2000) * u ^ 7 := by
        dsimp [p, u]; ring
      have hpos : 0 < p - 1 / 2000 := by
        rw [hid]
        exact bernstein7_pos_of_coeffs hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith
    · push Not at h2
      set u : ℝ := (x - 1 / 5) / (31 / 200)
      have hu0 : 0 ≤ u := by dsimp [u]; linarith
      have hu1 : u ≤ 1 := by dsimp [u]; linarith
      have hid : p - 1 / 2000 =
          (5068341199 / 78125000000 - 1 / 2000 : ℝ) * (1 - u) ^ 7 +
          (404307420787 / 5468750000000 - 1 / 2000) * (7 * u * (1 - u) ^ 6) +
          (207779865284359 / 2625000000000000 - 1 / 2000) * (21 * u ^ 2 * (1 - u) ^ 5) +
          (2766278345089333 / 35000000000000000 - 1 / 2000) * (35 * u ^ 3 * (1 - u) ^ 4) +
          (14572878412552009 / 200000000000000000 - 1 / 2000) * (35 * u ^ 4 * (1 - u) ^ 3) +
          (1694432152342903959 / 28000000000000000000 - 1 / 2000) *
            (21 * u ^ 5 * (1 - u) ^ 2) +
          (94732661574317493173 / 2240000000000000000000 - 1 / 2000) * (7 * u ^ 6 * (1 - u)) +
          (240443383886725072979 / 12800000000000000000000 - 1 / 2000) * u ^ 7 := by
        dsimp [p, u]; ring
      have hpos : 0 < p - 1 / 2000 := by
        rw [hid]
        exact bernstein7_pos_of_coeffs hu0 hu1 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      linarith

private lemma abs_sub_le_add (a b : ℝ) : |a - b| ≤ |a| + |b| :=
  (abs_add_le a (-b)).trans_eq (by rw [abs_neg])

private lemma pointEPoly_r0_rat_le {x : ℝ} (hx0 : 0 ≤ x) :
    (7081 / 125000 : ℝ) + (-962667 / 500000) * x + (10558949 / 500000) * x ^ 2 +
      (-37753803 / 500000) * x ^ 3 + (109403509 / 1000000) * x ^ 4 +
      (-74717119 / 1000000) * x ^ 5 + (12034093 / 500000) * x ^ 6 +
      (-2969131 / 1000000) * x ^ 7 ≤
    pointEPoly (707107 / 500000) (501511 / 1000000) (865151 / 1000000) x := by
  have hpe0 :
      pointEPoly (707107 / 500000) (501511 / 1000000) (865151 / 1000000) x =
        (55320350744605051474047309522228377839 /
            976562500000000000000000000000000000000 : ℝ) +
          (-1880208246985780116920793387817654328582602507 /
            976562500000000000000000000000000000000000000) * x +
          (1031147390437435634469051107041796462746561458487 /
            48828125000000000000000000000000000000000000000) * x ^ 2 +
          (-7373789611702888087959896875738741080150984058201 /
            97656250000000000000000000000000000000000000000) * x ^ 3 +
          (10683936427909627908931143236218685302356843 /
            97656250000000000000000000000000000000000) * x ^ 4 +
          (-58372748511678583966481741697563644547 /
            781250000000000000000000000000000000) * x ^ 5 +
          (37606541524472550562916662319307 /
            1562500000000000000000000000000) * x ^ 6 +
          (-74228255024202926812314601 /
            25000000000000000000000000) * x ^ 7 := by
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    let c0 : ℝ := 865151 / 1000000
    let t0 := r0 - x
    let vat0 := x * (2 * r0 - x)
    let abtx0 := r0 * (2 * s0 - 1) + (1 - s0) * x
    let apbt0 := (2 * (r0 - 1) - x) * t0 - vat0 * s0
    let bt0 := (r0 - 1) * t0 - vat0 * s0
    let dt0 := 2 * c0 * vat0
    let et0 := 2 * s0 * vat0
    let qt20 := 4 * t0 ^ 3 - dt0 ^ 2 - 2 * bt0 * et0 -
      (52 / 100 : ℝ) * dt0 * et0 - (7 / 100 : ℝ) * et0 ^ 2
    let bdsx0 := bt0 * (2 * c0 * (2 * r0 - x))
    change abtx0 * apbt0 * qt20 - x * bdsx0 ^ 2 = _
    ring
  rw [hpe0]
  have hx2 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx3 : 0 ≤ x ^ 3 := pow_nonneg hx0 3
  have hx4 : 0 ≤ x ^ 4 := pow_nonneg hx0 4
  have hx5 : 0 ≤ x ^ 5 := pow_nonneg hx0 5
  have hx6 : 0 ≤ x ^ 6 := pow_nonneg hx0 6
  have hx7 : 0 ≤ x ^ 7 := pow_nonneg hx0 7
  have h0 : (7081 / 125000 : ℝ) ≤
      55320350744605051474047309522228377839 /
        976562500000000000000000000000000000000 := by norm_num
  have h1 : (-962667 / 500000 : ℝ) * x ≤
      (-1880208246985780116920793387817654328582602507 /
        976562500000000000000000000000000000000000000) * x :=
    mul_le_mul_of_nonneg_right (by norm_num) hx0
  have h2 : (10558949 / 500000 : ℝ) * x ^ 2 ≤
      (1031147390437435634469051107041796462746561458487 /
        48828125000000000000000000000000000000000000000) * x ^ 2 :=
    mul_le_mul_of_nonneg_right (by norm_num) hx2
  have h3 : (-37753803 / 500000 : ℝ) * x ^ 3 ≤
      (-7373789611702888087959896875738741080150984058201 /
        97656250000000000000000000000000000000000000000) * x ^ 3 :=
    mul_le_mul_of_nonneg_right (by norm_num) hx3
  have h4 : (109403509 / 1000000 : ℝ) * x ^ 4 ≤
      (10683936427909627908931143236218685302356843 /
        97656250000000000000000000000000000000000) * x ^ 4 :=
    mul_le_mul_of_nonneg_right (by norm_num) hx4
  have h5 : (-74717119 / 1000000 : ℝ) * x ^ 5 ≤
      (-58372748511678583966481741697563644547 /
        781250000000000000000000000000000000) * x ^ 5 :=
    mul_le_mul_of_nonneg_right (by norm_num) hx5
  have h6 : (12034093 / 500000 : ℝ) * x ^ 6 ≤
      (37606541524472550562916662319307 /
        1562500000000000000000000000000) * x ^ 6 :=
    mul_le_mul_of_nonneg_right (by norm_num) hx6
  have h7 : (-2969131 / 1000000 : ℝ) * x ^ 7 ≤
      (-74228255024202926812314601 /
        25000000000000000000000000) * x ^ 7 :=
    mul_le_mul_of_nonneg_right (by norm_num) hx7
  linarith only [h0, h1, h2, h3, h4, h5, h6, h7]

private def peVat (r x : ℝ) : ℝ := x * (2 * r - x)
private def peAbtx (r s x : ℝ) : ℝ := r * (2 * s - 1) + (1 - s) * x
private def peApbt (r s x : ℝ) : ℝ := (2 * (r - 1) - x) * (r - x) - peVat r x * s
private def peBt (r s x : ℝ) : ℝ := (r - 1) * (r - x) - peVat r x * s
private def peDt (r c x : ℝ) : ℝ := 2 * c * peVat r x
private def peEt (r s x : ℝ) : ℝ := 2 * s * peVat r x
private noncomputable def peQt2 (r s c x : ℝ) : ℝ :=
  4 * (r - x) ^ 3 - peDt r c x ^ 2 - 2 * peBt r s x * peEt r s x -
    (52 / 100 : ℝ) * peDt r c x * peEt r s x - (7 / 100 : ℝ) * peEt r s x ^ 2
private def peBdsx (r s c x : ℝ) : ℝ := peBt r s x * (2 * c * (2 * r - x))

private lemma pointEPoly_eq_pe (r s c x : ℝ) :
    pointEPoly r s c x =
      peAbtx r s x * peApbt r s x * peQt2 r s c x - x * peBdsx r s c x ^ 2 := by
  dsimp only [pointEPoly, peAbtx, peApbt, peQt2, peBdsx, peVat, peBt, peDt, peEt]

private lemma peVat_bounds {r x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000) (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    |peVat r x - peVat r0 x| ≤ 1e-6 ∧
      peVat r0 x ∈ Set.Icc (0 : ℝ) 0.88 ∧ peVat r x ∈ Set.Icc (0 : ℝ) 0.89 := by
  intro r0
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have hd : |peVat r x - peVat r0 x| ≤ 1e-6 := by
    rw [show peVat r x - peVat r0 x = 2 * x * (r - r0) by dsimp [peVat]; ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hx0]
    nlinarith only [hx0, hx1, hr, abs_nonneg (r - r0)]
  refine ⟨hd, ⟨by dsimp [peVat, r0]; nlinarith only [hx0, hx1],
      by dsimp [peVat, r0]; nlinarith only [hx0, hx1]⟩,
    ⟨by dsimp [peVat]; nlinarith only [hx0, hx1, hr1],
      by dsimp [peVat]; nlinarith only [hx0, hx1, hr2]⟩⟩

private lemma peAbtx_bounds {r s x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000) (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    |peAbtx r s x - peAbtx r0 s0 x| ≤ 4e-6 ∧
      |peAbtx r0 s0 x| ≤ 0.2 ∧ |peAbtx r s x| ≤ 0.21 := by
  intro r0 s0
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  have hd : |peAbtx r s x - peAbtx r0 s0 x| ≤ 4e-6 := by
    rw [show peAbtx r s x - peAbtx r0 s0 x = (r - r0) * (2 * s - 1) + (2 * r0 - x) * (s - s0) by
      dsimp [peAbtx]; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 : |2 * s - 1| ≤ 0.01 := abs_le.mpr ⟨by linarith only [hs1], by linarith only [hs2]⟩
    have h2 : |2 * r0 - x| ≤ 3 :=
      abs_le.mpr ⟨by dsimp [r0]; linarith only [hx1], by dsimp [r0]; linarith only [hx0]⟩
    have hp1 : |r - r0| * |2 * s - 1| ≤ (1 / 1000000) * 0.01 :=
      mul_le_mul hr h1 (abs_nonneg _) (by norm_num)
    have hp2 : |2 * r0 - x| * |s - s0| ≤ 3 * (1 / 1000000) :=
      mul_le_mul h2 hs (abs_nonneg _) (by norm_num)
    linarith only [hp1, hp2]
  have h0 : |peAbtx r0 s0 x| ≤ 0.2 :=
    abs_le.mpr ⟨by dsimp [peAbtx, r0, s0]; linarith only [hx0, hx1],
      by dsimp [peAbtx, r0, s0]; linarith only [hx0, hx1]⟩
  have hb : |peAbtx r s x| ≤ 0.21 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1, (abs_le.mp h0).1],
      by linarith only [(abs_le.mp hd).2, (abs_le.mp h0).2]⟩
  exact ⟨hd, h0, hb⟩

private lemma peApbt_bounds {r s x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000) (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    |peApbt r s x - peApbt r0 s0 x| ≤ 8e-6 ∧
      |peApbt r0 s0 x| ≤ 1.25 ∧ |peApbt r s x| ≤ 1.26 := by
  intro r0 s0
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  obtain ⟨hvat_d, hvat0_bnd, _⟩ := peVat_bounds hr hx0 hx1
  have hd : |peApbt r s x - peApbt r0 s0 x| ≤ 8e-6 := by
    rw [show peApbt r s x - peApbt r0 s0 x = (2 * r + 2 * r0 - 3 * x - 2) * (r - r0) -
        (peVat r x - peVat r0 x) * s - peVat r0 x * (s - s0) by dsimp [peApbt]; ring]
    have h1 : |2 * r + 2 * r0 - 3 * x - 2| ≤ 3.7 :=
      abs_le.mpr ⟨by dsimp [r0]; linarith only [hr1, hx1],
        by dsimp [r0]; linarith only [hr2, hx0]⟩
    have h2 : |s| ≤ 0.51 := abs_le.mpr ⟨by linarith only [hs1], by linarith only [hs2]⟩
    have h3 : |peVat r0 x| ≤ 0.88 :=
      abs_le.mpr ⟨by linarith only [hvat0_bnd.1], by linarith only [hvat0_bnd.2]⟩
    have hp1 : |(2 * r + 2 * r0 - 3 * x - 2) * (r - r0)| ≤ 3.7 * (1 / 1000000) := by
      rw [abs_mul]; exact mul_le_mul h1 hr (abs_nonneg _) (by norm_num)
    have hp2 : |(peVat r x - peVat r0 x) * s| ≤ 1e-6 * 0.51 := by
      rw [abs_mul]; exact mul_le_mul hvat_d h2 (abs_nonneg _) (by norm_num)
    have hp3 : |peVat r0 x * (s - s0)| ≤ 0.88 * (1 / 1000000) := by
      rw [abs_mul]; exact mul_le_mul h3 hs (abs_nonneg _) (by norm_num)
    have hs12 := (abs_sub_le_add ((2 * r + 2 * r0 - 3 * x - 2) * (r - r0))
      ((peVat r x - peVat r0 x) * s)).trans (add_le_add hp1 hp2)
    exact (abs_sub_le_add _ _).trans ((add_le_add hs12 hp3).trans (by norm_num))
  have h0 : |peApbt r0 s0 x| ≤ 1.25 := by
    have h1 : 0 ≤ (2 * (r0 - 1) - x) * (r0 - x) := by dsimp [r0]; nlinarith only [hx0, hx1]
    have h2 : (2 * (r0 - 1) - x) * (r0 - x) ≤ 1.25 := by dsimp [r0]; nlinarith only [hx0, hx1]
    have h3 : 0 ≤ peVat r0 x * s0 := mul_nonneg hvat0_bnd.1 (by dsimp [s0]; norm_num)
    have h4 : peVat r0 x * s0 ≤ 0.45 := by dsimp [s0]; nlinarith only [hvat0_bnd.2]
    have hsub1 : (0 : ℝ) - 0.45 ≤ (2 * (r0 - 1) - x) * (r0 - x) - peVat r0 x * s0 :=
      sub_le_sub h1 h4
    have hsub2 : (2 * (r0 - 1) - x) * (r0 - x) - peVat r0 x * s0 ≤ 1.25 - 0 :=
      sub_le_sub h2 h3
    exact abs_le.mpr ⟨by dsimp [peApbt]; linarith only [hsub1],
      by dsimp [peApbt]; linarith only [hsub2]⟩
  have hb : |peApbt r s x| ≤ 1.26 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1, (abs_le.mp h0).1],
      by linarith only [(abs_le.mp hd).2, (abs_le.mp h0).2]⟩
  exact ⟨hd, h0, hb⟩

private lemma peBt_bounds {r s x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000) (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    |peBt r s x - peBt r0 s0 x| ≤ 4e-6 ∧ |peBt r0 s0 x| ≤ 0.59 ∧ |peBt r s x| ≤ 0.60 := by
  intro r0 s0
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  obtain ⟨hs1, hs2⟩ := abs_le.mp hs
  obtain ⟨hvat_d, hvat0_bnd, _⟩ := peVat_bounds hr hx0 hx1
  have hd : |peBt r s x - peBt r0 s0 x| ≤ 4e-6 := by
    rw [show peBt r s x - peBt r0 s0 x = (r + r0 - 1 - x) * (r - r0) -
        (peVat r x - peVat r0 x) * s - peVat r0 x * (s - s0) by dsimp [peBt]; ring]
    have h1 : |r + r0 - 1 - x| ≤ 2 :=
      abs_le.mpr ⟨by dsimp [r0]; linarith only [hr1, hx1],
        by dsimp [r0]; linarith only [hr2, hx0]⟩
    have h2 : |s| ≤ 0.51 := abs_le.mpr ⟨by linarith only [hs1], by linarith only [hs2]⟩
    have h3 : |peVat r0 x| ≤ 0.88 :=
      abs_le.mpr ⟨by linarith only [hvat0_bnd.1], by linarith only [hvat0_bnd.2]⟩
    have hp1 : |(r + r0 - 1 - x) * (r - r0)| ≤ 2 * (1 / 1000000) := by
      rw [abs_mul]; exact mul_le_mul h1 hr (abs_nonneg _) (by norm_num)
    have hp2 : |(peVat r x - peVat r0 x) * s| ≤ 1e-6 * 0.51 := by
      rw [abs_mul]; exact mul_le_mul hvat_d h2 (abs_nonneg _) (by norm_num)
    have hp3 : |peVat r0 x * (s - s0)| ≤ 0.88 * (1 / 1000000) := by
      rw [abs_mul]; exact mul_le_mul h3 hs (abs_nonneg _) (by norm_num)
    have hs12 := (abs_sub_le_add ((r + r0 - 1 - x) * (r - r0))
      ((peVat r x - peVat r0 x) * s)).trans (add_le_add hp1 hp2)
    exact (abs_sub_le_add _ _).trans ((add_le_add hs12 hp3).trans (by norm_num))
  have h0 : |peBt r0 s0 x| ≤ 0.59 := by
    have h1 : 0 ≤ (r0 - 1) * (r0 - x) := by dsimp [r0]; nlinarith only [hx0, hx1]
    have h2 : (r0 - 1) * (r0 - x) ≤ 0.59 := by dsimp [r0]; nlinarith only [hx0, hx1]
    have h3 : 0 ≤ peVat r0 x * s0 := mul_nonneg hvat0_bnd.1 (by dsimp [s0]; norm_num)
    have h4 : peVat r0 x * s0 ≤ 0.45 := by dsimp [s0]; nlinarith only [hvat0_bnd.2]
    have hsub1 : (0 : ℝ) - 0.45 ≤ (r0 - 1) * (r0 - x) - peVat r0 x * s0 := sub_le_sub h1 h4
    have hsub2 : (r0 - 1) * (r0 - x) - peVat r0 x * s0 ≤ 0.59 - 0 := sub_le_sub h2 h3
    exact abs_le.mpr ⟨by dsimp [peBt]; linarith only [hsub1],
      by dsimp [peBt]; linarith only [hsub2]⟩
  have hb : |peBt r s x| ≤ 0.60 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1, (abs_le.mp h0).1],
      by linarith only [(abs_le.mp hd).2, (abs_le.mp h0).2]⟩
  exact ⟨hd, h0, hb⟩

private lemma peDt_bounds {r c x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000) (hc : |c - 865151 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let c0 : ℝ := 865151 / 1000000
    |peDt r c x - peDt r0 c0 x| ≤ 4e-6 ∧ |peDt r0 c0 x| ≤ 1.6 ∧ |peDt r c x| ≤ 1.61 := by
  intro r0 c0
  obtain ⟨hvat_d, hvat0_bnd, hvat_bnd⟩ := peVat_bounds hr hx0 hx1
  have hd : |peDt r c x - peDt r0 c0 x| ≤ 4e-6 := by
    rw [show peDt r c x - peDt r0 c0 x =
        2 * ((c - c0) * peVat r x) + 2 * (c0 * (peVat r x - peVat r0 x)) by dsimp [peDt]; ring]
    refine (abs_add_le _ _).trans ?_
    have h1 : |peVat r x| ≤ 0.89 :=
      abs_le.mpr ⟨by linarith only [hvat_bnd.1], by linarith only [hvat_bnd.2]⟩
    have h2 : |c0| ≤ 0.87 := by dsimp [c0]; norm_num
    have hp1 : |2 * ((c - c0) * peVat r x)| ≤ 2 * ((1 / 1000000) * 0.89) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hc h1 (abs_nonneg _) (by norm_num)) (by norm_num)
    have hp2 : |2 * (c0 * (peVat r x - peVat r0 x))| ≤ 2 * (0.87 * 1e-6) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h2 hvat_d (abs_nonneg _) (by norm_num)) (by norm_num)
    linarith only [hp1, hp2]
  have h0 : |peDt r0 c0 x| ≤ 1.6 :=
    abs_le.mpr ⟨by dsimp [peDt, c0]; nlinarith only [hvat0_bnd.1],
      by dsimp [peDt, c0]; nlinarith only [hvat0_bnd.2]⟩
  have hb : |peDt r c x| ≤ 1.61 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1, (abs_le.mp h0).1],
      by linarith only [(abs_le.mp hd).2, (abs_le.mp h0).2]⟩
  exact ⟨hd, h0, hb⟩

private lemma peEt_bounds {r s x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000) (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    |peEt r s x - peEt r0 s0 x| ≤ 3e-6 ∧ |peEt r0 s0 x| ≤ 0.9 ∧ |peEt r s x| ≤ 0.91 := by
  intro r0 s0
  obtain ⟨hvat_d, hvat0_bnd, hvat_bnd⟩ := peVat_bounds hr hx0 hx1
  have hd : |peEt r s x - peEt r0 s0 x| ≤ 3e-6 := by
    rw [show peEt r s x - peEt r0 s0 x =
        2 * ((s - s0) * peVat r x) + 2 * (s0 * (peVat r x - peVat r0 x)) by dsimp [peEt]; ring]
    refine (abs_add_le _ _).trans ?_
    have h1 : |peVat r x| ≤ 0.89 :=
      abs_le.mpr ⟨by linarith only [hvat_bnd.1], by linarith only [hvat_bnd.2]⟩
    have h2 : |s0| ≤ 0.51 := by dsimp [s0]; norm_num
    have hp1 : |2 * ((s - s0) * peVat r x)| ≤ 2 * ((1 / 1000000) * 0.89) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hs h1 (abs_nonneg _) (by norm_num)) (by norm_num)
    have hp2 : |2 * (s0 * (peVat r x - peVat r0 x))| ≤ 2 * (0.51 * 1e-6) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul h2 hvat_d (abs_nonneg _) (by norm_num)) (by norm_num)
    linarith only [hp1, hp2]
  have h0 : |peEt r0 s0 x| ≤ 0.9 :=
    abs_le.mpr ⟨by dsimp [peEt, s0]; nlinarith only [hvat0_bnd.1],
      by dsimp [peEt, s0]; nlinarith only [hvat0_bnd.2]⟩
  have hb : |peEt r s x| ≤ 0.91 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1, (abs_le.mp h0).1],
      by linarith only [(abs_le.mp hd).2, (abs_le.mp h0).2]⟩
  exact ⟨hd, h0, hb⟩

private lemma peQt2_bounds {r s c x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000)
    (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hc : |c - 865151 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    let c0 : ℝ := 865151 / 1000000
    |peQt2 r s c x - peQt2 r0 s0 c0 x| ≤ 7e-5 ∧ |peQt2 r0 s0 c0 x| ≤ 16 := by
  intro r0 s0 c0
  obtain ⟨hr1, hr2⟩ := abs_le.mp hr
  have ht_bnd : r - x ∈ Set.Icc (1.05 : ℝ) 1.42 :=
    ⟨by linarith only [hr1, hx1], by linarith only [hr2, hx0]⟩
  have ht0_bnd : r0 - x ∈ Set.Icc (1.05 : ℝ) 1.42 :=
    ⟨by dsimp [r0]; linarith only [hx1], by dsimp [r0]; linarith only [hx0]⟩
  obtain ⟨hbt_d, hbt0_bnd, _⟩ := peBt_bounds hr hs hx0 hx1
  obtain ⟨hdt_d, hdt0_bnd, hdt_bnd⟩ := peDt_bounds hr hc hx0 hx1
  obtain ⟨het_d, het0_bnd, het_bnd⟩ := peEt_bounds hr hs hx0 hx1
  have h1 : |4 * (r - x) ^ 3 - 4 * (r0 - x) ^ 3| ≤ 3e-5 := by
    rw [show 4 * (r - x) ^ 3 - 4 * (r0 - x) ^ 3 =
        4 * ((r - r0) * ((r - x) ^ 2 + (r - x) * (r0 - x) + (r0 - x) ^ 2)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    have hsq : |(r - x) ^ 2 + (r - x) * (r0 - x) + (r0 - x) ^ 2| ≤ 6.1 :=
      abs_le.mpr ⟨by nlinarith only [ht_bnd.1, ht0_bnd.1],
        by nlinarith only [ht_bnd.1, ht_bnd.2, ht0_bnd.1, ht0_bnd.2]⟩
    have hp : |r - r0| * |(r - x) ^ 2 + (r - x) * (r0 - x) + (r0 - x) ^ 2| ≤
        (1 / 1000000) * 6.1 :=
      mul_le_mul hr hsq (abs_nonneg _) (by norm_num)
    linarith only [hp]
  have h2 : |peDt r c x ^ 2 - peDt r0 c0 x ^ 2| ≤ 1.4e-5 := by
    rw [show peDt r c x ^ 2 - peDt r0 c0 x ^ 2 =
        (peDt r c x - peDt r0 c0 x) * (peDt r c x + peDt r0 c0 x) by ring, abs_mul]
    have hsum : |peDt r c x + peDt r0 c0 x| ≤ 3.25 :=
      (abs_add_le _ _).trans (by linarith only [hdt_bnd, hdt0_bnd])
    have hp : |peDt r c x - peDt r0 c0 x| * |peDt r c x + peDt r0 c0 x| ≤ 4e-6 * 3.25 :=
      mul_le_mul hdt_d hsum (abs_nonneg _) (by norm_num)
    linarith only [hp]
  have h3 : |2 * peBt r s x * peEt r s x - 2 * peBt r0 s0 x * peEt r0 s0 x| ≤ 1.5e-5 := by
    rw [show 2 * peBt r s x * peEt r s x - 2 * peBt r0 s0 x * peEt r0 s0 x =
      2 * ((peBt r s x - peBt r0 s0 x) * peEt r s x) +
        2 * (peBt r0 s0 x * (peEt r s x - peEt r0 s0 x)) by ring]
    refine (abs_add_le _ _).trans ?_
    have hp1 : |2 * ((peBt r s x - peBt r0 s0 x) * peEt r s x)| ≤ 2 * (4e-6 * 0.91) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hbt_d het_bnd (abs_nonneg _) (by norm_num))
        (by norm_num)
    have hp2 : |2 * (peBt r0 s0 x * (peEt r s x - peEt r0 s0 x))| ≤ 2 * (0.59 * 3e-6) := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hbt0_bnd het_d (abs_nonneg _) (by norm_num))
        (by norm_num)
    linarith only [hp1, hp2]
  have h4 : |(52 / 100 : ℝ) * peDt r c x * peEt r s x -
      (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x| ≤ 5e-6 := by
    rw [show (52 / 100 : ℝ) * peDt r c x * peEt r s x -
        (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x =
      (52 / 100 : ℝ) * ((peDt r c x - peDt r0 c0 x) * peEt r s x +
        peDt r0 c0 x * (peEt r s x - peEt r0 s0 x)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52 / 100)]
    have hp1 : |(peDt r c x - peDt r0 c0 x) * peEt r s x| ≤ 4e-6 * 0.91 := by
      rw [abs_mul]; exact mul_le_mul hdt_d het_bnd (abs_nonneg _) (by norm_num)
    have hp2 : |peDt r0 c0 x * (peEt r s x - peEt r0 s0 x)| ≤ 1.6 * 3e-6 := by
      rw [abs_mul]; exact mul_le_mul hdt0_bnd het_d (abs_nonneg _) (by norm_num)
    have hsum := (abs_add_le ((peDt r c x - peDt r0 c0 x) * peEt r s x)
      (peDt r0 c0 x * (peEt r s x - peEt r0 s0 x))).trans (add_le_add hp1 hp2)
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 52 / 100)).trans (by norm_num)
  have h5 : |(7 / 100 : ℝ) * peEt r s x ^ 2 - (7 / 100 : ℝ) * peEt r0 s0 x ^ 2| ≤ 1e-6 := by
    rw [show (7 / 100 : ℝ) * peEt r s x ^ 2 - (7 / 100 : ℝ) * peEt r0 s0 x ^ 2 =
      (7 / 100 : ℝ) * ((peEt r s x - peEt r0 s0 x) * (peEt r s x + peEt r0 s0 x)) by ring,
      abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 100)]
    have hsum : |peEt r s x + peEt r0 s0 x| ≤ 1.85 :=
      (abs_add_le _ _).trans (by linarith only [het_bnd, het0_bnd])
    have hp : |peEt r s x - peEt r0 s0 x| * |peEt r s x + peEt r0 s0 x| ≤ 3e-6 * 1.85 :=
      mul_le_mul het_d hsum (abs_nonneg _) (by norm_num)
    linarith only [hp]
  have hd : |peQt2 r s c x - peQt2 r0 s0 c0 x| ≤ 7e-5 := by
    rw [show peQt2 r s c x - peQt2 r0 s0 c0 x =
        (4 * (r - x) ^ 3 - 4 * (r0 - x) ^ 3) - (peDt r c x ^ 2 - peDt r0 c0 x ^ 2) -
        (2 * peBt r s x * peEt r s x - 2 * peBt r0 s0 x * peEt r0 s0 x) -
        ((52 / 100 : ℝ) * peDt r c x * peEt r s x -
          (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x) -
        ((7 / 100 : ℝ) * peEt r s x ^ 2 - (7 / 100 : ℝ) * peEt r0 s0 x ^ 2) by
      dsimp [peQt2]; ring]
    have hs1 := (abs_sub_le_add _ _).trans (add_le_add h1 h2)
    have hs2 := (abs_sub_le_add _ _).trans (add_le_add hs1 h3)
    have hs3 := (abs_sub_le_add _ _).trans (add_le_add hs2 h4)
    exact (abs_sub_le_add _ _).trans ((add_le_add hs3 h5).trans (by norm_num))
  have h0 : |peQt2 r0 s0 c0 x| ≤ 16 := by
    have ht0_nn : 0 ≤ r0 - x := by dsimp [r0]; linarith only [hx1]
    have ht0_le : r0 - x ≤ 1.42 := by dsimp [r0]; linarith only [hx0]
    have ht0_3 : (r0 - x) ^ 3 ≤ 1.42 ^ 3 := pow_le_pow_left₀ ht0_nn ht0_le 3
    have ht0_3_lo : 0 ≤ (r0 - x) ^ 3 := pow_nonneg ht0_nn 3
    have hdt0_2 : peDt r0 c0 x ^ 2 ≤ 1.6 ^ 2 := sq_le_sq'
      (by linarith only [(abs_le.mp hdt0_bnd).1]) (by linarith only [(abs_le.mp hdt0_bnd).2])
    have het0_2 : peEt r0 s0 x ^ 2 ≤ 0.9 ^ 2 := sq_le_sq'
      (by linarith only [(abs_le.mp het0_bnd).1]) (by linarith only [(abs_le.mp het0_bnd).2])
    have hbe : |2 * peBt r0 s0 x * peEt r0 s0 x| ≤ 2 * 0.59 * 0.9 := by
      rw [show 2 * peBt r0 s0 x * peEt r0 s0 x = 2 * (peBt r0 s0 x * peEt r0 s0 x) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have hp : |peBt r0 s0 x * peEt r0 s0 x| ≤ 0.59 * 0.9 := by
        rw [abs_mul]; exact mul_le_mul hbt0_bnd het0_bnd (abs_nonneg _) (by norm_num)
      linarith only [hp]
    have hde : |(52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x| ≤ 0.52 * 1.6 * 0.9 := by
      rw [show (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x =
          (52 / 100 : ℝ) * (peDt r0 c0 x * peEt r0 s0 x) by ring,
        abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 52 / 100)]
      have hp : |peDt r0 c0 x * peEt r0 s0 x| ≤ 1.6 * 0.9 := by
        rw [abs_mul]; exact mul_le_mul hdt0_bnd het0_bnd (abs_nonneg _) (by norm_num)
      linarith only [hp]
    have hdt0_nn := sq_nonneg (peDt r0 c0 x)
    have het0_nn := sq_nonneg (peEt r0 s0 x)
    have hbe_hi : 2 * peBt r0 s0 x * peEt r0 s0 x ≤ 2 * 0.59 * 0.9 := (abs_le.mp hbe).2
    have hbe_lo : -(2 * 0.59 * 0.9) ≤ 2 * peBt r0 s0 x * peEt r0 s0 x := (abs_le.mp hbe).1
    have hde_hi : (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x ≤ 0.52 * 1.6 * 0.9 :=
      (abs_le.mp hde).2
    have hde_lo : -(0.52 * 1.6 * 0.9) ≤ (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x :=
      (abs_le.mp hde).1
    have hlo : -16 ≤ peQt2 r0 s0 c0 x := by
      have h1 : (0 : ℝ) ≤ 4 * (r0 - x) ^ 3 := mul_nonneg (by norm_num) ht0_3_lo
      have h2 : (7 / 100 : ℝ) * peEt r0 s0 x ^ 2 ≤ 0.06 :=
        (mul_le_mul_of_nonneg_left het0_2 (by norm_num)).trans (by norm_num)
      have h3 : 0 - 1.6 ^ 2 - 2 * 0.59 * 0.9 - 0.52 * 1.6 * 0.9 - 0.06 ≤
          4 * (r0 - x) ^ 3 - peDt r0 c0 x ^ 2 - 2 * peBt r0 s0 x * peEt r0 s0 x -
            (52 / 100 : ℝ) * peDt r0 c0 x * peEt r0 s0 x - (7 / 100 : ℝ) * peEt r0 s0 x ^ 2 :=
        sub_le_sub (sub_le_sub (sub_le_sub (sub_le_sub h1 hdt0_2) hbe_hi) hde_hi) h2
      dsimp [peQt2]
      linarith only [h3]
    have hhi : peQt2 r0 s0 c0 x ≤ 16 := by
      dsimp [peQt2]
      linarith only [ht0_3, hbe_lo, hde_lo, hdt0_nn, het0_nn]
    exact abs_le.mpr ⟨hlo, hhi⟩
  exact ⟨hd, h0⟩

private lemma peBdsx_bounds {r s c x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000)
    (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hc : |c - 865151 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) :
    let r0 : ℝ := 707107 / 500000
    let s0 : ℝ := 501511 / 1000000
    let c0 : ℝ := 865151 / 1000000
    |x * peBdsx r s c x ^ 2 - x * peBdsx r0 s0 c0 x ^ 2| ≤ 6e-5 := by
  intro r0 s0 c0
  obtain ⟨hc1, hc2⟩ := abs_le.mp hc
  obtain ⟨hbt_d, hbt0_bnd, hbt_bnd⟩ := peBt_bounds hr hs hx0 hx1
  have h2r0x : |2 * r0 - x| ≤ 2.83 :=
    abs_le.mpr ⟨by dsimp [r0]; linarith only [hx1], by dsimp [r0]; linarith only [hx0]⟩
  have hc_abs : |c| ≤ 0.87 :=
    abs_le.mpr ⟨by linarith only [hc1], by linarith only [hc2]⟩
  have h2c0 : |2 * c0 * (2 * r0 - x)| ≤ 4.9 := by
    rw [show 2 * c0 * (2 * r0 - x) = (2 * c0) * (2 * r0 - x) by ring, abs_mul]
    have hc0_2 : |2 * c0| ≤ 1.731 := by dsimp [c0]; norm_num
    exact (mul_le_mul hc0_2 h2r0x (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hd : |peBdsx r s c x - peBdsx r0 s0 c0 x| ≤ 2.6e-5 := by
    rw [show peBdsx r s c x - peBdsx r0 s0 c0 x =
        (peBt r s x - peBt r0 s0 x) * (2 * c0 * (2 * r0 - x)) +
        peBt r s x * (2 * ((c - c0) * (2 * r0 - x)) + 4 * (c * (r - r0))) by
      dsimp [peBdsx]; ring]
    have h2 : |2 * ((c - c0) * (2 * r0 - x)) + 4 * (c * (r - r0))| ≤ 1e-5 := by
      have hp1 : |2 * ((c - c0) * (2 * r0 - x))| ≤ 2 * ((1 / 1000000) * 2.83) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hc h2r0x (abs_nonneg _) (by norm_num)) (by norm_num)
      have hp2 : |4 * (c * (r - r0))| ≤ 4 * (0.87 * (1 / 1000000)) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hc_abs hr (abs_nonneg _) (by norm_num)) (by norm_num)
      exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans (by norm_num))
    have hp1 : |(peBt r s x - peBt r0 s0 x) * (2 * c0 * (2 * r0 - x))| ≤ 4e-6 * 4.9 := by
      rw [abs_mul]; exact mul_le_mul hbt_d h2c0 (abs_nonneg _) (by norm_num)
    have hp2 : |peBt r s x * (2 * ((c - c0) * (2 * r0 - x)) + 4 * (c * (r - r0)))| ≤
        0.60 * 1e-5 := by
      rw [abs_mul]; exact mul_le_mul hbt_bnd h2 (abs_nonneg _) (by norm_num)
    exact (abs_add_le _ _).trans ((add_le_add hp1 hp2).trans (by norm_num))
  have h0 : |peBdsx r0 s0 c0 x| ≤ 2.9 := by
    dsimp [peBdsx]; rw [abs_mul]
    exact (mul_le_mul hbt0_bnd h2c0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : |peBdsx r s c x| ≤ 2.91 :=
    abs_le.mpr ⟨by linarith only [(abs_le.mp hd).1, (abs_le.mp h0).1],
      by linarith only [(abs_le.mp hd).2, (abs_le.mp h0).2]⟩
  rw [show x * peBdsx r s c x ^ 2 - x * peBdsx r0 s0 c0 x ^ 2 =
      x * ((peBdsx r s c x - peBdsx r0 s0 c0 x) * (peBdsx r s c x + peBdsx r0 s0 c0 x)) by ring,
    abs_mul, abs_mul, abs_of_nonneg hx0]
  have hsum : |peBdsx r s c x + peBdsx r0 s0 c0 x| ≤ 5.81 :=
    (abs_add_le _ _).trans (by linarith only [hb, h0])
  have hp1 : |peBdsx r s c x - peBdsx r0 s0 c0 x| * |peBdsx r s c x + peBdsx r0 s0 c0 x| ≤
      2.6e-5 * 5.81 :=
    mul_le_mul hd hsum (abs_nonneg _) (by norm_num)
  have hp2 : x * (|peBdsx r s c x - peBdsx r0 s0 c0 x| *
      |peBdsx r s c x + peBdsx r0 s0 c0 x|) ≤ (71 / 200) * (2.6e-5 * 5.81) :=
    mul_le_mul hx1 hp1 (by positivity) (by norm_num)
  linarith only [hp2]

private lemma pointEPoly_pos {r s c x : ℝ}
    (hr : |r - 707107 / 500000| ≤ 1 / 1000000)
    (hs : |s - 501511 / 1000000| ≤ 1 / 1000000)
    (hc : |c - 865151 / 1000000| ≤ 1 / 1000000)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 71 / 200) : 0 < pointEPoly r s c x := by
  set r0 : ℝ := 707107 / 500000
  set s0 : ℝ := 501511 / 1000000
  set c0 : ℝ := 865151 / 1000000
  obtain ⟨habtx_d, _, habtx_bnd⟩ := peAbtx_bounds hr hs hx0 hx1
  obtain ⟨hapbt_d, hapbt0_bnd, hapbt_bnd⟩ := peApbt_bounds hr hs hx0 hx1
  obtain ⟨hqt2_d, hqt20_bnd⟩ := peQt2_bounds hr hs hc hx0 hx1
  have hprod1_d : |peAbtx r s x * peApbt r s x * peQt2 r s c x -
      peAbtx r0 s0 x * peApbt r0 s0 x * peQt2 r0 s0 c0 x| ≤ 1.3e-4 := by
    rw [show peAbtx r s x * peApbt r s x * peQt2 r s c x -
        peAbtx r0 s0 x * peApbt r0 s0 x * peQt2 r0 s0 c0 x =
      (peAbtx r s x - peAbtx r0 s0 x) * peApbt r0 s0 x * peQt2 r0 s0 c0 x +
      peAbtx r s x * (peApbt r s x - peApbt r0 s0 x) * peQt2 r0 s0 c0 x +
      peAbtx r s x * peApbt r s x * (peQt2 r s c x - peQt2 r0 s0 c0 x) by ring]
    have hp1 : |(peAbtx r s x - peAbtx r0 s0 x) * peApbt r0 s0 x * peQt2 r0 s0 c0 x| ≤
        4e-6 * 1.25 * 16 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul habtx_d hapbt0_bnd (abs_nonneg _) (by norm_num)) hqt20_bnd
        (abs_nonneg _) (by norm_num)
    have hp2 : |peAbtx r s x * (peApbt r s x - peApbt r0 s0 x) * peQt2 r0 s0 c0 x| ≤
        0.21 * 8e-6 * 16 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul habtx_bnd hapbt_d (abs_nonneg _) (by norm_num)) hqt20_bnd
        (abs_nonneg _) (by norm_num)
    have hp3 : |peAbtx r s x * peApbt r s x * (peQt2 r s c x - peQt2 r0 s0 c0 x)| ≤
        0.21 * 1.26 * 7e-5 := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul habtx_bnd hapbt_bnd (abs_nonneg _) (by norm_num)) hqt2_d
        (abs_nonneg _) (by norm_num)
    have hsum12 := (abs_add_le _ _).trans (add_le_add hp1 hp2)
    exact (abs_add_le _ _).trans ((add_le_add hsum12 hp3).trans (by norm_num))
  have hprod2_d := peBdsx_bounds hr hs hc hx0 hx1
  have hpoly_d : |pointEPoly r s c x - pointEPoly r0 s0 c0 x| ≤ 2e-4 := by
    rw [pointEPoly_eq_pe, pointEPoly_eq_pe, show
      (peAbtx r s x * peApbt r s x * peQt2 r s c x - x * peBdsx r s c x ^ 2) -
      (peAbtx r0 s0 x * peApbt r0 s0 x * peQt2 r0 s0 c0 x - x * peBdsx r0 s0 c0 x ^ 2) =
      (peAbtx r s x * peApbt r s x * peQt2 r s c x -
        peAbtx r0 s0 x * peApbt r0 s0 x * peQt2 r0 s0 c0 x) -
      (x * peBdsx r s c x ^ 2 - x * peBdsx r0 s0 c0 x ^ 2) by ring]
    exact (abs_sub_le_add _ _).trans ((add_le_add hprod1_d hprod2_d).trans (by norm_num))
  have hrat_ge := pointEPoly_r0_rat_le hx0
  change _ ≤ pointEPoly r0 s0 c0 x at hrat_ge
  have hsimp := pointEPoly_simp_ge hx0 hx1
  linarith only [(abs_le.mp hpoly_d).1, hrat_ge, hsimp]

/-- **Split-Inclination Point-E Bi-Parabolic Dominance (`i ≥ 60.2°`, `Methods.tex:99` Fig. 4)**:
for every equal-radius inclination `inc ∈ [60.2°, 180°]` (above Marec's split-inclination Point-E
crossover $i_E \approx 60.185^\circ$), every finite-apoapsis three-impulse transfer (`r_b > r₀`)
with symmetric split `(θ₁, inc - 2θ₁, θ₁)` (`θ₁ ∈ [0, inc / 2]`) has strictly higher $\Delta v$
than the equal-radius bi-parabolic limit. -/
theorem biParabolicDeltaV_lt_nodalThreeImpulseSplitDeltaV_of_le
    {mu r₀ r_b inc θ₁ : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrb : r₀ < r_b)
    (hinc : inc ∈ Set.Icc ((301 / 900 : ℝ) * Real.pi) Real.pi)
    (hθ₁ : θ₁ ∈ Set.Icc 0 (inc / 2)) :
    Dynamics.biParabolicDeltaV mu r₀ r₀ <
      Dynamics.nodalThreeImpulseSplitDeltaV mu r₀ r₀ r_b θ₁ (inc - 2 * θ₁) θ₁ := by
  have hinc_le : inc ≤ Real.pi := hinc.2
  rw [nodalThreeImpulseSplitDeltaV_eq_radius_split hmu.le hr₀ (hr₀.trans hrb) hinc_le hθ₁,
    biParabolicDeltaV_eq_radius_mul hmu.le hr₀.le]
  refine mul_lt_mul_of_pos_left ?_ (Dynamics.circularOrbitalSpeed_pos hmu hr₀)
  set γ : ℝ := r_b / r₀
  have hγ_gt : 1 < γ := (one_lt_div hr₀).mpr hrb
  have h1γ_pos : 0 < 1 + γ := by linarith
  set t : ℝ := Real.sqrt (2 * γ / (1 + γ))
  set va : ℝ := Real.sqrt (2 / (γ * (1 + γ)))
  have ht_sq : t ^ 2 = 2 * γ / (1 + γ) := Real.sq_sqrt (by positivity)
  have ht_gt_one : 1 < t := by
    have hfrac : 1 < 2 * γ / (1 + γ) := by
      rw [one_lt_div h1γ_pos]; linarith
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < t := Real.sqrt_lt_sqrt (by norm_num) hfrac
  have ht_lt_r2 : t < Real.sqrt 2 := by
    have hfrac : 2 * γ / (1 + γ) < 2 := by
      rw [div_lt_iff₀ h1γ_pos]; linarith
    exact Real.sqrt_lt_sqrt (by positivity) hfrac
  have hr2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hva_pos : 0 < va := Real.sqrt_pos.mpr (by positivity)
  have hva_lt_one : va < 1 := by
    have hfrac : 2 / (γ * (1 + γ)) < 1 := by
      rw [div_lt_one (by positivity)]; nlinarith
    calc va < Real.sqrt 1 := Real.sqrt_lt_sqrt (by positivity) hfrac
      _ = 1 := Real.sqrt_one
  have hva_eq : va = (2 - t ^ 2) / t := by
    have h2mt_pos : 0 < 2 - t ^ 2 := by nlinarith [ht_sq, hr2_sq]
    have hsq_eq : va ^ 2 = ((2 - t ^ 2) / t) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), div_pow, ht_sq]
      field_simp [h1γ_pos.ne', (show γ ≠ 0 by linarith).symm]
      ring
    have hsqrt := congrArg Real.sqrt hsq_eq
    rwa [Real.sqrt_sq hva_pos.le, Real.sqrt_sq (div_nonneg h2mt_pos.le (by linarith))] at hsqrt
  have hsin_rem_nn : 0 ≤ Real.sin (inc / 2 - θ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hθ₁.2)
      (by linarith [hθ₁.1, hinc.2, Real.pi_pos])
  suffices hgoal : Real.sqrt 2 - 1 <
      Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ₁) + va * Real.sin (inc / 2 - θ₁) by
    linarith
  by_cases hθ_ge : Real.pi / 6 ≤ θ₁
  · have hcos_le : Real.cos θ₁ ≤ Real.sqrt 3 / 2 := by
      rw [← Real.cos_pi_div_six]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ₁.1], by linarith [hθ₁.2, hinc.2]⟩ hθ_ge
    have hrad_ge : (1 / 2 : ℝ) ^ 2 ≤ 1 + t ^ 2 - 2 * t * Real.cos θ₁ := by
      have h1 : 2 * t * Real.cos θ₁ ≤ 2 * t * (Real.sqrt 3 / 2) :=
        mul_le_mul_of_nonneg_left hcos_le (by linarith)
      have h2 : (1 / 4 : ℝ) ≤ 1 + t ^ 2 - 2 * t * (Real.sqrt 3 / 2) := by
        nlinarith [sq_nonneg (t - Real.sqrt 3 / 2), Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
      linarith
    have hterm1 : (1 / 2 : ℝ) ≤ Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ₁) :=
      (Real.le_sqrt (by norm_num) (by linarith)).mpr hrad_ge
    have hr2_lt : Real.sqrt 2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hterm2 : 0 ≤ va * Real.sin (inc / 2 - θ₁) := mul_nonneg hva_pos.le hsin_rem_nn
    linarith
  · push Not at hθ_ge
    set a : ℝ := (301 / 1800 : ℝ) * Real.pi
    have ha_le_inc : a ≤ inc / 2 := by dsimp [a]; linarith [hinc.1]
    have ha_le_pi2 : a ≤ Real.pi / 2 := by dsimp [a]; linarith [Real.pi_pos]
    have hθ_lt_a : θ₁ < a := by dsimp [a]; linarith [Real.pi_pos]
    have hsin_mono : Real.sin (a - θ₁) ≤ Real.sin (inc / 2 - θ₁) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hθ_lt_a, ha_le_pi2, Real.pi_pos],
          by linarith [hθ₁.1, ha_le_pi2, Real.pi_pos]⟩
        ⟨by linarith [hθ₁.2, Real.pi_pos], by linarith [hθ₁.1, hinc.2, Real.pi_pos]⟩
        (by linarith [ha_le_inc])
    set u : ℝ := Real.sin (θ₁ / 2)
    have hu_nn : 0 ≤ u :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ₁.1]) (by linarith [Real.pi_pos])
    have hu_lt : u < 26 / 100 := by
      have hu_lt_pi12 : u < Real.sin (Real.pi / 12) :=
        Real.strictMonoOn_sin
          ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [Real.pi_pos]⟩
          ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
          (by linarith)
      have hsq_pi12 : 2 * Real.sin (Real.pi / 12) ^ 2 = 1 - Real.sqrt 3 / 2 := by
        have h := Real.cos_two_mul (Real.pi / 12)
        have hsq := Real.cos_sq_add_sin_sq (Real.pi / 12)
        rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at h
        linarith
      have hs3_gt : (1.732 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hsq_lt : Real.sin (Real.pi / 12) ^ 2 < (26 / 100 : ℝ) ^ 2 := by linarith
      have hsin_pi12_lt : Real.sin (Real.pi / 12) < 26 / 100 :=
        (abs_lt_of_sq_lt_sq' hsq_lt (by norm_num)).2
      exact hu_lt_pi12.trans hsin_pi12_lt
    have hcos_θ : Real.cos θ₁ = 1 - 2 * u ^ 2 := by
      have h := Real.cos_two_mul (θ₁ / 2)
      have hsq := Real.cos_sq_add_sin_sq (θ₁ / 2)
      rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h
      dsimp [u]; linarith
    have hrad_eq : 1 + t ^ 2 - 2 * t * Real.cos θ₁ = (t - 1) ^ 2 + 4 * t * u ^ 2 := by
      rw [hcos_θ]; ring
    have hsin_θ_le : Real.sin θ₁ ≤ 2 * u := by
      have h := Real.sin_two_mul (θ₁ / 2)
      rw [show 2 * (θ₁ / 2) = θ₁ by ring] at h
      have hcos_le1 : Real.cos (θ₁ / 2) ≤ 1 := Real.cos_le_one _
      nlinarith only [h, hu_nn, hcos_le1]
    obtain ⟨⟨hs_lo, hs_hi⟩, ⟨hc_lo, hc_hi⟩⟩ := sin_cos_pointE_bounds
    set s : ℝ := Real.sin a
    set c : ℝ := Real.cos a
    have hsin_lb : s * (1 - 2 * u ^ 2) - c * (2 * u) ≤ Real.sin (a - θ₁) := by
      rw [Real.sin_sub, hcos_θ]
      nlinarith only [hsin_θ_le, hc_lo]
    have hrem_lb : s * (1 - 2 * u ^ 2) - c * (2 * u) ≤ Real.sin (inc / 2 - θ₁) :=
      hsin_lb.trans hsin_mono
    set r : ℝ := Real.sqrt 2
    set A : ℝ := t - 1
    set B : ℝ := r - 1 - va * s
    set D : ℝ := 2 * c * va
    set E : ℝ := 2 * s * va
    have hA_pos : 0 < A := by dsimp [A]; linarith only [ht_gt_one]
    have hD_pos : 0 < D := by dsimp [D, c, a]; nlinarith only [hc_lo, hva_pos]
    have hE_pos : 0 < E := by dsimp [E, s, a]; nlinarith only [hs_lo, hva_pos]
    have hlhs_sq : Real.sqrt 2 - 1 - va * Real.sin (inc / 2 - θ₁) ≤ B + D * u + E * u ^ 2 := by
      have h1 : va * (s * (1 - 2 * u ^ 2) - c * (2 * u)) ≤ va * Real.sin (inc / 2 - θ₁) :=
        mul_le_mul_of_nonneg_left hrem_lb hva_pos.le
      dsimp [B, D, E, r]
      linarith only [h1]
    suffices hsuff : B + D * u + E * u ^ 2 < Real.sqrt (A ^ 2 + 4 * t * u ^ 2) by
      rw [hrad_eq]
      linarith only [hlhs_sq, hsuff]
    by_cases hB_le : B ≤ 0
    · have hsum_le : B + D * u + E * u ^ 2 ≤ 2 * va * u := by
        have hcs : c + s * u ≤ 1 := by nlinarith only [hc_hi, hs_hi, hu_nn, hu_lt]
        have h2va : 2 * va * (c + s * u) ≤ 2 * va * 1 :=
          mul_le_mul_of_nonneg_left hcs (by linarith only [hva_pos])
        calc B + D * u + E * u ^ 2 ≤ D * u + E * u ^ 2 := by linarith only [hB_le]
          _ = 2 * va * (c + s * u) * u := by dsimp [D, E]; ring
          _ ≤ 2 * va * 1 * u := mul_le_mul_of_nonneg_right h2va hu_nn
          _ = 2 * va * u := by ring
      by_cases hpos_rhs : B + D * u + E * u ^ 2 ≤ 0
      · have hsqrt_pos : 0 < Real.sqrt (A ^ 2 + 4 * t * u ^ 2) :=
          Real.sqrt_pos.mpr (by nlinarith only [sq_pos_of_pos hA_pos, ht_gt_one, sq_nonneg u])
        linarith only [hpos_rhs, hsqrt_pos]
      · push Not at hpos_rhs
        have hsq_lt : (B + D * u + E * u ^ 2) ^ 2 < A ^ 2 + 4 * t * u ^ 2 := by
          have hvau_nn : 0 ≤ 2 * va * u := mul_nonneg (by linarith only [hva_pos]) hu_nn
          have h1 : (B + D * u + E * u ^ 2) ^ 2 ≤ (2 * va * u) ^ 2 :=
            sq_le_sq' (by linarith only [hpos_rhs, hvau_nn]) hsum_le
          have h2 : (2 * va * u) ^ 2 ≤ 4 * t * u ^ 2 := by
            have hva2_le : va ^ 2 ≤ t := by nlinarith only [hva_pos, hva_lt_one, ht_gt_one]
            nlinarith only [hva2_le, sq_nonneg u]
          nlinarith only [h1, h2, sq_pos_of_pos hA_pos]
        exact (Real.lt_sqrt (by linarith only [hpos_rhs])).mpr hsq_lt
    · push Not at hB_le
      set x : ℝ := r - t
      have hx_pos : 0 < x := by dsimp [x, r]; linarith only [ht_lt_r2]
      have hr_lo : (1.414213 : ℝ) < r := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      have hr_hi : r < (1.414214 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
      have hr_bnd : |r - 707107 / 500000| ≤ 1 / 1000000 :=
        abs_le.mpr ⟨by linarith only [hr_lo], by linarith only [hr_hi]⟩
      have hs_bnd : |s - 501511 / 1000000| ≤ 1 / 1000000 :=
        abs_le.mpr ⟨by linarith only [hs_lo], by linarith only [hs_hi]⟩
      have hc_bnd : |c - 865151 / 1000000| ≤ 1 / 1000000 :=
        abs_le.mpr ⟨by linarith only [hc_lo], by linarith only [hc_hi]⟩
      have hx_le : x ≤ 71 / 200 := by
        by_contra hgt
        push Not at hgt
        have ht_le : t ≤ 1.06 := by dsimp [x] at hgt; linarith only [hgt, hr_hi]
        have hva_ge : (0.826 : ℝ) ≤ va := by
          rw [hva_eq, le_div_iff₀ (by linarith only [ht_gt_one])]
          nlinarith only [ht_gt_one, ht_le]
        have hB_neg : va * s > r - 1 := by nlinarith only [hva_ge, hs_lo, hr_hi]
        dsimp [B] at hB_le; linarith only [hB_le, hB_neg]
      have hpoly : 0 < pointEPoly r s c x :=
        pointEPoly_pos hr_bnd hs_bnd hc_bnd hx_pos.le hx_le
      have hx_eq : t = r - x := by dsimp [x]; ring
      have hvat_eq : va * t = x * (2 * r - x) := by
        rw [hva_eq, div_mul_cancel₀ _ (by linarith only [ht_gt_one]), hx_eq]
        nlinarith only [hr2_sq]
      set vat : ℝ := x * (2 * r - x)
      set abtx : ℝ := r * (2 * s - 1) + (1 - s) * x
      set apbt : ℝ := (2 * (r - 1) - x) * t - vat * s
      set bt : ℝ := (r - 1) * t - vat * s
      set dt : ℝ := 2 * c * vat
      set et : ℝ := 2 * s * vat
      set qt2 : ℝ := 4 * t ^ 3 - dt ^ 2 - 2 * bt * et -
        (52 / 100 : ℝ) * dt * et - (7 / 100 : ℝ) * et ^ 2
      set bdsx : ℝ := bt * (2 * c * (2 * r - x))
      set Q : ℝ := 4 * t - D ^ 2 - 2 * B * E - (52 / 100 : ℝ) * D * E - (7 / 100 : ℝ) * E ^ 2
      have ht_AmB : t * (A - B) = x * abtx := by
        calc t * (A - B) = t * (t - r) + (va * t) * s := by dsimp [A, B]; ring
          _ = (r - x) * (-x) + vat * s := by
            rw [hvat_eq, show t - r = -x by rw [hx_eq]; ring, hx_eq]
          _ = x * abtx := by dsimp [vat, abtx]; ring
      have ht_ApB : t * (A + B) = apbt := by
        calc t * (A + B) = t * (t + r - 2) - (va * t) * s := by dsimp [A, B]; ring
          _ = (2 * (r - 1) - x) * t - vat * s := by
            rw [hvat_eq]; nth_rw 2 [hx_eq]; ring
          _ = apbt := rfl
      have ht_B : t * B = bt := by
        calc t * B = (r - 1) * t - (va * t) * s := by dsimp [B]; ring
          _ = bt := by rw [hvat_eq]
      have ht_D : t * D = dt := by
        calc t * D = 2 * c * (va * t) := by dsimp [D]; ring
          _ = dt := by rw [hvat_eq]
      have ht_E : t * E = et := by
        calc t * E = 2 * s * (va * t) := by dsimp [E]; ring
          _ = et := by rw [hvat_eq]
      have ht2_Q : t ^ 2 * Q = qt2 := by
        calc t ^ 2 * Q = 4 * t ^ 3 - (t * D) ^ 2 - 2 * (t * B) * (t * E) -
            (52 / 100 : ℝ) * (t * D) * (t * E) - (7 / 100 : ℝ) * (t * E) ^ 2 := by
              dsimp [Q]; ring
          _ = qt2 := by rw [ht_D, ht_B, ht_E]
      have ht4_disc : t ^ 4 * ((A ^ 2 - B ^ 2) * Q - (B * D) ^ 2) = x * pointEPoly r s c x := by
        have hsub : t ^ 2 * (A ^ 2 - B ^ 2) = x * abtx * apbt := by
          calc t ^ 2 * (A ^ 2 - B ^ 2) = (t * (A - B)) * (t * (A + B)) := by ring
            _ = x * abtx * apbt := by rw [ht_AmB, ht_ApB]
        have hbd : t ^ 2 * (B * D) = x * bdsx := by
          calc t ^ 2 * (B * D) = (t * B) * (t * D) := by ring
            _ = bt * (2 * c * (x * (2 * r - x))) := by rw [ht_B, ht_D]
            _ = x * bdsx := by dsimp [bdsx]; ring
        have hpe_eq : abtx * apbt * qt2 - x * bdsx ^ 2 = pointEPoly r s c x := by
          dsimp only [pointEPoly, abtx, apbt, qt2, bdsx, vat, bt, dt, et]
          rw [hx_eq]
        calc t ^ 4 * ((A ^ 2 - B ^ 2) * Q - (B * D) ^ 2)
            = (t ^ 2 * (A ^ 2 - B ^ 2)) * (t ^ 2 * Q) - (t ^ 2 * (B * D)) ^ 2 := by ring
          _ = (x * abtx * apbt) * qt2 - (x * bdsx) ^ 2 := by rw [hsub, ht2_Q, hbd]
          _ = x * (abtx * apbt * qt2 - x * bdsx ^ 2) := by ring
          _ = x * pointEPoly r s c x := by rw [hpe_eq]
      have hdisc_pos : 0 < (A ^ 2 - B ^ 2) * Q - (B * D) ^ 2 := by
        have hmul : 0 < t ^ 4 * ((A ^ 2 - B ^ 2) * Q - (B * D) ^ 2) := by
          rw [ht4_disc]; exact mul_pos hx_pos hpoly
        exact pos_of_mul_pos_right hmul (by positivity)
      have habtx_pos : 0 < abtx := by
        dsimp [abtx]; nlinarith only [hr_lo, hs_lo, hs_hi, hx_pos]
      have hapbt_pos : 0 < apbt := by
        have hvat_nn : 0 ≤ vat := by
          dsimp [vat]; exact mul_nonneg hx_pos.le (by linarith only [hr_lo, hx_le])
        have hvat_le : vat ≤ 0.88 := by dsimp [vat]; nlinarith only [hx_pos, hx_le, hr_hi]
        have ht_ge : 1.059 ≤ t := by linarith only [hx_eq, hr_lo, hx_le]
        dsimp [apbt]
        nlinarith only [hr_lo, hx_le, ht_ge, hvat_nn, hvat_le, hs_lo, hs_hi]
      have hA2B2_pos : 0 < A ^ 2 - B ^ 2 := by
        have hmul : 0 < t ^ 2 * (A ^ 2 - B ^ 2) := by
          rw [show t ^ 2 * (A ^ 2 - B ^ 2) = (t * (A - B)) * (t * (A + B)) by ring,
            ht_AmB, ht_ApB]
          exact mul_pos (mul_pos hx_pos habtx_pos) hapbt_pos
        exact pos_of_mul_pos_right hmul (by positivity)
      have hQ_pos : 0 < Q := by
        have hmul : 0 < (A ^ 2 - B ^ 2) * Q := by nlinarith only [hdisc_pos, sq_nonneg (B * D)]
        exact pos_of_mul_pos_right hmul hA2B2_pos.le
      have hquad_pos : 0 < (A ^ 2 - B ^ 2) - 2 * B * D * u + Q * u ^ 2 := by
        have hprod : 0 < Q * ((A ^ 2 - B ^ 2) - 2 * B * D * u + Q * u ^ 2) := by
          rw [show Q * ((A ^ 2 - B ^ 2) - 2 * B * D * u + Q * u ^ 2) =
            (Q * u - B * D) ^ 2 + ((A ^ 2 - B ^ 2) * Q - (B * D) ^ 2) by ring]
          linarith only [hdisc_pos, sq_nonneg (Q * u - B * D)]
        exact pos_of_mul_pos_right hprod hQ_pos.le
      have hrem_bound : 2 * D * E * u ^ 3 + E ^ 2 * u ^ 4 ≤
          ((52 / 100 : ℝ) * D * E + (7 / 100 : ℝ) * E ^ 2) * u ^ 2 := by
        have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
        have hDE : 0 ≤ D * E := mul_nonneg hD_pos.le hE_pos.le
        have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
        have hu_52 : 2 * u ≤ (52 / 100 : ℝ) := by linarith only [hu_lt]
        have h1 : 2 * D * E * u ^ 3 ≤ (52 / 100 : ℝ) * D * E * u ^ 2 := by
          calc 2 * D * E * u ^ 3 = (D * E * u ^ 2) * (2 * u) := by ring
            _ ≤ (D * E * u ^ 2) * (52 / 100 : ℝ) :=
              mul_le_mul_of_nonneg_left hu_52 (mul_nonneg hDE hu2)
            _ = (52 / 100 : ℝ) * D * E * u ^ 2 := by ring
        have h2 : u ^ 2 ≤ 7 / 100 := by nlinarith only [hu_nn, hu_lt]
        have h3 : E ^ 2 * u ^ 4 ≤ (7 / 100 : ℝ) * E ^ 2 * u ^ 2 := by
          calc E ^ 2 * u ^ 4 = (E ^ 2 * u ^ 2) * u ^ 2 := by ring
            _ ≤ (E ^ 2 * u ^ 2) * (7 / 100 : ℝ) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hE2 hu2)
            _ = (7 / 100 : ℝ) * E ^ 2 * u ^ 2 := by ring
        linarith only [h1, h3]
      have hsq_lt : (B + D * u + E * u ^ 2) ^ 2 < A ^ 2 + 4 * t * u ^ 2 := by
        have hid : A ^ 2 + 4 * t * u ^ 2 - (B + D * u + E * u ^ 2) ^ 2 =
            ((A ^ 2 - B ^ 2) - 2 * B * D * u + Q * u ^ 2) +
              (((52 / 100 : ℝ) * D * E + (7 / 100 : ℝ) * E ^ 2) * u ^ 2 -
                (2 * D * E * u ^ 3 + E ^ 2 * u ^ 4)) := by
          dsimp [Q]; ring
        linarith only [hid, hquad_pos, hrem_bound]
      have hrhs_nn : 0 ≤ B + D * u + E * u ^ 2 :=
        add_nonneg (add_nonneg hB_le.le (mul_nonneg hD_pos.le hu_nn))
          (mul_nonneg hE_pos.le (sq_nonneg u))
      exact (Real.lt_sqrt hrhs_nn).mpr hsq_lt

end Papers.arxiv_2501_01583
