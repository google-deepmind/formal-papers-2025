module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Borgers, Natasa Dragovic, Arkadz
   Kirshtein, "Candidate Voter Dynamics", arXiv:2505.03591 (v2),
   https://arxiv.org/abs/2505.03591v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_03591.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Candidate Voter Dynamics: Two-Candidate Dynamics

Closed-form Gaussian–error-function evaluations, partial derivatives, and collision velocity
properties for the two-candidate steepest-ascent model of Borgers, Dragovic, and Kirshtein
(`arXiv:2505.03591v2`). All results are proved under standard Lean axioms.

## Main declarations

* `integral_Iic_exp_neg_sq`, `integral_Ioi_exp_neg_sq`, `integral_Ioo_exp_neg_sq`:
  standard Gaussian integrals on half-lines and bounded open intervals in terms of
  `TauCeti.Real.erf`.
* `integral_Iic_gaussian_product`, `integral_Ioi_gaussian_product`:
  completed-square half-line integrals of products of two Gaussians.
* `twoCandidateShareL_eq_eval`, `twoCandidateShareR_eq_eval`, `twoCandidateShareR_reflection`:
  closed-form evaluation of two-candidate vote shares for Gaussian-smoothed empirical densities
  and left-right reflection symmetry.
* `hasDerivAt_twoCandidateShareLEval`, `hasDerivAt_twoCandidateShareL`,
  `hasDerivAt_twoCandidateShareREval`, `hasDerivAt_twoCandidateShareR`:
  closed-form partial derivatives `\partial S_L / \partial \ell` and
  `\partial S_R / \partial r`.
* `twoCandidate_collision_velocity_continuous`, `twoCandidate_coalesced_gap_deriv_zero`,
  `twoCandidate_splitting_gap_deriv_pos`:
  velocity continuity at collision onset, zero candidate separation rate during coalescence,
  and positive separation rate upon splitting.

## Source correspondence

* `Candidate_voter_arxiv_version.tex` (`arXiv:2505.03591v2`):
  Section 3 (`\label{eq:S_L_evaluated}`–`\label{eq:dS_R_evaluated}`), Section 3.1, and
  Appendix Section 7.1 (`\label{eq:def_I_i}`–`\label{eq:dell_SL_by_dell_ell}`).
-/

public section

namespace Papers.arxiv_2505_03591

open scoped BigOperators Topology
open MeasureTheory Filter Set Real

/-! ### Gaussian and error-function integral identities -/

private lemma intervalIntegral_exp_neg_sq (x y : ℝ) :
    ∫ s in x..y, Real.exp (-s ^ 2) =
      (Real.sqrt Real.pi / 2) * (TauCeti.Real.erf y - TauCeti.Real.erf x) := by
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-s ^ 2) := by fun_prop
  have hsub :=
    (intervalIntegral.integral_interval_sub_left (μ := volume)
      (hcont.intervalIntegrable 0 y) (hcont.intervalIntegrable 0 x)).symm
  have herf : ∀ z : ℝ,
      ∫ s in (0 : ℝ)..z, Real.exp (-s ^ 2) = (Real.sqrt Real.pi / 2) * TauCeti.Real.erf z := by
    intro z
    rw [TauCeti.Real.erf_def]
    have hpi : Real.sqrt Real.pi ≠ 0 := by positivity
    field_simp
  rw [hsub, herf y, herf x]
  ring

/-- Standard Gaussian integral over `(-\infty, a]` expressed via `TauCeti.Real.erf`.
Source correspondence: Appendix Section 7.1, `eq:I_i_almost_there`
(`Candidate_voter_arxiv_version.tex:688-695`). -/
theorem integral_Iic_exp_neg_sq (a : ℝ) :
    ∫ s in Iic a, Real.exp (-s ^ 2) = (Real.sqrt Real.pi / 2) * (1 + TauCeti.Real.erf a) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hlim :=
    MeasureTheory.intervalIntegral_tendsto_integral_Iic
      (μ := volume) (f := fun s : ℝ ↦ Real.exp (-s ^ 2)) a hint.integrableOn tendsto_id
  have hlim' :
      Tendsto (fun y : ℝ ↦ ∫ s in y..a, Real.exp (-s ^ 2)) atBot
        (𝓝 ((Real.sqrt Real.pi / 2) * (TauCeti.Real.erf a - -1))) := by
    have ht :=
      (tendsto_const_nhds (x := TauCeti.Real.erf a) (f := atBot)).sub
        TauCeti.Real.tendsto_erf_atBot
    have ht2 := ht.const_mul (Real.sqrt Real.pi / 2)
    refine ht2.congr' ?_
    filter_upwards with y
    rw [intervalIntegral_exp_neg_sq]
  have hval :
      (Real.sqrt Real.pi / 2) * (TauCeti.Real.erf a - -1) =
        (Real.sqrt Real.pi / 2) * (1 + TauCeti.Real.erf a) := by
    ring
  rw [hval] at hlim'
  exact tendsto_nhds_unique hlim hlim'

/-- Standard Gaussian integral over `(a, \infty)` expressed via `TauCeti.Real.erf`.
Source correspondence: Appendix Section 7.1 (`Candidate_voter_arxiv_version.tex:688-695`). -/
theorem integral_Ioi_exp_neg_sq (a : ℝ) :
    ∫ s in Ioi a, Real.exp (-s ^ 2) = (Real.sqrt Real.pi / 2) * (1 - TauCeti.Real.erf a) := by
  have hint : Integrable (fun s : ℝ ↦ Real.exp (-s ^ 2)) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  have hsplit := integral_add_compl (μ := volume) (s := Iic a) measurableSet_Iic hint
  have hfull : ∫ s : ℝ, Real.exp (-s ^ 2) = Real.sqrt Real.pi := by
    simpa using integral_gaussian (1 : ℝ)
  rw [compl_Iic, integral_Iic_exp_neg_sq, hfull] at hsplit
  linarith

/-- Standard Gaussian integral over a bounded open interval `(a, b)` for `a ≤ b`.
Source correspondence: Appendix Section 7.1 (`Candidate_voter_arxiv_version.tex:688-695`). -/
theorem integral_Ioo_exp_neg_sq (a b : ℝ) (hab : a ≤ b) :
    ∫ s in Ioo a b, Real.exp (-s ^ 2) =
      (Real.sqrt Real.pi / 2) * (TauCeti.Real.erf b - TauCeti.Real.erf a) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral_exp_neg_sq]

/-! ### Completed-square Gaussian product integrals -/

private lemma integral_Iic_comp_affine {b : ℝ} (hb : 0 < b) (c d : ℝ) (g : ℝ → ℝ) :
    ∫ x in Iic c, g (b * x + d) = b⁻¹ * ∫ s in Iic (b * c + d), g s := by
  have hneg : ∫ x in Iic c, g (b * x + d) = ∫ x in Ioi (-c), g (-(b * x) + d) := by
    have h1 := integral_comp_neg_Iic c (fun x : ℝ ↦ g (-(b * x) + d))
    refine Eq.trans ?_ h1
    refine setIntegral_congr_fun measurableSet_Iic fun x _ ↦ ?_
    ring_nf
  have hmul :=
    integral_comp_mul_left_Ioi (fun y : ℝ ↦ g (-y + d)) (-c) hb
  have hneg2 : ∫ y in Ioi (b * -c), g (-y + d) = ∫ s in Iic (b * c), g (s + d) := by
    have h2 := integral_comp_neg_Ioi (b * -c) (fun s : ℝ ↦ g (s + d))
    have hbc : -(b * -c) = b * c := by ring
    rw [hbc] at h2
    exact h2
  have hshift : ∫ s in Iic (b * c), g (s + d) = ∫ s in Iic (b * c + d), g s := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
    have hcomp := MeasureTheory.integral_add_right_eq_self (μ := volume)
      (fun y : ℝ ↦ (Iic (b * c + d)).indicator g y) d
    refine Eq.trans ?_ hcomp
    congr 1
    ext s
    by_cases hs : s ≤ b * c
    · have hs' : s + d ≤ b * c + d := by linarith
      simp [hs, hs']
    · have hs' : ¬ s + d ≤ b * c + d := by linarith
      simp [hs, hs']
  rw [hneg, hmul, smul_eq_mul, hneg2, hshift]

private lemma xiWidth_pos {γ σ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) : 0 < xiWidth γ σ := by
  rw [xiWidth_def]
  exact Real.sqrt_pos.mpr (by positivity)

private lemma xiWidth_sq {γ σ : ℝ} : xiWidth γ σ ^ 2 = γ ^ 2 + σ ^ 2 := by
  rw [xiWidth_def]
  exact Real.sq_sqrt (by positivity)

private lemma complete_square_exponent {σ γ X₀ ℓ x : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    let a := 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2);
    let b := X₀ / σ ^ 2 + ℓ / γ ^ 2;
    let c := X₀ ^ 2 / (2 * σ ^ 2) + ℓ ^ 2 / (2 * γ ^ 2);
    -(x - X₀) ^ 2 / (2 * σ ^ 2) + -(x - ℓ) ^ 2 / (2 * γ ^ 2) =
      (b ^ 2 / (4 * a) - c) - (Real.sqrt a * x - b / (2 * Real.sqrt a)) ^ 2 := by
  dsimp only
  have ha : 0 < 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) := by positivity
  have hsa : Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ^ 2 =
      1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) := Real.sq_sqrt ha.le
  have hsa_ne : Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ≠ 0 := by positivity
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have ha_ne : 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) ≠ 0 := ha.ne'
  calc
    -(x - X₀) ^ 2 / (2 * σ ^ 2) + -(x - ℓ) ^ 2 / (2 * γ ^ 2)
        = ((X₀ / σ ^ 2 + ℓ / γ ^ 2) ^ 2 / (4 * (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2))) -
            (X₀ ^ 2 / (2 * σ ^ 2) + ℓ ^ 2 / (2 * γ ^ 2))) -
          ((1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * x ^ 2 -
            (X₀ / σ ^ 2 + ℓ / γ ^ 2) * x +
            (X₀ / σ ^ 2 + ℓ / γ ^ 2) ^ 2 / (4 * (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)))) := by
          field_simp
          ring
    _ = ((X₀ / σ ^ 2 + ℓ / γ ^ 2) ^ 2 / (4 * (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2))) -
          (X₀ ^ 2 / (2 * σ ^ 2) + ℓ ^ 2 / (2 * γ ^ 2))) -
        (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * x -
          (X₀ / σ ^ 2 + ℓ / γ ^ 2) /
            (2 * Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)))) ^ 2 := by
          congr 1
          calc
            (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * x ^ 2 - (X₀ / σ ^ 2 + ℓ / γ ^ 2) * x +
                (X₀ / σ ^ 2 + ℓ / γ ^ 2) ^ 2 / (4 * (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)))
                = Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ^ 2 * x ^ 2 -
                  (X₀ / σ ^ 2 + ℓ / γ ^ 2) * x +
                  (X₀ / σ ^ 2 + ℓ / γ ^ 2) ^ 2 /
                    (4 * Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ^ 2) := by
                  rw [hsa]
            _ = (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * x -
                  (X₀ / σ ^ 2 + ℓ / γ ^ 2) /
                    (2 * Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)))) ^ 2 := by
                  field_simp
                  ring

private lemma complete_square_prefactor {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    let a := 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2);
    (Real.sqrt Real.pi / 2) / Real.sqrt a =
      (γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2) := by
  dsimp only
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hσ hγ
  have hξ2 : xiWidth γ σ ^ 2 = γ ^ 2 + σ ^ 2 := xiWidth_sq
  have ha : 0 < 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) := by positivity
  have hsa : 0 < Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) := Real.sqrt_pos.mpr ha
  have hprod :
      Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2) = xiWidth γ σ := by
    have hlhs_nonneg :
        0 ≤ Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nonneg, xiWidth_def]
    congr 1
    rw [mul_pow, Real.sq_sqrt ha.le, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    field_simp
  rw [Real.sqrt_div Real.pi_pos.le]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsa_ne : Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ≠ 0 := hsa.ne'
  have hξ_ne : xiWidth γ σ ≠ 0 := hξ.ne'
  rw [div_div, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  calc
    Real.sqrt Real.pi * (xiWidth γ σ * Real.sqrt 2)
        = Real.sqrt Real.pi *
            (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2) *
              Real.sqrt 2) := by rw [hprod]
    _ = Real.sqrt Real.pi *
          (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2 ^ 2)) := by ring
    _ = γ * σ * Real.sqrt Real.pi *
          (2 * Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2))) := by rw [h2]; ring

private lemma complete_square_peak {σ γ X₀ ℓ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    let a := 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2);
    let b := X₀ / σ ^ 2 + ℓ / γ ^ 2;
    let c := X₀ ^ 2 / (2 * σ ^ 2) + ℓ ^ 2 / (2 * γ ^ 2);
    b ^ 2 / (4 * a) - c = -(X₀ - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2) := by
  dsimp only
  rw [xiWidth_sq]
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hξ_ne : γ ^ 2 + σ ^ 2 ≠ 0 := by positivity
  have ha_ne : 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) ≠ 0 := by positivity
  field_simp
  ring

private lemma complete_square_upper_limit {σ γ X₀ ℓ r : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) :
    let a := 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2);
    let b := X₀ / σ ^ 2 + ℓ / γ ^ 2;
    Real.sqrt a * ((ℓ + r) / 2) - b / (2 * Real.sqrt a) =
      ((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by
  dsimp only
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hσ hγ
  have hξ2 : xiWidth γ σ ^ 2 = γ ^ 2 + σ ^ 2 := xiWidth_sq
  have ha : 0 < 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) := by positivity
  have hsa : 0 < Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) := Real.sqrt_pos.mpr ha
  have hprod :
      Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2) = xiWidth γ σ := by
    have hlhs_nonneg :
        0 ≤ Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2) := by
      positivity
    rw [← Real.sqrt_sq hlhs_nonneg, xiWidth_def]
    congr 1
    rw [mul_pow, Real.sq_sqrt ha.le, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hγ_ne : γ ≠ 0 := hγ.ne'
    field_simp
  have hsa_sq : Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ^ 2 =
      1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2) := Real.sq_sqrt ha.le
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hσ_ne : σ ≠ 0 := hσ.ne'
  have hγ_ne : γ ≠ 0 := hγ.ne'
  have hsa_ne : Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ≠ 0 := hsa.ne'
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hξ_ne : xiWidth γ σ ≠ 0 := hξ.ne'
  rw [← hprod]
  have hcross :
      (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * ((ℓ + r) / 2) -
        (X₀ / σ ^ 2 + ℓ / γ ^ 2) /
          (2 * Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)))) *
        (Real.sqrt 2 * (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2))) =
      ((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) := by
    calc
      (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * ((ℓ + r) / 2) -
          (X₀ / σ ^ 2 + ℓ / γ ^ 2) /
            (2 * Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)))) *
          (Real.sqrt 2 * (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * (γ * σ * Real.sqrt 2)))
          = (Real.sqrt (1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) ^ 2 * ((ℓ + r) / 2) -
              (X₀ / σ ^ 2 + ℓ / γ ^ 2) / 2) * (γ * σ * Real.sqrt 2 ^ 2) := by
            field_simp
      _ = ((1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)) * ((ℓ + r) / 2) -
            (X₀ / σ ^ 2 + ℓ / γ ^ 2) / 2) * (γ * σ * 2) := by
            rw [hsa_sq, h2_sq]
      _ = (γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2) := by
            field_simp
            ring
  rw [eq_div_iff (by positivity)]
  exact hcross

private lemma one_add_erf_div (u v : ℝ) :
    1 + TauCeti.Real.erf (u / v) = 1 - TauCeti.Real.erf (-u / v) := by
  rw [neg_div, TauCeti.Real.erf_neg, sub_neg_eq_add]

private lemma one_sub_erf_div (u v : ℝ) :
    1 - TauCeti.Real.erf (u / v) = 1 + TauCeti.Real.erf (-u / v) := by
  rw [neg_div, TauCeti.Real.erf_neg]
  ring

/-- Completed-square integral of the product of two Gaussians over the left voting region
`(-\infty, (\ell + r) / 2]`.
Source correspondence: Appendix Section 7.1, `eq:def_I_i` through `eq:I_i_have_it`
(`Candidate_voter_arxiv_version.tex:653-782`). -/
theorem integral_Iic_gaussian_product {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (X₀ ℓ r : ℝ) :
    ∫ x in Iic ((ℓ + r) / 2),
      Real.exp (-(x - X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - ℓ) ^ 2 / (2 * γ ^ 2)) =
      (γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2) *
        Real.exp (-(X₀ - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
        (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) /
          (Real.sqrt 2 * xiWidth γ σ))) := by
  set a : ℝ := 1 / (2 * σ ^ 2) + 1 / (2 * γ ^ 2)
  set b : ℝ := X₀ / σ ^ 2 + ℓ / γ ^ 2
  set c : ℝ := X₀ ^ 2 / (2 * σ ^ 2) + ℓ ^ 2 / (2 * γ ^ 2)
  set sa : ℝ := Real.sqrt a
  have ha : 0 < a := by positivity
  have hsa : 0 < sa := Real.sqrt_pos.mpr ha
  have hpoint : ∀ x : ℝ,
      Real.exp (-(x - X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - ℓ) ^ 2 / (2 * γ ^ 2)) =
        Real.exp (b ^ 2 / (4 * a) - c) * Real.exp (-(sa * x + -b / (2 * sa)) ^ 2) := by
    intro x
    rw [← Real.exp_add, complete_square_exponent (X₀ := X₀) (ℓ := ℓ) (x := x) hσ hγ,
      Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg]
    congr 2
    ring
  simp_rw [hpoint]
  rw [MeasureTheory.integral_const_mul,
    integral_Iic_comp_affine hsa ((ℓ + r) / 2) (-b / (2 * sa)) (fun s : ℝ ↦ Real.exp (-s ^ 2)),
    integral_Iic_exp_neg_sq]
  have hupper : sa * ((ℓ + r) / 2) + -b / (2 * sa) =
      ((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by
    rw [neg_div, ← sub_eq_add_neg]
    exact complete_square_upper_limit (X₀ := X₀) (ℓ := ℓ) (r := r) hσ hγ
  rw [hupper, complete_square_peak (X₀ := X₀) (ℓ := ℓ) hσ hγ, one_add_erf_div]
  have hpref : sa⁻¹ * (Real.sqrt Real.pi / 2) =
      (γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2) := by
    rw [inv_mul_eq_div]
    exact complete_square_prefactor hσ hγ
  calc
    Real.exp (-(X₀ - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
        (sa⁻¹ * ((Real.sqrt Real.pi / 2) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ)))))
        = (sa⁻¹ * (Real.sqrt Real.pi / 2)) *
            Real.exp (-(X₀ - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
            (1 - TauCeti.Real.erf
              (-((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) /
                (Real.sqrt 2 * xiWidth γ σ))) := by ring
    _ = (γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2) *
          Real.exp (-(X₀ - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ + r) / 2 - X₀) + (σ / γ) * ((r - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ))) := by rw [hpref]

/-- Completed-square integral of the product of two Gaussians over the right voting region
`((\ell + r) / 2, \infty)`, derived by reflecting `x \mapsto -x` in `integral_Iic_gaussian_product`.
Source correspondence: Appendix Section 7.1, `eq:def_I_i_again` and `eq:I_i_have_it_2`
(`Candidate_voter_arxiv_version.tex:812-830`). -/
theorem integral_Ioi_gaussian_product {σ γ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (X₀ ℓ r : ℝ) :
    ∫ x in Ioi ((ℓ + r) / 2),
      Real.exp (-(x - X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - r) ^ 2 / (2 * γ ^ 2)) =
      (γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2) *
        Real.exp (-(X₀ - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
        (1 + TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X₀) - (σ / γ) * ((r - ℓ) / 2)) /
          (Real.sqrt 2 * xiWidth γ σ))) := by
  have hrefl :
      ∫ x in Ioi ((ℓ + r) / 2),
        Real.exp (-(x - X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - r) ^ 2 / (2 * γ ^ 2)) =
      ∫ x in Iic ((-r + -ℓ) / 2),
        Real.exp (-(x - -X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - -r) ^ 2 / (2 * γ ^ 2)) := by
    have hcomp :=
      integral_comp_neg_Ioi ((ℓ + r) / 2)
        (fun x : ℝ ↦
          Real.exp (-(x - -X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - -r) ^ 2 / (2 * γ ^ 2)))
    have hmid : -((ℓ + r) / 2) = (-r + -ℓ) / 2 := by ring
    rw [hmid] at hcomp
    refine Eq.trans ?_ hcomp
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    congr 2 <;> ring_nf
  rw [hrefl, integral_Iic_gaussian_product hσ hγ (-X₀) (-r) (-ℓ)]
  have hsq : (-X₀ - -r) ^ 2 = (X₀ - r) ^ 2 := by ring
  have harg :
      -((γ / σ) * ((-r + -ℓ) / 2 - -X₀) + (σ / γ) * ((-ℓ - -r) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) =
      ((γ / σ) * ((ℓ + r) / 2 - X₀) - (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by ring
  rw [hsq, harg, one_sub_erf_div]

/-! ### Closed-form two-candidate vote shares -/

private lemma twoCandidateShareLEval_eq {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) :
    twoCandidateShareLEval w X γ σ ℓ r =
      γ * ∑ i : Fin n,
        w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) := rfl

private lemma twoCandidateShareREval_eq {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) :
    twoCandidateShareREval w X γ σ ℓ r =
      γ * ∑ i : Fin n,
        w i * (Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (1 + TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) := rfl

private lemma twoCandidateDerivLEval_eq {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) :
    twoCandidateDerivLEval w X γ σ ℓ r =
      γ * ∑ i : Fin n,
        w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - ℓ) /
            (2 * xiWidth γ σ ^ 3)) *
          (1 - TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) +
      γ * ∑ i : Fin n,
        w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) /
            (Real.sqrt (8 * Real.pi) * xiWidth γ σ ^ 2)) *
          (γ / σ - σ / γ) *
          Real.exp (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 /
            (2 * xiWidth γ σ ^ 2)) := rfl

private lemma twoCandidateDerivREval_eq {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) :
    twoCandidateDerivREval w X γ σ ℓ r =
      γ * ∑ i : Fin n,
        w i * (Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - r) /
            (2 * xiWidth γ σ ^ 3)) *
          (1 + TauCeti.Real.erf (-((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) /
            (Real.sqrt 2 * xiWidth γ σ))) -
      γ * ∑ i : Fin n,
        w i * (Real.exp (-(X i - r) ^ 2 / (2 * xiWidth γ σ ^ 2)) /
            (Real.sqrt (8 * Real.pi) * xiWidth γ σ ^ 2)) *
          (γ / σ - σ / γ) *
          Real.exp (-((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) ^ 2 /
            (2 * xiWidth γ σ ^ 2)) := rfl

private lemma twoCandidateCoalescedVel_eq (α β dSL dSR : ℝ) :
    twoCandidateCoalescedVel α β dSL dSR = (1 / 2) * (α * dSL + β * dSR) := rfl

/-- Left-right reflection symmetry relating `twoCandidateShareREval` and `twoCandidateShareLEval`
for `γ > 0` and `σ > 0`.
Source correspondence: Appendix Section 7.1 (`Candidate_voter_arxiv_version.tex:842`). -/
theorem twoCandidateShareR_reflection {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (_hγ : 0 < γ) (_hσ : 0 < σ) (ℓ r : ℝ) :
    twoCandidateShareREval w X γ σ ℓ r =
      twoCandidateShareLEval w (fun i ↦ -X i) γ σ (-r) (-ℓ) := by
  rw [twoCandidateShareREval_eq, twoCandidateShareLEval_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : (-X i - -r) ^ 2 = (X i - r) ^ 2 := by ring
  have harg :
      -((γ / σ) * ((-r + -ℓ) / 2 - -X i) + (σ / γ) * ((-ℓ - -r) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) =
      ((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) /
        (Real.sqrt 2 * xiWidth γ σ) := by ring
  rw [hsq, harg, one_sub_erf_div]

private lemma integrableOn_gaussian_product_Iic {σ γ : ℝ} (hσ : 0 < σ) (X₀ ℓ r : ℝ) :
    IntegrableOn
      (fun x : ℝ ↦
        Real.exp (-(x - X₀) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - ℓ) ^ 2 / (2 * γ ^ 2)))
      (Iic ((ℓ + r) / 2)) := by
  have hbase : Integrable (fun x : ℝ ↦ Real.exp (-(x - X₀) ^ 2 / (2 * σ ^ 2))) := by
    have h0 :=
      (integrable_exp_neg_mul_sq (b := (2 * σ ^ 2)⁻¹) (by positivity)).comp_sub_right X₀
    refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only [Function.comp_apply]
    congr 1
    ring
  refine hbase.integrableOn.mono' (by fun_prop) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hle : Real.exp (-(x - ℓ) ^ 2 / (2 * γ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (x - ℓ)]) (by positivity)
  nlinarith [Real.exp_pos (-(x - X₀) ^ 2 / (2 * σ ^ 2))]

/-- Closed-form evaluation of the left candidate's vote share `S_L(\ell, r)` for a Gaussian-smoothed
empirical opinion density.
Source correspondence: `eq:S_L_evaluated` (`Candidate_voter_arxiv_version.tex:374-377`) and
Appendix Section 7.1, `eq:SL` (`Candidate_voter_arxiv_version.tex:784-795`). -/
theorem twoCandidateShareL_eq_eval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ℓ r : ℝ) :
    twoCandidateShareL (smoothOpinionDensity w X σ) γ ℓ r =
      twoCandidateShareLEval w X γ σ ℓ r := by
  rw [twoCandidateShareL_def, ← integral_Iic_eq_integral_Iio]
  have hintegrand : ∀ x : ℝ,
      smoothOpinionDensity w X σ x * loyaltyFactor γ ℓ x =
        ∑ i : Fin n, (w i / Real.sqrt (2 * Real.pi * σ ^ 2)) *
          (Real.exp (-(x - X i) ^ 2 / (2 * σ ^ 2)) * Real.exp (-(x - ℓ) ^ 2 / (2 * γ ^ 2))) := by
    intro x
    rw [smoothOpinionDensity_def, loyaltyFactor_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gaussianKernel_def]
    ring
  simp_rw [hintegrand]
  rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
    (integrableOn_gaussian_product_Iic hσ (X i) ℓ r).const_mul _]
  rw [twoCandidateShareLEval_eq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, integral_Iic_gaussian_product hσ hγ (X i) ℓ r]
  have hξ : 0 < xiWidth γ σ := xiWidth_pos hσ hγ
  have hnorm :
      (1 / Real.sqrt (2 * Real.pi * σ ^ 2)) * ((γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2)) =
        γ / (2 * xiWidth γ σ) := by
    have hsqrt1 : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt 2 * Real.sqrt Real.pi * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, Real.sqrt_sq hσ.le]
    have hsqrt2 : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
      Real.sqrt_div Real.pi_pos.le 2
    rw [hsqrt1, hsqrt2]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hpi : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hξ_ne : xiWidth γ σ ≠ 0 := hξ.ne'
    calc
      (1 / (Real.sqrt 2 * Real.sqrt Real.pi * σ)) *
          ((γ * σ / xiWidth γ σ) * (Real.sqrt Real.pi / Real.sqrt 2))
          = (γ * σ * Real.sqrt Real.pi) /
              (Real.sqrt 2 ^ 2 * Real.sqrt Real.pi * σ * xiWidth γ σ) := by ring
      _ = (γ * σ * Real.sqrt Real.pi) /
            (2 * Real.sqrt Real.pi * σ * xiWidth γ σ) := by rw [h2]
      _ = γ / (2 * xiWidth γ σ) := by field_simp
  calc
    (w i / Real.sqrt (2 * Real.pi * σ ^ 2)) *
        ((γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2) *
          Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ))))
        = w i * ((1 / Real.sqrt (2 * Real.pi * σ ^ 2)) *
            ((γ * σ / xiWidth γ σ) * Real.sqrt (Real.pi / 2))) *
          Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ))) := by ring
    _ = γ * (w i * (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
              (Real.sqrt 2 * xiWidth γ σ)))) := by
          rw [hnorm]
          ring

/-- Closed-form evaluation of the right candidate's vote share `S_R(\ell, r)` for a
Gaussian-smoothed empirical opinion density.
Source correspondence: `eq:S_R_evaluated` (`Candidate_voter_arxiv_version.tex:378-382`) and
Appendix Section 7.1, `eq:SR` (`Candidate_voter_arxiv_version.tex:801-843`). -/
theorem twoCandidateShareR_eq_eval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ℓ r : ℝ) :
    twoCandidateShareR (smoothOpinionDensity w X σ) γ ℓ r =
      twoCandidateShareREval w X γ σ ℓ r := by
  have hrefl :
      twoCandidateShareR (smoothOpinionDensity w X σ) γ ℓ r =
        twoCandidateShareL (smoothOpinionDensity w (fun i ↦ -X i) σ) γ (-r) (-ℓ) := by
    rw [twoCandidateShareR_def, twoCandidateShareL_def, ← integral_Iic_eq_integral_Iio]
    have hcomp :=
      integral_comp_neg_Ioi ((ℓ + r) / 2)
        (fun x : ℝ ↦ smoothOpinionDensity w (fun i ↦ -X i) σ x * loyaltyFactor γ (-r) x)
    have hmid : -((ℓ + r) / 2) = (-r + -ℓ) / 2 := by ring
    rw [hmid] at hcomp
    refine Eq.trans ?_ hcomp
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [smoothOpinionDensity_def, smoothOpinionDensity_def, loyaltyFactor_def, loyaltyFactor_def,
      Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [gaussianKernel_def, gaussianKernel_def]
    congr 1
    · congr 2
      ring_nf
    · congr 2
      ring_nf
  rw [hrefl, twoCandidateShareL_eq_eval w (fun i ↦ -X i) hσ hγ (-r) (-ℓ),
    ← twoCandidateShareR_reflection w X hγ hσ ℓ r]

/-! ### Closed-form partial derivatives -/

private lemma hasDerivAt_twoCandidateShareLEval_term {γ σ : ℝ} (hσ : 0 < σ) (hγ : 0 < γ)
    (Xi ℓ r : ℝ) :
    let ξ := xiWidth γ σ;
    HasDerivAt
      (fun ℓ' : ℝ ↦
        (Real.exp (-(Xi - ℓ') ^ 2 / (2 * ξ ^ 2)) / (2 * ξ)) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ' + r) / 2 - Xi) + (σ / γ) * ((r - ℓ') / 2)) /
              (Real.sqrt 2 * ξ))))
      ((Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) * (Xi - ℓ) / (2 * ξ ^ 3)) *
          (1 - TauCeti.Real.erf
            (-((γ / σ) * ((ℓ + r) / 2 - Xi) + (σ / γ) * ((r - ℓ) / 2)) /
              (Real.sqrt 2 * ξ))) +
        (Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) / (Real.sqrt (8 * Real.pi) * ξ ^ 2)) *
          (γ / σ - σ / γ) *
          Real.exp
            (-((γ / σ) * ((ℓ + r) / 2 - Xi) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2)))
      ℓ := by
  dsimp only
  set ξ : ℝ := xiWidth γ σ
  have hξ : 0 < ξ := xiWidth_pos hσ hγ
  have hξ_ne : ξ ≠ 0 := hξ.ne'
  have hexp1_inner :
      HasDerivAt (fun ℓ' : ℝ ↦ -(Xi - ℓ') ^ 2 / (2 * ξ ^ 2))
        ((Xi - ℓ) / ξ ^ 2) ℓ := by
    have h1 : HasDerivAt (fun ℓ' : ℝ ↦ Xi - ℓ') (-1) ℓ := by
      simpa using (hasDerivAt_id' ℓ).const_sub Xi
    have h2 : HasDerivAt (fun ℓ' : ℝ ↦ (Xi - ℓ') ^ 2) (2 * (Xi - ℓ) ^ 1 * (-1)) ℓ :=
      h1.pow 2
    have h3 := (h2.neg).div_const (2 * ξ ^ 2)
    convert h3 using 1
    field_simp
  have hA :
      HasDerivAt (fun ℓ' : ℝ ↦ Real.exp (-(Xi - ℓ') ^ 2 / (2 * ξ ^ 2)) / (2 * ξ))
        (Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) * (Xi - ℓ) / (2 * ξ ^ 3)) ℓ := by
    have h1 := (Real.hasDerivAt_exp _).comp ℓ hexp1_inner
    have h2 := h1.div_const (2 * ξ)
    dsimp only [Function.comp_def] at h2
    convert h2 using 1
    ring
  set g : ℝ → ℝ := fun ℓ' ↦
    -((γ / σ) * ((ℓ' + r) / 2 - Xi) + (σ / γ) * ((r - ℓ') / 2)) / (Real.sqrt 2 * ξ)
  have hg :
      HasDerivAt g (-(γ / σ - σ / γ) / (2 * Real.sqrt 2 * ξ)) ℓ := by
    have hlin : ∀ ℓ' : ℝ,
        g ℓ' = (-(γ / σ - σ / γ) / (2 * Real.sqrt 2 * ξ)) * ℓ' +
          (-((γ / σ) * (r / 2 - Xi) + (σ / γ) * (r / 2)) / (Real.sqrt 2 * ξ)) := by
      intro ℓ'
      dsimp only [g]
      ring
    rw [funext hlin]
    simpa using
      ((hasDerivAt_id' ℓ).const_mul (-(γ / σ - σ / γ) / (2 * Real.sqrt 2 * ξ))).add_const
        (-((γ / σ) * (r / 2 - Xi) + (σ / γ) * (r / 2)) / (Real.sqrt 2 * ξ))
  have hB :
      HasDerivAt (fun ℓ' : ℝ ↦ 1 - TauCeti.Real.erf (g ℓ'))
        (-((2 / Real.sqrt Real.pi * Real.exp (-g ℓ ^ 2)) *
          (-(γ / σ - σ / γ) / (2 * Real.sqrt 2 * ξ)))) ℓ :=
    ((TauCeti.Real.hasDerivAt_erf (g ℓ)).comp ℓ hg).const_sub 1
  have hprod := hA.mul hB
  convert hprod using 1
  have hg_sq : -g ℓ ^ 2 =
      -((γ / σ) * ((ℓ + r) / 2 - Xi) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2) := by
    dsimp only [g]
    rw [div_pow, mul_pow, Real.sq_sqrt zero_le_two]
    ring
  have h8pi : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt 2 * Real.sqrt Real.pi := by
    have h8 : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
    rw [Real.sqrt_mul (by positivity), h8, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  rw [hg_sq, h8pi]
  have h2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hcoeff :
      (1 / (2 * ξ)) * (2 / Real.sqrt Real.pi) * (1 / (2 * Real.sqrt 2 * ξ)) =
        1 / (2 * Real.sqrt 2 * Real.sqrt Real.pi * ξ ^ 2) := by
    field_simp
  calc
    (Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) * (Xi - ℓ) / (2 * ξ ^ 3)) *
        (1 - TauCeti.Real.erf (g ℓ)) +
      (Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) /
          (2 * Real.sqrt 2 * Real.sqrt Real.pi * ξ ^ 2)) *
        (γ / σ - σ / γ) *
        Real.exp
          (-((γ / σ) * ((ℓ + r) / 2 - Xi) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2))
        = (Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) * (Xi - ℓ) / (2 * ξ ^ 3)) *
            (1 - TauCeti.Real.erf (g ℓ)) +
          Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) *
            ((1 / (2 * ξ)) * (2 / Real.sqrt Real.pi) * (1 / (2 * Real.sqrt 2 * ξ))) *
            (γ / σ - σ / γ) *
            Real.exp
              (-((γ / σ) * ((ℓ + r) / 2 - Xi) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 / (2 * ξ ^ 2)) := by
          rw [hcoeff]
          ring
    _ = Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) * (Xi - ℓ) / (2 * ξ ^ 3) *
          (1 - TauCeti.Real.erf (g ℓ)) +
        Real.exp (-(Xi - ℓ) ^ 2 / (2 * ξ ^ 2)) / (2 * ξ) *
          -((2 / Real.sqrt Real.pi *
              Real.exp
                (-((γ / σ) * ((ℓ + r) / 2 - Xi) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 /
                  (2 * ξ ^ 2))) *
            (-(γ / σ - σ / γ) / (2 * Real.sqrt 2 * ξ))) := by
          ring

/-- Closed-form partial derivative `\partial S_L / \partial \ell` of the evaluated vote share.
Source correspondence: `eq:dS_L_evaluated` (`Candidate_voter_arxiv_version.tex:384-391`) and
Appendix Section 7.1, `eq:dell_SL_by_dell_ell` (`Candidate_voter_arxiv_version.tex:850-873`). -/
theorem hasDerivAt_twoCandidateShareLEval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ℓ r : ℝ) :
    HasDerivAt (fun ℓ' ↦ twoCandidateShareLEval w X γ σ ℓ' r)
      (twoCandidateDerivLEval w X γ σ ℓ r) ℓ := by
  have hsum0 :=
    HasDerivAt.sum fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) ↦
      (hasDerivAt_twoCandidateShareLEval_term hσ hγ (X i) ℓ r).const_mul (w i)
  have hsum :
      HasDerivAt
        (fun ℓ' : ℝ ↦
          ∑ i : Fin n,
            w i * (Real.exp (-(X i - ℓ') ^ 2 / (2 * xiWidth γ σ ^ 2)) / (2 * xiWidth γ σ)) *
              (1 - TauCeti.Real.erf
                (-((γ / σ) * ((ℓ' + r) / 2 - X i) + (σ / γ) * ((r - ℓ') / 2)) /
                  (Real.sqrt 2 * xiWidth γ σ))))
        (∑ i : Fin n,
          w i *
            ((Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) * (X i - ℓ) /
                (2 * xiWidth γ σ ^ 3)) *
              (1 - TauCeti.Real.erf
                (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) /
                  (Real.sqrt 2 * xiWidth γ σ))) +
              (Real.exp (-(X i - ℓ) ^ 2 / (2 * xiWidth γ σ ^ 2)) /
                  (Real.sqrt (8 * Real.pi) * xiWidth γ σ ^ 2)) *
                (γ / σ - σ / γ) *
                Real.exp
                  (-((γ / σ) * ((ℓ + r) / 2 - X i) + (σ / γ) * ((r - ℓ) / 2)) ^ 2 /
                    (2 * xiWidth γ σ ^ 2))))
        ℓ := by
    convert hsum0 using 1
    funext ℓ'
    simp [Finset.sum_apply, mul_assoc]
  simp_rw [twoCandidateShareLEval_eq]
  rw [twoCandidateDerivLEval_eq]
  convert hsum.const_mul γ using 1
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Closed-form partial derivative `\partial S_L / \partial \ell` of the integral vote share
`twoCandidateShareL` for a Gaussian-smoothed empirical opinion density.
Source correspondence: `eq:dS_L_evaluated` (`Candidate_voter_arxiv_version.tex:384-391`). -/
theorem hasDerivAt_twoCandidateShareL {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ℓ r : ℝ) :
    HasDerivAt (fun ℓ' ↦ twoCandidateShareL (smoothOpinionDensity w X σ) γ ℓ' r)
      (twoCandidateDerivLEval w X γ σ ℓ r) ℓ :=
  (hasDerivAt_twoCandidateShareLEval w X hσ hγ ℓ r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun ℓ' ↦ twoCandidateShareL_eq_eval w X hσ hγ ℓ' r)

private lemma twoCandidateDerivR_reflection {n : ℕ} (w X : Fin n → ℝ) (γ σ ℓ r : ℝ) :
    twoCandidateDerivREval w X γ σ ℓ r =
      -twoCandidateDerivLEval w (fun i ↦ -X i) γ σ (-r) (-ℓ) := by
  rw [twoCandidateDerivREval_eq, twoCandidateDerivLEval_eq]
  have hneg_mul : ∀ x : ℝ, -(γ * x) = γ * -x := fun x ↦ by ring
  have hsub_add : ∀ x y : ℝ, x - y = x + -y := fun x y ↦ sub_eq_add_neg x y
  rw [hsub_add (γ * _), neg_add, hneg_mul, hneg_mul, hneg_mul]
  refine congrArg₂ (· + ·)
    (congrArg (fun x : ℝ ↦ γ * x) ?_) (congrArg (fun x : ℝ ↦ γ * x) ?_)
  · rw [← Finset.sum_neg_distrib]
    congr 1
    funext i
    have hsq : (-X i - -r) ^ 2 = (X i - r) ^ 2 := by ring
    have hlin : -X i - -r = -(X i - r) := by ring
    have harg :
        -((γ / σ) * ((-r + -ℓ) / 2 - -X i) + (σ / γ) * ((-ℓ - -r) / 2)) /
          (Real.sqrt 2 * xiWidth γ σ) =
        ((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) /
          (Real.sqrt 2 * xiWidth γ σ) := by ring
    rw [hsq, hlin, harg, one_sub_erf_div]
    ring
  · refine congrArg Neg.neg ?_
    congr 1
    funext i
    have hsq : (-X i - -r) ^ 2 = (X i - r) ^ 2 := by ring
    have harg2 :
        ((γ / σ) * ((-r + -ℓ) / 2 - -X i) + (σ / γ) * ((-ℓ - -r) / 2)) ^ 2 =
        ((γ / σ) * ((ℓ + r) / 2 - X i) - (σ / γ) * ((r - ℓ) / 2)) ^ 2 := by ring
    rw [hsq, harg2]

/-- Closed-form partial derivative `\partial S_R / \partial r` of the evaluated vote share,
obtained from `hasDerivAt_twoCandidateShareLEval` by left-right reflection.
Source correspondence: `eq:dS_R_evaluated` (`Candidate_voter_arxiv_version.tex:393-400`) and
Appendix Section 7.1 (`Candidate_voter_arxiv_version.tex:877-891`). -/
theorem hasDerivAt_twoCandidateShareREval {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ℓ r : ℝ) :
    HasDerivAt (fun r' ↦ twoCandidateShareREval w X γ σ ℓ r')
      (twoCandidateDerivREval w X γ σ ℓ r) r := by
  have hcomp :=
    (hasDerivAt_twoCandidateShareLEval w (fun i ↦ -X i) hσ hγ (-r) (-ℓ)).comp r
      (hasDerivAt_neg r)
  dsimp only [Function.comp_def] at hcomp
  have hfn :
      (fun r' : ℝ ↦ twoCandidateShareLEval w (fun i ↦ -X i) γ σ (-r') (-ℓ)) =
        fun r' : ℝ ↦ twoCandidateShareREval w X γ σ ℓ r' := by
    funext r'
    exact (twoCandidateShareR_reflection w X hγ hσ ℓ r').symm
  rw [hfn, mul_neg_one, ← twoCandidateDerivR_reflection] at hcomp
  exact hcomp

/-- Closed-form partial derivative `\partial S_R / \partial r` of the integral vote share
`twoCandidateShareR` for a Gaussian-smoothed empirical opinion density.
Source correspondence: `eq:dS_R_evaluated` (`Candidate_voter_arxiv_version.tex:393-400`). -/
theorem hasDerivAt_twoCandidateShareR {n : ℕ} (w X : Fin n → ℝ) {γ σ : ℝ}
    (hσ : 0 < σ) (hγ : 0 < γ) (ℓ r : ℝ) :
    HasDerivAt (fun r' ↦ twoCandidateShareR (smoothOpinionDensity w X σ) γ ℓ r')
      (twoCandidateDerivREval w X γ σ ℓ r) r :=
  (hasDerivAt_twoCandidateShareREval w X hσ hγ ℓ r).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun r' ↦ twoCandidateShareR_eq_eval w X hσ hγ ℓ r')

/-! ### Section 3.1: Collision dynamics properties -/

/-- At the threshold `\alpha \partial_\ell S_L = \beta \partial_r S_R`, the coalesced candidate
velocity matches both individual steepest-ascent velocities continuously.
Source correspondence: Section 3.1 (`Candidate_voter_arxiv_version.tex:407-412`). -/
theorem twoCandidate_collision_velocity_continuous {α β dSL dSR : ℝ}
    (h : α * dSL = β * dSR) :
    (twoCandidateCoalescedVel α β dSL dSR, twoCandidateCoalescedVel α β dSL dSR) =
      (α * dSL, β * dSR) := by
  rw [twoCandidateCoalescedVel_eq]
  ext <;> dsimp <;> linarith

/-- During a coalesced trajectory (`IsTwoCandidateCoalescedSol`) with `γ > 0`, integrable density
`f (·, t)`, and differentiable vote shares, the candidate separation `r - \ell` has zero time
derivative.
Source correspondence: Section 3.1 (`Candidate_voter_arxiv_version.tex:407-410`). -/
theorem twoCandidate_coalesced_gap_deriv_zero {f : ℝ → ℝ → ℝ} {γ α β : ℝ} (_hγ : 0 < γ)
    {ℓ r : ℝ → ℝ} {s : Set ℝ} (hsol : IsTwoCandidateCoalescedSol f γ α β ℓ r s)
    {t : ℝ} (ht : t ∈ s)
    (_hf_int : Integrable (fun x ↦ f x t))
    (_hdL : DifferentiableAt ℝ (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t))
    (_hdR : DifferentiableAt ℝ (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t)) :
    HasDerivAt (fun u ↦ r u - ℓ u) 0 t := by
  obtain ⟨_, _, hℓ, hr⟩ := hsol t ht
  have hsub : HasDerivAt (fun u ↦ r u - ℓ u)
      (twoCandidateCoalescedVel α β
        (deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t))
        (deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t)) -
       twoCandidateCoalescedVel α β
        (deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t))
        (deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t))) t :=
    hr.sub hℓ
  rwa [sub_self] at hsub

/-- Once `\alpha \partial_\ell S_L < \beta \partial_r S_R` along a separated steepest-ascent
trajectory (`IsTwoCandidateSeparatedSol`) with `γ > 0`, integrable density `f (·, t)`, and
differentiable vote shares, the candidate separation `r - \ell` has strictly positive time
derivative.
Source correspondence: Section 3.1 (`Candidate_voter_arxiv_version.tex:412`). -/
theorem twoCandidate_splitting_gap_deriv_pos {f : ℝ → ℝ → ℝ} {γ α β : ℝ} (_hγ : 0 < γ)
    {ℓ r : ℝ → ℝ} {s : Set ℝ} (hsol : IsTwoCandidateSeparatedSol f γ α β ℓ r s)
    {t : ℝ} (ht : t ∈ s)
    (_hf_int : Integrable (fun x ↦ f x t))
    (_hdL : DifferentiableAt ℝ (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t))
    (_hdR : DifferentiableAt ℝ (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t))
    (hsplit :
      α * deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t) <
        β * deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t)) :
    HasDerivAt (fun u ↦ r u - ℓ u)
      (β * deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t) -
        α * deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t)) t ∧
    0 < β * deriv (fun r' ↦ twoCandidateShareR (fun x ↦ f x t) γ (ℓ t) r') (r t) -
      α * deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ f x t) γ ℓ' (r t)) (ℓ t) := by
  obtain ⟨hℓ, hr⟩ := hsol t ht
  exact ⟨hr.sub hℓ, sub_pos.mpr hsplit⟩

private lemma integrable_smoothOpinionDensity_aux {n : ℕ} (w X : Fin n → ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x ↦ smoothOpinionDensity w X σ x) := by
  have hterm : ∀ i : Fin n, Integrable (fun x : ℝ ↦ w i * gaussianKernel σ (x - X i)) := by
    intro i
    have h0 :=
      (integrable_exp_neg_mul_sq (b := (2 * σ ^ 2)⁻¹) (by positivity)).comp_sub_right (X i)
    have hexp : Integrable (fun x : ℝ ↦ Real.exp (-(x - X i) ^ 2 / (2 * σ ^ 2))) := by
      refine h0.congr (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only [Function.comp_apply]
      congr 1
      ring
    have hkern : Integrable (fun x : ℝ ↦ gaussianKernel σ (x - X i)) := by
      have heq : (fun x : ℝ ↦ gaussianKernel σ (x - X i)) =
          fun x : ℝ ↦ Real.exp (-(x - X i) ^ 2 / (2 * σ ^ 2)) /
            Real.sqrt (2 * Real.pi * σ ^ 2) := by
        funext x
        exact gaussianKernel_def σ (x - X i)
      rw [heq]
      exact hexp.div_const _
    exact hkern.const_mul (w i)
  have hfun : (fun x : ℝ ↦ smoothOpinionDensity w X σ x) =
      fun x : ℝ ↦ ∑ i ∈ (Finset.univ : Finset (Fin n)), w i * gaussianKernel σ (x - X i) := by
    funext x
    exact smoothOpinionDensity_def w X σ x
  rw [hfun]
  suffices hs : ∀ s : Finset (Fin n),
      Integrable (fun x : ℝ ↦ ∑ i ∈ s, w i * gaussianKernel σ (x - X i)) from
    hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun x : ℝ ↦ ∑ i ∈ (∅ : Finset (Fin n)),
        w i * gaussianKernel σ (x - X i)) = 0 := by
      funext _
      exact Finset.sum_empty
    rw [h0]
    exact integrable_zero _ _ _
  | @insert a s ha ih =>
    have hins :
        (fun x : ℝ ↦ ∑ i ∈ insert a s, w i * gaussianKernel σ (x - X i)) =
          fun x : ℝ ↦ w a * gaussianKernel σ (x - X a) +
            ∑ i ∈ s, w i * gaussianKernel σ (x - X i) := by
      funext _
      exact Finset.sum_insert ha
    rw [hins]
    exact (hterm a).add ih

/-- Closed-form specialization of `twoCandidate_splitting_gap_deriv_pos` for a time-dependent
Gaussian-smoothed empirical electorate `smoothOpinionDensity (w t) (X t) σ`.
Source correspondence: Section 3.1 (`Candidate_voter_arxiv_version.tex:412`). -/
theorem twoCandidate_splitting_gap_deriv_pos_smooth {n : ℕ} {w X : ℝ → Fin n → ℝ}
    {γ σ α β : ℝ} (hσ : 0 < σ) (hγ : 0 < γ) {ℓ r : ℝ → ℝ} {s : Set ℝ}
    (hsol : IsTwoCandidateSeparatedSol
      (fun x t ↦ smoothOpinionDensity (w t) (X t) σ x) γ α β ℓ r s)
    {t : ℝ} (ht : t ∈ s)
    (hsplit : α * twoCandidateDerivLEval (w t) (X t) γ σ (ℓ t) (r t) <
      β * twoCandidateDerivREval (w t) (X t) γ σ (ℓ t) (r t)) :
    HasDerivAt (fun u ↦ r u - ℓ u)
      (β * twoCandidateDerivREval (w t) (X t) γ σ (ℓ t) (r t) -
        α * twoCandidateDerivLEval (w t) (X t) γ σ (ℓ t) (r t)) t ∧
    0 < β * twoCandidateDerivREval (w t) (X t) γ σ (ℓ t) (r t) -
      α * twoCandidateDerivLEval (w t) (X t) γ σ (ℓ t) (r t) := by
  have hhasL := hasDerivAt_twoCandidateShareL (w t) (X t) hσ hγ (ℓ t) (r t)
  have hhasR := hasDerivAt_twoCandidateShareR (w t) (X t) hσ hγ (ℓ t) (r t)
  have hdL :
      deriv (fun ℓ' ↦ twoCandidateShareL (smoothOpinionDensity (w t) (X t) σ) γ ℓ' (r t)) (ℓ t) =
        twoCandidateDerivLEval (w t) (X t) γ σ (ℓ t) (r t) :=
    hhasL.deriv
  have hdR :
      deriv (fun r' ↦ twoCandidateShareR (smoothOpinionDensity (w t) (X t) σ) γ (ℓ t) r') (r t) =
        twoCandidateDerivREval (w t) (X t) γ σ (ℓ t) (r t) :=
    hhasR.deriv
  have h := twoCandidate_splitting_gap_deriv_pos hγ hsol ht
    (integrable_smoothOpinionDensity_aux (w t) (X t) hσ)
    hhasL.differentiableAt hhasR.differentiableAt (by rwa [hdL, hdR])
  rwa [hdL, hdR] at h

private lemma twoCandidateDerivREval_symm_two (a γ σ c : ℝ) :
    twoCandidateDerivREval (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then -a else a) γ σ (-c) c =
    -twoCandidateDerivLEval (fun _ : Fin 2 ↦ (1 / 2 : ℝ))
      (fun i : Fin 2 ↦ if i = 0 then -a else a) γ σ (-c) c := by
  rw [twoCandidateDerivREval_eq, twoCandidateDerivLEval_eq]
  simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  set ξ := xiWidth γ σ
  have he1 :
      -((γ / σ) * ((-c + c) / 2 - -a) - (σ / γ) * ((c - -c) / 2)) / (Real.sqrt 2 * ξ) =
      -(-((γ / σ) * ((-c + c) / 2 - a) + (σ / γ) * ((c - -c) / 2)) / (Real.sqrt 2 * ξ)) := by
    ring
  have he2 :
      -((γ / σ) * ((-c + c) / 2 - a) - (σ / γ) * ((c - -c) / 2)) / (Real.sqrt 2 * ξ) =
      -(-((γ / σ) * ((-c + c) / 2 - -a) + (σ / γ) * ((c - -c) / 2)) / (Real.sqrt 2 * ξ)) := by
    ring
  have hsq1 : -(-a - c) ^ 2 / (2 * ξ ^ 2) = -(a - -c) ^ 2 / (2 * ξ ^ 2) := by ring
  have hsq2 : -(a - c) ^ 2 / (2 * ξ ^ 2) = -(-a - -c) ^ 2 / (2 * ξ ^ 2) := by ring
  have hsq3 :
      -((γ / σ) * ((-c + c) / 2 - -a) - (σ / γ) * ((c - -c) / 2)) ^ 2 / (2 * ξ ^ 2) =
      -((γ / σ) * ((-c + c) / 2 - a) + (σ / γ) * ((c - -c) / 2)) ^ 2 / (2 * ξ ^ 2) := by
    ring
  have hsq4 :
      -((γ / σ) * ((-c + c) / 2 - a) - (σ / γ) * ((c - -c) / 2)) ^ 2 / (2 * ξ ^ 2) =
      -((γ / σ) * ((-c + c) / 2 - -a) + (σ / γ) * ((c - -c) / 2)) ^ 2 / (2 * ξ ^ 2) := by
    ring
  rw [he1, he2, TauCeti.Real.erf_neg, TauCeti.Real.erf_neg, hsq1, hsq2, hsq3, hsq4]
  ring

/-- Non-vacuity of `IsTwoCandidateSeparatedSol` on all of `ℝ`: for a symmetric two-cluster
Gaussian-smoothed electorate with distinct cluster opinions `X t 0 = -2 ≠ 2 = X t 1` and
`γ = σ = α = β = 1`, the intermediate value theorem produces a stationary equilibrium
`ℓ(t) = -c < c = r(t)` solving the separated steepest-ascent ODE globally. -/
theorem exists_twoCandidateSeparatedSol_smooth :
    ∃ (w X : ℝ → Fin 2 → ℝ) (ℓ r : ℝ → ℝ),
      (∀ t i, 0 ≤ w t i) ∧ (∀ t, ∑ i, w t i = 1) ∧
      (∀ t, X t 0 ≠ X t 1) ∧ (∀ t, ℓ t < r t) ∧
      IsTwoCandidateSeparatedSol
        (fun x t ↦ smoothOpinionDensity (w t) (X t) 1 x) 1 1 1 ℓ r Set.univ := by
  let w₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let X₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then -2 else 2
  let g : ℝ → ℝ := fun c ↦ twoCandidateDerivLEval w₀ X₀ 1 1 (-c) c
  have hξ : 0 < xiWidth 1 1 := xiWidth_pos zero_lt_one zero_lt_one
  have hg_cont : Continuous g := by
    have hfun : g = fun c ↦
        (1 / 2 : ℝ) * (Real.exp (-(-2 - -c) ^ 2 / (2 * xiWidth 1 1 ^ 2)) * (-2 - -c) /
          (2 * xiWidth 1 1 ^ 3)) *
          (1 - TauCeti.Real.erf (-((1 / 1) * ((-c + c) / 2 - -2) +
            (1 / 1) * ((c - -c) / 2)) / (Real.sqrt 2 * xiWidth 1 1))) +
        (1 / 2 : ℝ) * (Real.exp (-(2 - -c) ^ 2 / (2 * xiWidth 1 1 ^ 2)) * (2 - -c) /
          (2 * xiWidth 1 1 ^ 3)) *
          (1 - TauCeti.Real.erf (-((1 / 1) * ((-c + c) / 2 - 2) +
            (1 / 1) * ((c - -c) / 2)) / (Real.sqrt 2 * xiWidth 1 1))) := by
      funext c
      simp only [g, twoCandidateDerivLEval_eq, w₀, X₀, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      ring
    rw [hfun]
    have h1 : Continuous fun c : ℝ ↦
        Real.exp (-(-2 - -c) ^ 2 / (2 * xiWidth 1 1 ^ 2)) * (-2 - -c) /
          (2 * xiWidth 1 1 ^ 3) := by
      fun_prop
    have h2 : Continuous fun c : ℝ ↦
        1 - TauCeti.Real.erf (-((1 / 1) * ((-c + c) / 2 - -2) +
          (1 / 1) * ((c - -c) / 2)) / (Real.sqrt 2 * xiWidth 1 1)) :=
      continuous_const.sub (TauCeti.Real.continuous_erf.comp (by fun_prop))
    have h3 : Continuous fun c : ℝ ↦
        Real.exp (-(2 - -c) ^ 2 / (2 * xiWidth 1 1 ^ 2)) * (2 - -c) /
          (2 * xiWidth 1 1 ^ 3) := by
      fun_prop
    have h4 : Continuous fun c : ℝ ↦
        1 - TauCeti.Real.erf (-((1 / 1) * ((-c + c) / 2 - 2) +
          (1 / 1) * ((c - -c) / 2)) / (Real.sqrt 2 * xiWidth 1 1)) :=
      continuous_const.sub (TauCeti.Real.continuous_erf.comp (by fun_prop))
    exact ((continuous_const.mul h1).mul h2).add ((continuous_const.mul h3).mul h4)
  have hg0 : g 0 < 0 := by
    have hval : g 0 =
        -(Real.exp (-4 / (2 * xiWidth 1 1 ^ 2)) / xiWidth 1 1 ^ 3) *
          TauCeti.Real.erf (2 / (Real.sqrt 2 * xiWidth 1 1)) := by
      simp only [g, twoCandidateDerivLEval_eq, w₀, X₀, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      have harg : -((1 / 1 : ℝ) * ((-0 + 0) / 2 - -2) + (1 / 1) * ((0 - -0) / 2)) /
          (Real.sqrt 2 * xiWidth 1 1) = -(2 / (Real.sqrt 2 * xiWidth 1 1)) := by
        ring
      have harg2 : -((1 / 1 : ℝ) * ((-0 + 0) / 2 - 2) + (1 / 1) * ((0 - -0) / 2)) /
          (Real.sqrt 2 * xiWidth 1 1) = 2 / (Real.sqrt 2 * xiWidth 1 1) := by
        ring
      have hexp1 : -((-2 : ℝ) - -0) ^ 2 / (2 * xiWidth 1 1 ^ 2) =
          -4 / (2 * xiWidth 1 1 ^ 2) := by
        ring
      have hexp2 : -((2 : ℝ) - -0) ^ 2 / (2 * xiWidth 1 1 ^ 2) =
          -4 / (2 * xiWidth 1 1 ^ 2) := by
        ring
      rw [harg, harg2, TauCeti.Real.erf_neg, hexp1, hexp2]
      ring
    rw [hval]
    have herf : 0 < TauCeti.Real.erf (2 / (Real.sqrt 2 * xiWidth 1 1)) :=
      TauCeti.Real.erf_pos (by positivity)
    have hfac : 0 < Real.exp (-4 / (2 * xiWidth 1 1 ^ 2)) / xiWidth 1 1 ^ 3 := by positivity
    nlinarith
  have hg2 : 0 < g 2 := by
    have hval : g 2 =
        Real.exp (-16 / (2 * xiWidth 1 1 ^ 2)) / xiWidth 1 1 ^ 3 := by
      simp only [g, twoCandidateDerivLEval_eq, w₀, X₀, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      have harg : -((1 / 1 : ℝ) * ((-2 + 2) / 2 - 2) + (1 / 1) * ((2 - -2) / 2)) /
          (Real.sqrt 2 * xiWidth 1 1) = 0 := by
        ring
      have hexp : -((2 : ℝ) - -2) ^ 2 / (2 * xiWidth 1 1 ^ 2) =
          -16 / (2 * xiWidth 1 1 ^ 2) := by
        ring
      rw [harg, TauCeti.Real.erf_zero, hexp]
      ring
    rw [hval]
    positivity
  have hzero : (0 : ℝ) ∈ Ioo (g 0) (g 2) := ⟨hg0, hg2⟩
  obtain ⟨c, hcIoo, hgc⟩ :=
    intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 2) hg_cont.continuousOn hzero
  have hc_pos : 0 < c := hcIoo.1
  let w : ℝ → Fin 2 → ℝ := fun _ ↦ w₀
  let X : ℝ → Fin 2 → ℝ := fun _ ↦ X₀
  let ℓ : ℝ → ℝ := fun _ ↦ -c
  let r : ℝ → ℝ := fun _ ↦ c
  refine ⟨w, X, ℓ, r, fun _ _ ↦ by norm_num [w, w₀], fun _ ↦ by simp [w, w₀],
    fun _ ↦ by norm_num [X, X₀], fun _ ↦ by dsimp [ℓ, r]; linarith, ?_⟩
  intro t _
  have hdL :
      deriv (fun ℓ' ↦ twoCandidateShareL (smoothOpinionDensity (w t) (X t) 1) 1 ℓ' (r t)) (ℓ t) =
        0 := by
    have h := (hasDerivAt_twoCandidateShareL w₀ X₀ zero_lt_one zero_lt_one (-c) c).deriv
    simpa [w, X, ℓ, r, g, hgc] using h
  have hdR :
      deriv (fun r' ↦ twoCandidateShareR (smoothOpinionDensity (w t) (X t) 1) 1 (ℓ t) r') (r t) =
        0 := by
    have h := (hasDerivAt_twoCandidateShareR w₀ X₀ zero_lt_one zero_lt_one (-c) c).deriv
    have hsym : twoCandidateDerivREval w₀ X₀ 1 1 (-c) c = 0 := by
      rw [twoCandidateDerivREval_symm_two 2 1 1 c]
      change -g c = 0
      rw [hgc, neg_zero]
    simpa [w, X, ℓ, r, hsym] using h
  rw [hdL, hdR, mul_zero]
  exact ⟨hasDerivAt_const t (-c), hasDerivAt_const t c⟩

/-- Non-vacuity of `IsTwoCandidateCoalescedSol` on all of `ℝ`: for a symmetric two-cluster
Gaussian-smoothed electorate with distinct cluster opinions `X t 0 = -a ≠ a = X t 1` (for a
suitably small `a > 0`), `γ = 2`, `σ = 1`, and `α = β = 1`, the stationary coalesced trajectory
`ℓ(t) = r(t) = 0` satisfies the collision condition `α ∂_ℓ S_L > β ∂_r S_R` and has zero coalesced
velocity globally. -/
theorem exists_twoCandidateCoalescedSol_smooth :
    ∃ (w X : ℝ → Fin 2 → ℝ) (ℓ r : ℝ → ℝ),
      (∀ t i, 0 ≤ w t i) ∧ (∀ t, ∑ i, w t i = 1) ∧
      (∀ t, X t 0 ≠ X t 1) ∧
      IsTwoCandidateCoalescedSol
        (fun x t ↦ smoothOpinionDensity (w t) (X t) 1 x) 2 1 1 ℓ r Set.univ := by
  let w₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let X_of : ℝ → Fin 2 → ℝ := fun a i ↦ if i = 0 then -a else a
  let h : ℝ → ℝ := fun a ↦ twoCandidateDerivLEval w₀ (X_of a) 2 1 0 0
  have hξ : 0 < xiWidth 2 1 := xiWidth_pos zero_lt_one (by norm_num)
  have hh_cont : Continuous h := by
    have hfun : h = fun a ↦
        2 * ((1 / 2 : ℝ) * (Real.exp (-(-a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) * (-a - 0) /
            (2 * xiWidth 2 1 ^ 3)) *
          (1 - TauCeti.Real.erf (-((2 / 1) * ((0 + 0) / 2 - -a) +
            (1 / 2) * ((0 - 0) / 2)) / (Real.sqrt 2 * xiWidth 2 1))) +
          (1 / 2 : ℝ) * (Real.exp (-(a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) * (a - 0) /
            (2 * xiWidth 2 1 ^ 3)) *
          (1 - TauCeti.Real.erf (-((2 / 1) * ((0 + 0) / 2 - a) +
            (1 / 2) * ((0 - 0) / 2)) / (Real.sqrt 2 * xiWidth 2 1)))) +
        2 * ((1 / 2 : ℝ) * (Real.exp (-(-a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) /
            (Real.sqrt (8 * Real.pi) * xiWidth 2 1 ^ 2)) * (2 / 1 - 1 / 2) *
          Real.exp (-((2 / 1) * ((0 + 0) / 2 - -a) + (1 / 2) * ((0 - 0) / 2)) ^ 2 /
            (2 * xiWidth 2 1 ^ 2)) +
          (1 / 2 : ℝ) * (Real.exp (-(a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) /
            (Real.sqrt (8 * Real.pi) * xiWidth 2 1 ^ 2)) * (2 / 1 - 1 / 2) *
          Real.exp (-((2 / 1) * ((0 + 0) / 2 - a) + (1 / 2) * ((0 - 0) / 2)) ^ 2 /
            (2 * xiWidth 2 1 ^ 2))) := by
      funext a
      simp only [h, twoCandidateDerivLEval_eq, w₀, X_of, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
    rw [hfun]
    have hc1 : Continuous fun a : ℝ ↦
        (1 / 2 : ℝ) * (Real.exp (-(-a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) * (-a - 0) /
          (2 * xiWidth 2 1 ^ 3)) *
        (1 - TauCeti.Real.erf (-((2 / 1) * ((0 + 0) / 2 - -a) +
          (1 / 2) * ((0 - 0) / 2)) / (Real.sqrt 2 * xiWidth 2 1))) :=
      (by fun_prop : Continuous fun a : ℝ ↦
          (1 / 2 : ℝ) * (Real.exp (-(-a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) * (-a - 0) /
            (2 * xiWidth 2 1 ^ 3))).mul
        (continuous_const.sub (TauCeti.Real.continuous_erf.comp (by fun_prop)))
    have hc2 : Continuous fun a : ℝ ↦
        (1 / 2 : ℝ) * (Real.exp (-(a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) * (a - 0) /
          (2 * xiWidth 2 1 ^ 3)) *
        (1 - TauCeti.Real.erf (-((2 / 1) * ((0 + 0) / 2 - a) +
          (1 / 2) * ((0 - 0) / 2)) / (Real.sqrt 2 * xiWidth 2 1))) :=
      (by fun_prop : Continuous fun a : ℝ ↦
          (1 / 2 : ℝ) * (Real.exp (-(a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) * (a - 0) /
            (2 * xiWidth 2 1 ^ 3))).mul
        (continuous_const.sub (TauCeti.Real.continuous_erf.comp (by fun_prop)))
    have hc3 : Continuous fun a : ℝ ↦
        (1 / 2 : ℝ) * (Real.exp (-(-a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) /
          (Real.sqrt (8 * Real.pi) * xiWidth 2 1 ^ 2)) * (2 / 1 - 1 / 2) *
        Real.exp (-((2 / 1) * ((0 + 0) / 2 - -a) + (1 / 2) * ((0 - 0) / 2)) ^ 2 /
          (2 * xiWidth 2 1 ^ 2)) := by
      fun_prop
    have hc4 : Continuous fun a : ℝ ↦
        (1 / 2 : ℝ) * (Real.exp (-(a - 0) ^ 2 / (2 * xiWidth 2 1 ^ 2)) /
          (Real.sqrt (8 * Real.pi) * xiWidth 2 1 ^ 2)) * (2 / 1 - 1 / 2) *
        Real.exp (-((2 / 1) * ((0 + 0) / 2 - a) + (1 / 2) * ((0 - 0) / 2)) ^ 2 /
          (2 * xiWidth 2 1 ^ 2)) := by
      fun_prop
    exact (continuous_const.mul (hc1.add hc2)).add (continuous_const.mul (hc3.add hc4))
  have hh0 : 0 < h 0 := by
    have hval : h 0 = 2 * (1 / (Real.sqrt (8 * Real.pi) * xiWidth 2 1 ^ 2)) * (3 / 2) := by
      simp only [h, twoCandidateDerivLEval_eq, w₀, X_of, Fin.sum_univ_two, Fin.isValue,
        ↓reduceIte, one_ne_zero]
      norm_num
      ring
    rw [hval]
    positivity
  have hev : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < h a :=
    hh_cont.continuousAt.eventually (Ioi_mem_nhds hh0)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  let a : ℝ := ε / 2
  have ha_pos : 0 < a := by positivity
  have hha_pos : 0 < h a := by
    apply hball
    rw [Real.dist_eq, sub_zero, abs_of_pos ha_pos]
    dsimp [a]
    linarith
  let w : ℝ → Fin 2 → ℝ := fun _ ↦ w₀
  let X : ℝ → Fin 2 → ℝ := fun _ ↦ X_of a
  let ℓ : ℝ → ℝ := fun _ ↦ 0
  let r : ℝ → ℝ := fun _ ↦ 0
  refine ⟨w, X, ℓ, r, fun _ _ ↦ by norm_num [w, w₀], fun _ ↦ by simp [w, w₀],
    fun _ ↦ by simp only [X, X_of, Fin.isValue, ↓reduceIte, one_ne_zero]; linarith, ?_⟩
  intro t _
  have hdL :
      deriv (fun ℓ' ↦ twoCandidateShareL (smoothOpinionDensity (w t) (X t) 1) 2 ℓ' (r t)) (ℓ t) =
        h a := by
    simpa [w, X, ℓ, r, h] using
      (hasDerivAt_twoCandidateShareL w₀ (X_of a) zero_lt_one (by norm_num : (0 : ℝ) < 2) 0 0).deriv
  have hdR :
      deriv (fun r' ↦ twoCandidateShareR (smoothOpinionDensity (w t) (X t) 1) 2 (ℓ t) r') (r t) =
        -h a := by
    have hsym : twoCandidateDerivREval w₀ (X_of a) 2 1 0 0 = -h a := by
      simpa [w₀, X_of, h] using twoCandidateDerivREval_symm_two a 2 1 0
    simpa [w, X, ℓ, r, hsym] using
      (hasDerivAt_twoCandidateShareR w₀ (X_of a) zero_lt_one (by norm_num : (0 : ℝ) < 2) 0 0).deriv
  have hvel :
      twoCandidateCoalescedVel 1 1
        (deriv (fun ℓ' ↦ twoCandidateShareL (fun x ↦ smoothOpinionDensity (w t) (X t) 1 x)
          2 ℓ' (r t)) (ℓ t))
        (deriv (fun r' ↦ twoCandidateShareR (fun x ↦ smoothOpinionDensity (w t) (X t) 1 x)
          2 (ℓ t) r') (r t)) = 0 := by
    rw [hdL, hdR, twoCandidateCoalescedVel_eq]
    ring
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [hdL, hdR]
    linarith
  · rw [hvel]
    exact hasDerivAt_const t 0
  · rw [hvel]
    exact hasDerivAt_const t 0

end Papers.arxiv_2505_03591
