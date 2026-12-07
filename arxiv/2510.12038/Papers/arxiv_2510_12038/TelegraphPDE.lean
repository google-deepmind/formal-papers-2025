module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_12038.TelegraphTransport

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Quantum Transport / Dirac PDE System, Phase Removal, and Velocity Rescaling

This file formalizes the continuous-time quantum transport (Dirac) PDE system satisfied by the
hyperbolic scaling limit `quantumScalingSol`, including the directional derivative along
characteristics for arbitrary `C₀(ℝ, ℂ)` profiles, classical space and time partial derivatives
for `C¹` profiles, the phase-removed Boltzmann-like quantum transport system, and the
velocity-rescaled Dirac system, all proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».hasDerivWithinAt_quantumScalingSol_characteristic_Ici`,
  `Papers.«arxiv-2510.12038».hasDerivAt_quantumScalingSol_characteristic`: directional derivative
  along characteristics for arbitrary `f : ℤˣ → C₀(ℝ, ℂ)`.
* `Papers.«arxiv-2510.12038».hasDerivAt_quantumScalingSol_space`,
  `Papers.«arxiv-2510.12038».hasDerivWithinAt_quantumScalingSol_time_Ici`,
  `Papers.«arxiv-2510.12038».hasDerivAt_quantumScalingSol_time`,
  `Papers.«arxiv-2510.12038».hasDerivAt_quantumScalingSol_time_pos`,
  `Papers.«arxiv-2510.12038».hasDerivAt_quantumScalingSol_time_neg`: classical quantum transport /
  Dirac PDE system for `C¹` profiles.
* `Papers.«arxiv-2510.12038».phaseRemovedScalingSol`,
  `Papers.«arxiv-2510.12038».hasDerivAt_phaseRemovedScalingSol_time_pos`,
  `Papers.«arxiv-2510.12038».hasDerivAt_phaseRemovedScalingSol_time_neg`: phase-removed
  Boltzmann-like quantum transport solution and its PDE system.
* `Papers.«arxiv-2510.12038».isCadlagPoissonProcess_div`,
  `Papers.«arxiv-2510.12038».velocityScalingSol`,
  `Papers.«arxiv-2510.12038».hasDerivAt_velocityScalingSol_time_pos`,
  `Papers.«arxiv-2510.12038».hasDerivAt_velocityScalingSol_time_neg`: velocity-rescaled Dirac
  solution and its PDE system.

## Source correspondence

Formalizes Proposition 4.3 (PDE part), Remark 4.4, and Remark 4.5 in Section 4 of
`arXiv:2510.12038v2` (with `L²` norm conservation in `TelegraphConservation.lean` and the
single-jump expansion and chirality counterexample in `TelegraphTransport.lean`):
* Section 4, Proposition (`\label{prop: 4.3}`, `\label{PDE1}`, `Section4.tex`, lines 65–123):
  `hasDerivWithinAt_quantumScalingSol_characteristic_Ici`,
  `hasDerivAt_quantumScalingSol_characteristic`, `hasDerivAt_quantumScalingSol_space`,
  `hasDerivWithinAt_quantumScalingSol_time_Ici`, `hasDerivAt_quantumScalingSol_time`,
  `hasDerivAt_quantumScalingSol_time_pos`, `hasDerivAt_quantumScalingSol_time_neg`.
* Section 4, Remark (`\label{PDE2}`, `Section4.tex`, lines 139–154): `phaseRemovedScalingSol`,
  `phaseRemovedScalingSol_eq_exp_integral`, `hasDerivAt_phaseRemovedScalingSol_space`,
  `hasDerivAt_phaseRemovedScalingSol_time_pos`, `hasDerivAt_phaseRemovedScalingSol_time_neg`.
* Section 4, Remark (`\label{PDE3}`, `Section4.tex`, lines 156–166): `isCadlagPoissonProcess_div`,
  `velocityScalingSol`, `velocityScalingSol_eq_exp_integral`,
  `hasDerivAt_velocityScalingSol_time_pos`, `hasDerivAt_velocityScalingSol_time_neg`.

## Formalization notes

In `Section4.tex` lines 65–75 (`\label{prop: 4.3}`, `\label{PDE1}`), Theorem 4.2 assumes only
`f(\cdot, \pm 1) \in C_0(\R)`: the directional derivative along characteristics holds for all
`f \in C_0(\R)`, while separate classical partial derivatives `\partial_t \psi_\pm` and
`\partial_y \psi_\pm` hold under `f(\cdot, \pm 1) \in C^1(\R)`.
-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_12038

/-! ### Directional derivative along characteristics and classical Dirac PDE system -/

private lemma tendsto_exp_sub_one_sub_div (a : ℝ) :
    Tendsto (fun h : ℝ ↦ (Real.exp (h * a) - 1 - a * h) / h) (𝓝[>] 0) (𝓝 0) := by
  have hexp : HasDerivAt (fun h : ℝ ↦ Real.exp (h * a)) (Real.exp (0 * a) * (1 * a)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).mul_const a).exp
  have hd : HasDerivAt (fun h : ℝ ↦ Real.exp (h * a) - a * h) 0 0 :=
    (hexp.sub ((hasDerivAt_id' (0 : ℝ)).const_mul a)).congr_deriv (by simp)
  refine hd.tendsto_slope_zero_right.congr fun h ↦ ?_
  simp only [zero_add, zero_mul, mul_zero, Real.exp_zero, sub_zero, smul_eq_mul, div_eq_inv_mul]
  ring

private lemma tendsto_quantumScalingSol_step_quotient {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) {ι : Type*} {l : Filter ι}
    {t' : ι → ℝ≥0} {y' : ι → ℝ} {h : ι → ℝ≥0}
    (ht' : Tendsto t' l (𝓝 t)) (hy' : Tendsto y' l (𝓝 y))
    (hh_pos : ∀ᶠ i in l, 0 < h i) (hh_lim : Tendsto (fun i ↦ (h i : ℝ)) l (𝓝 0)) :
    Tendsto (fun i ↦ ((h i : ℝ) : ℂ)⁻¹ *
        (quantumScalingSol P N lam f (t' i + h i) (y' i) z -
          quantumScalingSol P N lam f (t' i) (y' i - ((z : ℤ) : ℝ) * (h i : ℝ)) z))
      l (𝓝 (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z))) := by
  have _ := hN.isProbabilityMeasure
  have hh_gt : Tendsto (fun i ↦ (h i : ℝ)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_lim, hh_pos.mono fun i hi ↦ NNReal.coe_pos.mpr hi⟩
  have havg : Tendsto (fun i ↦ ((h i : ℝ) : ℂ)⁻¹ *
      ∫ s in (0 : ℝ)..(h i : ℝ), quantumScalingSol P N lam f (t' i)
        (y' i + ((z : ℤ) : ℝ) * (h i : ℝ) - 2 * ((z : ℤ) : ℝ) * s) (-z))
      l (𝓝 (quantumScalingSol P N lam f t y (-z))) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hcont := (continuous_quantumScalingSol_uncurry hN f (-z)).continuousAt (x := (t, y))
    obtain ⟨δ, hδ, hsub⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
    filter_upwards [hh_pos, (Metric.tendsto_nhds.mp ht') (δ / 2) (half_pos hδ),
      (Metric.tendsto_nhds.mp hy') (δ / 4) (by positivity),
      (Metric.tendsto_nhds.mp hh_lim) (δ / 4) (by positivity)] with i hhi hti hyi hh_small
    have hh_r : 0 < (h i : ℝ) := NNReal.coe_pos.mpr hhi
    let q : ℝ → ℂ := fun s ↦ quantumScalingSol P N lam f (t' i)
      (y' i + ((z : ℤ) : ℝ) * (h i : ℝ) - 2 * ((z : ℤ) : ℝ) * s) (-z)
    have hq_cont : Continuous q :=
      (continuous_quantumScalingSol_space hN f (t' i) (-z)).comp (by fun_prop)
    have hconst : quantumScalingSol P N lam f t y (-z) =
        ((h i : ℝ) : ℂ)⁻¹ * ∫ _ in (0 : ℝ)..(h i : ℝ), quantumScalingSol P N lam f t y (-z) := by
      rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]
      field_simp [hh_r.ne']
    rw [dist_eq_norm]
    have hdiff : ((h i : ℝ) : ℂ)⁻¹ * (∫ s in (0 : ℝ)..(h i : ℝ), q s) -
        quantumScalingSol P N lam f t y (-z) =
        ((h i : ℝ) : ℂ)⁻¹ * ∫ s in (0 : ℝ)..(h i : ℝ),
          (q s - quantumScalingSol P N lam f t y (-z)) := by
      nth_rw 1 [hconst]
      rw [← mul_sub, ← intervalIntegral.integral_sub (hq_cont.intervalIntegrable _ _)
        intervalIntegrable_const]
    change ‖((h i : ℝ) : ℂ)⁻¹ * (∫ s in (0 : ℝ)..(h i : ℝ), q s) -
        quantumScalingSol P N lam f t y (-z)‖ < ε
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_r]
    have hint_le : ‖∫ s in (0 : ℝ)..(h i : ℝ),
        (q s - quantumScalingSol P N lam f t y (-z))‖ ≤ (ε / 2) * (h i : ℝ) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2) fun s hs ↦ ?_).trans
        (by rw [sub_zero, abs_of_pos hh_r])
      rw [uIoc_of_le hh_r.le] at hs
      rw [← dist_eq_norm]
      refine (hsub (x := (t' i, y' i + ((z : ℤ) : ℝ) * (h i : ℝ) - 2 * ((z : ℤ) : ℝ) * s)) ?_).le
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨hti.trans (half_lt_self hδ), ?_⟩
      dsimp only
      rw [Real.dist_eq, show y' i + ((z : ℤ) : ℝ) * (h i : ℝ) - 2 * ((z : ℤ) : ℝ) * s - y =
        (y' i - y) + ((z : ℤ) : ℝ) * ((h i : ℝ) - 2 * s) by ring]
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, hz_abs, one_mul]
      rw [Real.dist_eq] at hyi hh_small
      rw [sub_zero, abs_of_pos hh_r] at hh_small
      have hs_abs : |(h i : ℝ) - 2 * s| ≤ (h i : ℝ) :=
        abs_le.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩
      linarith
    calc (h i : ℝ)⁻¹ * ‖∫ s in (0 : ℝ)..(h i : ℝ), _‖
      _ ≤ (h i : ℝ)⁻¹ * ((ε / 2) * (h i : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hh_r.le)
      _ = ε / 2 := by field_simp [hh_r.ne']
      _ < ε := half_lt_self hε
  have hrem : Tendsto (fun i ↦ ((h i : ℝ) : ℂ)⁻¹ *
      (Complex.exp ((h i : ℂ) * (lam : ℂ)) *
        ∫ ω in {ω | 2 ≤ N (h i) ω}, Complex.I ^ (N (h i) ω) *
          quantumScalingSol P N lam f (t' i) (telegraphPos N (y' i) z (h i) ω)
            (maDirContinuous N z (h i) ω) ∂P)) l (𝓝 0) := by
    let M : ℝ := Real.exp (((t : ℝ) + 1) * (lam : ℝ)) * max ‖f 1‖ ‖f (-1)‖
    refine squeeze_zero_norm' (a := fun i ↦
      ((Real.exp ((h i : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h i : ℝ)) / (h i : ℝ)) * M) ?_ ?_
    · filter_upwards [hh_pos, (Metric.tendsto_nhds.mp ht') 1 zero_lt_one] with i hhi hti
      have hh_r : 0 < (h i : ℝ) := NNReal.coe_pos.mpr hhi
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh_r]
      have ht_le : (t' i : ℝ) ≤ (t : ℝ) + 1 := by
        rw [NNReal.dist_eq] at hti
        linarith [(le_abs_self ((t' i : ℝ) - (t : ℝ))).trans hti.le]
      have hexp_le : Real.exp ((t' i : ℝ) * (lam : ℝ)) ≤ Real.exp (((t : ℝ) + 1) * (lam : ℝ)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ht_le (NNReal.coe_nonneg lam))
      have hrem_nonneg : 0 ≤ Real.exp ((h i : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h i : ℝ) := by
        linarith [Real.add_one_le_exp ((h i : ℝ) * (lam : ℝ))]
      have hbd := (norm_quantumScalingSol_two_le_jump_le hN f (t' i) (h i) (y' i) z).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hrem_nonneg)
          ((norm_nonneg (f 1)).trans (le_max_left _ _)))
      calc (h i : ℝ)⁻¹ * ‖Complex.exp ((h i : ℂ) * (lam : ℂ)) * _‖
        _ ≤ (h i : ℝ)⁻¹ *
            ((Real.exp ((h i : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h i : ℝ)) * M) :=
          mul_le_mul_of_nonneg_left (by simpa only [M, mul_assoc] using hbd)
            (inv_nonneg.mpr hh_r.le)
        _ = ((Real.exp ((h i : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h i : ℝ)) / (h i : ℝ)) * M := by
          rw [div_eq_inv_mul]; ring
    · have hc := ((tendsto_exp_sub_one_sub_div (lam : ℝ)).comp hh_gt).mul_const M
      simpa only [Function.comp_def, zero_mul] using hc
  have hsum := ((tendsto_const_nhds (x := Complex.I * (lam : ℂ))).mul havg).add hrem
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hh_pos] with i _
  rw [quantumScalingSol_add_expansion hN f (t' i) (h i) (y' i) z]; ring

private lemma hasDerivWithinAt_transport_gen_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y a : ℝ) (z : ℤˣ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal (y + a * s) z -
        quantumScalingSol P N lam f t (y + (a - ((z : ℤ) : ℝ)) * s) z)
      (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z)) (Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope,
    show (Ioi (0 : ℝ) \ {0}) = Ioi 0 by ext s; simp]
  have hy_lim : Tendsto (fun s : ℝ ↦ y + a * s) (𝓝[>] 0) (𝓝 y) := by
    have hc : Continuous (fun s : ℝ ↦ y + a * s) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hstep := tendsto_quantumScalingSol_step_quotient hN f t y z (l := 𝓝[>] (0 : ℝ))
    (t' := fun _ ↦ t) (y' := fun s ↦ y + a * s) (h := fun s ↦ s.toNNReal)
    tendsto_const_nhds hy_lim
    (by filter_upwards [self_mem_nhdsWithin] with s hs using Real.toNNReal_pos.mpr hs)
    (by
      refine (tendsto_id.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (Real.coe_toNNReal s (mem_Ioi.mp hs).le).symm)
  refine hstep.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  replace hs : 0 < s := hs
  have hts : ((t : ℝ) + s).toNNReal = t + s.toNNReal := NNReal.coe_injective <| by
    rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_add, Real.coe_toNNReal _ hs.le]
  simp only [slope_def_module, sub_zero, add_zero, mul_zero, Real.toNNReal_coe, sub_self, hts,
    Real.coe_toNNReal _ hs.le, Complex.real_smul, Complex.ofReal_inv]
  rw [show y + a * s - ((z : ℤ) : ℝ) * s = y + (a - ((z : ℤ) : ℝ)) * s by ring]

private lemma hasDerivAt_transport_gen {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) {t : ℝ≥0} (ht : 0 < t) (y a : ℝ) (z : ℤˣ) :
    HasDerivAt
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal (y + a * s) z -
        quantumScalingSol P N lam f t (y + (a - ((z : ℤ) : ℝ)) * s) z)
      (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z)) 0 := by
  have hright : Tendsto (slope
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal (y + a * s) z -
        quantumScalingSol P N lam f t (y + (a - ((z : ℤ) : ℝ)) * s) z) 0)
      (𝓝[>] 0) (𝓝 (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z))) := by
    have hd := (hasDerivWithinAt_Ioi_iff_Ici.mpr
      (hasDerivWithinAt_transport_gen_Ici hN f t y a z))
    rw [hasDerivWithinAt_iff_tendsto_slope,
      show (Ioi (0 : ℝ) \ {0}) = Ioi 0 by ext s; simp] at hd
    exact hd
  have hleft : Tendsto (slope
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal (y + a * s) z -
        quantumScalingSol P N lam f t (y + (a - ((z : ℤ) : ℝ)) * s) z) 0)
      (𝓝[<] 0) (𝓝 (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z))) := by
    have ht_r : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
    have ht_lim : Tendsto (fun s : ℝ ↦ ((t : ℝ) + s).toNNReal) (𝓝[<] 0) (𝓝 t) := by
      have hc : Continuous (fun s : ℝ ↦ ((t : ℝ) + s).toNNReal) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hy_lim : Tendsto (fun s : ℝ ↦ y + (a - ((z : ℤ) : ℝ)) * s) (𝓝[<] 0) (𝓝 y) := by
      have hc : Continuous (fun s : ℝ ↦ y + (a - ((z : ℤ) : ℝ)) * s) := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hstep := tendsto_quantumScalingSol_step_quotient hN f t y z (l := 𝓝[<] (0 : ℝ))
      (t' := fun s ↦ ((t : ℝ) + s).toNNReal)
      (y' := fun s ↦ y + (a - ((z : ℤ) : ℝ)) * s) (h := fun s ↦ (-s).toNNReal)
      ht_lim hy_lim
      (by filter_upwards [self_mem_nhdsWithin] with s hs using
        Real.toNNReal_pos.mpr (neg_pos.mpr hs))
      (by
        have hc : Continuous (fun s : ℝ ↦ -s) := continuous_neg
        refine (by simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds :
          Tendsto (fun s : ℝ ↦ -s) (𝓝[<] 0) (𝓝 0)).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact (Real.coe_toNNReal _ (neg_nonneg.mpr (mem_Iio.mp hs).le)).symm)
    refine hstep.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht_r)] with s ⟨hs_gt, hs_lt⟩
    have hs_neg : 0 < -s := neg_pos.mpr hs_lt
    have hts : ((t : ℝ) + s).toNNReal + (-s).toNNReal = t := NNReal.coe_injective <| by
      rw [NNReal.coe_add, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ hs_neg.le]; ring
    simp only [slope_def_module, sub_zero, add_zero, mul_zero, Real.toNNReal_coe, hts,
      Real.coe_toNNReal _ hs_neg.le, sub_self, Complex.real_smul, Complex.ofReal_inv]
    have hinv : ((-s : ℝ) : ℂ)⁻¹ = -(s : ℂ)⁻¹ := by push_cast; rw [inv_neg]
    rw [show y + (a - ((z : ℤ) : ℝ)) * s - ((z : ℤ) : ℝ) * -s = y + a * s by ring, hinv]; ring
  have hcompl : ({(0 : ℝ)}ᶜ : Set ℝ) = Iio 0 ∪ Ioi 0 := by
    ext s
    simp only [mem_compl_iff, mem_singleton_iff, mem_union, mem_Iio, mem_Ioi]
    exact ne_iff_lt_or_gt
  rw [hasDerivAt_iff_tendsto_slope, hcompl, nhdsWithin_union, tendsto_sup]
  exact ⟨hleft, hright⟩

/-- Right-hand directional derivative along characteristics at any time `t ≥ 0` (including `t = 0`)
for every `f : ℤˣ → C₀(ℝ, ℂ)`. -/
theorem hasDerivWithinAt_quantumScalingSol_characteristic_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    HasDerivWithinAt
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal (y + ((z : ℤ) : ℝ) * s) z)
      (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z)) (Ici 0) 0 := by
  have hd := (hasDerivWithinAt_transport_gen_Ici hN f t y ((z : ℤ) : ℝ) z).add
    (hasDerivWithinAt_const (0 : ℝ) (Ici 0) (quantumScalingSol P N lam f t y z))
  simp only [sub_self, zero_mul, add_zero] at hd
  exact hd.congr (fun s _ ↦ by simp) (by simp)

/-- Two-sided directional derivative along characteristics for `0 < t` and every
`f : ℤˣ → C₀(ℝ, ℂ)`:
`d/ds|_{s = 0} ψ(t + s, y + z s, z) = i λ ψ(t, y, -z)`. -/
theorem hasDerivAt_quantumScalingSol_characteristic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) (z : ℤˣ) :
    HasDerivAt
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal (y + ((z : ℤ) : ℝ) * s) z)
      (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z)) 0 := by
  have hd := (hasDerivAt_transport_gen hN f ht y ((z : ℤ) : ℝ) z).add
    (hasDerivAt_const (0 : ℝ) (quantumScalingSol P N lam f t y z))
  simp only [sub_self, zero_mul, add_zero] at hd
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by simp)

/-- Classical spatial partial derivative of `quantumScalingSol` under `C¹` regularity of `f`:
differentiating `y' ↦ quantumScalingSol P N lam f t y' z` commutes with the Feynman expectation. -/
theorem hasDerivAt_quantumScalingSol_space {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun y' : ℝ ↦ quantumScalingSol P N lam f t y' z)
      (Complex.exp ((t : ℂ) * (lam : ℂ)) *
        ∫ ω, Complex.I ^ (N t ω) *
          deriv (f (maDirContinuous N z t ω)) (telegraphPos N y z t ω) ∂P) y := by
  have _ := hN.isProbabilityMeasure
  let a : ℝ := y - (t : ℝ) - 1
  let b : ℝ := y + (t : ℝ) + 1
  obtain ⟨B₁, hB₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hf 1).continuous_deriv le_rfl).continuousOn
  obtain ⟨B₂, hB₂⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    ((hf (-1)).continuous_deriv le_rfl).continuousOn
  let B : ℝ := max (max B₁ B₂) 0
  have hz_abs : |((z : ℤ) : ℝ)| = 1 := by rcases unitsInt_cases z with rfl | rfl <;> norm_num
  have hmem_Icc : ∀ {y' : ℝ}, y' ∈ Metric.ball y 1 → ∀ ω : Ω,
      telegraphPos N y' z t ω ∈ Icc a b := fun {y'} hy' ω ↦ by
    rw [Metric.mem_ball, Real.dist_eq] at hy'
    have hmul : |((z : ℤ) : ℝ) * telegraphProcess N t ω| ≤ (t : ℝ) := by
      rw [abs_mul, hz_abs, one_mul]; exact abs_telegraphProcess_le N t ω
    rw [telegraphPos_def]
    exact ⟨by dsimp only [a]; linarith [(abs_le.mp hy'.le).1, (abs_le.mp hmul).2],
      by dsimp only [b]; linarith [(abs_le.mp hy'.le).2, (abs_le.mp hmul).1]⟩
  let F : ℝ → Ω → ℂ := fun y' ω ↦
    Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y' z t ω)
  let F' : ℝ → Ω → ℂ := fun y' ω ↦
    Complex.I ^ (N t ω) * deriv (f (maDirContinuous N z t ω)) (telegraphPos N y' z t ω)
  have hF'_m : AEStronglyMeasurable (F' y) P := by
    have hpos_m : Measurable (telegraphPos N y z t) := by
      rw [funext (telegraphPos_def N y z t)]
      exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess hN t))
    have hcont : Continuous (fun p : ℕ × ℝ ↦
        Complex.I ^ p.1 * deriv (f ((-1 : ℤˣ) ^ p.1 * z)) p.2) := by
      rw [continuous_prod_of_discrete_left]; intro k; dsimp only
      exact continuous_const.mul ((hf _).continuous_deriv le_rfl)
    have hm : Measurable (F' y) := by
      simpa only [F', Function.comp_def, maDirContinuous_def] using
        hcont.measurable.comp ((hN.measurable_eval t).prodMk hpos_m)
    exact hm.aestronglyMeasurable
  have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball y 1) (bound := fun _ ↦ B) (Metric.ball_mem_nhds y zero_lt_one)
    (Eventually.of_forall fun y' ↦ (integrable_quantumScalingIntegrand hN f t y' z).1)
    (integrable_quantumScalingIntegrand hN f t y z) hF'_m
    (Eventually.of_forall fun ω y' hy' ↦ by
      dsimp only [F']
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      rcases unitsInt_cases (maDirContinuous N z t ω) with hw | hw
      · rw [hw]; exact (hB₁ _ (hmem_Icc hy' ω)).trans ((le_max_left _ _).trans (le_max_left _ _))
      · rw [hw]; exact (hB₂ _ (hmem_Icc hy' ω)).trans ((le_max_right _ _).trans (le_max_left _ _)))
    (integrable_const B)
    (Eventually.of_forall fun ω y' _ ↦ by
      dsimp only [F, F']
      have hdiff_f := ((hf (maDirContinuous N z t ω)).differentiable one_ne_zero
        (telegraphPos N y' z t ω)).hasDerivAt
      have hpos_d : HasDerivAt (fun u : ℝ ↦ telegraphPos N u z t ω) 1 y' := by
        rw [funext fun u ↦ telegraphPos_def N u z t ω]
        exact ((hasDerivAt_id' y').sub_const _).congr_deriv (by ring)
      have hsc := hdiff_f.scomp y' hpos_d
      rw [one_smul] at hsc
      exact hsc.const_mul (Complex.I ^ (N t ω)))).2
  simpa only [quantumScalingSol_def, F, F'] using hd_int.const_mul _

private lemma hasDerivAt_space_shift_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun s : ℝ ↦ quantumScalingSol P N lam f t (y + (0 - ((z : ℤ) : ℝ)) * s) z)
      (-((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y) 0 := by
  have hsp := hasDerivAt_quantumScalingSol_space hN hf t y z
  have hsp' : HasDerivAt (fun u : ℝ ↦ quantumScalingSol P N lam f t u z)
      (deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y)
      (y + (0 - ((z : ℤ) : ℝ)) * 0) := by
    rw [mul_zero, add_zero, hsp.deriv]; exact hsp
  have hlin : HasDerivAt (fun s : ℝ ↦ y + (0 - ((z : ℤ) : ℝ)) * s) (-((z : ℤ) : ℝ)) 0 := by
    have h1 := (hasDerivAt_const (0 : ℝ) y).add
      ((hasDerivAt_id' (0 : ℝ)).const_mul (0 - ((z : ℤ) : ℝ)))
    exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
  refine (hsp'.scomp (0 : ℝ) hlin).congr_deriv ?_
  rw [Complex.real_smul]; push_cast; ring

/-- Right-hand time partial derivative of `quantumScalingSol` on `Ici (t : ℝ)` for every `t ≥ 0`
and `C¹` profile `f`:
`∂_t⁺ ψ(t, y, z) = -z ∂_y ψ(t, y, z) + i λ ψ(t, y, -z)`. -/
theorem hasDerivWithinAt_quantumScalingSol_time_Ici {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    HasDerivWithinAt (fun τ : ℝ ↦ quantumScalingSol P N lam f τ.toNNReal y z)
      (-((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y +
        Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z)) (Ici (t : ℝ)) (t : ℝ) := by
  have hsum : HasDerivWithinAt
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal y z)
      (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z) +
        -((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y)
      (Ici 0) ((t : ℝ) - (t : ℝ)) := by
    rw [sub_self]
    refine ((hasDerivWithinAt_transport_gen_Ici hN f t y 0 z).add
      (hasDerivAt_space_shift_zero hN hf t y z).hasDerivWithinAt).congr (fun s _ ↦ ?_) (by simp)
    simp
  have hcomp := HasDerivWithinAt.scomp (h := fun τ : ℝ ↦ τ - (t : ℝ)) (t : ℝ) hsum
    (((hasDerivAt_id' (t : ℝ)).sub_const (t : ℝ)).hasDerivWithinAt (s := Ici (t : ℝ)))
    (fun τ hτ ↦ sub_nonneg.mpr hτ)
  refine (hcomp.congr (fun τ _ ↦ by simp) (by simp)).congr_deriv ?_
  rw [one_smul]; ring

/-- Unified classical time partial derivative of `quantumScalingSol` for `0 < t` and `C¹` profile
`f`: `∂_t ψ(t, y, z) = -z ∂_y ψ(t, y, z) + i λ ψ(t, y, -z)`. -/
theorem hasDerivAt_quantumScalingSol_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun τ : ℝ ↦ quantumScalingSol P N lam f τ.toNNReal y z)
      (-((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y +
        Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z)) (t : ℝ) := by
  have hsum : HasDerivAt
      (fun s : ℝ ↦ quantumScalingSol P N lam f ((t : ℝ) + s).toNNReal y z)
      (Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-z) +
        -((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y)
      ((t : ℝ) - (t : ℝ)) := by
    rw [sub_self]
    exact ((hasDerivAt_transport_gen hN f ht y 0 z).add
      (hasDerivAt_space_shift_zero hN hf t y z)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)
  have hcomp := HasDerivAt.scomp (h := fun τ : ℝ ↦ τ - (t : ℝ)) (t : ℝ) hsum
    ((hasDerivAt_id' (t : ℝ)).sub_const (t : ℝ))
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ by simp)).congr_deriv ?_
  rw [one_smul]; ring

/-- First equation of the quantum transport / Dirac PDE system (`z = 1`, `0 < t`):
`∂_t ψ_+(t, y) = -∂_y ψ_+(t, y) + i λ ψ_-(t, y)`. -/
theorem hasDerivAt_quantumScalingSol_time_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ quantumScalingSol P N lam f τ.toNNReal y 1)
      (-deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u 1) y +
        Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y (-1)) (t : ℝ) := by
  simpa using hasDerivAt_quantumScalingSol_time hN hf ht y 1

/-- Second equation of the quantum transport / Dirac PDE system (`z = -1`, `0 < t`):
`∂_t ψ_-(t, y) = ∂_y ψ_-(t, y) + i λ ψ_+(t, y)`. -/
theorem hasDerivAt_quantumScalingSol_time_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ quantumScalingSol P N lam f τ.toNNReal y (-1))
      (deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u (-1)) y +
        Complex.I * (lam : ℂ) * quantumScalingSol P N lam f t y 1) (t : ℝ) := by
  simpa using hasDerivAt_quantumScalingSol_time hN hf ht y (-1)

/-! ### Phase-removed Boltzmann-like quantum transport system -/

/-- Phase-removed quantum transport wave function `u(t, y, z) = exp(-i λ t) ψ(t, y, z)`. -/
noncomputable def phaseRemovedScalingSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) : ℂ :=
  Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * quantumScalingSol P N lam f t y z

theorem phaseRemovedScalingSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    phaseRemovedScalingSol P N lam f t y z =
      Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) * quantumScalingSol P N lam f t y z := by
  rfl

/-- Initial condition `u(0, y, z) = f z y` for `phaseRemovedScalingSol`. -/
@[simp]
theorem phaseRemovedScalingSol_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} (h0 : ∀ ω, N 0 ω = 0)
    (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (y : ℝ) (z : ℤˣ) :
    phaseRemovedScalingSol P N lam f 0 y z = f z y := by
  simp [phaseRemovedScalingSol_def, quantumScalingSol_zero P h0]

/-- Probabilistic Feynman representation
`u(t, y, z) = exp(λ (1 - i) t) 𝔼[i^{N_t} f(Y_t, Z_t)]`. -/
theorem phaseRemovedScalingSol_eq_exp_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    phaseRemovedScalingSol P N lam f t y z =
      Complex.exp ((lam : ℂ) * (1 - Complex.I) * (t : ℂ)) *
        ∫ ω, Complex.I ^ (N t ω) * f (maDirContinuous N z t ω) (telegraphPos N y z t ω) ∂P := by
  rw [phaseRemovedScalingSol_def, quantumScalingSol_def, ← mul_assoc, ← Complex.exp_add]
  congr 2; ring

/-- Spatial partial derivative of `phaseRemovedScalingSol` for `C¹` profiles. -/
theorem hasDerivAt_phaseRemovedScalingSol_space {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun u : ℝ ↦ phaseRemovedScalingSol P N lam f t u z)
      (Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ)) *
        deriv (fun u : ℝ ↦ quantumScalingSol P N lam f t u z) y) y := by
  have hsp := hasDerivAt_quantumScalingSol_space hN hf t y z
  simpa only [phaseRemovedScalingSol_def, hsp.deriv] using hsp.const_mul _

private lemma hasDerivAt_exp_const_mul_ofReal (c : ℂ) (τ₀ : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)))
      (c * Complex.exp (c * (τ₀ : ℂ))) τ₀ := by
  have hc : HasDerivAt (fun τ : ℝ ↦ c * (τ : ℂ)) (c * Complex.ofRealCLM 1) τ₀ :=
    (Complex.ofRealCLM.hasDerivAt (x := τ₀)).const_mul c
  refine ((Complex.hasDerivAt_exp (c * (τ₀ : ℂ))).comp τ₀ hc).congr_deriv ?_
  simp [mul_comm]

private lemma hasDerivAt_phaseRemovedScalingSol_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun τ : ℝ ↦ phaseRemovedScalingSol P N lam f τ.toNNReal y z)
      (-((z : ℤ) : ℂ) * deriv (fun u : ℝ ↦ phaseRemovedScalingSol P N lam f t u z) y -
        Complex.I * (lam : ℂ) *
          (phaseRemovedScalingSol P N lam f t y z -
            phaseRemovedScalingSol P N lam f t y (-z))) (t : ℝ) := by
  have ht_r : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hexp := hasDerivAt_exp_const_mul_ofReal (-Complex.I * (lam : ℂ)) (t : ℝ)
  have hprod := hexp.mul (hasDerivAt_quantumScalingSol_time hN hf ht y z)
  have hsp := (hasDerivAt_phaseRemovedScalingSol_space hN hf t y z).deriv
  refine (hprod.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht_r] with τ hτ
    simp [phaseRemovedScalingSol_def, Real.coe_toNNReal _ (mem_Ioi.mp hτ).le]
  · rw [hsp, Real.toNNReal_coe]
    simp only [phaseRemovedScalingSol_def]; ring

/-- First equation of the phase-removed quantum transport system (`z = 1`, `0 < t`):
`∂_t u_+(t, y) = -∂_y u_+(t, y) - i λ (u_+(t, y) - u_-(t, y))`. -/
theorem hasDerivAt_phaseRemovedScalingSol_time_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ phaseRemovedScalingSol P N lam f τ.toNNReal y 1)
      (-deriv (fun u : ℝ ↦ phaseRemovedScalingSol P N lam f t u 1) y -
        Complex.I * (lam : ℂ) *
          (phaseRemovedScalingSol P N lam f t y 1 -
            phaseRemovedScalingSol P N lam f t y (-1))) (t : ℝ) := by
  simpa using hasDerivAt_phaseRemovedScalingSol_time hN hf ht y 1

/-- Second equation of the phase-removed quantum transport system (`z = -1`, `0 < t`):
`∂_t u_-(t, y) = ∂_y u_-(t, y) + i λ (u_+(t, y) - u_-(t, y))`. -/
theorem hasDerivAt_phaseRemovedScalingSol_time_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ phaseRemovedScalingSol P N lam f τ.toNNReal y (-1))
      (deriv (fun u : ℝ ↦ phaseRemovedScalingSol P N lam f t u (-1)) y +
        Complex.I * (lam : ℂ) *
          (phaseRemovedScalingSol P N lam f t y 1 -
            phaseRemovedScalingSol P N lam f t y (-1))) (t : ℝ) := by
  refine (hasDerivAt_phaseRemovedScalingSol_time hN hf ht y (-1)).congr_deriv ?_
  simp; ring

/-! ### Velocity-rescaled Dirac PDE system -/

/-- Time-rescaling `s ↦ N (s / v)` of a rate-`lam` càdlàg Poisson process (`0 < v`) yields a
rate-`(lam / v)` càdlàg Poisson process. -/
theorem isCadlagPoissonProcess_div {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam v : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (hv : 0 < v) :
    IsCadlagPoissonProcess P (fun s ω ↦ N (s / v) ω) (lam / v) where
  measurable_eval s := hN.measurable_eval (s / v)
  hasIndepIncrements n t ht :=
    hN.hasIndepIncrements n (fun i ↦ t i / v) fun _ _ hij ↦
      div_le_div_of_nonneg_right (ht hij) zero_le
  hasLaw_sub {s t} hst := by
    have hle : s / v ≤ t / v := div_le_div_of_nonneg_right hst zero_le
    have hrate : lam * (t / v - s / v) = (lam / v) * (t - s) := NNReal.coe_injective <| by
      simp only [NNReal.coe_mul, NNReal.coe_sub hle, NNReal.coe_sub hst, NNReal.coe_div]; ring
    simpa only [hrate] using hN.hasLaw_sub hle
  zero_at_zero ω := by simp [hN.zero_at_zero ω]
  monotone ω _ _ hst := hN.monotone ω (div_le_div_of_nonneg_right hst zero_le)
  isCadlag ω := isCadlag_comp_continuous_strictMono (hN.isCadlag ω)
    (continuous_id.div_const v) (fun _ _ hlt ↦ div_lt_div_of_pos_right hlt hv)

/-- Velocity-rescaled quantum transport solution obtained from `quantumScalingSol` by rescaling
time `t ↦ v * t` and Poisson intensity `lam ↦ lam / v`. -/
noncomputable def velocityScalingSol {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (v lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) : ℂ :=
  quantumScalingSol P (fun s ω ↦ N (s / v) ω) (lam / v) f (v * t) y z

theorem velocityScalingSol_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) (v lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    velocityScalingSol P N v lam f t y z =
      quantumScalingSol P (fun s ω ↦ N (s / v) ω) (lam / v) f (v * t) y z := by
  rfl

/-- Initial condition `ψ_v(0, y, z) = f z y` for `velocityScalingSol`. -/
@[simp]
theorem velocityScalingSol_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} (h0 : ∀ ω, N 0 ω = 0)
    (v lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ)) (y : ℝ) (z : ℤˣ) :
    velocityScalingSol P N v lam f 0 y z = f z y := by
  simp [velocityScalingSol_def, h0]

/-- Explicit expectation representation of `velocityScalingSol` for `0 < v`:
`ψ_v(t, y, z) = exp(t λ) 𝔼[i^{N_t} f(y - v z T_t, Z_t)]`. -/
theorem velocityScalingSol_eq_exp_integral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (N : ℝ≥0 → Ω → ℕ) {v : ℝ≥0} (hv : 0 < v) (lam : ℝ≥0) (f : ℤˣ → C₀(ℝ, ℂ))
    (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    velocityScalingSol P N v lam f t y z =
      Complex.exp ((t : ℂ) * (lam : ℂ)) *
        ∫ ω, Complex.I ^ (N t ω) *
          f (maDirContinuous N z t ω)
            (y - (v : ℝ) * ((z : ℤ) : ℝ) * telegraphProcess N t ω) ∂P := by
  have hv_ne : v ≠ 0 := hv.ne'
  have hv_r : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  rw [velocityScalingSol_def, quantumScalingSol_def]
  have hexp : ((v * t : ℝ≥0) : ℂ) * ((lam / v : ℝ≥0) : ℂ) = (t : ℂ) * (lam : ℂ) := by
    push_cast; field_simp [hv_r]
  rw [hexp]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  have hvt : v * t / v = t := mul_div_cancel_left₀ t hv_ne
  have htele : telegraphProcess (fun s ω' ↦ N (s / v) ω') (v * t) ω =
      (v : ℝ) * telegraphProcess N t ω := by
    rw [telegraphProcess_def, telegraphProcess_def]
    have hc := intervalIntegral.integral_comp_div
      (fun u : ℝ ↦ (-1 : ℝ) ^ (N u.toNNReal ω)) (a := (0 : ℝ)) (b := (v : ℝ) * (t : ℝ)) hv_r
    simp only [zero_div, mul_div_cancel_left₀ _ hv_r, smul_eq_mul] at hc
    rw [NNReal.coe_mul, ← hc]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (by positivity)] at hs
    have hdiv : s.toNNReal / v = (s / (v : ℝ)).toNNReal := NNReal.coe_injective <| by
      rw [NNReal.coe_div, Real.coe_toNNReal _ hs.1,
        Real.coe_toNNReal _ (div_nonneg hs.1 (NNReal.coe_nonneg v))]
    rw [hdiv]
  simp only [hvt, maDirContinuous_def, telegraphPos_def, htele]
  congr 2; ring

private lemma hasDerivAt_velocityScalingSol_time {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {v lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (hv : 0 < v)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) (z : ℤˣ) :
    HasDerivAt (fun τ : ℝ ↦ velocityScalingSol P N v lam f τ.toNNReal y z)
      (-((z : ℤ) : ℂ) * (v : ℂ) * deriv (fun u : ℝ ↦ velocityScalingSol P N v lam f t u z) y +
        Complex.I * (lam : ℂ) * velocityScalingSol P N v lam f t y (-z)) (t : ℝ) := by
  have hNv := isCadlagPoissonProcess_div hN hv
  have ht_r : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
  have hv_r : (v : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
  have htime : HasDerivAt
      (fun τ : ℝ ↦ quantumScalingSol P (fun s ω ↦ N (s / v) ω) (lam / v) f τ.toNNReal y z)
      (-((z : ℤ) : ℂ) *
          deriv (fun u : ℝ ↦
            quantumScalingSol P (fun s ω ↦ N (s / v) ω) (lam / v) f (v * t) u z) y +
        Complex.I * ((lam / v : ℝ≥0) : ℂ) *
          quantumScalingSol P (fun s ω ↦ N (s / v) ω) (lam / v) f (v * t) y (-z))
      ((v : ℝ) * (t : ℝ)) := by
    rw [← NNReal.coe_mul]
    exact hasDerivAt_quantumScalingSol_time hNv hf (mul_pos hv ht) y z
  have hcomp := HasDerivAt.scomp (h := fun τ : ℝ ↦ (v : ℝ) * τ) (t : ℝ) htime
    ((hasDerivAt_id' (t : ℝ)).const_mul (v : ℝ))
  refine (hcomp.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht_r] with τ hτ
    have hτ0 : 0 ≤ τ := (mem_Ioi.mp hτ).le
    have hvt : ((v : ℝ) * τ).toNNReal = v * τ.toNNReal := NNReal.coe_injective <| by
      rw [Real.coe_toNNReal _ (by positivity), NNReal.coe_mul, Real.coe_toNNReal _ hτ0]
    simp [velocityScalingSol_def, hvt]
  · simp only [velocityScalingSol_def, Complex.real_smul, mul_one]
    push_cast; field_simp [hv_r]

/-- First equation of the velocity-rescaled Dirac PDE system (`z = 1`, `0 < v`, `0 < t`):
`∂_t ψ_{v,+}(t, y) = -v ∂_y ψ_{v,+}(t, y) + i λ ψ_{v,-}(t, y)`. -/
theorem hasDerivAt_velocityScalingSol_time_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {v lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (hv : 0 < v)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ velocityScalingSol P N v lam f τ.toNNReal y 1)
      (-(v : ℂ) * deriv (fun u : ℝ ↦ velocityScalingSol P N v lam f t u 1) y +
        Complex.I * (lam : ℂ) * velocityScalingSol P N v lam f t y (-1)) (t : ℝ) := by
  simpa using hasDerivAt_velocityScalingSol_time hN hv hf ht y 1

/-- Second equation of the velocity-rescaled Dirac PDE system (`z = -1`, `0 < v`, `0 < t`):
`∂_t ψ_{v,-}(t, y) = v ∂_y ψ_{v,-}(t, y) + i λ ψ_{v,+}(t, y)`. -/
theorem hasDerivAt_velocityScalingSol_time_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {v lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (hv : 0 < v)
    {f : ℤˣ → C₀(ℝ, ℂ)} (hf : ∀ z, ContDiff ℝ 1 (f z)) {t : ℝ≥0} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ velocityScalingSol P N v lam f τ.toNNReal y (-1))
      ((v : ℂ) * deriv (fun u : ℝ ↦ velocityScalingSol P N v lam f t u (-1)) y +
        Complex.I * (lam : ℂ) * velocityScalingSol P N v lam f t y 1) (t : ℝ) := by
  simpa using hasDerivAt_velocityScalingSol_time hN hv hf ht y (-1)

end Papers.arxiv_2510_12038
