module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "Clarke Differentials and the
   Envelope Theorem in Dynamic Programming", arXiv:2509.17103v4, https://arxiv.org/abs/2509.17103v4,
   DOI: https://doi.org/10.23952/cot.2027.1. Original paper copyright (c) 2025 Yuhki Hosoya,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_17103.EconomicModels
public import Papers.arxiv_2509_17103.EnvelopeTheorem

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Disproof Witnesses, Envelope Examples, and Section 3.1 Verification Identities

Formalization of additional source-discrepancy counterexamples, envelope witnesses, and
Ramsey–Cass–Koopmans / CRRA verification identities for Yuhki Hosoya, *Clarke Differentials and
the Envelope Theorem in Dynamic Programming* (`arXiv:2509.17103`, `sagara2.tex`):

1. **Multi-policy failure of Corollary 2 (`\label{cor3}`, `cor3_multi_policy_counterexample`)**.
2. **Boundary closure regularity failure in Theorem 3 (`\label{thm3}`,
   (`thm3_boundary_closure_regularity_counterexample`) and full envelope-inclusion failure
   (`thm3_boundary_closure_envelope_counterexample`)**.
3. **RCK original vs. reduced-form trajectory equivalence (`rck_original_problem_equiv_reduced`)**.
4. **CRRA relative risk aversion ODE uniqueness (`crraUtility_rra_ode_unique`)**.
5. **Intended-domain envelope witnesses (`mordukhovich_sagara_and_hadamard_envelope_witness`)**.
-/

@[expose] public section

namespace Papers.arxiv_2509_17103

noncomputable section

open Filter Set Metric Topology VariationalAnalysis
open scoped NNReal ContDiff

namespace DynamicProgramming

/-! ### Corollary 3 Multi-Policy Counterexample -/

section Cor3Counterexample

private lemma not_hasGateauxDerivAt_absSin_zero (p : ℝ →L[ℝ] ℝ) :
    ¬ HasGateauxDerivAt (fun x : ℝ ↦ Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2) p 0 := by
  intro hg
  have hdir : ∀ v : ℝ, Tendsto (fun t : ℝ ↦ Real.sin 1 * (|Real.sin (t * v)| / t))
      (𝓝[>] (0 : ℝ)) (𝓝 (p v)) := fun v ↦ by
    refine ((hasGateauxDerivAt_real_iff.1 hg) v).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
    simp [smul_eq_mul, mul_div_assoc]
  have hp1 : p 1 = Real.sin 1 := by
    have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (t * (1 : ℝ))) 1 0 := by
      simpa using Real.hasDerivAt_sin 0
    have hsl : Tendsto (fun t : ℝ ↦ Real.sin (t * (1 : ℝ)) / t) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
      ((hasDerivAt_iff_tendsto_slope_zero.1 hd).mono_left (nhdsWithin_mono (0 : ℝ)
        (s := Ioi (0 : ℝ)) (t := {(0 : ℝ)}ᶜ) fun _ ht ↦ ne_of_gt ht)).congr
        fun t ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have hlim : Tendsto (fun t : ℝ ↦ Real.sin 1 * (|Real.sin (t * (1 : ℝ))| / t))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sin 1 * 1)) := by
      refine (tendsto_const_nhds.mul hsl).congr' ?_
      filter_upwards [Ioo_mem_nhdsGT (by linarith [Real.pi_gt_three] : (0 : ℝ) < Real.pi)] with t ht
      have hpos : 0 < Real.sin (t * (1 : ℝ)) := by
        rw [mul_one]; exact Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
      rw [abs_of_pos hpos]
    rw [mul_one] at hlim
    exact tendsto_nhds_unique (hdir 1) hlim
  have hpm1 : p (-1) = Real.sin 1 := by
    have heq : (fun t : ℝ ↦ Real.sin 1 * (|Real.sin (t * (-1 : ℝ))| / t)) =
        fun t : ℝ ↦ Real.sin 1 * (|Real.sin (t * (1 : ℝ))| / t) := by
      ext t; rw [mul_neg_one, Real.sin_neg, abs_neg, mul_one]
    have hdir' := hdir (-1)
    rw [heq] at hdir'
    exact tendsto_nhds_unique hdir' (hp1 ▸ hdir 1)
  have hneg : p (-1) = -p 1 := by simp
  have hsin1_pos : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
  linarith

/-- Counterexample refuting the first sentence of Corollary 2 (`\label{cor3}`) when `G(xBar)` is
not a
singleton, while satisfying all standing and local Theorem 2 / Theorem 3 hypotheses: for
`Γ x = [-1, 1]`, `w (x, y) = sin x * sin y`, `δ = 1 / 2`, and `xBar = 0`, every
`yBar ∈ closure (G 0)` satisfies `HasStrongDerivAt (fun x ↦ w (x, yBar)) ((sin yBar) • id) 0`,
yet `valueFunctionReal Set.univ Γ (1 / 2) wE` is neither Hadamard nor strongly differentiable at
`0`. -/
theorem cor3_multi_policy_counterexample :
    let Γ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
    let w : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 * Real.sin p.2
    let wE : ℝ × ℝ → EReal := fun p ↦ (w p : EReal)
    (∀ x, (Γ x).Nonempty ∧ IsCompact (Γ x)) ∧
      UpperHemicontinuousOn Γ Set.univ ∧ LowerHemicontinuousOn Γ Set.univ ∧
      Continuous w ∧ (∀ p, |w p| ≤ 1) ∧
      (∀ p, IsLocallyLipschitzAt w p ∧ IsClarkeRegularAt w p) ∧
      (∀ x, valueFunction Set.univ Γ (1 / 2) wE x ≠ ⊥ ∧
        valueFunction Set.univ Γ (1 / 2) wE x ≠ ⊤) ∧
      (∀ x x', (policyCorr Set.univ Γ (1 / 2) wE x).Nonempty ∧
        policyCorr Set.univ Γ (1 / 2) wE x ⊆ Γ x' ∧
        (policyCorr Set.univ Γ (1 / 2) wE x ∩ Γ x').Nonempty) ∧
      policyCorr Set.univ Γ (1 / 2) wE 0 = {(-1 : ℝ), 1} ∧
      UpperHemicontinuousAt (policyCorr Set.univ Γ (1 / 2) wE) 0 ∧
      (∀ yBar ∈ closure (policyCorr Set.univ Γ (1 / 2) wE 0),
        HasStrongDerivAt (fun x ↦ w (x, yBar)) ((Real.sin yBar) • ContinuousLinearMap.id ℝ ℝ) 0) ∧
      (∀ p : ℝ →L[ℝ] ℝ, ¬ HasHadamardDerivAt (valueFunctionReal Set.univ Γ (1 / 2) wE) p 0) ∧
      (∀ p : ℝ →L[ℝ] ℝ, ¬ HasStrongDerivAt (valueFunctionReal Set.univ Γ (1 / 2) wE) p 0) := by
  intro Γ w wE
  obtain ⟨hΓ_nc, hΓ_uhc, hΓ_lhc, hw_cont, hw_bdd, hw_lip_reg, hV_real, hG0, hG_uhc0,
    hV_fin, hG_feas, _⟩ := thm2_thm3_multi_policy_counterexample
  have hV_eq : valueFunctionReal Set.univ Γ (1 / 2) wE =
      fun x : ℝ ↦ Real.sin 1 * |Real.sin x| + Real.sin 1 ^ 2 := funext hV_real
  refine ⟨hΓ_nc, hΓ_uhc, hΓ_lhc, hw_cont, hw_bdd, hw_lip_reg, hV_fin,
    fun x x' ↦ let h := hG_feas x x'; ⟨h.1, h.2.2, h.2.1⟩, hG0, hG_uhc0,
    fun yBar _ ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hder : HasStrictDerivAt (fun x : ℝ ↦ Real.sin x * Real.sin yBar) (Real.sin yBar) 0 := by
      simpa [Real.cos_zero] using (Real.hasStrictDerivAt_sin 0).mul_const (Real.sin yBar)
    have hstr : HasStrictFDerivAt (fun x : ℝ ↦ w (x, yBar))
        ((Real.sin yBar) • ContinuousLinearMap.id ℝ ℝ) 0 := by
      convert hder.hasStrictFDerivAt using 1; ext; simp
    exact hasStrongDerivAt_of_hasStrictFDerivAt hstr
  · rw [hV_eq] at hp
    exact not_hasGateauxDerivAt_absSin_zero p hp.hasGateauxDerivAt
  · rw [hV_eq] at hp
    exact not_hasGateauxDerivAt_absSin_zero p hp.hasGateauxDerivAt

end Cor3Counterexample

/-! ### Theorem 3 Boundary Closure Regularity Counterexample -/

section Thm3BoundaryCounterexample

private def boundaryRegReward (p : ℝ × ℝ) : ℝ :=
  min 0 (min ((p.2 - 1) + |p.1 - 2|) (2 * (p.1 - 1) + 2 * (p.2 - 1) - 1)) -
    max 0 (p.1 - 2) ^ 2

private lemma boundaryRegReward_le_neg_sq (p : ℝ × ℝ) :
    boundaryRegReward p ≤ -(max 0 (p.1 - 2) ^ 2) := by
  dsimp [boundaryRegReward]
  linarith [min_le_left (0 : ℝ)
    (min ((p.2 - 1) + |p.1 - 2|) (2 * (p.1 - 1) + 2 * (p.2 - 1) - 1))]

private lemma boundaryRegReward_nonpos (p : ℝ × ℝ) : boundaryRegReward p ≤ 0 := by
  have hsq : 0 ≤ max 0 (p.1 - 2) ^ 2 := sq_nonneg _
  linarith [boundaryRegReward_le_neg_sq p]

private lemma boundaryRegReward_eq_neg_sq_of_gt_one {x y : ℝ} (hy : 1 < y) (hxy : 5 / 2 ≤ x + y) :
    boundaryRegReward (x, y) = -(max 0 (x - 2) ^ 2) := by
  dsimp [boundaryRegReward]
  have h1 : 0 ≤ (y - 1) + |x - 2| := by linarith [abs_nonneg (x - 2)]
  have h2 : 0 ≤ 2 * (x - 1) + 2 * (y - 1) - 1 := by linarith
  have hm : min 0 (min ((y - 1) + |x - 2|) (2 * (x - 1) + 2 * (y - 1) - 1)) = 0 :=
    min_eq_left (le_min h1 h2)
  linarith

private lemma locallyLipschitzOn_boundaryRegReward :
    LocallyLipschitzOn Set.univ boundaryRegReward := by
  rw [locallyLipschitzOn_iff_forall_ball_pos]; intro p _
  let M : ℝ := |p.1 - 2| + 1
  have hM : 0 < M := by positivity
  refine ⟨1, zero_lt_one, 4 + 2 * M, by positivity, fun a ha b hb ↦ ?_⟩
  have ha1 : |a.1 - p.1| < 1 := by
    have h : dist a p < 1 := ha.1; rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h; exact h.1
  have hb1 : |b.1 - p.1| < 1 := by
    have h : dist b p < 1 := hb.1; rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h; exact h.1
  have hab1 : |a.1 - b.1| ≤ ‖a - b‖ := by
    change |a.1 - b.1| ≤ max |a.1 - b.1| |a.2 - b.2|; exact le_max_left _ _
  have hab2 : |a.2 - b.2| ≤ ‖a - b‖ := by
    change |a.2 - b.2| ≤ max |a.1 - b.1| |a.2 - b.2|; exact le_max_right _ _
  let f₁ : ℝ × ℝ → ℝ := fun q ↦ (q.2 - 1) + |q.1 - 2|
  let f₂ : ℝ × ℝ → ℝ := fun q ↦ 2 * (q.1 - 1) + 2 * (q.2 - 1) - 1
  have hf₁ : |f₁ a - f₁ b| ≤ 2 * ‖a - b‖ := by
    dsimp [f₁]
    have h1 : |(a.2 - 1) + |a.1 - 2| - ((b.2 - 1) + |b.1 - 2|)| ≤
        |a.2 - b.2| + |(|a.1 - 2|) - (|b.1 - 2|)| := by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le (a.2 - b.2) (|a.1 - 2| - |b.1 - 2|)
    have h2 : |(|a.1 - 2|) - (|b.1 - 2|)| ≤ |a.1 - b.1| := by
      simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (a.1 - 2) (b.1 - 2)
    linarith
  have hf₂ : |f₂ a - f₂ b| ≤ 4 * ‖a - b‖ := by
    dsimp [f₂]
    have h1 : |2 * (a.1 - 1) + 2 * (a.2 - 1) - 1 - (2 * (b.1 - 1) + 2 * (b.2 - 1) - 1)| ≤
        |2 * (a.1 - b.1)| + |2 * (a.2 - b.2)| := by
      simpa [two_mul, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        abs_add_le (2 * (a.1 - b.1)) (2 * (a.2 - b.2))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1; linarith
  have hmin12 : |min (f₁ a) (f₂ a) - min (f₁ b) (f₂ b)| ≤ 4 * ‖a - b‖ := by
    rcases le_total (f₁ a) (f₂ a) with ha_le | ha_ge <;>
      rcases le_total (f₁ b) (f₂ b) with hb_le | hb_ge
    · rw [min_eq_left ha_le, min_eq_left hb_le]; linarith [norm_nonneg (a - b)]
    · rw [min_eq_left ha_le, min_eq_right hb_ge, abs_le]
      constructor <;> linarith [(abs_le.1 hf₁).1, (abs_le.1 hf₂).2, norm_nonneg (a - b)]
    · rw [min_eq_right ha_ge, min_eq_left hb_le, abs_le]
      constructor <;> linarith [(abs_le.1 hf₂).1, (abs_le.1 hf₁).2, norm_nonneg (a - b)]
    · rw [min_eq_right ha_ge, min_eq_right hb_ge]; exact hf₂
  have hmin0 : |min 0 (min (f₁ a) (f₂ a)) - min 0 (min (f₁ b) (f₂ b))| ≤ 4 * ‖a - b‖ := by
    rcases le_total 0 (min (f₁ a) (f₂ a)) with ha0 | ha0 <;>
      rcases le_total 0 (min (f₁ b) (f₂ b)) with hb0 | hb0
    · rw [min_eq_left ha0, min_eq_left hb0, sub_self, abs_zero]; positivity
    · rw [min_eq_left ha0, min_eq_right hb0, zero_sub, abs_neg, abs_of_nonpos hb0]
      calc -min (f₁ b) (f₂ b) ≤ min (f₁ a) (f₂ a) - min (f₁ b) (f₂ b) := by linarith
        _ ≤ |min (f₁ a) (f₂ a) - min (f₁ b) (f₂ b)| := le_abs_self _
        _ ≤ 4 * ‖a - b‖ := hmin12
    · rw [min_eq_right ha0, min_eq_left hb0, sub_zero, abs_of_nonpos ha0]
      calc -min (f₁ a) (f₂ a) ≤ min (f₁ b) (f₂ b) - min (f₁ a) (f₂ a) := by linarith
        _ ≤ |min (f₁ b) (f₂ b) - min (f₁ a) (f₂ a)| := le_abs_self _
        _ = |min (f₁ a) (f₂ a) - min (f₁ b) (f₂ b)| := abs_sub_comm _ _
        _ ≤ 4 * ‖a - b‖ := hmin12
    · rw [min_eq_right ha0, min_eq_right hb0]; exact hmin12
  have hmax_lip : |max 0 (a.1 - 2) - max 0 (b.1 - 2)| ≤ ‖a - b‖ := by
    rcases le_total 0 (a.1 - 2) with ha0 | ha0 <;>
      rcases le_total 0 (b.1 - 2) with hb0 | hb0
    · rw [max_eq_right ha0, max_eq_right hb0, sub_sub_sub_cancel_right]; exact hab1
    · rw [max_eq_right ha0, max_eq_left hb0, sub_zero, abs_of_nonneg ha0]
      exact (by have := le_abs_self (a.1 - b.1); linarith : a.1 - 2 ≤ |a.1 - b.1|).trans hab1
    · rw [max_eq_left ha0, max_eq_right hb0, zero_sub, abs_neg, abs_of_nonneg hb0]
      exact (by have := neg_le_abs (a.1 - b.1); linarith : b.1 - 2 ≤ |a.1 - b.1|).trans hab1
    · rw [max_eq_left ha0, max_eq_left hb0, sub_self, abs_zero]; exact norm_nonneg _
  have hmax_bd : |max 0 (a.1 - 2) + max 0 (b.1 - 2)| ≤ 2 * M := by
    have haM : |a.1 - 2| ≤ M := by
      have := abs_add_le (a.1 - p.1) (p.1 - 2); rw [sub_add_sub_cancel] at this; linarith
    have hbM : |b.1 - 2| ≤ M := by
      have := abs_add_le (b.1 - p.1) (p.1 - 2); rw [sub_add_sub_cancel] at this; linarith
    have ha_le : max 0 (a.1 - 2) ≤ M := max_le hM.le ((le_abs_self _).trans haM)
    have hb_le : max 0 (b.1 - 2) ≤ M := max_le hM.le ((le_abs_self _).trans hbM)
    rw [abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]; linarith
  have hsq_lip : |max 0 (a.1 - 2) ^ 2 - max 0 (b.1 - 2) ^ 2| ≤ 2 * M * ‖a - b‖ := by
    have hfac : max 0 (a.1 - 2) ^ 2 - max 0 (b.1 - 2) ^ 2 =
        (max 0 (a.1 - 2) - max 0 (b.1 - 2)) * (max 0 (a.1 - 2) + max 0 (b.1 - 2)) := by ring
    rw [hfac, abs_mul]
    calc |max 0 (a.1 - 2) - max 0 (b.1 - 2)| * |max 0 (a.1 - 2) + max 0 (b.1 - 2)|
        ≤ ‖a - b‖ * (2 * M) := mul_le_mul hmax_lip hmax_bd (abs_nonneg _) (norm_nonneg _)
      _ = 2 * M * ‖a - b‖ := mul_comm _ _
  change |boundaryRegReward a - boundaryRegReward b| ≤ (4 + 2 * M) * ‖a - b‖
  dsimp [boundaryRegReward]
  have heq : min 0 (min (f₁ a) (f₂ a)) - max 0 (a.1 - 2) ^ 2 -
      (min 0 (min (f₁ b) (f₂ b)) - max 0 (b.1 - 2) ^ 2) =
      (min 0 (min (f₁ a) (f₂ a)) - min 0 (min (f₁ b) (f₂ b))) -
        (max 0 (a.1 - 2) ^ 2 - max 0 (b.1 - 2) ^ 2) := by ring
  rw [heq]; exact (abs_sub _ _).trans (by linarith)

private lemma isClarkeRegularAt_boundaryRegReward_of_gt_one {yBar : ℝ} (hy : 1 < yBar) :
    IsClarkeRegularAt boundaryRegReward (2, yBar) := by
  let g : ℝ × ℝ → ℝ := fun q ↦ -(max 0 (q.1 - 2) ^ 2)
  have hcongr : boundaryRegReward =ᶠ[𝓝 (2, yBar)] g := by
    have hU : Ioo (3 / 2 : ℝ) (5 / 2) ×ˢ Ioo ((1 + yBar) / 2) (yBar + 1) ∈ 𝓝 (2, yBar) :=
      prod_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num))
        (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hU] with q hq
    dsimp [boundaryRegReward, g]
    have h1 : 0 ≤ (q.2 - 1) + |q.1 - 2| := by linarith [hq.2.1, abs_nonneg (q.1 - 2)]
    have h2 : 0 ≤ 2 * (q.1 - 1) + 2 * (q.2 - 1) - 1 := by linarith [hq.1.1, hq.2.1]
    have hm : min 0 (min ((q.2 - 1) + |q.1 - 2|) (2 * (q.1 - 1) + 2 * (q.2 - 1) - 1)) = 0 :=
      min_eq_left (le_min h1 h2)
    linarith
  have hg_str : HasStrictFDerivAt g (0 : (ℝ × ℝ) →L[ℝ] ℝ) (2, yBar) := by
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    let S : Set (ℝ × ℝ) := Ioo (2 - c / 2) (2 + c / 2) ×ˢ Set.univ
    have hmem : S ∈ 𝓝 (2, yBar) :=
      prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith)) univ_mem
    have hprod : S ×ˢ S ∈ 𝓝 ((2, yBar), (2, yBar)) := by
      rw [nhds_prod_eq]; exact prod_mem_prod hmem hmem
    filter_upwards [hprod] with pq hpq
    have hp_le : max 0 (pq.1.1 - 2) ≤ |pq.1.1 - pq.2.1| + max 0 (pq.2.1 - 2) := by
      rcases le_total 0 (pq.1.1 - 2) with h0 | h0
      · rw [max_eq_right h0]
        have := le_abs_self (pq.1.1 - pq.2.1); linarith [le_max_right (0 : ℝ) (pq.2.1 - 2)]
      · rw [max_eq_left h0]; linarith [abs_nonneg (pq.1.1 - pq.2.1), le_max_left (0 : ℝ) (pq.2.1 -
        2)]
    have hq_le : max 0 (pq.2.1 - 2) ≤ |pq.1.1 - pq.2.1| + max 0 (pq.1.1 - 2) := by
      rcases le_total 0 (pq.2.1 - 2) with h0 | h0
      · rw [max_eq_right h0]
        have := neg_le_abs (pq.1.1 - pq.2.1); linarith [le_max_right (0 : ℝ) (pq.1.1 - 2)]
      · rw [max_eq_left h0]; linarith [abs_nonneg (pq.1.1 - pq.2.1), le_max_left (0 : ℝ) (pq.1.1 -
        2)]
    have hdiff_le : |max 0 (pq.1.1 - 2) - max 0 (pq.2.1 - 2)| ≤ |pq.1.1 - pq.2.1| :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have ha_c : max 0 (pq.1.1 - 2) ≤ c / 2 := max_le (by linarith) (by linarith [hpq.1.1.2])
    have hb_c : max 0 (pq.2.1 - 2) ≤ c / 2 := max_le (by linarith) (by linarith [hpq.2.1.2])
    have hsum_le : |max 0 (pq.1.1 - 2) + max 0 (pq.2.1 - 2)| ≤ c := by
      rw [abs_of_nonneg (add_nonneg (le_max_left _ _) (le_max_left _ _))]; linarith
    have hab1 : |pq.1.1 - pq.2.1| ≤ ‖pq.1 - pq.2‖ := by
      change |pq.1.1 - pq.2.1| ≤ max |pq.1.1 - pq.2.1| |pq.1.2 - pq.2.2|; exact le_max_left _ _
    simp only [zero_apply, sub_zero, Real.norm_eq_abs, g, neg_sub_neg]
    have hfac : max 0 (pq.2.1 - 2) ^ 2 - max 0 (pq.1.1 - 2) ^ 2 =
        -(max 0 (pq.1.1 - 2) - max 0 (pq.2.1 - 2)) *
          (max 0 (pq.1.1 - 2) + max 0 (pq.2.1 - 2)) := by ring
    rw [hfac, abs_mul, abs_neg]
    calc |max 0 (pq.1.1 - 2) - max 0 (pq.2.1 - 2)| * |max 0 (pq.1.1 - 2) + max 0 (pq.2.1 - 2)|
        ≤ ‖pq.1 - pq.2‖ * c :=
          mul_le_mul (hdiff_le.trans hab1) hsum_le (abs_nonneg _) (norm_nonneg _)
      _ = c * ‖pq.1 - pq.2‖ := mul_comm _ _
  have hg_reg : IsClarkeRegularAt g (2, yBar) :=
    (hasStrongDerivAt_of_hasStrictFDerivAt hg_str).isClarkeRegularAt
  intro v
  have h0 : boundaryRegReward (2, yBar) = g (2, yBar) := hcongr.self_of_nhds
  have hdir_eq : clarkeDirDeriv boundaryRegReward (2, yBar) v = clarkeDirDeriv g (2, yBar) v := by
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]; refine Filter.limsup_congr ?_
    have h2 : Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ q.1 + q.2 • v)
        (𝓝 (2, yBar) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (2, yBar)) := by
      have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1 + q.2 • v) :=
        continuous_fst.add (continuous_snd.smul continuous_const)
      have hpt : Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.2))
          (𝓝 (2, yBar) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((2, yBar), (0 : ℝ))) :=
        tendsto_fst.prodMk_nhds (tendsto_snd.mono_right (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      exact (by simpa using hcont.tendsto ((2, yBar), (0 : ℝ)) :
        Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ q.1 + q.2 • v)
          (𝓝 ((2, yBar), (0 : ℝ))) (𝓝 (2, yBar))).comp hpt
    filter_upwards [tendsto_fst.eventually hcongr, h2.eventually hcongr] with q hq1 hq2
    simp [hq1, hq2]
  rw [hdir_eq]
  refine (hg_reg v).congr' ?_
  have hray : Tendsto (fun t : ℝ ↦ (2, yBar) + t • v) (𝓝[>] (0 : ℝ)) (𝓝 (2, yBar)) := by
    have hcont : Continuous (fun t : ℝ ↦ (2, yBar) + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht0 : Tendsto (fun t : ℝ ↦ (2, yBar) + t • v) (𝓝 (0 : ℝ)) (𝓝 (2, yBar)) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact ht0.mono_left nhdsWithin_le_nhds
  filter_upwards [hray.eventually hcongr] with t ht
  simp [ht, h0]

private lemma not_isClarkeRegularAt_boundaryRegReward_two_one :
    ¬ IsClarkeRegularAt boundaryRegReward (2, 1) := by
  intro hreg
  have hw21 : boundaryRegReward (2, 1) = 0 := by dsimp [boundaryRegReward]; norm_num
  have hw_le1 : ∀ y ∈ Icc (0 : ℝ) 1, boundaryRegReward (2, y) = y - 1 := fun y hy ↦ by
    dsimp [boundaryRegReward]
    have hm1 : min ((y - 1) + |2 - 2|) (2 * (2 - 1) + 2 * (y - 1) - 1) = y - 1 := by
      rw [sub_self, abs_zero, add_zero]; exact min_eq_left (by linarith [hy.1])
    rw [hm1, min_eq_right (by linarith [hy.2])]; norm_num
  have hw_ge1 : ∀ y : ℝ, 1 ≤ y → boundaryRegReward (2, y) = 0 := fun y hy ↦ by
    dsimp [boundaryRegReward]
    have h1 : 0 ≤ (y - 1) + |2 - 2| := by rw [sub_self, abs_zero, add_zero]; linarith
    have h2 : 0 ≤ 2 * (2 - 1) + 2 * (y - 1) - 1 := by linarith
    rw [min_eq_left (le_min h1 h2)]; norm_num
  have hlim_zero : Tendsto (fun t : ℝ ↦
      (((boundaryRegReward ((2, 1) + t • (0, 1)) - boundaryRegReward (2, 1)) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hadd : (2, 1) + t • ((0 : ℝ), (1 : ℝ)) = (2, 1 + t) := by ext <;> simp
    rw [hadd, hw_ge1 (1 + t) (by linarith [ht.out]), hw21, sub_zero, zero_div, EReal.coe_zero]
  have hge_one : ((1 : ℝ) : EReal) ≤ clarkeDirDeriv boundaryRegReward (2, 1) (0, 1) := by
    let q : ℕ → (ℝ × ℝ) × ℝ := fun n ↦ ((2, 1 - 1 / ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2))
    have ht_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
        one_div_pos.2 (by positivity)⟩
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_def]; push_cast; ring
    have hq_tend : Tendsto q atTop (𝓝 (2, 1) ×ˢ 𝓝[>] (0 : ℝ)) := by
      have hy_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (ht_tend.mono_right nhdsWithin_le_nhds)
      rw [sub_zero] at hy_tend
      exact Tendsto.prodMk ((tendsto_const_nhds (x := (2 : ℝ))).prodMk_nhds hy_tend) ht_tend
    have hval_eq : ∀ n : ℕ,
        (((boundaryRegReward ((q n).1 + (q n).2 • (0, 1)) - boundaryRegReward (q n).1) /
          (q n).2 : ℝ) : EReal) = ((1 : ℝ) : EReal) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := one_div_pos.2 hpos
      have ht_le : 1 / ((n : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hpos]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hadd : (q n).1 + (q n).2 • ((0 : ℝ), (1 : ℝ)) = (2, 1) := by ext <;> simp [q]
      dsimp [q] at hadd ⊢
      rw [hadd, hw21, hw_le1 _ ⟨by linarith, by linarith⟩]
      congr 1; field_simp [ht_pos.ne']; ring
    have hconst : Tendsto (fun n : ℕ ↦
        (((boundaryRegReward ((q n).1 + (q n).2 • (0, 1)) - boundaryRegReward (q n).1) /
          (q n).2 : ℝ) : EReal)) atTop (𝓝 ((1 : ℝ) : EReal)) := by
      simp_rw [hval_eq]; exact tendsto_const_nhds
    rw [clarkeDirDeriv_def]
    refine hconst.limsup_eq.symm.le.trans ?_
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun _ ha ↦ hq_tend.eventually ha
  have heq : ((1 : ℝ) : EReal) = (0 : EReal) := by
    have hle := hge_one.trans_eq (tendsto_nhds_unique (hreg (0, 1)) hlim_zero)
    exact le_antisymm hle (by norm_num)
  exact absurd (EReal.coe_eq_coe_iff.1 heq) (by norm_num)

/-- Counterexample showing why Theorem 3 (`\label{thm3}`) requires `closure (G xBar) ⊆ W`: on
`W = Ioo 1 3`, `Γ x = if x = 1 then {1} else Icc 1 3`,
`w (x, y) = min 0 (min ((y - 1) + |x - 2|) (2 * (x - 1) + 2 * (y - 1) - 1)) -`
`max 0 (x - 2) ^ 2`, and `δ = 1 / 2`, we have `G(2) = Ioc 1 2 ⊆ W` and `w` is Clarke regular at
`(2, yBar)` for every `yBar ∈ closure (G 2) ∩ W = Ioc 1 2`, yet `1 ∈ closure (G 2) \ W` and
`¬ IsClarkeRegularAt w (2, 1)`. -/
theorem thm3_boundary_closure_regularity_counterexample :
    let W : Set ℝ := Ioo 1 3
    let Γ : ℝ → Set ℝ := fun x ↦ if x = 1 then {1} else Icc 1 3
    let w : ℝ × ℝ → ℝ := fun p ↦
      min 0 (min ((p.2 - 1) + |p.1 - 2|) (2 * (p.1 - 1) + 2 * (p.2 - 1) - 1)) -
        max 0 (p.1 - 2) ^ 2
    let wE : ℝ × ℝ → EReal := fun p ↦ (w p : EReal)
    (2 : ℝ) ∈ W ∧
      (∀ z ∈ closure W, Γ z ⊆ closure W ∧ (Γ z).Nonempty ∧ IsCompact (Γ z)) ∧
      (∀ x ∈ W, IsCompact (Γ x)) ∧
      UpperHemicontinuousOn Γ W ∧ LowerHemicontinuousOn Γ W ∧
      ContinuousOn w (correspondenceGraph (closure W) Γ) ∧
      LocallyLipschitzOn Set.univ w ∧
      (∀ x ∈ W, valueFunction W Γ (1 / 2) wE x ≠ ⊥ ∧
        valueFunction W Γ (1 / 2) wE x ≠ ⊤) ∧
      (∀ x ∈ W, ∀ x' ∈ W, (policyCorr W Γ (1 / 2) wE x).Nonempty ∧
        policyCorr W Γ (1 / 2) wE x ⊆ Γ x' ∧
        (policyCorr W Γ (1 / 2) wE x ∩ Γ x').Nonempty) ∧
      policyCorr W Γ (1 / 2) wE 2 = Ioc 1 2 ∧
      policyCorr W Γ (1 / 2) wE 2 ⊆ W ∧
      UpperHemicontinuousAt (policyCorr W Γ (1 / 2) wE) 2 ∧
      (∀ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2) ∩ W, IsClarkeRegularAt w (2, yBar)) ∧
      (1 : ℝ) ∈ closure (policyCorr W Γ (1 / 2) wE 2) ∧ (1 : ℝ) ∉ W ∧
      ¬ IsClarkeRegularAt w (2, 1) := by
  intro W Γ w wE
  have hw_eq : w = boundaryRegReward := rfl
  have hclW : closure W = Icc (1 : ℝ) 3 := closure_Ioo (by norm_num)
  have hΓ_on_W : ∀ x ∈ W, Γ x = Icc 1 3 := fun x hx ↦ ite_eq_right fun h ↦ by linarith [hx.1]
  have hΓ_uhc : UpperHemicontinuousOn Γ W := by
    rw [upperHemicontinuousOn_iff_forall_isOpen]; intro x hx U _ hU
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with z hz
    rw [hΓ_on_W z hz]; rwa [hΓ_on_W x hx] at hU
  have hΓ_lhc : LowerHemicontinuousOn Γ W := by
    rw [lowerHemicontinuousOn_iff]; intro x hx; rw [lowerHemicontinuousWithinAt_iff]; intro U _ hU
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with z hz
    rw [hΓ_on_W z hz]; rwa [hΓ_on_W x hx] at hU
  have hw_cont : Continuous w := by
    rw [hw_eq]; exact continuousOn_univ.1
      (locallyLipschitzOn_boundaryRegReward.continuousOn.mono (subset_univ _))
  have hsum_neg2 : HasSum (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (-1 : ℝ)) (-2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (-1 : ℝ)
    norm_num at h; simpa [mul_neg_one] using h
  have hV1 : valueFunction W Γ (1 / 2) wE 1 = ((-2 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      have hπ_one : ∀ t : ℕ, π t = 1 := fun t ↦ by
        induction t with
        | zero => exact hπ.1
        | succ k ih => have hstep := hπ.2.2 k; rw [ih] at hstep; simpa [Γ] using hstep
      have hseq : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1))) =
          fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (-1 : ℝ) := by
        ext t; rw [hπ_one t, hπ_one (t + 1)]; dsimp [w, boundaryRegReward]; norm_num
      rw [discountedUtility_coe_eq_tsum (hseq ▸ hsum_neg2.summable), hseq, hsum_neg2.tsum_eq]
    · let π : ℕ → ℝ := fun _ ↦ 1
      have hπ_feas : π ∈ feasiblePaths W Γ 1 :=
        ⟨rfl, fun _ ↦ by rw [hclW]; exact ⟨le_rfl, by norm_num⟩, fun _ ↦ by simp [π, Γ]⟩
      have hseq : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1))) =
          fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (-1 : ℝ) := by
        ext t; dsimp [π, w, boundaryRegReward]; norm_num
      refine le_trans ?_ (discountedUtility_le_valueFunction hπ_feas)
      rw [discountedUtility_coe_eq_tsum (hseq ▸ hsum_neg2.summable), hseq, hsum_neg2.tsum_eq]
  have hV_Ioc : ∀ x ∈ Ioc (1 : ℝ) 3,
      valueFunction W Γ (1 / 2) wE x = ((-(max 0 (x - 2) ^ 2) : ℝ) : EReal) := fun x hx ↦ by
    refine le_antisymm ?_ ?_
    · rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      have hterm0 : (1 / 2 : ℝ) ^ 0 * w (π 0, π 1) ≤ -(max 0 (x - 2) ^ 2) := by
        rw [pow_zero, one_mul, hπ.1]; exact boundaryRegReward_le_neg_sq (x, π 1)
      have htail : ∀ N : ℕ, discountedPartialSum (1 / 2) wE π (N + 1) ≤
          ((-(max 0 (x - 2) ^ 2) : ℝ) : EReal) := fun N ↦ by
        rw [discountedPartialSum_coe, EReal.coe_le_coe_iff, Finset.sum_range_succ']
        have hsum_nonpos : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * w (π (k + 1), π (k + 2)) ≤
          0 := Finset.sum_nonpos fun k _ ↦
            mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num) _) (boundaryRegReward_nonpos _)
        linarith
      rw [discountedUtility_def, ← Filter.limsup_nat_add (discountedPartialSum (1 / 2) wE π) 1]
      exact (Filter.limsup_le_limsup (Eventually.of_forall htail)).trans_eq (Filter.limsup_const _)
    · let π : ℕ → ℝ := fun t ↦ if t = 0 then x else 2
      have hx_ne1 : x ≠ 1 := ne_of_gt hx.1
      have hπ_feas : π ∈ feasiblePaths W Γ x :=
        ⟨rfl, fun t ↦ by
          dsimp [π]; split_ifs
          · rw [hclW]; exact ⟨hx.1.le, hx.2⟩
          · rw [hclW]; constructor <;> norm_num,
          fun t ↦ by
            rw [show π (t + 1) = 2 by simp [π]]
            dsimp [π]; split_ifs with h0
            · simp [Γ, hx_ne1]; norm_num
            · simp [Γ]; norm_num⟩
      have hsum : HasSum (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1)))
          (-(max 0 (x - 2) ^ 2)) := by
        have h0 : (1 / 2 : ℝ) ^ 0 * w (π 0, π 1) = -(max 0 (x - 2) ^ 2) := by
          simp only [pow_zero, one_mul, π, ↓reduceIte, one_ne_zero]
          exact boundaryRegReward_eq_neg_sq_of_gt_one (by norm_num) (by linarith [hx.1])
        rw [← h0]; refine hasSum_single 0 fun t ht ↦ ?_
        simp only [π, ht, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        have hw22 : w (2, 2) = 0 := by
          simpa [hw_eq] using boundaryRegReward_eq_neg_sq_of_gt_one (x := 2) (y := 2) (by norm_num)
            (by norm_num)
        rw [hw22, mul_zero]
      refine le_trans ?_ (discountedUtility_le_valueFunction hπ_feas)
      rw [discountedUtility_coe_eq_tsum hsum.summable, hsum.tsum_eq]
  have hG_sub_Ioc : ∀ x ∈ W, policyCorr W Γ (1 / 2) wE x ⊆ Ioc 1 2 := fun x hx y hy ↦ by
    rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (subset_closure hx)
      (fun _ _ ↦ EReal.coe_ne_top _), hΓ_on_W x hx, hV_Ioc x ⟨hx.1, hx.2.le⟩] at hy
    rcases eq_or_lt_of_le hy.1.1 with rfl | hy1
    · rw [hV1] at hy
      have heqR : -(max 0 (x - 2) ^ 2) = w (x, 1) + (1 / 2) * (-2) := by
        have h := hy.2; dsimp [wE] at h; norm_cast at h; simpa using h
      linarith [show w (x, 1) ≤ -(max 0 (x - 2) ^ 2) from boundaryRegReward_le_neg_sq (x, 1)]
    · refine ⟨hy1, ?_⟩; by_contra hgt2; push Not at hgt2
      rw [hV_Ioc y ⟨hy1, hy.1.2⟩] at hy
      have heqR : -(max 0 (x - 2) ^ 2) = w (x, y) + (1 / 2) * (-(max 0 (y - 2) ^ 2)) := by
        have h := hy.2; dsimp [wE] at h; norm_cast at h
      have hpos : 0 < max 0 (y - 2) ^ 2 := by rw [max_eq_right (by linarith)]; positivity
      linarith [show w (x, y) ≤ -(max 0 (x - 2) ^ 2) from boundaryRegReward_le_neg_sq (x, y)]
  have h2_mem_G : ∀ x ∈ W, (2 : ℝ) ∈ policyCorr W Γ (1 / 2) wE x := fun x hx ↦ by
    rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (subset_closure hx)
      (fun _ _ ↦ EReal.coe_ne_top _), hΓ_on_W x hx, hV_Ioc x ⟨hx.1, hx.2.le⟩,
      hV_Ioc 2 ⟨by norm_num, by norm_num⟩]
    refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
    have hw_x2 : w (x, 2) = -(max 0 (x - 2) ^ 2) := by
      simpa [hw_eq] using boundaryRegReward_eq_neg_sq_of_gt_one (x := x) (y := 2) (by norm_num)
        (by linarith [hx.1])
    simp [wE, hw_x2]
  have hG_feas : ∀ x ∈ W, ∀ x' ∈ W, (policyCorr W Γ (1 / 2) wE x).Nonempty ∧
      policyCorr W Γ (1 / 2) wE x ⊆ Γ x' ∧ (policyCorr W Γ (1 / 2) wE x ∩ Γ x').Nonempty := by
    intro x hx x' hx'
    have hsub : policyCorr W Γ (1 / 2) wE x ⊆ Γ x' := by
      rw [hΓ_on_W x' hx']
      exact (hG_sub_Ioc x hx).trans fun _ hy ↦ ⟨hy.1.le, by linarith [hy.2]⟩
    exact ⟨⟨2, h2_mem_G x hx⟩, hsub, ⟨2, h2_mem_G x hx, hsub (h2_mem_G x hx)⟩⟩
  have hG2 : policyCorr W Γ (1 / 2) wE 2 = Ioc 1 2 := by
    refine subset_antisymm (hG_sub_Ioc 2 ⟨by norm_num, by norm_num⟩) fun y hy ↦ ?_
    rw [mem_policyCorr_iff_eq_bellmanObj (W := W) (Γ := Γ) (δ := 1 / 2) (w := wE) (x := 2) (y := y)
      (by norm_num) (subset_closure ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ EReal.coe_ne_top _)]
    have hV2 : valueFunction W Γ (1 / 2) wE 2 = (0 : EReal) := by
      simpa using hV_Ioc 2 ⟨by norm_num, by norm_num⟩
    have hVy : valueFunction W Γ (1 / 2) wE y = (0 : EReal) := by
      have hm : max 0 (y - 2) = 0 := max_eq_left (by linarith [hy.2])
      simpa [hm] using hV_Ioc y ⟨hy.1, by linarith [hy.2]⟩
    refine ⟨by rw [hΓ_on_W 2 ⟨by norm_num, by norm_num⟩]; exact ⟨hy.1.le, by linarith [hy.2]⟩, ?_⟩
    rw [hV2, hVy]
    have hwy : w (2, y) = 0 := by
      simpa [hw_eq] using boundaryRegReward_eq_neg_sq_of_gt_one (x := 2) (y := y) hy.1
        (by linarith [hy.1])
    simp [wE, hwy]
  have hG_uhc2 : UpperHemicontinuousAt (policyCorr W Γ (1 / 2) wE) 2 := by
    rw [upperHemicontinuousAt_iff]; intro U hU
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)] with x hx
    exact nhdsSet_mono ((hG_sub_Ioc x hx).trans_eq hG2.symm) hU
  have hclG2 : closure (policyCorr W Γ (1 / 2) wE 2) = Icc 1 2 := by
    rw [hG2]; exact closure_Ioc (by norm_num)
  refine ⟨⟨by norm_num, by norm_num⟩, fun z _ ↦ ?_, fun x hx ↦ ?_, hΓ_uhc, hΓ_lhc,
    hw_cont.continuousOn, locallyLipschitzOn_boundaryRegReward,
    fun x hx ↦ hV_Ioc x ⟨hx.1, hx.2.le⟩ ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, hG_feas,
    hG2, fun y hy ↦ by rw [hG2] at hy; exact ⟨hy.1, by linarith [hy.2]⟩,
    hG_uhc2, fun yBar hyBar ↦ ?_, ?_, fun h1W ↦ by dsimp [W] at h1W; norm_num at h1W,
    not_isClarkeRegularAt_boundaryRegReward_two_one⟩
  · dsimp [Γ]; split_ifs
    · exact ⟨fun _ hy ↦ by rw [mem_singleton_iff.1 hy, hclW]; constructor <;> norm_num,
        singleton_nonempty 1, isCompact_singleton⟩
    · exact ⟨by rw [hclW], ⟨1, by norm_num, by norm_num⟩, isCompact_Icc⟩
  · rw [hΓ_on_W x hx]; exact isCompact_Icc
  · rw [hclG2] at hyBar; exact isClarkeRegularAt_boundaryRegReward_of_gt_one hyBar.2.1
  · rw [hclG2]; constructor <;> norm_num

private def boundaryEnvReward (p : ℝ × ℝ) : ℝ :=
  max 0 (min (p.2 - 1) (2 * max 0 (p.1 - 2) - (p.2 - 1))) +
    min 0 (min ((p.2 - 1) + |p.1 - 2|) (2 * (p.1 - 1) + 2 * (p.2 - 1) - 1))

private lemma boundaryEnvReward_le_max (p : ℝ × ℝ) :
    boundaryEnvReward p ≤ max 0 (p.1 - 2) := by
  dsimp [boundaryEnvReward]
  have h1 : min (p.2 - 1) (2 * max 0 (p.1 - 2) - (p.2 - 1)) ≤ max 0 (p.1 - 2) := by
    rcases le_total (p.2 - 1) (max 0 (p.1 - 2)) with h | h
    · exact (min_le_left _ _).trans h
    · exact (min_le_right _ _).trans (by linarith)
  have hmax : max 0 (min (p.2 - 1) (2 * max 0 (p.1 - 2) - (p.2 - 1))) ≤ max 0 (p.1 - 2) :=
    max_le (le_max_left _ _) h1
  have hmin : min 0 (min ((p.2 - 1) + |p.1 - 2|) (2 * (p.1 - 1) + 2 * (p.2 - 1) - 1)) ≤ 0 :=
    min_le_left _ _
  linarith

private lemma boundaryEnvReward_nonpos_of_le_two {x y : ℝ} (hx : x ≤ 2) :
    boundaryEnvReward (x, y) ≤ 0 := by
  have h := boundaryEnvReward_le_max (x, y)
  have hm : max 0 (x - 2) = 0 := max_eq_left (sub_nonpos.2 hx)
  linarith

private lemma boundaryEnvReward_eq_zero_of_ge {x y : ℝ} (hy : 1 ≤ y) (hxy : 5 / 2 ≤ x + y)
    (hup : 2 * max 0 (x - 2) ≤ y - 1) : boundaryEnvReward (x, y) = 0 := by
  dsimp [boundaryEnvReward]
  have h1 : min (y - 1) (2 * max 0 (x - 2) - (y - 1)) ≤ 0 :=
    (min_le_right _ _).trans (by linarith)
  have h2a : 0 ≤ (y - 1) + |x - 2| := by linarith [abs_nonneg (x - 2)]
  have h2b : 0 ≤ 2 * (x - 1) + 2 * (y - 1) - 1 := by linarith
  rw [max_eq_left h1, min_eq_left (le_min h2a h2b), add_zero]

private lemma boundaryEnvReward_eq_zero_at_y_one {x : ℝ} (hx1 : 3 / 2 < x) :
    boundaryEnvReward (x, 1) = 0 := by
  dsimp [boundaryEnvReward]
  have h1 : min ((1 : ℝ) - 1) (2 * max 0 (x - 2) - (1 - 1)) = 0 := by
    rw [sub_self, sub_zero, min_eq_left (mul_nonneg (by norm_num) (le_max_left _ _))]
  have h2a : 0 ≤ ((1 : ℝ) - 1) + |x - 2| := by linarith [abs_nonneg (x - 2)]
  have h2b : 0 ≤ 2 * (x - 1) + 2 * ((1 : ℝ) - 1) - 1 := by linarith
  rw [h1, max_self, min_eq_left (le_min h2a h2b), add_zero]

private lemma boundaryEnvReward_opt_of_gt_two {x : ℝ} (hx : 2 < x) :
    boundaryEnvReward (x, x - 1) = x - 2 := by
  dsimp [boundaryEnvReward]
  have hm : max 0 (x - 2) = x - 2 := max_eq_right (by linarith)
  have h1 : min (x - 1 - 1) (2 * max 0 (x - 2) - (x - 1 - 1)) = x - 2 := by
    rw [hm]; ring_nf; exact min_self _
  have h2a : 0 ≤ (x - 1 - 1) + |x - 2| := by linarith [abs_nonneg (x - 2)]
  have h2b : 0 ≤ 2 * (x - 1) + 2 * (x - 1 - 1) - 1 := by linarith
  rw [h1, max_eq_right (by linarith), min_eq_left (le_min h2a h2b), add_zero]

private lemma abs_max_zero_sub_le (u v : ℝ) : |max 0 u - max 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [max_eq_right hu, max_eq_right hv]
  · rw [max_eq_right hu, max_eq_left hv, sub_zero, abs_of_nonneg hu, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_right hv, zero_sub, abs_neg, abs_of_nonneg hv,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left hu, max_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _

private lemma abs_min_zero_sub_le (u v : ℝ) : |min 0 u - min 0 v| ≤ |u - v| := by
  rcases le_total 0 u with hu | hu <;> rcases le_total 0 v with hv | hv
  · rw [min_eq_left hu, min_eq_left hv, sub_self, abs_zero]; exact abs_nonneg _
  · rw [min_eq_left hu, min_eq_right hv, zero_sub, abs_neg, abs_of_nonpos hv,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [min_eq_right hu, min_eq_left hv, sub_zero, abs_of_nonpos hu,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hu, min_eq_right hv]

private lemma abs_min_sub_min_le (u₁ u₂ v₁ v₂ : ℝ) :
    |min u₁ u₂ - min v₁ v₂| ≤ max |u₁ - v₁| |u₂ - v₂| := by
  rcases le_total u₁ u₂ with hu | hu <;> rcases le_total v₁ v₂ with hv | hv
  · rw [min_eq_left hu, min_eq_left hv]; exact le_max_left _ _
  · rw [min_eq_left hu, min_eq_right hv, abs_le]
    exact ⟨by linarith [(abs_le.1 (le_max_left |u₁ - v₁| |u₂ - v₂|)).1],
      by linarith [(abs_le.1 (le_max_right |u₁ - v₁| |u₂ - v₂|)).2]⟩
  · rw [min_eq_right hu, min_eq_left hv, abs_le]
    exact ⟨by linarith [(abs_le.1 (le_max_right |u₁ - v₁| |u₂ - v₂|)).1],
      by linarith [(abs_le.1 (le_max_left |u₁ - v₁| |u₂ - v₂|)).2]⟩
  · rw [min_eq_right hu, min_eq_right hv]; exact le_max_right _ _

private lemma locallyLipschitzOn_boundaryEnvReward :
    LocallyLipschitzOn Set.univ boundaryEnvReward := by
  have hlip : LipschitzWith 7 boundaryEnvReward := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have hab1 : |a.1 - b.1| ≤ dist a b := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
    have hab2 : |a.2 - b.2| ≤ dist a b := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
    have hmax1 : |max 0 (a.1 - 2) - max 0 (b.1 - 2)| ≤ dist a b := by
      have h := abs_max_zero_sub_le (a.1 - 2) (b.1 - 2)
      rw [sub_sub_sub_cancel_right] at h; exact h.trans hab1
    have habs1 : |(|a.1 - 2|) - (|b.1 - 2|)| ≤ dist a b := by
      have h := abs_abs_sub_abs_le_abs_sub (a.1 - 2) (b.1 - 2)
      rw [sub_sub_sub_cancel_right] at h; exact h.trans hab1
    have hf1a : |(a.2 - 1) - (b.2 - 1)| ≤ 3 * dist a b := by
      rw [sub_sub_sub_cancel_right]; linarith [dist_nonneg (x := a) (y := b)]
    have hf1b : |(2 * max 0 (a.1 - 2) - (a.2 - 1)) - (2 * max 0 (b.1 - 2) - (b.2 - 1))| ≤
        3 * dist a b := by
      have heq : (2 * max 0 (a.1 - 2) - (a.2 - 1)) - (2 * max 0 (b.1 - 2) - (b.2 - 1)) =
          2 * (max 0 (a.1 - 2) - max 0 (b.1 - 2)) - (a.2 - b.2) := by ring
      rw [heq]
      calc |2 * (max 0 (a.1 - 2) - max 0 (b.1 - 2)) - (a.2 - b.2)|
          ≤ |2 * (max 0 (a.1 - 2) - max 0 (b.1 - 2))| + |a.2 - b.2| := abs_sub _ _
        _ = 2 * |max 0 (a.1 - 2) - max 0 (b.1 - 2)| + |a.2 - b.2| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * dist a b := by linarith
    have ht1 : |max 0 (min (a.2 - 1) (2 * max 0 (a.1 - 2) - (a.2 - 1))) -
        max 0 (min (b.2 - 1) (2 * max 0 (b.1 - 2) - (b.2 - 1)))| ≤ 3 * dist a b :=
      (abs_max_zero_sub_le _ _).trans ((abs_min_sub_min_le _ _ _ _).trans (max_le hf1a hf1b))
    have hf2a : |((a.2 - 1) + |a.1 - 2|) - ((b.2 - 1) + |b.1 - 2|)| ≤ 4 * dist a b := by
      have heq : ((a.2 - 1) + |a.1 - 2|) - ((b.2 - 1) + |b.1 - 2|) =
          (a.2 - b.2) + (|a.1 - 2| - |b.1 - 2|) := by ring
      rw [heq]
      exact (abs_add_le _ _).trans (by linarith [dist_nonneg (x := a) (y := b)])
    have hf2b : |(2 * (a.1 - 1) + 2 * (a.2 - 1) - 1) - (2 * (b.1 - 1) + 2 * (b.2 - 1) - 1)| ≤
        4 * dist a b := by
      have heq : (2 * (a.1 - 1) + 2 * (a.2 - 1) - 1) - (2 * (b.1 - 1) + 2 * (b.2 - 1) - 1) =
          2 * (a.1 - b.1) + 2 * (a.2 - b.2) := by ring
      rw [heq]
      calc |2 * (a.1 - b.1) + 2 * (a.2 - b.2)| ≤ |2 * (a.1 - b.1)| + |2 * (a.2 - b.2)| :=
            abs_add_le _ _
        _ = 2 * |a.1 - b.1| + 2 * |a.2 - b.2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 4 * dist a b := by linarith
    have ht2 : |min 0 (min ((a.2 - 1) + |a.1 - 2|) (2 * (a.1 - 1) + 2 * (a.2 - 1) - 1)) -
        min 0 (min ((b.2 - 1) + |b.1 - 2|) (2 * (b.1 - 1) + 2 * (b.2 - 1) - 1))| ≤ 4 * dist a b :=
      (abs_min_zero_sub_le _ _).trans ((abs_min_sub_min_le _ _ _ _).trans (max_le hf2a hf2b))
    rw [Real.dist_eq]; dsimp [boundaryEnvReward]
    have heq : (max 0 (min (a.2 - 1) (2 * max 0 (a.1 - 2) - (a.2 - 1))) +
          min 0 (min ((a.2 - 1) + |a.1 - 2|) (2 * (a.1 - 1) + 2 * (a.2 - 1) - 1))) -
        (max 0 (min (b.2 - 1) (2 * max 0 (b.1 - 2) - (b.2 - 1))) +
          min 0 (min ((b.2 - 1) + |b.1 - 2|) (2 * (b.1 - 1) + 2 * (b.2 - 1) - 1))) =
        (max 0 (min (a.2 - 1) (2 * max 0 (a.1 - 2) - (a.2 - 1))) -
          max 0 (min (b.2 - 1) (2 * max 0 (b.1 - 2) - (b.2 - 1)))) +
        (min 0 (min ((a.2 - 1) + |a.1 - 2|) (2 * (a.1 - 1) + 2 * (a.2 - 1) - 1)) -
          min 0 (min ((b.2 - 1) + |b.1 - 2|) (2 * (b.1 - 1) + 2 * (b.2 - 1) - 1))) := by ring
    rw [heq]; exact (abs_add_le _ _).trans (by linarith)
  exact locallyLipschitzOn_univ.2 hlip.locallyLipschitz

private lemma boundaryEnvReward_eventuallyEq_zero_of_gt_one {yBar : ℝ} (hy : 1 < yBar) :
    boundaryEnvReward =ᶠ[𝓝 (2, yBar)] (0 : ℝ × ℝ → ℝ) := by
  let r : ℝ := min (1 / 4) ((yBar - 1) / 4)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hU : Ioo (2 - r) (2 + r) ×ˢ Ioo ((1 + yBar) / 2) (yBar + 1) ∈ 𝓝 (2, yBar) :=
    prod_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
      (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hU] with q hq
  have hr1 : r ≤ 1 / 4 := min_le_left _ _
  have hr2 : r ≤ (yBar - 1) / 4 := min_le_right _ _
  have hup : 2 * max 0 (q.1 - 2) ≤ q.2 - 1 := by
    have hq1 : q.1 - 2 ≤ (yBar - 1) / 4 := by linarith [hq.1.2]
    have hm : max 0 (q.1 - 2) ≤ (yBar - 1) / 4 := max_le (by linarith) hq1
    linarith [hq.2.1]
  exact boundaryEnvReward_eq_zero_of_ge (by linarith [hq.2.1]) (by linarith [hq.1.1, hq.2.1]) hup

private lemma isClarkeRegularAt_boundaryEnvReward_of_gt_one {yBar : ℝ} (hy : 1 < yBar) :
    IsClarkeRegularAt boundaryEnvReward (2, yBar) := by
  have hcongr := boundaryEnvReward_eventuallyEq_zero_of_gt_one hy
  have hg_reg : IsClarkeRegularAt (0 : ℝ × ℝ → ℝ) (2, yBar) :=
    (hasStrongDerivAt_of_hasStrictFDerivAt (hasStrictFDerivAt_const (0 : ℝ) (2,
      yBar))).isClarkeRegularAt
  intro v
  have h0 : boundaryEnvReward (2, yBar) = 0 := hcongr.self_of_nhds
  have hdir_eq : clarkeDirDeriv boundaryEnvReward (2, yBar) v =
      clarkeDirDeriv (0 : ℝ × ℝ → ℝ) (2, yBar) v := by
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]; refine Filter.limsup_congr ?_
    have h2 : Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ q.1 + q.2 • v)
        (𝓝 (2, yBar) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (2, yBar)) := by
      have hcont : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ q.1 + q.2 • v) :=
        continuous_fst.add (continuous_snd.smul continuous_const)
      have hpt : Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ (q.1, q.2))
          (𝓝 (2, yBar) ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 ((2, yBar), (0 : ℝ))) :=
        tendsto_fst.prodMk_nhds (tendsto_snd.mono_right (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      exact (by simpa using hcont.tendsto ((2, yBar), (0 : ℝ)) :
        Tendsto (fun q : (ℝ × ℝ) × ℝ ↦ q.1 + q.2 • v)
          (𝓝 ((2, yBar), (0 : ℝ))) (𝓝 (2, yBar))).comp hpt
    filter_upwards [tendsto_fst.eventually hcongr, h2.eventually hcongr] with q hq1 hq2
    simp [hq1, hq2]
  rw [hdir_eq]
  refine (hg_reg v).congr' ?_
  have hray : Tendsto (fun t : ℝ ↦ (2, yBar) + t • v) (𝓝[>] (0 : ℝ)) (𝓝 (2, yBar)) := by
    have hcont : Continuous (fun t : ℝ ↦ (2, yBar) + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have ht0 : Tendsto (fun t : ℝ ↦ (2, yBar) + t • v) (𝓝 (0 : ℝ)) (𝓝 (2, yBar)) := by
      simpa using hcont.tendsto (0 : ℝ)
    exact ht0.mono_left nhdsWithin_le_nhds
  filter_upwards [hray.eventually hcongr] with t ht
  simp [ht, h0]

private lemma partialClarkeSubdiffX_boundaryEnvReward_eq_zero {yBar : ℝ} (hy : 1 ≤ yBar) :
    partialClarkeSubdiffX boundaryEnvReward 2 yBar = {(0 : ℝ →L[ℝ] ℝ)} := by
  have hslice : (fun x : ℝ ↦ boundaryEnvReward (x, yBar)) =ᶠ[𝓝 2] (0 : ℝ → ℝ) := by
    rcases eq_or_lt_of_le hy with rfl | hy_gt
    · filter_upwards [Ioo_mem_nhds (by norm_num : (3 / 2 : ℝ) < 2)
        (by norm_num : (2 : ℝ) < 5 / 2)] with x hx
      exact boundaryEnvReward_eq_zero_at_y_one hx.1
    · have hcongr := boundaryEnvReward_eventuallyEq_zero_of_gt_one hy_gt
      have htend : Tendsto (fun x : ℝ ↦ (x, yBar)) (𝓝 2) (𝓝 (2, yBar)) :=
        continuousAt_id.prodMk continuousAt_const
      exact htend.eventually hcongr
  rw [partialClarkeSubdiffX_congr_nhds (w₂ := fun _ : ℝ × ℝ ↦ (0 : ℝ)) hslice]
  exact partialClarkeSubdiffX_eq_singleton_of_hasStrongDerivAt
    (hasStrongDerivAt_of_hasStrictFDerivAt (hasStrictFDerivAt_const (0 : ℝ) 2))

private lemma not_isClarkeRegularAt_boundaryEnvReward_two_one :
    ¬ IsClarkeRegularAt boundaryEnvReward (2, 1) := by
  intro hreg
  have hw21 : boundaryEnvReward (2, 1) = 0 :=
    boundaryEnvReward_eq_zero_at_y_one (by norm_num)
  have hlim_zero : Tendsto (fun t : ℝ ↦
      (((boundaryEnvReward ((2, 1) + t • (1, 0)) - boundaryEnvReward (2, 1)) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : EReal)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    have hadd : (2, 1) + t • ((1 : ℝ), (0 : ℝ)) = (2 + t, 1) := by ext <;> simp
    rw [hadd, boundaryEnvReward_eq_zero_at_y_one (by linarith [ht.out]), hw21, sub_zero,
      zero_div, EReal.coe_zero]
  have hge_one : ((1 : ℝ) : EReal) ≤ clarkeDirDeriv boundaryEnvReward (2, 1) (1, 0) := by
    let q : ℕ → (ℝ × ℝ) × ℝ := fun n ↦ ((2, 1 + 1 / ((n : ℝ) + 2)), 1 / ((n : ℝ) + 2))
    have ht_tend : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n ↦
        one_div_pos.2 (by positivity)⟩
      refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)).congr fun n ↦ ?_
      dsimp only [Function.comp_def]; push_cast; ring
    have hq_tend : Tendsto q atTop (𝓝 (2, 1) ×ˢ 𝓝[>] (0 : ℝ)) := by
      have hy_tend : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (ht_tend.mono_right nhdsWithin_le_nhds)
      rw [add_zero] at hy_tend
      exact Tendsto.prodMk ((tendsto_const_nhds (x := (2 : ℝ))).prodMk_nhds hy_tend) ht_tend
    have hval_eq : ∀ n : ℕ,
        (((boundaryEnvReward ((q n).1 + (q n).2 • (1, 0)) - boundaryEnvReward (q n).1) /
          (q n).2 : ℝ) : EReal) = ((1 : ℝ) : EReal) := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have ht_pos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := one_div_pos.2 hpos
      have hq1_zero : boundaryEnvReward (q n).1 = 0 := by
        dsimp [q]
        exact boundaryEnvReward_eq_zero_of_ge (by linarith) (by linarith) (by simp; linarith)
      have hadd : (q n).1 + (q n).2 • ((1 : ℝ), (0 : ℝ)) =
          (2 + 1 / ((n : ℝ) + 2), 1 + 1 / ((n : ℝ) + 2)) := by ext <;> simp [q]
      have hq2_val : boundaryEnvReward ((q n).1 + (q n).2 • (1, 0)) = 1 / ((n : ℝ) + 2) := by
        rw [hadd]
        have hopt := boundaryEnvReward_opt_of_gt_two (x := 2 + 1 / ((n : ℝ) + 2)) (by linarith)
        have heq_y : (2 + 1 / ((n : ℝ) + 2)) - 1 = 1 + 1 / ((n : ℝ) + 2) := by ring
        rw [heq_y] at hopt
        linarith
      dsimp [q] at hq1_zero hq2_val ⊢
      rw [hq1_zero, hq2_val, sub_zero, div_self ht_pos.ne', EReal.coe_one]
    have hconst : Tendsto (fun n : ℕ ↦
        (((boundaryEnvReward ((q n).1 + (q n).2 • (1, 0)) - boundaryEnvReward (q n).1) /
          (q n).2 : ℝ) : EReal)) atTop (𝓝 ((1 : ℝ) : EReal)) := by
      simp_rw [hval_eq]; exact tendsto_const_nhds
    rw [clarkeDirDeriv_def]
    refine hconst.limsup_eq.symm.le.trans ?_
    rw [Filter.limsup_eq, Filter.limsup_eq]
    exact sInf_le_sInf fun _ ha ↦ hq_tend.eventually ha
  have heq : ((1 : ℝ) : EReal) = (0 : EReal) := by
    have hle := hge_one.trans_eq (tendsto_nhds_unique (hreg (1, 0)) hlim_zero)
    exact le_antisymm hle (by norm_num)
  exact absurd (EReal.coe_eq_coe_iff.1 heq) (by norm_num)

/-- Counterexample showing that Theorem 3 (`\label{thm3}`) — even in its weak-* closed convex
hull form
`∂°V̄(xBar) ⊆ weakStarClosure (convexHull ℝ (⋃ yBar ∈ closure (G xBar), ∂°_x w(xBar, yBar)))` —
fails without `closure (G xBar) ⊆ W` when Clarke regularity is only assumed on
`closure (G xBar) ∩ W`: on `W = Ioo 1 3`, `Γ x = if x = 1 then {1} else Icc 1 2`, `δ = 1 / 2`,
and `w = boundaryEnvReward`, we have `G(2) = Ioc 1 2 ⊆ W`, `w` is Clarke regular on
`closure (G 2) ∩ W = Ioc 1 2` (and `∂°_x w(2, yBar) = {0}` for all `yBar ∈ closure (G 2)`), yet
`V̄(x) = max 0 (x - 2)` on `Ioc 1 3`, so `id ∈ ∂°V̄(2)` while
`weakStarClosure (convexHull ℝ (⋃ yBar ∈ closure (G 2), ∂°_x w(2, yBar))) = {0}`. -/
theorem thm3_boundary_closure_envelope_counterexample :
    let W : Set ℝ := Ioo 1 3
    let Γ : ℝ → Set ℝ := fun x ↦ if x = 1 then {1} else Icc 1 2
    let w : ℝ × ℝ → ℝ := fun p ↦
      max 0 (min (p.2 - 1) (2 * max 0 (p.1 - 2) - (p.2 - 1))) +
        min 0 (min ((p.2 - 1) + |p.1 - 2|) (2 * (p.1 - 1) + 2 * (p.2 - 1) - 1))
    let wE : ℝ × ℝ → EReal := fun p ↦ (w p : EReal)
    (2 : ℝ) ∈ W ∧
      (∀ z ∈ closure W, Γ z ⊆ closure W ∧ (Γ z).Nonempty ∧ IsCompact (Γ z)) ∧
      (∀ x ∈ W, IsCompact (Γ x)) ∧
      UpperHemicontinuousOn Γ W ∧ LowerHemicontinuousOn Γ W ∧
      ContinuousOn w (correspondenceGraph (closure W) Γ) ∧
      LocallyLipschitzOn Set.univ w ∧
      (∀ x ∈ W, valueFunction W Γ (1 / 2) wE x ≠ ⊥ ∧
        valueFunction W Γ (1 / 2) wE x ≠ ⊤) ∧
      (∀ x ∈ W, ∀ x' ∈ W, (policyCorr W Γ (1 / 2) wE x).Nonempty ∧
        policyCorr W Γ (1 / 2) wE x ⊆ Γ x' ∧
        (policyCorr W Γ (1 / 2) wE x ∩ Γ x').Nonempty) ∧
      policyCorr W Γ (1 / 2) wE 2 = Ioc 1 2 ∧
      policyCorr W Γ (1 / 2) wE 2 ⊆ W ∧
      UpperHemicontinuousAt (policyCorr W Γ (1 / 2) wE) 2 ∧
      (∀ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2) ∩ W, IsClarkeRegularAt w (2, yBar)) ∧
      (1 : ℝ) ∈ closure (policyCorr W Γ (1 / 2) wE 2) ∧ (1 : ℝ) ∉ W ∧
      ¬ IsClarkeRegularAt w (2, 1) ∧
      (¬ ∃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2),
        clarkeSubdiff (valueFunctionReal W Γ (1 / 2) wE) 2 ⊆ partialClarkeSubdiffX w 2 yBar) ∧
      ¬ (clarkeSubdiff (valueFunctionReal W Γ (1 / 2) wE) 2 ⊆
        weakStarClosure (convexHull ℝ
          (⋃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2), partialClarkeSubdiffX w 2 yBar))) := by
  intro W Γ w wE
  have hw_eq : w = boundaryEnvReward := rfl
  have hclW : closure W = Icc (1 : ℝ) 3 := closure_Ioo (by norm_num)
  have hΓ_on_W : ∀ x ∈ W, Γ x = Icc 1 2 := fun x hx ↦ ite_eq_right fun h ↦ by linarith [hx.1]
  have hΓ_sub_Icc : ∀ z : ℝ, Γ z ⊆ Icc (1 : ℝ) 2 := fun z y hy ↦ by
    dsimp [Γ] at hy; split_ifs at hy
    · rw [mem_singleton_iff.1 hy]; constructor <;> norm_num
    · exact hy
  have hΓ_uhc : UpperHemicontinuousOn Γ W := by
    rw [upperHemicontinuousOn_iff_forall_isOpen]; intro x hx U _ hU
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with z hz
    rw [hΓ_on_W z hz]; rwa [hΓ_on_W x hx] at hU
  have hΓ_lhc : LowerHemicontinuousOn Γ W := by
    rw [lowerHemicontinuousOn_iff]; intro x hx; rw [lowerHemicontinuousWithinAt_iff]; intro U _ hU
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds hx.1 hx.2)] with z hz
    rw [hΓ_on_W z hz]; rwa [hΓ_on_W x hx] at hU
  have hw_cont : Continuous w := by
    rw [hw_eq]; exact continuousOn_univ.1
      (locallyLipschitzOn_boundaryEnvReward.continuousOn.mono (subset_univ _))
  have hsum_neg2 : HasSum (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (-1 : ℝ)) (-2) := by
    have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_right (-1 : ℝ)
    norm_num at h; simpa [mul_neg_one] using h
  have hV1 : valueFunction W Γ (1 / 2) wE 1 = ((-2 : ℝ) : EReal) := by
    refine le_antisymm ?_ ?_
    · rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      have hπ_one : ∀ t : ℕ, π t = 1 := fun t ↦ by
        induction t with
        | zero => exact hπ.1
        | succ k ih => have hstep := hπ.2.2 k; rw [ih] at hstep; simpa [Γ] using hstep
      have hseq : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1))) =
          fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (-1 : ℝ) := by
        ext t; rw [hπ_one t, hπ_one (t + 1)]; dsimp [w, boundaryEnvReward]; norm_num
      rw [discountedUtility_coe_eq_tsum (hseq ▸ hsum_neg2.summable), hseq, hsum_neg2.tsum_eq]
    · let π : ℕ → ℝ := fun _ ↦ 1
      have hπ_feas : π ∈ feasiblePaths W Γ 1 :=
        ⟨rfl, fun _ ↦ by rw [hclW]; exact ⟨le_rfl, by norm_num⟩, fun _ ↦ by simp [π, Γ]⟩
      have hseq : (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1))) =
          fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * (-1 : ℝ) := by
        ext t; dsimp [π, w, boundaryEnvReward]; norm_num
      refine le_trans ?_ (discountedUtility_le_valueFunction hπ_feas)
      rw [discountedUtility_coe_eq_tsum (hseq ▸ hsum_neg2.summable), hseq, hsum_neg2.tsum_eq]
  have hV_Ioc : ∀ x ∈ Ioc (1 : ℝ) 3,
      valueFunction W Γ (1 / 2) wE x = ((max 0 (x - 2) : ℝ) : EReal) := fun x hx ↦ by
    refine le_antisymm ?_ ?_
    · rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
      have hterm0 : (1 / 2 : ℝ) ^ 0 * w (π 0, π 1) ≤ max 0 (x - 2) := by
        rw [pow_zero, one_mul, hπ.1]; exact boundaryEnvReward_le_max (x, π 1)
      have htail : ∀ N : ℕ, discountedPartialSum (1 / 2) wE π (N + 1) ≤
          ((max 0 (x - 2) : ℝ) : EReal) := fun N ↦ by
        rw [discountedPartialSum_coe, EReal.coe_le_coe_iff, Finset.sum_range_succ']
        have hsum_nonpos : ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1) * w (π (k + 1), π (k + 2)) ≤
            0 := Finset.sum_nonpos fun k _ ↦ by
          refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by norm_num) _) ?_
          exact boundaryEnvReward_nonpos_of_le_two (hΓ_sub_Icc (π k) (hπ.2.2 k)).2
        linarith
      rw [discountedUtility_def, ← Filter.limsup_nat_add (discountedPartialSum (1 / 2) wE π) 1]
      exact (Filter.limsup_le_limsup (Eventually.of_forall htail)).trans_eq (Filter.limsup_const _)
    · let y₁ : ℝ := if x ≤ 2 then 2 else x - 1
      have hy₁_Ioc : y₁ ∈ Ioc (1 : ℝ) 2 := by
        dsimp [y₁]; split_ifs with hx2
        · exact ⟨by norm_num, le_rfl⟩
        · have hx_gt : 2 < x := lt_of_not_ge hx2
          exact ⟨by linarith, by linarith [hx.2]⟩
      let π : ℕ → ℝ := fun t ↦ if t = 0 then x else if t = 1 then y₁ else 2
      have hπ_feas : π ∈ feasiblePaths W Γ x := by
        refine ⟨rfl, fun t ↦ ?_, fun t ↦ ?_⟩
        · dsimp [π]; split_ifs
          · rw [hclW]; exact ⟨hx.1.le, hx.2⟩
          · rw [hclW]; exact ⟨hy₁_Ioc.1.le, by linarith [hy₁_Ioc.2]⟩
          · rw [hclW]; constructor <;> norm_num
        · cases t with
          | zero =>
            simp only [π, Nat.zero_add, ↓reduceIte, one_ne_zero]
            have hx_ne1 : x ≠ 1 := ne_of_gt hx.1
            dsimp [Γ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne1]
            exact ⟨hy₁_Ioc.1.le, hy₁_Ioc.2⟩
          | succ k =>
            cases k with
            | zero =>
              simp only [π, Nat.zero_add, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.reduceEqDiff]
              dsimp [Γ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_gt hy₁_Ioc.1)]
              constructor <;> norm_num
            | succ m =>
              simp only [π, Nat.succ_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
              dsimp [Γ]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by norm_num)]
              constructor <;> norm_num
      have hsum : HasSum (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w (π t, π (t + 1))) (max 0 (x - 2)) := by
        have h0 : (1 / 2 : ℝ) ^ 0 * w (π 0, π 1) = max 0 (x - 2) := by
          simp only [pow_zero, one_mul, π, ↓reduceIte, one_ne_zero, hw_eq]
          dsimp [y₁]; split_ifs with hx2
          · rw [max_eq_left (sub_nonpos.2 hx2)]
            exact boundaryEnvReward_eq_zero_of_ge (by norm_num) (by linarith [hx.1])
              (by rw [max_eq_left (sub_nonpos.2 hx2)]; norm_num)
          · have hx_gt : 2 < x := lt_of_not_ge hx2
            rw [max_eq_right (sub_pos.2 hx_gt).le]
            exact boundaryEnvReward_opt_of_gt_two hx_gt
        rw [← h0]; refine hasSum_single 0 fun t ht ↦ ?_
        have hπ_next : π (t + 1) = 2 := by
          dsimp [π]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
        have hπ_cur_gt : 1 < π t := by
          cases t with
          | zero => exact False.elim (ht rfl)
          | succ k =>
            cases k with
            | zero => simpa [π] using hy₁_Ioc.1
            | succ m => simp [π]
        have hπ_cur_le : π t ≤ 2 := by
          cases t with
          | zero => exact False.elim (ht rfl)
          | succ k =>
            cases k with
            | zero => simpa [π] using hy₁_Ioc.2
            | succ m => simp [π]
        have hw0 : w (π t, π (t + 1)) = 0 := by
          rw [hπ_next, hw_eq]
          exact boundaryEnvReward_eq_zero_of_ge (by norm_num) (by linarith)
            (by rw [max_eq_left (sub_nonpos.2 hπ_cur_le)]; norm_num)
        rw [hw0, mul_zero]
      refine le_trans ?_ (discountedUtility_le_valueFunction hπ_feas)
      rw [discountedUtility_coe_eq_tsum hsum.summable, hsum.tsum_eq]
  have hG_sub_Ioc : ∀ x ∈ W, policyCorr W Γ (1 / 2) wE x ⊆ Ioc 1 2 := fun x hx y hy ↦ by
    rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (subset_closure hx)
      (fun _ _ ↦ EReal.coe_ne_top _), hΓ_on_W x hx, hV_Ioc x ⟨hx.1, hx.2.le⟩] at hy
    rcases eq_or_lt_of_le hy.1.1 with rfl | hy1
    · rw [hV1] at hy
      have heqR : max 0 (x - 2) = w (x, 1) + (1 / 2) * (-2) := by
        have h := hy.2; dsimp [wE] at h; norm_cast at h; simpa using h
      linarith [show w (x, 1) ≤ max 0 (x - 2) from boundaryEnvReward_le_max (x, 1)]
    · exact ⟨hy1, hy.1.2⟩
  have hopt_mem_G : ∀ x ∈ W,
      (if x ≤ 2 then (2 : ℝ) else x - 1) ∈ policyCorr W Γ (1 / 2) wE x := fun x hx ↦ by
    let y₁ : ℝ := if x ≤ 2 then 2 else x - 1
    change y₁ ∈ policyCorr W Γ (1 / 2) wE x
    have hy₁_Ioc : y₁ ∈ Ioc (1 : ℝ) 2 := by
      dsimp [y₁]; split_ifs with hx2
      · exact ⟨by norm_num, le_rfl⟩
      · have hx_gt : 2 < x := lt_of_not_ge hx2
        exact ⟨by linarith, by linarith [hx.2]⟩
    rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (subset_closure hx)
      (fun _ _ ↦ EReal.coe_ne_top _), hΓ_on_W x hx, hV_Ioc x ⟨hx.1, hx.2.le⟩,
      hV_Ioc y₁ ⟨hy₁_Ioc.1, by linarith [hy₁_Ioc.2]⟩]
    refine ⟨⟨hy₁_Ioc.1.le, hy₁_Ioc.2⟩, ?_⟩
    have hm_y₁ : max 0 (y₁ - 2) = 0 := max_eq_left (sub_nonpos.2 hy₁_Ioc.2)
    have hw_xy₁ : w (x, y₁) = max 0 (x - 2) := by
      dsimp [y₁]; split_ifs with hx2
      · rw [max_eq_left (sub_nonpos.2 hx2), hw_eq]
        exact boundaryEnvReward_eq_zero_of_ge (by norm_num) (by linarith [hx.1])
          (by rw [max_eq_left (sub_nonpos.2 hx2)]; norm_num)
      · have hx_gt : 2 < x := lt_of_not_ge hx2
        rw [max_eq_right (sub_pos.2 hx_gt).le, hw_eq]
        exact boundaryEnvReward_opt_of_gt_two hx_gt
    simp only [wE, hm_y₁, hw_xy₁, EReal.coe_zero, mul_zero, add_zero]
  have hG_feas : ∀ x ∈ W, ∀ x' ∈ W, (policyCorr W Γ (1 / 2) wE x).Nonempty ∧
      policyCorr W Γ (1 / 2) wE x ⊆ Γ x' ∧ (policyCorr W Γ (1 / 2) wE x ∩ Γ x').Nonempty := by
    intro x hx x' hx'
    let y₁ : ℝ := if x ≤ 2 then 2 else x - 1
    have hsub : policyCorr W Γ (1 / 2) wE x ⊆ Γ x' := by
      rw [hΓ_on_W x' hx']
      exact (hG_sub_Ioc x hx).trans fun _ hy ↦ ⟨hy.1.le, hy.2⟩
    exact ⟨⟨y₁, hopt_mem_G x hx⟩, hsub, ⟨y₁, hopt_mem_G x hx, hsub (hopt_mem_G x hx)⟩⟩
  have hG2 : policyCorr W Γ (1 / 2) wE 2 = Ioc 1 2 := by
    refine subset_antisymm (hG_sub_Ioc 2 ⟨by norm_num, by norm_num⟩) fun y hy ↦ ?_
    rw [mem_policyCorr_iff_eq_bellmanObj (W := W) (Γ := Γ) (δ := 1 / 2) (w := wE) (x := 2) (y := y)
      (by norm_num) (subset_closure ⟨by norm_num, by norm_num⟩) (fun _ _ ↦ EReal.coe_ne_top _)]
    have hV2 : valueFunction W Γ (1 / 2) wE 2 = (0 : EReal) := by
      simpa using hV_Ioc 2 ⟨by norm_num, by norm_num⟩
    have hVy : valueFunction W Γ (1 / 2) wE y = (0 : EReal) := by
      have hm : max 0 (y - 2) = 0 := max_eq_left (by linarith [hy.2])
      simpa [hm] using hV_Ioc y ⟨hy.1, by linarith [hy.2]⟩
    refine ⟨by rw [hΓ_on_W 2 ⟨by norm_num, by norm_num⟩]; exact ⟨hy.1.le, hy.2⟩, ?_⟩
    rw [hV2, hVy]
    have hwy : w (2, y) = 0 := by
      rw [hw_eq]
      exact boundaryEnvReward_eq_zero_of_ge hy.1.le (by linarith [hy.1])
        (by norm_num; linarith [hy.1])
    simp [wE, hwy]
  have hG_uhc2 : UpperHemicontinuousAt (policyCorr W Γ (1 / 2) wE) 2 := by
    rw [upperHemicontinuousAt_iff]; intro U hU
    filter_upwards [Ioo_mem_nhds (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)] with x hx
    exact nhdsSet_mono ((hG_sub_Ioc x hx).trans_eq hG2.symm) hU
  have hclG2 : closure (policyCorr W Γ (1 / 2) wE 2) = Icc 1 2 := by
    rw [hG2]; exact closure_Ioc (by norm_num)
  have hid_mem : ContinuousLinearMap.id ℝ ℝ ∈
      clarkeSubdiff (valueFunctionReal W Γ (1 / 2) wE) 2 := by
    intro v
    have hV_real_Ioc : ∀ x ∈ Ioc (1 : ℝ) 3,
        valueFunctionReal W Γ (1 / 2) wE x = max 0 (x - 2) := fun x hx ↦ by
      rw [valueFunctionReal_def, hV_Ioc x hx, EReal.toReal_coe]
    have hquot_lim : Tendsto (fun t : ℝ ↦
        (((valueFunctionReal W Γ (1 / 2) wE (2 + t • v) -
          valueFunctionReal W Γ (1 / 2) wE 2) / t : ℝ) : EReal))
        (𝓝[>] (0 : ℝ)) (𝓝 ((max 0 v : ℝ) : EReal)) := by
      refine tendsto_const_nhds.congr' ?_
      have hpos_r : (0 : ℝ) < 1 / (|v| + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT hpos_r] with t ht
      have htv_lt : t * |v| < 1 := by
        rcases eq_or_lt_of_le (abs_nonneg v) with hv0 | hv0
        · rw [← hv0, mul_zero]; exact zero_lt_one
        · calc t * |v| < (1 / (|v| + 1)) * |v| := mul_lt_mul_of_pos_right ht.2 hv0
            _ ≤ 1 := by rw [one_div, inv_mul_le_one₀ (by positivity)]; linarith
      have hx_mem : 2 + t • v ∈ Ioc (1 : ℝ) 3 := by
        rw [smul_eq_mul]
        have h_abs : |t * v| < 1 := by rw [abs_mul, abs_of_pos ht.1]; exact htv_lt
        exact ⟨by linarith [(abs_lt.1 h_abs).1], by linarith [(abs_lt.1 h_abs).2]⟩
      rw [hV_real_Ioc (2 + t • v) hx_mem, hV_real_Ioc 2 ⟨by norm_num, by norm_num⟩]
      simp only [smul_eq_mul, add_sub_cancel_left, sub_self, max_self, sub_zero]
      have hmax_mul : max 0 (t * v) = t * max 0 v := by
        rcases le_total 0 v with hv | hv
        · rw [max_eq_right (mul_nonneg ht.1.le hv), max_eq_right hv]
        · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos ht.1.le hv), max_eq_left hv, mul_zero]
      rw [hmax_mul, mul_div_cancel_left₀ _ ht.1.ne']
    have hle_clarke : ((max 0 v : ℝ) : EReal) ≤
        clarkeDirDeriv (valueFunctionReal W Γ (1 / 2) wE) 2 v := by
      rw [clarkeDirDeriv_def, ← hquot_lim.limsup_eq, Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ ha ↦
        (tendsto_const_nhds.prodMk tendsto_id :
          Tendsto (fun t : ℝ ↦ ((2 : ℝ), t)) (𝓝[>] (0 : ℝ))
            (𝓝 (2 : ℝ) ×ˢ 𝓝[>] (0 : ℝ))).eventually ha
    exact (EReal.coe_le_coe_iff.2 (le_max_right 0 v)).trans hle_clarke
  have hpart_zero : ∀ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2),
      partialClarkeSubdiffX w 2 yBar = {(0 : ℝ →L[ℝ] ℝ)} := fun yBar hyBar ↦ by
    rw [hclG2] at hyBar
    exact partialClarkeSubdiffX_boundaryEnvReward_eq_zero hyBar.1
  have hnot_sing : ¬ ∃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2),
      clarkeSubdiff (valueFunctionReal W Γ (1 / 2) wE) 2 ⊆ partialClarkeSubdiffX w 2 yBar := by
    rintro ⟨yBar, hyBar, hsub⟩
    have hmem := hsub hid_mem
    rw [hpart_zero yBar hyBar, mem_singleton_iff] at hmem
    have h10 := DFunLike.congr_fun hmem 1
    simp at h10
  have hnot_hull : ¬ (clarkeSubdiff (valueFunctionReal W Γ (1 / 2) wE) 2 ⊆
      weakStarClosure (convexHull ℝ
        (⋃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2), partialClarkeSubdiffX w 2 yBar))) := by
    intro hsub
    have hunion : (⋃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2),
        partialClarkeSubdiffX w 2 yBar) ⊆ {(0 : ℝ →L[ℝ] ℝ)} :=
      iUnion₂_subset fun yBar hyBar ↦ by rw [hpart_zero yBar hyBar]
    have hhull : convexHull ℝ
        (⋃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2), partialClarkeSubdiffX w 2 yBar) ⊆
        {(0 : ℝ →L[ℝ] ℝ)} :=
      convexHull_min hunion (convex_singleton 0)
    have hws : weakStarClosure (convexHull ℝ
        (⋃ yBar ∈ closure (policyCorr W Γ (1 / 2) wE 2), partialClarkeSubdiffX w 2 yBar)) ⊆
        {(0 : ℝ →L[ℝ] ℝ)} := by
      refine (weakStarClosure_mono hhull).trans_eq ?_
      rw [weakStarClosure_eq_closure_of_finiteDimensional, isClosed_singleton.closure_eq]
    have hmem := hws (hsub hid_mem)
    rw [mem_singleton_iff] at hmem
    have h10 := DFunLike.congr_fun hmem 1
    simp at h10
  refine ⟨⟨by norm_num, by norm_num⟩, fun z _ ↦ ?_, fun x hx ↦ ?_, hΓ_uhc, hΓ_lhc,
    hw_cont.continuousOn, locallyLipschitzOn_boundaryEnvReward,
    fun x hx ↦ hV_Ioc x ⟨hx.1, hx.2.le⟩ ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, hG_feas,
    hG2, fun y hy ↦ by rw [hG2] at hy; exact ⟨hy.1, by linarith [hy.2]⟩,
    hG_uhc2, fun yBar hyBar ↦ ?_, ?_, fun h1W ↦ by dsimp [W] at h1W; norm_num at h1W,
    not_isClarkeRegularAt_boundaryEnvReward_two_one, hnot_sing, hnot_hull⟩
  · dsimp [Γ]; split_ifs
    · exact ⟨fun _ hy ↦ by rw [mem_singleton_iff.1 hy, hclW]; constructor <;> norm_num,
        singleton_nonempty 1, isCompact_singleton⟩
    · exact ⟨fun _ hy ↦ by rw [hclW]; exact ⟨hy.1, by linarith [hy.2]⟩,
        ⟨1, by norm_num, by norm_num⟩, isCompact_Icc⟩
  · rw [hΓ_on_W x hx]; exact isCompact_Icc
  · rw [hclG2] at hyBar; exact isClarkeRegularAt_boundaryEnvReward_of_gt_one hyBar.2.1
  · rw [hclG2]; constructor <;> norm_num

end Thm3BoundaryCounterexample

/-! ### Section 3.1 RCK and CRRA Verification Identities -/

section Section31Identities

/-- Equivalence between the original Ramsey–Cass–Koopmans primitive problem in `(k_t, c_t, i_t)`
and reduced-form feasible capital trajectories `k ∈ feasiblePaths rckStateSet (rckCorr F) kBar`
with `F(k) = f(k) + (1 - d) * k` (`sagara2.tex` lines 270–291). -/
theorem rck_original_problem_equiv_reduced (f : ℝ → ℝ) (d : ℝ) {kBar : ℝ} (hkBar : 0 ≤ kBar)
    (k c i : ℕ → ℝ) :
    ((∀ t : ℕ, 0 ≤ k t ∧ 0 ≤ c t ∧ c t + i t = f (k t) ∧ k (t + 1) = (1 - d) * k t + i t) ∧
      k 0 = kBar) ↔
      (k ∈ feasiblePaths rckStateSet (rckCorr (rckProduction f d)) kBar ∧
        ∀ t : ℕ, c t = rckProduction f d (k t) - k (t + 1) ∧
          i t = k (t + 1) - (1 - d) * k t) := by
  rw [mem_feasiblePaths_rck_iff hkBar]
  refine ⟨fun ⟨h, hk0⟩ ↦ ⟨⟨hk0, fun t ↦ ⟨(h (t + 1)).1, ?_⟩⟩, fun t ↦ ?_⟩,
    fun ⟨⟨hk0, hstep⟩, hci⟩ ↦ ⟨fun t ↦ ?_, hk0⟩⟩
  · obtain ⟨_, hc, hci_eq, hk_next⟩ := h t; rw [rckProduction_apply]; linarith
  · obtain ⟨_, _, hci_eq, hk_next⟩ :=
    h t; rw [rckProduction_apply]; exact ⟨by linarith, by linarith⟩
  · obtain ⟨hc_eq, hi_eq⟩ := hci t
    have hk_t : 0 ≤ k t := by
      cases t with | zero => rw [hk0]; exact hkBar | succ n => exact (hstep n).1
    have hF_le : k (t + 1) ≤ f (k t) + (1 - d) * k t := by
      simpa [rckProduction_apply] using (hstep t).2
    rw [rckProduction_apply] at hc_eq; exact ⟨hk_t, by linarith, by linarith, by linarith⟩

/-- Uniqueness of the CRRA utility function `crraUtility θ` as the `C²` solution to the relative
risk aversion ODE `-(c * u''(c)) / u'(c) = θ` on `(0, ∞)` normalized by `u'(1) = 1` and `u(1) = 0`
(`sagara2.tex` line 300). -/
theorem crraUtility_rra_ode_unique (θ : ℝ) {u : ℝ → ℝ}
    (hu_c2 : ContDiffOn ℝ 2 u (Set.Ioi 0)) (hu'_ne : ∀ x > 0, deriv u x ≠ 0)
    (hode : ∀ x > 0, -(x * deriv (deriv u) x) / deriv u x = θ)
    (hu'_one : deriv u 1 = 1) (hu_one : u 1 = 0) :
    ∀ x > 0, u x = crraUtility θ x := by
  have hu'_c1 : ContDiffOn ℝ 1 (deriv u) (Set.Ioi 0) :=
    hu_c2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hu_diff : ∀ x > 0, HasDerivAt u (deriv u x) x := fun x hx ↦
    (((hu_c2.differentiableOn (by decide)) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hu'_diff : ∀ x > 0, HasDerivAt (deriv u) (deriv (deriv u) x) x := fun x hx ↦
    (((hu'_c1.differentiableOn (by decide)) x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hconst_Ioi : ∀ {f : ℝ → ℝ}, (∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt f 0 x) →
      ∀ x > 0, f x = f 1 := fun hf x hx ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0 : ℝ)).isPreconnected
      (fun z hz ↦ (hf z hz).differentiableAt.differentiableWithinAt)
      (fun z hz ↦ (hf z hz).deriv) hx (zero_lt_one : (1 : ℝ) ∈ Set.Ioi 0)
  let g : ℝ → ℝ := fun x ↦ x ^ θ * deriv u x
  have hg_deriv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 x := fun x hx ↦ by
    have hmul := (Real.hasDerivAt_rpow_const (p := θ) (.inl hx.ne')).mul (hu'_diff x hx)
    have hode_mul : x * deriv (deriv u) x = -θ * deriv u x := by
      have h1 := hode x hx; rw [div_eq_iff (hu'_ne x hx)] at h1; linarith
    have hpow_split : x ^ θ = x ^ (θ - 1) * x := by
      conv_lhs => rw [show θ = (θ - 1) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
    have hzero : θ * x ^ (θ - 1) * deriv u x + x ^ θ * deriv (deriv u) x = 0 := by
      calc θ * x ^ (θ - 1) * deriv u x + x ^ θ * deriv (deriv u) x
          = θ * x ^ (θ - 1) * deriv u x + x ^ (θ - 1) * (x * deriv (deriv u) x) := by
            rw [hpow_split]; ring
        _ = 0 := by rw [hode_mul]; ring
    rwa [hzero] at hmul
  have hu'_eq : ∀ x > 0, deriv u x = x ^ (-θ) := fun x hx ↦ by
    have hgx := hconst_Ioi hg_deriv x hx; dsimp [g] at hgx
    rw [Real.one_rpow, hu'_one, mul_one] at hgx; rw [Real.rpow_neg hx.le]
    exact eq_inv_of_mul_eq_one_right hgx
  intro x hx
  have hconst := hconst_Ioi (f := fun t ↦ u t - crraUtility θ t) (fun z hz ↦ by
    have h1 := (hu_diff z hz).sub (hasDerivAt_crraUtility θ hz)
    rw [hu'_eq z hz, sub_self] at h1; exact h1) x hx
  rw [hu_one, crraUtility_one_val, sub_self, sub_eq_zero] at hconst; exact hconst

end Section31Identities

/-! ### Intended-Domain Envelope Witnesses -/

section IntendedDomainWitnesses

/-- Non-degenerate intended-domain witness theorem instantiating:
1. `mordukhovich_sagara_envelope_hull` on `w₁ (x, y) = sin x * sin y`, `Γ x = [-1, 1]`, `δ = 1 / 2`,
   `xBar = 0` (`G₁(0) = {-1, 1}`).
2. `mordukhovich_sagara_envelope_singleton` on `w₂ (x, y) = -((y - x) ^ 2) / (1 + (y - x) ^ 2)`,
   `Γ x = [-1, 1]`, `δ = 1 / 2`, `xBar = 0` (`G₂(0) = {0}` and `V̄₂(x) = 0` on `[-1, 1]`).
3. `hadamardDeriv_mem_partialClarkeSubdiffX` on `w₃ (x, y) = x * y`, `Γ x = [-1, 1]`,
   `W = Set.univ`, `W' = Ioo 0 2`, `δ = 1 / 2`, `xBar = 1`, `y = 1`
   (`V̄₃(x) = |x| + 1`, `G₃(1) = {1}`). -/
theorem mordukhovich_sagara_and_hadamard_envelope_witness :
    (let Γ₁ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
     let w₁ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 * Real.sin p.2
     let w₁E : ℝ × ℝ → EReal := fun p ↦ (w₁ p : EReal)
     IsLocallyLipschitzAt (valueFunctionReal Set.univ Γ₁ (1 / 2) w₁E) 0 ∧
       (∀ v : ℝ, ∃ yBar ∈ policyCorr Set.univ Γ₁ (1 / 2) w₁E 0,
         clarkeDirDeriv (valueFunctionReal Set.univ Γ₁ (1 / 2) w₁E) 0 v ≤
           partialClarkeDirDerivX w₁ 0 yBar v) ∧
       clarkeSubdiff (valueFunctionReal Set.univ Γ₁ (1 / 2) w₁E) 0 ⊆
         weakStarClosure (convexHull ℝ
           (⋃ yBar ∈ policyCorr Set.univ Γ₁ (1 / 2) w₁E 0,
             partialClarkeSubdiffX w₁ 0 yBar)) ∧
       policyCorr Set.univ Γ₁ (1 / 2) w₁E 0 = {(-1 : ℝ), 1}) ∧
    (let Γ₂ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
     let w₂ : ℝ × ℝ → ℝ := fun p ↦ -((p.2 - p.1) ^ 2) / (1 + (p.2 - p.1) ^ 2)
     let w₂E : ℝ × ℝ → EReal := fun p ↦ (w₂ p : EReal)
     IsLocallyLipschitzAt (valueFunctionReal Set.univ Γ₂ (1 / 2) w₂E) 0 ∧
       clarkeSubdiff (valueFunctionReal Set.univ Γ₂ (1 / 2) w₂E) 0 ⊆
         partialClarkeSubdiffX w₂ 0 0 ∧
       policyCorr Set.univ Γ₂ (1 / 2) w₂E 0 = {(0 : ℝ)}) ∧
    (let Γ₃ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
     let w₃ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
     let w₃E : ℝ × ℝ → EReal := fun p ↦ (w₃ p : EReal)
     ContinuousLinearMap.id ℝ ℝ ∈ partialClarkeSubdiffX w₃ 1 1 ∧
       HasHadamardDerivAt (valueFunctionReal Set.univ Γ₃ (1 / 2) w₃E)
         (ContinuousLinearMap.id ℝ ℝ) 1 ∧
       policyCorr Set.univ Γ₃ (1 / 2) w₃E 1 = {(1 : ℝ)}) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    let Γ₁ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
    let w₁ : ℝ × ℝ → ℝ := fun p ↦ Real.sin p.1 * Real.sin p.2
    let w₁E : ℝ × ℝ → EReal := fun p ↦ (w₁ p : EReal)
    obtain ⟨hΓ_nc, hΓ_uhc, hΓ_lhc, hw_cont, hw_bdd, hw_lip_reg, _, hG0, _, _, hG_feas, _⟩ :=
      thm2_thm3_multi_policy_counterexample
    obtain ⟨hV_lip, hdir, hsub⟩ := mordukhovich_sagara_envelope_hull
      (Γ := Γ₁) (δ := 1 / 2) (M := 1) (w := w₁) (W' := Set.univ) (xBar := 0)
      (fun x ↦ (hΓ_nc x).1) (fun x ↦ (hΓ_nc x).2) hΓ_uhc hΓ_lhc (by norm_num) (by norm_num)
      hw_cont hw_bdd isOpen_univ (mem_univ 0)
      (fun x _ x' _ ↦ ⟨(hG_feas x x').1, (hG_feas x x').2.2⟩)
      (fun y _ ↦ (hw_lip_reg (0, y)).1) (fun y _ ↦ (hw_lip_reg (0, y)).2)
    exact ⟨hV_lip, hdir, hsub, hG0⟩
  · dsimp only
    let Γ₂ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
    let w₂ : ℝ × ℝ → ℝ := fun p ↦ -((p.2 - p.1) ^ 2) / (1 + (p.2 - p.1) ^ 2)
    let w₂E : ℝ × ℝ → EReal := fun p ↦ (w₂ p : EReal)
    have hΓ_ne : ∀ x, (Γ₂ x).Nonempty := fun _ ↦ ⟨0, by norm_num, by norm_num⟩
    have hΓ_cpt : ∀ x, IsCompact (Γ₂ x) := fun _ ↦ isCompact_Icc
    have hΓ_uhc : UpperHemicontinuousOn Γ₂ Set.univ :=
      upperHemicontinuousOn_iff_forall_isOpen.2 fun _ _ _ _ h ↦ Eventually.of_forall fun _ ↦ h
    have hΓ_lhc : LowerHemicontinuousOn Γ₂ Set.univ :=
      lowerHemicontinuousOn_iff.2 fun _ _ ↦ lowerHemicontinuousWithinAt_iff.2
        fun _ _ h ↦ Eventually.of_forall fun _ ↦ h
    have hw_c1 : ContDiff ℝ 1 w₂ := by
      have hden : ∀ p : ℝ × ℝ, 1 + (p.2 - p.1) ^ 2 ≠ 0 := fun p ↦ by positivity
      have hdiff : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ p.2 - p.1) := contDiff_snd.sub contDiff_fst
      exact (hdiff.pow 2).neg.div (contDiff_const.add (hdiff.pow 2)) hden
    have hw_cont : Continuous w₂ := hw_c1.continuous
    have hw_nonpos : ∀ p : ℝ × ℝ, w₂ p ≤ 0 := fun p ↦ by
      dsimp [w₂]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    have hw_bdd : ∀ p : ℝ × ℝ, |w₂ p| ≤ 1 := fun p ↦ by
      rw [abs_of_nonpos (hw_nonpos p)]
      dsimp [w₂]
      rw [neg_div, neg_neg, div_le_one (by positivity)]
      linarith [sq_nonneg (p.2 - p.1)]
    have hw_zero_iff : ∀ p : ℝ × ℝ, w₂ p = 0 ↔ p.1 = p.2 := fun p ↦ by
      dsimp [w₂]
      have hden : 1 + (p.2 - p.1) ^ 2 ≠ 0 := by positivity
      rw [div_eq_zero_iff, neg_eq_zero, sq_eq_zero_iff, sub_eq_zero, or_iff_left hden]
      exact eq_comm
    have hV_Icc : ∀ x ∈ Icc (-1 : ℝ) 1, valueFunction Set.univ Γ₂ (1 / 2) w₂E x = (0 : EReal) :=
      fun x hx ↦ le_antisymm (by
        simpa using valueFunction_le_of_le_const (W := Set.univ) (Γ := Γ₂) (δ := 1 / 2) (M := 0)
          (w := w₂E) (by norm_num) (by norm_num) x
          fun p _ ↦ EReal.coe_le_coe_iff.2 (hw_nonpos p)) (by
        let π : ℕ → ℝ := fun _ ↦ x
        have hπ_feas : π ∈ feasiblePaths Set.univ Γ₂ x :=
          ⟨rfl, fun _ ↦ subset_closure (mem_univ _), fun _ ↦ hx⟩
        have hut : discountedUtility (1 / 2) w₂E π = (0 : EReal) := by
          have hsum : HasSum (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w₂ (π t, π (t + 1))) 0 := by
            have hz : ∀ t : ℕ, (1 / 2 : ℝ) ^ t * w₂ (π t, π (t + 1)) = 0 := fun t ↦ by
              rw [show w₂ (π t, π (t + 1)) = 0 from (hw_zero_iff _).2 rfl, mul_zero]
            simp_rw [hz]; exact hasSum_zero
          rw [discountedUtility_coe_eq_tsum hsum.summable, hsum.tsum_eq, EReal.coe_zero]
        exact hut ▸ discountedUtility_le_valueFunction hπ_feas)
    have hG_eq_sing : ∀ x ∈ Icc (-1 : ℝ) 1, policyCorr Set.univ Γ₂ (1 / 2) w₂E x = {x} :=
      fun x hx ↦ by
        ext y
        rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (subset_closure (mem_univ x))
          (fun _ _ ↦ EReal.coe_ne_top _), hV_Icc x hx, mem_singleton_iff]
        refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
        · have hyV : valueFunction Set.univ Γ₂ (1 / 2) w₂E y = (0 : EReal) := hV_Icc y hy
          rw [hyV, mul_zero, add_zero] at heq
          have hw0 : w₂ (x, y) = 0 :=
            EReal.coe_eq_coe_iff.1 (by simpa [w₂E, EReal.coe_zero] using heq.symm)
          exact ((hw_zero_iff (x, y)).1 hw0).symm
        · intro hyx
          rw [hyx]
          refine ⟨hx, ?_⟩
          rw [hV_Icc x hx]
          simp [w₂E, (hw_zero_iff (x, x)).2 rfl]
    have hG_feas : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ x' ∈ Ioo (-1 : ℝ) 1,
        (policyCorr Set.univ Γ₂ (1 / 2) w₂E x).Nonempty ∧
          policyCorr Set.univ Γ₂ (1 / 2) w₂E x ⊆ Γ₂ x' := fun x hx x' _ ↦ by
      have hx_icc : x ∈ Icc (-1 : ℝ) 1 := ⟨hx.1.le, hx.2.le⟩
      rw [hG_eq_sing x hx_icc]
      exact ⟨singleton_nonempty x, singleton_subset_iff.2 hx_icc⟩
    have hw_lip : ∀ y ∈ policyCorr Set.univ Γ₂ (1 / 2) w₂E 0, IsLocallyLipschitzAt w₂ (0, y) :=
      fun y _ ↦ locallyLipschitz_iff_forall_isLocallyLipschitzAt.1 hw_c1.locallyLipschitz (0, y)
    have hreg : ∀ y ∈ policyCorr Set.univ Γ₂ (1 / 2) w₂E 0, IsClarkeRegularAt w₂ (0, y) :=
      fun y _ ↦ (hasStrongDerivAt_of_hasStrictFDerivAt
        (hw_c1.hasStrictFDerivAt (x := (0, y)) one_ne_zero)).isClarkeRegularAt
    have hG0 : policyCorr Set.univ Γ₂ (1 / 2) w₂E 0 = {(0 : ℝ)} :=
      hG_eq_sing 0 ⟨by norm_num, by norm_num⟩
    obtain ⟨hV_lip, hsub⟩ := mordukhovich_sagara_envelope_singleton
      (Γ := Γ₂) (δ := 1 / 2) (M := 1) (w := w₂) (W' := Ioo (-1 : ℝ) 1) (xBar := 0) (yBar := 0)
      hΓ_ne hΓ_cpt hΓ_uhc hΓ_lhc (by norm_num) (by norm_num) hw_cont hw_bdd isOpen_Ioo
      ⟨by norm_num, by norm_num⟩ hG_feas hw_lip hreg hG0
    exact ⟨hV_lip, hsub, hG0⟩
  · dsimp only
    let Γ₃ : ℝ → Set ℝ := fun _ ↦ Icc (-1 : ℝ) 1
    let w₃ : ℝ × ℝ → ℝ := fun p ↦ p.1 * p.2
    let w₃E : ℝ × ℝ → EReal := fun p ↦ (w₃ p : EReal)
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 : ℝ)) 1 := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (1 / 2 : ℝ)
      norm_num at h
      refine h.congr_fun fun n ↦ ?_
      rw [pow_succ']; ring
    have hsum_path : ∀ π : ℕ → ℝ, (∀ t, π (t + 1) ∈ Icc (-1 : ℝ) 1) →
        Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t * w₃ (π t, π (t + 1))) := fun π hπ ↦ by
      let M : ℝ := max |π 0| 1
      have hgeom_half : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) :=
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
      refine Summable.of_norm_bounded (hgeom_half.mul_left M) fun t ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg (by norm_num) t), mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by norm_num) t)
      have hwt : |w₃ (π t, π (t + 1))| ≤ M := by
        dsimp [w₃]; rw [abs_mul]
        cases t with
        | zero =>
          have h1 : |π 1| ≤ 1 := abs_le.2 (hπ 0)
          calc |π 0| * |π 1| ≤ |π 0| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
            _ = |π 0| := mul_one _
            _ ≤ M := le_max_left _ _
        | succ k =>
          have h1 : |π (k + 1)| ≤ 1 := abs_le.2 (hπ k)
          have h2 : |π (k + 2)| ≤ 1 := abs_le.2 (hπ (k + 1))
          calc |π (k + 1)| * |π (k + 2)| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
            _ ≤ M := le_max_right _ _
      exact hwt
    have hV_formula : ∀ x : ℝ, valueFunction Set.univ Γ₃ (1 / 2) w₃E x = ((|x| + 1 : ℝ) : EReal) :=
      fun x ↦ le_antisymm (by
        rw [valueFunction_def]; refine iSup₂_le fun π hπ ↦ ?_
        have hsum := hsum_path π fun t ↦ hπ.2.2 t
        rw [discountedUtility_coe_eq_tsum hsum, EReal.coe_le_coe_iff]
        let g : ℕ → ℝ := fun t ↦ if t = 0 then |x| else (1 / 2 : ℝ) ^ t * 1
        have hgeom_half : Summable (fun t : ℕ ↦ (1 / 2 : ℝ) ^ t) :=
          (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).summable
        have hg_sum : Summable g := (summable_nat_add_iff 1).1 <| by
          simpa [g] using (summable_nat_add_iff 1).2 (hgeom_half.mul_right (1 : ℝ))
        have hg_tsum : ∑' t, g t = |x| + 1 := by
          have htail : ∑' n : ℕ, g (n + 1) = 1 := by
            have heq : (fun n : ℕ ↦ g (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 : ℝ) :=
              funext fun n ↦ by simp [g]
            rw [heq, hgeom.tsum_eq]
          rw [hg_sum.tsum_eq_zero_add, htail]
          simp [g]
        rw [← hg_tsum]; refine hsum.tsum_le_tsum (fun t ↦ ?_) hg_sum
        cases t with
        | zero =>
          simp only [pow_zero, one_mul, g, ↓reduceIte, w₃, hπ.1]
          calc x * π 1 ≤ |x * π 1| := le_abs_self _
            _ = |x| * |π 1| := abs_mul _ _
            _ ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_le.2 (hπ.2.2 0)) (abs_nonneg _)
            _ = |x| := mul_one _
        | succ k =>
          simp only [g, Nat.succ_ne_zero, ↓reduceIte, w₃]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) (k + 1))
          have h1 : |π (k + 1)| ≤ 1 := abs_le.2 (hπ.2.2 k)
          have h2 : |π (k + 2)| ≤ 1 := abs_le.2 (hπ.2.2 (k + 1))
          calc π (k + 1) * π (k + 2) ≤ |π (k + 1) * π (k + 2)| := le_abs_self _
            _ = |π (k + 1)| * |π (k + 2)| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1) (by
        let s : ℝ := if 0 ≤ x then 1 else -1
        let π : ℕ → ℝ := fun t ↦ if t = 0 then x else s
        have hπ_feas : π ∈ feasiblePaths Set.univ Γ₃ x :=
          ⟨rfl, fun _ ↦ subset_closure (mem_univ _), fun t ↦ by
            dsimp [π, Γ₃, s]; split_ifs <;> constructor <;> norm_num⟩
        have hsum := hsum_path π fun t ↦ hπ_feas.2.2 t
        have htsum_eq : ∑' t, (1 / 2 : ℝ) ^ t * w₃ (π t, π (t + 1)) = |x| + 1 := by
          rw [hsum.tsum_eq_zero_add]
          have h0 : (1 / 2 : ℝ) ^ 0 * w₃ (π 0, π 1) = |x| := by
            simp only [pow_zero, one_mul, π, ↓reduceIte, one_ne_zero, w₃, s]
            split_ifs with hnn
            · rw [mul_one, abs_of_nonneg hnn]
            · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hnn)]
          have htail : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * w₃ (π (n + 1), π (n + 2)) = 1 := by
            have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * w₃ (π (n + 1), π (n + 2))) =
                fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * (1 : ℝ) := funext fun n ↦ by
              dsimp [π, w₃, s]; split_ifs <;> norm_num
            rw [heq, hgeom.tsum_eq]
          rw [h0, htail]
        rw [← htsum_eq, ← discountedUtility_coe_eq_tsum hsum]
        exact discountedUtility_le_valueFunction hπ_feas)
    have hV_real : ∀ x : ℝ, valueFunctionReal Set.univ Γ₃ (1 / 2) w₃E x = |x| + 1 := fun x ↦ by
      rw [valueFunctionReal_def, hV_formula x, EReal.toReal_coe]
    have hG1 : policyCorr Set.univ Γ₃ (1 / 2) w₃E 1 = {(1 : ℝ)} := by
      ext y
      rw [mem_policyCorr_iff_eq_bellmanObj (by norm_num) (subset_closure (mem_univ 1))
        (fun _ _ ↦ EReal.coe_ne_top _), hV_formula 1, hV_formula y, mem_singleton_iff]
      simp only [abs_one, one_add_one_eq_two, w₃E, w₃, one_mul, Γ₃, mem_Icc]
      refine ⟨fun ⟨hy, heq⟩ ↦ ?_, ?_⟩
      · have heqR : (2 : ℝ) = y + (1 / 2) * (|y| + 1) := by
          norm_cast at heq
        linarith [abs_le.2 hy]
      · rintro rfl
        refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        norm_cast
        norm_num
    have hG_feas : ∀ x ∈ Ioo (0 : ℝ) 2, policyCorr Set.univ Γ₃ (1 / 2) w₃E 1 ⊆ Γ₃ x :=
      fun _ _ y hy ↦ by
        rw [hG1, mem_singleton_iff] at hy
        rw [hy]
        dsimp [Γ₃]; constructor <;> norm_num
    have hV_had : HasHadamardDerivAt (valueFunctionReal Set.univ Γ₃ (1 / 2) w₃E)
        (ContinuousLinearMap.id ℝ ℝ) 1 := by
      have hcongr : valueFunctionReal Set.univ Γ₃ (1 / 2) w₃E =ᶠ[𝓝 (1 : ℝ)] fun x ↦ x + 1 := by
        filter_upwards [Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1)] with x hx
        rw [hV_real x, abs_of_pos hx]
      have hderiv : HasFDerivAt (fun x : ℝ ↦ x + 1) (ContinuousLinearMap.id ℝ ℝ) 1 := by
        have hd := ((hasDerivAt_id (1 : ℝ)).add_const (1 : ℝ)).hasFDerivAt
        have hfun : (fun x : ℝ ↦ id x + 1) = fun x : ℝ ↦ x + 1 := rfl
        have hmap : ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ) = ContinuousLinearMap.id ℝ ℝ := by
          ext; simp
        rwa [hfun, hmap] at hd
      exact hasHadamardDerivAt_of_hasFDerivAt (hderiv.congr_of_eventuallyEq hcongr)
    have hmem_sub := hadamardDeriv_mem_partialClarkeSubdiffX
      (W := Set.univ) (W' := Ioo (0 : ℝ) 2) (Γ := Γ₃) (δ := 1 / 2) (w := w₃E)
      (xBar := 1) (y := 1) (p := ContinuousLinearMap.id ℝ ℝ)
      (by norm_num) (fun _ _ ↦ EReal.coe_ne_top _)
      (fun x _ ↦ hV_formula x ▸ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩)
      (subset_univ _) isOpen_Ioo ⟨by norm_num, by norm_num⟩ hG_feas
      (by rw [hG1]; exact mem_singleton 1)
      (Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩) hV_had
    have htoReal : (fun q : ℝ × ℝ ↦ (w₃E q).toReal) = w₃ := by ext q; simp [w₃E]
    rw [htoReal] at hmem_sub
    exact ⟨hmem_sub, hV_had, hG1⟩

end IntendedDomainWitnesses

end DynamicProgramming

end

end Papers.arxiv_2509_17103
