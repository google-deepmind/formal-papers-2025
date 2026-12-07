module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William De Deyn, Michael Herty, Giovanni
   Samaey, "Mean-Field Model for Two-Layer Neural Networks Trained with Consensus-Based
   Optimization", arXiv:2511.21466 (v3), https://arxiv.org/abs/2511.21466. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.FourierTransform
public import Papers.arxiv_2511_21466.BarronFourierSynthesis

import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Fourier Upper Bound on the Barron Norm

This module establishes the Fourier upper bound on the Barron norm over $[0, 1]^d$ from Section 2
of De Deyn, Herty, and Samaey, *Mean-Field Model for Two-Layer Neural Networks Trained with
Consensus-Based Optimization* (`arXiv:2511.21466v3`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. `barronNormOn_le_of_fourierSynth`: constructive upper bound
   $\|g\|_{\mathcal{B}} \le 2 \int_{\mathbb{R}^d} \|\omega\|_1^2 |G(\omega)| \, d\omega +
   2 \|\nabla g(0)\|_1 + 2 |g(0)|$ for radian Fourier synthesis extensions `fourierSynth G`.
2. `barronNormOn_le_sInf_fourierSynth`: infimum form over all admissible Fourier extensions `G`.
3. `barronNormOn_le_fourier`: corollary for Mathlib's unitary Fourier transform `𝓕` with exact
   $8\pi^2$ frequency-conversion constant.

## Main declarations

* `barronNormOn_le_of_fourierSynth`, `barronNormOn_le_sInf_fourierSynth`, `barronNormOn_le_fourier`.

## Source correspondence

* `main.tex`:
  * Section 2, Fourier bound (unnumbered display after `\eqref{intro:barron_norm}`):
    `barronNormOn_le_of_fourierSynth`, `barronNormOn_le_sInf_fourierSynth`,
    `barronNormOn_le_fourier`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal FourierTransform NNReal RealInnerProductSpace

namespace Papers.arxiv_2511_21466

/-! ### Fourier Representation Upper Bounds on $[0, 1]^d$ -/

section FourierBound

/-- **Fourier upper bound on the Barron norm over $[0, 1]^d$**: if $g$ is differentiable at $0$
and agrees on $[0, 1]^d$ with the radian Fourier synthesis `fourierSynth G` of an integrable $G$
with finite second $\ell^1$-moment $\int \|\omega\|_1^2 |G(\omega)| \, d\omega < \infty$, then
$g \in \mathcal{B}([0, 1]^d)$ and
$\|g\|_{\mathcal{B}} \le 2 \int_{\mathbb{R}^d} \|\omega\|_1^2 |G(\omega)| \, d\omega +
2 \|\nabla g(0)\|_1 + 2 |g(0)|$. -/
theorem barronNormOn_le_of_fourierSynth {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    {G : EuclideanSpace ℝ (Fin d) → ℂ} (hg0 : DifferentiableAt ℝ g 0)
    (hrep : Set.EqOn g (fourierSynth G) (unitCube d)) (hG0 : Integrable G)
    (hG2 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖)) :
    MemBarronOn (unitCube d) g ∧
      barronNormOn (unitCube d) g ≤
        2 * (∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) +
          2 * (∑ j : Fin d, |(gradient g 0).ofLp j|) + 2 * |g 0| := by
  let pP : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ ∑ j : Fin d, max (ω.ofLp j) 0
  let nP : EuclideanSpace ℝ (Fin d) → ℝ := fun ω ↦ ∑ j : Fin d, max (-ω.ofLp j) 0
  have hpP_cont : Continuous pP := continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).max continuous_const
  have hnP_cont : Continuous nP := continuous_finsetSum Finset.univ fun j _ ↦
    ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).neg.max continuous_const
  have hpP_nn : ∀ ω, 0 ≤ pP ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hnP_nn : ∀ ω, 0 ≤ nP ω := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
  have hpn_add : ∀ ω, pP ω + nP ω = fourierL1 ω := fun ω ↦ by
    rw [fourierL1_def]
    simp only [pP, nP, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases le_total 0 (ω.ofLp j) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h, zero_add]
  have hinner_bd : ∀ ω, ∀ x ∈ unitCube d, -nP ω ≤ ⟪ω, x⟫ ∧ ⟪ω, x⟫ ≤ pP ω := fun ω x hx ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct, pP, nP]
    rw [← Finset.sum_neg_distrib]
    constructor <;> refine Finset.sum_le_sum fun j _ ↦ ?_
    · rcases le_total 0 (ω.ofLp j) with h | h
      · rw [max_eq_right (by linarith), neg_zero]; exact mul_nonneg (hx j).1 h
      · rw [max_eq_left (by linarith), neg_neg]; nlinarith [(hx j).1, (hx j).2]
    · rcases le_total 0 (ω.ofLp j) with h | h
      · rw [max_eq_left h]; nlinarith [(hx j).1, (hx j).2]
      · rw [max_eq_right h]; exact mul_nonpos_of_nonneg_of_nonpos (hx j).1 h
  have hG1 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ ‖ω‖ * ‖G ω‖) := by
    refine (hG0.norm.add hG2).mono'
      (continuous_norm.aestronglyMeasurable.mul hG0.aestronglyMeasurable.norm)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hle : ‖ω‖ ≤ 1 + fourierL1 ω ^ 2 := by
      nlinarith [norm_le_fourierL1 ω, sq_nonneg (fourierL1 ω - 1 / 2)]
    refine (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans_eq ?_
    simp only [Pi.add_apply]
    rw [fourierL1_def]
    ring
  have hgrad_f := hasGradientAt_fourierSynth hG0 hG1 0
  have hgrad_eq : gradient g 0 = gradient (fourierSynth G) 0 :=
    gradient_eq_of_eqOn_unitCube hg0 hgrad_f.differentiableAt hrep
  have hgrad_inner : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪gradient g 0, x⟫ = ∫ ω, (Complex.I * (⟪ω, x⟫ : ℂ) * G ω).re := fun x ↦ by
    rw [hgrad_eq, hgrad_f.gradient]
    have hvec_int : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
        (Complex.I * Complex.exp (Complex.I * (⟪ω, (0 : EuclideanSpace ℝ (Fin d))⟫ : ℂ)) *
          G ω).re • ω) := by
      refine hG1.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
        exact (Complex.continuous_re.comp (continuous_const.mul continuous_snd)).smul
          continuous_fst |>.comp_aestronglyMeasurable
          (aestronglyMeasurable_id.prodMk hG0.aestronglyMeasurable)
      · rw [norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (norm_nonneg ω)).trans ?_
        simp [mul_comm]
    have hcomm := (innerSL ℝ x).integral_comp_comm hvec_int
    rw [real_inner_comm, ← innerSL_apply_apply (𝕜 := ℝ) x, ← hcomm]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [innerSL_apply_apply, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, inner_smul_right, real_inner_comm x ω]
    rw [show Complex.I * (⟪x, ω⟫ : ℂ) * G ω = (⟪x, ω⟫ : ℂ) * (Complex.I * G ω) by ring,
      Complex.re_ofReal_mul, mul_comm]
  have hG2' : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ fourierL1 ω ^ 2 * ‖G ω‖) := by
    simpa only [fourierL1_def] using hG2
  obtain ⟨hrp_mem, hrp_le, hfp_int, hp_int⟩ := barronNormOn_fourier_branch hG0 hG2' 1 (by norm_num)
    hpP_cont hpP_nn (fun ω ↦ by linarith [hpn_add ω, hnP_nn ω])
  obtain ⟨hrm_mem, hrm_le, hfm_int, hm_int⟩ :=
    barronNormOn_fourier_branch hG0 hG2' (-1) (by norm_num)
      hnP_cont hnP_nn (fun ω ↦ by linarith [hpn_add ω, hpP_nn ω])
  let ν : Measure (EuclideanSpace ℝ (Fin d) × ℝ) := volume.prod (volume.restrict (Icc (0 : ℝ) 1))
  let rp : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∫ y, fourierPhi G 1 pP y * Real.relu (⟪fourierW 1 y, x⟫ + fourierB y) ∂ν
  let rm : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∫ y, fourierPhi G (-1) nP y * Real.relu (⟪fourierW (-1) y, x⟫ + fourierB y) ∂ν
  have hrem_eq : ∀ x ∈ unitCube d, rp x + rm x = g x - g 0 - ⟪gradient g 0, x⟫ := fun x hx ↦ by
    have h1 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
        (Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re) :=
      Complex.reCLM.integrable_comp (integrable_fourierSynth_integrand hG0 x)
    have h2 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ (G ω).re) :=
      Complex.reCLM.integrable_comp hG0
    have h3 : Integrable
        (fun ω : EuclideanSpace ℝ (Fin d) ↦ (Complex.I * (⟪ω, x⟫ : ℂ) * G ω).re) := by
      refine (hG1.const_mul ‖x‖).mono' (Complex.continuous_re.comp_aestronglyMeasurable
        ((continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const))).aestronglyMeasurable.mul
          hG0.aestronglyMeasurable)) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_real_inner_le_norm ω x, norm_nonneg (G ω)]
    calc rp x + rm x
        = ∫ ω, ((∫ t in Icc (0 : ℝ) 1,
            fourierPhi G 1 pP (ω, t) * Real.relu (⟪fourierW 1 (ω, t), x⟫ + fourierB (ω, t))) +
          (∫ t in Icc (0 : ℝ) 1,
            fourierPhi G (-1) nP (ω, t) *
              Real.relu (⟪fourierW (-1) (ω, t), x⟫ + fourierB (ω, t)))) := by
          rw [show rp x = _ from integral_prod _ (hfp_int x hx),
            show rm x = _ from integral_prod _ (hfm_int x hx),
            ← integral_add (hfp_int x hx).integral_prod_left (hfm_int x hx).integral_prod_left]
      _ = ∫ ω, ((Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re - (G ω).re -
            (Complex.I * (⟪ω, x⟫ : ℂ) * G ω).re) := by
          refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
          by_cases h0 : fourierL1 ω = 0
          · have hω0 : ω = 0 := by
              ext j; exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
                (fun _ _ ↦ abs_nonneg _)).mp (by rwa [fourierL1_def] at h0) j (Finset.mem_univ j))
            have hfl0 : fourierL1 (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
              rw [fourierL1_def]; simp
            simp only [fourierPhi_def, fourierW_def, fourierB_def, hω0, hfl0, ↓reduceIte,
              inner_zero_left, Real.relu_zero, mul_zero, MeasureTheory.integral_zero, add_zero,
              Complex.ofReal_zero, Complex.exp_zero, one_mul, sub_self, zero_mul, Complex.zero_re]
          · have hpos : 0 < fourierL1 ω := by
              rw [fourierL1_def] at h0 ⊢
              exact lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm h0)
            have hbd := hinner_bd ω x hx
            have ht := relu_taylor_exp_re (fourierL1 ω) (G ω) (z := ⟪ω, x⟫ / fourierL1 ω)
              (u_p := pP ω / fourierL1 ω) (u_m := nP ω / fourierL1 ω)
              ((div_le_one hpos).mpr (by linarith [hpn_add ω, hnP_nn ω]))
              ((div_le_one hpos).mpr (by linarith [hpn_add ω, hpP_nn ω]))
              (by rw [← neg_div]; exact div_le_div_of_nonneg_right hbd.1 hpos.le)
              (div_le_div_of_nonneg_right hbd.2 hpos.le)
            have haz : fourierL1 ω * (⟪ω, x⟫ / fourierL1 ω) = ⟪ω, x⟫ := mul_div_cancel₀ _ h0
            simp only [fourierPhi_def, fourierW_def, fourierB_def, h0, ↓reduceIte, one_smul,
              one_mul, neg_one_smul, neg_one_mul, real_inner_smul_left, inner_neg_left,
              ← div_eq_inv_mul, ← sub_eq_add_neg]
            rw [ht, haz]; simp only [sub_mul, one_mul, Complex.sub_re]
      _ = g x - g 0 - ⟪gradient g 0, x⟫ := by
          have h12 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
              (Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω).re - (G ω).re) := h1.sub h2
          rw [integral_sub h12 h3, integral_sub h1 h2,
            ← fourierSynth_eq_integral_re hG0 x, ← hrep hx,
            ← hgrad_inner x, hrep (zero_mem_unitCube d), fourierSynth_eq_integral_re hG0 0]
          simp
  let g0 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ g 0 * Real.relu (⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫ + 1)
  let g1 : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ ∑ j : Fin d, (gradient g 0).ofLp j * Real.relu (⟪EuclideanSpace.single j 1, x⟫ + 0)
  have hg_split : Set.EqOn g (g0 + g1 + (rp + rm)) (unitCube d) := fun x hx ↦ by
    simp only [Pi.add_apply, g0, g1, hrem_eq x hx, inner_zero_left, zero_add,
      Real.relu_of_nonneg zero_le_one, mul_one, add_zero]
    have hlin : ∑ j : Fin d, (gradient g 0).ofLp j * Real.relu ⟪EuclideanSpace.single j 1, x⟫ =
        ⟪gradient g 0, x⟫ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp only [star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [EuclideanSpace.inner_single_left, Real.relu_of_nonneg (hx j).1, mul_comm]
    rw [hlin]; ring
  have hg0_mem : MemBarronOn (unitCube d) g0 := memBarronOn_single_neuron (unitCube d) 0 1 (g 0)
  have hg0_le : barronNormOn (unitCube d) g0 ≤ |g 0| :=
    (barronNormOn_single_neuron_le (unitCube d) 0 1 (g 0)).trans_eq (by simp)
  have hg1_both := barronNormOn_finset_sum_le (unitCube d) Finset.univ
    (fun (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) ↦
      (gradient g 0).ofLp j * Real.relu (⟪EuclideanSpace.single j 1, x⟫ + 0))
    (fun j _ ↦ memBarronOn_single_neuron (unitCube d) (EuclideanSpace.single j 1) 0
      ((gradient g 0).ofLp j))
  have hg1_le : barronNormOn (unitCube d) g1 ≤ ∑ j : Fin d, |(gradient g 0).ofLp j| := by
    refine hg1_both.2.trans (Finset.sum_le_sum fun j _ ↦
      (barronNormOn_single_neuron_le (unitCube d) (EuclideanSpace.single j 1) 0
        ((gradient g 0).ofLp j)).trans_eq ?_)
    have h1 : ∑ k : Fin d, |(EuclideanSpace.single j (1 : ℝ)).ofLp k| = 1 := by
      classical
      simp [apply_ite abs]
    rw [h1]; simp
  have hsum_int :
      (∫ ω, (if fourierL1 ω = 0 then 0 else pP ω / fourierL1 ω) * (fourierL1 ω ^ 2 * ‖G ω‖)) +
      (∫ ω, (if fourierL1 ω = 0 then 0 else nP ω / fourierL1 ω) * (fourierL1 ω ^ 2 * ‖G ω‖)) =
      ∫ ω, fourierL1 ω ^ 2 * ‖G ω‖ := by
    rw [← integral_add hp_int hm_int]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    by_cases h0 : fourierL1 ω = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, ← add_mul, ← add_div, hpn_add ω, div_self h0, one_mul]
  refine ⟨by rw [memBarronOn_def, barronENormOn_congr hg_split]
             exact memBarronOn_add _ (memBarronOn_add _ hg0_mem hg1_both.1)
               (memBarronOn_add _ hrp_mem hrm_mem), ?_⟩
  rw [barronNormOn_congr hg_split]
  have htri : barronNormOn (unitCube d) (g0 + g1 + (rp + rm)) ≤
      (barronNormOn (unitCube d) g0 + barronNormOn (unitCube d) g1) +
        (barronNormOn (unitCube d) rp + barronNormOn (unitCube d) rm) :=
    (barronNormOn_add_le (unitCube d) (memBarronOn_add _ hg0_mem hg1_both.1)
      (memBarronOn_add _ hrp_mem hrm_mem)).trans
      (add_le_add (barronNormOn_add_le (unitCube d) hg0_mem hg1_both.1)
        (barronNormOn_add_le (unitCube d) hrp_mem hrm_mem))
  have hgrad0 : 0 ≤ ∑ j : Fin d, |(gradient g 0).ofLp j| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hrpm : barronNormOn (unitCube d) rp + barronNormOn (unitCube d) rm ≤
      2 * ∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖ := by
    calc barronNormOn (unitCube d) rp + barronNormOn (unitCube d) rm
        ≤ (2 * ∫ ω, (if fourierL1 ω = 0 then 0 else pP ω / fourierL1 ω) *
              (fourierL1 ω ^ 2 * ‖G ω‖)) +
            (2 * ∫ ω, (if fourierL1 ω = 0 then 0 else nP ω / fourierL1 ω) *
              (fourierL1 ω ^ 2 * ‖G ω‖)) := add_le_add hrp_le hrm_le
      _ = 2 * ((∫ ω, (if fourierL1 ω = 0 then 0 else pP ω / fourierL1 ω) *
                (fourierL1 ω ^ 2 * ‖G ω‖)) +
              (∫ ω, (if fourierL1 ω = 0 then 0 else nP ω / fourierL1 ω) *
                (fourierL1 ω ^ 2 * ‖G ω‖))) := (mul_add _ _ _).symm
      _ = 2 * ∫ ω, fourierL1 ω ^ 2 * ‖G ω‖ := by rw [hsum_int]
      _ = 2 * ∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖ := by
          simp_rw [fourierL1_def]
  calc barronNormOn (unitCube d) (g0 + g1 + (rp + rm))
      ≤ (barronNormOn (unitCube d) g0 + barronNormOn (unitCube d) g1) +
          (barronNormOn (unitCube d) rp + barronNormOn (unitCube d) rm) := htri
    _ ≤ (|g 0| + ∑ j : Fin d, |(gradient g 0).ofLp j|) +
          (2 * ∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) :=
        add_le_add (add_le_add hg0_le hg1_le) hrpm
    _ ≤ 2 * (∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) +
          2 * (∑ j : Fin d, |(gradient g 0).ofLp j|) + 2 * |g 0| := by
        linarith [abs_nonneg (g 0)]

/-- **Infimum Fourier upper bound on the Barron norm over $[0, 1]^d$**: taking the infimum over
all integrable Fourier extensions $G$ of $g$ from $[0, 1]^d$ to $\mathbb{R}^d$. -/
theorem barronNormOn_le_sInf_fourierSynth {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg0 : DifferentiableAt ℝ g 0)
    (hnonempty : {I : ℝ | ∃ G : EuclideanSpace ℝ (Fin d) → ℂ,
      Set.EqOn g (fourierSynth G) (unitCube d) ∧ Integrable G ∧
      Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) ∧
      I = ∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖}.Nonempty) :
    MemBarronOn (unitCube d) g ∧
      barronNormOn (unitCube d) g ≤
        2 * sInf {I : ℝ | ∃ G : EuclideanSpace ℝ (Fin d) → ℂ,
          Set.EqOn g (fourierSynth G) (unitCube d) ∧ Integrable G ∧
          Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) ∧
          I = ∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖} +
          2 * (∑ j : Fin d, |(gradient g 0).ofLp j|) + 2 * |g 0| := by
  have ⟨I₀, G₀, hrep₀, hG₀, hG2₀, _⟩ := hnonempty
  refine ⟨(barronNormOn_le_of_fourierSynth hg0 hrep₀ hG₀ hG2₀).1, ?_⟩
  have hle : (barronNormOn (unitCube d) g -
      2 * (∑ j : Fin d, |(gradient g 0).ofLp j|) - 2 * |g 0|) / 2 ≤
      sInf {I : ℝ | ∃ G : EuclideanSpace ℝ (Fin d) → ℂ,
        Set.EqOn g (fourierSynth G) (unitCube d) ∧ Integrable G ∧
        Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦ (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) ∧
        I = ∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖} := by
    refine le_csInf hnonempty ?_
    rintro I ⟨G, hrep, hG0, hG2, rfl⟩
    linarith [(barronNormOn_le_of_fourierSynth hg0 hrep hG0 hG2).2]
  linarith

/-- **Fourier-inversion corollary** for Mathlib's unitary Fourier transform `𝓕`: for continuous
integrable $g$ differentiable at $0$ with integrable `𝓕 (fun y ↦ (g y : ℂ))` and finite second
$\ell^1$-moment, $g \in \mathcal{B}([0, 1]^d)$ with the explicit $8\pi^2$ scaling factor matching
the frequency conversion $\omega = 2\pi\xi$. -/
theorem barronNormOn_le_fourier {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg_cont : Continuous g) (hg0 : DifferentiableAt ℝ g 0) (hg_int : Integrable g)
    (hF_int : Integrable (𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ))))
    (hF2 : Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin d, |ξ.ofLp j|) ^ 2 * ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) ξ‖)) :
    MemBarronOn (unitCube d) g ∧
      barronNormOn (unitCube d) g ≤
        8 * Real.pi ^ 2 *
          (∫ ξ : EuclideanSpace ℝ (Fin d),
            (∑ j : Fin d, |ξ.ofLp j|) ^ 2 *
              ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) ξ‖) +
          2 * (∑ j : Fin d, |(gradient g 0).ofLp j|) + 2 * |g 0| := by
  let c : ℝ := 2 * Real.pi
  have hc_pos : 0 < c := by positivity
  let G : EuclideanSpace ℝ (Fin d) → ℂ := fun ω ↦
    ((c ^ d)⁻¹ : ℝ) • 𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) (c⁻¹ • ω)
  have hfinrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = d := finrank_euclideanSpace_fin
  have hG0 : Integrable G := (hF_int.comp_smul (inv_ne_zero hc_pos.ne')).smul ((c ^ d)⁻¹ : ℝ)
  have hG2_eq : ∀ ω : EuclideanSpace ℝ (Fin d),
      (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖ =
        (c ^ d)⁻¹ * c ^ 2 * ((∑ j : Fin d, |(c⁻¹ • ω).ofLp j|) ^ 2 *
          ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) (c⁻¹ • ω)‖) := fun ω ↦ by
    have hsum : ∑ j : Fin d, |ω.ofLp j| = c * ∑ j : Fin d, |(c⁻¹ • ω).ofLp j| := by
      simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hc_pos),
        ← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    rw [hsum, mul_pow]
    simp only [G, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hc_pos.le d))]
    ring
  have hG2 : Integrable (fun ω : EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) := by
    simp_rw [hG2_eq]; exact (hF2.comp_smul (inv_ne_zero hc_pos.ne')).const_mul _
  have hG2_int : (∫ ω : EuclideanSpace ℝ (Fin d), (∑ j : Fin d, |ω.ofLp j|) ^ 2 * ‖G ω‖) =
      c ^ 2 * ∫ ξ : EuclideanSpace ℝ (Fin d),
        (∑ j : Fin d, |ξ.ofLp j|) ^ 2 *
          ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) ξ‖ := by
    simp_rw [hG2_eq]
    rw [integral_const_mul, MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg volume
      (fun ξ : EuclideanSpace ℝ (Fin d) ↦ (∑ j : Fin d, |ξ.ofLp j|) ^ 2 *
        ‖𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) ξ‖) hc_pos.le,
      hfinrank, smul_eq_mul]
    have hcd : c ^ d ≠ 0 := pow_ne_zero d hc_pos.ne'
    field_simp [hcd]
  have hrep : Set.EqOn g (fourierSynth G) (unitCube d) := fun x _ ↦ by
    have hx := congrFun ((Complex.continuous_ofReal.comp hg_cont).fourierInv_fourier_eq
      (Complex.ofRealCLM.integrable_comp hg_int) hF_int) x
    rw [Real.fourierInv_eq'] at hx
    rw [fourierSynth_def]
    have hint : (∫ ω : EuclideanSpace ℝ (Fin d), Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω) =
        (g x : ℂ) := by
      have hre : ∀ ω : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (⟪ω, x⟫ : ℂ)) * G ω =
            ((c ^ d)⁻¹ : ℝ) •
              (Complex.exp ((↑(2 * Real.pi * ⟪c⁻¹ • ω, x⟫) * Complex.I)) •
                𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) (c⁻¹ • ω)) := fun ω ↦ by
        simp only [G, smul_eq_mul, Complex.real_smul, real_inner_smul_left]
        have harg : 2 * Real.pi * (c⁻¹ * ⟪ω, x⟫) = ⟪ω, x⟫ := by
          dsimp only [c]; field_simp [hc_pos.ne']
        rw [harg, mul_comm (⟪ω, x⟫ : ℂ) Complex.I]; ring
      simp_rw [hre]
      rw [integral_smul, MeasureTheory.Measure.integral_comp_inv_smul_of_nonneg volume
        (fun ξ : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp ((↑(2 * Real.pi * ⟪ξ, x⟫) * Complex.I)) •
            𝓕 (fun y : EuclideanSpace ℝ (Fin d) ↦ (g y : ℂ)) ξ) hc_pos.le,
        hfinrank, smul_smul, inv_mul_cancel₀ (pow_ne_zero d hc_pos.ne'), one_smul]
      exact hx
    rw [hint, Complex.ofReal_re]
  obtain ⟨hmem, hle⟩ := barronNormOn_le_of_fourierSynth hg0 hrep hG0 hG2
  refine ⟨hmem, hle.trans_eq ?_⟩
  rw [hG2_int]; dsimp only [c]; ring

end FourierBound

end Papers.arxiv_2511_21466
