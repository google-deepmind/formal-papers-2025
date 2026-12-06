module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Cinque, Enzo Orsingher,
   "Interacting point processes", arXiv:2510.12531, https://arxiv.org/abs/2510.12531, DOI:
   https://doi.org/10.1007/s10959-026-01502-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12531.InteractingSkellam

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Skellam.Transforms
import TauCeti.Probability.Independence.Process.HasIndepIncrements

/-!
# Four-Skellam Decomposition, Real PGFs, Stationarity, and Marginals (Section 2)

Second part of the Section 2 analysis of `IsInteractingSkellamProcess` in Cinque and Orsingher
(*Interacting point processes*, `arXiv:2510.12531`):
- four-Skellam decomposition `(2.8)`–`(2.9)` at increments, single times, finite-dimensional
  marginals, and full path laws (`identDistrib_interactingSkellam_sub`,
  `identDistrib_interactingSkellam_eval`, `identDistrib_interactingSkellam_fin`,
  `identDistrib_interactingSkellam_process`);
- real joint Laurent PGFs `(2.4)`–`(2.5)` for all $u \ne 0, v \ne 0$
  (`interactingSkellam_realPGF_sub`, `interactingSkellam_realPGF_eval`);
- stationary-increments characterization (`interactingSkellam_stationary_increments_iff`,
  `interactingSkellam_stationary_of_const_rates`) and component symmetry
  (`IsInteractingSkellamProcess.swap`);
- marginal classical non-homogeneous Skellam laws `(2.6)` and Bessel PMFs `(2.7)`
  (`IsInteractingSkellamProcess.marginal_fst`, `IsInteractingSkellamProcess.marginal_snd`,
  `interactingSkellamMarginalRate₁Pos`, `interactingSkellamMarginalRate₁Neg`,
  `interactingSkellamMarginalRate₂Pos`, `interactingSkellamMarginalRate₂Neg`,
  `interactingSkellam_marginal_fst_laurentPGF`, `interactingSkellam_marginal_fst_besselI`,
  `interactingSkellam_marginal_snd_besselI`).

## Source correspondence

- Equations `(2.4)`–`(2.7)`, lines 225–254.
- Theorem 2.1 (`(2.8)`–`(2.9)`), lines 258–279.

## Formalization Notes

- Equation `(2.6)` (lines 244–247): includes initial prefactor $u^{n_1}$ for general
  $n_1 \in \mathbb{Z}$ (exact as printed when $n_1 = 0$).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2510_12531

/-! ### 3. Four-Skellam decomposition `(2.8)`–`(2.9)`, real PGFs, and marginals `(2.6)` -/

section DecompositionAndMarginals

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
  {N₁ N₂ : ℝ → Ω → ℤ} {S₁ S₂ S₃ S₄ : ℝ → Ω' → ℤ} {n₁ n₂ : ℤ}
  {lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ : ℝ → ℝ}

private lemma rate_nonneg
    (hl₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hl₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hm₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hm₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hd₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hd₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (he₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (he₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (j : Fin 8) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r := by
  fin_cases j
  · exact mul_nonneg (hl₁ r hr) (hl₂ r hr)
  · exact mul_nonneg (hm₁ r hr) (hm₂ r hr)
  · exact add_nonneg (mul_nonneg (hl₁ r hr) (hm₂ r hr)) (he₂₁ r hr)
  · exact add_nonneg (mul_nonneg (hm₁ r hr) (hl₂ r hr)) (he₁₂ r hr)
  · exact mul_nonneg (hl₁ r hr) (hd₂ r hr)
  · exact mul_nonneg (hd₁ r hr) (hl₂ r hr)
  · exact mul_nonneg (hm₁ r hr) (hd₂ r hr)
  · exact mul_nonneg (hd₁ r hr) (hm₂ r hr)

private lemma integral_interactingSkellamExponent_eq
    (hc_l₁ : ContinuousOn lam₁ (Ici 0)) (hc_l₂ : ContinuousOn lam₂ (Ici 0))
    (hc_m₁ : ContinuousOn mu₁ (Ici 0)) (hc_m₂ : ContinuousOn mu₂ (Ici 0))
    (hc_d₁ : ContinuousOn delta₁ (Ici 0)) (hc_d₂ : ContinuousOn delta₂ (Ici 0))
    (hc_e₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_e₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {s t : ℝ} (hs : 0 ≤ s) (u v : ℝ) :
    (∫ r in Ioc s t,
      interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r u v) =
      ∑ j : Fin 8, cumulativeRate
        (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) s t *
          (1 - u ^ (interactingSkellamStep j).1 * v ^ (interactingSkellamStep j).2) := by
  have hint : ∀ j : Fin 8, IntegrableOn
      (fun r ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r *
        (1 - u ^ (interactingSkellamStep j).1 * v ^ (interactingSkellamStep j).2))
      (Ioc s t) := fun j ↦
    ((integrableOn_Ioc_of_continuousOn_Ici (interactingSkellamRate_continuousOn hc_l₁ hc_l₂ hc_m₁
      hc_m₂ hc_d₁ hc_d₂ hc_e₁₂ hc_e₂₁ j) t).mono_set (Ioc_subset_Ioc_left hs)).mul_const _
  simp_rw [interactingSkellamExponent_def]
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint j]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const, cumulativeRate_def]

private lemma complexLaurentPGF_skellamMeasure (r₁ r₂ : ℝ≥0) {z : ℂ} (hz : ‖z‖ = 1) :
    complexLaurentPGF id (TauCeti.Probability.skellamMeasure r₁ r₂) z =
      Complex.exp (-((r₁ : ℂ) * (1 - z) + (r₂ : ℂ) * (1 - z⁻¹))) := by
  let θ : ℝ := Complex.arg z
  have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) = z := by
    simpa [θ, hz] using Complex.norm_mul_exp_arg_mul_I z
  have hz_inv : Complex.exp (-(θ : ℂ) * Complex.I) = z⁻¹ := by
    rw [neg_mul, Complex.exp_neg, hz_eq]
  calc complexLaurentPGF id (TauCeti.Probability.skellamMeasure r₁ r₂) z
      = complexLaurentPGF id (TauCeti.Probability.skellamMeasure r₁ r₂)
          (Complex.exp ((θ : ℂ) * Complex.I)) := by rw [hz_eq]
    _ = charFun ((TauCeti.Probability.skellamMeasure r₁ r₂).map (Int.cast : ℤ → ℝ)) θ :=
          complexLaurentPGF_exp_mul_I aemeasurable_id θ
    _ = Complex.exp ((r₁ : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I) - 1) +
          (r₂ : ℂ) * (Complex.exp (-(θ : ℂ) * Complex.I) - 1)) :=
          TauCeti.Probability.charFun_map_intCast_skellamMeasure r₁ r₂ θ
    _ = Complex.exp (-((r₁ : ℂ) * (1 - z) + (r₂ : ℂ) * (1 - z⁻¹))) := by
          rw [hz_inv, hz_eq]; congr 1; ring

private lemma skellam_inc_complexPGF {S : ℝ → Ω' → ℤ} {n₀ : ℤ} {r₁ r₂ : ℝ → ℝ}
    (hS : IsNonhomogeneousSkellamProcess P' S n₀ r₁ r₂)
    (hr₁ : ∀ r ≥ 0, 0 ≤ r₁ r) (hr₂ : ∀ r ≥ 0, 0 ≤ r₂ r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : ℂ} (hw : ‖w‖ = 1) :
    complexLaurentPGF (fun ω' ↦ S t ω' - S s ω') P' w =
      Complex.exp (-((cumulativeRate r₁ s t : ℂ) * (1 - w) +
        (cumulativeRate r₂ s t : ℂ) * (1 - w⁻¹))) := by
  have hlaw := hS.hasLaw_sub hs hst
  rw [← complexLaurentPGF_map hlaw.aemeasurable, hlaw.map_eq,
    complexLaurentPGF_skellamMeasure _ _ hw,
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hr₁ hs t),
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hr₂ hs t)]

private lemma skellam_inc_realPGF {S : ℝ → Ω' → ℤ} {n₀ : ℤ} {r₁ r₂ : ℝ → ℝ}
    (hS : IsNonhomogeneousSkellamProcess P' S n₀ r₁ r₂)
    (hr₁ : ∀ r ≥ 0, 0 ≤ r₁ r) (hr₂ : ∀ r ≥ 0, 0 ≤ r₂ r)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) {w : ℝ} (hw : w ≠ 0) :
    Integrable (fun ω' ↦ w ^ (S t ω' - S s ω')) P' ∧
      laurentPGF (fun ω' ↦ S t ω' - S s ω') P' w =
        Real.exp (-(cumulativeRate r₁ s t * (1 - w) + cumulativeRate r₂ s t * (1 - w⁻¹))) := by
  have hlaw := hS.hasLaw_sub hs hst
  refine ⟨(integrable_map_measure Measurable.of_discrete.aestronglyMeasurable hlaw.aemeasurable).mp
    (hlaw.map_eq ▸ integrable_zpow_skellamMeasure _ _ hw), ?_⟩
  rw [hlaw.laurentPGF_eq, laurentPGF_skellamMeasure _ _ hw,
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hr₁ hs t),
    Real.coe_toNNReal _ (cumulativeRate_nonneg_of_nonnegOn hr₂ hs t)]
  congr 1; ring

private lemma fourSkellam_iIndepFun_inc
    (hind : iIndepFun ![fun ω' (t : ℝ≥0) ↦ S₁ t ω', fun ω' (t : ℝ≥0) ↦ S₂ t ω',
      fun ω' (t : ℝ≥0) ↦ S₃ t ω', fun ω' (t : ℝ≥0) ↦ S₄ t ω'] P')
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    iIndepFun ![fun ω' ↦ S₁ t ω' - S₁ s ω', fun ω' ↦ S₂ t ω' - S₂ s ω',
      fun ω' ↦ S₃ t ω' - S₃ s ω', fun ω' ↦ S₄ t ω' - S₄ s ω'] P' := by
  let s_nn : ℝ≥0 := ⟨s, hs⟩
  let t_nn : ℝ≥0 := ⟨t, hs.trans hst⟩
  have hcomp := hind.comp (fun _ (g : ℝ≥0 → ℤ) ↦ g t_nn - g s_nn) fun _ ↦
    (measurable_pi_apply t_nn).sub (measurable_pi_apply s_nn)
  refine hcomp.congr fun i ↦ Eventually.of_forall fun ω' ↦ ?_
  fin_cases i <;> rfl

/-- Increment equality in law between any `IsInteractingSkellamProcess` and the four-Skellam
decomposition `(S₁ + S₃ + S₄, S₂ + S₃ - S₄)` for $0 \le s \le t$, proved via
`identDistrib_of_mvComplexLaurentPGF_sphere_eq`. -/
theorem identDistrib_interactingSkellam_sub
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hS₁ : IsNonhomogeneousSkellamProcess P' S₁ n₁
      (fun r ↦ lam₁ r * delta₂ r) (fun r ↦ mu₁ r * delta₂ r))
    (hS₂ : IsNonhomogeneousSkellamProcess P' S₂ n₂
      (fun r ↦ delta₁ r * lam₂ r) (fun r ↦ delta₁ r * mu₂ r))
    (hS₃ : IsNonhomogeneousSkellamProcess P' S₃ 0
      (fun r ↦ lam₁ r * lam₂ r) (fun r ↦ mu₁ r * mu₂ r))
    (hS₄ : IsNonhomogeneousSkellamProcess P' S₄ 0
      (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r))
    (hind : iIndepFun ![fun ω' (t : ℝ≥0) ↦ S₁ t ω', fun ω' (t : ℝ≥0) ↦ S₂ t ω',
      fun ω' (t : ℝ≥0) ↦ S₃ t ω', fun ω' (t : ℝ≥0) ↦ S₄ t ω'] P')
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    IdentDistrib (fun ω ↦ (N₁ t ω - N₁ s ω, N₂ t ω - N₂ s ω))
      (fun ω' ↦ ((S₁ t ω' + S₃ t ω' + S₄ t ω') - (S₁ s ω' + S₃ s ω' + S₄ s ω'),
        (S₂ t ω' + S₃ t ω' - S₄ t ω') - (S₂ s ω' + S₃ s ω' - S₄ s ω'))) P P' := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨hP, hm, _⟩
  have := hS₁.isProbabilityMeasure
  have ht : 0 ≤ t := hs.trans hst
  let X : Ω → Fin 2 → ℤ := fun ω ↦ ![N₁ t ω - N₁ s ω, N₂ t ω - N₂ s ω]
  let Y : Ω' → Fin 2 → ℤ := fun ω' ↦
    ![(S₁ t ω' + S₃ t ω' + S₄ t ω') - (S₁ s ω' + S₃ s ω' + S₄ s ω'),
      (S₂ t ω' + S₃ t ω' - S₄ t ω') - (S₂ s ω' + S₃ s ω' - S₄ s ω')]
  have hmX : Measurable X := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact (hm ht).1.sub (hm hs).1
    · exact (hm ht).2.sub (hm hs).2
  have hmM : ∀ i : Fin 4, Measurable (![fun ω' ↦ S₁ t ω' - S₁ s ω',
      fun ω' ↦ S₂ t ω' - S₂ s ω', fun ω' ↦ S₃ t ω' - S₃ s ω',
      fun ω' ↦ S₄ t ω' - S₄ s ω'] i) := fun i ↦ by
    fin_cases i
    · exact (hS₁.measurable_eval ht).sub (hS₁.measurable_eval hs)
    · exact (hS₂.measurable_eval ht).sub (hS₂.measurable_eval hs)
    · exact (hS₃.measurable_eval ht).sub (hS₃.measurable_eval hs)
    · exact (hS₄.measurable_eval ht).sub (hS₄.measurable_eval hs)
  have hmY : Measurable Y := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i
    · exact (((hS₁.measurable_eval ht).add (hS₃.measurable_eval ht)).add
        (hS₄.measurable_eval ht)).sub
        (((hS₁.measurable_eval hs).add (hS₃.measurable_eval hs)).add (hS₄.measurable_eval hs))
    · exact (((hS₂.measurable_eval ht).add (hS₃.measurable_eval ht)).sub
        (hS₄.measurable_eval ht)).sub
        (((hS₂.measurable_eval hs).add (hS₃.measurable_eval hs)).sub (hS₄.measurable_eval hs))
  have hid_vec : IdentDistrib X Y P P' :=
    identDistrib_of_mvComplexLaurentPGF_sphere_eq hmX.aemeasurable hmY.aemeasurable fun z hz ↦ by
      have hz0 := hz 0; have hz1 := hz 1
      have hz0_ne : z 0 ≠ 0 := norm_ne_zero_iff.mp (hz0.symm ▸ one_ne_zero)
      have hz1_ne : z 1 ≠ 0 := norm_ne_zero_iff.mp (hz1.symm ▸ one_ne_zero)
      rw [mvComplexLaurentPGF_apply, mvComplexLaurentPGF_apply]
      simp_rw [Fin.prod_univ_two]
      dsimp only [X, Y, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [interactingSkellam_complexPGF_sub hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
        hc_delta₂ hc_eta₁₂ hc_eta₂₁ hz0 hz1 hs hst]
      let w : Fin 4 → ℂ := ![z 0, z 1, z 0 * z 1, z 0 * (z 1)⁻¹]
      have hw : ∀ i : Fin 4, ‖w i‖ = 1 := fun i ↦ by
        fin_cases i <;> simp [w, hz0, hz1]
      let M : Fin 4 → Ω' → ℤ := ![fun ω' ↦ S₁ t ω' - S₁ s ω', fun ω' ↦ S₂ t ω' - S₂ s ω',
        fun ω' ↦ S₃ t ω' - S₃ s ω', fun ω' ↦ S₄ t ω' - S₄ s ω']
      have hprod_eq : (fun ω' ↦ z 0 ^ ((S₁ t ω' + S₃ t ω' + S₄ t ω') -
            (S₁ s ω' + S₃ s ω' + S₄ s ω')) *
          z 1 ^ ((S₂ t ω' + S₃ t ω' - S₄ t ω') - (S₂ s ω' + S₃ s ω' - S₄ s ω'))) =
          fun ω' ↦ ∏ i : Fin 4, w i ^ M i ω' := by
        ext ω'
        rw [Fin.prod_univ_four]
        dsimp only [w, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [show (S₁ t ω' + S₃ t ω' + S₄ t ω') - (S₁ s ω' + S₃ s ω' + S₄ s ω') =
              (S₁ t ω' - S₁ s ω') + (S₃ t ω' - S₃ s ω') + (S₄ t ω' - S₄ s ω') by ring,
          show (S₂ t ω' + S₃ t ω' - S₄ t ω') - (S₂ s ω' + S₃ s ω' - S₄ s ω') =
              (S₂ t ω' - S₂ s ω') + (S₃ t ω' - S₃ s ω') + -(S₄ t ω' - S₄ s ω') by ring,
          zpow_add₀ hz0_ne, zpow_add₀ hz0_ne, zpow_add₀ hz1_ne, zpow_add₀ hz1_ne,
          zpow_neg, mul_zpow, mul_zpow, inv_zpow]
        ring
      have hind_w : iIndepFun (fun i ω' ↦ w i ^ M i ω') P' :=
        (fourSkellam_iIndepFun_inc hind hs hst).comp (fun i k ↦ w i ^ k)
          fun _ ↦ Measurable.of_discrete
      rw [hprod_eq, hind_w.integral_fun_prod_eq_prod_integral fun i ↦
        (integrable_zpow_complex_of_norm_eq_one (hmM i).aemeasurable (hw i)).aestronglyMeasurable]
      simp_rw [← complexLaurentPGF_apply]
      rw [Fin.prod_univ_four]
      have hr := fun j (r : ℝ) (hr : 0 ≤ r) ↦
        rate_nonneg hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ j hr
      have h0 := skellam_inc_complexPGF hS₁ (hr 4) (hr 6) hs hst (hw 0)
      have h1 := skellam_inc_complexPGF hS₂ (hr 5) (hr 7) hs hst (hw 1)
      have h2 := skellam_inc_complexPGF hS₃ (hr 0) (hr 1) hs hst (hw 2)
      have h3 := skellam_inc_complexPGF hS₄ (hr 2) (hr 3) hs hst (hw 3)
      dsimp only [w, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3 ⊢
      rw [h0, h1, h2, h3, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
          hc_delta₂ hc_eta₁₂ hc_eta₂₁ hs (z 0) (z 1)]
      congr 1
      rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
      rw [Fin.sum_univ_eight, s0, s1, s2, s3, s4, s5, s6, s7]
      have hcr : ∀ j : Fin 8, cumulativeRate
          (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) s t =
          cumulativeRate
            (fun r ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r)
            s t := fun _ ↦ rfl
      have ha : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 0 r =
          lam₁ r * lam₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).1
      have hb : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 1 r =
          mu₁ r * mu₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.1
      have hc : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 2 r =
          lam₁ r * mu₂ r + eta₂₁ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.1
      have hd : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 3 r =
          mu₁ r * lam₂ r + eta₁₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.1
      have he : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 4 r =
          lam₁ r * delta₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.1
      have hf : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 5 r =
          delta₁ r * lam₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.1
      have hg : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 6 r =
          mu₁ r * delta₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.2.1
      have hh : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 7 r =
          delta₁ r * mu₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.2.2
      simp_rw [funext ha, funext hb, funext hc, funext hd, funext he, funext hf, funext hg,
        funext hh]
      simp only [zpow_one, zpow_neg_one, zpow_zero, mul_inv, inv_inv, one_mul, mul_one]
      ring
  exact hid_vec.comp (Measurable.of_discrete (f := fun v : Fin 2 → ℤ ↦ (v 0, v 1)))

/-- Full path-law equality on $\mathbb{R}_{\ge 0} \to \mathbb{Z} \times \mathbb{Z}$ between any
`IsInteractingSkellamProcess` and the four-Skellam decomposition
`(S₁ + S₃ + S₄, S₂ + S₃ - S₄)`, proved via `HasIndepIncrements.identDistrib`. -/
theorem identDistrib_interactingSkellam_process
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hS₁ : IsNonhomogeneousSkellamProcess P' S₁ n₁
      (fun r ↦ lam₁ r * delta₂ r) (fun r ↦ mu₁ r * delta₂ r))
    (hS₂ : IsNonhomogeneousSkellamProcess P' S₂ n₂
      (fun r ↦ delta₁ r * lam₂ r) (fun r ↦ delta₁ r * mu₂ r))
    (hS₃ : IsNonhomogeneousSkellamProcess P' S₃ 0
      (fun r ↦ lam₁ r * lam₂ r) (fun r ↦ mu₁ r * mu₂ r))
    (hS₄ : IsNonhomogeneousSkellamProcess P' S₄ 0
      (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r))
    (hind : iIndepFun ![fun ω' (t : ℝ≥0) ↦ S₁ t ω', fun ω' (t : ℝ≥0) ↦ S₂ t ω',
      fun ω' (t : ℝ≥0) ↦ S₃ t ω', fun ω' (t : ℝ≥0) ↦ S₄ t ω'] P') :
    IdentDistrib (fun ω (t : ℝ≥0) ↦ (N₁ t ω, N₂ t ω))
      (fun ω' (t : ℝ≥0) ↦ (S₁ t ω' + S₃ t ω' + S₄ t ω', S₂ t ω' + S₃ t ω' - S₄ t ω')) P P' := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨hP, hm, h0, _⟩
  have := hS₁.isProbabilityMeasure
  let X₀ : ℝ≥0 → Ω → ℤ × ℤ := fun t ω ↦ (N₁ t ω - n₁, N₂ t ω - n₂)
  let Y₀ : ℝ≥0 → Ω' → ℤ × ℤ := fun t ω' ↦
    (S₁ t ω' + S₃ t ω' + S₄ t ω' - n₁, S₂ t ω' + S₃ t ω' - S₄ t ω' - n₂)
  have hpi : HasIndepIncrements
      (fun t : ℝ≥0 ↦ fun ω' (i : Fin 4) ↦ (![S₁, S₂, S₃, S₄] i) t ω') P' :=
    hasIndepIncrements_pi_of_iIndepFun
      (fun i t ht ↦ by
        fin_cases i
        · exact hS₁.measurable_eval ht
        · exact hS₂.measurable_eval ht
        · exact hS₃.measurable_eval ht
        · exact hS₄.measurable_eval ht)
      (fun i ↦ by
        fin_cases i
        · exact hS₁.hasIndepIncrements
        · exact hS₂.hasIndepIncrements
        · exact hS₃.hasIndepIncrements
        · exact hS₄.hasIndepIncrements)
      (hind.congr fun i ↦ by fin_cases i <;> rfl)
  let φ : (Fin 4 → ℤ) →+ ℤ × ℤ :=
    { toFun := fun v ↦ (v 0 + v 2 + v 3, v 1 + v 2 - v 3)
      map_zero' := by simp
      map_add' := fun u v ↦ by ext <;> dsimp <;> ring }
  have hY₀_ind : HasIndepIncrements Y₀ P' := fun k grid hmono ↦
    ((hpi.map' (f := φ) Measurable.of_discrete) k grid hmono).congr fun i ↦
      Eventually.of_forall fun ω' ↦ by ext <;> dsimp [Y₀, φ] <;> ring
  have hmX₀ : ∀ t : ℝ≥0, Measurable (X₀ t) := fun t ↦
    ((hm t.2).1.sub measurable_const).prodMk ((hm t.2).2.sub measurable_const)
  have hmY₀ : ∀ t : ℝ≥0, Measurable (Y₀ t) := fun t ↦
    ((((hS₁.measurable_eval t.2).add (hS₃.measurable_eval t.2)).add
      (hS₄.measurable_eval t.2)).sub measurable_const).prodMk
      ((((hS₂.measurable_eval t.2).add (hS₃.measurable_eval t.2)).sub
        (hS₄.measurable_eval t.2)).sub measurable_const)
  have h0X : ∀ᵐ ω ∂P, X₀ ⊥ ω = 0 := by
    filter_upwards [h0] with ω ⟨h1, h2⟩
    change (N₁ 0 ω - n₁, N₂ 0 ω - n₂) = (0, 0); rw [h1, h2, sub_self, sub_self]
  have h0Y : ∀ᵐ ω' ∂P', Y₀ ⊥ ω' = 0 := by
    filter_upwards [hS₁.ae_zero, hS₂.ae_zero, hS₃.ae_zero, hS₄.ae_zero] with ω' h1 h2 h3 h4
    change (S₁ 0 ω' + S₃ 0 ω' + S₄ 0 ω' - n₁, S₂ 0 ω' + S₃ 0 ω' - S₄ 0 ω' - n₂) = (0, 0)
    rw [h1, h2, h3, h4]; ext <;> dsimp <;> ring
  have hid₀ : IdentDistrib (fun ω t ↦ X₀ t ω) (fun ω' t ↦ Y₀ t ω') P P' :=
    (hasIndepIncrements_interactingSkellam_centered hproc).identDistrib hY₀_ind hmX₀ hmY₀ h0X h0Y
      fun s t hst ↦ by
        have hinc := identDistrib_interactingSkellam_sub hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁
          hdelta₂ heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂
          hc_eta₂₁ hS₁ hS₂ hS₃ hS₄ hind s.2 (show (s : ℝ) ≤ t from hst)
        convert hinc using 1
        · funext ω; ext <;> dsimp [X₀] <;> ring
        · funext ω'; ext <;> dsimp [Y₀] <;> ring
  let shift : (ℝ≥0 → ℤ × ℤ) → (ℝ≥0 → ℤ × ℤ) := fun g t ↦ ((g t).1 + n₁, (g t).2 + n₂)
  have hm_shift : Measurable shift := measurable_pi_iff.mpr fun t ↦
    ((measurable_fst.comp (measurable_pi_apply t)).add measurable_const).prodMk
      ((measurable_snd.comp (measurable_pi_apply t)).add measurable_const)
  convert hid₀.comp hm_shift using 1
  · funext ω t; ext <;> dsimp [shift, X₀] <;> ring
  · funext ω' t; ext <;> dsimp [shift, Y₀] <;> ring

/-- Finite-dimensional equality in law between `(N₁, N₂)` and `(S₁ + S₃ + S₄, S₂ + S₃ - S₄)` along
any finite time tuple `t : Fin k → ℝ≥0` (including every monotone tuple). -/
theorem identDistrib_interactingSkellam_fin {k : ℕ}
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hS₁ : IsNonhomogeneousSkellamProcess P' S₁ n₁
      (fun r ↦ lam₁ r * delta₂ r) (fun r ↦ mu₁ r * delta₂ r))
    (hS₂ : IsNonhomogeneousSkellamProcess P' S₂ n₂
      (fun r ↦ delta₁ r * lam₂ r) (fun r ↦ delta₁ r * mu₂ r))
    (hS₃ : IsNonhomogeneousSkellamProcess P' S₃ 0
      (fun r ↦ lam₁ r * lam₂ r) (fun r ↦ mu₁ r * mu₂ r))
    (hS₄ : IsNonhomogeneousSkellamProcess P' S₄ 0
      (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r))
    (hind : iIndepFun ![fun ω' (t : ℝ≥0) ↦ S₁ t ω', fun ω' (t : ℝ≥0) ↦ S₂ t ω',
      fun ω' (t : ℝ≥0) ↦ S₃ t ω', fun ω' (t : ℝ≥0) ↦ S₄ t ω'] P')
    (t : Fin k → ℝ≥0) :
    IdentDistrib (fun ω (i : Fin k) ↦ (N₁ (t i) ω, N₂ (t i) ω))
      (fun ω' (i : Fin k) ↦
        (S₁ (t i) ω' + S₃ (t i) ω' + S₄ (t i) ω',
          S₂ (t i) ω' + S₃ (t i) ω' - S₄ (t i) ω')) P P' :=
  (identDistrib_interactingSkellam_process hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂
    heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ hS₁ hS₂ hS₃ hS₄
    hind).comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (t i))

/-- Single-time marginal equality in law between `(N₁(t), N₂(t))` and
`(S₁(t) + S₃(t) + S₄(t), S₂(t) + S₃(t) - S₄(t))` for every $t \ge 0$. -/
theorem identDistrib_interactingSkellam_eval
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    (hS₁ : IsNonhomogeneousSkellamProcess P' S₁ n₁
      (fun r ↦ lam₁ r * delta₂ r) (fun r ↦ mu₁ r * delta₂ r))
    (hS₂ : IsNonhomogeneousSkellamProcess P' S₂ n₂
      (fun r ↦ delta₁ r * lam₂ r) (fun r ↦ delta₁ r * mu₂ r))
    (hS₃ : IsNonhomogeneousSkellamProcess P' S₃ 0
      (fun r ↦ lam₁ r * lam₂ r) (fun r ↦ mu₁ r * mu₂ r))
    (hS₄ : IsNonhomogeneousSkellamProcess P' S₄ 0
      (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r))
    (hind : iIndepFun ![fun ω' (t : ℝ≥0) ↦ S₁ t ω', fun ω' (t : ℝ≥0) ↦ S₂ t ω',
      fun ω' (t : ℝ≥0) ↦ S₃ t ω', fun ω' (t : ℝ≥0) ↦ S₄ t ω'] P')
    {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ (N₁ t ω, N₂ t ω))
      (fun ω' ↦ (S₁ t ω' + S₃ t ω' + S₄ t ω', S₂ t ω' + S₃ t ω' - S₄ t ω')) P P' :=
  (identDistrib_interactingSkellam_process hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂
    heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ hS₁ hS₂ hS₃ hS₄
    hind).comp (measurable_pi_apply (⟨t, ht⟩ : ℝ≥0))

private lemma isNonhomogeneousSkellamProcess_comp_eval {κ α : Type*} [Fintype κ]
    [MeasurableSpace α] {Q : Measure α} [IsProbabilityMeasure Q]
    {S : κ → ℝ → α → ℤ} {n₀ : κ → ℤ} {r₁ r₂ : κ → ℝ → ℝ}
    (hS : ∀ i, IsNonhomogeneousSkellamProcess Q (S i) (n₀ i) (r₁ i) (r₂ i)) (i : κ) :
    IsNonhomogeneousSkellamProcess (Measure.pi fun _ : κ ↦ Q)
      (fun t ω ↦ S i t (ω i)) (n₀ i) (r₁ i) (r₂ i) := by
  let P_pi : Measure (κ → α) := Measure.pi fun _ : κ ↦ Q
  have hmp : MeasurePreserving (fun ω : κ → α ↦ ω i) P_pi Q :=
    measurePreserving_eval (fun _ : κ ↦ Q) i
  rw [isNonhomogeneousSkellamProcess_iff]
  refine ⟨inferInstance, fun t ht ↦ ((hS i).measurable_eval ht).comp (measurable_pi_apply i),
    hmp.quasiMeasurePreserving.ae (hS i).ae_zero, ?_, ?_⟩
  · intro k grid hmono
    let Δ : α → Fin k → ℤ := fun x m ↦ S i (grid m.succ) x - S i (grid m.castSucc) x
    have hmΔ_m : ∀ m, Measurable (fun x ↦ Δ x m) := fun m ↦
      ((hS i).measurable_eval (grid m.succ).2).sub ((hS i).measurable_eval (grid m.castSucc).2)
    have hmΔ : Measurable Δ := measurable_pi_iff.mpr hmΔ_m
    have hmapQ : Q.map Δ = Measure.pi fun m ↦ Q.map (fun x ↦ Δ x m) :=
      (iIndepFun_iff_map_fun_eq_pi_map fun m ↦ (hmΔ_m m).aemeasurable).mp
        ((hS i).hasIndepIncrements k grid hmono)
    refine (iIndepFun_iff_map_fun_eq_pi_map fun m ↦
      ((hmΔ_m m).comp (measurable_pi_apply i)).aemeasurable).mpr ?_
    change P_pi.map (Δ ∘ fun ω : κ → α ↦ ω i) = _
    rw [← Measure.map_map hmΔ (measurable_pi_apply i), hmp.map_eq, hmapQ]
    congr 1; funext m
    change Q.map (fun x ↦ Δ x m) = P_pi.map ((fun x ↦ Δ x m) ∘ fun ω : κ → α ↦ ω i)
    rw [← Measure.map_map (hmΔ_m m) (measurable_pi_apply i), hmp.map_eq]
  · intro s t hs hst
    let f : α → ℤ := fun x ↦ S i t x - S i s x
    have hmf : Measurable f :=
      ((hS i).measurable_eval (hs.trans hst)).sub ((hS i).measurable_eval hs)
    refine ⟨(hmf.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
    change P_pi.map (f ∘ fun ω : κ → α ↦ ω i) = _
    rw [← Measure.map_map hmf (measurable_pi_apply i), hmp.map_eq,
      ((hS i).hasLaw_sub hs hst).map_eq]

private lemma exists_four_indep_skellam (n₁ n₂ : ℤ)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0)) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (S₁ S₂ S₃ S₄ : ℝ → Ω' → ℤ),
      IsNonhomogeneousSkellamProcess P' S₁ n₁
        (fun r ↦ lam₁ r * delta₂ r) (fun r ↦ mu₁ r * delta₂ r) ∧
      IsNonhomogeneousSkellamProcess P' S₂ n₂
        (fun r ↦ delta₁ r * lam₂ r) (fun r ↦ delta₁ r * mu₂ r) ∧
      IsNonhomogeneousSkellamProcess P' S₃ 0
        (fun r ↦ lam₁ r * lam₂ r) (fun r ↦ mu₁ r * mu₂ r) ∧
      IsNonhomogeneousSkellamProcess P' S₄ 0
        (fun r ↦ lam₁ r * mu₂ r + eta₂₁ r) (fun r ↦ mu₁ r * lam₂ r + eta₁₂ r) ∧
      iIndepFun ![fun ω' (t : ℝ≥0) ↦ S₁ t ω', fun ω' (t : ℝ≥0) ↦ S₂ t ω',
        fun ω' (t : ℝ≥0) ↦ S₃ t ω', fun ω' (t : ℝ≥0) ↦ S₄ t ω'] P' := by
  have := isProbabilityMeasure_unitPoissonLaw
  let Ω₀ := Fin 2 → Measure (ℝ × ℝ)
  let Q : Measure Ω₀ := Measure.pi fun _ ↦ unitPoissonLaw
  let rPos : Fin 4 → ℝ → ℝ := ![fun r ↦ lam₁ r * delta₂ r, fun r ↦ delta₁ r * lam₂ r,
    fun r ↦ lam₁ r * lam₂ r, fun r ↦ lam₁ r * mu₂ r + eta₂₁ r]
  let rNeg : Fin 4 → ℝ → ℝ := ![fun r ↦ mu₁ r * delta₂ r, fun r ↦ delta₁ r * mu₂ r,
    fun r ↦ mu₁ r * mu₂ r, fun r ↦ mu₁ r * lam₂ r + eta₁₂ r]
  let init : Fin 4 → ℤ := ![n₁, n₂, 0, 0]
  have hr_nn := fun j (r : ℝ) (hr : 0 ≤ r) ↦
    rate_nonneg hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ j hr
  have hr_int := fun j t (_ : 0 ≤ t) ↦ integrableOn_Ioc_of_continuousOn_Ici
    (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
      hc_eta₁₂ hc_eta₂₁ j) t
  have hrP_nn : ∀ i : Fin 4, ∀ r ≥ 0, 0 ≤ rPos i r := fun i ↦ by
    fin_cases i
    · exact hr_nn 4
    · exact hr_nn 5
    · exact hr_nn 0
    · exact hr_nn 2
  have hrN_nn : ∀ i : Fin 4, ∀ r ≥ 0, 0 ≤ rNeg i r := fun i ↦ by
    fin_cases i
    · exact hr_nn 6
    · exact hr_nn 7
    · exact hr_nn 1
    · exact hr_nn 3
  have hrP_int : ∀ i : Fin 4, ∀ t ≥ 0, IntegrableOn (rPos i) (Ioc 0 t) := fun i ↦ by
    fin_cases i
    · exact hr_int 4
    · exact hr_int 5
    · exact hr_int 0
    · exact hr_int 2
  have hrN_int : ∀ i : Fin 4, ∀ t ≥ 0, IntegrableOn (rNeg i) (Ioc 0 t) := fun i ↦ by
    fin_cases i
    · exact hr_int 6
    · exact hr_int 7
    · exact hr_int 1
    · exact hr_int 3
  let Sbase : Fin 4 → ℝ → Ω₀ → ℤ := fun i t x ↦
    init i + (unitPoissonTimeChange (rPos i) t (x 0) : ℤ) -
      (unitPoissonTimeChange (rNeg i) t (x 1) : ℤ)
  have hbase : ∀ i : Fin 4, IsNonhomogeneousSkellamProcess Q (Sbase i) (init i) (rPos i) (rNeg i) :=
    fun i ↦ by
      let lams : Fin 2 → ℝ → ℝ := ![rPos i, rNeg i]
      have hl : ∀ b, ∀ r ≥ 0, 0 ≤ lams b r :=
        Fin.cases (hrP_nn i) (Fin.cases (hrN_nn i) finZeroElim)
      have hi : ∀ b, ∀ t ≥ 0, IntegrableOn (lams b) (Ioc 0 t) :=
        Fin.cases (hrP_int i) (Fin.cases (hrN_int i) finZeroElim)
      have h0 : IsNonhomogeneousPoissonProcess Q (fun t x ↦ unitPoissonTimeChange (rPos i) t (x 0))
          (rPos i) := isNonhomogeneousPoissonProcess_comp_eval hl hi 0
      have h1 : IsNonhomogeneousPoissonProcess Q (fun t x ↦ unitPoissonTimeChange (rNeg i) t (x 1))
          (rNeg i) := isNonhomogeneousPoissonProcess_comp_eval hl hi 1
      have hind01 : IndepFun (fun (x : Ω₀) (t : ℝ≥0) ↦ unitPoissonTimeChange (rPos i) t (x 0))
          (fun (x : Ω₀) (t : ℝ≥0) ↦ unitPoissonTimeChange (rNeg i) t (x 1)) Q :=
        ((iIndepFun_pi (μ := fun _ : Fin 2 ↦ unitPoissonLaw)
            fun _ ↦ aemeasurable_id).indepFun (by decide : (0 : Fin 2) ≠ 1)).comp
          (measurable_pi_iff.mpr fun t : ℝ≥0 ↦ (isNonhomogeneousPoissonProcess_unitPoissonTimeChange
            (hrP_nn i) (hrP_int i)).measurable_eval t.2)
          (measurable_pi_iff.mpr fun t : ℝ≥0 ↦ (isNonhomogeneousPoissonProcess_unitPoissonTimeChange
            (hrN_nn i) (hrN_int i)).measurable_eval t.2)
      exact isNonhomogeneousSkellamProcess_of_indep_poisson (init i) h0 h1 hind01
  let P' : Measure (Fin 4 → Ω₀) := Measure.pi fun _ : Fin 4 ↦ Q
  have hcomp : ∀ i : Fin 4, IsNonhomogeneousSkellamProcess P' (fun t ω ↦ Sbase i t (ω i))
      (init i) (rPos i) (rNeg i) := fun i ↦ isNonhomogeneousSkellamProcess_comp_eval hbase i
  have hind : iIndepFun (fun (i : Fin 4) (ω : Fin 4 → Ω₀) (t : ℝ≥0) ↦ Sbase i t (ω i)) P' :=
    (iIndepFun_pi (μ := fun _ : Fin 4 ↦ Q) fun _ ↦ aemeasurable_id).comp
      (fun i x (t : ℝ≥0) ↦ Sbase i t x) fun i ↦
        measurable_pi_iff.mpr fun t ↦ (hbase i).measurable_eval t.2
  refine ⟨Fin 4 → Ω₀, inferInstance, P', fun t ω ↦ Sbase 0 t (ω 0), fun t ω ↦ Sbase 1 t (ω 1),
    fun t ω ↦ Sbase 2 t (ω 2), fun t ω ↦ Sbase 3 t (ω 3),
    hcomp 0, hcomp 1, hcomp 2, hcomp 3, ?_⟩
  exact hind.congr fun i ↦ by fin_cases i <;> rfl

/-- Explicit increment real joint Laurent PGF and integrability for all $u \ne 0, v \ne 0$ and
$0 \le s \le t$. -/
theorem interactingSkellam_realPGF_sub
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    Integrable (fun ω ↦ u ^ (N₁ t ω - N₁ s ω) * v ^ (N₂ t ω - N₂ s ω)) P ∧
      (∫ ω, u ^ (N₁ t ω - N₁ s ω) * v ^ (N₂ t ω - N₂ s ω) ∂P) =
        Real.exp (-∫ r in Ioc s t,
          interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r u v) := by
  obtain ⟨Ω₁, _, P₁, T₁, T₂, T₃, T₄, hT₁, hT₂, hT₃, hT₄, hind⟩ :=
    exists_four_indep_skellam n₁ n₂ hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
      hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
  have := hT₁.isProbabilityMeasure
  have hid := identDistrib_interactingSkellam_sub hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
    hT₁ hT₂ hT₃ hT₄ hind hs hst
  let w : Fin 4 → ℝ := ![u, v, u * v, u * v⁻¹]
  have hw : ∀ i : Fin 4, w i ≠ 0 := fun i ↦ by
    fin_cases i <;> simp [w, hu, hv]
  let M : Fin 4 → Ω₁ → ℤ := ![fun ω ↦ T₁ t ω - T₁ s ω, fun ω ↦ T₂ t ω - T₂ s ω,
    fun ω ↦ T₃ t ω - T₃ s ω, fun ω ↦ T₄ t ω - T₄ s ω]
  have hr := fun j (r : ℝ) (hr : 0 ≤ r) ↦
    rate_nonneg hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ j hr
  have hp0 := skellam_inc_realPGF hT₁ (hr 4) (hr 6) hs hst (hw 0)
  have hp1 := skellam_inc_realPGF hT₂ (hr 5) (hr 7) hs hst (hw 1)
  have hp2 := skellam_inc_realPGF hT₃ (hr 0) (hr 1) hs hst (hw 2)
  have hp3 := skellam_inc_realPGF hT₄ (hr 2) (hr 3) hs hst (hw 3)
  have hM_int : ∀ i : Fin 4, Integrable (fun ω ↦ w i ^ M i ω) P₁ := fun i ↦ by
    fin_cases i
    · exact hp0.1
    · exact hp1.1
    · exact hp2.1
    · exact hp3.1
  have hmM : ∀ i : Fin 4, Measurable (M i) := fun i ↦ by
    have ht := hs.trans hst
    fin_cases i
    · exact (hT₁.measurable_eval ht).sub (hT₁.measurable_eval hs)
    · exact (hT₂.measurable_eval ht).sub (hT₂.measurable_eval hs)
    · exact (hT₃.measurable_eval ht).sub (hT₃.measurable_eval hs)
    · exact (hT₄.measurable_eval ht).sub (hT₄.measurable_eval hs)
  have hind_w : iIndepFun (fun i ω ↦ w i ^ M i ω) P₁ :=
    (fourSkellam_iIndepFun_inc hind hs hst).comp (fun i k ↦ w i ^ k) fun _ ↦ Measurable.of_discrete
  have hprod_eq : (fun ω ↦ u ^ ((T₁ t ω + T₃ t ω + T₄ t ω) - (T₁ s ω + T₃ s ω + T₄ s ω)) *
      v ^ ((T₂ t ω + T₃ t ω - T₄ t ω) - (T₂ s ω + T₃ s ω - T₄ s ω))) =
      fun ω ↦ ∏ i : Fin 4, w i ^ M i ω := by
    ext ω; rw [Fin.prod_univ_four]
    dsimp only [w, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [show (T₁ t ω + T₃ t ω + T₄ t ω) - (T₁ s ω + T₃ s ω + T₄ s ω) =
          (T₁ t ω - T₁ s ω) + (T₃ t ω - T₃ s ω) + (T₄ t ω - T₄ s ω) by ring,
      show (T₂ t ω + T₃ t ω - T₄ t ω) - (T₂ s ω + T₃ s ω - T₄ s ω) =
          (T₂ t ω - T₂ s ω) + (T₃ t ω - T₃ s ω) + -(T₄ t ω - T₄ s ω) by ring,
      zpow_add₀ hu, zpow_add₀ hu, zpow_add₀ hv, zpow_add₀ hv, zpow_neg, mul_zpow, mul_zpow,
      inv_zpow]
    ring
  have hprod_int : Integrable (fun ω ↦ ∏ i : Fin 4, w i ^ M i ω) P₁ := by
    refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦
      (hM_int i).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : ∀ ω, ‖∏ i : Fin 4, w i ^ M i ω‖ₑ = ∏ i : Fin 4, ‖w i ^ M i ω‖ₑ := fun ω ↦ by
      simp [Fin.prod_univ_four]
    simp_rw [hen]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun (μ := P₁) (Finset.univ : Finset (Fin 4))
      (fun i ω ↦ ‖w i ^ M i ω‖ₑ)
      (hind_w.comp (fun _ x ↦ ‖x‖ₑ) fun _ ↦ measurable_eNorm)
      (fun i ↦ (Measurable.of_discrete (f := fun k : ℤ ↦ ‖w i ^ k‖ₑ)).comp (hmM i))]
    exact ENNReal.prod_lt_top fun i _ ↦ hasFiniteIntegral_iff_eNorm.mp (hM_int i).2
  have hid_f := hid.comp (Measurable.of_discrete (f := fun p : ℤ × ℤ ↦ u ^ p.1 * v ^ p.2))
  refine ⟨hid_f.integrable_iff.mpr ?_, ?_⟩
  · simpa [Function.comp_def, hprod_eq] using hprod_int
  change ∫ ω, ((fun p : ℤ × ℤ ↦ u ^ p.1 * v ^ p.2) ∘
      fun ω ↦ (N₁ t ω - N₁ s ω, N₂ t ω - N₂ s ω)) ω ∂P = _
  rw [hid_f.integral_eq]
  change (∫ ω, u ^ ((T₁ t ω + T₃ t ω + T₄ t ω) - (T₁ s ω + T₃ s ω + T₄ s ω)) *
      v ^ ((T₂ t ω + T₃ t ω - T₄ t ω) - (T₂ s ω + T₃ s ω - T₄ s ω)) ∂P₁) = _
  rw [hprod_eq, hind_w.integral_fun_prod_eq_prod_integral fun i ↦ (hM_int i).aestronglyMeasurable]
  simp_rw [← laurentPGF_apply]
  rw [Fin.prod_univ_four]
  dsimp only [w, M, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp0 hp1 hp2 hp3 ⊢
  rw [hp0.2, hp1.2, hp2.2, hp3.2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    integral_interactingSkellamExponent_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
      hc_eta₁₂ hc_eta₂₁ hs u v]
  congr 1
  rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩
  rw [Fin.sum_univ_eight, s0, s1, s2, s3, s4, s5, s6, s7]
  have hcr : ∀ j : Fin 8, cumulativeRate
      (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) s t =
      cumulativeRate
        (fun r ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j r)
        s t := fun _ ↦ rfl
  have ha : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 0 r =
      lam₁ r * lam₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).1
  have hb : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 1 r =
      mu₁ r * mu₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.1
  have hc : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 2 r =
      lam₁ r * mu₂ r + eta₂₁ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.1
  have hd : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 3 r =
      mu₁ r * lam₂ r + eta₁₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.1
  have he : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 4 r =
      lam₁ r * delta₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.1
  have hf : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 5 r =
      delta₁ r * lam₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.1
  have hg : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 6 r =
      mu₁ r * delta₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.2.1
  have hh : ∀ r, interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ 7 r =
      delta₁ r * mu₂ r := fun r ↦ (interactingSkellamRate_eq _ _ _ _ _ _ _ _ r).2.2.2.2.2.2.2
  simp_rw [funext ha, funext hb, funext hc, funext hd, funext he, funext hf, funext hg,
    funext hh]
  simp only [zpow_one, zpow_neg_one, zpow_zero, mul_inv, inv_inv, one_mul, mul_one]
  ring

/-- Explicit marginal real joint Laurent PGF and integrability for all $u \ne 0, v \ne 0$ and
$t \ge 0$. -/
theorem interactingSkellam_realPGF_eval
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ u ^ (N₁ t ω) * v ^ (N₂ t ω)) P ∧
      (∫ ω, u ^ (N₁ t ω) * v ^ (N₂ t ω) ∂P) =
        u ^ n₁ * v ^ n₂ * Real.exp (-∫ r in Ioc 0 t,
          interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r u v) := by
  have hsub := interactingSkellam_realPGF_sub hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
    heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
    hu hv le_rfl ht
  have hae : (fun ω ↦ (u ^ n₁ * v ^ n₂) * (u ^ (N₁ t ω - N₁ 0 ω) * v ^ (N₂ t ω - N₂ 0 ω))) =ᵐ[P]
      fun ω ↦ u ^ (N₁ t ω) * v ^ (N₂ t ω) := by
    rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨_, _, h0, _⟩
    filter_upwards [h0] with ω ⟨h1, h2⟩
    rw [h1, h2, mul_mul_mul_comm, ← zpow_add₀ hu, ← zpow_add₀ hv, add_sub_cancel, add_sub_cancel]
  exact ⟨(hsub.1.const_mul (u ^ n₁ * v ^ n₂)).congr hae,
    by rw [← integral_congr_ae hae, integral_const_mul, hsub.2]⟩

/-- Characterization of stationary increments for the centered interacting Skellam process:
the increment law depends only on the lag $h \ge 0$ if and only if all eight directional jump
rates `interactingSkellamRate ... j` are constant on $[0, \infty)$. -/
theorem interactingSkellam_stationary_increments_iff
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0)) :
    (∀ s ≥ 0, ∀ h ≥ 0,
      IdentDistrib (fun ω ↦ (N₁ (s + h) ω - N₁ s ω, N₂ (s + h) ω - N₂ s ω))
        (fun ω ↦ (N₁ h ω - n₁, N₂ h ω - n₂)) P P) ↔
      ∀ j : Fin 8, ∀ s ≥ 0,
        interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s =
          interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j 0 := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨hP, hm, h0, _, _, hderiv⟩
  constructor
  · intro hstat j s hs
    have hd_s := (hderiv hs).1 j
    have hd_0 := (hderiv le_rfl).1 j
    have heq : ∀ δ ≥ 0, P.real {ω | N₁ (s + δ) ω - N₁ s ω = (interactingSkellamStep j).1 ∧
          N₂ (s + δ) ω - N₂ s ω = (interactingSkellamStep j).2} =
        P.real {ω | N₁ (0 + δ) ω - N₁ 0 ω = (interactingSkellamStep j).1 ∧
          N₂ (0 + δ) ω - N₂ 0 ω = (interactingSkellamStep j).2} := fun δ hδ ↦ by
      have hmδ := hm hδ
      have hae0 : (fun ω ↦ (N₁ δ ω - n₁, N₂ δ ω - n₂)) =ᵐ[P]
          fun ω ↦ (N₁ (0 + δ) ω - N₁ 0 ω, N₂ (0 + δ) ω - N₂ 0 ω) := by
        filter_upwards [h0] with ω ⟨h1, h2⟩; simp [h1, h2]
      have hid := (hstat s hs δ hδ).trans (IdentDistrib.of_ae_eq
        ((hmδ.1.sub measurable_const).prodMk (hmδ.2.sub measurable_const)).aemeasurable hae0)
      have hsetL : {ω | N₁ (s + δ) ω - N₁ s ω = (interactingSkellamStep j).1 ∧
          N₂ (s + δ) ω - N₂ s ω = (interactingSkellamStep j).2} =
          (fun ω ↦ (N₁ (s + δ) ω - N₁ s ω, N₂ (s + δ) ω - N₂ s ω)) ⁻¹'
            {interactingSkellamStep j} := by ext ω; simp [Prod.ext_iff]
      have hsetR : {ω | N₁ (0 + δ) ω - N₁ 0 ω = (interactingSkellamStep j).1 ∧
          N₂ (0 + δ) ω - N₂ 0 ω = (interactingSkellamStep j).2} =
          (fun ω ↦ (N₁ (0 + δ) ω - N₁ 0 ω, N₂ (0 + δ) ω - N₂ 0 ω)) ⁻¹'
            {interactingSkellamStep j} := by ext ω; simp [Prod.ext_iff]
      rw [hsetL, hsetR, measureReal_def, measureReal_def]
      exact congrArg ENNReal.toReal (hid.measure_mem_eq (measurableSet_singleton _))
    have heq_fun : (fun δ ↦ P.real {ω | N₁ (s + δ) ω - N₁ s ω = (interactingSkellamStep j).1 ∧
          N₂ (s + δ) ω - N₂ s ω = (interactingSkellamStep j).2}) =ᶠ[𝓝[Ici 0] 0]
        fun δ ↦ P.real {ω | N₁ (0 + δ) ω - N₁ 0 ω = (interactingSkellamStep j).1 ∧
          N₂ (0 + δ) ω - N₂ 0 ω = (interactingSkellamStep j).2} :=
      eventually_nhdsWithin_of_forall fun δ (hδ : 0 ≤ δ) ↦ heq δ hδ
    have hd_s' : HasDerivWithinAt
        (fun δ ↦ P.real {ω | N₁ (0 + δ) ω - N₁ 0 ω = (interactingSkellamStep j).1 ∧
          N₂ (0 + δ) ω - N₂ 0 ω = (interactingSkellamStep j).2})
        (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j s) (Ici 0) 0 :=
      hd_s.congr_of_eventuallyEq heq_fun.symm (heq 0 le_rfl).symm
    have hne : (𝓝[Ici (0 : ℝ) \ {0}] 0).NeBot := by
      have hI : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
      rw [hI]; exact nhdsWithin_Ioi_neBot le_rfl
    exact tendsto_nhds_unique (hasDerivWithinAt_iff_tendsto_slope.mp hd_s')
      (hasDerivWithinAt_iff_tendsto_slope.mp hd_0)
  · intro hconst s hs h hh
    have hm1 := hm (by linarith : 0 ≤ s + h)
    have hm2 := hm hs
    have hmh := hm hh
    have hmL : Measurable (fun ω ↦ ![N₁ (s + h) ω - N₁ s ω, N₂ (s + h) ω - N₂ s ω]) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases (hm1.1.sub hm2.1) (Fin.cases (hm1.2.sub hm2.2)
        finZeroElim) i
    have hmR : Measurable (fun ω ↦ ![N₁ h ω - n₁, N₂ h ω - n₂]) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases (hmh.1.sub measurable_const)
        (Fin.cases (hmh.2.sub measurable_const) finZeroElim) i
    have hid_vec : IdentDistrib (fun ω ↦ ![N₁ (s + h) ω - N₁ s ω, N₂ (s + h) ω - N₂ s ω])
        (fun ω ↦ ![N₁ h ω - n₁, N₂ h ω - n₂]) P P :=
      identDistrib_of_mvComplexLaurentPGF_sphere_eq hmL.aemeasurable hmR.aemeasurable
        fun z hz ↦ by
          have hz0 := hz 0; have hz1 := hz 1
          rw [mvComplexLaurentPGF_apply, mvComplexLaurentPGF_apply]
          simp_rw [Fin.prod_univ_two, Matrix.cons_val_one, Matrix.cons_val_zero]
          have hL := interactingSkellam_complexPGF_sub hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂
            hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ hz0 hz1 hs (by linarith : s ≤ s + h)
          have hR := interactingSkellam_complexPGF_sub hproc hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂
            hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁ hz0 hz1 le_rfl hh
          have haeR : (fun ω ↦ z 0 ^ (N₁ h ω - n₁) * z 1 ^ (N₂ h ω - n₂)) =ᵐ[P]
              fun ω ↦ z 0 ^ (N₁ h ω - N₁ 0 ω) * z 1 ^ (N₂ h ω - N₂ 0 ω) := by
            filter_upwards [h0] with ω ⟨h1, h2⟩; rw [h1, h2]
          rw [hL, integral_congr_ae haeR, hR,
            integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
              hc_delta₂ hc_eta₁₂ hc_eta₂₁ hs (z 0) (z 1),
            integral_interactingSkellamExponentComplex_eq hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁
              hc_delta₂ hc_eta₁₂ hc_eta₂₁ le_rfl (z 0) (z 1)]
          congr 2
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hint_eq : cumulativeRate
              (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) s (s + h) =
              cumulativeRate
                (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j) 0 h := by
            have hc_s : Set.EqOn
                (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j)
                (fun _ ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j 0)
                (Ioc s (s + h)) := fun r hr ↦ hconst j r (hs.trans hr.1.le)
            have hc_0 : Set.EqOn
                (interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j)
                (fun _ ↦ interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ j 0)
                (Ioc 0 h) := fun r hr ↦ hconst j r hr.1.le
            rw [cumulativeRate_def, cumulativeRate_def,
              setIntegral_congr_fun measurableSet_Ioc hc_s,
              setIntegral_congr_fun measurableSet_Ioc hc_0, setIntegral_const, setIntegral_const,
              Real.volume_real_Ioc_of_le (by linarith : s ≤ s + h),
              Real.volume_real_Ioc_of_le hh, add_sub_cancel_left, sub_zero]
          rw [hint_eq]
    exact hid_vec.comp (Measurable.of_discrete (f := fun v : Fin 2 → ℤ ↦ (v 0, v 1)))

/-- Constant-rate interacting Skellam processes have stationary increments `(N₁ - n₁, N₂ - n₂)`, and
when `n₁ = n₂ = 0` the process `(N₁, N₂)` itself has stationary increments. -/
theorem interactingSkellam_stationary_of_const_rates
    (lam₁₀ lam₂₀ mu₁₀ mu₂₀ delta₁₀ delta₂₀ eta₁₂₀ eta₂₁₀ : ℝ)
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      (fun _ ↦ lam₁₀) (fun _ ↦ lam₂₀) (fun _ ↦ mu₁₀) (fun _ ↦ mu₂₀)
      (fun _ ↦ delta₁₀) (fun _ ↦ delta₂₀) (fun _ ↦ eta₁₂₀) (fun _ ↦ eta₂₁₀)) :
    (∀ s ≥ 0, ∀ h ≥ 0,
      IdentDistrib (fun ω ↦ (N₁ (s + h) ω - N₁ s ω, N₂ (s + h) ω - N₂ s ω))
        (fun ω ↦ (N₁ h ω - n₁, N₂ h ω - n₂)) P P) ∧
      (n₁ = 0 → n₂ = 0 → ∀ s ≥ 0, ∀ h ≥ 0,
        IdentDistrib (fun ω ↦ (N₁ (s + h) ω - N₁ s ω, N₂ (s + h) ω - N₂ s ω))
          (fun ω ↦ (N₁ h ω, N₂ h ω)) P P) := by
  have hst := (interactingSkellam_stationary_increments_iff hproc continuousOn_const
    continuousOn_const continuousOn_const continuousOn_const continuousOn_const continuousOn_const
    continuousOn_const continuousOn_const).mpr fun j s _ ↦ by fin_cases j <;> rfl
  refine ⟨hst, fun hn₁ hn₂ s hs h hh ↦ ?_⟩
  simpa [hn₁, hn₂] using hst s hs h hh

/-- Swapping components `(N₁, N₂) ↦ (N₂, N₁)` exchanges indices `(1 ↔ 2)` across all parameters. -/
theorem IsInteractingSkellamProcess.swap
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁) :
    IsInteractingSkellamProcess P N₂ N₁ n₂ n₁
      lam₂ lam₁ mu₂ mu₁ delta₂ delta₁ eta₂₁ eta₁₂ := by
  rcases (isInteractingSkellamProcess_iff P N₁ N₂ n₁ n₂
    lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁).mp hproc with
    ⟨hP, hm, h0, hind, hleft, hderiv⟩
  rw [isInteractingSkellamProcess_iff]
  refine ⟨hP, fun t ht ↦ ⟨(hm ht).2, (hm ht).1⟩, h0.mono fun _ hω ↦ ⟨hω.2, hω.1⟩, ?_, ?_, ?_⟩
  · intro k grid hmono
    exact ((hind k grid hmono).comp (fun _ ↦ Prod.swap) fun _ ↦ measurable_swap).congr
      fun i ↦ Eventually.of_forall fun ω ↦ rfl
  · intro t ht
    refine (hleft ht).congr (fun s ↦ ?_)
    congr 1; ext ω; simp [or_comm]
  · intro t ht
    let σ : Fin 8 → Fin 8 := ![0, 1, 3, 2, 5, 4, 7, 6]
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hj := (hderiv ht).1 (σ j)
      have hset : ∀ δ,
          {ω | N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep j).1 ∧
            N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep j).2} =
          {ω | N₁ (t + δ) ω - N₁ t ω = (interactingSkellamStep (σ j)).1 ∧
            N₂ (t + δ) ω - N₂ t ω = (interactingSkellamStep (σ j)).2} := fun δ ↦ by
        ext ω
        fin_cases j <;> rcases interactingSkellamStep_eq with ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ <;>
          simp [σ, s0, s1, s2, s3, s4, s5, s6, s7, and_comm]
      have hrate : interactingSkellamRate lam₂ lam₁ mu₂ mu₁ delta₂ delta₁ eta₂₁ eta₁₂ j t =
          interactingSkellamRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ (σ j) t := by
        rcases interactingSkellamRate_eq lam₂ lam₁ mu₂ mu₁ delta₂ delta₁ eta₂₁ eta₁₂ t with
          ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩
        rcases interactingSkellamRate_eq lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t with
          ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩
        match j with
        | 0 => rw [a0, show σ 0 = 0 from rfl, b0]; ring
        | 1 => rw [a1, show σ 1 = 1 from rfl, b1]; ring
        | 2 => rw [a2, show σ 2 = 3 from rfl, b3]; ring
        | 3 => rw [a3, show σ 3 = 2 from rfl, b2]; ring
        | 4 => rw [a4, show σ 4 = 5 from rfl, b5]; ring
        | 5 => rw [a5, show σ 5 = 4 from rfl, b4]; ring
        | 6 => rw [a6, show σ 6 = 7 from rfl, b7]; ring
        | 7 => rw [a7, show σ 7 = 6 from rfl, b6]; ring
      simpa only [hset, hrate] using hj
    · have h0d := (hderiv ht).2
      have hset : ∀ δ, {ω | N₂ (t + δ) ω = N₂ t ω ∧ N₁ (t + δ) ω = N₁ t ω} =
          {ω | N₁ (t + δ) ω = N₁ t ω ∧ N₂ (t + δ) ω = N₂ t ω} := fun δ ↦ by
        ext ω; simp [and_comm]
      have hrate : interactingSkellamTotalRate lam₂ lam₁ mu₂ mu₁ delta₂ delta₁ eta₂₁ eta₁₂ t =
          interactingSkellamTotalRate lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ t := by
        rw [interactingSkellamTotalRate_eq, interactingSkellamTotalRate_eq]; ring
      simpa only [hset, hrate] using h0d

/-- Marginal upward jump rate $\bar{\lambda}_1 = \lambda_1(\lambda_2 + \mu_2 + \delta_2) +
\eta_{21}$ of the first component $N_1$. -/
def interactingSkellamMarginalRate₁Pos (lam₁ lam₂ mu₂ delta₂ eta₂₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  lam₁ s * (lam₂ s + mu₂ s + delta₂ s) + eta₂₁ s

/-- Marginal downward jump rate $\bar{\mu}_1 = \mu_1(\lambda_2 + \mu_2 + \delta_2) + \eta_{12}$
of the first component $N_1$. -/
def interactingSkellamMarginalRate₁Neg (mu₁ lam₂ mu₂ delta₂ eta₁₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  mu₁ s * (lam₂ s + mu₂ s + delta₂ s) + eta₁₂ s

/-- Marginal upward jump rate $\bar{\lambda}_2 = \lambda_2(\lambda_1 + \mu_1 + \delta_1) +
\eta_{12}$ of the second component $N_2$. -/
def interactingSkellamMarginalRate₂Pos (lam₂ lam₁ mu₁ delta₁ eta₁₂ : ℝ → ℝ) (s : ℝ) : ℝ :=
  lam₂ s * (lam₁ s + mu₁ s + delta₁ s) + eta₁₂ s

/-- Marginal downward jump rate $\bar{\mu}_2 = \mu_2(\lambda_1 + \mu_1 + \delta_1) + \eta_{21}$
of the second component $N_2$. -/
def interactingSkellamMarginalRate₂Neg (mu₂ lam₁ mu₁ delta₁ eta₂₁ : ℝ → ℝ) (s : ℝ) : ℝ :=
  mu₂ s * (lam₁ s + mu₁ s + delta₁ s) + eta₂₁ s

/-- The first component $N_1$ is a classical non-homogeneous Skellam process with rate functions
$\bar{\lambda}_1 = \lambda_1(\lambda_2 + \mu_2 + \delta_2) + \eta_{21}$ and
$\bar{\mu}_1 = \mu_1(\lambda_2 + \mu_2 + \delta_2) + \eta_{12}$. -/
theorem IsInteractingSkellamProcess.marginal_fst
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0)) :
    IsNonhomogeneousSkellamProcess P N₁ n₁
      (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁)
      (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) := by
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨hP, hm, h0, hind, _⟩
  rw [isNonhomogeneousSkellamProcess_iff]
  refine ⟨hP, fun _ ht ↦ (hm ht).1, h0.mono fun _ h ↦ h.1, ?_, ?_⟩
  · intro k grid hmono
    exact (hind k grid hmono).comp (fun _ ↦ Prod.fst) fun _ ↦ measurable_fst
  · intro s t hs hst
    have hsub : AEMeasurable (fun ω ↦ N₁ t ω - N₁ s ω) P :=
      ((hm (hs.trans hst)).1.sub (hm hs).1).aemeasurable
    have hp_nn : 0 ≤ cumulativeRate
        (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) s t :=
      cumulativeRate_nonneg_of_nonnegOn (fun r hr ↦ add_nonneg
        (mul_nonneg (hlam₁ r hr) (add_nonneg (add_nonneg (hlam₂ r hr) (hmu₂ r hr))
          (hdelta₂ r hr))) (heta₂₁ r hr)) hs t
    have hn_nn : 0 ≤ cumulativeRate
        (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) s t :=
      cumulativeRate_nonneg_of_nonnegOn (fun r hr ↦ add_nonneg
        (mul_nonneg (hmu₁ r hr) (add_nonneg (add_nonneg (hlam₂ r hr) (hmu₂ r hr))
          (hdelta₂ r hr))) (heta₁₂ r hr)) hs t
    refine hasLaw_skellamMeasure_of_laurentPGF_eqOn_Ioo hsub _ _ (a := 1 / 2) (b := 2)
      (by norm_num) (by norm_num) (by norm_num) fun u hu ↦ ?_
    have hu_ne : u ≠ 0 := (by linarith [hu.1] : 0 < u).ne'
    have hpgf := (interactingSkellam_realPGF_sub hproc hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂
      heta₁₂ heta₂₁ hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
      hu_ne one_ne_zero hs hst).2
    rw [laurentPGF_apply]
    simp_rw [one_zpow, mul_one] at hpgf
    rw [hpgf, laurentPGF_skellamMeasure _ _ hu_ne, Real.coe_toNNReal _ hp_nn,
      Real.coe_toNNReal _ hn_nn]
    congr 1
    have hc_pos : ContinuousOn (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁)
        (Ici 0) :=
      (hc_lam₁.mul ((hc_lam₂.add hc_mu₂).add hc_delta₂)).add hc_eta₂₁
    have hc_neg : ContinuousOn (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂)
        (Ici 0) :=
      (hc_mu₁.mul ((hc_lam₂.add hc_mu₂).add hc_delta₂)).add hc_eta₁₂
    have hint_R : IntegrableOn (fun r ↦ interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂
        eta₁₂ eta₂₁ r u 1) (Ioc s t) := by
      simp_rw [interactingSkellamExponent_def]
      exact integrable_finsetSum _ fun j _ ↦ ((integrableOn_Ioc_of_continuousOn_Ici
        (interactingSkellamRate_continuousOn hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂
          hc_eta₁₂ hc_eta₂₁ j) t).mono_set (Ioc_subset_Ioc_left hs)).mul_const _
    have hint_pos : IntegrableOn (fun r ↦ interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂
        eta₂₁ r * (1 - u)) (Ioc s t) :=
      ((integrableOn_Ioc_of_continuousOn_Ici hc_pos t).mono_set
        (Ioc_subset_Ioc_left hs)).mul_const _
    have hint_neg : IntegrableOn (fun r ↦ interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂
        eta₁₂ r * (1 - u⁻¹)) (Ioc s t) :=
      ((integrableOn_Ioc_of_continuousOn_Ici hc_neg t).mono_set
        (Ioc_subset_Ioc_left hs)).mul_const _
    have hpt : Set.EqOn
        (fun r ↦ interactingSkellamExponent lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁ r u 1)
        (fun r ↦ interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁ r * (1 - u) +
          interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂ r * (1 - u⁻¹))
        (Ioc s t) := fun r _ ↦ by
      dsimp only
      rw [interactingSkellamExponent_eq]
      dsimp only [interactingSkellamMarginalRate₁Pos, interactingSkellamMarginalRate₁Neg]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, integral_add hint_pos hint_neg,
      integral_mul_const, integral_mul_const, ← cumulativeRate_def, ← cumulativeRate_def]
    ring

/-- The second component $N_2$ is a classical non-homogeneous Skellam process with rate functions
$\bar{\lambda}_2 = \lambda_2(\lambda_1 + \mu_1 + \delta_1) + \eta_{12}$ and
$\bar{\mu}_2 = \mu_2(\lambda_1 + \mu_1 + \delta_1) + \eta_{21}$. -/
theorem IsInteractingSkellamProcess.marginal_snd
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0)) :
    IsNonhomogeneousSkellamProcess P N₂ n₂
      (interactingSkellamMarginalRate₂Pos lam₂ lam₁ mu₁ delta₁ eta₁₂)
      (interactingSkellamMarginalRate₂Neg mu₂ lam₁ mu₁ delta₁ eta₂₁) :=
  hproc.swap.marginal_fst hlam₂ hlam₁ hmu₂ hmu₁ hdelta₂ hdelta₁ heta₂₁ heta₁₂
    hc_lam₂ hc_lam₁ hc_mu₂ hc_mu₁ hc_delta₂ hc_delta₁ hc_eta₂₁ hc_eta₁₂

/-- Marginal Laurent PGF `(2.6)` of $N_1(t)$ for any $u \ne 0$ and $t \ge 0$ (with initial prefactor
$u^{n_1}$, coinciding with `(2.6)` when $n_1 = 0$). -/
theorem interactingSkellam_marginal_fst_laurentPGF
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t) {u : ℝ} (hu : u ≠ 0) :
    laurentPGF (N₁ t) P u =
      u ^ n₁ * Real.exp (-(cumulativeRate
          (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) 0 t * (1 - u) +
        cumulativeRate
          (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) 0 t * (1 - u⁻¹))) :=
  (hproc.marginal_fst hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁ hc_lam₁ hc_lam₂
    hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁).laurentPGF_eval
    (fun r hr ↦ add_nonneg (mul_nonneg (hlam₁ r hr) (add_nonneg (add_nonneg (hlam₂ r hr)
      (hmu₂ r hr)) (hdelta₂ r hr))) (heta₂₁ r hr))
    (fun r hr ↦ add_nonneg (mul_nonneg (hmu₁ r hr) (add_nonneg (add_nonneg (hlam₂ r hr)
      (hmu₂ r hr)) (hdelta₂ r hr))) (heta₁₂ r hr)) ht hu

/-- Marginal Bessel PMF `(2.7)` for $P(N_1(t) = m)$ whenever the integrated marginal rates are
strictly positive. -/
theorem interactingSkellam_marginal_fst_besselI
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < cumulativeRate
      (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) 0 t)
    (hneg : 0 < cumulativeRate
      (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) 0 t)
    (m : ℤ) :
    P.real {ω | N₁ t ω = m} =
      Real.exp (-(cumulativeRate
          (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) 0 t +
        cumulativeRate
          (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) 0 t)) *
        (Real.sqrt (cumulativeRate
            (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) 0 t /
          cumulativeRate
            (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) 0 t)) ^ (m - n₁) *
        Real.besselI ((m - n₁ : ℤ) : ℝ)
          (2 * Real.sqrt (cumulativeRate
              (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) 0 t *
            cumulativeRate
              (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) 0 t)) := by
  have hm := hproc.marginal_fst hlam₁ hlam₂ hmu₁ hmu₂ hdelta₁ hdelta₂ heta₁₂ heta₂₁
    hc_lam₁ hc_lam₂ hc_mu₁ hc_mu₂ hc_delta₁ hc_delta₂ hc_eta₁₂ hc_eta₂₁
  have hlaw := hm.hasLaw_sub_init ht
  rcases (isInteractingSkellamProcess_iff ..).mp hproc with ⟨_, hmeasN, _⟩
  have hmeas : Measurable (fun ω ↦ N₁ t ω - n₁) := (hmeasN ht).1.sub measurable_const
  let rPos := cumulativeRate
    (interactingSkellamMarginalRate₁Pos lam₁ lam₂ mu₂ delta₂ eta₂₁) 0 t
  let rNeg := cumulativeRate
    (interactingSkellamMarginalRate₁Neg mu₁ lam₂ mu₂ delta₂ eta₁₂) 0 t
  have hprob : P.real {ω | N₁ t ω = m} =
      (TauCeti.Probability.skellamMeasure rPos.toNNReal rNeg.toNNReal).real {m - n₁} := by
    rw [show {ω | N₁ t ω = m} = (fun ω ↦ N₁ t ω - n₁) ⁻¹' {m - n₁} by
      ext ω; simp [sub_eq_iff_eq_add], measureReal_def, measureReal_def, ← hlaw.map_eq,
      Measure.map_apply hmeas (measurableSet_singleton _)]
  rw [hprob, skellamMeasure_real_singleton_eq_besselI (Real.toNNReal_pos.mpr hpos)
    (Real.toNNReal_pos.mpr hneg), Real.coe_toNNReal _ hpos.le, Real.coe_toNNReal _ hneg.le]

/-- Marginal Bessel PMF `(2.7)` for $P(N_2(t) = n)$. -/
theorem interactingSkellam_marginal_snd_besselI
    (hproc : IsInteractingSkellamProcess P N₁ N₂ n₁ n₂
      lam₁ lam₂ mu₁ mu₂ delta₁ delta₂ eta₁₂ eta₂₁)
    (hlam₁ : ∀ r ≥ 0, 0 ≤ lam₁ r) (hlam₂ : ∀ r ≥ 0, 0 ≤ lam₂ r)
    (hmu₁ : ∀ r ≥ 0, 0 ≤ mu₁ r) (hmu₂ : ∀ r ≥ 0, 0 ≤ mu₂ r)
    (hdelta₁ : ∀ r ≥ 0, 0 ≤ delta₁ r) (hdelta₂ : ∀ r ≥ 0, 0 ≤ delta₂ r)
    (heta₁₂ : ∀ r ≥ 0, 0 ≤ eta₁₂ r) (heta₂₁ : ∀ r ≥ 0, 0 ≤ eta₂₁ r)
    (hc_lam₁ : ContinuousOn lam₁ (Ici 0)) (hc_lam₂ : ContinuousOn lam₂ (Ici 0))
    (hc_mu₁ : ContinuousOn mu₁ (Ici 0)) (hc_mu₂ : ContinuousOn mu₂ (Ici 0))
    (hc_delta₁ : ContinuousOn delta₁ (Ici 0)) (hc_delta₂ : ContinuousOn delta₂ (Ici 0))
    (hc_eta₁₂ : ContinuousOn eta₁₂ (Ici 0)) (hc_eta₂₁ : ContinuousOn eta₂₁ (Ici 0))
    {t : ℝ} (ht : 0 ≤ t)
    (hpos : 0 < cumulativeRate
      (interactingSkellamMarginalRate₂Pos lam₂ lam₁ mu₁ delta₁ eta₁₂) 0 t)
    (hneg : 0 < cumulativeRate
      (interactingSkellamMarginalRate₂Neg mu₂ lam₁ mu₁ delta₁ eta₂₁) 0 t)
    (n : ℤ) :
    P.real {ω | N₂ t ω = n} =
      Real.exp (-(cumulativeRate
          (interactingSkellamMarginalRate₂Pos lam₂ lam₁ mu₁ delta₁ eta₁₂) 0 t +
        cumulativeRate
          (interactingSkellamMarginalRate₂Neg mu₂ lam₁ mu₁ delta₁ eta₂₁) 0 t)) *
        (Real.sqrt (cumulativeRate
            (interactingSkellamMarginalRate₂Pos lam₂ lam₁ mu₁ delta₁ eta₁₂) 0 t /
          cumulativeRate
            (interactingSkellamMarginalRate₂Neg mu₂ lam₁ mu₁ delta₁ eta₂₁) 0 t)) ^ (n - n₂) *
        Real.besselI ((n - n₂ : ℤ) : ℝ)
          (2 * Real.sqrt (cumulativeRate
              (interactingSkellamMarginalRate₂Pos lam₂ lam₁ mu₁ delta₁ eta₁₂) 0 t *
            cumulativeRate
              (interactingSkellamMarginalRate₂Neg mu₂ lam₁ mu₁ delta₁ eta₂₁) 0 t)) :=
  interactingSkellam_marginal_fst_besselI hproc.swap hlam₂ hlam₁ hmu₂ hmu₁ hdelta₂ hdelta₁
    heta₂₁ heta₁₂ hc_lam₂ hc_lam₁ hc_mu₂ hc_mu₁ hc_delta₂ hc_delta₁ hc_eta₂₁ hc_eta₁₂ ht hpos hneg n

end DecompositionAndMarginals

end Papers.arxiv_2510_12531
