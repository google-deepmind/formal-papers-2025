module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2503_23221.Kolmogorov

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Kolmogorov Transport PDE and Semigroup Identification (`arXiv:2503.23221`, §2.2)

Formalizes the time continuity, Kolmogorov transport differential equation
`\partial_t z(t, r, \nu) = \mathcal{U} z(t, r, \nu)`, Remark 1 infinitesimal
generator identification, Banach-space semigroup identification
`\mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] = (\mathcal{P}_t f)(r, \nu)`, and Chapman–Kolmogorov
semigroup property `\mathcal{P}_{s+t} = \mathcal{P}_s \mathcal{P}_t` from Section 2.2 of
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **Time regularity and Kolmogorov PDE**: `continuous_pdmpExpectation_time`,
  `hasDerivWithinAt_pdmpExpectation_nonneg`, `hasDerivAt_pdmpExpectation`,
  `hasDerivWithinAt_pdmpExpectation_zero`.
- **Generator and Markov semigroup identification**:
  `infinitesimalGenerator_pdmpExpectation_eq`, `pdmpExpectation_eq_pdmpSemigroupCLM`,
  `pdmpExpectation_add`.

## Source correspondence

- Remark 1 (Eq. (3)) and Eq. (8):
  `\mathcal{U} f(r, \nu) = \lim_{t \to 0^+} (P_t f(r, \nu) - f(r, \nu)) / t`.
- Eq. (10): conditional expectation
  `z(t, r, \nu) = \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] = (\mathcal{P}_t f)(r, \nu)` solves
  `\partial_t z(t, r, \nu) = \mathcal{U} z(t, r, \nu)`, `z(0, r, \nu) = f(r, \nu)`, and
  satisfies `\mathcal{P}_{s+t} = \mathcal{P}_s \mathcal{P}_t`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_23221

section KolmogorovPDEAndSemigroup

/-- Continuity in time `t \mapsto \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]` on `\mathbb{R}`. -/
theorem continuous_pdmpExpectation_time {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (r : ℝ) (ν : K) :
    Continuous (fun t : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f t r ν) := by
  let g : ℝ → ℝ := fun u ↦ (lam ν * Real.exp (lam ν * u)) *
    (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
      pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j))
  have hg_meas : Measurable g := by
    refine (measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id))).mul ?_
    refine Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul ?_
    rw [show (fun u : ℝ ↦ ∫ ρ in Set.Icc (0 : ℝ) 1,
        pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)) =
        fun u : ℝ ↦ ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j) from
      funext fun u ↦ (integral_eq_setIntegral_Icc (hG_supp j) _).symm]
    exact measurable_integral_pdmpExpectation_update lam hlam Q hQ G hG hG_supp f r j
  have hg_bdd : ∀ a b : ℝ, ∀ u ∈ Set.uIcc a b,
      |g u| ≤ lam ν * Real.exp (lam ν * max a b) * ‖f‖ := by
    intro a b u hu
    have hu_le : u ≤ max a b :=
      (Set.uIcc_subset_Icc ⟨min_le_left a b, le_max_left a b⟩
        ⟨min_le_right a b, le_max_right a b⟩ hu).2
    have hsum_le : |∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)| ≤ ‖f‖ := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc ∑ j : K, |Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
            pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)|
          ≤ ∑ j : K, Q ν j * ‖f‖ := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)]
            refine mul_le_mul_of_nonneg_left ?_ (Matrix.nonneg_of_mem_rowStochastic hQ)
            rw [← integral_eq_setIntegral_Icc (hG_supp j)]
            refine abs_integral_le_integral_abs.trans ?_
            exact (integral_mono
              (integrable_abs_pdmpExpectation_update lam hlam Q hQ G hG hG_supp f u r j)
              (integrable_const ‖f‖)
              (fun ρ ↦ pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _)).trans_eq (by simp)
        _ = ‖f‖ := by
            rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ ν, one_mul]
    rw [abs_mul, abs_of_nonneg (mul_nonneg (hlam ν).le (Real.exp_pos _).le)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu_le (hlam ν).le)) (hlam ν).le)
      hsum_le (abs_nonneg _) (mul_nonneg (hlam ν).le (Real.exp_pos _).le)
  have hg_int : ∀ a b : ℝ, IntervalIntegrable g volume a b := by
    intro a b
    rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound measure_Ioc_lt_top hg_meas.aestronglyMeasurable
      (lam ν * Real.exp (lam ν * max a b) * ‖f‖) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
    rw [Real.norm_eq_abs]
    exact hg_bdd a b u (Set.Ioc_subset_Icc_self hu)
  let F : ℝ → ℝ := fun t ↦ Real.exp (-(lam ν * t)) * (extendPDMPObs f r ν + ∫ u in (0 : ℝ)..t, g u)
  have hF_cont : Continuous F :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
      (continuous_const.add (intervalIntegral.continuous_primitive hg_int 0))
  have h_nonneg : ContinuousOn (fun t : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f t r ν)
      (Set.Ici 0) := by
    refine hF_cont.continuousOn.congr fun t ht ↦ ?_
    rw [pdmpExpectation_renewal_eq lam hlam Q hQ G hG hG_supp f ht r ν]
    have hexp_eq : (∫ u in (0 : ℝ)..t, (lam ν * Real.exp (-(lam ν * (t - u)))) *
        (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
          pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j))) =
        Real.exp (-(lam ν * t)) * ∫ u in (0 : ℝ)..t, g u := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun u _ ↦ ?_)
      dsimp only [g]
      have harg : -(lam ν * (t - u)) = -(lam ν * t) + lam ν * u := by ring
      rw [harg, Real.exp_add]
      ring
    rw [hexp_eq]
    ring
  have h_nonpos : ContinuousOn (fun t : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f t r ν)
      (Set.Iic 0) :=
    continuousOn_const.congr fun t ht ↦
      pdmpExpectation_of_nonpos lam hlam Q hQ G hG hG_supp f ht r ν
  rw [← continuousOn_univ, ← Set.Iic_union_Ici]
  exact h_nonpos.union_of_isClosed h_nonneg isClosed_Iic isClosed_Ici

/-- Right/within derivative of `t \mapsto \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)]` on `[0, \infty)`
(Eq. (10)):
`\partial_t \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] =`
`\mathcal{U}(\mathbb{E}_{(\cdot,\cdot)}[f(R_t, \nu_t)])(r, \nu)`
for all `t \ge 0` (including `t = 0`). -/
theorem hasDerivWithinAt_pdmpExpectation_nonneg {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f u r ν)
      (pdmpGenerator lam Q G (fun r' ν' ↦ pdmpExpectation lam hlam Q hQ G hG f t r' ν') r ν)
      (Set.Ici 0) t := by
  let J : ℝ → ℝ := fun u ↦ ∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
    pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)
  have hJ_cont : Continuous J := by
    refine continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul ?_
    rw [show (fun u : ℝ ↦ ∫ ρ in Set.Icc (0 : ℝ) 1,
        pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j)) =
        fun u : ℝ ↦ ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r ρ) j ∂(G j) from
      funext fun u ↦ (integral_eq_setIntegral_Icc (hG_supp j) _).symm]
    refine continuous_of_dominated (bound := fun _ ↦ ‖f‖) ?_ ?_ (integrable_const ‖f‖) ?_
    · intro u
      exact (measurable_pdmpExpectation_comp lam hlam Q hQ G hG hG_supp f j measurable_const
        (measurable_const.add (measurable_id.mul measurable_const))).aestronglyMeasurable
    · intro u
      exact ae_of_all _ fun ρ ↦ by simpa using pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _
    · refine ae_of_all _ fun ρ ↦
        continuous_pdmpExpectation_time lam hlam Q hQ G hG hG_supp f (recordUpdate r ρ) j
  let g : ℝ → ℝ := fun u ↦ (lam ν * Real.exp (lam ν * u)) * J u
  have hg_cont : Continuous g :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
      hJ_cont
  let F : ℝ → ℝ := fun u ↦ Real.exp (-(lam ν * u)) * (extendPDMPObs f r ν + ∫ s in (0 : ℝ)..u, g s)
  have hF_deriv : HasDerivAt F (-lam ν * F t + lam ν * J t) t := by
    have hint_deriv : HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, g s) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
        (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    have hexp_deriv : HasDerivAt (fun u ↦ Real.exp (-(lam ν * u)))
        (-lam ν * Real.exp (-(lam ν * t))) t := by
      have h1 := ((hasDerivAt_id t).const_mul (lam ν)).neg.exp
      simpa [Function.comp_def, mul_comm] using h1
    have hmul := hexp_deriv.mul (hint_deriv.const_add (extendPDMPObs f r ν))
    convert hmul using 1
    dsimp only [F, g]
    have hexp_cancel : Real.exp (-(lam ν * t)) * (lam ν * Real.exp (lam ν * t) * J t) =
        lam ν * J t := by
      rw [← mul_assoc, ← mul_assoc, mul_comm (Real.exp (-(lam ν * t))) (lam ν), mul_assoc (lam ν),
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    rw [mul_add, hexp_cancel]
    ring
  have hF_eq : ∀ u ∈ Set.Ici (0 : ℝ),
      pdmpExpectation lam hlam Q hQ G hG f u r ν = F u := by
    intro u hu
    rw [pdmpExpectation_renewal_eq lam hlam Q hQ G hG hG_supp f hu r ν]
    have hexp_eq : (∫ s in (0 : ℝ)..u, (lam ν * Real.exp (-(lam ν * (u - s)))) *
        (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
          pdmpExpectation lam hlam Q hQ G hG f s (recordUpdate r ρ) j ∂(G j))) =
        Real.exp (-(lam ν * u)) * ∫ s in (0 : ℝ)..u, g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s _ ↦ ?_)
      dsimp only [g, J]
      have harg : -(lam ν * (u - s)) = -(lam ν * u) + lam ν * s := by ring
      rw [harg, Real.exp_add]
      ring
    rw [hexp_eq]
    dsimp only [F]
    ring
  have hgen_eq : -lam ν * F t + lam ν * J t =
      pdmpGenerator lam Q G (fun r' ν' ↦ pdmpExpectation lam hlam Q hQ G hG f t r' ν') r ν := by
    rw [← hF_eq t ht, pdmpGenerator_apply]
    have hG_real : ∀ j : K, (G j).real (Set.Icc (0 : ℝ) 1) = 1 := by
      intro j
      have hprob : IsProbabilityMeasure (G j) := hG j
      have huniv := measure_univ (μ := G j)
      rw [← Set.union_compl_self (Set.Icc (0 : ℝ) 1),
        measure_union disjoint_compl_right measurableSet_Icc.compl, hG_supp j, add_zero] at huniv
      rw [Measure.real_def, huniv, ENNReal.toReal_one]
    have hconst_int : ∀ j : K, (∫ _ in Set.Icc (0 : ℝ) 1,
        pdmpExpectation lam hlam Q hQ G hG f t r ν ∂(G j)) =
        pdmpExpectation lam hlam Q hQ G hG f t r ν := by
      intro j
      rw [setIntegral_const, hG_real j, one_smul]
    have hint_sub : ∀ j : K,
        (∫ ρ in Set.Icc (0 : ℝ) 1,
          (pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j -
            pdmpExpectation lam hlam Q hQ G hG f t r ν) ∂(G j)) =
        (∫ ρ in Set.Icc (0 : ℝ) 1,
          pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j ∂(G j)) -
        pdmpExpectation lam hlam Q hQ G hG f t r ν := by
      intro j
      have h1 : IntegrableOn (fun ρ ↦ pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j)
          (Set.Icc (0 : ℝ) 1) (G j) := by
        refine Integrable.integrableOn (Integrable.of_bound ?_ ‖f‖ (ae_of_all _ fun ρ ↦ by
          simpa using pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _))
        exact (measurable_pdmpExpectation_comp lam hlam Q hQ G hG hG_supp f j measurable_const
          (measurable_const.add (measurable_id.mul measurable_const))).aestronglyMeasurable
      rw [integral_sub h1 integrableOn_const, hconst_int j]
    have hsum_eq : (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        (pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j -
          pdmpExpectation lam hlam Q hQ G hG f t r ν) ∂(G j)) =
        (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
          pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j ∂(G j)) -
        pdmpExpectation lam hlam Q hQ G hG f t r ν := by
      calc (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
            (pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j -
              pdmpExpectation lam hlam Q hQ G hG f t r ν) ∂(G j))
          = ∑ j : K, (Q ν j * (∫ ρ in Set.Icc (0 : ℝ) 1,
              pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j ∂(G j)) -
              Q ν j * pdmpExpectation lam hlam Q hQ G hG f t r ν) := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [hint_sub j, mul_sub]
        _ = (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
              pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j ∂(G j)) -
            (∑ j : K, Q ν j) * pdmpExpectation lam hlam Q hQ G hG f t r ν := by
              rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
        _ = (∑ j : K, Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
              pdmpExpectation lam hlam Q hQ G hG f t (recordUpdate r ρ) j ∂(G j)) -
            pdmpExpectation lam hlam Q hQ G hG f t r ν := by
              rw [Matrix.sum_row_of_mem_rowStochastic hQ ν, one_mul]
    rw [hsum_eq]
    dsimp only [J]
    ring
  rw [← hgen_eq]
  exact hF_deriv.hasDerivWithinAt.congr hF_eq (hF_eq t ht)

/-- **Kolmogorov transport PDE** at positive times `t > 0` (Eq. (10)):
`\partial_t \mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] =
\mathcal{U}(\mathbb{E}_{(\cdot,\cdot)}[f(R_t, \nu_t)])(r, \nu)`. -/
theorem hasDerivAt_pdmpExpectation {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {t : ℝ} (ht : 0 < t) (r : ℝ) (ν : K) :
    HasDerivAt (fun u : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f u r ν)
      (pdmpGenerator lam Q G (fun r' ν' ↦ pdmpExpectation lam hlam Q hQ G hG f t r' ν') r ν)
      t :=
  (hasDerivWithinAt_pdmpExpectation_nonneg lam hlam Q hQ G hG hG_supp f ht.le r ν).hasDerivAt
    (Ici_mem_nhds ht)

/-- **Kolmogorov transport PDE** at initial time `t = 0`
(`\partial_{t+} z(0, r, \nu) = \mathcal{U} f(r, \nu)`, Eq. (10)). -/
theorem hasDerivWithinAt_pdmpExpectation_zero {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (r : ℝ) (ν : K) :
    HasDerivWithinAt (fun u : ℝ ↦ pdmpExpectation lam hlam Q hQ G hG f u r ν)
      (pdmpGenerator lam Q G (extendPDMPObs f) r ν) (Set.Ici 0) 0 := by
  have h := hasDerivWithinAt_pdmpExpectation_nonneg lam hlam Q hQ G hG hG_supp f le_rfl r ν
  convert h using 1
  simp only [pdmpGenerator_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_
  rw [pdmpExpectation_zero lam hlam Q hQ G hG hG_supp f _ j,
    pdmpExpectation_zero lam hlam Q hQ G hG hG_supp f r ν]

/-- **Generator identification** (Remark 1, Eq. (3) & Eq. (8)):
the infinitesimal generator `\lim_{t \to 0^+} (P_t g(r, \nu) - g(r, \nu)) / t` of the PDMP
expectation semigroup equals `pdmpGenerator lam Q G (extendPDMPObs f) r ν`. -/
theorem infinitesimalGenerator_pdmpExpectation_eq {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (r : ℝ) (ν : K) :
    infinitesimalGenerator
        (fun t (g : ℝ × K → ℝ) x ↦
          ∫ ω, g (pdmpRecordProcess ω t, pdmpRegimeProcess ω t)
            ∂(pdmpPathLaw lam hlam Q hQ G hG x.1 x.2))
        (fun x ↦ extendPDMPObs f x.1 x.2) (r, ν) =
      pdmpGenerator lam Q G (extendPDMPObs f) r ν := by
  refine infinitesimalGenerator_eq_of_hasDerivWithinAt
    (pdmpExpectation_zero lam hlam Q hQ G hG hG_supp f r ν) ?_
  exact (hasDerivWithinAt_pdmpExpectation_zero lam hlam Q hQ G hG hG_supp f r ν).mono
    Set.Ioi_subset_Ici_self

private lemma exp_neg_sub_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ Real.exp (-a) - Real.exp (-b) ∧ Real.exp (-a) - Real.exp (-b) ≤ b - a := by
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)), ?_⟩
  have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
    linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : Real.exp (-a) - Real.exp (-b) = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
    rw [mul_sub, mul_one, ← Real.exp_add]
    congr 2
    ring
  rw [h2]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (sub_nonneg.mpr hab)))) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans h1

private noncomputable def pdmpExpectationObs {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (u : ℝ) : PDMPObs K :=
  fun ν' ↦ ⟨fun x ↦ pdmpExpectation lam hlam Q hQ G hG f u x.1 ν',
    measurable_pdmpExpectation_comp lam hlam Q hQ G hG hG_supp f ν'
      measurable_const continuous_subtype_val.measurable,
    ⟨‖f‖, fun x ↦ pdmpExpectation_abs_le lam hlam Q hQ G hG f u x.1 ν'⟩⟩

@[simp]
private lemma pdmpExpectationObs_apply {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (u : ℝ) (ν' : K) (r' : Set.Icc (0 : ℝ) 1) :
    pdmpExpectationObs lam hlam Q hQ G hG hG_supp f u ν' r' =
      pdmpExpectation lam hlam Q hQ G hG f u r'.1 ν' := rfl

private lemma pdmpExpectation_jumpAvg_abs_le {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) (u r₀ : ℝ) (ν₀ : K) :
    |∑ j : K, Q ν₀ j * ∫ ρ in Set.Icc (0 : ℝ) 1,
      pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r₀ ρ) j ∂(G j)| ≤ ‖f‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j : K, |Q ν₀ j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r₀ ρ) j ∂(G j)|
      ≤ ∑ j : K, Q ν₀ j * ‖f‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)]
        refine mul_le_mul_of_nonneg_left ?_ (Matrix.nonneg_of_mem_rowStochastic hQ)
        rw [← integral_eq_setIntegral_Icc (hG_supp j)]
        refine abs_integral_le_integral_abs.trans ?_
        exact (integral_mono
          (integrable_abs_pdmpExpectation_update lam hlam Q hQ G hG hG_supp f u r₀ j)
          (integrable_const ‖f‖)
          (fun ρ ↦ pdmpExpectation_abs_le lam hlam Q hQ G hG f _ _ _)).trans_eq (by simp)
    _ = ‖f‖ := by
        rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ ν₀, one_mul]

private lemma pdmpExpectationObs_lipschitz_le {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {T : ℝ} (hT : 0 ≤ T) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ T) :
    let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
    ‖pdmpExpectationObs lam hlam Q hQ G hG hG_supp f t₂ -
      pdmpExpectationObs lam hlam Q hQ G hG hG_supp f t₁‖ ≤
      (2 * lamMax + T * lamMax ^ 2) * ‖f‖ * (t₂ - t₁) := by
  intro lamMax
  have hlamMax : 0 < lamMax :=
    lt_of_lt_of_le (hlam (Classical.arbitrary K))
      (Finset.le_sup' lam (Finset.mem_univ (Classical.arbitrary K)))
  have hL_nonneg : 0 ≤ (2 * lamMax + T * lamMax ^ 2) * ‖f‖ * (t₂ - t₁) := by positivity
  rw [pi_norm_le_iff_of_nonneg hL_nonneg]
  intro ν₀
  rw [BoundedMeasurableIcc.norm_le _ hL_nonneg]
  intro r₀
  simp only [Pi.sub_apply, BoundedMeasurableIcc.coe_sub, pdmpExpectationObs_apply]
  rw [pdmpExpectation_renewal_eq lam hlam Q hQ G hG hG_supp f (ht₁.trans ht₁₂) r₀.1 ν₀,
    pdmpExpectation_renewal_eq lam hlam Q hQ G hG hG_supp f ht₁ r₀.1 ν₀]
  let J : ℝ → ℝ := fun u ↦ ∑ j : K, Q ν₀ j * ∫ ρ in Set.Icc (0 : ℝ) 1,
    pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r₀.1 ρ) j ∂(G j)
  let φ₁ : ℝ → ℝ := fun u ↦ (lam ν₀ * Real.exp (-(lam ν₀ * (t₁ - u)))) * J u
  let φ₂ : ℝ → ℝ := fun u ↦ (lam ν₀ * Real.exp (-(lam ν₀ * (t₂ - u)))) * J u
  have hJ_meas : Measurable J := by
    refine Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul ?_
    rw [show (fun u : ℝ ↦ ∫ ρ in Set.Icc (0 : ℝ) 1,
        pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r₀.1 ρ) j ∂(G j)) =
        fun u : ℝ ↦ ∫ ρ, pdmpExpectation lam hlam Q hQ G hG f u (recordUpdate r₀.1 ρ) j ∂(G j) from
      funext fun u ↦ (integral_eq_setIntegral_Icc (hG_supp j) _).symm]
    exact measurable_integral_pdmpExpectation_update lam hlam Q hQ G hG hG_supp f r₀.1 j
  have hφ_int : ∀ s : ℝ, ∀ a b : ℝ,
      IntervalIntegrable (fun u ↦ (lam ν₀ * Real.exp (-(lam ν₀ * (s - u)))) * J u)
        volume a b := by
    intro s a b
    rw [intervalIntegrable_iff]
    have hφ_meas : Measurable (fun u : ℝ ↦ (lam ν₀ * Real.exp (-(lam ν₀ * (s - u)))) * J u) :=
      (measurable_const.mul (Real.measurable_exp.comp
        (measurable_const.mul (measurable_const.sub measurable_id)).neg)).mul hJ_meas
    refine IntegrableOn.of_bound measure_Ioc_lt_top hφ_meas.aestronglyMeasurable
      (lam ν₀ * Real.exp (lam ν₀ * (max a b - s)) * ‖f‖) ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ ?_)
    have hu_le : u ≤ max a b :=
      (Set.uIcc_subset_Icc ⟨min_le_left a b, le_max_left a b⟩
        ⟨min_le_right a b, le_max_right a b⟩ (Set.Ioc_subset_Icc_self hu)).2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hlam ν₀).le (Real.exp_pos _).le)]
    refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (hlam ν₀).le)
      (pdmpExpectation_jumpAvg_abs_le lam hlam Q hQ G hG hG_supp f u r₀.1 ν₀)
      (abs_nonneg _) (mul_nonneg (hlam ν₀).le (Real.exp_pos _).le)
    nlinarith [hlam ν₀]
  have hsplit_int : (∫ u in (0 : ℝ)..t₂, φ₂ u) =
      (∫ u in (0 : ℝ)..t₁, φ₂ u) + (∫ u in t₁..t₂, φ₂ u) :=
    (intervalIntegral.integral_add_adjacent_intervals (hφ_int t₂ 0 t₁) (hφ_int t₂ t₁ t₂)).symm
  have hsub_int : (∫ u in (0 : ℝ)..t₁, φ₂ u) - (∫ u in (0 : ℝ)..t₁, φ₁ u) =
      ∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u) :=
    (intervalIntegral.integral_sub (hφ_int t₂ 0 t₁) (hφ_int t₁ 0 t₁)).symm
  have hdecomp :
      (Real.exp (-(lam ν₀ * t₂)) * extendPDMPObs f r₀.1 ν₀ + ∫ u in (0 : ℝ)..t₂, φ₂ u) -
      (Real.exp (-(lam ν₀ * t₁)) * extendPDMPObs f r₀.1 ν₀ + ∫ u in (0 : ℝ)..t₁, φ₁ u) =
      (Real.exp (-(lam ν₀ * t₂)) - Real.exp (-(lam ν₀ * t₁))) * extendPDMPObs f r₀.1 ν₀ +
      (∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u)) + (∫ u in t₁..t₂, φ₂ u) := by
    rw [hsplit_int]
    have h1 : (∫ u in (0 : ℝ)..t₁, φ₂ u) + (∫ u in t₁..t₂, φ₂ u) -
        (∫ u in (0 : ℝ)..t₁, φ₁ u) =
        ((∫ u in (0 : ℝ)..t₁, φ₂ u) - (∫ u in (0 : ℝ)..t₁, φ₁ u)) +
          (∫ u in t₁..t₂, φ₂ u) := by ring
    rw [← hsub_int]
    ring
  rw [hdecomp]
  have hlam_le : lam ν₀ ≤ lamMax := Finset.le_sup' lam (Finset.mem_univ ν₀)
  have hterm1 : |(Real.exp (-(lam ν₀ * t₂)) - Real.exp (-(lam ν₀ * t₁))) *
      extendPDMPObs f r₀.1 ν₀| ≤ lamMax * ‖f‖ * (t₂ - t₁) := by
    have hexp := exp_neg_sub_le (mul_nonneg (hlam ν₀).le ht₁)
      (mul_le_mul_of_nonneg_left ht₁₂ (hlam ν₀).le)
    rw [abs_mul, abs_sub_comm, abs_of_nonneg hexp.1]
    have h1 : Real.exp (-(lam ν₀ * t₁)) - Real.exp (-(lam ν₀ * t₂)) ≤ lamMax * (t₂ - t₁) :=
      hexp.2.trans (by nlinarith [sub_nonneg.mpr ht₁₂])
    calc (Real.exp (-(lam ν₀ * t₁)) - Real.exp (-(lam ν₀ * t₂))) * |extendPDMPObs f r₀.1 ν₀|
        ≤ (lamMax * (t₂ - t₁)) * ‖f‖ :=
          mul_le_mul h1 (extendPDMPObs_abs_le f r₀.1 ν₀) (abs_nonneg _)
            (mul_nonneg hlamMax.le (sub_nonneg.mpr ht₁₂))
      _ = lamMax * ‖f‖ * (t₂ - t₁) := by ring
  have hterm2 : |∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u)| ≤
      (T * lamMax ^ 2) * ‖f‖ * (t₂ - t₁) := by
    have hbound2 : ∀ u ∈ Set.uIoc (0 : ℝ) t₁,
        ‖φ₂ u - φ₁ u‖ ≤ lamMax ^ 2 * ‖f‖ * (t₂ - t₁) := by
      intro u hu
      rw [Set.uIoc_of_le ht₁, Set.mem_Ioc] at hu
      have hexp := exp_neg_sub_le (mul_nonneg (hlam ν₀).le (sub_nonneg.mpr hu.2))
        (mul_le_mul_of_nonneg_left (sub_le_sub_right ht₁₂ u) (hlam ν₀).le)
      have hdiff_eq : φ₂ u - φ₁ u =
          lam ν₀ * (Real.exp (-(lam ν₀ * (t₂ - u))) - Real.exp (-(lam ν₀ * (t₁ - u)))) * J u := by
        dsimp only [φ₁, φ₂]
        ring
      rw [Real.norm_eq_abs, hdiff_eq, abs_mul, abs_mul, abs_of_nonneg (hlam ν₀).le,
        abs_sub_comm, abs_of_nonneg hexp.1]
      have h1 : Real.exp (-(lam ν₀ * (t₁ - u))) - Real.exp (-(lam ν₀ * (t₂ - u))) ≤
          lamMax * (t₂ - t₁) := hexp.2.trans (by nlinarith [sub_nonneg.mpr ht₁₂])
      calc lam ν₀ * (Real.exp (-(lam ν₀ * (t₁ - u))) - Real.exp (-(lam ν₀ * (t₂ - u)))) * |J u|
          ≤ lamMax * (lamMax * (t₂ - t₁)) * ‖f‖ :=
            mul_le_mul (mul_le_mul hlam_le h1 hexp.1 hlamMax.le)
              (pdmpExpectation_jumpAvg_abs_le lam hlam Q hQ G hG hG_supp f u r₀.1 ν₀)
              (abs_nonneg _) (mul_nonneg hlamMax.le (mul_nonneg hlamMax.le (sub_nonneg.mpr ht₁₂)))
        _ = lamMax ^ 2 * ‖f‖ * (t₂ - t₁) := by ring
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound2
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht₁] at hint_norm
    have ht1_le : t₁ ≤ T := ht₁₂.trans ht₂
    have hcoef_nonneg : 0 ≤ lamMax ^ 2 * ‖f‖ * (t₂ - t₁) :=
      mul_nonneg (mul_nonneg (sq_nonneg lamMax) (norm_nonneg f)) (sub_nonneg.mpr ht₁₂)
    calc |∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u)|
        ≤ lamMax ^ 2 * ‖f‖ * (t₂ - t₁) * t₁ := hint_norm
      _ ≤ lamMax ^ 2 * ‖f‖ * (t₂ - t₁) * T :=
          mul_le_mul_of_nonneg_left ht1_le hcoef_nonneg
      _ = (T * lamMax ^ 2) * ‖f‖ * (t₂ - t₁) := by ring
  have hterm3 : |∫ u in t₁..t₂, φ₂ u| ≤ lamMax * ‖f‖ * (t₂ - t₁) := by
    have hbound3 : ∀ u ∈ Set.uIoc t₁ t₂, ‖φ₂ u‖ ≤ lamMax * ‖f‖ := by
      intro u hu
      rw [Set.uIoc_of_le ht₁₂, Set.mem_Ioc] at hu
      dsimp only [φ₂]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (hlam ν₀).le (Real.exp_pos _).le)]
      have hexp1 : Real.exp (-(lam ν₀ * (t₂ - u))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (hlam ν₀).le (sub_nonneg.mpr hu.2)))
      calc lam ν₀ * Real.exp (-(lam ν₀ * (t₂ - u))) * |J u|
          ≤ (lamMax * 1) * ‖f‖ :=
            mul_le_mul (mul_le_mul hlam_le hexp1 (Real.exp_pos _).le hlamMax.le)
              (pdmpExpectation_jumpAvg_abs_le lam hlam Q hQ G hG hG_supp f u r₀.1 ν₀)
              (abs_nonneg _) (mul_nonneg hlamMax.le zero_le_one)
        _ = lamMax * ‖f‖ := by ring
    have hint_norm := intervalIntegral.norm_integral_le_of_norm_le_const hbound3
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hint_norm
  calc |(Real.exp (-(lam ν₀ * t₂)) - Real.exp (-(lam ν₀ * t₁))) * extendPDMPObs f r₀.1 ν₀ +
          (∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u)) + (∫ u in t₁..t₂, φ₂ u)|
      ≤ |(Real.exp (-(lam ν₀ * t₂)) - Real.exp (-(lam ν₀ * t₁))) * extendPDMPObs f r₀.1 ν₀ +
          (∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u))| + |∫ u in t₁..t₂, φ₂ u| := abs_add_le _ _
    _ ≤ (|(Real.exp (-(lam ν₀ * t₂)) - Real.exp (-(lam ν₀ * t₁))) * extendPDMPObs f r₀.1 ν₀| +
          |∫ u in (0 : ℝ)..t₁, (φ₂ u - φ₁ u)|) + |∫ u in t₁..t₂, φ₂ u| :=
          add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (lamMax * ‖f‖ * (t₂ - t₁) + (T * lamMax ^ 2) * ‖f‖ * (t₂ - t₁)) +
          lamMax * ‖f‖ * (t₂ - t₁) := add_le_add (add_le_add hterm1 hterm2) hterm3
    _ = (2 * lamMax + T * lamMax ^ 2) * ‖f‖ * (t₂ - t₁) := by ring

private lemma continuousOn_pdmpExpectationObs {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) :
    ContinuousOn (pdmpExpectationObs lam hlam Q hQ G hG hG_supp f) (Set.Ici 0) := by
  let z := pdmpExpectationObs lam hlam Q hQ G hG hG_supp f
  let lamMax : ℝ := Finset.univ.sup' Finset.univ_nonempty lam
  have hlamMax : 0 < lamMax :=
    lt_of_lt_of_le (hlam (Classical.arbitrary K))
      (Finset.le_sup' lam (Finset.mem_univ (Classical.arbitrary K)))
  intro t₀ ht₀
  have ht₀_nonneg : 0 ≤ t₀ := ht₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L := (2 * lamMax + (t₀ + 1) * lamMax ^ 2) * ‖f‖ + 1
  have hL : 0 < L := by
    dsimp only [L]
    positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun t₁ ht₁ hdist ↦ ?_⟩
  have ht₁_nonneg : 0 ≤ t₁ := ht₁
  have hdist_abs : |t₁ - t₀| < min 1 (ε / L) := by
    simpa [Real.dist_eq] using hdist
  have h2 : |t₁ - t₀| < 1 := hdist_abs.trans_le (min_le_left _ _)
  have hT_nonneg : 0 ≤ t₀ + 1 := by linarith
  have hbound : ‖z t₁ - z t₀‖ ≤ (2 * lamMax + (t₀ + 1) * lamMax ^ 2) * ‖f‖ * |t₁ - t₀| := by
    rcases le_total t₀ t₁ with h01 | h10
    · rw [abs_of_nonneg (sub_nonneg.mpr h01)]
      exact pdmpExpectationObs_lipschitz_le lam hlam Q hQ G hG hG_supp f hT_nonneg
        ht₀_nonneg h01 (by linarith [(abs_lt.mp h2).2])
    · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h10)]
      exact pdmpExpectationObs_lipschitz_le lam hlam Q hQ G hG hG_supp f hT_nonneg
        ht₁_nonneg h10 (by linarith)
  rw [dist_eq_norm]
  calc ‖z t₁ - z t₀‖
      ≤ (2 * lamMax + (t₀ + 1) * lamMax ^ 2) * ‖f‖ * |t₁ - t₀| := hbound
    _ ≤ L * |t₁ - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < L * (ε / L) :=
        mul_lt_mul_of_pos_left (hdist_abs.trans_le (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

private lemma hasDerivAt_pdmpExpectationObs {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (pdmpExpectationObs lam hlam Q hQ G hG hG_supp f)
      (pdmpGeneratorCLM lam (fun i ↦ (hlam i).le) Q hQ G hG
        (pdmpExpectationObs lam hlam Q hQ G hG hG_supp f u)) u := by
  let z := pdmpExpectationObs lam hlam Q hQ G hG hG_supp f
  let U := pdmpGeneratorCLM lam (fun i ↦ (hlam i).le) Q hQ G hG
  have hgen_eq : ∀ s : ℝ, ∀ ν₀ : K, ∀ r₀ : Set.Icc (0 : ℝ) 1,
      U (z s) ν₀ r₀ =
        pdmpGenerator lam Q G (fun r' ν' ↦ pdmpExpectation lam hlam Q hQ G hG f s r' ν')
          r₀.1 ν₀ := by
    intro s ν₀ r₀
    dsimp only [U]
    rw [pdmpGeneratorCLM_apply, pdmpGenerator_apply, pdmpGenerator_apply]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    refine setIntegral_congr_fun measurableSet_Icc fun ρ hρ ↦ ?_
    rw [extendPDMPObs_of_mem (z s) (recordUpdate_mem_Icc r₀.2 hρ),
      extendPDMPObs_of_mem (z s) r₀.2]
    rfl
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hz_cont := continuousOn_pdmpExpectationObs lam hlam Q hQ G hG hG_supp f
  have hUz_cont : ContinuousAt (fun s : ℝ ↦ U (z s)) u :=
    (U.continuous.continuousOn.comp hz_cont (fun _ _ ↦ Set.mem_univ _)).continuousAt
      (Ici_mem_nhds hu)
  obtain ⟨δ₀, hδ₀, hδ_ball⟩ := Metric.continuousAt_iff.mp hUz_cont (ε / 2) (half_pos hε)
  refine ⟨min δ₀ (u / 2), lt_min hδ₀ (half_pos hu), fun v hv hdist ↦ ?_⟩
  have hdist_abs : |v - u| < min δ₀ (u / 2) := by
    simpa [Real.dist_eq] using hdist
  have hv_ne : v ≠ u := hv
  have hv_pos : 0 < v := by
    have h1 : |v - u| < u / 2 := hdist_abs.trans_le (min_le_right _ _)
    linarith [(abs_lt.mp h1).1]
  have hnorm_le : ‖slope z u v - U (z u)‖ ≤ ε / 2 := by
    rw [pi_norm_le_iff_of_nonneg (half_pos hε).le]
    intro ν₀
    rw [BoundedMeasurableIcc.norm_le _ (half_pos hε).le]
    intro r₀
    simp only [Pi.sub_apply, BoundedMeasurableIcc.coe_sub, slope_def_module]
    let φ : ℝ → ℝ := fun s ↦ pdmpExpectation lam hlam Q hQ G hG f s r₀.1 ν₀
    have hφ_cont : Continuous φ :=
      continuous_pdmpExpectation_time lam hlam Q hQ G hG hG_supp f r₀.1 ν₀
    have hφ_deriv : ∀ s > 0, HasDerivAt φ (U (z s) ν₀ r₀) s := fun s hs ↦ by
      rw [hgen_eq s ν₀ r₀]
      exact hasDerivAt_pdmpExpectation lam hlam Q hQ G hG hG_supp f hs r₀.1 ν₀
    obtain ⟨ξ, hξ_mem, hξ_slope⟩ : ∃ ξ, |ξ - u| ≤ |v - u| ∧
        (v - u)⁻¹ * (φ v - φ u) = U (z ξ) ν₀ r₀ := by
      rcases lt_trichotomy u v with huv | rfl | hvu
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ U (z s) ν₀ r₀) huv
          hφ_cont.continuousOn (fun s hs ↦ hφ_deriv s (hu.trans hs.1))
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_of_pos (sub_pos.mpr hξ.1), abs_of_pos (sub_pos.mpr huv)]
          exact sub_le_sub_right hξ.2.le u
        · rw [div_eq_inv_mul] at hslope
          exact hslope.symm
      · exact False.elim (hv_ne rfl)
      · obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope φ (fun s ↦ U (z s) ν₀ r₀) hvu
          hφ_cont.continuousOn (fun s hs ↦ hφ_deriv s (hv_pos.trans hs.1))
        refine ⟨ξ, ?_, ?_⟩
        · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hξ.2), abs_sub_comm,
            abs_of_pos (sub_pos.mpr hvu)]
          exact sub_le_sub_left hξ.1.le u
        · have h1 : (v - u)⁻¹ * (φ v - φ u) = (φ u - φ v) / (u - v) := by
            have hne : u - v ≠ 0 := sub_ne_zero.mpr hvu.ne'
            field_simp
            ring
          rw [h1, hslope]
    have hξ_dist : dist ξ u < δ₀ := by
      rw [Real.dist_eq]
      exact hξ_mem.trans_lt (hdist_abs.trans_le (min_le_left _ _))
    have hU_le : |U (z ξ) ν₀ r₀ - U (z u) ν₀ r₀| ≤ ε / 2 := by
      have h1 : |U (z ξ) ν₀ r₀ - U (z u) ν₀ r₀| ≤ ‖U (z ξ) - U (z u)‖ :=
        (BoundedMeasurableIcc.norm_coe_le_norm (U (z ξ) ν₀ - U (z u) ν₀) r₀).trans
          (norm_le_pi_norm (U (z ξ) - U (z u)) ν₀)
      exact h1.trans (by simpa [dist_eq_norm] using (hδ_ball hξ_dist).le)
    change |(v - u)⁻¹ * (φ v - φ u) - U (z u) ν₀ r₀| ≤ ε / 2
    rwa [hξ_slope]
  exact lt_of_le_of_lt (by simpa [dist_eq_norm] using hnorm_le) (half_lt_self hε)

/-- **Semigroup identification**
(`\mathbb{E}_{(r, \nu)}[f(R_t, \nu_t)] = (\mathcal{P}_t f)(r, \nu)`):
for every `f : PDMPObs K`, `t \ge 0`, `r \in [0, 1]`, and `\nu \in K`, the conditional expectation
agrees with the Banach-space Markov semigroup `\mathcal{P}_t = \exp(t \mathcal{U})` solving
Eq. (10). -/
theorem pdmpExpectation_eq_pdmpSemigroupCLM {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f t r ν =
      pdmpSemigroupCLM lam (fun i ↦ (hlam i).le) Q hQ G hG t f ν ⟨r, hr⟩ := by
  have hz0 : pdmpExpectationObs lam hlam Q hQ G hG hG_supp f 0 = f := by
    funext ν'
    ext r'
    rw [pdmpExpectationObs_apply, pdmpExpectation_zero lam hlam Q hQ G hG hG_supp f r'.1 ν',
      extendPDMPObs_of_mem f r'.2 ν']
  have hsem := pdmpSemigroupCLM_unique_nonneg lam (fun i ↦ (hlam i).le) Q hQ G hG f
    (pdmpExpectationObs lam hlam Q hQ G hG hG_supp f) hz0
    (continuousOn_pdmpExpectationObs lam hlam Q hQ G hG hG_supp f)
    (fun u hu ↦ hasDerivAt_pdmpExpectationObs lam hlam Q hQ G hG hG_supp f hu) ht
  exact congrArg (fun φ : PDMPObs K ↦ φ ν ⟨r, hr⟩) hsem

/-- **Chapman–Kolmogorov semigroup property** (`\mathcal{P}_{s+t} = \mathcal{P}_s \mathcal{P}_t`
at line 383): for `s, t \ge 0` and `r \in [0, 1]`,
`\mathbb{E}_{(r, \nu)}[f(R_{s+t}, \nu_{s+t})] =`
`\mathbb{E}_{(r, \nu)}[(\mathcal{P}_t f)(R_s, \nu_s)]`. -/
theorem pdmpExpectation_add {K : Type*} [Fintype K] [DecidableEq K]
    [MeasurableSpace K] [MeasurableSingletonClass K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 < lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (hG_supp : ∀ i, G i (Set.Icc (0 : ℝ) 1)ᶜ = 0)
    (f : PDMPObs K) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    pdmpExpectation lam hlam Q hQ G hG f (s + t) r ν =
      pdmpExpectation lam hlam Q hQ G hG
        (pdmpSemigroupCLM lam (fun i ↦ (hlam i).le) Q hQ G hG t f) s r ν := by
  rw [pdmpExpectation_eq_pdmpSemigroupCLM lam hlam Q hQ G hG hG_supp f (add_nonneg hs ht) hr ν,
    pdmpExpectation_eq_pdmpSemigroupCLM lam hlam Q hQ G hG hG_supp _ hs hr ν,
    pdmpSemigroupCLM_add]
  rfl

end KolmogorovPDEAndSemigroup

end Papers.arxiv_2503_23221
