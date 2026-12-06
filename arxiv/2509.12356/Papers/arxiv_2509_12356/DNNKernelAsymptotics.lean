module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.DNNKernelProducts
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# DNN Coupled Kernel Product Expectations, Bounds, and Dirac Convergence

Exact expectations, uniform-in-overlap bounds, $\omega(e^{-s})$ lower asymptotics, and uniform
Dirac-type convergence for coupled 1-NN selector kernel products $\kappa(x; Z_i, D_{[s]})
\kappa(x; Z'_j, D'_{[s]})$ across shared ($i = j < c$), mixed ($i < c \le j$), and disjoint
($c \le i, j$) index regimes, with response-moment specialization corollaries for `lem:omega_sc`.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_TDNN_KernelResults.tex`, `Parts/Supp_DNN_Covariances.tex`)
under standard Lean axioms:

- Eq. (7.17): `reciprocal_binomial_identity`.
- Lemma 8: `integral_dnnSelector_coupled_mul_*`,
  `isLittleO_exp_neg_integral_dnnSelector_coupled_mul_*`.
- Lemma 11: `integral_dnnSelector_coupled_mul_*_le`, `*_bounds`.
- Lemma 10: `abs_integral_mul_condProdKernel*_sub_le`,
  `forall_abs_integral_mul_condProdKernel*_sub_lt`, `tendsto_integral_mul_condProdKernel*`,
  `tendsto_integral_mul_condExp_dnnSelector_coupled_*`,
  `tendsto_integral_sq_mul_condExp_dnnSelector_coupled_*`.
- Lemma 15 (`Supp_DNN_Covariances.tex`, lines 96--147):
  `integral_Y_sq_mul_dnnSelector_coupled_same`, `integral_Y_mul_Y_mul_dnnSelector_coupled_*`,
  `forall_abs_integral_mu_*`, `tendsto_integral_Y_*`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Asymptotics
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

/-! ### 1. Reciprocal Binomial Identity and Profile Expectations -/

section ReciprocalBinomialAndProfiles

private lemma sum_choose_sub_eq_choose_succ (a N : ℕ) (haN : a ≤ N) :
    ∑ r ∈ Finset.range (a + 1), (N - r).choose (a - r) = (N + 1).choose a := by
  induction a generalizing N with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ']
    have hN : 1 ≤ N := le_trans (Nat.succ_le_succ (Nat.zero_le a)) haN
    have ihN := ih (N - 1) (by omega)
    have hsum : ∑ k ∈ Finset.range (a + 1), (N - (k + 1)).choose (a + 1 - (k + 1)) =
        ∑ k ∈ Finset.range (a + 1), ((N - 1) - k).choose (a - k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.sub_add_eq, Nat.sub_right_comm, Nat.succ_sub_succ]
    rw [hsum, ihN, Nat.sub_add_cancel hN, Nat.sub_zero, Nat.sub_zero, Nat.choose_succ_succ' N a]

/-- Reciprocal-binomial identity $\sum_{r=0}^a \binom{a}{r}\binom{N}{r}^{-1} =
\frac{N+1}{N+1-a}$ for $0 \le a \le N$ (`eq:reciprocal_binomial_identity`). -/
theorem reciprocal_binomial_identity {a N : ℕ} (haN : a ≤ N) :
    ∑ r ∈ Finset.range (a + 1), (a.choose r : ℝ) * (N.choose r : ℝ)⁻¹ =
      ((N + 1 : ℕ) : ℝ) / ((N + 1 - a : ℕ) : ℝ) := by
  have hNa : (N.choose a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos haN).ne'
  have hden : ((N + 1 - a : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hterm : ∀ r ∈ Finset.range (a + 1),
      (a.choose r : ℝ) * (N.choose r : ℝ)⁻¹ =
        ((N - r).choose (a - r) : ℝ) * (N.choose a : ℝ)⁻¹ := fun r hr ↦ by
    have hra : r ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hNr : (N.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (hra.trans haN)).ne'
    have hmul : (a.choose r : ℝ) * (N.choose a : ℝ) =
        (N.choose r : ℝ) * ((N - r).choose (a - r) : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.choose_mul hra :
        a.choose r * N.choose a = N.choose r * (N - r).choose (a - r))
    field_simp [hNr, hNa]; linarith
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  have hsum : (∑ r ∈ Finset.range (a + 1), ((N - r).choose (a - r) : ℝ)) =
      ((N + 1).choose a : ℝ) := by exact_mod_cast sum_choose_sub_eq_choose_succ a N haN
  have hsucc : (N.choose a : ℝ) * ((N + 1 : ℕ) : ℝ) =
      ((N + 1).choose a : ℝ) * ((N + 1 - a : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_succ_eq N a
  rw [hsum]; field_simp [hNa, hden]
  linarith [hsucc, show ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 from Nat.cast_succ N]

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ} {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

theorem integral_condProdKernelA_eq_inv (hM : IsNprModel φ f μ σSq P_XY) {s c : ℕ}
    (hs : 1 ≤ s) (hcs : c ≤ s) (x : EuclideanSpace ℝ (Fin k)) :
    ∫ u, condProdKernelA φ s c x u ∂φ = ((2 * s - c : ℕ) : ℝ)⁻¹ := by
  have h1 := integral_nat_mul_dnnSelectorProfile_eq_one hM x (by omega : 1 ≤ 2 * s - c)
  simp_rw [← condProdKernelA_eq_dnnSelectorProfile, integral_const_mul] at h1
  exact eq_inv_of_mul_eq_one_right h1

theorem integral_condProdKernelB_eq_unitUniform (hM : IsNprModel φ f μ σSq P_XY) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∫ p, condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ) =
      ∫ u in (0 : ℝ)..1, (1 - u) ^ (s - 1) * ∫ v in (0 : ℝ)..u, (1 - v) ^ (s - c - 1) := by
  have := hM.prob_φ
  let T : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ φ.real (Metric.closedBall x (dist x u))
  let K_unit : ℝ × ℝ → ℝ := fun q ↦
    if q.2 ≤ q.1 then (1 - q.1) ^ (s - 1) * (1 - q.2) ^ (s - c - 1) else 0
  have hK_meas : Measurable K_unit :=
    Measurable.ite (measurableSet_le measurable_snd measurable_fst)
      (((measurable_const.sub measurable_fst).pow_const (s - 1)).mul
        ((measurable_const.sub measurable_snd).pow_const (s - c - 1))) measurable_const
  have hae_eq : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      condProdKernelB φ s c x p.1 p.2) =ᵐ[φ.prod φ] fun p ↦ K_unit (T p.1, T p.2) := by
    filter_upwards [hM.ae_dist_le_iff_measureReal_closedBall_le x] with p hp
    simp only [condProdKernelB_apply, K_unit, T, hp]
  have hlaw : HasLaw (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (T p.1, T p.2)) (unitUniformMeasure.prod unitUniformMeasure) (φ.prod φ) :=
    ⟨(((measurable_measureReal_closedBall_dist φ x).comp measurable_fst).prodMk
      ((measurable_measureReal_closedBall_dist φ x).comp measurable_snd)).aemeasurable,
      hM.prod_map_measureReal_closedBall_dist x⟩
  have hK_int : Integrable K_unit (unitUniformMeasure.prod unitUniformMeasure) := by
    refine (integrable_const (1 : ℝ)).mono' hK_meas.aestronglyMeasurable ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ae_mem_Icc_unitUniformMeasure,
      Measure.quasiMeasurePreserving_snd.ae ae_mem_Icc_unitUniformMeasure] with q hq1 hq2
    dsimp only [K_unit]; split_ifs
    · have hp1 := pow_nonneg (by linarith [hq1.2] : 0 ≤ 1 - q.1) (s - 1)
      have hp1' : (1 - q.1) ^ (s - 1) ≤ 1 :=
        pow_le_one₀ (by linarith [hq1.2]) (by linarith [hq1.1])
      have hp2 := pow_nonneg (by linarith [hq2.2] : 0 ≤ 1 - q.2) (s - c - 1)
      have hp2' : (1 - q.2) ^ (s - c - 1) ≤ 1 :=
        pow_le_one₀ (by linarith [hq2.2]) (by linarith [hq2.1])
      rw [Real.norm_of_nonneg (mul_nonneg hp1 hp2)]
      exact (mul_le_mul_of_nonneg_right hp1' hp2).trans (by linarith)
    · simp
  rw [integral_congr_ae hae_eq,
    ← Function.comp_def K_unit (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (T p.1, T p.2)),
    hlaw.integral_comp hK_meas.aestronglyMeasurable,
    integral_prod K_unit hK_int, integral_unitUniformMeasure]
  simp_rw [integral_unitUniformMeasure]
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at hu
  have hcon1 : ∀ᵐ v ∂volume, v ∈ Set.uIoc 0 u →
      K_unit (u, v) = (1 - u) ^ (s - 1) * (1 - v) ^ (s - c - 1) :=
    Eventually.of_forall fun v hv ↦ by
      rw [Set.uIoc_of_le hu.1, Set.mem_Ioc] at hv; simp [K_unit, hv.2]
  have hcon2 : ∀ᵐ v ∂volume, v ∈ Set.uIoc u 1 → K_unit (u, v) = 0 :=
    Eventually.of_forall fun v hv ↦ by
      rw [Set.uIoc_of_le hu.2, Set.mem_Ioc] at hv; simp [K_unit, not_le.mpr hv.1]
  have hi1 : IntervalIntegrable (fun v ↦ K_unit (u, v)) volume 0 u :=
    ((continuous_const.mul
        ((continuous_const.sub continuous_id).pow (s - c - 1))).intervalIntegrable 0 u).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hcon1.mono fun _ hv h ↦ (hv h).symm))
  have hi2 : IntervalIntegrable (fun v ↦ K_unit (u, v)) volume u 1 :=
    (intervalIntegrable_const (c := (0 : ℝ))).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hcon2.mono fun _ hv h ↦ (hv h).symm))
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
    intervalIntegral.integral_congr_ae hcon1, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_congr_ae hcon2, intervalIntegral.integral_zero, add_zero]

theorem integral_condProdKernelB_eq_inv (hM : IsNprModel φ f μ σSq P_XY) {s c : ℕ}
    (hcs : c < s) (x : EuclideanSpace ℝ (Fin k)) :
    ∫ p, condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ) =
      ((s : ℝ) * ((2 * s - c : ℕ) : ℝ))⁻¹ := by
  rw [integral_condProdKernelB_eq_unitUniform hM s c x]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsc_ne : ((s - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2sc_ne : ((2 * s - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinner : ∀ u : ℝ, ∫ v in (0 : ℝ)..u, (1 - v) ^ (s - c - 1) =
      (1 - (1 - u) ^ (s - c)) / ((s - c : ℕ) : ℝ) := fun u ↦ by
    have hpow : s - c - 1 + 1 = s - c := by omega
    rw [intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ (s - c - 1)) (1 : ℝ), sub_zero,
      integral_pow, hpow, one_pow,
      show ((s - c - 1 : ℕ) : ℝ) + 1 = ((s - c : ℕ) : ℝ) by exact_mod_cast hpow]
  simp_rw [hinner]
  rw [intervalIntegral.integral_comp_sub_left
    (fun t ↦ t ^ (s - 1) * ((1 - t ^ (s - c)) / ((s - c : ℕ) : ℝ))) (1 : ℝ)]
  simp only [sub_zero, sub_self]
  have hrew : (fun t : ℝ ↦ t ^ (s - 1) * ((1 - t ^ (s - c)) / ((s - c : ℕ) : ℝ))) =
      fun t ↦ (t ^ (s - 1) - t ^ (2 * s - c - 1)) / ((s - c : ℕ) : ℝ) := by
    ext t; rw [mul_div_assoc', mul_sub, mul_one, ← pow_add,
      show (s - 1) + (s - c) = 2 * s - c - 1 by omega]
  rw [hrew, intervalIntegral.integral_div,
    intervalIntegral.integral_sub ((continuous_pow _).intervalIntegrable 0 1)
      ((continuous_pow _).intervalIntegrable 0 1), integral_pow, integral_pow]
  simp only [one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]
  rw [show ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ s),
    show ((2 * s - c - 1 : ℕ) : ℝ) + 1 = ((2 * s - c : ℕ) : ℝ) by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ 2 * s - c)]
  have hdiff : ((2 * s - c : ℕ) : ℝ) - (s : ℝ) = ((s - c : ℕ) : ℝ) := by
    rw [show (2 * s - c : ℕ) = s + (s - c) by omega, Nat.cast_add]; ring
  field_simp [hs_ne, hsc_ne, h2sc_ne]; rw [hdiff]

theorem integral_condProdKernelC_eq_unitUniform (hM : IsNprModel φ f μ σSq P_XY) (s c : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∫ p, condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ) =
      ∫ q : ℝ × ℝ, (1 - min q.1 q.2) ^ (s - c - 1) * (1 - max q.1 q.2) ^ (s - 1)
        ∂(unitUniformMeasure.prod unitUniformMeasure) := by
  have := hM.prob_φ
  let T : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ φ.real (Metric.closedBall x (dist x u))
  have hT_mono : Monotone (fun r : ℝ ↦ φ.real (Metric.closedBall x r)) :=
    fun _ _ h ↦ measureReal_mono (Metric.closedBall_subset_closedBall h)
  let K_unit : ℝ × ℝ → ℝ := fun q ↦
    (1 - min q.1 q.2) ^ (s - c - 1) * (1 - max q.1 q.2) ^ (s - 1)
  have hK_meas : Measurable K_unit :=
    ((measurable_const.sub (measurable_fst.min measurable_snd)).pow_const (s - c - 1)).mul
      ((measurable_const.sub (measurable_fst.max measurable_snd)).pow_const (s - 1))
  have hlaw : HasLaw (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (T p.1, T p.2)) (unitUniformMeasure.prod unitUniformMeasure) (φ.prod φ) :=
    ⟨(((measurable_measureReal_closedBall_dist φ x).comp measurable_fst).prodMk
      ((measurable_measureReal_closedBall_dist φ x).comp measurable_snd)).aemeasurable,
      hM.prod_map_measureReal_closedBall_dist x⟩
  have hpt : (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      condProdKernelC φ s c x p.1 p.2) = fun p ↦ K_unit (T p.1, T p.2) := by
    ext p; simp only [condProdKernelC_apply, K_unit, T, hT_mono.map_min, hT_mono.map_max]
  rw [hpt]; exact hlaw.integral_comp hK_meas.aestronglyMeasurable

theorem integral_condProdKernelC_eq_div (hM : IsNprModel φ f μ σSq P_XY) {s c : ℕ}
    (hcs : c < s) (x : EuclideanSpace ℝ (Fin k)) :
    ∫ p, condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ) =
      2 / ((s : ℝ) * ((2 * s - c : ℕ) : ℝ)) := by
  have := hM.prob_φ
  have hintB : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      condProdKernelB φ s c x p.1 p.2) (φ.prod φ) :=
    Integrable.of_bound (measurable_condProdKernelB φ s c x).aestronglyMeasurable 1
      (Eventually.of_forall fun p ↦ by
        have hbd := condProdKernelB_nonneg_le_one φ s c x p.1 p.2
        rw [Real.norm_of_nonneg hbd.1]; exact hbd.2)
  have hswap : ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        condProdKernelB φ s c x p.2 p.1 ∂(φ.prod φ) =
      ∫ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k),
        condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ) :=
    (Measure.measurePreserving_swap (μ := φ) (ν := φ)).hasLaw.integral_comp
      (measurable_condProdKernelB φ s c x).aestronglyMeasurable
  have hintB_swap : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      condProdKernelB φ s c x p.2 p.1) (φ.prod φ) :=
    (Measure.measurePreserving_swap (μ := φ) (ν := φ)).integrable_comp_of_integrable hintB
  rw [integral_congr_ae (condProdKernelC_ae_eq_add_condProdKernelB hM s c x),
    integral_add hintB hintB_swap, hswap, integral_condProdKernelB_eq_inv hM hcs x]
  ring

end ReciprocalBinomialAndProfiles

/-! ### 2. Coupled Product Expectations, Bounds, and `ω(e^{-s})` Asymptotics -/

section ExpecKernelProdAndBound

variable {k c s : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ} {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin (2 * s - c) → Ω → EuclideanSpace ℝ (Fin k) × ℝ}

/-- Shared-index coupled kernel product expectation (`lem:expec_kernel_prod`, part (A)). -/
theorem integral_dnnSelector_coupled_mul_same (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i : Fin s} (hi : i.1 < c) :
    ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) i ∂P =
      ((2 * s - c : ℕ) : ℝ)⁻¹ := by
  simp_rw [dnnSelector_coupled_mul_same hcs x _ hi]
  exact integral_dnnSelector_eq_inv hM (by omega : 1 ≤ 2 * s - c) hW_indep hW_law x
    (sharedLeftEmb c s hcs i)

/-- Mixed-index coupled kernel product expectation (`lem:expec_kernel_prod`, part (B)). -/
theorem integral_dnnSelector_coupled_mul_mixed (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1) :
    ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P =
      ((s : ℝ) * ((2 * s - c : ℕ) : ℝ))⁻¹ := by
  have := hM.prob_φ
  have h1 := integral_mul_dnnSelector_mul_mixed hM hcs hW_indep hW_law x hi hj
    (G := fun _ _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
  simp_rw [one_mul] at h1; rw [h1, integral_condProdKernelB_eq_inv hM (by omega : c < s) x]

/-- Disjoint-index coupled kernel product expectation (`lem:expec_kernel_prod`, part (C)). -/
theorem integral_dnnSelector_coupled_mul_disjoint (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1) :
    ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P =
      2 / ((s : ℝ) * ((2 * s - c : ℕ) : ℝ)) := by
  have := hM.prob_φ
  have h1 := integral_mul_dnnSelector_mul_disjoint hM hcs hW_indep hW_law x hi hj
    (G := fun _ _ ↦ (1 : ℝ)) (integrable_const (1 : ℝ))
  simp_rw [one_mul] at h1; rw [h1, integral_condProdKernelC_eq_div hM (by omega : c < s) x]

/-- Exact vanishing error of the scaled disjoint coupled product expectation relative to `1`. -/
theorem norm_scaled_integral_dnnSelector_coupled_mul_disjoint_sub_one
    (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1) :
    |(s : ℝ) * ((2 * s - c : ℕ) : ℝ) / 2 *
        (∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P) - 1| = 0 := by
  rw [integral_dnnSelector_coupled_mul_disjoint hM hcs hW_indep hW_law x hi hj]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2sc_ne : ((2 * s - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hs_ne, h2sc_ne]; norm_num

private lemma tendsto_natCast_pow_mul_exp_neg (d : ℕ) :
    Tendsto (fun s : ℕ ↦ (s : ℝ) ^ d * Real.exp (-(s : ℝ))) atTop (𝓝 0) := by
  have hr_abs : |Real.exp (-1)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; norm_num
  refine (tendsto_pow_const_mul_const_pow_of_abs_lt_one d hr_abs).congr fun s ↦ ?_
  rw [← Real.exp_nat_mul]; simp

private lemma isLittleO_exp_neg_of_inv_sq_le {s : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    {E : ℕ → ℝ} (hE_bd : ∀ᶠ n in atTop, (2 * (s n : ℝ) ^ 2)⁻¹ ≤ E n) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop] E := by
  rw [Asymptotics.isLittleO_iff]; intro ε hε
  have hlim : Tendsto (fun n ↦ (2 * (s n : ℝ) ^ 2) * Real.exp (-(s n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc, Function.comp_apply] using
      ((tendsto_natCast_pow_mul_exp_neg 2).comp hs_top).const_mul (2 : ℝ)
  filter_upwards [hE_bd, hlim.eventually (gt_mem_nhds hε), hs_top.eventually_ge_atTop 1] with
    n hn_bd hn_sm hn_ge
  have hs_pos : (0 : ℝ) < s n := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < 2 * (s n : ℝ) ^ 2 := by positivity
  rw [Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.norm_of_nonneg (le_trans (inv_nonneg.mpr hden_pos.le) hn_bd)]
  calc Real.exp (-(s n : ℝ))
      = (2 * (s n : ℝ) ^ 2 * Real.exp (-(s n : ℝ))) * (2 * (s n : ℝ) ^ 2)⁻¹ := by
        field_simp [hden_pos.ne']
    _ ≤ ε * (2 * (s n : ℝ) ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right hn_sm.le (inv_nonneg.mpr hden_pos.le)
    _ ≤ ε * E n := mul_le_mul_of_nonneg_left hn_bd hε.le

theorem isLittleO_exp_neg_inv_two_mul_sub {s c : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    (hcs : ∀ᶠ n in atTop, c n ≤ s n) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop] (fun n ↦ (((2 * s n - c n : ℕ) : ℝ)⁻¹)) := by
  refine isLittleO_exp_neg_of_inv_sq_le hs_top ?_
  filter_upwards [hcs, hs_top.eventually_ge_atTop 1] with n hcn hsn
  have h1 : ((2 * s n - c n : ℕ) : ℝ) ≤ 2 * (s n : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * s n) (c n)
  have h2 : (1 : ℝ) ≤ s n := by exact_mod_cast hsn
  exact inv_anti₀ (Nat.cast_pos.mpr (by omega)) (by nlinarith)

theorem isLittleO_exp_neg_inv_mul_two_mul_sub {s c : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    (hcs : ∀ᶠ n in atTop, c n < s n) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop]
      (fun n ↦ ((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ))⁻¹) := by
  refine isLittleO_exp_neg_of_inv_sq_le hs_top ?_
  filter_upwards [hcs, hs_top.eventually_ge_atTop 1] with n hcn hsn
  have hpos : (0 : ℝ) < (s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) := by
    have : 0 < 2 * s n - c n := by omega
    positivity
  have h1 : ((2 * s n - c n : ℕ) : ℝ) ≤ 2 * (s n : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * s n) (c n)
  exact inv_anti₀ hpos (by nlinarith [show (0 : ℝ) ≤ s n from Nat.cast_nonneg _])

theorem isLittleO_exp_neg_two_div_mul_two_mul_sub {s c : ℕ → ℕ} (hs_top : Tendsto s atTop atTop)
    (hcs : ∀ᶠ n in atTop, c n < s n) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop]
      (fun n ↦ 2 / ((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ))) := by
  refine isLittleO_exp_neg_of_inv_sq_le hs_top ?_
  filter_upwards [hcs, hs_top.eventually_ge_atTop 1] with n hcn hsn
  have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ((2 * s n - c n : ℕ) : ℝ) ≤ 2 * (s n : ℝ) := by
    exact_mod_cast Nat.sub_le (2 * s n) (c n)
  have hden_pos : (0 : ℝ) < (s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) := by
    have : 0 < 2 * s n - c n := by omega
    positivity
  rw [div_eq_mul_inv]
  exact (inv_anti₀ hden_pos (by nlinarith)).trans
    (by linarith [inv_nonneg.mpr hden_pos.le])

section SeqLittleO

variable {s c : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {W : ∀ n, Fin (2 * s n - c n) → Ω n → EuclideanSpace ℝ (Fin k) × ℝ}

theorem isLittleO_exp_neg_integral_dnnSelector_coupled_mul_same
    (hM : IsNprModel φ f μ σSq P_XY) (hs_top : Tendsto s atTop atTop)
    (hcs : ∀ n, c n ≤ s n) (hW_indep : ∀ n, iIndepFun (W n) (P n))
    (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n)) (x : EuclideanSpace ℝ (Fin k))
    (i : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop]
      fun n ↦ ∫ ω, dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
        dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (i n) ∂(P n) :=
  (isLittleO_exp_neg_inv_two_mul_sub hs_top (Eventually.of_forall hcs)).congr_right fun n ↦
    (integral_dnnSelector_coupled_mul_same hM (hcs n) (hW_indep n) (hW_law n) x (hi n)).symm

theorem isLittleO_exp_neg_integral_dnnSelector_coupled_mul_mixed
    (hM : IsNprModel φ f μ σSq P_XY) (hs_top : Tendsto s atTop atTop)
    (hcs : ∀ n, c n ≤ s n) (hW_indep : ∀ n, iIndepFun (W n) (P n))
    (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n)) (x : EuclideanSpace ℝ (Fin k))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) (hj : ∀ n, c n ≤ (j n).1) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop]
      fun n ↦ ∫ ω, dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
        dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (j n) ∂(P n) :=
  (isLittleO_exp_neg_inv_mul_two_mul_sub hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hj n) (j n).isLt)).congr_right fun n ↦
      (integral_dnnSelector_coupled_mul_mixed hM (hcs n) (hW_indep n) (hW_law n) x
        (hi n) (hj n)).symm

theorem isLittleO_exp_neg_integral_dnnSelector_coupled_mul_disjoint
    (hM : IsNprModel φ f μ σSq P_XY) (hs_top : Tendsto s atTop atTop)
    (hcs : ∀ n, c n ≤ s n) (hW_indep : ∀ n, iIndepFun (W n) (P n))
    (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n)) (x : EuclideanSpace ℝ (Fin k))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, c n ≤ (i n).1) (hj : ∀ n, c n ≤ (j n).1) :
    (fun n ↦ Real.exp (-(s n : ℝ))) =o[atTop]
      fun n ↦ ∫ ω, dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
        dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (j n) ∂(P n) :=
  (isLittleO_exp_neg_two_div_mul_two_mul_sub hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hi n) (i n).isLt)).congr_right fun n ↦
      (integral_dnnSelector_coupled_mul_disjoint hM (hcs n) (hW_indep n) (hW_law n) x
        (hi n) (hj n)).symm

end SeqLittleO

/-- Exact upper bound for mixed-index product expectations (`lem:expec_kernel_prod_bound`, (B)). -/
theorem integral_dnnSelector_coupled_mul_mixed_le (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1) :
    ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P ≤
      ((s : ℝ) * ((2 * s - c : ℕ) : ℝ))⁻¹ :=
  (integral_dnnSelector_coupled_mul_mixed hM hcs hW_indep hW_law x hi hj).le

/-- Exact upper bound for disjoint-index product expectations (`lem:expec_kernel_prod_bound`,
part (C)). -/
theorem integral_dnnSelector_coupled_mul_disjoint_le (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1) :
    ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
        dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P ≤
      2 / ((s : ℝ) * ((2 * s - c : ℕ) : ℝ)) :=
  (integral_dnnSelector_coupled_mul_disjoint hM hcs hW_indep hW_law x hi hj).le

private lemma natCast_two_mul_sub_bounds {c s : ℕ} (hs : 0 < s) (hcs : c ≤ s) :
    (0 : ℝ) < s ∧ (0 : ℝ) < ((2 * s - c : ℕ) : ℝ) ∧
      (s : ℝ) ≤ ((2 * s - c : ℕ) : ℝ) ∧ ((2 * s - c : ℕ) : ℝ) ≤ 2 * (s : ℝ) :=
  ⟨Nat.cast_pos.mpr hs, Nat.cast_pos.mpr (by omega),
    by exact_mod_cast (by omega : s ≤ 2 * s - c),
    by exact_mod_cast (by omega : 2 * s - c ≤ 2 * s)⟩

/-- Uniform-in-`c` lower, upper, and reciprocal bounds for Case `(A)`
(`lem:expec_kernel_prod_bound`). -/
theorem integral_dnnSelector_coupled_mul_same_bounds (hM : IsNprModel φ f μ σSq P_XY)
    (hcs : c ≤ s) (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i : Fin s} (hi : i.1 < c) :
    let E := ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
      dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) i ∂P
    (2 * (s : ℝ))⁻¹ ≤ E ∧ E ≤ (s : ℝ)⁻¹ ∧ E⁻¹ ≤ 2 * (s : ℝ) := by
  dsimp only; rw [integral_dnnSelector_coupled_mul_same hM hcs hW_indep hW_law x hi, inv_inv]
  rcases natCast_two_mul_sub_bounds (by omega) hcs with ⟨hs_pos, h2sc_pos, hlo, hhi⟩
  exact ⟨inv_anti₀ h2sc_pos hhi, inv_anti₀ hs_pos hlo, hhi⟩

/-- Uniform-in-`c` lower, upper, and reciprocal bounds for Case `(B)`
(`lem:expec_kernel_prod_bound`). -/
theorem integral_dnnSelector_coupled_mul_mixed_bounds (hM : IsNprModel φ f μ σSq P_XY)
    (hcs : c ≤ s) (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1) :
    let E := ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
      dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P
    (2 * (s : ℝ) ^ 2)⁻¹ ≤ E ∧ E ≤ ((s : ℝ) ^ 2)⁻¹ ∧ E⁻¹ ≤ ((2 * s - c : ℕ) : ℝ) ^ 2 := by
  dsimp only; rw [integral_dnnSelector_coupled_mul_mixed hM hcs hW_indep hW_law x hi hj, inv_inv]
  rcases natCast_two_mul_sub_bounds (by omega) hcs with ⟨hs_pos, h2sc_pos, hlo, hhi⟩
  exact ⟨inv_anti₀ (mul_pos hs_pos h2sc_pos) (by nlinarith),
    inv_anti₀ (sq_pos_of_pos hs_pos) (by nlinarith), by nlinarith⟩

/-- Uniform-in-`c` lower, upper, and reciprocal bounds for Case `(C)`
(`lem:expec_kernel_prod_bound`). -/
theorem integral_dnnSelector_coupled_mul_disjoint_bounds (hM : IsNprModel φ f μ σSq P_XY)
    (hcs : c ≤ s) (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1) :
    let E := ∫ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
      dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j ∂P
    ((s : ℝ) ^ 2)⁻¹ ≤ E ∧ E ≤ 2 / (s : ℝ) ^ 2 ∧ E⁻¹ ≤ ((2 * s - c : ℕ) : ℝ) ^ 2 := by
  dsimp only; rw [integral_dnnSelector_coupled_mul_disjoint hM hcs hW_indep hW_law x hi hj, inv_div]
  rcases natCast_two_mul_sub_bounds (by omega) hcs with ⟨hs_pos, h2sc_pos, hlo, hhi⟩
  have hmul_pos : (0 : ℝ) < (s : ℝ) * ((2 * s - c : ℕ) : ℝ) := mul_pos hs_pos h2sc_pos
  have hsq_pos : (0 : ℝ) < (s : ℝ) ^ 2 := sq_pos_of_pos hs_pos
  refine ⟨?_, div_le_div_of_nonneg_left zero_le_two hsq_pos (by nlinarith), ?_⟩
  · rw [le_div_iff₀ hmul_pos, inv_mul_eq_div, div_le_iff₀ hsq_pos]; nlinarith
  · rw [div_le_iff₀ zero_lt_two]; nlinarith

end ExpecKernelProdAndBound

/-! ### 3. Quantitative Bounds and Dirac Convergence (`lem:kernel_prod_dirac_convergence`) -/

section KernelProdDiracConvergence

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ} {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma support_ball_measureReal_pos {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ Measure.support φ) {δ : ℝ} (hδ_pos : 0 < δ) [IsProbabilityMeasure φ] :
    0 < φ.real (Metric.ball x δ) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos ((Measure.mem_support_iff_forall x).mp hx (Metric.ball x δ)
    (Metric.ball_mem_nhds x hδ_pos)).ne' (measure_ne_top φ _)

private lemma one_sub_closedBall_pow_le (φ : Measure (EuclideanSpace ℝ (Fin k)))
    [IsProbabilityMeasure φ] (x : EuclideanSpace ℝ (Fin k)) {δ r : ℝ} (hdr : δ ≤ r) (n : ℕ) :
    (1 - φ.real (Metric.closedBall x r)) ^ n ≤ (1 - φ.real (Metric.ball x δ)) ^ n :=
  pow_le_pow_left₀ (sub_nonneg.mpr measureReal_le_one)
    (sub_le_sub_left (measureReal_mono fun _ hy ↦ by
      rw [Metric.mem_closedBall]; exact (Metric.mem_ball.mp hy).le.trans hdr) 1) n

private lemma continuousWithinAt_support_mul {x : EuclideanSpace ℝ (Fin k)}
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh_cont : ContinuousWithinAt h (Measure.support φ) x) :
    ContinuousWithinAt (Function.uncurry fun u v ↦ h u * h v)
      (Measure.support φ ×ˢ Measure.support φ) (x, x) :=
  (hh_cont.comp (continuous_fst.continuousWithinAt (s := Measure.support φ ×ˢ Measure.support φ))
      fun _ hp ↦ hp.1).mul
    (hh_cont.comp (continuous_snd.continuousWithinAt (s := Measure.support φ ×ˢ Measure.support φ))
      fun _ hp ↦ hp.2)

theorem abs_integral_mul_condProdKernelA_sub_le (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} {δ ε : ℝ} (hε_nonneg : 0 ≤ ε)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hδ : ∀ u ∈ Measure.support φ, dist u x < δ → |g u - g x| ≤ ε)
    {s c : ℕ} (hs : 1 ≤ s) (hcs : c ≤ s) :
    |∫ u, g u * (((2 * s - c : ℕ) : ℝ) * condProdKernelA φ s c x u) ∂φ - g x| ≤
      ε + 2 * (s : ℝ) * (1 - φ.real (Metric.ball x δ)) ^ (s - 1) * ∫ u, |g u - g x| ∂φ := by
  have := hM.prob_φ
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  let w : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ ((2 * s - c : ℕ) : ℝ) * condProdKernelA φ s c x u
  have hw_meas : Measurable w := measurable_const.mul (measurable_condProdKernelA φ s c x)
  have hw_nonneg : ∀ u, 0 ≤ w u := fun u ↦
    mul_nonneg (Nat.cast_nonneg _) (condProdKernelA_nonneg_le_one φ s c x u).1
  have hw_norm : ∀ u, ‖w u‖ ≤ (2 * s - c : ℕ) := fun u ↦ by
    rw [Real.norm_of_nonneg (hw_nonneg u)]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (condProdKernelA_nonneg_le_one φ s c x u).2
  have hint1 : Integrable (fun u ↦ g u * w u) φ :=
    (hg_int.bdd_mul hw_meas.aestronglyMeasurable (Eventually.of_forall hw_norm)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint2 : Integrable (fun u ↦ g x * w u) φ :=
    ((integrable_const (g x)).bdd_mul hw_meas.aestronglyMeasurable
      (Eventually.of_forall hw_norm)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint_diff : Integrable (fun u ↦ (g u - g x) * w u) φ :=
    (hint1.sub hint2).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hw_int_one : ∫ u, w u ∂φ = 1 := by
    dsimp only [w]; rw [integral_const_mul, integral_condProdKernelA_eq_inv hM hs hcs x]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  have hsub_eq : ∫ u, g u * w u ∂φ - g x = ∫ u, (g u - g x) * w u ∂φ := by
    conv_lhs => rw [show g x = ∫ u, g x * w u ∂φ by rw [integral_const_mul, hw_int_one, mul_one]]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hpoint : ∀ᵐ u ∂φ, |(g u - g x) * w u| ≤
      ε * w u + 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * |g u - g x| := by
    filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu_supp
    rw [abs_mul, abs_of_nonneg (hw_nonneg u)]
    by_cases hu : dist u x < δ
    · have h1 := mul_le_mul_of_nonneg_right (hδ u hu_supp hu) (hw_nonneg u)
      linarith [show 0 ≤ 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * |g u - g x| by positivity]
    · rw [not_lt, dist_comm] at hu
      have hpow1 : condProdKernelA φ s c x u ≤ (1 - p₀) ^ (2 * s - c - 1) := by
        rw [condProdKernelA_apply]; exact one_sub_closedBall_pow_le φ x hu (2 * s - c - 1)
      have hpow2 : (1 - p₀) ^ (2 * s - c - 1) ≤ (1 - p₀) ^ (s - 1) :=
        pow_le_pow_of_le_one hr_nonneg (sub_le_self 1 measureReal_nonneg) (by omega)
      have h2sc_le : ((2 * s - c : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast Nat.sub_le (2 * s) c
      have hw_le : w u ≤ 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) :=
        (mul_le_mul_of_nonneg_left (hpow1.trans hpow2) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right h2sc_le (pow_nonneg hr_nonneg _))
      have h1 : |g u - g x| * w u ≤ 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * |g u - g x| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hw_le (abs_nonneg _)
      linarith [mul_nonneg hε_nonneg (hw_nonneg u)]
  have hw_int : Integrable (fun u ↦ ε * w u) φ :=
    Integrable.of_bound (measurable_const.mul hw_meas).aestronglyMeasurable
      (ε * ((2 * s - c : ℕ) : ℝ)) (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hε_nonneg (hw_nonneg u))]
        exact mul_le_mul_of_nonneg_left
          (by simpa [Real.norm_of_nonneg (hw_nonneg u)] using hw_norm u) hε_nonneg)
  have htail_int : Integrable (fun u ↦ 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * |g u - g x|) φ :=
    (hg_int.sub (integrable_const _)).abs.const_mul _
  rw [hsub_eq]
  calc |∫ u, (g u - g x) * w u ∂φ|
      ≤ ∫ u, |(g u - g x) * w u| ∂φ := abs_integral_le_integral_abs
    _ ≤ ∫ u, (ε * w u + 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * |g u - g x|) ∂φ :=
        integral_mono_ae hint_diff.abs (hw_int.add htail_int) hpoint
    _ = ε + 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * ∫ u, |g u - g x| ∂φ := by
        rw [integral_add hw_int htail_int, integral_const_mul ε w, hw_int_one, mul_one,
          integral_const_mul (2 * (s : ℝ) * (1 - p₀) ^ (s - 1)) (fun u ↦ |g u - g x|)]

private lemma abs_integral_pair_kernel_sub_le (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} {δ ε B M_K : ℝ} (hε_nonneg : 0 ≤ ε) (hB_nonneg : 0 ≤ B)
    {K : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_nonneg : ∀ u v, 0 ≤ K u v) (hK_bdd : ∀ u v, K u v ≤ M_K)
    (hK_int_one : ∫ p, K p.1 p.2 ∂(φ.prod φ) = 1)
    (hK_tail : ∀ u v, ¬ (dist u x < δ ∧ dist v x < δ) → K u v ≤ B)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hδ : ∀ u ∈ Measure.support φ, ∀ v ∈ Measure.support φ,
      dist u x < δ → dist v x < δ → |G u v - G x x| ≤ ε) :
    |∫ p, G p.1 p.2 * K p.1 p.2 ∂(φ.prod φ) - G x x| ≤
      ε + B * ∫ p, |G p.1 p.2 - G x x| ∂(φ.prod φ) := by
  have := hM.prob_φ
  have hK_norm : ∀ p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k), ‖K p.1 p.2‖ ≤ M_K :=
    fun p ↦ by rw [Real.norm_of_nonneg (hK_nonneg p.1 p.2)]; exact hK_bdd p.1 p.2
  have hint1 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      G p.1 p.2 * K p.1 p.2) (φ.prod φ) :=
    (hG_int.bdd_mul hK_meas.aestronglyMeasurable (Eventually.of_forall hK_norm)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint2 : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      G x x * K p.1 p.2) (φ.prod φ) :=
    ((integrable_const (G x x)).bdd_mul hK_meas.aestronglyMeasurable
      (Eventually.of_forall hK_norm)).congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have hint_diff : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      (G p.1 p.2 - G x x) * K p.1 p.2) (φ.prod φ) :=
    (hint1.sub hint2).congr (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  have hsub_eq : ∫ p, G p.1 p.2 * K p.1 p.2 ∂(φ.prod φ) - G x x =
      ∫ p, (G p.1 p.2 - G x x) * K p.1 p.2 ∂(φ.prod φ) := by
    conv_lhs =>
      rw [show G x x = ∫ p, G x x * K p.1 p.2 ∂(φ.prod φ) by
        rw [integral_const_mul, hK_int_one, mul_one]]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hpoint : ∀ᵐ p ∂(φ.prod φ), |(G p.1 p.2 - G x x) * K p.1 p.2| ≤
      ε * K p.1 p.2 + B * |G p.1 p.2 - G x x| := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (Measure.support_mem_ae (μ := φ)),
      Measure.quasiMeasurePreserving_snd.ae (Measure.support_mem_ae (μ := φ))] with
      ⟨u, v⟩ hu_s hv_s
    rw [abs_mul, abs_of_nonneg (hK_nonneg u v)]
    by_cases huv : dist u x < δ ∧ dist v x < δ
    · have h1 := mul_le_mul_of_nonneg_right (hδ u hu_s v hv_s huv.1 huv.2) (hK_nonneg u v)
      linarith [mul_nonneg hB_nonneg (abs_nonneg (G u v - G x x))]
    · have h1 : |G u v - G x x| * K u v ≤ B * |G u v - G x x| := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hK_tail u v huv) (abs_nonneg _)
      linarith [mul_nonneg hε_nonneg (hK_nonneg u v)]
  have hK_eps_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      ε * K p.1 p.2) (φ.prod φ) :=
    Integrable.of_bound (measurable_const.mul hK_meas).aestronglyMeasurable (ε * M_K)
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg hε_nonneg (hK_nonneg p.1 p.2))]
        exact mul_le_mul_of_nonneg_left (hK_bdd p.1 p.2) hε_nonneg)
  have htail_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      B * |G p.1 p.2 - G x x|) (φ.prod φ) := (hG_int.sub (integrable_const _)).abs.const_mul B
  rw [hsub_eq]
  calc |∫ p, (G p.1 p.2 - G x x) * K p.1 p.2 ∂(φ.prod φ)|
      ≤ ∫ p, |(G p.1 p.2 - G x x) * K p.1 p.2| ∂(φ.prod φ) := abs_integral_le_integral_abs
    _ ≤ ∫ p, (ε * K p.1 p.2 + B * |G p.1 p.2 - G x x|) ∂(φ.prod φ) :=
        integral_mono_ae hint_diff.abs (hK_eps_int.add htail_int) hpoint
    _ = ε + B * ∫ p, |G p.1 p.2 - G x x| ∂(φ.prod φ) := by
        rw [integral_add hK_eps_int htail_int,
          integral_const_mul ε (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            K p.1 p.2), hK_int_one, mul_one,
          integral_const_mul B (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
            |G p.1 p.2 - G x x|)]

theorem abs_integral_mul_condProdKernelB_sub_le (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} {δ ε : ℝ} (hε_nonneg : 0 ≤ ε)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hδ : ∀ u ∈ Measure.support φ, ∀ v ∈ Measure.support φ,
      dist u x < δ → dist v x < δ → |G u v - G x x| ≤ ε)
    {s c : ℕ} (hcs : c < s) :
    |∫ p, G p.1 p.2 * ((s : ℝ) * ((2 * s - c : ℕ) : ℝ) *
          condProdKernelB φ s c x p.1 p.2) ∂(φ.prod φ) - G x x| ≤
      ε + 2 * (s : ℝ) ^ 2 * (1 - φ.real (Metric.ball x δ)) ^ (s - 1) *
        ∫ p, |G p.1 p.2 - G x x| ∂(φ.prod φ) := by
  have := hM.prob_φ
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  let C_sc : ℝ := (s : ℝ) * ((2 * s - c : ℕ) : ℝ)
  refine abs_integral_pair_kernel_sub_le hM hε_nonneg
    (by positivity : 0 ≤ 2 * (s : ℝ) ^ 2 * (1 - p₀) ^ (s - 1))
    (K := fun u v ↦ C_sc * condProdKernelB φ s c x u v)
    (measurable_const.mul (measurable_condProdKernelB φ s c x))
    (fun u v ↦ mul_nonneg (by positivity) (condProdKernelB_nonneg_le_one φ s c x u v).1)
    (fun u v ↦ mul_le_of_le_one_right (by positivity) (condProdKernelB_nonneg_le_one φ s c x u v).2)
    ?_ (fun u v huv ↦ ?_) hG_int hδ
  · rw [integral_const_mul, integral_condProdKernelB_eq_inv hM hcs x]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2sc_ne : ((2 * s - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [C_sc]; field_simp [hs_ne, h2sc_ne]
  · have h1 : ((2 * s - c : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast Nat.sub_le (2 * s) c
    have hC_le : C_sc ≤ 2 * (s : ℝ) ^ 2 := by
      dsimp only [C_sc]; nlinarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s]
    have hK_le : condProdKernelB φ s c x u v ≤ (1 - p₀) ^ (s - 1) := by
      rw [condProdKernelB_apply]; split_ifs with hvu
      · have hdu : δ ≤ dist x u := by
          rw [not_and_or, not_lt, not_lt] at huv
          rcases huv with hu | hv
          · rwa [dist_comm]
          · exact le_trans hv (by rwa [dist_comm v x])
        have hp1 := one_sub_closedBall_pow_le φ x hdu (s - 1)
        have hp2 : (1 - φ.real (Metric.closedBall x (dist x v))) ^ (s - c - 1) ≤ 1 :=
          pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 measureReal_nonneg)
        exact (mul_le_of_le_one_right
          (pow_nonneg (sub_nonneg.mpr measureReal_le_one) _) hp2).trans hp1
      · exact pow_nonneg hr_nonneg _
    exact (mul_le_mul_of_nonneg_left hK_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hr_nonneg _))

theorem abs_integral_mul_condProdKernelC_sub_le (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} {δ ε : ℝ} (hε_nonneg : 0 ≤ ε)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hδ : ∀ u ∈ Measure.support φ, ∀ v ∈ Measure.support φ,
      dist u x < δ → dist v x < δ → |G u v - G x x| ≤ ε)
    {s c : ℕ} (hcs : c < s) :
    |∫ p, G p.1 p.2 * (((s : ℝ) * ((2 * s - c : ℕ) : ℝ) / 2) *
          condProdKernelC φ s c x p.1 p.2) ∂(φ.prod φ) - G x x| ≤
      ε + (s : ℝ) ^ 2 * (1 - φ.real (Metric.ball x δ)) ^ (s - 1) *
        ∫ p, |G p.1 p.2 - G x x| ∂(φ.prod φ) := by
  have := hM.prob_φ
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  let C_sc : ℝ := (s : ℝ) * ((2 * s - c : ℕ) : ℝ) / 2
  refine abs_integral_pair_kernel_sub_le hM hε_nonneg
    (by positivity : 0 ≤ (s : ℝ) ^ 2 * (1 - p₀) ^ (s - 1))
    (K := fun u v ↦ C_sc * condProdKernelC φ s c x u v)
    (measurable_const.mul (measurable_condProdKernelC φ s c x))
    (fun u v ↦ mul_nonneg (by positivity) (condProdKernelC_nonneg_le_one φ s c x u v).1)
    (fun u v ↦ mul_le_of_le_one_right (by positivity) (condProdKernelC_nonneg_le_one φ s c x u v).2)
    ?_ (fun u v huv ↦ ?_) hG_int hδ
  · rw [integral_const_mul, integral_condProdKernelC_eq_div hM hcs x]
    have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2sc_ne : ((2 * s - c : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [C_sc]; field_simp [hs_ne, h2sc_ne]
  · have h1 : ((2 * s - c : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast Nat.sub_le (2 * s) c
    have hC_le : C_sc ≤ (s : ℝ) ^ 2 := by
      dsimp only [C_sc]; rw [div_le_iff₀ zero_lt_two]
      nlinarith [show (0 : ℝ) ≤ s from Nat.cast_nonneg s]
    have hK_le : condProdKernelC φ s c x u v ≤ (1 - p₀) ^ (s - 1) := by
      rw [condProdKernelC_apply]
      have hdmax : δ ≤ max (dist x u) (dist x v) := by
        rw [not_and_or, not_lt, not_lt] at huv
        rcases huv with hu | hv
        · exact le_trans (by rwa [dist_comm]) (le_max_left _ _)
        · exact le_trans (by rwa [dist_comm]) (le_max_right _ _)
      have hp_max := one_sub_closedBall_pow_le φ x hdmax (s - 1)
      have hp_min : (1 - φ.real (Metric.closedBall x (min (dist x u) (dist x v)))) ^ (s - c - 1) ≤
          1 := pow_le_one₀ (sub_nonneg.mpr measureReal_le_one) (sub_le_self 1 measureReal_nonneg)
      exact (mul_le_of_le_one_left
        (pow_nonneg (sub_nonneg.mpr measureReal_le_one) _) hp_min).trans hp_max
    exact (mul_le_mul_of_nonneg_left hK_le (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC_le (pow_nonneg hr_nonneg _))

private lemma forall_abs_sub_lt_of_pair_bound (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_cont : ContinuousWithinAt (Function.uncurry G)
      (Measure.support φ ×ˢ Measure.support φ) (x, x))
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {J : ℕ → ℕ → ℝ}
    (hbd : ∀ (δ ε₀ : ℝ), 0 ≤ ε₀ →
      (∀ u ∈ Measure.support φ, ∀ v ∈ Measure.support φ,
        dist u x < δ → dist v x < δ → |G u v - G x x| ≤ ε₀) →
      ∀ (s c : ℕ), c < s →
        |J s c - G x x| ≤ ε₀ + C₀ * (s : ℝ) ^ 2 * (1 - φ.real (Metric.ball x δ)) ^ (s - 1) *
          ∫ p, |G p.1 p.2 - G x x| ∂(φ.prod φ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c < s, |J s c - G x x| < ε := by
  have := hM.prob_φ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hG_cont (ε / 2) (half_pos hε)
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  have hr_lt : 1 - p₀ < 1 := sub_lt_self 1 (support_ball_measureReal_pos hx hδ_pos)
  let M : ℝ := ∫ p, |G p.1 p.2 - G x x| ∂(φ.prod φ)
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hlim : Tendsto (fun s : ℕ ↦ C₀ * (s : ℝ) ^ 2 * (1 - p₀) ^ (s - 1) * M) atTop (𝓝 0) := by
    simpa only [mul_assoc, zero_mul, mul_zero] using
      ((tendsto_natCast_pow_mul_pow_atTop_zero 2 hr_nonneg hr_lt).const_mul C₀).mul_const M
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨S₀, fun s hs c hcs ↦ ?_⟩
  have hS_bd : C₀ * (s : ℝ) ^ 2 * (1 - p₀) ^ (s - 1) * M < ε / 2 := by
    have h0 := hS₀ s hs; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  have hδ' : ∀ u ∈ Measure.support φ, ∀ v ∈ Measure.support φ,
      dist u x < δ → dist v x < δ → |G u v - G x x| ≤ ε / 2 := fun u hu_s v hv_s hu hv ↦ by
    have hp : dist (u, v) (x, x) < δ := by rw [Prod.dist_eq]; exact max_lt hu hv
    simpa [Real.dist_eq, Function.uncurry_apply_pair] using (hδ ⟨hu_s, hv_s⟩ hp).le
  linarith [hbd δ (ε / 2) (half_pos hε).le hδ' s c hcs]

/-- Uniform-in-`c ≤ s` Dirac convergence for `condProdKernelA` (`lem:kernel_prod_dirac_convergence`,
part (A)). -/
theorem forall_abs_integral_mul_condProdKernelA_sub_lt (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hg_cont : ContinuousWithinAt g (Measure.support φ) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c ≤ s,
      |∫ u, g u * (((2 * s - c : ℕ) : ℝ) * condProdKernelA φ s c x u) ∂φ - g x| < ε := by
  have := hM.prob_φ
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp hg_cont (ε / 2) (half_pos hε)
  let p₀ : ℝ := φ.real (Metric.ball x δ)
  have hr_nonneg : 0 ≤ 1 - p₀ := sub_nonneg.mpr measureReal_le_one
  have hr_lt : 1 - p₀ < 1 := sub_lt_self 1 (support_ball_measureReal_pos hx hδ_pos)
  let M : ℝ := ∫ u, |g u - g x| ∂φ
  have hM_nonneg : 0 ≤ M := integral_nonneg fun _ ↦ abs_nonneg _
  have hlim : Tendsto (fun s : ℕ ↦ 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * M) atTop (𝓝 0) := by
    simpa only [pow_one, mul_assoc, zero_mul, mul_zero] using
      ((tendsto_natCast_pow_mul_pow_atTop_zero 1 hr_nonneg hr_lt).const_mul (2 : ℝ)).mul_const M
  obtain ⟨S₀, hS₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (half_pos hε)
  refine ⟨max 1 S₀, fun s hs c hcs ↦ ?_⟩
  have hS_bd : 2 * (s : ℝ) * (1 - p₀) ^ (s - 1) * M < ε / 2 := by
    have h0 := hS₀ s (le_trans (le_max_right _ _) hs)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h0
  have hbd := abs_integral_mul_condProdKernelA_sub_le hM (half_pos hε).le hg_int
    (fun u hu_s hu ↦ by simpa [Real.dist_eq] using (hδ hu_s hu).le)
    (le_trans (le_max_left _ _) hs) hcs
  linarith

/-- Uniform-in-`c < s` Dirac convergence for `condProdKernelB` (`lem:kernel_prod_dirac_convergence`,
part (B)). -/
theorem forall_abs_integral_mul_condProdKernelB_sub_lt (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hG_cont : ContinuousWithinAt (Function.uncurry G)
      (Measure.support φ ×ˢ Measure.support φ) (x, x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c < s,
      |∫ p, G p.1 p.2 * ((s : ℝ) * ((2 * s - c : ℕ) : ℝ) *
            condProdKernelB φ s c x p.1 p.2) ∂(φ.prod φ) - G x x| < ε :=
  forall_abs_sub_lt_of_pair_bound hM hx hG_cont zero_le_two
    (fun _ _ hε₀ hδ _ _ hcs ↦ abs_integral_mul_condProdKernelB_sub_le hM hε₀ hG_int hδ hcs) hε

/-- Uniform-in-`c < s` Dirac convergence for `condProdKernelC` (`lem:kernel_prod_dirac_convergence`,
part (C)). -/
theorem forall_abs_integral_mul_condProdKernelC_sub_lt (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hG_cont : ContinuousWithinAt (Function.uncurry G)
      (Measure.support φ ×ˢ Measure.support φ) (x, x)) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c < s,
      |∫ p, G p.1 p.2 * (((s : ℝ) * ((2 * s - c : ℕ) : ℝ) / 2) *
            condProdKernelC φ s c x p.1 p.2) ∂(φ.prod φ) - G x x| < ε :=
  forall_abs_sub_lt_of_pair_bound hM hx hG_cont zero_le_one
    (fun _ _ hε₀ hδ _ _ hcs ↦ by
      simpa only [one_mul] using abs_integral_mul_condProdKernelC_sub_le hM hε₀ hG_int hδ hcs) hε

private lemma tendsto_of_forall_abs_sub_lt {R : ℕ → ℕ → ℝ} {L : ℝ} {s c : ℕ → ℕ}
    (hs_top : Tendsto s atTop atTop) {P : ℕ → ℕ → Prop} (hP : ∀ᶠ n in atTop, P (c n) (s n))
    (hunif : ∀ {ε : ℝ}, 0 < ε → ∃ S₀ : ℕ, ∀ s₀ ≥ S₀, ∀ c₀, P c₀ s₀ → |R s₀ c₀ - L| < ε) :
    Tendsto (fun n ↦ R (s n) (c n)) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨S₀, hS₀⟩ := hunif hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop S₀)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp hP
  refine ⟨max N₀ N₁, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  exact hS₀ (s n) (hN₀ n (le_trans (le_max_left _ _) hn)) (c n)
    (hN₁ n (le_trans (le_max_right _ _) hn))

theorem tendsto_integral_mul_condProdKernelA (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {s c : ℕ → ℕ} (hs_top : Tendsto s atTop atTop) (hcs : ∀ᶠ n in atTop, c n ≤ s n)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hg_cont : ContinuousWithinAt g (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ u, g u * (((2 * s n - c n : ℕ) : ℝ) *
        condProdKernelA φ (s n) (c n) x u) ∂φ) atTop (𝓝 (g x)) :=
  tendsto_of_forall_abs_sub_lt hs_top hcs
    (fun hε ↦ forall_abs_integral_mul_condProdKernelA_sub_lt hM hx hg_int hg_cont hε)

theorem tendsto_integral_mul_condProdKernelB (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {s c : ℕ → ℕ} (hs_top : Tendsto s atTop atTop) (hcs : ∀ᶠ n in atTop, c n < s n)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hG_cont : ContinuousWithinAt (Function.uncurry G)
      (Measure.support φ ×ˢ Measure.support φ) (x, x)) :
    Tendsto (fun n ↦ ∫ p, G p.1 p.2 * ((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) *
        condProdKernelB φ (s n) (c n) x p.1 p.2) ∂(φ.prod φ)) atTop (𝓝 (G x x)) :=
  tendsto_of_forall_abs_sub_lt hs_top hcs
    (fun hε ↦ forall_abs_integral_mul_condProdKernelB_sub_lt hM hx hG_int hG_cont hε)

theorem tendsto_integral_mul_condProdKernelC (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    {s c : ℕ → ℕ} (hs_top : Tendsto s atTop atTop) (hcs : ∀ᶠ n in atTop, c n < s n)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    (hG_cont : ContinuousWithinAt (Function.uncurry G)
      (Measure.support φ ×ˢ Measure.support φ) (x, x)) :
    Tendsto (fun n ↦ ∫ p, G p.1 p.2 * (((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) / 2) *
        condProdKernelC φ (s n) (c n) x p.1 p.2) ∂(φ.prod φ)) atTop (𝓝 (G x x)) :=
  tendsto_of_forall_abs_sub_lt hs_top hcs
    (fun hε ↦ forall_abs_integral_mul_condProdKernelC_sub_lt hM hx hG_int hG_cont hε)

private lemma condExp_ratio_integral_eq (hM : IsNprModel φ f μ σSq P_XY) {c s : ℕ} (hcs : c ≤ s)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Fin (2 * s - c) → Ω → EuclideanSpace ℝ (Fin k) × ℝ}
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    {i j : Fin s} (hj : c ≤ j.1) {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ))
    {K : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hK_meas : Measurable (Function.uncurry K))
    (hK_bd : ∀ u v, 0 ≤ K u v ∧ K u v ≤ 1) {C : ℝ} (hC_nn : 0 ≤ C) {κ_prod : Ω → ℝ}
    (hce : P[κ_prod | MeasurableSpace.comap
        (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
          (coupledRightSample hcs (fun m ↦ W m ω) j).1)) inferInstance] =ᵐ[P]
      fun ω ↦ K (coupledLeftSample hcs (fun m ↦ W m ω) i).1
        (coupledRightSample hcs (fun m ↦ W m ω) j).1)
    (hden : ∫ ω, κ_prod ω ∂P = C⁻¹) :
    ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (P[κ_prod | MeasurableSpace.comap
            (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
              (coupledRightSample hcs (fun m ↦ W m ω) j).1)) inferInstance] ω /
          ∫ ω', κ_prod ω' ∂P) ∂P =
      ∫ p, G p.1 p.2 * (C * K p.1 p.2) ∂(φ.prod φ) := by
  have := hM.prob_φ
  have hT_law : HasLaw (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
      (coupledRightSample hcs (fun m ↦ W m ω) j).1)) (φ.prod φ) P := by
    have hT_eq : (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
        (coupledRightSample hcs (fun m ↦ W m ω) j).1)) = fun ω ↦
        ((W (sharedLeftEmb c s hcs i) ω).1, (W (sharedRightEmb c s hcs j) ω).1) := by
      funext ω; simp only [coupledLeftSample_apply, coupledRightSample_apply]
    rw [hT_eq]
    exact (TauCeti.measurePreserving_eval_pair (fun _ ↦ φ)
      (sharedLeftEmb_ne_sharedRightEmb_of_le hcs hj)).hasLaw.comp (hasLaw_pi_fst hM hW_indep hW_law)
  have hgs_int : Integrable (fun p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦
      G p.1 p.2 * (C * K p.1 p.2)) (φ.prod φ) :=
    (hG_int.bdd_mul (measurable_const.mul hK_meas).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        have hbd := hK_bd p.1 p.2
        dsimp only [Pi.mul_apply]
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (mul_nonneg hC_nn hbd.1)]
        exact mul_le_of_le_one_right hC_nn hbd.2)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have heq_ce : ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (P[κ_prod | MeasurableSpace.comap
            (fun ω ↦ ((coupledLeftSample hcs (fun m ↦ W m ω) i).1,
              (coupledRightSample hcs (fun m ↦ W m ω) j).1)) inferInstance] ω /
          ∫ ω', κ_prod ω' ∂P) ∂P =
      ∫ ω, G (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1 *
        (C * K (coupledLeftSample hcs (fun m ↦ W m ω) i).1
          (coupledRightSample hcs (fun m ↦ W m ω) j).1) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hce] with ω hω
    rw [hω, hden, div_inv_eq_mul, mul_comm _ C]
  rw [heq_ce]; exact hT_law.integral_comp hgs_int.aestronglyMeasurable

section SeqDiracConvergence

variable {s c : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {W : ∀ n, Fin (2 * s n - c n) → Ω n → EuclideanSpace ℝ (Fin k) × ℝ}

theorem tendsto_integral_mul_dnnSelector_coupled_same (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) {g : EuclideanSpace ℝ (Fin k) → ℝ}
    (hg_int : Integrable g φ) (hg_cont : ContinuousWithinAt g (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, g (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 *
        (((2 * s n - c n : ℕ) : ℝ) *
          (dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (i n))) ∂(P n))
      atTop (𝓝 (g x)) := by
  refine (tendsto_integral_mul_condProdKernelA hM hx hs_top (Eventually.of_forall hcs)
    hg_int hg_cont).congr fun n ↦ ?_
  let C_n : ℝ := ((2 * s n - c n : ℕ) : ℝ)
  have hpull := integral_mul_dnnSelector_mul_same hM (hcs n) (hW_indep n) (hW_law n) x
    (hi n) (hg_int.const_mul C_n)
  refine (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)).trans
    (hpull.symm.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_))) <;> ring

theorem tendsto_integral_mul_dnnSelector_coupled_mixed (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) (hj : ∀ n, c n ≤ (j n).1)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ)) (hG_cont : ContinuousWithinAt
      (Function.uncurry G) (Measure.support φ ×ˢ Measure.support φ) (x, x)) :
    Tendsto (fun n ↦ ∫ ω, G (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1
          (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).1 *
        (((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ)) *
          (dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (j n))) ∂(P n))
      atTop (𝓝 (G x x)) := by
  refine (tendsto_integral_mul_condProdKernelB hM hx hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hj n) (j n).isLt) hG_int hG_cont).congr
    fun n ↦ ?_
  let C_n : ℝ := (s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ)
  have hpull := integral_mul_dnnSelector_mul_mixed hM (hcs n) (hW_indep n) (hW_law n) x
    (hi n) (hj n) (G := fun u v ↦ C_n * G u v) (hG_int.const_mul C_n)
  refine (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)).trans
    (hpull.symm.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_))) <;> ring

theorem tendsto_integral_mul_dnnSelector_coupled_disjoint (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, c n ≤ (i n).1) (hj : ∀ n, c n ≤ (j n).1)
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ)) (hG_cont : ContinuousWithinAt
      (Function.uncurry G) (Measure.support φ ×ˢ Measure.support φ) (x, x)) :
    Tendsto (fun n ↦ ∫ ω, G (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1
          (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).1 *
        (((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) / 2) *
          (dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (j n))) ∂(P n))
      atTop (𝓝 (G x x)) := by
  refine (tendsto_integral_mul_condProdKernelC hM hx hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hi n) (i n).isLt) hG_int hG_cont).congr
    fun n ↦ ?_
  let C_n : ℝ := (s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) / 2
  have hpull := integral_mul_dnnSelector_mul_disjoint hM (hcs n) (hW_indep n) (hW_law n) x
    (hi n) (hj n) (G := fun u v ↦ C_n * G u v) (hG_int.const_mul C_n)
  refine (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)).trans
    (hpull.symm.trans (integral_congr_ae (Eventually.of_forall fun _ ↦ ?_))) <;> ring

/-- Exact conditional-expectation form of `lem:kernel_prod_dirac_convergence` part `(A)`. -/
theorem tendsto_integral_mul_condExp_dnnSelector_coupled_same (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n)
    (hXi_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedLeftEmb (c n) (s n) (hcs n) (i n)) ω).1))
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_int : Integrable g φ)
    (hg_cont : ContinuousWithinAt g (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, g (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 *
        (((2 * s n - c n : ℕ) : ℝ) *
          (P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
              dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (i n) |
            MeasurableSpace.comap
              (fun ω' ↦ (coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1)
              inferInstance] ω) ∂(P n))
      atTop (𝓝 (g x)) := by
  have := hM.prob_φ
  refine (tendsto_integral_mul_condProdKernelA hM hx hs_top (Eventually.of_forall hcs)
    hg_int hg_cont).congr fun n ↦ ?_
  have hce := condExp_dnnSelector_mul_same_ae_eq hM (hcs n) (hW_indep n) (hW_law n) x
    (hi n) (hXi_meas n)
  have hXi_law : HasLaw (fun ω ↦ (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1)
      φ (P n) := by
    simpa only [coupledLeftSample_apply] using
      hasLaw_fst_Z hM (hW_law n) (sharedLeftEmb (c n) (s n) (hcs n) (i n))
  have hgs_int : Integrable (fun u ↦ g u * (((2 * s n - c n : ℕ) : ℝ) *
      condProdKernelA φ (s n) (c n) x u)) φ :=
    (hg_int.bdd_mul (measurable_const.mul
        (measurable_condProdKernelA φ (s n) (c n) x)).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        have hbd := condProdKernelA_nonneg_le_one φ (s n) (c n) x u
        dsimp only [Pi.mul_apply]
        rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hbd.1)]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) hbd.2)).congr
      (Eventually.of_forall fun _ ↦ mul_comm _ _)
  have heq_ce : ∫ ω, g (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 *
      (((2 * s n - c n : ℕ) : ℝ) *
        (P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (i n) |
          MeasurableSpace.comap
            (fun ω' ↦ (coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1)
            inferInstance] ω) ∂(P n) =
      ∫ ω, g (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 *
        (((2 * s n - c n : ℕ) : ℝ) * condProdKernelA φ (s n) (c n) x
          (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1) ∂(P n) := by
    refine integral_congr_ae ?_; filter_upwards [hce] with ω hω; rw [hω]
  rw [heq_ce]; exact (hXi_law.integral_comp hgs_int.aestronglyMeasurable).symm

/-- Exact conditional-expectation ratio form of `lem:kernel_prod_dirac_convergence` part `(B)`. -/
theorem tendsto_integral_mul_condExp_dnnSelector_coupled_mixed (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) (hj : ∀ n, c n ≤ (j n).1)
    (hXi_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedLeftEmb (c n) (s n) (hcs n) (i n)) ω).1))
    (hXj_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedRightEmb (c n) (s n) (hcs n) (j n)) ω).1))
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ)) (hG_cont : ContinuousWithinAt
      (Function.uncurry G) (Measure.support φ ×ˢ Measure.support φ) (x, x)) :
    Tendsto (fun n ↦ ∫ ω, G (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1
          (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).1 *
        ((P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
              dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) |
            MeasurableSpace.comap
              (fun ω' ↦ ((coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1,
                (coupledRightSample (hcs n) (fun m ↦ W n m ω') (j n)).1))
              inferInstance] ω /
          ∫ ω', dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) ∂(P n)) ∂(P n))
      atTop (𝓝 (G x x)) := by
  have := hM.prob_φ
  refine (tendsto_integral_mul_condProdKernelB hM hx hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hj n) (j n).isLt) hG_int hG_cont).congr
    fun n ↦ (condExp_ratio_integral_eq hM (hcs n) (hW_indep n) (hW_law n) (hj n) hG_int
      (measurable_condProdKernelB φ (s n) (c n) x)
      (condProdKernelB_nonneg_le_one φ (s n) (c n) x) (by positivity)
      (condExp_dnnSelector_mul_mixed_ae_eq hM (hcs n) (hW_indep n) (hW_law n) x
        (hi n) (hj n) (hXi_meas n) (hXj_meas n))
      (integral_dnnSelector_coupled_mul_mixed hM (hcs n) (hW_indep n) (hW_law n) x
        (hi n) (hj n))).symm

/-- Exact conditional-expectation ratio form of `lem:kernel_prod_dirac_convergence` part `(C)`. -/
theorem tendsto_integral_mul_condExp_dnnSelector_coupled_disjoint (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, c n ≤ (i n).1) (hj : ∀ n, c n ≤ (j n).1)
    (hXi_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedLeftEmb (c n) (s n) (hcs n) (i n)) ω).1))
    (hXj_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedRightEmb (c n) (s n) (hcs n) (j n)) ω).1))
    {G : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hG_int : Integrable (Function.uncurry G) (φ.prod φ)) (hG_cont : ContinuousWithinAt
      (Function.uncurry G) (Measure.support φ ×ˢ Measure.support φ) (x, x)) :
    Tendsto (fun n ↦ ∫ ω, G (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1
          (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).1 *
        ((P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
              dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) |
            MeasurableSpace.comap
              (fun ω' ↦ ((coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1,
                (coupledRightSample (hcs n) (fun m ↦ W n m ω') (j n)).1))
              inferInstance] ω /
          ∫ ω', dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) ∂(P n)) ∂(P n))
      atTop (𝓝 (G x x)) := by
  have := hM.prob_φ
  refine (tendsto_integral_mul_condProdKernelC hM hx hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hi n) (i n).isLt) hG_int hG_cont).congr
    fun n ↦ ?_
  have hden := integral_dnnSelector_coupled_mul_disjoint hM (hcs n) (hW_indep n) (hW_law n) x
    (hi n) (hj n)
  rw [← inv_div ((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ)) 2] at hden
  exact (condExp_ratio_integral_eq hM (hcs n) (hW_indep n) (hW_law n) (hj n) hG_int
    (measurable_condProdKernelC φ (s n) (c n) x)
    (condProdKernelC_nonneg_le_one φ (s n) (c n) x) (by positivity)
    (condExp_dnnSelector_mul_disjoint_ae_eq hM (hcs n) (hW_indep n) (hW_law n) x
      (hi n) (hj n) (hXi_meas n) (hXj_meas n)) hden).symm

/-- Verbatim `L²(φ)` statement of `lem:kernel_prod_dirac_convergence` part `(A)` for `h²`. -/
theorem tendsto_integral_sq_mul_condExp_dnnSelector_coupled_same (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n)
    (hXi_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedLeftEmb (c n) (s n) (hcs n) (i n)) ω).1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh_lp : MemLp h 2 φ)
    (hh_cont : ContinuousWithinAt h (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, h (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 ^ 2 *
        (((2 * s n - c n : ℕ) : ℝ) *
          (P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
              dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (i n) |
            MeasurableSpace.comap
              (fun ω' ↦ (coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1)
              inferInstance] ω) ∂(P n))
      atTop (𝓝 (h x ^ 2)) :=
  tendsto_integral_mul_condExp_dnnSelector_coupled_same hM hx hs_top hcs hW_indep hW_law i hi
    hXi_meas ((hh_lp.integrable_mul hh_lp).congr (Eventually.of_forall fun u ↦ (sq (h u)).symm))
    (hh_cont.pow 2)

/-- Verbatim `L²(φ)` statement of `lem:kernel_prod_dirac_convergence` part `(B)` for
`h(X_i)h(X'_j)`. -/
theorem tendsto_integral_sq_mul_condExp_dnnSelector_coupled_mixed (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) (hj : ∀ n, c n ≤ (j n).1)
    (hXi_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedLeftEmb (c n) (s n) (hcs n) (i n)) ω).1))
    (hXj_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedRightEmb (c n) (s n) (hcs n) (j n)) ω).1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh_lp : MemLp h 2 φ)
    (hh_cont : ContinuousWithinAt h (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, (h (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 *
          h (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).1) *
        ((P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
              dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) |
            MeasurableSpace.comap
              (fun ω' ↦ ((coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1,
                (coupledRightSample (hcs n) (fun m ↦ W n m ω') (j n)).1))
              inferInstance] ω /
          ∫ ω', dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) ∂(P n)) ∂(P n))
      atTop (𝓝 (h x ^ 2)) := by
  have := hM.prob_φ; have hh_int : Integrable h φ := hh_lp.integrable one_le_two
  simpa only [sq] using
    tendsto_integral_mul_condExp_dnnSelector_coupled_mixed hM hx hs_top hcs hW_indep hW_law
      i j hi hj hXi_meas hXj_meas (G := fun u v ↦ h u * h v) (hh_int.mul_prod hh_int)
      (continuousWithinAt_support_mul hh_cont)

/-- Verbatim `L²(φ)` statement of `lem:kernel_prod_dirac_convergence` part `(C)` for
`h(X_i)h(X'_j)`. -/
theorem tendsto_integral_sq_mul_condExp_dnnSelector_coupled_disjoint
    (hM : IsNprModel φ f μ σSq P_XY) {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, c n ≤ (i n).1) (hj : ∀ n, c n ≤ (j n).1)
    (hXi_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedLeftEmb (c n) (s n) (hcs n) (i n)) ω).1))
    (hXj_meas : ∀ n, Measurable (fun ω ↦ (W n (sharedRightEmb (c n) (s n) (hcs n) (j n)) ω).1))
    {h : EuclideanSpace ℝ (Fin k) → ℝ} (hh_lp : MemLp h 2 φ)
    (hh_cont : ContinuousWithinAt h (Measure.support φ) x) :
    Tendsto (fun n ↦ ∫ ω, (h (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).1 *
          h (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).1) *
        ((P n)[fun ω' ↦ dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
              dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) |
            MeasurableSpace.comap
              (fun ω' ↦ ((coupledLeftSample (hcs n) (fun m ↦ W n m ω') (i n)).1,
                (coupledRightSample (hcs n) (fun m ↦ W n m ω') (j n)).1))
              inferInstance] ω /
          ∫ ω', dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω')) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω')) (j n) ∂(P n)) ∂(P n))
      atTop (𝓝 (h x ^ 2)) := by
  have := hM.prob_φ; have hh_int : Integrable h φ := hh_lp.integrable one_le_two
  simpa only [sq] using
    tendsto_integral_mul_condExp_dnnSelector_coupled_disjoint hM hx hs_top hcs hW_indep hW_law
      i j hi hj hXi_meas hXj_meas (G := fun u v ↦ h u * h v) (hh_int.mul_prod hh_int)
      (continuousWithinAt_support_mul hh_cont)

end SeqDiracConvergence

end KernelProdDiracConvergence

/-! ### 4. Covariance Term Corollaries (`lem:omega_sc`) -/

section OmegaScCorollaries

variable {k c s : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ} {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : Fin (2 * s - c) → Ω → EuclideanSpace ℝ (Fin k) × ℝ}

private lemma integral_Y_sq_mul_dnnSelector_eq_profile (hM : IsNprModel φ f μ σSq P_XY)
    {n : ℕ} {Z : Fin n → Ω → EuclideanSpace ℝ (Fin k) × ℝ}
    (hZ_indep : iIndepFun Z P) (hZ_law : ∀ r, HasLaw (Z r) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) (a : Fin n) :
    ∫ ω, (Z a ω).2 ^ 2 * dnnSelector x (fun r ↦ Z r ω) a ∂P =
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, z.2 ^ 2 * dnnSelectorProfile φ n x z.1 ∂P_XY := by
  classical
  have := hM.prob_φ; have := hM.prob_P_XY
  have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
  let π_rest : Measure ({r : Fin n // r ≠ a} → EuclideanSpace ℝ (Fin k) × ℝ) :=
    Measure.pi fun _ ↦ P_XY
  let G : (EuclideanSpace ℝ (Fin k) × ℝ) ×
      ({r : Fin n // r ≠ a} → EuclideanSpace ℝ (Fin k) × ℝ) → ℝ := fun q ↦
    q.1.2 ^ 2 * ∏ r : {r : Fin n // r ≠ a},
      if dist x q.1.1 < dist x (q.2 r).1 then (1 : ℝ) else 0
  have hG_meas : Measurable G := ((measurable_snd.comp measurable_fst).pow_const 2).mul
    (Finset.measurable_prod _ fun r _ ↦ Measurable.ite
      (measurableSet_lt (hdist.comp (measurable_fst.comp measurable_fst))
        (hdist.comp (measurable_fst.comp ((measurable_pi_apply r).comp measurable_snd))))
      measurable_const measurable_const)
  have hG_int : Integrable G (P_XY.prod π_rest) := by
    refine (hM.integrable_Y_sq.abs.comp_fst π_rest).mono hG_meas.aestronglyMeasurable
      (Eventually.of_forall fun q ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_abs]
    have hle : |∏ r : {r : Fin n // r ≠ a},
        if dist x q.1.1 < dist x (q.2 r).1 then (1 : ℝ) else 0| ≤ 1 := by
      rw [abs_of_nonneg (Finset.prod_nonneg fun _ _ ↦ by split_ifs <;> norm_num)]
      exact Finset.prod_le_one₀ (fun _ _ ↦ by split_ifs <;> norm_num)
        (fun _ _ ↦ by split_ifs <;> norm_num)
    exact mul_le_of_le_one_right (abs_nonneg _) hle
  have hsplit_law : HasLaw (fun ω ↦ (Z a ω, fun r : {r : Fin n // r ≠ a} ↦ Z r.1 ω))
      (P_XY.prod π_rest) P :=
    (TauCeti.measurePreserving_piSplitAt (fun _ ↦ P_XY) a).hasLaw.comp
      (hasLaw_pi_Z hZ_indep hZ_law)
  have hrew : (fun ω ↦ (Z a ω).2 ^ 2 * dnnSelector x (fun r ↦ Z r ω) a) =
      G ∘ fun ω ↦ (Z a ω, fun r : {r : Fin n // r ≠ a} ↦ Z r.1 ω) := by
    ext ω; dsimp only [Function.comp_apply, G]; congr 1; rw [dnnSelector_eq_ite_lt]
    split_ifs with h
    · exact (Finset.prod_eq_one fun r _ ↦ by simp [h r.1 r.2]).symm
    · push Not at h; rcases h with ⟨j, hj, hle⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ (⟨j, hj⟩ : {r : Fin n // r ≠ a}))
        (by simp [not_lt.mpr hle])).symm
  rw [hrew, hsplit_law.integral_comp hG_meas.aestronglyMeasurable, integral_prod _ hG_int]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only [G]; rw [integral_const_mul]; congr 1
  rw [integral_fintype_prod_eq_pow
    (fun y : EuclideanSpace ℝ (Fin k) × ℝ ↦ if dist x z.1 < dist x y.1 then (1 : ℝ) else 0)]
  have hsingle : (∫ y : EuclideanSpace ℝ (Fin k) × ℝ,
      if dist x z.1 < dist x y.1 then (1 : ℝ) else 0 ∂P_XY) =
      1 - φ.real (Metric.closedBall x (dist x z.1)) := by
    have hm_ind : Measurable (fun u : EuclideanSpace ℝ (Fin k) ↦
        if dist x z.1 < dist x u then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_lt measurable_const hdist) measurable_const measurable_const
    rw [← Function.comp_def (fun u ↦ if dist x z.1 < dist x u then (1 : ℝ) else 0) Prod.fst,
      hM.measurePreserving_fst.hasLaw.integral_comp hm_ind.aestronglyMeasurable]
    have hind : (fun u : EuclideanSpace ℝ (Fin k) ↦
        if dist x z.1 < dist x u then (1 : ℝ) else 0) =
        (Metric.closedBall x (dist x z.1))ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
      ext u; by_cases hu : dist x z.1 < dist x u <;>
        simp [hu, Metric.mem_closedBall, dist_comm]
    rw [hind, integral_indicator measurableSet_closedBall.compl, setIntegral_const, smul_eq_mul,
      mul_one, probReal_compl_eq_one_sub measurableSet_closedBall]
  rw [hsingle, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  simp only [dnnSelectorProfile_apply]

theorem integral_Y_sq_mul_dnnSelector_coupled_same (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i : Fin s} (hi : i.1 < c) :
    ∫ ω, (coupledLeftSample hcs (fun m ↦ W m ω) i).2 ^ 2 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) i) ∂P =
      ∫ u, (μ u ^ 2 + σSq u) * condProdKernelA φ s c x u ∂φ := by
  have := hM.prob_φ
  simp_rw [dnnSelector_coupled_mul_same hcs x _ hi, coupledLeftSample_apply]
  rw [integral_Y_sq_mul_dnnSelector_eq_profile hM hW_indep hW_law x (sharedLeftEmb c s hcs i)]
  have heq1 : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
        z.2 ^ 2 * dnnSelectorProfile φ (2 * s - c) x z.1 ∂P_XY =
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, condProdKernelA φ s c x z.1 * z.2 ^ 2 ∂P_XY :=
    integral_congr_ae (Eventually.of_forall fun z ↦ by
      dsimp only; rw [← condProdKernelA_eq_dnnSelectorProfile, mul_comm])
  rw [heq1, hM.integral_mul_Y_sq_eq (measurable_condProdKernelA φ s c x)
    ⟨1, fun u ↦ by
      have hbd := condProdKernelA_nonneg_le_one φ s c x u
      rw [abs_of_nonneg hbd.1]; exact hbd.2⟩]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ mul_comm _ _)

private lemma integral_Y_mul_Y_mul_coupled_eq_mu (hM : IsNprModel φ f μ σSq P_XY) (hcs : c ≤ s)
    (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hj : c ≤ j.1) :
    ∫ ω, (coupledLeftSample hcs (fun m ↦ W m ω) i).2 *
          (coupledRightSample hcs (fun m ↦ W m ω) j).2 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ ω, (μ (coupledLeftSample hcs (fun m ↦ W m ω) i).1 *
            μ (coupledRightSample hcs (fun m ↦ W m ω) j).1) *
          (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
            dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P := by
  let a := sharedLeftEmb c s hcs i
  let b := sharedRightEmb c s hcs j
  let g : (Fin (2 * s - c) → EuclideanSpace ℝ (Fin k)) → ℝ := fun X ↦
    dnnSelector x (coupledLeftSample hcs (fun r ↦ (X r, (0 : ℝ)))) i *
      dnnSelector x (coupledRightSample hcs (fun r ↦ (X r, (0 : ℝ)))) j
  have hg_meas : Measurable g :=
    ((measurable_dnnSelector x i).comp ((measurable_coupledLeftSample hcs).comp
      (Measurable.of_eval fun r ↦ (measurable_pi_apply r).prodMk measurable_const))).mul
    ((measurable_dnnSelector x j).comp ((measurable_coupledRightSample hcs).comp
      (Measurable.of_eval fun r ↦ (measurable_pi_apply r).prodMk measurable_const)))
  have hg_bdd : ∃ C, ∀ X, |g X| ≤ C := ⟨1, fun X ↦ by
    have h01 := dnnSelector_nonneg x (coupledLeftSample hcs (fun r ↦ (X r, (0 : ℝ)))) i
    have h02 := dnnSelector_nonneg x (coupledRightSample hcs (fun r ↦ (X r, (0 : ℝ)))) j
    have h11 := dnnSelector_le_one x (coupledLeftSample hcs (fun r ↦ (X r, (0 : ℝ)))) i
    have h21 := dnnSelector_le_one x (coupledRightSample hcs (fun r ↦ (X r, (0 : ℝ)))) j
    rw [abs_of_nonneg (mul_nonneg h01 h02)]
    exact (mul_le_mul_of_nonneg_right h11 h02).trans ((one_mul _).trans_le h21)⟩
  have hind := hM.integral_Y_mul_Y_indep (i := a) (j := b) hW_indep hW_law
    (sharedLeftEmb_ne_sharedRightEmb_of_le hcs hj) hg_meas hg_bdd
  have hsel : ∀ ω, dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
      dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j = g (fun r ↦ (W r ω).1) :=
    fun ω ↦ by
      dsimp only [g]
      simp only [dnnSelector_apply, coupledLeftSample_apply, coupledRightSample_apply]
  have hL : ∫ ω, (coupledLeftSample hcs (fun m ↦ W m ω) i).2 *
        (coupledRightSample hcs (fun m ↦ W m ω) j).2 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ ω, g (fun r ↦ (W r ω).1) * (W a ω).2 * (W b ω).2 ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hsel ω]
      simp only [a, b, coupledLeftSample_apply, coupledRightSample_apply]; ring)
  have hR : ∫ ω, g (fun r ↦ (W r ω).1) * μ (W a ω).1 * μ (W b ω).1 ∂P =
      ∫ ω, (μ (coupledLeftSample hcs (fun m ↦ W m ω) i).1 *
          μ (coupledRightSample hcs (fun m ↦ W m ω) j).1) *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hsel ω]
      simp only [a, b, coupledLeftSample_apply, coupledRightSample_apply]; ring)
  rw [hL, hind, hR]

theorem integral_Y_mul_Y_mul_dnnSelector_coupled_mixed (hM : IsNprModel φ f μ σSq P_XY)
    (hcs : c ≤ s) (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : i.1 < c) (hj : c ≤ j.1) :
    ∫ ω, (coupledLeftSample hcs (fun m ↦ W m ω) i).2 *
          (coupledRightSample hcs (fun m ↦ W m ω) j).2 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ p, (μ p.1 * μ p.2) * condProdKernelB φ s c x p.1 p.2 ∂(φ.prod φ) := by
  have := hM.prob_φ; rw [integral_Y_mul_Y_mul_coupled_eq_mu hM hcs hW_indep hW_law x hj]
  exact integral_mul_dnnSelector_mul_mixed hM hcs hW_indep hW_law x hi hj
    (G := fun u v ↦ μ u * μ v) (hM.integrable_mu.mul_prod hM.integrable_mu)

theorem integral_Y_mul_Y_mul_dnnSelector_coupled_disjoint (hM : IsNprModel φ f μ σSq P_XY)
    (hcs : c ≤ s) (hW_indep : iIndepFun W P) (hW_law : ∀ m, HasLaw (W m) P_XY P)
    (x : EuclideanSpace ℝ (Fin k)) {i j : Fin s} (hi : c ≤ i.1) (hj : c ≤ j.1) :
    ∫ ω, (coupledLeftSample hcs (fun m ↦ W m ω) i).2 *
          (coupledRightSample hcs (fun m ↦ W m ω) j).2 *
        (dnnSelector x (coupledLeftSample hcs (fun m ↦ W m ω)) i *
          dnnSelector x (coupledRightSample hcs (fun m ↦ W m ω)) j) ∂P =
      ∫ p, (μ p.1 * μ p.2) * condProdKernelC φ s c x p.1 p.2 ∂(φ.prod φ) := by
  have := hM.prob_φ; rw [integral_Y_mul_Y_mul_coupled_eq_mu hM hcs hW_indep hW_law x hj]
  exact integral_mul_dnnSelector_mul_disjoint hM hcs hW_indep hW_law x hi hj
    (G := fun u v ↦ μ u * μ v) (hM.integrable_mu.mul_prod hM.integrable_mu)

/-- Uniform-in-`c ≤ s` Dirac convergence for `μ² + σ²` (`lem:omega_sc`, term `(A)`). -/
theorem forall_abs_integral_mu_sq_add_σSq_condProdKernelA_sub_lt (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x)
    (hσ_cont : ContinuousWithinAt σSq (Measure.support φ) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c ≤ s,
      |∫ u, (μ u ^ 2 + σSq u) * (((2 * s - c : ℕ) : ℝ) *
          condProdKernelA φ s c x u) ∂φ - (μ x ^ 2 + σSq x)| < ε :=
  forall_abs_integral_mul_condProdKernelA_sub_lt hM hx
    (((hM.memLp_mu.integrable_mul hM.memLp_mu).congr
      (Eventually.of_forall fun u ↦ (sq (μ u)).symm)).add hM.integrable_σSq)
    ((hμ_cont.pow 2).add hσ_cont) hε

/-- Uniform-in-`c < s` Dirac convergence for `(u, v) ↦ μ u * μ v` (`lem:omega_sc`, term `(B)`). -/
theorem forall_abs_integral_mu_mul_condProdKernelB_sub_lt (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c < s,
      |∫ p, (μ p.1 * μ p.2) * ((s : ℝ) * ((2 * s - c : ℕ) : ℝ) *
          condProdKernelB φ s c x p.1 p.2) ∂(φ.prod φ) - μ x ^ 2| < ε := by
  simpa only [sq] using forall_abs_integral_mul_condProdKernelB_sub_lt hM hx
    (G := fun u v ↦ μ u * μ v) (hM.integrable_mu.mul_prod hM.integrable_mu)
    (continuousWithinAt_support_mul hμ_cont) hε

/-- Uniform-in-`c < s` Dirac convergence for `(u, v) ↦ μ u * μ v` (`lem:omega_sc`, term `(C)`). -/
theorem forall_abs_integral_mu_mul_condProdKernelC_sub_lt (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x) {ε : ℝ} (hε : 0 < ε) :
    ∃ S₀ : ℕ, ∀ s ≥ S₀, ∀ c < s,
      |∫ p, (μ p.1 * μ p.2) * (((s : ℝ) * ((2 * s - c : ℕ) : ℝ) / 2) *
          condProdKernelC φ s c x p.1 p.2) ∂(φ.prod φ) - μ x ^ 2| < ε := by
  simpa only [sq] using forall_abs_integral_mul_condProdKernelC_sub_lt hM hx
    (G := fun u v ↦ μ u * μ v) (hM.integrable_mu.mul_prod hM.integrable_mu)
    (continuousWithinAt_support_mul hμ_cont) hε

section SeqOmegaSc

variable {s c : ℕ → ℕ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {W : ∀ n, Fin (2 * s n - c n) → Ω n → EuclideanSpace ℝ (Fin k) × ℝ}

theorem tendsto_integral_Y_sq_mul_dnnSelector_coupled_same (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x)
    (hσ_cont : ContinuousWithinAt σSq (Measure.support φ) x)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) :
    Tendsto (fun n ↦ ((2 * s n - c n : ℕ) : ℝ) *
        ∫ ω, (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).2 ^ 2 *
          (dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (i n)) ∂(P n))
      atTop (𝓝 (μ x ^ 2 + σSq x)) := by
  refine (tendsto_integral_mul_condProdKernelA hM hx hs_top (Eventually.of_forall hcs)
    (((hM.memLp_mu.integrable_mul hM.memLp_mu).congr
      (Eventually.of_forall fun u ↦ (sq (μ u)).symm)).add hM.integrable_σSq)
    ((hμ_cont.pow 2).add hσ_cont)).congr fun n ↦ ?_
  rw [integral_Y_sq_mul_dnnSelector_coupled_same hM (hcs n) (hW_indep n) (hW_law n) x (hi n),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only [Pi.add_apply]; ring)

theorem tendsto_integral_Y_mul_Y_mul_dnnSelector_coupled_mixed (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, (i n).1 < c n) (hj : ∀ n, c n ≤ (j n).1) :
    Tendsto (fun n ↦ (s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) *
        ∫ ω, (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).2 *
            (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).2 *
          (dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (j n)) ∂(P n))
      atTop (𝓝 (μ x ^ 2)) := by
  simpa only [sq] using (tendsto_integral_mul_condProdKernelB hM hx hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hj n) (j n).isLt) (G := fun u v ↦ μ u * μ v)
    (hM.integrable_mu.mul_prod hM.integrable_mu)
    (continuousWithinAt_support_mul hμ_cont)).congr fun n ↦ by
      rw [integral_Y_mul_Y_mul_dnnSelector_coupled_mixed hM (hcs n) (hW_indep n) (hW_law n) x
        (hi n) (hj n), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

theorem tendsto_integral_Y_mul_Y_mul_dnnSelector_coupled_disjoint (hM : IsNprModel φ f μ σSq P_XY)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ Measure.support φ)
    (hμ_cont : ContinuousWithinAt μ (Measure.support φ) x)
    (hs_top : Tendsto s atTop atTop) (hcs : ∀ n, c n ≤ s n)
    (hW_indep : ∀ n, iIndepFun (W n) (P n)) (hW_law : ∀ n m, HasLaw (W n m) P_XY (P n))
    (i j : ∀ n, Fin (s n)) (hi : ∀ n, c n ≤ (i n).1) (hj : ∀ n, c n ≤ (j n).1) :
    Tendsto (fun n ↦ ((s n : ℝ) * ((2 * s n - c n : ℕ) : ℝ) / 2) *
        ∫ ω, (coupledLeftSample (hcs n) (fun m ↦ W n m ω) (i n)).2 *
            (coupledRightSample (hcs n) (fun m ↦ W n m ω) (j n)).2 *
          (dnnSelector x (coupledLeftSample (hcs n) (fun m ↦ W n m ω)) (i n) *
            dnnSelector x (coupledRightSample (hcs n) (fun m ↦ W n m ω)) (j n)) ∂(P n))
      atTop (𝓝 (μ x ^ 2)) := by
  simpa only [sq] using (tendsto_integral_mul_condProdKernelC hM hx hs_top
    (Eventually.of_forall fun n ↦ lt_of_le_of_lt (hi n) (i n).isLt) (G := fun u v ↦ μ u * μ v)
    (hM.integrable_mu.mul_prod hM.integrable_mu)
    (continuousWithinAt_support_mul hμ_cont)).congr fun n ↦ by
      rw [integral_Y_mul_Y_mul_dnnSelector_coupled_disjoint hM (hcs n) (hW_indep n) (hW_law n) x
        (hi n) (hj n), ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)

end SeqOmegaSc

end OmegaScCorollaries

end Papers.arxiv_2509_12356
