module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanmoy Bera, E. Malavika, "Metric
   Poissonian pair correlation and additive energy", arXiv:2506.15274 (v2),
   https://arxiv.org/abs/2506.15274. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_15274.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Borel–Cantelli Variance Criterion for Metric Poissonian Pair Correlation

This module formalizes the variance-to-MPPC reduction used in Section 4 of Bera–Malavika
(*Metric Poissonian pair correlation and additive energy*, `arXiv:2506.15274v2`), all proved under
standard Lean axioms:

- **Borel–Cantelli + monotonicity sandwich criterion** (`hasMPPC_of_pairCorrelationVar_decay`,
  `hasMPPC_of_pairCorrelationVar_decay_real`): if
  $\mathrm{Var}(R_2(q, \cdot, N)) \le C / (\log N)^{1 + \delta}$ for some $\delta > 0$ and every
  positive rational $q > 0$, then $(a_n)$ has metric Poissonian pair correlation (`HasMPPC a`).
- **Finite-prefix shift invariance** (`hasMPPC_of_shift_two`): dropping two initial terms
  preserves `HasMPPC` whenever later terms stay distinct from the first two.

## Main declarations

- `Papers.arxiv_2506_15274.hasMPPC_iff_ae_hasPPC`
- `Papers.arxiv_2506_15274.hasMPPC_of_pairCorrelationVar_decay`
- `Papers.arxiv_2506_15274.hasMPPC_of_pairCorrelationVar_decay_real`
- `Papers.arxiv_2506_15274.hasMPPC_of_shift_two`

## Source correspondence

- Section 1 (`MPPC_and_additive_energy.tex`, lines 115–125): `hasMPPC_iff_ae_hasPPC`.
- Section 4 (`MPPC_and_additive_energy.tex`, lines 377–393): `hasMPPC_of_pairCorrelationVar_decay`,
  `hasMPPC_of_pairCorrelationVar_decay_real` (Borel–Cantelli reduction along a subexponential
  subsequence $\lfloor \exp(k^{1 / (1 + \delta / 2)}) \rfloor$ combined with a rational
  monotonicity sandwich).
- Section 1 (`MPPC_and_additive_energy.tex`, lines 160–163): `hasMPPC_of_shift_two` (tail
  equivalence between shifted strictly increasing sequences and `⌊n (log n)^K⌋`).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2506_15274

/-! ### 1. Borel–Cantelli and Monotonicity Sandwich Criterion for MPPC -/

section BorelCantelliMPPC

/-- A sequence `a : ℕ → ℕ` has metric Poissonian pair correlation (`HasMPPC a`) if and only if
`n ↦ {a n * α}` has Poissonian pair correlation (`HasPPC`) for Lebesgue-almost every `α : ℝ`. -/
theorem hasMPPC_iff_ae_hasPPC (a : ℕ → ℕ) :
    HasMPPC a ↔ ∀ᵐ α : ℝ ∂volume, HasPPC (fun n ↦ Int.fract ((a n : ℝ) * α)) := by
  rw [hasMPPC_def]
  simp only [hasPPC_def]

private lemma pairCorrelation_fract_mul_add_intCast (s : ℝ) (a : ℕ → ℕ) (α : ℝ)
    (z : ℤ) (N : ℕ) :
    pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * (α + (z : ℝ)))) N =
      pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N := by
  rw [pairCorrelation_fract_mul, pairCorrelation_fract_mul]
  refine congrArg (fun k : ℕ ↦ (k : ℝ) / (N : ℝ)) (congrArg Finset.card ?_)
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  rw [show ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * (α + (z : ℝ))) =
    ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) +
      (((((a p.1 : ℤ) - (a p.2 : ℤ)) * z : ℤ) : ℝ)) by push_cast; ring,
    Real.distInt_add_intCast]

private noncomputable def subseq (δ : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (Real.exp ((k : ℝ) ^ (1 / (1 + δ / 2))))

private lemma one_le_subseq (δ : ℝ) (k : ℕ) : 1 ≤ subseq δ k := by
  unfold subseq; rw [Nat.one_le_floor_iff, Real.one_le_exp_iff]
  exact Real.rpow_nonneg (Nat.cast_nonneg k) _

private lemma subseq_mono {δ : ℝ} (hδ : 0 < δ) : Monotone (subseq δ) := fun _ _ hij ↦
  Nat.floor_mono (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hij) (by positivity)))

private lemma tendsto_subseq_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (subseq δ) atTop atTop :=
  tendsto_nat_floor_atTop.comp <| Real.tendsto_exp_atTop.comp <|
    (tendsto_rpow_atTop (by positivity : 0 < 1 / (1 + δ / 2))).comp tendsto_natCast_atTop_atTop

private lemma tendsto_subseq_ratio {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ ↦ (subseq δ (k + 1) : ℝ) / (subseq δ k : ℝ)) atTop (𝓝 1) := by
  set γ : ℝ := 1 / (1 + δ / 2)
  have hγ0 : 0 < γ := by positivity
  have hγ1 : γ < 1 := by dsimp [γ]; rw [div_lt_one (by linarith)]; linarith
  have hdiff_tendsto : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ γ * (k : ℝ) ^ (-(1 - γ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < 1 - γ)).comp
        tendsto_natCast_atTop_atTop).const_mul γ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ sub_nonneg.mpr
        (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) hγ0.le))
      (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ γ) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
      fun t ht ↦
        (Real.continuousAt_rpow_const t γ (Or.inl (by linarith [ht.1]))).continuousWithinAt
    have hderiv : ∀ t ∈ Set.Ioo (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun x : ℝ ↦ x ^ γ) (γ * t ^ (γ - 1)) t := fun t ht ↦
      Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1]))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ γ)
      (fun t ↦ γ * t ^ (γ - 1)) hlt hcont hderiv
    rw [show ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 by push_cast; ring, div_one] at hslope
    rw [← hslope, show γ - 1 = -(1 - γ) by ring]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hkpos hc.1.le (by linarith)) hγ0.le
  have hexp_ratio :
      Tendsto (fun k : ℕ ↦
          Real.exp (((k + 1 : ℕ) : ℝ) ^ γ) / Real.exp ((k : ℝ) ^ γ)) atTop (𝓝 1) := by
    have hfun :
        (fun k : ℕ ↦ Real.exp (((k + 1 : ℕ) : ℝ) ^ γ) / Real.exp ((k : ℝ) ^ γ)) =
          (fun k : ℕ ↦ Real.exp (((k + 1 : ℕ) : ℝ) ^ γ - (k : ℝ) ^ γ)) := by
      ext k; rw [Real.exp_sub]
    rw [hfun]
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hdiff_tendsto
  have hfloor_div :
      Tendsto (fun k : ℕ ↦ (subseq δ k : ℝ) / Real.exp ((k : ℝ) ^ γ)) atTop (𝓝 1) :=
    tendsto_nat_floor_div_atTop.comp
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop))
  have hprod :
      Tendsto (fun k : ℕ ↦
          ((subseq δ (k + 1) : ℝ) / (Real.exp (((k + 1 : ℕ) : ℝ) ^ γ))) *
            (Real.exp (((k + 1 : ℕ) : ℝ) ^ γ) / Real.exp ((k : ℝ) ^ γ)) /
            ((subseq δ k : ℝ) / Real.exp ((k : ℝ) ^ γ))) atTop (𝓝 1) := by
    convert ((hfloor_div.comp (tendsto_add_atTop_nat 1)).mul hexp_ratio).div hfloor_div one_ne_zero
      using 1
    · ext k; simp
    · norm_num
  refine hprod.congr' (Eventually.of_forall fun k ↦ ?_)
  have hexp_pos1 : Real.exp (((k + 1 : ℕ) : ℝ) ^ γ) ≠ 0 := (Real.exp_pos _).ne'
  have hexp_pos0 : Real.exp ((k : ℝ) ^ γ) ≠ 0 := (Real.exp_pos _).ne'
  have hsub0 : (subseq δ k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_subseq δ k)).ne'
  field_simp [hexp_pos1, hexp_pos0, hsub0]

private lemma summable_log_subseq_rpow_neg {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₁ : ℕ, (∀ k ≥ K₁, 2 ≤ subseq δ k ∧ 0 < Real.log (subseq δ k : ℝ)) ∧
      Summable (fun k : ℕ ↦
        if K₁ ≤ k then (Real.log (subseq δ k : ℝ)) ^ (-(1 + δ)) else 0) := by
  set γ : ℝ := 1 / (1 + δ / 2)
  have hγ0 : 0 < γ := by positivity
  have hprod_gt : 1 < (1 + δ) * γ := by
    dsimp [γ]; rw [mul_one_div, one_lt_div (by linarith)]; linarith
  have hrpow_atTop : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ γ) atTop atTop :=
    (tendsto_rpow_atTop hγ0).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hrpow_atTop.eventually_ge_atTop (max 4 (2 * Real.log 2)))
  refine ⟨K₁, fun k hk ↦ ?_, ?_⟩
  · have hexp_ge : 4 ≤ Real.exp ((k : ℝ) ^ γ) := by
      have h1 := Real.add_one_le_exp (4 : ℝ)
      linarith [Real.exp_le_exp.mpr ((le_max_left _ _).trans (hK₁ k hk))]
    have hsub_ge : 2 ≤ subseq δ k := by
      unfold subseq; rw [Nat.le_floor_iff (by positivity)]; linarith
    exact ⟨hsub_ge, Real.log_pos (by exact_mod_cast (by omega : 1 < subseq δ k))⟩
  · have hsumm_p :
        Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (-(1 + δ))) * (k : ℝ) ^ (-((1 + δ) * γ))) :=
      (Real.summable_nat_rpow.mpr (by linarith)).mul_left _
    rw [← summable_nat_add_iff K₁]
    refine Summable.of_nonneg_of_le (fun j ↦ by split_ifs <;> positivity) (fun j ↦ ?_)
      ((summable_nat_add_iff K₁).mpr hsumm_p)
    have hjk : K₁ ≤ j + K₁ := Nat.le_add_left K₁ j
    simp only [hjk, ↓reduceIte]
    have hlog2_le : 2 * Real.log 2 ≤ ((j + K₁ : ℕ) : ℝ) ^ γ :=
      (le_max_right _ _).trans (hK₁ (j + K₁) hjk)
    have hhalf_k_pos : 0 < (1 / 2 : ℝ) * ((j + K₁ : ℕ) : ℝ) ^ γ := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith
    have hsub_ge_half_exp :
        Real.exp (((j + K₁ : ℕ) : ℝ) ^ γ) / 2 ≤ (subseq δ (j + K₁) : ℝ) := by
      have hlt := Nat.lt_floor_add_one (Real.exp (((j + K₁ : ℕ) : ℝ) ^ γ))
      change Real.exp (((j + K₁ : ℕ) : ℝ) ^ γ) < (subseq δ (j + K₁) : ℝ) + 1 at hlt
      have h1r : (1 : ℝ) ≤ (subseq δ (j + K₁) : ℝ) := by exact_mod_cast one_le_subseq δ (j + K₁)
      linarith
    have hlog_ge :
        (1 / 2 : ℝ) * ((j + K₁ : ℕ) : ℝ) ^ γ ≤ Real.log (subseq δ (j + K₁) : ℝ) := by
      calc (1 / 2 : ℝ) * ((j + K₁ : ℕ) : ℝ) ^ γ
          = ((j + K₁ : ℕ) : ℝ) ^ γ - (1 / 2 : ℝ) * ((j + K₁ : ℕ) : ℝ) ^ γ := by ring
        _ ≤ ((j + K₁ : ℕ) : ℝ) ^ γ - Real.log 2 := by linarith
        _ = Real.log (Real.exp (((j + K₁ : ℕ) : ℝ) ^ γ) / 2) := by
            rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (subseq δ (j + K₁) : ℝ) := Real.log_le_log (by positivity) hsub_ge_half_exp
    calc (Real.log (subseq δ (j + K₁) : ℝ)) ^ (-(1 + δ))
        ≤ ((1 / 2 : ℝ) * ((j + K₁ : ℕ) : ℝ) ^ γ) ^ (-(1 + δ)) :=
          Real.rpow_le_rpow_of_nonpos hhalf_k_pos hlog_ge (by linarith)
      _ = (1 / 2 : ℝ) ^ (-(1 + δ)) * (((j + K₁ : ℕ) : ℝ) ^ γ) ^ (-(1 + δ)) :=
          Real.mul_rpow (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (1 / 2 : ℝ) ^ (-(1 + δ)) * ((j + K₁ : ℕ) : ℝ) ^ (-((1 + δ) * γ)) := by
          rw [← Real.rpow_mul (Nat.cast_nonneg _), show γ * -(1 + δ) = -((1 + δ) * γ) by ring]

private lemma measurable_pairCorrelation_fract_mul (s : ℝ) (a : ℕ → ℕ) (N : ℕ) :
    Measurable (fun α : ℝ ↦ pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N) := by
  have heq :
      (fun α : ℝ ↦ pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N) =
        (fun α : ℝ ↦
          (∑ p ∈ (Finset.Icc 1 N).offDiag,
            if Real.distInt ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) ≤ s / (N : ℝ)
            then (1 : ℝ) else 0) / (N : ℝ)) := by
    ext α; rw [pairCorrelation_fract_mul]; congr 1; rw [Finset.card_filter]; simp
  rw [heq]
  refine Measurable.div_const (Finset.measurable_sum _ fun p _ ↦ ?_) _
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le
    (Real.continuous_distInt.measurable.comp (measurable_const.mul measurable_id)) measurable_const

private lemma integrableOn_pairCorrelation_err_sq (q : ℚ) (a : ℕ → ℕ) (N : ℕ) :
    IntegrableOn
      (fun α : ℝ ↦
        (pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
          2 * (q : ℝ) * (((N : ℝ) - 1) / (N : ℝ))) ^ 2)
      (Set.Ioc (0 : ℝ) 1) volume := by
  set f : ℝ → ℝ := fun α ↦
    (pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
      2 * (q : ℝ) * (((N : ℝ) - 1) / (N : ℝ))) ^ 2
  have hm : AEStronglyMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (((measurable_pairCorrelation_fract_mul (q : ℝ) a N).sub measurable_const).pow_const
      2).aestronglyMeasurable
  set B : ℝ := ((Finset.Icc 1 N).offDiag.card : ℝ) / (N : ℝ) +
    |2 * (q : ℝ) * (((N : ℝ) - 1) / (N : ℝ))|
  have hbdd : ∀ᵐ α ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖f α‖ ≤ B ^ 2 :=
    ae_of_all _ fun α ↦ by
      rw [Real.norm_eq_abs, abs_sq]
      have hpc_nonneg : 0 ≤ pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N := by
        rw [pairCorrelation_def]; positivity
      have hpc_le :
          pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N ≤
            ((Finset.Icc 1 N).offDiag.card : ℝ) / (N : ℝ) := by
        rw [pairCorrelation_def]
        exact div_le_div_of_nonneg_right
          (by exact_mod_cast (Finset.Icc 1 N).offDiag.card_filter_le _) (Nat.cast_nonneg _)
      have habs :
          |pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
              2 * (q : ℝ) * (((N : ℝ) - 1) / (N : ℝ))| ≤ B := by
        calc |pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N -
                2 * (q : ℝ) * (((N : ℝ) - 1) / (N : ℝ))|
            ≤ |pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) N| +
                |2 * (q : ℝ) * (((N : ℝ) - 1) / (N : ℝ))| := abs_sub _ _
          _ ≤ B := by rw [abs_of_nonneg hpc_nonneg]; linarith
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top⟩
  exact Integrable.of_bound hm (B ^ 2) hbdd

private lemma ae_tendsto_subseq_of_pairCorrelationVar_decay {a : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ q : ℚ, 0 < q → ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      pairCorrelationVar (q : ℝ) a N ≤ C / (Real.log (N : ℝ)) ^ (1 + δ)) :
    ∀ᵐ α : ℝ ∂volume, ∀ q : ℚ, 0 < q →
      Tendsto
        (fun k ↦ pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k))
        atTop (𝓝 (2 * (q : ℝ))) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ_univ : μ Set.univ = 1 := by simp [μ, Real.volume_Ioc]
  have hμ_fin : μ Set.univ ≠ ∞ := by rw [hμ_univ]; exact ENNReal.one_ne_top
  obtain ⟨K₁, hK₁_prop, hK₁_summ⟩ := summable_log_subseq_rpow_neg hδ
  have hIoc_ae :
      ∀ᵐ α ∂μ, ∀ q : {q : ℚ // 0 < q}, ∀ m : ℕ,
        ∀ᶠ k in atTop,
          |pairCorrelation (q.1 : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) -
            2 * (q.1 : ℝ) * (((subseq δ k : ℝ) - 1) / (subseq δ k : ℝ))| <
            1 / ((m + 1 : ℕ) : ℝ) := by
    rw [ae_all_iff]; intro q; rw [ae_all_iff]; intro m
    obtain ⟨C, hC, N₀, hN₀⟩ := hvar q.1 q.2
    obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp ((tendsto_subseq_atTop hδ).eventually_ge_atTop N₀)
    set K₂ : ℕ := max K₁ K₀
    set η : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hη : 0 < η := by positivity
    set BadSet : ℕ → Set ℝ := fun k ↦
      {α : ℝ | η ≤
        |pairCorrelation (q.1 : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) -
          2 * (q.1 : ℝ) * (((subseq δ k : ℝ) - 1) / (subseq δ k : ℝ))|}
    have hmarkov : ∀ k : ℕ,
        μ (BadSet k) ≤ ENNReal.ofReal ((1 / η ^ 2) * pairCorrelationVar (q.1 : ℝ) a (subseq δ k)) :=
      fun k ↦ by
        set fk : ℝ → ℝ := fun α ↦
          (pairCorrelation (q.1 : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) -
            2 * (q.1 : ℝ) * (((subseq δ k : ℝ) - 1) / (subseq δ k : ℝ))) ^ 2
        have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
          (integrableOn_pairCorrelation_err_sq q.1 a (subseq δ k)) (η ^ 2)
        have hsub : BadSet k ⊆ {α : ℝ | η ^ 2 ≤ fk α} := fun α hα ↦ by
          have h1 := pow_le_pow_left₀ hη.le hα 2; rwa [sq_abs] at h1
        have hfin : μ {α : ℝ | η ^ 2 ≤ fk α} ≠ ∞ :=
          ne_top_of_le_ne_top hμ_fin (measure_mono (Set.subset_univ _))
        have hint_eq : ∫ α, fk α ∂μ = pairCorrelationVar (q.1 : ℝ) a (subseq δ k) := by
          rw [pairCorrelationVar_def, intervalIntegral.integral_of_le zero_le_one]
        rw [hint_eq] at hmk
        have hreal : (μ (BadSet k)).toReal ≤
            (1 / η ^ 2) * pairCorrelationVar (q.1 : ℝ) a (subseq δ k) := by
          have hmr : μ.real (BadSet k) ≤ μ.real {α : ℝ | η ^ 2 ≤ fk α} := measureReal_mono hsub hfin
          calc (μ (BadSet k)).toReal = μ.real (BadSet k) := rfl
            _ ≤ μ.real {α : ℝ | η ^ 2 ≤ fk α} := hmr
            _ = (1 / η ^ 2) * (η ^ 2 * μ.real {α : ℝ | η ^ 2 ≤ fk α}) := by field_simp [hη.ne']
            _ ≤ (1 / η ^ 2) * pairCorrelationVar (q.1 : ℝ) a (subseq δ k) := by gcongr
        have hfin_bad : μ (BadSet k) ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hsub)
        rw [← ENNReal.ofReal_toReal hfin_bad]
        exact ENNReal.ofReal_le_ofReal hreal
    set g : ℕ → ℝ := fun k ↦
      (1 / η ^ 2) * C * (if K₁ ≤ k then (Real.log (subseq δ k : ℝ)) ^ (-(1 + δ)) else 0)
    have hg_summ : Summable g := hK₁_summ.mul_left ((1 / η ^ 2) * C)
    have hbad_le : ∀ k : ℕ,
        μ (BadSet k) ≤ (if k < K₂ then (1 : ℝ≥0∞) else 0) + ENNReal.ofReal (g k) := fun k ↦ by
      by_cases hk : k < K₂
      · simp only [hk, ↓reduceIte]
        exact ((measure_mono (Set.subset_univ _)).trans_eq hμ_univ).trans le_self_add
      · simp only [hk, ↓reduceIte, zero_add]
        have hkK₂ : K₂ ≤ k := not_lt.mp hk
        have hkK₁ : K₁ ≤ k := le_trans (le_max_left _ _) hkK₂
        have hkK₀ : K₀ ≤ k := le_trans (le_max_right _ _) hkK₂
        have hlog_pos : 0 < Real.log (subseq δ k : ℝ) := (hK₁_prop k hkK₁).2
        have hvar_rpow :
            pairCorrelationVar (q.1 : ℝ) a (subseq δ k) ≤
              C * (Real.log (subseq δ k : ℝ)) ^ (-(1 + δ)) := by
          have h1 := hN₀ (subseq δ k) (hK₀ k hkK₀)
          rw [Real.rpow_neg hlog_pos.le, ← div_eq_mul_inv]; exact h1
        have hg_eq : g k = (1 / η ^ 2) * C * (Real.log (subseq δ k : ℝ)) ^ (-(1 + δ)) := by
          simp [g, hkK₁]
        refine (hmarkov k).trans (ENNReal.ofReal_le_ofReal ?_)
        rw [hg_eq, mul_assoc]; exact mul_le_mul_of_nonneg_left hvar_rpow (by positivity)
    have htsum_ne_top : ∑' k : ℕ, μ (BadSet k) ≠ ∞ := by
      have h1 : (∑' k : ℕ, (if k < K₂ then (1 : ℝ≥0∞) else 0)) < ∞ := by
        rw [tsum_eq_sum (s := Finset.range K₂)]
        · simp
        · intro k hk; rw [Finset.mem_range] at hk; simp [hk]
      have hsum_le :
          ∑' k : ℕ, μ (BadSet k) ≤
            (∑' k : ℕ, (if k < K₂ then (1 : ℝ≥0∞) else 0)) + ∑' k : ℕ, ENNReal.ofReal (g k) :=
        (CompleteLattice.summable.tsum_le_tsum hbad_le CompleteLattice.summable).trans_eq
          (CompleteLattice.summable.tsum_add CompleteLattice.summable)
      exact (hsum_le.trans_lt (ENNReal.add_lt_top.mpr ⟨h1, hg_summ.tsum_ofReal_lt_top⟩)).ne
    filter_upwards [ae_eventually_notMem htsum_ne_top] with α hα
    exact hα.mono fun k hk ↦ by simpa [BadSet, η] using hk
  set Good : ℝ → Prop := fun α ↦ ∀ q : ℚ, 0 < q →
    Tendsto (fun k ↦ pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k))
      atTop (𝓝 (2 * (q : ℝ)))
  have hGood_Ioc : ∀ᵐ α ∂μ, Good α := by
    filter_upwards [hIoc_ae] with α hα q hq
    have hmean_tendsto :
        Tendsto (fun k ↦ 2 * (q : ℝ) * (((subseq δ k : ℝ) - 1) / (subseq δ k : ℝ)))
          atTop (𝓝 (2 * (q : ℝ))) := by
      have hratio : Tendsto (fun k ↦ (((subseq δ k : ℝ) - 1) / (subseq δ k : ℝ))) atTop (𝓝 1) := by
        have hinv : Tendsto (fun k ↦ 1 - 1 / (subseq δ k : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_subseq_atTop hδ)))
        refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
        have hpos : (subseq δ k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (one_le_subseq δ k)).ne'
        field_simp [hpos]
      simpa using hratio.const_mul (2 * (q : ℝ))
    have hdiff_zero :
        Tendsto
          (fun k ↦ pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) -
            2 * (q : ℝ) * (((subseq δ k : ℝ) - 1) / (subseq δ k : ℝ)))
          atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hα ⟨q, hq⟩ m)
      refine ⟨K, fun k hk ↦ ?_⟩
      have hKk := hK k hk
      push_cast at hKk
      rw [Real.dist_eq, sub_zero]
      exact hKk.trans hm
    simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hmean_tendsto
  have hGood_add_int : ∀ (α : ℝ) (z : ℤ), Good (α + (z : ℝ)) ↔ Good α := fun α z ↦ by
    simp only [Good, pairCorrelation_fract_mul_add_intCast]
  set Bad : Set ℝ := {α : ℝ | ¬ Good α}
  have hBad_Ioc : volume (Bad ∩ Set.Ioc (0 : ℝ) 1) = 0 := by
    have hμ : μ Bad = 0 := ae_iff.mp hGood_Ioc
    rwa [Measure.restrict_apply' measurableSet_Ioc] at hμ
  have hBad_cover : Bad ⊆ ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) '' (Bad ∩ Set.Ioc (0 : ℝ) 1) := by
    intro α hα
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc one_pos α 0
    simp only [zsmul_eq_mul, mul_one, zero_add] at hn
    refine Set.mem_iUnion.mpr ⟨-n, α + (n : ℝ), ⟨by simpa [Bad, hGood_add_int] using hα, hn⟩,
      by push_cast; ring⟩
  have hBad_zero : volume Bad = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume Bad
        ≤ volume (⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) '' (Bad ∩ Set.Ioc (0 : ℝ) 1)) :=
          measure_mono hBad_cover
      _ ≤ ∑' z : ℤ, volume ((fun x : ℝ ↦ x + (z : ℝ)) '' (Bad ∩ Set.Ioc (0 : ℝ) 1)) :=
          measure_iUnion_le _
      _ = ∑' _z : ℤ, volume (Bad ∩ Set.Ioc (0 : ℝ) 1) := tsum_congr fun z ↦ by
          rw [Set.image_add_right, measure_preimage_add_right]
      _ = 0 := by simp [hBad_Ioc]
  exact ae_iff.mpr hBad_zero

private lemma pairCorrelation_mono_cut {q s : ℝ} {x : ℕ → ℝ} {M N : ℕ}
    (hM : 0 < M) (hMN : M ≤ N) (hcut : q / (M : ℝ) ≤ s / (N : ℝ)) :
    (M : ℝ) * pairCorrelation q x M ≤ (N : ℝ) * pairCorrelation s x N := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hM hMN)
  rw [pairCorrelation_def, pairCorrelation_def, mul_div_cancel₀ _ hMpos.ne',
    mul_div_cancel₀ _ hNpos.ne']
  exact_mod_cast Finset.card_le_card fun p hp ↦ by
    simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hMN⟩, ⟨hp.1.2.1.1, hp.1.2.1.2.trans hMN⟩, hp.1.2.2⟩,
      hp.2.trans hcut⟩

private lemma exists_subseq_bracket {δ : ℝ} (hδ : 0 < δ) {K N : ℕ} (hN : subseq δ K ≤ N) :
    ∃ k : ℕ, K ≤ k ∧ subseq δ k ≤ N ∧ N < subseq δ (k + 1) := by
  have hex_gt : ∃ m : ℕ, N < subseq δ m := by
    obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((tendsto_subseq_atTop hδ).eventually_gt_atTop N)
    exact ⟨m₀, hm₀ m₀ le_rfl⟩
  classical
  set m : ℕ := Nat.find hex_gt
  have hm_gt : N < subseq δ m := Nat.find_spec hex_gt
  have hm_gt_K : K < m := by
    by_contra hle; have h1 := subseq_mono hδ (not_lt.mp hle); omega
  refine ⟨m - 1, by omega, ?_, by rwa [show m - 1 + 1 = m by omega]⟩
  by_contra hnot; exact Nat.find_min hex_gt (by omega : m - 1 < m) (not_le.mp hnot)

/-- If `pairCorrelationVar (q : ℝ) a N ≤ C / (log N) ^ (1 + δ)` for some `δ > 0` and every positive
rational `q > 0`, then `a` has metric Poissonian pair correlation (`HasMPPC a`). -/
theorem hasMPPC_of_pairCorrelationVar_decay {a : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ q : ℚ, 0 < q → ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      pairCorrelationVar (q : ℝ) a N ≤ C / (Real.log (N : ℝ)) ^ (1 + δ)) :
    HasMPPC a := by
  rw [hasMPPC_def]
  filter_upwards [ae_tendsto_subseq_of_pairCorrelationVar_decay hδ hvar] with α hα s hs
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (show max 0 (u / 2) < s by
      simp only [max_lt_iff]; exact ⟨hs, by linarith⟩)
    have hq₁_pos : 0 < q₁ := by exact_mod_cast (lt_of_le_of_lt (le_max_left 0 (u / 2)) hq₁_lo)
    have hu_lt : u < 2 * (q₁ : ℝ) := by linarith [lt_of_le_of_lt (le_max_right 0 (u / 2)) hq₁_lo]
    have hratio_inv :
        Tendsto (fun k : ℕ ↦ (subseq δ k : ℝ) / (subseq δ (k + 1) : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_subseq_ratio hδ).inv₀ one_ne_zero
    have hprod_lo : Tendsto (fun k : ℕ ↦ ((subseq δ k : ℝ) / (subseq δ (k + 1) : ℝ)) *
        pairCorrelation (q₁ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k))
        atTop (𝓝 (2 * (q₁ : ℝ))) := by simpa using hratio_inv.mul (hα q₁ hq₁_pos)
    have hcut_lim : 1 < s / (q₁ : ℝ) := (one_lt_div (Rat.cast_pos.mpr hq₁_pos)).mpr hq₁_hi
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hprod_lo.eventually (eventually_gt_nhds hu_lt))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      ((tendsto_subseq_ratio hδ).eventually (eventually_le_nhds hcut_lim))
    refine eventually_atTop.mpr ⟨subseq δ (max K₁ K₂), fun N hN ↦ ?_⟩
    obtain ⟨k, hk_ge_K, hk_le_N, hk_gt_N⟩ := exists_subseq_bracket hδ hN
    have hk_pos : (0 : ℝ) < (subseq δ k : ℝ) := Nat.cast_pos.mpr (one_le_subseq δ k)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_subseq δ k) hk_le_N)
    have hcut : (q₁ : ℝ) / (subseq δ k : ℝ) ≤ s / (N : ℝ) := by
      have hratio_le : (N : ℝ) / (subseq δ k : ℝ) ≤ s / (q₁ : ℝ) := by
        calc (N : ℝ) / (subseq δ k : ℝ)
            ≤ (subseq δ (k + 1) : ℝ) / (subseq δ k : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hk_gt_N.le) hk_pos.le
          _ ≤ s / (q₁ : ℝ) := hK₂ k (le_trans (le_max_right _ _) hk_ge_K)
      rw [div_le_div_iff₀ hk_pos hN_pos]
      have h1 := (div_le_div_iff₀ hk_pos (Rat.cast_pos.mpr hq₁_pos)).mp hratio_le; linarith
    have hmono := pairCorrelation_mono_cut (x := fun n ↦ Int.fract ((a n : ℝ) * α))
      (one_le_subseq δ k) hk_le_N hcut
    have hpc_nn :
        0 ≤ pairCorrelation (q₁ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) := by
      rw [pairCorrelation_def]; positivity
    calc u < ((subseq δ k : ℝ) / (subseq δ (k + 1) : ℝ)) *
          pairCorrelation (q₁ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) :=
          hK₁ k (le_trans (le_max_left _ _) hk_ge_K)
      _ ≤ ((subseq δ k : ℝ) / (N : ℝ)) *
          pairCorrelation (q₁ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ k) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hk_pos.le hN_pos (by exact_mod_cast hk_gt_N.le)) hpc_nn
      _ ≤ pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]; linarith
  · obtain ⟨q₂, hq₂_lo, _⟩ := exists_rat_btwn (show s < v / 2 by linarith)
    have hq₂_pos : 0 < q₂ := Rat.cast_pos.mp (hs.trans hq₂_lo)
    have hv_gt : 2 * (q₂ : ℝ) < v := by linarith
    have hprod_hi : Tendsto (fun k : ℕ ↦ ((subseq δ (k + 1) : ℝ) / (subseq δ k : ℝ)) *
        pairCorrelation (q₂ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ (k + 1)))
        atTop (𝓝 (2 * (q₂ : ℝ))) := by
      simpa using (tendsto_subseq_ratio hδ).mul ((hα q₂ hq₂_pos).comp (tendsto_add_atTop_nat 1))
    have hcut_lim : 1 < (q₂ : ℝ) / s := (one_lt_div hs).mpr hq₂_lo
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hprod_hi.eventually (eventually_lt_nhds hv_gt))
    obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp
      ((tendsto_subseq_ratio hδ).eventually (eventually_le_nhds hcut_lim))
    refine eventually_atTop.mpr ⟨subseq δ (max K₁ K₂), fun N hN ↦ ?_⟩
    obtain ⟨k, hk_ge_K, hk_le_N, hk_gt_N⟩ := exists_subseq_bracket hδ hN
    have hk_pos : (0 : ℝ) < (subseq δ k : ℝ) := Nat.cast_pos.mpr (one_le_subseq δ k)
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (one_le_subseq δ k) hk_le_N)
    have hsucc_pos : (0 : ℝ) < (subseq δ (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (one_le_subseq δ (k + 1))
    have hcut : s / (N : ℝ) ≤ (q₂ : ℝ) / (subseq δ (k + 1) : ℝ) := by
      have hratio_le : (subseq δ (k + 1) : ℝ) / (N : ℝ) ≤ (q₂ : ℝ) / s := by
        calc (subseq δ (k + 1) : ℝ) / (N : ℝ)
            ≤ (subseq δ (k + 1) : ℝ) / (subseq δ k : ℝ) :=
              div_le_div_of_nonneg_left hsucc_pos.le hk_pos (by exact_mod_cast hk_le_N)
          _ ≤ (q₂ : ℝ) / s := hK₂ k (le_trans (le_max_right _ _) hk_ge_K)
      rw [div_le_div_iff₀ hN_pos hsucc_pos]
      have h1 := (div_le_div_iff₀ hN_pos hs).mp hratio_le; linarith
    have hmono := pairCorrelation_mono_cut (x := fun n ↦ Int.fract ((a n : ℝ) * α))
      (lt_of_lt_of_le (one_le_subseq δ k) hk_le_N) hk_gt_N.le hcut
    have hpc_nn :
        0 ≤ pairCorrelation (q₂ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ (k + 1)) := by
      rw [pairCorrelation_def]; positivity
    calc pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N
        ≤ ((subseq δ (k + 1) : ℝ) / (N : ℝ)) *
            pairCorrelation (q₂ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ (k + 1)) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hN_pos]; linarith
      _ ≤ ((subseq δ (k + 1) : ℝ) / (subseq δ k : ℝ)) *
            pairCorrelation (q₂ : ℝ) (fun n ↦ Int.fract ((a n : ℝ) * α)) (subseq δ (k + 1)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left hsucc_pos.le hk_pos (by exact_mod_cast hk_le_N)) hpc_nn
      _ < v := hK₁ k (le_trans (le_max_left _ _) hk_ge_K)

/-- Real-parameter convenience wrapper for `hasMPPC_of_pairCorrelationVar_decay`. -/
theorem hasMPPC_of_pairCorrelationVar_decay_real {a : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hvar : ∀ s : ℝ, 0 < s → ∃ C > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      pairCorrelationVar s a N ≤ C / (Real.log (N : ℝ)) ^ (1 + δ)) :
    HasMPPC a :=
  hasMPPC_of_pairCorrelationVar_decay hδ fun q hq ↦ hvar (q : ℝ) (Rat.cast_pos.mpr hq)

end BorelCantelliMPPC

/-! ### 2. Tail Shift Invariance for Metric Poissonian Pair Correlation -/

section ShiftInvariance

private noncomputable def unitChi (ε x : ℝ) : ℝ := if Real.distInt x ≤ ε then 1 else 0

private lemma unitChi_add_intCast (ε x : ℝ) (z : ℤ) : unitChi ε (x + z) = unitChi ε x := by
  simp only [unitChi, Real.distInt_add_intCast]

private lemma unitChi_neg (ε x : ℝ) : unitChi ε (-x) = unitChi ε x := by
  simp only [unitChi, Real.distInt_neg]

private lemma measurable_unitChi (ε : ℝ) : Measurable (unitChi ε) :=
  Measurable.ite (measurableSet_le Real.continuous_distInt.measurable measurable_const)
    measurable_const measurable_const

private lemma unitChi_norm_le (ε x : ℝ) : ‖unitChi ε x‖ ≤ 1 := by
  unfold unitChi; rw [Real.norm_eq_abs]; split_ifs <;> norm_num

private lemma intervalIntegrable_unitChi (ε a b : ℝ) :
    IntervalIntegrable (unitChi ε) volume a b := by
  have hbdd :
      (fun x ↦ ‖unitChi ε x‖) ≤ᵐ[volume.restrict (Set.uIoc a b)] fun _ ↦ ‖(1 : ℝ)‖ :=
    ae_of_all _ fun x ↦ by dsimp only; rw [norm_one]; exact unitChi_norm_le ε x
  exact (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := a) (b := b)).mono_fun
    (measurable_unitChi ε).aestronglyMeasurable hbdd

private lemma unitChi_eq_ite_on_Icc {ε x : ℝ} (hε : ε < 1 / 2)
    (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    unitChi ε x = if x ∈ Set.Icc (-ε) ε then 1 else 0 := by
  unfold unitChi
  refine if_congr ?_ rfl rfl
  rw [Set.mem_Icc, ← abs_le]
  refine ⟨fun hdist ↦ ?_, fun hxε ↦ (Real.distInt_le_abs x).trans hxε⟩
  obtain ⟨m, hm⟩ := Real.exists_int_distInt_eq x
  have hxabs : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hm_lt : |(m : ℝ)| < 1 := by
    calc |(m : ℝ)| = |x - (x - m)| := by ring_nf
      _ ≤ |x| + |x - m| := abs_sub _ _
      _ = |x| + Real.distInt x := by rw [hm]
      _ ≤ 1 / 2 + ε := add_le_add hxabs hdist
      _ < 1 := by linarith
  have hm0 : m = 0 := by
    by_contra hne
    have h1r : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hm0, Int.cast_zero, sub_zero] at hm
  rwa [← hm]

private lemma integral_unitChi_le {ε : ℝ} (hε : 0 ≤ ε) :
    ∫ x in (0 : ℝ)..1, unitChi ε x ≤ 2 * ε := by
  by_cases hhalf : 1 / 2 ≤ ε
  · calc ∫ x in (0 : ℝ)..1, unitChi ε x
        ≤ ∫ _x in (0 : ℝ)..1, (1 : ℝ) :=
          intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_unitChi ε 0 1)
            intervalIntegrable_const fun x _ ↦ by unfold unitChi; split_ifs <;> norm_num
      _ = 1 := by simp
      _ ≤ 2 * ε := by linarith
  · push Not at hhalf
    have hper : Function.Periodic (unitChi ε) 1 := fun x ↦ by
      simpa using unitChi_add_intCast ε x 1
    have hshift := hper.intervalIntegral_add_eq 0 (-1 / 2 : ℝ)
    rw [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by ring] at hshift
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_unitChi ε (-1 / 2) (-ε)) (intervalIntegrable_unitChi ε (-ε) (1 / 2))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_unitChi ε (-ε) ε) (intervalIntegrable_unitChi ε ε (1 / 2))
    have hL : ∫ x in (-1 / 2 : ℝ)..(-ε), unitChi ε x = 0 := by
      rw [← intervalIntegral.integral_zero (a := (-1 / 2 : ℝ)) (b := -ε) (E := ℝ)]
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ ?_
      have hnot : x ∉ Set.Icc (-ε) ε := fun h ↦ by linarith [h.1, hx.2]
      rw [unitChi_eq_ite_on_Icc hhalf ⟨hx.1.le, by linarith [hx.2, hε, hhalf]⟩]
      simp [hnot]
    have hR : ∫ x in ε..(1 / 2 : ℝ), unitChi ε x = 0 := by
      rw [← intervalIntegral.integral_zero (a := ε) (b := (1 / 2 : ℝ)) (E := ℝ)]
      refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ ?_
      have hnot : x ∉ Set.Icc (-ε) ε := fun h ↦ by linarith [h.2, hx.1]
      rw [unitChi_eq_ite_on_Icc hhalf ⟨by linarith [hx.1, hε, hhalf], hx.2.le⟩]
      simp [hnot]
    have hM : ∫ x in (-ε)..ε, unitChi ε x = 2 * ε := by
      have hcongr : ∫ x in (-ε)..ε, unitChi ε x = ∫ _x in (-ε)..ε, (1 : ℝ) :=
        intervalIntegral.integral_congr_Ioo_of_le (by linarith) fun x hx ↦ by
          have hmem : x ∈ Set.Icc (-ε) ε := ⟨hx.1.le, hx.2.le⟩
          rw [unitChi_eq_ite_on_Icc hhalf ⟨by linarith [hx.1, hhalf], by linarith [hx.2, hhalf]⟩]
          simp [hmem]
      rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
      ring
    linarith

private lemma integral_unitChi_mul_int_le {ε : ℝ} (hε : 0 ≤ ε) {v : ℤ} (hv : v ≠ 0) :
    ∫ α in (0 : ℝ)..1, unitChi ε ((v : ℝ) * α) ≤ 2 * ε := by
  let u : ℕ := v.natAbs
  have hu : 1 ≤ u := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv)
  have hupos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  have hchi_eq : ∀ α : ℝ, unitChi ε ((v : ℝ) * α) = unitChi ε ((u : ℝ) * α) := fun α ↦ by
    rcases Int.natAbs_eq v with h | h
    · have hv_eq : (v : ℝ) = (u : ℝ) :=
        (congrArg (Int.cast (R := ℝ)) h).trans (Int.cast_natCast _)
      rw [hv_eq]
    · have hv_eq : (v : ℝ) = -(u : ℝ) := by
        calc (v : ℝ) = ((-(v.natAbs : ℤ) : ℤ) : ℝ) := congrArg (Int.cast (R := ℝ)) h
          _ = -(u : ℝ) := by rw [Int.cast_neg, Int.cast_natCast]
      rw [hv_eq, neg_mul, unitChi_neg]
  simp_rw [hchi_eq]
  rw [intervalIntegral.integral_comp_mul_left (unitChi ε) hupos.ne', mul_zero, mul_one, smul_eq_mul]
  have hper : Function.Periodic (unitChi ε) 1 := fun x ↦ by
    simpa using unitChi_add_intCast ε x 1
  have hns := hper.intervalIntegral_add_zsmul_eq (u : ℤ) 0
    (fun t₁ t₂ ↦ intervalIntegrable_unitChi ε t₁ t₂)
  simp only [zero_add, zsmul_eq_mul, mul_one, Int.cast_natCast] at hns
  rw [hns, ← mul_assoc, inv_mul_cancel₀ hupos.ne', one_mul]
  exact integral_unitChi_le hε

private noncomputable def shiftHit (a : ℕ → ℕ) (j r k : ℕ) (α : ℝ) : ℝ :=
  ∑ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
    unitChi ((r : ℝ) / (2 : ℝ) ^ k) ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α)

private noncomputable def shiftErr (a : ℕ → ℕ) (r k : ℕ) (α : ℝ) : ℝ :=
  (shiftHit a 1 r k α + shiftHit a 2 r k α) / (2 : ℝ) ^ k

private lemma shiftErr_nonneg (a : ℕ → ℕ) (r k : ℕ) (α : ℝ) : 0 ≤ shiftErr a r k α := by
  have hhit : ∀ j, 0 ≤ shiftHit a j r k α := fun j ↦
    Finset.sum_nonneg fun m _ ↦ by unfold unitChi; split_ifs <;> norm_num
  exact div_nonneg (add_nonneg (hhit 1) (hhit 2)) (by positivity)

private lemma shiftErr_add_intCast (a : ℕ → ℕ) (r k : ℕ) (α : ℝ) (z : ℤ) :
    shiftErr a r k (α + (z : ℝ)) = shiftErr a r k α := by
  have hhit : ∀ j, shiftHit a j r k (α + (z : ℝ)) = shiftHit a j r k α := fun j ↦
    Finset.sum_congr rfl fun m _ ↦ by
      rw [show ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * (α + (z : ℝ))) =
        ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α) +
          (((((a m : ℤ) - (a j : ℤ)) * z : ℤ) : ℝ)) by push_cast; ring,
        unitChi_add_intCast]
  simp only [shiftErr, hhit]

private lemma measurable_shiftErr (a : ℕ → ℕ) (r k : ℕ) : Measurable (shiftErr a r k) := by
  have hhit : ∀ j, Measurable (shiftHit a j r k) := fun j ↦
    Finset.measurable_sum _ fun m _ ↦
      (measurable_unitChi _).comp (measurable_const.mul measurable_id)
  exact ((hhit 1).add (hhit 2)).div_const _

private lemma integrableOn_shiftErr (a : ℕ → ℕ) (r k : ℕ) :
    IntegrableOn (shiftErr a r k) (Set.Ioc (0 : ℝ) 1) volume := by
  have hm : AEStronglyMeasurable (shiftErr a r k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (measurable_shiftErr a r k).aestronglyMeasurable
  set B : ℝ := 2 * (((Finset.Icc 3 (2 ^ (k + 1))).card : ℝ)) / (2 : ℝ) ^ k
  have hbdd : ∀ᵐ α ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖shiftErr a r k α‖ ≤ B :=
    ae_of_all _ fun α ↦ by
      rw [Real.norm_of_nonneg (shiftErr_nonneg a r k α)]
      have hhit : ∀ j, shiftHit a j r k α ≤ (Finset.Icc 3 (2 ^ (k + 1))).card := fun j ↦ by
        calc shiftHit a j r k α
            ≤ ∑ _m ∈ Finset.Icc 3 (2 ^ (k + 1)), (1 : ℝ) :=
              Finset.sum_le_sum fun m _ ↦ by unfold unitChi; split_ifs <;> norm_num
          _ = (Finset.Icc 3 (2 ^ (k + 1))).card := by simp
      dsimp only [shiftErr, B]
      exact div_le_div_of_nonneg_right (by linarith [hhit 1, hhit 2]) (by positivity)
  have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
        exact ENNReal.one_lt_top⟩
  exact Integrable.of_bound hm B hbdd

private lemma integral_shiftErr_le {a : ℕ → ℕ} (hne : ∀ m, 3 ≤ m → a m ≠ a 1 ∧ a m ≠ a 2)
    (r k : ℕ) :
    ∫ α in (0 : ℝ)..1, shiftErr a r k α ≤ 8 * (r : ℝ) * (1 / 2 : ℝ) ^ k := by
  set ε : ℝ := (r : ℝ) / (2 : ℝ) ^ k
  have hε : 0 ≤ ε := by positivity
  have hint_term : ∀ j ∈ ({1, 2} : Finset ℕ), ∀ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
      IntervalIntegrable
        (fun α : ℝ ↦ unitChi ε ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α)) volume 0 1 :=
    fun j _ m _ ↦ by
      have hm : AEStronglyMeasurable
          (fun α : ℝ ↦ unitChi ε ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α))
          (volume.restrict (Set.uIoc 0 1)) :=
        ((measurable_unitChi ε).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
      exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm
        (ae_of_all _ fun α ↦ by
          dsimp only; rw [norm_one]; exact unitChi_norm_le ε _)
  have hhit_le : ∀ j, (j = 1 ∨ j = 2) →
      ∫ α in (0 : ℝ)..1, shiftHit a j r k α ≤ 4 * (r : ℝ) := fun j hj ↦ by
    have hj' : j ∈ ({1, 2} : Finset ℕ) := by rcases hj with rfl | rfl <;> simp
    rw [show (fun α ↦ shiftHit a j r k α) =
        fun α ↦ ∑ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
          unitChi ε ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α) from rfl,
      intervalIntegral.integral_finsetSum (fun m hm ↦ hint_term j hj' m hm)]
    have hterm : ∀ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
        ∫ α in (0 : ℝ)..1, unitChi ε ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α) ≤ 2 * ε :=
      fun m hm ↦ by
        have hm3 : 3 ≤ m := (Finset.mem_Icc.mp hm).1
        have hne_mj : (a m : ℤ) - (a j : ℤ) ≠ 0 := by
          rcases hj with rfl | rfl
          · exact sub_ne_zero.mpr (by exact_mod_cast (hne m hm3).1)
          · exact sub_ne_zero.mpr (by exact_mod_cast (hne m hm3).2)
        exact integral_unitChi_mul_int_le hε hne_mj
    have hcard_nat : ∀ M : ℕ, (Finset.Icc 3 M).card ≤ M := fun M ↦ by
      rw [Nat.card_Icc]; omega
    have hcard : ((Finset.Icc 3 (2 ^ (k + 1))).card : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast hcard_nat (2 ^ (k + 1))
    calc ∑ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
            ∫ α in (0 : ℝ)..1, unitChi ε ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α)
        ≤ ∑ _m ∈ Finset.Icc 3 (2 ^ (k + 1)), 2 * ε := Finset.sum_le_sum hterm
      _ = ((Finset.Icc 3 (2 ^ (k + 1))).card : ℝ) * (2 * ε) := by simp
      _ ≤ (2 : ℝ) ^ (k + 1) * (2 * ε) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 4 * (r : ℝ) := by dsimp [ε]; rw [pow_succ]; field_simp; ring
  have hint_hit1 : IntervalIntegrable (shiftHit a 1 r k) volume 0 1 := by
    have hsum : shiftHit a 1 r k = ∑ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
        fun α ↦ unitChi ε ((((a m : ℤ) - (a 1 : ℤ) : ℤ) : ℝ) * α) := by
      ext α; simp only [shiftHit, ε, Finset.sum_apply]
    rw [hsum]
    exact IntervalIntegrable.sum _ fun m hm ↦ hint_term 1 (by simp) m hm
  have hint_hit2 : IntervalIntegrable (shiftHit a 2 r k) volume 0 1 := by
    have hsum : shiftHit a 2 r k = ∑ m ∈ Finset.Icc 3 (2 ^ (k + 1)),
        fun α ↦ unitChi ε ((((a m : ℤ) - (a 2 : ℤ) : ℤ) : ℝ) * α) := by
      ext α; simp only [shiftHit, ε, Finset.sum_apply]
    rw [hsum]
    exact IntervalIntegrable.sum _ fun m hm ↦ hint_term 2 (by simp) m hm
  calc ∫ α in (0 : ℝ)..1, shiftErr a r k α
      = ((∫ α in (0 : ℝ)..1, shiftHit a 1 r k α) +
          (∫ α in (0 : ℝ)..1, shiftHit a 2 r k α)) / (2 : ℝ) ^ k := by
        simp only [shiftErr, intervalIntegral.integral_div,
          intervalIntegral.integral_add hint_hit1 hint_hit2]
    _ ≤ (4 * (r : ℝ) + 4 * (r : ℝ)) / (2 : ℝ) ^ k :=
        div_le_div_of_nonneg_right (add_le_add (hhit_le 1 (Or.inl rfl)) (hhit_le 2 (Or.inr rfl)))
          (by positivity)
    _ = 8 * (r : ℝ) * (1 / 2 : ℝ) ^ k := by rw [one_div, inv_pow]; ring

private lemma ae_tendsto_shiftErr_zero {a : ℕ → ℕ}
    (hne : ∀ m, 3 ≤ m → a m ≠ a 1 ∧ a m ≠ a 2) :
    ∀ᵐ α : ℝ ∂volume, ∀ r : ℕ, Tendsto (fun k ↦ shiftErr a r k α) atTop (𝓝 0) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  have hμ_univ : μ Set.univ = 1 := by simp [μ, Real.volume_Ioc]
  have hμ_fin : μ Set.univ ≠ ∞ := by rw [hμ_univ]; exact ENNReal.one_ne_top
  have hIoc_ae :
      ∀ᵐ α ∂μ, ∀ r : ℕ, ∀ m : ℕ,
        ∀ᶠ k in atTop, shiftErr a r k α < 1 / ((m + 1 : ℕ) : ℝ) := by
    rw [ae_all_iff]; intro r; rw [ae_all_iff]; intro m
    set η : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
    have hη : 0 < η := by positivity
    set BadSet : ℕ → Set ℝ := fun k ↦ {α : ℝ | η ≤ shiftErr a r k α}
    have hmarkov : ∀ k : ℕ,
        μ (BadSet k) ≤ ENNReal.ofReal ((1 / η) * (8 * (r : ℝ) * (1 / 2 : ℝ) ^ k)) := fun k ↦ by
      have hmk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun α ↦ shiftErr_nonneg a r k α)
        (integrableOn_shiftErr a r k) η
      have hfin : μ (BadSet k) ≠ ∞ := ne_top_of_le_ne_top hμ_fin (measure_mono (Set.subset_univ _))
      have hint_eq : ∫ α, shiftErr a r k α ∂μ = ∫ α in (0 : ℝ)..1, shiftErr a r k α := by
        rw [intervalIntegral.integral_of_le zero_le_one]
      rw [hint_eq] at hmk
      have hreal : (μ (BadSet k)).toReal ≤ (1 / η) * (8 * (r : ℝ) * (1 / 2 : ℝ) ^ k) := by
        calc (μ (BadSet k)).toReal = μ.real (BadSet k) := rfl
          _ = (1 / η) * (η * μ.real (BadSet k)) := by field_simp [hη.ne']
          _ ≤ (1 / η) * ∫ α in (0 : ℝ)..1, shiftErr a r k α := by gcongr
          _ ≤ (1 / η) * (8 * (r : ℝ) * (1 / 2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left (integral_shiftErr_le hne r k) (by positivity)
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_ofReal hreal
    have hg_summ : Summable (fun k : ℕ ↦ (1 / η) * (8 * (r : ℝ)) * (1 / 2 : ℝ) ^ k) :=
      summable_geometric_two.mul_left ((1 / η) * (8 * (r : ℝ)))
    have htsum_ne_top : ∑' k : ℕ, μ (BadSet k) ≠ ∞ := by
      have hsum_le : ∑' k : ℕ, μ (BadSet k) ≤
          ∑' k : ℕ, ENNReal.ofReal ((1 / η) * (8 * (r : ℝ)) * (1 / 2 : ℝ) ^ k) :=
        CompleteLattice.summable.tsum_le_tsum (fun k ↦ by
          simpa only [mul_assoc] using hmarkov k) CompleteLattice.summable
      exact (hsum_le.trans_lt hg_summ.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem htsum_ne_top] with α hα
    exact hα.mono fun k hk ↦ by simpa [BadSet, η] using hk
  set Good : ℝ → Prop := fun α ↦ ∀ r : ℕ, Tendsto (fun k ↦ shiftErr a r k α) atTop (𝓝 0)
  have hGood_Ioc : ∀ᵐ α ∂μ, Good α := by
    filter_upwards [hIoc_ae] with α hα r
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hα r m)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (shiftErr_nonneg a r k α)]
    have hk' : shiftErr a r k α < 1 / ((m : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using hK k hk
    exact hk'.trans hm
  have hGood_add_int : ∀ (α : ℝ) (z : ℤ), Good (α + (z : ℝ)) ↔ Good α := fun α z ↦ by
    simp only [Good, shiftErr_add_intCast]
  set Bad : Set ℝ := {α : ℝ | ¬ Good α}
  have hBad_Ioc : volume (Bad ∩ Set.Ioc (0 : ℝ) 1) = 0 := by
    have hμ : μ Bad = 0 := ae_iff.mp hGood_Ioc
    rwa [Measure.restrict_apply' measurableSet_Ioc] at hμ
  have hBad_cover : Bad ⊆ ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) '' (Bad ∩ Set.Ioc (0 : ℝ) 1) := by
    intro α hα
    obtain ⟨n, hn, _⟩ := existsUnique_add_zsmul_mem_Ioc one_pos α 0
    simp only [zsmul_eq_mul, mul_one, zero_add] at hn
    refine Set.mem_iUnion.mpr ⟨-n, α + (n : ℝ), ⟨by simpa [Bad, hGood_add_int] using hα, hn⟩,
      by push_cast; ring⟩
  have hBad_zero : volume Bad = 0 := by
    refine le_antisymm ?_ bot_le
    calc volume Bad
        ≤ volume (⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) '' (Bad ∩ Set.Ioc (0 : ℝ) 1)) :=
          measure_mono hBad_cover
      _ ≤ ∑' z : ℤ, volume ((fun x : ℝ ↦ x + (z : ℝ)) '' (Bad ∩ Set.Ioc (0 : ℝ) 1)) :=
          measure_iUnion_le _
      _ = ∑' _z : ℤ, volume (Bad ∩ Set.Ioc (0 : ℝ) 1) := tsum_congr fun z ↦ by
          rw [Set.image_add_right, measure_preimage_add_right]
      _ = 0 := by simp [hBad_Ioc]
  exact ae_iff.mpr hBad_zero

private lemma pairCorrelation_shift_lower {a b : ℕ → ℕ} (hb : ∀ n, 1 ≤ n → b n = a (n + 2))
    {q s : ℝ} {N : ℕ} (hN : 3 ≤ N) (hcut : q / ((N - 2 : ℕ) : ℝ) ≤ s / (N : ℝ)) (α : ℝ) :
    ((N - 2 : ℕ) : ℝ) / (N : ℝ) * pairCorrelation q (fun n ↦ Int.fract ((b n : ℝ) * α)) (N - 2) ≤
      pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  rw [pairCorrelation_fract_mul, pairCorrelation_fract_mul,
    mul_comm (((N - 2 : ℕ) : ℝ) / (N : ℝ)), div_mul_div_cancel₀ hMpos.ne']
  refine div_le_div_of_nonneg_right ?_ hNpos.le
  norm_cast
  refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 + 2, p.2 + 2)) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨⟨hp11, hp12⟩, ⟨hp21, hp22⟩, hpne⟩, hdist⟩
    refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
    rw [← hb p.1 hp11, ← hb p.2 hp21]
    exact hdist.trans hcut
  · intro p _ q' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by omega) (by omega)

private lemma pairCorrelation_shift_upper {a b : ℕ → ℕ} (hb : ∀ n, 1 ≤ n → b n = a (n + 2))
    {s : ℝ} (hs : 0 < s) {N : ℕ} (hN : 3 ≤ N) (α : ℝ) :
    pairCorrelation s (fun n ↦ Int.fract ((a n : ℝ) * α)) N ≤
      ((N - 2 : ℕ) : ℝ) / (N : ℝ) *
          pairCorrelation s (fun n ↦ Int.fract ((b n : ℝ) * α)) (N - 2) +
        2 / (N : ℝ) + 2 * shiftErr a (Nat.ceil s) (Nat.log 2 N) α := by
  set k : ℕ := Nat.log 2 N
  set r : ℕ := Nat.ceil s
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hMpos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
  have hpow_le : 2 ^ k ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hpow_leR : (2 : ℝ) ^ k ≤ (N : ℝ) := by exact_mod_cast hpow_le
  have hcut_b : s / (N : ℝ) ≤ s / ((N - 2 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_left hs.le hMpos (by exact_mod_cast (by omega : N - 2 ≤ N))
  have hcut_r : s / (N : ℝ) ≤ (r : ℝ) / (2 : ℝ) ^ k :=
    div_le_div₀ (by positivity) (Nat.le_ceil s) (by positivity) hpow_leR
  set F := (Finset.Icc 1 N).offDiag.filter fun p ↦
    Real.distInt ((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) ≤ s / (N : ℝ)
  set F_main := F.filter fun p ↦ 3 ≤ p.1 ∧ 3 ≤ p.2
  set F_small := F.filter fun p ↦ p.1 ≤ 2 ∧ p.2 ≤ 2
  set F_L1 := F.filter fun p ↦ p.1 = 1 ∧ 3 ≤ p.2
  set F_L2 := F.filter fun p ↦ p.1 = 2 ∧ 3 ≤ p.2
  set F_R1 := F.filter fun p ↦ p.2 = 1 ∧ 3 ≤ p.1
  set F_R2 := F.filter fun p ↦ p.2 = 2 ∧ 3 ≤ p.1
  have hcov : F ⊆ F_main ∪ F_small ∪ F_L1 ∪ F_L2 ∪ F_R1 ∪ F_R2 := fun p hp ↦ by
    have hp' := Finset.mem_filter.mp hp
    have hp1 := (Finset.mem_Icc.mp (Finset.mem_offDiag.mp hp'.1).1).1
    have hp2 := (Finset.mem_Icc.mp (Finset.mem_offDiag.mp hp'.1).2.1).1
    have hsplit : ∀ x : ℕ, 1 ≤ x → (x = 1 ∧ x ≤ 2) ∨ (x = 2 ∧ x ≤ 2) ∨ 3 ≤ x :=
      fun x hx ↦ by omega
    simp only [F_main, F_small, F_L1, F_L2, F_R1, F_R2, Finset.mem_union, Finset.mem_filter]
    rcases hsplit p.1 hp1 with ⟨h1, h1le⟩ | ⟨h1, h1le⟩ | h1 <;>
      rcases hsplit p.2 hp2 with ⟨h2, h2le⟩ | ⟨h2, h2le⟩ | h2
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1le, h2le⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1le, h2le⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1le, h2le⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hp, h1le, h2le⟩))))
    · exact Or.inl (Or.inl (Or.inr ⟨hp, h1, h2⟩))
    · exact Or.inl (Or.inr ⟨hp, h2, h1⟩)
    · exact Or.inr ⟨hp, h2, h1⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hp, h1, h2⟩))))
  have hmain_le :
      F_main.card ≤ ((Finset.Icc 1 (N - 2)).offDiag.filter fun p ↦
        Real.distInt ((((b p.1 : ℤ) - (b p.2 : ℤ) : ℤ) : ℝ) * α) ≤
          s / ((N - 2 : ℕ) : ℝ)).card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (p.1 - 2, p.2 - 2)) ?_ ?_
    · intro p hp
      simp only [F_main, F, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag,
        Finset.mem_Icc] at hp ⊢
      rcases hp with ⟨⟨⟨⟨hp11, hp12⟩, ⟨hp21, hp22⟩, hpne⟩, hdist⟩, hp13, hp23⟩
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega⟩, ?_⟩
      rw [hb (p.1 - 2) (by omega), hb (p.2 - 2) (by omega),
        Nat.sub_add_cancel (by omega), Nat.sub_add_cancel (by omega)]
      exact hdist.trans hcut_b
    · intro p hp q hq h
      simp only [F_main, Finset.mem_coe, Finset.mem_filter, Prod.mk.injEq] at hp hq h
      exact Prod.ext (by omega) (by omega)
  have hsmall_le : F_small.card ≤ 2 := by
    have h12 : ∀ x y : ℕ, 1 ≤ x → x ≤ 2 → 1 ≤ y → y ≤ 2 → x ≠ y →
        (x, y) = (1, 2) ∨ (x, y) = (2, 1) := by
      intro x y hx1 hx2 hy1 hy2 hne_xy
      have hcases : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by omega
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    have hsub : F_small ⊆ ({(1, 2), (2, 1)} : Finset (ℕ × ℕ)) := fun p hp ↦ by
      simp only [F_small, F, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc,
        Finset.mem_insert, Finset.mem_singleton] at hp ⊢
      rcases hp with ⟨⟨⟨⟨hp11, _⟩, ⟨hp21, _⟩, hpne⟩, _⟩, hp12, hp22⟩
      exact h12 p.1 p.2 hp11 hp12 hp21 hp22 hpne
    exact (Finset.card_le_card hsub).trans (by decide)
  have hhit_inj_L : ∀ j : ℕ,
      (F.filter fun p ↦ p.1 = j ∧ 3 ≤ p.2).card ≤
        ((Finset.Icc 3 (2 ^ (k + 1))).filter fun m ↦
          Real.distInt ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α) ≤ (r : ℝ) / (2 : ℝ) ^ k).card :=
    fun j ↦ Finset.card_le_card_of_injOn (fun p ↦ p.2)
      (fun p hp ↦ by
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc]
          at hp ⊢
        rcases hp with ⟨⟨⟨_, ⟨_, hp22⟩, _⟩, hdist⟩, rfl, hp23⟩
        refine ⟨⟨hp23, by omega⟩, ?_⟩
        rw [show ((((a p.2 : ℤ) - (a p.1 : ℤ) : ℤ) : ℝ) * α) =
            -((((a p.1 : ℤ) - (a p.2 : ℤ) : ℤ) : ℝ) * α) by push_cast; ring,
          Real.distInt_neg]
        exact hdist.trans hcut_r)
      (fun p hp q hq h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext (hp.2.1.trans hq.2.1.symm) h)
  have hhit_inj_R : ∀ j : ℕ,
      (F.filter fun p ↦ p.2 = j ∧ 3 ≤ p.1).card ≤
        ((Finset.Icc 3 (2 ^ (k + 1))).filter fun m ↦
          Real.distInt ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α) ≤ (r : ℝ) / (2 : ℝ) ^ k).card :=
    fun j ↦ Finset.card_le_card_of_injOn (fun p ↦ p.1)
      (fun p hp ↦ by
        simp only [F, Finset.mem_coe, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_Icc]
          at hp ⊢
        rcases hp with ⟨⟨⟨⟨_, hp12⟩, _, _⟩, hdist⟩, rfl, hp13⟩
        exact ⟨⟨hp13, by omega⟩, hdist.trans hcut_r⟩)
      (fun p hp q hq h ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hp hq
        exact Prod.ext h (hp.2.1.trans hq.2.1.symm))
  have hcard_bound : (F.card : ℝ) ≤
      (((Finset.Icc 1 (N - 2)).offDiag.filter fun p ↦
        Real.distInt ((((b p.1 : ℤ) - (b p.2 : ℤ) : ℤ) : ℝ) * α) ≤
          s / ((N - 2 : ℕ) : ℝ)).card : ℝ) + 2 +
        2 * (shiftHit a 1 r k α + shiftHit a 2 r k α) := by
    have hhit_card : ∀ j,
        (((Finset.Icc 3 (2 ^ (k + 1))).filter fun m ↦
          Real.distInt ((((a m : ℤ) - (a j : ℤ) : ℤ) : ℝ) * α) ≤
            (r : ℝ) / (2 : ℝ) ^ k).card : ℝ) = shiftHit a j r k α := fun j ↦ by
      rw [shiftHit, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [unitChi]
    have hF_nat : F.card ≤ F_main.card + F_small.card + F_L1.card + F_L2.card +
        F_R1.card + F_R2.card := by
      calc F.card ≤ (F_main ∪ F_small ∪ F_L1 ∪ F_L2 ∪ F_R1 ∪ F_R2).card :=
            Finset.card_le_card hcov
        _ ≤ (F_main ∪ F_small ∪ F_L1 ∪ F_L2 ∪ F_R1).card + F_R2.card :=
            Finset.card_union_le _ _
        _ ≤ (F_main ∪ F_small ∪ F_L1 ∪ F_L2).card + F_R1.card + F_R2.card := by
            linarith [Finset.card_union_le (F_main ∪ F_small ∪ F_L1 ∪ F_L2) F_R1]
        _ ≤ (F_main ∪ F_small ∪ F_L1).card + F_L2.card + F_R1.card + F_R2.card := by
            linarith [Finset.card_union_le (F_main ∪ F_small ∪ F_L1) F_L2]
        _ ≤ (F_main ∪ F_small).card + F_L1.card + F_L2.card + F_R1.card + F_R2.card := by
            linarith [Finset.card_union_le (F_main ∪ F_small) F_L1]
        _ ≤ F_main.card + F_small.card + F_L1.card + F_L2.card + F_R1.card + F_R2.card := by
            linarith [Finset.card_union_le F_main F_small]
    have hL1 : (F_L1.card : ℝ) ≤ shiftHit a 1 r k α := by
      rw [← hhit_card 1]; exact_mod_cast hhit_inj_L 1
    have hL2 : (F_L2.card : ℝ) ≤ shiftHit a 2 r k α := by
      rw [← hhit_card 2]; exact_mod_cast hhit_inj_L 2
    have hR1 : (F_R1.card : ℝ) ≤ shiftHit a 1 r k α := by
      rw [← hhit_card 1]; exact_mod_cast hhit_inj_R 1
    have hR2 : (F_R2.card : ℝ) ≤ shiftHit a 2 r k α := by
      rw [← hhit_card 2]; exact_mod_cast hhit_inj_R 2
    have hF_real : (F.card : ℝ) ≤ (F_main.card : ℝ) + (F_small.card : ℝ) +
        (F_L1.card : ℝ) + (F_L2.card : ℝ) + (F_R1.card : ℝ) + (F_R2.card : ℝ) := by
      exact_mod_cast hF_nat
    have hmR : (F_main.card : ℝ) ≤ (((Finset.Icc 1 (N - 2)).offDiag.filter fun p ↦
        Real.distInt ((((b p.1 : ℤ) - (b p.2 : ℤ) : ℤ) : ℝ) * α) ≤
          s / ((N - 2 : ℕ) : ℝ)).card : ℝ) := by
      exact_mod_cast hmain_le
    have hsR : (F_small.card : ℝ) ≤ 2 := by exact_mod_cast hsmall_le
    linarith
  have hhit_nn : 0 ≤ shiftHit a 1 r k α + shiftHit a 2 r k α := by
    have h1 : 0 ≤ shiftHit a 1 r k α :=
      Finset.sum_nonneg fun m _ ↦ by unfold unitChi; split_ifs <;> norm_num
    have h2 : 0 ≤ shiftHit a 2 r k α :=
      Finset.sum_nonneg fun m _ ↦ by unfold unitChi; split_ifs <;> norm_num
    linarith
  rw [pairCorrelation_fract_mul, pairCorrelation_fract_mul,
    mul_comm (((N - 2 : ℕ) : ℝ) / (N : ℝ)), div_mul_div_cancel₀ hMpos.ne']
  calc (F.card : ℝ) / (N : ℝ)
      ≤ ((((Finset.Icc 1 (N - 2)).offDiag.filter fun p ↦
          Real.distInt ((((b p.1 : ℤ) - (b p.2 : ℤ) : ℤ) : ℝ) * α) ≤
            s / ((N - 2 : ℕ) : ℝ)).card : ℝ) + 2 +
          2 * (shiftHit a 1 r k α + shiftHit a 2 r k α)) / (N : ℝ) :=
        div_le_div_of_nonneg_right hcard_bound hNpos.le
    _ = (((Finset.Icc 1 (N - 2)).offDiag.filter fun p ↦
          Real.distInt ((((b p.1 : ℤ) - (b p.2 : ℤ) : ℤ) : ℝ) * α) ≤
            s / ((N - 2 : ℕ) : ℝ)).card : ℝ) / (N : ℝ) +
          2 / (N : ℝ) + 2 * ((shiftHit a 1 r k α + shiftHit a 2 r k α) / (N : ℝ)) := by ring
    _ ≤ (((Finset.Icc 1 (N - 2)).offDiag.filter fun p ↦
          Real.distInt ((((b p.1 : ℤ) - (b p.2 : ℤ) : ℤ) : ℝ) * α) ≤
            s / ((N - 2 : ℕ) : ℝ)).card : ℝ) / (N : ℝ) +
          2 / (N : ℝ) + 2 * shiftErr a r k α := by
        gcongr; exact div_le_div_of_nonneg_left hhit_nn (by positivity) hpow_leR

/-- If `b n = a (n + 2)` has metric Poissonian pair correlation (`HasMPPC b`) and `a m ≠ a 1`
and `a m ≠ a 2` for every `m ≥ 3`, then `a` also has metric Poissonian pair correlation. -/
theorem hasMPPC_of_shift_two {a b : ℕ → ℕ}
    (hb : ∀ n, 1 ≤ n → b n = a (n + 2))
    (hne : ∀ m, 3 ≤ m → a m ≠ a 1 ∧ a m ≠ a 2)
    (hmppc : HasMPPC b) : HasMPPC a := by
  rw [hasMPPC_def] at hmppc ⊢
  filter_upwards [ae_tendsto_shiftErr_zero hne, hmppc] with α herr hb_lim s hs
  have hlog_atTop : Tendsto (fun N : ℕ ↦ Nat.log 2 N) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro M
    refine ⟨2 ^ M, fun N hN ↦ ?_⟩
    have hN0 : N ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le (pow_pos (by norm_num) M) hN)
    exact (Nat.le_log_iff_pow_le (by norm_num) hN0).mpr hN
  have hratio_lim : Tendsto (fun N : ℕ ↦ ((N - 2 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) - 2 / (N : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    refine hinv.congr' (eventually_atTop.mpr ⟨3, fun N hN ↦ ?_⟩)
    dsimp only
    have hNpos : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < N)).ne'
    rw [Nat.cast_sub (by omega : 2 ≤ N), Nat.cast_ofNat]
    field_simp [hNpos]
  have hsub2_atTop : Tendsto (fun N : ℕ ↦ N - 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨M + 2, fun N hN ↦ by omega⟩
  rw [tendsto_order]
  refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn (show max 0 (u / 2) < s by
      simp only [max_lt_iff]; exact ⟨hs, by linarith⟩)
    have hq_pos : 0 < q := by exact_mod_cast (lt_of_le_of_lt (le_max_left 0 (u / 2)) hq_lo)
    have hu_lt : u < 2 * (q : ℝ) := by linarith [lt_of_le_of_lt (le_max_right 0 (u / 2)) hq_lo]
    have hprod_lo :
        Tendsto (fun N : ℕ ↦ ((N - 2 : ℕ) : ℝ) / (N : ℝ) *
          pairCorrelation (q : ℝ) (fun n ↦ Int.fract ((b n : ℝ) * α)) (N - 2))
          atTop (𝓝 (2 * (q : ℝ))) := by
      simpa using hratio_lim.mul ((hb_lim (q : ℝ) (Rat.cast_pos.mpr hq_pos)).comp hsub2_atTop)
    have hcut_ev : ∀ᶠ N in atTop, (q : ℝ) / ((N - 2 : ℕ) : ℝ) ≤ s / (N : ℝ) := by
      have hratio_lt : (q : ℝ) / s < 1 := (div_lt_one hs).mpr hq_hi
      filter_upwards [eventually_ge_atTop 3,
        hratio_lim.eventually (eventually_gt_nhds hratio_lt)] with N hN hr
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hMpos : (0 : ℝ) < ((N - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 2)
      rw [div_lt_div_iff₀ hs hNpos] at hr
      rw [div_le_div_iff₀ hMpos hNpos]
      linarith
    filter_upwards [eventually_ge_atTop 3, hcut_ev,
      hprod_lo.eventually (eventually_gt_nhds hu_lt)] with N hN hcut hlo
    exact hlo.trans_le (pairCorrelation_shift_lower hb hN hcut α)
  · have hupper_lim :
        Tendsto (fun N : ℕ ↦
          ((N - 2 : ℕ) : ℝ) / (N : ℝ) *
              pairCorrelation s (fun n ↦ Int.fract ((b n : ℝ) * α)) (N - 2) +
            2 / (N : ℝ) + 2 * shiftErr a (Nat.ceil s) (Nat.log 2 N) α)
          atTop (𝓝 (2 * s)) := by
      have h1 :
          Tendsto (fun N : ℕ ↦ ((N - 2 : ℕ) : ℝ) / (N : ℝ) *
            pairCorrelation s (fun n ↦ Int.fract ((b n : ℝ) * α)) (N - 2))
            atTop (𝓝 (2 * s)) := by
        simpa using hratio_lim.mul ((hb_lim s hs).comp hsub2_atTop)
      have h2 : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
        (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      have h3 : Tendsto (fun N : ℕ ↦ 2 * shiftErr a (Nat.ceil s) (Nat.log 2 N) α)
          atTop (𝓝 0) := by
        simpa using ((herr (Nat.ceil s)).comp hlog_atTop).const_mul 2
      simpa using (h1.add h2).add h3
    filter_upwards [eventually_ge_atTop 3,
      hupper_lim.eventually (eventually_lt_nhds hv)] with N hN hup
    exact (pairCorrelation_shift_upper hb hs hN α).trans_lt hup

end ShiftInvariance

end Papers.arxiv_2506_15274
