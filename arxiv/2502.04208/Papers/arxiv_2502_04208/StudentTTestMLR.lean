module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter D. Grünwald, Wouter M. Koolen,
   "Supermartingales for One-Sided Tests: Sufficient Monotone Likelihood Ratios are Sufficient",
   arXiv:2502.04208, https://arxiv.org/abs/2502.04208. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sufficiency.CochranSampleMean
public import Papers.arxiv_2502_04208.MainTheorem
public import Papers.arxiv_2502_04208.NoncentralTMLR

/-!
# Scale-Invariant Student-`t` Statistic, Sufficiency, and MLR Structure

Formalization of the maximal scale invariants, scale-invariant Student-`t` statistic,
noncentral-`t` distributional law, sample-size-`2` conditional likelihood-ratio non-monotonicity,
and Neyman–Fisher sufficiency / MLR model of Grünwald and Koolen (`arXiv:2502.04208v2`, Section 1
Example 1 `\label{ex:ttest}`, Section 1 "The Difficulty" `\label{eq:condlr}`, and Section 2
Example 2 `\label{ex:t2}`, `\label{eq:t.stat}`, `\label{eq:t-test}`) under standard Lean axioms:

1. **Maximal scale invariants (`\label{ex:ttest}`)**: `scaleInvariantObs Y i = Y i / |Y 0|`,
   `U_0 ∈ {-1, 1}` for `Y 0 ≠ 0`, positive scale invariance, and orbit equivalence
   (`scaleInvariantObs_eq_iff_exists_pos_mul`).
2. **Scale-invariant `t`-statistic and noncentral-`t` law (`\label{ex:t2}`, `\label{eq:t.stat}`)**:
   `scaleInvTStat`, equivalence with `sampleMean` and `sampleSumSqDev`, positive scale invariance,
   and Cochran's noncentral Student-`t` law `noncentralTMeasure n (Real.sqrt (n + 1 : ℝ) * δ)`
   under i.i.d. `N(δ * σ, σ ^ 2)` (`hasLaw_scaleInvTStat_of_iIndepFun`,
   `hasLaw_scaleInvTStat_scaleInvariantObs_of_iIndepFun`).
3. **Sample size `2` conditional LR non-monotonicity (`\label{eq:condlr}`)**:
   `scaleInvTStat 1 ![1, u₁] = (1 + u₁) / |1 - u₁|` and strict inversion at `u₁ = 1/2 < 3`
   (`t = 3 > 2`) for every `δ₀ < δPlus`.
4. **Neyman–Fisher sufficiency and MLR (`\label{eq:t-test}`)**: elementary conditional-density
   model `(nuStepScaleInv, suppStepScaleInv, fCondScaleInv)`, `hasMLRProperty_fStatScaleInv`,
   `hasElementaryCondDensities_scaleInv`, `hasNeymanFisherSufficiency_scaleInv`,
   `not_monotoneOn_condLR_scaleInv`, and `jointLR_scaleInv_eq_noncentralTPDFReal_div`.

## Main declarations

- `Papers.«arxiv-2502.04208».scaleInvariantObs`, `scaleInvariantObs_eq_iff_exists_pos_mul`,
  `scaleInvTStat`, `scaleInvTStat_eq_sampleMean_div`, `scaleInvTStat_const_mul`,
  `hasLaw_scaleInvTStat_of_iIndepFun`, `hasLaw_scaleInvTStat_scaleInvariantObs_of_iIndepFun`,
  `scaleInvTStat_fin_two_one`, `not_monotoneOn_noncentralTPDFReal_div_scaleInvTStat_fin_two`,
  `not_monotoneOn_condLR_scaleInv`.
- `nuStepScaleInv`, `suppStepScaleInv`, `scaleInvQFactor`, `fCondScaleInv`, `fStatScaleInv`,
  `tStatScaleInv`, `hasMLRProperty_fStatScaleInv`, `hasElementaryCondDensities_scaleInv`,
  `hasNeymanFisherSufficiency_scaleInv`, `jointLR_scaleInv_eq_noncentralTPDFReal_div`.

## Source correspondence

From `arxivsubmission.tex` (`arXiv:2502.04208v2`):
- `\label{ex:ttest}` (Section 1, Example 1): `scaleInvariantObs`, `scaleInvariantObs_const_mul`,
  `scaleInvariantObs_eq_iff_exists_pos_mul`.
- `\label{eq:condlr}` (Section 1, "The Difficulty"): `scaleInvTStat_fin_two_one`,
  `not_monotoneOn_noncentralTPDFReal_div_scaleInvTStat_fin_two`, `not_monotoneOn_condLR_scaleInv`.
- `\label{ex:t2}`, `\label{eq:t.stat}`, `\label{eq:t-test}` (Section 2, Example 2): `scaleInvTStat`,
  `hasLaw_scaleInvTStat_of_iIndepFun`, `hasLaw_scaleInvTStat_scaleInvariantObs_of_iIndepFun`,
  `hasMLRProperty_fStatScaleInv`, `hasElementaryCondDensities_scaleInv`,
  `hasNeymanFisherSufficiency_scaleInv`, `jointLR_scaleInv_eq_noncentralTPDFReal_div`.

## Formalization notes

None in the results formalized in this module.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal BigOperators MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2502_04208

/-! ### Section 1: Maximal Scale Invariants (`\label{ex:ttest}`) -/

section MaximalScaleInvariants

/-- Coarsened scale-invariant observation sequence `U_i = Y_i / |Y_0|` (`i : ℕ`) obtained by
normalizing a real observation stream `Y : ℕ → ℝ` by `|Y 0|`. -/
@[expose] noncomputable def scaleInvariantObs (Y : ℕ → ℝ) (i : ℕ) : ℝ :=
  Y i / |Y 0|

lemma scaleInvariantObs_def :
    scaleInvariantObs = fun (Y : ℕ → ℝ) (i : ℕ) ↦ Y i / |Y 0| := rfl

@[simp, grind =]
lemma scaleInvariantObs_apply (Y : ℕ → ℝ) (i : ℕ) :
    scaleInvariantObs Y i = Y i / |Y 0| := rfl

@[fun_prop]
lemma measurable_scaleInvariantObs_coord (i : ℕ) :
    Measurable fun Y : ℕ → ℝ ↦ scaleInvariantObs Y i := by
  rw [scaleInvariantObs_def]; fun_prop

@[fun_prop]
lemma measurable_scaleInvariantObs : Measurable scaleInvariantObs :=
  Measurable.of_eval measurable_scaleInvariantObs_coord

lemma scaleInvariantObs_zero_of_pos {Y : ℕ → ℝ} (h0 : 0 < Y 0) : scaleInvariantObs Y 0 = 1 := by
  rw [scaleInvariantObs_apply, abs_of_pos h0, div_self h0.ne']

lemma scaleInvariantObs_zero_of_neg {Y : ℕ → ℝ} (h0 : Y 0 < 0) : scaleInvariantObs Y 0 = -1 := by
  rw [scaleInvariantObs_apply, abs_of_neg h0, div_neg, div_self h0.ne]

/-- Whenever `Y 0 ≠ 0`, the initial maximal invariant `scaleInvariantObs Y 0` takes values in
`{-1, 1}`. -/
lemma scaleInvariantObs_zero_mem_pair {Y : ℕ → ℝ} (h0 : Y 0 ≠ 0) :
    scaleInvariantObs Y 0 ∈ ({-1, 1} : Set ℝ) := by
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · exact Or.inl (scaleInvariantObs_zero_of_neg hneg)
  · exact Or.inr (scaleInvariantObs_zero_of_pos hpos)

lemma abs_scaleInvariantObs_zero {Y : ℕ → ℝ} (h0 : Y 0 ≠ 0) : |scaleInvariantObs Y 0| = 1 := by
  have hu := scaleInvariantObs_zero_mem_pair h0
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with h | h <;> rw [h] <;> norm_num

lemma scaleInvariantObs_zero_sq {Y : ℕ → ℝ} (h0 : Y 0 ≠ 0) : scaleInvariantObs Y 0 ^ 2 = 1 := by
  have hu := scaleInvariantObs_zero_mem_pair h0
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with h | h <;> rw [h] <;> norm_num

/-- Positive scale invariance: rescaling `Y` by any `c > 0` leaves `scaleInvariantObs Y`
unchanged. -/
theorem scaleInvariantObs_const_mul {c : ℝ} (hc : 0 < c) (Y : ℕ → ℝ) :
    scaleInvariantObs (fun i ↦ c * Y i) = scaleInvariantObs Y := by
  ext i
  rw [scaleInvariantObs_apply, scaleInvariantObs_apply, abs_mul, abs_of_pos hc,
    mul_div_mul_left _ _ hc.ne']

/-- **Maximal scale invariance**: for sequences `Y, Y' : ℕ → ℝ` with `Y 0 ≠ 0` and `Y' 0 ≠ 0`,
`scaleInvariantObs Y = scaleInvariantObs Y'` if and only if `Y'` is a positive scalar multiple of
`Y`. -/
theorem scaleInvariantObs_eq_iff_exists_pos_mul {Y Y' : ℕ → ℝ} (h0 : Y 0 ≠ 0) (h0' : Y' 0 ≠ 0) :
    scaleInvariantObs Y = scaleInvariantObs Y' ↔ ∃ c : ℝ, 0 < c ∧ Y' = fun i ↦ c * Y i := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · refine ⟨|Y' 0| / |Y 0|, div_pos (abs_pos.mpr h0') (abs_pos.mpr h0), funext fun i ↦ ?_⟩
    have hi : Y i / |Y 0| = Y' i / |Y' 0| := congrFun heq i
    have h0_pos : |Y 0| ≠ 0 := (abs_pos.mpr h0).ne'
    rw [div_eq_div_iff h0_pos (abs_pos.mpr h0').ne'] at hi
    field_simp [h0_pos]; linarith
  · rintro ⟨c, hc, rfl⟩; exact (scaleInvariantObs_const_mul hc Y).symm

end MaximalScaleInvariants

/-! ### Section 2: Scale-Invariant `t`-Statistic and Noncentral-`t` Law (`\label{eq:t.stat}`) -/

section ScaleInvariantTStat

/-- Scale-invariant Student-`t` statistic at sample size `m = n + 1` (`ν = n` degrees of freedom)
matching Equation (`\label{eq:t.stat}`):
`t_{n+1}(u) = ((1 / √(n + 1)) * ∑ i, u i) / √((1 / n) * (∑ i, u i ^ 2 - (1 / (n + 1)) *
(∑ i, u i) ^ 2))`. -/
@[expose] noncomputable def scaleInvTStat (n : ℕ) (u : Fin (n + 1) → ℝ) : ℝ :=
  ((1 / Real.sqrt (n + 1 : ℝ)) * ∑ i, u i) /
    Real.sqrt ((1 / (n : ℝ)) * (∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2))

lemma scaleInvTStat_def (n : ℕ) :
    scaleInvTStat n = fun u : Fin (n + 1) → ℝ ↦
      ((1 / Real.sqrt (n + 1 : ℝ)) * ∑ i, u i) /
        Real.sqrt ((1 / (n : ℝ)) * (∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2)) := rfl

@[simp, grind =]
lemma scaleInvTStat_apply (n : ℕ) (u : Fin (n + 1) → ℝ) :
    scaleInvTStat n u =
      ((1 / Real.sqrt (n + 1 : ℝ)) * ∑ i, u i) /
        Real.sqrt ((1 / (n : ℝ)) * (∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2)) := rfl

@[fun_prop]
lemma measurable_scaleInvTStat (n : ℕ) : Measurable (scaleInvTStat n) := by
  rw [scaleInvTStat_def]; fun_prop

/-- Algebraic identity relating the unnormalized sum of squared deviations in
Equation (`\label{eq:t.stat}`) to `ProbabilityTheory.sampleSumSqDev`. -/
theorem sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev (n : ℕ) (u : Fin (n + 1) → ℝ) :
    ∑ i, u i ^ 2 - (1 / (n + 1 : ℝ)) * (∑ i, u i) ^ 2 = sampleSumSqDev u := by
  rw [sum_sq_eq_sumSqDev_add_mul_sampleMean_sq u, sampleMean_apply, Fintype.card_fin]
  push_cast; have hm : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hm]; ring

/-- Expression of `scaleInvTStat n u` in terms of `ProbabilityTheory.sampleMean` and
`ProbabilityTheory.sampleSumSqDev`. -/
theorem scaleInvTStat_eq_sampleMean_div (n : ℕ) (u : Fin (n + 1) → ℝ) :
    scaleInvTStat n u =
      (Real.sqrt (n + 1 : ℝ) * sampleMean u) / Real.sqrt (sampleSumSqDev u / (n : ℝ)) := by
  rw [scaleInvTStat_apply, sum_sq_sub_inv_mul_sq_sum_eq_sampleSumSqDev, sampleMean_apply,
    Fintype.card_fin]
  push_cast
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt : Real.sqrt ((n : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.2 hm).ne'
  congr 1
  · calc
      1 / Real.sqrt ((n : ℝ) + 1) * ∑ i, u i =
          (Real.sqrt ((n : ℝ) + 1) * ∑ i, u i) /
            (Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1)) := by field_simp [hsqrt]
      _ = Real.sqrt ((n : ℝ) + 1) * ((∑ i, u i) / ((n : ℝ) + 1)) := by
          rw [Real.mul_self_sqrt hm.le]; ring
  · ring_nf

/-- Positive scale invariance of `scaleInvTStat n`: for every `c > 0`,
`scaleInvTStat n (fun i ↦ c * y i) = scaleInvTStat n y`. -/
theorem scaleInvTStat_const_mul (n : ℕ) {c : ℝ} (hc : 0 < c) (y : Fin (n + 1) → ℝ) :
    scaleInvTStat n (fun i ↦ c * y i) = scaleInvTStat n y := by
  rw [scaleInvTStat_eq_sampleMean_div, scaleInvTStat_eq_sampleMean_div, sampleMean_const_mul,
    sampleSumSqDev_const_mul,
    show c ^ 2 * sampleSumSqDev y / (n : ℝ) = c ^ 2 * (sampleSumSqDev y / (n : ℝ)) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le,
    show (Real.sqrt (n + 1 : ℝ) * (c * sampleMean y)) /
      (c * Real.sqrt (sampleSumSqDev y / (n : ℝ))) =
      (c * (Real.sqrt (n + 1 : ℝ) * sampleMean y)) /
      (c * Real.sqrt (sampleSumSqDev y / (n : ℝ))) by ring,
    mul_div_mul_left _ _ hc.ne']

/-- Evaluating `scaleInvTStat n` on the maximal scale invariants `scaleInvariantObs Y` equals
evaluating it on the raw observations `Y` whenever `Y 0 ≠ 0`. -/
theorem scaleInvTStat_scaleInvariantObs (n : ℕ) {Y : ℕ → ℝ} (h0 : Y 0 ≠ 0) :
    scaleInvTStat n (fun i : Fin (n + 1) ↦ scaleInvariantObs Y i.val) =
      scaleInvTStat n (fun i : Fin (n + 1) ↦ Y i.val) := by
  have heq : (fun i : Fin (n + 1) ↦ scaleInvariantObs Y i.val) =
      fun i : Fin (n + 1) ↦ |Y 0|⁻¹ * Y i.val := by
    ext i; simp [scaleInvariantObs_apply, div_eq_mul_inv, mul_comm]
  rw [heq, scaleInvTStat_const_mul n (inv_pos.mpr (abs_pos.mpr h0))]

/-- **Fact (a) of Example 2 (`\label{ex:t2}`) on raw Gaussian observations**: for `0 < n`,
`0 < σ`, and i.i.d. `Y_i ~ N(δ * σ, σ ^ 2)` (`i : Fin (n + 1)`), `scaleInvTStat n (Y · ω)` has
law `noncentralTMeasure n (Real.sqrt (n + 1 : ℝ) * δ)`. -/
theorem hasLaw_scaleInvTStat_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Y : Fin (n + 1) → Ω → ℝ} {δ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal (δ * σ) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw (fun ω ↦ scaleInvTStat n (fun i ↦ Y i ω))
      (noncentralTMeasure (n : ℝ) (Real.sqrt (n + 1 : ℝ) * δ)) P := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) := instIsProbabilityMeasureGaussianReal _ _
  let vMean : ℝ≥0 := ⟨σ ^ 2 / (Fintype.card (Fin (n + 1)) : ℝ), by positivity⟩
  let _ : IsProbabilityMeasure (gaussianReal (δ * σ) vMean) :=
    instIsProbabilityMeasureGaussianReal _ _
  let Xbar : Ω → ℝ := fun ω ↦ sampleMean (fun i ↦ Y i ω)
  let SS : Ω → ℝ := fun ω ↦ sampleSumSqDev (fun i ↦ Y i ω)
  have hXbar : HasLaw Xbar (gaussianReal (δ * σ) vMean) P :=
    hasLaw_sampleMean_of_iIndepFun hσ hind hY
  have hSS : HasLaw (fun ω ↦ SS ω / σ ^ 2) (chiSquaredMeasure (n : ℝ)) P := by
    simpa [SS, Fintype.card_fin] using hasLaw_sampleSumSqDev_div_sq_of_iIndepFun hσ hind hY
  have hm_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hZ : HasLaw (fun ω ↦ (Real.sqrt (n + 1 : ℝ) / σ) * (Xbar ω - δ * σ))
      (gaussianReal 0 1) P := by
    have hm : (gaussianReal (δ * σ) vMean).map
        (fun x ↦ (Real.sqrt (n + 1 : ℝ) / σ) * (x - δ * σ)) = gaussianReal 0 1 := by
      rw [show (fun x : ℝ ↦ (Real.sqrt (n + 1 : ℝ) / σ) * (x - δ * σ)) =
            fun x ↦ -(Real.sqrt (n + 1 : ℝ) / σ) * (δ * σ) + (Real.sqrt (n + 1 : ℝ) / σ) * x
          from funext fun x ↦ by ring,
        gaussianReal_map_const_add_const_mul (δ * σ) vMean]
      refine congrArg₂ gaussianReal (by ring) ?_
      apply NNReal.coe_injective
      change (Real.sqrt (n + 1 : ℝ) / σ) ^ 2 * (σ ^ 2 / (Fintype.card (Fin (n + 1)) : ℝ)) = 1
      rw [Fintype.card_fin]; push_cast; rw [div_pow, Real.sq_sqrt hm_pos.le]
      field_simp [hσ.ne', hm_pos.ne']
    exact (HasLaw.mk (by fun_prop) hm).fun_comp hXbar
  have hZV : IndepFun (fun ω ↦ (Real.sqrt (n + 1 : ℝ) / σ) * (Xbar ω - δ * σ))
      (fun ω ↦ SS ω / σ ^ 2) P :=
    (indepFun_sampleMean_sampleSumSqDev_of_iIndepFun hσ hind hY).comp
      ((measurable_const_mul (Real.sqrt (n + 1 : ℝ) / σ)).comp (measurable_id.sub_const (δ * σ)))
      (measurable_id.div_const (σ ^ 2))
  refine (hasLaw_noncentralT_of_gaussian_chiSquared
    (Nat.cast_pos.mpr hn) hZV hZ hSS (δ := Real.sqrt (n + 1 : ℝ) * δ)).congr
    (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Xbar, SS]
  rw [scaleInvTStat_eq_sampleMean_div]
  have hnum : (Real.sqrt (n + 1 : ℝ) / σ) * (sampleMean (fun i ↦ Y i ω) - δ * σ) +
      Real.sqrt (n + 1 : ℝ) * δ =
      (Real.sqrt (n + 1 : ℝ) * sampleMean (fun i ↦ Y i ω)) / σ := by field_simp [hσ.ne']; ring
  have hden : Real.sqrt ((sampleSumSqDev (fun i ↦ Y i ω) / σ ^ 2) / (n : ℝ)) =
      Real.sqrt (sampleSumSqDev (fun i ↦ Y i ω) / (n : ℝ)) / σ := by
    rw [show (sampleSumSqDev (fun i ↦ Y i ω) / σ ^ 2) / (n : ℝ) =
          (sampleSumSqDev (fun i ↦ Y i ω) / (n : ℝ)) / σ ^ 2 by ring,
      Real.sqrt_div (div_nonneg (sampleSumSqDev_nonneg _) (Nat.cast_nonneg n)), Real.sqrt_sq hσ.le]
  rw [hnum, hden, div_div_div_cancel_right₀ hσ.ne']

/-- **Fact (a) of Example 2 (`\label{ex:t2}`) on maximal scale invariants**: for `0 < n`, `0 < σ`,
and i.i.d. `Y_i ~ N(δ * σ, σ ^ 2)` (`i : ℕ`), `scaleInvTStat n` evaluated on the prefix
`prefixObs U (n + 1)` of `U_i = Y_i / |Y_0|` has law
`noncentralTMeasure n (Real.sqrt (n + 1 : ℝ) * δ)`. -/
theorem hasLaw_scaleInvTStat_scaleInvariantObs_of_iIndepFun
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {n : ℕ} (hn : 0 < n)
    {Y : ℕ → Ω → ℝ} {δ σ : ℝ} (hσ : 0 < σ)
    (hind : iIndepFun Y P)
    (hY : ∀ i, HasLaw (Y i) (gaussianReal (δ * σ) ⟨σ ^ 2, sq_nonneg σ⟩) P) :
    HasLaw
      (fun ω ↦ scaleInvTStat n
        (prefixObs (fun i ω ↦ scaleInvariantObs (fun k ↦ Y k ω) i) (n + 1) ω))
      (noncentralTMeasure (n : ℝ) (Real.sqrt (n + 1 : ℝ) * δ)) P := by
  have hraw := hasLaw_scaleInvTStat_of_iIndepFun hn hσ
    (hind.precomp Fin.val_injective) (fun i ↦ hY i.val)
  have hae0 : ∀ᵐ ω ∂P, Y 0 ω ≠ 0 := by
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
    have hzero : P (Y 0 ⁻¹' {(0 : ℝ)}) = 0 := by
      rw [← Measure.map_apply_of_aemeasurable (hY 0).aemeasurable (MeasurableSet.singleton 0),
        (hY 0).map_eq]
      change (gaussianReal (δ * σ) v) {0} = 0
      rw [gaussianReal_of_var_ne_zero (δ * σ) hv, withDensity_apply _ (MeasurableSet.singleton 0)]
      simp
    exact compl_mem_ae_iff.mpr (by simpa [Set.preimage] using hzero)
  refine hraw.congr ?_
  filter_upwards [hae0] with ω h0
  exact scaleInvTStat_scaleInvariantObs n (Y := fun k ↦ Y k ω) h0

end ScaleInvariantTStat

/-! ### Section 3: Sample Size `2` Conditional LR Non-Monotonicity (`\label{eq:condlr}`) -/

section SampleSizeTwoNonMonotonicity

/-- Exact closed-form evaluation of the sample-size-`2` (`n = 1`) scale-invariant `t`-statistic:
`scaleInvTStat 1 ![u₀, u₁] = (u₀ + u₁) / |u₀ - u₁|`. -/
theorem scaleInvTStat_fin_two (u₀ u₁ : ℝ) :
    scaleInvTStat 1 ![u₀, u₁] = (u₀ + u₁) / |u₀ - u₁| := by
  rw [scaleInvTStat_apply]
  simp only [Nat.cast_one, one_div]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    show (1 : ℝ) + 1 = 2 by norm_num, inv_one, one_mul]
  have hsum_sq : u₀ ^ 2 + u₁ ^ 2 - (2 : ℝ)⁻¹ * (u₀ + u₁) ^ 2 = ((u₀ - u₁) / √2) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hsqrt2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  rw [hsum_sq, Real.sqrt_sq_eq_abs, abs_div,
    abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2))]
  field_simp [hsqrt2]

/-- Specialization of `scaleInvTStat_fin_two` to `u₀ = 1`:
`scaleInvTStat 1 ![1, u₁] = (1 + u₁) / |1 - u₁|`. -/
theorem scaleInvTStat_fin_two_one (u₁ : ℝ) :
    scaleInvTStat 1 ![1, u₁] = (1 + u₁) / |1 - u₁| :=
  scaleInvTStat_fin_two 1 u₁

/-- Concrete values of `scaleInvTStat 1 ![1, u₁]` at `u₁ = 0`, `1/2`, and `3`, showing that
`t(1, 0) = 1`, `t(1, 1/2) = 3`, and `t(1, 3) = 2` (`1/2 < 3` yet `t(1, 1/2) > t(1, 3)`). -/
theorem scaleInvTStat_fin_two_one_values :
    scaleInvTStat 1 ![1, 0] = 1 ∧
      scaleInvTStat 1 ![1, 1 / 2] = 3 ∧
      scaleInvTStat 1 ![1, 3] = 2 := by
  refine ⟨by rw [scaleInvTStat_fin_two_one]; norm_num, ?_, ?_⟩
  · rw [scaleInvTStat_fin_two_one, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; norm_num
  · rw [scaleInvTStat_fin_two_one, show (1 : ℝ) - 3 = -2 by norm_num,
      abs_of_neg (by norm_num : (-2 : ℝ) < 0)]; norm_num

/-- **Strict inversion of the sample-size-`2` conditional likelihood ratio** (`\label{eq:condlr}`):
for any `δ₀ < δPlus`, the conditional density ratio at `u₁ = 3` is strictly smaller than at
`u₁ = 1 / 2`. -/
theorem noncentralTPDFReal_div_scaleInvTStat_fin_two_lt
    {δ₀ δPlus : ℝ} (hδ : δ₀ < δPlus) :
    noncentralTPDFReal 1 (Real.sqrt 2 * δPlus) (scaleInvTStat 1 ![1, 3]) /
        noncentralTPDFReal 1 (Real.sqrt 2 * δ₀) (scaleInvTStat 1 ![1, 3]) <
      noncentralTPDFReal 1 (Real.sqrt 2 * δPlus) (scaleInvTStat 1 ![1, 1 / 2]) /
        noncentralTPDFReal 1 (Real.sqrt 2 * δ₀) (scaleInvTStat 1 ![1, 1 / 2]) := by
  rcases scaleInvTStat_fin_two_one_values with ⟨_, hhalf, hthree⟩
  rw [hthree, hhalf]
  exact strictMono_noncentralTPDFReal_div one_pos
    (mul_lt_mul_of_pos_left hδ (Real.sqrt_pos.2 (by norm_num))) (by norm_num : (2 : ℝ) < 3)

/-- **Non-monotonicity of the sample-size-`2` conditional likelihood ratio (`\label{eq:condlr}`)**
on the open support `{u₁ : ℝ | u₁ ≠ 1}` for every `δ₀ < δPlus`. -/
theorem not_monotoneOn_noncentralTPDFReal_div_scaleInvTStat_fin_two
    {δ₀ δPlus : ℝ} (hδ : δ₀ < δPlus) :
    ¬ MonotoneOn
      (fun u₁ : ℝ ↦
        noncentralTPDFReal 1 (Real.sqrt 2 * δPlus) (scaleInvTStat 1 ![1, u₁]) /
          noncentralTPDFReal 1 (Real.sqrt 2 * δ₀) (scaleInvTStat 1 ![1, u₁]))
      {u₁ : ℝ | u₁ ≠ 1} := fun hmono ↦
  not_lt_of_ge (hmono (by norm_num : (1 / 2 : ℝ) ∈ {u₁ : ℝ | u₁ ≠ 1})
    (by norm_num : (3 : ℝ) ∈ {u₁ : ℝ | u₁ ≠ 1}) (by norm_num : (1 / 2 : ℝ) ≤ 3))
    (noncentralTPDFReal_div_scaleInvTStat_fin_two_lt hδ)

/-- **Global non-monotonicity of the sample-size-`2` conditional likelihood ratio
(`\label{eq:condlr}`)** on `ℝ` for every `δ₀ < δPlus`. -/
theorem not_monotone_noncentralTPDFReal_div_scaleInvTStat_fin_two
    {δ₀ δPlus : ℝ} (hδ : δ₀ < δPlus) :
    ¬ Monotone fun u₁ : ℝ ↦
      noncentralTPDFReal 1 (Real.sqrt 2 * δPlus) (scaleInvTStat 1 ![1, u₁]) /
        noncentralTPDFReal 1 (Real.sqrt 2 * δ₀) (scaleInvTStat 1 ![1, u₁]) := fun hmono ↦
  not_monotoneOn_noncentralTPDFReal_div_scaleInvTStat_fin_two hδ (hmono.monotoneOn _)

end SampleSizeTwoNonMonotonicity

/-! ### Section 4: Neyman–Fisher Sufficiency, MLR, and Test Supermartingale (`\label{eq:t-test}`) -/

section SufficiencyAndSupermartingale

/-- Coordinate state spaces `E i = ℝ` (`i : ℕ`) for the scale-invariant observation sequence
`U_i = Y_i / |Y_0|`. -/
abbrev EScaleInv : ℕ → Type := fun _ ↦ ℝ

/-- Standard normal cumulative distribution function `Φ(x) = P_{N(0, 1)}((-∞, x])`. -/
@[expose] noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  (gaussianReal 0 1).real (Iic x)

lemma stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = (gaussianReal 0 1).real (Iic x) := rfl

lemma gaussianReal_singleton_eq_zero (μ x : ℝ) : (gaussianReal μ 1) {x} = 0 := by
  rw [gaussianReal_of_var_ne_zero μ one_ne_zero, withDensity_apply _ (MeasurableSet.singleton x)]
  simp

lemma stdNormalCDF_pos (x : ℝ) : 0 < stdNormalCDF x := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hne : (gaussianReal (0 : ℝ) 1) (Iic x) ≠ 0 := by
    rw [ne_eq, gaussianReal_of_var_ne_zero 0 one_ne_zero, withDensity_apply _ measurableSet_Iic,
      lintegral_eq_zero_iff' (measurable_gaussianPDF 0 1).aemeasurable]
    intro hae
    have hall : ∀ t ∈ Iic x, gaussianPDF 0 1 t ≠ 0 := fun t _ ht ↦ by
      rw [gaussianPDF_def, ENNReal.ofReal_eq_zero] at ht
      exact not_le_of_gt (gaussianPDFReal_pos 0 1 t one_ne_zero) ht
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iic, ae_iff] at hae
    have hzero : volume (Iic x) = 0 :=
      measure_mono_null (s := Iic x)
        (t := {a | ¬(a ∈ Iic x → gaussianPDF 0 1 a = (0 : ℝ → ℝ≥0∞) a)})
        (fun t ht h ↦ hall t ht (h ht)) hae
    rw [Real.volume_Iic] at hzero
    exact ENNReal.top_ne_zero hzero
  rw [stdNormalCDF_def, Measure.real]
  exact ENNReal.toReal_pos hne (measure_ne_top _ _)

private lemma stdNormalCDF_mono : Monotone stdNormalCDF := fun _ _ hxy ↦
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iic_subset_Iic.mpr hxy))

lemma stdNormalCDF_add_neg (x : ℝ) :
    stdNormalCDF x + stdNormalCDF (-x) = 1 := by
  let _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) 1) :=
    instIsProbabilityMeasureGaussianReal _ _
  have hsymm : (gaussianReal (0 : ℝ) 1) (Iic (-x)) = (gaussianReal (0 : ℝ) 1) (Ioi x) := by
    have hmap := gaussianReal_map_neg (μ := (0 : ℝ)) (v := 1)
    rw [neg_zero] at hmap
    have hpre : ((fun z : ℝ ↦ -z) ⁻¹' Iic (-x)) = Ioi x ∪ {x} := by
      ext z
      simp only [mem_preimage, mem_Iic, neg_le_neg_iff, mem_union, mem_Ioi, mem_singleton_iff]
      exact (le_iff_lt_or_eq (a := x) (b := z)).trans (or_congr_right eq_comm)
    conv_lhs => rw [← hmap]
    rw [Measure.map_apply measurable_neg measurableSet_Iic, hpre,
      measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl (x : ℝ)))
        (MeasurableSet.singleton x), gaussianReal_singleton_eq_zero, add_zero]
  have hpart : (gaussianReal (0 : ℝ) 1) (Iic x) + (gaussianReal (0 : ℝ) 1) (Ioi x) = 1 := by
    have hdisj : Disjoint (Iic x) (Ioi x) :=
      Set.disjoint_iff.2 fun y ⟨hy1, hy2⟩ ↦ lt_irrefl y (lt_of_le_of_lt hy1 hy2)
    rw [← measure_union hdisj measurableSet_Ioi, Iic_union_Ioi, measure_univ]
  rw [stdNormalCDF_def, stdNormalCDF_def, Measure.real, Measure.real, hsymm,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hpart, ENNReal.toReal_one]

/-- Step-`0` probability mass function of `U_0 = Y_0 / |Y_0|` on `{-1, 1}` under
`Y_0 ~ N(δ * σ, σ ^ 2)`: `fStep0 δ 1 = Φ(δ)`, `fStep0 δ (-1) = Φ(-δ)`, and `0` elsewhere. -/
@[expose] noncomputable def fStep0 (δ u₀ : ℝ) : ℝ :=
  if u₀ = 1 then stdNormalCDF δ else if u₀ = -1 then stdNormalCDF (-δ) else 0

lemma fStep0_def (δ u₀ : ℝ) :
    fStep0 δ u₀ = if u₀ = 1 then stdNormalCDF δ else if u₀ = -1 then stdNormalCDF (-δ) else 0 :=
  rfl

@[simp]
lemma fStep0_one (δ : ℝ) : fStep0 δ 1 = stdNormalCDF δ := by
  rw [fStep0_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

@[simp]
lemma fStep0_neg_one (δ : ℝ) : fStep0 δ (-1) = stdNormalCDF (-δ) := by
  rw [fStep0_def, ite_eq_right_iff.mpr (by norm_num), ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

private lemma fStep0_nonneg (δ u₀ : ℝ) : 0 ≤ fStep0 δ u₀ := by
  dsimp only [fStep0]; split_ifs
  · exact (stdNormalCDF_pos δ).le
  · exact (stdNormalCDF_pos (-δ)).le
  · exact le_rfl

private lemma fStep0_pos_of_mem {δ u₀ : ℝ} (hu : u₀ ∈ ({-1, 1} : Set ℝ)) :
    0 < fStep0 δ u₀ := by
  simp only [mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with rfl | rfl
  · rw [fStep0_neg_one]; exact stdNormalCDF_pos (-δ)
  · rw [fStep0_one]; exact stdNormalCDF_pos δ

private lemma measurable_fStep0 (δ : ℝ) : Measurable (fStep0 δ) :=
  Measurable.ite (measurableSet_singleton 1) measurable_const
    (Measurable.ite (measurableSet_singleton (-1)) measurable_const measurable_const)

/-- Reference step measures for the scale-invariant coordinate process `U_i = Y_i / |Y_0|`:
counting measure on `{-1, 1}` (`Measure.dirac (-1) + Measure.dirac 1`) at `i = 0`, and Lebesgue
measure `volume` on `ℝ` for `i ≥ 1`. -/
noncomputable def nuStepScaleInv : ∀ i, Measure (EScaleInv i)
  | 0 => Measure.dirac (-1) + Measure.dirac 1
  | _ + 1 => volume

@[simp]
lemma nuStepScaleInv_zero : nuStepScaleInv 0 = Measure.dirac (-1) + Measure.dirac 1 := by
  rw [nuStepScaleInv.eq_def]

@[simp]
lemma nuStepScaleInv_succ (k : ℕ) : nuStepScaleInv (k + 1) = volume := by
  rw [nuStepScaleInv.eq_def]

instance instSigmaFinite_nuStepScaleInv (i : ℕ) : SigmaFinite (nuStepScaleInv i) := by
  cases i <;> dsimp [nuStepScaleInv] <;> infer_instance

/-- One-step conditional supports of `U_i = Y_i / |Y_0|`:
`{-1, 1}` at step `0`, `{u₁ : ℝ | u₁ ≠ uPrev 0}` at step `1` (where the sample-size-`2`
`t`-statistic has nonzero denominator), and `Set.univ` at all steps `≥ 2`. -/
@[expose] def suppStepScaleInv : ∀ n, (∀ i : Fin n, EScaleInv i.val) → Set (EScaleInv n)
  | 0, _ => {-1, 1}
  | 1, uPrev => {u₁ : ℝ | u₁ ≠ uPrev 0}
  | _ + 2, _ => univ

private lemma measurableSet_suppJoint_scaleInv :
    ∀ n, MeasurableSet (suppJoint suppStepScaleInv n)
  | 0 => MeasurableSet.univ
  | 1 => by
    rw [suppJoint_def]
    exact MeasurableSet.univ.inter
      (((measurableSet_singleton (1 : ℝ)).insert (-1)).preimage (measurable_pi_apply (0 : Fin 1)))
  | k + 2 => by
    rw [suppJoint_def]
    have hstep : MeasurableSet
        {u : ∀ i : Fin (k + 2), EScaleInv i.val |
          u (Fin.last (k + 1)) ∈ suppStepScaleInv (k + 1) (Fin.init u)} := by
      cases k with
      | zero =>
        have hm01 : Measurable fun u : ∀ i : Fin 2, EScaleInv i.val ↦ ((u 1 : ℝ), (u 0 : ℝ)) :=
          (measurable_pi_apply (1 : Fin 2)).prodMk (measurable_pi_apply (0 : Fin 2))
        have hpre : {u : ∀ i : Fin 2, EScaleInv i.val |
              u (Fin.last 1) ∈ suppStepScaleInv 1 (Fin.init u)} =
            (fun u : ∀ i : Fin 2, EScaleInv i.val ↦ ((u 1 : ℝ), (u 0 : ℝ))) ⁻¹'
              {p : ℝ × ℝ | p.1 = p.2}ᶜ := by
          ext u
          simp [suppStepScaleInv, Fin.init_def]
        rw [hpre]
        exact isClosed_diagonal.measurableSet.compl.preimage hm01
      | succ m => exact MeasurableSet.univ
    exact ((measurableSet_suppJoint_scaleInv (k + 1)).preimage
      (Measurable.of_eval fun j ↦ measurable_pi_apply j.castSucc)).inter hstep

lemma mem_suppJoint_scaleInv_succ_succ_iff :
    ∀ (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val),
      u ∈ suppJoint suppStepScaleInv (k + 2) ↔ u 0 ∈ ({-1, 1} : Set ℝ) ∧ u 1 ≠ u 0
  | 0, u => by
    rw [mem_suppJoint_succ, mem_suppJoint_succ]; simp [suppStepScaleInv, Fin.init_def]
  | k + 1, u => by
    rw [mem_suppJoint_succ, mem_suppJoint_scaleInv_succ_succ_iff k (Fin.init u)]
    simp [suppStepScaleInv, Fin.init_def]

lemma sampleSumSqDev_pos_of_mem_suppJoint_scaleInv {k : ℕ}
    {u : ∀ i : Fin (k + 2), EScaleInv i.val}
    (hu : u ∈ suppJoint suppStepScaleInv (k + 2)) :
    0 < sampleSumSqDev u := by
  have hne : u 1 ≠ u 0 := ((mem_suppJoint_scaleInv_succ_succ_iff k u).1 hu).2
  refine lt_of_le_of_ne (sampleSumSqDev_nonneg u) fun h0 ↦ ?_
  exact hne ((sampleSumSqDev_eq_zero_iff_eq u).1 h0.symm 1 0)

lemma one_le_sum_sq_of_mem_suppJoint_scaleInv {k : ℕ}
    {u : ∀ i : Fin (k + 2), EScaleInv i.val}
    (hu : u ∈ suppJoint suppStepScaleInv (k + 2)) :
    1 ≤ ∑ i : Fin (k + 2), u i ^ 2 := by
  have hu0 : u 0 ∈ ({-1, 1} : Set ℝ) := ((mem_suppJoint_scaleInv_succ_succ_iff k u).1 hu).1
  simp only [mem_insert_iff, mem_singleton_iff] at hu0
  have hu0_sq : u 0 ^ 2 = 1 := by rcases hu0 with h | h <;> simp [h]
  calc
    (1 : ℝ) = u 0 ^ 2 := hu0_sq.symm
    _ ≤ ∑ i : Fin (k + 2), u i ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ 0)

/-- Noncentrality-independent nuisance factor `q_{n+1}(u)` at sample size `n + 1`: `1` at `n = 0`
and `bhowmikKingPrefactor (k + 1) (scaleInvTStat (k + 1) u) * (∑ i, u i ^ 2) ^ (-(k + 2) / 2)`
at `n = k + 1` (`m = k + 2`, `ν = k + 1`). -/
@[expose] noncomputable def scaleInvQFactor :
    ∀ n, (∀ i : Fin (n + 1), EScaleInv i.val) → ℝ
  | 0, _ => 1
  | k + 1, u =>
    bhowmikKingPrefactor (k + 1 : ℝ) (scaleInvTStat (k + 1) u) *
      (∑ i : Fin (k + 2), u i ^ 2) ^ (-((k + 1 : ℝ) + 1) / 2)

lemma scaleInvQFactor_succ (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) :
    scaleInvQFactor (k + 1) u =
      bhowmikKingPrefactor (k + 1 : ℝ) (scaleInvTStat (k + 1) u) *
        (∑ i : Fin (k + 2), u i ^ 2) ^ (-((k + 1 : ℝ) + 1) / 2) := by
  rw [scaleInvQFactor.eq_def]

lemma scaleInvQFactor_pos_of_mem_suppJoint :
    ∀ {n : ℕ} {u : ∀ i : Fin (n + 1), EScaleInv i.val},
      u ∈ suppJoint suppStepScaleInv (n + 1) → 0 < scaleInvQFactor n u
  | 0, _, _ => zero_lt_one
  | k + 1, u, hu => by
    dsimp only [scaleInvQFactor]
    have hsum : 0 < ∑ i : Fin (k + 2), u i ^ 2 :=
      zero_lt_one.trans_le (one_le_sum_sq_of_mem_suppJoint_scaleInv hu)
    exact mul_pos (bhowmikKingPrefactor_pos (by positivity) _) (Real.rpow_pos_of_pos hsum _)

private lemma scaleInvQFactor_nonneg_succ (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) :
    0 ≤ scaleInvQFactor (k + 1) u := by
  dsimp only [scaleInvQFactor]
  exact mul_nonneg (bhowmikKingPrefactor_pos (by positivity) _).le
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)

/-- Joint density `fJointScaleInv δ k u` of `(U_0, ..., U_{k+1})` at sample size `m = k + 2`
(`ν = k + 1` degrees of freedom) with respect to `(Measure.dirac (-1) + Measure.dirac 1) ⊗
volume^{k+1}`. -/
@[expose] noncomputable def fJointScaleInv
    (δ : ℝ) (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) : ℝ :=
  noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) (scaleInvTStat (k + 1) u) *
    scaleInvQFactor (k + 1) u

lemma fJointScaleInv_def (δ : ℝ) (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) :
    fJointScaleInv δ k u =
      noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) (scaleInvTStat (k + 1) u) *
        scaleInvQFactor (k + 1) u := rfl

private lemma fJointScaleInv_nonneg (δ : ℝ) (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) :
    0 ≤ fJointScaleInv δ k u :=
  mul_nonneg (noncentralTPDFReal_nonneg _ _ _) (scaleInvQFactor_nonneg_succ k u)

private lemma fJointScaleInv_pos_of_mem_suppJoint {δ : ℝ} {k : ℕ}
    {u : ∀ i : Fin (k + 2), EScaleInv i.val} (hu : u ∈ suppJoint suppStepScaleInv (k + 2)) :
    0 < fJointScaleInv δ k u :=
  mul_pos (noncentralTPDFReal_pos (by positivity) _ _) (scaleInvQFactor_pos_of_mem_suppJoint hu)

/-- Marginal joint density at sample size `k + 1` (`fStep0 δ (u 0)` for `k = 0` and
`fJointScaleInv δ k' u` for `k = k' + 1`). -/
noncomputable def fMarginalScaleInv (δ : ℝ) : (k : ℕ) → (∀ i : Fin (k + 1), EScaleInv i.val) → ℝ
  | 0, u => fStep0 δ (u 0)
  | k + 1, u => fJointScaleInv δ k u

@[simp]
lemma fMarginalScaleInv_zero (δ : ℝ) (u : ∀ i : Fin 1, EScaleInv i.val) :
    fMarginalScaleInv δ 0 u = fStep0 δ (u 0) := by
  rw [fMarginalScaleInv.eq_def]

@[simp]
lemma fMarginalScaleInv_succ (δ : ℝ) (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) :
    fMarginalScaleInv δ (k + 1) u = fJointScaleInv δ k u := by
  rw [fMarginalScaleInv.eq_def]

private lemma fMarginalScaleInv_pos_of_mem_suppJoint {δ : ℝ} :
    ∀ {k : ℕ} {u : ∀ i : Fin (k + 1), EScaleInv i.val},
      u ∈ suppJoint suppStepScaleInv (k + 1) → 0 < fMarginalScaleInv δ k u
  | 0, u, hu => by rw [mem_suppJoint_succ] at hu; exact fStep0_pos_of_mem hu.2
  | k + 1, u, hu => fJointScaleInv_pos_of_mem_suppJoint (δ := δ) hu

private lemma measurable_fMarginalScaleInv (δ : ℝ) : ∀ (k : ℕ), Measurable (fMarginalScaleInv δ k)
  | 0 => (measurable_fStep0 δ).comp (measurable_pi_apply 0)
  | k + 1 => by
    change Measurable (fJointScaleInv δ k); unfold fJointScaleInv scaleInvQFactor; fun_prop

/-- Elementary conditional density family `fCondScaleInv δ n uPrev uNext` of the scale-invariant
observation stream `U_i = Y_i / |Y_0|`. -/
noncomputable def fCondScaleInv (δ : ℝ) :
    ∀ n, (∀ i : Fin n, EScaleInv i.val) → EScaleInv n → ℝ
  | 0, _, u₀ => fStep0 δ u₀
  | k + 1, uPrev, uNext =>
    @ite _ (Fin.snoc uPrev uNext ∈ suppJoint suppStepScaleInv (k + 2))
      (Classical.propDecidable _)
      (fJointScaleInv δ k (Fin.snoc uPrev uNext) / fMarginalScaleInv δ k uPrev) 0

lemma fCondScaleInv_zero (δ : ℝ) (uPrev : ∀ i : Fin 0, EScaleInv i.val) (u₀ : EScaleInv 0) :
    fCondScaleInv δ 0 uPrev u₀ = fStep0 δ u₀ := by
  rw [fCondScaleInv.eq_def]

lemma fJoint_fCondScaleInv_eq_fMarginal (δ : ℝ) :
    ∀ {k : ℕ} {u : ∀ i : Fin (k + 1), EScaleInv i.val},
      u ∈ suppJoint suppStepScaleInv (k + 1) →
        fJoint fCondScaleInv δ (k + 1) u = fMarginalScaleInv δ k u
  | 0, u, _ => by rw [fJoint_succ, fJoint_zero, one_mul, fCondScaleInv_zero]; rfl
  | k + 1, u, hu => by
    rw [fJoint_succ, fJoint_fCondScaleInv_eq_fMarginal δ hu.1]
    have hsnoc : Fin.snoc (Fin.init u) (u (Fin.last (k + 1))) = u := Fin.snoc_init_self u
    have hmem : Fin.snoc (Fin.init u) (u (Fin.last (k + 1))) ∈
        suppJoint suppStepScaleInv (k + 2) := hsnoc.symm ▸ hu
    rw [fCondScaleInv.eq_def]
    dsimp only
    rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ (h hmem).elim), hsnoc]
    exact mul_div_cancel₀ _ (fMarginalScaleInv_pos_of_mem_suppJoint (δ := δ) hu.1).ne'

/-- Sufficient statistic `T_{n+1}` at sample size `n + 1`: the sign `u 0 ∈ {-1, 1}` at `n = 0`
and `scaleInvTStat (k + 1) u` at `n = k + 1` (`m = k + 2`). -/
@[expose] noncomputable def tStatScaleInv :
    ∀ n, (∀ i : Fin (n + 1), EScaleInv i.val) → ℝ
  | 0, u => u 0
  | k + 1, u => scaleInvTStat (k + 1) u

lemma tStatScaleInv_zero (u : ∀ i : Fin 1, EScaleInv i.val) :
    tStatScaleInv 0 u = u 0 := by
  rw [tStatScaleInv.eq_def]

lemma tStatScaleInv_succ (k : ℕ) (u : ∀ i : Fin (k + 2), EScaleInv i.val) :
    tStatScaleInv (k + 1) u = scaleInvTStat (k + 1) u := by
  rw [tStatScaleInv.eq_def]

/-- Statistic support `suppStatScaleInv n` at sample size `n + 1`: `{-1, 1}` at `n = 0` and `univ`
for `n ≥ 1`. -/
@[expose] def suppStatScaleInv : ℕ → Set ℝ
  | 0 => {-1, 1}
  | _ + 1 => univ

/-- Reference measure `nuStatScaleInv n` for `tStatScaleInv n`: `dirac (-1) + dirac 1` at `n = 0`
and `volume` for `n ≥ 1`. -/
noncomputable def nuStatScaleInv : ℕ → Measure ℝ
  | 0 => Measure.dirac (-1) + Measure.dirac 1
  | _ + 1 => volume

@[simp]
lemma nuStatScaleInv_zero : nuStatScaleInv 0 = Measure.dirac (-1) + Measure.dirac 1 := by
  rw [nuStatScaleInv.eq_def]

@[simp]
lemma nuStatScaleInv_succ (k : ℕ) : nuStatScaleInv (k + 1) = volume := by
  rw [nuStatScaleInv.eq_def]

/-- Sufficient-statistic density family `fStatScaleInv n δ t` at sample size `n + 1`: `fStep0 δ t`
at `n = 0` and `noncentralTPDFReal (k + 1) (√(k + 2) * δ) t` at `n = k + 1`. -/
@[expose] noncomputable def fStatScaleInv : ℕ → ℝ → ℝ → ℝ
  | 0, δ, t => fStep0 δ t
  | k + 1, δ, t => noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) t

lemma fStatScaleInv_zero (δ t : ℝ) : fStatScaleInv 0 δ t = fStep0 δ t := by
  rw [fStatScaleInv.eq_def]

lemma fStatScaleInv_succ (k : ℕ) (δ t : ℝ) :
    fStatScaleInv (k + 1) δ t =
      noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) t := by
  rw [fStatScaleInv.eq_def]

/-- **Fact (c) of Example 2 (`\label{ex:t2}`)**: at every sample size `n + 1`, `fStatScaleInv n`
satisfies `HasMLRProperty univ (suppStatScaleInv n) (nuStatScaleInv n)` in `δ ∈ ℝ`. -/
theorem hasMLRProperty_fStatScaleInv :
    ∀ n, HasMLRProperty univ (suppStatScaleInv n) (nuStatScaleInv n) (fStatScaleInv n)
  | 0 => by
    refine ⟨(measurableSet_singleton (1 : ℝ)).insert (-1), fun δ _ ↦ measurable_fStep0 δ,
      fun _ _ _ ht ↦ fStep0_pos_of_mem ht, fun δ _ t ht ↦ ?_, fun δ _ ↦ ?_,
      fun δ₀ _ δPlus _ hle ↦ ?_⟩
    · simp only [suppStatScaleInv, mem_insert_iff, mem_singleton_iff, not_or] at ht
      simp [fStatScaleInv, fStep0, ht.1, ht.2]
    · constructor
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      dsimp only [fStatScaleInv]
      rw [nuStatScaleInv_zero, lintegral_add_measure, lintegral_dirac, lintegral_dirac,
        ← ENNReal.ofReal_add (fStep0_nonneg δ _) (fStep0_nonneg δ _),
        fStep0_neg_one, fStep0_one, add_comm, stdNormalCDF_add_neg, ENNReal.ofReal_one]
    · intro t₁ ht₁ t₂ ht₂ ht₁₂
      simp only [suppStatScaleInv, mem_insert_iff, mem_singleton_iff] at ht₁ ht₂
      rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl
      · exact le_rfl
      · dsimp only [fStatScaleInv]
        rw [fStep0_neg_one, fStep0_one, fStep0_neg_one, fStep0_one]
        exact ((div_le_one (stdNormalCDF_pos (-δ₀))).2 (stdNormalCDF_mono (neg_le_neg hle))).trans
          ((one_le_div (stdNormalCDF_pos δ₀)).2 (stdNormalCDF_mono hle))
      · exfalso; linarith
      · exact le_rfl
  | k + 1 => by
    have hν : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    refine ⟨MeasurableSet.univ, fun δ _ ↦ measurable_noncentralTPDFReal _ _,
      fun δ _ t _ ↦ noncentralTPDFReal_pos hν _ _, fun _ _ _ ht ↦ (ht (mem_univ _)).elim,
      fun δ _ ↦ ?_, fun δ₀ _ δPlus _ hle ↦ ?_⟩
    · have hpdf : (fun t ↦ ENNReal.ofReal (fStatScaleInv (k + 1) δ t)) =
          noncentralTPDF (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ) :=
        funext fun t ↦ (noncentralTPDF_eq_ofReal _ _ t).symm
      rw [nuStatScaleInv_succ, hpdf, ← noncentralTMeasure_eq_withDensity]
      exact isProbabilityMeasure_noncentralTMeasure hν _
    · exact monotoneOn_univ.2
        (monotone_noncentralTPDFReal_div hν (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)))

/-- Standing regularity `HasElementaryCondDensities` of `fCondScaleInv` with supports
`suppStepScaleInv` on `Δ = ℝ`. -/
theorem hasElementaryCondDensities_scaleInv :
    HasElementaryCondDensities univ suppStepScaleInv fCondScaleInv := by
  refine ⟨measurableSet_suppJoint_scaleInv, fun δ _ n ↦ ?_, fun δ _ n uPrev uNext ↦ ?_,
    fun δ _ n uPrev huPrev uNext huNext ↦ ?_, fun δ _ n uPrev huPrev uNext hnot ↦ ?_⟩
  · cases n with
    | zero =>
      change Measurable fun p : (∀ _ : Fin 0, EScaleInv _) × ℝ ↦ fStep0 δ p.2
      exact (measurable_fStep0 δ).comp measurable_snd
    | succ k =>
      have hsnoc : Measurable fun p : (Fin (k + 1) → ℝ) × ℝ ↦
          (Fin.snoc p.1 p.2 : ∀ i : Fin (k + 2), EScaleInv i.val) :=
        Measurable.of_eval fun j ↦ by
          change Measurable fun p : (Fin (k + 1) → ℝ) × ℝ ↦
            Fin.snoc (α := fun _ : Fin (k + 2) ↦ ℝ) p.1 p.2 j
          refine Fin.lastCases ?_ (fun i ↦ ?_) j
          · simp only [Fin.snoc_last]; exact measurable_snd
          · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply i).comp measurable_fst
      have hfJ : Measurable (fJointScaleInv δ k) := by
        unfold fJointScaleInv scaleInvQFactor; fun_prop
      change Measurable fun p : (∀ i : Fin (k + 1), EScaleInv i.val) × ℝ ↦
        @ite _ (Fin.snoc p.1 p.2 ∈ suppJoint suppStepScaleInv (k + 2))
          (Classical.propDecidable _)
          (fJointScaleInv δ k (Fin.snoc p.1 p.2) / fMarginalScaleInv δ k p.1) 0
      exact Measurable.ite ((measurableSet_suppJoint_scaleInv (k + 2)).preimage hsnoc)
        ((hfJ.comp hsnoc).div ((measurable_fMarginalScaleInv δ k).comp measurable_fst))
        measurable_const
  · cases n with
    | zero => exact fStep0_nonneg δ uNext
    | succ k =>
      rw [fCondScaleInv.eq_def]
      dsimp only
      by_cases hmem : Fin.snoc uPrev uNext ∈ suppJoint suppStepScaleInv (k + 2)
      · rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ (h hmem).elim)]
        exact div_nonneg (fJointScaleInv_nonneg δ k _)
          (fMarginalScaleInv_pos_of_mem_suppJoint (δ := δ)
            (by simpa using (mem_suppJoint_succ.1 hmem).1)).le
      · rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ (hmem h).elim)]
  · cases n with
    | zero => exact fStep0_pos_of_mem huNext
    | succ k =>
      have hsnoc : Fin.snoc uPrev uNext ∈ suppJoint suppStepScaleInv (k + 2) :=
        snoc_mem_suppJoint.2 ⟨huPrev, huNext⟩
      rw [fCondScaleInv.eq_def]
      dsimp only
      rw [(@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ (h hsnoc).elim)]
      exact div_pos (fJointScaleInv_pos_of_mem_suppJoint hsnoc)
        (fMarginalScaleInv_pos_of_mem_suppJoint huPrev)
  · cases n with
    | zero =>
      rw [fCondScaleInv.eq_def]
      dsimp only [fStep0]
      split_ifs with h1 h2
      · exact (hnot (by simp [suppStepScaleInv, h1])).elim
      · exact (hnot (by simp [suppStepScaleInv, h2])).elim
      · rfl
    | succ k =>
      have hsnoc : Fin.snoc uPrev uNext ∉ suppJoint suppStepScaleInv (k + 2) :=
        fun hs ↦ hnot (snoc_mem_suppJoint.1 hs).2
      rw [fCondScaleInv.eq_def]
      dsimp only
      rw [(@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr (fun h ↦ (hsnoc h).elim)]

/-- **Fact (b) of Example 2 (`\label{ex:t2}`)**: `tStatScaleInv` is a Neyman–Fisher sufficient
statistic with MLR densities `fStatScaleInv` and noncentrality-independent nuisance factor
`scaleInvQFactor`. -/
theorem hasNeymanFisherSufficiency_scaleInv :
    HasNeymanFisherSufficiency univ suppStepScaleInv fCondScaleInv tStatScaleInv
      suppStatScaleInv nuStatScaleInv fStatScaleInv scaleInvQFactor := by
  refine ⟨fun n ↦ ?_, hasMLRProperty_fStatScaleInv,
    fun _ _ hu ↦ scaleInvQFactor_pos_of_mem_suppJoint hu, fun δ _ n u hu ↦ ?_⟩
  · cases n with | zero => exact measurable_pi_apply 0 | succ k => exact measurable_scaleInvTStat _
  · rw [fJoint_fCondScaleInv_eq_fMarginal δ hu]
    cases n <;> simp [fMarginalScaleInv, fStatScaleInv, tStatScaleInv, scaleInvQFactor,
      fJointScaleInv]

/-- **Section 1 ("The Difficulty", `\label{eq:condlr}`) in the coordinate-density model**:
for every `δ₀ < δPlus`, the one-step conditional likelihood ratio
`condLR fCondScaleInv δ₀ δPlus 1 ![1]` is not monotone on `{u₁ : ℝ | u₁ ≠ 1}`. -/
theorem not_monotoneOn_condLR_scaleInv {δ₀ δPlus : ℝ} (hδ : δ₀ < δPlus) :
    ¬ MonotoneOn (condLR fCondScaleInv δ₀ δPlus 1 ![1]) {u₁ : EScaleInv 1 | u₁ ≠ 1} := by
  have heq : ∀ u₁ ∈ {u₁ : EScaleInv 1 | u₁ ≠ 1},
      condLR fCondScaleInv δ₀ δPlus 1 ![1] u₁ =
        (noncentralTPDFReal 1 (Real.sqrt 2 * δPlus) (scaleInvTStat 1 ![1, u₁]) /
            noncentralTPDFReal 1 (Real.sqrt 2 * δ₀) (scaleInvTStat 1 ![1, u₁])) /
          (stdNormalCDF δPlus / stdNormalCDF δ₀) := by
    intro u₁ hu₁
    have hsnoc_eq : Fin.snoc (![1] : ∀ i : Fin 1, EScaleInv i.val) u₁ = ![1, u₁] := by
      ext j; fin_cases j <;> simp
    have hmem : Fin.snoc (![1] : ∀ i : Fin 1, EScaleInv i.val) u₁ ∈
        suppJoint suppStepScaleInv 2 := by
      rw [hsnoc_eq, mem_suppJoint_scaleInv_succ_succ_iff]; exact ⟨by simp, hu₁⟩
    have hj1 : jointLR fCondScaleInv δ₀ δPlus 1 ![1] = stdNormalCDF δPlus / stdNormalCDF δ₀ := by
      rw [jointLR_def, fJoint_succ, fJoint_zero, one_mul, fJoint_succ, fJoint_zero, one_mul,
        fCondScaleInv.eq_def, fCondScaleInv.eq_def]
      simp [fStep0_one]
    rw [condLR_eq_statLR_div_jointLR hasElementaryCondDensities_scaleInv
      hasNeymanFisherSufficiency_scaleInv (mem_univ δ₀) (mem_univ δPlus) hmem]
    simp only [suppStatScaleInv, fStatScaleInv, tStatScaleInv, statLR_of_mem (mem_univ _),
      hsnoc_eq, hj1]
    norm_num
  intro hmono
  apply not_monotoneOn_noncentralTPDFReal_div_scaleInvTStat_fin_two hδ
  intro a ha b hb hab
  have hle := hmono ha hb hab
  rw [heq a ha, heq b hb] at hle
  exact (div_le_div_iff_of_pos_right (div_pos (stdNormalCDF_pos δPlus) (stdNormalCDF_pos δ₀))).1 hle

/-- **Equation (`\label{eq:t-test}`)**: on `suppJoint suppStepScaleInv (k + 2)`, the joint
likelihood ratio of `U_0, ..., U_{k+1}` equals the noncentral Student-`t` likelihood ratio
evaluated at `scaleInvTStat (k + 1) u`. -/
theorem jointLR_scaleInv_eq_noncentralTPDFReal_div
    {δ₀ δPlus : ℝ} {k : ℕ} {u : ∀ i : Fin (k + 2), EScaleInv i.val}
    (hu : u ∈ suppJoint suppStepScaleInv (k + 2)) :
    jointLR fCondScaleInv δ₀ δPlus (k + 2) u =
      noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δPlus) (scaleInvTStat (k + 1) u) /
        noncentralTPDFReal (k + 1 : ℝ) (Real.sqrt (k + 2 : ℝ) * δ₀) (scaleInvTStat (k + 1) u) := by
  rw [jointLR_eq_statLR hasElementaryCondDensities_scaleInv hasNeymanFisherSufficiency_scaleInv
    (mem_univ δ₀) (mem_univ δPlus) hu]
  dsimp only [suppStatScaleInv]; rw [statLR_of_mem (mem_univ _)]; rfl

end SufficiencyAndSupermartingale

end Papers.arxiv_2502_04208

end
