module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.BranchingProcess
public import Papers.arxiv_2502_04067.EntropyAsymptotics
public import Papers.arxiv_2502_04067.TreeLikelihood
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Markovian Branching Entropic Distance and Birth-Rate MLE

Formalization of Lemma `lem:branchexp`, the exponential entropic-likelihood formula
`eq:entropic_dist`, and the maximum likelihood estimator `lem:theta` for the Markovian branching
process from Penn, Scheidwasser, Khurana, Donnelly, Duchêne, and Bhatt (`arXiv:2502.04067v1`,
`main.tex:271-280`, `Appendix.tex:211-278`) under standard Lean axioms.

Key results:
- `branchingSubtreeEntropicDist_exp_of_continuous`,
  `branchingSubtreeEntropicDist_exp_branchEntropy`, `branchingPairEntropicDist_exp_branchEntropy`,
  and `entropicLikelihood_exp_eq` (`lem:branchexp`, `eq:entropic_dist`);
- `hasLaw_activeBranch_min_exp`, `map_sub_cond_activeBranch_exp`,
  `hasLaw_sub_cond_activeBranch_exp`, `branchingTotalLength_eq`,
  `branchingProcess_jointPDF_factorization`, `branchingLikelihood_eq_branchingRateMLE_iff`,
  and `hasDerivAt_branchingLogLikelihood_branchingRateMLE` (`lem:theta`).

Note on source cross-reference: `Appendix.tex:213` prints a self-reference to `lem:branchexp`
where the intended reference is `lem:branchgen`. Here we derive `lem:branchexp` by solving the
exponential renewal equation for arbitrary continuous branch-entropy functions via the
Fundamental Theorem of Calculus and then integrating by parts on `[0, τ]` against the integrable
logarithmic singularity of `deriv M.branchEntropy` at `0`.
-/

public section

namespace Papers.arxiv_2502_04067

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Interval

/-! ### 1. Exponential Measure Equivalence and Continuous Renewal Solution -/

section ExponentialRenewal

/-- Explicit formula for `ProbabilityTheory.exponentialPDFReal θ t` at `t ≥ 0` when `θ > 0`. -/
theorem exponentialPDFReal_of_nonneg {θ t : ℝ} (hθ : 0 < θ) (ht : 0 ≤ t) :
    ProbabilityTheory.exponentialPDFReal θ t = θ * Real.exp (-(θ * t)) := by
  have h1 := ProbabilityTheory.exponentialPDF_of_nonneg (r := θ) ht
  rw [ProbabilityTheory.exponentialPDF] at h1
  exact (ENNReal.ofReal_eq_ofReal_iff (ProbabilityTheory.exponentialPDFReal_nonneg hθ t)
    (mul_nonneg hθ.le (Real.exp_pos _).le)).mp h1

/-- Piecewise formula for `ProbabilityTheory.exponentialPDFReal θ t` when `θ > 0`. -/
theorem exponentialPDFReal_eq_ite {θ : ℝ} (hθ : 0 < θ) (t : ℝ) :
    ProbabilityTheory.exponentialPDFReal θ t =
      if 0 ≤ t then θ * Real.exp (-(θ * t)) else 0 := by
  by_cases ht : 0 ≤ t
  · simp [ht, exponentialPDFReal_of_nonneg hθ ht]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht]
    rw [ProbabilityTheory.exponentialPDFReal, ProbabilityTheory.gammaPDFReal,
      ite_eq_right_iff.mpr fun h ↦ absurd h ht]

/-- `ProbabilityTheory.exponentialPDFReal θ` is integrable on `(0, ∞)` for `θ > 0`. -/
theorem integrableOn_Ioi_exponentialPDFReal {θ : ℝ} (hθ : 0 < θ) :
    IntegrableOn (ProbabilityTheory.exponentialPDFReal θ) (Set.Ioi 0) := by
  have h := (integrableOn_exp_neg_mul (a := 0) (p := θ) (by linarith)).const_mul θ
  refine h.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ ?_))
  simp [exponentialPDFReal_of_nonneg hθ ht.out.le, neg_mul]

/-- The exponential density integrates to `1` on `(0, ∞)` for `θ > 0`. -/
theorem setIntegral_Ioi_exponentialPDFReal {θ : ℝ} (hθ : 0 < θ) :
    ∫ t in Set.Ioi (0 : ℝ), ProbabilityTheory.exponentialPDFReal θ t = 1 := by
  have hl := laplaceOf_exp_neg_mul (a := 0) (p := θ) (by linarith)
  simp only [laplaceOf_apply, neg_zero, zero_mul, Real.exp_zero, one_mul, zero_add, one_div] at hl
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), ProbabilityTheory.exponentialPDFReal θ t =
      θ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-θ * t) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    rw [exponentialPDFReal_of_nonneg hθ ht.out.le, neg_mul]
  rw [hcongr, hl, mul_inv_cancel₀ hθ.ne']

/-- Interval integral `∫ t in 0..τ, exponentialPDFReal θ t = 1 - exp (-θ * τ)` for `τ ≥ 0`. -/
theorem integral_exponentialPDFReal_eq {θ : ℝ} (hθ : 0 < θ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ∫ t in (0 : ℝ)..τ, ProbabilityTheory.exponentialPDFReal θ t = 1 - Real.exp (-θ * τ) := by
  have hcongr : ∫ t in (0 : ℝ)..τ, ProbabilityTheory.exponentialPDFReal θ t =
      ∫ t in (0 : ℝ)..τ, θ * Real.exp (-θ * t) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hτ] at ht
    rw [exponentialPDFReal_of_nonneg hθ ht.1, neg_mul]
  rw [hcongr]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ -Real.exp (-θ * x)) (θ * Real.exp (-θ * t)) t := fun t _ ↦ by
    have h := (((hasDerivAt_id t).const_mul (-θ)).exp).neg
    refine h.congr_deriv ?_; simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_const.mul ((continuous_const.mul continuous_id).rexp)).intervalIntegrable 0 τ)]
  simp; ring

/-- `nnrealDensityMeasure (exponentialPDFReal θ)` agrees with
`TauCeti.Probability.nnrealExpMeasure θ`. -/
theorem nnrealDensityMeasure_exponentialPDFReal_eq (θ : ℝ) :
    nnrealDensityMeasure (ProbabilityTheory.exponentialPDFReal θ) =
      TauCeti.Probability.nnrealExpMeasure θ := by
  rw [nnrealDensityMeasure_def, TauCeti.Probability.nnrealExpMeasure_def,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi]
  rfl

/-- `nnrealDensityMeasure (exponentialPDFReal θ)` is a probability measure for `θ > 0`. -/
theorem isProbabilityMeasure_nnrealDensityMeasure_exponentialPDFReal {θ : ℝ} (hθ : 0 < θ) :
    IsProbabilityMeasure (nnrealDensityMeasure (ProbabilityTheory.exponentialPDFReal θ)) := by
  rw [nnrealDensityMeasure_exponentialPDFReal_eq]
  exact TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure hθ

private noncomputable def expRenewalA (S : ℝ → ℝ) (θ u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, S t * θ * Real.exp (-θ * t)

private noncomputable def expRenewalB (S : ℝ → ℝ) (θ u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..u, θ * expRenewalA S θ t

private theorem continuous_expRenewalA {S : ℝ → ℝ} (hS : Continuous S) (θ : ℝ) :
    Continuous (expRenewalA S θ) := by
  have hc : Continuous fun t : ℝ ↦ S t * θ * Real.exp (-θ * t) := by fun_prop
  exact continuous_iff_continuousAt.mpr fun u ↦
    ((hc.integral_hasStrictDerivAt 0 u).hasDerivAt).continuousAt

private theorem hasDerivAt_expRenewalA {S : ℝ → ℝ} (hS : Continuous S) (θ u : ℝ) :
    HasDerivAt (expRenewalA S θ) (S u * θ * Real.exp (-θ * u)) u :=
  ((by fun_prop : Continuous fun t : ℝ ↦ S t * θ * Real.exp (-θ * t)).integral_hasStrictDerivAt
    0 u).hasDerivAt

private theorem hasDerivAt_expRenewalB {S : ℝ → ℝ} (hS : Continuous S) (θ u : ℝ) :
    HasDerivAt (expRenewalB S θ) (θ * expRenewalA S θ u) u :=
  ((continuous_const.mul (continuous_expRenewalA hS θ)).integral_hasStrictDerivAt 0 u).hasDerivAt

private theorem continuous_expRenewalB {S : ℝ → ℝ} (hS : Continuous S) (θ : ℝ) :
    Continuous (expRenewalB S θ) :=
  continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_expRenewalB hS θ u).continuousAt

private theorem abs_le_of_continuous_on_Iic {S : ℝ → ℝ} (hS : Continuous S) (T : ℝ≥0) :
    ∃ C : ℝ, ∀ t : ℝ≥0, t ≤ T → |S (t : ℝ)| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hS.continuousOn (s := Set.Icc (0 : ℝ) (T : ℝ)))
  refine ⟨C, fun t ht ↦ ?_⟩
  simpa [Real.norm_eq_abs] using hC (t : ℝ) ⟨t.coe_nonneg, ht⟩

/-- Closed-form solution of the exponential-branch renewal equation for any continuous `S`. -/
theorem branchingSubtreeEntropicDist_exp_of_continuous {S : ℝ → ℝ} (hS : Continuous S)
    {θ : ℝ} (hθ : 0 < θ) {τ : ℝ} (hτ : 0 ≤ τ) :
    branchingSubtreeEntropicDist S (TauCeti.Probability.nnrealExpMeasure θ) τ.toNNReal =
      Real.exp (-θ * τ) * S τ +
        2 * (∫ t in (0 : ℝ)..τ, S t * θ * Real.exp (-θ * t)) +
        ∫ t in (0 : ℝ)..τ, θ * (∫ s in (0 : ℝ)..t, S s * θ * Real.exp (-θ * s)) := by
  let f := ProbabilityTheory.exponentialPDFReal θ
  let μ := nnrealDensityMeasure f
  have hf_nn : ∀ t, 0 ≤ t → 0 ≤ f t := fun t _ ↦ ProbabilityTheory.exponentialPDFReal_nonneg hθ t
  have hf_int : IntegrableOn f (Set.Ioi 0) := integrableOn_Ioi_exponentialPDFReal hθ
  have : IsProbabilityMeasure μ := isProbabilityMeasure_nnrealDensityMeasure_exponentialPDFReal hθ
  have hμ0 : μ {0} < 1 := by simp [μ]
  let hSol : ℝ → ℝ :=
    fun u ↦ Real.exp (-θ * u) * S u + 2 * expRenewalA S θ u + expRenewalB S θ u
  let h : ℝ≥0 → ℝ := fun t ↦ hSol (t : ℝ)
  have hhSol_cont : Continuous hSol := by
    have hcA := continuous_expRenewalA hS θ
    have hcB := continuous_expRenewalB hS θ
    exact (((continuous_const.mul continuous_id).rexp.mul hS).add
      (continuous_const.mul hcA)).add hcB
  have hh_cont : Continuous h := hhSol_cont.comp continuous_subtype_val
  have hode : ∀ u : ℝ,
      HasDerivAt (fun x ↦ Real.exp (θ * x) * (expRenewalA S θ x + expRenewalB S θ x))
        (θ * Real.exp (θ * u) * hSol u) u := by
    intro u
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (θ * x)) (θ * Real.exp (θ * u)) u := by
      have hd := ((hasDerivAt_id u).const_mul θ).exp
      refine hd.congr_deriv ?_; simp; ring
    have hsum := (hasDerivAt_expRenewalA hS θ u).add (hasDerivAt_expRenewalB hS θ u)
    refine (hexp.mul hsum).congr_deriv ?_
    dsimp only [hSol, Pi.add_apply]
    ring
  have hint_eq : ∀ u : ℝ,
      Real.exp (θ * u) * (expRenewalA S θ u + expRenewalB S θ u) =
        ∫ t in (0 : ℝ)..u, θ * Real.exp (θ * t) * hSol t := by
    intro u
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hode x)
      (((continuous_const.mul ((continuous_const.mul continuous_id).rexp)).mul
        hhSol_cont).intervalIntegrable 0 u)
    have h0 : expRenewalA S θ 0 = 0 := intervalIntegral.integral_same
    have hB0 : expRenewalB S θ 0 = 0 := intervalIntegral.integral_same
    rw [h0, hB0, add_zero, mul_zero, sub_zero] at hftc
    exact hftc.symm
  have hconv : ∀ u : ℝ, 0 ≤ u →
      ∫ t in (0 : ℝ)..u, hSol (u - t) * f t = expRenewalA S θ u + expRenewalB S θ u := by
    intro u hu
    have hcongr1 : ∫ t in (0 : ℝ)..u, hSol (u - t) * f t =
        ∫ t in (0 : ℝ)..u, hSol (u - t) * (θ * Real.exp (-θ * t)) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hu] at ht
      dsimp only [f]
      rw [exponentialPDFReal_of_nonneg hθ ht.1, neg_mul]
    rw [hcongr1]
    have hsub := intervalIntegral.integral_comp_sub_left
      (fun t ↦ hSol t * (θ * Real.exp (-θ * (u - t)))) u (a := 0) (b := u)
    have hcongr2 : ∫ t in (0 : ℝ)..u, hSol (u - t) * (θ * Real.exp (-θ * t)) =
        ∫ t in (0 : ℝ)..u, hSol t * (θ * Real.exp (-θ * (u - t))) := by
      have hcongr2a : ∫ t in (0 : ℝ)..u, hSol (u - t) * (θ * Real.exp (-θ * t)) =
          ∫ t in (0 : ℝ)..u, hSol (u - t) * (θ * Real.exp (-θ * (u - (u - t)))) :=
        intervalIntegral.integral_congr fun t _ ↦ by congr 3; ring
      rw [hcongr2a]
      simpa [sub_zero, sub_self] using hsub
    rw [hcongr2]
    have hcongr3 : ∫ t in (0 : ℝ)..u, hSol t * (θ * Real.exp (-θ * (u - t))) =
        Real.exp (-θ * u) * ∫ t in (0 : ℝ)..u, θ * Real.exp (θ * t) * hSol t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [show -θ * u = -(θ * u) by ring,
        show Real.exp (-(θ * u)) * (θ * Real.exp (θ * t) * hSol t) =
          hSol t * (θ * (Real.exp (-(θ * u)) * Real.exp (θ * t))) by ring, ← Real.exp_add]
      congr 3; ring
    rw [hcongr3, ← hint_eq u, ← mul_assoc, ← Real.exp_add,
      show -θ * u + θ * u = 0 by ring, Real.exp_zero, one_mul]
  have hren : h = branchingRenewalForcing S μ + TauCeti.Probability.renewalConv h μ := by
    funext t
    simp only [Pi.add_apply]
    rw [branchingRenewalForcing_nnrealDensityMeasure hf_nn hf_int hS.measurable,
      renewalConv_nnrealDensityMeasure hf_nn hf_int hh_cont.measurable,
      integral_exponentialPDFReal_eq hθ t.coe_nonneg]
    have hF : 1 - (1 - Real.exp (-θ * (t : ℝ))) = Real.exp (-θ * (t : ℝ)) := by ring
    have hS_int : ∫ s in (0 : ℝ)..(t : ℝ), S s * f s = expRenewalA S θ (t : ℝ) := by
      rw [expRenewalA]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      dsimp only [f]
      rw [exponentialPDFReal_of_nonneg hθ hs.1, neg_mul]; ring
    have hh_conv : ∫ s in (0 : ℝ)..(t : ℝ), h ((t : ℝ) - s).toNNReal * f s =
        expRenewalA S θ (t : ℝ) + expRenewalB S θ (t : ℝ) := by
      rw [← hconv (t : ℝ) t.coe_nonneg]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le t.coe_nonneg] at hs
      simp [h, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2)]
    rw [hF, hS_int, hh_conv]
    dsimp only [h, hSol]; ring
  have heq_nn := eq_branchingSubtreeEntropicDist_of_renewal hS.measurable
    (abs_le_of_continuous_on_Iic hS) hμ0 hh_cont.measurable
    (abs_le_of_continuous_on_Iic hhSol_cont) hren
  have hmeas_eq : μ = TauCeti.Probability.nnrealExpMeasure θ :=
    nnrealDensityMeasure_exponentialPDFReal_eq θ
  rw [← hmeas_eq]
  have ht_val := congrFun heq_nn τ.toNNReal
  simpa only [h, hSol, Real.coe_toNNReal τ hτ, expRenewalA, expRenewalB] using ht_val.symm

end ExponentialRenewal

/-! ### 2. Exponential Branch-Length Entropic Distance (`lem:branchexp`, `eq:entropic_dist`) -/

section LemmaBranchExp

/-- Integration by parts on `[0, τ]` for `exp (-θ t) * deriv M.branchEntropy t`
(`lem:branchexp`). -/
theorem integral_exp_mul_deriv_branchEntropy {α : Type*} [Fintype α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) (θ : ℝ) {τ : ℝ}
    (hτ : 0 ≤ τ) :
    ∫ t in (0 : ℝ)..τ, Real.exp (-θ * t) * deriv M.branchEntropy t =
      Real.exp (-θ * τ) * M.branchEntropy τ +
        ∫ t in (0 : ℝ)..τ, M.branchEntropy t * θ * Real.exp (-θ * t) := by
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := τ) (u := fun t ↦ Real.exp (-θ * t))
    (u' := fun t ↦ -θ * Real.exp (-θ * t)) (v := M.branchEntropy) (v' := deriv M.branchEntropy)
    ((continuous_const.mul continuous_id).rexp.continuousOn)
    (continuous_branchEntropy M).continuousOn
    (fun t _ ↦ by
      have hd := ((hasDerivAt_id t).const_mul (-θ)).exp
      refine hd.congr_deriv ?_; simp; ring)
    (fun t ht ↦ by
      rw [min_eq_left hτ] at ht
      exact (hasDerivAt_branchEntropy hM ht.1).differentiableAt.hasDerivAt)
    ((continuous_const.mul ((continuous_const.mul continuous_id).rexp)).intervalIntegrable 0 τ)
    (intervalIntegrable_deriv_branchEntropy hM hτ)
  rw [hibp, M.branchEntropy_zero, mul_zero, sub_zero, sub_eq_add_neg,
    ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- **Lemma `lem:branchexp` (subtree form)**: closed-form expected subtree entropic distance under
exponential branch lengths of rate `θ > 0`. -/
theorem branchingSubtreeEntropicDist_exp_branchEntropy {α : Type*} [Fintype α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ : ℝ} (hθ : 0 < θ)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    branchingSubtreeEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        τ.toNNReal =
      ∫ t in (0 : ℝ)..τ,
        (Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
          ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) := by
  have hcontS := continuous_branchEntropy M
  have hsol := branchingSubtreeEntropicDist_exp_of_continuous hcontS hθ hτ
  have hibp := integral_exp_mul_deriv_branchEntropy hM θ hτ
  have hint1 : IntervalIntegrable (fun t ↦ Real.exp (-θ * t) * deriv M.branchEntropy t)
      volume 0 τ :=
    (intervalIntegrable_deriv_branchEntropy hM hτ).continuousOn_mul
      ((continuous_const.mul continuous_id).rexp.continuousOn)
  have hint2 : IntervalIntegrable (fun t ↦ Real.exp (-θ * t) * (θ * M.branchEntropy t))
      volume 0 τ :=
    (((continuous_const.mul continuous_id).rexp).mul
      (continuous_const.mul hcontS)).intervalIntegrable 0 τ
  have hint3 : IntervalIntegrable
      (fun t ↦ ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) volume 0 τ := by
    have hc : Continuous fun t : ℝ ↦
        ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (((by fun_prop : Continuous fun s : ℝ ↦
          M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)).integral_hasStrictDerivAt
          0 t).hasDerivAt).continuousAt
    exact hc.intervalIntegrable 0 τ
  have hsplit : (∫ t in (0 : ℝ)..τ,
        (Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
          ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s))) =
      (∫ t in (0 : ℝ)..τ, Real.exp (-θ * t) * deriv M.branchEntropy t) +
        (∫ t in (0 : ℝ)..τ, Real.exp (-θ * t) * (θ * M.branchEntropy t)) +
        ∫ t in (0 : ℝ)..τ,
          ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
    have heq : (fun t ↦
          Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
            ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) =
        fun t ↦ (Real.exp (-θ * t) * deriv M.branchEntropy t +
          Real.exp (-θ * t) * (θ * M.branchEntropy t)) +
          ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) :=
      funext fun t ↦ by ring
    rw [heq, intervalIntegral.integral_add (hint1.add hint2) hint3,
      intervalIntegral.integral_add hint1 hint2]
  have hA : (∫ t in (0 : ℝ)..τ, Real.exp (-θ * t) * (θ * M.branchEntropy t)) =
      ∫ t in (0 : ℝ)..τ, M.branchEntropy t * θ * Real.exp (-θ * t) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hB : (∫ t in (0 : ℝ)..τ,
        ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) =
      ∫ t in (0 : ℝ)..τ, θ * (∫ s in (0 : ℝ)..t, M.branchEntropy s * θ * Real.exp (-θ * s)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_; ring
  rw [hsol, hsplit, hibp, hA, hB]; ring

/-- **Pairwise expected entropic distance (`lem:branchexp`, `eq:entropic_dist`)** for pairwise
distance `d ≥ 0` under exponential branch lengths of rate `θ > 0`. -/
theorem branchingPairEntropicDist_exp_branchEntropy {α : Type*} [Fintype α]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {θ : ℝ} (hθ : 0 < θ)
    {d : ℝ} (hd : 0 ≤ d) :
    branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
        d.toNNReal =
      2 * ∫ t in (0 : ℝ)..(d / 2),
        (Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
          ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) := by
  have hhalf : d.toNNReal / 2 = (d / 2).toNNReal := by
    ext; simp [Real.coe_toNNReal _ hd, Real.coe_toNNReal _ (div_nonneg hd zero_le_two)]
  rw [branchingPairEntropicDist_apply, hhalf,
    branchingSubtreeEntropicDist_exp_branchEntropy hM hθ (div_nonneg hd zero_le_two)]

/-- **Entropic likelihood for a Markovian branching process (`eq:entropic_dist`)**: explicit
integral formula for `entropicLikelihood` when pairwise distances are nonnegative on distinct
leaves. -/
theorem entropicLikelihood_exp_eq {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq V] (N : ℕ) (G : SimpleGraph V) {M : ReversibleSubstitutionCTMC α}
    (hM : M.HasPositiveRates) {θ : ℝ} (hθ : 0 < θ) (D : V → V → ℝ)
    (hD : ∀ i ∈ G.leafFinset, ∀ j ∈ G.leafFinset, i ≠ j → 0 ≤ D i j) :
    entropicLikelihood N G (fun i j ↦
        branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
          (D i j).toNNReal) =
      -2 * (N : ℝ) * ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
        (2 : ℝ) ^ (-(G.dist i j : ℤ)) * ∫ t in (0 : ℝ)..(D i j / 2),
          (Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
            ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) := by
  rw [entropicLikelihood_apply]
  have hsum : (∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
      (2 : ℝ) ^ (-(G.dist i j : ℤ)) *
        branchingPairEntropicDist M.branchEntropy (TauCeti.Probability.nnrealExpMeasure θ)
          (D i j).toNNReal) =
      2 * ∑ i ∈ G.leafFinset, ∑ j ∈ G.leafFinset.erase i,
        (2 : ℝ) ^ (-(G.dist i j : ℤ)) * ∫ t in (0 : ℝ)..(D i j / 2),
          (Real.exp (-θ * t) * (deriv M.branchEntropy t + θ * M.branchEntropy t) +
            ∫ s in (0 : ℝ)..t, M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hne, hjleaf⟩ := Finset.mem_erase.mp hj
    rw [branchingPairEntropicDist_exp_branchEntropy hM hθ (hD i hi j hjleaf hne.symm)]
    ring
  rw [hsum]; ring

end LemmaBranchExp

/-! ### 3. Maximum Likelihood Estimation for the Markovian Birth Process (`lem:theta`) -/

section LemmaTheta

/-- Minimum waiting time across `k + 2` independent active exponential branches of rate `θ > 0`
has exponential distribution of rate `(k + 2) * θ`. -/
theorem hasLaw_activeBranch_min_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {k : ℕ} {θ : ℝ} (hθ : 0 < θ) {X : Fin (k + 2) → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun X P)
    (hlaw : ∀ i, ProbabilityTheory.HasLaw (X i) (ProbabilityTheory.expMeasure θ) P) :
    ProbabilityTheory.HasLaw
      (fun ω ↦ Finset.univ.inf' Finset.univ_nonempty fun i ↦ X i ω)
      (ProbabilityTheory.expMeasure (((k + 2 : ℕ) : ℝ) * θ)) P := by
  simpa [Fintype.card_fin] using TauCeti.Probability.hasLaw_min_iid_expMeasure hθ hindep hlaw

/-- Measure-level excess waiting time of an active branch given survival past `s ≥ 0`. -/
theorem map_sub_cond_activeBranch_exp {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) :
    (ProbabilityTheory.cond (ProbabilityTheory.expMeasure θ) (Set.Ioi s)).map
      (fun x ↦ x - s) = ProbabilityTheory.expMeasure θ :=
  TauCeti.Probability.map_sub_cond_expMeasure hθ hs

/-- Random-variable conditional law of excess waiting time `X - s` given `X > s` (`s ≥ 0`). -/
theorem hasLaw_sub_cond_activeBranch_exp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {θ : ℝ} (hθ : 0 < θ) {X : Ω → ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.expMeasure θ) P)
    {s : ℝ} (hs : 0 ≤ s) :
    ProbabilityTheory.HasLaw (fun ω ↦ X ω - s) (ProbabilityTheory.expMeasure θ)
      (ProbabilityTheory.cond P (X ⁻¹' Set.Ioi s)) := by
  let X' := hX.aemeasurable.mk X
  have hXX' : X =ᵐ[P] X' := hX.aemeasurable.ae_eq_mk
  have hXm' : Measurable X' := hX.aemeasurable.measurable_mk
  have hlaw' : ProbabilityTheory.HasLaw X' (ProbabilityTheory.expMeasure θ) P :=
    hX.congr hXX'.symm
  have hset : X ⁻¹' Set.Ioi s =ᵐ[P] X' ⁻¹' Set.Ioi s := by
    filter_upwards [hXX'] with ω hω
    simp only [Set.mem_preimage, hω]
  have hcond_eq : ProbabilityTheory.cond P (X ⁻¹' Set.Ioi s) =
      ProbabilityTheory.cond P (X' ⁻¹' Set.Ioi s) := by
    simp only [ProbabilityTheory.cond]
    rw [measure_congr hset, Measure.restrict_congr_set hset]
  have hmap_X' : (ProbabilityTheory.cond P (X' ⁻¹' Set.Ioi s)).map X' =
      ProbabilityTheory.cond (ProbabilityTheory.expMeasure θ) (Set.Ioi s) := by
    ext A hA
    rw [Measure.map_apply hXm' hA,
      ProbabilityTheory.cond_apply (measurableSet_Ioi.preimage hXm'),
      ProbabilityTheory.cond_apply measurableSet_Ioi,
      ← Set.preimage_inter, ← hlaw'.map_eq,
      Measure.map_apply hXm' measurableSet_Ioi,
      Measure.map_apply hXm' (measurableSet_Ioi.inter hA)]
  have hXX'_cond : X =ᵐ[ProbabilityTheory.cond P (X ⁻¹' Set.Ioi s)] X' :=
    ProbabilityTheory.cond_absolutelyContinuous hXX'
  have hcomp_ae : (fun ω ↦ X ω - s) =ᵐ[ProbabilityTheory.cond P (X ⁻¹' Set.Ioi s)]
      (fun x ↦ x - s) ∘ X' :=
    hXX'_cond.fun_comp (fun x ↦ x - s)
  refine ⟨(hX.aemeasurable.sub_const s).mono_ac ProbabilityTheory.cond_absolutelyContinuous, ?_⟩
  rw [Measure.map_congr hcomp_ae, ← Measure.map_map (by fun_prop) hXm', hcond_eq, hmap_X',
    map_sub_cond_activeBranch_exp hθ hs]

/-- Total tree length `L = ∑_{i=1}^{n-2} (i + 1) (l_i - l_{i-1}) + n (T₀ - l_{n-2})` of an
`n`-taxon Markovian branching tree stopped at horizon `T₀`. -/
noncomputable def branchingTotalLength (n : ℕ) (T₀ : ℝ) (l : ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Ico 1 (n - 1), ((i : ℝ) + 1) * (l i - l (i - 1))) + (n : ℝ) * (T₀ - l (n - 2))

/-- Definitional expansion of `branchingTotalLength`. -/
theorem branchingTotalLength_def (n : ℕ) (T₀ : ℝ) :
    branchingTotalLength n T₀ = fun l ↦
      (∑ i ∈ Finset.Ico 1 (n - 1), ((i : ℝ) + 1) * (l i - l (i - 1))) +
        (n : ℝ) * (T₀ - l (n - 2)) := by
  rfl

/-- Applied expansion of `branchingTotalLength`. -/
@[simp] theorem branchingTotalLength_apply (n : ℕ) (T₀ : ℝ) (l : ℕ → ℝ) :
    branchingTotalLength n T₀ l =
      (∑ i ∈ Finset.Ico 1 (n - 1), ((i : ℝ) + 1) * (l i - l (i - 1))) +
        (n : ℝ) * (T₀ - l (n - 2)) := by
  rfl

/-- Telescoping total tree length identity (`Appendix.tex:264`): for `3 ≤ n` and `l 0 = 0`,
`branchingTotalLength n T₀ l = n * T₀ - ∑ i ∈ Ico 1 (n - 1), l i`. -/
theorem branchingTotalLength_eq {n : ℕ} (hn : 3 ≤ n) (T₀ : ℝ) {l : ℕ → ℝ} (hl0 : l 0 = 0) :
    branchingTotalLength n T₀ l = (n : ℝ) * T₀ - ∑ i ∈ Finset.Ico 1 (n - 1), l i := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp [branchingTotalLength_apply, hl0]
    ring
  | succ k hk ih =>
    have hk1 : 1 ≤ k - 1 := by omega
    have hsum1 : ∑ i ∈ Finset.Ico 1 k, ((i : ℝ) + 1) * (l i - l (i - 1)) =
        (∑ i ∈ Finset.Ico 1 (k - 1), ((i : ℝ) + 1) * (l i - l (i - 1))) +
          ((k - 1 : ℕ) + 1 : ℝ) * (l (k - 1) - l (k - 1 - 1)) := by
      have h := Finset.sum_Ico_succ_top hk1 (fun i ↦ ((i : ℝ) + 1) * (l i - l (i - 1)))
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have hsum2 : ∑ i ∈ Finset.Ico 1 k, l i =
        (∑ i ∈ Finset.Ico 1 (k - 1), l i) + l (k - 1) := by
      have h := Finset.sum_Ico_succ_top hk1 l
      rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    have hcast1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
    have hk2 : k - 1 - 1 = k - 2 := by omega
    have hk_succ1 : k + 1 - 1 = k := by omega
    have hk_succ2 : k + 1 - 2 = k - 1 := by omega
    rw [branchingTotalLength_apply, hk_succ1, hk_succ2, hsum1, hk2, hcast1, hsum2]
    rw [branchingTotalLength_apply] at ih
    rw [Nat.cast_add, Nat.cast_one]
    linarith [ih]

private theorem prod_Ico_add_one_eq_factorial (n : ℕ) :
    (∏ i ∈ Finset.Ico 1 (n - 1), ((i : ℝ) + 1)) = (Nat.factorial (n - 1) : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rcases le_or_gt k 1 with hk | hk
    · have hk0 : k - 1 = 0 := by omega
      have h0 : k + 1 - 1 = k := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl <;> simp
    · have hk1 : 1 ≤ k - 1 := by omega
      have hk_top : k + 1 - 1 = k := by omega
      have hk_prev : k - 1 + 1 = k := by omega
      have hprod := Finset.prod_Ico_succ_top hk1 (fun i : ℕ ↦ ((i : ℝ) + 1))
      rw [hk_prev] at hprod
      rw [hk_top, hprod, ih]
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
      rw [hcast, ← Nat.sub_add_cancel (by omega : 1 ≤ k), Nat.factorial_succ,
        Nat.sub_add_cancel (by omega : 1 ≤ k)]
      push_cast; ring

/-- Joint density factorization for `n` taxa (`lem:theta`): the product of waiting-time
exponential densities factors as
`(n - 1)! * θ^(n - 2) * exp (-θ * branchingTotalLength n T₀ l)`. -/
theorem branchingProcess_jointPDF_factorization (n : ℕ) (θ T₀ : ℝ) (l : ℕ → ℝ) :
    (∏ i ∈ Finset.Ico 1 (n - 1),
        ((i : ℝ) + 1) * θ * Real.exp (-((i : ℝ) + 1) * θ * (l i - l (i - 1)))) *
      Real.exp (-(n : ℝ) * θ * (T₀ - l (n - 2))) =
      (Nat.factorial (n - 1) : ℝ) *
        (θ ^ (n - 2) * Real.exp (-θ * branchingTotalLength n T₀ l)) := by
  have hsplit : (∏ i ∈ Finset.Ico 1 (n - 1),
      ((i : ℝ) + 1) * θ * Real.exp (-((i : ℝ) + 1) * θ * (l i - l (i - 1)))) =
      (∏ i ∈ Finset.Ico 1 (n - 1), ((i : ℝ) + 1)) * (∏ _ ∈ Finset.Ico 1 (n - 1), θ) *
        ∏ i ∈ Finset.Ico 1 (n - 1), Real.exp (-((i : ℝ) + 1) * θ * (l i - l (i - 1))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  have hθpow : (∏ _ ∈ Finset.Ico 1 (n - 1), θ) = θ ^ (n - 2) := by
    rw [Finset.prod_const, Nat.card_Ico, show n - 1 - 1 = n - 2 by omega]
  have hexp : (∏ i ∈ Finset.Ico 1 (n - 1), Real.exp (-((i : ℝ) + 1) * θ * (l i - l (i - 1)))) *
      Real.exp (-(n : ℝ) * θ * (T₀ - l (n - 2))) =
      Real.exp (-θ * branchingTotalLength n T₀ l) := by
    rw [← Real.exp_sum, ← Real.exp_add]
    congr 1
    rw [branchingTotalLength_apply, mul_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    · ring
  rw [hsplit, prod_Ico_add_one_eq_factorial, hθpow, mul_assoc, mul_assoc, hexp]

/-- Maximum likelihood birth-rate estimator `θ̂ = (n - 2) / L` (`lem:theta`). -/
noncomputable def branchingRateMLE (n : ℕ) (L : ℝ) : ℝ := ((n : ℝ) - 2) / L

/-- Definitional expansion of `branchingRateMLE`. -/
theorem branchingRateMLE_def (n : ℕ) :
    branchingRateMLE n = fun L ↦ ((n : ℝ) - 2) / L := by rfl

/-- Applied expansion of `branchingRateMLE`. -/
@[simp] theorem branchingRateMLE_apply (n : ℕ) (L : ℝ) :
    branchingRateMLE n L = ((n : ℝ) - 2) / L := by rfl

/-- Positivity of `branchingRateMLE n L` for `3 ≤ n` and `0 < L`. -/
theorem branchingRateMLE_pos {n : ℕ} (hn : 3 ≤ n) {L : ℝ} (hL : 0 < L) :
    0 < branchingRateMLE n L := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  exact div_pos hn2 hL

private theorem branchingLogLikelihood_sub_eq {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ} (hL : 0 < L)
    (hθ0 : θ ≠ 0) :
    (((n : ℝ) - 2) * Real.log θ - L * θ) -
      (((n : ℝ) - 2) * Real.log (branchingRateMLE n L) - L * branchingRateMLE n L) =
      ((n : ℝ) - 2) *
        (Real.log (θ / branchingRateMLE n L) - (θ / branchingRateMLE n L - 1)) := by
  have hθhat_pos := branchingRateMLE_pos hn hL
  have hLθhat : L * branchingRateMLE n L = (n : ℝ) - 2 := by
    rw [branchingRateMLE_apply]; field_simp [hL.ne']
  rw [Real.log_div hθ0 hθhat_pos.ne']
  have hLθ : L * θ = ((n : ℝ) - 2) * (θ / branchingRateMLE n L) := by
    rw [← hLθhat]; field_simp [hθhat_pos.ne']
  rw [hLθ, hLθhat]; ring

/-- Log-likelihood inequality: `branchingRateMLE n L` globally maximizes `(n - 2) log θ - L θ`
for `3 ≤ n`, `0 < L`, and `0 < θ`. -/
theorem branchingLogLikelihood_le_branchingRateMLE {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) :
    ((n : ℝ) - 2) * Real.log θ - L * θ ≤
      ((n : ℝ) - 2) * Real.log (branchingRateMLE n L) - L * branchingRateMLE n L := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hratio : 0 < θ / branchingRateMLE n L := div_pos hθ (branchingRateMLE_pos hn hL)
  have hdiff : ((n : ℝ) - 2) *
      (Real.log (θ / branchingRateMLE n L) - (θ / branchingRateMLE n L - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hn2.le
      (sub_nonpos.mpr (Real.log_le_sub_one_of_pos hratio))
  rw [← branchingLogLikelihood_sub_eq hn hL hθ.ne'] at hdiff
  linarith

/-- Strict log-likelihood inequality when `θ ≠ branchingRateMLE n L`. -/
theorem branchingLogLikelihood_lt_branchingRateMLE {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hne : θ ≠ branchingRateMLE n L) :
    ((n : ℝ) - 2) * Real.log θ - L * θ <
      ((n : ℝ) - 2) * Real.log (branchingRateMLE n L) - L * branchingRateMLE n L := by
  have hn2 : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  have hθhat_pos := branchingRateMLE_pos hn hL
  have hratio_pos : 0 < θ / branchingRateMLE n L := div_pos hθ hθhat_pos
  have hratio_ne : θ / branchingRateMLE n L ≠ 1 := by
    intro h1
    exact hne ((div_eq_one_iff_eq hθhat_pos.ne').mp h1)
  have hdiff : ((n : ℝ) - 2) *
      (Real.log (θ / branchingRateMLE n L) - (θ / branchingRateMLE n L - 1)) < 0 :=
    mul_neg_of_pos_of_neg hn2
      (sub_neg.mpr (Real.log_lt_sub_one_of_pos hratio_pos hratio_ne))
  rw [← branchingLogLikelihood_sub_eq hn hL hθ.ne'] at hdiff
  linarith

/-- Unique global maximizer characterization for the log-likelihood (`lem:theta`). -/
theorem branchingLogLikelihood_eq_branchingRateMLE_iff {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) :
    ((n : ℝ) - 2) * Real.log θ - L * θ =
        ((n : ℝ) - 2) * Real.log (branchingRateMLE n L) - L * branchingRateMLE n L ↔
      θ = branchingRateMLE n L := by
  refine ⟨fun heq ↦ by_contra fun hne ↦
    (branchingLogLikelihood_lt_branchingRateMLE hn hL hθ hne).ne heq, fun h ↦ by rw [h]⟩

private theorem exp_branchingLogLikelihood {n : ℕ} (hn : 3 ≤ n) (L : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    Real.exp (((n : ℝ) - 2) * Real.log θ - L * θ) = θ ^ (n - 2) * Real.exp (-θ * L) := by
  have hcast : (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  rw [sub_eq_add_neg, Real.exp_add, hcast, Real.exp_nat_mul, Real.exp_log hθ]
  ring_nf

/-- Global likelihood inequality (`lem:theta`): `branchingRateMLE n L` globally maximizes
`θ ^ (n - 2) * exp (-θ * L)` for `3 ≤ n`, `0 < L`, and `0 < θ`. -/
theorem branchingLikelihood_le_branchingRateMLE {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) :
    θ ^ (n - 2) * Real.exp (-θ * L) ≤
      (branchingRateMLE n L) ^ (n - 2) * Real.exp (-(branchingRateMLE n L) * L) := by
  rw [← exp_branchingLogLikelihood hn L hθ,
    ← exp_branchingLogLikelihood hn L (branchingRateMLE_pos hn hL)]
  exact Real.exp_le_exp.mpr (branchingLogLikelihood_le_branchingRateMLE hn hL hθ)

/-- Strict likelihood inequality when `θ ≠ branchingRateMLE n L`. -/
theorem branchingLikelihood_lt_branchingRateMLE {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) (hne : θ ≠ branchingRateMLE n L) :
    θ ^ (n - 2) * Real.exp (-θ * L) <
      (branchingRateMLE n L) ^ (n - 2) * Real.exp (-(branchingRateMLE n L) * L) := by
  rw [← exp_branchingLogLikelihood hn L hθ,
    ← exp_branchingLogLikelihood hn L (branchingRateMLE_pos hn hL)]
  exact Real.exp_lt_exp.mpr (branchingLogLikelihood_lt_branchingRateMLE hn hL hθ hne)

/-- Unique global maximizer characterization for the Markovian branching likelihood
(`lem:theta`). -/
theorem branchingLikelihood_eq_branchingRateMLE_iff {n : ℕ} (hn : 3 ≤ n) {L θ : ℝ}
    (hL : 0 < L) (hθ : 0 < θ) :
    θ ^ (n - 2) * Real.exp (-θ * L) =
        (branchingRateMLE n L) ^ (n - 2) * Real.exp (-(branchingRateMLE n L) * L) ↔
      θ = branchingRateMLE n L := by
  rw [← exp_branchingLogLikelihood hn L hθ,
    ← exp_branchingLogLikelihood hn L (branchingRateMLE_pos hn hL), Real.exp_eq_exp]
  exact branchingLogLikelihood_eq_branchingRateMLE_iff hn hL hθ

/-- Derivative of the branching-process log-likelihood `(n - 2) log θ - L θ` for `θ ≠ 0`. -/
theorem hasDerivAt_branchingLogLikelihood (n : ℕ) (L : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    HasDerivAt (fun t ↦ ((n : ℝ) - 2) * Real.log t - L * t) (((n : ℝ) - 2) / θ - L) θ := by
  have h1 := (Real.hasDerivAt_log hθ).const_mul ((n : ℝ) - 2)
  have h2 := (hasDerivAt_id θ).const_mul L
  refine (h1.sub h2).congr_deriv ?_
  simp [div_eq_mul_inv]

/-- First-order criticality at `branchingRateMLE n L`: the derivative of `(n - 2) log θ - L θ`
vanishes at `θ = (n - 2) / L` (`lem:theta`). -/
theorem hasDerivAt_branchingLogLikelihood_branchingRateMLE {n : ℕ} (hn : 3 ≤ n) {L : ℝ}
    (hL : 0 < L) :
    HasDerivAt (fun θ ↦ ((n : ℝ) - 2) * Real.log θ - L * θ) 0 (branchingRateMLE n L) := by
  have hθhat := branchingRateMLE_pos hn hL
  refine (hasDerivAt_branchingLogLikelihood n L hθhat.ne').congr_deriv ?_
  have hn2 : (n : ℝ) - 2 ≠ 0 := by
    have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
    linarith
  rw [branchingRateMLE_apply]; field_simp [hL.ne', hn2]; ring

end LemmaTheta

end Papers.arxiv_2502_04067
