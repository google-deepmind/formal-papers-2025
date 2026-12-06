module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Murray Cutforth, Tiffany Fan, Tony Zahtila,
   Alireza Doostan, Eric Darve, "Bi-fidelity Interpolative Decomposition for Multimodal Data",
   arXiv:2509.12243 (v1), https://arxiv.org/abs/2509.12243. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.CondVar
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2509_12243.MixtureTransferAndMismatch

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Unique
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Stochastic Mixture Distributions, Basis Mismatch Bounds, and Nested Binomial Estimators

This module re-exports the conditional mixture distribution, mode-matched transfer, and basis
mismatch probability theory from `Papers.«arxiv-2509.12243».MixtureTransferAndMismatch`, and
formalizes under standard Lean axioms Section 3.5 (Proposition 2 and Eq. (26)) of
`arXiv:2509.12243v1` (`sections/3-method.tex`, lines 253–288):

- Clamped empirical ratios `natRatioUnitInterval`, stage-two binomial transition kernel
  `nestedBinomialKernel`, and joint two-stage nested binomial measure `nestedBinomialMeasure`.
- Stage-one empirical low-fidelity proportion `nestedLowFidelityProp` and stage-two estimator
  `nestedMixtureEstimator`.
- Faithful stage-one conditional expectation (`condExp_nestedMixtureEstimator_ae_eq`) and
  conditional variance (`condVar_nestedMixtureEstimator_ae_eq`) with respect to
  `MeasurableSpace.comap Prod.fst inferInstance`.
- Unbiasedness via the tower property (`integral_nestedMixtureEstimator` and
  `integral_of_hasLaw_nestedBinomial`), law of total variance decomposition via `condVar` and
  `condExp` (`variance_nestedMixtureEstimator_eq_add_condVar_condExp` and
  `variance_nestedMixtureEstimator_eq_add_condVar`), closed-form variance formula
  $\pi (1 - \pi) \frac{N_S + S - 1}{N_S S}$ (`variance_nestedMixtureEstimator` and
  `variance_of_hasLaw_nestedBinomial`), joint asymptotic convergence
  (`tendsto_variance_nestedMixtureEstimator_zero`), and equal-sample $1 / S$ scaling
  (`variance_nestedMixtureEstimator_same`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12243

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Function NNReal ProbabilityTheory unitInterval

/-! ### Nested Binomial Mixture Probability Estimator -/

/-- Clamped empirical proportion $\min(\max(k / N_S, 0), 1) \in [0, 1]$ associated with count
$k \in \mathbb{N}$ out of $N_S \in \mathbb{N}$ trials. -/
@[expose, nolint defsWithUnderscore]
noncomputable def natRatioUnitInterval (N_S k : ℕ) : unitInterval :=
  ⟨min (max ((k : ℝ) / (N_S : ℝ)) 0) 1,
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩

/-- Definitional expansion of `natRatioUnitInterval`. -/
theorem natRatioUnitInterval_def (N_S k : ℕ) :
    natRatioUnitInterval N_S k =
      ⟨min (max ((k : ℝ) / (N_S : ℝ)) 0) 1,
        ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ := rfl

/-- Real coercion of `natRatioUnitInterval`. -/
theorem coe_natRatioUnitInterval (N_S k : ℕ) :
    (natRatioUnitInterval N_S k : ℝ) = min (max ((k : ℝ) / (N_S : ℝ)) 0) 1 := rfl

/-- When $1 \le N_S$ and $k \le N_S$, `natRatioUnitInterval N_S k` coerces to $k / N_S$. -/
@[simp, grind =]
theorem coe_natRatioUnitInterval_of_le {N_S k : ℕ} (hNS : 1 ≤ N_S) (hk : k ≤ N_S) :
    (natRatioUnitInterval N_S k : ℝ) = (k : ℝ) / (N_S : ℝ) := by
  rw [coe_natRatioUnitInterval, max_eq_left (by positivity), min_eq_left]
  have hNSpos : (0 : ℝ) < (N_S : ℝ) := by exact_mod_cast (show 0 < N_S by omega)
  exact (div_le_one hNSpos).mpr (by exact_mod_cast hk)

/-- At count $k = 0$, `natRatioUnitInterval N_S 0` coerces to $0$. -/
@[simp, grind =]
theorem coe_natRatioUnitInterval_zero (N_S : ℕ) :
    (natRatioUnitInterval N_S 0 : ℝ) = 0 := by
  simp [coe_natRatioUnitInterval]

/-- When $N_S = 0$, `natRatioUnitInterval 0 k` coerces to $0$. -/
@[simp, grind =]
theorem coe_natRatioUnitInterval_zero_left (k : ℕ) :
    (natRatioUnitInterval 0 k : ℝ) = 0 := by
  simp [coe_natRatioUnitInterval]

/-- Discrete Markov transition kernel mapping stage-one count $k \in \mathbb{N}$ to the binomial
law $\mathrm{Bin}(S, \mathrm{natRatioUnitInterval}\,N_S\,k)$ on $\mathbb{N}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nestedBinomialKernel (N_S S : ℕ) : Kernel ℕ ℕ :=
  Kernel.ofFunOfCountable (fun k ↦ Bin(S, natRatioUnitInterval N_S k))

/-- Definitional expansion of `nestedBinomialKernel`. -/
theorem nestedBinomialKernel_def (N_S S : ℕ) :
    nestedBinomialKernel N_S S =
      Kernel.ofFunOfCountable (fun k ↦ Bin(S, natRatioUnitInterval N_S k)) := rfl

/-- Evaluation of `nestedBinomialKernel N_S S` at stage-one count $k \in \mathbb{N}$. -/
@[simp, grind =]
theorem nestedBinomialKernel_apply (N_S S k : ℕ) :
    nestedBinomialKernel N_S S k = Bin(S, natRatioUnitInterval N_S k) := rfl

/-- `nestedBinomialKernel N_S S` is a Markov kernel for all $N_S, S \in \mathbb{N}$. -/
instance isMarkovKernel_nestedBinomialKernel (N_S S : ℕ) :
    IsMarkovKernel (nestedBinomialKernel N_S S) :=
  ⟨fun k ↦ by rw [nestedBinomialKernel_apply]; infer_instance⟩

/-- Joint two-stage nested binomial probability measure on $\mathbb{N} \times \mathbb{N}$ obtained
by composing $\mathrm{Bin}(N_S, \pi)$ with `nestedBinomialKernel N_S S`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nestedBinomialMeasure (N_S S : ℕ) (π : unitInterval) :
    Measure (ℕ × ℕ) :=
  Bin(N_S, π).compProd (nestedBinomialKernel N_S S)

/-- Definitional expansion of `nestedBinomialMeasure`. -/
theorem nestedBinomialMeasure_def (N_S S : ℕ) (π : unitInterval) :
    nestedBinomialMeasure N_S S π = Bin(N_S, π).compProd (nestedBinomialKernel N_S S) := rfl

/-- `nestedBinomialMeasure N_S S π` is a probability measure on $\mathbb{N} \times \mathbb{N}$. -/
instance isProbabilityMeasure_nestedBinomialMeasure (N_S S : ℕ) (π : unitInterval) :
    IsProbabilityMeasure (nestedBinomialMeasure N_S S π) := by
  rw [nestedBinomialMeasure_def]; infer_instance

/-- The first coordinate projection under `nestedBinomialMeasure N_S S π` has law
$\mathrm{Bin}(N_S, \pi)$. -/
theorem hasLaw_fst_nestedBinomialMeasure (N_S S : ℕ) (π : unitInterval) :
    HasLaw Prod.fst Bin(N_S, π) (nestedBinomialMeasure N_S S π) :=
  ⟨measurable_fst.aemeasurable, Measure.fst_compProd _ _⟩

/-- Every real-valued function on $\mathbb{N} \times \mathbb{N}$ is Bochner integrable with respect
to the finite-support law `nestedBinomialMeasure N_S S π`. -/
theorem integrable_nestedBinomialMeasure (N_S S : ℕ) (π : unitInterval) (f : ℕ × ℕ → ℝ) :
    Integrable f (nestedBinomialMeasure N_S S π) := by
  rw [nestedBinomialMeasure_def,
    Measure.integrable_compProd_iff Measurable.of_discrete.aestronglyMeasurable]
  refine ⟨Eventually.of_forall fun k ↦ ?_, integrable_binomial _⟩
  rw [nestedBinomialKernel_apply]
  exact integrable_binomial _

/-- Every real-valued function on $\mathbb{N} \times \mathbb{N}$ belongs to $L^2$ under
`nestedBinomialMeasure N_S S π`. -/
theorem memLp_two_nestedBinomialMeasure (N_S S : ℕ) (π : unitInterval) (f : ℕ × ℕ → ℝ) :
    MemLp f 2 (nestedBinomialMeasure N_S S π) :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).mpr
    (integrable_nestedBinomialMeasure N_S S π _)

/-- Stage-one empirical low-fidelity proportion $p_1(\omega_1, \omega_2) = \omega_1 / N_S$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nestedLowFidelityProp (N_S : ℕ) (ω : ℕ × ℕ) : ℝ :=
  (ω.1 : ℝ) / (N_S : ℝ)

/-- Definitional expansion of `nestedLowFidelityProp`. -/
theorem nestedLowFidelityProp_def (N_S : ℕ) :
    nestedLowFidelityProp N_S = fun ω : ℕ × ℕ ↦ (ω.1 : ℝ) / (N_S : ℝ) := rfl

/-- Pointwise evaluation of `nestedLowFidelityProp`. -/
@[simp, grind =]
theorem nestedLowFidelityProp_apply (N_S : ℕ) (ω : ℕ × ℕ) :
    nestedLowFidelityProp N_S ω = (ω.1 : ℝ) / (N_S : ℝ) := rfl

/-- Stage-two predicted high-fidelity mixture probability estimator
$\hat{\pi}(\omega_1, \omega_2) = \omega_2 / S$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nestedMixtureEstimator (S : ℕ) (ω : ℕ × ℕ) : ℝ :=
  (ω.2 : ℝ) / (S : ℝ)

/-- Definitional expansion of `nestedMixtureEstimator`. -/
theorem nestedMixtureEstimator_def (S : ℕ) :
    nestedMixtureEstimator S = fun ω : ℕ × ℕ ↦ (ω.2 : ℝ) / (S : ℝ) := rfl

/-- Pointwise evaluation of `nestedMixtureEstimator`. -/
@[simp, grind =]
theorem nestedMixtureEstimator_apply (S : ℕ) (ω : ℕ × ℕ) :
    nestedMixtureEstimator S ω = (ω.2 : ℝ) / (S : ℝ) := rfl

private theorem integral_cast_binomial (n : ℕ) (p : unitInterval) :
    (∫ k : ℕ, (k : ℝ) ∂Bin(n, p)) = (p : ℝ) * (n : ℝ) :=
  integral_of_hasLaw_binomial ⟨Measurable.of_discrete.aemeasurable, rfl⟩

private theorem integral_sq_cast_binomial (n : ℕ) (p : unitInterval) :
    (∫ k : ℕ, (k : ℝ) ^ 2 ∂Bin(n, p)) =
      (p : ℝ) * (1 - (p : ℝ)) * (n : ℝ) + ((p : ℝ) * (n : ℝ)) ^ 2 := by
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, n, p) Bin(n, p) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  rw [show (fun k : ℕ ↦ (k : ℝ) ^ 2) = (fun x : ℝ ↦ x ^ 2) ∘ (Nat.cast : ℕ → ℝ) from rfl,
    hcast.integral_comp (continuous_pow 2).aestronglyMeasurable]
  exact TauCeti.Probability.integral_sq_id_map_cast_binomial n p

private theorem condExp_eq_fst_of_kernel_integral {N_S S : ℕ} (π : unitInterval)
    {g : ℕ × ℕ → ℝ} {h : ℕ → ℝ}
    (hae : ∀ᵐ k ∂Bin(N_S, π), (∫ m : ℕ, g (k, m) ∂nestedBinomialKernel N_S S k) = h k) :
    (nestedBinomialMeasure N_S S π)[g | MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[
      nestedBinomialMeasure N_S S π] fun ω ↦ h ω.1 := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le
    (integrable_nestedBinomialMeasure N_S S π g)
    (fun s _ _ ↦ (integrable_nestedBinomialMeasure N_S S π _).integrableOn) ?_ ?_).symm
  · intro s hs _
    rcases hs with ⟨t, -, rfl⟩
    have hpre : (Prod.fst : ℕ × ℕ → ℕ) ⁻¹' t = t ×ˢ Set.univ := by ext ⟨a, b⟩; simp
    rw [hpre, nestedBinomialMeasure_def,
      Measure.setIntegral_compProd MeasurableSet.of_discrete MeasurableSet.univ
        (integrable_nestedBinomialMeasure N_S S π _).integrableOn,
      Measure.setIntegral_compProd MeasurableSet.of_discrete MeasurableSet.univ
        (integrable_nestedBinomialMeasure N_S S π _).integrableOn]
    simp only [setIntegral_univ]
    refine setIntegral_congr_ae MeasurableSet.of_discrete ?_
    filter_upwards [hae] with k hk _
    rw [integral_const, probReal_univ, one_smul, hk]
  · exact ((Measurable.of_discrete (f := h)).stronglyMeasurable.comp_measurable
      (comap_measurable Prod.fst)).aestronglyMeasurable

/-- Conditional expectation of `nestedMixtureEstimator S` given the stage-one sigma-algebra
`MeasurableSpace.comap Prod.fst inferInstance` equals the stage-one proportion
`nestedLowFidelityProp N_S` almost surely for $1 \le N_S$ and $1 \le S$. -/
theorem condExp_nestedMixtureEstimator_ae_eq {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    (nestedBinomialMeasure N_S S π)[nestedMixtureEstimator S |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[nestedBinomialMeasure N_S S π]
      nestedLowFidelityProp N_S := by
  have hNS0 : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine condExp_eq_fst_of_kernel_integral (h := fun k ↦ (k : ℝ) / (N_S : ℝ)) π ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(N_S, π)))] with k hk
  have hk' : k ≤ N_S := hk
  rw [nestedBinomialKernel_apply]
  simp only [nestedMixtureEstimator_apply]
  rw [integral_div, integral_cast_binomial, coe_natRatioUnitInterval_of_le hNS hk']
  field_simp

private theorem condExp_sq_nestedMixtureEstimator_ae_eq {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    (nestedBinomialMeasure N_S S π)[nestedMixtureEstimator S ^ 2 |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[nestedBinomialMeasure N_S S π]
      fun ω ↦ nestedLowFidelityProp N_S ω * (1 - nestedLowFidelityProp N_S ω) / (S : ℝ) +
        nestedLowFidelityProp N_S ω ^ 2 := by
  have hNS0 : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine condExp_eq_fst_of_kernel_integral (h := fun k ↦
    ((k : ℝ) / (N_S : ℝ)) * (1 - (k : ℝ) / (N_S : ℝ)) / (S : ℝ) + ((k : ℝ) / (N_S : ℝ)) ^ 2) π ?_
  filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := Bin(N_S, π)))] with k hk
  have hk' : k ≤ N_S := hk
  rw [nestedBinomialKernel_apply]
  simp only [Pi.pow_apply, nestedMixtureEstimator_apply]
  have hdiv : (fun m : ℕ ↦ ((m : ℝ) / (S : ℝ)) ^ 2) =
      fun m : ℕ ↦ (1 / (S : ℝ) ^ 2) * (m : ℝ) ^ 2 := by ext m; ring
  rw [hdiv, integral_const_mul, integral_sq_cast_binomial, coe_natRatioUnitInterval_of_le hNS hk']
  field_simp

/-- Conditional variance of `nestedMixtureEstimator S` given the stage-one sigma-algebra
`MeasurableSpace.comap Prod.fst inferInstance` equals $p_1 (1 - p_1) / S$ almost surely for
$1 \le N_S$ and $1 \le S$. -/
theorem condVar_nestedMixtureEstimator_ae_eq {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    Var[nestedMixtureEstimator S; nestedBinomialMeasure N_S S π |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[nestedBinomialMeasure N_S S π]
      fun ω ↦ nestedLowFidelityProp N_S ω * (1 - nestedLowFidelityProp N_S ω) / (S : ℝ) := by
  have hcv := condVar_ae_eq_condExp_sq_sub_sq_condExp measurable_fst.comap_le
    (memLp_two_nestedBinomialMeasure N_S S π (nestedMixtureEstimator S))
  have hce := condExp_nestedMixtureEstimator_ae_eq hNS hS π
  have hsq := condExp_sq_nestedMixtureEstimator_ae_eq hNS hS π
  filter_upwards [hcv, hce, hsq] with ω h1 h2 h3
  simp only [Pi.sub_apply, Pi.pow_apply] at h1 h2 h3
  rw [h1, h3, h2]
  ring

/-- Unbiasedness of `nestedLowFidelityProp N_S` for $1 \le N_S$. -/
theorem integral_nestedLowFidelityProp {N_S S : ℕ} (hNS : 1 ≤ N_S) (π : unitInterval) :
    (nestedBinomialMeasure N_S S π)[nestedLowFidelityProp N_S] = (π : ℝ) := by
  have hNS0 : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nestedBinomialMeasure_def,
    Measure.integral_compProd (integrable_nestedBinomialMeasure N_S S π _)]
  simp only [nestedLowFidelityProp_apply, nestedBinomialKernel_apply, integral_const, probReal_univ,
    one_smul]
  rw [integral_div, integral_cast_binomial]
  field_simp

/-- Unbiasedness of `nestedMixtureEstimator S` via the tower property
$\mathbb{E}[\hat{\pi}] = \mathbb{E}[\mathbb{E}[\hat{\pi} \mid p_1]] = \pi$ for
$1 \le N_S$ and $1 \le S$. -/
theorem integral_nestedMixtureEstimator {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    (nestedBinomialMeasure N_S S π)[nestedMixtureEstimator S] = (π : ℝ) := by
  rw [← integral_condExp measurable_fst.comap_le,
    integral_congr_ae (condExp_nestedMixtureEstimator_ae_eq hNS hS π),
    integral_nestedLowFidelityProp hNS π]

/-- Unbiasedness of the stage-two empirical mixture estimator for any random pair $Z$ with joint
law `nestedBinomialMeasure N_S S π` ($1 \le N_S$, $1 \le S$). -/
theorem integral_of_hasLaw_nestedBinomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S) {π : unitInterval} {Z : Ω → ℕ × ℕ}
    (hZ : HasLaw Z (nestedBinomialMeasure N_S S π) P) :
    P[fun ω ↦ ((Z ω).2 : ℝ) / (S : ℝ)] = (π : ℝ) := by
  change P[nestedMixtureEstimator S ∘ Z] = (π : ℝ)
  rw [hZ.integral_comp Measurable.of_discrete.aestronglyMeasurable]
  exact integral_nestedMixtureEstimator hNS hS π

/-- Expectation of the conditional stage-two binomial variance $p_1 (1 - p_1) / S$ under
`nestedBinomialMeasure N_S S π` for $1 \le N_S$ and $1 \le S$. -/
theorem integral_condVar_nestedMixtureEstimator {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    (nestedBinomialMeasure N_S S π)[fun ω ↦
        nestedLowFidelityProp N_S ω * (1 - nestedLowFidelityProp N_S ω) / (S : ℝ)] =
      (π : ℝ) * (1 - (π : ℝ)) * (((N_S : ℝ) - 1) / ((N_S : ℝ) * (S : ℝ))) := by
  have hNS0 : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nestedBinomialMeasure_def,
    Measure.integral_compProd (integrable_nestedBinomialMeasure N_S S π _)]
  simp only [nestedLowFidelityProp_apply, nestedBinomialKernel_apply, integral_const, probReal_univ,
    one_smul]
  have hlin : (fun k : ℕ ↦ ((k : ℝ) / (N_S : ℝ)) * (1 - (k : ℝ) / (N_S : ℝ)) / (S : ℝ)) =
      fun k : ℕ ↦ (1 / ((N_S : ℝ) * (S : ℝ))) * (k : ℝ) -
        (1 / ((N_S : ℝ) ^ 2 * (S : ℝ))) * (k : ℝ) ^ 2 := by
    ext k; field_simp
  rw [hlin, integral_sub ((integrable_binomial _).const_mul _)
    ((integrable_binomial _).const_mul _),
    integral_const_mul, integral_const_mul, integral_cast_binomial, integral_sq_cast_binomial]
  field_simp
  ring

/-- Variance of the stage-one empirical low-fidelity proportion `nestedLowFidelityProp N_S` under
`nestedBinomialMeasure N_S S π` for $1 \le N_S$. -/
theorem variance_nestedLowFidelityProp {N_S S : ℕ} (hNS : 1 ≤ N_S) (π : unitInterval) :
    variance (nestedLowFidelityProp N_S) (nestedBinomialMeasure N_S S π) =
      (π : ℝ) * (1 - (π : ℝ)) / (N_S : ℝ) := by
  have hNS0 : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast : HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, N_S, π) Bin(N_S, π) :=
    ⟨Measurable.of_discrete.aemeasurable, rfl⟩
  have hfst : HasLaw (fun ω : ℕ × ℕ ↦ (ω.1 : ℝ)) Bin(ℝ, N_S, π)
      (nestedBinomialMeasure N_S S π) :=
    hcast.comp (hasLaw_fst_nestedBinomialMeasure N_S S π)
  have hmul : nestedLowFidelityProp N_S = fun ω : ℕ × ℕ ↦ (1 / (N_S : ℝ)) * (ω.1 : ℝ) := by
    ext ω; simp [div_eq_inv_mul]
  rw [hmul, variance_const_mul, TauCeti.Probability.variance_of_hasLaw_binomial hfst]
  field_simp

/-- Law of total variance decomposition via `ProbabilityTheory.condVar` and `MeasureTheory.condExp`
with respect to the stage-one sigma-algebra `MeasurableSpace.comap Prod.fst inferInstance`:
$\mathrm{Var}(\hat{\pi}) = \mathbb{E}[\mathrm{Var}(\hat{\pi} \mid p_1)] +
\mathrm{Var}(\mathbb{E}[\hat{\pi} \mid p_1])$. -/
theorem variance_nestedMixtureEstimator_eq_add_condVar_condExp {N_S S : ℕ} (π : unitInterval) :
    variance (nestedMixtureEstimator S) (nestedBinomialMeasure N_S S π) =
      (nestedBinomialMeasure N_S S π)[Var[nestedMixtureEstimator S;
          nestedBinomialMeasure N_S S π | MeasurableSpace.comap Prod.fst inferInstance]] +
        variance ((nestedBinomialMeasure N_S S π)[nestedMixtureEstimator S |
          MeasurableSpace.comap Prod.fst inferInstance]) (nestedBinomialMeasure N_S S π) :=
  (ProbabilityTheory.integral_condVar_add_variance_condExp measurable_fst.comap_le
    (memLp_two_nestedBinomialMeasure N_S S π _)).symm

/-- Law of total variance decomposition for `nestedMixtureEstimator S`: its total variance equals
the expected conditional stage-two variance $\mathbb{E}[p_1 (1 - p_1) / S]$ plus the stage-one
variance $\mathrm{Var}(p_1)$. -/
theorem variance_nestedMixtureEstimator_eq_add_condVar {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    variance (nestedMixtureEstimator S) (nestedBinomialMeasure N_S S π) =
      (nestedBinomialMeasure N_S S π)[fun ω ↦
          nestedLowFidelityProp N_S ω * (1 - nestedLowFidelityProp N_S ω) / (S : ℝ)] +
        variance (nestedLowFidelityProp N_S) (nestedBinomialMeasure N_S S π) := by
  rw [variance_nestedMixtureEstimator_eq_add_condVar_condExp π,
    integral_congr_ae (condVar_nestedMixtureEstimator_ae_eq hNS hS π),
    variance_congr (condExp_nestedMixtureEstimator_ae_eq hNS hS π)]

/-- Closed-form variance of the nested binomial mixture estimator:
$\mathrm{Var}(\hat{\pi}) = \pi (1 - \pi) \frac{N_S + S - 1}{N_S S}$ for $1 \le N_S, S$. -/
theorem variance_nestedMixtureEstimator {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S)
    (π : unitInterval) :
    variance (nestedMixtureEstimator S) (nestedBinomialMeasure N_S S π) =
      (π : ℝ) * (1 - (π : ℝ)) * (((N_S : ℝ) + (S : ℝ) - 1) / ((N_S : ℝ) * (S : ℝ))) := by
  have hNS0 : (N_S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [variance_nestedMixtureEstimator_eq_add_condVar hNS hS π,
    integral_condVar_nestedMixtureEstimator hNS hS π,
    variance_nestedLowFidelityProp hNS π]
  field_simp
  ring

/-- Closed-form variance of the stage-two empirical mixture estimator for any random pair $Z$ with
joint law `nestedBinomialMeasure N_S S π` ($1 \le N_S$, $1 \le S$). -/
theorem variance_of_hasLaw_nestedBinomial {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N_S S : ℕ} (hNS : 1 ≤ N_S) (hS : 1 ≤ S) {π : unitInterval} {Z : Ω → ℕ × ℕ}
    (hZ : HasLaw Z (nestedBinomialMeasure N_S S π) P) :
    variance (fun ω ↦ ((Z ω).2 : ℝ) / (S : ℝ)) P =
      (π : ℝ) * (1 - (π : ℝ)) * (((N_S : ℝ) + (S : ℝ) - 1) / ((N_S : ℝ) * (S : ℝ))) := by
  have hmeas : AEMeasurable (nestedMixtureEstimator S) (nestedBinomialMeasure N_S S π) :=
    Measurable.of_discrete.aemeasurable
  have hcomp : AEMeasurable (nestedMixtureEstimator S ∘ Z) P :=
    (Measurable.of_discrete (f := nestedMixtureEstimator S)).comp_aemeasurable hZ.aemeasurable
  change variance (nestedMixtureEstimator S ∘ Z) P = _
  rw [← covariance_self hcomp, hZ.covariance_comp hmeas hmeas, covariance_self hmeas]
  exact variance_nestedMixtureEstimator hNS hS π

/-- As both sample counts $N_S \to \infty$ and $S \to \infty$, the variance of
`nestedMixtureEstimator S` under `nestedBinomialMeasure N_S S π` converges to $0$. -/
theorem tendsto_variance_nestedMixtureEstimator_zero (π : unitInterval) :
    Tendsto
      (fun p : ℕ × ℕ ↦ variance (nestedMixtureEstimator p.2) (nestedBinomialMeasure p.1 p.2 π))
      (atTop ×ˢ atTop) (nhds 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have h1 : Tendsto (fun p : ℕ × ℕ ↦ 1 / (p.1 : ℝ)) (atTop ×ˢ atTop) (nhds 0) :=
    hinv.comp tendsto_fst
  have h2 : Tendsto (fun p : ℕ × ℕ ↦ 1 / (p.2 : ℝ)) (atTop ×ˢ atTop) (nhds 0) :=
    hinv.comp tendsto_snd
  have hprod : Tendsto (fun p : ℕ × ℕ ↦ (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ)))
      (atTop ×ˢ atTop) (nhds 0) := by
    simpa using h1.mul h2
  have hclosed : Tendsto
      (fun p : ℕ × ℕ ↦ (π : ℝ) * (1 - (π : ℝ)) *
        (1 / (p.2 : ℝ) + 1 / (p.1 : ℝ) - (1 / (p.1 : ℝ)) * (1 / (p.2 : ℝ))))
      (atTop ×ˢ atTop) (nhds 0) := by
    simpa using tendsto_const_nhds.mul ((h2.add h1).sub hprod)
  refine hclosed.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hp1, hp2⟩
  have hp1_ne : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp2_ne : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [variance_nestedMixtureEstimator hp1 hp2 π]
  field_simp

/-- Equal-sample specialization ($N_S = S \ge 1$) of `variance_nestedMixtureEstimator`, together
with the $O(1 / S)$ upper bound $2 \pi (1 - \pi) / S$. -/
theorem variance_nestedMixtureEstimator_same {S : ℕ} (hS : 1 ≤ S) (π : unitInterval) :
    variance (nestedMixtureEstimator S) (nestedBinomialMeasure S S π) =
      (π : ℝ) * (1 - (π : ℝ)) * ((2 * (S : ℝ) - 1) / ((S : ℝ) ^ 2)) ∧
      variance (nestedMixtureEstimator S) (nestedBinomialMeasure S S π) ≤
        2 * (π : ℝ) * (1 - (π : ℝ)) / (S : ℝ) := by
  have hSpos : (0 : ℝ) < (S : ℝ) := by exact_mod_cast (show 0 < S by omega)
  have hS0 : (S : ℝ) ≠ 0 := hSpos.ne'
  have hexact : variance (nestedMixtureEstimator S) (nestedBinomialMeasure S S π) =
      (π : ℝ) * (1 - (π : ℝ)) * ((2 * (S : ℝ) - 1) / ((S : ℝ) ^ 2)) := by
    rw [variance_nestedMixtureEstimator hS hS π]
    congr 1; field_simp; ring
  refine ⟨hexact, ?_⟩
  rw [hexact]
  have hπ_nn : 0 ≤ (π : ℝ) * (1 - (π : ℝ)) := mul_nonneg π.2.1 (sub_nonneg.mpr π.2.2)
  have hfrac : (2 * (S : ℝ) - 1) / ((S : ℝ) ^ 2) ≤ 2 / (S : ℝ) := by
    calc
      (2 * (S : ℝ) - 1) / ((S : ℝ) ^ 2)
          ≤ (2 * (S : ℝ)) / ((S : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
      _ = 2 / (S : ℝ) := by field_simp
  calc
    (π : ℝ) * (1 - (π : ℝ)) * ((2 * (S : ℝ) - 1) / ((S : ℝ) ^ 2))
        ≤ (π : ℝ) * (1 - (π : ℝ)) * (2 / (S : ℝ)) :=
      mul_le_mul_of_nonneg_left hfrac hπ_nn
    _ = 2 * (π : ℝ) * (1 - (π : ℝ)) / (S : ℝ) := by ring

end Papers.arxiv_2509_12243
