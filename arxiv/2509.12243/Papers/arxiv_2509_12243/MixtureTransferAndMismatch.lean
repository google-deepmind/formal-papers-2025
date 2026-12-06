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

public import PaperLib.Probability.Kernel.Mixture
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Conditional Mixture Distributions, Mode-Matched Transfer, and Basis Mismatch Bounds

Formalization under standard Lean axioms of Sections 3.2 and 3.4 (Proposition 1) of
`arXiv:2509.12243v1` (`sections/3-method.tex` lines 57–91, 203–245): simplex weights, mixture
densities and measures, mode-matched high-fidelity recovery, bimodal mismatch counterexamples,
Proposition 1 bounds, asymptotic convergence (`tendsto_canonical_mixture_mismatch_prob_one`), and
non-vacuous witnesses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_12243

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Function NNReal Matrix ProbabilityTheory unitInterval

/-! ### Conditional Mixture Distributions and Mode-Matched Bi-Fidelity Transfer -/

/-- A weight vector $\pi : \mathrm{Fin}\,K \to \mathbb{R}$ lies in the standard simplex. -/
@[expose, nolint defsWithUnderscore]
def IsSimplexWeights {K : ℕ} (π : Fin K → ℝ) : Prop :=
  π ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))
/-- Definitional expansion of `IsSimplexWeights`. -/
theorem isSimplexWeights_def {K : ℕ} (π : Fin K → ℝ) : IsSimplexWeights π =
    (π ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))) := rfl
/-- Identification of `IsSimplexWeights` with `Convexity.StdSimplex ℝ (Fin K)`. -/
theorem isSimplexWeights_eq_stdSimplex (K : ℕ) : (IsSimplexWeights : (Fin K → ℝ) → Prop) =
    (· ∈ Set.range (fun t : Convexity.StdSimplex ℝ (Fin K) ↦ (t.weights : Fin K → ℝ))) := rfl
/-- Coordinatewise characterization of `IsSimplexWeights`. -/
@[simp, grind =] theorem isSimplexWeights_iff {K : ℕ} {π : Fin K → ℝ} :
    IsSimplexWeights π ↔ (∀ k, 0 ≤ π k) ∧ ∑ k, π k = 1 := by
  rw [isSimplexWeights_def, Convexity.StdSimplex.range_toFun_comp_weights]; simp
/-- Nonnegativity of simplex weights. -/
theorem IsSimplexWeights.nonneg {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) (k : Fin K) :
    0 ≤ π k := (isSimplexWeights_iff.mp hπ).1 k
/-- Unit sum of simplex weights. -/
theorem IsSimplexWeights.sum_eq_one {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    ∑ k, π k = 1 := (isSimplexWeights_iff.mp hπ).2
/-- A simplex weight vector has $0 < K$ modes. -/
theorem IsSimplexWeights.pos_modes {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) : 0 < K := by
  by_contra! hK; obtain rfl : K = 0 := Nat.le_zero.mp hK; simpa using hπ.sum_eq_one
/-- Every coordinate of a simplex weight vector is at most $1$. -/
theorem IsSimplexWeights.le_one {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) (k : Fin K) :
    π k ≤ 1 := hπ.sum_eq_one ▸ Finset.single_le_sum (fun j _ ↦ hπ.nonneg j) (Finset.mem_univ k)

/-- The uniform weight vector $k \mapsto 1 / K$ lies in the simplex for $0 < K$. -/
theorem isSimplexWeights_uniform {K : ℕ} (hK : 0 < K) :
    IsSimplexWeights (fun _ : Fin K ↦ 1 / (K : ℝ)) :=
  isSimplexWeights_iff.mpr ⟨fun _ ↦ by positivity, by simp [Nat.cast_ne_zero.mpr hK.ne']⟩

/-- The binary weight vector $(\pi, 1 - \pi)$ lies in the simplex for $\pi \in [0, 1]$. -/
theorem isSimplexWeights_binary (π : unitInterval) : IsSimplexWeights ![(π : ℝ), 1 - (π : ℝ)] := by
  refine isSimplexWeights_iff.mpr ⟨fun k ↦ ?_, by simp [Fin.sum_univ_two]⟩
  fin_cases k <;> [exact π.2.1; exact sub_nonneg.mpr π.2.2]

/-- Finite $K$-component mixture density $\sum_k \pi_k f_k(v)$, reusing
`ProbabilityTheory.mixtureDensity`. -/
@[nolint defsWithUnderscore]
abbrev mixtureDensity {K : ℕ} {E : Type*} (π : Fin K → ℝ) (f : Fin K → E → ℝ) (v : E) : ℝ :=
  ProbabilityTheory.mixtureDensity π f v
/-- Definitional expansion of `mixtureDensity`. -/
theorem mixtureDensity_def {K : ℕ} {E : Type*} (π : Fin K → ℝ) (f : Fin K → E → ℝ) :
    mixtureDensity π f = fun v ↦ ∑ k, π k * f k v := rfl
/-- Pointwise evaluation of `mixtureDensity` at $v \in E$. -/
theorem mixtureDensity_apply {K : ℕ} {E : Type*} (π : Fin K → ℝ) (f : Fin K → E → ℝ) (v : E) :
    mixtureDensity π f v = ∑ k, π k * f k v := rfl
/-- Nonnegative weights and densities yield a nonnegative mixture density. -/
theorem mixtureDensity_nonneg {K : ℕ} {E : Type*} {π : Fin K → ℝ} {f : Fin K → E → ℝ}
    (hπ : ∀ k, 0 ≤ π k) (hf : ∀ k v, 0 ≤ f k v) (v : E) : 0 ≤ mixtureDensity π f v :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (hπ k) (hf k v)
/-- A finite mixture of $\mu$-integrable component functions is $\mu$-integrable. -/
theorem integrable_mixtureDensity {K : ℕ} {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (π : Fin K → ℝ) {f : Fin K → E → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    Integrable (mixtureDensity π f) μ :=
  integrable_finsetSum Finset.univ fun k _ ↦ (hf k).const_mul (π k)

/-- Linearity of the Bochner integral of `mixtureDensity`. -/
theorem integral_mixtureDensity {K : ℕ} {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (π : Fin K → ℝ) {f : Fin K → E → ℝ} (hf : ∀ k, Integrable (f k) μ) :
    (∫ v, mixtureDensity π f v ∂μ) = ∑ k, π k * ∫ v, f k v ∂μ := by
  simp_rw [mixtureDensity_apply, integral_finsetSum Finset.univ fun k _ ↦ (hf k).const_mul (π k)]
  exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (π k) (f k)

/-- Unit-mass integrable components with simplex weights give a unit-mass integrable mixture. -/
theorem integral_mixtureDensity_eq_one {K : ℕ} {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {π : Fin K → ℝ} {f : Fin K → E → ℝ} (hπ : IsSimplexWeights π)
    (hf_int : ∀ k, Integrable (f k) μ) (hf_one : ∀ k, (∫ v, f k v ∂μ) = 1) :
    Integrable (mixtureDensity π f) μ ∧ (∫ v, mixtureDensity π f v ∂μ) = 1 :=
  ⟨integrable_mixtureDensity π hf_int,
    by rw [integral_mixtureDensity π hf_int]; simp [hf_one, hπ.sum_eq_one]⟩

/-- Measure on $E$ with density `mixtureDensity π f` relative to $\mu$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def mixtureMeasure {K : ℕ} {E : Type*} [MeasurableSpace E]
    (μ : Measure E) (π : Fin K → ℝ) (f : Fin K → E → ℝ) : Measure E :=
  μ.withDensity fun v ↦ ENNReal.ofReal (mixtureDensity π f v)
/-- Definitional expansion of `mixtureMeasure`. -/
theorem mixtureMeasure_def {K : ℕ} {E : Type*} [MeasurableSpace E] (μ : Measure E)
    (π : Fin K → ℝ) (f : Fin K → E → ℝ) :
    mixtureMeasure μ π f = μ.withDensity fun v ↦ ENNReal.ofReal (mixtureDensity π f v) := rfl

/-- `mixtureMeasure μ π f` is a probability measure for simplex weights and unit-mass modes. -/
theorem isProbabilityMeasure_mixtureMeasure {K : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {π : Fin K → ℝ} {f : Fin K → E → ℝ} (hπ : IsSimplexWeights π)
    (hf_nn : ∀ k v, 0 ≤ f k v) (hf_int : ∀ k, Integrable (f k) μ)
    (hf_one : ∀ k, (∫ v, f k v ∂μ) = 1) : IsProbabilityMeasure (mixtureMeasure μ π f) := by
  refine ⟨?_⟩; rw [mixtureMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  obtain ⟨hint, hone⟩ := integral_mixtureDensity_eq_one hπ hf_int hf_one
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun v ↦ mixtureDensity_nonneg hπ.nonneg hf_nn v), hone,
      ENNReal.ofReal_one]

/-- When a measurable cluster map separates component supports, cluster $k$ has prob. $\pi_k$. -/
theorem mixtureMeasure_preimage_cluster_eq {K : ℕ} {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {π : Fin K → ℝ} {f : Fin K → E → ℝ} {cluster : E → Fin K}
    (hcluster : Measurable cluster) (hsupp : ∀ j v, cluster v ≠ j → f j v = 0) {k : Fin K}
    (hπk : 0 ≤ π k) (hf_nn : ∀ v, 0 ≤ f k v) (hf_int : Integrable (f k) μ)
    (hf_one : (∫ v, f k v ∂μ) = 1) : (mixtureMeasure μ π f).real (cluster ⁻¹' {k}) = π k := by
  have hs : MeasurableSet (cluster ⁻¹' {k}) := hcluster (.singleton k)
  rw [measureReal_def, mixtureMeasure_def, withDensity_apply _ hs, ← lintegral_indicator hs]
  have hind : (cluster ⁻¹' {k}).indicator (fun v ↦ ENNReal.ofReal (mixtureDensity π f v)) =
      fun v ↦ ENNReal.ofReal (π k * f k v) := by
    ext v; by_cases hv : v ∈ cluster ⁻¹' {k}
    · rw [Set.indicator_of_mem hv, mixtureDensity_apply, Finset.sum_eq_single k
        (fun j _ hjk ↦ by rw [hsupp j v (hv ▸ hjk.symm), mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    · rw [Set.indicator_of_notMem hv, hsupp k v hv, mul_zero, ENNReal.ofReal_zero]
  rw [hind, ← ofReal_integral_eq_lintegral_ofReal (hf_int.const_mul (π k))
    (Eventually.of_forall fun v ↦ mul_nonneg hπk (hf_nn v)), integral_const_mul, hf_one, mul_one,
    ENNReal.toReal_ofReal hπk]

/-- Parametric conditional mixture density $f(v \mid \xi) = \sum_k \pi_k(\xi) f_k(v; \xi)$. -/
@[expose, nolint defsWithUnderscore]
def condMixtureDensity {K : ℕ} {Ξ E : Type*} (π : Ξ → Fin K → ℝ)
    (f : Fin K → Ξ → E → ℝ) (ξ : Ξ) (v : E) : ℝ := mixtureDensity (π ξ) (fun k ↦ f k ξ) v
/-- Definitional expansion of `condMixtureDensity`. -/
theorem condMixtureDensity_def {K : ℕ} {Ξ E : Type*} (π : Ξ → Fin K → ℝ) (f : Fin K → Ξ → E → ℝ)
    (ξ : Ξ) : condMixtureDensity π f ξ = mixtureDensity (π ξ) (fun k ↦ f k ξ) := rfl
/-- Pointwise evaluation of `condMixtureDensity` at parameter $\xi$ and state $v$. -/
@[simp, grind =] theorem condMixtureDensity_apply {K : ℕ} {Ξ E : Type*} (π : Ξ → Fin K → ℝ)
    (f : Fin K → Ξ → E → ℝ) (ξ : Ξ) (v : E) :
    condMixtureDensity π f ξ v = ∑ k, π ξ k * f k ξ v := rfl
/-- Nonnegativity of `condMixtureDensity` at fixed parameter $\xi$. -/
theorem condMixtureDensity_nonneg {K : ℕ} {Ξ E : Type*} {π : Ξ → Fin K → ℝ}
    {f : Fin K → Ξ → E → ℝ} {ξ : Ξ} (hπ : ∀ k, 0 ≤ π ξ k) (hf : ∀ k v, 0 ≤ f k ξ v) (v : E) :
    0 ≤ condMixtureDensity π f ξ v := mixtureDensity_nonneg hπ hf v
/-- Unit-mass integrable modes at $\xi$ give unit-mass integrable `condMixtureDensity`. -/
theorem integral_condMixtureDensity_eq_one {K : ℕ} {Ξ E : Type*} [MeasurableSpace E]
    {μ : Measure E} {π : Ξ → Fin K → ℝ} {f : Fin K → Ξ → E → ℝ} {ξ : Ξ}
    (hπ : IsSimplexWeights (π ξ)) (hf_int : ∀ k, Integrable (f k ξ) μ)
    (hf_one : ∀ k, (∫ v, f k ξ v ∂μ) = 1) :
    Integrable (condMixtureDensity π f ξ) μ ∧ (∫ v, condMixtureDensity π f ξ v ∂μ) = 1 :=
  integral_mixtureDensity_eq_one hπ hf_int hf_one

/-- Parametric conditional mixture measure on $E$ with density `condMixtureDensity π f ξ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def condMixtureMeasure {K : ℕ} {Ξ E : Type*} [MeasurableSpace E]
    (μ : Measure E) (π : Ξ → Fin K → ℝ) (f : Fin K → Ξ → E → ℝ) (ξ : Ξ) : Measure E :=
  mixtureMeasure μ (π ξ) (fun k ↦ f k ξ)
/-- Definitional expansion of `condMixtureMeasure`. -/
theorem condMixtureMeasure_def {K : ℕ} {Ξ E : Type*} [MeasurableSpace E] (μ : Measure E)
    (π : Ξ → Fin K → ℝ) (f : Fin K → Ξ → E → ℝ) (ξ : Ξ) :
    condMixtureMeasure μ π f ξ = mixtureMeasure μ (π ξ) (fun k ↦ f k ξ) := rfl
/-- `condMixtureMeasure μ π f ξ` is a probability measure for simplex weights and unit-mass
modes. -/
theorem isProbabilityMeasure_condMixtureMeasure {K : ℕ} {Ξ E : Type*} [MeasurableSpace E]
    {μ : Measure E} {π : Ξ → Fin K → ℝ} {f : Fin K → Ξ → E → ℝ} {ξ : Ξ}
    (hπ : IsSimplexWeights (π ξ)) (hf_nn : ∀ k v, 0 ≤ f k ξ v)
    (hf_int : ∀ k, Integrable (f k ξ) μ) (hf_one : ∀ k, (∫ v, f k ξ v ∂μ) = 1) :
    IsProbabilityMeasure (condMixtureMeasure μ π f ξ) :=
  isProbabilityMeasure_mixtureMeasure hπ hf_nn hf_int hf_one

/-- Rank-$r$ interpolative combination $\sum_{l=0}^{r-1} c_l b_l \in \mathbb{R}^M$. -/
@[expose, nolint defsWithUnderscore]
def stochasticInterpApprox {r M : ℕ} (basis : Fin r → Fin M → ℝ) (c : Fin r → ℝ) :
    Fin M → ℝ := ∑ l, c l • basis l
/-- Definitional expansion of `stochasticInterpApprox`. -/
theorem stochasticInterpApprox_def {r M : ℕ} (basis : Fin r → Fin M → ℝ) (c : Fin r → ℝ) :
    stochasticInterpApprox basis c = ∑ l, c l • basis l := rfl
/-- Coordinatewise evaluation of `stochasticInterpApprox`. -/
@[simp, grind =] theorem stochasticInterpApprox_apply {r M : ℕ} (basis : Fin r → Fin M → ℝ)
    (c : Fin r → ℝ) (m : Fin M) : stochasticInterpApprox basis c m = ∑ l, c l * basis l m := by
  simp [stochasticInterpApprox_def]

/-- Matrix-vector multiplication commutes with `stochasticInterpApprox`. -/
theorem mulVec_stochasticInterpApprox {r M_L M_H : ℕ} (T : Matrix (Fin M_L) (Fin M_H) ℝ)
    (basis : Fin r → Fin M_H → ℝ) (c : Fin r → ℝ) :
    T *ᵥ stochasticInterpApprox basis c = stochasticInterpApprox (fun l ↦ T *ᵥ basis l) c := by
  ext i; simp only [Matrix.mulVec, dotProduct, stochasticInterpApprox_apply, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matching basis cluster labels preserves `stochasticInterpApprox` for cluster-factored
fields. -/
theorem stochasticInterpApprox_eq_of_mode_match {Ξ Ω : Type*} {r K M : ℕ}
    (v : Ξ → Ω → Fin M → ℝ) (χ : Ω → Fin K) (ξBasis : Fin r → Ξ) (ωL ωH : Fin r → Ω)
    (c : Fin r → ℝ) (hmode : ∀ l ω₁ ω₂, χ ω₁ = χ ω₂ → v (ξBasis l) ω₁ = v (ξBasis l) ω₂)
    (hmatch : ∀ l : Fin r, χ (ωL l) = χ (ωH l)) :
    stochasticInterpApprox (fun l ↦ v (ξBasis l) (ωH l)) c =
      stochasticInterpApprox (fun l ↦ v (ξBasis l) (ωL l)) c := by
  simp_rw [stochasticInterpApprox_def]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [hmode l (ωH l) (ωL l) (hmatch l).symm]

/-- Assumption 3: exact high-fidelity interpolation at low-fidelity basis labels plus matched
cluster memberships $\chi(\omega_l^L) = \chi(\omega_l^H)$ yields exact high-fidelity recovery. -/
theorem modeMatched_highFidelity_eq_of_branch_interp {Ξ Ω : Type*} {r K M_H : ℕ}
    (uH : Fin K → Ξ → Fin M_H → ℝ) (χ : Ω → Fin K) (ξBasis : Fin r → Ξ) (ωL ωH : Fin r → Ω)
    (ξ : Ξ) (ω : Ω) (c : Fin r → ℝ)
    (hcH : uH (χ ω) ξ = stochasticInterpApprox (fun l ↦ uH (χ (ωL l)) (ξBasis l)) c)
    (hmatch : ∀ l : Fin r, χ (ωL l) = χ (ωH l)) :
    stochasticInterpApprox (fun l ↦ uH (χ (ωH l)) (ξBasis l)) c = uH (χ ω) ξ := by
  rw [hcH]; exact stochasticInterpApprox_eq_of_mode_match (fun x o ↦ uH (χ o) x) χ ξBasis ωL ωH c
    (fun _ _ _ h ↦ by rw [h]) hmatch

/-- Linear-operator mode transfer: when $u_H(k, x) = A u_L(k, x)$, exact low-fidelity
interpolation and basis mode matching yield exact high-fidelity recovery. -/
theorem modeMatched_highFidelity_eq_of_linear_map {Ξ Ω : Type*} {r K M_L M_H : ℕ}
    (A : Matrix (Fin M_H) (Fin M_L) ℝ) (uL : Fin K → Ξ → Fin M_L → ℝ)
    (uH : Fin K → Ξ → Fin M_H → ℝ) (χ : Ω → Fin K) (ξBasis : Fin r → Ξ) (ωL ωH : Fin r → Ω)
    (ξ : Ξ) (ω : Ω) (c : Fin r → ℝ) (hA : ∀ k x, uH k x = A *ᵥ uL k x)
    (hcL : uL (χ ω) ξ = stochasticInterpApprox (fun l ↦ uL (χ (ωL l)) (ξBasis l)) c)
    (hmatch : ∀ l : Fin r, χ (ωL l) = χ (ωH l)) :
    stochasticInterpApprox (fun l ↦ uH (χ (ωH l)) (ξBasis l)) c = uH (χ ω) ξ := by
  refine modeMatched_highFidelity_eq_of_branch_interp uH χ ξBasis ωL ωH ξ ω c ?_ hmatch
  rw [hA, hcL, mulVec_stochasticInterpApprox]; simp_rw [← hA]

/-- Injective linear-operator transfer: when $v_L = T v_H$ for injective `T.mulVec`, low-fidelity
interpolation and mode matching yield exact high-fidelity recovery. -/
theorem modeMatched_highFidelity_eq_of_injective_mulVec {Ξ Ω : Type*} {r K M_L M_H : ℕ}
    (T : Matrix (Fin M_L) (Fin M_H) ℝ) (vL : Ξ → Ω → Fin M_L → ℝ) (vH : Ξ → Ω → Fin M_H → ℝ)
    (χ : Ω → Fin K) (ξBasis : Fin r → Ξ) (ωL ωH : Fin r → Ω) (ξ : Ξ) (ω : Ω) (c : Fin r → ℝ)
    (hT : Function.Injective T.mulVec) (hvL : ∀ x o, vL x o = T *ᵥ vH x o)
    (hmode : ∀ l ω₁ ω₂, χ ω₁ = χ ω₂ → vH (ξBasis l) ω₁ = vH (ξBasis l) ω₂)
    (hcL : vL ξ ω = stochasticInterpApprox (fun l ↦ vL (ξBasis l) (ωL l)) c)
    (hmatch : ∀ l : Fin r, χ (ωL l) = χ (ωH l)) :
    stochasticInterpApprox (fun l ↦ vH (ξBasis l) (ωH l)) c = vH ξ ω := by
  apply hT; rw [mulVec_stochasticInterpApprox]
  have hswap : (fun l ↦ T *ᵥ vH (ξBasis l) (ωH l)) = fun l ↦ vL (ξBasis l) (ωL l) := by
    ext l m; rw [hvL, hmode l (ωH l) (ωL l) (hmatch l).symm]
  rw [hswap, ← hcL, hvL]

/-- Bimodal quadratic QoI: $(x_m - \xi)^2$ in mode $0$ and $(x_m + \xi)^2$ in mode $1$. -/
@[expose, nolint defsWithUnderscore]
def bimodalQuadraticQoI {M : ℕ} (x : Fin M → ℝ) (ξ : ℝ) (ω : Fin 2) : Fin M → ℝ :=
  fun m ↦ if ω = 0 then (x m - ξ) ^ 2 else (x m + ξ) ^ 2
/-- Definitional expansion of `bimodalQuadraticQoI`. -/
theorem bimodalQuadraticQoI_def {M : ℕ} (x : Fin M → ℝ) (ξ : ℝ) (ω : Fin 2) :
    bimodalQuadraticQoI x ξ ω = fun m ↦ if ω = 0 then (x m - ξ) ^ 2 else (x m + ξ) ^ 2 := rfl
/-- Coordinatewise evaluation of `bimodalQuadraticQoI`. -/
@[simp, grind =] theorem bimodalQuadraticQoI_apply {M : ℕ} (x : Fin M → ℝ) (ξ : ℝ) (ω : Fin 2)
    (m : Fin M) :
    bimodalQuadraticQoI x ξ ω m = if ω = 0 then (x m - ξ) ^ 2 else (x m + ξ) ^ 2 := rfl

/-- Mismatched rank-$1$ transfer fails on `bimodalQuadraticQoI` when $x_m \neq 0$, $\xi \neq 0$,
and $c_0 \neq 0$. -/
theorem bimodal_mismatch_transfer_ne {M : ℕ} (x : Fin M → ℝ) {m : Fin M} (hx : x m ≠ 0)
    {ξ : ℝ} (hξ : ξ ≠ 0) {ωL ωH : Fin 1 → Fin 2} (hmismatch : ωL 0 ≠ ωH 0)
    {c : Fin 1 → ℝ} (hc : c 0 ≠ 0) :
    stochasticInterpApprox (fun l ↦ bimodalQuadraticQoI x ξ (ωH l)) c ≠
      stochasticInterpApprox (fun l ↦ bimodalQuadraticQoI x ξ (ωL l)) c := by
  intro heq; have hm := congr_fun heq m
  simp only [stochasticInterpApprox_apply, Fin.sum_univ_one] at hm
  have hbranch := mul_left_cancel₀ hc hm
  have hdiff : (x m - ξ) ^ 2 ≠ (x m + ξ) ^ 2 := fun hsq ↦ by
    have h4 : (x m + ξ) ^ 2 - (x m - ξ) ^ 2 = 4 * x m * ξ := by ring
    rcases mul_eq_zero.mp (by linarith : x m * ξ = 0) with h | h <;> [exact hx h; exact hξ h]
  generalize ωL 0 = a, ωH 0 = b at hmismatch hbranch
  fin_cases a <;> fin_cases b <;> simp only [bimodalQuadraticQoI_apply] at hbranch
  exacts [hmismatch rfl, hdiff hbranch.symm, hdiff hbranch, hmismatch rfl]

/-- Explicit $K = 2$, $r = 1$ witness where matched modes recover $v_H$ and mismatched fail. -/
theorem exists_bimodal_transfer_failure_of_mismatch :
    ∃ (T : Matrix (Fin 1) (Fin 1) ℝ) (vL vH : ℝ → Fin 2 → Fin 1 → ℝ) (ξBasis : Fin 1 → ℝ)
      (ωL ωH_match ωH_mis : Fin 1 → Fin 2) (ξ : ℝ) (ω : Fin 2) (c : Fin 1 → ℝ),
      Function.Injective T.mulVec ∧ (∀ x o, vL x o = T *ᵥ vH x o) ∧
      vL ξ ω = stochasticInterpApprox (fun l ↦ vL (ξBasis l) (ωL l)) c ∧
      (∀ l, ωL l = ωH_match l) ∧
      stochasticInterpApprox (fun l ↦ vH (ξBasis l) (ωH_match l)) c = vH ξ ω ∧
      ωL 0 ≠ ωH_mis 0 ∧ stochasticInterpApprox (fun l ↦ vH (ξBasis l) (ωH_mis l)) c ≠ vH ξ ω :=
  ⟨1, bimodalQuadraticQoI (fun _ ↦ 1), bimodalQuadraticQoI (fun _ ↦ 1), fun _ ↦ (1 / 2 : ℝ),
    fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 1, (1 / 2 : ℝ), 0, fun _ ↦ 1,
    fun _ _ h ↦ by simpa using h, fun _ _ ↦ by simp, by ext m; fin_cases m; simp, fun _ ↦ rfl,
    by ext m; fin_cases m; simp, by decide, fun hbad ↦ by
      have hm := congr_fun hbad 0
      simp only [stochasticInterpApprox_apply, Fin.sum_univ_one, bimodalQuadraticQoI_apply] at hm
      norm_num at hm⟩

/-! ### Basis Mismatch Probability Bounds and Asymptotic Failure -/

/-- Minimum mixture weight $\min_k \pi_k$ for $0 < K$. -/
@[expose, nolint defsWithUnderscore]
def minMixtureWeight {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) π
/-- Maximum mixture weight $\max_k \pi_k$ for $0 < K$. -/
@[expose, nolint defsWithUnderscore]
def maxMixtureWeight {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) π
/-- Definitional expansion of `minMixtureWeight`. -/
theorem minMixtureWeight_def {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) : minMixtureWeight π hK =
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) π := rfl
/-- Definitional expansion of `maxMixtureWeight`. -/
theorem maxMixtureWeight_def {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) : maxMixtureWeight π hK =
    Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hK)) π := rfl
/-- Lower bound `minMixtureWeight π hK ≤ π k`. -/
theorem minMixtureWeight_le {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) (k : Fin K) :
    minMixtureWeight π hK ≤ π k := Finset.inf'_le _ (Finset.mem_univ k)
/-- Upper bound `π k ≤ maxMixtureWeight π hK`. -/
theorem le_maxMixtureWeight {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) (k : Fin K) :
    π k ≤ maxMixtureWeight π hK := Finset.le_sup' _ (Finset.mem_univ k)
/-- `minMixtureWeight π hK ≤ maxMixtureWeight π hK`. -/
theorem minMixtureWeight_le_maxMixtureWeight {K : ℕ} (π : Fin K → ℝ) (hK : 0 < K) :
    minMixtureWeight π hK ≤ maxMixtureWeight π hK :=
  let ⟨k⟩ := Fin.pos_iff_nonempty.mp hK
  (minMixtureWeight_le π hK k).trans (le_maxMixtureWeight π hK k)
/-- Nonnegativity of `minMixtureWeight` on the simplex. -/
theorem minMixtureWeight_nonneg {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    0 ≤ minMixtureWeight π hπ.pos_modes := Finset.le_inf' _ _ fun k _ ↦ hπ.nonneg k
/-- Nonnegativity of `maxMixtureWeight` on the simplex. -/
theorem maxMixtureWeight_nonneg {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    0 ≤ maxMixtureWeight π hπ.pos_modes :=
  (minMixtureWeight_nonneg hπ).trans (minMixtureWeight_le_maxMixtureWeight π hπ.pos_modes)
/-- Upper bound `maxMixtureWeight π hπ.pos_modes ≤ 1` on the simplex. -/
theorem maxMixtureWeight_le_one {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    maxMixtureWeight π hπ.pos_modes ≤ 1 := Finset.sup'_le _ _ fun k _ ↦ hπ.le_one k
/-- Upper bound `minMixtureWeight π hπ.pos_modes ≤ 1` on the simplex. -/
theorem minMixtureWeight_le_one {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    minMixtureWeight π hπ.pos_modes ≤ 1 :=
  (minMixtureWeight_le_maxMixtureWeight π hπ.pos_modes).trans (maxMixtureWeight_le_one hπ)
/-- `maxMixtureWeight π hK < 1 ↔ ∀ k, π k < 1`. -/
@[simp, grind =] theorem maxMixtureWeight_lt_one_iff {K : ℕ} {π : Fin K → ℝ} (hK : 0 < K) :
    maxMixtureWeight π hK < 1 ↔ ∀ k, π k < 1 := by
  rw [maxMixtureWeight_def, Finset.sup'_lt_iff]; simp
/-- Minimum weight of the uniform mixture on $\mathrm{Fin}\,K$ equals $1 / K$. -/
theorem minMixtureWeight_uniform {K : ℕ} (hK : 0 < K) :
    minMixtureWeight (fun _ : Fin K ↦ 1 / (K : ℝ)) hK = 1 / (K : ℝ) := by
  simp [minMixtureWeight_def]
/-- Maximum weight of the uniform mixture on $\mathrm{Fin}\,K$ equals $1 / K$. -/
theorem maxMixtureWeight_uniform {K : ℕ} (hK : 0 < K) :
    maxMixtureWeight (fun _ : Fin K ↦ 1 / (K : ℝ)) hK = 1 / (K : ℝ) := by
  simp [maxMixtureWeight_def]

/-- Collision probability sandwich $\min_k \pi_k \le \sum_k \pi_k^2 \le \max_k \pi_k$. -/
theorem minMixtureWeight_le_sum_sq_and_le_maxMixtureWeight {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) : minMixtureWeight π hπ.pos_modes ≤ ∑ k : Fin K, (π k) ^ 2 ∧
      ∑ k : Fin K, (π k) ^ 2 ≤ maxMixtureWeight π hπ.pos_modes := by
  have hlo : minMixtureWeight π hπ.pos_modes * ∑ k, π k ≤ ∑ k, (π k) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
      simpa [sq] using mul_le_mul_of_nonneg_right (minMixtureWeight_le _ _ k) (hπ.nonneg k)
  have hhi : ∑ k, (π k) ^ 2 ≤ maxMixtureWeight π hπ.pos_modes * ∑ k, π k := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ ↦ by
      simpa [sq] using mul_le_mul_of_nonneg_right (le_maxMixtureWeight _ _ k) (hπ.nonneg k)
  rw [hπ.sum_eq_one, mul_one] at hlo hhi; exact ⟨hlo, hhi⟩

/-- Event where at least one basis index exhibits a cluster mismatch $\chi_L(i) \neq \chi_H(i)$. -/
@[expose, nolint defsWithUnderscore]
def basisMismatchEvent {Ω : Type*} {r K : ℕ} (χL χH : Fin r → Ω → Fin K) : Set Ω :=
  {ω | ∃ i : Fin r, χL i ω ≠ χH i ω}
/-- Definitional expansion of `basisMismatchEvent`. -/
theorem basisMismatchEvent_def {Ω : Type*} {r K : ℕ} (χL χH : Fin r → Ω → Fin K) :
    basisMismatchEvent χL χH = {ω | ∃ i : Fin r, χL i ω ≠ χH i ω} := rfl
/-- Membership characterization for `basisMismatchEvent`. -/
@[simp, grind =] theorem mem_basisMismatchEvent_iff {Ω : Type*} {r K : ℕ}
    {χL χH : Fin r → Ω → Fin K} {ω : Ω} :
    ω ∈ basisMismatchEvent χL χH ↔ ∃ i : Fin r, χL i ω ≠ χH i ω := Iff.rfl
/-- Complement of `basisMismatchEvent` as the intersection of coordinatewise mode matches. -/
theorem compl_basisMismatchEvent_eq_iInter {Ω : Type*} {r K : ℕ} (χL χH : Fin r → Ω → Fin K) :
    (basisMismatchEvent χL χH)ᶜ = ⋂ i : Fin r, {ω | χL i ω = χH i ω} := by ext ω; simp
/-- Measurability of `basisMismatchEvent` for measurable mode assignments. -/
theorem measurableSet_basisMismatchEvent {Ω : Type*} [MeasurableSpace Ω] {r K : ℕ}
    {χL χH : Fin r → Ω → Fin K} (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i)) :
    MeasurableSet (basisMismatchEvent χL χH) := by
  have heq : basisMismatchEvent χL χH =
      ⋃ i : Fin r, (fun ω ↦ (χL i ω, χH i ω)) ⁻¹' {p : Fin K × Fin K | p.1 ≠ p.2} := by
    ext ω; simp
  rw [heq]; exact MeasurableSet.iUnion fun i ↦ ((hχL i).prodMk (hχH i)) .of_discrete

private theorem single_mode_match_prob_eq_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K : ℕ} {X Y : Ω → Fin K} {π : Fin K → ℝ} (hX : Measurable X)
    (hY : Measurable Y) (hind : IndepFun X Y P) (hmX : ∀ k, P.real {ω | X ω = k} = π k)
    (hmY : ∀ k, P.real {ω | Y ω = k} = π k) :
    P.real {ω | X ω = Y ω} = ∑ k : Fin K, (π k) ^ 2 := by
  have hpart : {ω | X ω = Y ω} = ⋃ k : Fin K, (X ⁻¹' {k} ∩ Y ⁻¹' {k}) := by ext ω; simp [eq_comm]
  have hdisj : Pairwise (Disjoint on fun k : Fin K ↦ X ⁻¹' {k} ∩ Y ⁻¹' {k}) := fun _ _ hk ↦
    Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hk (h₁.1.symm.trans h₂.1)
  rw [hpart, measureReal_iUnion_fintype hdisj fun k ↦ (hX (.singleton k)).inter (hY (.singleton k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hinter := hind.measure_inter_preimage_eq_mul (s := {k}) (t := {k})
    (.singleton k) (.singleton k)
  rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  simpa [Set.preimage, sq] using congr_arg₂ (· * ·) (hmX k) (hmY k)

private theorem tuple_preimage_prob_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {r K : ℕ} {χ : Fin r → Ω → Fin K} {π : Fin K → ℝ} (hIndep : iIndepFun χ P)
    (hmarg : ∀ i k, P.real {ω | χ i ω = k} = π k) (u : Fin r → Fin K) :
    P.real ((fun ω i ↦ χ i ω) ⁻¹' {u}) = ∏ i : Fin r, π (u i) := by
  have heq : (fun ω i ↦ χ i ω) ⁻¹' {u} = ⋂ i : Fin r, {ω | χ i ω = u i} := by
    ext ω; simp [funext_iff]
  have hcm : ∀ i : Fin r,
      MeasurableSet[(inferInstance : MeasurableSpace (Fin K)).comap (χ i)] {ω | χ i ω = u i} :=
    fun i ↦ ⟨{u i}, .singleton (u i), rfl⟩
  rw [heq, measureReal_def, hIndep.meas_iInter hcm, ENNReal.toReal_prod]
  simp_rw [← measureReal_def, hmarg]

private theorem compl_basisMismatch_prob_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r K : ℕ} {π : Fin K → ℝ} {χL χH : Fin r → Ω → Fin K}
    (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i)) (hIndH : iIndepFun χH P)
    (hIndLH : IndepFun (fun ω i ↦ χL i ω) (fun ω i ↦ χH i ω) P)
    (hmargH : ∀ i k, P.real {ω | χH i ω = k} = π k) : P.real (basisMismatchEvent χL χH)ᶜ =
      ∑ u : Fin r → Fin K, P.real ((fun ω i ↦ χL i ω) ⁻¹' {u}) * ∏ i : Fin r, π (u i) := by
  have hcompl : (basisMismatchEvent χL χH)ᶜ = ⋃ u : Fin r → Fin K,
      ((fun ω i ↦ χL i ω) ⁻¹' {u} ∩ (fun ω i ↦ χH i ω) ⁻¹' {u}) := by
    ext ω; simp only [basisMismatchEvent_def, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists,
      Classical.not_not, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨fun i ↦ χL i ω, rfl, funext fun i ↦ (h i).symm⟩,
      fun ⟨_, h1, h2⟩ i ↦ by rw [congr_fun h1 i, congr_fun h2 i]⟩
  have hdisj : Pairwise (Disjoint on fun u : Fin r → Fin K ↦
      (fun ω i ↦ χL i ω) ⁻¹' {u} ∩ (fun ω i ↦ χH i ω) ⁻¹' {u}) :=
    fun _ _ hu ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hu (h₁.1.symm.trans h₂.1)
  rw [hcompl, measureReal_iUnion_fintype hdisj fun u ↦
    ((Measurable.of_eval hχL) (.singleton u)).inter ((Measurable.of_eval hχH) (.singleton u))]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hinter := hIndLH.measure_inter_preimage_eq_mul (s := {u}) (t := {u})
    (.singleton u) (.singleton u)
  rw [measureReal_def, hinter, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
  exact congrArg (_ * ·) (tuple_preimage_prob_eq_prod hIndH hmargH u)

private theorem bounds_of_compl_between {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    {χL χH : Fin r → Ω → Fin K} (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i))
    (hlo : (minMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent χL χH)ᶜ)
    (hhi : P.real (basisMismatchEvent χL χH)ᶜ ≤ (maxMixtureWeight π hπ.pos_modes) ^ r) :
    1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent χL χH) ∧
      P.real (basisMismatchEvent χL χH) ≤ 1 - (minMixtureWeight π hπ.pos_modes) ^ r := by
  have hadd := measureReal_add_measureReal_compl (μ := P) (measurableSet_basisMismatchEvent hχL hχH)
  rw [probReal_univ] at hadd; exact ⟨by linarith, by linarith⟩

private theorem bounds_of_compl_eq_sum_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {r K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    {χL χH : Fin r → Ω → Fin K} (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i))
    (hcompl : P.real (basisMismatchEvent χL χH)ᶜ = (∑ k : Fin K, (π k) ^ 2) ^ r) :
    P.real (basisMismatchEvent χL χH) = 1 - (∑ k : Fin K, (π k) ^ 2) ^ r ∧
      1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent χL χH) ∧
      P.real (basisMismatchEvent χL χH) ≤ 1 - (minMixtureWeight π hπ.pos_modes) ^ r := by
  have hadd := measureReal_add_measureReal_compl (μ := P) (measurableSet_basisMismatchEvent hχL hχH)
  rw [probReal_univ, hcompl] at hadd
  obtain ⟨hmin_le, hle_max⟩ := minMixtureWeight_le_sum_sq_and_le_maxMixtureWeight hπ
  have hb := bounds_of_compl_between hπ hχL hχH
    (hcompl.symm ▸ pow_le_pow_left₀ (minMixtureWeight_nonneg hπ) hmin_le r)
    (hcompl.symm ▸ pow_le_pow_left₀ (Finset.sum_nonneg fun k _ ↦ sq_nonneg (π k)) hle_max r)
  exact ⟨by linarith, hb.1, hb.2⟩

/-- Proposition 1 mismatch probability and bounds for independent pairs
$(\chi_{L,i}, \chi_{H,i})$. -/
theorem prop_basisMismatch_bounds_of_pair_indep {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    {χL χH : Fin r → Ω → Fin K} (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i))
    (hpairs : iIndepFun (fun i ω ↦ (χL i ω, χH i ω)) P) (hlh : ∀ i, IndepFun (χL i) (χH i) P)
    (hmargL : ∀ i k, P.real {ω | χL i ω = k} = π k)
    (hmargH : ∀ i k, P.real {ω | χH i ω = k} = π k) :
    P.real (basisMismatchEvent χL χH) = 1 - (∑ k : Fin K, (π k) ^ 2) ^ r ∧
      1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent χL χH) ∧
      P.real (basisMismatchEvent χL χH) ≤ 1 - (minMixtureWeight π hπ.pos_modes) ^ r := by
  refine bounds_of_compl_eq_sum_sq hπ hχL hχH ?_
  have hcm : ∀ i : Fin r, MeasurableSet[(inferInstance : MeasurableSpace (Fin K × Fin K)).comap
      (fun ω ↦ (χL i ω, χH i ω))] {ω | χL i ω = χH i ω} :=
    fun _ ↦ ⟨{p : Fin K × Fin K | p.1 = p.2}, .of_discrete, rfl⟩
  rw [compl_basisMismatchEvent_eq_iInter, measureReal_def, hpairs.meas_iInter hcm,
    ENNReal.toReal_prod]
  simp_rw [← measureReal_def,
    single_mode_match_prob_eq_sum_sq (hχL _) (hχH _) (hlh _) (hmargL _) (hmargH _)]; simp

/-- Proposition 1 mismatch probability and bounds for i.i.d. draws
$\mathrm{Sum.elim}\,\chi_L\,\chi_H$. -/
theorem prop_basisMismatch_bounds_iid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    {χL χH : Fin r → Ω → Fin K} (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i))
    (hindep : iIndepFun (Sum.elim χL χH) P) (hmargL : ∀ i k, P.real {ω | χL i ω = k} = π k)
    (hmargH : ∀ i k, P.real {ω | χH i ω = k} = π k) :
    P.real (basisMismatchEvent χL χH) = 1 - (∑ k : Fin K, (π k) ^ 2) ^ r ∧
      1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent χL χH) ∧
      P.real (basisMismatchEvent χL χH) ≤ 1 - (minMixtureWeight π hπ.pos_modes) ^ r := by
  refine bounds_of_compl_eq_sum_sq hπ hχL hχH ?_
  have hIndL : iIndepFun χL P := iIndepFun.precomp (g := Sum.inl) Sum.inl_injective hindep
  have hIndH : iIndepFun χH P := iIndepFun.precomp (g := Sum.inr) Sum.inr_injective hindep
  rw [compl_basisMismatch_prob_eq_sum hχL hχH hIndH (hindep.indepFun_fun_sumElim hχL hχH) hmargH]
  calc ∑ u : Fin r → Fin K, P.real ((fun ω i ↦ χL i ω) ⁻¹' {u}) * ∏ i : Fin r, π (u i)
      = ∑ u : Fin r → Fin K, ∏ i : Fin r, (π (u i)) ^ 2 := Finset.sum_congr rfl fun u _ ↦ by
        rw [tuple_preimage_prob_eq_prod hIndL hmargL u, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ ↦ (sq (π (u i))).symm
    _ = ∏ _i : Fin r, ∑ k : Fin K, (π k) ^ 2 := (Fintype.prod_sum fun _ k ↦ (π k) ^ 2).symm
    _ = (∑ k : Fin K, (π k) ^ 2) ^ r := by simp

private theorem hasLaw_condMixture_cluster_prob {Ω Ξ E : Type*} {K : ℕ} [MeasurableSpace Ω]
    [MeasurableSpace E] {P : Measure Ω} {μ : Measure E} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    {f : Fin K → Ξ → E → ℝ} {cluster : E → Fin K} (hc : Measurable cluster) {ξ : Ξ}
    (hs : ∀ j v, cluster v ≠ j → f j ξ v = 0) (hnn : ∀ k v, 0 ≤ f k ξ v)
    (hint : ∀ k, Integrable (f k ξ) μ) (hone : ∀ k, (∫ v, f k ξ v ∂μ) = 1) {V : Ω → E}
    (hlaw : HasLaw V (condMixtureMeasure μ (fun _ ↦ π) f ξ) P) (k : Fin K) :
    P.real {ω | cluster (V ω) = k} = π k := by
  rw [hlaw.measureReal_eq (p := fun v ↦ cluster v = k) (hc (.singleton k))]
  exact mixtureMeasure_preimage_cluster_eq hc hs (hπ.nonneg k) (hnn k) (hint k) (hone k)

/-- Density-level Proposition 1 formula and bounds for `condMixtureMeasure` realizations. -/
theorem prop_basisMismatch_bounds_of_mixtureDensities {Ω Ξ E_L E_H : Type*}
    [MeasurableSpace Ω] [MeasurableSpace E_L] [MeasurableSpace E_H] (P : Measure Ω)
    [IsProbabilityMeasure P] (μL : Measure E_L) (μH : Measure E_H) {r K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) {fL : Fin K → Ξ → E_L → ℝ} {fH : Fin K → Ξ → E_H → ℝ}
    {clusterL : E_L → Fin K} {clusterH : E_H → Fin K} (hclusterL : Measurable clusterL)
    (hclusterH : Measurable clusterH) (ξBasis : Fin r → Ξ)
    (hsuppL : ∀ i j v, clusterL v ≠ j → fL j (ξBasis i) v = 0)
    (hsuppH : ∀ i j v, clusterH v ≠ j → fH j (ξBasis i) v = 0)
    (hfL_nn : ∀ i k v, 0 ≤ fL k (ξBasis i) v) (hfH_nn : ∀ i k v, 0 ≤ fH k (ξBasis i) v)
    (hfL_int : ∀ i k, Integrable (fL k (ξBasis i)) μL)
    (hfH_int : ∀ i k, Integrable (fH k (ξBasis i)) μH)
    (hfL_one : ∀ i k, (∫ v, fL k (ξBasis i) v ∂μL) = 1)
    (hfH_one : ∀ i k, (∫ v, fH k (ξBasis i) v ∂μH) = 1)
    {VL : Fin r → Ω → E_L} {VH : Fin r → Ω → E_H} (hVL : ∀ i, Measurable (VL i))
    (hVH : ∀ i, Measurable (VH i))
    (hindep : iIndepFun (Sum.elim (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) P)
    (hVL_law : ∀ i, HasLaw (VL i) (condMixtureMeasure μL (fun _ ↦ π) fL (ξBasis i)) P)
    (hVH_law : ∀ i, HasLaw (VH i) (condMixtureMeasure μH (fun _ ↦ π) fH (ξBasis i)) P) :
    P.real (basisMismatchEvent (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) =
        1 - (∑ k : Fin K, (π k) ^ 2) ^ r ∧
      1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent
        (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) ∧
      P.real (basisMismatchEvent (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) ≤
        1 - (minMixtureWeight π hπ.pos_modes) ^ r :=
  prop_basisMismatch_bounds_iid P hπ (fun i ↦ hclusterL.comp (hVL i))
    (fun i ↦ hclusterH.comp (hVH i)) hindep
    (fun i ↦ hasLaw_condMixture_cluster_prob hπ hclusterL (hsuppL i) (hfL_nn i) (hfL_int i)
      (hfL_one i) (hVL_law i))
    (fun i ↦ hasLaw_condMixture_cluster_prob hπ hclusterH (hsuppH i) (hfH_nn i) (hfH_int i)
      (hfH_one i) (hVH_law i))

/-- Generalized Proposition 1 bounds for arbitrary low-fidelity selections independent of
$\chi_H$. -/
theorem prop_basisMismatch_bounds_of_indep_highFidelity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {r K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    {χL χH : Fin r → Ω → Fin K} (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i))
    (hIndH : iIndepFun χH P) (hIndLH : IndepFun (fun ω i ↦ χL i ω) (fun ω i ↦ χH i ω) P)
    (hmargH : ∀ i k, P.real {ω | χH i ω = k} = π k) :
    1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ P.real (basisMismatchEvent χL χH) ∧
      P.real (basisMismatchEvent χL χH) ≤ 1 - (minMixtureWeight π hπ.pos_modes) ^ r := by
  have hcompl := compl_basisMismatch_prob_eq_sum hχL hχH hIndH hIndLH hmargH
  have hsumL : ∑ u : Fin r → Fin K, P.real ((fun ω i ↦ χL i ω) ⁻¹' {u}) = 1 := by
    rw [sum_measureReal_preimage_singleton Finset.univ
      fun u _ ↦ (Measurable.of_eval hχL) (.singleton u)]; simp
  have hprod_lo (u : Fin r → Fin K) : (minMixtureWeight π hπ.pos_modes) ^ r ≤ ∏ i, π (u i) :=
    calc (minMixtureWeight π hπ.pos_modes) ^ r = ∏ _ : Fin r, minMixtureWeight π hπ.pos_modes := by
          simp
      _ ≤ ∏ i : Fin r, π (u i) := by
          gcongr with i
          exacts [fun _ _ ↦ minMixtureWeight_nonneg hπ, minMixtureWeight_le π hπ.pos_modes (u i)]
  have hprod_hi (u : Fin r → Fin K) : ∏ i, π (u i) ≤ (maxMixtureWeight π hπ.pos_modes) ^ r :=
    calc ∏ i : Fin r, π (u i) ≤ ∏ _ : Fin r, maxMixtureWeight π hπ.pos_modes := by
          gcongr with i
          exacts [fun j _ ↦ hπ.nonneg (u j), le_maxMixtureWeight π hπ.pos_modes (u i)]
      _ = (maxMixtureWeight π hπ.pos_modes) ^ r := by simp
  refine bounds_of_compl_between hπ hχL hχH ?_ ?_
  · rw [hcompl, ← one_mul ((minMixtureWeight π hπ.pos_modes) ^ r), ← hsumL, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hprod_lo u) measureReal_nonneg
  · rw [hcompl, ← one_mul ((maxMixtureWeight π hπ.pos_modes) ^ r), ← hsumL, Finset.sum_mul]
    exact Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (hprod_hi u) measureReal_nonneg

/-- Uniform $K$-mode mixture specialization: $P(\mathrm{MM}) = 1 - (1 / K)^r$. -/
theorem basisMismatch_eq_of_uniform {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {r K : ℕ} (hK : 1 ≤ K) {χL χH : Fin r → Ω → Fin K}
    (hχL : ∀ i, Measurable (χL i)) (hχH : ∀ i, Measurable (χH i)) (hIndH : iIndepFun χH P)
    (hIndLH : IndepFun (fun ω i ↦ χL i ω) (fun ω i ↦ χH i ω) P)
    (hmargH : ∀ i k, P.real {ω | χH i ω = k} = 1 / (K : ℝ)) :
    P.real (basisMismatchEvent χL χH) = 1 - (1 / (K : ℝ)) ^ r := by
  have hπ := isSimplexWeights_uniform (show 0 < K by omega)
  obtain ⟨hlo, hhi⟩ :=
    prop_basisMismatch_bounds_of_indep_highFidelity P hπ hχL hχH hIndH hIndLH hmargH
  rw [maxMixtureWeight_uniform] at hlo; rw [minMixtureWeight_uniform] at hhi; linarith

/-- When `maxMixtureWeight π hπ.pos_modes < 1`, $1 - (\max_k \pi_k)^r \to 1$ as $r \to \infty$.
-/
theorem tendsto_one_sub_maxMixtureWeight_pow {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    (hmax : maxMixtureWeight π hπ.pos_modes < 1) :
    Tendsto (fun r : ℕ ↦ 1 - (maxMixtureWeight π hπ.pos_modes) ^ r) atTop (nhds 1) := by
  simpa using tendsto_const_nhds.sub
    (tendsto_pow_atTop_nhds_zero_of_lt_one (maxMixtureWeight_nonneg hπ) hmax)

/-- Any sequence $p_r \in [1 - (\max_k \pi_k)^r, 1]$ with $\max_k \pi_k < 1$ converges to $1$. -/
theorem tendsto_basisMismatch_one_of_maxMixtureWeight_lt_one {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) (hmax : maxMixtureWeight π hπ.pos_modes < 1) {p : ℕ → ℝ}
    (hlo : ∀ r, 1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤ p r) (hhi : ∀ r, p r ≤ 1) :
    Tendsto p atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_one_sub_maxMixtureWeight_pow hπ hmax) tendsto_const_nhds hlo hhi

/-- For a uniform mixture with $2 \le K$ modes, $1 - (1 / K)^r \to 1$ as $r \to \infty$. -/
theorem tendsto_uniform_basisMismatch_one {K : ℕ} (hK : 2 ≤ K) :
    Tendsto (fun r : ℕ ↦ 1 - (1 / (K : ℝ)) ^ r) atTop (nhds 1) := by
  have hπ := isSimplexWeights_uniform (show 0 < K by omega)
  have hmax : maxMixtureWeight (fun _ : Fin K ↦ 1 / (K : ℝ)) hπ.pos_modes < 1 := by
    rw [maxMixtureWeight_uniform]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < K by omega))
  have h := tendsto_one_sub_maxMixtureWeight_pow hπ hmax; rwa [maxMixtureWeight_uniform] at h

/-- Discrete probability measure on `Fin K` with point masses $\pi_k$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def simplexFinMeasure {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    Measure (Fin K) :=
  (PMF.ofFintype (fun k ↦ ENNReal.ofReal (π k)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hπ.nonneg k), hπ.sum_eq_one,
      ENNReal.ofReal_one])).toMeasure
/-- Definitional expansion of `simplexFinMeasure`. -/
theorem simplexFinMeasure_def {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) :
    simplexFinMeasure hπ = (PMF.ofFintype (fun k ↦ ENNReal.ofReal (π k)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ hπ.nonneg k), hπ.sum_eq_one,
        ENNReal.ofReal_one])).toMeasure := rfl
instance isProbabilityMeasure_simplexFinMeasure {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) : IsProbabilityMeasure (simplexFinMeasure hπ) := by
  rw [simplexFinMeasure_def]; infer_instance

private theorem simplexFinMeasure_singleton {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    (k : Fin K) : simplexFinMeasure hπ {k} = ENNReal.ofReal (π k) := by
  rw [simplexFinMeasure_def, PMF.toMeasure_apply_singleton _ k (.singleton k), PMF.ofFintype_apply]
private theorem pi_eval_real_singleton {ι : Type*} [Fintype ι] {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) (i : ι) (k : Fin K) :
    (Measure.pi fun _ : ι ↦ simplexFinMeasure hπ).real {ω | ω i = k} = π k := by
  have hlaw := (measurePreserving_eval (fun _ : ι ↦ simplexFinMeasure hπ) i).hasLaw
  rw [hlaw.measureReal_eq (p := (· = k)) (.singleton k), Set.ofPred_eq_eq_singleton,
    measureReal_def, simplexFinMeasure_singleton, ENNReal.toReal_ofReal (hπ.nonneg k)]

/-- Canonical product measure on `(Fin r ⊕ Fin r) → Fin K` for $2r$ i.i.d. mode draws. -/
@[expose, nolint defsWithUnderscore]
noncomputable def canonicalMismatchMeasure {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) (r : ℕ) : Measure ((Fin r ⊕ Fin r) → Fin K) :=
  Measure.pi fun _ : Fin r ⊕ Fin r ↦ simplexFinMeasure hπ
/-- Definitional expansion of `canonicalMismatchMeasure`. -/
theorem canonicalMismatchMeasure_def {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π) (r : ℕ) :
    canonicalMismatchMeasure hπ r = Measure.pi fun _ : Fin r ⊕ Fin r ↦ simplexFinMeasure hπ := rfl
instance isProbabilityMeasure_canonicalMismatchMeasure {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) (r : ℕ) : IsProbabilityMeasure (canonicalMismatchMeasure hπ r) := by
  rw [canonicalMismatchMeasure_def]; infer_instance

private theorem canonicalMismatchMeasure_indep {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    (r : ℕ) : iIndepFun (Sum.elim (fun i (ω : (Fin r ⊕ Fin r) → Fin K) ↦ ω (Sum.inl i))
      (fun i ω ↦ ω (Sum.inr i))) (canonicalMismatchMeasure hπ r) := by
  have hElim : Sum.elim (fun i (ω : (Fin r ⊕ Fin r) → Fin K) ↦ ω (Sum.inl i))
      (fun i ω ↦ ω (Sum.inr i)) = fun s ω ↦ ω s := by ext (i | i) ω <;> rfl
  rw [hElim, canonicalMismatchMeasure_def]
  exact iIndepFun_pi (μ := fun _ ↦ simplexFinMeasure hπ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

private theorem canonicalMismatchMeasure_bounds {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    (r : ℕ) : (canonicalMismatchMeasure hπ r).real (basisMismatchEvent
        (fun i (ω : (Fin r ⊕ Fin r) → Fin K) ↦ ω (Sum.inl i)) (fun i ω ↦ ω (Sum.inr i))) =
      1 - (∑ k : Fin K, (π k) ^ 2) ^ r ∧ 1 - (maxMixtureWeight π hπ.pos_modes) ^ r ≤
      (canonicalMismatchMeasure hπ r).real (basisMismatchEvent
        (fun i ω ↦ ω (Sum.inl i)) (fun i ω ↦ ω (Sum.inr i))) ∧
      (canonicalMismatchMeasure hπ r).real (basisMismatchEvent
        (fun i ω ↦ ω (Sum.inl i)) (fun i ω ↦ ω (Sum.inr i))) ≤
      1 - (minMixtureWeight π hπ.pos_modes) ^ r :=
  prop_basisMismatch_bounds_iid (canonicalMismatchMeasure hπ r) hπ
    (fun i ↦ measurable_pi_apply (Sum.inl i)) (fun i ↦ measurable_pi_apply (Sum.inr i))
    (canonicalMismatchMeasure_indep hπ r) (fun i k ↦ pi_eval_real_singleton hπ (Sum.inl i) k)
    (fun i k ↦ pi_eval_real_singleton hπ (Sum.inr i) k)

/-- Canonical product-measure construction realizing i.i.d. mode assignments $\chi_L, \chi_H$ with
simplex marginals $\pi$ for every simplex vector $\pi$ and rank $r$. -/
theorem exists_canonical_mixture_mismatch_space {K : ℕ} {π : Fin K → ℝ} (hπ : IsSimplexWeights π)
    (r : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (χL χH : Fin r → Ω → Fin K), (∀ i, Measurable (χL i)) ∧ (∀ i, Measurable (χH i)) ∧
      iIndepFun (Sum.elim χL χH) P ∧ (∀ i k, P.real {ω | χL i ω = k} = π k) ∧
      (∀ i k, P.real {ω | χH i ω = k} = π k) ∧
      P.real (basisMismatchEvent χL χH) = 1 - (∑ k : Fin K, (π k) ^ 2) ^ r :=
  ⟨_, inferInstance, canonicalMismatchMeasure hπ r, inferInstance, fun i ω ↦ ω (Sum.inl i),
    fun i ω ↦ ω (Sum.inr i), fun i ↦ measurable_pi_apply (Sum.inl i),
    fun i ↦ measurable_pi_apply (Sum.inr i), canonicalMismatchMeasure_indep hπ r,
    fun i k ↦ pi_eval_real_singleton hπ (Sum.inl i) k,
    fun i k ↦ pi_eval_real_singleton hπ (Sum.inr i) k, (canonicalMismatchMeasure_bounds hπ r).1⟩

/-- For the canonical product spaces of `exists_canonical_mixture_mismatch_space` with
$\max_k \pi_k < 1$, the actual mismatch probability converges to $1$ as $r \to \infty$. -/
theorem tendsto_canonical_mixture_mismatch_prob_one {K : ℕ} {π : Fin K → ℝ}
    (hπ : IsSimplexWeights π) (hmax : maxMixtureWeight π hπ.pos_modes < 1) :
    Tendsto (fun r ↦ (canonicalMismatchMeasure hπ r).real (basisMismatchEvent
      (fun i (ω : (Fin r ⊕ Fin r) → Fin K) ↦ ω (Sum.inl i)) (fun i ω ↦ ω (Sum.inr i))))
      atTop (nhds 1) :=
  tendsto_basisMismatch_one_of_maxMixtureWeight_lt_one hπ hmax
    (fun r ↦ (canonicalMismatchMeasure_bounds hπ r).2.1) fun _ ↦ measureReal_le_one

private theorem isSimplexWeights_third_twoThirds : IsSimplexWeights ![(1 / 3 : ℝ), 2 / 3] :=
  isSimplexWeights_iff.mpr ⟨fun k ↦ by fin_cases k <;> norm_num,
    by simp [Fin.sum_univ_two]; norm_num⟩

/-- Non-degenerate witness for `prop_basisMismatch_bounds_of_indep_highFidelity` with $K = 2$,
$r = 2$, $\pi = (1/3, 2/3)$, and correlated low-fidelity selections. -/
theorem exists_adaptive_lowFidelity_mismatch_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (π : Fin 2 → ℝ) (hπ : IsSimplexWeights π) (χL χH : Fin 2 → Ω → Fin 2),
      π = ![(1 / 3 : ℝ), 2 / 3] ∧ (∀ i, Measurable (χL i)) ∧ (∀ i, Measurable (χH i)) ∧
      ¬ IndepFun (χL 0) (χL 1) P ∧ iIndepFun χH P ∧
      IndepFun (fun ω i ↦ χL i ω) (fun ω i ↦ χH i ω) P ∧
      (∀ i k, P.real {ω | χH i ω = k} = π k) ∧
      1 - (maxMixtureWeight π hπ.pos_modes) ^ 2 ≤ P.real (basisMismatchEvent χL χH) ∧
      P.real (basisMismatchEvent χL χH) ≤ 1 - (minMixtureWeight π hπ.pos_modes) ^ 2 := by
  let π : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]; have hπ := isSimplexWeights_third_twoThirds
  let Ω := (Fin 1 ⊕ Fin 2) → Fin 2; let P : Measure Ω := Measure.pi fun _ ↦ simplexFinMeasure hπ
  let χL : Fin 2 → Ω → Fin 2 := fun _ ω ↦ ω (Sum.inl 0)
  let χH : Fin 2 → Ω → Fin 2 := fun i ω ↦ ω (Sum.inr i)
  have hχL : ∀ i, Measurable (χL i) := fun _ ↦ measurable_pi_apply (Sum.inl 0)
  have hχH : ∀ i, Measurable (χH i) := fun i ↦ measurable_pi_apply (Sum.inr i)
  have hAll : iIndepFun (fun (s : Fin 1 ⊕ Fin 2) (ω : Ω) ↦ ω s) P :=
    iIndepFun_pi (μ := fun _ ↦ simplexFinMeasure hπ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hIndH : iIndepFun χH P := iIndepFun.precomp (g := Sum.inr) Sum.inr_injective hAll
  have hElim : Sum.elim (fun (a : Fin 1) (ω : Ω) ↦ ω (Sum.inl a)) χH = fun s ω ↦ ω s := by
    ext (a | i) ω <;> rfl
  have hIndLH : IndepFun (fun ω i ↦ χL i ω) (fun ω i ↦ χH i ω) P :=
    (((by rwa [hElim] : iIndepFun (Sum.elim (fun a ω ↦ ω (Sum.inl a)) χH)
      P)).indepFun_fun_sumElim (fun a ↦ measurable_pi_apply (Sum.inl a)) hχH).comp
      (φ := fun (f : Fin 1 → Fin 2) (_ : Fin 2) ↦ f 0) (ψ := id)
      Measurable.of_discrete measurable_id
  have hmargH (i k : Fin 2) : P.real {ω | χH i ω = k} = π k :=
    pi_eval_real_singleton hπ (Sum.inr i) k
  have hnotIndL : ¬ IndepFun (χL 0) (χL 1) P := fun hind ↦ by
    have hmul := congr_arg ENNReal.toReal (hind.measure_inter_preimage_eq_mul
      (s := {(0 : Fin 2)}) (t := {(0 : Fin 2)}) (.singleton 0) (.singleton 0))
    have h0 : P.real ((χL 0) ⁻¹' {0}) = 1 / 3 := pi_eval_real_singleton hπ (Sum.inl 0) 0
    simp only [χL, Set.inter_self, ← measureReal_def, ENNReal.toReal_mul,
      h0] at hmul; norm_num at hmul
  obtain ⟨hlo, hhi⟩ :=
    prop_basisMismatch_bounds_of_indep_highFidelity P hπ hχL hχH hIndH hIndLH hmargH
  exact ⟨_, inferInstance, P, inferInstance, π, hπ, χL, χH, rfl, hχL, hχH, hnotIndL, hIndH,
    hIndLH, hmargH, hlo, hhi⟩

/-- Non-degenerate witness satisfying all hypotheses and conclusions of
`prop_basisMismatch_bounds_of_mixtureDensities` on `Fin 2` with $K = 2$, $r = 2$,
$\pi = (1/3, 2/3)$. -/
theorem exists_mixtureDensities_mismatch_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (μL μH : Measure (Fin 2)) (π : Fin 2 → ℝ) (hπ : IsSimplexWeights π)
      (fL fH : Fin 2 → ℝ → Fin 2 → ℝ) (clusterL clusterH : Fin 2 → Fin 2)
      (ξBasis : Fin 2 → ℝ) (VL VH : Fin 2 → Ω → Fin 2),
      π = ![(1 / 3 : ℝ), 2 / 3] ∧ Measurable clusterL ∧ Measurable clusterH ∧
      (∀ i j v, clusterL v ≠ j → fL j (ξBasis i) v = 0) ∧
      (∀ i j v, clusterH v ≠ j → fH j (ξBasis i) v = 0) ∧
      (∀ i k v, 0 ≤ fL k (ξBasis i) v) ∧ (∀ i k v, 0 ≤ fH k (ξBasis i) v) ∧
      (∀ i k, Integrable (fL k (ξBasis i)) μL) ∧ (∀ i k, Integrable (fH k (ξBasis i)) μH) ∧
      (∀ i k, (∫ v, fL k (ξBasis i) v ∂μL) = 1) ∧ (∀ i k, (∫ v, fH k (ξBasis i) v ∂μH) = 1) ∧
      (∀ i, Measurable (VL i)) ∧ (∀ i, Measurable (VH i)) ∧
      iIndepFun (Sum.elim (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) P ∧
      (∀ i, HasLaw (VL i) (condMixtureMeasure μL (fun _ ↦ π) fL (ξBasis i)) P) ∧
      (∀ i, HasLaw (VH i) (condMixtureMeasure μH (fun _ ↦ π) fH (ξBasis i)) P) ∧
      P.real (basisMismatchEvent (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) =
        1 - (∑ k : Fin 2, (π k) ^ 2) ^ 2 ∧ 1 - (maxMixtureWeight π hπ.pos_modes) ^ 2 ≤
        P.real (basisMismatchEvent (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) ∧
      P.real (basisMismatchEvent (fun i ω ↦ clusterL (VL i ω)) (fun i ω ↦ clusterH (VH i ω))) ≤
        1 - (minMixtureWeight π hπ.pos_modes) ^ 2 := by
  let π : Fin 2 → ℝ := ![(1 / 3 : ℝ), 2 / 3]; have hπ := isSimplexWeights_third_twoThirds
  let f : Fin 2 → ℝ → Fin 2 → ℝ := fun k _ v ↦ if v = k then 1 else 0
  let ξBasis : Fin 2 → ℝ := fun i ↦ (i : ℝ); let P := canonicalMismatchMeasure hπ 2
  have hsupp : ∀ i j v, id v ≠ j → f j (ξBasis i) v = 0 := fun _ j v (h : v ≠ j) ↦
    ite_eq_right_iff.mpr fun hv ↦ absurd hv h
  have hf_nn : ∀ i k v, 0 ≤ f k (ξBasis i) v := fun _ _ _ ↦ by dsimp [f]; split_ifs <;> norm_num
  have hf_int : ∀ i k, Integrable (f k (ξBasis i)) Measure.count := fun _ _ ↦ .of_finite
  have hf_one : ∀ i k, (∫ v, f k (ξBasis i) v ∂Measure.count) = 1 := fun _ k ↦ by
    simp [f, integral_fintype]
  have hlaw (s : Fin 2 ⊕ Fin 2) : HasLaw (fun ω : (Fin 2 ⊕ Fin 2) → Fin 2 ↦ ω s)
      (condMixtureMeasure Measure.count (fun _ ↦ π) f (ξBasis 0)) P := by
    have hcond : condMixtureMeasure Measure.count (fun _ ↦ π) f (ξBasis 0) =
        simplexFinMeasure hπ := Measure.ext_iff_singleton.mpr fun v ↦ by
      rw [condMixtureMeasure_def, mixtureMeasure_def, withDensity_apply' _ {v}, lintegral_singleton,
        Measure.count_singleton, mul_one, mixtureDensity_apply, simplexFinMeasure_singleton,
        Finset.sum_eq_single v (fun k _ hkv ↦ by simp [f, hkv.symm])
          (fun hv ↦ absurd (Finset.mem_univ v) hv)]
      dsimp [f]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
    exact hcond ▸ (measurePreserving_eval (fun _ : Fin 2 ⊕ Fin 2 ↦ simplexFinMeasure hπ) s).hasLaw
  have hVL : ∀ i, Measurable (fun ω : (Fin 2 ⊕ Fin 2) → Fin 2 ↦ ω (Sum.inl i)) :=
    fun i ↦ measurable_pi_apply (Sum.inl i)
  have hVH : ∀ i, Measurable (fun ω : (Fin 2 ⊕ Fin 2) → Fin 2 ↦ ω (Sum.inr i)) :=
    fun i ↦ measurable_pi_apply (Sum.inr i)
  obtain ⟨heq, hlo, hhi⟩ := prop_basisMismatch_bounds_of_mixtureDensities P Measure.count
    Measure.count hπ measurable_id measurable_id ξBasis hsupp hsupp hf_nn hf_nn hf_int hf_int
    hf_one hf_one hVL hVH (canonicalMismatchMeasure_indep hπ 2) (fun i ↦ hlaw (.inl i))
    (fun i ↦ hlaw (.inr i))
  exact ⟨_, _, P, inferInstance, Measure.count, Measure.count, π, hπ, f, f, id, id, ξBasis, _, _,
    rfl, measurable_id, measurable_id, hsupp, hsupp, hf_nn, hf_nn, hf_int, hf_int, hf_one, hf_one,
    hVL, hVH, canonicalMismatchMeasure_indep hπ 2, fun i ↦ hlaw (.inl i), fun i ↦ hlaw (.inr i),
    heq, hlo, hhi⟩

end Papers.arxiv_2509_12243
