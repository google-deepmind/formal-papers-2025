module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Abi Jaber, Elie Attal, Dimitri
   Sotnikov, "Efficient Simulation of Hawkes Processes using their Affine Volterra Structure",
   arXiv:2511.13554, https://arxiv.org/abs/2511.13554. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2511_13554.KernelsBase
public import TauCeti.Probability.Distributions.InverseGaussian.Basic
public import TauCeti.Probability.Distributions.Poisson.Basic

import Papers.arxiv_2511_13554.IGProperties

import Mathlib.Probability.Kernel.CondDistrib
import TauCeti.Probability.Distributions.Poisson.Measurability

/-!
# Resolvent iVi Scheme and Cubic Riccati Approximation

This file formalizes the resolvent iVi simulation scheme (Subsection 4.3,
Algorithm 4) of Abi Jaber, Attal, and Sotnikov (`arXiv:2511.13554`):

1. **Resolvent Riccati nonlinearity** (Equation (4.8), Equation (4.9)):
   `riccatiFR w u = w + exp(u) - 1 - u` with the cubic Taylor error bound
   `norm_riccatiFR_sub_quadratic_le` (`‖F^R(u) - (w + u^2 / 2)‖ ≤ (2 / 9) ‖u‖^3` for
   `‖u‖ ≤ 1`), and the quadratic-root Laplace transform match `resIgQuadraticRoot_satisfies`
   for `IG(α, (α / r₀)^2)`.
2. **Resolvent Inverse Gaussian transition kernel** (`resIgKernel`) and discrete scheme sequences
   (`resAlphaFun`, `resZhatFun`, `resLamHatFun`) matching Equation (4.4),
   Equation (4.5), and Equation (4.7).
3. **General `ResolventIviScheme` structure, canonical Ionescu–Tulcea realization**
   (`canonicalResolventIviScheme`), and inductive `L²` integrability plus exact one-step
   conditional moments (`E[ξ_i | ℱ_i] = E[N̂_i | ℱ_i] = E[Λ̂_i | ℱ_i] = α_i`,
   `E[Ẑ_i | ℱ_i] = 0`, `E[Ẑ_i^2 | ℱ_i] = α_i`).

## Source correspondence

* Subsection 4.3 (Algorithm 4, Equation (4.8),
  Equation (4.9), Equation (4.4), Equation (4.5),
  Equation (4.7)): all sections of this file.

## Formalization notes
None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_13554

open TauCeti.Probability

/-! ### 1. Resolvent Riccati Nonlinearity and Quadratic Root -/

section ResolventRiccati

/-- Resolvent Riccati nonlinearity (Equation (4.8)): `F^R(u) = w + exp(u) - 1 - u`. -/
@[expose, nolint defsWithUnderscore] def riccatiFR (w u : ℂ) : ℂ := w + Complex.exp u - 1 - u

theorem riccatiFR_def (w u : ℂ) : riccatiFR w u = w + Complex.exp u - 1 - u := rfl

/-- Cubic Taylor remainder bound for `riccatiFR` (Equation (4.9)):
`‖F^R(u) - (w + u^2 / 2)‖ ≤ (2 / 9) * ‖u‖^3` for `‖u‖ ≤ 1`. -/
theorem norm_riccatiFR_sub_quadratic_le (w : ℂ) {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖riccatiFR w u - (w + u ^ 2 / 2)‖ ≤ (2 / 9 : ℝ) * ‖u‖ ^ 3 := by
  have heq : riccatiFR w u - (w + u ^ 2 / 2) = riccatiF w u - (w + u + u ^ 2 / 2) := by
    rw [riccatiFR_def, riccatiF_def]; ring
  rw [heq]
  exact riccatiF_taylor_bound_sharp w hu

/-- Nonpositive-real-part root `z = (1 / r₀)(1 - sqrt(1 - 2 r₀^2 w))` of the resolvent quadratic
Riccati equation `(r₀ / 2) z^2 - z + w r₀ = 0`. -/
@[expose, nolint defsWithUnderscore] def resIgQuadraticRoot (r₀ : ℝ) (w : ℂ) : ℂ :=
  ((1 : ℂ) / r₀) * (1 - Complex.sqrt (1 - 2 * ((r₀ : ℂ) ^ 2) * w))

theorem resIgQuadraticRoot_def (r₀ : ℝ) (w : ℂ) :
    resIgQuadraticRoot r₀ w =
      ((1 : ℂ) / r₀) * (1 - Complex.sqrt (1 - 2 * ((r₀ : ℂ) ^ 2) * w)) := rfl

/-- When `0 < r₀`, `0 < α`, and `w.re ≤ 0`, `z = resIgQuadraticRoot r₀ w` has `z.re ≤ 0`,
solves `(r₀ / 2) z^2 - z + w r₀ = 0`, and satisfies
`exp(z α / r₀) = ∫ x, exp(w x) ∂IG(α, (α / r₀)^2)`. -/
theorem resIgQuadraticRoot_satisfies {r₀ α : ℝ} (hr₀ : 0 < r₀) (hα : 0 < α)
    {w : ℂ} (hw : w.re ≤ 0) :
    let z := resIgQuadraticRoot r₀ w
    z.re ≤ 0 ∧ (r₀ / 2 : ℂ) * z ^ 2 - z + w * r₀ = 0 ∧
      Complex.exp (z * (α / r₀ : ℂ)) =
        ∫ x : ℝ, Complex.exp (w * (x : ℂ))
          ∂(inverseGaussianMeasure α ((α / r₀) ^ 2)) := by
  let k₀ : ℝ := r₀ / (1 + r₀)
  have hk₀_pos : 0 < k₀ := div_pos hr₀ (by positivity)
  have hk₀_lt : k₀ < 1 := (div_lt_one (by positivity)).mpr (lt_one_add r₀)
  let α' : ℝ := α / (1 + r₀)
  have hα'_pos : 0 < α' := div_pos hα (by positivity)
  have h1k : 1 - k₀ = 1 / (1 + r₀) := by dsimp [k₀]; field_simp [(by positivity : 1 + r₀ ≠ 0)]; ring
  have hk_ratio : k₀ / (1 - k₀) = r₀ := by
    dsimp [k₀]; rw [h1k]; field_simp [(by positivity : 1 + r₀ ≠ 0)]
  have h1k_ratio : (1 - k₀) / k₀ = 1 / r₀ := by
    dsimp [k₀]; rw [h1k]; field_simp [(by positivity : 1 + r₀ ≠ 0), hr₀.ne']
  have hα_div : α' / (1 - k₀) = α := by
    dsimp [α']; rw [h1k]; field_simp [(by positivity : 1 + r₀ ≠ 0)]
  have hα_k : α' / k₀ = α / r₀ := by
    dsimp [α', k₀]; field_simp [(by positivity : 1 + r₀ ≠ 0), hr₀.ne']
  have hsat := igQuadraticRoot_satisfies hk₀_pos hk₀_lt hα'_pos hw
  have h1kc : ((1 - (k₀ : ℂ)) / (k₀ : ℂ)) = (1 : ℂ) / r₀ := by exact_mod_cast h1k_ratio
  have hkc_base : (k₀ : ℂ) / (1 - (k₀ : ℂ)) = r₀ := by exact_mod_cast hk_ratio
  have hkc : ((k₀ : ℂ) / (1 - (k₀ : ℂ))) ^ 2 = (r₀ : ℂ) ^ 2 := by rw [hkc_base]
  have hα_c : ((α' : ℂ) / (k₀ : ℂ)) = (α : ℂ) / r₀ := by exact_mod_cast hα_k
  have hz_eq : ((1 - k₀) / k₀ : ℂ) *
      (1 - Complex.sqrt (1 - 2 * ((k₀ / (1 - k₀)) ^ 2 : ℂ) * w)) =
      resIgQuadraticRoot r₀ w := by
    rw [resIgQuadraticRoot_def, h1kc, hkc]
  rcases hsat with ⟨hre, hquad, hmgf⟩
  rw [hz_eq] at hre hquad
  rw [hz_eq, hα_div, hα_k, hα_c] at hmgf
  refine ⟨hre, ?_, hmgf⟩
  have h1r : (1 + (r₀ : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : 1 + r₀ ≠ 0)
  have hk0c : (k₀ : ℂ) = (r₀ : ℂ) / (1 + r₀) := by push_cast [k₀]; rfl
  have hquad' : ((r₀ / (1 + r₀) : ℂ) / 2) * (resIgQuadraticRoot r₀ w) ^ 2 -
      (1 - (r₀ / (1 + r₀) : ℂ)) * resIgQuadraticRoot r₀ w + w * (r₀ / (1 + r₀) : ℂ) = 0 := by
    simpa only [← hk0c] using hquad
  have hmul := congrArg (fun x : ℂ ↦ (1 + (r₀ : ℂ)) * x) hquad'
  simp only [mul_zero] at hmul
  rw [← hmul]; field_simp [h1r]; ring

end ResolventRiccati

/-! ### 2. Resolvent Inverse Gaussian Kernel and Discrete Quantities -/

section ResIgKernel

/-- Inverse Gaussian transition kernel for Algorithm 4:
`IG(α, (α / r₀)^2)` when `0 < α` and `0 < r₀`, and `Measure.dirac (max α 0)` otherwise. -/
@[expose, nolint defsWithUnderscore] def resIgKernel (α r₀ : ℝ) : Measure ℝ :=
  if 0 < α ∧ 0 < r₀ then inverseGaussianMeasure α ((α / r₀) ^ 2) else Measure.dirac (max α 0)

theorem resIgKernel_def (α r₀ : ℝ) :
    resIgKernel α r₀ =
      if 0 < α ∧ 0 < r₀ then inverseGaussianMeasure α ((α / r₀) ^ 2)
      else Measure.dirac (max α 0) := rfl

theorem isProbabilityMeasure_resIgKernel (α r₀ : ℝ) :
    IsProbabilityMeasure (resIgKernel α r₀) := by
  rw [resIgKernel_def]
  split_ifs with h
  · exact isProbabilityMeasure_inverseGaussianMeasure h.1 (sq_pos_of_pos (div_pos h.1 h.2))
  · infer_instance

theorem measurable_resIgKernel : Measurable (fun p : ℝ × ℝ ↦ resIgKernel p.1 p.2) := by
  have h1 : Measurable fun p : ℝ × ℝ ↦ inverseGaussianMeasure p.1 ((p.1 / p.2) ^ 2) :=
    measurable_inverseGaussianMeasure.comp
      (measurable_fst.prodMk ((measurable_fst.div measurable_snd).pow_const 2))
  have h2 : Measurable fun p : ℝ × ℝ ↦ Measure.dirac (max p.1 0) :=
    Measure.measurable_dirac.comp (measurable_fst.max measurable_const)
  refine Measurable.ite ?_ h1 h2
  exact (measurableSet_lt measurable_const measurable_fst).inter
    (measurableSet_lt measurable_const measurable_snd)

theorem measurable_resIgKernel_left (r₀ : ℝ) : Measurable (fun α : ℝ ↦ resIgKernel α r₀) :=
  measurable_resIgKernel.comp measurable_prodMk_right

theorem ae_nonneg_resIgKernel (α r₀ : ℝ) : ∀ᵐ x ∂resIgKernel α r₀, 0 ≤ x := by
  rw [resIgKernel_def]
  split_ifs with h
  · filter_upwards [ae_pos_inverseGaussianMeasure α ((α / r₀) ^ 2)] with x hx using hx.le
  · simp

theorem memLp_id_resIgKernel (α r₀ : ℝ) (p : ℝ≥0) : MemLp id p (resIgKernel α r₀) := by
  rw [resIgKernel_def]
  split_ifs
  · exact memLp_id_inverseGaussianMeasure _ _ p
  · exact memLp_dirac (by simp)

theorem integral_id_resIgKernel {α : ℝ} (hα : 0 ≤ α) (r₀ : ℝ) :
    ∫ x, x ∂resIgKernel α r₀ = α := by
  rw [resIgKernel_def]
  split_ifs with h
  · exact integral_id_inverseGaussianMeasure h.1 (sq_pos_of_pos (div_pos h.1 h.2))
  · simp [max_eq_left hα]

theorem integral_sq_resIgKernel {α r₀ : ℝ} (hα : 0 ≤ α) (hr₀ : 0 ≤ r₀) :
    ∫ x, x ^ 2 ∂resIgKernel α r₀ = r₀ ^ 2 * α + α ^ 2 := by
  rw [resIgKernel_def]
  split_ifs with h
  · have hlam : 0 < (α / r₀) ^ 2 := sq_pos_of_pos (div_pos h.1 h.2)
    have _ := isProbabilityMeasure_inverseGaussianMeasure h.1 hlam
    have hL2 := memLp_id_inverseGaussianMeasure α ((α / r₀) ^ 2) 2
    have hvar := variance_id_inverseGaussianMeasure h.1 hlam
    rw [variance_eq_sub hL2] at hvar
    simp only [Pi.pow_apply, id_eq, integral_id_inverseGaussianMeasure h.1 hlam] at hvar
    have hsq : ∫ x, x ^ 2 ∂inverseGaussianMeasure α ((α / r₀) ^ 2) =
        α ^ 3 / (α / r₀) ^ 2 + α ^ 2 := by linarith
    rw [hsq]; field_simp [h.1.ne', h.2.ne']
  · simp only [integral_dirac, max_eq_left hα]
    rcases not_and_or.mp h with hα' | hr'
    · have h0 : α = 0 := le_antisymm (not_lt.mp hα') hα; simp [h0]
    · have h0 : r₀ = 0 := le_antisymm (not_lt.mp hr') hr₀; simp [h0]

end ResIgKernel

section DiscreteResolventQuantities

/-- Deterministic baseline increment `G_0^R(t_{i+1}^n) - G_0^R(t_i^n)`. -/
@[expose, nolint defsWithUnderscore] def resG0Inc (G₀R : ℝ → ℝ) (T : ℝ) (n i : ℕ) : ℝ :=
  G₀R (stepGridPt T n (i + 1)) - G₀R (stepGridPt T n i)

theorem resG0Inc_def (G₀R : ℝ → ℝ) (T : ℝ) (n i : ℕ) :
    resG0Inc G₀R T n i = G₀R (stepGridPt T n (i + 1)) - G₀R (stepGridPt T n i) := rfl

/-- Resolvent iVi pre-intensity increment (Equation (4.4)):
`α_i^n = max( (G_0^R(t_{i+1}^n) - G_0^R(t_i^n)) + ∑_{j < i} r_{i-j}^n (N̂_j - ξ_j), 0 )`. -/
@[expose, nolint defsWithUnderscore] def resAlphaFun {Ω : Type*} (G₀R R : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (xi : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) : ℝ :=
  max (resG0Inc G₀R T n i + ∑ j ∈ Finset.range i,
    stepWeight R T n (i - j) * ((Nhat j ω : ℝ) - xi j ω)) 0

theorem resAlphaFun_def {Ω : Type*} (G₀R R : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (xi : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) :
    resAlphaFun G₀R R T n xi Nhat i ω =
      max (resG0Inc G₀R T n i + ∑ j ∈ Finset.range i,
        stepWeight R T n (i - j) * ((Nhat j ω : ℝ) - xi j ω)) 0 := rfl

theorem resAlphaFun_zero {Ω : Type*} (G₀R R : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (xi : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ) (ω : Ω) :
    resAlphaFun G₀R R T n xi Nhat 0 ω = max (resG0Inc G₀R T n 0) 0 := by
  simp [resAlphaFun_def]

theorem resAlphaFun_nonneg {Ω : Type*} (G₀R R : ℝ → ℝ) (T : ℝ) (n : ℕ)
    (xi : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ) (i : ℕ) (ω : Ω) :
    0 ≤ resAlphaFun G₀R R T n xi Nhat i ω := le_max_right _ _

/-- Resolvent residual increment (Equation (4.5)):
`Ẑ_{i,i+1}^n = N̂_{i,i+1}^n - ξ_i^n`. -/
@[expose, nolint defsWithUnderscore]
def resZhatFun {Ω : Type*} (Nhat : ℕ → Ω → ℕ) (xi : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (Nhat i ω : ℝ) - xi i ω

theorem resZhatFun_def {Ω : Type*} (Nhat : ℕ → Ω → ℕ) (xi : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    resZhatFun Nhat xi i ω = (Nhat i ω : ℝ) - xi i ω := rfl

/-- Resolvent integrated intensity increment (Equation (4.7)):
`Λ̂_{i,i+1}^n = (α_i^n + r_0^n N̂_{i,i+1}^n) / (1 + r_0^n)`. -/
@[expose, nolint defsWithUnderscore]
def resLamHatFun {Ω : Type*} (r₀ : ℝ) (alpha : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ)
    (i : ℕ) (ω : Ω) : ℝ :=
  (alpha i ω + r₀ * (Nhat i ω : ℝ)) / (1 + r₀)

theorem resLamHatFun_def {Ω : Type*} (r₀ : ℝ) (alpha : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ)
    (i : ℕ) (ω : Ω) :
    resLamHatFun r₀ alpha Nhat i ω = (alpha i ω + r₀ * (Nhat i ω : ℝ)) / (1 + r₀) := rfl

@[instance_reducible]
private def resNullSigmaAlg {Ω : Type*} (m : MeasurableSpace Ω) (P : Measure Ω) :
    MeasurableSpace Ω where
  MeasurableSet' s := MeasurableSet[m] s ∧ (P s = 0 ∨ P sᶜ = 0)
  measurableSet_empty := ⟨@MeasurableSet.empty Ω m, Or.inl measure_empty⟩
  measurableSet_compl s hs := ⟨hs.1.compl, by simpa only [compl_compl, or_comm] using hs.2⟩
  measurableSet_iUnion f hf := by
    refine ⟨@MeasurableSet.iUnion Ω ℕ m _ f fun i ↦ (hf i).1, ?_⟩
    by_cases h : ∀ i, P (f i) = 0
    · exact Or.inl (measure_iUnion_null h)
    · right; push Not at h; obtain ⟨i, hi⟩ := h
      rw [Set.compl_iUnion]
      exact measure_mono_null (Set.iInter_subset _ i) ((hf i).2.resolve_left hi)

private lemma resNullSigmaAlg_le {Ω : Type*} (m : MeasurableSpace Ω) (P : Measure Ω) :
    resNullSigmaAlg m P ≤ m := fun _ h ↦ h.1

private lemma resCondExp_sup_nullSigmaAlg_ae_eq {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀) (f : Ω → ℝ) :
    P[f | m₁ ⊔ resNullSigmaAlg m₀ P] =ᵐ[P] P[f | m₁] := by
  by_cases hf : Integrable f P
  · let C : MeasurableSpace Ω :=
      { MeasurableSet' := fun s ↦ MeasurableSet[m₀] s ∧ ∃ t, MeasurableSet[m₁] t ∧ s =ᵐ[P] t
        measurableSet_empty := ⟨@MeasurableSet.empty Ω m₀, ∅, @MeasurableSet.empty Ω m₁, .rfl⟩
        measurableSet_compl := fun s ⟨hs0, t, ht, hst⟩ ↦
          ⟨hs0.compl, tᶜ, ht.compl, hst.mono fun ω h ↦ by simp [Set.mem_compl_iff, h]⟩
        measurableSet_iUnion := fun s hs ↦ by
          refine ⟨@MeasurableSet.iUnion Ω ℕ m₀ _ s fun i ↦ (hs i).1, ?_⟩
          choose t ht hst using fun i ↦ (hs i).2
          refine ⟨⋃ i, t i, @MeasurableSet.iUnion Ω ℕ m₁ _ t ht, ?_⟩
          filter_upwards [ae_all_iff.mpr hst] with ω hω; simp [hω] }
    have hnullC : resNullSigmaAlg m₀ P ≤ C := by
      rintro s ⟨hs0, hs | hsc⟩
      · exact ⟨hs0, ∅, @MeasurableSet.empty Ω m₁, ae_eq_empty.mpr hs⟩
      · exact ⟨hs0, Set.univ, @MeasurableSet.univ Ω m₁, ae_eq_univ.mpr hsc⟩
    have hsupC : m₁ ⊔ resNullSigmaAlg m₀ P ≤ C :=
      sup_le (fun s hs ↦ ⟨hm₁ s hs, s, hs, .rfl⟩) hnullC
    have hle : m₁ ⊔ resNullSigmaAlg m₀ P ≤ m₀ := sup_le hm₁ (resNullSigmaAlg_le m₀ P)
    refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf
      (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_) ?_).symm
    · obtain ⟨_, t, ht, hst⟩ := hsupC s hs
      rw [setIntegral_congr_set hst, setIntegral_congr_set hst, setIntegral_condExp hm₁ hf ht]
    · exact ((stronglyMeasurable_condExp (m := m₁)).mono
        (le_sup_left : m₁ ≤ m₁ ⊔ resNullSigmaAlg m₀ P)).aestronglyMeasurable
  · simp only [condExp_of_not_integrable hf]; rfl

private lemma stepGridPt_floor_eq {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    ⌊(n : ℝ) * stepGridPt T n i / T⌋₊ = i := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : (n : ℝ) * stepGridPt T n i / T = (i : ℝ) := by
    simp only [stepGridPt_def]; field_simp [hT.ne', hn_ne]
  rw [heq, Nat.floor_natCast]

/-- Raw discrete-time filtration for the resolvent iVi scheme:
`ℱ̂_t^n = σ((ξ_i, N̂_{i,i+1}) : i < ⌊n t / T⌋₊)`. -/
@[expose, nolint defsWithUnderscore] def rawResFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) : Filtration ℝ m where
  seq t := ⨆ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊,
    MeasurableSpace.comap (xi i) inferInstance ⊔ MeasurableSpace.comap (Nhat i) inferInstance
  mono' _ _ hst := by
    refine iSup₂_mono' fun i hi ↦ ⟨i, ?_, le_rfl⟩
    rw [Finset.mem_range] at hi ⊢
    exact lt_of_lt_of_le hi (Nat.floor_mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)) hT.le))
  le' _ := iSup₂_le fun i _ ↦ sup_le (hxi i).comap_le (hNhat i).comap_le

theorem rawResFiltration_apply {Ω : Type*} [m : MeasurableSpace Ω]
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) :
    rawResFiltration xi hxi Nhat hNhat T hT n t =
      ⨆ i ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊,
        MeasurableSpace.comap (xi i) inferInstance ⊔ MeasurableSpace.comap (Nhat i) inferInstance :=
  rfl

lemma measurable_xi_rawResFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} {i : ℕ} (hi : i < ⌊(n : ℝ) * t / T⌋₊) :
    Measurable[rawResFiltration xi hxi Nhat hNhat T hT n t] (xi i) := by
  have hle : MeasurableSpace.comap (xi i) inferInstance ≤
      rawResFiltration xi hxi Nhat hNhat T hT n t :=
    le_sup_left.trans (le_iSup₂ (f := fun j (_ : j ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊) ↦
      MeasurableSpace.comap (xi j) inferInstance ⊔ MeasurableSpace.comap (Nhat j) inferInstance)
      i (Finset.mem_range.mpr hi))
  exact (Measurable.of_comap_le le_rfl).mono hle le_rfl

lemma measurable_Nhat_rawResFiltration {Ω : Type*} [m : MeasurableSpace Ω]
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    {T : ℝ} (hT : 0 < T) (n : ℕ) {t : ℝ} {i : ℕ} (hi : i < ⌊(n : ℝ) * t / T⌋₊) :
    Measurable[rawResFiltration xi hxi Nhat hNhat T hT n t] (Nhat i) := by
  have hle : MeasurableSpace.comap (Nhat i) inferInstance ≤
      rawResFiltration xi hxi Nhat hNhat T hT n t :=
    le_sup_right.trans (le_iSup₂ (f := fun j (_ : j ∈ Finset.range ⌊(n : ℝ) * t / T⌋₊) ↦
      MeasurableSpace.comap (xi j) inferInstance ⊔ MeasurableSpace.comap (Nhat j) inferInstance)
      i (Finset.mem_range.mpr hi))
  exact (Measurable.of_comap_le le_rfl).mono hle le_rfl

private lemma measurable_resAlphaFun_aux {Ω : Type*} [m_i : MeasurableSpace Ω]
    (G₀R R : ℝ → ℝ) (T : ℝ) (n i : ℕ) (xi : ℕ → Ω → ℝ) (Nhat : ℕ → Ω → ℕ)
    (hxi : ∀ j < i, Measurable (xi j)) (hN : ∀ j < i, Measurable (Nhat j)) :
    Measurable (resAlphaFun G₀R R T n xi Nhat i) := by
  rw [show resAlphaFun G₀R R T n xi Nhat i = fun ω ↦ max (resG0Inc G₀R T n i +
      ∑ j ∈ Finset.range i, stepWeight R T n (i - j) * ((Nhat j ω : ℝ) - xi j ω)) 0
    from funext fun _ ↦ rfl]
  refine Measurable.max (measurable_const.add
    (Finset.measurable_sum _ fun j hj ↦ ?_)) measurable_const
  have hji : j < i := Finset.mem_range.mp hj
  exact measurable_const.mul ((measurable_from_top.comp (hN j hji)).sub (hxi j hji))

lemma stronglyMeasurable_resAlphaFun {Ω : Type*} [m : MeasurableSpace Ω]
    (G₀R R : ℝ → ℝ) {T : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i)) (i : ℕ) :
    StronglyMeasurable[rawResFiltration xi hxi Nhat hNhat T hT n (stepGridPt T n i)]
      (resAlphaFun G₀R R T n xi Nhat i) := by
  have hfl : i ≤ ⌊(n : ℝ) * stepGridPt T n i / T⌋₊ := by
    rw [stepGridPt_floor_eq hT hn i]
  exact (measurable_resAlphaFun_aux (m_i := rawResFiltration xi hxi Nhat hNhat T hT n
      (stepGridPt T n i)) G₀R R T n i xi Nhat
    (fun j hj ↦ measurable_xi_rawResFiltration xi hxi Nhat hNhat hT n (hj.trans_le hfl))
    (fun j hj ↦ measurable_Nhat_rawResFiltration xi hxi Nhat hNhat hT n
      (hj.trans_le hfl))).stronglyMeasurable

/-- Null-augmented discrete-time filtration `ℱ_t^n` for the resolvent iVi scheme. -/
@[nolint defsWithUnderscore]
def resFiltration {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) : Filtration ℝ m where
  seq t := rawResFiltration xi hxi Nhat hNhat T hT n t ⊔ resNullSigmaAlg m P
  mono' _ _ hst := sup_le_sup_right ((rawResFiltration xi hxi Nhat hNhat T hT n).mono hst)
    (resNullSigmaAlg m P)
  le' t := sup_le ((rawResFiltration xi hxi Nhat hNhat T hT n).le t) (resNullSigmaAlg_le m P)

lemma rawResFiltration_le_resFiltration {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) :
    rawResFiltration xi hxi Nhat hNhat T hT n t ≤ resFiltration P xi hxi Nhat hNhat T hT n t :=
  le_sup_left

lemma condExp_resFiltration_ae_eq {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (xi : ℕ → Ω → ℝ) (hxi : ∀ i, Measurable (xi i))
    (Nhat : ℕ → Ω → ℕ) (hNhat : ∀ i, Measurable (Nhat i))
    (T : ℝ) (hT : 0 < T) (n : ℕ) (t : ℝ) (f : Ω → ℝ) :
    P[f | resFiltration P xi hxi Nhat hNhat T hT n t] =ᵐ[P]
      P[f | rawResFiltration xi hxi Nhat hNhat T hT n t] :=
  resCondExp_sup_nullSigmaAlg_ae_eq ((rawResFiltration xi hxi Nhat hNhat T hT n).le t) f

end DiscreteResolventQuantities

/-! ### 3. Resolvent iVi Scheme Structure, Conditional Moments, and Canonical Realization -/

section ResolventSchemeStructure

private lemma resSetLIntegral_comp_eq_of_condLaw {Ω β : Type*} {m₁ m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀)
    {Y : Ω → β} (hY : @Measurable Ω β m₀ _ Y)
    {κ : Ω → Measure β} (hκ_meas : @Measurable Ω (Measure β) m₁ _ κ)
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hlaw : ∀ A : Set β, MeasurableSet A →
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁] =ᵐ[P] fun ω ↦ (κ ω).real A)
    {g : β → ℝ≥0∞} (hg : Measurable g) {s : Set Ω} (hs : MeasurableSet[m₁] s) :
    ∫⁻ ω in s, g (Y ω) ∂P = ∫⁻ ω in s, (∫⁻ y, g y ∂(κ ω)) ∂P := by
  have hκ_amb : Measurable κ := hκ_meas.mono hm₁ le_rfl
  let κ_amb : Kernel Ω β := ⟨κ, hκ_amb⟩
  have hind : ∀ A : Set β, MeasurableSet A →
      ∫⁻ ω in s, A.indicator 1 (Y ω) ∂P = ∫⁻ ω in s, κ ω A ∂P := by
    intro A hA
    have h1 : Integrable (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) P :=
      (integrable_const (1 : ℝ)).indicator (hY hA)
    have h2 : Integrable (fun ω ↦ (κ ω).real A) P := by
      refine Integrable.of_bound
        (((Measure.measurable_coe hA).comp hκ_amb).ennreal_toReal.aestronglyMeasurable)
        1 (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one
    have hset : ∫ ω in s, A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P =
        ∫ ω in s, (κ ω).real A ∂P := by
      rw [← setIntegral_condExp hm₁ h1 hs]
      exact setIntegral_congr_ae (hm₁ s hs) ((hlaw A hA).mono fun ω hω _ ↦ hω)
    have hl1 : ∫⁻ ω in s, A.indicator 1 (Y ω) ∂P =
        ENNReal.ofReal (∫ ω in s, A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P) := by
      have hfun : (fun ω ↦ A.indicator (1 : β → ℝ≥0∞) (Y ω)) =
          fun ω ↦ ENNReal.ofReal (A.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) := by
        ext ω; by_cases hω : Y ω ∈ A <;> simp [hω]
      rw [setLIntegral_congr_fun (hm₁ s hs) (fun ω _ ↦ congrFun hfun ω),
        ← ofReal_integral_eq_lintegral_ofReal h1.integrableOn]
      exact ae_of_all _ fun ω ↦ by by_cases hω : Y ω ∈ A <;> simp [hω]
    have hl2 : ∫⁻ ω in s, κ ω A ∂P = ENNReal.ofReal (∫ ω in s, (κ ω).real A ∂P) := by
      have hfun : (fun ω ↦ κ ω A) = fun ω ↦ ENNReal.ofReal ((κ ω).real A) := by
        ext ω; exact (ENNReal.ofReal_toReal (measure_ne_top (κ ω) A)).symm
      rw [setLIntegral_congr_fun (hm₁ s hs) (fun ω _ ↦ congrFun hfun ω),
        ← ofReal_integral_eq_lintegral_ofReal h2.integrableOn]
      exact ae_of_all _ fun _ ↦ measureReal_nonneg
    rw [hl1, hset, hl2]
  have hsimple : ∀ φ : SimpleFunc β ℝ≥0∞,
      ∫⁻ ω in s, φ (Y ω) ∂P = ∫⁻ ω in s, (∫⁻ y, φ y ∂(κ ω)) ∂P := fun φ ↦
    SimpleFunc.induction (motive := fun φ ↦
        ∫⁻ ω in s, φ (Y ω) ∂P = ∫⁻ ω in s, (∫⁻ y, φ y ∂(κ ω)) ∂P)
      (fun c A hA ↦ by
        simp only [SimpleFunc.const_zero, SimpleFunc.coe_piecewise, SimpleFunc.coe_const,
          FunLike.coe_zero, Set.piecewise_eq_indicator]
        have h_eq1 : (fun ω ↦ A.indicator (Function.const β c) (Y ω)) =
            fun ω ↦ c * A.indicator 1 (Y ω) := by
          ext ω; by_cases h : Y ω ∈ A <;> simp [h]
        have h_eq2 : (fun ω ↦ ∫⁻ y, A.indicator (Function.const β c) y ∂(κ ω)) =
            fun ω ↦ c * κ ω A := by
          ext ω; rw [lintegral_indicator hA]; simp [Function.const]
        have hm1 : Measurable fun ω ↦ A.indicator (1 : β → ℝ≥0∞) (Y ω) :=
          ((measurable_indicator_const_iff 1).mpr hA).comp hY
        rw [h_eq1, h_eq2, lintegral_const_mul c hm1, hind A hA]
        exact (lintegral_const_mul c ((Measure.measurable_coe hA).comp hκ_amb)).symm)
      (fun φ₁ φ₂ _ h1 h2 ↦ by
        have hmφ₁ : Measurable fun ω ↦ φ₁ (Y ω) := φ₁.measurable.comp hY
        simp only [FunLike.coe_add, Pi.add_apply]
        rw [lintegral_add_left hmφ₁]
        have h_inner : (fun ω ↦ ∫⁻ y, φ₁ y + φ₂ y ∂(κ ω)) =
            fun ω ↦ (∫⁻ y, φ₁ y ∂(κ ω)) + ∫⁻ y, φ₂ y ∂(κ ω) := by
          ext ω; exact lintegral_add_left φ₁.measurable _
        have h_left : Measurable fun ω ↦ ∫⁻ y, φ₁ y ∂(κ ω) :=
          φ₁.measurable.lintegral_kernel (κ := κ_amb)
        rw [h_inner, lintegral_add_left h_left, h1, h2]) φ
  let F := SimpleFunc.eapprox g
  have hF_sup : ∀ y, ⨆ k, F k y = g y := SimpleFunc.iSup_eapprox_apply hg
  have hL : ∫⁻ ω in s, g (Y ω) ∂P = ⨆ k, ∫⁻ ω in s, F k (Y ω) ∂P := by
    have hfun : (fun ω ↦ g (Y ω)) = fun ω ↦ ⨆ k, F k (Y ω) := funext fun ω ↦ (hF_sup (Y ω)).symm
    conv_lhs => rw [hfun]
    exact lintegral_iSup (fun k ↦ (F k).measurable.comp hY)
      (fun _ _ hij ω ↦ SimpleFunc.monotone_eapprox g hij (Y ω))
  have hR : ∫⁻ ω in s, (∫⁻ y, g y ∂(κ ω)) ∂P =
      ⨆ k, ∫⁻ ω in s, (∫⁻ y, F k y ∂(κ ω)) ∂P := by
    have h1 : ∀ ω, ∫⁻ y, g y ∂(κ ω) = ⨆ k, ∫⁻ y, F k y ∂(κ ω) := fun ω ↦ by
      have : g = fun y ↦ ⨆ k, F k y := funext fun y ↦ (hF_sup y).symm
      conv_lhs => rw [this]
      exact lintegral_iSup (fun k ↦ (F k).measurable)
        (fun _ _ hij y ↦ SimpleFunc.monotone_eapprox g hij y)
    simp_rw [h1]
    exact lintegral_iSup (fun k ↦ (F k).measurable.lintegral_kernel (κ := κ_amb))
      (fun _ _ hij ω ↦ lintegral_mono fun y ↦ SimpleFunc.monotone_eapprox g hij y)
  rw [hL, hR]; exact iSup_congr fun k ↦ hsimple (F k)

private lemma resIntegrable_comp_iff_of_condLaw_nonneg {Ω β : Type*}
    {m₁ m₀ : MeasurableSpace Ω} [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P]
    (hm₁ : m₁ ≤ m₀) {Y : Ω → β} (hY : @Measurable Ω β m₀ _ Y)
    {κ : Ω → Measure β} (hκ_meas : @Measurable Ω (Measure β) m₁ _ κ)
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hlaw : ∀ A : Set β, MeasurableSet A →
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁] =ᵐ[P] fun ω ↦ (κ ω).real A)
    {g : β → ℝ} (hg : Measurable g) (hg_nonneg : ∀ y, 0 ≤ g y) (hg_κ : ∀ ω, Integrable g (κ ω)) :
    Integrable (fun ω ↦ g (Y ω)) P ↔ Integrable (fun ω ↦ ∫ y, g y ∂(κ ω)) P := by
  have hm_comp : Measurable fun ω ↦ g (Y ω) := hg.comp hY
  let κ_amb : Kernel Ω β := ⟨κ, hκ_meas.mono hm₁ le_rfl⟩
  have hm_int : Measurable fun ω ↦ ∫ y, g y ∂(κ ω) :=
    (hg.stronglyMeasurable.integral_kernel (κ := κ_amb)).measurable
  have h_eq : ∫⁻ ω, ‖g (Y ω)‖ₑ ∂P = ∫⁻ ω, ‖∫ y, g y ∂(κ ω)‖ₑ ∂P := by
    have he1 : ∫⁻ ω, ‖g (Y ω)‖ₑ ∂P = ∫⁻ ω, ENNReal.ofReal (g (Y ω)) ∂P :=
      lintegral_congr fun ω ↦ Real.eNorm_of_nonneg (hg_nonneg (Y ω))
    have he2 : ∫⁻ ω, ‖∫ y, g y ∂(κ ω)‖ₑ ∂P =
        ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (g y) ∂(κ ω)) ∂P := lintegral_congr fun ω ↦ by
      rw [Real.eNorm_of_nonneg (integral_nonneg hg_nonneg),
        ofReal_integral_eq_lintegral_ofReal (hg_κ ω) (ae_of_all _ hg_nonneg)]
    rw [he1, he2, ← Measure.restrict_univ (μ := P)]
    exact resSetLIntegral_comp_eq_of_condLaw hm₁ hY hκ_meas hlaw hg.ennreal_ofReal .univ
  simp only [Integrable, hm_comp.aestronglyMeasurable, hm_int.aestronglyMeasurable,
    HasFiniteIntegral, h_eq, true_and]

private lemma resStronglyMeasurable_integral_kernel {Ω β : Type*} [m₁ : MeasurableSpace Ω]
    [MeasurableSpace β] (κ : Ω → Measure β) (hκ : @Measurable Ω (Measure β) m₁ _ κ)
    {h : β → ℝ} (hh : Measurable h) :
    StronglyMeasurable[m₁] (fun ω ↦ ∫ y, h y ∂(κ ω)) :=
  let κ' : Kernel Ω β := ⟨κ, hκ⟩
  hh.stronglyMeasurable.integral_kernel (κ := κ')

private lemma resCondExp_comp_ae_eq_of_condLaw {Ω β : Type*} {m₁ m₀ : MeasurableSpace Ω}
    [MeasurableSpace β] {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀)
    {Y : Ω → β} (hY : @Measurable Ω β m₀ _ Y)
    {κ : Ω → Measure β} (hκ_meas : @Measurable Ω (Measure β) m₁ _ κ)
    [∀ ω, IsProbabilityMeasure (κ ω)]
    (hlaw : ∀ A : Set β, MeasurableSet A →
      P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁] =ᵐ[P] fun ω ↦ (κ ω).real A)
    {g : β → ℝ} (hg : Measurable g) (hg_κ : ∀ ω, Integrable g (κ ω))
    (hgY : Integrable (fun ω ↦ g (Y ω)) P) :
    P[fun ω ↦ g (Y ω) | m₁] =ᵐ[P] fun ω ↦ ∫ y, g y ∂(κ ω) := by
  let gpos : β → ℝ := fun y ↦ max (g y) 0
  let gneg : β → ℝ := fun y ↦ max (-g y) 0
  have hnonneg_cond {h : β → ℝ} (hh : Measurable h) (hh_nonneg : ∀ y, 0 ≤ h y)
      (hh_κ : ∀ ω, Integrable h (κ ω)) (hhY : Integrable (fun ω ↦ h (Y ω)) P) :
      P[fun ω ↦ h (Y ω) | m₁] =ᵐ[P] fun ω ↦ ∫ y, h y ∂(κ ω) := by
    have hm_int_m1 : StronglyMeasurable[m₁] (fun ω ↦ ∫ y, h y ∂(κ ω)) :=
      resStronglyMeasurable_integral_kernel (m₁ := m₁) κ hκ_meas hh
    have h_int : Integrable (fun ω ↦ ∫ y, h y ∂(κ ω)) P :=
      (resIntegrable_comp_iff_of_condLaw_nonneg hm₁ hY hκ_meas hlaw hh hh_nonneg hh_κ).mp hhY
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hhY (fun _ _ _ ↦ h_int.integrableOn)
      (fun s hs _ ↦ ?_) ⟨_, hm_int_m1, ae_eq_refl _⟩).symm
    have h1 : 0 ≤ ∫ ω in s, ∫ y, h y ∂(κ ω) ∂P :=
      setIntegral_nonneg (hm₁ s hs) fun ω _ ↦ integral_nonneg hh_nonneg
    have h2 : 0 ≤ ∫ ω in s, h (Y ω) ∂P :=
      setIntegral_nonneg (hm₁ s hs) fun ω _ ↦ hh_nonneg (Y ω)
    rw [← ENNReal.ofReal_eq_ofReal_iff h1 h2,
      ofReal_integral_eq_lintegral_ofReal h_int.integrableOn
        (ae_of_all _ fun ω ↦ integral_nonneg hh_nonneg),
      ofReal_integral_eq_lintegral_ofReal hhY.integrableOn
        (ae_of_all _ fun ω ↦ hh_nonneg (Y ω)),
      resSetLIntegral_comp_eq_of_condLaw hm₁ hY hκ_meas hlaw hh.ennreal_ofReal hs]
    exact lintegral_congr fun ω ↦ ofReal_integral_eq_lintegral_ofReal (hh_κ ω)
      (ae_of_all _ hh_nonneg)
  have hpos_ae := hnonneg_cond (hg.max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun ω ↦ (hg_κ ω).pos_part) hgY.pos_part
  have hneg_ae := hnonneg_cond (hg.neg.max measurable_const) (fun _ ↦ le_max_right _ _)
    (fun ω ↦ (hg_κ ω).neg_part) hgY.neg_part
  have hsub_ae : P[fun ω ↦ g (Y ω) | m₁] =ᵐ[P]
      P[fun ω ↦ gpos (Y ω) | m₁] - P[fun ω ↦ gneg (Y ω) | m₁] := by
    have hfun : (fun ω ↦ g (Y ω)) = (fun ω ↦ gpos (Y ω)) - (fun ω ↦ gneg (Y ω)) := by
      ext ω; exact (max_zero_sub_max_neg_zero_eq_self (g (Y ω))).symm
    rw [hfun]; exact condExp_sub hgY.pos_part hgY.neg_part m₁
  filter_upwards [hsub_ae, hpos_ae, hneg_ae] with ω hsub hp hn
  have heq : ∫ y, g y ∂(κ ω) = (∫ y, gpos y ∂(κ ω)) - ∫ y, gneg y ∂(κ ω) := by
    rw [← integral_sub (hg_κ ω).pos_part (hg_κ ω).neg_part]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (max_zero_sub_max_neg_zero_eq_self (g y)).symm)
  change P[fun ω ↦ gpos (Y ω) | m₁] ω = ∫ y, gpos y ∂(κ ω) at hp
  change P[fun ω ↦ gneg (Y ω) | m₁] ω = ∫ y, gneg y ∂(κ ω) at hn
  rw [hsub, Pi.sub_apply, hp, hn, heq]

private lemma condExp_mul_of_sm_sup {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    (m₁ : MeasurableSpace Ω) {f g : Ω → ℝ}
    (hf : StronglyMeasurable[m₁] f) (hfg : Integrable (f * g) P) (hg : Integrable g P) :
    P[f * g | m₁] =ᵐ[P] f * P[g | m₁] :=
  condExp_mul_of_stronglyMeasurable_left hf hfg hg

private lemma condExp_self_of_sm_sup {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (m₁ : MeasurableSpace Ω) (hm₁ : m₁ ≤ m₀) {f : Ω → ℝ}
    (hf : StronglyMeasurable[m₁] f) (hfi : Integrable f P) :
    P[f | m₁] =ᵐ[P] f :=
  (condExp_of_stronglyMeasurable hm₁ hf hfi).eventuallyEq

/-- Abstract resolvent Hawkes iVi simulation scheme (Algorithm 4) on a probability
space `(Ω, m, P)` for time horizon `T > 0`, `L¹` resolvent `R` with `0 < r_0^n`, baseline
integrated intensity `G_0^R`, and `n ≥ 1` steps. -/
structure ResolventIviScheme {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω)
    (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ) [IsProbabilityMeasure P] where
  hT : 0 < T
  hR_int : IntegrableOn R (Ioc 0 T)
  hn : 1 ≤ n
  hr0 : 0 ≤ stepWeight R T n 0
  /-- Auxiliary Inverse Gaussian step increments `ξ_i^n` in Algorithm 4. -/
  xi : ℕ → Ω → ℝ
  measurable_xi : ∀ i, Measurable (xi i)
  /-- Discrete Poisson jump increments `N̂_{i,i+1}^n` in Algorithm 4. -/
  Nhat : ℕ → Ω → ℕ
  measurable_Nhat : ∀ i, Measurable (Nhat i)
  condLaw_xi : ∀ i : ℕ, ∀ A : Set ℝ, MeasurableSet A →
    P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (xi i ω) |
      rawResFiltration xi measurable_xi Nhat measurable_Nhat T hT n (stepGridPt T n i)] =ᵐ[P]
      fun ω ↦ (resIgKernel (resAlphaFun G₀R R T n xi Nhat i ω) (stepWeight R T n 0)).real A
  condLaw_Nhat : ∀ i : ℕ, ∀ B : Set ℕ, MeasurableSet B →
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Nhat i ω) |
      rawResFiltration xi measurable_xi Nhat measurable_Nhat T hT n (stepGridPt T n i) ⊔
        MeasurableSpace.comap (xi i) inferInstance] =ᵐ[P]
      fun ω ↦ (poissonMeasure (xi i ω).toNNReal).real B

attribute [nolint defsWithUnderscore] ResolventIviScheme.xi ResolventIviScheme.Nhat

namespace ResolventIviScheme

section Moments

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {G₀R R : ℝ → ℝ} {n : ℕ}
  [IsProbabilityMeasure P] (S : ResolventIviScheme P T G₀R R n)

/-- Raw filtration generated by the resolvent scheme increments `(ξ, N̂)`. -/
@[nolint defsWithUnderscore]
def rawFiltration : Filtration ℝ m :=
  rawResFiltration S.xi S.measurable_xi S.Nhat S.measurable_Nhat T S.hT n

/-- Null-augmented filtration of the resolvent scheme. -/
@[nolint defsWithUnderscore]
def filtration : Filtration ℝ m :=
  resFiltration P S.xi S.measurable_xi S.Nhat S.measurable_Nhat T S.hT n

/-- Predictable step drift `α_i^n` (Equation (4.4)) of the resolvent scheme. -/
@[nolint defsWithUnderscore]
def alpha (i : ℕ) (ω : Ω) : ℝ := resAlphaFun G₀R R T n S.xi S.Nhat i ω

/-- Compensated step increment `Ẑ_{i,i+1}^n = N̂_{i,i+1}^n - ξ_i^n`. -/
@[nolint defsWithUnderscore]
def Zhat (i : ℕ) (ω : Ω) : ℝ := resZhatFun S.Nhat S.xi i ω

/-- Step intensity increment `Λ̂_{i,i+1}^n` (Equation (4.7)) of the resolvent scheme. -/
@[nolint defsWithUnderscore]
def lamHat (i : ℕ) (ω : Ω) : ℝ := resLamHatFun (stepWeight R T n 0) S.alpha S.Nhat i ω

lemma alpha_nonneg (i : ℕ) (ω : Ω) : 0 ≤ S.alpha i ω :=
  resAlphaFun_nonneg G₀R R T n S.xi S.Nhat i ω

lemma measurable_alpha (i : ℕ) : Measurable (S.alpha i) :=
  (stronglyMeasurable_resAlphaFun G₀R R S.hT S.hn S.xi S.measurable_xi S.Nhat
    S.measurable_Nhat i).measurable.mono (S.rawFiltration.le _) le_rfl

lemma stronglyMeasurable_alpha_raw (i : ℕ) :
    StronglyMeasurable[S.rawFiltration (stepGridPt T n i)] (S.alpha i) :=
  stronglyMeasurable_resAlphaFun G₀R R S.hT S.hn S.xi S.measurable_xi S.Nhat S.measurable_Nhat i

lemma ae_nonneg_xi (i : ℕ) : ∀ᵐ ω ∂P, 0 ≤ S.xi i ω := by
  have h1 := S.condLaw_xi i (Iio 0) measurableSet_Iio
  have h_zero : (fun ω ↦ (resIgKernel (S.alpha i ω) (stepWeight R T n 0)).real (Iio 0)) = 0 := by
    ext ω; rw [Pi.zero_apply, measureReal_def]
    have hnull : resIgKernel (S.alpha i ω) (stepWeight R T n 0) (Iio 0) = 0 :=
      measure_mono_null (fun _ hx ↦ not_le.mpr hx) (ae_nonneg_resIgKernel _ _)
    simp [hnull]
  have hint := integral_condExp (S.rawFiltration.le (stepGridPt T n i))
    (f := fun ω ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (S.xi i ω)) (μ := P)
  have h0 : ∫ ω, (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (S.xi i ω) ∂P = 0 := by
    rw [← hint]
    change ∫ ω, P[fun ω ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (S.xi i ω) |
      rawResFiltration S.xi S.measurable_xi S.Nhat S.measurable_Nhat T S.hT n
        (stepGridPt T n i)] ω ∂P = 0
    rw [integral_congr_ae (h1.trans (ae_of_all _ fun ω ↦ congrFun h_zero ω))]; simp
  have hind_nn : 0 ≤ᵐ[P] fun ω ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (S.xi i ω) :=
    ae_of_all _ fun ω ↦ by by_cases h : S.xi i ω < 0 <;> simp [h]
  have hind_int : Integrable (fun ω ↦ (Iio (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (S.xi i ω)) P :=
    (integrable_const (1 : ℝ)).indicator ((S.measurable_xi i) measurableSet_Iio)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hind_nn hind_int).mp h0] with ω hω
  by_contra hlt; push Not at hlt; simp [hlt] at hω

/-- Inductive `L²` integrability of `S.xi i`, `S.Nhat i`, and `S.alpha i` for all steps `i`. -/
theorem memLp_two_xi_and_Nhat (i : ℕ) :
    MemLp (S.xi i) 2 P ∧ MemLp (fun ω ↦ (S.Nhat i ω : ℝ)) 2 P ∧ MemLp (S.alpha i) 2 P := by
  induction i using Nat.strong_induction_on with
  | ind k ih =>
    have hα_L2 : MemLp (S.alpha k) 2 P := by
      have hsum_range : ∀ m ≤ k, MemLp (fun ω ↦ ∑ j ∈ Finset.range m,
          stepWeight R T n (k - j) * ((S.Nhat j ω : ℝ) - S.xi j ω)) 2 P := by
        intro m hm
        induction m with
        | zero => simp
        | succ m' ihm =>
          have h_eq : (fun ω ↦ ∑ j ∈ Finset.range (m' + 1),
              stepWeight R T n (k - j) * ((S.Nhat j ω : ℝ) - S.xi j ω)) =
              (fun ω ↦ ∑ j ∈ Finset.range m',
                stepWeight R T n (k - j) * ((S.Nhat j ω : ℝ) - S.xi j ω)) +
              (fun ω ↦ stepWeight R T n (k - m') * ((S.Nhat m' ω : ℝ) - S.xi m' ω)) := by
            ext ω; simp [Finset.sum_range_succ]
          rw [h_eq]
          exact (ihm (Nat.le_of_succ_le hm)).add
            (((ih m' hm).2.1.sub (ih m' hm).1).const_mul _)
      have hsum : MemLp (fun ω ↦ resG0Inc G₀R T n k +
          ∑ j ∈ Finset.range k, stepWeight R T n (k - j) * ((S.Nhat j ω : ℝ) - S.xi j ω)) 2 P :=
        (memLp_const _).add (hsum_range k le_rfl)
      have hmeas : AEStronglyMeasurable (S.alpha k) P := (S.measurable_alpha k).aestronglyMeasurable
      refine hsum.mono hmeas (ae_of_all _ fun ω ↦ ?_)
      simp only [alpha, resAlphaFun_def, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hα_L1 : Integrable (S.alpha k) P := hα_L2.integrable one_le_two
    have hα_sq_L1 : Integrable (fun ω ↦ (S.alpha k ω) ^ 2) P := hα_L2.integrable_sq
    let κ : Ω → Measure ℝ := fun ω ↦ resIgKernel (S.alpha k ω) (stepWeight R T n 0)
    have _ (ω : Ω) : IsProbabilityMeasure (κ ω) := isProbabilityMeasure_resIgKernel _ _
    have hκ_meas : @Measurable Ω (Measure ℝ)
        (S.rawFiltration (stepGridPt T n k)) _ κ :=
      (measurable_resIgKernel_left _).comp (S.stronglyMeasurable_alpha_raw k).measurable
    have hxi_sq_int : Integrable (fun ω ↦ (S.xi k ω) ^ 2) P := by
      refine (resIntegrable_comp_iff_of_condLaw_nonneg (S.rawFiltration.le _)
        (S.measurable_xi k) hκ_meas (S.condLaw_xi k) (measurable_id.pow_const 2)
        (fun _ ↦ sq_nonneg _) (fun ω ↦ (memLp_id_resIgKernel _ _ 2).integrable_sq)).mpr ?_
      refine ((hα_L1.const_mul (stepWeight R T n 0 ^ 2)).add hα_sq_L1).congr
        (ae_of_all _ fun ω ↦ ?_)
      exact (integral_sq_resIgKernel (S.alpha_nonneg k ω) S.hr0).symm
    have hxi_L2 : MemLp (S.xi k) 2 P :=
      (memLp_two_iff_integrable_sq (S.measurable_xi k).aestronglyMeasurable).mpr hxi_sq_int
    have hxi_L1 : Integrable (S.xi k) P := hxi_L2.integrable one_le_two
    have hm₁_le : S.rawFiltration (stepGridPt T n k) ⊔
        MeasurableSpace.comap (S.xi k) inferInstance ≤ m :=
      sup_le (S.rawFiltration.le _) (S.measurable_xi k).comap_le
    let κN : Ω → Measure ℕ := fun ω ↦ poissonMeasure (S.xi k ω).toNNReal
    have hκN_meas : @Measurable Ω (Measure ℕ)
        (S.rawFiltration (stepGridPt T n k) ⊔ MeasurableSpace.comap (S.xi k) inferInstance) _ κN :=
      (measurable_poissonMeasure.comp measurable_real_toNNReal).comp
        ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
    have hN_sq_L1 : Integrable (fun ω ↦ (S.Nhat k ω : ℝ) ^ 2) P := by
      refine (resIntegrable_comp_iff_of_condLaw_nonneg hm₁_le (S.measurable_Nhat k) hκN_meas
        (S.condLaw_Nhat k) (measurable_from_top.pow_const 2) (fun _ ↦ sq_nonneg _)
        (fun ω ↦ ?_)).mpr ?_
      · exact ((memLp_id_map_cast_poissonMeasure (S.xi k ω).toNNReal 2).integrable_sq
          |>.comp_measurable measurable_from_top).congr (ae_of_all _ fun _ ↦ rfl)
      · have heq : (fun ω ↦ ∫ y : ℕ, (y : ℝ) ^ 2 ∂κN ω) =ᵐ[P]
            fun ω ↦ (S.xi k ω) ^ 2 + S.xi k ω := by
          filter_upwards [S.ae_nonneg_xi k] with ω hω
          have hm : ∫ x : ℝ, x ^ 2 ∂(poissonMeasure (S.xi k ω).toNNReal).map (Nat.cast : ℕ → ℝ) =
              ((S.xi k ω).toNNReal : ℝ) ^ 2 + ((S.xi k ω).toNNReal : ℝ) :=
            integral_sq_map_cast_poissonMeasure (S.xi k ω).toNNReal
          rw [integral_map Measurable.of_discrete.aemeasurable
            (continuous_pow 2).aestronglyMeasurable] at hm
          simpa only [Real.coe_toNNReal _ hω] using hm
        exact (hxi_sq_int.add hxi_L1).congr heq.symm
    exact ⟨hxi_L2, (memLp_two_iff_integrable_sq
      (measurable_from_top.comp (S.measurable_Nhat k)).aestronglyMeasurable).mpr hN_sq_L1, hα_L2⟩

lemma integrable_xi (i : ℕ) : Integrable (S.xi i) P :=
  (S.memLp_two_xi_and_Nhat i).1.integrable one_le_two

lemma integrable_Nhat (i : ℕ) : Integrable (fun ω ↦ (S.Nhat i ω : ℝ)) P :=
  (S.memLp_two_xi_and_Nhat i).2.1.integrable one_le_two

lemma integrable_alpha (i : ℕ) : Integrable (S.alpha i) P :=
  (S.memLp_two_xi_and_Nhat i).2.2.integrable one_le_two

/-- One-step conditional mean `E[ξ_i | ℱ_{t_i^n}^n] = α_i^n`. -/
theorem condExp_xi_ae_eq_alpha (i : ℕ) :
    P[S.xi i | S.filtration (stepGridPt T n i)] =ᵐ[P] S.alpha i := by
  refine (condExp_resFiltration_ae_eq P S.xi S.measurable_xi S.Nhat S.measurable_Nhat
    T S.hT n (stepGridPt T n i) (S.xi i)).trans ?_
  let κ : Ω → Measure ℝ := fun ω ↦ resIgKernel (S.alpha i ω) (stepWeight R T n 0)
  have _ (ω : Ω) : IsProbabilityMeasure (κ ω) := isProbabilityMeasure_resIgKernel _ _
  have hκ_meas : @Measurable Ω (Measure ℝ) (S.rawFiltration (stepGridPt T n i)) _ κ :=
    (measurable_resIgKernel_left _).comp (S.stronglyMeasurable_alpha_raw i).measurable
  refine (resCondExp_comp_ae_eq_of_condLaw (S.rawFiltration.le _) (S.measurable_xi i) hκ_meas
    (S.condLaw_xi i) measurable_id (fun ω ↦ (memLp_id_resIgKernel _ _ 1).integrable le_rfl)
    (S.integrable_xi i)).trans ?_
  exact ae_of_all _ fun ω ↦ integral_id_resIgKernel (S.alpha_nonneg i ω) (stepWeight R T n 0)

/-- One-step conditional mean `E[N̂_{i,i+1}^n | ℱ_{t_i^n}^n ⊔ σ(ξ_i^n)] = ξ_i^n`. -/
theorem condExp_Nhat_sup_xi_ae_eq (i : ℕ) :
    P[fun ω ↦ (S.Nhat i ω : ℝ) |
      S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance] =ᵐ[P]
      S.xi i := by
  have hm₁_le : S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance ≤
      m := sup_le (S.rawFiltration.le _) (S.measurable_xi i).comap_le
  let κN : Ω → Measure ℕ := fun ω ↦ poissonMeasure (S.xi i ω).toNNReal
  have hκN_meas : @Measurable Ω (Measure ℕ)
      (S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance) _ κN :=
    (measurable_poissonMeasure.comp measurable_real_toNNReal).comp
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
  refine (resCondExp_comp_ae_eq_of_condLaw hm₁_le (S.measurable_Nhat i) hκN_meas
    (S.condLaw_Nhat i) measurable_from_top
    (fun ω ↦ (memLp_id_map_cast_poissonMeasure _ 1).integrable le_rfl |>.comp_measurable
      measurable_from_top) (S.integrable_Nhat i)).trans ?_
  filter_upwards [S.ae_nonneg_xi i] with ω hω
  change ∫ y : ℕ, (y : ℝ) ∂poissonMeasure (S.xi i ω).toNNReal = S.xi i ω
  rw [integral_natCast_poissonMeasure, Real.coe_toNNReal _ hω]

/-- One-step conditional mean `E[N̂_{i,i+1}^n | ℱ_{t_i^n}^n] = α_i^n`. -/
theorem condExp_Nhat_ae_eq_alpha (i : ℕ) :
    P[fun ω ↦ (S.Nhat i ω : ℝ) | S.filtration (stepGridPt T n i)] =ᵐ[P] S.alpha i := by
  refine (condExp_resFiltration_ae_eq P S.xi S.measurable_xi S.Nhat S.measurable_Nhat
    T S.hT n (stepGridPt T n i) _).trans ?_
  have hle : S.rawFiltration (stepGridPt T n i) ≤
      S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance :=
    le_sup_left
  have hm₁ : S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance ≤
      m := sup_le (S.rawFiltration.le _) (S.measurable_xi i).comap_le
  have htw := condExp_condExp_of_le hle hm₁ (f := fun ω ↦ (S.Nhat i ω : ℝ)) (μ := P)
  refine htw.symm.trans ((condExp_congr_ae (S.condExp_Nhat_sup_xi_ae_eq i)).trans ?_)
  exact (condExp_resFiltration_ae_eq P S.xi S.measurable_xi S.Nhat S.measurable_Nhat
    T S.hT n (stepGridPt T n i) (S.xi i)).symm.trans (S.condExp_xi_ae_eq_alpha i)

/-- Martingale-difference property `E[Ẑ_{i,i+1}^n | ℱ_{t_i^n}^n] = 0` for
`Ẑ_{i,i+1}^n = N̂_{i,i+1}^n - ξ_i^n`. -/
theorem condExp_Zhat_ae_eq_zero (i : ℕ) :
    P[S.Zhat i | S.filtration (stepGridPt T n i)] =ᵐ[P] 0 := by
  have hfun : S.Zhat i = (fun ω ↦ (S.Nhat i ω : ℝ)) - S.xi i := rfl
  rw [hfun]
  filter_upwards [condExp_sub (S.integrable_Nhat i) (S.integrable_xi i)
      (S.filtration (stepGridPt T n i)),
    S.condExp_Nhat_ae_eq_alpha i, S.condExp_xi_ae_eq_alpha i] with ω hs hN hx
  simp [hs, hN, hx]

/-- Exact one-step conditional mean of the resolvent intensity increment:
`E[Λ̂_{i,i+1}^n | ℱ_{t_i^n}^n] = α_i^n`. -/
theorem condExp_lamHat_ae_eq_alpha (i : ℕ) :
    P[S.lamHat i | S.filtration (stepGridPt T n i)] =ᵐ[P] S.alpha i := by
  let r₀ := stepWeight R T n 0
  have hr0_ne : 1 + r₀ ≠ 0 := by linarith [S.hr0]
  have hfun : S.lamHat i = (1 / (1 + r₀)) • (S.alpha i + r₀ • fun ω ↦ (S.Nhat i ω : ℝ)) := by
    ext ω; simp [lamHat, resLamHatFun, r₀]; ring
  rw [hfun]
  have hadd : P[S.alpha i + r₀ • fun ω ↦ (S.Nhat i ω : ℝ) | S.filtration (stepGridPt T n i)] =ᵐ[P]
      P[S.alpha i | S.filtration (stepGridPt T n i)] +
        r₀ • P[fun ω ↦ (S.Nhat i ω : ℝ) | S.filtration (stepGridPt T n i)] :=
    (condExp_add (S.integrable_alpha i) ((S.integrable_Nhat i).smul r₀) _).trans
      (EventuallyEq.add .rfl (condExp_smul r₀ _ _))
  have hα_self : P[S.alpha i | S.filtration (stepGridPt T n i)] =ᵐ[P] S.alpha i :=
    (condExp_of_stronglyMeasurable (S.filtration.le _)
      ((S.stronglyMeasurable_alpha_raw i).mono le_sup_left) (S.integrable_alpha i)).eventuallyEq
  filter_upwards [condExp_smul (1 / (1 + r₀))
      (S.alpha i + r₀ • fun ω ↦ (S.Nhat i ω : ℝ)) (S.filtration (stepGridPt T n i)),
    hadd, hα_self, S.condExp_Nhat_ae_eq_alpha i] with ω hsm ha hα hN
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply] at hsm ha
  rw [hsm, ha, hα, hN]
  field_simp [hr0_ne]

/-- Exact one-step conditional second moment of the residual `Ẑ_{i,i+1}^n = N̂_{i,i+1}^n - ξ_i^n`:
`E[(Ẑ_{i,i+1}^n)^2 | ℱ_{t_i^n}^n] = α_i^n`. -/
theorem condExp_Zhat_sq_ae_eq_alpha (i : ℕ) :
    P[fun ω ↦ (S.Zhat i ω) ^ 2 | S.filtration (stepGridPt T n i)] =ᵐ[P] S.alpha i := by
  have hm₁_le : S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance ≤
      m := sup_le (S.rawFiltration.le _) (S.measurable_xi i).comap_le
  let κN : Ω → Measure ℕ := fun ω ↦ poissonMeasure (S.xi i ω).toNNReal
  have hκN_meas : @Measurable Ω (Measure ℕ)
      (S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance) _ κN :=
    (measurable_poissonMeasure.comp measurable_real_toNNReal).comp
      ((Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl)
  have hN_sq_int : Integrable (fun ω ↦ (S.Nhat i ω : ℝ) ^ 2) P :=
    (S.memLp_two_xi_and_Nhat i).2.1.integrable_sq
  have hxi_sq_int : Integrable (fun ω ↦ (S.xi i ω) ^ 2) P :=
    (S.memLp_two_xi_and_Nhat i).1.integrable_sq
  have hprod_int : Integrable (fun ω ↦ S.xi i ω * (S.Nhat i ω : ℝ)) P :=
    (S.memLp_two_xi_and_Nhat i).1.integrable_mul (S.memLp_two_xi_and_Nhat i).2.1
  have hN_sq_ce : P[fun ω ↦ (S.Nhat i ω : ℝ) ^ 2 |
      S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance] =ᵐ[P]
      fun ω ↦ (S.xi i ω) ^ 2 + S.xi i ω := by
    refine (resCondExp_comp_ae_eq_of_condLaw hm₁_le (S.measurable_Nhat i) hκN_meas
      (S.condLaw_Nhat i) (measurable_from_top.pow_const 2) (fun ω ↦ ?_) hN_sq_int).trans ?_
    · exact ((memLp_id_map_cast_poissonMeasure (S.xi i ω).toNNReal 2).integrable_sq.comp_measurable
        measurable_from_top).congr (ae_of_all _ fun _ ↦ rfl)
    · filter_upwards [S.ae_nonneg_xi i] with ω hω
      have hm : ∫ x : ℝ, x ^ 2 ∂(poissonMeasure (S.xi i ω).toNNReal).map (Nat.cast : ℕ → ℝ) =
          ((S.xi i ω).toNNReal : ℝ) ^ 2 + ((S.xi i ω).toNNReal : ℝ) :=
        integral_sq_map_cast_poissonMeasure (S.xi i ω).toNNReal
      rw [integral_map Measurable.of_discrete.aemeasurable
        (continuous_pow 2).aestronglyMeasurable] at hm
      simpa only [Real.coe_toNNReal _ hω] using hm
  have hxi_m₁ : StronglyMeasurable[S.rawFiltration (stepGridPt T n i) ⊔
      MeasurableSpace.comap (S.xi i) inferInstance] (S.xi i) :=
    (@Measurable.mono Ω ℝ (MeasurableSpace.comap (S.xi i) inferInstance)
      (S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance)
      inferInstance inferInstance (S.xi i)
      (@Measurable.of_comap_le Ω ℝ (MeasurableSpace.comap (S.xi i) inferInstance) inferInstance
        (S.xi i) le_rfl)
      le_sup_right le_rfl).stronglyMeasurable
  have hprod_ce : P[fun ω ↦ S.xi i ω * (S.Nhat i ω : ℝ) |
      S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance] =ᵐ[P]
      fun ω ↦ (S.xi i ω) ^ 2 := by
    refine (condExp_mul_of_sm_sup _ hxi_m₁ hprod_int (S.integrable_Nhat i)).trans ?_
    filter_upwards [S.condExp_Nhat_sup_xi_ae_eq i] with ω hω
    change S.xi i ω * P[fun ω ↦ (S.Nhat i ω : ℝ) | _] ω = (S.xi i ω) ^ 2
    rw [hω]; ring
  have hxi_sq_ce : P[fun ω ↦ (S.xi i ω) ^ 2 |
      S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance] =ᵐ[P]
      fun ω ↦ (S.xi i ω) ^ 2 :=
    condExp_self_of_sm_sup _ hm₁_le (hxi_m₁.pow 2) hxi_sq_int
  have hZ_sq_eq : (fun ω ↦ (S.Zhat i ω) ^ 2) =
      ((fun ω ↦ (S.Nhat i ω : ℝ) ^ 2) - (2 : ℝ) • (fun ω ↦ S.xi i ω * (S.Nhat i ω : ℝ))) +
        (fun ω ↦ (S.xi i ω) ^ 2) := by
    ext ω; simp [Zhat, resZhatFun]; ring
  have hce_m1 : P[fun ω ↦ (S.Zhat i ω) ^ 2 |
      S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance] =ᵐ[P]
      S.xi i := by
    rw [hZ_sq_eq]
    have ha := (condExp_add (hN_sq_int.sub (hprod_int.smul 2)) hxi_sq_int
        (S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance)).trans
      (EventuallyEq.add ((condExp_sub hN_sq_int (hprod_int.smul 2) _).trans
        (EventuallyEq.sub .rfl (condExp_smul (2 : ℝ) _ _))) .rfl)
    filter_upwards [ha, hN_sq_ce, hprod_ce, hxi_sq_ce] with ω h1 h2 h3 h4
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [h1, h2, h3, h4]; ring
  refine (condExp_resFiltration_ae_eq P S.xi S.measurable_xi S.Nhat S.measurable_Nhat
    T S.hT n (stepGridPt T n i) _).trans ?_
  have htw := condExp_condExp_of_le (le_sup_left : S.rawFiltration (stepGridPt T n i) ≤
    S.rawFiltration (stepGridPt T n i) ⊔ MeasurableSpace.comap (S.xi i) inferInstance) hm₁_le
    (f := fun ω ↦ (S.Zhat i ω) ^ 2) (μ := P)
  refine htw.symm.trans ((condExp_congr_ae hce_m1).trans ?_)
  exact (condExp_resFiltration_ae_eq P S.xi S.measurable_xi S.Nhat S.measurable_Nhat
    T S.hT n (stepGridPt T n i) (S.xi i)).symm.trans (S.condExp_xi_ae_eq_alpha i)

end Moments

end ResolventIviScheme

end ResolventSchemeStructure

/-! ### 4. Canonical Realization via Ionescu–Tulcea (`canonicalResolventIviScheme`) -/

section CanonicalResolvent

private def resPoissonKernel : Kernel ℝ ℕ where
  toFun x := poissonMeasure x.toNNReal
  measurable' := TauCeti.Probability.measurable_poissonMeasure.comp measurable_real_toNNReal

private instance : IsMarkovKernel resPoissonKernel :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (poissonMeasure x.toNNReal))⟩

private def canonicalResMu0 (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ) : Measure (ℝ × ℕ) :=
  (resIgKernel (max (resG0Inc G₀R T n 0) 0) (stepWeight R T n 0)) ⊗ₘ resPoissonKernel

private lemma canonicalResMu0_isProb (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (canonicalResMu0 T G₀R R n) := by
  have _ := isProbabilityMeasure_resIgKernel (max (resG0Inc G₀R T n 0) 0) (stepWeight R T n 0)
  unfold canonicalResMu0; infer_instance

private def canonicalResStepPairKernel (r₀ : ℝ) : Kernel ℝ (ℝ × ℕ) :=
  (Kernel.id ×ₖ resPoissonKernel) ∘ₖ
    ⟨fun a : ℝ ↦ resIgKernel a r₀, measurable_resIgKernel_left r₀⟩

private lemma canonicalResStepPairKernel_isMarkov (r₀ : ℝ) :
    IsMarkovKernel (canonicalResStepPairKernel r₀) := by
  have _ : IsMarkovKernel (⟨fun a : ℝ ↦ resIgKernel a r₀, measurable_resIgKernel_left r₀⟩ :
      Kernel ℝ ℝ) := ⟨fun a ↦ isProbabilityMeasure_resIgKernel a r₀⟩
  unfold canonicalResStepPairKernel; infer_instance

private lemma canonicalResStepPairKernel_apply (r₀ a : ℝ) :
    canonicalResStepPairKernel r₀ a = (resIgKernel a r₀) ⊗ₘ resPoissonKernel := by
  have _ := isProbabilityMeasure_resIgKernel a r₀
  rw [canonicalResStepPairKernel, Kernel.comp_apply, Kernel.coe_mk, ← Measure.compProd_eq_comp_prod]

private def canonicalResStepAlpha (T : ℝ) (G₀R R : ℝ → ℝ) (n i : ℕ)
    (x : Π _ : Finset.Iic i, ℝ × ℕ) : ℝ :=
  max (resG0Inc G₀R T n (i + 1) + ∑ j : Finset.Iic i,
    stepWeight R T n (i + 1 - j.1) * (((x j).2 : ℝ) - (x j).1)) 0

private lemma measurable_canonicalResStepAlpha (T : ℝ) (G₀R R : ℝ → ℝ) (n i : ℕ) :
    Measurable (canonicalResStepAlpha T G₀R R n i) := by
  unfold canonicalResStepAlpha
  refine Measurable.max (measurable_const.add (Finset.measurable_sum _ fun j _ ↦ ?_))
    measurable_const
  exact measurable_const.mul ((measurable_from_top.comp (measurable_snd.comp
    (measurable_pi_apply j))).sub (measurable_fst.comp (measurable_pi_apply j)))

private def canonicalResKappa (T : ℝ) (G₀R R : ℝ → ℝ) (n i : ℕ) :
    Kernel (Π _ : Finset.Iic i, ℝ × ℕ) (ℝ × ℕ) :=
  (canonicalResStepPairKernel (stepWeight R T n 0)).comap (canonicalResStepAlpha T G₀R R n i)
    (measurable_canonicalResStepAlpha T G₀R R n i)

private lemma canonicalResKappa_isMarkov (T : ℝ) (G₀R R : ℝ → ℝ) (n i : ℕ) :
    IsMarkovKernel (canonicalResKappa T G₀R R n i) := by
  have _ := canonicalResStepPairKernel_isMarkov (stepWeight R T n 0)
  unfold canonicalResKappa; infer_instance

/-- Canonical probability measure on `ℕ → ℝ × ℕ` realizing Algorithm 4
via Ionescu–Tulcea. -/
@[nolint defsWithUnderscore]
def canonicalResSchemeMeasure (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ) : Measure (ℕ → ℝ × ℕ) :=
  have _ := canonicalResKappa_isMarkov T G₀R R n
  Kernel.trajMeasure (canonicalResMu0 T G₀R R n) (canonicalResKappa T G₀R R n)

instance isProbabilityMeasure_canonicalResSchemeMeasure (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ) :
    IsProbabilityMeasure (canonicalResSchemeMeasure T G₀R R n) := by
  have _ := canonicalResMu0_isProb T G₀R R n
  have _ := canonicalResKappa_isMarkov T G₀R R n
  unfold canonicalResSchemeMeasure; infer_instance

private lemma canonicalResSchemeMeasure_map_zero (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ) :
    (canonicalResSchemeMeasure T G₀R R n).map (fun ω ↦ ω 0) = canonicalResMu0 T G₀R R n := by
  have _ := canonicalResMu0_isProb T G₀R R n
  have _ := canonicalResKappa_isMarkov T G₀R R n
  let κ := canonicalResKappa T G₀R R n; let μ₀ := canonicalResMu0 T G₀R R n
  have h0 : (fun ω : ℕ → ℝ × ℕ ↦ ω 0) =
      (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
        @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ 0 := rfl
  have h_traj : canonicalResSchemeMeasure T G₀R R n =
      (Kernel.traj κ 0) ∘ₘ (μ₀.map (MeasurableEquiv.piUnique _).symm) := by
    unfold canonicalResSchemeMeasure Kernel.trajMeasure; rfl
  have hm_proj : Measurable
      (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) :=
    measurable_pi_apply _
  have hm_fr : Measurable (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ 0) :=
    Preorder.measurable_frestrictLe 0
  have hm_piu : Measurable (⇑(MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ ℝ × ℕ).symm) :=
    (MeasurableEquiv.piUnique _).symm.measurable
  rw [h_traj, h0, ← Measure.map_map hm_proj hm_fr, Measure.map_comp _ _ hm_fr,
    Kernel.traj_map_frestrictLe, Kernel.partialTraj_self]
  change Measure.map (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩)
    ((Kernel.id : Kernel (Π _ : Finset.Iic 0, ℝ × ℕ) (Π _ : Finset.Iic 0, ℝ × ℕ)) ∘ₘ
      (μ₀.map (MeasurableEquiv.piUnique _).symm)) = μ₀
  rw [Measure.id_comp, Measure.map_map hm_proj hm_piu]
  have h_id : (fun x : Π _ : Finset.Iic 0, ℝ × ℕ ↦ x ⟨0, Finset.mem_Iic.mpr le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic 0 ↦ ℝ × ℕ).symm = id := by ext x <;> simp
  rw [h_id, Measure.map_id]

private lemma resCondExp_indicator_eq_of_set_eq {Ω : Type*} {m₁ m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] (hm₁ : m₁ ≤ m₀) {f : Ω → ℝ}
    (hf_int : Integrable f P) {g : Ω → ℝ} (hg_sm : StronglyMeasurable[m₁] g)
    (hg_int : Integrable g P)
    (hset : ∀ s, MeasurableSet[m₁] s → ∫ ω in s, g ω ∂P = ∫ ω in s, f ω ∂P) :
    P[f | m₁] =ᵐ[P] g :=
  (ae_eq_condExp_of_forall_setIntegral_eq hm₁ hf_int (fun _ _ _ ↦ hg_int.integrableOn)
    (fun s hs _ ↦ hset s hs) ⟨g, hg_sm, ae_eq_refl _⟩).symm

private lemma resCondExp_pi_sup_comap_eq {Ω β γ : Type*} [m₀ : MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ : MeasurableSpace Ω} (hm₁ : m₁ ≤ m₀)
    {X : Ω → β} (hX : @Measurable Ω β m₀ _ X) {Y : Ω → γ} (hY : @Measurable Ω γ m₀ _ Y)
    {κ : β → Measure γ} (hκ_meas : Measurable κ) [∀ b, IsProbabilityMeasure (κ b)]
    (h_pi : ∀ (S₁ : Set Ω), MeasurableSet[m₁] S₁ → ∀ (E : Set β) (B : Set γ),
      MeasurableSet E → MeasurableSet B →
      P (S₁ ∩ X ⁻¹' E ∩ Y ⁻¹' B) = ∫⁻ ω in S₁ ∩ X ⁻¹' E, κ (X ω) B ∂P)
    {B : Set γ} (hB : MeasurableSet B) :
    P[fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Y ω) | m₁ ⊔ MeasurableSpace.comap X inferInstance]
      =ᵐ[P] fun ω ↦ (κ (X ω)).real B := by
  let G := m₁ ⊔ MeasurableSpace.comap X inferInstance
  have hG : G ≤ m₀ := sup_le hm₁ (@Measurable.comap_le Ω β m₀ _ X hX)
  let C : Set (Set Ω) := {S | ∃ S₁, MeasurableSet[m₁] S₁ ∧ ∃ E, MeasurableSet E ∧
    S = S₁ ∩ X ⁻¹' E}
  have hC_pi : IsPiSystem C := by
    rintro _ ⟨S₁, hS₁, E₁, hE₁, rfl⟩ _ ⟨S₂, hS₂, E₂, hE₂, rfl⟩ _
    exact ⟨S₁ ∩ S₂, @MeasurableSet.inter _ m₁ _ _ hS₁ hS₂, E₁ ∩ E₂, hE₁.inter hE₂, by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage]; tauto⟩
  have hC_gen : G = MeasurableSpace.generateFrom C := by
    refine le_antisymm (sup_le ?_ ?_) (MeasurableSpace.generateFrom_le ?_)
    · intro S₁ hS₁; exact MeasurableSpace.measurableSet_generateFrom
        ⟨S₁, hS₁, Set.univ, MeasurableSet.univ, by simp⟩
    · rintro _ ⟨E, hE, rfl⟩; exact MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, @MeasurableSet.univ Ω m₁, E, hE, by simp⟩
    · rintro _ ⟨S₁, hS₁, E, hE, rfl⟩; exact @MeasurableSet.inter _ G _ _
        ((le_sup_left : m₁ ≤ G) S₁ hS₁)
        ((le_sup_right : MeasurableSpace.comap X inferInstance ≤ G) _ ⟨E, hE, rfl⟩)
  let μ₁ : @Measure Ω G := (P.restrict (Y ⁻¹' B)).trim hG
  let μ₂ : @Measure Ω G := (P.withDensity (fun ω ↦ κ (X ω) B)).trim hG
  have _ : IsFiniteMeasure μ₁ := isFiniteMeasure_trim _
  have _ : IsFiniteMeasure μ₂ := @MeasureTheory.isFiniteMeasure_trim _ G m₀ _ hG ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ]
    exact (lintegral_mono fun _ ↦ prob_le_one).trans_lt (by simp)⟩
  have hμ_eq : μ₁ = μ₂ := by
    refine @ext_of_generate_finite Ω G μ₁ μ₂ C hC_gen hC_pi _ ?_ ?_
    · rintro S ⟨S₁, hS₁, E, hE, rfl⟩
      have hS_G : MeasurableSet[G] (S₁ ∩ X ⁻¹' E) := @MeasurableSet.inter _ G _ _
        ((le_sup_left : m₁ ≤ G) S₁ hS₁)
        ((le_sup_right : MeasurableSpace.comap X inferInstance ≤ G) _ ⟨E, hE, rfl⟩)
      rw [trim_measurableSet_eq hG hS_G, trim_measurableSet_eq hG hS_G,
        Measure.restrict_apply (hG _ hS_G), withDensity_apply _ (hG _ hS_G)]
      exact h_pi S₁ hS₁ E B hE hB
    · have hU_G : MeasurableSet[G] Set.univ := @MeasurableSet.univ Ω G
      rw [trim_measurableSet_eq hG hU_G, trim_measurableSet_eq hG hU_G,
        Measure.restrict_apply (hG _ hU_G), withDensity_apply _ (hG _ hU_G)]
      simpa using h_pi Set.univ (@MeasurableSet.univ Ω m₁) Set.univ B MeasurableSet.univ hB
  have hX_G : @Measurable Ω β G _ X := (Measurable.of_comap_le le_rfl).mono le_sup_right le_rfl
  have hg_sm : StronglyMeasurable[G] (fun ω ↦ (κ (X ω)).real B) :=
    (((Measure.measurable_coe hB).comp hκ_meas).comp hX_G).ennreal_toReal.stronglyMeasurable
  have hf_int : Integrable (fun ω ↦ B.indicator (fun _ ↦ (1 : ℝ)) (Y ω)) P :=
    ((integrable_const (1 : ℝ)).indicator hB).comp_measurable hY
  have hg_int : Integrable (fun ω ↦ (κ (X ω)).real B) P := Integrable.of_bound
    (hg_sm.mono hG).aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  refine resCondExp_indicator_eq_of_set_eq hG hf_int hg_sm hg_int fun S hS ↦ ?_
  have hS_eq : μ₁ S = μ₂ S := congrArg (fun ν ↦ ν S) hμ_eq
  rw [trim_measurableSet_eq hG hS, trim_measurableSet_eq hG hS,
    Measure.restrict_apply (hG _ hS), withDensity_apply _ (hG _ hS)] at hS_eq
  have hl1 : ENNReal.ofReal (∫ ω in S, B.indicator (fun _ ↦ (1 : ℝ)) (Y ω) ∂P) =
      P (Y ⁻¹' B ∩ S) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn
      (ae_of_all _ fun ω ↦ by by_cases h : Y ω ∈ B <;> simp [h])]
    have hfun : (fun ω ↦ ENNReal.ofReal (B.indicator (fun _ ↦ (1 : ℝ)) (Y ω))) =
        (Y ⁻¹' B).indicator (1 : Ω → ℝ≥0∞) := by
      ext ω; by_cases h : Y ω ∈ B <;> simp [h]
    rw [setLIntegral_congr_fun (hG S hS) (fun ω _ ↦ congrFun hfun ω),
      ← lintegral_indicator (hG S hS)]
    have hind_eq : Set.indicator S ((Y ⁻¹' B).indicator (1 : Ω → ℝ≥0∞)) =
        (Y ⁻¹' B ∩ S).indicator (1 : Ω → ℝ≥0∞) := by
      ext ω; by_cases h1 : ω ∈ S <;> by_cases h2 : ω ∈ Y ⁻¹' B <;> simp [h1, h2]
    rw [hind_eq, lintegral_indicator_one ((hY hB).inter (hG S hS))]
  have hl2 : ENNReal.ofReal (∫ ω in S, (κ (X ω)).real B ∂P) = ∫⁻ ω in S, κ (X ω) B ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
      (ae_of_all _ fun _ ↦ measureReal_nonneg)]
    exact setLIntegral_congr_fun (hG S hS) fun _ _ ↦ ENNReal.ofReal_toReal (measure_ne_top _ _)
  rw [← ENNReal.ofReal_eq_ofReal_iff (setIntegral_nonneg (hG S hS) fun _ _ ↦ measureReal_nonneg)
    (setIntegral_nonneg (hG S hS) fun ω _ ↦ by by_cases h : Y ω ∈ B <;> simp [h]),
    hl2, hl1, Set.inter_comm]
  exact hS_eq.symm

/-- Canonical `ResolventIviScheme` on `(ℕ → ℝ × ℕ, canonicalResSchemeMeasure T G₀R R n)` for
any valid parameters `(T, G₀R, R, n)` with `0 < r_0^n`. -/
@[nolint defsWithUnderscore]
def canonicalResolventIviScheme (T : ℝ) (G₀R R : ℝ → ℝ) (n : ℕ)
    (hT : 0 < T) (hR_int : IntegrableOn R (Ioc 0 T)) (hn : 1 ≤ n)
    (hr0 : 0 ≤ stepWeight R T n 0) :
    ResolventIviScheme (canonicalResSchemeMeasure T G₀R R n) T G₀R R n where
  hT := hT
  hR_int := hR_int
  hn := hn
  hr0 := hr0
  xi i ω := (ω i).1
  measurable_xi i := measurable_fst.comp (measurable_pi_apply i)
  Nhat i ω := (ω i).2
  measurable_Nhat i := measurable_snd.comp (measurable_pi_apply i)
  condLaw_xi := by
    let P := canonicalResSchemeMeasure T G₀R R n
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalResSchemeMeasure T G₀R R n
    let r0 := stepWeight R T n 0
    intro i A hA
    rcases i with _ | k
    · have hfilt : rawResFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).1)
          (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (stepGridPt T n 0) = ⊥ := by
        simp [rawResFiltration, stepGridPt_def]
      rw [hfilt, condExp_bot]
      refine ae_of_all _ fun ω ↦ ?_
      have hm0 : Measurable (fun ω' : ℕ → ℝ × ℕ ↦ (ω' 0).1) :=
        measurable_fst.comp (measurable_pi_apply 0)
      have hint_eq : ∫ ω', A.indicator (fun _ ↦ (1 : ℝ)) (ω' 0).1 ∂P =
          (P.map (fun ω' ↦ (ω' 0).1)).real A := by
        rw [← integral_map hm0.aemeasurable
          (AEStronglyMeasurable.indicator aestronglyMeasurable_const hA),
          integral_indicator hA, setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
      have hmap0 : P.map (fun ω' ↦ (ω' 0).1) = resIgKernel (max (resG0Inc G₀R T n 0) 0) r0 := by
        have hcomp : (fun ω' : ℕ → ℝ × ℕ ↦ (ω' 0).1) = Prod.fst ∘ (fun ω' ↦ ω' 0) := rfl
        rw [hcomp, ← Measure.map_map measurable_fst (measurable_pi_apply 0),
          canonicalResSchemeMeasure_map_zero]
        change (canonicalResMu0 T G₀R R n).fst = _
        have _ := isProbabilityMeasure_resIgKernel (max (resG0Inc G₀R T n 0) 0) r0
        rw [canonicalResMu0, Measure.fst_compProd]
      rw [hint_eq, hmap0]
      change (resIgKernel (max (resG0Inc G₀R T n 0) 0) r0).real A =
        (resIgKernel (resAlphaFun G₀R R T n (fun j ω' ↦ (ω' j).1)
          (fun j ω' ↦ (ω' j).2) 0 ω) r0).real A
      rw [resAlphaFun_zero]
    · have hm_le_pi : rawResFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).1)
          (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (stepGridPt T n (k + 1)) ≤
          Filtration.piLE k := by
        refine iSup₂_le fun j hj ↦ ?_
        rw [stepGridPt_floor_eq hT hn (k + 1), Finset.mem_range] at hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        have hf1 : (fun ω : ℕ → ℝ × ℕ ↦ (ω j).1) =
            (fun x : Π _ : Finset.Iic k, ℝ × ℕ ↦ (x ⟨j, Finset.mem_Iic.mpr hj_le⟩).1) ∘
              @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k := rfl
        have hf2 : (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) =
            (fun x : Π _ : Finset.Iic k, ℝ × ℕ ↦ (x ⟨j, Finset.mem_Iic.mpr hj_le⟩).2) ∘
              @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k := rfl
        refine sup_le ?_ ?_
        · change MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω j).1) inferInstance ≤
            Filtration.piLE k
          rw [hf1, ← MeasurableSpace.comap_comp, Filtration.piLE_eq_comap_frestrictLe]
          exact MeasurableSpace.comap_mono (measurable_fst.comp (measurable_pi_apply _)).comap_le
        · change MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) inferInstance ≤
            Filtration.piLE k
          rw [hf2, ← MeasurableSpace.comap_comp, Filtration.piLE_eq_comap_frestrictLe]
          exact MeasurableSpace.comap_mono (measurable_snd.comp (measurable_pi_apply _)).comap_le
      have hκ_step (x : Π _ : Finset.Iic k, ℝ × ℕ) :
          (canonicalResKappa T G₀R R n k x).map Prod.fst =
            resIgKernel (canonicalResStepAlpha T G₀R R n k x) r0 := by
        rw [canonicalResKappa, Kernel.comap_apply, canonicalResStepPairKernel_apply r0]
        have _ := isProbabilityMeasure_resIgKernel (canonicalResStepAlpha T G₀R R n k x) r0
        change (_ ⊗ₘ resPoissonKernel).fst = _; rw [Measure.fst_compProd]
      have _ := canonicalResMu0_isProb T G₀R R n
      have _ := canonicalResKappa_isMarkov T G₀R R n
      have hcd := Kernel.condDistrib_trajMeasure (X := fun _ ↦ ℝ × ℕ)
        (μ₀ := canonicalResMu0 T G₀R R n) (κ := canonicalResKappa T G₀R R n) (a := k)
      have hm_fk : @Measurable (ℕ → ℝ × ℕ) (Π _ : Finset.Iic k, ℝ × ℕ)
          MeasurableSpace.pi MeasurableSpace.pi
          (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k) :=
        Preorder.measurable_frestrictLe k
      have hce_pi := condExp_ae_eq_integral_condDistrib hm_fk
        ((measurable_pi_apply (k + 1)).aemeasurable)
        ((stronglyMeasurable_const (b := (1 : ℝ))).indicator (hA.preimage measurable_fst))
        (((integrable_const (1 : ℝ)).indicator (hA.preimage measurable_fst)).comp_measurable
          (measurable_pi_apply (k + 1))) (μ := P)
      have h_pi : P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)).1 | Filtration.piLE k]
          =ᵐ[P] fun ω ↦ (resIgKernel (resAlphaFun G₀R R T n (fun j ω' ↦ (ω' j).1)
            (fun j ω' ↦ (ω' j).2) (k + 1) ω) r0).real A := by
        rw [Filtration.piLE_eq_comap_frestrictLe k]
        have hcd_ae := ae_of_ae_map hm_fk.aemeasurable hcd
        have hind_eq : (fun ω' : ℕ → ℝ × ℕ ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω' (k + 1)).1) =
            fun ω' ↦ (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) (ω' (k + 1)) := by
          ext ω'; by_cases h : (ω' (k + 1)).1 ∈ A <;> simp [h]
        have h_ce_rew : P[fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)).1 |
            MeasurableSpace.comap (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k)
              inferInstance] =
            P[fun ω ↦ (Prod.fst ⁻¹' A).indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)) |
              MeasurableSpace.comap (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k)
                inferInstance] := by simp only [hind_eq]
        rw [h_ce_rew]
        filter_upwards [hce_pi, hcd_ae] with ω hceω hcdω
        have h_cd_eq : condDistrib (fun f : ℕ → ℝ × ℕ ↦ f (k + 1)) (Preorder.frestrictLe k) P
            (Preorder.frestrictLe k ω) = canonicalResKappa T G₀R R n k (Preorder.frestrictLe k ω) :=
          hcdω
        rw [hceω, h_cd_eq, integral_indicator (hA.preimage measurable_fst),
          setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
          ← Measure.map_apply measurable_fst hA, hκ_step]
        have h_alpha_eq : canonicalResStepAlpha T G₀R R n k (Preorder.frestrictLe k ω) =
            resAlphaFun G₀R R T n (fun j ω' ↦ (ω' j).1) (fun j ω' ↦ (ω' j).2) (k + 1) ω := by
          simp only [canonicalResStepAlpha, resAlphaFun_def]
          congr 2
          exact Finset.sum_bij (fun j _ ↦ j.1)
            (fun j _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Iic.mp j.2)))
            (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun j hj ↦ ⟨⟨j, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp
              (Finset.mem_range.mp hj))⟩, Finset.mem_univ _, rfl⟩)
            fun _ _ ↦ rfl
        rw [h_alpha_eq]; rfl
      have htower := condExp_condExp_of_le hm_le_pi (Filtration.piLE.le k)
        (f := fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (ω (k + 1)).1) (μ := P)
      have h_a := stronglyMeasurable_resAlphaFun (m := MeasurableSpace.pi) G₀R R hT hn
        (fun j (ω' : ℕ → ℝ × ℕ) ↦ (ω' j).1) (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
        (fun j (ω' : ℕ → ℝ × ℕ) ↦ (ω' j).2) (fun j ↦ measurable_snd.comp (measurable_pi_apply j))
        (k + 1)
      have hm_f : Measurable (fun x : ℝ ↦ (resIgKernel x r0).real A) :=
        ((Measure.measurable_coe hA).comp (measurable_resIgKernel_left r0)).ennreal_toReal
      have hm_comp_mk {α : Type} [mα : MeasurableSpace α] {f : α → ℝ} {g : ℝ → ℝ}
          (hg : Measurable g) (hf : @Measurable α ℝ mα inferInstance f) :
          @Measurable α ℝ mα inferInstance (fun ω ↦ g (f ω)) := hg.comp hf
      have hsm_rhs : StronglyMeasurable[rawResFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).1)
          (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (stepGridPt T n (k + 1))]
          (fun ω ↦ (resIgKernel (resAlphaFun G₀R R T n
            (fun j ω' ↦ (ω' j).1) (fun j ω' ↦ (ω' j).2) (k + 1) ω) r0).real A) :=
        (@hm_comp_mk (ℕ → ℝ × ℕ) (rawResFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).1)
          (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (stepGridPt T n (k + 1)))
          _ _ hm_f h_a.measurable).stronglyMeasurable
      have hrhs_int : Integrable (fun ω ↦ (resIgKernel (resAlphaFun G₀R R T n
          (fun j ω' ↦ (ω' j).1) (fun j ω' ↦ (ω' j).2) (k + 1) ω) r0).real A) P :=
        Integrable.of_bound
          (hsm_rhs.mono ((rawResFiltration _ _ _ _ T hT n).le _)).aestronglyMeasurable 1
          (ae_of_all _ fun ω ↦ by
            have _ := isProbabilityMeasure_resIgKernel (resAlphaFun G₀R R T n
              (fun j ω' ↦ (ω' j).1) (fun j ω' ↦ (ω' j).2) (k + 1) ω) r0
            rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
      exact htower.symm.trans ((condExp_congr_ae h_pi).trans
        (condExp_of_stronglyMeasurable ((rawResFiltration _ _ _ _ T hT n).le _)
          hsm_rhs hrhs_int).eventuallyEq)
  condLaw_Nhat := by
    let P := canonicalResSchemeMeasure T G₀R R n
    have _ : IsProbabilityMeasure P := isProbabilityMeasure_canonicalResSchemeMeasure T G₀R R n
    let r0 := stepWeight R T n 0
    intro i B hB
    rcases i with _ | k
    · have hfilt : rawResFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).1)
          (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (stepGridPt T n 0) = ⊥ := by
        simp [rawResFiltration, stepGridPt_def]
      rw [hfilt]
      refine resCondExp_pi_sup_comap_eq bot_le
        (measurable_fst.comp (measurable_pi_apply 0))
        (measurable_snd.comp (measurable_pi_apply 0)) resPoissonKernel.measurable ?_ hB
      intro S₁ hS₁ E B' hE hB'
      rcases MeasurableSpace.measurableSet_bot_iff.mp hS₁ with rfl | rfl
      · simp
      · have hm0 : Measurable (fun ω : ℕ → ℝ × ℕ ↦ ω 0) := measurable_pi_apply 0
        have hm01 : Measurable (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) := measurable_fst.comp hm0
        have hL : P (Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E ∩
              (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).2) ⁻¹' B') = canonicalResMu0 T G₀R R n (E ×ˢ B') := by
          have hset : ((fun ω : ℕ → ℝ × ℕ ↦ ω 0) ⁻¹' (E ×ˢ B')) =
              Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E ∩
                (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).2) ⁻¹' B' := by
            ext ω; simp [Set.mem_inter_iff]
          rw [← hset, ← canonicalResSchemeMeasure_map_zero, Measure.map_apply hm0 (hE.prod hB')]
        have hR : ∫⁻ ω in Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E,
            resPoissonKernel (ω 0).1 B' ∂P =
            ∫⁻ x in E, resPoissonKernel x B' ∂(resIgKernel (max (resG0Inc G₀R T n 0) 0) r0) := by
          rw [Set.univ_inter]
          have h_fst : P.map (fun ω ↦ (ω 0).1) = resIgKernel (max (resG0Inc G₀R T n 0) 0) r0 := by
            have hcomp : (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) = Prod.fst ∘ (fun ω ↦ ω 0) := rfl
            rw [hcomp, ← Measure.map_map measurable_fst hm0, canonicalResSchemeMeasure_map_zero]
            change (canonicalResMu0 T G₀R R n).fst = _
            have _ := isProbabilityMeasure_resIgKernel (max (resG0Inc G₀R T n 0) 0) r0
            rw [canonicalResMu0, Measure.fst_compProd]
          rw [← h_fst, setLIntegral_map hE (resPoissonKernel.measurable_coe hB') hm01]
        have _ := isProbabilityMeasure_resIgKernel (max (resG0Inc G₀R T n 0) 0) r0
        change P (Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E ∩
            (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).2) ⁻¹' B') =
            ∫⁻ ω in Set.univ ∩ (fun ω : ℕ → ℝ × ℕ ↦ (ω 0).1) ⁻¹' E,
              resPoissonKernel (ω 0).1 B' ∂P
        rw [hL, hR, canonicalResMu0, Measure.compProd_apply_prod hE hB']
    · have hm_le_pi : rawResFiltration (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).1)
          (fun j ↦ measurable_fst.comp (measurable_pi_apply j))
          (fun j (ω : ℕ → ℝ × ℕ) ↦ (ω j).2)
          (fun j ↦ measurable_snd.comp (measurable_pi_apply j)) T hT n (stepGridPt T n (k + 1)) ≤
          Filtration.piLE k := by
        refine iSup₂_le fun j hj ↦ ?_
        rw [stepGridPt_floor_eq hT hn (k + 1), Finset.mem_range] at hj
        have hj_le : j ≤ k := Nat.lt_succ_iff.mp hj
        have hf1 : (fun ω : ℕ → ℝ × ℕ ↦ (ω j).1) =
            (fun x : Π _ : Finset.Iic k, ℝ × ℕ ↦ (x ⟨j, Finset.mem_Iic.mpr hj_le⟩).1) ∘
              @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k := rfl
        have hf2 : (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) =
            (fun x : Π _ : Finset.Iic k, ℝ × ℕ ↦ (x ⟨j, Finset.mem_Iic.mpr hj_le⟩).2) ∘
              @Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k := rfl
        refine sup_le ?_ ?_
        · change MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω j).1) inferInstance ≤
            Filtration.piLE k
          rw [hf1, ← MeasurableSpace.comap_comp, Filtration.piLE_eq_comap_frestrictLe]
          exact MeasurableSpace.comap_mono (measurable_fst.comp (measurable_pi_apply _)).comap_le
        · change MeasurableSpace.comap (fun ω : ℕ → ℝ × ℕ ↦ (ω j).2) inferInstance ≤
            Filtration.piLE k
          rw [hf2, ← MeasurableSpace.comap_comp, Filtration.piLE_eq_comap_frestrictLe]
          exact MeasurableSpace.comap_mono (measurable_snd.comp (measurable_pi_apply _)).comap_le
      have hX_meas : Measurable (fun ω : ℕ → ℝ × ℕ ↦ (ω (k + 1)).1) :=
        measurable_fst.comp (measurable_pi_apply (k + 1))
      have hY_meas : Measurable (fun ω : ℕ → ℝ × ℕ ↦ (ω (k + 1)).2) :=
        measurable_snd.comp (measurable_pi_apply (k + 1))
      refine resCondExp_pi_sup_comap_eq ((rawResFiltration _ _ _ _ T hT n).le _)
        hX_meas hY_meas resPoissonKernel.measurable ?_ hB
      intro S₁ hS₁ E B' hE hB'
      have hS₁_pi : @MeasurableSet (ℕ → ℝ × ℕ) (Filtration.piLE (X := fun _ ↦ ℝ × ℕ) k) S₁ :=
        hm_le_pi S₁ hS₁
      rw [Filtration.piLE_eq_comap_frestrictLe k] at hS₁_pi
      obtain ⟨T₁, hT₁, rfl⟩ := hS₁_pi
      have hm_fk : Measurable (@Preorder.frestrictLe ℕ _ (fun _ : ℕ ↦ ℝ × ℕ) _ k) :=
        Preorder.measurable_frestrictLe k
      have _ := canonicalResMu0_isProb T G₀R R n
      have _ := canonicalResKappa_isMarkov T G₀R R n
      have h_joint : P.map (Preorder.frestrictLe k) ⊗ₘ canonicalResKappa T G₀R R n k =
          P.map (fun x : ℕ → ℝ × ℕ ↦ (Preorder.frestrictLe k x, x (k + 1))) :=
        Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
          (X := fun _ ↦ ℝ × ℕ) (μ₀ := canonicalResMu0 T G₀R R n)
          (κ := canonicalResKappa T G₀R R n) (a := k)
      have h_pair_meas : Measurable (fun ω : ℕ → ℝ × ℕ ↦
          (Preorder.frestrictLe k ω, ω (k + 1))) :=
        hm_fk.prodMk (measurable_pi_apply (k + 1))
      have hL : P (Preorder.frestrictLe k ⁻¹' T₁ ∩
            (fun ω ↦ (ω (k + 1)).1) ⁻¹' E ∩ (fun ω ↦ (ω (k + 1)).2) ⁻¹' B') =
          (P.map (Preorder.frestrictLe k) ⊗ₘ canonicalResKappa T G₀R R n k) (T₁ ×ˢ (E ×ˢ B')) := by
        have hset : (fun ω : ℕ → ℝ × ℕ ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹'
              (T₁ ×ˢ (E ×ˢ B')) =
            Preorder.frestrictLe k ⁻¹' T₁ ∩ (fun ω ↦ (ω (k + 1)).1) ⁻¹' E ∩
              (fun ω ↦ (ω (k + 1)).2) ⁻¹' B' := by
          ext ω; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_inter_iff]; tauto
        rw [← hset, ← Measure.map_apply h_pair_meas (hT₁.prod (hE.prod hB')), ← h_joint]
      rw [hL, Measure.compProd_apply_prod hT₁ (hE.prod hB')]
      have h_inner (x : Π _ : Finset.Iic k, ℝ × ℕ) :
          canonicalResKappa T G₀R R n k x (E ×ˢ B') =
            ∫⁻ r in E, resPoissonKernel r B'
              ∂(resIgKernel (canonicalResStepAlpha T G₀R R n k x) r0) := by
        have _ := isProbabilityMeasure_resIgKernel (canonicalResStepAlpha T G₀R R n k x) r0
        rw [canonicalResKappa, Kernel.comap_apply, canonicalResStepPairKernel_apply r0,
          Measure.compProd_apply_prod hE hB']
      simp_rw [h_inner]
      have h_outer : ∫⁻ x in T₁, ∫⁻ r in E, resPoissonKernel r B' ∂(resIgKernel
            (canonicalResStepAlpha T G₀R R n k x) r0) ∂(P.map (Preorder.frestrictLe k)) =
          ∫⁻ x in T₁, ∫⁻ y, (E.indicator (fun r ↦ resPoissonKernel r B') y.1)
            ∂(canonicalResKappa T G₀R R n k x) ∂(P.map (Preorder.frestrictLe k)) := by
        refine setLIntegral_congr_fun hT₁ fun x _ ↦ ?_
        have _ := isProbabilityMeasure_resIgKernel (canonicalResStepAlpha T G₀R R n k x) r0
        rw [canonicalResKappa, Kernel.comap_apply, canonicalResStepPairKernel_apply r0]
        have hf : Measurable (fun y : ℝ × ℕ ↦
            E.indicator (fun r ↦ resPoissonKernel r B') y.1) :=
          ((resPoissonKernel.measurable_coe hB').indicator hE).comp measurable_fst
        rw [Measure.lintegral_compProd hf]
        simp_rw [lintegral_const, measure_univ, mul_one, lintegral_indicator hE]
      rw [h_outer]
      have h_ind_meas : Measurable (fun p : (Π _ : Finset.Iic k, ℝ × ℕ) × ℝ × ℕ ↦
          E.indicator (fun r ↦ resPoissonKernel r B') p.2.1) :=
        ((resPoissonKernel.measurable_coe hB').indicator hE).comp
          (measurable_fst.comp measurable_snd)
      have h1 : ∫⁻ x in T₁, ∫⁻ y, E.indicator (fun r ↦ resPoissonKernel r B') y.1
            ∂(canonicalResKappa T G₀R R n k x) ∂(P.map (Preorder.frestrictLe k)) =
          ∫⁻ p in T₁ ×ˢ (Set.univ : Set (ℝ × ℕ)),
            E.indicator (fun r ↦ resPoissonKernel r B') p.2.1
            ∂(P.map (Preorder.frestrictLe k) ⊗ₘ canonicalResKappa T G₀R R n k) := by
        rw [Measure.setLIntegral_compProd h_ind_meas hT₁ MeasurableSet.univ]
        exact setLIntegral_congr_fun hT₁ fun _ _ ↦ by rw [Measure.restrict_univ]
      rw [h1, h_joint, setLIntegral_map (hT₁.prod MeasurableSet.univ) h_ind_meas h_pair_meas]
      have hpre : (fun ω : ℕ → ℝ × ℕ ↦ (Preorder.frestrictLe k ω, ω (k + 1))) ⁻¹'
          (T₁ ×ˢ (Set.univ : Set (ℝ × ℕ))) = Preorder.frestrictLe k ⁻¹' T₁ := by ext ω; simp
      rw [hpre]
      have hind_comp :
          (fun x : ℕ → ℝ × ℕ ↦ E.indicator (fun r ↦ resPoissonKernel r B') (x (k + 1)).1) =
          ((fun ω : ℕ → ℝ × ℕ ↦ (ω (k + 1)).1) ⁻¹' E).indicator
            (fun ω ↦ resPoissonKernel (ω (k + 1)).1 B') := by
        ext ω; by_cases h : (ω (k + 1)).1 ∈ E <;> simp [h]
      rw [hind_comp, setLIntegral_indicator (hX_meas hE), Set.inter_comm]

end CanonicalResolvent

end Papers.arxiv_2511_13554
