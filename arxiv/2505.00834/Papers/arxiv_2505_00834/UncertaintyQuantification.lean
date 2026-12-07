/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. K. Cocke, A. Akerson, S. F. Gorske, K.
   T. Faber, K. Bhattacharya, "On recovering intragranular strain fields from grain-averaged
   strains obtained by high-energy X-ray diffraction microscopy", arXiv:2505.00834 (v1),
   https://arxiv.org/abs/2505.00834. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00834.SolutionOperator
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

import Papers.arxiv_2505_00834.DiscreteReconstruction
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Continuous and Discrete Worst-Case Kernel Strain Uncertainty Quantification

Formalizes Section 4 (Eqs. (13) and (14)) of Cocke et al. (`arXiv:2505.00834v1`), under standard
Lean axioms:

1. **Continuous Subdomain Strain Energy & Worst-Case Uncertainty (Eq. (13))**:
   `kernelFieldSubmodule` (`𝒯₀ ∩ ker ℒ`), `subdomainStrainNormSq`, `continuousKernelStrainSet`,
   `continuousMaxUncertainty`, discrepancy bounds, and monotonicity under subdomain inclusion and
   cylinder height `h`.
2. **Discrete Strain Gramian, Orthogonal Projector, and `λ_max` (Eq. (14))**:
   `discreteStrainGramian` (`M = Tᵀ K⁻ᵀ Bᵀ B K⁻¹ T`), symmetry and PSD properties,
   Rayleigh-quotient characterizations of `IsHermitian.maxEigenvalue`, equivalence between
   `λ_max(Ptilde M Ptilde)` and `sup_{f ∈ ker C ∩ ker L, ‖f‖ = 1} fᵀ M f`, and discrete
   discrepancy bounds.
3. **Source Discrepancy Counterexamples**: witnesses for the omitted `1/2` factor in Eq. (13)
   (`hedm_strain_recovery.tex:254`, `4×` line 252) and for oblique projections in Eq. (14)
   (`hedm_strain_recovery.tex:263–266`).

## Main declarations

* `Papers.arxiv_2505_00834.kernelFieldSubmodule`, `subdomainStrainNormSq`,
  `continuousKernelStrainSet`, `continuousMaxUncertainty`,
  `continuous_kernel_discrepancy_strain_bound`, `continuousMaxUncertainty_mono`,
  `cylindricalSubdomain`, `continuousMaxUncertainty_cylindricalSubdomain_mono`,
  `discreteStrainGramian`, `isHermitian_maxEigenvalue_eq_iSup_rayleighQuotient`,
  `discrete_maxEigenvalue_eq_sSup_unitKernel`, `discrete_uncertainty_discrepancy_bound`.
-/

public section

noncomputable section

namespace Papers.arxiv_2505_00834

open MeasureTheory Metric Set TauCeti TauCeti.PDE TopologicalSpace
open scoped InnerProductSpace Matrix

/-! ### 1. Continuous Subdomain Strain Energy & Worst-Case Kernel Uncertainty -/

section ContinuousUncertainty

section SubdomainStrainNormSq

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Subdomain strain `L²`-norm squared `∫_{Ω ∩ S} |(1/2)(∇u + ∇uᵀ)|² dV` matching Section 4,
Eq. (13) (`hedm_strain_recovery.tex:252`). Note: line 254 omits the `1/2` factor inside the
norm. -/
def subdomainStrainNormSq (S : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH1Vec Ω) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d,
    ∫ x in S, ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2
      ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))

theorem subdomainStrainNormSq_def (S : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH1Vec Ω) :
    subdomainStrainNormSq S u = ∑ i : Fin d, ∑ j : Fin d,
      ∫ x in S, ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := by rfl

/-- For measurable `S`, `subdomainStrainNormSq S u` equals the integral over `Ω ∩ S`. -/
theorem subdomainStrainNormSq_eq_setIntegral_inter {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (u : SobolevH1Vec Ω) :
    subdomainStrainNormSq S u = ∑ i : Fin d, ∑ j : Fin d,
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))) ∩ S,
        ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 :=
  (subdomainStrainNormSq_def S u).trans <| Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by rw [Measure.restrict_restrict hS, Set.inter_comm]

/-- For measurable `S ⊆ Ω`, `subdomainStrainNormSq S u` equals `∫_S |ε(u)|² dV`. -/
theorem subdomainStrainNormSq_eq_setIntegral_of_subset {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : MeasurableSet S) (hsub : S ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (u : SobolevH1Vec Ω) :
    subdomainStrainNormSq S u = ∑ i : Fin d, ∑ j : Fin d,
      ∫ x in S, ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
  rw [subdomainStrainNormSq_eq_setIntegral_inter hS u, Set.inter_eq_right.mpr hsub]

/-- Nonnegativity of `subdomainStrainNormSq`. -/
theorem subdomainStrainNormSq_nonneg (S : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH1Vec Ω) :
    0 ≤ subdomainStrainNormSq S u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _

/-- Quadratic scaling of `subdomainStrainNormSq` under scalar multiplication. -/
theorem subdomainStrainNormSq_smul (S : Set (EuclideanSpace ℝ (Fin d))) (c : ℝ)
    (u : SobolevH1Vec Ω) : subdomainStrainNormSq S (c • u) = c ^ 2 * subdomainStrainNormSq S u := by
  simp_rw [subdomainStrainNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hmap : sobolevSymmStrainL (c • u) i j = c • sobolevSymmStrainL u i j := by
    rw [map_smul, PiLp.smul_apply, PiLp.smul_apply]
  have hae : (fun x ↦ ((sobolevSymmStrainL (c • u) i j :
        EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) =ᵐ[
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S]
      fun x ↦ c ^ 2 * ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    rw [hmap]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c (sobolevSymmStrainL u i j))] with x hx
    simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae, integral_const_mul]

/-- Negation invariance of `subdomainStrainNormSq`. -/
@[simp]
theorem subdomainStrainNormSq_neg (S : Set (EuclideanSpace ℝ (Fin d))) (u : SobolevH1Vec Ω) :
    subdomainStrainNormSq S (-u) = subdomainStrainNormSq S u := by
  rw [← neg_one_smul ℝ u, subdomainStrainNormSq_smul]; norm_num

/-- Subdomain strain energy is bounded by the full-domain strain norm squared. -/
theorem subdomainStrainNormSq_le_norm_sobolevSymmStrainL_sq (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH1Vec Ω) : subdomainStrainNormSq S u ≤ ‖sobolevSymmStrainL u‖ ^ 2 := by
  have hfull : ‖sobolevSymmStrainL u‖ ^ 2 =
      ∑ i : Fin d, ∑ j : Fin d, ‖sobolevSymmStrainL u i j‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [PiLp.norm_sq_eq_of_L2]
  rw [subdomainStrainNormSq_def, hfull]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hle := setIntegral_le_integral (s := S) (Lp.memLp (sobolevSymmStrainL u i j)).integrable_sq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
  have h1 : ⟪sobolevSymmStrainL u i j, sobolevSymmStrainL u i j⟫_ℝ =
      ∫ x, (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x *
        (sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) := L2.inner_def _ _
  rw [real_inner_self_eq_norm_sq] at h1
  exact hle.trans_eq (by simpa only [sq] using h1.symm)

/-- Subdomain strain energy is bounded by `‖u‖²`. -/
theorem subdomainStrainNormSq_le_norm_sq (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH1Vec Ω) : subdomainStrainNormSq S u ≤ ‖u‖ ^ 2 := by
  refine (subdomainStrainNormSq_le_norm_sobolevSymmStrainL_sq S u).trans ?_
  have h1 : ‖sobolevSymmStrainL u‖ ≤ ‖u‖ :=
    (norm_sobolevSymmStrainL_le_norm_sobolevGradL u).trans (le_of_sq_le_sq
      (by rw [norm_sobolevH1Vec_sq_eq]; linarith [sq_nonneg ‖sobolevH1VecValueL u‖])
      (norm_nonneg u))
  exact sq_le_sq' (by linarith [norm_nonneg (sobolevSymmStrainL u), norm_nonneg u]) h1

/-- Uniform `L²`-traction bound on the subdomain strain energy of `𝒮 t`. -/
theorem subdomainStrainNormSq_elasticSolutionOp_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d)))) (C : ElasticityTensorField d)
    (Γt S : Set (EuclideanSpace ℝ (Fin d))) (t : TractionL2 Ω Γt) :
    subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C Γt t) ≤
      ‖(sobolevSymmStrainL (Ω := Ω)).comp (elasticSolutionOp hd hΩ hconn C Γt)‖ ^ 2 *
        ‖t‖ ^ 2 := by
  refine (subdomainStrainNormSq_le_norm_sobolevSymmStrainL_sq S _).trans ?_
  set L_op := (sobolevSymmStrainL (Ω := Ω)).comp (elasticSolutionOp hd hΩ hconn C Γt)
  have hnn : 0 ≤ ‖L_op‖ * ‖t‖ := mul_nonneg L_op.opNorm_nonneg (norm_nonneg t)
  calc ‖L_op t‖ ^ 2 ≤ (‖L_op‖ * ‖t‖) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (L_op t), hnn]) (L_op.le_opNorm t)
    _ = ‖L_op‖ ^ 2 * ‖t‖ ^ 2 := by ring

/-- Monotonicity of `subdomainStrainNormSq` under set inclusion `S₁ ⊆ S₂`. -/
theorem subdomainStrainNormSq_mono_set {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : S₁ ⊆ S₂) (u : SobolevH1Vec Ω) :
    subdomainStrainNormSq S₁ u ≤ subdomainStrainNormSq S₂ u := by
  rw [subdomainStrainNormSq_def, subdomainStrainNormSq_def]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
    integral_mono_measure (Measure.restrict_mono hsub le_rfl)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Lp.memLp (sobolevSymmStrainL u i j)).integrable_sq.integrableOn

end SubdomainStrainNormSq

/-- Truncated cylindrical subdomain `Ω_h = {x ∈ ω | |x_axis| < h / 2}` (Section 4, line 249). -/
def cylindricalSubdomain {d : ℕ} (ω : Set (EuclideanSpace ℝ (Fin d))) (axis : Fin d) (h : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | x ∈ ω ∧ |x axis| < h / 2}

theorem cylindricalSubdomain_def {d : ℕ} (ω : Set (EuclideanSpace ℝ (Fin d))) (axis : Fin d)
    (h : ℝ) :
    cylindricalSubdomain ω axis h = {x | x ∈ ω ∧ |x axis| < h / 2} := by rfl

/-- Height monotonicity of `cylindricalSubdomain`. -/
theorem cylindricalSubdomain_mono {d : ℕ} (ω : Set (EuclideanSpace ℝ (Fin d))) (axis : Fin d)
    {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    cylindricalSubdomain ω axis h₁ ⊆ cylindricalSubdomain ω axis h₂ := fun _ hx ↦
  ⟨hx.1, lt_of_lt_of_le hx.2 (by linarith)⟩

section KernelAndMaxUncertainty

variable {d Ng : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (hconn : IsConnected (Ω : Set (EuclideanSpace ℝ (Fin d))))
  (C : ElasticityTensorField d) (Γt_top Γt_bot : Set (EuclideanSpace ℝ (Fin d)))
  (hTop : MeasurableSet Γt_top) (hBot : MeasurableSet Γt_bot)
  (e : EuclideanSpace ℝ (Fin d)) (grains : Fin Ng → Set (EuclideanSpace ℝ (Fin d)))
  (hgrains : ∀ g : Fin Ng, MeasurableSet (grains g))

/-- Subspace `𝒯₀ ∩ ker ℒ` of zero-axial-force equilibrated tractions producing zero
grain-averaged strains (Section 4, Eq. (13)). -/
def kernelFieldSubmodule : Submodule ℝ (TractionL2 Ω (Γt_top ∪ Γt_bot)) :=
  zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓
    LinearMap.ker (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains).toLinearMap

theorem kernelFieldSubmodule_def :
    kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains =
      zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ⊓ LinearMap.ker
        (forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains).toLinearMap := by rfl

/-- Membership characterization for `kernelFieldSubmodule`. -/
@[simp]
theorem mem_kernelFieldSubmodule_iff (t : TractionL2 Ω (Γt_top ∪ Γt_bot)) :
    t ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains ↔
      t ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e ∧
        forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t = 0 := by
  simp only [kernelFieldSubmodule_def, Submodule.mem_inf, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe]

/-- Tractions differing in `𝒯₀` with equal grain-averaged strains differ in
`kernelFieldSubmodule`. -/
theorem sub_mem_kernelFieldSubmodule_of_zeroForce_diff
    {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ} {t₁ t₂ : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (hdiff : t₁ - t₂ ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e)
    (hE₁ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₁ = E)
    (hE₂ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₂ = E) :
    t₁ - t₂ ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains :=
  (mem_kernelFieldSubmodule_iff hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains _).mpr
    ⟨hdiff, by rw [map_sub, hE₁, hE₂, sub_self]⟩

/-- Admissible tractions carrying the same axial load `F` with equal grain-averaged strains differ
in `kernelFieldSubmodule`. -/
theorem sub_mem_kernelFieldSubmodule_of_admissible {F : ℝ}
    {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ} {t₁ t₂ : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht₁ : t₁ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (ht₂ : t₂ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (hE₁ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₁ = E)
    (hE₂ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₂ = E) :
    t₁ - t₂ ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains :=
  sub_mem_kernelFieldSubmodule_of_zeroForce_diff hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains
    hgrains (sub_mem_zeroForceTractionSubmodule_of_mem_admissibleTractionSet hΩ Γt_top Γt_bot
      hTop hBot e F ht₁ ht₂) hE₁ hE₂

/-- Set of subdomain strain energies attained by unit-norm kernel tractions in `𝒯₀ ∩ ker ℒ`
(Eq. (13)). -/
def continuousKernelStrainSet (S : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {r : ℝ | ∃ t ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains,
    ‖t‖ = 1 ∧ r = subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t)}

theorem continuousKernelStrainSet_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S =
      {r : ℝ | ∃ t ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains,
        ‖t‖ = 1 ∧ r = subdomainStrainNormSq S
          (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t)} := by rfl

@[simp]
theorem mem_continuousKernelStrainSet_iff (S : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    r ∈ continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S ↔
      ∃ t ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains,
        ‖t‖ = 1 ∧ r = subdomainStrainNormSq S
          (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t) := by rfl

/-- Continuous worst-case kernel strain uncertainty `λ_max` on subdomain `S`
(Eq. (13)). -/
def continuousMaxUncertainty (S : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sSup (continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S)

theorem continuousMaxUncertainty_def (S : Set (EuclideanSpace ℝ (Fin d))) :
    continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S =
      sSup (continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e
        grains hgrains S) := by rfl

/-- Boundedness above of `continuousKernelStrainSet`. -/
theorem bddAbove_continuousKernelStrainSet (S : Set (EuclideanSpace ℝ (Fin d))) :
    BddAbove
      (continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S) := by
  refine ⟨‖(sobolevSymmStrainL (Ω := Ω)).comp
      (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot))‖ ^ 2, ?_⟩
  rintro r ⟨t, _, ht_norm, rfl⟩
  have hle := subdomainStrainNormSq_elasticSolutionOp_le hd hΩ hconn C (Γt_top ∪ Γt_bot) S t
  rwa [ht_norm, one_pow, mul_one] at hle

/-- Nonnegativity of `continuousMaxUncertainty`. -/
theorem continuousMaxUncertainty_nonneg (S : Set (EuclideanSpace ℝ (Fin d))) :
    0 ≤ continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S := by
  rw [continuousMaxUncertainty_def]
  by_cases hne :
      (continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S).Nonempty
  · obtain ⟨r, t, ht, hn, rfl⟩ := hne
    exact (subdomainStrainNormSq_nonneg S _).trans (le_csSup
      (bddAbove_continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S)
      ⟨t, ht, hn, rfl⟩)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]

/-- Existence of a nonzero kernel traction makes `continuousKernelStrainSet S` nonempty. -/
theorem nonempty_continuousKernelStrainSet_of_ne_zero (S : Set (EuclideanSpace ℝ (Fin d)))
    {t : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht : t ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains)
    (ht0 : t ≠ 0) :
    (continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e
      grains hgrains S).Nonempty := by
  have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
  refine ⟨_, ‖t‖⁻¹ • t, Submodule.smul_mem _ _ ht, ?_, rfl⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le), inv_mul_cancel₀ hp.ne']

/-- Every kernel traction `t ∈ 𝒯₀ ∩ ker ℒ` satisfies
`∫_{Ω ∩ S} |ε(𝒮 t)|² dV ≤ λ_max(S) ‖t‖²`. -/
theorem subdomainStrainNormSq_elasticSolutionOp_le_continuousMaxUncertainty
    (S : Set (EuclideanSpace ℝ (Fin d))) {t : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht : t ∈ kernelFieldSubmodule hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains) :
    subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t) ≤
      continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S *
        ‖t‖ ^ 2 := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [map_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
      ← zero_smul ℝ (0 : SobolevH1Vec Ω), subdomainStrainNormSq_smul]
    norm_num
  · have hp : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    let u := ‖t‖⁻¹ • t
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
        inv_mul_cancel₀ hp.ne']
    have hsup : subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) u) ≤
        continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S := by
      rw [continuousMaxUncertainty_def]
      exact le_csSup (bddAbove_continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e
        grains hgrains S) ⟨u, Submodule.smul_mem _ _ ht, hu_norm, rfl⟩
    have ht_eq : t = ‖t‖ • u := by dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]
    calc subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t)
        = ‖t‖ ^ 2 * subdomainStrainNormSq S
            (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) u) := by
          conv_lhs => rw [ht_eq, map_smul]; exact subdomainStrainNormSq_smul S ‖t‖ _
      _ ≤ continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S *
            ‖t‖ ^ 2 := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsup (sq_nonneg _)

/-- Continuous discrepancy bound for tractions differing in `𝒯₀` with equal grain-averaged
strains: `∫_{Ω ∩ S} |ε(𝒮 t₁ - 𝒮 t₂)|² dV ≤ λ_max(S) ‖t₁ - t₂‖²`. -/
theorem continuous_kernel_discrepancy_strain_bound_of_zeroForce_diff
    (S : Set (EuclideanSpace ℝ (Fin d))) {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ}
    {t₁ t₂ : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (hdiff : t₁ - t₂ ∈ zeroForceTractionSubmodule hΩ Γt_top Γt_bot hTop hBot e)
    (hE₁ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₁ = E)
    (hE₂ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₂ = E) :
    subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t₁ -
        elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t₂) ≤
      continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S *
        ‖t₁ - t₂‖ ^ 2 := by
  rw [← map_sub]
  exact subdomainStrainNormSq_elasticSolutionOp_le_continuousMaxUncertainty hd hΩ hconn C
    Γt_top Γt_bot hTop hBot e grains hgrains S
    (sub_mem_kernelFieldSubmodule_of_zeroForce_diff hd hΩ hconn C Γt_top Γt_bot hTop hBot e
      grains hgrains hdiff hE₁ hE₂)

/-- **Continuous discrepancy bound (Section 4, line 268)**: any two admissible tractions
`t₁, t₂ ∈ 𝒯_F` producing identical grain-averaged strains satisfy
`∫_{Ω ∩ S} |ε(𝒮 t₁ - 𝒮 t₂)|² dV ≤ λ_max(S) ‖t₁ - t₂‖²`. -/
theorem continuous_kernel_discrepancy_strain_bound
    (S : Set (EuclideanSpace ℝ (Fin d))) {F : ℝ} {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ}
    {t₁ t₂ : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht₁ : t₁ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (ht₂ : t₂ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (hE₁ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₁ = E)
    (hE₂ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₂ = E) :
    subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t₁ -
        elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t₂) ≤
      continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S *
        ‖t₁ - t₂‖ ^ 2 :=
  continuous_kernel_discrepancy_strain_bound_of_zeroForce_diff hd hΩ hconn C Γt_top Γt_bot hTop
    hBot e grains hgrains S
    (sub_mem_zeroForceTractionSubmodule_of_mem_admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot
      e F ht₁ ht₂)
    hE₁ hE₂

/-- Relative continuous strain discrepancy bound for distinct consistent admissible tractions
`t₁, t₂ ∈ 𝒯_F`. -/
theorem continuous_kernel_relative_strain_bound
    (S : Set (EuclideanSpace ℝ (Fin d))) {F : ℝ} {E : Fin Ng → Matrix (Fin d) (Fin d) ℝ}
    {t₁ t₂ : TractionL2 Ω (Γt_top ∪ Γt_bot)}
    (ht₁ : t₁ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (ht₂ : t₂ ∈ admissibleTractionSet hΩ Γt_top Γt_bot hTop hBot e F)
    (hE₁ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₁ = E)
    (hE₂ : forwardStrainOp hd hΩ hconn C (Γt_top ∪ Γt_bot) grains hgrains t₂ = E)
    (hne : t₁ ≠ t₂) :
    subdomainStrainNormSq S (elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t₁ -
        elasticSolutionOp hd hΩ hconn C (Γt_top ∪ Γt_bot) t₂) / ‖t₁ - t₂‖ ^ 2 ≤
      continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S :=
  (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).mpr
    (continuous_kernel_discrepancy_strain_bound hd hΩ hconn C Γt_top Γt_bot hTop hBot e
      grains hgrains S ht₁ ht₂ hE₁ hE₂)

/-- Monotonicity of `continuousMaxUncertainty` under subdomain inclusion `S₁ ⊆ S₂`. -/
theorem continuousMaxUncertainty_mono {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))} (hsub : S₁ ⊆ S₂) :
    continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S₁ ≤
      continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S₂ := by
  by_cases hne :
      (continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S₁).Nonempty
  · rw [continuousMaxUncertainty_def]; refine csSup_le hne ?_; rintro r ⟨t, ht, hn, rfl⟩
    exact (subdomainStrainNormSq_mono_set hsub _).trans (le_csSup
      (bddAbove_continuousKernelStrainSet hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains S₂)
      ⟨t, ht, hn, rfl⟩)
  · rw [continuousMaxUncertainty_def, Set.not_nonempty_iff_eq_empty.mp hne, Real.sSup_empty]
    exact continuousMaxUncertainty_nonneg hd hΩ hconn C Γt_top Γt_bot hTop hBot e
      grains hgrains S₂

/-- Worst-case kernel strain uncertainty `λ_max(Ω_h)` is monotone nondecreasing in cylinder
height `h` (`h₁ ≤ h₂ → λ_max(Ω_{h₁}) ≤ λ_max(Ω_{h₂})`). -/
theorem continuousMaxUncertainty_cylindricalSubdomain_mono (ω : Set (EuclideanSpace ℝ (Fin d)))
    (axis : Fin d) {h₁ h₂ : ℝ} (hh : h₁ ≤ h₂) :
    continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains
        (cylindricalSubdomain ω axis h₁) ≤
      continuousMaxUncertainty hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains
        (cylindricalSubdomain ω axis h₂) :=
  continuousMaxUncertainty_mono hd hΩ hconn C Γt_top Γt_bot hTop hBot e grains hgrains
    (cylindricalSubdomain_mono ω axis hh)

end KernelAndMaxUncertainty

end ContinuousUncertainty

/-! ### 2. Discrete Strain Gramian, Orthogonal Projector, and `λ_max` -/

section DiscreteUncertainty

section DiscreteGramian

variable {nE nN nF : ℕ} (B : Matrix (Fin nE) (Fin nN) ℝ) (K : Matrix (Fin nN) (Fin nN) ℝ)
  (T : Matrix (Fin nN) (Fin nF) ℝ)

/-- Discrete subdomain strain Gramian `M = Tᵀ (K⁻¹)ᵀ Bᵀ B K⁻¹ T` (Section 4,
Eq. (14), `hedm_strain_recovery.tex:266`). -/
def discreteStrainGramian : Matrix (Fin nF) (Fin nF) ℝ :=
  Tᵀ * (K⁻¹)ᵀ * Bᵀ * B * K⁻¹ * T

theorem discreteStrainGramian_def :
    discreteStrainGramian B K T = Tᵀ * (K⁻¹)ᵀ * Bᵀ * B * K⁻¹ * T := by rfl

/-- Factorization `M = (B K⁻¹ T)ᵀ (B K⁻¹ T)` of `discreteStrainGramian`. -/
theorem discreteStrainGramian_eq_transpose_mul :
    discreteStrainGramian B K T = (B * K⁻¹ * T)ᵀ * (B * K⁻¹ * T) := by
  rw [discreteStrainGramian_def, Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]

/-- Symmetry of `discreteStrainGramian`. -/
theorem isSymm_discreteStrainGramian : (discreteStrainGramian B K T).IsSymm := by
  rw [discreteStrainGramian_eq_transpose_mul]
  ext i j; simp only [Matrix.transpose_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Positive semidefiniteness of `discreteStrainGramian`. -/
theorem posSemidef_discreteStrainGramian : (discreteStrainGramian B K T).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_discreteStrainGramian B K T)) fun x ↦ ?_
  rw [discreteStrainGramian_eq_transpose_mul, star_trivial, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (((B * K⁻¹ * T) *ᵥ x) i)

/-- Euclidean quadratic form of `discreteStrainGramian`: `⟪f, M f⟫ = ‖B K⁻¹ T f‖²`. -/
theorem inner_discreteStrainGramian (f : EuclideanSpace ℝ (Fin nF)) :
    ⟪f, (discreteStrainGramian B K T).toEuclideanLin f⟫_ℝ =
      ‖(B * K⁻¹ * T).toEuclideanLin f‖ ^ 2 := by
  rw [discreteStrainGramian_eq_transpose_mul]
  let A := B * K⁻¹ * T
  have hAt : Aᵀ = Aᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial A).symm
  calc ⟪f, (Aᵀ * A).toEuclideanLin f⟫_ℝ
      = ⟪f, Aᴴ.toEuclideanLin (A.toEuclideanLin f)⟫_ℝ := by
        rw [hAt]; simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
    _ = ⟪A.toEuclideanLin f, A.toEuclideanLin f⟫_ℝ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
    _ = ‖A.toEuclideanLin f‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Coordinate dot-product evaluation of `discreteStrainGramian`: `fᵀ M f = ‖B K⁻¹ T f‖²`. -/
theorem dotProduct_discreteStrainGramian (f : EuclideanSpace ℝ (Fin nF)) :
    f.ofLp ⬝ᵥ (discreteStrainGramian B K T) *ᵥ f.ofLp = ‖(B * K⁻¹ * T).toEuclideanLin f‖ ^ 2 := by
  have h1 : ⟪f, (discreteStrainGramian B K T).toEuclideanLin f⟫_ℝ =
      f.ofLp ⬝ᵥ (discreteStrainGramian B K T) *ᵥ f.ofLp := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]
  rw [← h1, inner_discreteStrainGramian]

end DiscreteGramian

/-- Symmetry of the projected Gramian `Ptilde * M * Ptilde`. -/
theorem isSymm_projectedGramian {nF : ℕ} {Ptilde M : Matrix (Fin nF) (Fin nF) ℝ}
    (hP_symm : Ptilde.IsSymm) (hM_symm : M.IsSymm) : (Ptilde * M * Ptilde).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hP_symm.eq, hM_symm.eq,
    Matrix.mul_assoc]

/-- Positive semidefiniteness of `Ptilde * M * Ptilde`. -/
theorem posSemidef_projectedGramian {nF : ℕ} {Ptilde M : Matrix (Fin nF) (Fin nF) ℝ}
    (hP_symm : Ptilde.IsSymm) (hM_psd : M.PosSemidef) : (Ptilde * M * Ptilde).PosSemidef :=
  (show Ptilde * M * Ptilde = Ptildeᴴ * M * Ptilde by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP_symm.eq]) ▸
    hM_psd.conjTranspose_mul_mul_same Ptilde

private lemma real_symm_inner_eq_dotProduct {nF : ℕ} (A : Matrix (Fin nF) (Fin nF) ℝ)
    (x : EuclideanSpace ℝ (Fin nF)) : ⟪x, A.toEuclideanLin x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  rw [← Matrix.toEuclideanCLM_apply, Matrix.inner_toEuclideanCLM]

private lemma real_symm_rayleighQuotient_eq {nF : ℕ} (A : Matrix (Fin nF) (Fin nF) ℝ)
    (x : EuclideanSpace ℝ (Fin nF)) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient x =
      (x.ofLp ⬝ᵥ A *ᵥ x.ofLp) / ‖x‖ ^ 2 := by
  rw [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real, Matrix.toEuclideanCLM_apply, real_inner_comm, real_symm_inner_eq_dotProduct]

private lemma exists_unit_eigenvector_maxEigenvalue {nF : ℕ} [NeZero nF]
    {A : Matrix (Fin nF) (Fin nF) ℝ} (hA : A.IsHermitian) :
    ∃ v : EuclideanSpace ℝ (Fin nF), ‖v‖ = 1 ∧
      A.toEuclideanLin v = hA.maxEigenvalue • v ∧ v.ofLp ⬝ᵥ A *ᵥ v.ofLp = hA.maxEigenvalue := by
  obtain ⟨⟨i, hi⟩, _⟩ := hA.isGreatest_range_eigenvalues_maxEigenvalue
  let v := hA.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hA.eigenvectorBasis.norm_eq_one i
  have hv_lin : A.toEuclideanLin v = hA.maxEigenvalue • v := WithLp.ofLp_injective 2 <| by
    simpa only [v, hi, Matrix.toLpLin_apply, WithLp.ofLp_smul] using hA.mulVec_eigenvectorBasis i
  have hv_quad : v.ofLp ⬝ᵥ A *ᵥ v.ofLp = hA.maxEigenvalue := by
    rw [← real_symm_inner_eq_dotProduct, hv_lin, inner_smul_right,
      real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one]
  exact ⟨v, hv_norm, hv_lin, hv_quad⟩

/-- For any real symmetric matrix `A` on `Fin nF` (`nF ≠ 0`), `hA.maxEigenvalue` equals the
supremum of the Rayleigh quotient over nonzero vectors, the unit sphere, and unit vectors. -/
theorem isHermitian_maxEigenvalue_eq_iSup_rayleighQuotient {nF : ℕ} [NeZero nF]
    {A : Matrix (Fin nF) (Fin nF) ℝ} (hA : A.IsHermitian) :
    hA.maxEigenvalue =
        (⨆ x : {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0},
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient x) ∧
      hA.maxEigenvalue =
        (⨆ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin nF)) 1,
          (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient x) ∧
      hA.maxEigenvalue =
        sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin nF), ‖x‖ = 1 ∧ r = x.ofLp ⬝ᵥ A *ᵥ x.ofLp} := by
  have hle_ray : ∀ x : {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0},
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient x ≤ hA.maxEigenvalue := by
    rintro ⟨x, hx⟩
    rw [real_symm_rayleighQuotient_eq, div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hx))]
    simpa only [RCLike.re_to_real, real_symm_inner_eq_dotProduct] using
      hA.re_inner_le_maxEigenvalue_mul_norm_sq x
  have hbdd_ray : BddAbove (Set.range fun x : {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0} ↦
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient x) :=
    ⟨hA.maxEigenvalue, by rintro _ ⟨x, rfl⟩; exact hle_ray x⟩
  obtain ⟨v, hv_norm, _, hv_quad⟩ := exists_unit_eigenvector_maxEigenvalue hA
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  let _ : Nonempty {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0} := ⟨⟨v, hv_ne⟩⟩
  have h1 : hA.maxEigenvalue = ⨆ x : {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0},
      (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient x := by
    refine le_antisymm ?_ (ciSup_le hle_ray)
    have hv_ray : (Matrix.toEuclideanCLM (𝕜 := ℝ) A).rayleighQuotient
        ((⟨v, hv_ne⟩ : {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0}) :
          EuclideanSpace ℝ (Fin nF)) = hA.maxEigenvalue := by
      rw [real_symm_rayleighQuotient_eq, hv_quad, hv_norm, one_pow, div_one]
    exact hv_ray ▸ le_ciSup hbdd_ray ⟨v, hv_ne⟩
  have h2 := h1.trans ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).iSup_rayleigh_eq_iSup_rayleigh_sphere
    one_pos)
  have hle_unit : ∀ r ∈ {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin nF),
      ‖x‖ = 1 ∧ r = x.ofLp ⬝ᵥ A *ᵥ x.ofLp}, r ≤ hA.maxEigenvalue := by
    rintro _ ⟨x, hx, rfl⟩
    simpa only [RCLike.re_to_real, real_symm_inner_eq_dotProduct, hx, one_pow, mul_one] using
      hA.re_inner_le_maxEigenvalue_mul_norm_sq x
  have h3 : hA.maxEigenvalue =
      sSup {r : ℝ | ∃ x : EuclideanSpace ℝ (Fin nF), ‖x‖ = 1 ∧ r = x.ofLp ⬝ᵥ A *ᵥ x.ofLp} :=
    le_antisymm (le_csSup ⟨hA.maxEigenvalue, hle_unit⟩ ⟨v, hv_norm, hv_quad.symm⟩)
      (csSup_le ⟨hA.maxEigenvalue, v, hv_norm, hv_quad.symm⟩ hle_unit)
  exact ⟨h1, h2, h3⟩

/-- When `ker C ∩ ker L = ⊥`, any orthogonal projector onto it is `0`, and `(Ptilde * M * Ptilde)`
has maximum eigenvalue `0`. -/
theorem discrete_maxEigenvalue_eq_zero_of_ker_eq_bot {nG m nF : ℕ} [NeZero nF]
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (M Ptilde : Matrix (Fin nF) (Fin nF) ℝ) (hP_symm : Ptilde.IsSymm) (hM_symm : M.IsSymm)
    (hP_range : LinearMap.range Ptilde.toEuclideanLin =
      LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)
    (hbot : LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin = ⊥) :
    Ptilde = 0 ∧ Ptilde * M * Ptilde = 0 ∧
      (Matrix.isHermitian_iff_isSymm.mpr
        (isSymm_projectedGramian hP_symm hM_symm)).maxEigenvalue = 0 := by
  have hP0 : Ptilde = 0 := Matrix.toEuclideanLin.injective <| LinearMap.ext fun x ↦ by
    have hx : Ptilde.toEuclideanLin x ∈ LinearMap.range Ptilde.toEuclideanLin := ⟨x, rfl⟩
    rw [hP_range, hbot, Submodule.mem_bot] at hx
    simpa only [map_zero, LinearMap.zero_apply] using hx
  have hA0 : Ptilde * M * Ptilde = 0 := by rw [hP0, Matrix.zero_mul, Matrix.zero_mul]
  exact ⟨hP0, hA0, by simp only [hA0, Matrix.IsHermitian.maxEigenvalue_zero]⟩

private lemma quadratic_projectedGramian_eq {nF : ℕ} {Ptilde M : Matrix (Fin nF) (Fin nF) ℝ}
    (hP_symm : Ptilde.IsSymm) (x : EuclideanSpace ℝ (Fin nF)) :
    x.ofLp ⬝ᵥ (Ptilde * M * Ptilde) *ᵥ x.ofLp =
      (Ptilde.toEuclideanLin x).ofLp ⬝ᵥ M *ᵥ (Ptilde.toEuclideanLin x).ofLp := by
  rw [← real_symm_inner_eq_dotProduct, ← real_symm_inner_eq_dotProduct]
  have hPt : Ptildeᵀ = Ptilde.conjTranspose :=
    (Matrix.conjTranspose_eq_transpose_of_trivial Ptilde).symm
  calc ⟪x, (Ptilde * M * Ptilde).toEuclideanLin x⟫_ℝ
      = ⟪x, Ptilde.toEuclideanLin ((M * Ptilde).toEuclideanLin x)⟫_ℝ := by
        simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
          Matrix.mul_assoc]
    _ = ⟪Ptildeᵀ.toEuclideanLin x, (M * Ptilde).toEuclideanLin x⟫_ℝ := by
        rw [hPt, Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    _ = ⟪Ptilde.toEuclideanLin x, M.toEuclideanLin (Ptilde.toEuclideanLin x)⟫_ℝ := by
        rw [hP_symm.eq]; simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply,
          ← Matrix.toLpLin_mul_same]

private lemma toEuclideanLin_orthProj_eq_self {nF : ℕ} {Ptilde : Matrix (Fin nF) (Fin nF) ℝ}
    {V : Submodule ℝ (EuclideanSpace ℝ (Fin nF))} (hP_idem : Ptilde * Ptilde = Ptilde)
    (hP_range : LinearMap.range Ptilde.toEuclideanLin = V)
    {f : EuclideanSpace ℝ (Fin nF)} (hf : f ∈ V) : Ptilde.toEuclideanLin f = f := by
  obtain ⟨g, rfl⟩ := hP_range ▸ hf
  simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hP_idem]

/-- **Discrete worst-case uncertainty identity (Section 4, Eq. (14))**: for PSD `M`
and any orthogonal projector `Ptilde` onto `V := ker C ∩ ker L ≠ ⊥`, the maximum eigenvalue of
`Ptilde * M * Ptilde` equals `sup_{f ∈ ker C ∩ ker L, ‖f‖ = 1} fᵀ M f` and the unconstrained
Rayleigh-quotient supremum, and is attained in `ker C ∩ ker L`. -/
theorem discrete_maxEigenvalue_eq_sSup_unitKernel {nG m nF : ℕ} [NeZero nF]
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (M Ptilde : Matrix (Fin nF) (Fin nF) ℝ) (hM_psd : M.PosSemidef)
    (hP_symm : Ptilde.IsSymm) (hP_idem : Ptilde * Ptilde = Ptilde)
    (hP_range : LinearMap.range Ptilde.toEuclideanLin =
      LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)
    (hne_ker : LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin ≠ ⊥) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_projectedGramian hP_symm hM_psd.isHermitian.isSymm)
    let unitSet := {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin nF),
      C.toEuclideanLin f = 0 ∧ L.toEuclideanLin f = 0 ∧ ‖f‖ = 1 ∧ r = f.ofLp ⬝ᵥ M *ᵥ f.ofLp}
    hA.maxEigenvalue = sSup unitSet ∧ IsGreatest unitSet hA.maxEigenvalue ∧
      hA.maxEigenvalue = (⨆ x : {x : EuclideanSpace ℝ (Fin nF) // x ≠ 0},
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (Ptilde * M * Ptilde)).rayleighQuotient x) := by
  dsimp only
  set V := LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin
  set A := Ptilde * M * Ptilde
  have hA_psd : A.PosSemidef := posSemidef_projectedGramian hP_symm hM_psd
  set hA := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_projectedGramian hP_symm hM_psd.isHermitian.isSymm)
  set unitSet := {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin nF),
    C.toEuclideanLin f = 0 ∧ L.toEuclideanLin f = 0 ∧ ‖f‖ = 1 ∧ r = f.ofLp ⬝ᵥ M *ᵥ f.ofLp}
  have hmem_V : ∀ f, f ∈ V ↔ C.toEuclideanLin f = 0 ∧ L.toEuclideanLin f = 0 := fun f ↦ by
    simp only [V, Submodule.mem_inf, LinearMap.mem_ker]
  have hquad_V : ∀ f ∈ V, f.ofLp ⬝ᵥ A *ᵥ f.ofLp = f.ofLp ⬝ᵥ M *ᵥ f.ofLp := fun f hf ↦ by
    rw [quadratic_projectedGramian_eq hP_symm, toEuclideanLin_orthProj_eq_self hP_idem hP_range hf]
  have hle_max : ∀ r ∈ unitSet, r ≤ hA.maxEigenvalue := by
    rintro _ ⟨f, hCf, hLf, hf_norm, rfl⟩
    rw [← hquad_V f ((hmem_V f).mpr ⟨hCf, hLf⟩)]
    simpa only [RCLike.re_to_real, real_symm_inner_eq_dotProduct, hf_norm, one_pow, mul_one] using
      hA.re_inner_le_maxEigenvalue_mul_norm_sq f
  have hmax_mem : hA.maxEigenvalue ∈ unitSet := by
    have hnn : 0 ≤ hA.maxEigenvalue :=
      (hA_psd.isHermitian.posSemidef_iff_minEigenvalue_nonneg.mp hA_psd).trans
        hA_psd.isHermitian.minEigenvalue_le_maxEigenvalue
    rcases lt_or_eq_of_le hnn with hpos | hzero
    · obtain ⟨v, hv_norm, hv_lin, hv_quad⟩ := exists_unit_eigenvector_maxEigenvalue hA
      have hv_range : v ∈ LinearMap.range Ptilde.toEuclideanLin := by
        refine ⟨hA.maxEigenvalue⁻¹ • (M * Ptilde).toEuclideanLin v, ?_⟩
        have hAv : A.toEuclideanLin v = Ptilde.toEuclideanLin ((M * Ptilde).toEuclideanLin v) := by
          simp only [A, Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
            Matrix.mul_assoc]
        rw [map_smul, ← hAv, hv_lin, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      obtain ⟨hCv, hLv⟩ := (hmem_V v).mp (hP_range ▸ hv_range)
      exact ⟨v, hCv, hLv, hv_norm, hv_quad.symm.trans (hquad_V v (hP_range ▸ hv_range))⟩
    · obtain ⟨f₀, hf₀V, hf₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_ker
      have hp : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
      let u := ‖f₀‖⁻¹ • f₀
      have huV : u ∈ V := V.smul_mem ‖f₀‖⁻¹ hf₀V
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
          inv_mul_cancel₀ hp.ne']
      obtain ⟨hCu, hLu⟩ := (hmem_V u).mp huV
      have h0 : 0 ≤ u.ofLp ⬝ᵥ M *ᵥ u.ofLp := by
        simpa only [star_trivial] using hM_psd.dotProduct_mulVec_nonneg u.ofLp
      have hle : u.ofLp ⬝ᵥ M *ᵥ u.ofLp ≤ 0 := by
        rw [← hquad_V u huV]
        simpa only [RCLike.re_to_real, real_symm_inner_eq_dotProduct, hu_norm, one_pow, mul_one,
          ← hzero] using hA.re_inner_le_maxEigenvalue_mul_norm_sq u
      exact ⟨u, hCu, hLu, hu_norm, hzero.symm.trans (le_antisymm h0 hle)⟩
  have hgreat : IsGreatest unitSet hA.maxEigenvalue := ⟨hmax_mem, hle_max⟩
  exact ⟨hgreat.csSup_eq.symm, hgreat, (isHermitian_maxEigenvalue_eq_iSup_rayleighQuotient hA).1⟩

/-- **Discrete relative uncertainty bound (Section 4, Eq. (14), line 266)**: for any orthogonal
projector `Ptilde` onto `ker C ∩ ker L` and `M = discreteStrainGramian B K T`, consistent discrete
force solutions `f₁, f₂` satisfy `‖B K⁻¹ T (f₁ - f₂)‖² ≤ λ_max(Ptilde * M * Ptilde) ‖f₁ - f₂‖²`. -/
theorem discrete_uncertainty_discrepancy_bound {nG m nE nN nF : ℕ} [NeZero nF]
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (B : Matrix (Fin nE) (Fin nN) ℝ) (K : Matrix (Fin nN) (Fin nN) ℝ)
    (T : Matrix (Fin nN) (Fin nF) ℝ) (Ptilde : Matrix (Fin nF) (Fin nF) ℝ)
    (hP_symm : Ptilde.IsSymm) (hP_idem : Ptilde * Ptilde = Ptilde)
    (hP_range : LinearMap.range Ptilde.toEuclideanLin =
      LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)
    {cF : EuclideanSpace ℝ (Fin m)} {E : EuclideanSpace ℝ (Fin nG)}
    {f₁ f₂ : EuclideanSpace ℝ (Fin nF)}
    (hCf₁ : C.toEuclideanLin f₁ = cF) (hCf₂ : C.toEuclideanLin f₂ = cF)
    (hLf₁ : L.toEuclideanLin f₁ = E) (hLf₂ : L.toEuclideanLin f₂ = E) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_projectedGramian hP_symm (isSymm_discreteStrainGramian B K T))
    ‖(B * K⁻¹ * T).toEuclideanLin (f₁ - f₂)‖ ^ 2 ≤ hA.maxEigenvalue * ‖f₁ - f₂‖ ^ 2 := by
  dsimp only
  set hA := Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_projectedGramian hP_symm (isSymm_discreteStrainGramian B K T))
  have hdiff_mem : f₁ - f₂ ∈ LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin := by
    simp only [Submodule.mem_inf, LinearMap.mem_ker, map_sub, hCf₁, hCf₂, hLf₁, hLf₂, sub_self,
      and_self]
  have hquad : ‖(B * K⁻¹ * T).toEuclideanLin (f₁ - f₂)‖ ^ 2 =
      ⟪f₁ - f₂, (Ptilde * discreteStrainGramian B K T * Ptilde).toEuclideanLin (f₁ - f₂)⟫_ℝ := by
    rw [real_symm_inner_eq_dotProduct, quadratic_projectedGramian_eq hP_symm,
      toEuclideanLin_orthProj_eq_self hP_idem hP_range hdiff_mem, dotProduct_discreteStrainGramian]
  rw [hquad]
  simpa only [RCLike.re_to_real] using hA.re_inner_le_maxEigenvalue_mul_norm_sq (f₁ - f₂)

/-- Relative discrete strain discrepancy bound for distinct consistent solutions `f₁ ≠ f₂`. -/
theorem discrete_relative_uncertainty_bound {nG m nE nN nF : ℕ} [NeZero nF]
    (L : Matrix (Fin nG) (Fin nF) ℝ) (C : Matrix (Fin m) (Fin nF) ℝ)
    (B : Matrix (Fin nE) (Fin nN) ℝ) (K : Matrix (Fin nN) (Fin nN) ℝ)
    (T : Matrix (Fin nN) (Fin nF) ℝ) (Ptilde : Matrix (Fin nF) (Fin nF) ℝ)
    (hP_symm : Ptilde.IsSymm) (hP_idem : Ptilde * Ptilde = Ptilde)
    (hP_range : LinearMap.range Ptilde.toEuclideanLin =
      LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin)
    {cF : EuclideanSpace ℝ (Fin m)} {E : EuclideanSpace ℝ (Fin nG)}
    {f₁ f₂ : EuclideanSpace ℝ (Fin nF)}
    (hCf₁ : C.toEuclideanLin f₁ = cF) (hCf₂ : C.toEuclideanLin f₂ = cF)
    (hLf₁ : L.toEuclideanLin f₁ = E) (hLf₂ : L.toEuclideanLin f₂ = E) (hne : f₁ ≠ f₂) :
    let hA := Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_projectedGramian hP_symm (isSymm_discreteStrainGramian B K T))
    ‖(B * K⁻¹ * T).toEuclideanLin (f₁ - f₂)‖ ^ 2 / ‖f₁ - f₂‖ ^ 2 ≤ hA.maxEigenvalue :=
  (div_le_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))).mpr
    (discrete_uncertainty_discrepancy_bound L C B K T Ptilde hP_symm hP_idem hP_range
      hCf₁ hCf₂ hLf₁ hLf₂)

end DiscreteUncertainty

/-! ### 3. Source Discrepancy Counterexamples -/

section SourceErrataWitnesses

/-- General factor-of-4 discrepancy between the omitted-`1/2` formula in Section 4, Eq. (13)
(`hedm_strain_recovery.tex:254`, `∫ |∇u + ∇uᵀ|²`) and the tensorial symmetric strain formula in
line 252 (`∫ |(1/2)(∇u + ∇uᵀ)|²`). -/
theorem doubledStrainNormSq_eq_four_mul_subdomainStrainNormSq {d : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (S : Set (EuclideanSpace ℝ (Fin d)))
    (u : SobolevH1Vec Ω) :
    (∑ i : Fin d, ∑ j : Fin d, ∫ x in S,
      (((w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2
        ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      4 * subdomainStrainNormSq S u := by
  simp_rw [subdomainStrainNormSq_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j) =
      (2 : ℝ) • sobolevSymmStrainL u i j := by rw [sobolevSymmStrainL_apply, smul_smul]; norm_num
  have hae : (fun x ↦ (((w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j) :
        Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
          EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2) =ᵐ[
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict S]
      fun x ↦ 4 * ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin d) → ℝ) x) ^ 2 := by
    rw [hsum]; filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (2 : ℝ) (sobolevSymmStrainL u i j))]
      with x hx; simp only [hx, Pi.smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae, integral_const_mul]

private def ballLinearDisp (i : Fin 2) :
    W1p volume (⟨Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1, Metric.isOpen_ball⟩ :
      Opens (EuclideanSpace ℝ (Fin 2))) 2 :=
  let U : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let μ := volume.restrict (U : Set (EuclideanSpace ℝ (Fin 2)))
  have _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  let hmem : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) 2 μ := by
    refine MemLp.mono' (memLp_const (1 : ℝ))
      (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem Metric.isOpen_ball.measurableSet] with x hx
    change x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 at hx
    rw [mem_ball_zero_iff] at hx
    exact (Real.norm_eq_abs _).symm ▸ (PiLp.norm_apply_le x i).trans hx.le
  let ei : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
  W1p.mk (hmem.toLp _) (Lp.const 2 _ ei) <| by
    let p : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
    have hdiff : ∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin 2))),
        DifferentiableAt ℝ (p : EuclideanSpace ℝ (Fin 2) → ℝ) x := fun _ _ ↦ p.differentiableAt
    have hfderiv (x : EuclideanSpace ℝ (Fin 2)) :
        fderiv ℝ (p : EuclideanSpace ℝ (Fin 2) → ℝ) x = innerSL ℝ ei := by
      rw [p.hasFDerivAt.fderiv]
      ext v; change v i = ⟪ei, v⟫_ℝ; simp [ei, EuclideanSpace.inner_single_left]
    have hloc : LocallyIntegrableOn (fderiv ℝ (p : EuclideanSpace ℝ (Fin 2) → ℝ))
        (U : Set (EuclideanSpace ℝ (Fin 2))) volume := by
      rw [show fderiv ℝ (p : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ innerSL ℝ ei from
        funext hfderiv]; exact locallyIntegrableOn_const _
    refine ((hasWeakFDerivOn_of_differentiableOn hloc hdiff).congr_ae
      hmem.coeFn_toLp.symm).congr_ae_deriv ?_
    filter_upwards [Lp.coeFn_const 2 μ ei] with x hx; rw [hfderiv x, hx]; rfl

/-- **Erratum 1 witness (Section 4, Eq. (13), `hedm_strain_recovery.tex:254` vs. line 252)**: on
`Ω = B(0, 1) ⊆ ℝ²`, `u(x) = x` has `0 < subdomainStrainNormSq univ u`, whereas the omitted-`1/2`
formula in Eq. (13) evaluates to
`4 * subdomainStrainNormSq univ u > subdomainStrainNormSq univ u`. -/
theorem erratum_eq254_factor_four_witness :
    let Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ u : SobolevH1Vec Ω,
      let eq254Val := ∑ i : Fin 2, ∑ j : Fin 2, ∫ x in (univ : Set (EuclideanSpace ℝ (Fin 2))),
        (((w1pPartialDerivL j (u i) + w1pPartialDerivL i (u j) :
          Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))) :
            EuclideanSpace ℝ (Fin 2) → ℝ) x) ^ 2
          ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2))))
      0 < subdomainStrainNormSq univ u ∧ eq254Val = 4 * subdomainStrainNormSq univ u ∧
        subdomainStrainNormSq univ u < eq254Val := by
  dsimp only
  set Ω : Opens (EuclideanSpace ℝ (Fin 2)) := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  set μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 2)))
  let u : SobolevH1Vec Ω := WithLp.toLp 2 ballLinearDisp
  refine ⟨u, ?_⟩
  have _ : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
  have hdiag : sobolevSymmStrainL u 0 0 = Lp.const 2 μ (1 : ℝ) := by
    rw [sobolevSymmStrainL_diag u 0]; refine Lp.ext_iff.mpr ?_
    have hg_ae : (W1p.gradient (u 0) : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ]
        fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      change (W1p.gradient (ballLinearDisp 0) :
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] _
      dsimp only [ballLinearDisp]; rw [W1p.gradient_mk]; exact Lp.coeFn_const 2 μ _
    filter_upwards [w1pPartialDerivL_apply_ae 0 (u 0), Lp.coeFn_const 2 μ (1 : ℝ), hg_ae]
      with x h1 h2 h3
    rw [h1, h2, h3, EuclideanSpace.inner_single_right]; simp [Function.const_apply]
  have h00_pos : 0 < ∫ x in (univ : Set (EuclideanSpace ℝ (Fin 2))),
      ((sobolevSymmStrainL u 0 0 : EuclideanSpace ℝ (Fin 2) → ℝ) x) ^ 2 ∂μ := by
    rw [Measure.restrict_univ, hdiag]
    have hae : (fun x ↦ ((Lp.const 2 μ (1 : ℝ) : EuclideanSpace ℝ (Fin 2) → ℝ) x) ^ 2) =ᵐ[μ]
        fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx; rw [hx]; norm_num
    rw [integral_congr_ae hae, integral_const, smul_eq_mul, mul_one]
    simpa only [Measure.real_def, μ, Measure.restrict_apply_univ] using ENNReal.toReal_pos
      (Ω.isOpen.measure_pos volume ⟨0, Metric.mem_ball_self one_pos⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  have hnn (i j : Fin 2) : 0 ≤ ∫ x in (univ : Set (EuclideanSpace ℝ (Fin 2))),
      ((sobolevSymmStrainL u i j : EuclideanSpace ℝ (Fin 2) → ℝ) x) ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_pos : 0 < subdomainStrainNormSq univ u := by
    rw [subdomainStrainNormSq_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    linarith [hnn 0 1, hnn 1 0, hnn 1 1]
  have heq4 := doubledStrainNormSq_eq_four_mul_subdomainStrainNormSq univ u
  exact ⟨hsub_pos, heq4, by rw [heq4]; linarith⟩

/-- **Erratum 2 witness (oblique projection failure in Section 4, Eq. (14),
`hedm_strain_recovery.tex:263–266`)**: for
`C = L = ![![0, 1]]`, `M = discreteStrainGramian 1 1 1 = 1`, and the oblique projector
`Ptilde = ![![1, 3], ![0, 0]]` onto `ker C ∩ ker L = span{(1, 0)}`, `Ptilde * M * Ptilde` is not
symmetric, its Rayleigh quotient at `(1, 1)` equals `2 > 1`, and `Ptildeᵀ * M * Ptilde` has
maximum eigenvalue `10 > 1`. -/
theorem erratum_oblique_projection_counterexample :
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let M : Matrix (Fin 2) (Fin 2) ℝ := discreteStrainGramian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
    let Ptilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![0, 0]]
    let f₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let unitSet := {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2),
      C.toEuclideanLin f = 0 ∧ L.toEuclideanLin f = 0 ∧ ‖f‖ = 1 ∧ r = f.ofLp ⬝ᵥ M *ᵥ f.ofLp}
    Ptilde * Ptilde = Ptilde ∧
      LinearMap.range Ptilde.toEuclideanLin =
        LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin ∧
      ¬ Ptilde.IsSymm ∧ ¬ (Ptilde * M * Ptilde).IsSymm ∧ sSup unitSet = 1 ∧ f₀ ≠ 0 ∧
      sSup unitSet < (f₀.ofLp ⬝ᵥ (Ptilde * M * Ptilde) *ᵥ f₀.ofLp) / ‖f₀‖ ^ 2 ∧
      (∃ hQ : (Ptildeᵀ * M * Ptilde).IsSymm,
        sSup unitSet < (Matrix.isHermitian_iff_isSymm.mpr hQ).maxEigenvalue) := by
  dsimp only
  set C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  set L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  set M : Matrix (Fin 2) (Fin 2) ℝ := discreteStrainGramian (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1
  set Ptilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 3], ![0, 0]]
  set f₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hM1 : M = 1 := by
    simp only [M, discreteStrainGramian_def, inv_one, Matrix.transpose_one, Matrix.mul_one]
  have hP_idem : Ptilde * Ptilde = Ptilde := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ptilde, Matrix.mul_apply, Fin.sum_univ_two]
  have hP_notSymm : ¬ Ptilde.IsSymm := fun h ↦ by
    have h01 := congrFun (congrFun h.eq 0) 1; simp [Ptilde] at h01
  have hPMP_notSymm : ¬ (Ptilde * M * Ptilde).IsSymm := by rwa [hM1, Matrix.mul_one, hP_idem]
  have hrange : LinearMap.range Ptilde.toEuclideanLin =
      LinearMap.ker C.toEuclideanLin ⊓ LinearMap.ker L.toEuclideanLin := by
    ext x; constructor
    · rintro ⟨y, rfl⟩
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.toLpLin_apply]
      constructor <;> exact WithLp.ofLp_injective 2 (by
        ext i; fin_cases i; simp [C, L, Ptilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
    · intro hx
      simp only [Submodule.mem_inf, LinearMap.mem_ker, Matrix.toLpLin_apply] at hx
      have hx1 : x.ofLp 1 = 0 := by
        simpa [C, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
          congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hx.1
      refine ⟨x, WithLp.ofLp_injective 2 ?_⟩
      ext i; fin_cases i <;> simp [Ptilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hx1]
  have hsup1 : sSup {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2),
      C.toEuclideanLin f = 0 ∧ L.toEuclideanLin f = 0 ∧ ‖f‖ = 1 ∧
        r = f.ofLp ⬝ᵥ M *ᵥ f.ofLp} = 1 := by
    have heq : {r : ℝ | ∃ f : EuclideanSpace ℝ (Fin 2), C.toEuclideanLin f = 0 ∧
        L.toEuclideanLin f = 0 ∧ ‖f‖ = 1 ∧ r = f.ofLp ⬝ᵥ M *ᵥ f.ofLp} = {(1 : ℝ)} := by
      ext r; constructor
      · rintro ⟨f, _, _, hf_norm, rfl⟩
        have hdot : f.ofLp ⬝ᵥ f.ofLp = ‖f‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
        rw [Set.mem_singleton_iff, hM1, Matrix.one_mulVec, hdot, hf_norm, one_pow]
      · rintro rfl
        let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
        have hsq : ‖e₀‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Fin.sum_univ_two]
        refine ⟨e₀, WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [e₀, C]),
          WithLp.ofLp_injective 2 (by ext i; fin_cases i; simp [e₀, L]),
          by nlinarith [norm_nonneg e₀],
          by rw [hM1, Matrix.one_mulVec]; simp [e₀, dotProduct, Fin.sum_univ_two]⟩
    rw [heq, csSup_singleton]
  have hf₀_norm_sq : ‖f₀‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [f₀, Fin.sum_univ_two]; norm_num
  have hf₀_ne : f₀ ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero, zero_pow two_ne_zero] at hf₀_norm_sq; norm_num at hf₀_norm_sq
  have hray_gt : (1 : ℝ) < (f₀.ofLp ⬝ᵥ (Ptilde * M * Ptilde) *ᵥ f₀.ofLp) / ‖f₀‖ ^ 2 := by
    have hdot : f₀.ofLp ⬝ᵥ Ptilde *ᵥ f₀.ofLp = 4 := by
      simp [f₀, Ptilde, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hM1, Matrix.mul_one, hP_idem, hf₀_norm_sq, hdot]; norm_num
  have hQ_symm : (Ptildeᵀ * M * Ptilde).IsSymm := by
    ext i j; rw [hM1, Matrix.mul_one]; fin_cases i <;> fin_cases j <;>
      simp [Ptilde, Matrix.mul_apply, Fin.sum_univ_two]
  have hQ_eig : (Matrix.isHermitian_iff_isSymm.mpr hQ_symm).maxEigenvalue = 10 := by
    have hQ_eq : Ptildeᵀ * M * Ptilde = Matrix.of ![![1, 3], ![3, 9]] := by
      rw [hM1, Matrix.mul_one]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [Ptilde, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    have htr : (Ptildeᵀ * M * Ptilde).trace = 10 := by rw [hQ_eq, Matrix.trace_fin_two]; norm_num
    have hdet : (Ptildeᵀ * M * Ptilde).det = 0 := by rw [hQ_eq, Matrix.det_fin_two]; norm_num
    rw [Matrix.maxEigenvalue_fin_two_of_isSymm hQ_symm, htr, hdet,
      show (10 : ℝ) ^ 2 - 4 * 0 = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  exact ⟨hP_idem, hrange, hP_notSymm, hPMP_notSymm, hsup1, hf₀_ne, hsup1.symm ▸ hray_gt,
    hQ_symm, by rw [hsup1, hQ_eig]; norm_num⟩

end SourceErrataWitnesses

end Papers.arxiv_2505_00834
