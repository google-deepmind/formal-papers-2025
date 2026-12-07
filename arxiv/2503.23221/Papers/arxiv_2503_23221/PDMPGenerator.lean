module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, "Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets", arXiv:2503.23221 (v1),
https://arxiv.org/abs/2503.23221. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import Papers.arxiv_2503_23221.RecordProcess

import Mathlib.Analysis.Calculus.MeanValue
import Papers.arxiv_2503_23221.Preliminaries

/-!
# PDMP Infinitesimal Generator and Banach-Space Semigroup (`arXiv:2503.23221`, §2.2)

Formalizes the PDMP infinitesimal generator `\mathcal{U}`, the Banach space
`PDMPObs K` (`\mathcal{M}_0`) of bounded measurable observables on `[0, 1] × K`, the
operator-exponential Markov semigroup `\mathcal{P}_t = \exp(t \mathcal{U})`, and uniqueness for
the Kolmogorov Cauchy problem `\partial_t z = \mathcal{U} z` from Section 2.2 of
Rolando Rubilar-Torrealba, Lisandro Fermin, and Soledad Torres, *Modeling Maximum drawdown Records
with Piecewise Deterministic Markov Processe in Capital Markets* (`arXiv:2503.23221v1`).

## Main declarations

- **PDMP generator and bounded measurable observable space `\mathcal{M}_0`**: `pdmpGenerator`,
  `BoundedMeasurableIcc`, `PDMPObs`, `extendPDMPObs`, `measurable_extendPDMPObs`,
  `continuous_extendPDMPObs`, `measurable_pdmpGenerator_apply`, `continuous_pdmpGenerator_apply`.
- **Bounded generator operator and Markov semigroup**: `pdmpGeneratorCLM`, `pdmpSemigroupCLM`,
  `pdmpSemigroupCLM_zero`, `pdmpSemigroupCLM_add`, `hasDerivAt_pdmpSemigroupCLM`,
  `hasDerivAt_pdmpSemigroupCLM_apply`, `pdmpSemigroupCLM_unique`,
  `pdmpSemigroupCLM_unique_nonneg`.

## Source correspondence

- Section 2.2 (`template.tex`, line 357): `\mathcal{M}_0`, the set of bounded measurable
  real-valued functions on `E = [0, 1] × K`.
- Eq. (8): PDMP infinitesimal generator
  `\mathcal{U} f(r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j} \int_{[0,1]}
  (f(r + \rho(1 - r), j) - f(r, \nu)) G_j(d\rho)`.
- Eq. (10): Markov semigroup `\mathcal{P}_t = \exp(t \mathcal{U})` on
  `\mathcal{M}_0` and transport differential equation
  `\partial_t z(t, r, \nu) = \mathcal{U} z(t, r, \nu)`, `z(0, r, \nu) = f(r, \nu)`.
-/

public section

open Filter Finset Function MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2503_23221

section BoundedMeasurableObs

/-- Bounded measurable real-valued function on `[0, 1]`, equipped with the supremum norm. -/
structure BoundedMeasurableIcc where
  /-- Underlying function `[0, 1] → ℝ`. -/
  toFun : Set.Icc (0 : ℝ) 1 → ℝ
  /-- Measurability on `[0, 1]`. -/
  measurable_toFun : Measurable toFun
  /-- Uniform boundedness on `[0, 1]`. -/
  bounded_toFun : ∃ C : ℝ, ∀ r : Set.Icc (0 : ℝ) 1, |toFun r| ≤ C

namespace BoundedMeasurableIcc

instance instFunLike : FunLike BoundedMeasurableIcc (Set.Icc (0 : ℝ) 1) ℝ where
  coe := toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : BoundedMeasurableIcc} (h : ∀ r, f r = g r) : f = g :=
  DFunLike.ext f g h

lemma measurable (f : BoundedMeasurableIcc) : Measurable f :=
  f.measurable_toFun

lemma bddAbove_range_abs (f : BoundedMeasurableIcc) :
    BddAbove (Set.range fun r ↦ |f r|) := by
  obtain ⟨C, hC⟩ := f.bounded_toFun
  exact ⟨C, by rintro _ ⟨r, rfl⟩; exact hC r⟩

instance instZero : Zero BoundedMeasurableIcc where
  zero := ⟨0, measurable_const, ⟨0, fun _ ↦ by simp⟩⟩

instance instAdd : Add BoundedMeasurableIcc where
  add f g := ⟨f.toFun + g.toFun, f.measurable_toFun.add g.measurable_toFun, by
    obtain ⟨Cf, hf⟩ := f.bounded_toFun
    obtain ⟨Cg, hg⟩ := g.bounded_toFun
    exact ⟨Cf + Cg, fun r ↦ (abs_add_le (f.toFun r) (g.toFun r)).trans (add_le_add (hf r) (hg r))⟩⟩

instance instNeg : Neg BoundedMeasurableIcc where
  neg f := ⟨-f.toFun, f.measurable_toFun.neg, by
    obtain ⟨C, hC⟩ := f.bounded_toFun
    exact ⟨C, fun r ↦ by simpa using hC r⟩⟩

instance instSub : Sub BoundedMeasurableIcc where
  sub f g := ⟨f.toFun - g.toFun, f.measurable_toFun.sub g.measurable_toFun, by
    obtain ⟨Cf, hf⟩ := f.bounded_toFun
    obtain ⟨Cg, hg⟩ := g.bounded_toFun
    exact ⟨Cf + Cg, fun r ↦ (abs_sub (f.toFun r) (g.toFun r)).trans (add_le_add (hf r) (hg r))⟩⟩

instance instSMulReal : SMul ℝ BoundedMeasurableIcc where
  smul c f := ⟨c • f.toFun, f.measurable_toFun.const_smul c, by
    obtain ⟨C, hC⟩ := f.bounded_toFun
    exact ⟨|c| * C, fun r ↦ by
      simpa [smul_eq_mul, abs_mul] using mul_le_mul_of_nonneg_left (hC r) (abs_nonneg c)⟩⟩

@[simp] theorem coe_zero : ((0 : BoundedMeasurableIcc) : Set.Icc (0 : ℝ) 1 → ℝ) = 0 := rfl
@[simp] theorem coe_add (f g : BoundedMeasurableIcc) : ⇑(f + g) = ⇑f + ⇑g := rfl
@[simp] theorem coe_neg (f : BoundedMeasurableIcc) : ⇑(-f) = -⇑f := rfl
@[simp] theorem coe_sub (f g : BoundedMeasurableIcc) : ⇑(f - g) = ⇑f - ⇑g := rfl
@[simp] theorem coe_smul (c : ℝ) (f : BoundedMeasurableIcc) : ⇑(c • f) = c • ⇑f := rfl

instance instAddCommGroup : AddCommGroup BoundedMeasurableIcc where
  add_assoc f g h := ext fun r ↦ add_assoc (f r) (g r) (h r)
  zero_add f := ext fun r ↦ zero_add (f r)
  add_zero f := ext fun r ↦ add_zero (f r)
  neg_add_cancel f := ext fun r ↦ neg_add_cancel (f r)
  add_comm f g := ext fun r ↦ add_comm (f r) (g r)
  sub_eq_add_neg f g := ext fun r ↦ sub_eq_add_neg (f r) (g r)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModuleReal : Module ℝ BoundedMeasurableIcc where
  one_smul f := ext fun r ↦ one_smul ℝ (f r)
  mul_smul a b f := ext fun r ↦ mul_smul a b (f r)
  smul_zero a := ext fun _ ↦ smul_zero a
  smul_add a f g := ext fun r ↦ smul_add a (f r) (g r)
  add_smul a b f := ext fun r ↦ add_smul a b (f r)
  zero_smul f := ext fun r ↦ zero_smul ℝ (f r)

noncomputable instance instNorm : Norm BoundedMeasurableIcc where
  norm f := ⨆ r : Set.Icc (0 : ℝ) 1, |f r|

theorem norm_def (f : BoundedMeasurableIcc) :
    ‖f‖ = ⨆ r : Set.Icc (0 : ℝ) 1, |f r| := rfl

theorem norm_coe_le_norm (f : BoundedMeasurableIcc) (r : Set.Icc (0 : ℝ) 1) :
    |f r| ≤ ‖f‖ :=
  le_ciSup f.bddAbove_range_abs r

theorem norm_le (f : BoundedMeasurableIcc) {C : ℝ} (_hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ r, |f r| ≤ C :=
  ⟨fun h r ↦ (norm_coe_le_norm f r).trans h, fun h ↦ ciSup_le h⟩

private lemma norm_nonneg' (f : BoundedMeasurableIcc) : 0 ≤ ‖f‖ :=
  Real.iSup_nonneg fun _ ↦ abs_nonneg _

private lemma norm_smul_le' (c : ℝ) (f : BoundedMeasurableIcc) : ‖c • f‖ ≤ |c| * ‖f‖ :=
  (norm_le _ (mul_nonneg (abs_nonneg c) (norm_nonneg' f))).mpr fun r ↦ by
    rw [coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (norm_coe_le_norm f r) (abs_nonneg c)

lemma normedSpaceCore : NormedSpace.Core ℝ BoundedMeasurableIcc where
  norm_nonneg := norm_nonneg'
  norm_smul c f := by
    refine le_antisymm ?_ ?_
    · simpa [Real.norm_eq_abs] using norm_smul_le' c f
    · by_cases hc : c = 0
      · subst hc
        simp [norm_nonneg']
      · have h1 := norm_smul_le' c⁻¹ (c • f)
        rw [inv_smul_smul₀ hc, abs_inv] at h1
        rw [Real.norm_eq_abs]
        have hcpos : 0 < |c| := abs_pos.mpr hc
        have hmul := mul_le_mul_of_nonneg_left h1 hcpos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hcpos.ne', one_mul] at hmul
  norm_triangle f g :=
    (norm_le _ (add_nonneg (norm_nonneg' f) (norm_nonneg' g))).mpr fun r ↦
      (abs_add_le (f r) (g r)).trans
        (add_le_add (norm_coe_le_norm f r) (norm_coe_le_norm g r))
  norm_eq_zero_iff f :=
    ⟨fun h ↦ ext fun r ↦
        abs_eq_zero.mp (le_antisymm ((norm_coe_le_norm f r).trans h.le) (abs_nonneg _)),
      by rintro rfl; simp [norm_def]⟩

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup BoundedMeasurableIcc :=
  NormedAddCommGroup.ofCore normedSpaceCore

noncomputable instance instNormedSpaceReal : NormedSpace ℝ BoundedMeasurableIcc :=
  NormedSpace.ofCore normedSpaceCore

instance instCompleteSpace : CompleteSpace BoundedMeasurableIcc := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt : ∀ r : Set.Icc (0 : ℝ) 1, CauchySeq (fun n ↦ u n r) := by
    intro r
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd ⊢
    exact (norm_coe_le_norm (u m - u n) r).trans_lt hd
  have hlim : ∀ r : Set.Icc (0 : ℝ) 1,
      Tendsto (fun n ↦ u n r) atTop (𝓝 (limUnder atTop (fun n ↦ u n r))) := fun r ↦
    let ⟨_, ha⟩ := cauchySeq_tendsto_of_complete (hpt r)
    tendsto_nhds_limUnder ⟨_, ha⟩
  let g : Set.Icc (0 : ℝ) 1 → ℝ := fun r ↦ limUnder atTop (fun n ↦ u n r)
  have hg_meas : Measurable g :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable) (tendsto_pi_nhds.mpr hlim)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu 1 zero_lt_one
  have hg_bdd : ∀ r : Set.Icc (0 : ℝ) 1, |g r| ≤ ‖u N₀‖ + 1 := by
    intro r
    have hle : ∀ n ≥ N₀, |u n r| ≤ ‖u N₀‖ + 1 := fun n hn ↦ by
      have hd : ‖u n - u N₀‖ < 1 := by simpa [dist_eq_norm] using hN₀ n hn N₀ le_rfl
      have hsub : |u n r - u N₀ r| ≤ 1 := (norm_coe_le_norm (u n - u N₀) r).trans hd.le
      linarith [abs_sub_abs_le_abs_sub (u n r) (u N₀ r), norm_coe_le_norm (u N₀) r]
    exact le_of_tendsto (hlim r).abs (eventually_atTop.mpr ⟨N₀, hle⟩)
  let G : BoundedMeasurableIcc := ⟨g, hg_meas, ⟨‖u N₀‖ + 1, hg_bdd⟩⟩
  refine ⟨G, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - G‖ ≤ ε / 2 := (norm_le _ (half_pos hε).le).mpr fun r ↦ by
    have hpt_le : ∀ m ≥ N, |u n r - u m r| ≤ ε / 2 := fun m hm ↦ by
      have hd : ‖u n - u m‖ < ε / 2 := by simpa [dist_eq_norm] using hN n hn m hm
      exact (norm_coe_le_norm (u n - u m) r).trans hd.le
    have htend : Tendsto (fun m ↦ |u n r - u m r|) atTop (𝓝 |u n r - G r|) :=
      (tendsto_const_nhds.sub (hlim r)).abs
    exact le_of_tendsto htend (eventually_atTop.mpr ⟨N, hpt_le⟩)
  exact hle.trans_lt (half_lt_self hε)

/-- Pointwise evaluation as a continuous linear functional on `BoundedMeasurableIcc`. -/
@[expose] noncomputable def evalCLM (r : Set.Icc (0 : ℝ) 1) : BoundedMeasurableIcc →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f r
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun f ↦ by simpa using norm_coe_le_norm f r)

@[simp]
theorem evalCLM_apply (r : Set.Icc (0 : ℝ) 1) (f : BoundedMeasurableIcc) :
    evalCLM r f = f r := rfl

/-- Embed a continuous function on `[0, 1]` into `BoundedMeasurableIcc`. -/
@[expose] noncomputable def ofContinuous (f : ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ) :
    BoundedMeasurableIcc :=
  ⟨f, f.continuous.measurable, ⟨‖f‖, fun r ↦ ContinuousMap.norm_coe_le_norm f r⟩⟩

@[simp]
theorem coe_ofContinuous (f : ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ) :
    ⇑(ofContinuous f) = ⇑f := rfl

end BoundedMeasurableIcc

end BoundedMeasurableObs

section GeneratorAndSemigroup

/-- **PDMP infinitesimal generator** `\mathcal{U}` acting on `f : ℝ → K → ℝ`
(Eq. (8)):
`\mathcal{U} f(r, \nu) = \lambda_\nu \sum_{j \in K} q_{\nu j}
\int_{[0, 1]} (f(r + \rho(1 - r), j) - f(r, \nu)) G_j(d\rho)`. -/
@[expose] noncomputable def pdmpGenerator {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (f : ℝ → K → ℝ) (r : ℝ) (ν : K) : ℝ :=
  lam ν * ∑ j : K, Q ν j *
    ∫ ρ in Set.Icc (0 : ℝ) 1, (f (recordUpdate r ρ) j - f r ν) ∂(G j)

/-- Definitional unfolding of `pdmpGenerator`. -/
theorem pdmpGenerator_def {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (f : ℝ → K → ℝ) (r : ℝ) (ν : K) :
    pdmpGenerator lam Q G f r ν =
      lam ν * ∑ j : K, Q ν j *
        ∫ ρ in Set.Icc (0 : ℝ) 1, (f (recordUpdate r ρ) j - f r ν) ∂(G j) := rfl

/-- Pointwise evaluation of `pdmpGenerator`. -/
@[simp, grind =]
theorem pdmpGenerator_apply {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ)
    (f : ℝ → K → ℝ) (r : ℝ) (ν : K) :
    pdmpGenerator lam Q G f r ν =
      lam ν * ∑ j : K, Q ν j *
        ∫ ρ in Set.Icc (0 : ℝ) 1, (f (recordUpdate r ρ) j - f r ν) ∂(G j) := rfl

/-- Space `\mathcal{M}_0` of regime-indexed bounded measurable real-valued observables on
`[0, 1] × K`, equipped with the supremum norm (Section 2.2). -/
abbrev PDMPObs (K : Type*) :=
  K → BoundedMeasurableIcc

/-- Clamped extension of `f : PDMPObs K` to `ℝ → K → ℝ` via `Set.projIcc 0 1 zero_le_one`. -/
@[expose] noncomputable def extendPDMPObs {K : Type*} (f : PDMPObs K) (r : ℝ) (ν : K) : ℝ :=
  f ν (Set.projIcc (0 : ℝ) 1 zero_le_one r)

/-- Definitional unfolding of `extendPDMPObs`. -/
theorem extendPDMPObs_def {K : Type*} (f : PDMPObs K) (r : ℝ) (ν : K) :
    extendPDMPObs f r ν = f ν (Set.projIcc (0 : ℝ) 1 zero_le_one r) := rfl

/-- On `r ∈ [0, 1]`, `extendPDMPObs f r ν` equals `f ν ⟨r, hr⟩`. -/
@[simp]
theorem extendPDMPObs_of_mem {K : Type*} (f : PDMPObs K) {r : ℝ}
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (ν : K) :
    extendPDMPObs f r ν = f ν ⟨r, hr⟩ := by
  simp [extendPDMPObs_def, Set.projIcc_of_mem zero_le_one hr]

/-- Additivity of `extendPDMPObs` in the observable `f`. -/
@[simp]
theorem extendPDMPObs_add {K : Type*} (f g : PDMPObs K) (r : ℝ) (ν : K) :
    extendPDMPObs (f + g) r ν = extendPDMPObs f r ν + extendPDMPObs g r ν := rfl

/-- Scalar homogeneity of `extendPDMPObs` in the observable `f`. -/
@[simp]
theorem extendPDMPObs_smul {K : Type*} (c : ℝ) (f : PDMPObs K) (r : ℝ) (ν : K) :
    extendPDMPObs (c • f) r ν = c * extendPDMPObs f r ν := rfl

/-- Measurability of `r ↦ extendPDMPObs f r ν` on `ℝ` for every `f : PDMPObs K`. -/
lemma measurable_extendPDMPObs {K : Type*} (f : PDMPObs K) (ν : K) :
    Measurable (fun r ↦ extendPDMPObs f r ν) :=
  (f ν).measurable.comp continuous_projIcc.measurable

/-- Continuity of `r ↦ extendPDMPObs f r ν` on `ℝ` when `f ν` is continuous. -/
lemma continuous_extendPDMPObs {K : Type*} {f : PDMPObs K} (hf : ∀ j, Continuous (f j))
    (ν : K) :
    Continuous (fun r ↦ extendPDMPObs f r ν) :=
  (hf ν).comp continuous_projIcc

private lemma integrableOn_pdmpGenerator_diff {K : Type*}
    (G : Measure ℝ) [IsFiniteMeasure G] (f : PDMPObs K) (r : ℝ) (j ν : K) :
    IntegrableOn
      (fun ρ ↦ extendPDMPObs f (recordUpdate r ρ) j - extendPDMPObs f r ν)
      (Set.Icc (0 : ℝ) 1) G := by
  have hmeas : Measurable
      (fun ρ ↦ extendPDMPObs f (recordUpdate r ρ) j - extendPDMPObs f r ν) :=
    ((measurable_extendPDMPObs f j).comp
      (measurable_const.add (measurable_id.mul measurable_const))).sub measurable_const
  refine Integrable.integrableOn
    (Integrable.of_bound hmeas.aestronglyMeasurable (2 * ‖f j‖ + 2 * ‖f ν‖) ?_)
  refine ae_of_all _ fun ρ ↦ ?_
  rw [Real.norm_eq_abs, extendPDMPObs_def, extendPDMPObs_def]
  calc |f j (Set.projIcc 0 1 zero_le_one (recordUpdate r ρ)) -
        f ν (Set.projIcc 0 1 zero_le_one r)|
      ≤ |f j (Set.projIcc 0 1 zero_le_one (recordUpdate r ρ))| +
        |f ν (Set.projIcc 0 1 zero_le_one r)| := abs_sub _ _
    _ ≤ ‖f j‖ + ‖f ν‖ :=
        add_le_add (BoundedMeasurableIcc.norm_coe_le_norm (f j) _)
          (BoundedMeasurableIcc.norm_coe_le_norm (f ν) _)
    _ ≤ 2 * ‖f j‖ + 2 * ‖f ν‖ := by linarith [norm_nonneg (f j), norm_nonneg (f ν)]

/-- Measurability of `r ↦ \mathcal{U} f(r, \nu)` on `[0, 1]` for every `f : PDMPObs K`. -/
lemma measurable_pdmpGenerator_apply {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ) [∀ j, IsFiniteMeasure (G j)]
    (f : PDMPObs K) (ν : K) :
    Measurable (fun r : Set.Icc (0 : ℝ) 1 ↦
      pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν) := by
  classical
  simp only [pdmpGenerator_apply]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.mul ?_)
  have hmeas : Measurable (Function.uncurry fun (r : Set.Icc (0 : ℝ) 1) (ρ : ℝ) ↦
      extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) := by
    have hupd : Measurable (fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ recordUpdate p.1.1 p.2) := by
      simp only [recordUpdate_def]
      exact (continuous_subtype_val.comp continuous_fst).measurable.add
        (measurable_snd.mul (measurable_const.sub
          (continuous_subtype_val.comp continuous_fst).measurable))
    exact ((measurable_extendPDMPObs f j).comp hupd).sub
      ((measurable_extendPDMPObs f ν).comp
        (continuous_subtype_val.comp continuous_fst).measurable)
  have hrestrict : (fun r : Set.Icc (0 : ℝ) 1 ↦
      ∫ ρ in Set.Icc (0 : ℝ) 1,
        (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)) =
      fun r : Set.Icc (0 : ℝ) 1 ↦
        ∫ ρ, (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν)
          ∂((G j).restrict (Set.Icc (0 : ℝ) 1)) := rfl
  rw [hrestrict]
  exact (hmeas.stronglyMeasurable.integral_prod_right).measurable

/-- Continuity of `r ↦ \mathcal{U} f(r, \nu)` on `[0, 1]` when `f` is continuous. -/
lemma continuous_pdmpGenerator_apply {K : Type*} [Fintype K]
    (lam : K → ℝ) (Q : Matrix K K ℝ) (G : K → Measure ℝ) [∀ j, IsFiniteMeasure (G j)]
    {f : PDMPObs K} (hf : ∀ j, Continuous (f j)) (ν : K) :
    Continuous (fun r : Set.Icc (0 : ℝ) 1 ↦
      pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν) := by
  classical
  simp only [pdmpGenerator_apply]
  have hterm (j : K) : Continuous (fun r : Set.Icc (0 : ℝ) 1 ↦
      Q ν j * ∫ ρ in Set.Icc (0 : ℝ) 1,
        (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)) := by
    refine continuous_const.mul (continuous_parametric_integral_of_continuous
      (μ := G j) (s := Set.Icc (0 : ℝ) 1) ?_ isCompact_Icc)
    have hupd : Continuous (fun p : Set.Icc (0 : ℝ) 1 × ℝ ↦ recordUpdate p.1.1 p.2) := by
      simp only [recordUpdate_def]
      fun_prop
    exact ((continuous_extendPDMPObs hf j).comp hupd).sub
      ((continuous_extendPDMPObs hf ν).comp continuous_subtype_val.fst')
  refine continuous_const.mul (Finset.induction_on Finset.univ
    continuous_const fun j s hjs ih ↦ ?_)
  simp only [Finset.sum_insert hjs]
  exact (hterm j).add ih

/-- Pointwise uniform bound on the PDMP generator `\mathcal{U} f`. -/
lemma abs_pdmpGenerator_le {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    |pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν| ≤
      (2 * Finset.univ.sup' Finset.univ_nonempty lam) * ‖f‖ := by
  have hint_le (j : K) :
      |∫ ρ in Set.Icc (0 : ℝ) 1,
        (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)| ≤
      2 * ‖f‖ := by
    refine (norm_integral_le_integral_norm
      (fun ρ ↦ extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν)).trans ?_
    have hconst : (∫ _ in Set.Icc (0 : ℝ) 1, (2 * ‖f‖ : ℝ) ∂(G j)) ≤ 2 * ‖f‖ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
      have hm : (G j).real (Set.Icc (0 : ℝ) 1) ≤ 1 := by
        rw [Measure.real_def]
        have hle : G j (Set.Icc (0 : ℝ) 1) ≤ 1 :=
          (measure_mono (Set.subset_univ _)).trans_eq measure_univ
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
      exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (norm_nonneg f)) hm
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      integrableOn_const ?_).trans hconst
    refine (ae_restrict_iff' measurableSet_Icc).mpr (ae_of_all _ fun ρ hρ ↦ ?_)
    dsimp only
    rw [Real.norm_eq_abs, extendPDMPObs_of_mem f (recordUpdate_mem_Icc r.2 hρ),
      extendPDMPObs_of_mem f r.2]
    calc |f j ⟨recordUpdate r.1 ρ, recordUpdate_mem_Icc r.2 hρ⟩ - f ν r|
        ≤ |f j ⟨recordUpdate r.1 ρ, recordUpdate_mem_Icc r.2 hρ⟩| + |f ν r| := abs_sub _ _
      _ ≤ ‖f j‖ + ‖f ν‖ :=
          add_le_add (BoundedMeasurableIcc.norm_coe_le_norm (f j) _)
            (BoundedMeasurableIcc.norm_coe_le_norm (f ν) _)
      _ ≤ ‖f‖ + ‖f‖ := add_le_add (norm_le_pi_norm f j) (norm_le_pi_norm f ν)
      _ = 2 * ‖f‖ := by ring
  calc |pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν|
      = lam ν * |∑ j : K, Q ν j *
          ∫ ρ in Set.Icc (0 : ℝ) 1,
            (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)| := by
          rw [pdmpGenerator_apply, abs_mul, abs_of_nonneg (hlam ν)]
    _ ≤ lam ν * ∑ j : K, Q ν j * (2 * ‖f‖) := by
          refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)) (hlam ν)
          rw [abs_mul, abs_of_nonneg (Matrix.nonneg_of_mem_rowStochastic hQ)]
          exact mul_le_mul_of_nonneg_left (hint_le j) (Matrix.nonneg_of_mem_rowStochastic hQ)
    _ = lam ν * (2 * ‖f‖) := by
          rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hQ ν, one_mul]
    _ ≤ (2 * Finset.univ.sup' Finset.univ_nonempty lam) * ‖f‖ := by
          have hle : lam ν ≤ Finset.univ.sup' Finset.univ_nonempty lam :=
            Finset.le_sup' lam (Finset.mem_univ ν)
          nlinarith [norm_nonneg f]

/-- Bounded linear generator operator `\mathcal{U} : PDMPObs K →L[ℝ] PDMPObs K` on the Banach
space `\mathcal{M}_0` of bounded measurable observables over `[0, 1] × K`
(Eq. (8)). -/
@[expose] noncomputable def pdmpGeneratorCLM {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i)) :
    PDMPObs K →L[ℝ] PDMPObs K :=
  LinearMap.mkContinuous
    { toFun := fun f ν ↦
        ⟨fun r ↦ pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν,
          measurable_pdmpGenerator_apply lam Q G f ν,
          ⟨(2 * Finset.univ.sup' Finset.univ_nonempty lam) * ‖f‖,
            fun r ↦ abs_pdmpGenerator_le lam hlam Q hQ G hG f ν r⟩⟩
      map_add' := fun f g ↦ by
        ext ν r
        simp only [Pi.add_apply, BoundedMeasurableIcc.coe_add, pdmpGenerator_apply]
        change pdmpGenerator lam Q G (extendPDMPObs (f + g)) r.1 ν =
          pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν +
            pdmpGenerator lam Q G (extendPDMPObs g) r.1 ν
        simp only [pdmpGenerator_apply]
        have hint (j : K) :
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs (f + g) (recordUpdate r.1 ρ) j -
                extendPDMPObs (f + g) r.1 ν) ∂(G j)) =
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j)) +
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs g (recordUpdate r.1 ρ) j - extendPDMPObs g r.1 ν) ∂(G j)) := by
          rw [← integral_add (integrableOn_pdmpGenerator_diff (G j) f r.1 j ν)
            (integrableOn_pdmpGenerator_diff (G j) g r.1 j ν)]
          refine setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_
          simp only [extendPDMPObs_add]
          ring
        simp_rw [hint, mul_add, Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext ν r
        simp only [Pi.smul_apply, BoundedMeasurableIcc.coe_smul, smul_eq_mul, RingHom.id_apply]
        change pdmpGenerator lam Q G (extendPDMPObs (c • f)) r.1 ν =
          c * pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν
        simp only [pdmpGenerator_apply]
        have hint (j : K) :
            (∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs (c • f) (recordUpdate r.1 ρ) j -
                extendPDMPObs (c • f) r.1 ν) ∂(G j)) =
            c * ∫ ρ in Set.Icc (0 : ℝ) 1,
              (extendPDMPObs f (recordUpdate r.1 ρ) j - extendPDMPObs f r.1 ν) ∂(G j) := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Icc fun ρ _ ↦ ?_
          simp only [extendPDMPObs_smul]
          ring
        simp_rw [hint, mul_left_comm, ← Finset.mul_sum, mul_left_comm] }
    (2 * Finset.univ.sup' Finset.univ_nonempty lam)
    fun f ↦ by
      have hbound_nonneg : 0 ≤ (2 * Finset.univ.sup' Finset.univ_nonempty lam) * ‖f‖ :=
        mul_nonneg (mul_nonneg (by norm_num)
          (Finset.le_sup'_of_le lam (Finset.mem_univ (Classical.arbitrary K))
            (hlam (Classical.arbitrary K)))) (norm_nonneg f)
      rw [pi_norm_le_iff_of_nonneg hbound_nonneg]
      intro ν
      rw [BoundedMeasurableIcc.norm_le _ hbound_nonneg]
      intro r
      exact abs_pdmpGenerator_le lam hlam Q hQ G hG f ν r

/-- Pointwise evaluation of `pdmpGeneratorCLM`. -/
@[simp, grind =]
theorem pdmpGeneratorCLM_apply {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (ν : K) (r : Set.Icc (0 : ℝ) 1) :
    pdmpGeneratorCLM lam hlam Q hQ G hG f ν r =
      pdmpGenerator lam Q G (extendPDMPObs f) r.1 ν := rfl

/-- Operator-exponential **Markov semigroup** `\mathcal{P}_t = \exp(t \mathcal{U})` on
`PDMPObs K` (`\mathcal{M}_0`, Eq. (10)). -/
@[expose] noncomputable def pdmpSemigroupCLM {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t : ℝ) : PDMPObs K →L[ℝ] PDMPObs K :=
  NormedSpace.exp (t • pdmpGeneratorCLM lam hlam Q hQ G hG)

/-- Definitional unfolding of `pdmpSemigroupCLM`. -/
theorem pdmpSemigroupCLM_def {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (t : ℝ) :
    pdmpSemigroupCLM lam hlam Q hQ G hG t =
      NormedSpace.exp (t • pdmpGeneratorCLM lam hlam Q hQ G hG) := rfl

/-- At `t = 0`, `\mathcal{P}_0 = \mathrm{id}` (`z(0, r, \nu) = f(r, \nu)` in Eq. (10)). -/
@[simp]
theorem pdmpSemigroupCLM_zero {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i)) :
    pdmpSemigroupCLM lam hlam Q hQ G hG 0 = ContinuousLinearMap.id ℝ (PDMPObs K) := by
  rw [pdmpSemigroupCLM_def, zero_smul, NormedSpace.exp_zero]
  rfl

/-- Semigroup property `\mathcal{P}_{s + t} = \mathcal{P}_s \circ \mathcal{P}_t`. -/
theorem pdmpSemigroupCLM_add {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i)) (s t : ℝ) :
    pdmpSemigroupCLM lam hlam Q hQ G hG (s + t) =
      (pdmpSemigroupCLM lam hlam Q hQ G hG s).comp
        (pdmpSemigroupCLM lam hlam Q hQ G hG t) := by
  let U := pdmpGeneratorCLM lam hlam Q hQ G hG
  have hball (c : ℝ) : c • U ∈ Metric.eball (0 : PDMPObs K →L[ℝ] PDMPObs K)
      (NormedSpace.expSeries ℝ (PDMPObs K →L[ℝ] PDMPObs K)).radius :=
    (NormedSpace.expSeries_radius_eq_top ℝ (PDMPObs K →L[ℝ] PDMPObs K)).symm ▸ edist_lt_top _ _
  rw [pdmpSemigroupCLM_def, pdmpSemigroupCLM_def, pdmpSemigroupCLM_def, add_smul,
    NormedSpace.exp_add_of_commute_of_mem_ball (((Commute.refl U).smul_left s).smul_right t)
      (hball s) (hball t)]
  rfl

/-- **Kolmogorov transport PDE**: for `f : PDMPObs K`, the curve
`z(t) = \mathcal{P}_t f` is differentiable in `t` and satisfies `\partial_t z(t) = \mathcal{U} z(t)`
with `z(0) = f`. -/
theorem hasDerivAt_pdmpSemigroupCLM {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (t : ℝ) :
    HasDerivAt (fun u ↦ pdmpSemigroupCLM lam hlam Q hQ G hG u f)
      (pdmpGeneratorCLM lam hlam Q hQ G hG (pdmpSemigroupCLM lam hlam Q hQ G hG t f)) t := by
  have h := (hasDerivAt_exp_smul_const' (𝕂 := ℝ)
    (pdmpGeneratorCLM lam hlam Q hQ G hG) t).clm_apply (hasDerivAt_const t f)
  simpa [pdmpSemigroupCLM_def] using h

/-- Pointwise form of the Kolmogorov transport PDE: for
`(r, \nu) ∈ [0, 1] × K`, `z(t, r, \nu) = (\mathcal{P}_t f)(r, \nu)` satisfies
`\partial_t z(t, r, \nu) = \mathcal{U} z(t, \cdot, \cdot)(r, \nu)` and
`z(0, r, \nu) = f(r, \nu)`. -/
theorem hasDerivAt_pdmpSemigroupCLM_apply {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (ν : K) (r : Set.Icc (0 : ℝ) 1) (t : ℝ) :
    HasDerivAt (fun u ↦ pdmpSemigroupCLM lam hlam Q hQ G hG u f ν r)
      (pdmpGenerator lam Q G (extendPDMPObs (pdmpSemigroupCLM lam hlam Q hQ G hG t f)) r.1 ν)
      t := by
  let eval : PDMPObs K →L[ℝ] ℝ :=
    (BoundedMeasurableIcc.evalCLM r).comp (ContinuousLinearMap.proj ν)
  have h := eval.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pdmpSemigroupCLM lam hlam Q hQ G hG f t)
  convert h using 1 <;> rfl

/-- Uniqueness of solutions to the Cauchy problem `\partial_t z = \mathcal{U} z`, `z(0) = f`
in `PDMPObs K` (Eq. (10)). -/
theorem pdmpSemigroupCLM_unique {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (z : ℝ → PDMPObs K) (hz0 : z 0 = f)
    (hzderiv : ∀ t, HasDerivAt z (pdmpGeneratorCLM lam hlam Q hQ G hG (z t)) t)
    (t : ℝ) :
    z t = pdmpSemigroupCLM lam hlam Q hQ G hG t f := by
  let U := pdmpGeneratorCLM lam hlam Q hQ G hG
  let P := pdmpSemigroupCLM lam hlam Q hQ G hG
  let w : ℝ → PDMPObs K := fun s ↦ P (t - s) (z s)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w 0 s := by
    intro s
    have hP : HasDerivAt (fun u ↦ P (t - u)) (-(P (t - s) * U)) s := by
      have h1 := (hasDerivAt_exp_smul_const (𝕂 := ℝ) U (t - s)).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert h1 using 1
      · rfl
      · simp [P, U, pdmpSemigroupCLM_def]
    have hcomp := hP.clm_apply (hzderiv s)
    convert hcomp using 1
    ext ν r
    change 0 = -(P (t - s) (U (z s)) ν r) + P (t - s) (U (z s)) ν r
    ring
  have hw_const : w t = w 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
      (fun s ↦ (hw_deriv s).deriv) t 0
  simpa [w, P, hz0, sub_self, sub_zero] using hw_const

/-- Uniqueness of solutions to the Kolmogorov Cauchy problem `z(0) = f`,
`\partial_t z = \mathcal{U} z` on `[0, ∞)` (Eq. (10)). -/
theorem pdmpSemigroupCLM_unique_nonneg {K : Type*} [Fintype K] [DecidableEq K] [Nonempty K]
    (lam : K → ℝ) (hlam : ∀ i, 0 ≤ lam i)
    (Q : Matrix K K ℝ) (hQ : Q ∈ Matrix.rowStochastic ℝ K)
    (G : K → Measure ℝ) (hG : ∀ i, IsProbabilityMeasure (G i))
    (f : PDMPObs K) (z : ℝ → PDMPObs K)
    (hz0 : z 0 = f)
    (hcont : ContinuousOn z (Set.Ici 0))
    (hderiv : ∀ t > 0, HasDerivAt z (pdmpGeneratorCLM lam hlam Q hQ G hG (z t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = pdmpSemigroupCLM lam hlam Q hQ G hG t f := by
  let U := pdmpGeneratorCLM lam hlam Q hQ G hG
  let P := pdmpSemigroupCLM lam hlam Q hQ G hG
  let w : ℝ → PDMPObs K := fun s ↦ P (t - s) (z s)
  have hP_cont : Continuous P := continuous_iff_continuousAt.mpr fun u ↦
    (hasDerivAt_exp_smul_const' (𝕂 := ℝ) U u).continuousAt
  have hw_cont : ContinuousOn w (Set.Icc 0 t) :=
    (hP_cont.comp (continuous_const.sub continuous_id)).continuousOn.clm_apply
      (hcont.mono Set.Icc_subset_Ici_self)
  have hw_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt w 0 s := by
    intro s hs
    have hball : (t - s) • U ∈ Metric.eball (0 : PDMPObs K →L[ℝ] PDMPObs K)
        (NormedSpace.expSeries ℝ (PDMPObs K →L[ℝ] PDMPObs K)).radius :=
      (NormedSpace.expSeries_radius_eq_top ℝ (PDMPObs K →L[ℝ] PDMPObs K)).symm ▸
        edist_lt_top _ _
    have hP : HasDerivAt (fun u ↦ P (t - u)) (-(P (t - s) * U)) s := by
      have h1 := (hasDerivAt_exp_smul_const_of_mem_ball (𝕂 := ℝ) U (t - s) hball).scomp s
        ((hasDerivAt_const s t).sub (hasDerivAt_id s))
      convert h1 using 1
      · rfl
      · simp [P, U, pdmpSemigroupCLM_def]
    have hcomp := hP.clm_apply (hderiv s hs.1)
    convert hcomp using 1
    ext ν r
    change 0 = -(P (t - s) (U (z s)) ν r) + P (t - s) (U (z s)) ν r
    ring
  ext ν r
  let eval : PDMPObs K →L[ℝ] ℝ :=
    (BoundedMeasurableIcc.evalCLM r).comp (ContinuousLinearMap.proj ν)
  have hw_real_cont : ContinuousOn (fun s ↦ w s ν r) (Set.Icc 0 t) :=
    eval.continuous.comp_continuousOn hw_cont
  have hw_real_deriv : ∀ s ∈ Set.Ioo 0 t, HasDerivAt (fun u ↦ w u ν r) 0 s := fun s hs ↦ by
    have h1 : HasDerivAt (fun u ↦ eval (w u)) (eval 0) s :=
      eval.hasFDerivAt.comp_hasDerivAt s (hw_deriv s hs)
    simpa [eval] using h1
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [hz0]
  · obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s ↦ w s ν r) (fun _ ↦ 0) ht_pos
      hw_real_cont hw_real_deriv
    have hdiff : w t ν r - w 0 ν r = 0 := by
      rw [eq_div_iff (sub_ne_zero.mpr ht_pos.ne')] at hc
      linarith
    have hwt : w t ν r = z t ν r := by simp [w, P, pdmpSemigroupCLM_zero]
    have hw0 : w 0 ν r = P t f ν r := by simp [w, hz0]
    linarith

end GeneratorAndSemigroup

end Papers.arxiv_2503_23221
