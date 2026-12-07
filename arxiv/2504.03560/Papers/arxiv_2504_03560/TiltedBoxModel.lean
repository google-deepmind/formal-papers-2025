module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liviu Aolaritei, Bart P. G. Van Parys,
   Henry Lam, Michael I. Jordan, "Stochastic Optimization with Optimal Importance Sampling",
   arXiv:2504.03560, https://arxiv.org/abs/2504.03560. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03560.AsymptoticNormality
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Calculus.Gradient

/-!
# Concrete Joint Non-Vacuity Witness for Coupled Dual Averaging (`arXiv:2504.03560`)

This module constructs an explicit, fully non-degenerate constrained stochastic optimization and
exponential-tilting importance-sampling instance (`s = 2`, `m = 1`, `r = 1`, `p = 4`, `q = 2`) on
an explicit `Measure.infinitePi` probability space `(BoxOmega, boxFiltration, boxMeasure)` that
simultaneously satisfies **every** assumption bundle of `arXiv:2504.03560v3`:
* `AssumptionSO`, `IsParametricISFamily`, `AssumptionIS`, `AssumptionRegI`, `AssumptionRegII`,
  `AssumptionRegIII`, `IsAdaptiveISSampling`, and `AssumptionRegIV`;
* Nonempty active and inactive constraint sets at both `θ* = (1, 0)` and `μ* = (1/10)`, with a
  1-dimensional (`Nontrivial`) active nullspace `activeNullspace A b θ*`;
* Strict variance reduction `projISVarTrace ... (ℙ_IS μ*) ... < projISVarTrace ... ℙ₀ ...` over
  nominal Monte Carlo sampling;
* Coordinate norm helpers `euc1_norm` and `euc2_norm_sq`, together with direct instantiation of
  Theorem 5.2 (`thm_as_conv`), Proposition 5.5 (`prop_fin_time_ident`), Theorem 5.9
  (`thm_asymp_norm`), and Corollary 5.10 (`cor_asymp_norm`), under standard Lean axioms.
-/

public section

open Bornology Filter Finset MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2504_03560

attribute [local simp] mem_polyhedron_iff mem_activeFinset_iff mem_inactiveFinset_iff
  mem_activeNullspace_iff activeProjector_comp_self activeProjector_apply_idem
  hessianLin_apply toEuclideanLin_hessianMatrix ndaAvg_apply
  rnISStochGrad_apply paramISStochGrad_apply expTiltCgf_apply expTiltRatio_apply
  expTiltMeasure_apply_eq isVarLoss_apply isVarObj_apply isVarStochGrad_apply
  ofLp_jointVec jointFst_apply jointSnd_apply jointFst_jointVec jointSnd_jointVec
  jointVec_jointFst_jointSnd jointVec_zero jointVec_add jointVec_neg jointVec_sub
  jointVec_smul inner_jointVec norm_jointVec_sq coupledGSeq_apply coupledHSeq_apply
  coupledNDATheta_zero coupledNDAMu_zero coupledNDATheta_succ coupledNDAMu_succ
  ndaStepSize_zero ndaStepSize_succ ndaStepClock_zero ndaStepClock_succ
  coupledNoiseG_apply coupledNoiseH_apply coupledNoise_apply

local notation:1024 "EucV " n:1024 => EuclideanSpace ℝ (Fin n)
local notation:1024 "Mat " m:1024 n:1024 => Matrix (Fin m) (Fin n) ℝ
local notation:1024 "covM " μ:1024 => TauCeti.covMatrix μ
local notation:1024 "mvG " m:1024 S:1024 => ProbabilityTheory.multivariateGaussian m S

/-! ### 1. Explicit 3-Atom Tilted Box Problem Data -/

/-- Unit basis vector `e₀ = (1)` in `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] noncomputable def tiltedBoxE0 : EucV 1 := EuclideanSpace.single 0 1

/-- First support atom `-e₀` of the asymmetric zero-mean nominal law. -/
@[expose] noncomputable def boxAtom1 : EucV 1 := -tiltedBoxE0

/-- Second support atom `0` of the asymmetric zero-mean nominal law. -/
@[expose] noncomputable def boxAtom2 : EucV 1 := 0

/-- Third support atom `2 • e₀` of the asymmetric zero-mean nominal law. -/
@[expose] noncomputable def boxAtom3 : EucV 1 := (2 : ℝ) • tiltedBoxE0

/-- Asymmetric zero-mean 3-atom probability measure `(1/3) δ_{-1} + (1/2) δ_0 + (1/6) δ_2`. -/
@[expose] noncomputable def tiltedBoxNomMeasure : Measure (EucV 1) :=
  ENNReal.ofReal (1 / 3) • Measure.dirac boxAtom1 +
    ENNReal.ofReal (1 / 2) • Measure.dirac boxAtom2 +
    ENNReal.ofReal (1 / 6) • Measure.dirac boxAtom3

/-- Constraint matrix for the primal polyhedral box `Θ = [-1, 1]²` (`p = 4`, `s = 2`). -/
@[expose] def tiltedBoxA : Mat 4 2 := ![![1, 0], ![-1, 0], ![0, 1], ![0, -1]]

/-- Right-hand side vector for the primal polyhedral box `Θ = [-1, 1]²`. -/
@[expose] def tiltedBoxB : Fin 4 → ℝ := ![1, 1, 1, 1]

/-- Constraint matrix for the importance-sampling box `ℳ = [-1/10, 1/10]` (`q = 2`, `m = 1`). -/
@[expose] def tiltedBoxC : Mat 2 1 := ![![1], ![-1]]

/-- Right-hand side vector for the importance-sampling box `ℳ = [-1/10, 1/10]`. -/
@[expose] noncomputable def tiltedBoxD : Fin 2 → ℝ := ![1 / 10, 1 / 10]

/-- Unique constrained primal optimizer `θ* = (1, 0)` on `[-1, 1]²`. -/
@[expose] noncomputable def tiltedBoxThetaStar : EucV 2 := toLp 2 ![1, 0]

/-- Unique constrained optimal IS parameter `μ* = (1/10)` on `[-1/10, 1/10]`. -/
@[expose] noncomputable def tiltedBoxMuStar : EucV 1 := (1 / 10 : ℝ) • tiltedBoxE0

/-- Strongly convex quadratic objective `f(θ) = (1/2)((θ₀ - 2)² + θ₁²)`. -/
@[expose] noncomputable def tiltedBoxObj (θ : EucV 2) : ℝ :=
  (1 / 2 : ℝ) * ((θ 0 - 2) ^ 2 + (θ 1) ^ 2)

/-- Unbiased stochastic gradient `G(θ, x) = (θ₀ - 2 + x₀, (1 + x₀)(2 - x₀) θ₁ + x₀)`. -/
@[expose] noncomputable def tiltedBoxStochGrad (θ : EucV 2) (x : EucV 1) : EucV 2 :=
  toLp 2 ![θ 0 - 2 + x 0, ((1 + x 0) * (2 - x 0)) * θ 1 + x 0]

lemma tiltedBoxE0_apply : tiltedBoxE0 0 = 1 := by simp [tiltedBoxE0]
lemma norm_tiltedBoxE0 : ‖tiltedBoxE0‖ = 1 := by simp [tiltedBoxE0]

lemma boxAtom1_apply : boxAtom1 0 = -1 := by simp [boxAtom1, tiltedBoxE0_apply]
lemma boxAtom2_apply : boxAtom2 0 = 0 := by simp [boxAtom2]
lemma boxAtom2_def : boxAtom2 = 0 := rfl
lemma boxAtom3_apply : boxAtom3 0 = 2 := by simp [boxAtom3, tiltedBoxE0_apply]

lemma tiltedBoxNomMeasure_def :
    tiltedBoxNomMeasure =
      ENNReal.ofReal (1 / 3) • Measure.dirac boxAtom1 +
        ENNReal.ofReal (1 / 2) • Measure.dirac boxAtom2 +
        ENNReal.ofReal (1 / 6) • Measure.dirac boxAtom3 := rfl

lemma tiltedBoxStochGrad_apply (θ : EucV 2) (x : EucV 1) :
    tiltedBoxStochGrad θ x = toLp 2 ![θ 0 - 2 + x 0, ((1 + x 0) * (2 - x 0)) * θ 1 + x 0] := rfl

lemma tiltedBoxThetaStar_apply : tiltedBoxThetaStar 0 = 1 ∧ |tiltedBoxThetaStar 1| < 1 := by
  simp [tiltedBoxThetaStar]

lemma boxAtoms_pairwise_ne :
    boxAtom1 ≠ boxAtom2 ∧ boxAtom1 ≠ boxAtom3 ∧ boxAtom2 ≠ boxAtom3 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congr_arg (fun z : EucV 1 ↦ z 0) h
    rw [boxAtom1_apply, boxAtom2_apply] at this; norm_num at this
  · have := congr_arg (fun z : EucV 1 ↦ z 0) h
    rw [boxAtom1_apply, boxAtom3_apply] at this; norm_num at this
  · have := congr_arg (fun z : EucV 1 ↦ z 0) h
    rw [boxAtom2_apply, boxAtom3_apply] at this; norm_num at this

lemma euc1_norm (u : EucV 1) : ‖u‖ = |u 0| := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _), PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one,
    Real.norm_eq_abs]

lemma euc2_norm_sq (u : EucV 2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

instance instIsProbabilityMeasureTiltedBoxNom : IsProbabilityMeasure tiltedBoxNomMeasure := ⟨by
  simp only [tiltedBoxNomMeasure, add_apply, smul_apply, Measure.dirac_apply' _
    MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num⟩

lemma tiltedBoxNom_integrable_and_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (g : EucV 1 → E) :
    Integrable g tiltedBoxNomMeasure ∧
      ∫ x, g x ∂tiltedBoxNomMeasure =
        (1 / 3 : ℝ) • g boxAtom1 + (1 / 2 : ℝ) • g boxAtom2 + (1 / 6 : ℝ) • g boxAtom3 := by
  have hd (a : EucV 1) (c : ℝ≥0∞) (hc : c ≠ ⊤) : Integrable g (c • Measure.dirac a) :=
    ((integrable_const (g a)).congr (ae_eq_dirac g).symm).smul_measure hc
  have h1 := hd boxAtom1 (ENNReal.ofReal (1 / 3)) ENNReal.ofReal_ne_top
  have h2 := hd boxAtom2 (ENNReal.ofReal (1 / 2)) ENNReal.ofReal_ne_top
  have h3 := hd boxAtom3 (ENNReal.ofReal (1 / 6)) ENNReal.ofReal_ne_top
  refine ⟨(h1.add_measure h2).add_measure h3, ?_⟩
  dsimp only [tiltedBoxNomMeasure]
  rw [integral_add_measure (h1.add_measure h2) h3, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]

lemma mem_tiltedBoxTheta_iff {θ : EucV 2} :
    θ ∈ polyhedron tiltedBoxA tiltedBoxB ↔ |θ 0| ≤ 1 ∧ |θ 1| ≤ 1 := by
  rw [mem_polyhedron_iff]
  refine ⟨fun h ↦ ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩, fun ⟨h0, h1⟩ j ↦ ?_⟩
  · have := h 1; simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  · have := h 0; simpa [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using this
  · have := h 3; simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at this
    linarith
  · have := h 2; simpa [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      using this
  · fin_cases j <;>
      simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith [abs_le.mp h0, abs_le.mp h1]

lemma mem_tiltedBoxMu_iff {μ : EucV 1} :
    μ ∈ polyhedron tiltedBoxC tiltedBoxD ↔ |μ 0| ≤ 1 / 10 := by
  rw [mem_polyhedron_iff, Fin.forall_fin_two]
  simp only [tiltedBoxC, tiltedBoxD, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul]
  exact ⟨fun ⟨h1, h2⟩ ↦ abs_le.mpr ⟨by linarith, h1⟩,
    fun h ↦ ⟨(abs_le.mp h).2, by linarith [(abs_le.mp h).1]⟩⟩

lemma activeFinset_tiltedBox_of_face {θ : EucV 2} (h0 : θ 0 = 1) (h1 : |θ 1| < 1) :
    activeFinset tiltedBoxA tiltedBoxB θ = {0} ∧
      inactiveFinset tiltedBoxA tiltedBoxB θ = {1, 2, 3} := by
  obtain ⟨h1_l, h1_u⟩ := abs_lt.mp h1
  refine ⟨Finset.ext fun j ↦ ?_, Finset.ext fun j ↦ ?_⟩
  · rw [mem_activeFinset_iff, Finset.mem_singleton]
    fin_cases j <;>
      simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0] <;> linarith
  · rw [mem_inactiveFinset_iff]
    fin_cases j <;>
      simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0] <;> linarith

lemma activeProjector_tiltedBox_of_face {θ : EucV 2} (h0 : θ 0 = 1) (h1 : |θ 1| < 1)
    (v : EucV 2) : activeProjector tiltedBoxA tiltedBoxB θ v = toLp 2 ![0, v 1] := by
  have hact := (activeFinset_tiltedBox_of_face h0 h1).1
  rw [activeProjector_eq_starProjection]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu ↦ ?_
  · rw [mem_activeNullspace_iff, hact]
    intro j hj; rw [Finset.mem_singleton.mp hj]
    simp [tiltedBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have hu0 : u 0 = 0 := by
      have hmem := mem_activeNullspace_iff.mp hu 0 (by rw [hact]; simp)
      simpa [tiltedBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hmem
    simp [PiLp.inner_apply, Fin.sum_univ_two, hu0]

lemma activeFinset_tiltedBoxThetaStar :
    activeFinset tiltedBoxA tiltedBoxB tiltedBoxThetaStar = {0} ∧
      inactiveFinset tiltedBoxA tiltedBoxB tiltedBoxThetaStar = {1, 2, 3} :=
  activeFinset_tiltedBox_of_face tiltedBoxThetaStar_apply.1 tiltedBoxThetaStar_apply.2

lemma tiltedBox_face_of_active_inactive {u : EucV 2}
    (ha0 : (tiltedBoxA *ᵥ u.ofLp) 0 = tiltedBoxB 0)
    (hi2 : (tiltedBoxA *ᵥ u.ofLp) 2 < tiltedBoxB 2)
    (hi3 : (tiltedBoxA *ᵥ u.ofLp) 3 < tiltedBoxB 3) :
    u 0 = 1 ∧ |u 1| < 1 := by
  refine ⟨by simpa [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    using ha0, abs_lt.mpr ⟨?_, ?_⟩⟩
  · simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi3; linarith
  · simpa [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hi2

lemma nontrivial_activeNullspace_tiltedBoxThetaStar :
    Nontrivial (activeNullspace tiltedBoxA tiltedBoxB tiltedBoxThetaStar) := by
  let v₁ : EucV 2 := toLp 2 ![0, 1]
  have hv₁_mem : v₁ ∈ activeNullspace tiltedBoxA tiltedBoxB tiltedBoxThetaStar := by
    rw [mem_activeNullspace_iff, activeFinset_tiltedBoxThetaStar.1]
    intro j hj; rw [Finset.mem_singleton.mp hj]
    simp [v₁, tiltedBoxA, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨⟨0, Submodule.zero_mem _⟩, ⟨v₁, hv₁_mem⟩, fun h ↦ ?_⟩
  have hv0 := congr_arg (fun u : EucV 2 ↦ u 1) (congr_arg Subtype.val h)
  simp [v₁] at hv0

lemma activeFinset_tiltedBoxMuStar :
    activeFinset tiltedBoxC tiltedBoxD tiltedBoxMuStar = {0} ∧
      inactiveFinset tiltedBoxC tiltedBoxD tiltedBoxMuStar = {1} := by
  refine ⟨Finset.ext fun j ↦ ?_, Finset.ext fun j ↦ ?_⟩
  · rw [mem_activeFinset_iff, Finset.mem_singleton]
    fin_cases j
    · simp [tiltedBoxC, tiltedBoxD, tiltedBoxMuStar, tiltedBoxE0_apply, Matrix.mulVec, dotProduct]
    · simp [tiltedBoxC, tiltedBoxD, tiltedBoxMuStar, tiltedBoxE0_apply, Matrix.mulVec, dotProduct]
      norm_num
  · rw [mem_inactiveFinset_iff, Finset.mem_singleton]
    fin_cases j <;>
      simp [tiltedBoxC, tiltedBoxD, tiltedBoxMuStar, tiltedBoxE0_apply, Matrix.mulVec, dotProduct]

/-! ### 2. Analytic Regularity of `f` and `v` (`AssumptionSO`, `IS`, `RegI`–`RegIII`) -/

/-- Closed-form moment-generating function `M(t) = 𝔼_{ℙ₀}[e^{t X₀}]` of `tiltedBoxNomMeasure`. -/
@[expose] noncomputable def mgfScalar (t : ℝ) : ℝ :=
  (1 / 3 : ℝ) * Real.exp (-t) + 1 / 2 + (1 / 6 : ℝ) * Real.exp (2 * t)

/-- First derivative `M'(t)` of `mgfScalar`. -/
@[expose] noncomputable def mgfDeriv (t : ℝ) : ℝ :=
  -(1 / 3 : ℝ) * Real.exp (-t) + (1 / 3 : ℝ) * Real.exp (2 * t)

/-- Closed-form scalar baseline variance surrogate `v(θ*, t)` along `θ₁ = 0`. -/
@[expose] noncomputable def vScalar (t : ℝ) : ℝ :=
  2 / 9 + (1 / 6 : ℝ) * Real.exp t + (1 / 3 : ℝ) * Real.exp (-2 * t) +
    (1 / 18 : ℝ) * Real.exp (3 * t) + (2 / 9 : ℝ) * Real.exp (-3 * t)

/-- First derivative `vScalar'(t)` of the baseline variance surrogate `vScalar`. -/
@[expose] noncomputable def vDeriv (t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.exp t - (2 / 3 : ℝ) * Real.exp (-2 * t) +
    (1 / 6 : ℝ) * Real.exp (3 * t) - (2 / 3 : ℝ) * Real.exp (-3 * t)

/-- Second derivative `vScalar''(t)` of the baseline variance surrogate `vScalar`. -/
@[expose] noncomputable def vDeriv2 (t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.exp t + (4 / 3 : ℝ) * Real.exp (-2 * t) +
    (1 / 2 : ℝ) * Real.exp (3 * t) + 2 * Real.exp (-3 * t)

/-- Third derivative `vScalar'''(t)` of the baseline variance surrogate `vScalar`. -/
@[expose] noncomputable def vDeriv3 (t : ℝ) : ℝ :=
  (1 / 6 : ℝ) * Real.exp t - (8 / 3 : ℝ) * Real.exp (-2 * t) +
    (3 / 2 : ℝ) * Real.exp (3 * t) - 6 * Real.exp (-3 * t)

lemma mgfScalar_apply (t : ℝ) :
    mgfScalar t = (1 / 3 : ℝ) * Real.exp (-t) + 1 / 2 + (1 / 6 : ℝ) * Real.exp (2 * t) := rfl

lemma mgfDeriv_apply (t : ℝ) :
    mgfDeriv t = -(1 / 3 : ℝ) * Real.exp (-t) + (1 / 3 : ℝ) * Real.exp (2 * t) := rfl

lemma vDeriv_apply (t : ℝ) :
    vDeriv t = (1 / 6 : ℝ) * Real.exp t - (2 / 3 : ℝ) * Real.exp (-2 * t) +
      (1 / 6 : ℝ) * Real.exp (3 * t) - (2 / 3 : ℝ) * Real.exp (-3 * t) := rfl

lemma integral_exp_tiltedBoxNomMeasure (μ : EucV 1) :
    ∫ y, Real.exp ⟪μ, y⟫ ∂tiltedBoxNomMeasure = mgfScalar (μ 0) := by
  have hi1 : ⟪μ, boxAtom1⟫ = -μ 0 := by simp [PiLp.inner_apply, boxAtom1_apply]
  have hi2 : ⟪μ, boxAtom2⟫ = 0 := by simp [boxAtom2_def]
  have hi3 : ⟪μ, boxAtom3⟫ = 2 * μ 0 := by simp [PiLp.inner_apply, boxAtom3_apply, mul_comm]
  rw [(tiltedBoxNom_integrable_and_integral _).2, hi1, hi2, hi3, Real.exp_zero, mgfScalar_apply]
  simp only [smul_eq_mul]; ring

lemma mgfScalar_pos (t : ℝ) : 0 < mgfScalar t := by
  dsimp only [mgfScalar]; positivity

lemma hasDerivAt_mgfScalar (t : ℝ) : HasDerivAt mgfScalar (mgfDeriv t) t := by
  dsimp only [mgfScalar, mgfDeriv]
  have h1 := ((hasDerivAt_id t).neg.exp).const_mul (1 / 3 : ℝ)
  have h2 := (((hasDerivAt_id t).const_mul 2).exp).const_mul (1 / 6 : ℝ)
  exact ((h1.add_const (1 / 2 : ℝ)).add h2).congr_deriv (by simp only [Pi.neg_apply, id_eq]; ring)

lemma hasDerivAt_vScalar (t : ℝ) : HasDerivAt vScalar (vDeriv t) t := by
  dsimp only [vScalar, vDeriv]
  have h1 := ((hasDerivAt_id t).exp).const_mul (1 / 6 : ℝ)
  have h2 := (((hasDerivAt_id t).const_mul (-2)).exp).const_mul (1 / 3 : ℝ)
  have h3 := (((hasDerivAt_id t).const_mul 3).exp).const_mul (1 / 18 : ℝ)
  have h4 := (((hasDerivAt_id t).const_mul (-3)).exp).const_mul (2 / 9 : ℝ)
  exact ((((hasDerivAt_const t (2 / 9 : ℝ)).add h1).add h2).add h3 |>.add h4).congr_deriv
    (by simp only [id_eq]; ring)

lemma hasDerivAt_vDeriv (t : ℝ) : HasDerivAt vDeriv (vDeriv2 t) t := by
  dsimp only [vDeriv, vDeriv2]
  have h1 := ((hasDerivAt_id t).exp).const_mul (1 / 6 : ℝ)
  have h2 := (((hasDerivAt_id t).const_mul (-2)).exp).const_mul (2 / 3 : ℝ)
  have h3 := (((hasDerivAt_id t).const_mul 3).exp).const_mul (1 / 6 : ℝ)
  have h4 := (((hasDerivAt_id t).const_mul (-3)).exp).const_mul (2 / 3 : ℝ)
  exact (((h1.sub h2).add h3).sub h4).congr_deriv (by simp only [id_eq]; ring)

lemma hasDerivAt_vDeriv2 (t : ℝ) : HasDerivAt vDeriv2 (vDeriv3 t) t := by
  dsimp only [vDeriv2, vDeriv3]
  have h1 := ((hasDerivAt_id t).exp).const_mul (1 / 6 : ℝ)
  have h2 := (((hasDerivAt_id t).const_mul (-2)).exp).const_mul (4 / 3 : ℝ)
  have h3 := (((hasDerivAt_id t).const_mul 3).exp).const_mul (1 / 2 : ℝ)
  have h4 := (((hasDerivAt_id t).const_mul (-3)).exp).const_mul (2 : ℝ)
  exact (((h1.add h2).add h3).add h4).congr_deriv (by simp only [id_eq]; ring)

lemma exp_le_inv_sub (s : ℝ) (hs : s < 1) : Real.exp s ≤ (1 - s)⁻¹ := by
  have hpos : 0 < 1 - s := sub_pos.mpr hs
  have h1 := Real.add_one_le_exp (-s)
  have hm := mul_le_mul_of_nonneg_right (show 1 - s ≤ Real.exp (-s) by linarith)
    (Real.exp_nonneg s)
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm
  calc Real.exp s = ((1 - s) * Real.exp s) * (1 - s)⁻¹ := by
        rw [mul_comm (1 - s), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
    _ ≤ 1 * (1 - s)⁻¹ := mul_le_mul_of_nonneg_right hm (inv_nonneg.mpr hpos.le)
    _ = (1 - s)⁻¹ := one_mul _

lemma exp_le_two_of_le_three_tenths {s : ℝ} (hs : s ≤ 3 / 10) : Real.exp s ≤ 2 :=
  (Real.exp_le_exp.mpr hs).trans
    ((exp_le_inv_sub (3 / 10) (by norm_num)).trans (by norm_num))

lemma vDeriv_tenth_lt_zero : vDeriv (1 / 10) < -1 / 2 := by
  have he1 : Real.exp (1 / 10 : ℝ) ≤ 10 / 9 :=
    (exp_le_inv_sub (1 / 10) (by norm_num)).trans_eq (by norm_num)
  have he3 : Real.exp (3 * (1 / 10 : ℝ)) ≤ 10 / 7 :=
    (exp_le_inv_sub (3 * (1 / 10)) (by norm_num)).trans_eq (by norm_num)
  have hm2 : 4 / 5 ≤ Real.exp (-2 * (1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-2 * (1 / 10 : ℝ))]
  have hm3 : 7 / 10 ≤ Real.exp (-3 * (1 / 10 : ℝ)) := by
    linarith [Real.add_one_le_exp (-3 * (1 / 10 : ℝ))]
  dsimp only [vDeriv]
  linarith

lemma two_le_vDeriv2 (t : ℝ) : 2 ≤ vDeriv2 t := by
  have hprod : Real.exp (3 * t) * Real.exp (-3 * t) = 1 := by
    rw [← Real.exp_add, show 3 * t + -3 * t = 0 by ring, Real.exp_zero]
  have hsq : 0 ≤ (Real.exp (3 * t) - 2) ^ 2 := sq_nonneg _
  have hsum : 2 ≤ (1 / 2 : ℝ) * Real.exp (3 * t) + 2 * Real.exp (-3 * t) := by
    have hm := mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg (-3 * t))
    nlinarith [Real.exp_pos t, Real.exp_pos (-2 * t)]
  dsimp only [vDeriv2]
  linarith [Real.exp_pos t, Real.exp_pos (-2 * t)]

lemma vScalar_quadratic_growth {t : ℝ} (ht : t ≤ 1 / 10) :
    (t - 1 / 10) ^ 2 ≤ vScalar t - vScalar (1 / 10) := by
  have hd₁ (s : ℝ) : HasDerivAt (fun x : ℝ ↦ vDeriv x - 2 * x) (vDeriv2 s - 2) s :=
    (hasDerivAt_vDeriv s).sub (((hasDerivAt_id s).const_mul 2).congr_deriv (mul_one 2))
  have hmono₁ : Monotone (fun s : ℝ ↦ vDeriv s - 2 * s) :=
    monotone_of_deriv_nonneg (fun s ↦ (hd₁ s).differentiableAt) fun s ↦ by
      rw [(hd₁ s).deriv]; linarith [two_le_vDeriv2 s]
  have hvd_le (s : ℝ) (hs : s ≤ 1 / 10) : vDeriv s - 2 * (s - 1 / 10) ≤ vDeriv (1 / 10) := by
    have hm := hmono₁ hs; dsimp only at hm; linarith
  let φ (u : ℝ) : ℝ := vScalar (1 / 10) - vScalar (1 / 10 - u) + u ^ 2
  have hφ_deriv (u : ℝ) : HasDerivAt φ (vDeriv (1 / 10 - u) + 2 * u) u := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 / 10 - x) (-1) u :=
      (show (fun x : ℝ ↦ 1 / 10 - x) = (fun _ ↦ (1 / 10 : ℝ)) - id from rfl) ▸
        ((hasDerivAt_const u (1 / 10 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by ring)
    have hv : HasDerivAt (fun x : ℝ ↦ vScalar (1 / 10 - x)) (-vDeriv (1 / 10 - u)) u :=
      ((hasDerivAt_vScalar (1 / 10 - u)).comp u hsub).congr_deriv (by ring)
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * u) u :=
      (show (fun x : ℝ ↦ x ^ 2) = id ^ 2 from rfl) ▸
        ((hasDerivAt_id u).pow 2).congr_deriv (by simp)
    exact (((hasDerivAt_const u (vScalar (1 / 10))).sub hv).add hsq).congr_deriv (by ring)
  have hle := image_le_of_deriv_right_le_deriv_boundary (a := 0) (b := 1 / 10 - t)
    (f := φ) (f' := fun u ↦ vDeriv (1 / 10 - u) + 2 * u)
    (B := fun _ ↦ 0) (B' := fun _ ↦ 0)
    (fun u _ ↦ (hφ_deriv u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hφ_deriv u).hasDerivWithinAt)
    (by dsimp only [φ]; norm_num) continuousOn_const
    (fun u _ ↦ hasDerivWithinAt_const u _ 0)
    (fun u hu ↦ by
      have h1 := hvd_le (1 / 10 - u) (by linarith [hu.1])
      linarith [vDeriv_tenth_lt_zero])
    ⟨sub_nonneg.mpr ht, le_rfl⟩
  dsimp only [φ] at hle
  rw [sub_sub_cancel] at hle
  have hsq_eq : (1 / 10 - t) ^ 2 = (t - 1 / 10) ^ 2 := by ring
  linarith

lemma vDeriv_lipschitz_and_taylor :
    (∀ t : ℝ, |t| ≤ 1 / 10 → |vDeriv t - vDeriv (1 / 10)| ≤ 10 * |t - 1 / 10|) ∧
    (∀ t : ℝ, |t| ≤ 1 / 10 →
      |vDeriv t - vDeriv (1 / 10) - vDeriv2 (1 / 10) * (t - 1 / 10)| ≤
        25 * (t - 1 / 10) ^ 2) := by
  let J : Set ℝ := Set.Icc (-(1 / 10)) (1 / 10)
  have h10_mem : (1 / 10 : ℝ) ∈ J := ⟨by norm_num, le_rfl⟩
  have hb_v2 (s : ℝ) (hs : s ∈ J) : ‖vDeriv2 s‖ ≤ 10 := by
    rcases hs with ⟨hl, hu⟩
    have h1 := exp_le_two_of_le_three_tenths (by linarith : s ≤ 3 / 10)
    have h2 := exp_le_two_of_le_three_tenths (by linarith : -2 * s ≤ 3 / 10)
    have h3 := exp_le_two_of_le_three_tenths (by linarith : 3 * s ≤ 3 / 10)
    have h4 := exp_le_two_of_le_three_tenths (by linarith : -3 * s ≤ 3 / 10)
    rw [Real.norm_of_nonneg (by linarith [two_le_vDeriv2 s])]
    dsimp only [vDeriv2]; linarith
  have hb_v3 (s : ℝ) (hs : s ∈ J) : ‖vDeriv3 s‖ ≤ 25 := by
    rcases hs with ⟨hl, hu⟩
    have h1 := exp_le_two_of_le_three_tenths (by linarith : s ≤ 3 / 10)
    have h2 := exp_le_two_of_le_three_tenths (by linarith : -2 * s ≤ 3 / 10)
    have h3 := exp_le_two_of_le_three_tenths (by linarith : 3 * s ≤ 3 / 10)
    have h4 := exp_le_two_of_le_three_tenths (by linarith : -3 * s ≤ 3 / 10)
    rw [Real.norm_eq_abs, abs_le]
    dsimp only [vDeriv3]
    constructor <;>
      linarith [Real.exp_pos s, Real.exp_pos (-2 * s), Real.exp_pos (3 * s), Real.exp_pos (-3 * s)]
  have hlip_v2 (s : ℝ) (hs : s ∈ J) : ‖vDeriv2 s - vDeriv2 (1 / 10)‖ ≤ 25 * ‖s - 1 / 10‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun u _ ↦ (hasDerivAt_vDeriv2 u).hasDerivWithinAt)
      (fun u hu ↦ hb_v3 u hu) (convex_Icc _ _) h10_mem hs
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have htJ : t ∈ J := ⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u _ ↦ (hasDerivAt_vDeriv u).hasDerivWithinAt)
        (fun u hu ↦ hb_v2 u hu) (convex_Icc _ _) h10_mem htJ
  · have htJ : t ∈ J := ⟨(abs_le.mp ht).1, (abs_le.mp ht).2⟩
    let h (s : ℝ) : ℝ := vDeriv s - vDeriv2 (1 / 10) * s
    have hsub : Set.uIcc t (1 / 10) ⊆ J := fun s hs ↦ by
      rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [htJ.1, h10_mem.1], by linarith [htJ.2, h10_mem.2]⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := h) (f' := fun s ↦ vDeriv2 s - vDeriv2 (1 / 10)) (C := 25 * ‖t - 1 / 10‖)
      (fun s _ ↦ ((hasDerivAt_vDeriv s).sub
        ((hasDerivAt_id s).const_mul (vDeriv2 (1 / 10)))).congr_deriv
        (by ring) |>.hasDerivWithinAt)
      (fun s hs ↦ by
        refine (hlip_v2 s (hsub hs)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        rcases Set.mem_uIcc.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_le] <;> constructor <;> linarith [le_abs_self (t - 1 / 10),
            neg_abs_le (t - 1 / 10)])
      (convex_uIcc t (1 / 10)) Set.right_mem_uIcc Set.left_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have heq : h t - h (1 / 10) = vDeriv t - vDeriv (1 / 10) - vDeriv2 (1 / 10) * (t - 1 / 10) := by
      dsimp only [h]; ring
    rw [heq] at hmvt
    calc |vDeriv t - vDeriv (1 / 10) - vDeriv2 (1 / 10) * (t - 1 / 10)|
        ≤ 25 * |t - 1 / 10| * |t - 1 / 10| := hmvt
      _ = 25 * (t - 1 / 10) ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

lemma expTiltRatio_tiltedBox_eq (x μ : EucV 1) :
    expTiltRatio tiltedBoxNomMeasure x μ = mgfScalar (μ 0) * Real.exp (-μ 0 * x 0) := by
  have hint := (tiltedBoxNom_integrable_and_integral (fun y : EucV 1 ↦ Real.exp ⟪μ, y⟫)).2
  have hmgf : ∫ y, Real.exp ⟪μ, y⟫ ∂tiltedBoxNomMeasure = mgfScalar (μ 0) := by
    have hi1 : ⟪μ, boxAtom1⟫ = -μ 0 := by simp [PiLp.inner_apply, boxAtom1_apply]
    have hi2 : ⟪μ, boxAtom2⟫ = 0 := by simp [boxAtom2]
    have hi3 : ⟪μ, boxAtom3⟫ = 2 * μ 0 := by simp [PiLp.inner_apply, boxAtom3_apply, mul_comm]
    rw [hint, hi1, hi2, hi3, Real.exp_zero]
    dsimp only [mgfScalar]; simp only [smul_eq_mul]; ring
  rw [expTiltRatio_apply, expTiltCgf_apply, hmgf, Real.exp_add, Real.exp_log (mgfScalar_pos _)]
  have hin : ⟪μ, x⟫ = μ 0 * x 0 := by simp [PiLp.inner_apply, mul_comm]
  rw [hin, neg_mul, mul_comm]

lemma gradient_expTiltRatio_tiltedBox (x μ : EucV 1) :
    gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') μ =
      ((mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)) * Real.exp (-μ 0 * x 0)) • tiltedBoxE0 := by
  have hlin : HasGradientAt (fun μ' : EucV 1 ↦ μ' 0) tiltedBoxE0 μ := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun _ hε ↦ Eventually.of_forall fun h ↦ ?_
    have h0 : (μ + h) 0 - μ 0 - ⟪tiltedBoxE0, h⟫ = 0 := by
      simp [PiLp.inner_apply, tiltedBoxE0_apply]
    rw [h0, norm_zero]; exact mul_nonneg hε.le (norm_nonneg h)
  have hd : HasDerivAt (fun t : ℝ ↦ mgfScalar t * Real.exp (-t * x 0))
      ((mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)) * Real.exp (-μ 0 * x 0)) (μ 0) := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t * x 0) (-1 * x 0) (μ 0) :=
      (hasDerivAt_id (μ 0)).neg.mul_const (x 0)
    have h_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t * x 0))
        (-x 0 * Real.exp (-μ 0 * x 0)) (μ 0) :=
      h1.exp.congr_deriv (by ring)
    exact ((hasDerivAt_mgfScalar (μ 0)).mul h_exp).congr_deriv (by ring)
  rw [show (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') =
      fun μ' : EucV 1 ↦ mgfScalar (μ' 0) * Real.exp (-μ' 0 * x 0) from
    funext (expTiltRatio_tiltedBox_eq x)]
  exact (HasDerivAt.comp_hasGradientAt (x := μ) hd hlin).gradient

lemma isVarObj_tiltedBox_of_face {θ : EucV 2} (h0 : θ 0 = 1) (h1 : |θ 1| < 1)
    (μ : EucV 1) :
    isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) θ μ =
      vScalar (μ 0) + 2 * (θ 1) ^ 2 * mgfScalar (μ 0) := by
  rw [isVarObj_apply,
    (tiltedBoxNom_integrable_and_integral
      (isVarLoss tiltedBoxA tiltedBoxB tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) θ μ)).2]
  simp only [isVarLoss_apply, activeProjector_tiltedBox_of_face h0 h1, tiltedBoxStochGrad,
    expTiltRatio_tiltedBox_eq, euc2_norm_sq, Matrix.cons_val_zero, Matrix.cons_val_one,
    boxAtom1_apply, boxAtom2_apply, boxAtom3_apply, smul_eq_mul]
  dsimp only [vScalar, mgfScalar]
  have he1 : Real.exp (μ 0) * Real.exp (-μ 0) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have he2 : Real.exp (2 * μ 0) * Real.exp (-2 * μ 0) = 1 := by
    rw [← Real.exp_add, show 2 * μ 0 + -2 * μ 0 = 0 by ring, Real.exp_zero]
  have he3a : Real.exp (-μ 0) * Real.exp (-2 * μ 0) = Real.exp (-3 * μ 0) := by
    rw [← Real.exp_add]; congr 1; ring
  have he3b : Real.exp (2 * μ 0) * Real.exp (μ 0) = Real.exp (3 * μ 0) := by
    rw [← Real.exp_add]; congr 1; ring
  simp only [neg_neg, mul_one, mul_zero, Real.exp_zero, mul_neg]
  rw [show -μ 0 * 2 = -2 * μ 0 by ring]
  linear_combination (1 / 9 : ℝ) * he1 + (1 / 9 : ℝ) * he2 + (2 / 9 : ℝ) * he3a +
    (1 / 18 : ℝ) * he3b

lemma gradient_isVarObj_tiltedBox_of_face {θ : EucV 2} (h0 : θ 0 = 1) (h1 : |θ 1| < 1)
    (μ : EucV 1) :
    gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) θ) μ =
      (vDeriv (μ 0) + 2 * (θ 1) ^ 2 * mgfDeriv (μ 0)) • tiltedBoxE0 := by
  have hlin : HasGradientAt (fun μ' : EucV 1 ↦ μ' 0) tiltedBoxE0 μ := by
    rw [hasGradientAt_iff_isLittleO_nhds_zero]
    refine Asymptotics.isLittleO_iff.mpr fun _ hε ↦ Eventually.of_forall fun h ↦ ?_
    have h0' : (μ + h) 0 - μ 0 - ⟪tiltedBoxE0, h⟫ = 0 := by
      simp [PiLp.inner_apply, tiltedBoxE0_apply]
    rw [h0', norm_zero]; exact mul_nonneg hε.le (norm_nonneg h)
  have hd : HasDerivAt (fun t : ℝ ↦ vScalar t + 2 * (θ 1) ^ 2 * mgfScalar t)
      (vDeriv (μ 0) + 2 * (θ 1) ^ 2 * mgfDeriv (μ 0)) (μ 0) :=
    (hasDerivAt_vScalar (μ 0)).add ((hasDerivAt_mgfScalar (μ 0)).const_mul (2 * (θ 1) ^ 2))
  rw [show isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) θ =
      fun μ' : EucV 1 ↦ vScalar (μ' 0) + 2 * (θ 1) ^ 2 * mgfScalar (μ' 0) from
    funext (isVarObj_tiltedBox_of_face h0 h1)]
  exact (HasDerivAt.comp_hasGradientAt (x := μ) hd hlin).gradient

lemma hasGradientAt_tiltedBoxObj (θ : EucV 2) :
    HasGradientAt tiltedBoxObj (θ - toLp 2 ![2, 0]) θ := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : EucV 2) (by linarith : 0 < 2 * ε)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hid : tiltedBoxObj (θ + h) - tiltedBoxObj θ - ⟪θ - toLp 2 ![2, 0], h⟫ =
      (1 / 2 : ℝ) * ‖h‖ ^ 2 := by
    simp only [tiltedBoxObj, euc2_norm_sq, PiLp.add_apply, PiLp.sub_apply, PiLp.inner_apply,
      Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  rw [hid, Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

lemma gradient_tiltedBoxObj (θ : EucV 2) :
    gradient tiltedBoxObj θ = θ - toLp 2 ![2, 0] :=
  (hasGradientAt_tiltedBoxObj θ).gradient

lemma hessianLin_tiltedBoxObj (θ : EucV 2) :
    hessianLin tiltedBoxObj θ = LinearMap.id := by
  have hfd : HasFDerivAt (gradient tiltedBoxObj) (ContinuousLinearMap.id ℝ (EucV 2)) θ := by
    rw [funext gradient_tiltedBoxObj]
    simpa using (ContinuousLinearMap.id ℝ (EucV 2)).hasFDerivAt.sub_const (toLp 2 ![2, 0])
  ext v : 1
  rw [hessianLin_apply, hfd.fderiv, ContinuousLinearMap.id_apply, LinearMap.id_apply]

lemma hessianLin_tiltedBoxVarObj :
    hessianLin (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
      (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar) tiltedBoxMuStar =
      vDeriv2 (1 / 10) • LinearMap.id := by
  have hvg : gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
      (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar) =
      fun μ : EucV 1 ↦ vDeriv (μ 0) • tiltedBoxE0 := by
    ext μ i
    have hg := gradient_isVarObj_tiltedBox_of_face (θ := tiltedBoxThetaStar)
      (by simp [tiltedBoxThetaStar]) (by simp [tiltedBoxThetaStar]) μ
    rw [hg]; simp [tiltedBoxThetaStar]
  have hmu0 : tiltedBoxMuStar 0 = 1 / 10 := by simp [tiltedBoxMuStar, tiltedBoxE0_apply]
  have hfd : HasFDerivAt
      (gradient (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar))
      (vDeriv2 (1 / 10) • ContinuousLinearMap.id ℝ (EucV 1)) tiltedBoxMuStar := by
    rw [hvg]
    have hcomp := (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      tiltedBoxE0).hasFDerivAt.comp tiltedBoxMuStar
      ((hmu0 ▸ hasDerivAt_vDeriv (1 / 10)).hasFDerivAt.comp tiltedBoxMuStar
        (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt)
    refine hcomp.congr_fderiv ?_
    ext v i; fin_cases i; simp [tiltedBoxE0_apply, hmu0, mul_comm]
  ext v : 1
  rw [hessianLin_apply, hfd.fderiv, smul_apply, ContinuousLinearMap.id_apply,
    LinearMap.smul_apply, LinearMap.id_apply]

lemma tiltedBox_deterministic_assumptions :
    AssumptionSO tiltedBoxA tiltedBoxB tiltedBoxObj tiltedBoxThetaStar ∧
    IsParametricISFamily (polyhedron tiltedBoxC tiltedBoxD) tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure) (expTiltRatio tiltedBoxNomMeasure) ∧
    AssumptionIS tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD Set.univ tiltedBoxNomMeasure
      tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar
      15 600 ∧
    AssumptionRegI tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
      tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar ∧
    AssumptionRegII tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
      tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar ∧
    AssumptionRegIII tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
      tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar ∧
    (∀ θ ∈ polyhedron tiltedBoxA tiltedBoxB,
      ∫ x, tiltedBoxStochGrad θ x ∂tiltedBoxNomMeasure = gradient tiltedBoxObj θ) ∧
    projISVarTrace tiltedBoxA tiltedBoxB tiltedBoxNomMeasure
        (expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar)
        tiltedBoxStochGrad tiltedBoxThetaStar <
      projISVarTrace tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxNomMeasure
        tiltedBoxStochGrad tiltedBoxThetaStar := by
  have hf_cd : ContDiff ℝ 2 tiltedBoxObj := by
    have heq : tiltedBoxObj = fun θ : EucV 2 ↦
        (1 / 2 : ℝ) * ((EuclideanSpace.proj (0 : Fin 2) θ - 2) ^ 2 +
          (EuclideanSpace.proj (1 : Fin 2) θ) ^ 2) := by rfl
    rw [heq]; fun_prop
  have hf_growth (θ : EucV 2) (hθ : θ ∈ polyhedron tiltedBoxA tiltedBoxB) :
      (1 / 2 : ℝ) * ‖θ - tiltedBoxThetaStar‖ ^ 2 ≤
        tiltedBoxObj θ - tiltedBoxObj tiltedBoxThetaStar := by
    have h0 := (abs_le.mp (mem_tiltedBoxTheta_iff.mp hθ).1).2
    simp only [tiltedBoxObj, tiltedBoxThetaStar, euc2_norm_sq, PiLp.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith
  have hSO : AssumptionSO tiltedBoxA tiltedBoxB tiltedBoxObj tiltedBoxThetaStar := by
    refine ⟨⟨convex_polyhedron _ _, fun u _ v _ a₁ a₂ ha₁ ha₂ hsum ↦ ?_⟩,
      ⟨Set.univ, isOpen_univ, subset_univ _, hf_cd.contDiffOn.of_le (by norm_num)⟩,
      ⟨Set.univ, isOpen_univ, mem_univ _, hf_cd.contDiffOn⟩,
      mem_tiltedBoxTheta_iff.mpr ⟨by simp [tiltedBoxThetaStar], by simp [tiltedBoxThetaStar]⟩,
      fun θ hθ hne ↦ ?_, ?_, ?_⟩
    · simp only [tiltedBoxObj, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hsq (x y : ℝ) : (a₁ * x + a₂ * y) ^ 2 ≤ a₁ * x ^ 2 + a₂ * y ^ 2 := by
        have hnn : 0 ≤ a₁ * a₂ * (x - y) ^ 2 := mul_nonneg (mul_nonneg ha₁ ha₂) (sq_nonneg _)
        have hid : a₁ * x ^ 2 + a₂ * y ^ 2 - (a₁ * x + a₂ * y) ^ 2 =
            a₁ * a₂ * (x - y) ^ 2 + (1 - (a₁ + a₂)) * (a₁ * x ^ 2 + a₂ * y ^ 2) := by ring
        rw [hsum, sub_self, zero_mul, add_zero] at hid; linarith
      have h0 : (a₁ * u 0 + a₂ * v 0 - 2) ^ 2 ≤
          a₁ * (u 0 - 2) ^ 2 + a₂ * (v 0 - 2) ^ 2 := by
        have heq : a₁ * u 0 + a₂ * v 0 - 2 = a₁ * (u 0 - 2) + a₂ * (v 0 - 2) := by
          calc a₁ * u 0 + a₂ * v 0 - 2
              = a₁ * u 0 + a₂ * v 0 - 2 * (a₁ + a₂) := by rw [hsum, mul_one]
            _ = a₁ * (u 0 - 2) + a₂ * (v 0 - 2) := by ring
        rw [heq]; exact hsq (u 0 - 2) (v 0 - 2)
      linarith [hsq (u 1) (v 1)]
    · have hpos : 0 < ‖θ - tiltedBoxThetaStar‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      linarith [hf_growth θ hθ]
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_hessianMatrix_of_contDiffAt_two hf_cd.contDiffAt), fun x hx ↦ ?_⟩
      have hpos : 0 < ‖toLp 2 x‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr fun h0 ↦ hx (by ext i; exact congr_arg (· i) h0))
      have hlin := congr_arg (fun L ↦ ⟪toLp 2 x, L (toLp 2 x)⟫)
        (toEuclideanLin_hessianMatrix (f := tiltedBoxObj) (θ := tiltedBoxThetaStar))
      rw [hessianLin_tiltedBoxObj, LinearMap.id_apply, real_inner_self_eq_norm_sq] at hlin
      have hdot : star x ⬝ᵥ hessianMatrix tiltedBoxObj tiltedBoxThetaStar *ᵥ x =
          ⟪toLp 2 x,
            (hessianMatrix tiltedBoxObj tiltedBoxThetaStar).toEuclideanLin (toLp 2 x)⟫ := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_trivial]
        ring
      linarith
    · refine Metric.isBounded_iff_subset_closedBall (0 : EucV 2) |>.mpr ⟨2, fun θ hθ ↦ ?_⟩
      obtain ⟨h0, h1⟩ := mem_tiltedBoxTheta_iff.mp hθ
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq : ‖θ‖ ^ 2 ≤ 2 ^ 2 := by
        rw [euc2_norm_sq, ← sq_abs (θ 0), ← sq_abs (θ 1)]
        nlinarith [abs_nonneg (θ 0), abs_nonneg (θ 1)]
      exact le_of_sq_le_sq hsq (by norm_num)
  have hint_exp (μ : EucV 1) : Integrable (fun x ↦ Real.exp ⟪μ, x⟫) tiltedBoxNomMeasure :=
    (tiltedBoxNom_integrable_and_integral _).1
  have hF : IsParametricISFamily (polyhedron tiltedBoxC tiltedBoxD) tiltedBoxNomMeasure
      (expTiltMeasure tiltedBoxNomMeasure) (expTiltRatio tiltedBoxNomMeasure) :=
    isParametricISFamily_expTilt (polyhedron tiltedBoxC tiltedBoxD) hint_exp
  have hIS_cls : AssumptionISClass Set.univ (expTiltRatio tiltedBoxNomMeasure) :=
    expTilt_assumptionISClass hint_exp
  have hv_star_eq (μ : EucV 1) :
      isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar μ = vScalar (μ 0) := by
    rw [isVarObj_tiltedBox_of_face (by simp [tiltedBoxThetaStar]) (by simp [tiltedBoxThetaStar])]
    simp [tiltedBoxThetaStar]
  have hv_cd : ContDiff ℝ 2 (isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure
      tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar) := by
    have heq : isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
        (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar =
        fun μ : EucV 1 ↦ vScalar (EuclideanSpace.proj (0 : Fin 1) μ) := funext hv_star_eq
    rw [heq]; dsimp only [vScalar]; fun_prop
  have hv_growth (μ : EucV 1) (hμ : μ ∈ polyhedron tiltedBoxC tiltedBoxD) :
      (μ 0 - 1 / 10) ^ 2 ≤
        isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar μ -
        isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
          (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar tiltedBoxMuStar := by
    rw [hv_star_eq μ, hv_star_eq tiltedBoxMuStar,
      show tiltedBoxMuStar 0 = 1 / 10 by simp [tiltedBoxMuStar, tiltedBoxE0_apply]]
    exact vScalar_quadratic_growth (abs_le.mp (mem_tiltedBoxMu_iff.mp hμ)).2
  have hIS : AssumptionIS tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD Set.univ
      tiltedBoxNomMeasure tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar 15 600 := by
    refine ⟨isOpen_univ, subset_univ _, hIS_cls,
      mem_tiltedBoxMu_iff.mpr (by simp [tiltedBoxMuStar, tiltedBoxE0_apply]),
      fun μ hμ hne ↦ ?_, ⟨Set.univ, isOpen_univ, mem_univ _, hv_cd.contDiffOn⟩, ?_,
      Metric.isBounded_iff_subset_closedBall (0 : EucV 1) |>.mpr ⟨1 / 10, fun μ hμ ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, euc1_norm]
        exact mem_tiltedBoxMu_iff.mp hμ⟩,
      by norm_num, by norm_num,
      fun _ _ _ _ ↦ (tiltedBoxNom_integrable_and_integral _).1, fun θ hθ μ hμ ↦ ?_,
      fun _ _ _ _ ↦ (tiltedBoxNom_integrable_and_integral _).1, fun θ hθ μ hμ ↦ ?_⟩
    · have h0 : μ 0 ≠ 1 / 10 := fun h_eq ↦ hne (by
        ext i; fin_cases i; simp [h_eq, tiltedBoxMuStar, tiltedBoxE0_apply])
      linarith [hv_growth μ hμ, sq_pos_of_ne_zero (sub_ne_zero.mpr h0)]
    · rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_iff_isSymm.mpr
          (isSymm_hessianMatrix_of_contDiffAt_two hv_cd.contDiffAt), fun x hx ↦ ?_⟩
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i; exact h0)
      have hlin := congr_arg (fun L ↦ ⟪toLp 2 x, L (toLp 2 x)⟫)
        (toEuclideanLin_hessianMatrix
          (f := isVarObj tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxStochGrad
            (expTiltRatio tiltedBoxNomMeasure) tiltedBoxThetaStar) (θ := tiltedBoxMuStar))
      rw [hessianLin_tiltedBoxVarObj, LinearMap.smul_apply, LinearMap.id_apply,
        inner_smul_right] at hlin
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Fin.sum_univ_one] at hlin
      rw [star_trivial, dotProduct, Fin.sum_univ_one, mul_comm (x 0), hlin]
      nlinarith [two_le_vDeriv2 (1 / 10), mul_self_pos.mpr hx0]
    · -- Bound `∫ ‖G(θ, x)‖² ℓ(x, μ) dℙ₀ ≤ 15²`
      obtain ⟨hθ0, hθ1⟩ := mem_tiltedBoxTheta_iff.mp hθ
      have hμ0 := mem_tiltedBoxMu_iff.mp hμ
      have hmgf_le : mgfScalar (μ 0) ≤ 2 := by
        have h1 := exp_le_two_of_le_three_tenths (by linarith [abs_le.mp hμ0] : -μ 0 ≤ 3 / 10)
        have h2 := exp_le_two_of_le_three_tenths (by linarith [abs_le.mp hμ0] : 2 * μ 0 ≤ 3 / 10)
        dsimp only [mgfScalar]; linarith
      have hterm {x : EucV 1} (hx : |x 0| ≤ 2) (hw : |(1 + x 0) * (2 - x 0)| ≤ 2) :
          ‖tiltedBoxStochGrad θ x‖ ^ 2 * expTiltRatio tiltedBoxNomMeasure x μ ≤ 200 := by
        have hG2 : ‖tiltedBoxStochGrad θ x‖ ^ 2 ≤ 50 := by
          simp only [tiltedBoxStochGrad, euc2_norm_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
          have ha : |θ 0 - 2 + x 0| ≤ 5 := abs_le.mpr
            ⟨by linarith [(abs_le.mp hθ0).1, (abs_le.mp hx).1],
             by linarith [(abs_le.mp hθ0).2, (abs_le.mp hx).2]⟩
          have hb : |((1 + x 0) * (2 - x 0)) * θ 1 + x 0| ≤ 4 := by
            have hmul : |((1 + x 0) * (2 - x 0)) * θ 1| ≤ 2 := by
              rw [abs_mul]; nlinarith [abs_nonneg (θ 1), abs_nonneg ((1 + x 0) * (2 - x 0))]
            exact (abs_add_le _ _).trans (by linarith)
          rw [← sq_abs (θ 0 - 2 + x 0), ← sq_abs (((1 + x 0) * (2 - x 0)) * θ 1 + x 0)]
          nlinarith [abs_nonneg (θ 0 - 2 + x 0),
            abs_nonneg (((1 + x 0) * (2 - x 0)) * θ 1 + x 0)]
        have hexp_le : Real.exp (-μ 0 * x 0) ≤ 2 :=
          exp_le_two_of_le_three_tenths (by
            have hm : |-μ 0 * x 0| ≤ (1 / 10) * 2 := by
              rw [abs_mul, abs_neg]; exact mul_le_mul hμ0 hx (abs_nonneg _) (by norm_num)
            linarith [(abs_le.mp hm).2])
        have hℓ_le : expTiltRatio tiltedBoxNomMeasure x μ ≤ 4 := by
          rw [expTiltRatio_tiltedBox_eq]
          nlinarith [mgfScalar_pos (μ 0), Real.exp_pos (-μ 0 * x 0)]
        nlinarith [hF.nonneg_ℓ x μ, sq_nonneg ‖tiltedBoxStochGrad θ x‖]
      rw [(tiltedBoxNom_integrable_and_integral _).2]
      simp only [smul_eq_mul]
      have b1 := hterm (x := boxAtom1) (by simp [boxAtom1_apply])
        (by simp [boxAtom1_apply])
      have b2 := hterm (x := boxAtom2) (by simp [boxAtom2_apply])
        (by simp [boxAtom2_apply])
      have b3 := hterm (x := boxAtom3) (by simp [boxAtom3_apply])
        (by simp [boxAtom3_apply])
      linarith
    · -- Bound `∫ ‖P G(θ, x)‖⁴ ‖∇_μ ℓ(x, μ)‖² dℙ₀ ≤ 600²`
      obtain ⟨hθ0, hθ1⟩ := mem_tiltedBoxTheta_iff.mp hθ
      have hμ0 := mem_tiltedBoxMu_iff.mp hμ
      have hmgf_le : mgfScalar (μ 0) ≤ 2 := by
        have h1 := exp_le_two_of_le_three_tenths (by linarith [(abs_le.mp hμ0).1] : -μ 0 ≤ 3 / 10)
        have h2 := exp_le_two_of_le_three_tenths
          (by linarith [(abs_le.mp hμ0).2] : 2 * μ 0 ≤ 3 / 10)
        dsimp only [mgfScalar]; linarith
      have hmgfd_le : |mgfDeriv (μ 0)| ≤ 2 := by
        have h1 := exp_le_two_of_le_three_tenths (by linarith [(abs_le.mp hμ0).1] : -μ 0 ≤ 3 / 10)
        have h2 := exp_le_two_of_le_three_tenths
          (by linarith [(abs_le.mp hμ0).2] : 2 * μ 0 ≤ 3 / 10)
        rw [abs_le]; dsimp only [mgfDeriv]
        constructor <;> linarith [Real.exp_pos (-μ 0), Real.exp_pos (2 * μ 0)]
      have hterm {x : EucV 1} (hx : |x 0| ≤ 2) (hw : |(1 + x 0) * (2 - x 0)| ≤ 2) :
          ‖activeProjector tiltedBoxA tiltedBoxB θ (tiltedBoxStochGrad θ x)‖ ^ 4 *
            ‖gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') μ‖ ^ 2 ≤ 360000 := by
        have hG2 : ‖tiltedBoxStochGrad θ x‖ ^ 2 ≤ 50 := by
          simp only [tiltedBoxStochGrad, euc2_norm_sq, Matrix.cons_val_zero, Matrix.cons_val_one]
          have ha : |θ 0 - 2 + x 0| ≤ 5 := abs_le.mpr
            ⟨by linarith [(abs_le.mp hθ0).1, (abs_le.mp hx).1],
             by linarith [(abs_le.mp hθ0).2, (abs_le.mp hx).2]⟩
          have hb : |((1 + x 0) * (2 - x 0)) * θ 1 + x 0| ≤ 4 := by
            have hmul : |((1 + x 0) * (2 - x 0)) * θ 1| ≤ 2 := by
              rw [abs_mul]; nlinarith [abs_nonneg (θ 1), abs_nonneg ((1 + x 0) * (2 - x 0))]
            exact (abs_add_le _ _).trans (by linarith)
          rw [← sq_abs (θ 0 - 2 + x 0), ← sq_abs (((1 + x 0) * (2 - x 0)) * θ 1 + x 0)]
          nlinarith [abs_nonneg (θ 0 - 2 + x 0),
            abs_nonneg (((1 + x 0) * (2 - x 0)) * θ 1 + x 0)]
        have hP4 : ‖activeProjector tiltedBoxA tiltedBoxB θ (tiltedBoxStochGrad θ x)‖ ^ 4 ≤
            2500 := by
          have hp2 : ‖activeProjector tiltedBoxA tiltedBoxB θ (tiltedBoxStochGrad θ x)‖ ^ 2 ≤
              50 := (pow_le_pow_left₀ (norm_nonneg _)
            (norm_activeProjector_apply_le tiltedBoxA tiltedBoxB θ _) 2).trans hG2
          calc ‖activeProjector tiltedBoxA tiltedBoxB θ (tiltedBoxStochGrad θ x)‖ ^ 4
              = (‖activeProjector tiltedBoxA tiltedBoxB θ (tiltedBoxStochGrad θ x)‖ ^ 2) ^ 2 := by
                ring
            _ ≤ 50 ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hp2 2
            _ = 2500 := by norm_num
        have hexp_le : Real.exp (-μ 0 * x 0) ≤ 2 :=
          exp_le_two_of_le_three_tenths (by
            have hm : |-μ 0 * x 0| ≤ (1 / 10) * 2 := by
              rw [abs_mul, abs_neg]; exact mul_le_mul hμ0 hx (abs_nonneg _) (by norm_num)
            linarith [(abs_le.mp hm).2])
        have hg2 : ‖gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') μ‖ ^ 2 ≤ 144 := by
          rw [gradient_expTiltRatio_tiltedBox, norm_smul, norm_tiltedBoxE0, mul_one,
            Real.norm_eq_abs, sq_abs]
          have habs : |(mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)) * Real.exp (-μ 0 * x 0)| ≤ 12 := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            have hd_le : |mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)| ≤ 6 := by
              rw [abs_le]; constructor <;>
                nlinarith [(abs_le.mp hmgfd_le).1, (abs_le.mp hmgfd_le).2,
                  (abs_le.mp hx).1, (abs_le.mp hx).2, mgfScalar_pos (μ 0)]
            nlinarith [abs_nonneg (mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)),
              Real.exp_pos (-μ 0 * x 0)]
          rw [← sq_abs]
          nlinarith [abs_nonneg ((mgfDeriv (μ 0) - x 0 * mgfScalar (μ 0)) * Real.exp (-μ 0 * x 0))]
        nlinarith [pow_nonneg
          (norm_nonneg (activeProjector tiltedBoxA tiltedBoxB θ (tiltedBoxStochGrad θ x))) 4,
          sq_nonneg ‖gradient (fun μ' ↦ expTiltRatio tiltedBoxNomMeasure x μ') μ‖]
      rw [(tiltedBoxNom_integrable_and_integral _).2]
      simp only [smul_eq_mul]
      have b1 := hterm (x := boxAtom1) (by simp [boxAtom1_apply])
        (by simp [boxAtom1_apply])
      have b2 := hterm (x := boxAtom2) (by simp [boxAtom2_apply])
        (by simp [boxAtom2_apply])
      have b3 := hterm (x := boxAtom3) (by simp [boxAtom3_apply])
        (by simp [boxAtom3_apply])
      linarith
  have hmean (θ : EucV 2) (_ : θ ∈ polyhedron tiltedBoxA tiltedBoxB) :
      ∫ x, tiltedBoxStochGrad θ x ∂tiltedBoxNomMeasure = gradient tiltedBoxObj θ := by
    rw [(tiltedBoxNom_integrable_and_integral _).2, gradient_tiltedBoxObj]
    ext i; fin_cases i <;>
      simp [tiltedBoxStochGrad, boxAtom1_apply, boxAtom2_apply, boxAtom3_apply] <;> ring
  obtain ⟨hlip_v, htaylor_v⟩ := vDeriv_lipschitz_and_taylor
  have hact_θ := activeFinset_tiltedBox_of_face (θ := tiltedBoxThetaStar)
    (by simp [tiltedBoxThetaStar]) (by simp [tiltedBoxThetaStar])
  have hs1 : tiltedBoxThetaStar 1 = 0 := by simp [tiltedBoxThetaStar]
  have hmu_s : tiltedBoxMuStar 0 = 1 / 10 := by simp [tiltedBoxMuStar, tiltedBoxE0_apply]
  have hRegI : AssumptionRegI tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
      tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar := by
    refine ⟨⟨1 / 2, by norm_num, hf_growth, fun μ hμ ↦ ?_⟩,
      ⟨10, fun θ _ ↦ ?_, fun μ hμ ↦ ?_⟩, ⟨4, fun μ hμ θ _ hact hinact ↦ ?_⟩, ?_⟩
    · have hsq : ‖μ - tiltedBoxMuStar‖ ^ 2 = (μ 0 - 1 / 10) ^ 2 := by
        rw [euc1_norm, sq_abs, PiLp.sub_apply, hmu_s]
      rw [hsq]; linarith [hv_growth μ hμ, sq_nonneg (μ 0 - 1 / 10)]
    · rw [gradient_tiltedBoxObj, gradient_tiltedBoxObj, sub_sub_sub_cancel_right]
      linarith [norm_nonneg (θ - tiltedBoxThetaStar)]
    · have hg_μ := gradient_isVarObj_tiltedBox_of_face (θ := tiltedBoxThetaStar)
        (by simp [tiltedBoxThetaStar]) (by simp [tiltedBoxThetaStar]) μ
      have hg_s := gradient_isVarObj_tiltedBox_of_face (θ := tiltedBoxThetaStar)
        (by simp [tiltedBoxThetaStar]) (by simp [tiltedBoxThetaStar]) tiltedBoxMuStar
      rw [hg_μ, hg_s, hs1, hmu_s, ← sub_smul, norm_smul, norm_tiltedBoxE0, mul_one,
        Real.norm_eq_abs, euc1_norm, PiLp.sub_apply, hmu_s]
      have hc : vDeriv (μ 0) + 2 * 0 ^ 2 * mgfDeriv (μ 0) -
          (vDeriv (1 / 10) + 2 * 0 ^ 2 * mgfDeriv (1 / 10)) =
          vDeriv (μ 0) - vDeriv (1 / 10) := by ring
      rw [hc]
      exact hlip_v (μ 0) (mem_tiltedBoxMu_iff.mp hμ)
    · have hθ0 : θ 0 = 1 := by
        have h0 := hact 0 (by rw [hact_θ.1]; simp)
        simpa [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h0
      have hθ1 : |θ 1| < 1 := abs_lt.mpr ⟨by
        have h3 := hinact 3 (by rw [hact_θ.2]; simp)
        simp [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h3; linarith,
        by
        have h2 := hinact 2 (by rw [hact_θ.2]; simp)
        simpa [tiltedBoxA, tiltedBoxB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h2⟩
      rw [gradient_isVarObj_tiltedBox_of_face hθ0 hθ1 μ,
        gradient_isVarObj_tiltedBox_of_face (by simp [tiltedBoxThetaStar])
          (by simp [tiltedBoxThetaStar]) μ,
        hs1, ← sub_smul, norm_smul, norm_tiltedBoxE0, mul_one, Real.norm_eq_abs]
      have hcancel : vDeriv (μ 0) + 2 * (θ 1) ^ 2 * mgfDeriv (μ 0) -
          (vDeriv (μ 0) + 2 * 0 ^ 2 * mgfDeriv (μ 0)) =
          2 * (θ 1) ^ 2 * mgfDeriv (μ 0) := by ring
      rw [hcancel]
      have hnorm_θ : ‖θ - tiltedBoxThetaStar‖ ^ 2 = (θ 1) ^ 2 := by
        rw [euc2_norm_sq]; simp [tiltedBoxThetaStar, hθ0]
      have hμ0 := mem_tiltedBoxMu_iff.mp hμ
      have hmgfd_le : |mgfDeriv (μ 0)| ≤ 2 := by
        have h1 := exp_le_two_of_le_three_tenths (by linarith [(abs_le.mp hμ0).1] : -μ 0 ≤ 3 / 10)
        have h2 := exp_le_two_of_le_three_tenths
          (by linarith [(abs_le.mp hμ0).2] : 2 * μ 0 ≤ 3 / 10)
        rw [abs_le]; dsimp only [mgfDeriv]
        constructor <;> linarith [Real.exp_pos (-μ 0), Real.exp_pos (2 * μ 0)]
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (θ 1) ^ 2), ← hnorm_θ]
      nlinarith [sq_nonneg ‖θ - tiltedBoxThetaStar‖]
    · refine ⟨fun _ ↦ 1, fun _ ↦ zero_lt_one, ?_⟩
      have hlin_eval : ∀ (S : Finset (Fin 4)), S = {0} → ∀ i : Fin 2,
          (Matrix.toEuclideanLin (tiltedBoxA.submatrix (Subtype.val : ↥S → Fin 4) id)ᵀ
            (toLp 2 fun _ : ↥S ↦ (1 : ℝ))) i = tiltedBoxA 0 i := by
        rintro _ rfl i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      ext i
      rw [PiLp.neg_apply, gradient_tiltedBoxObj, activeMatrix_def,
        hlin_eval (activeFinset tiltedBoxA tiltedBoxB tiltedBoxThetaStar) hact_θ.1 i]
      fin_cases i
      · simp [tiltedBoxThetaStar, tiltedBoxA]; norm_num
      · simp [tiltedBoxThetaStar, tiltedBoxA]
  have hRegII : AssumptionRegII tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
      tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar := by
    refine ⟨hRegI.4,
      ⟨fun _ ↦ -vDeriv (1 / 10), fun _ ↦ by linarith [vDeriv_tenth_lt_zero], ?_⟩⟩
    have hlin_eval : ∀ (S : Finset (Fin 2)), S = {0} → ∀ i : Fin 1,
        (Matrix.toEuclideanLin (tiltedBoxC.submatrix (Subtype.val : ↥S → Fin 2) id)ᵀ
          (toLp 2 fun _ : ↥S ↦ -vDeriv (1 / 10))) i = -vDeriv (1 / 10) * tiltedBoxC 0 i := by
      rintro _ rfl i; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    have hg_s := gradient_isVarObj_tiltedBox_of_face (θ := tiltedBoxThetaStar)
      (by simp [tiltedBoxThetaStar]) (by simp [tiltedBoxThetaStar]) tiltedBoxMuStar
    ext i
    rw [PiLp.neg_apply, hg_s, activeMatrix_def,
      hlin_eval (activeFinset tiltedBoxC tiltedBoxD tiltedBoxMuStar)
        activeFinset_tiltedBoxMuStar.1 i]
    fin_cases i
    simp [hs1, hmu_s, tiltedBoxE0_apply, tiltedBoxC]
  have hRegIII : AssumptionRegIII tiltedBoxA tiltedBoxB tiltedBoxC tiltedBoxD tiltedBoxNomMeasure
      tiltedBoxObj tiltedBoxStochGrad (expTiltRatio tiltedBoxNomMeasure)
      tiltedBoxThetaStar tiltedBoxMuStar := by
    refine ⟨⟨1, 1, zero_lt_one, zero_lt_one, fun θ _ _ ↦ ?_⟩,
      ⟨25, 1, by norm_num, zero_lt_one, fun μ hμ _ ↦ ?_⟩,
      ⟨1, zero_lt_one, fun x _ ↦ ?_, fun y _ ↦ ?_⟩⟩
    · rw [gradient_tiltedBoxObj, gradient_tiltedBoxObj, hessianLin_tiltedBoxObj,
        LinearMap.id_apply, sub_sub_sub_cancel_right, sub_self, norm_zero]
      positivity
    · rw [gradient_isVarObj_tiltedBox_of_face (by simp [tiltedBoxThetaStar])
          (by simp [tiltedBoxThetaStar]) μ,
        gradient_isVarObj_tiltedBox_of_face (by simp [tiltedBoxThetaStar])
          (by simp [tiltedBoxThetaStar]) tiltedBoxMuStar,
        hessianLin_tiltedBoxVarObj, LinearMap.smul_apply, LinearMap.id_apply]
      have hvec : (vDeriv (μ 0) + 2 * (tiltedBoxThetaStar 1) ^ 2 * mgfDeriv (μ 0)) • tiltedBoxE0 -
          (vDeriv (tiltedBoxMuStar 0) +
            2 * (tiltedBoxThetaStar 1) ^ 2 * mgfDeriv (tiltedBoxMuStar 0)) • tiltedBoxE0 -
          vDeriv2 (1 / 10) • (μ - tiltedBoxMuStar) =
          (vDeriv (μ 0) - vDeriv (1 / 10) - vDeriv2 (1 / 10) * (μ 0 - 1 / 10)) • tiltedBoxE0 := by
        ext i; fin_cases i
        simp [hs1, hmu_s, tiltedBoxE0_apply]
      have hnorm_μ : ‖μ - tiltedBoxMuStar‖ ^ 2 = (μ 0 - 1 / 10) ^ 2 := by
        rw [euc1_norm, sq_abs, PiLp.sub_apply, hmu_s]
      rw [hvec, norm_smul, norm_tiltedBoxE0, mul_one, Real.norm_eq_abs, hnorm_μ]
      exact htaylor_v (μ 0) (mem_tiltedBoxMu_iff.mp hμ)
    · rw [hessianLin_tiltedBoxObj, LinearMap.id_apply, real_inner_self_eq_norm_sq, one_mul]
    · rw [hessianLin_tiltedBoxVarObj, LinearMap.smul_apply, LinearMap.id_apply,
        inner_smul_right, real_inner_self_eq_norm_sq]
      nlinarith [two_le_vDeriv2 (1 / 10), sq_nonneg ‖y‖]
  -- Strict variance reduction over nominal sampling `ℙ₀ = expTiltMeasure ℙ₀ 0`
  have hvar_red : projISVarTrace tiltedBoxA tiltedBoxB tiltedBoxNomMeasure
        (expTiltMeasure tiltedBoxNomMeasure tiltedBoxMuStar)
        tiltedBoxStochGrad tiltedBoxThetaStar <
      projISVarTrace tiltedBoxA tiltedBoxB tiltedBoxNomMeasure tiltedBoxNomMeasure
        tiltedBoxStochGrad tiltedBoxThetaStar := by
    have hG_m : Measurable (tiltedBoxStochGrad tiltedBoxThetaStar) := by
      unfold tiltedBoxStochGrad; fun_prop
    have h0_mem : (0 : EucV 1) ∈ polyhedron tiltedBoxC tiltedBoxD :=
      mem_tiltedBoxMu_iff.mpr (by simp)
    have hexp0 : expTiltMeasure tiltedBoxNomMeasure 0 = tiltedBoxNomMeasure := by
      ext S _
      rw [expTiltMeasure_apply_eq, tilted_apply]
      simp only [inner_zero_left, Real.exp_zero, integral_const, probReal_univ, smul_eq_mul,
        mul_one, div_one, ENNReal.ofReal_one, lintegral_one]
      exact Measure.restrict_apply_univ S
    have ht_star := projISVarTrace_eq_isVarObj_at_opt hF hIS.mem_polyhedron tiltedBoxA tiltedBoxB
      (memLp_two_activeProjector_paramISStochGrad hF hIS.mem_polyhedron tiltedBoxA tiltedBoxB hG_m
        (hIS.integrable_G_sq _ hSO.mem_polyhedron _ (mem_univ _)))
      (tiltedBoxNom_integrable_and_integral _).1 (hmean _ hSO.mem_polyhedron)
      hSO.fact_optimality_conditions.2
    have ht_zero := projISVarTrace_eq_isVarObj_at_opt hF h0_mem tiltedBoxA tiltedBoxB
      (memLp_two_activeProjector_paramISStochGrad hF h0_mem tiltedBoxA tiltedBoxB hG_m
        (hIS.integrable_G_sq _ hSO.mem_polyhedron _ (mem_univ _)))
      (tiltedBoxNom_integrable_and_integral _).1 (hmean _ hSO.mem_polyhedron)
      hSO.fact_optimality_conditions.2
    rw [hexp0] at ht_zero
    rw [ht_star.2, ht_zero.2]
    exact hIS.unique_minimizer 0 h0_mem fun h_eq ↦ by
      have := congr_arg (fun z : EucV 1 ↦ z 0) h_eq
      simp [tiltedBoxMuStar, tiltedBoxE0_apply] at this
  exact ⟨hSO, hF, hIS, hRegI, hRegII, hRegIII, hmean, hvar_red⟩

end Papers.arxiv_2504_03560
