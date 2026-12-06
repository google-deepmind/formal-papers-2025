module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lung-Hui Chen, "Recovering the Topology in
   One Point Interaction Problem on Extended Non-Local Star Graphs", arXiv:2506.22322 (v1),
   https://arxiv.org/abs/2506.22322. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_22322.AngleUniqueness
public import Papers.arxiv_2506_22322.SpecialSolution

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Pi.Irrational

/-!
# Intended-Domain Non-Vacuity and Non-Trivial Eigenfunction Witnesses

This module constructs concrete planar star-graph witnesses for `arXiv:2506.22322v1`:
1. Planar vector helpers `vec2`, `norm_vec2`, `vec2_norm_sq`, `vec2_norm_of_nonneg`, `vec2_inner`.
2. `sampleStarGraph`, `sampleStarGraph_edgeLen`, `sampleStarGraph_edgeLen_apply`,
   `sampleStarGraph_edgeLen_0`, `sampleStarGraph_edgeLen_1`, `sampleStarGraph_edgeLen_2`,
   `samplePotentials`, and `samplePotentialsNeg`: an explicit `3`-edge planar star graph with
   pairwise incommensurable radial lengths `(1, π + 1, 2π + 1)` (`l_j / π ∉ ℚ`) and nonzero
   `L²`-small potentials, together with `joint_nonvacuity_witness` and
   `joint_nonvacuity_full_witness`.
3. `eigenStarGraph`, `eigenPotentials`, `nontrivialExtendedStarSystemSol_witness`, and
   `nontrivialSpecialSol_witness`: an explicit `2`-edge planar star graph with nonzero potential
   `q_0(x) = sin(2x)` and a nontrivial classical solution `(radial, outer)` to the extended
   non-local Sturm–Liouville system Eq. (1.5) at `z = 1`, together with direct instantiation
   of `isExtendedStarSystemSol_of_specialSol` and `lemma_3_1_starEdgeSol_satisfies_ode`.
-/

namespace Papers.arxiv_2506_22322

public section

open scoped ComplexConjugate
open MeasureTheory Set

/-! ### Helper Constructors for Planar Vectors in `EuclideanSpace ℝ (Fin 2)` -/

/-- Planar vector `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def vec2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

/-- Euclidean norm of `vec2 x y`. -/
lemma norm_vec2 (x y : ℝ) : ‖vec2 x y‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp [vec2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Squared Euclidean norm of `vec2 x y`. -/
lemma vec2_norm_sq (x y : ℝ) : ‖vec2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_vec2, Real.sq_sqrt (by positivity)]

/-- Euclidean norm of `vec2 x y` when `x ^ 2 + y ^ 2 = r ^ 2` with `0 ≤ r`. -/
lemma vec2_norm_of_nonneg {x y r : ℝ} (hr : 0 ≤ r) (hsq : x ^ 2 + y ^ 2 = r ^ 2) :
    ‖vec2 x y‖ = r := by
  rw [norm_vec2, hsq, Real.sqrt_sq hr]

/-- Standard inner product of two planar vectors `vec2 x₁ y₁` and `vec2 x₂ y₂`. -/
lemma vec2_inner (x₁ y₁ x₂ y₂ : ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (vec2 x₁ y₁) (vec2 x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply]
  simp [vec2, Fin.sum_univ_two, mul_comm]

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Explicit `3`-edge planar star graph in `ℝ²` with radial lengths `(1, π + 1, 2π + 1)` and
outer vertices `(1, 0)`, `(0, π + 1)`, `(-(2π + 1), 0)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def sampleStarGraph : StarGraphConfig 3 where
  two_le_edges := by norm_num
  edgeLen := ![1, Real.pi + 1, 2 * Real.pi + 1]
  edgeLen_pos j := by
    fin_cases j <;> simp <;> linarith [Real.pi_pos]
  vertex := ![vec2 1 0, vec2 0 (Real.pi + 1), vec2 (-(2 * Real.pi + 1)) 0]
  norm_vertex j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact vec2_norm_of_nonneg (by norm_num) (by ring)
    · exact vec2_norm_of_nonneg (by linarith [Real.pi_pos]) (by ring)
    · exact vec2_norm_of_nonneg (by linarith [Real.pi_pos]) (by ring)
  angle := ![Real.pi / 2, Real.pi / 2, Real.pi]
  angle_mem_Ioc j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mem_Ioc] <;>
      constructor <;> linarith [Real.pi_pos]
  inner_vertex_next j := by
    fin_cases j
    · rw [MetricGraph.extendedStarNextIdx_apply]
      simp [vec2_inner, Real.cos_pi_div_two]
    · rw [MetricGraph.extendedStarNextIdx_apply]
      simp [vec2_inner, Real.cos_pi_div_two]
    · rw [MetricGraph.extendedStarNextIdx_apply]
      simp [vec2_inner, Real.cos_pi]

/-- Accessor lemma for `sampleStarGraph.edgeLen`. -/
theorem sampleStarGraph_edgeLen :
    sampleStarGraph.edgeLen = ![1, Real.pi + 1, 2 * Real.pi + 1] :=
  rfl

/-- Applied accessor lemma for `sampleStarGraph.edgeLen`. -/
@[simp]
theorem sampleStarGraph_edgeLen_apply (j : Fin 3) :
    sampleStarGraph.edgeLen j = ![1, Real.pi + 1, 2 * Real.pi + 1] j :=
  rfl

/-- Value of `sampleStarGraph.edgeLen 0`. -/
theorem sampleStarGraph_edgeLen_0 : sampleStarGraph.edgeLen 0 = 1 :=
  rfl

/-- Value of `sampleStarGraph.edgeLen 1`. -/
theorem sampleStarGraph_edgeLen_1 : sampleStarGraph.edgeLen 1 = Real.pi + 1 :=
  rfl

/-- Value of `sampleStarGraph.edgeLen 2`. -/
theorem sampleStarGraph_edgeLen_2 : sampleStarGraph.edgeLen 2 = 2 * Real.pi + 1 :=
  rfl

private lemma irrational_pi_add_one : Irrational (Real.pi + 1) := by
  simpa using irrational_pi.add_ratCast 1

private lemma irrational_two_pi_add_one : Irrational (2 * Real.pi + 1) := by
  have h1 : Irrational (2 * Real.pi) := by
    simpa using irrational_pi.ratCast_mul (by norm_num : (2 : ℚ) ≠ 0)
  simpa using h1.add_ratCast 1

private lemma irrational_pi_plus_one_div_two_pi_plus_one :
    Irrational ((Real.pi + 1) / (2 * Real.pi + 1)) := by
  rintro ⟨q, hq⟩
  have hden : 2 * Real.pi + 1 ≠ 0 := by linarith [Real.pi_pos]
  have hmul : (q : ℝ) * (2 * Real.pi + 1) = Real.pi + 1 := by
    rw [hq, div_mul_cancel₀ _ hden]
  have hq_ne : 2 * (q : ℝ) - 1 ≠ 0 := by
    intro h0
    have hq1 : (q : ℝ) = 1 / 2 := by linarith
    rw [hq1] at hmul
    linarith
  have hrat : Real.pi = ((1 - q) / (2 * q - 1) : ℚ) := by
    push_cast
    rw [eq_div_iff hq_ne]
    linarith
  exact irrational_pi ⟨(1 - q) / (2 * q - 1), hrat.symm⟩

/-- `sampleStarGraph` has pairwise incommensurable radial edge lengths `l_i / l_j ∉ ℚ`
(`i ≠ j`). -/
theorem sampleStarGraph_pairwiseIncommensurable :
    PairwiseIncommensurable sampleStarGraph.edgeLen := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sampleStarGraph_edgeLen_0,
      sampleStarGraph_edgeLen_1, one_div]
    simpa [add_comm] using irrational_pi_add_one.inv
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, sampleStarGraph_edgeLen_0,
      sampleStarGraph_edgeLen_2, one_div]
    simpa [add_comm, mul_comm] using irrational_two_pi_add_one.inv
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sampleStarGraph_edgeLen_1,
      sampleStarGraph_edgeLen_0, div_one]
    simpa [add_comm] using irrational_pi_add_one
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, sampleStarGraph_edgeLen_1,
      sampleStarGraph_edgeLen_2]
    simpa [add_comm, mul_comm] using irrational_pi_plus_one_div_two_pi_plus_one
  · simp only [Fin.zero_eta, Fin.reduceFinMk, Fin.isValue, sampleStarGraph_edgeLen_2,
      sampleStarGraph_edgeLen_0, div_one]
    simpa [add_comm, mul_comm] using irrational_two_pi_add_one
  · simp only [Fin.mk_one, Fin.reduceFinMk, Fin.isValue, sampleStarGraph_edgeLen_2,
      sampleStarGraph_edgeLen_1]
    simpa [add_comm, mul_comm] using irrational_pi_plus_one_div_two_pi_plus_one.inv

/-- Every radial edge length `l_j` of `sampleStarGraph` satisfies `l_j / π ∉ ℚ`. -/
theorem sampleStarGraph_irrational_div_pi (j : Fin 3) :
    Irrational (sampleStarGraph.edgeLen j / Real.pi) := by
  fin_cases j
  · simp [irrational_pi.inv]
  · have h1 : sampleStarGraph.edgeLen 1 / Real.pi = 1 + Real.pi⁻¹ := by
      rw [sampleStarGraph_edgeLen_1]
      field_simp [Real.pi_pos.ne']
    dsimp only
    rw [Fin.mk_one, h1]
    simpa [add_comm] using irrational_pi.inv.add_ratCast 1
  · have h2 : sampleStarGraph.edgeLen 2 / Real.pi = 2 + Real.pi⁻¹ := by
      rw [sampleStarGraph_edgeLen_2]
      field_simp [Real.pi_pos.ne']
    dsimp only
    rw [show (⟨2, by omega⟩ : Fin 3) = 2 from rfl, h2]
    simpa [add_comm] using irrational_pi.inv.add_ratCast 2

/-- Nonzero constant complex potential `q_j(x) = 1 / 10` on every edge of `sampleStarGraph`. -/
@[expose, nolint defsWithUnderscore] noncomputable def samplePotentials :
    EdgePotentials sampleStarGraph where
  pot _ _ := (1 / 10 : ℂ)
  memLp_pot j := by
    have hfin :
        IsFiniteMeasure (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen j))) := ⟨by simp⟩
    exact memLp_const (1 / 10 : ℂ)

private lemma sampleStarGraph_const_L2_small (c : ℂ) (hc : ‖c‖ ^ 2 = (1 / 100 : ℝ)) (j : Fin 3) :
    ∫ _x in (0 : ℝ)..sampleStarGraph.edgeLen j, ‖c‖ ^ 2 <
      Real.pi ^ 2 / (8 * sampleStarGraph.edgeLen j) := by
  simp_rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hlj_pos := sampleStarGraph.edgeLen_pos j
  have hlj_le : sampleStarGraph.edgeLen j ≤ 2 * Real.pi + 1 := by
    fin_cases j <;> simp <;> linarith [Real.pi_pos]
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < 8 * sampleStarGraph.edgeLen j := by positivity
  rw [lt_div_iff₀ hden_pos]
  nlinarith

/-- `samplePotentials` is nonzero and satisfies the `L²`-smallness hypothesis
`∫_0^{l_j} ‖q_j(x)‖^2 dx < π^2 / (8 l_j)` of Theorem 3.4 on every edge of `sampleStarGraph`. -/
theorem samplePotentials_L2_small (j : Fin 3) :
    samplePotentials.pot j 0 ≠ 0 ∧
      ∫ x in (0 : ℝ)..sampleStarGraph.edgeLen j, ‖samplePotentials.pot j x‖ ^ 2 <
        Real.pi ^ 2 / (8 * sampleStarGraph.edgeLen j) :=
  ⟨by norm_num [samplePotentials],
    sampleStarGraph_const_L2_small (1 / 10 : ℂ) (by norm_num) j⟩

/-- Nonzero constant complex potential `q_j(x) = -1 / 10` on every edge of `sampleStarGraph`. -/
@[expose, nolint defsWithUnderscore] noncomputable def samplePotentialsNeg :
    EdgePotentials sampleStarGraph where
  pot _ _ := -(1 / 10 : ℂ)
  memLp_pot j := by
    have hfin :
        IsFiniteMeasure (volume.restrict (Ioc 0 (sampleStarGraph.edgeLen j))) := ⟨by simp⟩
    exact memLp_const (-(1 / 10 : ℂ))

/-- `samplePotentialsNeg` is nonzero and satisfies the `L²`-smallness hypothesis
`∫_0^{l_j} ‖q_j(x)‖^2 dx < π^2 / (8 l_j)` on every edge of `sampleStarGraph`. -/
theorem samplePotentialsNeg_L2_small (j : Fin 3) :
    samplePotentialsNeg.pot j 0 ≠ 0 ∧
      ∫ x in (0 : ℝ)..sampleStarGraph.edgeLen j, ‖samplePotentialsNeg.pot j x‖ ^ 2 <
        Real.pi ^ 2 / (8 * sampleStarGraph.edgeLen j) :=
  ⟨by norm_num [samplePotentialsNeg],
    sampleStarGraph_const_L2_small (-(1 / 10 : ℂ)) (by norm_num) j⟩

/-- Joint intended-domain non-vacuity witness showing that all geometric, arithmetic,
`L²`-smallness, and non-resonance hypotheses are simultaneously inhabited on `sampleStarGraph`
with distinct potentials `samplePotentials` and `samplePotentialsNeg`. -/
theorem joint_nonvacuity_witness :
    2 ≤ 3 ∧
      (∀ j, 0 < sampleStarGraph.extEdgeLen j) ∧
      PairwiseIncommensurable sampleStarGraph.edgeLen ∧
      (∀ j, Irrational (sampleStarGraph.edgeLen j / Real.pi)) ∧
      (∀ j, ∫ x in (0 : ℝ)..sampleStarGraph.edgeLen j, ‖samplePotentials.pot j x‖ ^ 2 <
        Real.pi ^ 2 / (8 * sampleStarGraph.edgeLen j)) ∧
      (∀ j n,
        (2 + (-1 : ℝ) ^ (n + 1)) +
          (-1 : ℝ) ^ (n + 1) * (sampleStarGraph.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
            (fourierSineCoeff (sampleStarGraph.edgeLen j) (samplePotentials.pot j) (n + 1) +
              fourierSineCoeff (sampleStarGraph.edgeLen j)
                (samplePotentialsNeg.pot j) (n + 1)).re ≠ 0) ∧
      samplePotentials.pot 0 0 ≠ samplePotentialsNeg.pot 0 0 := by
  refine ⟨by norm_num, fun j ↦ sampleStarGraph.extEdgeLen_pos j,
    sampleStarGraph_pairwiseIncommensurable, sampleStarGraph_irrational_div_pi,
    fun j ↦ (samplePotentials_L2_small j).2, fun j n ↦ ?_,
    by norm_num [samplePotentials, samplePotentialsNeg]⟩
  exact nonres_of_integral_norm_sq_lt (sampleStarGraph.edgeLen_pos j)
    (samplePotentials.memLp_pot j) (samplePotentialsNeg.memLp_pot j)
    (samplePotentials_L2_small j).2 (samplePotentialsNeg_L2_small j).2 n

/-- Full joint intended-domain non-vacuity witness extending `joint_nonvacuity_witness` with
connectedness and first Betti number `3` of the canonical metric-graph realization
`sampleStarGraph.toMetricGraph`. -/
theorem joint_nonvacuity_full_witness :
    2 ≤ 3 ∧
      (∀ j, 0 < sampleStarGraph.extEdgeLen j) ∧
      PairwiseIncommensurable sampleStarGraph.edgeLen ∧
      (∀ j, Irrational (sampleStarGraph.edgeLen j / Real.pi)) ∧
      (∀ j, ∫ x in (0 : ℝ)..sampleStarGraph.edgeLen j, ‖samplePotentials.pot j x‖ ^ 2 <
        Real.pi ^ 2 / (8 * sampleStarGraph.edgeLen j)) ∧
      (∀ j n,
        (2 + (-1 : ℝ) ^ (n + 1)) +
          (-1 : ℝ) ^ (n + 1) * (sampleStarGraph.edgeLen j / (((n + 1 : ℕ) : ℝ) * Real.pi)) *
            (fourierSineCoeff (sampleStarGraph.edgeLen j) (samplePotentials.pot j) (n + 1) +
              fourierSineCoeff (sampleStarGraph.edgeLen j)
                (samplePotentialsNeg.pot j) (n + 1)).re ≠ 0) ∧
      samplePotentials.pot 0 0 ≠ samplePotentialsNeg.pot 0 0 ∧
      sampleStarGraph.toMetricGraph.IsConnected ∧
      sampleStarGraph.toMetricGraph.bettiNumber = 3 :=
  ⟨joint_nonvacuity_witness.1, joint_nonvacuity_witness.2.1, joint_nonvacuity_witness.2.2.1,
    joint_nonvacuity_witness.2.2.2.1, joint_nonvacuity_witness.2.2.2.2.1,
    joint_nonvacuity_witness.2.2.2.2.2.1, joint_nonvacuity_witness.2.2.2.2.2.2,
    sampleStarGraph.isConnected_toMetricGraph, sampleStarGraph.bettiNumber_toMetricGraph⟩

/-! ### Non-Trivial Classical Solution Witness for the Extended System Eq. (1.5) -/

private lemma prevIdx_fin2_0 :
    prevIdx (by norm_num : 2 ≤ 2) ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
  rw [prevIdx_def]; decide
private lemma prevIdx_fin2_1 :
    prevIdx (by norm_num : 2 ≤ 2) ⟨1, by omega⟩ = ⟨0, by omega⟩ := by
  rw [prevIdx_def]; decide

/-- Right-angled `2`-edge planar star graph with radial lengths `(π, 1)` and outer vertices
`(π, 0)` and `(0, 1)`. -/
@[expose, nolint defsWithUnderscore] noncomputable def eigenStarGraph : StarGraphConfig 2 where
  two_le_edges := by norm_num
  edgeLen := ![Real.pi, 1]
  edgeLen_pos j := by
    fin_cases j
    · exact Real.pi_pos
    · exact zero_lt_one
  vertex := ![vec2 Real.pi 0, vec2 0 1]
  norm_vertex j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one]
    · exact vec2_norm_of_nonneg Real.pi_pos.le (by ring)
    · exact vec2_norm_of_nonneg zero_le_one (by ring)
  angle := ![Real.pi / 2, Real.pi / 2]
  angle_mem_Ioc j := by
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, mem_Ioc] <;>
      constructor <;> linarith [Real.pi_pos]
  inner_vertex_next j := by
    fin_cases j
    · rw [MetricGraph.extendedStarNextIdx_apply]
      simp [vec2_inner, Real.cos_pi_div_two]
    · rw [MetricGraph.extendedStarNextIdx_apply]
      simp [vec2_inner, Real.cos_pi_div_two]

/-- Nonzero potential `q_0(x) = sin(2x)` on edge `0` and `q_1(x) = 0` on edge `1` of
`eigenStarGraph`. -/
@[expose, nolint defsWithUnderscore] noncomputable def eigenPotentials :
    EdgePotentials eigenStarGraph where
  pot j x := if j = 0 then ((Real.sin (2 * x) : ℝ) : ℂ) else 0
  memLp_pot j := by
    by_cases hj : j = 0
    · subst hj
      have hfin :
          IsFiniteMeasure (volume.restrict (Ioc 0 (eigenStarGraph.edgeLen 0))) := ⟨by simp⟩
      have hcont : Continuous (fun x : ℝ ↦ ((Real.sin (2 * x) : ℝ) : ℂ)) := by fun_prop
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
      refine MemLp.of_bound (by simpa using hcont.aestronglyMeasurable) M ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      simpa using hM x (Ioc_subset_Icc_self hx)
    · simp only [hj, ↓reduceIte]
      exact MemLp.zero

private lemma integral_sin_mul_sin_two_mul_zero :
    ∫ x in (0 : ℝ)..Real.pi, Complex.sin x * conj ((Real.sin (2 * x) : ℝ) : ℂ) = 0 := by
  have hcast : ∀ x : ℝ,
      Complex.sin x * conj ((Real.sin (2 * x) : ℝ) : ℂ) =
        ((Real.sin x * Real.sin (2 * x) : ℝ) : ℂ) := by
    intro x
    rw [Complex.conj_ofReal, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
  simp_rw [hcast, intervalIntegral.integral_ofReal]
  let F : ℝ → ℝ := fun x ↦ (2 / 3 : ℝ) * Real.sin x ^ 3
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (Real.sin x * Real.sin (2 * x)) x := by
    intro x _
    have hpow := ((Real.hasDerivAt_sin x).pow 3).const_mul (2 / 3 : ℝ)
    refine hpow.congr_deriv ?_
    rw [Real.sin_two_mul]
    ring
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin x * Real.sin (2 * x)) volume 0 Real.pi :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.sin x * Real.sin (2 * x)).intervalIntegrable
      0 Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- Non-trivial classical solution witness `(radial, outer)` for the extended non-local
Sturm–Liouville system Eq. (1.5) at `z = 1` on `eigenStarGraph` with nonzero potential
`eigenPotentials`. -/
theorem nontrivialExtendedStarSystemSol_witness :
    ∃ radial outer : EdgeProfile 2,
      IsExtendedStarSystemSol eigenStarGraph eigenPotentials 1 radial outer ∧
        radial.val 0 (Real.pi / 2) ≠ 0 ∧
        outer.val 0 (eigenStarGraph.extEdgeLen 0 / 2) ≠ 0 ∧
        eigenPotentials.pot 0 (Real.pi / 4) ≠ 0 := by
  let L₀ : ℝ := eigenStarGraph.extEdgeLen 0
  have hL₀_pos : 0 < L₀ := eigenStarGraph.extEdgeLen_pos 0
  have hL₀ : (L₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₀_pos.ne'
  let radial : EdgeProfile 2 :=
    { val := fun j x ↦ if j = 0 then Complex.sin x else 0
      deriv := fun j x ↦ if j = 0 then Complex.cos x else 0
      secondDeriv := fun j x ↦ if j = 0 then -Complex.sin x else 0 }
  let outer : EdgeProfile 2 :=
    { val := fun j x ↦
        if j = 0 then Complex.sin (Real.pi * (1 - x / eigenStarGraph.extEdgeLen 0)) else 0
      deriv := fun j x ↦
        if j = 0 then
          -(Real.pi / L₀) * Complex.cos (Real.pi * (1 - (x : ℂ) / L₀))
        else 0
      secondDeriv := fun j x ↦
        if j = 0 then
          -((Real.pi / L₀) ^ 2) * Complex.sin (Real.pi * (1 - (x : ℂ) / L₀))
        else 0 }
  refine ⟨radial, outer, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j x _
    fin_cases j
    · dsimp only [radial]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, eigenStarGraph, Matrix.cons_val_zero]
      have h1 : HasDerivAt (fun t : ℝ ↦ Complex.sin t) (Complex.cos x) x :=
        ((Complex.hasDerivAt_sin (x : ℂ)).comp x
          (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (mul_one _)
      have h2 : HasDerivAt (fun t : ℝ ↦ Complex.cos t) (-Complex.sin x) x :=
        ((Complex.hasDerivAt_cos (x : ℂ)).comp x
          (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (by simp)
      refine ⟨h1, h2, ?_⟩
      simp
    · dsimp only [radial]
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0, by simp⟩
  · intro j x _
    fin_cases j
    · dsimp only [outer, L₀]
      simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ ↦ (Real.pi : ℂ) * (1 - (t : ℂ) / L₀))
          (-(Real.pi / L₀)) x := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ (t : ℂ) / L₀) (1 / L₀) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).div_const (L₀ : ℂ)
        have hsub : HasDerivAt (fun t : ℝ ↦ 1 - (t : ℂ) / L₀) (-(1 / L₀)) x := by
          simpa using hdiv.const_sub 1
        exact (hsub.const_mul (Real.pi : ℂ)).congr_deriv (by ring)
      have h1' := (Complex.hasDerivAt_sin _).comp x hlin
      have h1 : HasDerivAt
          (fun t : ℝ ↦ Complex.sin ((Real.pi : ℂ) * (1 - (t : ℂ) / L₀)))
          (-(Real.pi / L₀) * Complex.cos ((Real.pi : ℂ) * (1 - (x : ℂ) / L₀))) x :=
        h1'.congr_deriv (by ring)
      have h2c := (Complex.hasDerivAt_cos _).comp x hlin
      have h2 : HasDerivAt
          (fun t : ℝ ↦ -(Real.pi / L₀) * Complex.cos ((Real.pi : ℂ) * (1 - (t : ℂ) / L₀)))
          (-((Real.pi / L₀) ^ 2) * Complex.sin ((Real.pi : ℂ) * (1 - (x : ℂ) / L₀))) x :=
        (h2c.const_mul (-(Real.pi / L₀ : ℂ))).congr_deriv (by ring)
      refine ⟨h1, h2, ?_⟩
      change -(-((Real.pi / L₀) ^ 2) * Complex.sin ((Real.pi : ℂ) * (1 - (x : ℂ) / L₀))) =
        ((1 : ℂ) * Real.pi / L₀) ^ 2 * Complex.sin ((Real.pi : ℂ) * (1 - (x : ℂ) / L₀))
      ring
    · dsimp only [outer]
      simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      exact ⟨hasDerivAt_const x 0, hasDerivAt_const x 0, by simp⟩
  · intro j
    by_cases hj : j = 0
    · simp only [radial, hj, ↓reduceIte]
      exact ⟨(by fun_prop : Continuous fun x : ℝ ↦ Complex.sin x).continuousOn,
        (by fun_prop : Continuous fun x : ℝ ↦ Complex.cos x).continuousOn⟩
    · simp only [radial, hj, ↓reduceIte]
      exact ⟨continuousOn_const, continuousOn_const⟩
  · intro j
    by_cases hj : j = 0
    · simp only [outer, hj, ↓reduceIte]
      exact ⟨(by fun_prop : Continuous fun x : ℝ ↦
          Complex.sin (Real.pi * (1 - (x : ℂ) / eigenStarGraph.extEdgeLen 0))).continuousOn,
        (by fun_prop : Continuous fun x : ℝ ↦
          -(Real.pi / L₀) * Complex.cos (Real.pi * (1 - (x : ℂ) / L₀))).continuousOn⟩
    · simp only [outer, hj, ↓reduceIte]
      exact ⟨continuousOn_const, continuousOn_const⟩
  · intro j
    fin_cases j
    · simp [radial, eigenStarGraph, ← Complex.ofReal_sin]
    · simp [radial]
  · intro j k
    fin_cases j <;> fin_cases k <;> simp [radial]
  · intro j
    fin_cases j
    · dsimp only
      rw [prevIdx_fin2_0]
      refine ⟨by simp [radial, eigenStarGraph, ← Complex.ofReal_sin],
        by simp [outer], ?_⟩
      simp [outer, ← Complex.ofReal_sin]
    · dsimp only
      rw [prevIdx_fin2_1]
      refine ⟨by simp [radial], ?_, by simp [outer]⟩
      change Complex.sin ((Real.pi : ℂ) * (1 - (L₀ : ℂ) / (L₀ : ℂ))) = 0
      rw [div_self hL₀, sub_self, mul_zero, Complex.sin_zero]
  · have hp0 : prevIdx eigenStarGraph.two_le_edges 0 = 1 := prevIdx_fin2_0
    have hp1 : prevIdx eigenStarGraph.two_le_edges 1 = 0 := prevIdx_fin2_1
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0, hp1]
    have hint0 :
        ∫ x in (0 : ℝ)..eigenStarGraph.edgeLen 0,
          radial.val 0 x * conj (eigenPotentials.pot 0 x) = 0 := by
      have hlen0 : eigenStarGraph.edgeLen 0 = Real.pi := rfl
      rw [hlen0]
      simp only [radial, eigenPotentials, ↓reduceIte]
      exact integral_sin_mul_sin_two_mul_zero
    have hint1 :
        ∫ x in (0 : ℝ)..eigenStarGraph.edgeLen 1,
          radial.val 1 x * conj (eigenPotentials.pot 1 x) = 0 := by
      simp [radial]
    rw [hint0, hint1]
    have hrd0 : radial.deriv 0 0 = 1 := by simp [radial]
    have hrd1 : radial.deriv 1 0 = 0 := by simp [radial]
    have hrdL0 : radial.deriv 0 (eigenStarGraph.edgeLen 0) = -1 := by
      have hlen0 : eigenStarGraph.edgeLen 0 = Real.pi := rfl
      rw [hlen0]
      simp [radial, ← Complex.ofReal_cos, Real.cos_pi]
    have hrdL1 : radial.deriv 1 (eigenStarGraph.edgeLen 1) = 0 := by simp [radial]
    have hod1L : outer.deriv 1 (eigenStarGraph.extEdgeLen 1) = 0 := by simp [outer]
    have hod00 : outer.deriv 0 0 = (Real.pi : ℂ) / L₀ := by
      simp only [outer, ↓reduceIte, Complex.ofReal_zero, zero_div, sub_zero, mul_one,
        ← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    have hod0L : outer.deriv 0 (eigenStarGraph.extEdgeLen 0) = -((Real.pi : ℂ) / L₀) := by
      change -(Real.pi / L₀) * Complex.cos ((Real.pi : ℂ) * (1 - (L₀ : ℂ) / (L₀ : ℂ))) =
        -((Real.pi : ℂ) / L₀)
      rw [div_self hL₀, sub_self, mul_zero, Complex.cos_zero, mul_one]
    have hod10 : outer.deriv 1 0 = 0 := by simp [outer]
    rw [hrd0, hrd1, hrdL0, hrdL1, hod1L, hod00, hod0L, hod10]
    ring
  · simp only [radial, ↓reduceIte, ← Complex.ofReal_sin, Real.sin_pi_div_two,
      Complex.ofReal_one, ne_eq, one_ne_zero, not_false_eq_true]
  · change Complex.sin ((Real.pi : ℂ) * (1 - ((L₀ / 2 : ℝ) : ℂ) / (L₀ : ℂ))) ≠ 0
    have hhalf : ((L₀ / 2 : ℝ) : ℂ) / (L₀ : ℂ) = 1 / 2 := by
      push_cast
      field_simp [hL₀]
    rw [hhalf]
    have harg : (Real.pi : ℂ) * (1 - 1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    simp
  · simp only [eigenPotentials, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
    have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    exact one_ne_zero

private lemma eigenPotentials_fourierSineCoeff (n : ℕ) :
    fourierSineCoeff (eigenStarGraph.edgeLen 0) (eigenPotentials.pot 0) (n + 1) =
      if n = 1 then -1 else 0 := by
  have hlen0 : eigenStarGraph.edgeLen 0 = Real.pi := rfl
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  rw [hlen0, fourierSineCoeff_def]
  have hcast : ∀ x : ℝ,
      eigenPotentials.pot 0 x *
          Complex.sin ((((n + 1 : ℕ) : ℂ) * Real.pi / Real.pi) * (Real.pi - x)) =
        ((Real.sin (2 * x) * Real.sin (((n + 1 : ℕ) : ℝ) * (Real.pi - x)) : ℝ) : ℂ) := by
    intro x
    have harg : (((n + 1 : ℕ) : ℂ) * Real.pi / Real.pi) * ((Real.pi : ℂ) - x) =
        ((((n + 1 : ℕ) : ℝ) * (Real.pi - x) : ℝ) : ℂ) := by
      field_simp [hpi_ne]
      push_cast
      ring
    simp only [eigenPotentials, ↓reduceIte]
    rw [harg, ← Complex.ofReal_sin, ← Complex.ofReal_mul]
  simp_rw [hcast, intervalIntegral.integral_ofReal]
  by_cases hn : n = 1
  · subst hn
    have hprod : ∀ x : ℝ,
        Real.sin (2 * x) * Real.sin (((1 + 1 : ℕ) : ℝ) * (Real.pi - x)) =
          -(Real.sin (2 * x) ^ 2) := by
      intro x
      have harg : ((1 + 1 : ℕ) : ℝ) * (Real.pi - x) = 2 * Real.pi - 2 * x := by
        push_cast; ring
      rw [harg, Real.sin_two_pi_sub]
      ring
    simp_rw [hprod]
    let F : ℝ → ℝ := fun x ↦ -(x / 2 - Real.sin (4 * x) / 8)
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi, HasDerivAt F (-(Real.sin (2 * x) ^ 2)) x := by
      intro x _
      have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
        simpa using (hasDerivAt_id x).const_mul 4
      have hsin4 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * t)) (4 * Real.cos (4 * x)) x :=
        ((Real.hasDerivAt_sin (4 * x)).comp x h4).congr_deriv (by ring)
      have hF : HasDerivAt F (-(1 / 2 - 4 * Real.cos (4 * x) / 8)) x :=
        (((hasDerivAt_id x).div_const 2).sub (hsin4.div_const 8)).neg
      refine hF.congr_deriv ?_
      have hcos4 : Real.cos (4 * x) = 1 - 2 * Real.sin (2 * x) ^ 2 := by
        have h2 : 4 * x = 2 * (2 * x) := by ring
        rw [h2, Real.cos_two_mul]
        nlinarith [Real.sin_sq_add_cos_sq (2 * x)]
      linarith
    have hint : IntervalIntegrable (fun x : ℝ ↦ -(Real.sin (2 * x) ^ 2)) volume 0 Real.pi :=
      (by fun_prop : Continuous fun x : ℝ ↦ -(Real.sin (2 * x) ^ 2)).intervalIntegrable
        0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin4pi : Real.sin (4 * Real.pi) = 0 := by
      simpa using Real.sin_nat_mul_pi 4
    simp only [F, hsin4pi, zero_div, sub_zero, mul_zero, Real.sin_zero, neg_zero]
    push_cast
    field_simp [hpi_ne]
  · simp only [hn, ↓reduceIte]
    let m : ℕ := n + 1
    have hsub_ne : (m : ℝ) - 2 ≠ 0 := by
      intro h0
      have hm2r : (m : ℝ) = 2 := sub_eq_zero.mp h0
      have hm2 : m = 2 := by exact_mod_cast hm2r
      have : n = 1 := by omega
      exact hn this
    have hadd_ne : (m : ℝ) + 2 ≠ 0 := by positivity
    have htrig : ∀ x : ℝ,
        Real.sin (2 * x) * Real.sin (((n + 1 : ℕ) : ℝ) * (Real.pi - x)) =
          -((-1 : ℝ) ^ m) * (Real.sin (2 * x) * Real.sin ((m : ℝ) * x)) := by
      intro x
      have harg : ((n + 1 : ℕ) : ℝ) * (Real.pi - x) = (m : ℝ) * Real.pi - (m : ℝ) * x := by
        dsimp only [m]
        ring
      rw [harg, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      ring
    simp_rw [htrig, intervalIntegral.integral_const_mul]
    let G : ℝ → ℝ := fun x ↦
      Real.sin (((m : ℝ) - 2) * x) / (2 * ((m : ℝ) - 2)) -
        Real.sin (((m : ℝ) + 2) * x) / (2 * ((m : ℝ) + 2))
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) Real.pi,
        HasDerivAt G (Real.sin (2 * x) * Real.sin ((m : ℝ) * x)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.sin (((m : ℝ) - 2) * t) / (2 * ((m : ℝ) - 2)))
          (Real.cos (((m : ℝ) - 2) * x) / 2) x := by
        have hs := ((Real.hasDerivAt_sin (((m : ℝ) - 2) * x)).comp x
          ((hasDerivAt_id x).const_mul ((m : ℝ) - 2))).div_const (2 * ((m : ℝ) - 2))
        refine hs.congr_deriv ?_
        field_simp [hsub_ne]
      have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (((m : ℝ) + 2) * t) / (2 * ((m : ℝ) + 2)))
          (Real.cos (((m : ℝ) + 2) * x) / 2) x := by
        have hs := ((Real.hasDerivAt_sin (((m : ℝ) + 2) * x)).comp x
          ((hasDerivAt_id x).const_mul ((m : ℝ) + 2))).div_const (2 * ((m : ℝ) + 2))
        refine hs.congr_deriv ?_
        field_simp [hadd_ne]
      refine (h1.sub h2).congr_deriv ?_
      have hsub_arg : ((m : ℝ) - 2) * x = (m : ℝ) * x - 2 * x := by ring
      have hadd_arg : ((m : ℝ) + 2) * x = (m : ℝ) * x + 2 * x := by ring
      rw [hsub_arg, hadd_arg, Real.cos_sub, Real.cos_add]
      ring
    have hint : IntervalIntegrable (fun x : ℝ ↦ Real.sin (2 * x) * Real.sin ((m : ℝ) * x))
        volume 0 Real.pi :=
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.sin (2 * x) * Real.sin ((m : ℝ) * x)).intervalIntegrable 0 Real.pi
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hsin_sub : Real.sin (((m : ℝ) - 2) * Real.pi) = 0 := by
      have harg : ((m : ℝ) - 2) * Real.pi = (((m : ℤ) - 2 : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_int_mul_pi]
    have hsin_add : Real.sin (((m : ℝ) + 2) * Real.pi) = 0 := by
      have harg : ((m : ℝ) + 2) * Real.pi = (((m : ℤ) + 2 : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [harg, Real.sin_int_mul_pi]
    simp [G, hsin_sub, hsin_add]

private lemma charFuncKirchhoff_eigen_one :
    charFuncKirchhoff eigenStarGraph eigenPotentials 1 = 0 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hlen0 : eigenStarGraph.edgeLen 0 = Real.pi := rfl
  have hlen1 : eigenStarGraph.edgeLen 1 = 1 := rfl
  have hsin_pi : Complex.sin (Real.pi : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero]
  have hcos_pi : Complex.cos (Real.pi : ℂ) = -1 := by
    rw [← Complex.ofReal_cos, Real.cos_pi, Complex.ofReal_neg, Complex.ofReal_one]
  have hosp1 : otherSinProd eigenStarGraph 1 1 = 0 := by
    rw [otherSinProd_def]
    have herase : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [herase, Finset.prod_singleton, hlen0, one_mul, hsin_pi]
  have hosp0 : otherSinProd eigenStarGraph 0 1 = Complex.sin 1 := by
    rw [otherSinProd_def]
    have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [herase, Finset.prod_singleton, hlen1, Complex.ofReal_one, mul_one]
  have hint0 :
      (∫ x in (0 : ℝ)..eigenStarGraph.edgeLen 0,
        Complex.sin ((1 : ℂ) * Real.pi * (1 - (x : ℂ) / eigenStarGraph.edgeLen 0)) *
          conj (eigenPotentials.pot 0 x)) = 0 := by
    rw [hlen0]
    have hcongr : ∀ x : ℝ,
        Complex.sin ((1 : ℂ) * Real.pi * (1 - (x : ℂ) / Real.pi)) *
            conj (eigenPotentials.pot 0 x) =
          Complex.sin x * conj ((Real.sin (2 * x) : ℝ) : ℂ) := by
      intro x
      have harg : (1 : ℂ) * Real.pi * (1 - (x : ℂ) / Real.pi) = (Real.pi : ℂ) - x := by
        field_simp [hpi_ne]
      simp only [eigenPotentials, ↓reduceIte]
      rw [harg, Complex.sin_pi_sub]
    rw [intervalIntegral.integral_congr fun x _ ↦ hcongr x]
    exact integral_sin_mul_sin_two_mul_zero
  rw [charFuncKirchhoff_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp only
  rw [hosp0, hosp1, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero, hint0]
  simp only [hlen0, one_mul, hsin_pi, zero_mul, add_zero, hcos_pi]
  rw [div_self hpi_ne]
  ring

/-- Non-trivial special-solution witness directly instantiating
`isExtendedStarSystemSol_of_specialSol` (and `lemma_3_1_starEdgeSol_satisfies_ode`) at the
nonzero integer `k = 1` on `eigenStarGraph` with nonzero potential `eigenPotentials`. -/
theorem nontrivialSpecialSol_witness :
    charFuncKirchhoff eigenStarGraph eigenPotentials 1 = 0 ∧
      IsExtendedStarSystemSol eigenStarGraph eigenPotentials 1
        (specialRadialProfile eigenStarGraph eigenPotentials 1)
        (specialOuterProfile eigenStarGraph 1) ∧
      (specialRadialProfile eigenStarGraph eigenPotentials 1).val 0 (Real.pi / 2) ≠ 0 ∧
      (specialOuterProfile eigenStarGraph 1).val 0 (eigenStarGraph.extEdgeLen 0 / 2) ≠ 0 ∧
      eigenPotentials.pot 0 (Real.pi / 4) ≠ 0 := by
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have hlen0 : eigenStarGraph.edgeLen 0 = Real.pi := rfl
  have hlen1 : eigenStarGraph.edgeLen 1 = 1 := rfl
  have hsin_pi : Complex.sin (Real.pi : ℂ) = 0 := by
    rw [← Complex.ofReal_sin, Real.sin_pi, Complex.ofReal_zero]
  have hosp0 : otherSinProd eigenStarGraph 0 1 = Complex.sin 1 := by
    rw [otherSinProd_def]
    have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [herase, Finset.prod_singleton, hlen1, Complex.ofReal_one, mul_one]
  have hsin1_ne : Complex.sin (1 : ℂ) ≠ 0 := by
    have hpos : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.pi_gt_three])
    rw [← Complex.ofReal_one, ← Complex.ofReal_sin, Complex.ofReal_ne_zero]
    exact hpos.ne'
  have hcoeff1 : ∀ n : ℕ,
      fourierSineCoeff (eigenStarGraph.edgeLen 1) (eigenPotentials.pot 1) (n + 1) = 0 := by
    intro n
    simp [fourierSineCoeff_def, eigenPotentials]
  have hk : ∀ j : Fin 2, ∀ n : ℕ,
      fourierSineCoeff (eigenStarGraph.edgeLen j) (eigenPotentials.pot j) (n + 1) ≠ 0 →
        (((1 : ℤ) : ℂ) * Real.pi / eigenStarGraph.edgeLen j) ^ 2 ≠
          (((n + 1 : ℕ) : ℂ) * Real.pi / eigenStarGraph.edgeLen j) ^ 2 := by
    intro j n hq
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue] at hq ⊢
      rw [eigenPotentials_fourierSineCoeff] at hq
      have hn : n = 1 := by
        by_contra hn'
        simp [hn'] at hq
      subst hn
      rw [hlen0]
      simp only [Int.cast_one, one_mul, div_self hpi_ne, one_pow]
      push_cast
      have h2 : (2 : ℂ) * Real.pi / Real.pi = 2 := by field_simp [hpi_ne]
      rw [h2]
      norm_num
    · exact absurd (hcoeff1 n) hq
  have hsum1 : ∀ j : Fin 2,
      Summable (fun n : ℕ ↦
        ‖fourierSineCoeff (eigenStarGraph.edgeLen j) (eigenPotentials.pot j) (n + 1)‖) := by
    intro j
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue]
      simp_rw [eigenPotentials_fourierSineCoeff]
      have hite : (fun n : ℕ ↦ ‖if n = 1 then (-1 : ℂ) else 0‖) =
          fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0 := by
        ext n
        split_ifs <;> simp
      rw [hite]
      exact (hasSum_ite_eq 1 (1 : ℝ)).summable
    · simp only [Fin.mk_one, Fin.isValue]
      simp_rw [hcoeff1, norm_zero]
      exact summable_zero
  have hvanish : ∀ j : Fin 2,
      Complex.sin (((1 : ℤ) : ℂ) * eigenStarGraph.edgeLen j) *
          otherSinProd eigenStarGraph j (1 : ℤ) = 0 ∨
        ∀ n : ℕ, fourierSineCoeff (eigenStarGraph.edgeLen j) (eigenPotentials.pot j) (n + 1) =
          0 := by
    intro j
    fin_cases j
    · left
      simp only [Fin.zero_eta, Fin.isValue, hlen0, Int.cast_one, one_mul, hsin_pi, zero_mul]
    · right
      exact hcoeff1
  refine ⟨charFuncKirchhoff_eigen_one, ?_, ?_, ?_, ?_⟩
  · simpa only [Int.cast_one] using
      isExtendedStarSystemSol_of_specialSol eigenStarGraph eigenPotentials 1 hk hsum1 hvanish
        (by simpa only [Int.cast_one] using charFuncKirchhoff_eigen_one)
  · change starEdgeSol eigenStarGraph eigenPotentials 0 (Real.pi / 2) 1 ≠ 0
    rw [starEdgeSol_def, hlen0, hosp0]
    dsimp only
    rw [one_mul, hsin_pi, zero_mul, add_zero]
    have harg : (Real.pi : ℂ) * (1 - ((Real.pi / 2 : ℝ) : ℂ) / Real.pi) =
        ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hpi_ne]
      ring
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
    exact hsin1_ne
  · change extEdgeSol eigenStarGraph 0 (eigenStarGraph.extEdgeLen 0 / 2) 1 ≠ 0
    rw [extEdgeSol_def, hosp0]
    let L₀ : ℝ := eigenStarGraph.extEdgeLen 0
    have hL₀ : (L₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (eigenStarGraph.extEdgeLen_pos 0).ne'
    have harg : (1 : ℂ) * Real.pi * (1 - ((L₀ / 2 : ℝ) : ℂ) / L₀) =
        ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast
      field_simp [hL₀]
      ring
    rw [harg, ← Complex.ofReal_sin, Real.sin_pi_div_two, Complex.ofReal_one, one_mul]
    exact hsin1_ne
  · simp only [eigenPotentials, ↓reduceIte, ne_eq, Complex.ofReal_eq_zero]
    have harg : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    rw [harg, Real.sin_pi_div_two]
    exact one_ne_zero

end

end Papers.arxiv_2506_22322
