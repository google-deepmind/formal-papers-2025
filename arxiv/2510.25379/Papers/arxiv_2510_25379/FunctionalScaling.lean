module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Weihs, Jingmin Sun, Zecheng Zhang,
   Hayden Schaeffer, "A Deep Learning Framework for Multi-Operator Learning: Architectures and
   Approximation Theory", arXiv:2510.25379 (v1), https://arxiv.org/abs/2510.25379. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25379.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Function and Functional Scaling Laws for Multi-Operator Learning

This module formalizes the quantitative ReLU function-approximation and functional-approximation
scaling laws of Adrien Weihs, Jingmin Sun, Zecheng Zhang, and Hayden Schaeffer, *"A Deep Learning
Framework for Multi-Operator Learning: Architectures and Approximation Theory"*
(`arXiv:2510.25379v1`), under standard Lean axioms.

## Main declarations

- **Quantitative ReLU function approximation (`Theorem 2.7`)**:
  `exists_function_scaling_approx`, `thm_functionApproximation_width_counterexample`.
- **Sampling, smooth partitions of unity, and lifting (`Section 4.3.1`)**:
  `sampleAtCenters`, `sampleAtCenters_def`, `sampleAtCenters_apply`,
  `sampleAtCenters_mem_hypercube`, `liftFromSamples`, `liftFromSamples_def`,
  `liftFromSamples_apply`, `exists_contDiffOn_partition_of_ball_cover`,
  `liftFromSamples_mem_boundedCubeBall`, `abs_sub_liftFromSamples_sampleAtCenters_le`,
  `supCubeDist_liftFromSamples_sampleAtCenters_le`, `supCubeDist_liftFromSamples_le`,
  `abs_pullback_functional_sub_le`.
- **Quantitative ReLU functional approximation (`Theorem 3.6`)**:
  `exists_functional_scaling_approx`.
- **Uniform functional approximation (`Remark 3.7`)**:
  `exists_uniform_functional_approx_distinct`, `exists_uniform_functional_approx_same_domain`.

## Source correspondence

From `A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex`
(`arXiv:2510.25379v1`):

- Theorem 2.7 `\label{thm:back:functionApproximation}` (L522–541):
  `exists_function_scaling_approx` (unconditional linear width `2 * d_U`) and
  `thm_functionApproximation_width_counterexample` (disproving `p < d_U` / dimension-independent
  `p = O(1)` under all Assumption `S.4` hypotheses).
- Section 4.3.1 `\label{sec_backfunctionalApproximationLinfty}` (L1801–1867):
  `sampleAtCenters`, `liftFromSamples`, `exists_contDiffOn_partition_of_ball_cover`,
  `liftFromSamples_mem_boundedCubeBall`, `supCubeDist_liftFromSamples_sampleAtCenters_le`,
  `abs_pullback_functional_sub_le`.
- Theorem 3.6 `\label{thm:back:functionalApproximationLinfty}` (L731–757 & Proof L1801–1867):
  `exists_functional_scaling_approx`.
- Remark 3.7 `\label{rem:uniformFunctionalApproximation}` (L761–797):
  `exists_uniform_functional_approx_distinct` (Case I,
  `\label{eq:rem:multipleFunctionalDifferentDomain}`) and
  `exists_uniform_functional_approx_same_domain` (Case II,
  `\label{eq:rem:multipleFunctionalSameDomain}`).

## Formalization notes

Theorem 2.7 (`\label{thm:back:functionApproximation}`, L530–533) — propagated into Theorems 3.6,
3.8, and 3.16 — states hidden width `p = O(1)` with hidden constants independent of dimension.
`thm_functionApproximation_width_counterexample` refutes any width `p < d_U` (for `d_U ≥ 2`) under
all standing Assumption `S.4` hypotheses; the sharp repair `p = 2 * d_U` (resp. `2 * n_{c_U}`,
`2 * d_V`, `2 * n_{c_W}`) holds unconditionally under standard Lean axioms and preserves all
downstream depth, sparsity, magnitude, and total parameter-budget scaling laws. See
`Papers/arxiv-2510.25379/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2510_25379

open NeuralNetwork

/-! ### Section 1: Quantitative Function Approximation Scaling Laws (Theorem 2.7) -/

/-- Quantitative sparse ReLU approximation scaling law for `L_U`-Lipschitz `β_U`-bounded functions
on `[-γ_U, γ_U]^{d_U}` (`Theorem 2.7`, linear width `2 * d_U`, unconditional under standard Lean
axioms) in the small-error regime `0 < ε ≤ 1 / 2`. -/
theorem exists_function_scaling_approx {γ_U L_U : ℝ} (hγ_U : 0 < γ_U) (hL_U : 0 < L_U) :
    ∃ C_grid C_L C_K C_κ : ℝ,
      0 < C_grid ∧ 0 < C_L ∧ 0 < C_K ∧ 0 < C_κ ∧
      ∀ {d_U : ℕ}, 1 ≤ d_U → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈C_grid * Real.sqrt d_U / ε⌉₊
        ∃ (L K : ℕ) (κ : ℝ) (q : Fin (N ^ d_U) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
          (L : ℝ) ≤ C_L * ((d_U : ℝ) ^ 2 * Real.log d_U +
            (d_U : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
          (K : ℝ) ≤ C_K * ((d_U : ℝ) ^ 2 * Real.log d_U +
            (d_U : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
          κ ≤ C_κ * (d_U : ℝ) ^ ((d_U : ℝ) / 2 + 1) * ε ^ (-(d_U : ℝ) - 1) ∧
          InReluClass (hypercube d_U γ_U) L (2 * d_U) K κ 1 q ∧
          (∀ k x, 0 ≤ q k x ∧ q k x ≤ 1) ∧
          (∀ x ∈ hypercube d_U γ_U, (∑ k : Fin (N ^ d_U), q k x) = 1) ∧
          ∀ {β_U : ℝ} {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)},
            IsLipschitzBoundedSet d_U γ_U L_U β_U U →
            ∀ u ∈ U,
              supCubeDist d_U γ_U u
                (fun x ↦ ∑ k : Fin (N ^ d_U), u (uniformGridPoint d_U γ_U N k) * q k x) ≤ ε ∧
              ∀ x ∈ hypercube d_U γ_U,
                |u x - ∑ k : Fin (N ^ d_U), u (uniformGridPoint d_U γ_U N k) * q k x| ≤ ε := by
  obtain ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, hmain⟩ :=
    exists_relu_lipschitz_grid_approx_small_eps hγ_U hL_U
  refine ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, ?_⟩
  intro d_U hd_U ε hε hε_half N
  obtain ⟨L, K, κ, q, hL, hK, hκ, hclass, hqbdd, hqsum, happr⟩ := hmain hd_U hε hε_half
  refine ⟨L, K, κ, q, hL, hK, hκ, hclass, hqbdd, hqsum, fun {β_U U} hU u hu ↦ ?_⟩
  have hpt : ∀ x ∈ hypercube d_U γ_U,
      |u x - ∑ k, u (uniformGridPoint d_U γ_U N k) * q k x| ≤ ε :=
    happr u ((isLipschitzBoundedSet_iff.mp hU).1 u hu)
  exact ⟨supCubeDist_le hγ_U.le hpt, hpt⟩

/-- **Disproof of the dimension-independent `p = O(1)` width claim in Theorem 2.7**
(`\label{thm:back:functionApproximation}`, L522–541): on the canonical nonempty Assumption `S.4`
function class `U(d_U, γ_U, L_U, β_U)` (`d_U ≥ 2`, `γ_U, β_U, L_U > 0`), for every grid constant
`C_grid > 0` and every hidden width `p < d_U`, there exists `ε ∈ (0, 1 / 2]` such that no family of
width-`p` ReLU networks (of any depth `L`, sparsity `K`, parameter bound `κ`, or output bound `R`)
uniformly `ε`-approximates all `u ∈ U` via grid evaluations `∑ k, u (c_k) * q k x`. -/
theorem thm_functionApproximation_width_counterexample {d_U p : ℕ} (hd_U : 2 ≤ d_U) (hp : p < d_U)
    {γ_U β_U L_U C_grid : ℝ} (hγ_U : 0 < γ_U) (hβ_U : 0 < β_U) (hL_U : 0 < L_U)
    (hCg : 0 < C_grid) :
    let U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ) :=
      {u | (∀ x ∈ hypercube d_U γ_U, ∀ y ∈ hypercube d_U γ_U, |u x - u y| ≤ L_U * ‖x - y‖) ∧
        ∀ x ∈ hypercube d_U γ_U, |u x| ≤ β_U}
    IsLipschitzBoundedSet d_U γ_U L_U β_U U ∧ U.Nonempty ∧
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      let N := max 1 ⌈C_grid * Real.sqrt d_U / ε⌉₊
      ∀ (L K : ℕ) (κ R : ℝ) (q : Fin (N ^ d_U) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
        InReluClass (hypercube d_U γ_U) L p K κ R q →
        ¬ ∀ u ∈ U, ∀ x ∈ hypercube d_U γ_U,
          |u x - ∑ k : Fin (N ^ d_U), u (uniformGridPoint d_U γ_U N k) * q k x| ≤ ε := by
  intro U
  refine ⟨isLipschitzBoundedSet_iff.mpr ⟨fun _ h ↦ h.1, fun _ h ↦ h.2⟩,
    ⟨fun _ ↦ 0, fun _ _ _ _ ↦ by simpa using mul_nonneg hL_U.le (norm_nonneg _),
      fun _ _ ↦ by simpa using hβ_U.le⟩, ?_⟩
  obtain ⟨ε, hε, hε_half, hno⟩ :=
    not_exists_relu_lipschitz_grid_approx_width_lt hd_U hp hγ_U hL_U hβ_U hCg
  exact ⟨ε, hε, hε_half, fun L K κ R q hq hall ↦
    hno L K κ R q hq fun u hlip hbdd ↦ hall u ⟨hlip, hbdd⟩⟩

/-! ### Section 2: Sampling, Smooth Partition of Unity, and Discrete-to-Continuum Lifting -/

/-- Continuum-to-discrete sampling map `P_{𝒞_U}(u) = (u(c_1), ..., u(c_{n_c}))^⊤` evaluating a
scalar function on `ℝ^d` at a finite family of sensor centers. -/
noncomputable def sampleAtCenters {d n_c : ℕ}
    (c : Fin n_c → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    EuclideanSpace ℝ (Fin n_c) :=
  WithLp.toLp 2 (fun m ↦ u (c m))

lemma sampleAtCenters_def {d n_c : ℕ}
    (c : Fin n_c → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) :
    sampleAtCenters c u = WithLp.toLp 2 (fun m ↦ u (c m)) := by rfl

@[simp, grind =]
lemma sampleAtCenters_apply {d n_c : ℕ}
    (c : Fin n_c → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d) → ℝ) (m : Fin n_c) :
    sampleAtCenters c u m = u (c m) := by rfl

/-- If `u ∈ BoundedCubeBall d γ β` and all centers `c m` lie in `hypercube d γ`, then
`sampleAtCenters c u` lies in `hypercube n_c β`. -/
theorem sampleAtCenters_mem_hypercube {d n_c : ℕ} {γ β : ℝ}
    {c : Fin n_c → EuclideanSpace ℝ (Fin d)} (hc : ∀ m, c m ∈ hypercube d γ)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ BoundedCubeBall d γ β) :
    sampleAtCenters c u ∈ hypercube n_c β := by
  rw [mem_hypercube_iff]
  intro m
  rw [sampleAtCenters_apply, Set.mem_Icc]
  exact abs_le.mp ((mem_boundedCubeBall_iff.mp hu).2 (c m) (hc m))

/-- Discrete-to-continuum lifting `I_{𝒞_U}[z](x) = ∑ m, z_m ω_m(x)` from `ℝ^{n_c}` to `ℝ^d → ℝ`
using partition-of-unity functions `ω`. -/
noncomputable def liftFromSamples {d n_c : ℕ}
    (ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ m : Fin n_c, z m * ω m x

lemma liftFromSamples_def {d n_c : ℕ}
    (ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d)) :
    liftFromSamples ω z x = ∑ m : Fin n_c, z m * ω m x := by rfl

@[simp, grind =]
lemma liftFromSamples_apply {d n_c : ℕ}
    (ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ))
    (z : EuclideanSpace ℝ (Fin n_c)) (x : EuclideanSpace ℝ (Fin d)) :
    liftFromSamples ω z x = ∑ m : Fin n_c, z m * ω m x := by rfl

/-- Smooth (`C^∞`) partition of unity on `hypercube d γ` subordinate to a finite open Euclidean
`δ`-ball cover `c : Fin n_c → EuclideanSpace ℝ (Fin d)`, constructed via `ContDiffBump`. -/
theorem exists_contDiffOn_partition_of_ball_cover {d : ℕ} {γ δ : ℝ}
    (hδ : 0 < δ) {n_c : ℕ}
    (c : Fin n_c → EuclideanSpace ℝ (Fin d))
    (hcover : ∀ x ∈ hypercube d γ, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) :
    ∃ ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ),
      (∀ m, ContDiffOn ℝ (⊤ : ℕ∞) (ω m) (hypercube d γ)) ∧
      (∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x ∧ ω m x ≤ 1) ∧
      (∀ x ∈ hypercube d γ, (∑ m : Fin n_c, ω m x) = 1) ∧
      (∀ m x, x ∉ Metric.ball (c m) δ → ω m x = 0) := by
  let φ : ∀ m : Fin n_c, ContDiffBump (c m) :=
    fun _ ↦ ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let denom : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑ j : Fin n_c, φ j x
  let ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ) := fun m x ↦ φ m x / denom x
  have hdenom_pos : ∀ x ∈ hypercube d γ, 0 < denom x := by
    intro x hx
    obtain ⟨m₀, hm₀⟩ := hcover x hx
    exact Finset.sum_pos' (fun j _ ↦ (φ j).nonneg) ⟨m₀, Finset.mem_univ m₀,
      (φ m₀).pos_of_mem_ball hm₀⟩
  have hdenom_diff : ContDiffOn ℝ (⊤ : ℕ∞) denom (hypercube d γ) :=
    ContDiffOn.sum fun j _ ↦ (φ j).contDiff.contDiffOn
  refine ⟨ω, fun m ↦ ?_, fun m x hx ↦ ?_, fun x hx ↦ ?_, fun m x hx ↦ ?_⟩
  · exact (φ m).contDiff.contDiffOn.div hdenom_diff fun x hx ↦ (hdenom_pos x hx).ne'
  · have hpos := hdenom_pos x hx
    refine ⟨div_nonneg (φ m).nonneg hpos.le, div_le_one_of_le₀ ?_ hpos.le⟩
    exact Finset.single_le_sum (fun j _ ↦ (φ j).nonneg) (Finset.mem_univ m)
  · simp only [ω, ← Finset.sum_div]
    exact div_self (hdenom_pos x hx).ne'
  · have hle : (φ m).rOut ≤ dist x (c m) := by
      rw [Metric.mem_ball, not_lt] at hx
      exact hx
    simp only [ω, (φ m).zero_of_le_dist hle, zero_div]

/-- For `z ∈ hypercube n_c β`, the lifted function `liftFromSamples ω z` belongs to
`BoundedCubeBall d γ β`. -/
theorem liftFromSamples_mem_boundedCubeBall {d n_c : ℕ} {γ β : ℝ}
    {ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hω_cont : ∀ m, ContinuousOn (ω m) (hypercube d γ))
    (hω_nonneg : ∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x)
    (hω_sum : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, ω m x) = 1)
    {z : EuclideanSpace ℝ (Fin n_c)} (hz : z ∈ hypercube n_c β) :
    liftFromSamples ω z ∈ BoundedCubeBall d γ β := by
  rw [mem_boundedCubeBall_iff]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have hc : ContinuousOn (liftFromSamples ω z) (hypercube d γ) := by
      have hsum : liftFromSamples ω z = fun x ↦ ∑ m ∈ Finset.univ, z m * ω m x := by
        ext x; exact liftFromSamples_apply ω z x
      rw [hsum]
      suffices hS : ∀ S : Finset (Fin n_c),
          ContinuousOn (fun x ↦ ∑ m ∈ S, z m * ω m x) (hypercube d γ) from hS Finset.univ
      intro S
      induction S using Finset.cons_induction with
      | empty => exact continuousOn_const
      | cons m s _ ih =>
          simpa only [Finset.sum_cons] using (continuousOn_const.fun_mul (hω_cont m)).fun_add ih
    exact hc.aestronglyMeasurable (isCompact_hypercube d γ).isClosed.measurableSet
  · rw [liftFromSamples_apply]
    calc |∑ m : Fin n_c, z m * ω m x|
        ≤ ∑ m : Fin n_c, |z m * ω m x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m : Fin n_c, |z m| * ω m x := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hω_nonneg m x hx)]
      _ ≤ ∑ m : Fin n_c, β * ω m x := by
          refine Finset.sum_le_sum fun m _ ↦ mul_le_mul_of_nonneg_right ?_ (hω_nonneg m x hx)
          exact abs_le.mpr (mem_hypercube_iff.mp hz m)
      _ = β * ∑ m : Fin n_c, ω m x := (Finset.mul_sum _ _ _).symm
      _ = β := by rw [hω_sum x hx, mul_one]

/-- Pointwise approximation error between `u ∈ U` and `liftFromSamples ω (sampleAtCenters c u)` on
`hypercube d γ`. -/
theorem abs_sub_liftFromSamples_sampleAtCenters_le {d n_c : ℕ} {γ δ L_U β_U : ℝ}
    (hL_U : 0 ≤ L_U) {c : Fin n_c → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ m, c m ∈ hypercube d γ)
    {ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hω_nonneg : ∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x)
    (hω_sum : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, ω m x) = 1)
    (hω_supp : ∀ m x, x ∉ Metric.ball (c m) δ → ω m x = 0)
    {U : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hU : IsLipschitzBoundedSet d γ L_U β_U U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ hypercube d γ) :
    |u x - liftFromSamples ω (sampleAtCenters c u) x| ≤ L_U * δ := by
  have hsplit : u x - liftFromSamples ω (sampleAtCenters c u) x =
      ∑ m : Fin n_c, (u x - u (c m)) * ω m x := by
    rw [liftFromSamples_apply]
    simp_rw [sampleAtCenters_apply, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hω_sum x hx, mul_one]
  rw [hsplit]
  calc |∑ m : Fin n_c, (u x - u (c m)) * ω m x|
      ≤ ∑ m : Fin n_c, |(u x - u (c m)) * ω m x| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ m : Fin n_c, |u x - u (c m)| * ω m x := by
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hω_nonneg m x hx)]
    _ ≤ ∑ m : Fin n_c, (L_U * δ) * ω m x := by
        refine Finset.sum_le_sum fun m _ ↦ ?_
        by_cases hm : x ∈ Metric.ball (c m) δ
        · refine mul_le_mul_of_nonneg_right ?_ (hω_nonneg m x hx)
          have hdist : ‖x - c m‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hm
          exact ((isLipschitzBoundedSet_iff.mp hU).1 u hu x hx (c m) (hc m)).trans
            (mul_le_mul_of_nonneg_left hdist.le hL_U)
        · rw [hω_supp m x hm, mul_zero, mul_zero]
    _ = (L_U * δ) * ∑ m : Fin n_c, ω m x := (Finset.mul_sum _ _ _).symm
    _ = L_U * δ := by rw [hω_sum x hx, mul_one]

/-- Uniform supremum approximation error between `u ∈ U` and
`liftFromSamples ω (sampleAtCenters c u)` on `hypercube d γ`. -/
theorem supCubeDist_liftFromSamples_sampleAtCenters_le {d n_c : ℕ} {γ δ L_U β_U : ℝ}
    (hγ : 0 ≤ γ) (hL_U : 0 ≤ L_U) {c : Fin n_c → EuclideanSpace ℝ (Fin d)}
    (hc : ∀ m, c m ∈ hypercube d γ)
    {ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hω_nonneg : ∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x)
    (hω_sum : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, ω m x) = 1)
    (hω_supp : ∀ m x, x ∉ Metric.ball (c m) δ → ω m x = 0)
    {U : Set (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hU : IsLipschitzBoundedSet d γ L_U β_U U)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : u ∈ U) :
    supCubeDist d γ u (liftFromSamples ω (sampleAtCenters c u)) ≤ L_U * δ :=
  supCubeDist_le hγ fun _ hx ↦
    abs_sub_liftFromSamples_sampleAtCenters_le hL_U hc hω_nonneg hω_sum hω_supp hU hu hx

/-- Non-expansiveness of the discrete-to-continuum lifting `z ↦ liftFromSamples ω z` from
Euclidean `ℓ^2` norm on `ℝ^{n_c}` to `supCubeDist d γ` on `hypercube d γ`. -/
theorem supCubeDist_liftFromSamples_le {d n_c : ℕ} {γ : ℝ} (hγ : 0 ≤ γ)
    {ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hω_bounds : ∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x ∧ ω m x ≤ 1)
    (hω_sum : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, ω m x) = 1)
    (z₁ z₂ : EuclideanSpace ℝ (Fin n_c)) :
    supCubeDist d γ (liftFromSamples ω z₁) (liftFromSamples ω z₂) ≤ ‖z₁ - z₂‖ := by
  refine supCubeDist_le hγ fun x hx ↦ ?_
  have hdiff : liftFromSamples ω z₁ x - liftFromSamples ω z₂ x =
      ∑ m : Fin n_c, (z₁ m - z₂ m) * ω m x := by
    simp only [liftFromSamples_apply, ← Finset.sum_sub_distrib, ← sub_mul]
  have hsum_abs : |∑ m : Fin n_c, (z₁ m - z₂ m) * ω m x| ≤
      ∑ m : Fin n_c, |z₁ m - z₂ m| * ω m x := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hω_bounds m x hx).1]
  have hcs : (∑ m : Fin n_c, |z₁ m - z₂ m| * ω m x) ^ 2 ≤
      (∑ m : Fin n_c, |z₁ m - z₂ m| ^ 2) * (∑ m : Fin n_c, (ω m x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun m ↦ |z₁ m - z₂ m|) (fun m ↦ ω m x)
  have hnorm_sq : ∑ m : Fin n_c, |z₁ m - z₂ m| ^ 2 = ‖z₁ - z₂‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PiLp.sub_apply, Real.norm_eq_abs]
  have hω_sq : ∑ m : Fin n_c, (ω m x) ^ 2 ≤ 1 := by
    calc ∑ m : Fin n_c, (ω m x) ^ 2
        ≤ ∑ m : Fin n_c, ω m x := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hb := hω_bounds m x hx
          nlinarith
      _ = 1 := hω_sum x hx
  have hsq_le : (∑ m : Fin n_c, |z₁ m - z₂ m| * ω m x) ^ 2 ≤ ‖z₁ - z₂‖ ^ 2 := by
    calc (∑ m : Fin n_c, |z₁ m - z₂ m| * ω m x) ^ 2
        ≤ (∑ m : Fin n_c, |z₁ m - z₂ m| ^ 2) * ∑ m : Fin n_c, (ω m x) ^ 2 := hcs
      _ = ‖z₁ - z₂‖ ^ 2 * ∑ m : Fin n_c, (ω m x) ^ 2 := by rw [hnorm_sq]
      _ ≤ ‖z₁ - z₂‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left hω_sq (sq_nonneg _)
      _ = ‖z₁ - z₂‖ ^ 2 := mul_one _
  rw [hdiff]
  exact hsum_abs.trans (le_of_sq_le_sq hsq_le (norm_nonneg _))

/-- Pullback Lipschitz bound: if `f` is `L_f`-Lipschitz on `BoundedCubeBall d γ β_U` with respect
to `supCubeDist d γ`, then `z ↦ f (liftFromSamples ω z)` is `L_f`-Lipschitz on `hypercube n_c β_U`
with respect to the Euclidean norm on `EuclideanSpace ℝ (Fin n_c)`. -/
theorem abs_pullback_functional_sub_le {d n_c : ℕ} {γ β_U L_f : ℝ}
    (hγ : 0 ≤ γ) (hL_f : 0 ≤ L_f)
    {ω : Fin n_c → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (hω_cont : ∀ m, ContinuousOn (ω m) (hypercube d γ))
    (hω_bounds : ∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x ∧ ω m x ≤ 1)
    (hω_sum : ∀ x ∈ hypercube d γ, (∑ m : Fin n_c, ω m x) = 1)
    {f : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ}
    (hf : ∀ u₁ ∈ BoundedCubeBall d γ β_U,
      ∀ u₂ ∈ BoundedCubeBall d γ β_U,
        |f u₁ - f u₂| ≤ L_f * supCubeDist d γ u₁ u₂)
    {z₁ z₂ : EuclideanSpace ℝ (Fin n_c)}
    (hz₁ : z₁ ∈ hypercube n_c β_U) (hz₂ : z₂ ∈ hypercube n_c β_U) :
    |f (liftFromSamples ω z₁) - f (liftFromSamples ω z₂)| ≤ L_f * ‖z₁ - z₂‖ := by
  have hω_nonneg : ∀ m, ∀ x ∈ hypercube d γ, 0 ≤ ω m x := fun m x hx ↦ (hω_bounds m x hx).1
  have hu₁ := liftFromSamples_mem_boundedCubeBall hω_cont hω_nonneg hω_sum hz₁
  have hu₂ := liftFromSamples_mem_boundedCubeBall hω_cont hω_nonneg hω_sum hz₂
  exact (hf _ hu₁ _ hu₂).trans
    (mul_le_mul_of_nonneg_left (supCubeDist_liftFromSamples_le hγ hω_bounds hω_sum z₁ z₂) hL_f)

/-! ### Section 3: Quantitative Functional Approximation Scaling Laws (Theorem 3.6) -/

private lemma exists_small_eps_grid_data {β_U L_f : ℝ} (hβ_U : 0 < β_U) (hL_f : 0 < L_f) :
    ∃ C_grid C_L C_K C_κ : ℝ,
      0 < C_grid ∧ 0 < C_L ∧ 0 < C_K ∧ 0 < C_κ ∧
      ∀ {n_c : ℕ}, 1 ≤ n_c → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let H := max 2 ⌈C_grid * Real.sqrt n_c / ε⌉₊
        ∃ (L K : ℕ) (κ : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ)),
          (L : ℝ) ≤ C_L * ((n_c : ℝ) ^ 2 * Real.log n_c +
            (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
          (K : ℝ) ≤ C_K * ((n_c : ℝ) ^ 2 * Real.log n_c +
            (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
          κ ≤ C_κ * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) ∧
          InReluClass (hypercube n_c β_U) L (2 * n_c) K κ 1 b ∧
          (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
          (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧
          ∀ g : EuclideanSpace ℝ (Fin n_c) → ℝ,
            (∀ z₁ ∈ hypercube n_c β_U, ∀ z₂ ∈ hypercube n_c β_U, |g z₁ - g z₂| ≤ L_f * ‖z₁ - z₂‖) →
            ∀ z ∈ hypercube n_c β_U,
              |g z - ∑ k : Fin (H ^ n_c), g (uniformGridPoint n_c β_U H k) * b k z| ≤ ε / 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨6 * β_U * L_f, 6 / Real.log 2, 22 / Real.log 2,
    (6 * β_U * L_f + 2) * max 1 (1 / (2 * β_U)),
    by positivity, div_pos (by norm_num) hlog2, div_pos (by norm_num) hlog2,
    by positivity, ?_⟩
  intro n_c hn_c ε hε hε_half H
  set C_g := 6 * β_U * L_f
  set S := (n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)
  have hn1 : (1 : ℝ) ≤ (n_c : ℝ) := by exact_mod_cast hn_c
  have hlog_n : 0 ≤ Real.log n_c := Real.log_nonneg hn1
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith
  have hlog_inv : Real.log 2 ≤ Real.log (ε⁻¹) := Real.log_le_log (by norm_num) hinv2
  have hn2_log2 : (n_c : ℝ) ^ 2 * Real.log 2 ≤ S := by
    dsimp only [S]
    have h1 : 0 ≤ (n_c : ℝ) ^ 2 * Real.log n_c := by positivity
    have h2 : (n_c : ℝ) ^ 2 * Real.log 2 ≤ (n_c : ℝ) ^ 2 * Real.log (ε⁻¹) :=
      mul_le_mul_of_nonneg_left hlog_inv (sq_nonneg _)
    linarith
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (sq_nonneg _) hlog2.le) hn2_log2
  have h1_le_S : 1 ≤ S / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    calc 1 * Real.log 2 ≤ (n_c : ℝ) ^ 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hlog2.le
      _ ≤ S := hn2_log2
  have h5_nonneg : 0 ≤ 5 / Real.log 2 := div_nonneg (by norm_num) hlog2.le
  have h16_nonneg : 0 ≤ 16 / Real.log 2 := div_nonneg (by norm_num) hlog2.le
  let L := ⌈(5 / Real.log 2) * S⌉₊
  have hL_ge : 2 * n_c + 3 ≤ L := by
    have hcast : ((2 * n_c + 3 : ℕ) : ℝ) ≤ (L : ℝ) := by
      calc ((2 * n_c + 3 : ℕ) : ℝ) = 2 * (n_c : ℝ) + 3 := by push_cast; ring
        _ ≤ 5 * (n_c : ℝ) ^ 2 := by nlinarith
        _ = (5 / Real.log 2) * ((n_c : ℝ) ^ 2 * Real.log 2) := by
            field_simp [hlog2.ne']
        _ ≤ (5 / Real.log 2) * S := mul_le_mul_of_nonneg_left hn2_log2 h5_nonneg
        _ ≤ (L : ℝ) := Nat.le_ceil _
    exact_mod_cast hcast
  have hL_le : (L : ℝ) ≤ (6 / Real.log 2) * S := by
    have hlt := (Nat.ceil_lt_add_one (mul_nonneg h5_nonneg hS0)).le
    calc (L : ℝ) ≤ (5 / Real.log 2) * S + 1 := hlt
      _ ≤ (5 / Real.log 2) * S + S / Real.log 2 := by linarith
      _ = (6 / Real.log 2) * S := by ring
  let K := 16 * n_c ^ 2 + L
  have hK_le : (K : ℝ) ≤ (22 / Real.log 2) * S := by
    have hn2_le : 16 * (n_c : ℝ) ^ 2 ≤ (16 / Real.log 2) * S := by
      calc 16 * (n_c : ℝ) ^ 2
          = (16 / Real.log 2) * ((n_c : ℝ) ^ 2 * Real.log 2) := by
            field_simp [hlog2.ne']
        _ ≤ (16 / Real.log 2) * S := mul_le_mul_of_nonneg_left hn2_log2 h16_nonneg
    calc (K : ℝ) = 16 * (n_c : ℝ) ^ 2 + (L : ℝ) := by push_cast [K]; ring
      _ ≤ (16 / Real.log 2) * S + (6 / Real.log 2) * S := add_le_add hn2_le hL_le
      _ = (22 / Real.log 2) * S := by ring
  have hgrid_eq : 3 * β_U * L_f * Real.sqrt n_c / (ε / 2) = C_g * Real.sqrt n_c / ε := by
    dsimp only [C_g]; ring
  let H' := max 2 ⌈3 * β_U * L_f * Real.sqrt n_c / (ε / 2)⌉₊
  have hHH' : H = H' := by dsimp only [H, H', C_g]; rw [hgrid_eq]
  obtain ⟨b', hclass, hbbdd, hbsum, happr⟩ :=
    exists_relu_lipschitz_grid_approx hn_c hβ_U hL_f (half_pos hε) L hL_ge
  let κ := max (1 : ℝ) (max ((H' : ℝ) - 1) ((H' : ℝ) / (2 * β_U)))
  have hκ_le : κ ≤ (C_g + 2) * max 1 (1 / (2 * β_U)) *
      (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) := by
    have hH_ge1 : (1 : ℝ) ≤ (H' : ℝ) := by
      have : 1 ≤ H' := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
      exact_mod_cast this
    have hκ_H : κ ≤ (H' : ℝ) * max 1 (1 / (2 * β_U)) := by
      dsimp only [κ]
      rw [max_le_iff, max_le_iff]
      refine ⟨?_, ?_, ?_⟩
      · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ (H' : ℝ) * max 1 (1 / (2 * β_U)) :=
            mul_le_mul hH_ge1 (le_max_left _ _) zero_le_one (by linarith)
      · calc (H' : ℝ) - 1 ≤ (H' : ℝ) * 1 := by linarith
          _ ≤ (H' : ℝ) * max 1 (1 / (2 * β_U)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      · calc (H' : ℝ) / (2 * β_U) = (H' : ℝ) * (1 / (2 * β_U)) := by ring
          _ ≤ (H' : ℝ) * max 1 (1 / (2 * β_U)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have hn_pow_ge1 : 1 ≤ (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) :=
      Real.one_le_rpow hn1 (by positivity)
    have hn_sqrt_le : Real.sqrt n_c ≤ (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    have heps_rpow : ε ^ (-(n_c : ℝ) - 1) = (ε⁻¹) ^ ((n_c : ℝ) + 1) := by
      rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      congr 1; ring
    have heps_ge1 : 1 ≤ ε ^ (-(n_c : ℝ) - 1) := by
      rw [heps_rpow]
      exact Real.one_le_rpow (by linarith) (by positivity)
    have heps_inv_le : ε⁻¹ ≤ ε ^ (-(n_c : ℝ) - 1) := by
      rw [heps_rpow]
      calc ε⁻¹ = (ε⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (ε⁻¹) ^ ((n_c : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hprod_ge1 : 1 ≤ (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) :=
      one_le_mul_of_one_le_of_one_le hn_pow_ge1 heps_ge1
    have hCg0 : 0 ≤ C_g := by dsimp [C_g]; positivity
    have hH_upper : (H' : ℝ) ≤ (C_g + 2) *
        ((n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1)) := by
      have hceil_lt :=
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ C_g * Real.sqrt n_c / ε)).le
      have hmax : (H' : ℝ) ≤ max (2 : ℝ) (C_g * (Real.sqrt n_c * ε⁻¹) + 1) := by
        have hH_cast : (H' : ℝ) = max (2 : ℝ) (⌈C_g * Real.sqrt n_c / ε⌉₊ : ℝ) := by
          dsimp only [H']; rw [hgrid_eq, Nat.cast_max]; norm_num
        rw [hH_cast]
        refine max_le_max le_rfl ?_
        calc (⌈C_g * Real.sqrt n_c / ε⌉₊ : ℝ)
            ≤ C_g * Real.sqrt n_c / ε + 1 := hceil_lt
          _ = C_g * (Real.sqrt n_c * ε⁻¹) + 1 := by ring
      refine le_trans hmax (max_le ?_ ?_)
      · nlinarith
      · have hmul : Real.sqrt n_c * ε⁻¹ ≤
            (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) :=
          mul_le_mul hn_sqrt_le heps_inv_le (inv_nonneg.mpr hε.le) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hmul hCg0]
    calc κ ≤ (H' : ℝ) * max 1 (1 / (2 * β_U)) := hκ_H
      _ ≤ (C_g + 2) * ((n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1)) *
            max 1 (1 / (2 * β_U)) :=
          mul_le_mul_of_nonneg_right hH_upper (le_trans zero_le_one (le_max_left _ _))
      _ = (C_g + 2) * max 1 (1 / (2 * β_U)) *
            (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) := by ring
  let eFin : Fin (H ^ n_c) ≃ Fin (H' ^ n_c) := Fin.castOrderIso (congrArg (· ^ n_c) hHH')
  let b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ) := fun k ↦ b' (eFin k)
  refine ⟨L, K, κ, b, hL_le, hK_le, hκ_le, ?_, fun k z ↦ hbbdd (eFin k) z,
    fun z hz ↦ (Equiv.sum_comp eFin fun k' ↦ b' k' z).trans (hbsum z hz), ?_⟩
  · rw [inReluClass_iff] at hclass ⊢; exact fun k ↦ hclass (eFin k)
  · intro g hlip z hz
    have hsum_eq :
        (∑ k : Fin (H ^ n_c), g (uniformGridPoint n_c β_U H k) * b k z) =
        (∑ k : Fin (H' ^ n_c), g (uniformGridPoint n_c β_U H' k) * b' k z) := by
      have haux : ∀ (M : ℕ) (hM : H' = M) (e : Fin (M ^ n_c) ≃ Fin (H' ^ n_c)),
          (∀ k, (e k : ℕ) = (k : ℕ)) →
          (∑ k : Fin (M ^ n_c), g (uniformGridPoint n_c β_U M k) * b' (e k) z) =
          (∑ k : Fin (H' ^ n_c), g (uniformGridPoint n_c β_U H' k) * b' k z) := by
        intro M hM e he; subst hM
        have he_id : e = Equiv.refl _ := Equiv.ext fun k ↦ Fin.ext (he k)
        simp [he_id]
      exact haux H hHH'.symm eFin fun _ ↦ rfl
    rw [hsum_eq]; exact happr g hlip z hz

private lemma combine_lift_nn_approx {d_U n_c : ℕ} (H : ℕ) {γ_U β_U L_U L_f ε δ : ℝ}
    (hγ_U : 0 < γ_U) (hβ_U : 0 < β_U) (hL_U : 0 < L_U) (hL_f : 0 < L_f)
    (hδ_eq : L_f * (L_U * δ) = ε / 2)
    {c : Fin n_c → EuclideanSpace ℝ (Fin d_U)} (hc_mem : ∀ m, c m ∈ hypercube d_U γ_U)
    {ω : Fin n_c → (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hω_cont : ∀ m, ContinuousOn (ω m) (hypercube d_U γ_U))
    (hω_bounds : ∀ m, ∀ x ∈ hypercube d_U γ_U, 0 ≤ ω m x ∧ ω m x ≤ 1)
    (hω_sum : ∀ x ∈ hypercube d_U γ_U, (∑ m : Fin n_c, ω m x) = 1)
    (hω_supp : ∀ m x, x ∉ Metric.ball (c m) δ → ω m x = 0)
    {b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ)}
    (happr : ∀ g : EuclideanSpace ℝ (Fin n_c) → ℝ,
      (∀ z₁ ∈ hypercube n_c β_U, ∀ z₂ ∈ hypercube n_c β_U, |g z₁ - g z₂| ≤ L_f * ‖z₁ - z₂‖) →
      ∀ z ∈ hypercube n_c β_U,
        |g z - ∑ k : Fin (H ^ n_c), g (uniformGridPoint n_c β_U H k) * b k z| ≤ ε / 2) :
    (∀ k : Fin (H ^ n_c),
      liftFromSamples ω (uniformGridPoint n_c β_U H k) ∈ BoundedCubeBall d_U γ_U β_U) ∧
    ∀ {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)},
      IsLipschitzBoundedSet d_U γ_U L_U β_U U →
      ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ,
        (∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U, ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
          |f u₁ - f u₂| ≤ L_f * supCubeDist d_U γ_U u₁ u₂) →
        ∀ u ∈ U,
          |f u - ∑ k : Fin (H ^ n_c),
            f (liftFromSamples ω (uniformGridPoint n_c β_U H k)) * b k (sampleAtCenters c u)| ≤
            ε := by
  have hω_nonneg : ∀ m, ∀ x ∈ hypercube d_U γ_U, 0 ≤ ω m x := fun m x hx ↦ (hω_bounds m x hx).1
  refine ⟨fun k ↦ liftFromSamples_mem_boundedCubeBall hω_cont hω_nonneg hω_sum
    (uniformGridPoint_mem_hypercube hβ_U.le k), fun {U} hU f hf u hu ↦ ?_⟩
  have hu_ball : u ∈ BoundedCubeBall d_U γ_U β_U :=
    subset_boundedCubeBall_of_isLipschitzBoundedSet hL_U.le hU hu
  have hlift_ball : liftFromSamples ω (sampleAtCenters c u) ∈ BoundedCubeBall d_U γ_U β_U :=
    liftFromSamples_mem_boundedCubeBall hω_cont hω_nonneg hω_sum
      (sampleAtCenters_mem_hypercube hc_mem hu_ball)
  have hdisc : |f u - f (liftFromSamples ω (sampleAtCenters c u))| ≤ ε / 2 := by
    have hsup := supCubeDist_liftFromSamples_sampleAtCenters_le hγ_U.le hL_U.le hc_mem
      hω_nonneg hω_sum hω_supp hU hu
    calc |f u - f (liftFromSamples ω (sampleAtCenters c u))|
        ≤ L_f * supCubeDist d_U γ_U u (liftFromSamples ω (sampleAtCenters c u)) :=
          hf u hu_ball _ hlift_ball
      _ ≤ L_f * (L_U * δ) := mul_le_mul_of_nonneg_left hsup hL_f.le
      _ = ε / 2 := hδ_eq
  have hnn : |f (liftFromSamples ω (sampleAtCenters c u)) -
      ∑ k : Fin (H ^ n_c),
        f (liftFromSamples ω (uniformGridPoint n_c β_U H k)) * b k (sampleAtCenters c u)| ≤
      ε / 2 := by
    have hlip : ∀ z₁ ∈ hypercube n_c β_U, ∀ z₂ ∈ hypercube n_c β_U,
        |f (liftFromSamples ω z₁) - f (liftFromSamples ω z₂)| ≤ L_f * ‖z₁ - z₂‖ :=
      fun z₁ hz₁ z₂ hz₂ ↦
        abs_pullback_functional_sub_le hγ_U.le hL_f.le hω_cont hω_bounds hω_sum hf hz₁ hz₂
    exact happr (fun z ↦ f (liftFromSamples ω z)) hlip (sampleAtCenters c u)
      (sampleAtCenters_mem_hypercube hc_mem hu_ball)
  have htri := abs_sub_le (f u) (f (liftFromSamples ω (sampleAtCenters c u)))
    (∑ k : Fin (H ^ n_c),
      f (liftFromSamples ω (uniformGridPoint n_c β_U H k)) * b k (sampleAtCenters c u))
  linarith

/-- Uniform `(β_U, L_f)`-dependent functional approximation scaling theorem (`Theorem 3.6` with
explicit `(β_U, L_f)`-only dependence of `C_grid, C_L, C_K, C_κ` and `f`-independent basis
networks `b` and witness functions `u_k`). -/
theorem exists_functional_scaling_approx {β_U L_f : ℝ}
    (hβ_U : 0 < β_U) (hL_f : 0 < L_f) :
    ∃ C_grid C_L C_K C_κ : ℝ,
      0 < C_grid ∧ 0 < C_L ∧ 0 < C_K ∧ 0 < C_κ ∧
      ∀ {d_U : ℕ} {γ_U L_U : ℝ}, 0 < γ_U → 0 < L_U →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          let δ := (1 / (2 * L_f * L_U)) * ε
          ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)),
            (∀ m, c m ∈ hypercube d_U γ_U) →
            (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
            let H := max 2 ⌈C_grid * Real.sqrt n_c / ε⌉₊
            ∃ (L K : ℕ) (κ : ℝ) (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
              (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
              (L : ℝ) ≤ C_L * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              (K : ℝ) ≤ C_K * ((n_c : ℝ) ^ 2 * Real.log n_c + (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
              κ ≤ C_κ * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) ∧
              InReluClass (hypercube n_c β_U) L (2 * n_c) K κ 1 b ∧
              (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
              (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧
              (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
              ∀ {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)},
                IsLipschitzBoundedSet d_U γ_U L_U β_U U →
                ∀ f : (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ,
                  (∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U,
                    ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
                      |f u₁ - f u₂| ≤ L_f * supCubeDist d_U γ_U u₁ u₂) →
                  ∀ u ∈ U,
                    |f u - ∑ k : Fin (H ^ n_c), f (u_k k) * b k (sampleAtCenters c u)| ≤ ε := by
  obtain ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, hgrid⟩ :=
    exists_small_eps_grid_data hβ_U hL_f
  refine ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, ?_⟩
  intro d_U γ_U L_U hγ_U hL_U ε hε hε_half δ n_c c hc_mem hc_cov H
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hn_c : 1 ≤ n_c := by
    obtain ⟨x₀, hx₀⟩ := nonempty_hypercube d_U hγ_U.le
    obtain ⟨m₀, _⟩ := hc_cov x₀ hx₀
    exact Fin.pos m₀
  obtain ⟨ω, hω_diff, hω_bounds, hω_sum, hω_supp⟩ :=
    exists_contDiffOn_partition_of_ball_cover hδ c hc_cov
  obtain ⟨L, K, κ, b, hL, hK, hκ, hclass, hbbdd, hbsum, happr⟩ := hgrid hn_c hε hε_half
  have hcomb := combine_lift_nn_approx H hγ_U hβ_U hL_U hL_f
    (by dsimp only [δ]; field_simp [hL_f.ne', hL_U.ne'])
    hc_mem (fun m ↦ (hω_diff m).continuousOn) hω_bounds hω_sum hω_supp happr
  exact ⟨L, K, κ, b, fun k ↦ liftFromSamples ω (uniformGridPoint n_c β_U H k),
    hL, hK, hκ, hclass, hbbdd, hbsum, hcomb.1, hcomb.2⟩

/-! ### Section 4: Uniform Functional Approximation over Indexed Families (Remark 3.7) -/

/-- Uniform functional approximation across an arbitrary (possibly uncountable) indexed family
`{f^{(j)}}_{j ∈ J}` with distinct domains `U^{(j)}` (`Remark 3.7`, Case I). -/
theorem exists_uniform_functional_approx_distinct {J : Type*} {d_U : ℕ}
    {γ_U β_U L_U L_f : J → ℝ}
    (hγ_U : ∀ j, 0 < γ_U j) (hβ_U : ∀ j, 0 < β_U j)
    (hL_U : ∀ j, 0 < L_U j) (hL_f : ∀ j, 0 < L_f j)
    {U : J → Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : ∀ j, IsLipschitzBoundedSet d_U (γ_U j) (L_U j) (β_U j) (U j))
    {f : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ}
    (hf : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U (γ_U j) (β_U j),
      ∀ u₂ ∈ BoundedCubeBall d_U (γ_U j) (β_U j),
        |f j u₁ - f j u₂| ≤ L_f j * supCubeDist d_U (γ_U j) u₁ u₂) :
    ∃ C_grid C_δ C_L C_K C_κ : J → ℝ,
      (∀ j, 0 < C_grid j ∧ 0 < C_δ j ∧ 0 < C_L j ∧ 0 < C_K j ∧ 0 < C_κ j ∧
        C_δ j = 1 / (2 * L_f j * L_U j)) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let δ : J → ℝ := fun j ↦ C_δ j * ε
        ∀ {n_c : J → ℕ} (c : ∀ j, Fin (n_c j) → EuclideanSpace ℝ (Fin d_U)),
          (∀ j m, c j m ∈ hypercube d_U (γ_U j)) →
          (∀ j, ∀ x ∈ hypercube d_U (γ_U j), ∃ m : Fin (n_c j), x ∈ Metric.ball (c j m) (δ j)) →
          let H : J → ℕ := fun j ↦ max 2 ⌈C_grid j * Real.sqrt (n_c j) / ε⌉₊
          ∃ (L K : J → ℕ) (κ : J → ℝ)
            (b : ∀ j, Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin (n_c j)) → ℝ))
            (u_k : ∀ j, Fin (H j ^ n_c j) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (∀ j, (L j : ℝ) ≤ C_L j * ((n_c j : ℝ) ^ 2 * Real.log (n_c j) +
              (n_c j : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧
            (∀ j, (K j : ℝ) ≤ C_K j * ((n_c j : ℝ) ^ 2 * Real.log (n_c j) +
              (n_c j : ℝ) ^ 2 * Real.log (ε⁻¹))) ∧
            (∀ j, κ j ≤ C_κ j * (n_c j : ℝ) ^ ((n_c j : ℝ) / 2 + 1) *
              ε ^ (-(n_c j : ℝ) - 1)) ∧
            (∀ j, InReluClass (hypercube (n_c j) (β_U j)) (L j) (2 * n_c j) (K j) (κ j) 1
              (b j)) ∧
            (∀ j k z, 0 ≤ b j k z ∧ b j k z ≤ 1) ∧
            (∀ j, ∀ z ∈ hypercube (n_c j) (β_U j),
              (∑ k : Fin (H j ^ n_c j), b j k z) = 1) ∧
            (∀ j k, u_k j k ∈ BoundedCubeBall d_U (γ_U j) (β_U j)) ∧
            (∀ j, ∀ u ∈ U j,
              |f j u - ∑ k : Fin (H j ^ n_c j),
                f j (u_k j k) * b j k (sampleAtCenters (c j) u)| ≤ ε) ∧
            sSup (Set.range fun p : (j : J) × U j ↦
              |f p.1 p.2 - ∑ k : Fin (H p.1 ^ n_c p.1),
                f p.1 (u_k p.1 k) * b p.1 k (sampleAtCenters (c p.1) p.2)|) ≤ ε := by
  classical
  have hsingle := fun j : J ↦
    exists_functional_scaling_approx (hβ_U j) (hL_f j)
  choose C_grid C_L C_K C_κ hCg hCL hCK hCκ hmain using hsingle
  refine ⟨C_grid, fun j ↦ 1 / (2 * L_f j * L_U j), C_L, C_K, C_κ,
    fun j ↦ ⟨hCg j, div_pos one_pos (mul_pos (mul_pos two_pos (hL_f j)) (hL_U j)),
      hCL j, hCK j, hCκ j, rfl⟩, ?_⟩
  intro ε hε hε_half δ n_c c hc_mem hc_cov H
  have hper := fun j : J ↦
    hmain j (hγ_U j) (hL_U j) hε hε_half (c j) (hc_mem j) (hc_cov j)
  choose L K κ b u_k hL hK hκ hclass hbbdd hbsum huk happr using hper
  refine ⟨L, K, κ, b, u_k, hL, hK, hκ, hclass, hbbdd, hbsum, huk,
    fun j ↦ happr j (hU j) (f j) (hf j), Real.sSup_le ?_ hε.le⟩
  rintro _ ⟨⟨j, u⟩, rfl⟩
  exact happr j (hU j) (f j) (hf j) u.1 u.2

/-- Uniform functional approximation across an arbitrary (possibly uncountable) indexed family
`{f^{(j)}}_{j ∈ J}` sharing a common domain `U` with uniform Lipschitz bound `L_sup > 0`
(`Remark 3.7`, Case II), producing `j`-independent networks `b_k` and witness functions `u_k`. -/
theorem exists_uniform_functional_approx_same_domain {J : Type*} {d_U : ℕ}
    {γ_U β_U L_U L_sup : ℝ} (hγ_U : 0 < γ_U) (hβ_U : 0 < β_U)
    (hL_U : 0 < L_U) (hL_sup : 0 < L_sup)
    {U : Set (EuclideanSpace ℝ (Fin d_U) → ℝ)}
    (hU : IsLipschitzBoundedSet d_U γ_U L_U β_U U)
    {L_f : J → ℝ} (hL_bdd : ∀ j, L_f j ≤ L_sup)
    {f : J → (EuclideanSpace ℝ (Fin d_U) → ℝ) → ℝ}
    (hf : ∀ j, ∀ u₁ ∈ BoundedCubeBall d_U γ_U β_U,
      ∀ u₂ ∈ BoundedCubeBall d_U γ_U β_U,
        |f j u₁ - f j u₂| ≤ L_f j * supCubeDist d_U γ_U u₁ u₂) :
    ∃ C_grid C_δ C_L C_K C_κ : ℝ,
      0 < C_grid ∧ 0 < C_δ ∧ 0 < C_L ∧ 0 < C_K ∧ 0 < C_κ ∧
      C_δ = 1 / (2 * L_sup * L_U) ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let δ := C_δ * ε
        ∀ {n_c : ℕ} (c : Fin n_c → EuclideanSpace ℝ (Fin d_U)),
          (∀ m, c m ∈ hypercube d_U γ_U) →
          (∀ x ∈ hypercube d_U γ_U, ∃ m : Fin n_c, x ∈ Metric.ball (c m) δ) →
          let H := max 2 ⌈C_grid * Real.sqrt n_c / ε⌉₊
          ∃ (L K : ℕ) (κ : ℝ)
            (b : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin n_c) → ℝ))
            (u_k : Fin (H ^ n_c) → (EuclideanSpace ℝ (Fin d_U) → ℝ)),
            (L : ℝ) ≤ C_L * ((n_c : ℝ) ^ 2 * Real.log n_c +
              (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            (K : ℝ) ≤ C_K * ((n_c : ℝ) ^ 2 * Real.log n_c +
              (n_c : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
            κ ≤ C_κ * (n_c : ℝ) ^ ((n_c : ℝ) / 2 + 1) * ε ^ (-(n_c : ℝ) - 1) ∧
            InReluClass (hypercube n_c β_U) L (2 * n_c) K κ 1 b ∧
            (∀ k z, 0 ≤ b k z ∧ b k z ≤ 1) ∧
            (∀ z ∈ hypercube n_c β_U, (∑ k : Fin (H ^ n_c), b k z) = 1) ∧
            (∀ k, u_k k ∈ BoundedCubeBall d_U γ_U β_U) ∧
            (∀ j : J, ∀ u ∈ U,
              |f j u - ∑ k : Fin (H ^ n_c),
                f j (u_k k) * b k (sampleAtCenters c u)| ≤ ε) ∧
            sSup (Set.range fun p : J × U ↦
              |f p.1 p.2 - ∑ k : Fin (H ^ n_c),
                f p.1 (u_k k) * b k (sampleAtCenters c p.2)|) ≤ ε := by
  obtain ⟨C_grid, C_L, C_K, C_κ, hCg, hCL, hCK, hCκ, hmain⟩ :=
    exists_functional_scaling_approx hβ_U hL_sup
  refine ⟨C_grid, 1 / (2 * L_sup * L_U), C_L, C_K, C_κ, hCg, by positivity,
    hCL, hCK, hCκ, rfl, ?_⟩
  intro ε hε hε_half δ n_c c hc_mem hc_cov H
  obtain ⟨L, K, κ, b, u_k, hL, hK, hκ, hclass, hbbdd, hbsum, huk, happr⟩ :=
    hmain hγ_U hL_U hε hε_half c hc_mem hc_cov
  have hbound : ∀ j : J, ∀ u ∈ U,
      |f j u - ∑ k : Fin (H ^ n_c), f j (u_k k) * b k (sampleAtCenters c u)| ≤ ε := by
    intro j u hu
    refine happr hU (f j) (fun u₁ hu₁ u₂ hu₂ ↦ ?_) u hu
    exact (hf j u₁ hu₁ u₂ hu₂).trans
      (mul_le_mul_of_nonneg_right (hL_bdd j) (supCubeDist_nonneg u₁ u₂))
  refine ⟨L, K, κ, b, u_k, hL, hK, hκ, hclass, hbbdd, hbsum, huk, hbound, Real.sSup_le ?_ hε.le⟩
  rintro _ ⟨⟨j, u⟩, rfl⟩
  exact hbound j u.1 u.2

end Papers.arxiv_2510_25379
