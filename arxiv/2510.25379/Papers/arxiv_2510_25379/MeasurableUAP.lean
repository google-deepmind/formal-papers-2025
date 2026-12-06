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

public import Papers.arxiv_2510_25379.ContinuousUAP
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Regular

import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import TauCeti.MeasureTheory.Function.Lusin

/-!
# Measurable `L^2` Universal Approximation and Orthonormal Reformulation

Formalizes Lemma 4.2 (`\label{lem:orthogonal}`, both the linear-independent exact matrix
reformulation and the unconditional reduced-cardinality `a.e.` reformulation, together with
counterexamples showing the fixed-cardinality `N * M` and invertible-matrix claims in the
unconditional statement fail without linear independence) and Theorem 3.5
(`\label{thm:mainResult:universalApproximationII}`, `L^2` universal approximation for measurable
operator families via `MONet`, `ScalarClippedMONet`, and `ShallowMNO`) from Adrien Weihs,
Jingmin Sun, Zecheng Zhang, and Hayden Schaeffer, *"A Deep Learning Framework for Multi-Operator
Learning: Architectures and Approximation Theory"* (`arXiv:2510.25379v1`), under standard Lean
axioms.

## Main declarations

- **Section 1 (`L^2` membership and embeddings)**:
  `IsContOrBoundedActivation.memLp_comp_continuous`, `memLp_trunkLinearComb`,
  `memLp_branchLinearComb`, `MONet.memLp_trunkEval`, `MONet.trunkLp`,
  `MONet.memLp_branchEval`, `MONet.flatBranchLp`, `MONet.measurable_eval`, `MONet.memLp_eval`.
- **Section 2 (Lemma 4.2 and counterexamples)**:
  `monet_orthonormal_reformulation_of_linearIndependent`, `monet_orthonormal_reformulation`,
  `lem_orthogonal_counterexample`, `lem_orthogonal_identical_neurons_not_invertible`.
- **Section 3 (Theorem 3.5)**:
  `exists_monet_l2_approx`, `exists_scalarClippedMONet_l2_approx`, `exists_shallowMNO_l2_approx`.

## Source correspondence (`arXiv:2510.25379v1`)

From `A_Deep_Learning_Framework_for_Multi-Operator_Learning.tex`:
- Lemma 4.2 `\label{lem:orthogonal}` (L1581–1676):
  `monet_orthonormal_reformulation_of_linearIndependent`, `monet_orthonormal_reformulation`,
  `lem_orthogonal_counterexample`, `lem_orthogonal_identical_neurons_not_invertible`.
- Theorem 3.5 `\label{thm:mainResult:universalApproximationII}` (L710–718, L1681–1793):
  `exists_monet_l2_approx`, `exists_scalarClippedMONet_l2_approx`, `exists_shallowMNO_l2_approx`.

## Formalization notes

Lemma 4.2 as stated in `arXiv:2510.25379v1` states fixed orthonormal widths `N` and `N * M`
via invertible Gram–Schmidt matrices without assuming linear independence;
`lem_orthogonal_counterexample` and `lem_orthogonal_identical_neurons_not_invertible` refute
these fixed-width and invertible-matrix claims under all standing assumptions, while
`monet_orthonormal_reformulation_of_linearIndependent` and `monet_orthonormal_reformulation`
provide the exact conditional and unconditional reduced-rank formulations.
-/

public section

namespace Papers.arxiv_2510_25379

open MeasureTheory Filter NeuralNetwork PaperLib Topology
open scoped ENNReal InnerProductSpace Matrix

/-! ### Section 1: `L^2` Membership of Activation Compositions and `MONet` Components -/

private lemma continuous_trunkAffine {d : ℕ} (Ω_V : Set (EuclideanSpace ℝ (Fin d)))
    (ω : EuclideanSpace ℝ (Fin d)) (ζ : ℝ) :
    Continuous (fun x : Ω_V ↦ inner ℝ ω (x : EuclideanSpace ℝ (Fin d)) + ζ) :=
  (Continuous.inner continuous_const continuous_subtype_val).add continuous_const

private lemma continuous_sensorAffine {E : Type*} [TopologicalSpace E] {Ω : Set E}
    (S : Set C(Ω, ℝ)) {m : ℕ} (sens : Fin m → Ω) (w : Fin m → ℝ) (b : ℝ) :
    Continuous (fun f : S ↦ ∑ l : Fin m, w l * f.1 (sens l) + b) :=
  (continuous_finsetSum Finset.univ fun l _ ↦
    continuous_const.mul ((continuous_eval_const (sens l)).comp continuous_subtype_val)).add
    continuous_const

/-- Composing an `A.2` activation with a continuous function on a compact space yields an `L^2`
function for any finite Borel measure. -/
theorem IsContOrBoundedActivation.memLp_comp_continuous {σ : ℝ → ℝ}
    (hσ : IsContOrBoundedActivation σ) {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {φ : X → ℝ} (hφ : Continuous φ) :
    MemLp (fun x ↦ σ (φ x)) 2 μ := by
  obtain ⟨hm, M, _, hM⟩ := hσ.bdd_comp_continuous hφ
  exact MemLp.of_bound hm.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

/-- Finite linear combinations of `A.2` activations composed with continuous affine trunk
projections lie in `L^2(Ω_V, lebesgueOn Ω_V)` when `Ω_V` is compact. -/
theorem memLp_trunkLinearComb {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_W Ω_U : Type*} {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    (net : MONet Ω_W Ω_U d) (w : Fin net.N → ℝ) :
    MemLp (fun x : Ω_V ↦ ∑ r : Fin net.N, w r * σ (inner ℝ (net.ω r) x.1 + net.ζ r)) 2
      (lebesgueOn Ω_V) := by
  have : CompactSpace Ω_V := isCompact_iff_compactSpace.mp hΩ_V
  have : IsFiniteMeasure (lebesgueOn Ω_V) := isFiniteMeasure_lebesgueOn hΩ_V
  refine memLp_finsetSum Finset.univ fun r _ ↦ ?_
  exact (hσ.memLp_comp_continuous (continuous_trunkAffine Ω_V (net.ω r) (net.ζ r))).const_smul
    (w r)

/-- Finite linear combinations of `A.2` activations composed with continuous branch sensor
projections lie in `L^2(U, μ)` when `U` is compact and `μ` is finite. -/
theorem memLp_branchLinearComb {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    (μ : Measure U) [IsFiniteMeasure μ] {K m : ℕ} (sens : Fin m → Ω_U)
    (ξ : Fin K → Fin m → ℝ) (θ : Fin K → ℝ) (w : Fin K → ℝ) :
    MemLp (fun u : U ↦ ∑ r : Fin K, w r * σ (∑ l : Fin m, ξ r l * u.1 (sens l) + θ r)) 2 μ := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  refine memLp_finsetSum Finset.univ fun r _ ↦ ?_
  exact (hσ.memLp_comp_continuous (continuous_sensorAffine U sens (ξ r) (θ r))).const_smul (w r)

/-- Each trunk neuron `τ_k` of a `MONet` belongs to `L^2(Ω_V, lebesgueOn Ω_V)` when `Ω_V` is
compact. -/
theorem MONet.memLp_trunkEval {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V) (k : Fin net.N) :
    MemLp (fun x : Ω_V ↦ net.trunkEval σ k x.1) 2 (lebesgueOn Ω_V) := by
  have : CompactSpace Ω_V := isCompact_iff_compactSpace.mp hΩ_V
  have : IsFiniteMeasure (lebesgueOn Ω_V) := isFiniteMeasure_lebesgueOn hΩ_V
  simp_rw [MONet.trunkEval_apply]
  exact hσ.memLp_comp_continuous (continuous_trunkAffine Ω_V (net.ω k) (net.ζ k))

/-- Canonical `L^2(Ω_V, lebesgueOn Ω_V)` element of trunk neuron `k` of `net`. -/
noncomputable def MONet.trunkLp {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V) (k : Fin net.N) :
    Lp ℝ 2 (lebesgueOn Ω_V) :=
  (net.memLp_trunkEval hσ hΩ_V k).toLp _

theorem MONet.trunkLp_def {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V) (k : Fin net.N) :
    net.trunkLp hσ hΩ_V k = (net.memLp_trunkEval hσ hΩ_V k).toLp _ := by rfl

theorem MONet.coeFn_trunkLp {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V) (k : Fin net.N) :
    ⇑(net.trunkLp hσ hΩ_V k) =ᵐ[lebesgueOn Ω_V] fun x : Ω_V ↦ net.trunkEval σ k x.1 :=
  (net.memLp_trunkEval hσ hΩ_V k).coeFn_toLp

/-- Each branch neuron `b_{ki}` of a `MONet` belongs to `L^2(U, μ)` when `U` is compact and `μ`
is finite. -/
theorem MONet.memLp_branchEval {Ω_W E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U} {d : ℕ}
    (net : MONet Ω_W Ω_U d) {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U) (μ : Measure U) [IsFiniteMeasure μ]
    (k : Fin net.N) (i : Fin net.M) :
    MemLp (fun u : U ↦ net.branchEval σ k i u.1) 2 μ := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  simp_rw [MONet.branchEval_apply]
  exact hσ.memLp_comp_continuous (continuous_sensorAffine U net.sensorU (net.ξ k i) (net.θ k i))

/-- Canonical `L^2(U, μ)` element of flattened branch neuron `ℓ` (indexed via
`finProdFinEquiv.symm ℓ`) of `net`. -/
noncomputable def MONet.flatBranchLp {Ω_W E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U}
    {d : ℕ} (net : MONet Ω_W Ω_U d) {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U) (μ : Measure U) [IsFiniteMeasure μ]
    (ℓ : Fin (net.N * net.M)) : Lp ℝ 2 μ :=
  (net.memLp_branchEval hσ hU μ (finProdFinEquiv.symm ℓ).1 (finProdFinEquiv.symm ℓ).2).toLp _

theorem MONet.flatBranchLp_def {Ω_W E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U}
    {d : ℕ} (net : MONet Ω_W Ω_U d) {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U) (μ : Measure U) [IsFiniteMeasure μ]
    (ℓ : Fin (net.N * net.M)) :
    net.flatBranchLp hσ hU μ ℓ =
      (net.memLp_branchEval hσ hU μ (finProdFinEquiv.symm ℓ).1
        (finProdFinEquiv.symm ℓ).2).toLp _ := by rfl

theorem MONet.coeFn_flatBranchLp {Ω_W E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U}
    {d : ℕ} (net : MONet Ω_W Ω_U d) {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U) (μ : Measure U) [IsFiniteMeasure μ]
    (ℓ : Fin (net.N * net.M)) :
    ⇑(net.flatBranchLp hσ hU μ ℓ) =ᵐ[μ] fun u : U ↦
      net.branchEval σ (finProdFinEquiv.symm ℓ).1 (finProdFinEquiv.symm ℓ).2 u.1 :=
  (net.memLp_branchEval hσ hU μ (finProdFinEquiv.symm ℓ).1
    (finProdFinEquiv.symm ℓ).2).coeFn_toLp

/-- A `MONet` evaluated under an `A.2` activation is jointly Borel measurable on `W × U × Ω_V`. -/
theorem MONet.measurable_eval {E_W E_U : Type*} [TopologicalSpace E_W] [TopologicalSpace E_U]
    {Ω_W : Set E_W} {W : Set C(Ω_W, ℝ)} {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)}
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))}
    (net : MONet Ω_W Ω_U d) {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ) :
    Measurable (fun p : W × U × Ω_V ↦
      net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d))) := by
  have hm := hσ.measurable
  simp_rw [MONet.eval_apply, MONet.trunkEval_apply, MONet.branchEval_apply, MONet.paramEval_apply]
  refine Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun i _ ↦ ?_
  have htr : Measurable (fun p : W × U × Ω_V ↦
      σ (inner ℝ (net.ω k) (p.2.2 : EuclideanSpace ℝ (Fin d)) + net.ζ k)) :=
    hm.comp ((continuous_trunkAffine Ω_V (net.ω k) (net.ζ k)).measurable.comp
      (measurable_snd.comp measurable_snd))
  have hbr : Measurable (fun p : W × U × Ω_V ↦
      σ (∑ l : Fin net.m, net.ξ k i l * p.2.1.1 (net.sensorU l) + net.θ k i)) :=
    hm.comp ((continuous_sensorAffine U net.sensorU (net.ξ k i) (net.θ k i)).measurable.comp
      (measurable_fst.comp measurable_snd))
  have hpa : Measurable (fun p : W × U × Ω_V ↦
      ∑ j : Fin net.P, net.c k i j *
        σ (∑ h : Fin net.p, net.φ k i j h * p.1.1 (net.sensorW h) + net.ρ k i j)) :=
    Finset.measurable_sum _ fun j _ ↦ Measurable.const_mul
      (hm.comp ((continuous_sensorAffine W net.sensorW (net.φ k i j) (net.ρ k i j)).measurable.comp
        measurable_fst)) _
  exact (htr.mul hbr).mul hpa

/-- On compact `W, U, Ω_V` with finite measures `ν, μ`, a `MONet` evaluated under an `A.2`
activation belongs to `L^2(ν × μ × lebesgueOn Ω_V)`. -/
theorem MONet.memLp_eval {E_W E_U : Type*} [TopologicalSpace E_W] [TopologicalSpace E_U]
    {Ω_W : Set E_W} {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    (ν : Measure W) [IsFiniteMeasure ν] (μ : Measure U) [IsFiniteMeasure μ]
    (net : MONet Ω_W Ω_U d) {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ) :
    MemLp (fun p : W × U × Ω_V ↦
      net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
      2 (ν.prod (μ.prod (lebesgueOn Ω_V))) := by
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : CompactSpace Ω_V := isCompact_iff_compactSpace.mp hΩ_V
  have : IsFiniteMeasure (lebesgueOn Ω_V) := isFiniteMeasure_lebesgueOn hΩ_V
  have hbdd : ∃ B : ℝ, ∀ p : W × U × Ω_V,
      |net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d))| ≤ B := by
    have htr : ∀ k : Fin net.N, ∃ M : ℝ, 0 ≤ M ∧
        ∀ x : Ω_V, |net.trunkEval σ k x.1| ≤ M := fun k ↦ by
      simp_rw [MONet.trunkEval_apply]
      exact (hσ.bdd_comp_continuous (continuous_trunkAffine Ω_V (net.ω k) (net.ζ k))).2
    have hbr : ∀ k i, ∃ M : ℝ, 0 ≤ M ∧ ∀ u : U, |net.branchEval σ k i u.1| ≤ M := fun k i ↦ by
      simp_rw [MONet.branchEval_apply]
      exact (hσ.bdd_comp_continuous
        (continuous_sensorAffine U net.sensorU (net.ξ k i) (net.θ k i))).2
    have hpa : ∀ k i j, ∃ M : ℝ, 0 ≤ M ∧ ∀ α : W,
        |σ (∑ h : Fin net.p, net.φ k i j h * α.1 (net.sensorW h) + net.ρ k i j)| ≤ M :=
      fun k i j ↦
        (hσ.bdd_comp_continuous
          (continuous_sensorAffine W net.sensorW (net.φ k i j) (net.ρ k i j))).2
    choose Mtr hMtr0 hMtr using htr
    choose Mbr hMbr0 hMbr using hbr
    choose Mpa hMpa0 hMpa using hpa
    refine ⟨∑ k : Fin net.N, ∑ i : Fin net.M, Mtr k * Mbr k i *
        ∑ j : Fin net.P, |net.c k i j| * Mpa k i j, fun p ↦ ?_⟩
    rw [MONet.eval_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_))
    rw [abs_mul, abs_mul]
    refine mul_le_mul (mul_le_mul (hMtr k p.2.2) (hMbr k i p.2.1) (abs_nonneg _) (hMtr0 k)) ?_
      (abs_nonneg _) (mul_nonneg (hMtr0 k) (hMbr0 k i))
    rw [MONet.paramEval_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hMpa k i j p.1) (abs_nonneg _)
  obtain ⟨B, hB⟩ := hbdd
  exact MemLp.of_bound (net.measurable_eval hσ).aestronglyMeasurable B
    (Filter.Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using hB p)

/-! ### Section 2: Orthonormal Reformulation of `MONet` (Lemma 4.2 and Counterexamples) -/

private lemma gramSchmidt_matrix_of_linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} {v : Fin K → H} (hv : LinearIndependent ℝ v) :
    ∃ W Z : Matrix (Fin K) (Fin K) ℝ,
      IsUnit W ∧ IsUnit Z ∧
      (∀ r s : Fin K, ∑ k : Fin K, Z k r * W k s = if r = s then 1 else 0) ∧
      Orthonormal ℝ (fun k : Fin K ↦ ∑ r : Fin K, W k r • v r) := by
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  let vS : Fin K → S := fun r ↦ ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩
  have hvS : LinearIndependent ℝ vS := LinearIndependent.of_comp S.subtype hv
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range vS) := by
    rintro ⟨x, hx⟩ _
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
    rw [Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun i ↦ zero_smul ℝ (v i))] at hc
    rw [Finsupp.mem_span_range_iff_exists_finsupp]
    refine ⟨c, Subtype.ext ?_⟩
    rw [Finsupp.sum_fintype c (fun i a ↦ a • vS i) (fun i ↦ zero_smul ℝ (vS i))]
    simpa [vS] using hc
  let b : Module.Basis (Fin K) ℝ S := Module.Basis.mk hvS hspan
  have hb_apply : ∀ r : Fin K, b r = vS r := fun r ↦ Module.Basis.mk_apply hvS hspan r
  have : FiniteDimensional ℝ S := Module.Finite.of_basis b
  have hdim : Module.finrank ℝ S = Fintype.card (Fin K) := Module.finrank_eq_card_basis b
  let e : OrthonormalBasis (Fin K) ℝ S :=
    InnerProductSpace.gramSchmidtOrthonormalBasis hdim vS
  let W : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k r ↦ b.repr (e k) r
  let Z : Matrix (Fin K) (Fin K) ℝ := Matrix.of fun k r ↦ e.repr (b r) k
  have he_eq : ∀ k : Fin K, ∑ r : Fin K, W k r • v r = (e k : H) := fun k ↦ by
    have h1 : ∑ r : Fin K, b.repr (e k) r • b r = e k := b.sum_repr (e k)
    have h2 := congrArg Subtype.val h1
    simpa [W, hb_apply, vS] using h2
  have hWTZ : Wᵀ * Z = 1 := by
    ext r s
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, W, Z, Matrix.of_apply]
    have hsum : ∑ k : Fin K, e.repr (b s) k • e k = b s := e.sum_repr (b s)
    have hrepr := congrArg (fun y ↦ b.repr y r) hsum
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
      Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply] at hrepr
    simpa [mul_comm, eq_comm] using hrepr
  have hZWT : Z * Wᵀ = 1 := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, W, Z, Matrix.of_apply]
    have hsum : ∑ r : Fin K, b.repr (e l) r • b r = e l := b.sum_repr (e l)
    have hinner := congrArg (fun y : S ↦ ⟪e k, y⟫_ℝ) hsum
    simp only [inner_sum, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal] at hinner
    simpa [OrthonormalBasis.repr_apply_apply, mul_comm, eq_comm] using hinner
  have hWT_unit : IsUnit Wᵀ := ⟨⟨Wᵀ, Z, hWTZ, hZWT⟩, rfl⟩
  have hW_unit : IsUnit W := by
    rw [Matrix.isUnit_iff_isUnit_det]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose] at hWT_unit
    exact hWT_unit
  have hZ_unit : IsUnit Z := ⟨⟨Z, Wᵀ, hZWT, hWTZ⟩, rfl⟩
  refine ⟨W, Z, hW_unit, hZ_unit, fun r s ↦ ?_, ?_⟩
  · have h := congrArg (fun M : Matrix (Fin K) (Fin K) ℝ ↦ M s r) hWTZ
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, mul_comm, eq_comm] using h
  · simp_rw [he_eq]
    exact e.orthonormal.comp_linearIsometry S.subtypeₗᵢ

private lemma orthonormal_span_of_family {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : ℕ} (v : Fin K → H) :
    ∃ (K' : ℕ) (W : Fin K' → Fin K → ℝ) (Z : Fin K' → Fin K → ℝ),
      K' ≤ K ∧
      Orthonormal ℝ (fun k : Fin K' ↦ ∑ r : Fin K, W k r • v r) ∧
      ∀ r : Fin K, v r = ∑ k : Fin K', Z k r • (∑ s : Fin K, W k s • v s) := by
  classical
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ S := Module.Finite.span_of_finite ℝ (Set.finite_range v)
  let K' : ℕ := Module.finrank ℝ S
  have hK' : K' ≤ K := by
    simpa [K', S, Set.finrank, Fintype.card_fin] using (finrank_range_le_card (R := ℝ) v)
  let e : OrthonormalBasis (Fin K') ℝ S := stdOrthonormalBasis ℝ S
  have hW_ex : ∀ k : Fin K', ∃ Wk : Fin K → ℝ, ∑ r : Fin K, Wk r • v r = (e k : H) := by
    intro k
    have hk : (e k : H) ∈ S := (e k).2
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hk
    rw [Finsupp.sum_fintype c (fun i a ↦ a • v i) (fun i ↦ zero_smul ℝ (v i))] at hc
    exact ⟨c, hc⟩
  choose W hW using hW_ex
  let Z : Fin K' → Fin K → ℝ := fun k r ↦ e.repr ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩ k
  refine ⟨K', W, Z, hK', ?_, fun r ↦ ?_⟩
  · simp_rw [hW]
    exact e.orthonormal.comp_linearIsometry S.subtypeₗᵢ
  · simp_rw [hW]
    have hsum := congrArg Subtype.val (e.sum_repr ⟨v r, Submodule.subset_span ⟨r, rfl⟩⟩)
    simpa [Z] using hsum.symm

private lemma toLp_trunkLinearComb {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_W Ω_U : Type*} {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    (net : MONet Ω_W Ω_U d) (w : Fin net.N → ℝ) :
    (memLp_trunkLinearComb hσ hΩ_V net w).toLp _ =
      ∑ r : Fin net.N, w r • net.trunkLp hσ hΩ_V r := by
  apply Lp.ext
  have h1 := (memLp_trunkLinearComb hσ hΩ_V net w).coeFn_toLp
  have h2 := Lp.coeFn_fun_finsetSum Finset.univ (fun r ↦ w r • net.trunkLp hσ hΩ_V r)
  have h3 : ∀ r : Fin net.N, ⇑(w r • net.trunkLp hσ hΩ_V r) =ᵐ[lebesgueOn Ω_V]
      fun x : Ω_V ↦ w r * net.trunkEval σ r x.1 := fun r ↦ by
    filter_upwards [Lp.coeFn_smul (w r) (net.trunkLp hσ hΩ_V r),
      net.coeFn_trunkLp hσ hΩ_V r] with x hx1 hx2
    rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
  have h4 : ∀ᵐ x ∂(lebesgueOn Ω_V), ∀ r : Fin net.N,
      (w r • net.trunkLp hσ hΩ_V r) x = w r * net.trunkEval σ r x.1 :=
    ae_all_iff.mpr h3
  filter_upwards [h1, h2, h4] with x hx1 hx2 hx4
  rw [hx1, hx2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hx4 r, MONet.trunkEval_apply]

private def flatBranchXi {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (r : Fin (net.N * net.M)) : Fin net.m → ℝ :=
  net.ξ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

private def flatBranchTheta {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (r : Fin (net.N * net.M)) : ℝ :=
  net.θ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2

private def flatParamPhi {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (s : Fin (net.N * net.M * net.P)) : Fin net.p → ℝ :=
  let q := finProdFinEquiv.symm s
  let r := finProdFinEquiv.symm q.1
  net.φ r.1 r.2 q.2

private def flatParamRho {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d)
    (s : Fin (net.N * net.M * net.P)) : ℝ :=
  let q := finProdFinEquiv.symm s
  let r := finProdFinEquiv.symm q.1
  net.ρ r.1 r.2 q.2

private def flatParamWeight {Ω_W Ω_U : Type*} {d : ℕ} (net : MONet Ω_W Ω_U d) {N' M' : ℕ}
    (Z_τ : Fin N' → Fin net.N → ℝ) (Z_b : Fin M' → Fin (net.N * net.M) → ℝ)
    (k : Fin N') (ℓ : Fin M') (s : Fin (net.N * net.M * net.P)) : ℝ :=
  let q := finProdFinEquiv.symm s
  let r := finProdFinEquiv.symm q.1
  Z_b ℓ q.1 * Z_τ k r.1 * net.c r.1 r.2 q.2

private lemma toLp_branchLinearComb {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {Ω_W E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)}
    (hU : IsCompact U) (μ : Measure U) [IsFiniteMeasure μ] {d : ℕ} (net : MONet Ω_W Ω_U d)
    (w : Fin (net.N * net.M) → ℝ) :
    (memLp_branchLinearComb hσ hU μ net.sensorU
      (flatBranchXi net) (flatBranchTheta net) w).toLp _ =
      ∑ r : Fin (net.N * net.M), w r • net.flatBranchLp hσ hU μ r := by
  apply Lp.ext
  have h1 := (memLp_branchLinearComb hσ hU μ net.sensorU
    (flatBranchXi net) (flatBranchTheta net) w).coeFn_toLp
  have h2 := Lp.coeFn_fun_finsetSum Finset.univ (fun r ↦ w r • net.flatBranchLp hσ hU μ r)
  have h3 : ∀ r : Fin (net.N * net.M), ⇑(w r • net.flatBranchLp hσ hU μ r) =ᵐ[μ]
      fun u : U ↦ w r *
        net.branchEval σ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 u.1 := fun r ↦ by
    filter_upwards [Lp.coeFn_smul (w r) (net.flatBranchLp hσ hU μ r),
      net.coeFn_flatBranchLp hσ hU μ r] with u hu1 hu2
    rw [hu1, Pi.smul_apply, smul_eq_mul, hu2]
  have h4 : ∀ᵐ u ∂μ, ∀ r : Fin (net.N * net.M),
      (w r • net.flatBranchLp hσ hU μ r) u =
        w r * net.branchEval σ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 u.1 :=
    ae_all_iff.mpr h3
  filter_upwards [h1, h2, h4] with u hu1 hu2 hu4
  rw [hu1, hu2]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [hu4 r, MONet.branchEval_apply]
  rfl

private lemma monet_eval_factorization {σ : ℝ → ℝ} {Ω_W Ω_U : Type*} {d : ℕ}
    (net : MONet Ω_W Ω_U d) {N' M' : ℕ}
    (W_τ Z_τ : Fin N' → Fin net.N → ℝ)
    (W_b Z_b : Fin M' → Fin (net.N * net.M) → ℝ)
    (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hτ_rec : ∀ r : Fin net.N, net.trunkEval σ r x =
      ∑ k : Fin N', Z_τ k r * ∑ s : Fin net.N, W_τ k s * σ (inner ℝ (net.ω s) x + net.ζ s))
    (hb_rec : ∀ r : Fin (net.N * net.M),
      σ (∑ l : Fin net.m, flatBranchXi net r l * u (net.sensorU l) + flatBranchTheta net r) =
        ∑ ℓ : Fin M', Z_b ℓ r * ∑ s : Fin (net.N * net.M), W_b ℓ s *
          σ (∑ l : Fin net.m, flatBranchXi net s l * u (net.sensorU l) +
            flatBranchTheta net s)) :
    net.eval σ α u x =
      ∑ k : Fin N', ∑ ℓ : Fin M',
        (∑ r : Fin net.N, W_τ k r * σ (inner ℝ (net.ω r) x + net.ζ r)) *
        (∑ r : Fin (net.N * net.M), W_b ℓ r *
          σ (∑ l : Fin net.m, flatBranchXi net r l * u (net.sensorU l) +
            flatBranchTheta net r)) *
        (∑ s : Fin (net.N * net.M * net.P), flatParamWeight net Z_τ Z_b k ℓ s *
          σ (∑ h : Fin net.p, flatParamPhi net s h * α (net.sensorW h) +
            flatParamRho net s)) := by
  let eNM : Fin net.N × Fin net.M ≃ Fin (net.N * net.M) := finProdFinEquiv
  let eNMP : Fin (net.N * net.M) × Fin net.P ≃ Fin (net.N * net.M * net.P) := finProdFinEquiv
  let barTau_pt : Fin N' → ℝ :=
    fun k ↦ ∑ r : Fin net.N, W_τ k r * σ (inner ℝ (net.ω r) x + net.ζ r)
  let barB_pt : Fin M' → ℝ :=
    fun ℓ ↦ ∑ r : Fin (net.N * net.M), W_b ℓ r *
      σ (∑ l : Fin net.m, flatBranchXi net r l * u (net.sensorU l) + flatBranchTheta net r)
  have hL_eq : ∀ k : Fin N', ∀ ℓ : Fin M',
      (∑ s : Fin (net.N * net.M * net.P), flatParamWeight net Z_τ Z_b k ℓ s *
        σ (∑ h : Fin net.p, flatParamPhi net s h * α (net.sensorW h) + flatParamRho net s)) =
      ∑ r : Fin (net.N * net.M), Z_b ℓ r * Z_τ k (eNM.symm r).1 *
        net.paramEval σ (eNM.symm r).1 (eNM.symm r).2 α := fun k ℓ ↦ by
    rw [← Equiv.sum_comp eNMP, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [MONet.paramEval_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [flatParamWeight, flatParamPhi, flatParamRho, eNMP, eNM]
    simp only [Equiv.symm_apply_apply]; ring
  have hRHS_mid : ∀ k : Fin N',
      (∑ ℓ : Fin M', barB_pt ℓ *
        ∑ r : Fin (net.N * net.M), Z_b ℓ r * Z_τ k (eNM.symm r).1 *
          net.paramEval σ (eNM.symm r).1 (eNM.symm r).2 α) =
      ∑ r : Fin (net.N * net.M),
        σ (∑ l : Fin net.m, flatBranchXi net r l * u (net.sensorU l) + flatBranchTheta net r) *
          (Z_τ k (eNM.symm r).1 * net.paramEval σ (eNM.symm r).1 (eNM.symm r).2 α) :=
    fun k ↦ by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hb_rec r, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    dsimp only [barB_pt]; ring
  calc net.eval σ α u x
      = ∑ r : Fin net.N, net.trunkEval σ r x *
          ∑ i : Fin net.M, net.branchEval σ r i u * net.paramEval σ r i α := by
        rw [MONet.eval_apply]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    _ = ∑ k : Fin N', barTau_pt k *
          ∑ r : Fin net.N, ∑ i : Fin net.M,
            Z_τ k r * net.branchEval σ r i u * net.paramEval σ r i α := by
        have hstep : (∑ r : Fin net.N, net.trunkEval σ r x *
            ∑ i : Fin net.M, net.branchEval σ r i u * net.paramEval σ r i α) =
            ∑ r : Fin net.N, ∑ k : Fin N', barTau_pt k *
              (∑ i : Fin net.M, Z_τ k r * net.branchEval σ r i u * net.paramEval σ r i α) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hτ_rec r, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum Finset.univ
              (fun i ↦ net.branchEval σ r i u * net.paramEval σ r i α),
            Finset.mul_sum Finset.univ
              (fun i ↦ Z_τ k r * net.branchEval σ r i u * net.paramEval σ r i α)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          dsimp only [barTau_pt]; ring
        rw [hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        exact (Finset.mul_sum Finset.univ _ (barTau_pt k)).symm
    _ = ∑ k : Fin N', barTau_pt k *
          ∑ r : Fin (net.N * net.M),
            σ (∑ l : Fin net.m, flatBranchXi net r l * u (net.sensorU l) +
                flatBranchTheta net r) *
              (Z_τ k (eNM.symm r).1 * net.paramEval σ (eNM.symm r).1 (eNM.symm r).2 α) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1
        rw [← Equiv.sum_comp eNM, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        simp [flatBranchXi, flatBranchTheta, MONet.branchEval_apply, eNM]; ring
    _ = ∑ k : Fin N', ∑ ℓ : Fin M',
          barTau_pt k * barB_pt ℓ *
            (∑ s : Fin (net.N * net.M * net.P), flatParamWeight net Z_τ Z_b k ℓ s *
              σ (∑ h : Fin net.p, flatParamPhi net s h * α (net.sensorW h) +
                flatParamRho net s)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hRHS_mid k, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [hL_eq k ℓ]; ring

/-- **Lemma 4.2 (`\label{lem:orthogonal}`, linear-independent case)**:
under `A.2`, `S.2`–`S.3`, `M.2`, and linear independence of the trunk neurons in
`L^2(Ω_V, lebesgueOn Ω_V)` and flattened branch neurons in `L^2(U, μ)`, Gram–Schmidt
orthogonalization yields invertible matrices `W_τ` and `W_b k` such that the transformed
1-hidden-layer trunk, branch, and parameter subnetworks are orthonormal in `L^2` and reproduce
`net.eval` pointwise everywhere. -/
theorem monet_orthonormal_reformulation_of_linearIndependent {σ : ℝ → ℝ}
    (hσ : IsContOrBoundedActivation σ) {Ω_W : Type*} {E_U : Type*} [TopologicalSpace E_U]
    {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {μ : Measure U} [IsProbabilityMeasure μ]
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    (net : MONet Ω_W Ω_U d)
    (hτ_li : LinearIndependent ℝ (net.trunkLp hσ hΩ_V))
    (hb_li : LinearIndependent ℝ (net.flatBranchLp hσ hU μ)) :
    ∃ (W_τ : Matrix (Fin net.N) (Fin net.N) ℝ)
      (W_b : Fin net.N → Matrix (Fin (net.N * net.M)) (Fin (net.N * net.M)) ℝ)
      (W_L : Fin net.N → Fin (net.N * net.M) → Fin (net.N * net.M * net.P) → ℝ)
      (ξ_tilde : Fin (net.N * net.M) → Fin net.m → ℝ) (θ_tilde : Fin (net.N * net.M) → ℝ)
      (φ_bar : Fin (net.N * net.M * net.P) → Fin net.p → ℝ)
      (ρ_bar : Fin (net.N * net.M * net.P) → ℝ),
      IsUnit W_τ ∧ (∀ k, IsUnit (W_b k)) ∧
      let barTau : Fin net.N → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun k x ↦ ∑ r : Fin net.N, W_τ k r * σ (inner ℝ (net.ω r) x + net.ζ r)
      let barB : Fin net.N → Fin (net.N * net.M) → (Ω_U → ℝ) → ℝ :=
        fun k ℓ u ↦ ∑ r : Fin (net.N * net.M),
          W_b k ℓ r * σ (∑ l : Fin net.m, ξ_tilde r l * u (net.sensorU l) + θ_tilde r)
      let barL : Fin net.N → Fin (net.N * net.M) → (Ω_W → ℝ) → ℝ :=
        fun k ℓ α ↦ ∑ s : Fin (net.N * net.M * net.P),
          W_L k ℓ s * σ (∑ h : Fin net.p, φ_bar s h * α (net.sensorW h) + ρ_bar s)
      Orthonormal ℝ (fun k ↦ (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _) ∧
      (∀ k, Orthonormal ℝ (fun ℓ ↦ (memLp_branchLinearComb hσ hU μ net.sensorU ξ_tilde θ_tilde
        (W_b k ℓ)).toLp _)) ∧
      ∀ (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)),
        net.eval σ α u x =
          ∑ k : Fin net.N, ∑ ℓ : Fin (net.N * net.M),
            barTau k x * barB k ℓ u * barL k ℓ α := by
  have : IsFiniteMeasure (lebesgueOn Ω_V) := isFiniteMeasure_lebesgueOn hΩ_V
  obtain ⟨W_τ, Z_τ, hW_τ_unit, _, hZ_τ_inv, hτ_ortho⟩ :=
    gramSchmidt_matrix_of_linearIndependent hτ_li
  obtain ⟨W_b₀, Z_b₀, hW_b_unit, _, hZ_b_inv, hb_ortho⟩ :=
    gramSchmidt_matrix_of_linearIndependent hb_li
  refine ⟨W_τ, fun _ ↦ W_b₀, flatParamWeight net Z_τ Z_b₀, flatBranchXi net, flatBranchTheta net,
    flatParamPhi net, flatParamRho net, hW_τ_unit, fun _ ↦ hW_b_unit, ?_, fun _ ↦ ?_,
    fun α u x ↦ ?_⟩
  · simpa only [toLp_trunkLinearComb hσ hΩ_V net] using hτ_ortho
  · simpa only [toLp_branchLinearComb hσ hU μ net] using hb_ortho
  · refine monet_eval_factorization net W_τ Z_τ W_b₀ Z_b₀ α u x (fun r ↦ ?_) (fun r ↦ ?_)
    · calc net.trunkEval σ r x
          = ∑ s : Fin net.N, (if r = s then (1 : ℝ) else 0) * net.trunkEval σ s x := by simp
        _ = ∑ s : Fin net.N, (∑ k : Fin net.N, Z_τ k r * W_τ k s) *
              net.trunkEval σ s x :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hZ_τ_inv r s]
        _ = ∑ k : Fin net.N, Z_τ k r *
              ∑ s : Fin net.N, W_τ k s * σ (inner ℝ (net.ω s) x + net.ζ s) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, MONet.trunkEval_apply, mul_assoc]
            exact Finset.sum_comm
    · calc σ (∑ l : Fin net.m, flatBranchXi net r l * u (net.sensorU l) + flatBranchTheta net r)
          = ∑ s : Fin (net.N * net.M), (if r = s then (1 : ℝ) else 0) *
              σ (∑ l : Fin net.m, flatBranchXi net s l * u (net.sensorU l) +
                flatBranchTheta net s) := by simp
        _ = ∑ s : Fin (net.N * net.M), (∑ ℓ : Fin (net.N * net.M), Z_b₀ ℓ r * W_b₀ ℓ s) *
              σ (∑ l : Fin net.m, flatBranchXi net s l * u (net.sensorU l) +
                flatBranchTheta net s) :=
            Finset.sum_congr rfl fun s _ ↦ by rw [hZ_b_inv r s]
        _ = ∑ ℓ : Fin (net.N * net.M), Z_b₀ ℓ r *
              ∑ s : Fin (net.N * net.M), W_b₀ ℓ s *
                σ (∑ l : Fin net.m, flatBranchXi net s l * u (net.sensorU l) +
                  flatBranchTheta net s) := by
            simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm

/-- **Lemma 4.2 (`\label{lem:orthogonal}`, unconditional reduced-rank `a.e.` reformulation)**:
without any linear independence hypotheses, for any `net : MONet Ω_W Ω_U d` under `A.2`,
`S.2`–`S.3`, `M.2`, and any Borel measure `ν` on `W`, passing to orthonormal bases of the
finite-dimensional spans in `L^2(Ω_V, lebesgueOn Ω_V)` and `L^2(U, μ)` yields reduced widths
`N' ≤ net.N`, `M' ≤ net.N * net.M` and 1-hidden-layer + linear readout networks `barTau`, `barB`,
`barL` with orthonormal `barTau` and `barB k` reproducing `net.eval` `(μ × lebesgueOn Ω_V)`-a.e.
for every `α` and `(ν × μ × lebesgueOn Ω_V)`-a.e. jointly. -/
theorem monet_orthonormal_reformulation {σ : ℝ → ℝ} (hσ : IsContOrBoundedActivation σ)
    {E_W : Type*} [TopologicalSpace E_W] {Ω_W : Set E_W} {W : Set C(Ω_W, ℝ)} {ν : Measure W}
    {E_U : Type*} [TopologicalSpace E_U] {Ω_U : Set E_U} {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {μ : Measure U} [IsProbabilityMeasure μ]
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    (net : MONet Ω_W Ω_U d) :
    ∃ (N' M' : ℕ) (W_τ : Fin N' → Fin net.N → ℝ)
      (W_b : Fin N' → Fin M' → Fin (net.N * net.M) → ℝ)
      (W_L : Fin N' → Fin M' → Fin (net.N * net.M * net.P) → ℝ)
      (ξ_tilde : Fin (net.N * net.M) → Fin net.m → ℝ) (θ_tilde : Fin (net.N * net.M) → ℝ)
      (φ_bar : Fin (net.N * net.M * net.P) → Fin net.p → ℝ)
      (ρ_bar : Fin (net.N * net.M * net.P) → ℝ),
      N' ≤ net.N ∧ M' ≤ net.N * net.M ∧
      let barTau : Fin N' → EuclideanSpace ℝ (Fin d) → ℝ :=
        fun k x ↦ ∑ r : Fin net.N, W_τ k r * σ (inner ℝ (net.ω r) x + net.ζ r)
      let barB : Fin N' → Fin M' → (Ω_U → ℝ) → ℝ :=
        fun k ℓ u ↦ ∑ r : Fin (net.N * net.M),
          W_b k ℓ r * σ (∑ l : Fin net.m, ξ_tilde r l * u (net.sensorU l) + θ_tilde r)
      let barL : Fin N' → Fin M' → (Ω_W → ℝ) → ℝ :=
        fun k ℓ α ↦ ∑ s : Fin (net.N * net.M * net.P),
          W_L k ℓ s * σ (∑ h : Fin net.p, φ_bar s h * α (net.sensorW h) + ρ_bar s)
      Orthonormal ℝ (fun k ↦ (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _) ∧
      (∀ k, Orthonormal ℝ (fun ℓ ↦ (memLp_branchLinearComb hσ hU μ net.sensorU ξ_tilde θ_tilde
        (W_b k ℓ)).toLp _)) ∧
      (∀ α : Ω_W → ℝ, ∀ᵐ q ∂(μ.prod (lebesgueOn Ω_V)),
        net.eval σ α q.1.1 (q.2 : EuclideanSpace ℝ (Fin d)) =
          ∑ k : Fin N', ∑ ℓ : Fin M', barTau k q.2.1 * barB k ℓ q.1.1 * barL k ℓ α) ∧
      ∀ᵐ p ∂(ν.prod (μ.prod (lebesgueOn Ω_V))),
        net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)) =
          ∑ k : Fin N', ∑ ℓ : Fin M', barTau k p.2.2.1 * barB k ℓ p.2.1.1 * barL k ℓ p.1.1 := by
  have : IsFiniteMeasure (lebesgueOn Ω_V) := isFiniteMeasure_lebesgueOn hΩ_V
  obtain ⟨N', W_τ, Z_τ, hN', hτ_ortho, hτ_rec⟩ :=
    orthonormal_span_of_family (net.trunkLp hσ hΩ_V)
  obtain ⟨M', W_b₀, Z_b₀, hM', hb_ortho, hb_rec⟩ :=
    orthonormal_span_of_family (net.flatBranchLp hσ hU μ)
  have hτ_ae : ∀ᵐ x ∂(lebesgueOn Ω_V), ∀ r : Fin net.N,
      net.trunkEval σ r x.1 = ∑ k : Fin N', Z_τ k r *
        ∑ s : Fin net.N, W_τ k s * σ (inner ℝ (net.ω s) x.1 + net.ζ s) := by
    rw [ae_all_iff]
    intro r
    have heq : net.trunkLp hσ hΩ_V r =
        ∑ k : Fin N', Z_τ k r • (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _ := by
      simpa only [toLp_trunkLinearComb hσ hΩ_V net] using hτ_rec r
    have h1 := net.coeFn_trunkLp hσ hΩ_V r
    have h2 := Lp.coeFn_fun_finsetSum Finset.univ
      (fun k ↦ Z_τ k r • (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _)
    have h3 : ∀ k : Fin N',
        ⇑(Z_τ k r • (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _) =ᵐ[lebesgueOn Ω_V]
        fun x : Ω_V ↦ Z_τ k r * ∑ s : Fin net.N, W_τ k s * σ (inner ℝ (net.ω s) x.1 + net.ζ s) :=
      fun k ↦ by
        filter_upwards
          [Lp.coeFn_smul (Z_τ k r) ((memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _),
            (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).coeFn_toLp] with x hx1 hx2
        rw [hx1, Pi.smul_apply, smul_eq_mul, hx2]
    have h4 := ae_all_iff.mpr h3
    filter_upwards [h1, h2, h4] with x hx1 hx2 hx4
    have hpt : (net.trunkLp hσ hΩ_V r) x =
        (∑ k : Fin N', Z_τ k r • (memLp_trunkLinearComb hσ hΩ_V net (W_τ k)).toLp _) x :=
      congrFun (congrArg (fun f : Lp ℝ 2 (lebesgueOn Ω_V) ↦ (f : Ω_V → ℝ)) heq) x
    rw [← hx1, hpt, hx2]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hx4 k]
  have hb_ae : ∀ᵐ u ∂μ, ∀ r : Fin (net.N * net.M),
      σ (∑ l : Fin net.m, flatBranchXi net r l * u.1 (net.sensorU l) + flatBranchTheta net r) =
        ∑ ℓ : Fin M', Z_b₀ ℓ r * ∑ s : Fin (net.N * net.M), W_b₀ ℓ s *
          σ (∑ l : Fin net.m, flatBranchXi net s l * u.1 (net.sensorU l) +
            flatBranchTheta net s) := by
    rw [ae_all_iff]
    intro r
    have heq : net.flatBranchLp hσ hU μ r =
        ∑ ℓ : Fin M', Z_b₀ ℓ r • (memLp_branchLinearComb hσ hU μ net.sensorU
          (flatBranchXi net) (flatBranchTheta net) (W_b₀ ℓ)).toLp _ := by
      simpa only [toLp_branchLinearComb hσ hU μ net] using hb_rec r
    have h1 := net.coeFn_flatBranchLp hσ hU μ r
    have h2 := Lp.coeFn_fun_finsetSum Finset.univ (fun ℓ ↦ Z_b₀ ℓ r •
      (memLp_branchLinearComb hσ hU μ net.sensorU
        (flatBranchXi net) (flatBranchTheta net) (W_b₀ ℓ)).toLp _)
    have h3 : ∀ ℓ : Fin M',
        ⇑(Z_b₀ ℓ r • (memLp_branchLinearComb hσ hU μ net.sensorU
          (flatBranchXi net) (flatBranchTheta net) (W_b₀ ℓ)).toLp _) =ᵐ[μ]
        fun u : U ↦ Z_b₀ ℓ r * ∑ s : Fin (net.N * net.M), W_b₀ ℓ s *
          σ (∑ l : Fin net.m, flatBranchXi net s l * u.1 (net.sensorU l) +
            flatBranchTheta net s) := fun ℓ ↦ by
      filter_upwards [Lp.coeFn_smul (Z_b₀ ℓ r)
          ((memLp_branchLinearComb hσ hU μ net.sensorU
            (flatBranchXi net) (flatBranchTheta net) (W_b₀ ℓ)).toLp _),
          (memLp_branchLinearComb hσ hU μ net.sensorU
            (flatBranchXi net) (flatBranchTheta net) (W_b₀ ℓ)).coeFn_toLp] with u hu1 hu2
      rw [hu1, Pi.smul_apply, smul_eq_mul, hu2]
    have h4 := ae_all_iff.mpr h3
    filter_upwards [h1, h2, h4] with u hu1 hu2 hu4
    have hpt : (net.flatBranchLp hσ hU μ r) u =
        (∑ ℓ : Fin M', Z_b₀ ℓ r • (memLp_branchLinearComb hσ hU μ net.sensorU
          (flatBranchXi net) (flatBranchTheta net) (W_b₀ ℓ)).toLp _) u :=
      congrFun (congrArg (fun f : Lp ℝ 2 μ ↦ (f : U → ℝ)) heq) u
    have hbr : σ (∑ l : Fin net.m, flatBranchXi net r l * u.1 (net.sensorU l) +
        flatBranchTheta net r) =
        net.branchEval σ (finProdFinEquiv.symm r).1 (finProdFinEquiv.symm r).2 u.1 := by
      simp [flatBranchXi, flatBranchTheta, MONet.branchEval_apply]
    rw [hbr, ← hu1, hpt, hu2]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hu4 ℓ]
  have hprod_ae : ∀ᵐ q ∂(μ.prod (lebesgueOn Ω_V)),
      (∀ r : Fin (net.N * net.M),
        σ (∑ l : Fin net.m, flatBranchXi net r l * q.1.1 (net.sensorU l) +
            flatBranchTheta net r) =
          ∑ ℓ : Fin M', Z_b₀ ℓ r * ∑ s : Fin (net.N * net.M), W_b₀ ℓ s *
            σ (∑ l : Fin net.m, flatBranchXi net s l * q.1.1 (net.sensorU l) +
              flatBranchTheta net s)) ∧
      (∀ r : Fin net.N, net.trunkEval σ r q.2.1 = ∑ k : Fin N', Z_τ k r *
        ∑ s : Fin net.N, W_τ k s * σ (inner ℝ (net.ω s) q.2.1 + net.ζ s)) :=
    (Measure.quasiMeasurePreserving_fst.ae hb_ae).and
      (Measure.quasiMeasurePreserving_snd.ae hτ_ae)
  refine ⟨N', M', W_τ, fun _ ↦ W_b₀, flatParamWeight net Z_τ Z_b₀, flatBranchXi net,
    flatBranchTheta net, flatParamPhi net, flatParamRho net,
    hN', hM', ?_, fun _ ↦ ?_, fun α ↦ ?_, ?_⟩
  · simpa only [toLp_trunkLinearComb hσ hΩ_V net] using hτ_ortho
  · simpa only [toLp_branchLinearComb hσ hU μ net] using hb_ortho
  · filter_upwards [hprod_ae] with q hq
    exact monet_eval_factorization net W_τ Z_τ W_b₀ Z_b₀ α q.1.1 q.2.1 hq.2 hq.1
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hprod_ae] with p hp
    exact monet_eval_factorization net W_τ Z_τ W_b₀ Z_b₀ p.1.1 p.2.1.1 p.2.2.1 hp.2 hp.1

/-- **Counterexample to the fixed-cardinality `N * M` claim in Lemma 4.2**:
even under all standing assumptions (`A.1`, `A.2`, `S.1`–`S.3`, `M.1`–`M.2`) with `σ = relu` and
positive network widths `N = 1, M = 2, P = 1`, when `U` is a singleton with Dirac probability
measure `μ`, `dim L^2(U, μ) ≤ 1`, so no `N * M = 2` functions can be orthonormal in
`L^2(U, μ)`. -/
theorem lem_orthogonal_counterexample :
    let σ := relu
    let Ω_W : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let w₀ : C(Ω_W, ℝ) := 0
    let W : Set C(Ω_W, ℝ) := {w₀}
    let ν : Measure W := Measure.dirac ⟨w₀, rfl⟩
    let Ω_U : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let u₀ : C(Ω_U, ℝ) := 0
    let U : Set C(Ω_U, ℝ) := {u₀}
    let μ : Measure U := Measure.dirac ⟨u₀, rfl⟩
    let Ω_V : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let net : MONet Ω_W Ω_U 1 :=
      { M := 2, N := 1, P := 1, m := 1, p := 1
        c := fun _ _ _ ↦ 1, ζ := fun _ ↦ 1, ξ := fun _ _ _ ↦ 1, φ := fun _ _ _ _ ↦ 1
        ρ := fun _ _ _ ↦ 1, θ := fun _ _ ↦ 1, ω := fun _ ↦ 0
        sensorU := fun _ ↦ ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
        sensorW := fun _ ↦ ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩ }
    Real.IsTauberWiener σ ∧ IsContOrBoundedActivation σ ∧
    IsCompact Ω_W ∧ IsCompact W ∧ IsCompact Ω_U ∧ IsCompact U ∧ IsCompact Ω_V ∧
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧
    0 < net.N ∧ 0 < net.M ∧ 0 < net.P ∧
    ¬ ∃ b : Fin (net.N * net.M) → Lp ℝ 2 μ, Orthonormal ℝ b := by
  have hrelu_eq : NeuralNetwork.relu = Real.relu := funext fun x ↦ by
    rw [NeuralNetwork.relu_def, Real.relu_def, max_comm]
  refine ⟨hrelu_eq ▸ Real.isTauberWiener_relu, isContOrBoundedActivation_relu,
    isCompact_hypercube 1 1, isCompact_singleton, isCompact_hypercube 1 1, isCompact_singleton,
    isCompact_hypercube 1 1, Measure.dirac.isProbabilityMeasure,
    Measure.dirac.isProbabilityMeasure, one_pos, two_pos, one_pos, ?_⟩
  rintro ⟨b, hb⟩
  let u₀_sub : ({(0 : C(hypercube 1 1, ℝ))} : Set _) := ⟨0, rfl⟩
  have hinner : ∀ i j : Fin (1 * 2), ⟪b i, b j⟫_ℝ = b i u₀_sub * b j u₀_sub := fun i j ↦ by
    rw [MeasureTheory.L2.inner_def]
    simp [u₀_sub, RCLike.inner_apply, mul_comm]
  have h00 : b 0 u₀_sub * b 0 u₀_sub = 1 := by
    have h : ⟪b 0, b 0⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp hb 0 0).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    rwa [hinner 0 0] at h
  have h11 : b 1 u₀_sub * b 1 u₀_sub = 1 := by
    have h : ⟪b 1, b 1⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp hb 1 1).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    rwa [hinner 1 1] at h
  have h01 : b 0 u₀_sub * b 1 u₀_sub = 0 := by
    have h : ⟪b 0, b 1⟫_ℝ = 0 := hb.2 (by decide : (0 : Fin (1 * 2)) ≠ 1)
    rwa [hinner 0 1] at h
  nlinarith

/-- **Counterexample to the invertible-matrix Gram–Schmidt claim in Lemma 4.2**:
even with `Ω_V = [-1, 1]` and Lebesgue measure `lebesgueOn Ω_V`, a `MONet` with two identical
trunk neurons (`N = 2`) admits no `2 × 2` matrix `Z` making the linearly transformed trunk
functions orthonormal in `L^2(Ω_V, lebesgueOn Ω_V)`. -/
theorem lem_orthogonal_identical_neurons_not_invertible :
    let σ := relu
    let Ω_W : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let w₀ : C(Ω_W, ℝ) := 0
    let W : Set C(Ω_W, ℝ) := {w₀}
    let ν : Measure W := Measure.dirac ⟨w₀, rfl⟩
    let Ω_U : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let u₀ : C(Ω_U, ℝ) := 0
    let U : Set C(Ω_U, ℝ) := {u₀}
    let μ : Measure U := Measure.dirac ⟨u₀, rfl⟩
    let Ω_V : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
    let net : MONet Ω_W Ω_U 1 :=
      { M := 1, N := 2, P := 1, m := 1, p := 1
        c := fun _ _ _ ↦ 1, ζ := fun _ ↦ 1, ξ := fun _ _ _ ↦ 1, φ := fun _ _ _ _ ↦ 1
        ρ := fun _ _ _ ↦ 1, θ := fun _ _ ↦ 1, ω := fun _ ↦ 0
        sensorU := fun _ ↦ ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
        sensorW := fun _ ↦ ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩ }
    Real.IsTauberWiener σ ∧ IsContOrBoundedActivation σ ∧
    IsCompact Ω_W ∧ IsCompact W ∧ IsCompact Ω_U ∧ IsCompact U ∧ IsCompact Ω_V ∧
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure μ ∧
    0 < net.N ∧ 0 < net.M ∧ 0 < net.P ∧
    ¬ ∃ Z : Matrix (Fin net.N) (Fin net.N) ℝ,
      Orthonormal ℝ (fun k ↦ (memLp_trunkLinearComb isContOrBoundedActivation_relu
        (isCompact_hypercube 1 1) net (Z k)).toLp _) := by
  have hrelu_eq : NeuralNetwork.relu = Real.relu := funext fun x ↦ by
    rw [NeuralNetwork.relu_def, Real.relu_def, max_comm]
  refine ⟨hrelu_eq ▸ Real.isTauberWiener_relu, isContOrBoundedActivation_relu,
    isCompact_hypercube 1 1, isCompact_singleton, isCompact_hypercube 1 1, isCompact_singleton,
    isCompact_hypercube 1 1, Measure.dirac.isProbabilityMeasure,
    Measure.dirac.isProbabilityMeasure, two_pos, one_pos, one_pos, ?_⟩
  rintro ⟨Z, hZ⟩
  let Ω_V : Set (EuclideanSpace ℝ (Fin 1)) := hypercube 1 1
  have hΩ_V : IsCompact Ω_V := isCompact_hypercube 1 1
  have hvol : (lebesgueOn Ω_V Set.univ).toReal = 2 := by
    rw [lebesgueOn_univ hΩ_V, volume_hypercube_eq 1 (by norm_num)]
    norm_num
  let f : Fin 2 → Lp ℝ 2 (lebesgueOn Ω_V) :=
    fun k ↦ (memLp_trunkLinearComb isContOrBoundedActivation_relu hΩ_V
      ({ M := 1, N := 2, P := 1, m := 1, p := 1
         c := fun _ _ _ ↦ 1, ζ := fun _ ↦ 1, ξ := fun _ _ _ ↦ 1, φ := fun _ _ _ _ ↦ 1
         ρ := fun _ _ _ ↦ 1, θ := fun _ _ ↦ 1, ω := fun _ ↦ 0
         sensorU := fun _ ↦ ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩
         sensorW := fun _ ↦ ⟨0, mem_hypercube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩ } :
        MONet (hypercube 1 1) (hypercube 1 1) 1) (Z k)).toLp _
  have hae : ∀ k : Fin 2, (f k : Ω_V → ℝ) =ᵐ[lebesgueOn Ω_V] fun _ ↦ Z k 0 + Z k 1 := fun k ↦ by
    filter_upwards [(memLp_trunkLinearComb isContOrBoundedActivation_relu hΩ_V _
      (Z k)).coeFn_toLp] with x hx
    rw [hx]
    simp [Fin.sum_univ_two, NeuralNetwork.relu_def]
  have hinner : ∀ i j : Fin 2, ⟪f i, f j⟫_ℝ = (Z i 0 + Z i 1) * (Z j 0 + Z j 1) * 2 :=
    fun i j ↦ by
      rw [MeasureTheory.L2.inner_def]
      have hcongr : (fun x : Ω_V ↦ ⟪f i x, f j x⟫_ℝ) =ᵐ[lebesgueOn Ω_V]
          fun _ : Ω_V ↦ (Z i 0 + Z i 1) * (Z j 0 + Z j 1) := by
        filter_upwards [hae i, hae j] with x hxi hxj
        rw [hxi, hxj, RCLike.inner_apply]; simp [mul_comm]
      rw [integral_congr_ae hcongr, integral_const, smul_eq_mul, Measure.real_def, hvol]
      ring
  have h00 : (Z 0 0 + Z 0 1) * (Z 0 0 + Z 0 1) * 2 = 1 := by
    have h : ⟪f 0, f 0⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp hZ 0 0).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    rwa [hinner 0 0] at h
  have h11 : (Z 1 0 + Z 1 1) * (Z 1 0 + Z 1 1) * 2 = 1 := by
    have h : ⟪f 1, f 1⟫_ℝ = 1 :=
      (orthonormal_iff_ite.mp hZ 1 1).trans (ite_eq_left_iff.mpr fun h ↦ absurd rfl h)
    rwa [hinner 1 1] at h
  have h01 : (Z 0 0 + Z 0 1) * (Z 1 0 + Z 1 1) * 2 = 0 := by
    have h : ⟪f 0, f 1⟫_ℝ = 0 := hZ.2 (by decide : (0 : Fin 2) ≠ 1)
    rwa [hinner 0 1] at h
  nlinarith

/-! ### Section 3: Measurable `L^2` Universal Approximation (Theorem 3.5) -/

private def clampReal (M y : ℝ) : ℝ := max (-M) (min M y)

private lemma continuous_clampReal (M : ℝ) : Continuous (clampReal M) :=
  continuous_const.max (continuous_const.min continuous_id)

private lemma abs_clampReal_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |clampReal M y| ≤ M := by
  rw [abs_le, clampReal]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private lemma abs_sub_clampReal_le {M : ℝ} (hM : 0 ≤ M) (y : ℝ) : |y - clampReal M y| ≤ |y| := by
  rcases le_total y 0 with hy | hy
  · have h1 : clampReal M y ≤ 0 := max_le (by linarith) (min_le_of_right_le hy)
    have h2 : y ≤ clampReal M y :=
      le_max_of_le_right (le_min (by linarith [abs_clampReal_le hM y]) le_rfl)
    rw [abs_of_nonpos (sub_nonpos.mpr h2), abs_of_nonpos hy]; linarith
  · have h1 : 0 ≤ clampReal M y := le_max_of_le_right (le_min hM hy)
    have h2 : clampReal M y ≤ y := max_le (by linarith) (min_le_right _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr h2), abs_of_nonneg hy]; linarith

private lemma clampReal_eq_self_of_abs_le {M y : ℝ} (hy : |y| ≤ M) : clampReal M y = y := by
  rw [abs_le] at hy
  simp only [clampReal, min_eq_right hy.2, max_eq_right hy.1]

private noncomputable def clampContinuousMap {U Ω_V : Type*} [TopologicalSpace U]
    [TopologicalSpace Ω_V] (M : ℝ) : C(U, C(Ω_V, ℝ)) → C(U, C(Ω_V, ℝ)) :=
  ContinuousMap.comp
    ⟨ContinuousMap.comp ⟨clampReal M, continuous_clampReal M⟩,
      ContinuousMap.continuous_postcomp _⟩

private lemma continuous_clampContinuousMap {U Ω_V : Type*} [TopologicalSpace U]
    [TopologicalSpace Ω_V] (M : ℝ) :
    Continuous (clampContinuousMap (U := U) (Ω_V := Ω_V) M) :=
  ContinuousMap.continuous_postcomp _

private lemma exists_monet_l2_approx_core {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    (hσ_act : IsContOrBoundedActivation σ)
    {E_W : Type*} [MetricSpace E_W] {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W)
    {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U] {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {ν : Measure W} [IsProbabilityMeasure ν] {μ : Measure U} [IsProbabilityMeasure μ]
    {G : W → C(U, C(Ω_V, ℝ))} (hG : IsMeasurableL2OperatorFamily ν μ (lebesgueOn Ω_V) G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ net : MONet Ω_W Ω_U d,
      0 < net.M ∧ 0 < net.N ∧ 0 < net.P ∧
      eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) < ENNReal.ofReal ε := by
  classical
  obtain ⟨_, _, _, hG_meas, hG_mem⟩ := isMeasurableL2OperatorFamily_iff.mp hG
  have : CompactSpace Ω_W := isCompact_iff_compactSpace.mp hΩ_W
  have : CompactSpace W := isCompact_iff_compactSpace.mp hW
  have : CompactSpace Ω_U := isCompact_iff_compactSpace.mp hΩ_U
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : CompactSpace Ω_V := isCompact_iff_compactSpace.mp hΩ_V
  have : IsFiniteMeasure (lebesgueOn Ω_V) := isFiniteMeasure_lebesgueOn hΩ_V
  let prodMeas : Measure (W × U × Ω_V) := ν.prod (μ.prod (lebesgueOn Ω_V))
  let gFun : W × U × Ω_V → ℝ := fun p ↦ G p.1 p.2.1 p.2.2
  have hg_mem : MemLp gFun 2 prodMeas := hG_mem
  have hg_sq : Integrable (fun p ↦ (gFun p) ^ 2) prodMeas := hg_mem.integrable_sq
  have hF_meas : ∀ M : ℕ, AEStronglyMeasurable (fun p ↦ (gFun p - clampReal M (gFun p)) ^ 2)
      prodMeas := fun M ↦ by
    have hdiff : AEStronglyMeasurable (fun p ↦ gFun p - clampReal M (gFun p)) prodMeas :=
      hg_mem.aestronglyMeasurable.sub
        ((continuous_clampReal M).comp_aestronglyMeasurable hg_mem.aestronglyMeasurable)
    exact (continuous_pow 2).comp_aestronglyMeasurable hdiff
  have hF_bound : ∀ M : ℕ, ∀ᵐ p ∂prodMeas,
      ‖(gFun p - clampReal M (gFun p)) ^ 2‖ ≤ (gFun p) ^ 2 := fun M ↦
    Filter.Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, ← sq_abs (gFun p)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_sub_clampReal_le (Nat.cast_nonneg M) (gFun p)) 2
  have hF_lim : ∀ᵐ p ∂prodMeas,
      Tendsto (fun M : ℕ ↦ (gFun p - clampReal M (gFun p)) ^ 2) atTop (𝓝 0) :=
    Filter.Eventually.of_forall fun p ↦ by
      refine tendsto_atTop_of_eventually_const (i₀ := ⌈|gFun p|⌉₊) fun M hM ↦ ?_
      have hle : |gFun p| ≤ (M : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hM)
      rw [clampReal_eq_self_of_abs_le hle, sub_self, sq_eq_zero_iff]
  have htend : Tendsto (fun M : ℕ ↦ ∫ p, (gFun p - clampReal M (gFun p)) ^ 2 ∂prodMeas)
      atTop (𝓝 (∫ _ : W × U × Ω_V, (0 : ℝ) ∂prodMeas)) :=
    tendsto_integral_of_dominated_convergence (fun p ↦ (gFun p) ^ 2)
      hF_meas hg_sq hF_bound hF_lim
  rw [integral_zero] at htend
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp htend ((ε / 3) ^ 2) (by positivity)
  let M_nat : ℕ := max 1 M₀
  let M : ℝ := (M_nat : ℝ)
  have hM_pos : 0 < M := by positivity
  have hT1_int_lt : ∫ p, (gFun p - clampReal M (gFun p)) ^ 2 ∂prodMeas < (ε / 3) ^ 2 := by
    have hdist := hM₀ M_nat (le_max_right 1 M₀)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at hdist
    exact hdist
  let gMFun : W × U × Ω_V → ℝ := fun p ↦ clampReal M (gFun p)
  have hdiff_aesm : AEStronglyMeasurable (fun p ↦ gFun p - gMFun p) prodMeas :=
    hg_mem.aestronglyMeasurable.sub
      ((continuous_clampReal M).comp_aestronglyMeasurable hg_mem.aestronglyMeasurable)
  have hdiff_sq_int : Integrable (fun p ↦ (gFun p - gMFun p) ^ 2) prodMeas :=
    hg_sq.mono' (hF_meas M_nat) (hF_bound M_nat)
  have hT1_lt : eLpNorm (fun p ↦ gFun p - gMFun p) 2 prodMeas < ENNReal.ofReal (ε / 3) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hdiff_aesm]
    simp only [ENNReal.toReal_ofNat]
    have hlin : (∫⁻ p, ‖gFun p - gMFun p‖ₑ ^ (2 : ℝ) ∂prodMeas) =
        ENNReal.ofReal (∫ p, (gFun p - gMFun p) ^ 2 ∂prodMeas) := by
      have hcongr : (fun p ↦ ‖gFun p - gMFun p‖ₑ ^ (2 : ℝ)) =
          fun p ↦ ENNReal.ofReal ((gFun p - gMFun p) ^ 2) := by
        ext p
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.rpow_two,
          ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
      rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal hdiff_sq_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
    rw [hlin,
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by norm_num),
      ← Real.sqrt_eq_rpow]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos hε three_pos)).mpr
      (Real.sqrt_lt' (div_pos hε three_pos) |>.mpr hT1_int_lt)
  -- Step 2: Lusin on `G_M`
  let G_M : W → C(U, C(Ω_V, ℝ)) := fun α ↦ clampContinuousMap M (G α)
  have hG_M_meas : Measurable G_M :=
    (continuous_clampContinuousMap M).measurable.comp hG_meas
  have : ν.WeaklyRegular := Measure.WeaklyRegular.of_pseudoMetrizableSpace_of_isFiniteMeasure ν
  let V_vol : ℝ := (lebesgueOn Ω_V Set.univ).toReal
  have hV_vol_nn : 0 ≤ V_vol := ENNReal.toReal_nonneg
  let η : ℝ := min (1 / 2) ((ε / 3) ^ 2 / ((2 * M + 1) ^ 2 * (V_vol + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨W_K, -, hW_K_closed, hW_K_meas, hG_M_cont⟩ :=
    hG_M_meas.exists_isClosed_measure_sdiff_lt_continuousOn MeasurableSet.univ
      (measure_ne_top ν Set.univ) (ENNReal.ofReal_pos.mpr hη_pos).ne'
  -- Step 3: Dugundji extension of `G_M|_{W_K}` into `S_M`
  let S_M : Set C(U, C(Ω_V, ℝ)) := {f | ∀ (u : U) (x : Ω_V), |f u x| ≤ M}
  have hS_M_ne : S_M.Nonempty := ⟨0, fun u x ↦ by simpa using hM_pos.le⟩
  have hS_M_conv : Convex ℝ S_M := fun f hf g hg a b ha hb hab u x ↦ by
    calc |(a • f + b • g) u x|
        = |a * f u x + b * g u x| := rfl
      _ ≤ |a * f u x| + |b * g u x| := abs_add_le _ _
      _ = a * |f u x| + b * |g u x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left (hf u x) ha)
          (mul_le_mul_of_nonneg_left (hg u x) hb)
      _ = M := by nlinarith
  have : LocallyConvexSpace ℝ C(U, C(Ω_V, ℝ)) := NormedSpace.toLocallyConvexSpace' ℝ
  let f_K : C(W_K, S_M) :=
    ⟨fun α ↦ ⟨G_M α.1, fun u x ↦ abs_clampReal_le hM_pos.le (G α.1 u x)⟩,
      (continuousOn_iff_continuous_domRestrict.mp hG_M_cont).subtype_mk _⟩
  obtain ⟨G_tilde_S, hG_tilde_ext, -⟩ :=
    TopologicalSpace.dugundji_extension_of_convex hW_K_closed hS_M_ne hS_M_conv f_K
  let G_tilde : W → C(U, C(Ω_V, ℝ)) := fun α ↦ (G_tilde_S α).1
  have hG_tilde_cont : Continuous G_tilde := continuous_subtype_val.comp G_tilde_S.continuous
  have hG_tilde_eq : ∀ α ∈ W_K, G_tilde α = G_M α := fun α hα ↦ by
    have := DFunLike.congr_fun hG_tilde_ext ⟨α, hα⟩
    exact congrArg Subtype.val this
  have hG_tilde_bdd : ∀ α u x, |G_tilde α u x| ≤ M := fun α u x ↦ (G_tilde_S α).2 u x
  -- Step 4: Theorem 3.4 on `G_tilde`
  let δ_unif : ℝ := min 1 ((ε / 3) / Real.sqrt (V_vol + 1))
  have hδ_pos : 0 < δ_unif := lt_min one_pos (by positivity)
  obtain ⟨net, hM_net, hN_net, hP_net, hunif, -, -⟩ :=
    exists_monet_uniform_approx hσ hΩ_W hW hΩ_U hU hΩ_V hG_tilde_cont hδ_pos
  refine ⟨net, hM_net, hN_net, hP_net, ?_⟩
  let netFun : W × U × Ω_V → ℝ :=
    fun p ↦ net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d))
  let S₁ : Set (W × U × Ω_V) := W_K ×ˢ (Set.univ : Set (U × Ω_V))
  let S₂ : Set (W × U × Ω_V) := (Set.univ \ W_K) ×ˢ (Set.univ : Set (U × Ω_V))
  have hS₁ : MeasurableSet S₁ := hW_K_closed.measurableSet.prod MeasurableSet.univ
  have hS₂ : MeasurableSet S₂ := (MeasurableSet.univ.diff hW_K_closed.measurableSet).prod
    MeasurableSet.univ
  have hsplit : (fun p ↦ gMFun p - netFun p) =
      S₁.indicator (fun p ↦ gMFun p - netFun p) + S₂.indicator (fun p ↦ gMFun p - netFun p) := by
    ext p
    by_cases hp : p.1 ∈ W_K
    · have hp1 : p ∈ S₁ := ⟨hp, Set.mem_univ _⟩
      have hp2 : p ∉ S₂ := fun h ↦ h.1.2 hp
      simp [S₁, S₂, hp1, hp2]
    · have hp1 : p ∉ S₁ := fun h ↦ hp h.1
      have hp2 : p ∈ S₂ := ⟨⟨Set.mem_univ _, hp⟩, Set.mem_univ _⟩
      simp [S₁, S₂, hp1, hp2]
  have hnet_meas : AEStronglyMeasurable netFun prodMeas :=
    (net.measurable_eval hσ_act).aestronglyMeasurable
  have hgM_aesm : AEStronglyMeasurable gMFun prodMeas :=
    (continuous_clampReal M).comp_aestronglyMeasurable hg_mem.aestronglyMeasurable
  have hgM_sub_aesm : AEStronglyMeasurable (fun p ↦ gMFun p - netFun p) prodMeas :=
    hgM_aesm.sub hnet_meas
  have hV_vol_eq : (lebesgueOn Ω_V) Set.univ = ENNReal.ofReal V_vol :=
    (ENNReal.ofReal_toReal (measure_ne_top (lebesgueOn Ω_V) Set.univ)).symm
  have hprod_univ : prodMeas Set.univ = ENNReal.ofReal V_vol := by
    dsimp only [prodMeas]
    rw [← Set.univ_prod_univ, Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
    simp [measure_univ, hV_vol_eq]
  have htwo_inv : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
  have hT2_le : eLpNorm (S₁.indicator (fun p ↦ gMFun p - netFun p)) 2 prodMeas ≤
      ENNReal.ofReal (ε / 3) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS₁.nullMeasurableSet]
    have hae : ∀ᵐ p ∂(prodMeas.restrict S₁), ‖gMFun p - netFun p‖ ≤ δ_unif := by
      rw [ae_restrict_iff' hS₁]
      refine Filter.Eventually.of_forall fun p hp ↦ ?_
      rw [Real.norm_eq_abs]
      have hgm : gMFun p = G_tilde p.1 p.2.1 p.2.2 := by
        dsimp [gMFun, gFun]
        exact congrArg (fun f : C(U, C(Ω_V, ℝ)) ↦ f p.2.1 p.2.2) (hG_tilde_eq p.1 hp.1).symm
      rw [hgm]
      exact (hunif p.1 p.2.1 p.2.2).le
    refine (eLpNorm_le_of_ae_bound hgM_sub_aesm.restrict hae).trans ?_
    rw [htwo_inv]
    have hmeas1 : prodMeas.restrict S₁ Set.univ ≤ ENNReal.ofReal V_vol := by
      rw [Measure.restrict_apply_univ, ← hprod_univ]
      exact measure_mono (Set.subset_univ _)
    calc (prodMeas.restrict S₁ Set.univ) ^ (1 / 2 : ℝ) * ENNReal.ofReal δ_unif
        ≤ (ENNReal.ofReal V_vol) ^ (1 / 2 : ℝ) * ENNReal.ofReal δ_unif := by gcongr
      _ = ENNReal.ofReal (Real.sqrt V_vol * δ_unif) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hV_vol_nn (by norm_num), ← Real.sqrt_eq_rpow,
            ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (ε / 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : Real.sqrt V_vol ≤ Real.sqrt (V_vol + 1) := Real.sqrt_le_sqrt (by linarith)
          calc Real.sqrt V_vol * δ_unif
              ≤ Real.sqrt (V_vol + 1) * ((ε / 3) / Real.sqrt (V_vol + 1)) :=
                mul_le_mul hsq (min_le_right _ _) hδ_pos.le (Real.sqrt_nonneg _)
            _ = ε / 3 := mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by positivity)).ne'
  have hT3_le : eLpNorm (S₂.indicator (fun p ↦ gMFun p - netFun p)) 2 prodMeas ≤
      ENNReal.ofReal (ε / 3) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hS₂.nullMeasurableSet]
    have hae : ∀ᵐ p ∂(prodMeas.restrict S₂), ‖gMFun p - netFun p‖ ≤ 2 * M + 1 :=
      Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_eq_abs]
        have h1 : |gMFun p| ≤ M := abs_clampReal_le hM_pos.le _
        have h2 : |netFun p| ≤ M + δ_unif := by
          have htri := abs_sub_le (netFun p) (G_tilde p.1 p.2.1 p.2.2) 0
          simp only [sub_zero] at htri
          rw [abs_sub_comm (netFun p)] at htri
          linarith [(hunif p.1 p.2.1 p.2.2).le, hG_tilde_bdd p.1 p.2.1 p.2.2]
        have h3 : δ_unif ≤ 1 := min_le_left _ _
        linarith [abs_sub (gMFun p) (netFun p)]
    refine (eLpNorm_le_of_ae_bound hgM_sub_aesm.restrict hae).trans ?_
    rw [htwo_inv]
    have hmeas2 : prodMeas.restrict S₂ Set.univ ≤ ENNReal.ofReal (η * V_vol) := by
      rw [Measure.restrict_apply_univ]
      calc prodMeas S₂ = ν (Set.univ \ W_K) * (μ Set.univ * (lebesgueOn Ω_V) Set.univ) := by
            dsimp only [prodMeas, S₂]
            rw [Measure.prod_prod, ← Set.univ_prod_univ, Measure.prod_prod]
        _ = ν (Set.univ \ W_K) * ENNReal.ofReal V_vol := by simp [measure_univ, hV_vol_eq]
        _ ≤ ENNReal.ofReal η * ENNReal.ofReal V_vol := by gcongr; exact hW_K_meas.le
        _ = ENNReal.ofReal (η * V_vol) := (ENNReal.ofReal_mul hη_pos.le).symm
    calc (prodMeas.restrict S₂ Set.univ) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * M + 1)
        ≤ (ENNReal.ofReal (η * V_vol)) ^ (1 / 2 : ℝ) * ENNReal.ofReal (2 * M + 1) := by gcongr
      _ = ENNReal.ofReal (Real.sqrt (η * V_vol) * (2 * M + 1)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hη_pos.le hV_vol_nn) (by norm_num),
            ← Real.sqrt_eq_rpow, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (ε / 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hηV : η * V_vol ≤ (ε / 3) ^ 2 / (2 * M + 1) ^ 2 := by
            calc η * V_vol
                ≤ ((ε / 3) ^ 2 / ((2 * M + 1) ^ 2 * (V_vol + 1))) * V_vol :=
                  mul_le_mul_of_nonneg_right (min_le_right _ _) hV_vol_nn
              _ = ((ε / 3) ^ 2 / (2 * M + 1) ^ 2) * (V_vol / (V_vol + 1)) := by
                  have h1 : (2 * M + 1) ≠ 0 := by positivity
                  have h2 : V_vol + 1 ≠ 0 := by positivity
                  field_simp
              _ ≤ ((ε / 3) ^ 2 / (2 * M + 1) ^ 2) * 1 := by
                  gcongr; exact (div_le_one (by linarith)).mpr (by linarith)
              _ = (ε / 3) ^ 2 / (2 * M + 1) ^ 2 := mul_one _
          calc Real.sqrt (η * V_vol) * (2 * M + 1)
              ≤ Real.sqrt ((ε / 3) ^ 2 / (2 * M + 1) ^ 2) * (2 * M + 1) :=
                mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hηV) (by positivity)
            _ = ((ε / 3) / (2 * M + 1)) * (2 * M + 1) := by
                rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity),
                  Real.sqrt_sq (by positivity)]
            _ = ε / 3 := div_mul_cancel₀ _ (by positivity)
  have hT2_full : eLpNorm (fun p ↦ gMFun p - netFun p) 2 prodMeas ≤
      ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) := by
    rw [hsplit]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hT2_le hT3_le)
  have hT2_ne_top : eLpNorm (fun p ↦ gMFun p - netFun p) 2 prodMeas ≠ ⊤ :=
    ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hT2_full
  have htri : (fun p ↦ G p.1 p.2.1 p.2.2 -
        net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d))) =
      (fun p ↦ gFun p - gMFun p) + (fun p ↦ gMFun p - netFun p) := by
    ext p; simp [gFun, gMFun, netFun]
  rw [htri]
  calc eLpNorm ((fun p ↦ gFun p - gMFun p) + (fun p ↦ gMFun p - netFun p)) 2 prodMeas
      ≤ eLpNorm (fun p ↦ gFun p - gMFun p) 2 prodMeas +
          eLpNorm (fun p ↦ gMFun p - netFun p) 2 prodMeas := eLpNorm_add_le (by norm_num)
    _ < ENNReal.ofReal (ε / 3) + (ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3)) :=
        ENNReal.add_lt_add_of_lt_of_le hT2_ne_top hT1_lt hT2_full
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- **Theorem 3.5** (`\label{thm:mainResult:universalApproximationII}`, `MONet` form):
under Assumptions `A.1`, `A.2`, `S.1`–`S.3`, `M.1`–`M.2`, `O.1`, and `O.3`, for every `ε > 0`
there exists a `MONet` whose `L^2(ν × μ × lebesgueOn Ω_V)` approximation error to `G` is finite
and strictly less than `ε`. -/
theorem exists_monet_l2_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    (hσ_act : IsContOrBoundedActivation σ)
    {E_W : Type*} [MetricSpace E_W] {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W)
    {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U] {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {ν : Measure W} [IsProbabilityMeasure ν] {μ : Measure U} [IsProbabilityMeasure μ]
    {G : W → C(U, C(Ω_V, ℝ))} (hG : IsMeasurableL2OperatorFamily ν μ (lebesgueOn Ω_V) G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ net : MONet Ω_W Ω_U d,
      0 < net.M ∧ 0 < net.N ∧ 0 < net.P ∧
      MemLp (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) ∧
      eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) < ENNReal.ofReal ε ∧
      (eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V)))).toReal < ε := by
  obtain ⟨net, hM, hN, hP, hlt⟩ :=
    exists_monet_l2_approx_core hσ hσ_act hΩ_W hW hΩ_U hU hΩ_V hG hε
  refine ⟨net, hM, hN, hP,
    (isMeasurableL2OperatorFamily_iff.mp hG).2.2.2.2.sub (net.memLp_eval hW hU hΩ_V ν μ hσ_act),
    hlt, ?_⟩
  simpa [ENNReal.toReal_ofReal hε.le] using
    (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hlt)

/-- **Theorem 3.5** (`\label{thm:mainResult:universalApproximationII}`, `ScalarClippedMONet`
form matching Definition 3.1 with univariate ReLU post-processors `γ_{ki}`): under Assumptions
`A.1`, `A.2`, `S.1`–`S.3`, `M.1`–`M.2`, `O.1`, and `O.3`, for every `ε > 0` there exists a
`ScalarClippedMONet` whose `L^2(ν × μ × lebesgueOn Ω_V)` approximation error to `G` is finite and
strictly less than `ε`. -/
theorem exists_scalarClippedMONet_l2_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    (hσ_act : IsContOrBoundedActivation σ)
    {E_W : Type*} [MetricSpace E_W] {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W)
    {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U] {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {ν : Measure W} [IsProbabilityMeasure ν] {μ : Measure U} [IsProbabilityMeasure μ]
    {G : W → C(U, C(Ω_V, ℝ))} (hG : IsMeasurableL2OperatorFamily ν μ (lebesgueOn Ω_V) G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ net : ScalarClippedMONet Ω_W Ω_U d,
      0 < net.base.M ∧ 0 < net.base.N ∧ 0 < net.base.P ∧
      MemLp (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) ∧
      eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) < ENNReal.ofReal ε ∧
      (eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V)))).toReal < ε := by
  obtain ⟨mnet, hM, hN, hP, hmem, hlt, hreal⟩ :=
    exists_monet_l2_approx hσ hσ_act hΩ_W hW hΩ_U hU hΩ_V hG hε
  let net : ScalarClippedMONet Ω_W Ω_U d :=
    { base := mnet, γNet := fun _ _ ↦ ANN.idRelu₁
      hin := fun _ _ ↦ ANN.inDim_idRelu₁, hout := fun _ _ ↦ ANN.outDim_idRelu₁ }
  have heval : ∀ (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      net.eval σ α u x = mnet.eval σ α u x := fun α u x ↦ by
    rw [ScalarClippedMONet.eval_apply, MONet.eval_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1; rw [ANN.realizeAt_apply]
    exact congrFun (ANN.realize_idRelu₁
      (castVec ANN.inDim_idRelu₁ ![mnet.paramEval σ k i α]))
      (Fin.cast ANN.outDim_idRelu₁.symm 0)
  refine ⟨net, hM, hN, hP, ?_⟩
  simp_rw [heval]
  exact ⟨hmem, hlt, hreal⟩

/-- **Theorem 3.5** (`\label{thm:mainResult:universalApproximationII}`, `ShallowMNO` form matching
Definition 3.3): under Assumptions `A.1`, `A.2`, `S.1`–`S.3`, `M.1`–`M.2`, `O.1`, and `O.3`, for
every `ε > 0` there exists a `ShallowMNO` with `0 < net.P`, `H p = 1`, and `γNet p = ANN.idRelu₁`
whose `L^2(ν × μ × lebesgueOn Ω_V)` approximation error to `G` is finite and strictly less than
`ε`. -/
theorem exists_shallowMNO_l2_approx {σ : ℝ → ℝ} (hσ : Real.IsTauberWiener σ)
    (hσ_act : IsContOrBoundedActivation σ)
    {E_W : Type*} [MetricSpace E_W] {Ω_W : Set E_W} (hΩ_W : IsCompact Ω_W)
    {W : Set C(Ω_W, ℝ)} (hW : IsCompact W)
    {E_U : Type*} [MetricSpace E_U] {Ω_U : Set E_U} (hΩ_U : IsCompact Ω_U)
    {U : Set C(Ω_U, ℝ)} (hU : IsCompact U)
    {d : ℕ} {Ω_V : Set (EuclideanSpace ℝ (Fin d))} (hΩ_V : IsCompact Ω_V)
    {ν : Measure W} [IsProbabilityMeasure ν] {μ : Measure U} [IsProbabilityMeasure μ]
    {G : W → C(U, C(Ω_V, ℝ))} (hG : IsMeasurableL2OperatorFamily ν μ (lebesgueOn Ω_V) G)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ net : ShallowMNO Ω_W Ω_U d,
      0 < net.P ∧ (∀ p, 0 < net.H p) ∧ (∀ p, net.γNet p = ANN.idRelu₁) ∧
      MemLp (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) ∧
      eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V))) < ENNReal.ofReal ε ∧
      (eLpNorm (fun p : W × U × Ω_V ↦
        G p.1 p.2.1 p.2.2 - net.eval σ p.1.1 p.2.1.1 (p.2.2 : EuclideanSpace ℝ (Fin d)))
        2 (ν.prod (μ.prod (lebesgueOn Ω_V)))).toReal < ε := by
  obtain ⟨mnet, hM, hN, -, hmem, hlt, hreal⟩ :=
    exists_monet_l2_approx hσ hσ_act hΩ_W hW hΩ_U hU hΩ_V hG hε
  let net : ShallowMNO Ω_W Ω_U d :=
    { P := mnet.N * mnet.M
      H := fun _ ↦ 1
      m := mnet.m
      pSens := mnet.p
      qWidth := fun _ ↦ mnet.P
      c := fun p ↦ mnet.c (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      φ := fun p ↦ mnet.φ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      ρ := fun p ↦ mnet.ρ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      γNet := fun _ ↦ ANN.idRelu₁
      hin := fun _ ↦ ANN.inDim_idRelu₁
      hout := fun _ ↦ ANN.outDim_idRelu₁
      ξ := fun p _ ↦ mnet.ξ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      θ := fun p _ ↦ mnet.θ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
      ω := fun p _ ↦ mnet.ω (finProdFinEquiv.symm p).1
      ζ := fun p _ ↦ mnet.ζ (finProdFinEquiv.symm p).1
      sensorU := mnet.sensorU
      sensorW := mnet.sensorW }
  have hid : ∀ r : ℝ,
      ANN.idRelu₁.realizeAt relu ANN.inDim_idRelu₁ ANN.outDim_idRelu₁ ![r] 0 = r :=
    fun r ↦ by
      rw [ANN.realizeAt_apply]
      exact congrFun (ANN.realize_idRelu₁
        (castVec ANN.inDim_idRelu₁ ![r]))
        (Fin.cast ANN.outDim_idRelu₁.symm 0)
  have heval : ∀ (α : Ω_W → ℝ) (u : Ω_U → ℝ) (x : EuclideanSpace ℝ (Fin d)),
      net.eval σ α u x = mnet.eval σ α u x := fun α u x ↦ by
    rw [ShallowMNO.eval_apply, MONet.eval_apply]
    dsimp only [net]
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.sum_univ_one]
    simp only [Equiv.symm_apply_apply, MONet.trunkEval_apply, MONet.branchEval_apply,
      MONet.paramEval_apply]
    rw [hid]
    ring
  refine ⟨net, Nat.mul_pos hN hM, fun _ ↦ one_pos, fun _ ↦ rfl, ?_⟩
  simp_rw [heval]
  exact ⟨hmem, hlt, hreal⟩

end Papers.arxiv_2510_25379
