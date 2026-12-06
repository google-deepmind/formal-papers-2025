module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinyue Cheng, Yalu Feng, "Concentration and
   relevant properties of Finsler metric measure manifolds", arXiv:2512.00703,
   https://arxiv.org/abs/2512.00703v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Finsler.WeightedRicci
public import Papers.arxiv_2512_00703.BakryLedouxConcentration
public import Papers.arxiv_2512_00703.FirstEigenvalue
import PaperLib.Geometry.Finsler.ComparisonPillars
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Geometry.Manifold.Instances.Sphere

/-!
# Cheng-Type Upper Bound for the First Closed Eigenvalue on Finsler Manifolds

This module formalizes the diameter of a closed smooth Finsler manifold, its attainment,
positivity in dimension `n ≥ 1`, and intermediate-distance realization, derives the Cheng-type
upper bound on the first closed eigenvalue `λ₁(M)` in terms of dimension `n ≥ 2`, distortion
bound `|τ| ≤ a`, weighted Ricci lower bound `Ric_∞ ≥ K`, and manifold diameter `D` (together with
its scale-invariant `Ric_∞ ≥ 0` specialization), and instantiates all hypotheses and conclusions
of Section 6 unconditionally on the round unit `2`-sphere `S² ⊂ ℝ³`.

## Axiom disclosure

The ball-volume comparison step and Cheng-type eigenvalue upper bounds
(`one_le_mul_measureReal_finslerForwardBall`, `one_le_mul_measureReal_finslerBackwardBall`,
`firstClosedEigenvalue_le_of_half_le_forwardBall`,
`firstClosedEigenvalue_le_of_forwardBall_lt_half`,
`firstClosedEigenvalue_le_chengEigenvalueConst`,
`firstClosedEigenvalue_le_chengNonnegEigenvalueConst`, and their `S²` eigenvalue upper-bound
specializations) depend on the external relative ball-volume comparison corollary
`PaperLib.FinslerGeometry.cheng_feng_forwardBall_volume_comparison` (deduced from the megatheorem
`PaperLib.FinslerGeometry.ohta_needle_decomposition`; cf. G. Wei and W. Wylie, *J. Differential
Geom.* 83 (2009), 377–405, Theorem 4.1; X. Cheng and Y. Feng, *J. Geom. Anal.* 34 (2024), Article
127, Propositions 3.2 and 3.3) in addition to standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`). All manifold-diameter results in Section 1 and the positivity and exponential
concentration witnesses on `S²` hold under standard Lean axioms alone.

## Main declarations & source correspondence (`arXiv:2512.00703v1`)

* `finslerManifoldDiam`, `exists_finslerDist_eq_finslerManifoldDiam`, `finslerManifoldDiam_pos`,
  `exists_finslerDist_eq_three_quarters_diam` — diameter `D = sup_{x, z ∈ M} d_F(x, z)` and
  attainment (§6, lines 760 and 772).
* `chengCaseOneConst`, `chengEigenvalueConst`, `chengNonnegEigenvalueConst` — explicit constants
  `C(n, a, K, D)` and `C(n, a)` (§6, lines 764, 789, and 799).
* `firstClosedEigenvalue_le_of_half_le_forwardBall`,
  `firstClosedEigenvalue_le_of_forwardBall_lt_half`,
  `firstClosedEigenvalue_le_chengEigenvalueConst`,
  `firstClosedEigenvalue_le_chengNonnegEigenvalueConst` — Theorem 6.3 (§6, lines 759–800).
* `unitTwoSphere_section6_joint_witness` — unconditional joint instantiation of Section 6 on `S²`.

## Formalization Notes (`arXiv:2512.00703v1`)

Theorem 6.3 (`arXiv:2512.00703v1`, §6, lines 759–800) states Cheng-type upper bounds
`λ₁(M) ≤ C(n, a, K, D) / D²` with explicit denominator `√(n - 1)` in `C(n, a, K, D)` and via
the Cheng–Feng relative ball-volume comparison (`n ≥ 2`), without explicitly stating `2 ≤ n` in
the theorem statement. When `n = 0`, `D = 0`, and when `n = 1` (e.g. `S¹`), `√(n - 1) = 0`, causing
`√(|K| / (n - 1))` and `D √|K| / (√(n - 1) log 2)` to divide by zero and lose `|K|` dependence.
Accordingly, `firstClosedEigenvalue_le_chengEigenvalueConst` and
`firstClosedEigenvalue_le_chengNonnegEigenvalueConst` require `(hn : 2 ≤ n)`. See
`Papers.arxiv_2512_00703.thm_6_3_circle_dim_one_degeneracy` (`Counterexamples.lean`) and
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_00703

open Filter Function MeasureTheory Metric Module Set Topology FinslerGeometry
open scoped ContDiff ENNReal Manifold Topology

/-! ### 1. Finsler manifold diameter, attainment, positivity, and full-manifold balls -/

/-- Diameter `D = sup {d_F(x, z) | x, z ∈ M}` of a Finsler manifold `(M, F)`. -/
noncomputable def finslerManifoldDiam (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) : ℝ :=
  sSup {finslerDist n F x z | (x : M) (z : M)}

theorem finslerManifoldDiam_def (n : ℕ) {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    finslerManifoldDiam n F = sSup {finslerDist n F x z | (x : M) (z : M)} := by
  rfl

section ManifoldDiameter
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

private lemma finslerDist_set_eq_range (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    {finslerDist n F x z | (x : M) (z : M)} = Set.range (Function.uncurry (finslerDist n F)) := by
  ext r
  simp [Function.uncurry, Prod.exists]

/-- When `M` is nonempty, `{finslerDist n F x z | x, z : M}` is nonempty. -/
theorem nonempty_finslerDist_set [Nonempty M] (F : Π x : M, TangentSpace (𝓡 n) x → ℝ) :
    {finslerDist n F x z | (x : M) (z : M)}.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact ⟨finslerDist n F x₀ x₀, x₀, x₀, rfl⟩

/-- On a compact preconnected smooth Finsler manifold, `{finslerDist n F x z | x, z}` is bounded
above. -/
theorem bddAbove_finslerDist_set [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    BddAbove {finslerDist n F x z | (x : M) (z : M)} := by
  rw [finslerDist_set_eq_range]
  exact (isCompact_range (continuous_finslerDist hF)).bddAbove

/-- Every pairwise Finsler distance on a compact preconnected smooth Finsler manifold is bounded
above by `finslerManifoldDiam n F`. -/
theorem finslerDist_le_finslerManifoldDiam [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (x z : M) : finslerDist n F x z ≤ finslerManifoldDiam n F :=
  le_csSup (bddAbove_finslerDist_set hF) ⟨x, z, rfl⟩

/-- Nonnegativity of `finslerManifoldDiam n F` on a nonempty compact preconnected smooth Finsler
manifold. -/
theorem finslerManifoldDiam_nonneg [CompactSpace M] [PreconnectedSpace M] [Nonempty M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    0 ≤ finslerManifoldDiam n F := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  exact (finslerDist_nonneg F x₀ x₀).trans (finslerDist_le_finslerManifoldDiam hF x₀ x₀)

/-- On a nonempty compact preconnected smooth Finsler manifold, there exist points `x₀, z₀ : M`
attaining `finslerDist n F x₀ z₀ = finslerManifoldDiam n F`. -/
theorem exists_finslerDist_eq_finslerManifoldDiam [CompactSpace M]
    [PreconnectedSpace M] [Nonempty M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) :
    ∃ x₀ z₀ : M, finslerDist n F x₀ z₀ = finslerManifoldDiam n F := by
  obtain ⟨⟨x₀, z₀⟩, -, hmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (continuous_finslerDist hF).continuousOn
  refine ⟨x₀, z₀, le_antisymm (finslerDist_le_finslerManifoldDiam hF x₀ z₀) ?_⟩
  rw [finslerManifoldDiam_def]
  refine csSup_le (nonempty_finslerDist_set F) ?_
  rintro _ ⟨x, z, rfl⟩
  exact hmax (mem_univ (x, z))

/-- On a nonempty compact preconnected Hausdorff smooth Finsler manifold of dimension `1 ≤ n`, the
Finsler diameter `finslerManifoldDiam n F` is strictly positive. -/
theorem finslerManifoldDiam_pos (hn : 1 ≤ n) [T2Space M] [CompactSpace M] [PreconnectedSpace M]
    [Nonempty M] [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    (hF : IsFinslerStructure n F) : 0 < finslerManifoldDiam n F := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have hx₀_tgt : e x₀ ∈ e.target := e.map_source (mem_chart_source _ x₀)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x₀) hx₀_tgt
  let i₀ : Fin n := ⟨0, hn⟩
  let v : EuclideanSpace ℝ (Fin n) := (δ / 2) • EuclideanSpace.single i₀ (1 : ℝ)
  have hv_norm : ‖v‖ = δ / 2 := by
    simp [v, norm_smul, Real.norm_of_nonneg (half_pos hδ_pos).le]
  have hy_mem : e x₀ + v ∈ e.target := hball (by
    rw [mem_ball, dist_self_add_left, hv_norm]
    exact half_lt_self hδ_pos)
  let z₀ : M := e.symm (e x₀ + v)
  have hne : x₀ ≠ z₀ := fun heq ↦ by
    have h1 : e z₀ = e x₀ + v := e.right_inv hy_mem
    rw [← heq] at h1
    have hv0 : v = 0 := add_eq_left.mp h1.symm
    rw [hv0, norm_zero] at hv_norm
    linarith [half_pos hδ_pos]
  have hd_pos : 0 < finslerDist n F x₀ z₀ :=
    lt_of_le_of_ne (finslerDist_nonneg F x₀ z₀)
      (Ne.symm ((finslerDist_eq_zero_iff hF).not.mpr hne))
  exact hd_pos.trans_le (finslerDist_le_finslerManifoldDiam hF x₀ z₀)

/-- If `finslerDist n F x₀ z₀ = finslerManifoldDiam n F` on a preconnected smooth Finsler
manifold, connectedness yields `z : M` with
`finslerDist n F x₀ z = 3 * finslerManifoldDiam n F / 4`. -/
theorem exists_finslerDist_eq_three_quarters_diam [PreconnectedSpace M] [IsManifold (𝓡 n) ∞ M]
    {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F) {x₀ z₀ : M}
    (hdiam : finslerDist n F x₀ z₀ = finslerManifoldDiam n F) :
    ∃ z : M, finslerDist n F x₀ z = 3 * finslerManifoldDiam n F / 4 := by
  have hD_nn : 0 ≤ finslerManifoldDiam n F := hdiam ▸ finslerDist_nonneg F x₀ z₀
  have hcont : Continuous (fun w : M ↦ finslerDist n F x₀ w) :=
    (continuous_finslerDist hF).comp (continuous_const.prodMk continuous_id)
  have hmem : 3 * finslerManifoldDiam n F / 4 ∈
      Icc (finslerDist n F x₀ x₀) (finslerDist n F x₀ z₀) := by
    rw [finslerDist_self hF, hdiam]
    exact ⟨by linarith, by linarith⟩
  exact intermediate_value_univ x₀ z₀ hcont hmem

/-- For any radius `R > finslerManifoldDiam n F`, every forward Finsler ball of radius `R` covers
`Set.univ`. -/
theorem finslerForwardBall_eq_univ_of_gt_diam [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (z : M) {R : ℝ} (hR : finslerManifoldDiam n F < R) :
    finslerForwardBall n F z R = Set.univ :=
  eq_univ_of_forall fun w ↦ mem_finslerForwardBall.mpr
    ((finslerDist_le_finslerManifoldDiam hF z w).trans_lt hR)

/-- For any radius `R > finslerManifoldDiam n F`, every backward Finsler ball of radius `R` covers
`Set.univ`. -/
theorem finslerBackwardBall_eq_univ_of_gt_diam [CompactSpace M] [PreconnectedSpace M]
    [IsManifold (𝓡 n) ∞ M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    (z : M) {R : ℝ} (hR : finslerManifoldDiam n F < R) :
    finslerBackwardBall n F z R = Set.univ :=
  eq_univ_of_forall fun w ↦ mem_finslerBackwardBall.mpr
    ((finslerDist_le_finslerManifoldDiam hF w z).trans_lt hR)

end ManifoldDiameter

/-! ### 2. Explicit Cheng-type constants and eigenvalue upper bounds -/

/-- Explicit prefactor `32 (n + 4a)² (2 + D √|K| / (√(n - 1) log 2))²` for the large-forward-ball
branch (`1 / 2 ≤ 𝔪(B_x⁺(D / 4))`). -/
noncomputable def chengCaseOneConst (n : ℕ) (a K D : ℝ) : ℝ :=
  32 * ((n : ℝ) + 4 * a) ^ 2 *
    (2 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2

theorem chengCaseOneConst_def :
    chengCaseOneConst = fun (n : ℕ) (a K D : ℝ) ↦
      32 * ((n : ℝ) + 4 * a) ^ 2 *
        (2 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 := by
  rfl

@[simp, grind =]
theorem chengCaseOneConst_apply (n : ℕ) (a K D : ℝ) :
    chengCaseOneConst n a K D =
      32 * ((n : ℝ) + 4 * a) ^ 2 *
        (2 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 := by
  rfl

/-- Explicit prefactor `128 (n + 4a)² (3 + D √|K| / (√(n - 1) log 2))²` for the Cheng-type upper
bound on the first closed eigenvalue `λ₁(M)`. -/
noncomputable def chengEigenvalueConst (n : ℕ) (a K D : ℝ) : ℝ :=
  128 * ((n : ℝ) + 4 * a) ^ 2 *
    (3 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2

theorem chengEigenvalueConst_def :
    chengEigenvalueConst = fun (n : ℕ) (a K D : ℝ) ↦
      128 * ((n : ℝ) + 4 * a) ^ 2 *
        (3 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 := by
  rfl

@[simp, grind =]
theorem chengEigenvalueConst_apply (n : ℕ) (a K D : ℝ) :
    chengEigenvalueConst n a K D =
      128 * ((n : ℝ) + 4 * a) ^ 2 *
        (3 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 := by
  rfl

/-- Scale-invariant prefactor `1152 (n + 4a)²` obtained from `chengEigenvalueConst` at `K = 0`. -/
noncomputable def chengNonnegEigenvalueConst (n : ℕ) (a : ℝ) : ℝ :=
  1152 * ((n : ℝ) + 4 * a) ^ 2

theorem chengNonnegEigenvalueConst_def :
    chengNonnegEigenvalueConst = fun (n : ℕ) (a : ℝ) ↦ 1152 * ((n : ℝ) + 4 * a) ^ 2 := by
  rfl

@[simp, grind =]
theorem chengNonnegEigenvalueConst_apply (n : ℕ) (a : ℝ) :
    chengNonnegEigenvalueConst n a = 1152 * ((n : ℝ) + 4 * a) ^ 2 := by
  rfl

/-- At `K = 0`, `chengEigenvalueConst n a 0 D` simplifies to `chengNonnegEigenvalueConst n a`. -/
theorem chengEigenvalueConst_zero_K (n : ℕ) (a D : ℝ) :
    chengEigenvalueConst n a 0 D = chengNonnegEigenvalueConst n a := by
  rw [chengEigenvalueConst_apply, chengNonnegEigenvalueConst_apply, abs_zero, Real.sqrt_zero,
    mul_zero, zero_div, add_zero]
  ring

/-- For `0 ≤ D`, `chengCaseOneConst n a K D ≤ chengEigenvalueConst n a K D`. -/
theorem chengCaseOneConst_le_chengEigenvalueConst (n : ℕ) (a K : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    chengCaseOneConst n a K D ≤ chengEigenvalueConst n a K D := by
  rw [chengCaseOneConst_apply, chengEigenvalueConst_apply]
  have hterm_nn : 0 ≤ D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2) :=
    div_nonneg (mul_nonneg hD (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_pos one_lt_two).le)
  have hsq_le : (2 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 ≤
      (3 + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) (by linarith) 2
  nlinarith [sq_nonneg ((n : ℝ) + 4 * a)]

private lemma measureReal_compl_eq_one_sub {α : Type*} [MeasurableSpace α] (𝔪 : Measure α)
    [IsProbabilityMeasure 𝔪] {s : Set α} (hs : MeasurableSet s) :
    𝔪.real sᶜ = 1 - 𝔪.real s := by
  have h := congrArg ENNReal.toReal (measure_add_measure_compl (μ := 𝔪) hs)
  rw [measure_univ, ENNReal.toReal_one,
    ENNReal.toReal_add (measure_ne_top 𝔪 s) (measure_ne_top 𝔪 sᶜ),
    ← measureReal_def, ← measureReal_def] at h
  linarith

section ChengEigenvalueComparison
variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M]

private lemma abs_manifoldDistortion_le_all {F : Π x : M, TangentSpace (𝓡 n) x → ℝ}
    {𝔪 : Measure M} {a : ℝ} (ha : 0 ≤ a)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a)
    (p : M) (v : TangentSpace (𝓡 n) p) :
    |manifoldDistortion n F 𝔪 p v| ≤ a := by
  by_cases hv : v = 0
  · subst hv
    simpa using ha
  · exact hτ p v hv

/-- Forward-ball volume lower bound at diameter scale `D = finslerManifoldDiam n F`, obtained by
letting `R → D⁺` in relative forward ball-volume comparison. -/
theorem one_le_mul_measureReal_finslerForwardBall (hn : 2 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K a : ℝ} (ha : 0 ≤ a) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a)
    (p : M) {r : ℝ} (hr : 0 < r) (hrD : r ≤ finslerManifoldDiam n F) :
    1 ≤ (finslerManifoldDiam n F / r) ^ ((n : ℝ) + 4 * a) *
      Real.exp (finslerManifoldDiam n F * ((n : ℝ) + 4 * a) *
        Real.sqrt (|K| / ((n : ℝ) - 1))) *
      𝔪.real (finslerForwardBall n F p r) := by
  set D := finslerManifoldDiam n F
  set q := (n : ℝ) + 4 * a
  set s := Real.sqrt (|K| / ((n : ℝ) - 1))
  have hD_pos : 0 < D := lt_of_lt_of_le hr hrD
  have hdist := abs_manifoldDistortion_le_all ha hτ
  let g : ℝ → ℝ := fun R ↦
    (R / r) ^ q * Real.exp (R * q * s) * 𝔪.real (finslerForwardBall n F p r)
  have hg_cont : ContinuousAt g D := by
    refine (((continuous_id.div_const r).continuousAt.rpow_const
      (Or.inl (div_pos hD_pos hr).ne')).mul ?_).mul continuousAt_const
    exact (Real.continuous_exp.comp ((continuous_id.mul continuous_const).mul
      continuous_const)).continuousAt
  have hev : ∀ᶠ R : ℝ in 𝓝[>] D, 1 ≤ g R := by
    refine eventually_nhdsWithin_of_forall fun R (hR : D < R) ↦ ?_
    have hcmp := PaperLib.FinslerGeometry.cheng_feng_forwardBall_volume_comparison_of_compact
      hn hF h𝔪 ha hdist hRic p hr (hrD.trans hR.le)
    rw [finslerForwardBall_eq_univ_of_gt_diam hF p hR, measure_univ] at hcmp
    have hfac_nn : 0 ≤ (R / r) ^ q * Real.exp (R * q * s) :=
      mul_nonneg (Real.rpow_nonneg (div_pos (hD_pos.trans hR) hr).le q) (Real.exp_nonneg _)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top 𝔪 _)) hcmp
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_nn,
      ← measureReal_def] at hto
  exact ge_of_tendsto (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hev

/-- Backward-ball volume lower bound at diameter scale `D = finslerManifoldDiam n F`, obtained by
letting `R → D⁺` in relative backward ball-volume comparison. -/
theorem one_le_mul_measureReal_finslerBackwardBall (hn : 2 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K a : ℝ} (ha : 0 ≤ a) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a)
    (p : M) {r : ℝ} (hr : 0 < r) (hrD : r ≤ finslerManifoldDiam n F) :
    1 ≤ (finslerManifoldDiam n F / r) ^ ((n : ℝ) + 4 * a) *
      Real.exp (finslerManifoldDiam n F * ((n : ℝ) + 4 * a) *
        Real.sqrt (|K| / ((n : ℝ) - 1))) *
      𝔪.real (finslerBackwardBall n F p r) := by
  set D := finslerManifoldDiam n F
  set q := (n : ℝ) + 4 * a
  set s := Real.sqrt (|K| / ((n : ℝ) - 1))
  have hD_pos : 0 < D := lt_of_lt_of_le hr hrD
  have hdist := abs_manifoldDistortion_le_all ha hτ
  let g : ℝ → ℝ := fun R ↦
    (R / r) ^ q * Real.exp (R * q * s) * 𝔪.real (finslerBackwardBall n F p r)
  have hg_cont : ContinuousAt g D := by
    refine (((continuous_id.div_const r).continuousAt.rpow_const
      (Or.inl (div_pos hD_pos hr).ne')).mul ?_).mul continuousAt_const
    exact (Real.continuous_exp.comp ((continuous_id.mul continuous_const).mul
      continuous_const)).continuousAt
  have hev : ∀ᶠ R : ℝ in 𝓝[>] D, 1 ≤ g R := by
    refine eventually_nhdsWithin_of_forall fun R (hR : D < R) ↦ ?_
    have hcmp := PaperLib.FinslerGeometry.cheng_feng_backwardBall_volume_comparison_of_compact
      hn hF h𝔪 ha hdist hRic p hr (hrD.trans hR.le)
    rw [finslerBackwardBall_eq_univ_of_gt_diam hF p hR, measure_univ] at hcmp
    have hfac_nn : 0 ≤ (R / r) ^ q * Real.exp (R * q * s) :=
      mul_nonneg (Real.rpow_nonneg (div_pos (hD_pos.trans hR) hr).le q) (Real.exp_nonneg _)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top 𝔪 _)) hcmp
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal hfac_nn,
      ← measureReal_def] at hto
  exact ge_of_tendsto (hg_cont.tendsto.mono_left nhdsWithin_le_nhds) hev

private lemma eigenvalue_le_of_dyadic_exp_bound (hn : 2 ≤ n) {a K D lam mb : ℝ}
    (ha : 0 ≤ a) (hD : 0 < D) (hlam_nn : 0 ≤ lam) (k : ℕ)
    (hmb_le : mb ≤ Real.exp (-(D / (2 : ℝ) ^ k) * Real.sqrt lam * (Real.log 2 / Real.sqrt 2)))
    (hvol : 1 ≤ ((2 : ℝ) ^ k) ^ ((n : ℝ) + 4 * a) *
      Real.exp (D * ((n : ℝ) + 4 * a) * Real.sqrt (|K| / ((n : ℝ) - 1))) * mb) :
    lam ≤ (((2 : ℝ) ^ k) ^ 2 * 2 * ((n : ℝ) + 4 * a) ^ 2 *
      ((k : ℝ) + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2) / D ^ 2 := by
  set q := (n : ℝ) + 4 * a
  set s := Real.sqrt (|K| / ((n : ℝ) - 1))
  have hq_pos : 0 < q := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    dsimp [q]; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hpow_pos : 0 < (2 : ℝ) ^ k := pow_pos zero_lt_two k
  let E_lam := (D / (2 : ℝ) ^ k) * Real.sqrt lam * (Real.log 2 / Real.sqrt 2)
  have hrpow_eq : ((2 : ℝ) ^ k) ^ q = Real.exp (q * ((k : ℝ) * Real.log 2)) := by
    rw [Real.rpow_def_of_pos hpow_pos, Real.log_pow, mul_comm]
  have hexp_bound : Real.exp E_lam ≤
      Real.exp (q * ((k : ℝ) * Real.log 2) + D * q * s) := by
    rw [Real.exp_add, ← hrpow_eq]
    have hfac_pos : 0 < ((2 : ℝ) ^ k) ^ q * Real.exp (D * q * s) :=
      mul_pos (Real.rpow_pos_of_pos hpow_pos q) (Real.exp_pos _)
    have h1 : mb * Real.exp E_lam ≤ 1 := by
      have hmb_le' : mb ≤ Real.exp (-E_lam) :=
        hmb_le.trans_eq (by congr 1; dsimp [E_lam]; ring)
      calc
        mb * Real.exp E_lam ≤ Real.exp (-E_lam) * Real.exp E_lam :=
          mul_le_mul_of_nonneg_right hmb_le' (Real.exp_nonneg _)
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h2 := mul_le_mul_of_nonneg_left h1 hfac_pos.le
    rw [mul_one, ← mul_assoc] at h2
    exact (one_mul (Real.exp E_lam)).symm.trans_le
      ((mul_le_mul_of_nonneg_right hvol (Real.exp_nonneg _)).trans h2)
  have hlin : E_lam ≤ q * ((k : ℝ) * Real.log 2 + D * s) := by
    have h := Real.exp_le_exp.mp hexp_bound
    linarith [show q * ((k : ℝ) * Real.log 2) + D * q * s = q * ((k : ℝ) * Real.log 2 + D * s)
      by ring]
  have hs_eq : D * s / Real.log 2 =
      D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2) := by
    dsimp [s]
    rw [Real.sqrt_div (abs_nonneg K)]
    ring
  have hsqrt_le : Real.sqrt lam ≤
      ((2 : ℝ) ^ k * Real.sqrt 2 * q *
        ((k : ℝ) + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2))) / D := by
    have hcoef_pos : 0 < (D / (2 : ℝ) ^ k) * (Real.log 2 / Real.sqrt 2) := by positivity
    have hdiv : Real.sqrt lam ≤
        (q * ((k : ℝ) * Real.log 2 + D * s)) /
          ((D / (2 : ℝ) ^ k) * (Real.log 2 / Real.sqrt 2)) := by
      refine (le_div_iff₀ hcoef_pos).mpr ?_
      simpa [E_lam, mul_assoc, mul_left_comm, mul_comm] using hlin
    refine hdiv.trans_eq ?_
    rw [← hs_eq]
    field_simp [hD.ne', hpow_pos.ne', hlog2_pos.ne', hsqrt2_pos.ne']
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg lam) hsqrt_le 2
  rw [Real.sq_sqrt hlam_nn, div_pow] at hsq
  refine hsq.trans_eq ?_
  congr 1
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc
    ((2 : ℝ) ^ k * Real.sqrt 2 * q *
        ((k : ℝ) + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2))) ^ 2 =
      ((2 : ℝ) ^ k) ^ 2 * (Real.sqrt 2) ^ 2 * q ^ 2 *
        ((k : ℝ) + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 := by ring
    _ = ((2 : ℝ) ^ k) ^ 2 * 2 * q ^ 2 *
        ((k : ℝ) + D * Real.sqrt |K| / (Real.sqrt ((n : ℝ) - 1) * Real.log 2)) ^ 2 := by
      rw [hsq2]

/-- Large-forward-ball branch of the Cheng-type eigenvalue upper bound: if `x₀, z₀ : M` realize
`finslerDist n F x₀ z₀ = finslerManifoldDiam n F` and
`1 / 2 ≤ 𝔪.real (finslerForwardBall n F x₀ (D / 4))`, then
`firstClosedEigenvalue n F 𝔪 ≤ chengCaseOneConst n a K D / D ^ 2`. -/
theorem firstClosedEigenvalue_le_of_half_le_forwardBall (hn : 2 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K a : ℝ} (ha : 0 ≤ a) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a)
    {x₀ z₀ : M} (hdiam : finslerDist n F x₀ z₀ = finslerManifoldDiam n F)
    (hhalf : (1 / 2 : ℝ) ≤ 𝔪.real (finslerForwardBall n F x₀ (finslerManifoldDiam n F / 4))) :
    firstClosedEigenvalue n F 𝔪 ≤
      chengCaseOneConst n a K (finslerManifoldDiam n F) / (finslerManifoldDiam n F) ^ 2 := by
  set D := finslerManifoldDiam n F
  have hD_pos : 0 < D := finslerManifoldDiam_pos (by omega) hF
  obtain ⟨z, hz⟩ := exists_finslerDist_eq_three_quarters_diam hF hdiam
  let A := finslerForwardBall n F x₀ (D / 4)
  have hA_meas : MeasurableSet A := (isOpen_finslerForwardBall hF x₀ (D / 4)).measurableSet
  have hth_sub : forwardThickening (finslerDist n F) A (D / 4) ⊆
      finslerForwardBall n F x₀ (D / 2) := by
    intro w hw
    rw [forwardThickening_finslerDist] at hw
    obtain ⟨y, hyA, hyw⟩ := mem_finslerForwardThickening_iff.mp hw
    rw [mem_finslerForwardBall] at hyA ⊢
    linarith [finslerDist_triangle hF x₀ y w]
  have hback_sub : finslerBackwardBall n F z (D / 4) ⊆ (finslerForwardBall n F x₀ (D / 2))ᶜ := by
    intro w hw hforw
    rw [mem_finslerBackwardBall] at hw
    rw [mem_finslerForwardBall] at hforw
    have htri := finslerDist_triangle hF x₀ w z
    linarith [hz]
  have hB2_meas : MeasurableSet (finslerForwardBall n F x₀ (D / 2)) :=
    (isOpen_finslerForwardBall hF x₀ (D / 2)).measurableSet
  have hmb_le : 𝔪.real (finslerBackwardBall n F z (D / 4)) ≤
      Real.exp (-(D / (2 : ℝ) ^ 2) * Real.sqrt (firstClosedEigenvalue n F 𝔪) *
        (Real.log 2 / Real.sqrt 2)) := by
    have h1 : 𝔪.real (finslerBackwardBall n F z (D / 4)) ≤
        1 - 𝔪.real (finslerForwardBall n F x₀ (D / 2)) := by
      rw [← measureReal_compl_eq_one_sub 𝔪 hB2_meas]
      exact measureReal_mono hback_sub
    have h2 : 1 - 𝔪.real (finslerForwardBall n F x₀ (D / 2)) ≤
        1 - 𝔪.real (forwardThickening (finslerDist n F) A (D / 4)) := by
      linarith [measureReal_mono (μ := 𝔪) hth_sub]
    have h3 := one_sub_measureReal_forwardThickening_finslerDist_le_exp hF 𝔪 hA_meas hhalf
      (div_pos hD_pos (by norm_num : (0 : ℝ) < 4))
    exact (h1.trans h2).trans (by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using h3)
  have hvol := one_le_mul_measureReal_finslerBackwardBall hn hF h𝔪 ha hRic hτ z
    (div_pos hD_pos (by norm_num : (0 : ℝ) < 4)) (by linarith)
  rw [show D / (D / 4) = (2 : ℝ) ^ 2 by field_simp [hD_pos.ne']; norm_num] at hvol
  have hres := eigenvalue_le_of_dyadic_exp_bound hn ha hD_pos
    (firstClosedEigenvalue_nonneg n F 𝔪) 2 hmb_le hvol
  refine hres.trans_eq ?_
  rw [chengCaseOneConst_apply]
  congr 1
  norm_num

/-- Small-forward-ball branch of the Cheng-type eigenvalue upper bound: if `x₀ : M` satisfies
`𝔪.real (finslerForwardBall n F x₀ (D / 4)) < 1 / 2`, then
`firstClosedEigenvalue n F 𝔪 ≤ chengEigenvalueConst n a K D / D ^ 2`. -/
theorem firstClosedEigenvalue_le_of_forwardBall_lt_half (hn : 2 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K a : ℝ} (ha : 0 ≤ a) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a)
    {x₀ : M}
    (hlt : 𝔪.real (finslerForwardBall n F x₀ (finslerManifoldDiam n F / 4)) < 1 / 2) :
    firstClosedEigenvalue n F 𝔪 ≤
      chengEigenvalueConst n a K (finslerManifoldDiam n F) / (finslerManifoldDiam n F) ^ 2 := by
  set D := finslerManifoldDiam n F
  have hD_pos : 0 < D := finslerManifoldDiam_pos (by omega) hF
  let B4 := finslerForwardBall n F x₀ (D / 4)
  have hB4_meas : MeasurableSet B4 := (isOpen_finslerForwardBall hF x₀ (D / 4)).measurableSet
  let A := B4ᶜ
  have hA_meas : MeasurableSet A := hB4_meas.compl
  have hA_half : (1 / 2 : ℝ) ≤ 𝔪.real A := by
    rw [measureReal_compl_eq_one_sub 𝔪 hB4_meas]
    linarith
  let Th := backwardThickening (finslerDist n F) A (D / 8)
  have hTh_meas : MeasurableSet Th := by
    dsimp [Th]
    rw [backwardThickening_finslerDist]
    exact (isOpen_finslerBackwardThickening hF A (D / 8)).measurableSet
  have hB8_sub : finslerForwardBall n F x₀ (D / 8) ⊆ Thᶜ := by
    intro w hw hTh
    dsimp [Th] at hTh
    rw [backwardThickening_finslerDist] at hTh
    obtain ⟨y, hyA, hwy⟩ := mem_finslerBackwardThickening_iff.mp hTh
    rw [mem_finslerForwardBall] at hw
    have hxy : finslerDist n F x₀ y < D / 4 := by
      linarith [finslerDist_triangle hF x₀ w y]
    exact hyA (mem_finslerForwardBall.mpr hxy)
  have hmb_le : 𝔪.real (finslerForwardBall n F x₀ (D / 8)) ≤
      Real.exp (-(D / (2 : ℝ) ^ 3) * Real.sqrt (firstClosedEigenvalue n F 𝔪) *
        (Real.log 2 / Real.sqrt 2)) := by
    have h1 : 𝔪.real (finslerForwardBall n F x₀ (D / 8)) ≤ 1 - 𝔪.real Th := by
      rw [← measureReal_compl_eq_one_sub 𝔪 hTh_meas]
      exact measureReal_mono hB8_sub
    have h2 := one_sub_measureReal_backwardThickening_finslerDist_le_exp hF 𝔪 hA_meas hA_half
      (div_pos hD_pos (by norm_num : (0 : ℝ) < 8))
    exact h1.trans (by simpa [Th, show (2 : ℝ) ^ 3 = 8 by norm_num] using h2)
  have hvol := one_le_mul_measureReal_finslerForwardBall hn hF h𝔪 ha hRic hτ x₀
    (div_pos hD_pos (by norm_num : (0 : ℝ) < 8)) (by linarith)
  rw [show D / (D / 8) = (2 : ℝ) ^ 3 by field_simp [hD_pos.ne']; norm_num] at hvol
  have hres := eigenvalue_le_of_dyadic_exp_bound hn ha hD_pos
    (firstClosedEigenvalue_nonneg n F 𝔪) 3 hmb_le hvol
  refine hres.trans_eq ?_
  rw [chengEigenvalueConst_apply]
  congr 1
  norm_num

/-- Cheng-type upper bound on the first closed eigenvalue `λ₁(M)` of an `n`-dimensional (`2 ≤ n`)
closed connected smooth Finsler probability manifold `(M, F, 𝔪)` satisfying `Ric_∞ ≥ K` and
`|τ| ≤ a` (`0 ≤ a`) with diameter `D = finslerManifoldDiam n F`:
`λ₁(M) ≤ chengEigenvalueConst n a K D / D²`. -/
theorem firstClosedEigenvalue_le_chengEigenvalueConst (hn : 2 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {K a : ℝ} (ha : 0 ≤ a) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 K)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a) :
    firstClosedEigenvalue n F 𝔪 ≤
      chengEigenvalueConst n a K (finslerManifoldDiam n F) / (finslerManifoldDiam n F) ^ 2 := by
  obtain ⟨x₀, z₀, hdiam⟩ := exists_finslerDist_eq_finslerManifoldDiam hF
  rcases le_or_gt (1 / 2 : ℝ)
      (𝔪.real (finslerForwardBall n F x₀ (finslerManifoldDiam n F / 4))) with hge | hlt
  · refine (firstClosedEigenvalue_le_of_half_le_forwardBall
      hn hF h𝔪 ha hRic hτ hdiam hge).trans ?_
    exact div_le_div_of_nonneg_right
      (chengCaseOneConst_le_chengEigenvalueConst n a K (finslerManifoldDiam_nonneg hF))
      (sq_nonneg _)
  · exact firstClosedEigenvalue_le_of_forwardBall_lt_half hn hF h𝔪 ha hRic hτ hlt

/-- Scale-invariant Cheng-type upper bound on `λ₁(M)` when `Ric_∞ ≥ 0` and `|τ| ≤ a` (`0 ≤ a`) on
an `n`-dimensional (`2 ≤ n`) closed connected smooth Finsler probability manifold:
`λ₁(M) ≤ 1152 (n + 4a)² / D²`. -/
theorem firstClosedEigenvalue_le_chengNonnegEigenvalueConst (hn : 2 ≤ n) [T2Space M]
    [SecondCountableTopology M] [CompactSpace M] [ConnectedSpace M]
    [BorelSpace M] {F : Π x : M, TangentSpace (𝓡 n) x → ℝ} (hF : IsFinslerStructure n F)
    {𝔪 : Measure M} (h𝔪 : IsSmoothPositiveMeasure n 𝔪) [IsProbabilityMeasure 𝔪]
    {a : ℝ} (ha : 0 ≤ a) (hRic : HasWeightedRicciInftyLowerBound n F 𝔪 0)
    (hτ : ∀ (p : M) (v : TangentSpace (𝓡 n) p), v ≠ 0 → |manifoldDistortion n F 𝔪 p v| ≤ a) :
    firstClosedEigenvalue n F 𝔪 ≤
      chengNonnegEigenvalueConst n a / (finslerManifoldDiam n F) ^ 2 := by
  rw [← chengEigenvalueConst_zero_K n a (finslerManifoldDiam n F)]
  exact firstClosedEigenvalue_le_chengEigenvalueConst hn hF h𝔪 ha hRic hτ

end ChengEigenvalueComparison

/-! ### 3. Unconditional intended-domain instantiation on `unitTwoSphere` (`S²`) -/

section UnitTwoSphereEigenvalue
attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

private local instance instConnectedSpaceUnitTwoSphereEigen : ConnectedSpace unitTwoSphere := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  exact Subtype.connectedSpace (isConnected_sphere hrank 0 zero_le_one)

private local instance instIsProbUnitTwoSphereEigen :
    IsProbabilityMeasure (normalizedRiemannianVolume 2 unitTwoSphere) :=
  isProbabilityMeasure_normalizedRiemannianVolume

/-- Explicit uniform distortion bound `|log(vol_g(S²))|` for `normalizedRiemannianVolume 2 S²` on
the round unit `2`-sphere `unitTwoSphere`. -/
noncomputable def unitTwoSphereDistortionBound : ℝ :=
  |Real.log ((TauCeti.riemannianVolume (𝓡 2) unitTwoSphere Set.univ).toReal)|

theorem unitTwoSphereDistortionBound_def :
    unitTwoSphereDistortionBound =
      |Real.log ((TauCeti.riemannianVolume (𝓡 2) unitTwoSphere Set.univ).toReal)| := by
  rfl

/-- Strict positivity of `finslerManifoldDiam` on the round unit `2`-sphere `S²`. -/
theorem unitTwoSphere_finslerManifoldDiam_pos :
    0 < finslerManifoldDiam 2 (riemannianFinsler 2 (M := unitTwoSphere)) :=
  finslerManifoldDiam_pos (by decide) isFinslerStructure_riemannianFinsler

/-- Strict positivity of `firstClosedEigenvalue` on the round unit `2`-sphere `S²`. -/
theorem unitTwoSphere_firstClosedEigenvalue_pos :
    0 < firstClosedEigenvalue 2 (riemannianFinsler 2)
      (normalizedRiemannianVolume 2 unitTwoSphere) :=
  firstClosedEigenvalue_pos (by decide) isFinslerStructure_riemannianFinsler
    isSmoothPositiveMeasure_normalizedRiemannianVolume

/-- Unconditional Cheng-type eigenvalue upper bound on the round `2`-sphere `S²` with `K = 1`. -/
theorem unitTwoSphere_firstClosedEigenvalue_le_cheng_one :
    let F := riemannianFinsler 2 (M := unitTwoSphere)
    let 𝔪 := normalizedRiemannianVolume 2 unitTwoSphere
    let D := finslerManifoldDiam 2 F
    firstClosedEigenvalue 2 F 𝔪 ≤
      chengEigenvalueConst 2 unitTwoSphereDistortionBound 1 D / D ^ 2 := by
  refine firstClosedEigenvalue_le_chengEigenvalueConst (by decide)
    isFinslerStructure_riemannianFinsler isSmoothPositiveMeasure_normalizedRiemannianVolume
    (by rw [unitTwoSphereDistortionBound_def]; exact abs_nonneg _)
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one fun p v _ ↦ ?_
  rw [unitTwoSphereDistortionBound_def, ← Measure.real_def]
  exact abs_manifoldDistortion_sphere_le p v

/-- Unconditional scale-invariant Cheng-type eigenvalue upper bound on `S²` (`Ric_∞ ≥ 0`). -/
theorem unitTwoSphere_firstClosedEigenvalue_le_cheng_nonneg :
    let F := riemannianFinsler 2 (M := unitTwoSphere)
    let 𝔪 := normalizedRiemannianVolume 2 unitTwoSphere
    let D := finslerManifoldDiam 2 F
    firstClosedEigenvalue 2 F 𝔪 ≤
      chengNonnegEigenvalueConst 2 unitTwoSphereDistortionBound / D ^ 2 := by
  refine firstClosedEigenvalue_le_chengNonnegEigenvalueConst (by decide)
    isFinslerStructure_riemannianFinsler isSmoothPositiveMeasure_normalizedRiemannianVolume
    (by rw [unitTwoSphereDistortionBound_def]; exact abs_nonneg _)
    (unitTwoSphere_hasWeightedRicciInftyLowerBound_one.mono zero_le_one) fun p v _ ↦ ?_
  rw [unitTwoSphereDistortionBound_def, ← Measure.real_def]
  exact abs_manifoldDistortion_sphere_le p v

/-- Unconditional joint witness on the round `2`-sphere `(S², riemannianFinsler 2, 𝔪)` verifying
that all hypotheses and conclusions of Section 6 (`Ric_∞ ≥ 1`, `Ric_∞ ≥ 0`, uniform distortion
bound `a`, `0 < D`, `0 < λ₁(S²)`, quantitative exponential concentration, eigenvalue-controlled
observable diameter, and both Cheng-type upper bounds on `λ₁(S²)`) hold simultaneously. -/
theorem unitTwoSphere_section6_joint_witness :
    let F := riemannianFinsler 2 (M := unitTwoSphere)
    let 𝔪 := normalizedRiemannianVolume 2 unitTwoSphere
    let a := unitTwoSphereDistortionBound
    let D := finslerManifoldDiam 2 F
    let lam := firstClosedEigenvalue 2 F 𝔪
    IsFinslerStructure 2 F ∧
      IsSmoothPositiveMeasure 2 𝔪 ∧
      IsProbabilityMeasure 𝔪 ∧
      0 ≤ a ∧
      HasWeightedRicciInftyLowerBound 2 F 𝔪 1 ∧
      HasWeightedRicciInftyLowerBound 2 F 𝔪 0 ∧
      (∀ (p : unitTwoSphere) (v : TangentSpace (𝓡 2) p),
        |manifoldDistortion 2 F 𝔪 p v| ≤ a) ∧
      0 < D ∧
      0 < lam ∧
      HasExponentialConcentrationWith (finslerDist 2 F) 𝔪 1
        (Real.sqrt lam * (Real.log 2 / Real.sqrt 2)) ∧
      (∀ ε : ℝ, 0 < ε → ε < 1 →
        observableDiam (finslerDist 2 F) 𝔪 ε ≤
          (2 * Real.sqrt 2 / Real.log 2) * Real.log (2 / ε) * (1 / Real.sqrt lam)) ∧
      lam ≤ chengEigenvalueConst 2 a 1 D / D ^ 2 ∧
      lam ≤ chengNonnegEigenvalueConst 2 a / D ^ 2 := by
  refine ⟨isFinslerStructure_riemannianFinsler,
    isSmoothPositiveMeasure_normalizedRiemannianVolume, instIsProbUnitTwoSphereEigen,
    by rw [unitTwoSphereDistortionBound_def]; exact abs_nonneg _,
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one,
    unitTwoSphere_hasWeightedRicciInftyLowerBound_one.mono zero_le_one,
    fun p v ↦ by
      rw [unitTwoSphereDistortionBound_def, ← Measure.real_def]
      exact abs_manifoldDistortion_sphere_le p v,
    unitTwoSphere_finslerManifoldDiam_pos,
    unitTwoSphere_firstClosedEigenvalue_pos,
    hasExponentialConcentrationWith_finslerDist_of_closed (by decide)
      isFinslerStructure_riemannianFinsler isSmoothPositiveMeasure_normalizedRiemannianVolume,
    fun _ hε₀ hε₁ ↦ observableDiam_finslerDist_le_of_closed (by decide)
      isFinslerStructure_riemannianFinsler isSmoothPositiveMeasure_normalizedRiemannianVolume
      hε₀ hε₁,
    unitTwoSphere_firstClosedEigenvalue_le_cheng_one,
    unitTwoSphere_firstClosedEigenvalue_le_cheng_nonneg⟩

end UnitTwoSphereEigenvalue

end Papers.arxiv_2512_00703
