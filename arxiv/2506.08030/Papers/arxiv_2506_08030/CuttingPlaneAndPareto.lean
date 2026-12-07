module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Liu, Rahul Mazumder, "MOSS:
   Multi-Objective Optimization for Stable Rule Sets", arXiv:2506.08030 (v2),
   https://arxiv.org/abs/2506.08030. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2506_08030.BinaryReformulation
public import Papers.arxiv_2506_08030.ConvexityAndGradient
public import Papers.arxiv_2506_08030.Defs
public import Papers.arxiv_2506_08030.StabilityAndKnapsack
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cutting-Plane Convergence, Pareto Efficiency, and the Efficient Pareto Method for MOSS

Formalization of the bi-objective `ε`-constraint and Rashomon Pareto characterizations, the
outer-approximation cutting-plane algorithm with its finite-termination and global-optimality
guarantee, the multi-stage Efficient Pareto Method (EPM), and concrete counterexamples documenting
source-level algorithmic discrepancies for Brian Liu and Rahul Mazumder,
*MOSS: Multi-Objective Optimization for Stable Rule Sets* (`arXiv:2506.08030v2`), proved under
standard Lean axioms.

## Main declarations

- **Bi-objective `ε`-constraint & Rashomon Pareto theory**:
  `isWeaklyEfficient_of_isMinOn_mossFeasibleSet`, `isEfficient_of_isMinOn_mossFeasibleSet`,
  `isEfficient_of_unique_isMinOn_mossFeasibleSet`, `isMinOn_mossFeasibleSet_of_isEfficient`,
  `achievableStabilityLevels`, `achievableStabilityLevels_finite`,
  `pareto_complete_over_achievable_eps`, `optimalLoss_mono_eps`,
  `isWeaklyEfficient_of_isMaxOn_ridgeRashomonSet`, `isMaxOn_ridgeRashomonSet_of_isEfficient`.
- **Master ILP, cutting-plane traces, and finite convergence**:
  `IsMasterILPSol`, `isMasterILPSol_iff_epigraph`, `exists_isMasterILPSol`, `IsCuttingPlaneRun`,
  `cuttingPlaneRun_z_mem`, `cuttingPlaneRun_cuts_mono`, `cuttingPlaneRun_init_cuts_subset`,
  `cuttingPlaneRun_cuts_nonneg`, `cuttingPlaneRun_ν_le_loss`, `cuttingPlaneRun_ν_mono`,
  `cuttingPlaneRun_new_point`, `sparsityFeasibleSet_ncard_eq`, `sparsityFeasibleSet_ncard_le`,
  `sparsityFeasibleSet_ncard_le_two_pow`, `mossFeasibleSet_ncard_le`,
  `mossFeasibleSet_ncard_le_two_pow`, `mossFeasibleSet_toFinset_card_le`,
  `corollary1_cuttingPlane_convergence`, `corollary1_cuttingPlane_convergence_empty_init`,
  `exists_cuttingPlaneRun`, `exists_cuttingPlaneRun_zero_init`,
  `algorithm1_literal_init_counterexample`.
- **Efficient Pareto Method (EPM) and counterexamples**:
  `epm_stage_warmstart_valid`, `epm_sequence_correctness`,
  `rollingWindow_misses_pareto_point`, `epmLiteralStep`, `epmRepairedStep`,
  `epm_literal_index_counterexample`.

## Source correspondence

- `KDD2025/MOSS_arxiv.tex` (`arXiv:2506.08030v2`), Sections 3.1.1, 3.2, 3.3, Section 5, and
  Appendix A.3.

## Formalization Notes

See `README.md#formalization-notes`. In particular:
- `algorithm1_literal_init_counterexample` exhibits premature termination under the literal
  initialization `ν⁰ = H₂(z⁰)`.
- `rollingWindow_misses_pareto_point` shows that rolling-window thresholds can miss strictly
  Pareto-efficient solutions.
- `epm_literal_index_counterexample` exhibits the off-by-one loop update in the literal EPM
  pseudocode.
-/

public section

namespace Papers.arxiv_2506_08030

open scoped InnerProductSpace Matrix

noncomputable section

/-! ### Part 1: Bi-Objective `ε`-Constraint Method and Rashomon Duality -/

section ParetoAndRashomon

private lemma mossBiObj_le_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {π : Fin m → ℝ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)} :
    mossBiObj M y γ π z₁ ≤ mossBiObj M y γ π z₂ ↔
      inSampleStability π z₂ ≤ inSampleStability π z₁ ∧
        inSampleLoss M y γ z₁ ≤ inSampleLoss M y γ z₂ := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [mossBiObj_zero, mossBiObj_zero] at h0
    rw [mossBiObj_one, mossBiObj_one] at h1
    exact ⟨by linarith, h1⟩
  · rintro ⟨hstab, hloss⟩ i
    fin_cases i
    · change mossBiObj M y γ π z₁ 0 ≤ mossBiObj M y γ π z₂ 0
      rw [mossBiObj_zero, mossBiObj_zero]
      linarith
    · change mossBiObj M y γ π z₁ 1 ≤ mossBiObj M y γ π z₂ 1
      rw [mossBiObj_one, mossBiObj_one]
      exact hloss

private lemma mossBiObj_eq_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ} {π : Fin m → ℝ}
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)} :
    mossBiObj M y γ π z₁ = mossBiObj M y γ π z₂ ↔
      inSampleStability π z₁ = inSampleStability π z₂ ∧
        inSampleLoss M y γ z₁ = inSampleLoss M y γ z₂ := by
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rw [mossBiObj_zero, mossBiObj_zero] at h0
    rw [mossBiObj_one, mossBiObj_one] at h1
    exact ⟨by linarith, h1⟩
  · rintro ⟨hstab, hloss⟩
    funext i
    fin_cases i
    · change mossBiObj M y γ π z₁ 0 = mossBiObj M y γ π z₂ 0
      rw [mossBiObj_zero, mossBiObj_zero, hstab]
    · change mossBiObj M y γ π z₁ 1 = mossBiObj M y γ π z₂ 1
      rw [mossBiObj_one, mossBiObj_one, hloss]

/-- Every feasible minimizer of `inSampleLoss M y γ` over `mossFeasibleSet π ε k` is weakly
Pareto efficient for `mossBiObj M y γ π` over `sparsityFeasibleSet m k`. -/
theorem isWeaklyEfficient_of_isMinOn_mossFeasibleSet {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (hzStar : zStar ∈ mossFeasibleSet π ε k)
    (hmin : IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) zStar) :
    Multiobjective.IsWeaklyEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  have hzStar' := mem_mossFeasibleSet_iff.mp hzStar
  refine ⟨hzStar'.1, fun z hz hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_fin_two, mossBiObj_zero, mossBiObj_zero, mossBiObj_one,
    mossBiObj_one] at hdom
  have hz_mem : z ∈ mossFeasibleSet π ε k :=
    mem_mossFeasibleSet_iff.mpr ⟨hz, by linarith [hzStar'.2, hdom.1]⟩
  have hle : inSampleLoss M y γ zStar ≤ inSampleLoss M y γ z := isMinOn_iff.mp hmin z hz_mem
  linarith [hdom.2]

/-- A feasible minimizer `zStar` of `inSampleLoss M y γ` over `mossFeasibleSet π ε k` is strictly
Pareto efficient for `mossBiObj M y γ π` over `sparsityFeasibleSet m k` whenever every feasible
competitor with loss at most `inSampleLoss M y γ zStar` has stability at most
`inSampleStability π zStar`. -/
theorem isEfficient_of_isMinOn_mossFeasibleSet {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (hzStar : zStar ∈ mossFeasibleSet π ε k)
    (hmin : IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) zStar)
    (hstab : ∀ z ∈ mossFeasibleSet π ε k,
      inSampleLoss M y γ z ≤ inSampleLoss M y γ zStar →
      inSampleStability π z ≤ inSampleStability π zStar) :
    Multiobjective.IsEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar := by
  rw [Multiobjective.isEfficient_iff_eq_of_le]
  have hzStar' := mem_mossFeasibleSet_iff.mp hzStar
  refine ⟨hzStar'.1, fun z hz hle ↦ ?_⟩
  rcases mossBiObj_le_iff.mp hle with ⟨hstab_ge, hloss_le⟩
  have hz_mem : z ∈ mossFeasibleSet π ε k :=
    mem_mossFeasibleSet_iff.mpr ⟨hz, hzStar'.2.trans hstab_ge⟩
  have hloss_ge : inSampleLoss M y γ zStar ≤ inSampleLoss M y γ z := isMinOn_iff.mp hmin z hz_mem
  have hstab_le : inSampleStability π z ≤ inSampleStability π zStar := hstab z hz_mem hloss_le
  exact mossBiObj_eq_iff.mpr ⟨le_antisymm hstab_le hstab_ge, le_antisymm hloss_le hloss_ge⟩

/-- Any unique minimizer of `inSampleLoss M y γ` over `mossFeasibleSet π ε k` is strictly Pareto
efficient for `mossBiObj M y γ π` over `sparsityFeasibleSet m k`. -/
theorem isEfficient_of_unique_isMinOn_mossFeasibleSet {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (hzStar : zStar ∈ mossFeasibleSet π ε k)
    (hmin : IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) zStar)
    (huniq : ∀ z ∈ mossFeasibleSet π ε k,
      IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) z → z = zStar) :
    Multiobjective.IsEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar := by
  refine isEfficient_of_isMinOn_mossFeasibleSet M y γ π ε k hzStar hmin fun z hz hle ↦ ?_
  have hmin_z : IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) z :=
    isMinOn_iff.mpr fun z' hz' ↦ hle.trans (isMinOn_iff.mp hmin z' hz')
  rw [huniq z hz hmin_z]

/-- Exact Pareto frontier recovery via the `ε`-constraint method: every strictly Pareto-efficient
point `zStar` minimizes `inSampleLoss M y γ` over
`mossFeasibleSet π (inSampleStability π zStar) k`, and every alternative minimizer attains the
exact same bi-objective value. -/
theorem isMinOn_mossFeasibleSet_of_isEfficient {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (heff : Multiobjective.IsEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar) :
    zStar ∈ mossFeasibleSet π (inSampleStability π zStar) k ∧
      IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π (inSampleStability π zStar) k) zStar ∧
      ∀ z ∈ mossFeasibleSet π (inSampleStability π zStar) k,
        inSampleLoss M y γ z = inSampleLoss M y γ zStar →
        mossBiObj M y γ π z = mossBiObj M y γ π zStar := by
  rw [Multiobjective.isEfficient_iff_eq_of_le] at heff
  rcases heff with ⟨hzStar, hdom⟩
  refine ⟨mem_mossFeasibleSet_iff.mpr ⟨hzStar, le_rfl⟩, isMinOn_iff.mpr fun z hz ↦ ?_, ?_⟩
  · have hz' := mem_mossFeasibleSet_iff.mp hz
    by_contra hlt
    push Not at hlt
    have heq := (mossBiObj_eq_iff.mp (hdom z hz'.1 (mossBiObj_le_iff.mpr ⟨hz'.2, hlt.le⟩))).2
    linarith
  · intro z hz heqLoss
    have hz' := mem_mossFeasibleSet_iff.mp hz
    exact hdom z hz'.1 (mossBiObj_le_iff.mpr ⟨hz'.2, heqLoss.le⟩)

/-- Set of all in-sample stability values achieved by binary rule sets in
`sparsityFeasibleSet m k`. -/
def achievableStabilityLevels {m : ℕ} (π : Fin m → ℝ) (k : ℕ) : Set ℝ :=
  inSampleStability π '' sparsityFeasibleSet m k

/-- Definitional equation for `achievableStabilityLevels`. -/
lemma achievableStabilityLevels_def {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    achievableStabilityLevels π k = inSampleStability π '' sparsityFeasibleSet m k := by
  rfl

/-- Membership characterization for `achievableStabilityLevels`. -/
@[simp]
lemma mem_achievableStabilityLevels_iff {m : ℕ} {π : Fin m → ℝ} {k : ℕ} {ε : ℝ} :
    ε ∈ achievableStabilityLevels π k ↔
      ∃ z ∈ sparsityFeasibleSet m k, inSampleStability π z = ε := by
  rfl

/-- The set of achievable in-sample stability levels is finite. -/
theorem achievableStabilityLevels_finite {m : ℕ} (π : Fin m → ℝ) (k : ℕ) :
    (achievableStabilityLevels π k).Finite :=
  (sparsityFeasibleSet_finite m k).image (inSampleStability π)

/-- Completeness of sweeping over all achievable stability levels: every strictly Pareto-efficient
point is recovered as an optimal solution of the `ε`-constraint problem for some
`ε ∈ achievableStabilityLevels π k`. -/
theorem pareto_complete_over_achievable_eps {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (heff : Multiobjective.IsEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar) :
    ∃ ε ∈ achievableStabilityLevels π k,
      zStar ∈ mossFeasibleSet π ε k ∧
        IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) zStar := by
  have hrec := isMinOn_mossFeasibleSet_of_isEfficient M y γ π k heff
  exact ⟨inSampleStability π zStar,
    mem_achievableStabilityLevels_iff.mpr ⟨zStar, heff.mem, rfl⟩, hrec.1, hrec.2.1⟩

/-- Relaxing the stability threshold from `ε₁` to `ε₂ ≤ ε₁` cannot increase the optimal in-sample
loss: any `ε₂`-optimal solution achieves loss at most that of any `ε₁`-feasible solution. -/
theorem optimalLoss_mono_eps {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) (k : ℕ)
    {z₁ z₂ : EuclideanSpace ℝ (Fin m)}
    (hz₁ : z₁ ∈ mossFeasibleSet π ε₁ k)
    (hmin₂ : IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε₂ k) z₂) :
    inSampleLoss M y γ z₂ ≤ inSampleLoss M y γ z₁ :=
  isMinOn_iff.mp hmin₂ z₁ (mossFeasibleSet_antitone_eps π hε k hz₁)

/-- Maximizing in-sample stability over the ridge-regularized Rashomon set yields a weakly Pareto
efficient solution for `mossBiObj M y γ π` over `sparsityFeasibleSet m k`. -/
theorem isWeaklyEfficient_of_isMaxOn_ridgeRashomonSet {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (k : ℕ) (τ : ℝ) {zStar : EuclideanSpace ℝ (Fin m)}
    (hzStar : zStar ∈ ridgeRashomonSet M y γ k τ)
    (hmax : IsMaxOn (inSampleStability π) (ridgeRashomonSet M y γ k τ) zStar) :
    Multiobjective.IsWeaklyEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar := by
  rw [Multiobjective.isWeaklyEfficient_iff]
  have hzStar' := mem_ridgeRashomonSet_iff.mp hzStar
  refine ⟨hzStar'.1, fun z hz hdom ↦ ?_⟩
  rw [Multiobjective.stronglyDominates_fin_two, mossBiObj_zero, mossBiObj_zero, mossBiObj_one,
    mossBiObj_one] at hdom
  have hz_mem : z ∈ ridgeRashomonSet M y γ k τ :=
    mem_ridgeRashomonSet_iff.mpr ⟨hz, by linarith [hzStar'.2, hdom.2]⟩
  have hle : inSampleStability π z ≤ inSampleStability π zStar := isMaxOn_iff.mp hmax z hz_mem
  linarith [hdom.1]

/-- Every strictly Pareto-efficient point maximizes in-sample stability over the ridge-regularized
Rashomon set at its own loss level `inSampleLoss M y γ zStar`. -/
theorem isMaxOn_ridgeRashomonSet_of_isEfficient {n m : ℕ}
    (M : Matrix (Fin n) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (π : Fin m → ℝ) (k : ℕ) {zStar : EuclideanSpace ℝ (Fin m)}
    (heff : Multiobjective.IsEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π) zStar) :
    zStar ∈ ridgeRashomonSet M y γ k (inSampleLoss M y γ zStar) ∧
      IsMaxOn (inSampleStability π) (ridgeRashomonSet M y γ k (inSampleLoss M y γ zStar))
        zStar := by
  rw [Multiobjective.isEfficient_iff_eq_of_le] at heff
  rcases heff with ⟨hzStar, hdom⟩
  refine ⟨mem_ridgeRashomonSet_iff.mpr ⟨hzStar, le_rfl⟩, isMaxOn_iff.mpr fun z hz ↦ ?_⟩
  have hz' := mem_ridgeRashomonSet_iff.mp hz
  by_contra hlt
  push Not at hlt
  have heq := (mossBiObj_eq_iff.mp (hdom z hz'.1 (mossBiObj_le_iff.mpr ⟨hlt.le, hz'.2⟩))).1
  linarith

end ParetoAndRashomon

/-! ### Part 2: Master ILP, Cutting-Plane Execution Traces, and Finite Convergence -/

section CuttingPlaneAlgorithm

/-- Optimality predicate for the master integer linear program on feasible set `F` with nonempty
cut set `S`: `z ∈ F`, `ν` equals the outer approximation `cuttingPlaneApprox M y γ S hS z`, and
`ν` minimizes `cuttingPlaneApprox M y γ S hS` over `F`. -/
def IsMasterILPSol {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin m)))
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty)
    (z : EuclideanSpace ℝ (Fin m)) (ν : ℝ) : Prop :=
  z ∈ F ∧ ν = cuttingPlaneApprox M y γ S hS z ∧
    ∀ z' ∈ F, ν ≤ cuttingPlaneApprox M y γ S hS z'

/-- Definitional equation for `IsMasterILPSol`. -/
lemma isMasterILPSol_def {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin m)))
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty)
    (z : EuclideanSpace ℝ (Fin m)) (ν : ℝ) :
    IsMasterILPSol M y γ F S hS z ν =
      (z ∈ F ∧ ν = cuttingPlaneApprox M y γ S hS z ∧
        ∀ z' ∈ F, ν ≤ cuttingPlaneApprox M y γ S hS z') := by
  rfl

/-- Logical characterization of `IsMasterILPSol`. -/
@[simp]
lemma isMasterILPSol_iff {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ}
    {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
    {F : Set (EuclideanSpace ℝ (Fin m))}
    {S : Finset (EuclideanSpace ℝ (Fin m))} {hS : S.Nonempty}
    {z : EuclideanSpace ℝ (Fin m)} {ν : ℝ} :
    IsMasterILPSol M y γ F S hS z ν ↔
      z ∈ F ∧ ν = cuttingPlaneApprox M y γ S hS z ∧
        ∀ z' ∈ F, ν ≤ cuttingPlaneApprox M y γ S hS z' := by
  rfl

/-- Equivalence between `IsMasterILPSol` and the epigraph integer linear program minimizing `ν`
subject to `z ∈ F` and the linear cutting-plane inequalities `cuttingPlaneVal M y γ c z ≤ ν` for
all `c ∈ S`. -/
theorem isMasterILPSol_iff_epigraph {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    (F : Set (EuclideanSpace ℝ (Fin m)))
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty)
    (z : EuclideanSpace ℝ (Fin m)) (ν : ℝ) :
    IsMasterILPSol M y γ F S hS z ν ↔
      (z ∈ F ∧ (∀ c ∈ S, cuttingPlaneVal M y γ c z ≤ ν) ∧
        ∀ z' ∈ F, ∀ ν' : ℝ, (∀ c ∈ S, cuttingPlaneVal M y γ c z' ≤ ν') → ν ≤ ν') := by
  rw [isMasterILPSol_iff]
  constructor
  · rintro ⟨hz, hν, hmin⟩
    refine ⟨hz, fun c hc ↦ ?_, fun z' hz' ν' hcuts ↦ ?_⟩
    · rw [hν]
      exact le_cuttingPlaneApprox M y γ hS hc z
    · exact (hmin z' hz').trans ((cuttingPlaneApprox_le_iff M y γ hS).mpr hcuts)
  · rintro ⟨hz, hcuts, hopt⟩
    refine ⟨hz, le_antisymm ?_ ((cuttingPlaneApprox_le_iff M y γ hS).mpr hcuts), fun z' hz' ↦ ?_⟩
    · exact hopt z hz (cuttingPlaneApprox M y γ S hS z)
        (fun c hc ↦ le_cuttingPlaneApprox M y γ hS hc z)
    · exact hopt z' hz' (cuttingPlaneApprox M y γ S hS z')
        (fun c hc ↦ le_cuttingPlaneApprox M y γ hS hc z')

/-- Every finite nonempty feasible set `F` admits an optimal master ILP solution for any nonempty
finite cut set `S`. -/
theorem exists_isMasterILPSol {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ)
    {F : Set (EuclideanSpace ℝ (Fin m))} (hF_fin : F.Finite) (hF_ne : F.Nonempty)
    (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty) :
    ∃ z ν, IsMasterILPSol M y γ F S hS z ν := by
  have hfin_ne : hF_fin.toFinset.Nonempty := hF_fin.toFinset_nonempty.mpr hF_ne
  obtain ⟨z, hz_mem, hmin⟩ :=
    Finset.exists_min_image hF_fin.toFinset (cuttingPlaneApprox M y γ S hS) hfin_ne
  refine ⟨z, cuttingPlaneApprox M y γ S hS z, hF_fin.mem_toFinset.mp hz_mem, rfl, fun z' hz' ↦ ?_⟩
  exact hmin z' (hF_fin.mem_toFinset.mpr hz')

/-- Execution trace of the outer-approximation cutting-plane algorithm on `mossFeasibleSet π ε k`
initialized with cut set `S₀`, feasible warm start `z₀`, and valid lower bound `ν₀`. -/
structure IsCuttingPlaneRun {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (ε : ℝ) (k : ℕ)
    (S₀ : Finset (EuclideanSpace ℝ (Fin m))) (z₀ : EuclideanSpace ℝ (Fin m)) (ν₀ : ℝ)
    (cuts : ℕ → Finset (EuclideanSpace ℝ (Fin m)))
    (zSeq : ℕ → EuclideanSpace ℝ (Fin m)) (νSeq : ℕ → ℝ) : Prop where
  /-- Initial cut set. -/
  init_cuts : cuts 0 = S₀
  /-- Initial feasible iterate. -/
  init_z : zSeq 0 = z₀
  /-- Initial objective lower bound. -/
  init_ν : νSeq 0 = ν₀
  /-- Feasibility of the initial warm start. -/
  init_z_mem : z₀ ∈ mossFeasibleSet π ε k
  /-- Nonnegativity of all initial cut linearization points. -/
  init_cuts_nonneg : ∀ c ∈ S₀, c ∈ nonnegOrthant m
  /-- Validity of the initial lower bound across the feasible set. -/
  init_ν_le : ∀ z ∈ mossFeasibleSet π ε k, ν₀ ≤ inSampleLoss M y γ z
  /-- Once the stopping criterion `H₂(zSeq t) ≤ νSeq t` holds, the trace remains stationary. -/
  step_done : ∀ t, inSampleLoss M y γ (zSeq t) ≤ νSeq t →
    cuts (t + 1) = cuts t ∧ zSeq (t + 1) = zSeq t ∧ νSeq (t + 1) = νSeq t
  /-- While `νSeq t < H₂(zSeq t)`, `zSeq t` is added to the cut set and the master ILP is solved
  to obtain `(zSeq (t + 1), νSeq (t + 1))`. -/
  step_active : ∀ t, νSeq t < inSampleLoss M y γ (zSeq t) →
    (∀ c, c ∈ cuts (t + 1) ↔ c = zSeq t ∨ c ∈ cuts t) ∧
      ∃ hne : (cuts (t + 1)).Nonempty,
        IsMasterILPSol M y γ (mossFeasibleSet π ε k) (cuts (t + 1)) hne
          (zSeq (t + 1)) (νSeq (t + 1))

section CuttingPlaneInvariants

variable {n m : ℕ} {M : Matrix (Fin n) (Fin m) ℝ} {y : EuclideanSpace ℝ (Fin n)} {γ : ℝ}
  {π : Fin m → ℝ} {ε : ℝ} {k : ℕ}
  {S₀ : Finset (EuclideanSpace ℝ (Fin m))} {z₀ : EuclideanSpace ℝ (Fin m)} {ν₀ : ℝ}
  {cuts : ℕ → Finset (EuclideanSpace ℝ (Fin m))}
  {zSeq : ℕ → EuclideanSpace ℝ (Fin m)} {νSeq : ℕ → ℝ}

/-- Every iterate `zSeq t` of a valid cutting-plane run belongs to `mossFeasibleSet π ε k`. -/
theorem cuttingPlaneRun_z_mem
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq) :
    ∀ t, zSeq t ∈ mossFeasibleSet π ε k := by
  intro t
  induction t with
  | zero => rw [hrun.init_z]; exact hrun.init_z_mem
  | succ t ih =>
    rcases le_or_gt (inSampleLoss M y γ (zSeq t)) (νSeq t) with hdone | hact
    · rw [(hrun.step_done t hdone).2.1]; exact ih
    · rcases (hrun.step_active t hact).2 with ⟨_, hsol⟩
      exact (isMasterILPSol_iff.mp hsol).1

/-- The cut sets grow monotonically along any valid cutting-plane run. -/
theorem cuttingPlaneRun_cuts_mono
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq) :
    ∀ t, cuts t ⊆ cuts (t + 1) := by
  intro t c hc
  rcases le_or_gt (inSampleLoss M y γ (zSeq t)) (νSeq t) with hdone | hact
  · rw [(hrun.step_done t hdone).1]; exact hc
  · exact ((hrun.step_active t hact).1 c).mpr (Or.inr hc)

/-- Every cut set `cuts t` contains the initial cut set `S₀`. -/
theorem cuttingPlaneRun_init_cuts_subset
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq) :
    ∀ t, S₀ ⊆ cuts t := by
  intro t
  induction t with
  | zero => rw [hrun.init_cuts]
  | succ t ih => exact ih.trans (cuttingPlaneRun_cuts_mono hrun t)

/-- Every linearization point in `cuts t` lies in the nonnegative orthant `nonnegOrthant m`. -/
theorem cuttingPlaneRun_cuts_nonneg
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq) :
    ∀ t, ∀ c ∈ cuts t, c ∈ nonnegOrthant m := by
  intro t
  induction t with
  | zero => rw [hrun.init_cuts]; exact hrun.init_cuts_nonneg
  | succ t ih =>
    intro c hc
    rcases le_or_gt (inSampleLoss M y γ (zSeq t)) (νSeq t) with hdone | hact
    · rw [(hrun.step_done t hdone).1] at hc; exact ih c hc
    · rcases ((hrun.step_active t hact).1 c).mp hc with rfl | hct
      · exact mem_nonnegOrthant_of_isBinaryVec
          (mem_sparsityFeasibleSet_iff.mp
            (mem_mossFeasibleSet_iff.mp (cuttingPlaneRun_z_mem hrun t)).1).1
      · exact ih c hct

/-- For `γ > 0`, every lower bound `νSeq t` in a valid cutting-plane run is a global lower bound
on `inSampleLoss M y γ` over `mossFeasibleSet π ε k`. -/
theorem cuttingPlaneRun_ν_le_loss (hγ : 0 < γ)
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq) :
    ∀ t, ∀ z ∈ mossFeasibleSet π ε k, νSeq t ≤ inSampleLoss M y γ z := by
  intro t
  induction t with
  | zero => rw [hrun.init_ν]; exact hrun.init_ν_le
  | succ t ih =>
    intro z hz
    rcases le_or_gt (inSampleLoss M y γ (zSeq t)) (νSeq t) with hdone | hact
    · rw [(hrun.step_done t hdone).2.2]; exact ih z hz
    · rcases (hrun.step_active t hact).2 with ⟨hne, hsol⟩
      have hz_nonneg : z ∈ nonnegOrthant m :=
        mem_nonnegOrthant_of_isBinaryVec
          (mem_sparsityFeasibleSet_iff.mp (mem_mossFeasibleSet_iff.mp hz).1).1
      exact ((isMasterILPSol_iff.mp hsol).2.2 z hz).trans
        (cuttingPlaneApprox_le_inSampleLoss M y hγ hne
          (cuttingPlaneRun_cuts_nonneg hrun (t + 1)) hz_nonneg)

private lemma cuttingPlaneRun_master_of_active_pos
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq)
    {t : ℕ} (ht : 1 ≤ t) (hact : νSeq t < inSampleLoss M y γ (zSeq t)) :
    ∃ hne : (cuts t).Nonempty,
      IsMasterILPSol M y γ (mossFeasibleSet π ε k) (cuts t) hne (zSeq t) (νSeq t) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
  have hs_act : νSeq s < inSampleLoss M y γ (zSeq s) := by
    by_contra hle
    push Not at hle
    have hdone := hrun.step_done s hle
    rw [hdone.2.1, hdone.2.2] at hact
    linarith
  exact (hrun.step_active s hs_act).2

/-- Starting from `t ≥ 1`, the lower bounds `νSeq t` are nondecreasing along any valid
cutting-plane run. -/
theorem cuttingPlaneRun_ν_mono
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq)
    {t : ℕ} (ht : 1 ≤ t) :
    νSeq t ≤ νSeq (t + 1) := by
  rcases le_or_gt (inSampleLoss M y γ (zSeq t)) (νSeq t) with hdone | hact
  · rw [(hrun.step_done t hdone).2.2]
  · obtain ⟨hne_t, hsol_t⟩ := cuttingPlaneRun_master_of_active_pos hrun ht hact
    obtain ⟨hne_next, hsol_next⟩ := (hrun.step_active t hact).2
    have hsol_t' := isMasterILPSol_iff.mp hsol_t
    have hsol_next' := isMasterILPSol_iff.mp hsol_next
    calc νSeq t
        ≤ cuttingPlaneApprox M y γ (cuts t) hne_t (zSeq (t + 1)) :=
          hsol_t'.2.2 (zSeq (t + 1)) hsol_next'.1
      _ ≤ cuttingPlaneApprox M y γ (cuts (t + 1)) hne_next (zSeq (t + 1)) :=
          cuttingPlaneApprox_mono M y γ hne_t hne_next (cuttingPlaneRun_cuts_mono hrun t) _
      _ = νSeq (t + 1) := hsol_next'.2.1.symm

/-- Non-cycling property: at every active step `t ≥ 1` with
`νSeq t < inSampleLoss M y γ (zSeq t)`, the iterate `zSeq t` is strictly new (`zSeq t ∉ cuts t`). -/
theorem cuttingPlaneRun_new_point
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq)
    {t : ℕ} (ht : 1 ≤ t) (hact : νSeq t < inSampleLoss M y γ (zSeq t)) :
    zSeq t ∉ cuts t := by
  intro hmem
  obtain ⟨hne, hsol⟩ := cuttingPlaneRun_master_of_active_pos hrun ht hact
  have hν : νSeq t = cuttingPlaneApprox M y γ (cuts t) hne (zSeq t) :=
    (isMasterILPSol_iff.mp hsol).2.1
  have hle : cuttingPlaneVal M y γ (zSeq t) (zSeq t) ≤ νSeq t := by
    rw [hν]
    exact le_cuttingPlaneApprox M y γ hne hmem (zSeq t)
  rw [cuttingPlaneVal_self] at hle
  linarith

private lemma ncard_sdiff_cuts_succ_eq_sub_one
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq)
    {t : ℕ} (hact : νSeq t < inSampleLoss M y γ (zSeq t)) (hnew : zSeq t ∉ cuts t) :
    (mossFeasibleSet π ε k \ (cuts (t + 1) : Set (EuclideanSpace ℝ (Fin m)))).ncard + 1 =
      (mossFeasibleSet π ε k \ (cuts t : Set (EuclideanSpace ℝ (Fin m)))).ncard := by
  have hmem_iff := (hrun.step_active t hact).1
  have hz_mem : zSeq t ∈ mossFeasibleSet π ε k := cuttingPlaneRun_z_mem hrun t
  have hins :
      insert (zSeq t) (mossFeasibleSet π ε k \ (cuts (t + 1) : Set (EuclideanSpace ℝ (Fin m)))) =
        mossFeasibleSet π ε k \ (cuts t : Set (EuclideanSpace ℝ (Fin m))) := by
    ext z
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Finset.mem_coe, hmem_iff, not_or]
    constructor
    · rintro (rfl | ⟨hzF, _, hnot⟩)
      · exact ⟨hz_mem, hnew⟩
      · exact ⟨hzF, hnot⟩
    · rintro ⟨hzF, hnot⟩
      by_cases heq : z = zSeq t
      · exact Or.inl heq
      · exact Or.inr ⟨hzF, heq, hnot⟩
  have hnot_mem :
      zSeq t ∉ mossFeasibleSet π ε k \ (cuts (t + 1) : Set (EuclideanSpace ℝ (Fin m))) := by
    intro h
    exact h.2 (Finset.mem_coe.mpr ((hmem_iff (zSeq t)).mpr (Or.inl rfl)))
  have hfin :
      (mossFeasibleSet π ε k \ (cuts (t + 1) : Set (EuclideanSpace ℝ (Fin m)))).Finite :=
    (mossFeasibleSet_finite π ε k).subset Set.sdiff_subset
  rw [← hins, Set.ncard_insert_of_notMem hnot_mem hfin]

private lemma cuttingPlaneRun_rem_step_bound
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq)
    {B K : ℕ} (hno : ∀ t ≤ B, νSeq t < inSampleLoss M y γ (zSeq t))
    (hbase : (mossFeasibleSet π ε k \ (cuts 1 : Set (EuclideanSpace ℝ (Fin m)))).ncard + K ≤ B) :
    ∀ j ≤ B,
      (mossFeasibleSet π ε k \ (cuts (1 + j) : Set (EuclideanSpace ℝ (Fin m)))).ncard +
        (K + j) ≤ B := by
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Nat.add_zero] using hbase
  | succ j ih =>
    intro hj
    have hact : νSeq (1 + j) < inSampleLoss M y γ (zSeq (1 + j)) := hno (1 + j) (by omega)
    have hnew : zSeq (1 + j) ∉ cuts (1 + j) := cuttingPlaneRun_new_point hrun (by omega) hact
    have hdec := ncard_sdiff_cuts_succ_eq_sub_one hrun hact hnew
    have ihj := ih (by omega)
    change (mossFeasibleSet π ε k \
        (cuts ((1 + j) + 1) : Set (EuclideanSpace ℝ (Fin m)))).ncard + (K + (j + 1)) ≤ B
    omega

private lemma cuttingPlaneRun_opt_of_done (hγ : 0 < γ)
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq)
    {T : ℕ} (hdone : inSampleLoss M y γ (zSeq T) ≤ νSeq T) :
    zSeq T ∈ mossFeasibleSet π ε k ∧
      IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) (zSeq T) ∧
      νSeq T = inSampleLoss M y γ (zSeq T) := by
  have hmem : zSeq T ∈ mossFeasibleSet π ε k := cuttingPlaneRun_z_mem hrun T
  refine ⟨hmem, isMinOn_iff.mpr fun z hz ↦ hdone.trans (cuttingPlaneRun_ν_le_loss hγ hrun T z hz),
    le_antisymm (cuttingPlaneRun_ν_le_loss hγ hrun T (zSeq T) hmem) hdone⟩

/-- Finite termination and global optimality of the outer-approximation cutting-plane algorithm:
for `γ > 0`, any valid run terminates in at most `(mossFeasibleSet π ε k \ S₀).ncard + 1`
iterations at a globally optimal solution with zero optimality gap. -/
theorem corollary1_cuttingPlane_convergence (hγ : 0 < γ)
    (hrun : IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq) :
    ∃ T ≤ (mossFeasibleSet π ε k \ (S₀ : Set (EuclideanSpace ℝ (Fin m)))).ncard + 1,
      inSampleLoss M y γ (zSeq T) ≤ νSeq T ∧
      zSeq T ∈ mossFeasibleSet π ε k ∧
      IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) (zSeq T) ∧
      νSeq T = inSampleLoss M y γ (zSeq T) := by
  let N := (mossFeasibleSet π ε k \ (S₀ : Set (EuclideanSpace ℝ (Fin m)))).ncard
  have hterm : ∃ T ≤ N + 1, inSampleLoss M y γ (zSeq T) ≤ νSeq T := by
    by_contra hno
    push Not at hno
    have hsub :
        mossFeasibleSet π ε k \ (cuts 1 : Set (EuclideanSpace ℝ (Fin m))) ⊆
          mossFeasibleSet π ε k \ (S₀ : Set (EuclideanSpace ℝ (Fin m))) :=
      Set.sdiff_subset_sdiff_right
        (Finset.coe_subset.mpr (cuttingPlaneRun_init_cuts_subset hrun 1))
    have hbase :
        (mossFeasibleSet π ε k \ (cuts 1 : Set (EuclideanSpace ℝ (Fin m)))).ncard + 1 ≤ N + 1 :=
      Nat.add_le_add_right
        (Set.ncard_le_ncard hsub ((mossFeasibleSet_finite π ε k).subset Set.sdiff_subset)) 1
    have hcontra := cuttingPlaneRun_rem_step_bound hrun hno hbase (N + 1) le_rfl
    omega
  obtain ⟨T, hTle, hdone⟩ := hterm
  rcases cuttingPlaneRun_opt_of_done hγ hrun hdone with ⟨hmem, hmin, hgap⟩
  exact ⟨T, hTle, hdone, hmem, hmin, hgap⟩

/-- Sharp termination bound when starting with no initial cuts (`S₀ = ∅`): any valid cutting-plane
run terminates in at most `(mossFeasibleSet π ε k).ncard` iterations at a globally optimal
solution. -/
theorem corollary1_cuttingPlane_convergence_empty_init (hγ : 0 < γ)
    (hrun : IsCuttingPlaneRun M y γ π ε k ∅ z₀ ν₀ cuts zSeq νSeq) :
    ∃ T ≤ (mossFeasibleSet π ε k).ncard,
      inSampleLoss M y γ (zSeq T) ≤ νSeq T ∧
      zSeq T ∈ mossFeasibleSet π ε k ∧
      IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε k) (zSeq T) ∧
      νSeq T = inSampleLoss M y γ (zSeq T) := by
  let N := (mossFeasibleSet π ε k).ncard
  have hterm : ∃ T ≤ N, inSampleLoss M y γ (zSeq T) ≤ νSeq T := by
    by_contra hno
    push Not at hno
    have hact0 : νSeq 0 < inSampleLoss M y γ (zSeq 0) := hno 0 (Nat.zero_le N)
    have hnew0 : zSeq 0 ∉ cuts 0 := by
      rw [hrun.init_cuts]
      exact Finset.notMem_empty _
    have hdec0 := ncard_sdiff_cuts_succ_eq_sub_one hrun hact0 hnew0
    rw [hrun.init_cuts, Finset.coe_empty, Set.sdiff_empty] at hdec0
    have hbase :
        (mossFeasibleSet π ε k \ (cuts 1 : Set (EuclideanSpace ℝ (Fin m)))).ncard + 1 ≤ N :=
      le_of_eq hdec0
    have hcontra := cuttingPlaneRun_rem_step_bound hrun hno hbase N le_rfl
    omega
  obtain ⟨T, hTle, hdone⟩ := hterm
  rcases cuttingPlaneRun_opt_of_done hγ hrun hdone with ⟨hmem, hmin, hgap⟩
  exact ⟨T, hTle, hdone, hmem, hmin, hgap⟩

end CuttingPlaneInvariants

/-- Exact cardinality of `sparsityFeasibleSet m k`, equal to
`∑ j ∈ Finset.range (k + 1), m.choose j`. -/
theorem sparsityFeasibleSet_ncard_eq (m k : ℕ) :
    (sparsityFeasibleSet m k).ncard = ∑ j ∈ Finset.range (k + 1), Nat.choose m j := by
  let A : Finset (Finset (Fin m)) := Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ k
  have himg : sparsityFeasibleSet m k = binaryIndicator '' (A : Set (Finset (Fin m))) := by
    ext z
    simp only [Set.mem_image, Finset.mem_coe, A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hz
      have hz' := mem_sparsityFeasibleSet_iff.mp hz
      refine ⟨activeSupport z, ?_, binaryIndicator_activeSupport hz'.1⟩
      have hsum := hz'.2
      rw [sum_eq_card_activeSupport hz'.1] at hsum
      exact_mod_cast hsum
    · rintro ⟨S, hS, rfl⟩
      exact binaryIndicator_mem_sparsityFeasibleSet_iff.mpr hS
  have hcardA : A.card = ∑ j ∈ Finset.range (k + 1), Nat.choose m j := by
    have hbiUnion : A = (Finset.range (k + 1)).biUnion
        (fun j ↦ Finset.powersetCard j (Finset.univ : Finset (Fin m))) := by
      ext S
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
      exact ⟨fun hS ↦ ⟨S.card, Nat.lt_succ_of_le hS, rfl⟩, fun ⟨j, hj, hEq⟩ ↦ by omega⟩
    rw [hbiUnion, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ hne ?_
      rw [← (Finset.mem_powersetCard.mp hS₁).2, (Finset.mem_powersetCard.mp hS₂).2]
  rw [himg, Set.ncard_image_of_injective _ binaryIndicator_injective, Set.ncard_coe_finset,
    hcardA]

/-- Upper bound on the cardinality of `sparsityFeasibleSet m k` as a sum of binomial
coefficients. -/
theorem sparsityFeasibleSet_ncard_le (m k : ℕ) :
    (sparsityFeasibleSet m k).ncard ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose m j :=
  (sparsityFeasibleSet_ncard_eq m k).le

/-- Upper bound `(sparsityFeasibleSet m k).ncard ≤ 2 ^ m`. -/
theorem sparsityFeasibleSet_ncard_le_two_pow (m k : ℕ) :
    (sparsityFeasibleSet m k).ncard ≤ 2 ^ m := by
  have hsub : sparsityFeasibleSet m k ⊆ Set.range (binaryIndicator (m := m)) := fun z hz ↦
    ⟨activeSupport z, binaryIndicator_activeSupport (mem_sparsityFeasibleSet_iff.mp hz).1⟩
  calc (sparsityFeasibleSet m k).ncard
      ≤ (Set.range (binaryIndicator (m := m))).ncard :=
        Set.ncard_le_ncard hsub (Set.finite_range _)
    _ = (binaryIndicator '' (Set.univ : Set (Finset (Fin m)))).ncard := by rw [Set.image_univ]
    _ = (Set.univ : Set (Finset (Fin m))).ncard :=
        Set.ncard_image_of_injective _ binaryIndicator_injective
    _ = Nat.card (Finset (Fin m)) := Set.ncard_univ _
    _ = Fintype.card (Finset (Fin m)) := Nat.card_eq_fintype_card
    _ = 2 ^ m := by rw [Fintype.card_finset, Fintype.card_fin]

/-- Upper bound on the cardinality of `mossFeasibleSet π ε k` as a sum of binomial
coefficients. -/
theorem mossFeasibleSet_ncard_le {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    (mossFeasibleSet π ε k).ncard ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose m j :=
  (Set.ncard_le_ncard (mossFeasibleSet_subset_sparsityFeasibleSet π ε k)
    (sparsityFeasibleSet_finite m k)).trans (sparsityFeasibleSet_ncard_le m k)

/-- Upper bound `(mossFeasibleSet π ε k).ncard ≤ 2 ^ m`. -/
theorem mossFeasibleSet_ncard_le_two_pow {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    (mossFeasibleSet π ε k).ncard ≤ 2 ^ m :=
  (Set.ncard_le_ncard (mossFeasibleSet_subset_sparsityFeasibleSet π ε k)
    (sparsityFeasibleSet_finite m k)).trans (sparsityFeasibleSet_ncard_le_two_pow m k)

/-- Finset cardinality bound for `(mossFeasibleSet_finite π ε k).toFinset`. -/
theorem mossFeasibleSet_toFinset_card_le {m : ℕ} (π : Fin m → ℝ) (ε : ℝ) (k : ℕ) :
    (mossFeasibleSet_finite π ε k).toFinset.card ≤ ∑ j ∈ Finset.range (k + 1), Nat.choose m j ∧
      (mossFeasibleSet_finite π ε k).toFinset.card ≤ 2 ^ m := by
  rw [← Set.ncard_eq_toFinset_card _ (mossFeasibleSet_finite π ε k)]
  exact ⟨mossFeasibleSet_ncard_le π ε k, mossFeasibleSet_ncard_le_two_pow π ε k⟩

/-- Existence of a valid cutting-plane execution trace for any valid initialization
`(S₀, z₀, ν₀)`. -/
theorem exists_cuttingPlaneRun {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) (γ : ℝ) (π : Fin m → ℝ) (ε : ℝ) (k : ℕ)
    (S₀ : Finset (EuclideanSpace ℝ (Fin m))) (z₀ : EuclideanSpace ℝ (Fin m)) (ν₀ : ℝ)
    (hz₀ : z₀ ∈ mossFeasibleSet π ε k)
    (hS₀ : ∀ c ∈ S₀, c ∈ nonnegOrthant m)
    (hν₀ : ∀ z ∈ mossFeasibleSet π ε k, ν₀ ≤ inSampleLoss M y γ z) :
    ∃ cuts zSeq νSeq, IsCuttingPlaneRun M y γ π ε k S₀ z₀ ν₀ cuts zSeq νSeq := by
  classical
  have hF_fin : (mossFeasibleSet π ε k).Finite := mossFeasibleSet_finite π ε k
  have hF_ne : (mossFeasibleSet π ε k).Nonempty := ⟨z₀, hz₀⟩
  let nextSol : ∀ S : Finset (EuclideanSpace ℝ (Fin m)), S.Nonempty →
      EuclideanSpace ℝ (Fin m) × ℝ := fun S hS ↦
    let hex := exists_isMasterILPSol M y γ hF_fin hF_ne S hS
    (Classical.choose hex, Classical.choose (Classical.choose_spec hex))
  have hnextSol : ∀ (S : Finset (EuclideanSpace ℝ (Fin m))) (hS : S.Nonempty),
      IsMasterILPSol M y γ (mossFeasibleSet π ε k) S hS (nextSol S hS).1 (nextSol S hS).2 :=
    fun S hS ↦ Classical.choose_spec
      (Classical.choose_spec (exists_isMasterILPSol M y γ hF_fin hF_ne S hS))
  let step : Finset (EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) × ℝ →
      Finset (EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) × ℝ := fun st ↦
    if inSampleLoss M y γ st.2.1 ≤ st.2.2 then st
    else
      let S' := insert st.2.1 st.1
      (S', nextSol S' (Finset.insert_nonempty st.2.1 st.1))
  let state : ℕ → Finset (EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) × ℝ :=
    fun t ↦ Nat.rec (S₀, z₀, ν₀) (fun _ st ↦ step st) t
  refine ⟨fun t ↦ (state t).1, fun t ↦ (state t).2.1, fun t ↦ (state t).2.2,
    { init_cuts := rfl, init_z := rfl, init_ν := rfl, init_z_mem := hz₀,
      init_cuts_nonneg := hS₀, init_ν_le := hν₀, step_done := ?_, step_active := ?_ }⟩
  · intro t hdone
    have hst : state (t + 1) = state t := by
      change step (state t) = state t
      dsimp only [step]
      exact ite_eq_left_iff.mpr fun hnot ↦ absurd hdone hnot
    rw [hst]
    exact ⟨rfl, rfl, rfl⟩
  · intro t hact
    have hnot : ¬ (inSampleLoss M y γ (state t).2.1 ≤ (state t).2.2) := not_le.mpr hact
    have hst : state (t + 1) =
        (insert (state t).2.1 (state t).1,
          nextSol (insert (state t).2.1 (state t).1) (Finset.insert_nonempty _ _)) := by
      change step (state t) = _
      dsimp only [step]
      exact ite_eq_right_iff.mpr fun hle ↦ absurd hle hnot
    have hcuts : (state (t + 1)).1 = insert (state t).2.1 (state t).1 := by rw [hst]
    refine ⟨fun c ↦ ?_, ⟨Finset.insert_nonempty _ _ |> fun h ↦ by rwa [← hcuts] at h, ?_⟩⟩
    · rw [hcuts, Finset.mem_insert]
    · have hsol := hnextSol (insert (state t).2.1 (state t).1) (Finset.insert_nonempty _ _)
      have hzEq : (state (t + 1)).2.1 =
          (nextSol (insert (state t).2.1 (state t).1) (Finset.insert_nonempty _ _)).1 := by
        rw [hst]
      have hνEq : (state (t + 1)).2.2 =
          (nextSol (insert (state t).2.1 (state t).1) (Finset.insert_nonempty _ _)).2 := by
        rw [hst]
      rw [hzEq, hνEq]
      simpa only [hcuts] using hsol

/-- Existence of a valid standalone cutting-plane run initialized with empty cut set `S₀ = ∅` and
valid lower bound `ν₀ = 0` for `γ > 0` and any feasible warm start `z₀`. -/
theorem exists_cuttingPlaneRun_zero_init {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (π : Fin m → ℝ) (ε : ℝ) (k : ℕ)
    {z₀ : EuclideanSpace ℝ (Fin m)} (hz₀ : z₀ ∈ mossFeasibleSet π ε k) :
    ∃ cuts zSeq νSeq, IsCuttingPlaneRun M y γ π ε k ∅ z₀ 0 cuts zSeq νSeq :=
  exists_cuttingPlaneRun M y γ π ε k ∅ z₀ 0 hz₀
    (fun _ hc ↦ absurd hc (Finset.notMem_empty _))
    (fun _ hz ↦ inSampleLoss_nonneg M y hγ
      (mem_nonnegOrthant_of_isBinaryVec
        (mem_sparsityFeasibleSet_iff.mp (mem_mossFeasibleSet_iff.mp hz).1).1))

/-- Counterexample demonstrating premature termination under the literal initialization
`ν₀ = inSampleLoss M y γ z₀`: on a genuine MOSS instance with `n = 1`, `m = 2`, `k = 1`, `γ = 1`,
`π = ![1 / 2, 1 / 2]`, `ε = 1 / 2`, `M = ![![0, 1]]`, `y = ![1]`, and feasible warm start
`z₀ = binaryIndicator {0}`, the loop condition `ν₀ < inSampleLoss M y γ z₀` is immediately false
even though `z₁ = binaryIndicator {1}` is feasible and attains strictly smaller loss `1 / 4`. -/
theorem algorithm1_literal_init_counterexample :
    let M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let z₀ : EuclideanSpace ℝ (Fin 2) := binaryIndicator ({0} : Finset (Fin 2))
    let z₁ : EuclideanSpace ℝ (Fin 2) := binaryIndicator ({1} : Finset (Fin 2))
    let ν₀ : ℝ := inSampleLoss M y 1 z₀
    z₀ ∈ mossFeasibleSet π (1 / 2) 1 ∧
      z₁ ∈ mossFeasibleSet π (1 / 2) 1 ∧
      ¬ (ν₀ < inSampleLoss M y 1 z₀) ∧
      inSampleLoss M y 1 z₀ = 1 / 2 ∧
      inSampleLoss M y 1 z₁ = 1 / 4 ∧
      ¬ IsMinOn (inSampleLoss M y 1) (mossFeasibleSet π (1 / 2) 1) z₀ := by
  set M : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of ![![0, 1]]
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set π : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  set z₀ : EuclideanSpace ℝ (Fin 2) := binaryIndicator ({0} : Finset (Fin 2))
  set z₁ : EuclideanSpace ℝ (Fin 2) := binaryIndicator ({1} : Finset (Fin 2))
  have hz₀_mem : z₀ ∈ mossFeasibleSet π (1 / 2) 1 := by
    rw [mem_mossFeasibleSet_iff, binaryIndicator_mem_sparsityFeasibleSet_iff,
      inSampleStability_binaryIndicator]
    simp [π]
  have hz₁_mem : z₁ ∈ mossFeasibleSet π (1 / 2) 1 := by
    rw [mem_mossFeasibleSet_iff, binaryIndicator_mem_sparsityFeasibleSet_iff,
      inSampleStability_binaryIndicator]
    simp [π]
  have hgram0 : gramMatrix M 1 z₀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r s; fin_cases r; fin_cases s
    rw [gramMatrix_apply, Fin.sum_univ_two]; simp [M, z₀]
  have hgram1 : gramMatrix M 1 z₁ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext r s; fin_cases r; fin_cases s
    rw [gramMatrix_apply, Fin.sum_univ_two]
    simp only [Matrix.one_apply_eq, Matrix.smul_apply, smul_eq_mul, z₁, binaryIndicator_apply,
      Finset.mem_singleton, Fin.isValue, M, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hgram1_inv :
      (gramMatrix M 1 z₁)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hgram1]
    refine Matrix.inv_eq_right_inv ?_
    ext r s; fin_cases r; fin_cases s
    simp [Matrix.mul_apply]
  have h1y : (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin y = y := by
    ext r; fin_cases r; simp [Matrix.toEuclideanLin]
  have hy_norm : ‖y‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [y]
  have hloss0 : inSampleLoss M y 1 z₀ = 1 / 2 := by
    rw [inSampleLoss_def, hgram0, inv_one, h1y, real_inner_self_eq_norm_sq, hy_norm]
    norm_num
  have hloss1 : inSampleLoss M y 1 z₁ = 1 / 4 := by
    rw [inSampleLoss_def, hgram1_inv, map_smul, LinearMap.smul_apply, h1y, inner_smul_right,
      real_inner_self_eq_norm_sq, hy_norm]
    norm_num
  refine ⟨hz₀_mem, hz₁_mem, lt_irrefl _, hloss0, hloss1, fun hmin ↦ ?_⟩
  have hle : inSampleLoss M y 1 z₀ ≤ inSampleLoss M y 1 z₁ := isMinOn_iff.mp hmin z₁ hz₁_mem
  linarith

end CuttingPlaneAlgorithm

/-! ### Part 3: Efficient Pareto Method (EPM) and Source Counterexamples -/

section EfficientParetoMethod

/-- Single-stage EPM warm-start and cut-reuse validity: for `γ > 0`, `ε₂ ≤ ε₁`, any `ε₁`-feasible
solution `zPrev`, and any nonnegative cut set `CPrev`, `zPrev` remains feasible for `ε₂`, all
previous cutting planes remain valid lower bounds on `mossFeasibleSet π ε₂ k`, and a warm-started
cutting-plane run terminates in at most `(mossFeasibleSet π ε₂ k \ CPrev).ncard + 1` iterations
at a globally optimal solution for `ε₂`. -/
theorem epm_stage_warmstart_valid {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ) (π : Fin m → ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₂ ≤ ε₁) (k : ℕ)
    {zPrev : EuclideanSpace ℝ (Fin m)} (hzPrev : zPrev ∈ mossFeasibleSet π ε₁ k)
    (CPrev : Finset (EuclideanSpace ℝ (Fin m)))
    (hCPrev : ∀ c ∈ CPrev, c ∈ nonnegOrthant m) :
    zPrev ∈ mossFeasibleSet π ε₂ k ∧
      (∀ z ∈ mossFeasibleSet π ε₂ k, ∀ c ∈ CPrev,
        cuttingPlaneVal M y γ c z ≤ inSampleLoss M y γ z) ∧
      ∃ cuts zSeq νSeq,
        IsCuttingPlaneRun M y γ π ε₂ k CPrev zPrev 0 cuts zSeq νSeq ∧
        ∃ T ≤ (mossFeasibleSet π ε₂ k \ (CPrev : Set (EuclideanSpace ℝ (Fin m)))).ncard + 1,
          inSampleLoss M y γ (zSeq T) ≤ νSeq T ∧
          zSeq T ∈ mossFeasibleSet π ε₂ k ∧
          IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π ε₂ k) (zSeq T) ∧
          νSeq T = inSampleLoss M y γ (zSeq T) := by
  have hzPrev₂ : zPrev ∈ mossFeasibleSet π ε₂ k := mossFeasibleSet_antitone_eps π hε k hzPrev
  have hcuts_valid : ∀ z ∈ mossFeasibleSet π ε₂ k, ∀ c ∈ CPrev,
      cuttingPlaneVal M y γ c z ≤ inSampleLoss M y γ z := fun z hz c hc ↦
    cuttingPlaneVal_le_inSampleLoss M y hγ (hCPrev c hc)
      (mem_nonnegOrthant_of_isBinaryVec
        (mem_sparsityFeasibleSet_iff.mp (mem_mossFeasibleSet_iff.mp hz).1).1)
  have hν0 : ∀ z ∈ mossFeasibleSet π ε₂ k, (0 : ℝ) ≤ inSampleLoss M y γ z := fun z hz ↦
    inSampleLoss_nonneg M y hγ
      (mem_nonnegOrthant_of_isBinaryVec
        (mem_sparsityFeasibleSet_iff.mp (mem_mossFeasibleSet_iff.mp hz).1).1)
  obtain ⟨cuts, zSeq, νSeq, hrun⟩ :=
    exists_cuttingPlaneRun M y γ π ε₂ k CPrev zPrev 0 hzPrev₂ hCPrev hν0
  obtain ⟨T, hTle, hdone, hmem, hmin, hgap⟩ := corollary1_cuttingPlane_convergence hγ hrun
  exact ⟨hzPrev₂, hcuts_valid, cuts, zSeq, νSeq, hrun, T, hTle, hdone, hmem, hmin, hgap⟩

/-- Multi-stage EPM correctness: for `γ > 0` and any nonincreasing sequence of feasible stability
thresholds `eps : Fin L → ℝ` (`eps r ≤ epsMax π k`), there exist an optimal solution sequence
`sols` and a monotone sequence of nonnegative cut sets `cutSets` starting from `∅` such that each
stage is computed by a warm-started cutting-plane run reusing all prior cuts, every solution is
globally optimal and weakly Pareto efficient, and the optimal loss sequence
`r ↦ inSampleLoss M y γ (sols r)` is antitone. -/
theorem epm_sequence_correctness {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) {γ : ℝ} (hγ : 0 < γ)
    (π : Fin m → ℝ) (k : ℕ) :
    ∀ {L : ℕ} (eps : Fin L → ℝ), Antitone eps → (∀ r : Fin L, eps r ≤ epsMax π k) →
      ∃ (sols : Fin L → EuclideanSpace ℝ (Fin m))
        (cutSets : Fin (L + 1) → Finset (EuclideanSpace ℝ (Fin m))),
        cutSets 0 = ∅ ∧
        (∀ s : Fin (L + 1), ∀ c ∈ cutSets s, c ∈ nonnegOrthant m) ∧
        (∀ r : Fin L, cutSets r.castSucc ⊆ cutSets r.succ) ∧
        (∀ r : Fin L,
          let zStart :=
            if r.1 = 0 then topKVec π k else sols ⟨r.1 - 1, by omega⟩
          ∃ cuts zSeq νSeq,
            IsCuttingPlaneRun M y γ π (eps r) k (cutSets r.castSucc) zStart 0 cuts zSeq νSeq ∧
            ∃ T ≤ (mossFeasibleSet π (eps r) k \
                (cutSets r.castSucc : Set (EuclideanSpace ℝ (Fin m)))).ncard + 1,
              inSampleLoss M y γ (zSeq T) ≤ νSeq T ∧
              sols r = zSeq T ∧
              cutSets r.succ = cuts T) ∧
        (∀ r : Fin L,
          sols r ∈ mossFeasibleSet π (eps r) k ∧
          IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π (eps r) k) (sols r) ∧
          Multiobjective.IsWeaklyEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π)
            (sols r)) ∧
        Antitone (fun r : Fin L ↦ inSampleLoss M y γ (sols r)) := by
  intro L
  induction L with
  | zero =>
    intro eps _ _
    refine ⟨Fin.elim0, fun _ ↦ ∅, rfl, fun _ _ hc ↦ absurd hc (Finset.notMem_empty _),
      fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r, fun r ↦ Fin.elim0 r⟩
  | succ L ih =>
    intro eps heps hleMax
    let epsPrev : Fin L → ℝ := fun r ↦ eps r.castSucc
    obtain ⟨solsPrev, cutSetsPrev, hcut0, hcutNN, hcutMono, hrunsPrev, hoptPrev, _⟩ :=
      ih epsPrev (fun _ _ hij ↦ heps (Fin.castSucc_le_castSucc_iff.mpr hij))
        (fun r ↦ hleMax r.castSucc)
    let CPrev : Finset (EuclideanSpace ℝ (Fin m)) := cutSetsPrev (Fin.last L)
    let zStartLast : EuclideanSpace ℝ (Fin m) :=
      if hL : L = 0 then topKVec π k else solsPrev ⟨L - 1, by omega⟩
    have hzStartLast : zStartLast ∈ mossFeasibleSet π (eps (Fin.last L)) k := by
      dsimp only [zStartLast]
      split_ifs with hL
      · exact mem_mossFeasibleSet_iff.mpr
          ⟨topKVec_mem_sparsityFeasibleSet π k, by rw [← epsMax_def]; exact hleMax (Fin.last L)⟩
      · have hle_eps : eps (Fin.last L) ≤ epsPrev ⟨L - 1, by omega⟩ :=
          heps (by change L - 1 ≤ L; omega)
        exact mossFeasibleSet_antitone_eps π hle_eps k (hoptPrev ⟨L - 1, by omega⟩).1
    have hν0 : ∀ z ∈ mossFeasibleSet π (eps (Fin.last L)) k, (0 : ℝ) ≤ inSampleLoss M y γ z :=
      fun z hz ↦ inSampleLoss_nonneg M y hγ
        (mem_nonnegOrthant_of_isBinaryVec
          (mem_sparsityFeasibleSet_iff.mp (mem_mossFeasibleSet_iff.mp hz).1).1)
    obtain ⟨cutsL, zSeqL, νSeqL, hrunL⟩ :=
      exists_cuttingPlaneRun M y γ π (eps (Fin.last L)) k CPrev zStartLast 0
        hzStartLast (hcutNN (Fin.last L)) hν0
    obtain ⟨TL, hTL_le, hdoneL, hmemL, hminL, _⟩ :=
      corollary1_cuttingPlane_convergence hγ hrunL
    let sols : Fin (L + 1) → EuclideanSpace ℝ (Fin m) := Fin.snoc solsPrev (zSeqL TL)
    let cutSets : Fin (L + 2) → Finset (EuclideanSpace ℝ (Fin m)) :=
      Fin.snoc cutSetsPrev (cutsL TL)
    have hsols_mem : ∀ r : Fin (L + 1),
        sols r ∈ mossFeasibleSet π (eps r) k ∧
        IsMinOn (inSampleLoss M y γ) (mossFeasibleSet π (eps r) k) (sols r) ∧
        Multiobjective.IsWeaklyEfficient (sparsityFeasibleSet m k) (mossBiObj M y γ π)
          (sols r) := by
      intro r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · simp only [sols, Fin.snoc_last]
        exact ⟨hmemL, hminL, isWeaklyEfficient_of_isMinOn_mossFeasibleSet M y γ π _ k hmemL hminL⟩
      · simp only [sols, Fin.snoc_castSucc]; exact hoptPrev i
    refine ⟨sols, cutSets, ?_, ?_, ?_, ?_, hsols_mem, fun r₁ r₂ hr ↦
      optimalLoss_mono_eps M y γ π (heps hr) k (hsols_mem r₁).1 (hsols_mem r₂).2.1⟩
    · change cutSets (0 : Fin (L + 1)).castSucc = ∅
      have h0 : cutSets (0 : Fin (L + 1)).castSucc = cutSetsPrev 0 := Fin.snoc_castSucc _ _ _
      rw [h0, hcut0]
    · intro s
      refine Fin.lastCases ?_ (fun i ↦ ?_) s
      · simp only [cutSets, Fin.snoc_last]; exact cuttingPlaneRun_cuts_nonneg hrunL TL
      · simp only [cutSets, Fin.snoc_castSucc]; exact hcutNN i
    · intro r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · have hcast : cutSets (Fin.last L).castSucc = CPrev := Fin.snoc_castSucc _ _ _
        have hsucc : cutSets (Fin.last L).succ = cutsL TL := Fin.snoc_last _ _
        rw [hcast, hsucc]
        exact cuttingPlaneRun_init_cuts_subset hrunL TL
      · have hcast : cutSets i.castSucc.castSucc = cutSetsPrev i.castSucc :=
          Fin.snoc_castSucc _ _ _
        have hsucc : cutSets i.castSucc.succ = cutSetsPrev i.succ := by
          change cutSets i.succ.castSucc = cutSetsPrev i.succ
          exact Fin.snoc_castSucc _ _ _
        rw [hcast, hsucc]
        exact hcutMono i
    · intro r
      refine Fin.lastCases ?_ (fun i ↦ ?_) r
      · dsimp only
        have hzStart_eq :
            (if (Fin.last L).1 = 0 then topKVec π k
              else sols ⟨(Fin.last L).1 - 1, by omega⟩) = zStartLast := by
          dsimp only [zStartLast, Fin.val_last]
          split_ifs with hL
          · rfl
          · change sols (⟨L - 1, by omega⟩ : Fin L).castSucc = solsPrev ⟨L - 1, by omega⟩
            exact Fin.snoc_castSucc _ _ _
        have hcast : cutSets (Fin.last L).castSucc = CPrev := Fin.snoc_castSucc _ _ _
        have hsucc : cutSets (Fin.last L).succ = cutsL TL := Fin.snoc_last _ _
        have hsol_last : sols (Fin.last L) = zSeqL TL := Fin.snoc_last _ _
        rw [hzStart_eq, hcast, hsucc, hsol_last]
        exact ⟨cutsL, zSeqL, νSeqL, hrunL, TL, hTL_le, hdoneL, rfl, rfl⟩
      · dsimp only
        have hzStart_eq :
            (if i.castSucc.1 = 0 then topKVec π k else sols ⟨i.castSucc.1 - 1, by omega⟩) =
              (if i.1 = 0 then topKVec π k else solsPrev ⟨i.1 - 1, by omega⟩) := by
          simp only [Fin.val_castSucc]
          split_ifs with hi
          · rfl
          · change sols (⟨i.1 - 1, by omega⟩ : Fin L).castSucc = solsPrev ⟨i.1 - 1, by omega⟩
            exact Fin.snoc_castSucc _ _ _
        have hcast : cutSets i.castSucc.castSucc = cutSetsPrev i.castSucc :=
          Fin.snoc_castSucc _ _ _
        have hsucc : cutSets i.castSucc.succ = cutSetsPrev i.succ := by
          change cutSets i.succ.castSucc = cutSetsPrev i.succ
          exact Fin.snoc_castSucc _ _ _
        have hsol_i : sols i.castSucc = solsPrev i := Fin.snoc_castSucc _ _ _
        rw [hzStart_eq, hcast, hsucc, hsol_i]
        exact hrunsPrev i

private lemma descSortPerm_eq_refl_fin4 {π : Fin 4 → ℝ} (hstrict : StrictAnti π) :
    descSortPerm π = Equiv.refl (Fin 4) := by
  set σ := descSortPerm π
  have hanti : Antitone (π ∘ σ) := descSortPerm_antitone π
  have hmono : StrictMono σ := by
    intro i j hij
    have hle : π (σ j) ≤ π (σ i) := hanti hij.le
    have hσle : σ i ≤ σ j := by
      by_contra hlt
      push Not at hlt
      exact not_lt_of_ge hle (hstrict hlt)
    exact lt_of_le_of_ne hσle fun heq ↦ hij.ne (σ.injective heq)
  have h01 : (σ 0).1 < (σ 1).1 := hmono (by decide)
  have h12 : (σ 1).1 < (σ 2).1 := hmono (by decide)
  have h23 : (σ 2).1 < (σ 3).1 := hmono (by decide)
  have hb0 := (σ 0).2
  have hb1 := (σ 1).2
  have hb2 := (σ 2).2
  have hb3 := (σ 3).2
  ext i
  fin_cases i
  · change (σ 0).1 = 0; omega
  · change (σ 1).1 = 1; omega
  · change (σ 2).1 = 2; omega
  · change (σ 3).1 = 3; omega

private lemma rollingWindow_counterexample_loss
    {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ nonnegOrthant 4) :
    inSampleLoss (Matrix.of ![![0, 1, 0, 0], ![0, 0, 2, 0]]) (WithLp.toLp 2 ![1, 1]) 1 z =
      (1 / 2 : ℝ) * ((1 + z 1)⁻¹ + (1 + 4 * z 2)⁻¹) := by
  set M : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 1, 0, 0], ![0, 0, 2, 0]]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hz1 : 0 ≤ z 1 := mem_nonnegOrthant_iff.mp hz 1
  have hz2 : 0 ≤ z 2 := mem_nonnegOrthant_iff.mp hz 2
  have hpos1 : (0 : ℝ) < 1 + z 1 := by linarith
  have hpos2 : (0 : ℝ) < 1 + 4 * z 2 := by linarith
  have hgram : gramMatrix M 1 z = Matrix.diagonal ![1 + z 1, 1 + 4 * z 2] := by
    ext r s
    fin_cases r <;> fin_cases s <;> (rw [gramMatrix_apply, Fin.sum_univ_four]; simp [M])
    ring
  have hinv : (gramMatrix M 1 z)⁻¹ = Matrix.diagonal ![(1 + z 1)⁻¹, (1 + 4 * z 2)⁻¹] := by
    rw [hgram]
    refine Matrix.inv_eq_right_inv ?_
    ext r s
    fin_cases r <;> fin_cases s <;>
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.diagonal_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply]
      norm_num [hpos1.ne', hpos2.ne']
  rw [inSampleLoss_def, hinv]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
    Fin.isValue, y, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  norm_num

/-- Counterexample showing that rolling-window stability thresholds fail to recover the full
Pareto frontier: on a genuine instance with `n = 2`, `m = 4`, `k = 2`, `γ = 1`,
`π = ![1, 9/10, 1/2, 1/10]` in `[0, 1]⁴`, `y = ![1, 1]`, and `M = ![![0, 1, 0, 0], ![0, 0, 2, 0]]`,
the solution `zMid = binaryIndicator {0, 2}` is strictly Pareto efficient with
`(H₁, H₂) = (3/2, 3/5)`, yet no optimal solution at any rolling-window threshold
`rollingWindowEps π 2 r` (`r + 2 ≤ 4`) achieves its bi-objective value. -/
theorem rollingWindow_misses_pareto_point :
    let M : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 1, 0, 0], ![0, 0, 2, 0]]
    let y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let π : Fin 4 → ℝ := ![1, 9 / 10, 1 / 2, 1 / 10]
    let zMid : EuclideanSpace ℝ (Fin 4) := binaryIndicator ({0, 2} : Finset (Fin 4))
    (∀ i : Fin 4, π i ∈ Set.Icc (0 : ℝ) 1) ∧
      inSampleStability π zMid = 3 / 2 ∧
      inSampleLoss M y 1 zMid = 3 / 5 ∧
      Multiobjective.IsEfficient (sparsityFeasibleSet 4 2) (mossBiObj M y 1 π) zMid ∧
      ∀ r : ℕ, r + 2 ≤ 4 →
        ∀ z ∈ mossFeasibleSet π (rollingWindowEps π 2 r) 2,
          IsMinOn (inSampleLoss M y 1) (mossFeasibleSet π (rollingWindowEps π 2 r) 2) z →
          mossBiObj M y 1 π z ≠ mossBiObj M y 1 π zMid := by
  set M : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![0, 1, 0, 0], ![0, 0, 2, 0]]
  set y : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  set π : Fin 4 → ℝ := ![1, 9 / 10, 1 / 2, 1 / 10]
  set zMid : EuclideanSpace ℝ (Fin 4) := binaryIndicator ({0, 2} : Finset (Fin 4))
  set z12 : EuclideanSpace ℝ (Fin 4) := binaryIndicator ({1, 2} : Finset (Fin 4))
  have hπ_Icc : ∀ i : Fin 4, π i ∈ Set.Icc (0 : ℝ) 1 := by
    intro i; fin_cases i <;> simp [π] <;> norm_num
  have hπ_strict : StrictAnti π := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [π] at hij ⊢ <;> norm_num
  have hperm : descSortPerm π = Equiv.refl (Fin 4) := descSortPerm_eq_refl_fin4 hπ_strict
  have hzMid_feas : zMid ∈ sparsityFeasibleSet 4 2 :=
    binaryIndicator_mem_sparsityFeasibleSet_iff.mpr (by decide)
  have hz12_feas : z12 ∈ sparsityFeasibleSet 4 2 :=
    binaryIndicator_mem_sparsityFeasibleSet_iff.mpr (by decide)
  have hH1_mid : inSampleStability π zMid = 3 / 2 := by
    rw [inSampleStability_binaryIndicator]
    have h02 : ({0, 2} : Finset (Fin 4)) = insert (0 : Fin 4) {2} := rfl
    rw [h02, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [π]
  have hH1_12 : inSampleStability π z12 = 7 / 5 := by
    rw [inSampleStability_binaryIndicator]
    have h12 : ({1, 2} : Finset (Fin 4)) = insert (1 : Fin 4) {2} := rfl
    rw [h12, Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num [π]
  have hH2_mid : inSampleLoss M y 1 zMid = 3 / 5 := by
    have hnn := mem_nonnegOrthant_of_isBinaryVec (mem_sparsityFeasibleSet_iff.mp hzMid_feas).1
    rw [rollingWindow_counterexample_loss hnn]
    simp only [zMid, binaryIndicator_apply, Finset.mem_insert, Finset.mem_singleton]
    norm_num
  have hH2_12 : inSampleLoss M y 1 z12 = 7 / 20 := by
    have hnn := mem_nonnegOrthant_of_isBinaryVec (mem_sparsityFeasibleSet_iff.mp hz12_feas).1
    rw [rollingWindow_counterexample_loss hnn]
    simp only [z12, binaryIndicator_apply, Finset.mem_insert, Finset.mem_singleton]
    norm_num
  have heff : Multiobjective.IsEfficient (sparsityFeasibleSet 4 2) (mossBiObj M y 1 π) zMid := by
    rw [Multiobjective.isEfficient_iff_eq_of_le]
    refine ⟨hzMid_feas, fun z hz hle ↦ ?_⟩
    have hz' := mem_sparsityFeasibleSet_iff.mp hz
    have hH2z := rollingWindow_counterexample_loss (mem_nonnegOrthant_of_isBinaryVec hz'.1)
    have hsum : z 0 + z 1 + z 2 + z 3 ≤ 2 := by
      have hs := hz'.2
      rw [Fin.sum_univ_four] at hs
      norm_num at hs
      exact hs
    have hH1z : inSampleStability π z =
        1 * z 0 + (9 / 10 : ℝ) * z 1 + (1 / 2 : ℝ) * z 2 + (1 / 10 : ℝ) * z 3 := by
      rw [inSampleStability_def, Fin.sum_univ_four]
      simp only [π, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rcases mossBiObj_le_iff.mp hle with ⟨h0, h1⟩
    rw [hH1_mid] at h0
    rw [hH2_mid] at h1
    have hb0 := isBinaryVec_iff.mp hz'.1 0
    have hb1 := isBinaryVec_iff.mp hz'.1 1
    have hb2 := isBinaryVec_iff.mp hz'.1 2
    have hb3 := isBinaryVec_iff.mp hz'.1 3
    have heq01 : inSampleStability π z = 3 / 2 ∧ inSampleLoss M y 1 z = 3 / 5 := by
      rcases hb0 with h0' | h0' <;> rcases hb1 with h1' | h1' <;>
        rcases hb2 with h2' | h2' <;> rcases hb3 with h3' | h3' <;>
      · rw [h0', h1', h2', h3'] at hsum hH1z
        rw [h1', h2'] at hH2z
        norm_num at hH2z
        exact ⟨by linarith, by linarith⟩
    exact mossBiObj_eq_iff.mpr ⟨heq01.1.trans hH1_mid.symm, heq01.2.trans hH2_mid.symm⟩
  have hr0 : rollingWindowEps π 2 0 = 19 / 10 := by
    rw [rollingWindowEps_eq_sum_fin π (by omega), Fin.sum_univ_two, hperm]
    simp only [Equiv.refl_apply, Fin.val_zero, Fin.val_one]
    norm_num [π]
  have hr1 : rollingWindowEps π 2 1 = 7 / 5 := by
    rw [rollingWindowEps_eq_sum_fin π (by omega), Fin.sum_univ_two, hperm]
    simp only [Equiv.refl_apply, Fin.val_zero, Fin.val_one]
    norm_num [π]
  have hr2 : rollingWindowEps π 2 2 = 3 / 5 := by
    rw [rollingWindowEps_eq_sum_fin π (by omega), Fin.sum_univ_two, hperm]
    simp only [Equiv.refl_apply, Fin.val_zero, Fin.val_one]
    norm_num [π]
  refine ⟨hπ_Icc, hH1_mid, hH2_mid, heff, fun r hr z hz hmin heqObj ↦ ?_⟩
  rcases mossBiObj_eq_iff.mp heqObj with ⟨heqH1, heqH2⟩
  have hrcases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases hrcases with rfl | rfl | rfl
  · rw [hr0] at hz
    linarith [(mem_mossFeasibleSet_iff.mp hz).2, hH1_mid]
  · rw [hr1] at hmin
    have hle := isMinOn_iff.mp hmin z12 (mem_mossFeasibleSet_iff.mpr ⟨hz12_feas, hH1_12.ge⟩)
    linarith [hH2_mid, hH2_12]
  · rw [hr2] at hmin
    have hle :=
      isMinOn_iff.mp hmin z12 (mem_mossFeasibleSet_iff.mpr ⟨hz12_feas, by linarith [hH1_12]⟩)
    linarith [hH2_mid, hH2_12]

/-- Single iteration of the literal EPM loop update: given a stage solver `solve` returning
`(zNext, cNext)` from accumulated cuts `C`, warm start `zCur`, and threshold `ε`, the literal
update inserts the previous iterate `(zCur, cCur)` into `(Z, C)` before advancing to
`(some zNext, cNext)`. -/
def epmLiteralStep {α β : Type*} (solve : Set β → Option α → ℝ → α × Set β)
    (state : Set α × Set β × Option α × Set β) (ε : ℝ) :
    Set α × Set β × Option α × Set β :=
  let (Z, C, zCur, cCur) := state
  let (zNext, cNext) := solve C zCur ε
  (Z ∪ {z | zCur = some z}, C ∪ cCur, some zNext, cNext)

/-- Definitional equation for `epmLiteralStep`. -/
lemma epmLiteralStep_def {α β : Type*} (solve : Set β → Option α → ℝ → α × Set β)
    (state : Set α × Set β × Option α × Set β) (ε : ℝ) :
    epmLiteralStep solve state ε =
      let (Z, C, zCur, cCur) := state
      let (zNext, cNext) := solve C zCur ε
      (Z ∪ {z | zCur = some z}, C ∪ cCur, some zNext, cNext) := by
  rfl

/-- Single iteration of the repaired EPM loop update: appends the newly computed optimal solution
and cutting planes `(zNext, cNext)` to `(Z, C)`. -/
def epmRepairedStep {α β : Type*} (solve : Set β → Option α → ℝ → α × Set β)
    (state : Set α × Set β × Option α × Set β) (ε : ℝ) :
    Set α × Set β × Option α × Set β :=
  let (Z, C, zCur, _) := state
  let (zNext, cNext) := solve C zCur ε
  (Z ∪ {zNext}, C ∪ cNext, some zNext, cNext)

/-- Definitional equation for `epmRepairedStep`. -/
lemma epmRepairedStep_def {α β : Type*} (solve : Set β → Option α → ℝ → α × Set β)
    (state : Set α × Set β × Option α × Set β) (ε : ℝ) :
    epmRepairedStep solve state ε =
      let (Z, C, zCur, _) := state
      let (zNext, cNext) := solve C zCur ε
      (Z ∪ {zNext}, C ∪ cNext, some zNext, cNext) := by
  rfl

/-- Counterexample demonstrating the off-by-one loop update in the literal EPM pseudocode: on a
one-element threshold sequence `[1]` for a genuine MOSS instance with unique optimal solution
`z₁ = binaryIndicator {0}`, the literal update returns `Z = ∅` (omitting `z₁`) and `C = ∅`,
whereas the repaired update returns `Z = {z₁}` and `C = {z₁}`. -/
theorem epm_literal_index_counterexample :
    let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    let π : Fin 1 → ℝ := ![1]
    let z₁ : EuclideanSpace ℝ (Fin 1) := binaryIndicator ({0} : Finset (Fin 1))
    let solve : Set (EuclideanSpace ℝ (Fin 1)) → Option (EuclideanSpace ℝ (Fin 1)) → ℝ →
        EuclideanSpace ℝ (Fin 1) × Set (EuclideanSpace ℝ (Fin 1)) :=
      fun _ _ _ ↦ (z₁, {z₁})
    let init : Set (EuclideanSpace ℝ (Fin 1)) × Set (EuclideanSpace ℝ (Fin 1)) ×
        Option (EuclideanSpace ℝ (Fin 1)) × Set (EuclideanSpace ℝ (Fin 1)) :=
      (∅, ∅, none, ∅)
    let outLit := List.foldl (epmLiteralStep solve) init [1]
    let outRep := List.foldl (epmRepairedStep solve) init [1]
    z₁ ∈ mossFeasibleSet π 1 1 ∧
      IsMinOn (inSampleLoss M y 1) (mossFeasibleSet π 1 1) z₁ ∧
      outLit.1 = ∅ ∧ z₁ ∉ outLit.1 ∧ outLit.2.1 = ∅ ∧
      outRep.1 = {z₁} ∧ z₁ ∈ outRep.1 ∧ outRep.2.1 = {z₁} := by
  set M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  set y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  set π : Fin 1 → ℝ := ![1]
  set z₁ : EuclideanSpace ℝ (Fin 1) := binaryIndicator ({0} : Finset (Fin 1))
  set solve : Set (EuclideanSpace ℝ (Fin 1)) → Option (EuclideanSpace ℝ (Fin 1)) → ℝ →
      EuclideanSpace ℝ (Fin 1) × Set (EuclideanSpace ℝ (Fin 1)) :=
    fun _ _ _ ↦ (z₁, {z₁})
  set init : Set (EuclideanSpace ℝ (Fin 1)) × Set (EuclideanSpace ℝ (Fin 1)) ×
      Option (EuclideanSpace ℝ (Fin 1)) × Set (EuclideanSpace ℝ (Fin 1)) :=
    (∅, ∅, none, ∅)
  have hz₁_mem : z₁ ∈ mossFeasibleSet π 1 1 := by
    rw [mem_mossFeasibleSet_iff, binaryIndicator_mem_sparsityFeasibleSet_iff,
      inSampleStability_binaryIndicator]
    simp [π]
  have hz₁_min : IsMinOn (inSampleLoss M y 1) (mossFeasibleSet π 1 1) z₁ := by
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    have hz' := mem_mossFeasibleSet_iff.mp hz
    have hbin := isBinaryVec_iff.mp (mem_sparsityFeasibleSet_iff.mp hz'.1).1 0
    have hstab : inSampleStability π z = z 0 := by
      rw [inSampleStability_def, Fin.sum_univ_one]
      simp [π]
    have hz0 : z 0 = 1 := by
      rcases hbin with h0 | h1
      · linarith [hz'.2, hstab]
      · exact h1
    have hzeq : z = z₁ := by
      ext i; fin_cases i; simp [z₁, hz0]
    rw [hzeq]
  have hlit_Z : (List.foldl (epmLiteralStep solve) init [1]).1 = ∅ := by
    simp only [List.foldl_cons, List.foldl_nil, epmLiteralStep_def, init, solve,
      Set.empty_union]
    ext z; simp
  have hlit_C : (List.foldl (epmLiteralStep solve) init [1]).2.1 = ∅ := by
    simp only [List.foldl_cons, List.foldl_nil, epmLiteralStep_def, init, solve,
      Set.empty_union]
  have hrep_Z : (List.foldl (epmRepairedStep solve) init [1]).1 = {z₁} := by
    simp only [List.foldl_cons, List.foldl_nil, epmRepairedStep_def, init, solve,
      Set.empty_union]
  have hrep_C : (List.foldl (epmRepairedStep solve) init [1]).2.1 = {z₁} := by
    simp only [List.foldl_cons, List.foldl_nil, epmRepairedStep_def, init, solve,
      Set.empty_union]
  refine ⟨hz₁_mem, hz₁_min, hlit_Z, ?_, hlit_C, hrep_Z, ?_, hrep_C⟩
  · rw [hlit_Z]; exact Set.notMem_empty z₁
  · rw [hrep_Z]; exact Set.mem_singleton z₁

end EfficientParetoMethod

end

end Papers.arxiv_2506_08030
