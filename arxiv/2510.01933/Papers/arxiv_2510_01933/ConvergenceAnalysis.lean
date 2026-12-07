module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thor Catteau, Benjamin Glancy, Allen
   Holder, Angela Milkowski, Alexa Renner, Connor Tasik, Rebecca Testa, "Central Path Art",
   arXiv:2510.01933 (v1), https://arxiv.org/abs/2510.01933v1, DOI:
   https://doi.org/10.1080/17513472.2026.2713542. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.AnalyticCenter
public import Papers.arxiv_2510_01933.ImplicitRegularity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Sequences

/-!
# Convergence Analysis of Linear Central Paths (Section 3)

Formalization of Section 3 of Catteau, Glancy, Holder, Milkowski, Renner,
Tasik, and Testa, *Central Path Art* (`arXiv:2510.01933v1`):

1. **Linear-constraint central path system (`AffineConvexSystem`)**: standing assumptions for
   $G(x) = A x - b$ and conversion to `SmoothConvexSystem`.
2. **Boundedness of primal-dual level sets (Theorem 3) and Corollary 1**: `primalDualLevelSet`,
`isBounded_primalDualLevelSet`, and
   `isBounded_range_along_tendsto_zero`.
3. **Support sets (`supportSet`), strict complementarity, primal-dual LP optimality, analytic
   centers, and convergence as $\mu \downarrow 0$ and $\mu \uparrow \infty$ (Theorem 4)**:
   `unique_faceAnalyticCenter`, `unique_analyticCenter`,
   `eq_analyticCenter_of_isAnalyticCenter`, `exists_tendsto_primalSlackPath_zero`,
   `exists_dualOptimal_strictlyComplementary_of_zero`, and `exists_tendsto_primalSlackPath_atTop`.
-/

public section

namespace Papers.arxiv_2510_01933

open Filter Set PaperLib
open scoped Matrix Topology BigOperators

/-! ### 6. Linear-Constraint Central Path System -/

section LinearSystem

/-- Linear-constraint convex system $G(x) = A x - b$ satisfying the standing assumptions of
Sections 2 and 3 of *Central Path Art*: $A \in \mathbb{R}^{m \times n}$ has full column rank,
the strict interior $\{x : A x < b\}$ is nonempty, and the feasible polytope
$\{x : A x \le b\}$ is compact. -/
structure AffineConvexSystem (m n : ℕ) where
  /-- Constraint matrix $A \in \mathbb{R}^{m \times n}$. -/
  A : Matrix (Fin m) (Fin n) ℝ
  /-- Right-hand side vector $b \in \mathbb{R}^m$. -/
  b : Fin m → ℝ
  /-- Full column rank assumption on $A$. -/
  fullColumnRank : Function.Injective A.mulVec
  /-- Nonemptiness of the strict interior $\{x : A x < b\}$. -/
  nonempty_strictInterior : (Optimization.polyhedronStrictInterior A b).Nonempty
  /-- Compactness of the feasible polytope $\{x : A x \le b\}$. -/
  isCompact_feasibleSet : IsCompact (A.halfspacePolyhedron b)

variable {m n : ℕ}

/-- Constraint map $G(x) = A x - b$ associated with `L : AffineConvexSystem m n`. -/
@[expose] def AffineConvexSystem.G (L : AffineConvexSystem m n) (x : Fin n → ℝ) : Fin m → ℝ :=
  L.A *ᵥ x - L.b

@[simp]
theorem AffineConvexSystem.G_apply (L : AffineConvexSystem m n) (x : Fin n → ℝ) :
    L.G x = L.A *ᵥ x - L.b :=
  rfl

/-- Conversion of `L : AffineConvexSystem m n` into a `SmoothConvexSystem m n`. -/
@[expose] def AffineConvexSystem.toSmoothConvexSystem (L : AffineConvexSystem m n) :
    SmoothConvexSystem m n where
  G := L.G
  contDiff_G := by
    rw [contDiff_pi]
    intro i
    have hlin : (fun x : Fin n → ℝ ↦ L.G x i) =
        (fun x : Fin n → ℝ ↦ (∑ j : Fin n, L.A i j * x j) - L.b i) := by
      ext x; simp [AffineConvexSystem.G, Matrix.mulVec, dotProduct]
    rw [hlin]
    refine (ContDiff.sum fun j _ ↦ ?_).sub contDiff_const
    exact contDiff_const.mul ((contDiff_pi.mp contDiff_id) j)
  convex_component := fun i ↦ by
    refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    simp only [AffineConvexSystem.G, Pi.sub_apply, Matrix.mulVec, dotProduct, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ j : Fin n, L.A i j * (a * x j + b * y j) =
        a * ∑ j : Fin n, L.A i j * x j + b * ∑ j : Fin n, L.A i j * y j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]
    linear_combination L.b i * hab
  fullColumnRank := fun x ↦ by
    change Function.Injective (jac (fun y ↦ L.A *ᵥ y - L.b) x).mulVec
    rw [jac_affine_sub]
    exact L.fullColumnRank
  nonempty_strictInterior := by
    obtain ⟨x, hx⟩ := L.nonempty_strictInterior
    exact ⟨x, fun i ↦ sub_neg.mpr ((Optimization.mem_polyhedronStrictInterior_iff.mp hx) i)⟩
  isCompact_feasible := by
    convert L.isCompact_feasibleSet using 1
    ext x
    change (∀ i, L.G x i ≤ 0) ↔ x ∈ L.A.halfspacePolyhedron L.b
    simp only [AffineConvexSystem.G_apply, Pi.sub_apply, sub_nonpos,
      Matrix.mem_halfspacePolyhedron_iff]
    exact Iff.rfl

@[simp]
theorem AffineConvexSystem.toSmoothConvexSystem_G (L : AffineConvexSystem m n) :
    L.toSmoothConvexSystem.G = L.G := rfl

@[simp]
theorem AffineConvexSystem.toSmoothConvexSystem_feasibleSet (L : AffineConvexSystem m n) :
    L.toSmoothConvexSystem.feasibleSet = L.A.halfspacePolyhedron L.b := by
  ext x
  simp only [SmoothConvexSystem.mem_feasibleSet_iff, AffineConvexSystem.toSmoothConvexSystem_G,
    AffineConvexSystem.G_apply, Pi.sub_apply, sub_nonpos, Matrix.mem_halfspacePolyhedron_iff]
  exact Iff.rfl

/-- Equivalence between `kktSystem L.G c μ x s y` and the linear primal-dual KKT equations
`(5)`: $A x + s = b$, $A^T y = c$, $S y = \mu e$, $s > 0$, $y > 0$. -/
theorem kktSystem_affine_iff (L : AffineConvexSystem m n) (c : Fin n → ℝ) (μ : ℝ)
    (x : Fin n → ℝ) (s y : Fin m → ℝ) :
    kktSystem L.G c μ x s y ↔
      L.Aᵀ *ᵥ y = c ∧ L.A *ᵥ x + s = L.b ∧
        (∀ i : Fin m, s i * y i = μ) ∧ (∀ i : Fin m, 0 < s i) ∧ (∀ i : Fin m, 0 < y i) := by
  change kktSystem (fun z ↦ L.A *ᵥ z - L.b) c μ x s y ↔ _
  rw [kktSystem_def, jac_affine_sub]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, ?_, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, ?_, h3, h4, h5⟩⟩
  · ext i
    have hi := congr_fun h2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith
  · ext i
    have hi := congr_fun h2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hi ⊢
    linarith

end LinearSystem

/-! ### 7. Boundedness of Primal-Dual Level Sets (Theorem 3 & Corollary 1) -/

section Boundedness

variable {m n : ℕ}

/-- Primal-dual level set
$\mathcal{B}(M) = \{(x, y, s) : A x + s = b, \, A^T y = c, \, y > 0, \, s > 0, \, s^T y \le M\}$
studied in Theorem 3. -/
def primalDualLevelSet (L : AffineConvexSystem m n) (c : Fin n → ℝ) (M : ℝ) :
    Set ((Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) :=
  {p | L.A *ᵥ p.1 + p.2.2 = L.b ∧ L.Aᵀ *ᵥ p.2.1 = c ∧
    (∀ i : Fin m, 0 < p.2.1 i) ∧ (∀ i : Fin m, 0 < p.2.2 i) ∧ p.2.2 ⬝ᵥ p.2.1 ≤ M}

private lemma ortho_slack_dual {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ} {c : Fin n → ℝ}
    {x₁ x₂ : Fin n → ℝ} {s₁ s₂ y₁ y₂ : Fin m → ℝ}
    (h1 : A *ᵥ x₁ + s₁ = b) (h2 : A *ᵥ x₂ + s₂ = b)
    (hd1 : Aᵀ *ᵥ y₁ = c) (hd2 : Aᵀ *ᵥ y₂ = c) :
    (s₁ - s₂) ⬝ᵥ (y₁ - y₂) = 0 := by
  have hs : s₁ - s₂ = A *ᵥ (x₂ - x₁) := by
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib] at hi1 hi2 ⊢
    linarith
  have hy : Aᵀ *ᵥ (y₁ - y₂) = 0 := by
    ext j
    have hj1 := congr_fun hd1 j
    have hj2 := congr_fun hd2 j
    simp only [Pi.sub_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, mul_sub,
      Finset.sum_sub_distrib] at hj1 hj2 ⊢
    linarith
  calc (s₁ - s₂) ⬝ᵥ (y₁ - y₂)
    _ = (A *ᵥ (x₂ - x₁)) ⬝ᵥ (y₁ - y₂) := by rw [hs]
    _ = ∑ i : Fin m, (∑ j : Fin n, A i j * (x₂ j - x₁ j)) * (y₁ i - y₂ i) := rfl
    _ = ∑ j : Fin n, (x₂ j - x₁ j) * (∑ i : Fin m, A i j * (y₁ i - y₂ i)) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (x₂ - x₁) ⬝ᵥ (Aᵀ *ᵥ (y₁ - y₂)) := rfl
    _ = 0 := by rw [hy, dotProduct_zero]

private lemma isBounded_of_coord_bounds {k : ℕ} {S : Set (Fin k → ℝ)}
    (hbd : ∀ i : Fin k, ∃ a b : ℝ, ∀ x ∈ S, x i ∈ Set.Icc a b) :
    Bornology.IsBounded S := by
  choose a b hab using hbd
  have hsub : S ⊆ Set.pi Set.univ fun i : Fin k ↦ Set.Icc (a i) (b i) :=
    fun x hx i _ ↦ hab i x hx
  exact ((isCompact_univ_pi fun i ↦ isCompact_Icc).isBounded).subset hsub

private lemma isBounded_range_of_tendsto_atTop {α : Type*} [SeminormedAddCommGroup α]
    {u : ℕ → α} {a : α} (hu : Tendsto u atTop (𝓝 a)) :
    Bornology.IsBounded (Set.range u) := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  refine isBounded_iff_forall_norm_le.mpr
    ⟨max (‖a‖ + 1) (∑ j ∈ Finset.range (N + 1), ‖u j‖), ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : N ≤ k
  · have hd : ‖u k - a‖ ≤ 1 := by simpa [dist_eq_norm] using (hN k hk).le
    have htri : ‖u k‖ ≤ ‖a‖ + 1 := by
      calc ‖u k‖ = ‖(u k - a) + a‖ := by abel_nf
        _ ≤ ‖u k - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ ‖a‖ + 1 := by linarith
    exact htri.trans (le_max_left _ _)
  · push Not at hk
    have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (u j)) hmem).trans (le_max_right _ _)

/-- **Theorem 3** (lines 456–485): For any $M \in \mathbb{R}$, the
primal-dual level set
$\mathcal{B}(M) = \{(x, y, s) : A x + s = b, \, A^T y = c, \, y > 0, \, s > 0, \, s^T y \le M\}$
is bounded. -/
theorem isBounded_primalDualLevelSet (L : AffineConvexSystem m n) (c : Fin n → ℝ) (M : ℝ) :
    Bornology.IsBounded (primalDualLevelSet L c M) := by
  by_cases hempty : (primalDualLevelSet L c M).Nonempty
  · obtain ⟨⟨x₀, y₀, s₀⟩, h₀⟩ := hempty
    obtain ⟨hx₀, hy₀, hy₀_pos, hs₀_pos, _⟩ := h₀
    have hortho_bound : ∀ p ∈ primalDualLevelSet L c M,
        s₀ ⬝ᵥ p.2.1 + p.2.2 ⬝ᵥ y₀ ≤ s₀ ⬝ᵥ y₀ + M := by
      rintro ⟨x, y, s⟩ ⟨hx, hy, _, _, hdot⟩
      have hortho := ortho_slack_dual hx₀ hx hy₀ hy
      have hexp : (s₀ - s) ⬝ᵥ (y₀ - y) =
          s₀ ⬝ᵥ y₀ - s₀ ⬝ᵥ y - s ⬝ᵥ y₀ + s ⬝ᵥ y := by
        simp only [dotProduct, Pi.sub_apply]
        calc ∑ i, (s₀ i - s i) * (y₀ i - y i)
          _ = ∑ i, (s₀ i * y₀ i - s₀ i * y i - s i * y₀ i + s i * y i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i, s₀ i * y₀ i - ∑ i, s₀ i * y i - ∑ i, s i * y₀ i + ∑ i, s i * y i := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      linarith
    have hx_bd : Bornology.IsBounded (Prod.fst '' primalDualLevelSet L c M) := by
      refine L.isCompact_feasibleSet.isBounded.subset ?_
      rintro _ ⟨⟨x, y, s⟩, ⟨hx, _, _, hs_pos, _⟩, rfl⟩
      rw [Matrix.mem_halfspacePolyhedron_iff]
      intro i
      have hi := congr_fun hx i
      simp only [Pi.add_apply] at hi
      linarith [(hs_pos i).le]
    have hy_bd : Bornology.IsBounded ((fun p ↦ p.2.1) '' primalDualLevelSet L c M) := by
      refine isBounded_of_coord_bounds fun i ↦ ⟨0, (s₀ ⬝ᵥ y₀ + M) / s₀ i, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(hp.2.2.1 i).le, ?_⟩
      rw [le_div_iff₀ (hs₀_pos i), mul_comm]
      have hterm_le : s₀ i * p.2.1 i ≤ s₀ ⬝ᵥ p.2.1 :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hs₀_pos j).le (hp.2.2.1 j).le)
          (Finset.mem_univ i)
      have hsum2_nonneg : 0 ≤ p.2.2 ⬝ᵥ y₀ :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp.2.2.2.1 j).le (hy₀_pos j).le
      linarith [hortho_bound p hp]
    have hs_bd : Bornology.IsBounded ((fun p ↦ p.2.2) '' primalDualLevelSet L c M) := by
      refine isBounded_of_coord_bounds fun i ↦ ⟨0, (s₀ ⬝ᵥ y₀ + M) / y₀ i, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      refine ⟨(hp.2.2.2.1 i).le, ?_⟩
      rw [le_div_iff₀ (hy₀_pos i)]
      have hterm_le : p.2.2 i * y₀ i ≤ p.2.2 ⬝ᵥ y₀ :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hp.2.2.2.1 j).le (hy₀_pos j).le)
          (Finset.mem_univ i)
      have hsum1_nonneg : 0 ≤ s₀ ⬝ᵥ p.2.1 :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (hs₀_pos j).le (hp.2.2.1 j).le
      linarith [hortho_bound p hp]
    refine (hx_bd.prod (hy_bd.prod hs_bd)).subset ?_
    intro p hp
    exact ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hempty
    rw [hempty]
    exact Bornology.isBounded_empty

/-- **Corollary 1** (lines 488–491): If $\mu^k > 0$ and
$\mu^k \to 0$ as $k \to \infty$, then the sequence of primal-dual central path iterates
$(x(\mu^k), y(\mu^k), s(\mu^k))$ is bounded. -/
theorem isBounded_range_along_tendsto_zero (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    {μs : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < μs k) (htend : Tendsto μs atTop (𝓝 0)) :
    Bornology.IsBounded (Set.range fun k : ℕ ↦
      (primalPath L.toSmoothConvexSystem c (μs k),
       dualPath L.toSmoothConvexSystem c (μs k),
       slackPath L.toSmoothConvexSystem c (μs k))) := by
  obtain ⟨M₀, hM₀⟩ := (isBounded_range_of_tendsto_atTop htend).exists_pos_norm_le
  refine (isBounded_primalDualLevelSet L c ((m : ℝ) * M₀)).subset ?_
  rintro _ ⟨k, rfl⟩
  have hkkt := (kktSystem_affine_iff L c (μs k) _ _ _).mp
    (kktSystem_paths L.toSmoothConvexSystem c (hpos k))
  refine ⟨hkkt.2.1, hkkt.1, hkkt.2.2.2.2, hkkt.2.2.2.1, ?_⟩
  have hdot : slackPath L.toSmoothConvexSystem c (μs k) ⬝ᵥ
      dualPath L.toSmoothConvexSystem c (μs k) = (m : ℝ) * μs k := by
    simp [dotProduct, hkkt.2.2.1]
  have hle_M₀ : μs k ≤ M₀ := (le_abs_self (μs k)).trans (hM₀.2 (μs k) ⟨k, rfl⟩)
  rw [hdot]
  exact mul_le_mul_of_nonneg_left hle_M₀ (Nat.cast_nonneg m)

end Boundedness

/-! ### 8. Support Sets, Analytic Centers, and Central Path Convergence (Theorem 4) -/

section Convergence

variable {m n : ℕ}

/-- Support set $\sigma(v) = \{i : v_i \neq 0\}$ of a finite-dimensional vector $v$ (Section 3). -/
noncomputable def supportSet {k : ℕ} (v : Fin k → ℝ) : Finset (Fin k) :=
  Finset.univ.filter fun i ↦ v i ≠ 0

@[simp]
theorem mem_supportSet_iff {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    i ∈ supportSet v ↔ v i ≠ 0 := by
  simp [supportSet]

/-- Primal linear program feasibility: $A x + s = b$ and $s \ge 0$. -/
def IsPrimalLPFeasible (L : AffineConvexSystem m n) (x : Fin n → ℝ) (s : Fin m → ℝ) : Prop :=
  L.A *ᵥ x + s = L.b ∧ ∀ i : Fin m, 0 ≤ s i

/-- Primal linear program optimality for $\max \{c^T x : A x + s = b, \, s \ge 0\}$. -/
def IsPrimalLPOptimal (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    (x_star : Fin n → ℝ) (s_star : Fin m → ℝ) : Prop :=
  IsPrimalLPFeasible L x_star s_star ∧
    ∀ x : Fin n → ℝ, ∀ s : Fin m → ℝ, IsPrimalLPFeasible L x s → c ⬝ᵥ x ≤ c ⬝ᵥ x_star

/-- Dual linear program feasibility: $A^T y = c$ and $y \ge 0$. -/
def IsDualLPFeasible (L : AffineConvexSystem m n) (c : Fin n → ℝ) (y : Fin m → ℝ) : Prop :=
  L.Aᵀ *ᵥ y = c ∧ ∀ i : Fin m, 0 ≤ y i

/-- Dual linear program optimality for $\min \{b^T y : A^T y = c, \, y \ge 0\}$. -/
def IsDualLPOptimal (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    (y_star : Fin m → ℝ) : Prop :=
  IsDualLPFeasible L c y_star ∧
    ∀ y : Fin m → ℝ, IsDualLPFeasible L c y → L.b ⬝ᵥ y_star ≤ L.b ⬝ᵥ y

/-- Face analytic center characterization on a fixed support set $S$:
$(x^*, s^*)$ is primal LP optimal with $\sigma(s^*) = S$ and maximizes $\sum_{i \in S} \ln(s_i)$
over $\{A x + s = b, \, s_S > 0, \, s_{\neg S} = 0, \, c^T x = c^T x^*\}$. -/
def IsFaceAnalyticCenter (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    (S : Finset (Fin m)) (x_star : Fin n → ℝ) (s_star : Fin m → ℝ) : Prop :=
  IsPrimalLPOptimal L c x_star s_star ∧
    supportSet s_star = S ∧
    (∀ i ∈ S, 0 < s_star i) ∧
    ∀ x : Fin n → ℝ, ∀ s : Fin m → ℝ,
      L.A *ᵥ x + s = L.b →
      (∀ i ∈ S, 0 < s i) →
      (∀ i ∉ S, s i = 0) →
      c ⬝ᵥ x = c ⬝ᵥ x_star →
      ∑ i ∈ S, Real.log (s i) ≤ ∑ i ∈ S, Real.log (s_star i)

/-- Interior analytic center characterization: $(x^c, s^c)$ satisfies
$A x^c + s^c = b$ with $x^c$ the `Optimization.IsAnalyticCenter` of $(A, b)$, maximizing
$\sum_{i=1}^m \ln(s_i)$ over $\{A x + s = b, \, s > 0\}$. -/
def IsAnalyticCenter (L : AffineConvexSystem m n)
    (x_c : Fin n → ℝ) (s_c : Fin m → ℝ) : Prop :=
  L.A *ᵥ x_c + s_c = L.b ∧ Optimization.IsAnalyticCenter L.A L.b x_c

/-- Equivalence between `IsAnalyticCenter L x_c s_c` and the explicit log-barrier maximization
characterization over $\{A x + s = b, \, s > 0\}$. -/
theorem isAnalyticCenter_iff (L : AffineConvexSystem m n)
    (x_c : Fin n → ℝ) (s_c : Fin m → ℝ) :
    IsAnalyticCenter L x_c s_c ↔
      L.A *ᵥ x_c + s_c = L.b ∧
        (∀ i : Fin m, 0 < s_c i) ∧
        ∀ x : Fin n → ℝ, ∀ s : Fin m → ℝ,
          L.A *ᵥ x + s = L.b →
          (∀ i : Fin m, 0 < s i) →
          ∑ i : Fin m, Real.log (s i) ≤ ∑ i : Fin m, Real.log (s_c i) := by
  rw [IsAnalyticCenter, Optimization.isAnalyticCenter_iff]
  constructor
  · rintro ⟨hc, hx_int, hmin⟩
    have hs_c : s_c = fun i ↦ L.b i - (L.A *ᵥ x_c) i := by
      ext i
      have hi := congr_fun hc i
      simp only [Pi.add_apply] at hi
      linarith
    refine ⟨hc, fun i ↦ ?_, fun x s hxs hs_pos ↦ ?_⟩
    · rw [hs_c]
      exact sub_pos.mpr ((Optimization.mem_polyhedronStrictInterior_iff.mp hx_int) i)
    · have hx_int' : x ∈ Optimization.polyhedronStrictInterior L.A L.b := by
        rw [Optimization.mem_polyhedronStrictInterior_iff]
        intro i
        have hi := congr_fun hxs i
        simp only [Pi.add_apply] at hi
        linarith [hs_pos i]
      have hle : Optimization.logBarrierPotential L.A L.b x_c ≤
          Optimization.logBarrierPotential L.A L.b x := hmin hx_int'
      simp only [Optimization.logBarrierPotential_def] at hle
      have hs : s = fun i ↦ L.b i - (L.A *ᵥ x) i := by
        ext i
        have hi := congr_fun hxs i
        simp only [Pi.add_apply] at hi
        linarith
      rw [hs_c, hs]
      linarith
  · rintro ⟨hc, hsc_pos, hmax⟩
    have hs_c : s_c = fun i ↦ L.b i - (L.A *ᵥ x_c) i := by
      ext i
      have hi := congr_fun hc i
      simp only [Pi.add_apply] at hi
      linarith
    have hx_int : x_c ∈ Optimization.polyhedronStrictInterior L.A L.b := by
      rw [Optimization.mem_polyhedronStrictInterior_iff]
      intro i
      have hi := congr_fun hc i
      simp only [Pi.add_apply] at hi
      linarith [hsc_pos i]
    refine ⟨hc, hx_int, fun x hx_int' ↦ ?_⟩
    change Optimization.logBarrierPotential L.A L.b x_c ≤
      Optimization.logBarrierPotential L.A L.b x
    simp only [Optimization.logBarrierPotential_def]
    let s : Fin m → ℝ := fun i ↦ L.b i - (L.A *ᵥ x) i
    have hxs : L.A *ᵥ x + s = L.b := by
      ext i
      simp only [s, Pi.add_apply]
      ring
    have hs_pos : ∀ i : Fin m, 0 < s i := fun i ↦
      sub_pos.mpr ((Optimization.mem_polyhedronStrictInterior_iff.mp hx_int') i)
    have hle := hmax x s hxs hs_pos
    dsimp only [s] at hle
    rw [hs_c] at hle
    linarith

private lemma log_midpoint_le_conv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * Real.log a + (1 / 2 : ℝ) * Real.log b ≤
      Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
  set u := (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b
  have hu : 0 < u := by dsimp [u]; linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha hu)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hu)
  rw [Real.log_div ha.ne' hu.ne'] at h1
  rw [Real.log_div hb.ne' hu.ne'] at h2
  have hsum : a / u + b / u = 2 := by rw [← add_div, div_eq_iff hu.ne']; dsimp [u]; ring
  linarith

private lemma log_midpoint_lt_conv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hne : a ≠ b) :
    (1 / 2 : ℝ) * Real.log a + (1 / 2 : ℝ) * Real.log b <
      Real.log ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) := by
  set u := (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b
  have hu : 0 < u := by dsimp [u]; linarith
  have hne1 : a / u ≠ 1 := by
    intro h; rw [div_eq_one_iff_eq hu.ne'] at h; apply hne; dsimp [u] at h; linarith
  have hexp : a / u < Real.exp (a / u - 1) := by
    have := Real.add_one_lt_exp (sub_ne_zero.mpr hne1); linarith
  have h1 : Real.log (a / u) < a / u - 1 := by
    have hlt := Real.log_lt_log (div_pos ha hu) hexp; rwa [Real.log_exp] at hlt
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb hu)
  rw [Real.log_div ha.ne' hu.ne'] at h1
  rw [Real.log_div hb.ne' hu.ne'] at h2
  have hsum : a / u + b / u = 2 := by rw [← add_div, div_eq_iff hu.ne']; dsimp [u]; ring
  linarith

/-- Uniqueness of the face analytic center `(x*, s*)` on any fixed support set `S`. -/
theorem unique_faceAnalyticCenter (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    (S : Finset (Fin m)) {x₁ x₂ : Fin n → ℝ} {s₁ s₂ : Fin m → ℝ}
    (h₁ : IsFaceAnalyticCenter L c S x₁ s₁)
    (h₂ : IsFaceAnalyticCenter L c S x₂ s₂) :
    x₁ = x₂ ∧ s₁ = s₂ := by
  have hs_eq : s₁ = s₂ := by
    by_contra hne
    have hzero₁ : ∀ i ∉ S, s₁ i = 0 := fun i hi ↦ by
      rw [← h₁.2.1, mem_supportSet_iff, not_not] at hi; exact hi
    have hzero₂ : ∀ i ∉ S, s₂ i = 0 := fun i hi ↦ by
      rw [← h₂.2.1, mem_supportSet_iff, not_not] at hi; exact hi
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, s₁ i₀ ≠ s₂ i₀ := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hi₀_mem : i₀ ∈ S := by
      by_contra hnot
      exact hi₀ ((hzero₁ i₀ hnot).trans (hzero₂ i₀ hnot).symm)
    let xm : Fin n → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
    let sm : Fin m → ℝ := (1 / 2 : ℝ) • s₁ + (1 / 2 : ℝ) • s₂
    have hfeas_m : L.A *ᵥ xm + sm = L.b := by
      ext j
      have hj1 := congr_fun h₁.1.1.1 j
      have hj2 := congr_fun h₂.1.1.1 j
      simp only [xm, sm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        mul_add, Finset.sum_add_distrib] at hj1 hj2 ⊢
      have hs1 : ∑ x, L.A j x * (1 / 2 * x₁ x) = 1 / 2 * ∑ x, L.A j x * x₁ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      have hs2 : ∑ x, L.A j x * (1 / 2 * x₂ x) = 1 / 2 * ∑ x, L.A j x * x₂ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hpos_m : ∀ i ∈ S, 0 < sm i := fun i hi ↦ by
      simp only [sm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [h₁.2.2.1 i hi, h₂.2.2.1 i hi]
    have hzero_m : ∀ i ∉ S, sm i = 0 := fun i hi ↦ by
      simp [sm, hzero₁ i hi, hzero₂ i hi]
    have hdot_eq : c ⬝ᵥ x₁ = c ⬝ᵥ x₂ :=
      le_antisymm (h₂.1.2 x₁ s₁ h₁.1.1) (h₁.1.2 x₂ s₂ h₂.1.1)
    have hdot_m : c ⬝ᵥ xm = c ⬝ᵥ x₁ := by
      have : c ⬝ᵥ xm = (1 / 2 : ℝ) * (c ⬝ᵥ x₁) + (1 / 2 : ℝ) * (c ⬝ᵥ x₂) := by
        simp only [xm, Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    have hle_m := h₁.2.2.2 xm sm hfeas_m hpos_m hzero_m hdot_m
    have hval_eq : ∑ i ∈ S, Real.log (s₁ i) = ∑ i ∈ S, Real.log (s₂ i) :=
      le_antisymm (h₂.2.2.2 x₁ s₁ h₁.1.1.1 h₁.2.2.1 hzero₁ hdot_eq)
        (h₁.2.2.2 x₂ s₂ h₂.1.1.1 h₂.2.2.1 hzero₂ hdot_eq.symm)
    have hstrict : ∑ i ∈ S, ((1 / 2 : ℝ) * Real.log (s₁ i) + (1 / 2 : ℝ) * Real.log (s₂ i)) <
        ∑ i ∈ S, Real.log (sm i) :=
      Finset.sum_lt_sum (fun i hi ↦ log_midpoint_le_conv (h₁.2.2.1 i hi) (h₂.2.2.1 i hi))
        ⟨i₀, hi₀_mem, log_midpoint_lt_conv (h₁.2.2.1 i₀ hi₀_mem) (h₂.2.2.1 i₀ hi₀_mem) hi₀⟩
    have hsplit : ∑ i ∈ S, ((1 / 2 : ℝ) * Real.log (s₁ i) + (1 / 2 : ℝ) * Real.log (s₂ i)) =
        (1 / 2 : ℝ) * ∑ i ∈ S, Real.log (s₁ i) + (1 / 2 : ℝ) * ∑ i ∈ S, Real.log (s₂ i) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hx_eq : x₁ = x₂ := by
    have hAx : L.A *ᵥ (x₁ - x₂) = 0 := by
      ext i
      have hi1 := congr_fun h₁.1.1.1 i
      have hi2 := congr_fun h₂.1.1.1 i
      rw [← hs_eq] at hi2
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, Pi.sub_apply,
        mul_sub, Finset.sum_sub_distrib] at hi1 hi2 ⊢
      linarith
    exact sub_eq_zero.mp (L.fullColumnRank (by simpa using hAx))
  exact ⟨hx_eq, hs_eq⟩

/-- Uniqueness of the interior analytic center `(x^c, s^c)`. -/
theorem unique_analyticCenter (L : AffineConvexSystem m n)
    {x₁ x₂ : Fin n → ℝ} {s₁ s₂ : Fin m → ℝ}
    (h₁ : IsAnalyticCenter L x₁ s₁)
    (h₂ : IsAnalyticCenter L x₂ s₂) :
    x₁ = x₂ ∧ s₁ = s₂ := by
  have hx_eq : x₁ = x₂ :=
    Optimization.IsAnalyticCenter.eq_of_isAnalyticCenter
      L.isCompact_feasibleSet.isBounded h₁.2 h₂.2
  have hs_eq : s₁ = s₂ := by
    have h1 := h₁.1
    have h2 := h₂.1
    rw [hx_eq] at h1
    ext i
    have hi1 := congr_fun h1 i
    have hi2 := congr_fun h2 i
    simp only [Pi.add_apply] at hi1 hi2
    linarith
  exact ⟨hx_eq, hs_eq⟩

/-- Any primal component `x_c` of `IsAnalyticCenter L x_c s_c` equals the canonical
`Optimization.analyticCenter L.A L.b`. -/
theorem eq_analyticCenter_of_isAnalyticCenter (L : AffineConvexSystem m n)
    {x_c : Fin n → ℝ} {s_c : Fin m → ℝ} (h : IsAnalyticCenter L x_c s_c) :
    x_c = Optimization.analyticCenter L.A L.b :=
  Optimization.IsAnalyticCenter.eq_analyticCenter L.isCompact_feasibleSet.isBounded h.2

private lemma lp_optimal_of_kkt_limit (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    {x_star : Fin n → ℝ} {s_star y_star : Fin m → ℝ}
    (hp : L.A *ᵥ x_star + s_star = L.b) (hd : L.Aᵀ *ᵥ y_star = c)
    (hs_nonneg : ∀ i, 0 ≤ s_star i) (hy_nonneg : ∀ i, 0 ≤ y_star i)
    (hcomp : ∀ i, s_star i * y_star i = 0) :
    IsPrimalLPOptimal L c x_star s_star ∧ IsDualLPOptimal L c y_star := by
  have hstrong : c ⬝ᵥ x_star = L.b ⬝ᵥ y_star := by
    calc c ⬝ᵥ x_star
      _ = (L.Aᵀ *ᵥ y_star) ⬝ᵥ x_star := by rw [hd]
      _ = y_star ⬝ᵥ (L.A *ᵥ x_star) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
      _ = y_star ⬝ᵥ (L.A *ᵥ x_star + s_star) := by
        have h0 : y_star ⬝ᵥ s_star = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by linarith [hcomp i, mul_comm (s_star i) (y_star i)]
        simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        exact (add_zero _).symm.trans (congr_arg _ h0.symm)
      _ = y_star ⬝ᵥ L.b := by rw [hp]
      _ = L.b ⬝ᵥ y_star := dotProduct_comm _ _
  refine ⟨⟨⟨hp, hs_nonneg⟩, fun x s ⟨hxp, hss⟩ ↦ ?_⟩, ⟨⟨hd, hy_nonneg⟩, fun y ⟨hyd, hyy⟩ ↦ ?_⟩⟩
  · calc c ⬝ᵥ x
      _ = (L.Aᵀ *ᵥ y_star) ⬝ᵥ x := by rw [hd]
      _ = y_star ⬝ᵥ (L.A *ᵥ x) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
      _ ≤ y_star ⬝ᵥ (L.A *ᵥ x + s) := by
        simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          le_add_iff_nonneg_right]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy_nonneg i) (hss i)
      _ = L.b ⬝ᵥ y_star := by rw [hxp, dotProduct_comm]
      _ = c ⬝ᵥ x_star := hstrong.symm
  · calc L.b ⬝ᵥ y_star
      _ = c ⬝ᵥ x_star := hstrong.symm
      _ = (L.Aᵀ *ᵥ y) ⬝ᵥ x_star := by rw [hyd]
      _ = y ⬝ᵥ (L.A *ᵥ x_star) := by
        rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
      _ ≤ y ⬝ᵥ (L.A *ᵥ x_star + s_star) := by
        simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib,
          le_add_iff_nonneg_right]
        exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hyy i) (hs_nonneg i)
      _ = L.b ⬝ᵥ y := by rw [hp, dotProduct_comm]

private lemma sum_log_div_le_of_sum_div_eq {S₁ S₂ : Finset (Fin m)}
    {a₁ b₁ a₂ b₂ : Fin m → ℝ}
    (ha₁ : ∀ i ∈ S₁, 0 < a₁ i) (hb₁ : ∀ i ∈ S₁, 0 < b₁ i)
    (ha₂ : ∀ i ∈ S₂, 0 < a₂ i) (hb₂ : ∀ i ∈ S₂, 0 < b₂ i)
    (hsum : ∑ i ∈ S₁, a₁ i / b₁ i + ∑ i ∈ S₂, a₂ i / b₂ i =
      (S₁.card : ℝ) + (S₂.card : ℝ)) :
    ∑ i ∈ S₁, Real.log (a₁ i / b₁ i) + ∑ i ∈ S₂, Real.log (a₂ i / b₂ i) ≤ 0 := by
  have h1 : ∑ i ∈ S₁, Real.log (a₁ i / b₁ i) ≤ ∑ i ∈ S₁, (a₁ i / b₁ i - 1) :=
    Finset.sum_le_sum fun i hi ↦ Real.log_le_sub_one_of_pos (div_pos (ha₁ i hi) (hb₁ i hi))
  have h2 : ∑ i ∈ S₂, Real.log (a₂ i / b₂ i) ≤ ∑ i ∈ S₂, (a₂ i / b₂ i - 1) :=
    Finset.sum_le_sum fun i hi ↦ Real.log_le_sub_one_of_pos (div_pos (ha₂ i hi) (hb₂ i hi))
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
  linarith

private lemma continuous_mulVec {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    Continuous (fun x : Fin q → ℝ ↦ M *ᵥ x) := by
  refine continuous_pi fun i : Fin p ↦ ?_
  have hcd : ContDiff ℝ 1 (fun x : Fin q → ℝ ↦ ∑ j : Fin q, M i j * x j) :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul ((contDiff_pi.mp contDiff_id) j)
  exact hcd.continuous

private lemma tendsto_mulVec_add_eq {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {xs : ℕ → Fin n → ℝ} {ss : ℕ → Fin m → ℝ} {x : Fin n → ℝ} {s : Fin m → ℝ}
    (hx : Tendsto xs atTop (𝓝 x)) (hs : Tendsto ss atTop (𝓝 s))
    (heq : ∀ k, A *ᵥ xs k + ss k = b) :
    A *ᵥ x + s = b := by
  have htend : Tendsto (fun k ↦ A *ᵥ xs k + ss k) atTop (𝓝 (A *ᵥ x + s)) :=
    ((continuous_mulVec A).continuousAt.tendsto.comp hx).add hs
  exact tendsto_nhds_unique htend (tendsto_const_nhds.congr fun k ↦ (heq k).symm)

private lemma tendsto_mulVec_eq {A : Matrix (Fin m) (Fin n) ℝ} {c : Fin n → ℝ}
    {ys : ℕ → Fin m → ℝ} {y : Fin m → ℝ}
    (hy : Tendsto ys atTop (𝓝 y)) (heq : ∀ k, Aᵀ *ᵥ ys k = c) :
    Aᵀ *ᵥ y = c :=
  tendsto_nhds_unique ((continuous_mulVec Aᵀ).continuousAt.tendsto.comp hy)
    (tendsto_const_nhds.congr fun k ↦ (heq k).symm)

private lemma tendsto_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {a : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma cluster_zero_properties (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    {μs : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < μs k) (htend : Tendsto μs atTop (𝓝 0))
    {x_star : Fin n → ℝ} {y_star s_star : Fin m → ℝ}
    (hconv : Tendsto (fun k : ℕ ↦
      (primalPath L.toSmoothConvexSystem c (μs k),
       dualPath L.toSmoothConvexSystem c (μs k),
       slackPath L.toSmoothConvexSystem c (μs k))) atTop (𝓝 (x_star, y_star, s_star))) :
    IsPrimalLPOptimal L c x_star s_star ∧
      IsDualLPOptimal L c y_star ∧
      (∀ x s, IsPrimalLPOptimal L c x s → supportSet s ⊆ supportSet s_star) ∧
      Disjoint (supportSet s_star) (supportSet y_star) ∧
      supportSet s_star ∪ supportSet y_star = Finset.univ ∧
      IsFaceAnalyticCenter L c (supportSet s_star) x_star s_star ∧
      (∀ y_bar : Fin m → ℝ, L.Aᵀ *ᵥ y_bar = c →
        (∀ i ∈ supportSet y_star, 0 < y_bar i) →
        (∀ i ∉ supportSet y_star, y_bar i = 0) →
        ∑ i ∈ supportSet y_star, Real.log (y_bar i) ≤
          ∑ i ∈ supportSet y_star, Real.log (y_star i)) := by
  let S := L.toSmoothConvexSystem
  have hx_lim : Tendsto (fun k ↦ primalPath S c (μs k)) atTop (𝓝 x_star) :=
    continuous_fst.continuousAt.tendsto.comp hconv
  have hy_lim : Tendsto (fun k ↦ dualPath S c (μs k)) atTop (𝓝 y_star) :=
    continuous_fst.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hconv)
  have hs_lim : Tendsto (fun k ↦ slackPath S c (μs k)) atTop (𝓝 s_star) :=
    continuous_snd.continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hconv)
  have hkkt : ∀ k, L.Aᵀ *ᵥ dualPath S c (μs k) = c ∧
      L.A *ᵥ primalPath S c (μs k) + slackPath S c (μs k) = L.b ∧
      (∀ i, slackPath S c (μs k) i * dualPath S c (μs k) i = μs k) ∧
      (∀ i, 0 < slackPath S c (μs k) i) ∧ (∀ i, 0 < dualPath S c (μs k) i) := fun k ↦
    (kktSystem_affine_iff L c (μs k) _ _ _).mp (kktSystem_paths S c (hpos k))
  have hp_star : L.A *ᵥ x_star + s_star = L.b :=
    tendsto_mulVec_add_eq hx_lim hs_lim fun k ↦ (hkkt k).2.1
  have hd_star : L.Aᵀ *ᵥ y_star = c :=
    tendsto_mulVec_eq hy_lim fun k ↦ (hkkt k).1
  have hs_nonneg : ∀ i, 0 ≤ s_star i := fun i ↦
    ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hs_lim) fun k ↦
      ((hkkt k).2.2.2.1 i).le
  have hy_nonneg : ∀ i, 0 ≤ y_star i := fun i ↦
    ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hy_lim) fun k ↦
      ((hkkt k).2.2.2.2 i).le
  have hcomp : ∀ i, s_star i * y_star i = 0 := fun i ↦ by
    have hprod : Tendsto (fun k ↦ slackPath S c (μs k) i * dualPath S c (μs k) i) atTop
        (𝓝 (s_star i * y_star i)) :=
      ((continuous_apply i).continuousAt.tendsto.comp hs_lim).mul
        ((continuous_apply i).continuousAt.tendsto.comp hy_lim)
    exact tendsto_nhds_unique hprod (htend.congr fun k ↦ ((hkkt k).2.2.1 i).symm)
  obtain ⟨hp_opt, hd_opt⟩ := lp_optimal_of_kkt_limit L c hp_star hd_star hs_nonneg hy_nonneg hcomp
  have hs_pos_supp : ∀ i ∈ supportSet s_star, 0 < s_star i := fun i hi ↦ by
    rw [mem_supportSet_iff] at hi; exact lt_of_le_of_ne (hs_nonneg i) hi.symm
  have hy_pos_supp : ∀ i ∈ supportSet y_star, 0 < y_star i := fun i hi ↦ by
    rw [mem_supportSet_iff] at hi; exact lt_of_le_of_ne (hy_nonneg i) hi.symm
  have hortho_id : ∀ x_bar s_bar, L.A *ᵥ x_bar + s_bar = L.b →
      (∀ i ∉ supportSet s_star, s_bar i = 0) →
      ∀ k : ℕ,
        ∑ i ∈ supportSet s_star, s_bar i / slackPath S c (μs k) i +
          ∑ i ∈ supportSet y_star, y_star i / dualPath S c (μs k) i = (m : ℝ) := by
    intro x_bar s_bar hxp_bar hzero_bar k
    have hortho := ortho_slack_dual (hkkt k).2.1 hxp_bar (hkkt k).1 hd_star
    have hexp : (slackPath S c (μs k) - s_bar) ⬝ᵥ (dualPath S c (μs k) - y_star) =
        (m : ℝ) * μs k -
          (∑ i ∈ supportSet s_star, s_bar i * dualPath S c (μs k) i +
           ∑ i ∈ supportSet y_star, slackPath S c (μs k) i * y_star i) := by
      simp only [dotProduct, Pi.sub_apply]
      have hterm : ∀ i : Fin m,
          (slackPath S c (μs k) i - s_bar i) * (dualPath S c (μs k) i - y_star i) =
            μs k - s_bar i * dualPath S c (μs k) i - slackPath S c (μs k) i * y_star i +
              s_bar i * y_star i := fun i ↦ by
        have hsy := (hkkt k).2.2.1 i
        linear_combination hsy
      have hsb_ys : ∀ i : Fin m, s_bar i * y_star i = 0 := fun i ↦ by
        by_cases hi : i ∈ supportSet s_star
        · have hy0 : y_star i = 0 :=
            (mul_eq_zero.mp (hcomp i)).resolve_left (hs_pos_supp i hi).ne'
          simp [hy0]
        · simp [hzero_bar i hi]
      have hsum_sb : ∑ i : Fin m, s_bar i * dualPath S c (μs k) i =
          ∑ i ∈ supportSet s_star, s_bar i * dualPath S c (μs k) i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by simp [hzero_bar i hi]
      have hsum_ys : ∑ i : Fin m, slackPath S c (μs k) i * y_star i =
          ∑ i ∈ supportSet y_star, slackPath S c (μs k) i * y_star i := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_
        rw [mem_supportSet_iff, not_not] at hi
        simp [hi]
      calc ∑ i : Fin m, (slackPath S c (μs k) i - s_bar i) * (dualPath S c (μs k) i - y_star i)
        _ = ∑ i : Fin m, (μs k - s_bar i * dualPath S c (μs k) i -
            slackPath S c (μs k) i * y_star i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hterm i, hsb_ys i, add_zero]
        _ = (m : ℝ) * μs k - ∑ i : Fin m, s_bar i * dualPath S c (μs k) i -
            ∑ i : Fin m, slackPath S c (μs k) i * y_star i := by
          simp [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        _ = (m : ℝ) * μs k -
            (∑ i ∈ supportSet s_star, s_bar i * dualPath S c (μs k) i +
             ∑ i ∈ supportSet y_star, slackPath S c (μs k) i * y_star i) := by
          rw [hsum_sb, hsum_ys]; ring
    have hdiv_eq : ∀ i, s_bar i / slackPath S c (μs k) i =
        (s_bar i * dualPath S c (μs k) i) / μs k := fun i ↦ by
      have hsy := (hkkt k).2.2.1 i
      have hs_ne : slackPath S c (μs k) i ≠ 0 := ((hkkt k).2.2.2.1 i).ne'
      have hμ_ne : μs k ≠ 0 := (hpos k).ne'
      field_simp [hs_ne, hμ_ne]
      linear_combination -s_bar i * hsy
    have hdiv_eq2 : ∀ i, y_star i / dualPath S c (μs k) i =
        (slackPath S c (μs k) i * y_star i) / μs k := fun i ↦ by
      have hsy := (hkkt k).2.2.1 i
      have hy_ne : dualPath S c (μs k) i ≠ 0 := ((hkkt k).2.2.2.2 i).ne'
      have hμ_ne : μs k ≠ 0 := (hpos k).ne'
      field_simp [hy_ne, hμ_ne]
      linear_combination -y_star i * hsy
    simp only [hdiv_eq, hdiv_eq2, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    rw [← div_eq_mul_inv, div_eq_iff (hpos k).ne']
    linarith
  have hcard_sum : (supportSet s_star).card + (supportSet y_star).card = m := by
    have hlim_sum : Tendsto (fun k : ℕ ↦
        ∑ i ∈ supportSet s_star, s_star i / slackPath S c (μs k) i +
          ∑ i ∈ supportSet y_star, y_star i / dualPath S c (μs k) i)
        atTop (𝓝 (((supportSet s_star).card : ℝ) + ((supportSet y_star).card : ℝ))) := by
      have h1 : Tendsto (fun k ↦ ∑ i ∈ supportSet s_star, s_star i / slackPath S c (μs k) i)
          atTop (𝓝 ((supportSet s_star).card : ℝ)) := by
        have hsum1 : ∑ _i ∈ supportSet s_star, (1 : ℝ) = ((supportSet s_star).card : ℝ) := by
          simp
        rw [← hsum1]
        refine tendsto_finset_sum_real _ fun i hi ↦ ?_
        have hdiv : Tendsto (fun k ↦ s_star i / slackPath S c (μs k) i) atTop
            (𝓝 (s_star i / s_star i)) :=
          tendsto_const_nhds.div ((continuous_apply i).continuousAt.tendsto.comp hs_lim)
            (hs_pos_supp i hi).ne'
        rwa [div_self (hs_pos_supp i hi).ne'] at hdiv
      have h2 : Tendsto (fun k ↦ ∑ i ∈ supportSet y_star, y_star i / dualPath S c (μs k) i)
          atTop (𝓝 ((supportSet y_star).card : ℝ)) := by
        have hsum2 : ∑ _i ∈ supportSet y_star, (1 : ℝ) = ((supportSet y_star).card : ℝ) := by
          simp
        rw [← hsum2]
        refine tendsto_finset_sum_real _ fun i hi ↦ ?_
        have hdiv : Tendsto (fun k ↦ y_star i / dualPath S c (μs k) i) atTop
            (𝓝 (y_star i / y_star i)) :=
          tendsto_const_nhds.div ((continuous_apply i).continuousAt.tendsto.comp hy_lim)
            (hy_pos_supp i hi).ne'
        rwa [div_self (hy_pos_supp i hi).ne'] at hdiv
      exact h1.add h2
    have hconst_m : Tendsto (fun k : ℕ ↦
        ∑ i ∈ supportSet s_star, s_star i / slackPath S c (μs k) i +
          ∑ i ∈ supportSet y_star, y_star i / dualPath S c (μs k) i)
        atTop (𝓝 (m : ℝ)) :=
      tendsto_const_nhds.congr fun k ↦
        (hortho_id x_star s_star hp_star (fun i hi ↦ by
          rw [mem_supportSet_iff, not_not] at hi; exact hi) k).symm
    have heq_cast :
        ((supportSet s_star).card : ℝ) + ((supportSet y_star).card : ℝ) = (m : ℝ) :=
      tendsto_nhds_unique hlim_sum hconst_m
    exact Nat.cast_injective (by push_cast; exact heq_cast)
  have hdisj : Disjoint (supportSet s_star) (supportSet y_star) := by
    rw [Finset.disjoint_left]
    intro i hs hy
    rw [mem_supportSet_iff] at hs hy
    exact mul_ne_zero hs hy (hcomp i)
  have hunion : supportSet s_star ∪ supportSet y_star = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint hdisj, hcard_sum, Fintype.card_fin]
  have hmax_supp : ∀ x s, IsPrimalLPOptimal L c x s → supportSet s ⊆ supportSet s_star := by
    intro x s ⟨⟨hxp, hss⟩, hopt⟩ i hi
    have hdot_eq : c ⬝ᵥ x = c ⬝ᵥ x_star :=
      le_antisymm (hp_opt.2 x s ⟨hxp, hss⟩) (hopt x_star s_star ⟨hp_star, hs_nonneg⟩)
    have hsum0 : s ⬝ᵥ y_star = 0 := by
      have hs0 : s_star ⬝ᵥ y_star = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hcomp j
      have hid1 : c ⬝ᵥ x + s ⬝ᵥ y_star = L.b ⬝ᵥ y_star := by
        calc c ⬝ᵥ x + s ⬝ᵥ y_star
          _ = (L.Aᵀ *ᵥ y_star) ⬝ᵥ x + y_star ⬝ᵥ s := by rw [hd_star, dotProduct_comm s y_star]
          _ = y_star ⬝ᵥ (L.A *ᵥ x) + y_star ⬝ᵥ s := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
          _ = y_star ⬝ᵥ (L.A *ᵥ x + s) := by
            simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          _ = L.b ⬝ᵥ y_star := by rw [hxp, dotProduct_comm]
      have hid2 : c ⬝ᵥ x_star + s_star ⬝ᵥ y_star = L.b ⬝ᵥ y_star := by
        calc c ⬝ᵥ x_star + s_star ⬝ᵥ y_star
          _ = (L.Aᵀ *ᵥ y_star) ⬝ᵥ x_star + y_star ⬝ᵥ s_star := by
            rw [hd_star, dotProduct_comm s_star y_star]
          _ = y_star ⬝ᵥ (L.A *ᵥ x_star) + y_star ⬝ᵥ s_star := by
            rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, dotProduct_comm]
          _ = y_star ⬝ᵥ (L.A *ᵥ x_star + s_star) := by
            simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          _ = L.b ⬝ᵥ y_star := by rw [hp_star, dotProduct_comm]
      linarith
    have hi_not_y : i ∉ supportSet y_star := by
      intro hiy
      have hterm_le : s i * y_star i ≤ s ⬝ᵥ y_star :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hss j) (hy_nonneg j)) (Finset.mem_univ i)
      have hpos_i : 0 < s i * y_star i := by
        rw [mem_supportSet_iff] at hi
        exact mul_pos (lt_of_le_of_ne (hss i) hi.symm) (hy_pos_supp i hiy)
      linarith
    have hi_union : i ∈ supportSet s_star ∪ supportSet y_star := by
      rw [hunion]; exact Finset.mem_univ i
    exact (Finset.mem_union.mp hi_union).resolve_right hi_not_y
  refine ⟨hp_opt, hd_opt, hmax_supp, hdisj, hunion, ⟨hp_opt, rfl, hs_pos_supp, ?_⟩, ?_⟩
  · intro x_bar s_bar hxp_bar hpos_bar hzero_bar _
    have hlog_le : ∀ k : ℕ,
        ∑ i ∈ supportSet s_star, Real.log (s_bar i / slackPath S c (μs k) i) +
          ∑ i ∈ supportSet y_star, Real.log (y_star i / dualPath S c (μs k) i) ≤ 0 := fun k ↦ by
      refine sum_log_div_le_of_sum_div_eq hpos_bar (fun i _ ↦ (hkkt k).2.2.2.1 i)
        hy_pos_supp (fun i _ ↦ (hkkt k).2.2.2.2 i) ?_
      rw [hortho_id x_bar s_bar hxp_bar hzero_bar k, ← Nat.cast_add, hcard_sum]
    have hlog_lim : Tendsto (fun k : ℕ ↦
        ∑ i ∈ supportSet s_star, Real.log (s_bar i / slackPath S c (μs k) i) +
          ∑ i ∈ supportSet y_star, Real.log (y_star i / dualPath S c (μs k) i))
        atTop (𝓝 (∑ i ∈ supportSet s_star, Real.log (s_bar i / s_star i) +
          ∑ i ∈ supportSet y_star, Real.log (y_star i / y_star i))) := by
      refine (tendsto_finset_sum_real _ fun i hi ↦ ?_).add
        (tendsto_finset_sum_real _ fun i hi ↦ ?_)
      · exact (Real.continuousAt_log
            (div_pos (hpos_bar i hi) (hs_pos_supp i hi)).ne').tendsto.comp
          (tendsto_const_nhds.div ((continuous_apply i).continuousAt.tendsto.comp hs_lim)
            (hs_pos_supp i hi).ne')
      · exact (Real.continuousAt_log
            (div_pos (hy_pos_supp i hi) (hy_pos_supp i hi)).ne').tendsto.comp
          (tendsto_const_nhds.div ((continuous_apply i).continuousAt.tendsto.comp hy_lim)
            (hy_pos_supp i hi).ne')
    have hlim_nonpos : ∑ i ∈ supportSet s_star, Real.log (s_bar i / s_star i) +
        ∑ i ∈ supportSet y_star, Real.log (y_star i / y_star i) ≤ 0 :=
      le_of_tendsto_of_tendsto hlog_lim tendsto_const_nhds (Eventually.of_forall hlog_le)
    have hy_log0 : ∑ i ∈ supportSet y_star, Real.log (y_star i / y_star i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [div_self (hy_pos_supp i hi).ne', Real.log_one]
    rw [hy_log0, add_zero] at hlim_nonpos
    have hsplit_log : ∑ i ∈ supportSet s_star, Real.log (s_bar i / s_star i) =
        ∑ i ∈ supportSet s_star, Real.log (s_bar i) -
          ∑ i ∈ supportSet s_star, Real.log (s_star i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦
        Real.log_div (hpos_bar i hi).ne' (hs_pos_supp i hi).ne'
    linarith
  · intro y_bar hy_bar hy_pos_bar hy_zero_bar
    have hortho_dual_id : ∀ k : ℕ,
        ∑ i ∈ supportSet s_star, s_star i / slackPath S c (μs k) i +
          ∑ i ∈ supportSet y_star, y_bar i / dualPath S c (μs k) i = (m : ℝ) := fun k ↦ by
      have hortho := ortho_slack_dual (hkkt k).2.1 hp_star (hkkt k).1 hy_bar
      have hsy_bar0 : ∀ i : Fin m, s_star i * y_bar i = 0 := fun i ↦ by
        by_cases hi : i ∈ supportSet y_star
        · have hnot : i ∉ supportSet s_star := Finset.disjoint_right.mp hdisj hi
          rw [mem_supportSet_iff, not_not] at hnot; simp [hnot]
        · simp [hy_zero_bar i hi]
      have hsum_s : ∑ i : Fin m, s_star i * dualPath S c (μs k) i =
          ∑ i ∈ supportSet s_star, s_star i * dualPath S c (μs k) i :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          rw [mem_supportSet_iff, not_not] at hi; simp [hi]).symm
      have hsum_y : ∑ i : Fin m, slackPath S c (μs k) i * y_bar i =
          ∑ i ∈ supportSet y_star, slackPath S c (μs k) i * y_bar i :=
        (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
          simp [hy_zero_bar i hi]).symm
      have hexp : ∑ i ∈ supportSet s_star, s_star i * dualPath S c (μs k) i +
          ∑ i ∈ supportSet y_star, slackPath S c (μs k) i * y_bar i = (m : ℝ) * μs k := by
        have hsum_eq : (slackPath S c (μs k) - s_star) ⬝ᵥ (dualPath S c (μs k) - y_bar) =
            ∑ i : Fin m, (μs k - s_star i * dualPath S c (μs k) i -
              slackPath S c (μs k) i * y_bar i) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hsy := (hkkt k).2.2.1 i
            have h0 := hsy_bar0 i
            simp only [Pi.sub_apply]; linear_combination hsy + h0
        rw [hortho, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul, hsum_s, hsum_y] at hsum_eq
        linarith
      have hdiv_eq : ∀ i, s_star i / slackPath S c (μs k) i =
          (s_star i * dualPath S c (μs k) i) / μs k := fun i ↦ by
        have hsy := (hkkt k).2.2.1 i
        field_simp [((hkkt k).2.2.2.1 i).ne', (hpos k).ne']
        linear_combination -s_star i * hsy
      have hdiv_eq2 : ∀ i, y_bar i / dualPath S c (μs k) i =
          (slackPath S c (μs k) i * y_bar i) / μs k := fun i ↦ by
        have hsy := (hkkt k).2.2.1 i
        field_simp [((hkkt k).2.2.2.2 i).ne', (hpos k).ne']
        linear_combination -y_bar i * hsy
      simp only [hdiv_eq, hdiv_eq2, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul, hexp]
      exact mul_inv_cancel_right₀ (hpos k).ne' (m : ℝ)
    have hlog_le : ∀ k : ℕ,
        ∑ i ∈ supportSet s_star, Real.log (s_star i / slackPath S c (μs k) i) +
          ∑ i ∈ supportSet y_star, Real.log (y_bar i / dualPath S c (μs k) i) ≤ 0 := fun k ↦ by
      refine sum_log_div_le_of_sum_div_eq hs_pos_supp (fun i _ ↦ (hkkt k).2.2.2.1 i)
        hy_pos_bar (fun i _ ↦ (hkkt k).2.2.2.2 i) ?_
      rw [hortho_dual_id k, ← Nat.cast_add, hcard_sum]
    have hlog_lim : Tendsto (fun k : ℕ ↦
        ∑ i ∈ supportSet s_star, Real.log (s_star i / slackPath S c (μs k) i) +
          ∑ i ∈ supportSet y_star, Real.log (y_bar i / dualPath S c (μs k) i))
        atTop (𝓝 (∑ i ∈ supportSet s_star, Real.log (s_star i / s_star i) +
          ∑ i ∈ supportSet y_star, Real.log (y_bar i / y_star i))) := by
      refine (tendsto_finset_sum_real _ fun i hi ↦ ?_).add
        (tendsto_finset_sum_real _ fun i hi ↦ ?_)
      · exact (Real.continuousAt_log
            (div_pos (hs_pos_supp i hi) (hs_pos_supp i hi)).ne').tendsto.comp
          (tendsto_const_nhds.div ((continuous_apply i).continuousAt.tendsto.comp hs_lim)
            (hs_pos_supp i hi).ne')
      · exact (Real.continuousAt_log
            (div_pos (hy_pos_bar i hi) (hy_pos_supp i hi)).ne').tendsto.comp
          (tendsto_const_nhds.div ((continuous_apply i).continuousAt.tendsto.comp hy_lim)
            (hy_pos_supp i hi).ne')
    have hlim_nonpos : ∑ i ∈ supportSet s_star, Real.log (s_star i / s_star i) +
        ∑ i ∈ supportSet y_star, Real.log (y_bar i / y_star i) ≤ 0 :=
      le_of_tendsto_of_tendsto hlog_lim tendsto_const_nhds (Eventually.of_forall hlog_le)
    have hs_log0 : ∑ i ∈ supportSet s_star, Real.log (s_star i / s_star i) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by rw [div_self (hs_pos_supp i hi).ne', Real.log_one]
    rw [hs_log0, zero_add] at hlim_nonpos
    have hsplit_log : ∑ i ∈ supportSet y_star, Real.log (y_bar i / y_star i) =
        ∑ i ∈ supportSet y_star, Real.log (y_bar i) -
          ∑ i ∈ supportSet y_star, Real.log (y_star i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦
        Real.log_div (hy_pos_bar i hi).ne' (hy_pos_supp i hi).ne'
    linarith

private lemma cluster_atTop_isAnalyticCenter (L : AffineConvexSystem m n) (c : Fin n → ℝ)
    {μs : ℕ → ℝ} (hpos : ∀ k : ℕ, 0 < μs k) (htend : Tendsto μs atTop atTop)
    {x_c : Fin n → ℝ} {s_c : Fin m → ℝ}
    (hconv : Tendsto (fun k : ℕ ↦
      (primalPath L.toSmoothConvexSystem c (μs k),
       slackPath L.toSmoothConvexSystem c (μs k))) atTop (𝓝 (x_c, s_c))) :
    IsAnalyticCenter L x_c s_c := by
  let S := L.toSmoothConvexSystem
  have hx_lim : Tendsto (fun k ↦ primalPath S c (μs k)) atTop (𝓝 x_c) :=
    continuous_fst.continuousAt.tendsto.comp hconv
  have hs_lim : Tendsto (fun k ↦ slackPath S c (μs k)) atTop (𝓝 s_c) :=
    continuous_snd.continuousAt.tendsto.comp hconv
  have hkkt : ∀ k, L.Aᵀ *ᵥ dualPath S c (μs k) = c ∧
      L.A *ᵥ primalPath S c (μs k) + slackPath S c (μs k) = L.b ∧
      (∀ i, slackPath S c (μs k) i * dualPath S c (μs k) i = μs k) ∧
      (∀ i, 0 < slackPath S c (μs k) i) ∧ (∀ i, 0 < dualPath S c (μs k) i) := fun k ↦
    (kktSystem_affine_iff L c (μs k) _ _ _).mp (kktSystem_paths S c (hpos k))
  have hp_c : L.A *ᵥ x_c + s_c = L.b :=
    tendsto_mulVec_add_eq hx_lim hs_lim fun k ↦ (hkkt k).2.1
  obtain ⟨x₁, hx₁⟩ := L.nonempty_strictInterior
  let s₁ : Fin m → ℝ := L.b - L.A *ᵥ x₁
  have hs₁_pos : ∀ i, 0 < s₁ i := fun i ↦
    sub_pos.mpr (Optimization.mem_polyhedronStrictInterior_iff.mp hx₁ i)
  have hp₁ : L.A *ᵥ x₁ + s₁ = L.b := add_sub_cancel _ _
  have hs_c_nonneg : ∀ i, 0 ≤ s_c i := fun i ↦
    ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hs_lim) fun k ↦
      ((hkkt k).2.2.2.1 i).le
  have hy_atTop : ∀ i : Fin m, Tendsto (fun k ↦ dualPath S c (μs k) i) atTop atTop := by
    intro i
    obtain ⟨B, hB⟩ :=
      (isBounded_range_of_tendsto_atTop
        ((continuous_apply i).continuousAt.tendsto.comp hs_lim)).exists_pos_norm_le
    rw [tendsto_atTop]
    intro M
    have hM' : max M 1 * B > 0 := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_right M 1)) hB.1
    filter_upwards [tendsto_atTop.mp htend (max M 1 * B)] with k hk
    have hsk_le : slackPath S c (μs k) i ≤ B :=
      (le_abs_self _).trans (hB.2 _ ⟨k, rfl⟩)
    have hsy := (hkkt k).2.2.1 i
    have hyk_pos := (hkkt k).2.2.2.2 i
    have hmul : max M 1 * B ≤ B * dualPath S c (μs k) i := by
      have : slackPath S c (μs k) i * dualPath S c (μs k) i ≤ B * dualPath S c (μs k) i :=
        mul_le_mul_of_nonneg_right hsk_le hyk_pos.le
      linarith
    have hy_ge : max M 1 ≤ dualPath S c (μs k) i :=
      le_of_mul_le_mul_left (by linarith) hB.1
    exact (le_max_left M 1).trans hy_ge
  have hkkt1 := (kktSystem_affine_iff L c 1 _ _ _).mp (kktSystem_paths S c zero_lt_one)
  have hsc_pos : ∀ i, 0 < s_c i := by
    intro i
    by_contra hle
    have hsc0 : s_c i = 0 := le_antisymm (not_lt.mp hle) (hs_c_nonneg i)
    have hsum_id : ∀ k : ℕ,
        ∑ j : Fin m, s₁ j / slackPath S c (μs k) j +
          ∑ j : Fin m, dualPath S c 1 j / dualPath S c (μs k) j =
          (m : ℝ) + (s₁ ⬝ᵥ dualPath S c 1) / μs k := fun k ↦ by
      have hortho := ortho_slack_dual (hkkt k).2.1 hp₁ (hkkt k).1 hkkt1.1
      have hexp : (slackPath S c (μs k) - s₁) ⬝ᵥ
          (dualPath S c (μs k) - dualPath S c 1) =
          (m : ℝ) * μs k - ∑ j, s₁ j * dualPath S c (μs k) j -
            ∑ j, slackPath S c (μs k) j * dualPath S c 1 j + s₁ ⬝ᵥ dualPath S c 1 := by
        simp only [dotProduct, Pi.sub_apply]
        calc ∑ j, (slackPath S c (μs k) j - s₁ j) * (dualPath S c (μs k) j - dualPath S c 1 j)
          _ = ∑ j, (μs k - s₁ j * dualPath S c (μs k) j -
              slackPath S c (μs k) j * dualPath S c 1 j + s₁ j * dualPath S c 1 j) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hsy := (hkkt k).2.2.1 j
            linear_combination hsy
          _ = (m : ℝ) * μs k - ∑ j, s₁ j * dualPath S c (μs k) j -
              ∑ j, slackPath S c (μs k) j * dualPath S c 1 j + ∑ j, s₁ j * dualPath S c 1 j := by
            simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hd1 : ∀ j, s₁ j / slackPath S c (μs k) j =
          (s₁ j * dualPath S c (μs k) j) / μs k := fun j ↦ by
        have hsy := (hkkt k).2.2.1 j
        have hs_ne := ((hkkt k).2.2.2.1 j).ne'
        have hμ_ne := (hpos k).ne'
        field_simp [hs_ne, hμ_ne]; linear_combination -s₁ j * hsy
      have hd2 : ∀ j, dualPath S c 1 j / dualPath S c (μs k) j =
          (slackPath S c (μs k) j * dualPath S c 1 j) / μs k := fun j ↦ by
        have hsy := (hkkt k).2.2.1 j
        have hy_ne := ((hkkt k).2.2.2.2 j).ne'
        have hμ_ne := (hpos k).ne'
        field_simp [hy_ne, hμ_ne]; linear_combination -dualPath S c 1 j * hsy
      simp only [hd1, hd2, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
      rw [← div_eq_mul_inv, div_eq_iff (hpos k).ne', add_mul, inv_mul_cancel_right₀ (hpos k).ne']
      linarith
    have hupper : ∀ k : ℕ, s₁ i / slackPath S c (μs k) i ≤
        (m : ℝ) + |s₁ ⬝ᵥ dualPath S c 1| / μs k := fun k ↦ by
      have hterm : s₁ i / slackPath S c (μs k) i ≤
          ∑ j : Fin m, s₁ j / slackPath S c (μs k) j :=
        Finset.single_le_sum (fun j _ ↦ (div_pos (hs₁_pos j) ((hkkt k).2.2.2.1 j)).le)
          (Finset.mem_univ i)
      have hsum2_pos : 0 ≤ ∑ j : Fin m, dualPath S c 1 j / dualPath S c (μs k) j :=
        Finset.sum_nonneg fun j _ ↦ (div_pos (hkkt1.2.2.2.2 j) ((hkkt k).2.2.2.2 j)).le
      have hdiv_le : (s₁ ⬝ᵥ dualPath S c 1) / μs k ≤ |s₁ ⬝ᵥ dualPath S c 1| / μs k :=
        div_le_div_of_nonneg_right (le_abs_self _) (hpos k).le
      linarith [hsum_id k]
    have hsk_tend0 : Tendsto (fun k ↦ slackPath S c (μs k) i) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨by simpa [hsc0, Function.comp_def] using
        (continuous_apply i).continuousAt.tendsto.comp hs_lim,
        Eventually.of_forall fun k ↦ (hkkt k).2.2.2.1 i⟩
    have hdiv_atTop : Tendsto (fun k ↦ s₁ i / slackPath S c (μs k) i) atTop atTop :=
      Tendsto.const_mul_atTop (hs₁_pos i) (tendsto_inv_nhdsGT_zero.comp hsk_tend0)
    have hrhs_tend :
        Tendsto (fun k ↦ (m : ℝ) + |s₁ ⬝ᵥ dualPath S c 1| / μs k) atTop (𝓝 (m : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop htend)
    obtain ⟨B_rhs, hB_rhs⟩ := (isBounded_range_of_tendsto_atTop hrhs_tend).exists_pos_norm_le
    obtain ⟨k, hk⟩ := (tendsto_atTop.mp hdiv_atTop (B_rhs + 1)).exists
    have hle_rhs : (m : ℝ) + |s₁ ⬝ᵥ dualPath S c 1| / μs k ≤ B_rhs :=
      (le_abs_self _).trans (hB_rhs.2 _ ⟨k, rfl⟩)
    linarith [hupper k]
  refine (isAnalyticCenter_iff L x_c s_c).mpr ⟨hp_c, hsc_pos, fun x_bar s_bar hxp_bar hpos_bar ↦ ?_⟩
  have hsum_id : ∀ k : ℕ,
      ∑ j : Fin m, s_bar j / slackPath S c (μs k) j +
        ∑ j : Fin m, dualPath S c 1 j / dualPath S c (μs k) j =
        (m : ℝ) + (s_bar ⬝ᵥ dualPath S c 1) / μs k := fun k ↦ by
    have hortho := ortho_slack_dual (hkkt k).2.1 hxp_bar (hkkt k).1 hkkt1.1
    have hexp : (slackPath S c (μs k) - s_bar) ⬝ᵥ
        (dualPath S c (μs k) - dualPath S c 1) =
        (m : ℝ) * μs k - ∑ j, s_bar j * dualPath S c (μs k) j -
          ∑ j, slackPath S c (μs k) j * dualPath S c 1 j + s_bar ⬝ᵥ dualPath S c 1 := by
      simp only [dotProduct, Pi.sub_apply]
      calc ∑ j, (slackPath S c (μs k) j - s_bar j) * (dualPath S c (μs k) j - dualPath S c 1 j)
        _ = ∑ j, (μs k - s_bar j * dualPath S c (μs k) j -
            slackPath S c (μs k) j * dualPath S c 1 j + s_bar j * dualPath S c 1 j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hsy := (hkkt k).2.2.1 j
          linear_combination hsy
        _ = (m : ℝ) * μs k - ∑ j, s_bar j * dualPath S c (μs k) j -
            ∑ j, slackPath S c (μs k) j * dualPath S c 1 j + ∑ j, s_bar j * dualPath S c 1 j := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have hd1 : ∀ j, s_bar j / slackPath S c (μs k) j =
        (s_bar j * dualPath S c (μs k) j) / μs k := fun j ↦ by
      have hsy := (hkkt k).2.2.1 j
      have hs_ne := ((hkkt k).2.2.2.1 j).ne'
      have hμ_ne := (hpos k).ne'
      field_simp [hs_ne, hμ_ne]; linear_combination -s_bar j * hsy
    have hd2 : ∀ j, dualPath S c 1 j / dualPath S c (μs k) j =
        (slackPath S c (μs k) j * dualPath S c 1 j) / μs k := fun j ↦ by
      have hsy := (hkkt k).2.2.1 j
      have hy_ne := ((hkkt k).2.2.2.2 j).ne'
      have hμ_ne := (hpos k).ne'
      field_simp [hy_ne, hμ_ne]; linear_combination -dualPath S c 1 j * hsy
    simp only [hd1, hd2, div_eq_mul_inv, ← Finset.sum_mul, ← add_mul]
    rw [← div_eq_mul_inv, div_eq_iff (hpos k).ne', add_mul, inv_mul_cancel_right₀ (hpos k).ne']
    linarith
  have hlog_bound : ∀ k : ℕ,
      ∑ j : Fin m, Real.log (s_bar j / slackPath S c (μs k) j) ≤
        (s_bar ⬝ᵥ dualPath S c 1) / μs k -
          ∑ j : Fin m, dualPath S c 1 j / dualPath S c (μs k) j := fun k ↦ by
    have h1 : ∑ j : Fin m, Real.log (s_bar j / slackPath S c (μs k) j) ≤
        ∑ j : Fin m, (s_bar j / slackPath S c (μs k) j - 1) :=
      Finset.sum_le_sum fun j _ ↦
        Real.log_le_sub_one_of_pos (div_pos (hpos_bar j) ((hkkt k).2.2.2.1 j))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h1
    linarith [hsum_id k]
  have hlhs_tend : Tendsto (fun k : ℕ ↦
      ∑ j : Fin m, Real.log (s_bar j / slackPath S c (μs k) j))
      atTop (𝓝 (∑ j : Fin m, Real.log (s_bar j / s_c j))) := by
    refine tendsto_finset_sum_real _ fun j _ ↦ ?_
    exact (Real.continuousAt_log (div_pos (hpos_bar j) (hsc_pos j)).ne').tendsto.comp
      (tendsto_const_nhds.div ((continuous_apply j).continuousAt.tendsto.comp hs_lim)
        (hsc_pos j).ne')
  have hrhs_tend : Tendsto (fun k : ℕ ↦
      (s_bar ⬝ᵥ dualPath S c 1) / μs k -
        ∑ j : Fin m, dualPath S c 1 j / dualPath S c (μs k) j)
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ (s_bar ⬝ᵥ dualPath S c 1) / μs k) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop htend
    have h2 : Tendsto (fun k ↦ ∑ j : Fin m, dualPath S c 1 j / dualPath S c (μs k) j)
        atTop (𝓝 0) := by
      have hz : ∑ _j : Fin m, (0 : ℝ) = 0 := by simp
      rw [← hz]
      refine tendsto_finset_sum_real _ fun j _ ↦ tendsto_const_nhds.div_atTop (hy_atTop j)
    simpa using h1.sub h2
  have hlim_le := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hlog_bound)
  have hsplit_log : ∑ j : Fin m, Real.log (s_bar j / s_c j) =
      ∑ j : Fin m, Real.log (s_bar j) - ∑ j : Fin m, Real.log (s_c j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦
      Real.log_div (hpos_bar j).ne' (hsc_pos j).ne'
  linarith

/-- **Theorem 4, Part 1** (lines 518–622): As $\mu \downarrow 0$,
$(x(\mu), s(\mu))$ converges to a unique limit $(x^*, s^*)$ which solves the primal linear
program $\max \{c^T x : A x + s = b, \, s \ge 0\}$ and is the unique analytic center of the
optimal face (`IsFaceAnalyticCenter L c (supportSet s^*) x^* s^*`). -/
theorem exists_tendsto_primalSlackPath_zero (L : AffineConvexSystem m n) (c : Fin n → ℝ) :
    ∃ (x_star : Fin n → ℝ) (s_star : Fin m → ℝ),
      IsPrimalLPOptimal L c x_star s_star ∧
      IsFaceAnalyticCenter L c (supportSet s_star) x_star s_star ∧
      Tendsto (fun μ : ℝ ↦
        (primalPath L.toSmoothConvexSystem c μ, slackPath L.toSmoothConvexSystem c μ))
        (𝓝[>] 0) (𝓝 (x_star, s_star)) := by
  let S := L.toSmoothConvexSystem
  let μ₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hμ₀_pos : ∀ k : ℕ, 0 < μ₀ k := fun k ↦ by positivity
  have hμ₀_tend : Tendsto μ₀ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R, hR⟩ := (isBounded_range_along_tendsto_zero L c hμ₀_pos hμ₀_tend).exists_pos_norm_le
  have hcomp : IsCompact (Metric.closedBall
      (0 : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) R) :=
    isCompact_closedBall _ _
  let seq₀ : ℕ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun k ↦
    (primalPath S c (μ₀ k), dualPath S c (μ₀ k), slackPath S c (μ₀ k))
  obtain ⟨⟨x_star, y_star, s_star⟩, _, φ, hφ_mono, hφ_conv⟩ :=
    hcomp.tendsto_subseq (x := seq₀) (fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR.2 (seq₀ k) ⟨k, rfl⟩)
  have hφ_pos : ∀ k, 0 < (μ₀ ∘ φ) k := fun k ↦ hμ₀_pos (φ k)
  have hφ_tend : Tendsto (μ₀ ∘ φ) atTop (𝓝 0) := hμ₀_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨hp_opt, _, hmax_supp, _, _, hface_ac, _⟩ :=
    cluster_zero_properties L c hφ_pos hφ_tend hφ_conv
  refine ⟨x_star, s_star, hp_opt, hface_ac, ?_⟩
  rw [tendsto_iff_seq_tendsto]
  intro μs hμs_tend
  have hμs_tend0 : Tendsto μs atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hμs_tend).1
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hμs_tend).2
  refine tendsto_of_subseq_tendsto fun ψ hψ_tend ↦ ?_
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hψ_tend N₀)
  let ψs : ℕ → ℕ := fun k ↦ ψ (k + M₀)
  have hψs_tend : Tendsto ψs atTop atTop := hψ_tend.comp (tendsto_add_atTop_nat M₀)
  have hμs_pos : ∀ k : ℕ, 0 < (μs ∘ ψs) k := fun k ↦
    hN₀ (ψ (k + M₀)) (hM₀ (k + M₀) (Nat.le_add_left M₀ k))
  have hμs_sub0 : Tendsto (μs ∘ ψs) atTop (𝓝 0) := hμs_tend0.comp hψs_tend
  obtain ⟨R', hR'⟩ :=
    (isBounded_range_along_tendsto_zero L c hμs_pos hμs_sub0).exists_pos_norm_le
  have hcomp' : IsCompact (Metric.closedBall
      (0 : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) R') :=
    isCompact_closedBall _ _
  let seq' : ℕ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun k ↦
    (primalPath S c ((μs ∘ ψs) k), dualPath S c ((μs ∘ ψs) k), slackPath S c ((μs ∘ ψs) k))
  obtain ⟨⟨x', y', s'⟩, _, θ, hθ_mono, hθ_conv⟩ :=
    hcomp'.tendsto_subseq (x := seq') (fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR'.2 (seq' k) ⟨k, rfl⟩)
  have hsub_pos : ∀ k, 0 < ((μs ∘ ψs) ∘ θ) k := fun k ↦ hμs_pos (θ k)
  have hsub_tend : Tendsto ((μs ∘ ψs) ∘ θ) atTop (𝓝 0) :=
    hμs_sub0.comp hθ_mono.tendsto_atTop
  obtain ⟨hp_opt', _, hmax_supp', _, _, hface_ac', _⟩ :=
    cluster_zero_properties L c hsub_pos hsub_tend hθ_conv
  have hsupp_eq : supportSet s' = supportSet s_star :=
    Finset.Subset.antisymm (hmax_supp x' s' hp_opt') (hmax_supp' x_star s_star hp_opt)
  rw [hsupp_eq] at hface_ac'
  obtain ⟨hx_eq, hs_eq⟩ := unique_faceAnalyticCenter L c (supportSet s_star) hface_ac' hface_ac
  refine ⟨fun k ↦ θ k + M₀, ?_⟩
  have hxs_conv : Tendsto (fun k ↦ (primalPath S c (((μs ∘ ψs) ∘ θ) k),
      slackPath S c (((μs ∘ ψs) ∘ θ) k))) atTop (𝓝 (x', s')) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hθ_conv
  rwa [hx_eq, hs_eq] at hxs_conv

/-- **Theorem 4, Dual Optimality, Strict Complementarity & Dual Convergence** (lines 518–622):
As $\mu \downarrow 0$, `(primalPath, slackPath)` converges to `(x_star, s_star)` and `dualPath`
converges to a unique dual LP optimal `y_star` satisfying strict complementarity
(`Disjoint (supportSet s_star) (supportSet y_star)` and
`supportSet s_star ∪ supportSet y_star = Finset.univ`) as well as the maximal optimal primal
support property. -/
theorem exists_dualOptimal_strictlyComplementary_of_zero (L : AffineConvexSystem m n)
    (c : Fin n → ℝ) :
    ∃ (x_star : Fin n → ℝ) (s_star y_star : Fin m → ℝ),
      IsPrimalLPOptimal L c x_star s_star ∧
      IsDualLPOptimal L c y_star ∧
      Disjoint (supportSet s_star) (supportSet y_star) ∧
      supportSet s_star ∪ supportSet y_star = Finset.univ ∧
      Tendsto (fun μ : ℝ ↦
        (primalPath L.toSmoothConvexSystem c μ, slackPath L.toSmoothConvexSystem c μ))
        (𝓝[>] 0) (𝓝 (x_star, s_star)) ∧
      Tendsto (dualPath L.toSmoothConvexSystem c) (𝓝[>] 0) (𝓝 y_star) ∧
      ∀ x s, IsPrimalLPOptimal L c x s → supportSet s ⊆ supportSet s_star := by
  obtain ⟨x_star, s_star, hp_opt, _, hlim⟩ := exists_tendsto_primalSlackPath_zero L c
  let S := L.toSmoothConvexSystem
  let μ₀ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hμ₀_pos : ∀ k : ℕ, 0 < μ₀ k := fun k ↦ by positivity
  have hμ₀_tend : Tendsto μ₀ atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨R, hR⟩ := (isBounded_range_along_tendsto_zero L c hμ₀_pos hμ₀_tend).exists_pos_norm_le
  have hcomp : IsCompact (Metric.closedBall
      (0 : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) R) :=
    isCompact_closedBall _ _
  let seq₀ : ℕ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun k ↦
    (primalPath S c (μ₀ k), dualPath S c (μ₀ k), slackPath S c (μ₀ k))
  obtain ⟨⟨x', y_star, s'⟩, _, φ, hφ_mono, hφ_conv⟩ :=
    hcomp.tendsto_subseq (x := seq₀) (fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR.2 (seq₀ k) ⟨k, rfl⟩)
  have hφ_pos : ∀ k, 0 < (μ₀ ∘ φ) k := fun k ↦ hμ₀_pos (φ k)
  have hφ_tend : Tendsto (μ₀ ∘ φ) atTop (𝓝 0) := hμ₀_tend.comp hφ_mono.tendsto_atTop
  obtain ⟨_, hd_opt, hmax_supp, hdisj, hunion, _, hdual_ac⟩ :=
    cluster_zero_properties L c hφ_pos hφ_tend hφ_conv
  have hxs_sub : Tendsto (fun k ↦
      (primalPath S c ((μ₀ ∘ φ) k), slackPath S c ((μ₀ ∘ φ) k))) atTop (𝓝 (x', s')) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hφ_conv
  have hφ_nhdsWithin : Tendsto (μ₀ ∘ φ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, Eventually.of_forall hφ_pos⟩
  have hs_eq : s' = s_star :=
    congr_arg Prod.snd (tendsto_nhds_unique hxs_sub (hlim.comp hφ_nhdsWithin))
  rw [hs_eq] at hmax_supp hdisj hunion
  refine ⟨x_star, s_star, y_star, hp_opt, hd_opt, hdisj, hunion, hlim, ?_, hmax_supp⟩
  rw [tendsto_iff_seq_tendsto]
  intro μs hμs_tend
  have hμs_tend0 : Tendsto μs atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp hμs_tend).1
  obtain ⟨N₀, hN₀⟩ :=
    Filter.eventually_atTop.mp (tendsto_nhdsWithin_iff.mp hμs_tend).2
  refine tendsto_of_subseq_tendsto fun ψ hψ_tend ↦ ?_
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hψ_tend N₀)
  let ψs : ℕ → ℕ := fun k ↦ ψ (k + M₀)
  have hψs_tend : Tendsto ψs atTop atTop := hψ_tend.comp (tendsto_add_atTop_nat M₀)
  have hμs_pos : ∀ k : ℕ, 0 < (μs ∘ ψs) k := fun k ↦
    hN₀ (ψ (k + M₀)) (hM₀ (k + M₀) (Nat.le_add_left M₀ k))
  have hμs_sub0 : Tendsto (μs ∘ ψs) atTop (𝓝 0) := hμs_tend0.comp hψs_tend
  obtain ⟨R', hR'⟩ :=
    (isBounded_range_along_tendsto_zero L c hμs_pos hμs_sub0).exists_pos_norm_le
  have hcomp' : IsCompact (Metric.closedBall
      (0 : (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ)) R') :=
    isCompact_closedBall _ _
  let seq' : ℕ → (Fin n → ℝ) × (Fin m → ℝ) × (Fin m → ℝ) := fun k ↦
    (primalPath S c ((μs ∘ ψs) k), dualPath S c ((μs ∘ ψs) k), slackPath S c ((μs ∘ ψs) k))
  obtain ⟨⟨x'', y'', s''⟩, _, θ, hθ_mono, hθ_conv⟩ :=
    hcomp'.tendsto_subseq (x := seq') (fun k ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hR'.2 (seq' k) ⟨k, rfl⟩)
  have hsub_pos : ∀ k, 0 < ((μs ∘ ψs) ∘ θ) k := fun k ↦ hμs_pos (θ k)
  have hsub_tend : Tendsto ((μs ∘ ψs) ∘ θ) atTop (𝓝 0) :=
    hμs_sub0.comp hθ_mono.tendsto_atTop
  obtain ⟨_, hd_opt'', _, hdisj'', hunion'', _, hdual_ac''⟩ :=
    cluster_zero_properties L c hsub_pos hsub_tend hθ_conv
  have hxs_sub'' : Tendsto (fun k ↦
      (primalPath S c (((μs ∘ ψs) ∘ θ) k), slackPath S c (((μs ∘ ψs) ∘ θ) k)))
      atTop (𝓝 (x'', s'')) :=
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousAt.tendsto.comp hθ_conv
  have hsub_nhdsWithin : Tendsto ((μs ∘ ψs) ∘ θ) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsub_tend, Eventually.of_forall hsub_pos⟩
  have hs_eq'' : s'' = s_star :=
    congr_arg Prod.snd (tendsto_nhds_unique hxs_sub'' (hlim.comp hsub_nhdsWithin))
  rw [hs_eq''] at hdisj'' hunion''
  have hysupp_eq : supportSet y'' = supportSet y_star := by
    ext i
    constructor
    · intro hi
      have hi_not_s : i ∉ supportSet s_star := Finset.disjoint_right.mp hdisj'' hi
      have hi_u : i ∈ supportSet s_star ∪ supportSet y_star := hunion ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hi_u).resolve_left hi_not_s
    · intro hi
      have hi_not_s : i ∉ supportSet s_star := Finset.disjoint_right.mp hdisj hi
      have hi_u : i ∈ supportSet s_star ∪ supportSet y'' := hunion'' ▸ Finset.mem_univ i
      exact (Finset.mem_union.mp hi_u).resolve_left hi_not_s
  have hy_pos : ∀ i ∈ supportSet y_star, 0 < y_star i := fun i hi ↦ by
    rw [mem_supportSet_iff] at hi
    exact lt_of_le_of_ne (hd_opt.1.2 i) hi.symm
  have hy''_pos : ∀ i ∈ supportSet y_star, 0 < y'' i := fun i hi ↦ by
    rw [← hysupp_eq, mem_supportSet_iff] at hi
    exact lt_of_le_of_ne (hd_opt''.1.2 i) hi.symm
  have hy_zero : ∀ i ∉ supportSet y_star, y_star i = 0 := fun i hi ↦ by
    rwa [mem_supportSet_iff, not_not] at hi
  have hy''_zero : ∀ i ∉ supportSet y_star, y'' i = 0 := fun i hi ↦ by
    rw [← hysupp_eq, mem_supportSet_iff, not_not] at hi
    exact hi
  have hle1 : ∑ i ∈ supportSet y_star, Real.log (y'' i) ≤
      ∑ i ∈ supportSet y_star, Real.log (y_star i) :=
    hdual_ac y'' hd_opt''.1.1 hy''_pos hy''_zero
  have hle2 : ∑ i ∈ supportSet y_star, Real.log (y_star i) ≤
      ∑ i ∈ supportSet y_star, Real.log (y'' i) := by
    have := hdual_ac'' y_star hd_opt.1.1 (by rwa [hysupp_eq]) (by rwa [hysupp_eq])
    rwa [hysupp_eq] at this
  have hsum_eq : ∑ i ∈ supportSet y_star, Real.log (y'' i) =
      ∑ i ∈ supportSet y_star, Real.log (y_star i) :=
    le_antisymm hle1 hle2
  let y_mid : Fin m → ℝ := (1 / 2 : ℝ) • y'' + (1 / 2 : ℝ) • y_star
  have hy_mid_dual : L.Aᵀ *ᵥ y_mid = c := by
    dsimp only [y_mid]
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hd_opt''.1.1, hd_opt.1.1,
      ← add_smul]
    norm_num
  have hy_mid_pos : ∀ i ∈ supportSet y_star, 0 < y_mid i := fun i hi ↦ by
    dsimp only [y_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [hy''_pos i hi, hy_pos i hi]
  have hy_mid_zero : ∀ i ∉ supportSet y_star, y_mid i = 0 := fun i hi ↦ by
    dsimp only [y_mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hy''_zero i hi, hy_zero i hi]
    ring
  have hmid_le : ∑ i ∈ supportSet y_star, Real.log (y_mid i) ≤
      ∑ i ∈ supportSet y_star, Real.log (y_star i) :=
    hdual_ac y_mid hy_mid_dual hy_mid_pos hy_mid_zero
  have hy_eq : y'' = y_star := by
    ext i
    by_cases hi : i ∈ supportSet y_star
    · by_contra hne
      have hlt : ∑ j ∈ supportSet y_star,
          ((1 / 2 : ℝ) * Real.log (y'' j) + (1 / 2 : ℝ) * Real.log (y_star j)) <
          ∑ j ∈ supportSet y_star, Real.log (y_mid j) :=
        Finset.sum_lt_sum
          (fun j hj ↦ log_midpoint_le_conv (hy''_pos j hj) (hy_pos j hj))
          ⟨i, hi, log_midpoint_lt_conv (hy''_pos i hi) (hy_pos i hi) hne⟩
      have hlhs : ∑ j ∈ supportSet y_star,
          ((1 / 2 : ℝ) * Real.log (y'' j) + (1 / 2 : ℝ) * Real.log (y_star j)) =
          ∑ j ∈ supportSet y_star, Real.log (y_star j) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum_eq]
        ring
      linarith
    · rw [hy''_zero i hi, hy_zero i hi]
  refine ⟨fun k ↦ θ k + M₀, ?_⟩
  have hy_conv : Tendsto (fun k ↦ dualPath S c (((μs ∘ ψs) ∘ θ) k)) atTop (𝓝 y'') :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hθ_conv
  rwa [hy_eq] at hy_conv

/-- **Theorem 4, Part 2** (lines 521–534 & 624–666): As
$\mu \uparrow \infty$, $(x(\mu), s(\mu))$ converges to the unique interior analytic center
$(x^c, s^c)$ maximizing $\sum_{i=1}^m \ln(s_i)$ over $\{A x + s = b, \, s > 0\}$. -/
theorem exists_tendsto_primalSlackPath_atTop (L : AffineConvexSystem m n) (c : Fin n → ℝ) :
    ∃ (x_c : Fin n → ℝ) (s_c : Fin m → ℝ),
      IsAnalyticCenter L x_c s_c ∧
      Tendsto (fun μ : ℝ ↦
        (primalPath L.toSmoothConvexSystem c μ, slackPath L.toSmoothConvexSystem c μ))
        atTop (𝓝 (x_c, s_c)) := by
  let S := L.toSmoothConvexSystem
  have hcomp : IsCompact (barrierFeasibleSet S.G) := isCompact_barrierFeasibleSet S
  have hmem_bf : ∀ {μ : ℝ}, 0 < μ → (primalPath S c μ, slackPath S c μ) ∈ barrierFeasibleSet S.G :=
    fun hμ ↦ by
      have hk := kktSystem_paths S c hμ
      exact ⟨hk.2.1, fun i ↦ (hk.2.2.2.1 i).le⟩
  let μ₀ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  have hμ₀_pos : ∀ k : ℕ, 0 < μ₀ k := fun k ↦ by positivity
  have hμ₀_tend : Tendsto μ₀ atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  let seqAtTop : ℕ → (Fin n → ℝ) × (Fin m → ℝ) := fun k ↦
    (primalPath S c (μ₀ k), slackPath S c (μ₀ k))
  obtain ⟨⟨x_c, s_c⟩, _, φ, hφ_mono, hφ_conv⟩ :=
    hcomp.tendsto_subseq (x := seqAtTop) (fun k ↦ hmem_bf (hμ₀_pos k))
  have hac_c := cluster_atTop_isAnalyticCenter L c
    (fun k ↦ hμ₀_pos (φ k)) (hμ₀_tend.comp hφ_mono.tendsto_atTop) hφ_conv
  refine ⟨x_c, s_c, hac_c, ?_⟩
  rw [tendsto_iff_seq_tendsto]
  intro μs hμs_tend
  refine tendsto_of_subseq_tendsto fun ψ hψ_tend ↦ ?_
  have hsub_tend : Tendsto (μs ∘ ψ) atTop atTop := hμs_tend.comp hψ_tend
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (tendsto_atTop.mp hsub_tend 1)
  have hshift_pos : ∀ k : ℕ, 0 < (μs ∘ ψ) (k + N) := fun k ↦ by
    have := hN (k + N) (Nat.le_add_left N k); linarith
  have hshift_tend : Tendsto (fun k ↦ (μs ∘ ψ) (k + N)) atTop atTop :=
    hsub_tend.comp (tendsto_add_atTop_nat N)
  let seqAtTop' : ℕ → (Fin n → ℝ) × (Fin m → ℝ) := fun k ↦
    (primalPath S c ((μs ∘ ψ) (k + N)), slackPath S c ((μs ∘ ψ) (k + N)))
  obtain ⟨⟨x', s'⟩, _, θ, hθ_mono, hθ_conv⟩ :=
    hcomp.tendsto_subseq (x := seqAtTop') (fun k ↦ hmem_bf (hshift_pos k))
  have hac' := cluster_atTop_isAnalyticCenter L c
    (fun k ↦ hshift_pos (θ k)) (hshift_tend.comp hθ_mono.tendsto_atTop) hθ_conv
  obtain ⟨hx_eq, hs_eq⟩ := unique_analyticCenter L hac' hac_c
  refine ⟨fun k ↦ θ k + N, ?_⟩
  rwa [hx_eq, hs_eq] at hθ_conv

/-- Closure characterization of the linear central path (line 670 of `arXiv:2510.01933v1`):
$$\overline{\mathbf{P}(G(x), c)} = \mathbf{P}(G(x), c) \cup \{ x^c, x^* \},$$
where $(x^*, s^*)$ is the optimal-face analytic center limit as $\mu \downarrow 0$ and
$(x^c, s^c)$ is the interior analytic center limit as $\mu \uparrow \infty$. -/
theorem closure_centralPath_affine_eq (L : AffineConvexSystem m n) (c : Fin n → ℝ) :
    ∃ (x_star x_c : Fin n → ℝ) (s_star s_c : Fin m → ℝ),
      IsPrimalLPOptimal L c x_star s_star ∧
      IsFaceAnalyticCenter L c (supportSet s_star) x_star s_star ∧
      IsAnalyticCenter L x_c s_c ∧
      closure (centralPath L.G c) = centralPath L.G c ∪ {x_c, x_star} := by
  obtain ⟨x_star, s_star, hp_opt, hface_ac, hlim0⟩ := exists_tendsto_primalSlackPath_zero L c
  obtain ⟨x_c, s_c, hac_c, hlimTop⟩ := exists_tendsto_primalSlackPath_atTop L c
  refine ⟨x_star, x_c, s_star, s_c, hp_opt, hface_ac, hac_c, ?_⟩
  let S := L.toSmoothConvexSystem
  have hcp_eq : centralPath L.G c = primalPath S c '' Set.Ioi 0 :=
    centralPath_eq_image_primalPath S c
  have hx0 : Tendsto (primalPath S c) (𝓝[>] 0) (𝓝 x_star) :=
    continuous_fst.continuousAt.tendsto.comp hlim0
  have hxTop : Tendsto (primalPath S c) atTop (𝓝 x_c) :=
    continuous_fst.continuousAt.tendsto.comp hlimTop
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [mem_closure_iff_seq_limit] at hz
    obtain ⟨xs, hxs_mem, hxs_tend⟩ := hz
    have hex : ∀ k : ℕ, ∃ μ : ℝ, 0 < μ ∧ primalPath S c μ = xs k := fun k ↦ by
      have hk := hxs_mem k
      rw [hcp_eq] at hk
      exact hk
    choose μs hμs_pos hμs_eq using hex
    have hpath_tend : Tendsto (fun k : ℕ ↦ primalPath S c (μs k)) atTop (𝓝 z) :=
      hxs_tend.congr fun k ↦ (hμs_eq k).symm
    by_cases hbdd : ∃ M : ℝ, ∀ k : ℕ, μs k ≤ M
    · obtain ⟨M, hM⟩ := hbdd
      obtain ⟨μ₀, hμ₀_mem, φ, hφ_mono, hφ_tend⟩ :=
        isCompact_Icc.tendsto_subseq (x := μs) fun k ↦ ⟨(hμs_pos k).le, hM k⟩
      have hsub_tend : Tendsto (fun k ↦ primalPath S c ((μs ∘ φ) k)) atTop (𝓝 z) :=
        hpath_tend.comp hφ_mono.tendsto_atTop
      rcases eq_or_lt_of_le hμ₀_mem.1 with rfl | hμ₀_pos
      · have hsub_nhdsWithin : Tendsto (μs ∘ φ) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.mpr ⟨hφ_tend, Eventually.of_forall fun k ↦ hμs_pos (φ k)⟩
        have hz_eq : z = x_star :=
          tendsto_nhds_unique hsub_tend (hx0.comp hsub_nhdsWithin)
        simp [hz_eq]
      · have hcont_at : ContinuousAt (primalPath S c) μ₀ :=
          ((contDiffOn_primalPath S c le_rfl S.contDiff_G).continuousOn.continuousAt
            (Ioi_mem_nhds hμ₀_pos))
        have hz_eq : z = primalPath S c μ₀ :=
          tendsto_nhds_unique hsub_tend (hcont_at.tendsto.comp hφ_tend)
        refine Or.inl ?_
        rw [hz_eq, hcp_eq]
        exact ⟨μ₀, hμ₀_pos, rfl⟩
    · push Not at hbdd
      have hstep : ∀ (N : ℕ) (M : ℝ), ∃ k : ℕ, N < k ∧ M < μs k := fun N M ↦ by
        let B := max M (∑ j ∈ Finset.range (N + 1), |μs j|)
        obtain ⟨k, hk⟩ := hbdd B
        refine ⟨k, ?_, (le_max_left _ _).trans_lt hk⟩
        by_contra hle
        push Not at hle
        have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
        have hk_le : μs k ≤ B :=
          (le_abs_self (μs k)).trans
            ((Finset.single_le_sum (fun j _ ↦ abs_nonneg (μs j)) hmem).trans (le_max_right _ _))
        linarith
      let φ : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 1)) fun k prev ↦
        Classical.choose (hstep prev ((k : ℝ) + 2))
      have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
        (Classical.choose_spec (hstep (φ k) ((k : ℝ) + 2))).1
      have hφ_gt : ∀ k : ℕ, (k : ℝ) + 1 < μs (φ k) := by
        intro k
        cases k with
        | zero =>
          simpa [φ] using (Classical.choose_spec (hstep 0 1)).2
        | succ k =>
          have hspec := (Classical.choose_spec (hstep (φ k) ((k : ℝ) + 2))).2
          change ((k + 1 : ℕ) : ℝ) + 1 < μs (Classical.choose (hstep (φ k) ((k : ℝ) + 2)))
          push_cast
          linarith
      have hφ_atTop : Tendsto (μs ∘ φ) atTop atTop :=
        tendsto_atTop_mono (fun k ↦ (hφ_gt k).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hsub_tend : Tendsto (fun k ↦ primalPath S c ((μs ∘ φ) k)) atTop (𝓝 z) :=
        hpath_tend.comp hφ_mono.tendsto_atTop
      have hz_eq : z = x_c :=
        tendsto_nhds_unique hsub_tend (hxTop.comp hφ_atTop)
      simp [hz_eq]
  · refine Set.union_subset subset_closure ?_
    have hxc : x_c ∈ closure (centralPath L.G c) :=
      mem_closure_of_tendsto hxTop
        ((Filter.eventually_gt_atTop (0 : ℝ)).mono fun μ hμ ↦ hcp_eq ▸ ⟨μ, hμ, rfl⟩)
    have hxstar : x_star ∈ closure (centralPath L.G c) :=
      mem_closure_of_tendsto hx0
        (eventually_mem_nhdsWithin.mono fun μ hμ ↦ hcp_eq ▸ ⟨μ, hμ, rfl⟩)
    exact Set.insert_subset hxc (Set.singleton_subset_iff.mpr hxstar)

end Convergence

end Papers.arxiv_2510_01933
