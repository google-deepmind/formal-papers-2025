module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziye Jia, Can Cui, Chao Dong, Qihui Wu,
   Zhuang Ling, Dusit Niyato, Zhu Han, "Distributionally Robust Optimization for Aerial
   Multi-access Edge Computing via Cooperation of UAVs and HAPs", arXiv:2506.01972 (v1),
   https://arxiv.org/abs/2506.01972v1, DOI: https://doi.org/10.1109/TMC.2025.3571023. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Moments.Variance

/-!
# Aerial MEC Geometry, Binary Offloading Indicators, and Channel Models

Formalization of Sections III-A and III-B of `arXiv:2506.01972v1`:
- Three-dimensional Euclidean geometry for ground users (GUs), unmanned aerial vehicles (UAVs),
  and a high altitude platform (HAP);
- Binary GU-to-UAV connection and UAV-to-HAP offloading matrices, single-UAV assignment, flow
  conservation, HAP capacity, and cross-term orthogonality identities;
- Ideal and uncertain G2U channel gains, the mean-variance moment ambiguity set $\mathcal{P}$, and
  the G2U and U2H Shannon rate, transmission delay, and relay transmission energy models.

## Main declarations

- `Papers.arxiv_2506_01972.guUavDist`, `Papers.arxiv_2506_01972.uavHapDist`: 3D Euclidean
  distances between GU $m$ and UAV $n$, and between UAV $n$ and the HAP.
- `Papers.arxiv_2506_01972.IsBinaryMatrix`, `Papers.arxiv_2506_01972.IsSingleUavAssigned`,
  `Papers.arxiv_2506_01972.IsFlowConserved`, `Papers.arxiv_2506_01972.IsHapCapacityFeasible`,
  `Papers.arxiv_2506_01972.sub_mul_sub_eq_zero_of_ne`: binary connection and offloading
  indicators $\delta_m^n, \lambda_m^n \in \{0, 1\}$, single-UAV access constraint, flow
  conservation $\lambda_m^n \le \delta_m^n$, HAP capacity $H$, and UAV cross-term elimination.
- `Papers.arxiv_2506_01972.idealG2UGain`, `Papers.arxiv_2506_01972.actualG2UGain`,
  `Papers.arxiv_2506_01972.momentAmbiguitySet`, `Papers.arxiv_2506_01972.g2uRate`,
  `Papers.arxiv_2506_01972.g2uDelay`: G2U channel gains, CSI error moment ambiguity set
  $\mathcal{P}$, Shannon uplink transmission rate, and uplink transmission delay.
- `Papers.arxiv_2506_01972.freeSpaceLoss`, `Papers.arxiv_2506_01972.u2hRate`,
  `Papers.arxiv_2506_01972.u2hDelay`, `Papers.arxiv_2506_01972.u2hEnergy`: U2H free-space path
  loss, Shannon transmission rate, relay transmission latency, and relay transmission energy.

## Source correspondence

- `final.tex`, Section III:
  - Section III-A, Eqs. (1)–(6), (24g): `guUavDist`, `uavHapDist`, `IsBinaryMatrix`,
    `IsSingleUavAssigned`, `IsFlowConserved`, `IsHapCapacityFeasible`.
  - Section III-B, Eqs. (7)–(14): `idealG2UGain`, `actualG2UGain`,
    `momentAmbiguitySet`, `g2uRate`, `g2uDelay`, `freeSpaceLoss`, `u2hRate`, `u2hDelay`,
    `u2hEnergy`.

## Formalization Notes

None in Sections III-A and III-B.
-/

public section

namespace Papers.arxiv_2506_01972

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Section III-A: Aerial MEC Geometry and Connection/Offloading Indicators -/

section Geometry

variable {M N : ℕ}

/-- Three-dimensional Euclidean distance between ground user `m` at horizontal coordinates
`w m : EuclideanSpace ℝ (Fin 2)` (altitude `0`) and UAV `n` at horizontal coordinates
`v n : EuclideanSpace ℝ (Fin 2)` and altitude `z n`. -/
noncomputable def guUavDist (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  Real.sqrt ((w m 0 - v n 0) ^ 2 + (w m 1 - v n 1) ^ 2 + z n ^ 2)

/-- Definitional unfolding of `guUavDist`. -/
theorem guUavDist_def (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    guUavDist w v z m n = Real.sqrt ((w m 0 - v n 0) ^ 2 + (w m 1 - v n 1) ^ 2 + z n ^ 2) := by
  rw [guUavDist]

/-- The GU-to-UAV distance `guUavDist` is always nonnegative. -/
theorem guUavDist_nonneg (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    0 ≤ guUavDist w v z m n :=
  Real.sqrt_nonneg _

/-- Whenever UAV `n` hovers at nonzero altitude `z n ≠ 0`, `guUavDist w v z m n` is strictly
positive. -/
theorem guUavDist_pos (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (m : Fin M) (n : Fin N)
    (hz : z n ≠ 0) : 0 < guUavDist w v z m n := by
  rw [guUavDist_def]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero hz))

/-- The squared GU-to-UAV distance equals `(x_m - x_n)^2 + (y_m - y_n)^2 + z_n^2`. -/
@[simp, grind =]
theorem sq_guUavDist (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    guUavDist w v z m n ^ 2 = (w m 0 - v n 0) ^ 2 + (w m 1 - v n 1) ^ 2 + z n ^ 2 :=
  Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

/-- Connection between `guUavDist` and the horizontal Euclidean distance `dist (w m) (v n)` on
`EuclideanSpace ℝ (Fin 2)`: `guUavDist w v z m n ^ 2 = dist (w m) (v n) ^ 2 + z n ^ 2`. -/
theorem sq_guUavDist_eq_sq_dist_add_sq (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    guUavDist w v z m n ^ 2 = dist (w m) (v n) ^ 2 + z n ^ 2 := by
  rw [sq_guUavDist, EuclideanSpace.dist_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _), Fin.sum_univ_two]
  simp [Real.dist_eq]

/-- Three-dimensional Euclidean distance between UAV `n` at horizontal position `v n` and altitude
`z n` and the HAP at 3D coordinates `ϖ_h : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def uavHapDist (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (ϖ_h : EuclideanSpace ℝ (Fin 3)) (n : Fin N) : ℝ :=
  Real.sqrt ((v n 0 - ϖ_h 0) ^ 2 + (v n 1 - ϖ_h 1) ^ 2 + (z n - ϖ_h 2) ^ 2)

/-- Definitional unfolding of `uavHapDist`. -/
theorem uavHapDist_def (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (ϖ_h : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    uavHapDist v z ϖ_h n =
      Real.sqrt ((v n 0 - ϖ_h 0) ^ 2 + (v n 1 - ϖ_h 1) ^ 2 + (z n - ϖ_h 2) ^ 2) := by
  rw [uavHapDist]

/-- The UAV-to-HAP distance `uavHapDist` is always nonnegative. -/
theorem uavHapDist_nonneg (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (ϖ_h : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    0 ≤ uavHapDist v z ϖ_h n :=
  Real.sqrt_nonneg _

/-- Whenever UAV `n` and the HAP hover at distinct altitudes `z n ≠ ϖ_h 2`, `uavHapDist v z ϖ_h n`
is strictly positive. -/
theorem uavHapDist_pos (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (ϖ_h : EuclideanSpace ℝ (Fin 3)) (n : Fin N) (hz : z n ≠ ϖ_h 2) :
    0 < uavHapDist v z ϖ_h n := by
  rw [uavHapDist_def]
  exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos
    (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hz)))

/-- The squared UAV-to-HAP distance equals `(x_n - x_h)^2 + (y_n - y_h)^2 + (z_n - z_h)^2`. -/
@[simp, grind =]
theorem sq_uavHapDist (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (ϖ_h : EuclideanSpace ℝ (Fin 3)) (n : Fin N) :
    uavHapDist v z ϖ_h n ^ 2 = (v n 0 - ϖ_h 0) ^ 2 + (v n 1 - ϖ_h 1) ^ 2 + (z n - ϖ_h 2) ^ 2 :=
  Real.sq_sqrt (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))

end Geometry

/-! ### Binary Connection and Forwarding Constraints -/

section BinaryIndicators

variable {M N : ℕ}

/-- Binary matrix predicate requiring `A m n ∈ {0, 1}` for all `m : Fin M` and `n : Fin N`. -/
def IsBinaryMatrix (A : Fin M → Fin N → ℝ) : Prop :=
  ∀ m n, A m n = 0 ∨ A m n = 1

/-- Definitional unfolding of `IsBinaryMatrix`. -/
theorem isBinaryMatrix_def (A : Fin M → Fin N → ℝ) :
    IsBinaryMatrix A ↔ ∀ m n, A m n = 0 ∨ A m n = 1 := Iff.rfl

@[simp, grind =]
theorem isBinaryMatrix_iff {A : Fin M → Fin N → ℝ} :
    IsBinaryMatrix A ↔ ∀ m n, A m n = 0 ∨ A m n = 1 := Iff.rfl

/-- Every entry of a binary matrix is nonnegative. -/
theorem IsBinaryMatrix.nonneg {A : Fin M → Fin N → ℝ} (hA : IsBinaryMatrix A)
    (m : Fin M) (n : Fin N) : 0 ≤ A m n := by
  rcases hA m n with h0 | h1 <;> linarith

/-- Every entry of a binary matrix is at most `1`. -/
theorem IsBinaryMatrix.le_one {A : Fin M → Fin N → ℝ} (hA : IsBinaryMatrix A)
    (m : Fin M) (n : Fin N) : A m n ≤ 1 := by
  rcases hA m n with h0 | h1 <;> linarith

/-- Every entry of a binary matrix is idempotent: `A m n * A m n = A m n`. -/
theorem IsBinaryMatrix.mul_self {A : Fin M → Fin N → ℝ} (hA : IsBinaryMatrix A)
    (m : Fin M) (n : Fin N) : A m n * A m n = A m n := by
  rcases hA m n with h0 | h1 <;> simp [*]

/-- Every entry of a binary matrix satisfies `A m n ^ 2 = A m n`. -/
theorem IsBinaryMatrix.sq_eq {A : Fin M → Fin N → ℝ} (hA : IsBinaryMatrix A)
    (m : Fin M) (n : Fin N) : A m n ^ 2 = A m n := by
  rw [sq, hA.mul_self m n]

/-- Single-UAV connection constraint: each ground user `m` connects to exactly one UAV,
`∑ n, δ m n = 1`. -/
def IsSingleUavAssigned (δ : Fin M → Fin N → ℝ) : Prop :=
  ∀ m, ∑ n : Fin N, δ m n = 1

/-- Definitional unfolding of `IsSingleUavAssigned`. -/
theorem isSingleUavAssigned_def (δ : Fin M → Fin N → ℝ) :
    IsSingleUavAssigned δ ↔ ∀ m, ∑ n : Fin N, δ m n = 1 := Iff.rfl

@[simp, grind =]
theorem isSingleUavAssigned_iff {δ : Fin M → Fin N → ℝ} :
    IsSingleUavAssigned δ ↔ ∀ m, ∑ n : Fin N, δ m n = 1 := Iff.rfl

/-- Data flow conservation constraint: a task from GU `m` can be forwarded to the HAP by UAV `n`
only if GU `m` is connected to UAV `n` (`λ_m^n ≤ δ_m^n`). -/
def IsFlowConserved (δ lam : Fin M → Fin N → ℝ) : Prop :=
  ∀ m n, lam m n ≤ δ m n

/-- Definitional unfolding of `IsFlowConserved`. -/
theorem isFlowConserved_def (δ lam : Fin M → Fin N → ℝ) :
    IsFlowConserved δ lam ↔ ∀ m n, lam m n ≤ δ m n := Iff.rfl

@[simp, grind =]
theorem isFlowConserved_iff {δ lam : Fin M → Fin N → ℝ} :
    IsFlowConserved δ lam ↔ ∀ m n, lam m n ≤ δ m n := Iff.rfl

/-- HAP simultaneous task capacity constraint: `∑ m, ∑ n, λ_m^n ≤ H`. -/
def IsHapCapacityFeasible (lam : Fin M → Fin N → ℝ) (H : ℝ) : Prop :=
  ∑ m : Fin M, ∑ n : Fin N, lam m n ≤ H

/-- Definitional unfolding of `IsHapCapacityFeasible`. -/
theorem isHapCapacityFeasible_def (lam : Fin M → Fin N → ℝ) (H : ℝ) :
    IsHapCapacityFeasible lam H ↔ ∑ m : Fin M, ∑ n : Fin N, lam m n ≤ H := Iff.rfl

@[simp, grind =]
theorem isHapCapacityFeasible_iff {lam : Fin M → Fin N → ℝ} {H : ℝ} :
    IsHapCapacityFeasible lam H ↔ ∑ m : Fin M, ∑ n : Fin N, lam m n ≤ H := Iff.rfl

/-- Under binary decisions and flow conservation `λ_m^n ≤ δ_m^n`, the local UAV execution indicator
`δ_m^n - λ_m^n` is also a binary matrix. -/
theorem IsBinaryMatrix.sub_of_flowConserved {δ lam : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hlam : IsBinaryMatrix lam) (hflow : IsFlowConserved δ lam) :
    IsBinaryMatrix (fun m n ↦ δ m n - lam m n) := by
  intro m n
  have hle := hflow m n
  rcases hδ m n with hδ0 | hδ1 <;> rcases hlam m n with hlam0 | hlam1
  · left; linarith
  · exfalso; linarith
  · right; linarith
  · left; linarith

/-- Under binary connection `δ` and single-UAV assignment `∑ n, δ m n = 1`, for every GU `m` there
exists a UAV `n` with `δ m n = 1`. -/
theorem exists_eq_one_of_isSingleUavAssigned {δ : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hsum : IsSingleUavAssigned δ) (m : Fin M) :
    ∃ n : Fin N, δ m n = 1 := by
  by_contra! hno
  have hall0 : ∀ n : Fin N, δ m n = 0 := fun n ↦ (hδ m n).resolve_right (hno n)
  have h0 : ∑ n : Fin N, δ m n = 0 := Finset.sum_eq_zero fun n _ ↦ hall0 n
  linarith [hsum m]

/-- Orthogonality of distinct UAV connections for a single GU: if `δ` is binary and satisfies
`IsSingleUavAssigned δ`, then `δ m n₁ * δ m n₂ = 0` whenever `n₁ ≠ n₂`. -/
theorem mul_eq_zero_of_ne_of_isSingleUavAssigned {δ : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hsum : IsSingleUavAssigned δ) (m : Fin M)
    {n₁ n₂ : Fin N} (hne : n₁ ≠ n₂) : δ m n₁ * δ m n₂ = 0 := by
  rcases hδ m n₁ with h1 | h1
  · simp [h1]
  · rcases hδ m n₂ with h2 | h2
    · simp [h2]
    · exfalso
      have hpair : δ m n₁ + δ m n₂ ≤ ∑ n : Fin N, δ m n := by
        have hsub : ({n₁, n₂} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hδ.nonneg m i
        rwa [Finset.sum_pair hne] at hle
      linarith [hsum m]

/-- Under binary decisions, single-UAV assignment, and flow conservation, the local execution
indicators on distinct UAVs `n₁ ≠ n₂` are orthogonal:
`(δ m n₁ - lam m n₁) * (δ m n₂ - lam m n₂) = 0`. -/
theorem sub_mul_sub_eq_zero_of_ne {δ lam : Fin M → Fin N → ℝ}
    (hδ : IsBinaryMatrix δ) (hlam : IsBinaryMatrix lam) (hsum : IsSingleUavAssigned δ)
    (hflow : IsFlowConserved δ lam) (m : Fin M) {n₁ n₂ : Fin N} (hne : n₁ ≠ n₂) :
    (δ m n₁ - lam m n₁) * (δ m n₂ - lam m n₂) = 0 := by
  have hsub := hδ.sub_of_flowConserved hlam hflow
  have hle1 : δ m n₁ - lam m n₁ ≤ δ m n₁ := sub_le_self _ (hlam.nonneg m n₁)
  have hle2 : δ m n₂ - lam m n₂ ≤ δ m n₂ := sub_le_self _ (hlam.nonneg m n₂)
  have hnn : 0 ≤ (δ m n₁ - lam m n₁) * (δ m n₂ - lam m n₂) :=
    mul_nonneg (hsub.nonneg m n₁) (hsub.nonneg m n₂)
  have hle : (δ m n₁ - lam m n₁) * (δ m n₂ - lam m n₂) ≤ δ m n₁ * δ m n₂ :=
    mul_le_mul hle1 hle2 (hsub.nonneg m n₂) (hδ.nonneg m n₁)
  rw [mul_eq_zero_of_ne_of_isSingleUavAssigned hδ hsum m hne] at hle
  linarith

end BinaryIndicators

/-! ### Section III-B: G2U and U2H Communication Models and Moment Ambiguity Set -/

section Communication

variable {M N : ℕ}

/-- Ideal G2U uplink channel power gain `\bar{g}_m^u = ∑ n, δ_m^n g_0^u / d_{m,n}^2`. -/
noncomputable def idealG2UGain (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (δ : Fin M → Fin N → ℝ) (g0_u : ℝ) (m : Fin M) : ℝ :=
  ∑ n : Fin N, δ m n * g0_u / guUavDist w v z m n ^ 2

/-- Definitional unfolding of `idealG2UGain`. -/
theorem idealG2UGain_def (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (δ : Fin M → Fin N → ℝ) (g0_u : ℝ) (m : Fin M) :
    idealG2UGain w v z δ g0_u m = ∑ n : Fin N, δ m n * g0_u / guUavDist w v z m n ^ 2 := by
  rw [idealG2UGain]

/-- The ideal G2U channel gain is strictly positive whenever `0 < g0_u`, UAV altitudes are nonzero,
and `δ` is a binary single-UAV assignment. -/
theorem idealG2UGain_pos (w : Fin M → EuclideanSpace ℝ (Fin 2))
    (v : Fin N → EuclideanSpace ℝ (Fin 2)) (z : Fin N → ℝ)
    (δ : Fin M → Fin N → ℝ) (g0_u : ℝ) (m : Fin M)
    (hg0 : 0 < g0_u) (hz : ∀ n, z n ≠ 0) (hδ : IsBinaryMatrix δ)
    (hsum : IsSingleUavAssigned δ) : 0 < idealG2UGain w v z δ g0_u m := by
  obtain ⟨n₀, hn₀⟩ := exists_eq_one_of_isSingleUavAssigned hδ hsum m
  rw [idealG2UGain_def]
  refine Finset.sum_pos' (fun n _ ↦ div_nonneg (mul_nonneg (hδ.nonneg m n) hg0.le)
    (sq_nonneg _)) ⟨n₀, Finset.mem_univ n₀, ?_⟩
  rw [hn₀, one_mul]
  exact div_pos hg0 (sq_pos_of_pos (guUavDist_pos w v z m n₀ (hz n₀)))

/-- Actual G2U channel gain `g_m^u = \bar{g}_m^u + \Delta_m` with CSI estimation error
`\Delta_m`. -/
def actualG2UGain (gBar_u Δ : Fin M → ℝ) (m : Fin M) : ℝ :=
  gBar_u m + Δ m

/-- Definitional unfolding of `actualG2UGain`. -/
theorem actualG2UGain_def (gBar_u Δ : Fin M → ℝ) (m : Fin M) :
    actualG2UGain gBar_u Δ m = gBar_u m + Δ m := by
  rw [actualG2UGain]

@[simp, grind =]
theorem actualG2UGain_apply (gBar_u Δ : Fin M → ℝ) (m : Fin M) :
    actualG2UGain gBar_u Δ m = gBar_u m + Δ m := by
  rw [actualG2UGain]

/-- Mean-variance moment ambiguity set `\mathcal{P}` of Borel probability distributions `P` on `ℝ`
for the CSI estimation error `\Delta_m`, satisfying `\mathbb{E}_P[\Delta_m] = \mu_m` and
`\mathbb{D}_P[\Delta_m] = \sigma_m^2` with `MemLp id 2 P`. -/
def momentAmbiguitySet (μ_m σ_m : ℝ) : Set (Measure ℝ) :=
  {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp id 2 P ∧
    (∫ x, x ∂P) = μ_m ∧ variance id P = σ_m ^ 2}

/-- Definitional unfolding of `momentAmbiguitySet`. -/
theorem momentAmbiguitySet_def (μ_m σ_m : ℝ) :
    momentAmbiguitySet μ_m σ_m =
      {P : Measure ℝ | IsProbabilityMeasure P ∧ MemLp id 2 P ∧
        (∫ x, x ∂P) = μ_m ∧ variance id P = σ_m ^ 2} := by
  rw [momentAmbiguitySet]

@[simp, grind =]
theorem mem_momentAmbiguitySet_iff {μ_m σ_m : ℝ} {P : Measure ℝ} :
    P ∈ momentAmbiguitySet μ_m σ_m ↔
      IsProbabilityMeasure P ∧ MemLp id 2 P ∧ (∫ x, x ∂P) = μ_m ∧ variance id P = σ_m ^ 2 := by
  rw [momentAmbiguitySet_def]; rfl

/-- Second raw moment identity for any distribution `P ∈ momentAmbiguitySet μ_m σ_m`:
`∫ x, x ^ 2 ∂P = μ_m ^ 2 + σ_m ^ 2`. -/
theorem integral_sq_of_mem_momentAmbiguitySet {μ_m σ_m : ℝ} {P : Measure ℝ}
    (hP : P ∈ momentAmbiguitySet μ_m σ_m) :
    (∫ x, x ^ 2 ∂P) = μ_m ^ 2 + σ_m ^ 2 := by
  rcases hP with ⟨hprob, hLp, hmean, hvar⟩
  have hvar_eq := variance_eq_sub hLp
  simp only [Pi.pow_apply, id_eq] at hvar_eq hmean
  rw [hmean, hvar] at hvar_eq
  linarith

/-- Scaled second raw moment identity for `ϱ = Θ * ξ` under `P ∈ momentAmbiguitySet μ_m σ_m`:
`∫ x, (Θ * x) ^ 2 ∂P = Θ ^ 2 * μ_m ^ 2 + Θ ^ 2 * σ_m ^ 2`. -/
theorem integral_mul_sq_of_mem_momentAmbiguitySet {μ_m σ_m : ℝ} {P : Measure ℝ}
    (hP : P ∈ momentAmbiguitySet μ_m σ_m) (Θ : ℝ) :
    (∫ x, (Θ * x) ^ 2 ∂P) = Θ ^ 2 * μ_m ^ 2 + Θ ^ 2 * σ_m ^ 2 := by
  have hsq := integral_sq_of_mem_momentAmbiguitySet hP
  have heq : (fun x : ℝ ↦ (Θ * x) ^ 2) = fun x : ℝ ↦ Θ ^ 2 * x ^ 2 := by ext x; ring
  rw [heq, integral_const_mul, hsq]
  ring

/-- For `σ_m = 0`, the Dirac measure `Measure.dirac μ_m` belongs to `momentAmbiguitySet μ_m 0`. -/
theorem dirac_mem_momentAmbiguitySet (μ_m : ℝ) :
    Measure.dirac μ_m ∈ momentAmbiguitySet μ_m 0 := by
  refine ⟨inferInstance, memLp_dirac (by simp), ?_, ?_⟩
  · simp
  · rw [variance_dirac]; ring

/-- Uplink G2U Shannon transmission rate `r_m^u = B_u \log_2(1 + p_u g_m^u / (n_0 B_u))`. -/
noncomputable def g2uRate (B_u p_u n_0 g_u : ℝ) : ℝ :=
  B_u * Real.logb 2 (1 + p_u * g_u / (n_0 * B_u))

/-- Definitional unfolding of `g2uRate`. -/
theorem g2uRate_def (B_u p_u n_0 g_u : ℝ) :
    g2uRate B_u p_u n_0 g_u = B_u * Real.logb 2 (1 + p_u * g_u / (n_0 * B_u)) := by
  rw [g2uRate]

/-- When `B_u, p_u, n_0, g_u > 0`, the G2U transmission rate `g2uRate B_u p_u n_0 g_u` is strictly
positive. -/
theorem g2uRate_pos {B_u p_u n_0 g_u : ℝ} (hB : 0 < B_u) (hp : 0 < p_u) (hn0 : 0 < n_0)
    (hg : 0 < g_u) : 0 < g2uRate B_u p_u n_0 g_u := by
  rw [g2uRate_def]
  have hsnr : 0 < p_u * g_u / (n_0 * B_u) := div_pos (mul_pos hp hg) (mul_pos hn0 hB)
  exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith))

/-- Uplink G2U transmission delay `t_m^u = L_m / r_m^u`. -/
noncomputable def g2uDelay (L_m r_u : ℝ) : ℝ := L_m / r_u

/-- Definitional unfolding of `g2uDelay`. -/
theorem g2uDelay_def (L_m r_u : ℝ) : g2uDelay L_m r_u = L_m / r_u := by rw [g2uDelay]

/-- U2H free-space path loss `L_s = (v_c / (4 \pi d_{n,h} f_c))^2`. -/
noncomputable def freeSpaceLoss (v_c f_c d_nh : ℝ) : ℝ :=
  (v_c / (4 * Real.pi * d_nh * f_c)) ^ 2

/-- Definitional unfolding of `freeSpaceLoss`. -/
theorem freeSpaceLoss_def (v_c f_c d_nh : ℝ) :
    freeSpaceLoss v_c f_c d_nh = (v_c / (4 * Real.pi * d_nh * f_c)) ^ 2 := by
  rw [freeSpaceLoss]

/-- The free-space path loss `freeSpaceLoss v_c f_c d_nh` is strictly positive whenever
`v_c, f_c, d_nh ≠ 0`. -/
theorem freeSpaceLoss_pos {v_c f_c d_nh : ℝ} (hv : v_c ≠ 0) (hf : f_c ≠ 0) (hd : d_nh ≠ 0) :
    0 < freeSpaceLoss v_c f_c d_nh := by
  rw [freeSpaceLoss_def]
  exact sq_pos_of_ne_zero (div_ne_zero hv
    (mul_ne_zero (mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hd) hf))

/-- U2H maximum achievable Shannon rate
`r_n^h = B_h \log_2(1 + p_h g_n^h L_s L_l / (k_B T_0 B_h))`. -/
noncomputable def u2hRate (B_h p_h g_nh L_s L_l k_B T_0 : ℝ) : ℝ :=
  B_h * Real.logb 2 (1 + p_h * g_nh * L_s * L_l / (k_B * T_0 * B_h))

/-- Definitional unfolding of `u2hRate`. -/
theorem u2hRate_def (B_h p_h g_nh L_s L_l k_B T_0 : ℝ) :
    u2hRate B_h p_h g_nh L_s L_l k_B T_0 =
      B_h * Real.logb 2 (1 + p_h * g_nh * L_s * L_l / (k_B * T_0 * B_h)) := by
  rw [u2hRate]

/-- Strict positivity of `u2hRate` for positive physical parameters. -/
theorem u2hRate_pos {B_h p_h g_nh L_s L_l k_B T_0 : ℝ}
    (hB : 0 < B_h) (hp : 0 < p_h) (hg : 0 < g_nh) (hLs : 0 < L_s) (hLl : 0 < L_l)
    (hk : 0 < k_B) (hT : 0 < T_0) : 0 < u2hRate B_h p_h g_nh L_s L_l k_B T_0 := by
  rw [u2hRate_def]
  have hsnr : 0 < p_h * g_nh * L_s * L_l / (k_B * T_0 * B_h) :=
    div_pos (mul_pos (mul_pos (mul_pos hp hg) hLs) hLl) (mul_pos (mul_pos hk hT) hB)
  exact mul_pos hB (Real.logb_pos (by norm_num) (by linarith))

/-- U2H relay transmission latency `t_{m,n}^h = \lambda_m^n L_m / r_n^h`. -/
noncomputable def u2hDelay (lam : Fin M → Fin N → ℝ) (L : Fin M → ℝ) (r_h : Fin N → ℝ)
    (m : Fin M) (n : Fin N) : ℝ :=
  lam m n * L m / r_h n

/-- Definitional unfolding of `u2hDelay`. -/
theorem u2hDelay_def (lam : Fin M → Fin N → ℝ) (L : Fin M → ℝ) (r_h : Fin N → ℝ)
    (m : Fin M) (n : Fin N) :
    u2hDelay lam L r_h m n = lam m n * L m / r_h n := by rw [u2hDelay]

/-- Nonnegativity of U2H relay transmission latency `u2hDelay`. -/
theorem u2hDelay_nonneg {lam : Fin M → Fin N → ℝ} {L : Fin M → ℝ} {r_h : Fin N → ℝ}
    (hlam : ∀ m n, 0 ≤ lam m n) (hL : ∀ m, 0 ≤ L m) (hrh : ∀ n, 0 ≤ r_h n)
    (m : Fin M) (n : Fin N) : 0 ≤ u2hDelay lam L r_h m n := by
  rw [u2hDelay_def]
  exact div_nonneg (mul_nonneg (hlam m n) (hL m)) (hrh n)

/-- U2H relay transmission energy consumption `E_{m,n}^h = p_h t_{m,n}^h`. -/
noncomputable def u2hEnergy (p_h : ℝ) (lam : Fin M → Fin N → ℝ) (L : Fin M → ℝ)
    (r_h : Fin N → ℝ) (m : Fin M) (n : Fin N) : ℝ :=
  p_h * u2hDelay lam L r_h m n

/-- Definitional unfolding of `u2hEnergy`. -/
theorem u2hEnergy_def (p_h : ℝ) (lam : Fin M → Fin N → ℝ) (L : Fin M → ℝ)
    (r_h : Fin N → ℝ) (m : Fin M) (n : Fin N) :
    u2hEnergy p_h lam L r_h m n = p_h * u2hDelay lam L r_h m n := by rw [u2hEnergy]

/-- Nonnegativity of U2H relay transmission energy `u2hEnergy`. -/
theorem u2hEnergy_nonneg {p_h : ℝ} (hp : 0 ≤ p_h) {lam : Fin M → Fin N → ℝ} {L : Fin M → ℝ}
    {r_h : Fin N → ℝ} (hlam : ∀ m n, 0 ≤ lam m n) (hL : ∀ m, 0 ≤ L m)
    (hrh : ∀ n, 0 ≤ r_h n) (m : Fin M) (n : Fin N) :
    0 ≤ u2hEnergy p_h lam L r_h m n := by
  rw [u2hEnergy_def]
  exact mul_nonneg hp (u2hDelay_nonneg hlam hL hrh m n)

end Communication

end Papers.arxiv_2506_01972
