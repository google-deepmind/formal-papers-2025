module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mario Pezzella, "A Structure-Preserving
   Rational Integrator for the Replicator Dynamics on the Probability Simplex",
   arXiv:2507.22609, https://arxiv.org/abs/2507.22609, DOI:
   https://doi.org/10.1016/j.cnsns.2025.109425. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_22609.ContinuousModel

/-!
# The Normalized Rational Integrator and Structure Preservation

Construction and structural analysis of the explicit two-stage normalized `[2/2]` Padé rational
integrator for the replicator ODE on the probability simplex:

1. **Weighted Padé sums and scheme definition**:
   uniform `[1 / 15, 15]` denominator bounds on `ODE.massSimplex (Fin N) 1`, the half-stage map
   `Papers.arxiv_2507_22609.rationalHalfStage`, the full two-stage step
   `Papers.arxiv_2507_22609.rationalStep`, the discrete trajectory
   `Papers.arxiv_2507_22609.rationalIterate`, and the equivalent Hadamard matrix-vector
   formulations.
2. **Discrete dynamical consistency (unconditional stepsize invariance)**:
   positive invariance of `ODE.massSimplex (Fin N) 1`, total-mass linear invariance, positive
   invariance of every simplex face `Papers.arxiv_2507_22609.faceSimplex`, strict positivity
   preservation, discrete pairwise ratio update identities, and exact fixed-point preservation of
   both canonical corner equilibria `Papers.arxiv_2507_22609.cornerVec` and general internal
   equilibria `Papers.arxiv_2507_22609.IsInternalEquilibrium`.
3. **One-step increment estimates and uniform `1 + h Λ` step Lipschitz regularity**:
   factoring `rationalStep f h x - x` through a smooth normalization increment without dividing by
   `h`, yielding bounded `O(|h|)` displacement under continuity and uniform `(1 + h * Λ)`-Lipschitz
   stability on `ODE.massSimplex (Fin N) 1` for `h ∈ [0, T]` under `C¹` fitness regularity.

## Main declarations

- `Papers.arxiv_2507_22609.rationalHalfStage`, `Papers.arxiv_2507_22609.rationalStep`,
  `Papers.arxiv_2507_22609.rationalIterate`,
  `Papers.arxiv_2507_22609.rationalHalfIterate`: two-stage normalized rational integrator and
  iterates.
- `Papers.arxiv_2507_22609.mem_massSimplex_rationalIterate`,
  `Papers.arxiv_2507_22609.mem_massSimplex_rationalHalfIterate`,
  `Papers.arxiv_2507_22609.discrete_linear_invariant`,
  `Papers.arxiv_2507_22609.mem_faceSimplex_rationalIterate`: unconditional simplex, mass, and
  face invariance.
- `Papers.arxiv_2507_22609.rationalIterate_cornerVec`,
  `Papers.arxiv_2507_22609.rationalIterate_eq_self_of_isInternalEquilibrium`: exact preservation
  of corner and internal equilibria.
- `Papers.arxiv_2507_22609.rationalStep_sub_self_norm_le`,
  `Papers.arxiv_2507_22609.exists_step_lipschitz_rationalStep`: `O(|h|)` displacement and
  uniform `(1 + h * Λ)`-Lipschitz stability.

## Source correspondence

- Paper: `arXiv:2507.22609v1` (Section 3 and Section 3.1).
- Explicit rational scheme `\label{eq:Rational_Integrator}` and Hadamard form
  `\label{eq:Compact_Rational_Integrator}`: `Papers.arxiv_2507_22609.rationalHalfStage`,
  `Papers.arxiv_2507_22609.rationalStep`,
  `Papers.arxiv_2507_22609.rationalHalfStage_eq_hadamard`,
  `Papers.arxiv_2507_22609.rationalStep_eq_hadamard`.
- Simplex and face invariance Theorem `\label{thm:Preservazione_Simplesso}` and linear invariant
  `\label{eq:discrete_Linear_Invariant}`:
  `Papers.arxiv_2507_22609.mem_massSimplex_rationalIterate`,
  `Papers.arxiv_2507_22609.discrete_linear_invariant`,
  `Papers.arxiv_2507_22609.mem_faceSimplex_rationalIterate`.
- Corner equilibrium preservation Theorem `\label{thm:Corner_equilibria}`:
  `Papers.arxiv_2507_22609.rationalIterate_cornerVec`,
  `Papers.arxiv_2507_22609.rationalIterate_cornerVec_componentwise`.
- Internal equilibrium preservation Theorem `\label{thm:Internal_Equilibria}`:
  `Papers.arxiv_2507_22609.rationalIterate_eq_self_of_isInternalEquilibrium`.

## Formalization Notes

None in the declarations of this module.
-/

@[expose] public section

namespace Papers.arxiv_2507_22609

open Filter Metric Set Topology
open scoped BigOperators ContDiff NNReal RealInnerProductSpace

/-! ## 1. Weighted Padé Sums and Scheme Definitions -/

section SchemeDefinitions

/-- Weighted `[2/2]` Padé sum lower bound when `x` is componentwise nonnegative. -/
theorem sum_mul_pade22_ge_of_nonneg {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, 0 ≤ x i) (z : Fin N → ℝ) :
    (1 : ℝ) / 15 * ∑ j : Fin N, x j ≤ ∑ j : Fin N, x j * pade22 (z j) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_comm ((1 : ℝ) / 15)]
  exact mul_le_mul_of_nonneg_left (pade22_ge_inv_15 (z j)) (hx j)

/-- Weighted `[2/2]` Padé sum upper bound when `x` is componentwise nonnegative. -/
theorem sum_mul_pade22_le_of_nonneg {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, 0 ≤ x i) (z : Fin N → ℝ) :
    ∑ j : Fin N, x j * pade22 (z j) ≤ 15 * ∑ j : Fin N, x j := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [mul_comm (15 : ℝ)]
  exact mul_le_mul_of_nonneg_left (pade22_le_15 (z j)) (hx j)

/-- Strict positivity of the weighted `[2/2]` Padé normalization denominator when `0 ≤ x` and
`0 < ∑ j, x j`. -/
theorem sum_mul_pade22_pos_of_nonneg {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : ∀ i : Fin N, 0 ≤ x i) (hsum : 0 < ∑ j : Fin N, x j) (z : Fin N → ℝ) :
    0 < ∑ j : Fin N, x j * pade22 (z j) :=
  lt_of_lt_of_le (mul_pos (by norm_num) hsum) (sum_mul_pade22_ge_of_nonneg hx z)

/-- Uniform lower bound `1 / 15 ≤ ∑ j, x j * pade22 (z j)` on `ODE.massSimplex (Fin N) 1`. -/
theorem sum_mul_pade22_ge_inv_15 {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.massSimplex (Fin N) 1) (z : Fin N → ℝ) :
    (1 : ℝ) / 15 ≤ ∑ j : Fin N, x j * pade22 (z j) := by
  simpa only [hx.2, mul_one] using sum_mul_pade22_ge_of_nonneg hx.1 z

/-- Uniform upper bound `∑ j, x j * pade22 (z j) ≤ 15` on `ODE.massSimplex (Fin N) 1`. -/
theorem sum_mul_pade22_le_15 {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.massSimplex (Fin N) 1) (z : Fin N → ℝ) :
    ∑ j : Fin N, x j * pade22 (z j) ≤ 15 := by
  simpa only [hx.2, mul_one] using sum_mul_pade22_le_of_nonneg hx.1 z

/-- Strict positivity of the Padé denominator on `ODE.massSimplex (Fin N) 1`. -/
theorem sum_mul_pade22_pos {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.massSimplex (Fin N) 1) (z : Fin N → ℝ) :
    0 < ∑ j : Fin N, x j * pade22 (z j) :=
  lt_of_lt_of_le (by norm_num) (sum_mul_pade22_ge_inv_15 hx z)

/-- Nonvanishing of the Padé denominator on `ODE.massSimplex (Fin N) 1`. -/
theorem sum_mul_pade22_ne_zero {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ ODE.massSimplex (Fin N) 1) (z : Fin N → ℝ) :
    ∑ j : Fin N, x j * pade22 (z j) ≠ 0 :=
  (sum_mul_pade22_pos hx z).ne'

/-- Half-stage predictor map `x ↦ x^{n+1/2}` of `(eq:Rational_Integrator)`. -/
noncomputable def rationalHalfStage {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  simplexNormalize (WithLp.toLp 2 (fun i ↦ x i * pade22 ((h / 2) * replicatorExcess f x i)))

/-- Defining equality for `Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem rationalHalfStage_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rationalHalfStage f h x =
      simplexNormalize (WithLp.toLp 2 (fun i ↦ x i * pade22 ((h / 2) * replicatorExcess f x i))) :=
  rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.rationalHalfStage`. -/
@[simp, grind =]
theorem rationalHalfStage_apply {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    rationalHalfStage f h x i =
      (x i * pade22 ((h / 2) * replicatorExcess f x i)) /
        ∑ j : Fin N, x j * pade22 ((h / 2) * replicatorExcess f x j) := by
  simp [rationalHalfStage_def]

/-- Compact Hadamard reformulation `(eq:Compact_Rational_Integrator)` for
`Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem rationalHalfStage_eq_hadamard {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rationalHalfStage f h x =
      simplexNormalize (WithLp.toLp 2 fun i ↦
        x i * pade22Vec (WithLp.toLp 2 fun k ↦ (h / 2) * (f x k - ⟪f x, x⟫)) i) := by
  ext i
  simp [rationalHalfStage_apply, pade22Vec_apply, replicatorExcess_eq_sub_inner]

/-- Full two-stage step map `x ↦ x^{n+1}` of `(eq:Rational_Integrator)`. -/
noncomputable def rationalStep {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  simplexNormalize (WithLp.toLp 2 (fun i ↦
    x i * pade22 (h * replicatorExcess f (rationalHalfStage f h x) i)))

/-- Defining equality for `Papers.arxiv_2507_22609.rationalStep`. -/
theorem rationalStep_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rationalStep f h x =
      simplexNormalize (WithLp.toLp 2 (fun i ↦
        x i * pade22 (h * replicatorExcess f (rationalHalfStage f h x) i))) := rfl

/-- Coordinatewise formula for `Papers.arxiv_2507_22609.rationalStep`. -/
@[simp, grind =]
theorem rationalStep_apply {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    rationalStep f h x i =
      (x i * pade22 (h * replicatorExcess f (rationalHalfStage f h x) i)) /
        ∑ j : Fin N, x j * pade22 (h * replicatorExcess f (rationalHalfStage f h x) j) := by
  simp [rationalStep_def]

/-- Compact Hadamard reformulation `(eq:Compact_Rational_Integrator)` for
`Papers.arxiv_2507_22609.rationalStep`. -/
theorem rationalStep_eq_hadamard {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) :
    rationalStep f h x =
      simplexNormalize (WithLp.toLp 2 fun i ↦
        let η := rationalHalfStage f h x
        x i * pade22Vec (WithLp.toLp 2 fun k ↦ h * (f η k - ⟪f η, η⟫)) i) := by
  ext i
  simp [rationalStep_apply, pade22Vec_apply, replicatorExcess_eq_sub_inner]

/-- At zero stepsize `h = 0`, `rationalHalfStage f 0` fixes every `x ∈ ODE.massSimplex (Fin N) 1`.
-/
@[simp]
theorem rationalHalfStage_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    rationalHalfStage f 0 x = x := by
  ext i
  simp [rationalHalfStage_apply, hx.2]

/-- At zero stepsize `h = 0`, `rationalStep f 0` fixes every `x ∈ ODE.massSimplex (Fin N) 1`. -/
@[simp]
theorem rationalStep_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    rationalStep f 0 x = x := by
  ext i
  simp [rationalStep_apply, hx.2]

/-- Discrete trajectory `n ↦ x^n` generated by `(eq:Rational_Integrator)` with stepsizes `hSeq`. -/
noncomputable def rationalIterate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) : ℕ → EuclideanSpace ℝ (Fin N)
  | 0 => x₀
  | n + 1 => rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n)

/-- Defining equality for `Papers.arxiv_2507_22609.rationalIterate`. -/
theorem rationalIterate_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    rationalIterate f hSeq x₀ =
      Nat.rec x₀ (fun n acc ↦ rationalStep f (hSeq n) acc) := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => change rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n) = _; rw [ih]

/-- Initial value `rationalIterate f hSeq x₀ 0 = x₀`. -/
@[simp, grind =]
theorem rationalIterate_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    rationalIterate f hSeq x₀ 0 = x₀ := rfl

/-- Step recurrence `x^{n+1} = rationalStep f (hSeq n) x^n`. -/
@[simp, grind =]
theorem rationalIterate_succ {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    rationalIterate f hSeq x₀ (n + 1) = rationalStep f (hSeq n) (rationalIterate f hSeq x₀ n) :=
  rfl

/-- Half-stage sequence `n ↦ x^{n+1/2}` associated with
`Papers.arxiv_2507_22609.rationalIterate`. -/
noncomputable def rationalHalfIterate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) : EuclideanSpace ℝ (Fin N) :=
  rationalHalfStage f (hSeq n) (rationalIterate f hSeq x₀ n)

/-- Defining equality for `Papers.arxiv_2507_22609.rationalHalfIterate`. -/
theorem rationalHalfIterate_def {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin N)) (n : ℕ) :
    rationalHalfIterate f hSeq x₀ n =
      rationalHalfStage f (hSeq n) (rationalIterate f hSeq x₀ n) := rfl

end SchemeDefinitions

/-! ## 2. Discrete Simplex Invariance, Ratios, and Equilibrium Preservation -/

section StructurePreservation

/-- One-step normalization of `rationalHalfStage f h x` into `ODE.massSimplex (Fin N) 1` from
any componentwise nonnegative nonzero-sum vector `x`. -/
theorem mem_massSimplex_rationalHalfStage_of_nonneg {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i : Fin N, 0 ≤ x i) (hsum : 0 < ∑ j : Fin N, x j) :
    rationalHalfStage f h x ∈ ODE.massSimplex (Fin N) 1 := by
  refine simplexNormalize_mem_massSimplex (fun i ↦ mul_nonneg (hx i) (pade22_pos _).le) ?_
  exact (sum_mul_pade22_pos_of_nonneg hx hsum _).ne'

/-- One-step invariance of `ODE.massSimplex (Fin N) 1` under
`Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem mem_massSimplex_rationalHalfStage {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    rationalHalfStage f h x ∈ ODE.massSimplex (Fin N) 1 :=
  mem_massSimplex_rationalHalfStage_of_nonneg f h hx.1 (by simp [hx.2])

/-- One-step normalization of `rationalStep f h x` into `ODE.massSimplex (Fin N) 1` from any
componentwise nonnegative nonzero-sum vector `x`. -/
theorem mem_massSimplex_rationalStep_of_nonneg {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ i : Fin N, 0 ≤ x i) (hsum : 0 < ∑ j : Fin N, x j) :
    rationalStep f h x ∈ ODE.massSimplex (Fin N) 1 := by
  refine simplexNormalize_mem_massSimplex (fun i ↦ mul_nonneg (hx i) (pade22_pos _).le) ?_
  exact (sum_mul_pade22_pos_of_nonneg hx hsum _).ne'

/-- One-step invariance of `ODE.massSimplex (Fin N) 1` under
`Papers.arxiv_2507_22609.rationalStep`. -/
theorem mem_massSimplex_rationalStep {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    rationalStep f h x ∈ ODE.massSimplex (Fin N) 1 :=
  mem_massSimplex_rationalStep_of_nonneg f h hx.1 (by simp [hx.2])

/-- One-step face invariance under `Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem mem_faceSimplex_rationalHalfStage {N : ℕ} {I : Set (Fin N)}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ faceSimplex I) :
    rationalHalfStage f h x ∈ faceSimplex I := by
  refine ⟨mem_massSimplex_rationalHalfStage f h hx.1, fun i hi ↦ ?_⟩
  simp [rationalHalfStage_apply, hx.2 i hi]

/-- One-step face invariance under `Papers.arxiv_2507_22609.rationalStep`. -/
theorem mem_faceSimplex_rationalStep {N : ℕ} {I : Set (Fin N)}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ faceSimplex I) :
    rationalStep f h x ∈ faceSimplex I := by
  refine ⟨mem_massSimplex_rationalStep f h hx.1, fun i hi ↦ ?_⟩
  simp [rationalStep_apply, hx.2 i hi]

/-- Strict positivity preservation under `Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem rationalHalfStage_pos {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ j : Fin N, 0 ≤ x j) (hsum : 0 < ∑ j : Fin N, x j)
    {i : Fin N} (hxi : 0 < x i) : 0 < rationalHalfStage f h x i := by
  refine simplexNormalize_pos (mul_pos hxi (pade22_pos _)) ?_
  exact sum_mul_pade22_pos_of_nonneg hx hsum _

/-- Strict positivity preservation under `Papers.arxiv_2507_22609.rationalStep`. -/
theorem rationalStep_pos {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ j : Fin N, 0 ≤ x j) (hsum : 0 < ∑ j : Fin N, x j)
    {i : Fin N} (hxi : 0 < x i) : 0 < rationalStep f h x i := by
  refine simplexNormalize_pos (mul_pos hxi (pade22_pos _)) ?_
  exact sum_mul_pade22_pos_of_nonneg hx hsum _

/-- Exact zero-coordinate preservation under `Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem rationalHalfStage_eq_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} {i : Fin N} (hxi : x i = 0) :
    rationalHalfStage f h x i = 0 := by
  simp [rationalHalfStage_apply, hxi]

/-- Exact zero-coordinate preservation under `Papers.arxiv_2507_22609.rationalStep`. -/
theorem rationalStep_eq_zero {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} {i : Fin N} (hxi : x i = 0) :
    rationalStep f h x i = 0 := by
  simp [rationalStep_apply, hxi]

/-- Cancellation of the normalization denominator in half-stage pairwise component ratios. -/
theorem rationalHalfStage_div_eq {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ k : Fin N, 0 ≤ x k) (hsum : 0 < ∑ k : Fin N, x k)
    (i j : Fin N) :
    rationalHalfStage f h x i / rationalHalfStage f h x j =
      (x i / x j) *
        (pade22 ((h / 2) * replicatorExcess f x i) /
          pade22 ((h / 2) * replicatorExcess f x j)) := by
  have hden : ∑ k : Fin N, x k * pade22 ((h / 2) * replicatorExcess f x k) ≠ 0 :=
    (sum_mul_pade22_pos_of_nonneg hx hsum _).ne'
  rw [rationalHalfStage_def]
  change simplexNormalize _ i / simplexNormalize _ j = _
  rw [simplexNormalize_div_eq]
  · change (x i * pade22 ((h / 2) * replicatorExcess f x i)) /
        (x j * pade22 ((h / 2) * replicatorExcess f x j)) = _
    rw [mul_div_mul_comm]
  · simpa using hden

/-- Cancellation of the normalization denominator in full-step pairwise component ratios. -/
theorem rationalStep_div_eq {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ)
    {x : EuclideanSpace ℝ (Fin N)} (hx : ∀ k : Fin N, 0 ≤ x k) (hsum : 0 < ∑ k : Fin N, x k)
    (i j : Fin N) :
    rationalStep f h x i / rationalStep f h x j =
      (x i / x j) *
        (pade22 (h * replicatorExcess f (rationalHalfStage f h x) i) /
          pade22 (h * replicatorExcess f (rationalHalfStage f h x) j)) := by
  have hden :
      ∑ k : Fin N, x k * pade22 (h * replicatorExcess f (rationalHalfStage f h x) k) ≠ 0 :=
    (sum_mul_pade22_pos_of_nonneg hx hsum _).ne'
  rw [rationalStep_def]
  change simplexNormalize _ i / simplexNormalize _ j = _
  rw [simplexNormalize_div_eq]
  · change (x i * pade22 (h * replicatorExcess f (rationalHalfStage f h x) i)) /
        (x j * pade22 (h * replicatorExcess f (rationalHalfStage f h x) j)) = _
    rw [mul_div_mul_comm]
  · simpa using hden

/-- **Simplex invariance of the discrete trajectory** (`thm:Preservazione_Simplesso`): for any
initial state `x₀ ∈ ODE.massSimplex (Fin N) 1` and any real stepsize sequence `hSeq`, every
iterate `rationalIterate f hSeq x₀ n` remains in `ODE.massSimplex (Fin N) 1`. -/
theorem mem_massSimplex_rationalIterate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1) (n : ℕ) :
    rationalIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact mem_massSimplex_rationalStep f (hSeq n) ih

/-- **Simplex invariance of the half-stage sequence** (`thm:Preservazione_Simplesso`): every
`rationalHalfIterate f hSeq x₀ n` lies in `ODE.massSimplex (Fin N) 1`. -/
theorem mem_massSimplex_rationalHalfIterate {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1) (n : ℕ) :
    rationalHalfIterate f hSeq x₀ n ∈ ODE.massSimplex (Fin N) 1 :=
  mem_massSimplex_rationalHalfStage f (hSeq n) (mem_massSimplex_rationalIterate f hSeq hx₀ n)

/-- **Discrete linear invariant** (`(eq:discrete_Linear_Invariant)`): for `x₀ ∈ Δ^{N-1}` and any
stepsizes `hSeq`, both full iterates and half-stage iterates satisfy `∑ i, x_i = 1`. -/
theorem discrete_linear_invariant {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1) (n : ℕ) :
    (∑ i : Fin N, rationalIterate f hSeq x₀ n i = 1) ∧
      (∑ i : Fin N, rationalHalfIterate f hSeq x₀ n i = 1) :=
  ⟨(mem_massSimplex_rationalIterate f hSeq hx₀ n).2,
    (mem_massSimplex_rationalHalfIterate f hSeq hx₀ n).2⟩

/-- **Discrete face invariance** (`thm:Preservazione_Simplesso`): if `x₀ ∈ faceSimplex I`, then
`rationalIterate f hSeq x₀ n ∈ faceSimplex I` for all `n`. -/
theorem mem_faceSimplex_rationalIterate {N : ℕ} {I : Set (Fin N)}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ faceSimplex I) (n : ℕ) :
    rationalIterate f hSeq x₀ n ∈ faceSimplex I := by
  induction n with
  | zero => exact hx₀
  | succ n ih => exact mem_faceSimplex_rationalStep f (hSeq n) ih

/-- **Discrete half-stage face invariance** (`thm:Preservazione_Simplesso`): if
`x₀ ∈ faceSimplex I`, then `rationalHalfIterate f hSeq x₀ n ∈ faceSimplex I` for all `n`. -/
theorem mem_faceSimplex_rationalHalfIterate {N : ℕ} {I : Set (Fin N)}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ faceSimplex I) (n : ℕ) :
    rationalHalfIterate f hSeq x₀ n ∈ faceSimplex I :=
  mem_faceSimplex_rationalHalfStage f (hSeq n) (mem_faceSimplex_rationalIterate f hSeq hx₀ n)

/-- Strict coordinate positivity is preserved along `Papers.arxiv_2507_22609.rationalIterate`. -/
theorem rationalIterate_pos {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1)
    {i : Fin N} (hxi : 0 < x₀ i) (n : ℕ) :
    0 < rationalIterate f hSeq x₀ n i := by
  induction n with
  | zero => exact hxi
  | succ n ih =>
    have hn := mem_massSimplex_rationalIterate f hSeq hx₀ n
    exact rationalStep_pos f (hSeq n) hn.1 (by simp [hn.2]) ih

/-- Strict coordinate positivity is preserved along
`Papers.arxiv_2507_22609.rationalHalfIterate`. -/
theorem rationalHalfIterate_pos {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1)
    {i : Fin N} (hxi : 0 < x₀ i) (n : ℕ) :
    0 < rationalHalfIterate f hSeq x₀ n i := by
  have hn := mem_massSimplex_rationalIterate f hSeq hx₀ n
  exact rationalHalfStage_pos f (hSeq n) hn.1 (by simp [hn.2])
    (rationalIterate_pos f hSeq hx₀ hxi n)

/-- Pairwise component ratio identity at step `n + 1` of
`Papers.arxiv_2507_22609.rationalIterate`. -/
theorem rationalIterate_div_eq {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ)
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ ODE.massSimplex (Fin N) 1)
    (n : ℕ) (i j : Fin N) :
    rationalIterate f hSeq x₀ (n + 1) i / rationalIterate f hSeq x₀ (n + 1) j =
      (rationalIterate f hSeq x₀ n i / rationalIterate f hSeq x₀ n j) *
        (pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) i) /
          pade22 (hSeq n * replicatorExcess f (rationalHalfIterate f hSeq x₀ n) j)) := by
  have hn := mem_massSimplex_rationalIterate f hSeq hx₀ n
  exact rationalStep_div_eq f (hSeq n) hn.1 (by simp [hn.2]) i j

/-- One-step corner fixed-point property for `Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem rationalHalfStage_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ) (k : Fin N) :
    rationalHalfStage f h (cornerVec k) = cornerVec k := by
  have hsum :
      ∑ j : Fin N, cornerVec k j * pade22 ((h / 2) * replicatorExcess f (cornerVec k) j) = 1 := by
    calc ∑ j : Fin N, cornerVec k j * pade22 ((h / 2) * replicatorExcess f (cornerVec k) j)
        = ∑ j : Fin N,
            (if j = k then pade22 ((h / 2) * replicatorExcess f (cornerVec k) j) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [cornerVec_apply]
            split_ifs <;> ring
      _ = pade22 ((h / 2) * replicatorExcess f (cornerVec k) k) := by simp
      _ = 1 := by simp [replicatorExcess_cornerVec]
  ext i
  rw [rationalHalfStage_apply, hsum, div_one]
  rcases eq_or_ne i k with rfl | hik
  · simp [replicatorExcess_cornerVec]
  · simp [hik]

/-- One-step corner fixed-point property for `Papers.arxiv_2507_22609.rationalStep`. -/
theorem rationalStep_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (h : ℝ) (k : Fin N) :
    rationalStep f h (cornerVec k) = cornerVec k := by
  have hhalf := rationalHalfStage_cornerVec f h k
  have hsum :
      ∑ j : Fin N, cornerVec k j *
        pade22 (h * replicatorExcess f (rationalHalfStage f h (cornerVec k)) j) = 1 := by
    rw [hhalf]
    calc ∑ j : Fin N, cornerVec k j * pade22 (h * replicatorExcess f (cornerVec k) j)
        = ∑ j : Fin N,
            (if j = k then pade22 (h * replicatorExcess f (cornerVec k) j) else 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [cornerVec_apply]
            split_ifs <;> ring
      _ = pade22 (h * replicatorExcess f (cornerVec k) k) := by simp
      _ = 1 := by simp [replicatorExcess_cornerVec]
  ext i
  rw [rationalStep_apply, hsum, div_one, hhalf]
  rcases eq_or_ne i k with rfl | hik
  · simp [replicatorExcess_cornerVec]
  · simp [hik]

/-- **Corner equilibrium preservation** (`thm:Corner_equilibria`): starting from `cornerVec k`,
every discrete iterate `rationalIterate f hSeq (cornerVec k) n` equals `cornerVec k` for any
stepsize sequence `hSeq`. -/
theorem rationalIterate_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ) (k : Fin N)
    (n : ℕ) : rationalIterate f hSeq (cornerVec k) n = cornerVec k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rationalIterate_succ, ih, rationalStep_cornerVec]

/-- Half-stage corner fixed-point property along `Papers.arxiv_2507_22609.rationalHalfIterate`. -/
theorem rationalHalfIterate_cornerVec {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ) (k : Fin N)
    (n : ℕ) : rationalHalfIterate f hSeq (cornerVec k) n = cornerVec k := by
  rw [rationalHalfIterate_def, rationalIterate_cornerVec, rationalHalfStage_cornerVec]

/-- Componentwise formulation of corner equilibrium preservation (`thm:Corner_equilibria`):
`x_k^n = 1` and `x_l^n = 0` for all `l ≠ k`. -/
theorem rationalIterate_cornerVec_componentwise {N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) (hSeq : ℕ → ℝ) (k : Fin N)
    (n : ℕ) :
    rationalIterate f hSeq (cornerVec k) n k = 1 ∧
      ∀ l : Fin N, l ≠ k → rationalIterate f hSeq (cornerVec k) n l = 0 := by
  rw [rationalIterate_cornerVec]
  exact ⟨cornerVec_apply_self k, fun l hlk ↦ cornerVec_apply_ne hlk⟩

/-- One-step fixed-point preservation of an internal equilibrium by
`Papers.arxiv_2507_22609.rationalHalfStage`. -/
theorem rationalHalfStage_eq_self_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar) (h : ℝ) :
    rationalHalfStage f h xStar = xStar := by
  have hzero : ∀ i : Fin N, replicatorExcess f xStar i = 0 :=
    fun i ↦ replicatorExcess_eq_zero_of_isInternalEquilibrium hx i
  ext i
  simp [rationalHalfStage_apply, hzero, hx.1.2]

/-- One-step fixed-point preservation of an internal equilibrium by
`Papers.arxiv_2507_22609.rationalStep`. -/
theorem rationalStep_eq_self_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar) (h : ℝ) :
    rationalStep f h xStar = xStar := by
  have hhalf := rationalHalfStage_eq_self_of_isInternalEquilibrium hx h
  have hzero : ∀ i : Fin N, replicatorExcess f xStar i = 0 :=
    fun i ↦ replicatorExcess_eq_zero_of_isInternalEquilibrium hx i
  ext i
  simp [rationalStep_apply, hhalf, hzero, hx.1.2]

/-- **Internal equilibrium preservation** (`thm:Internal_Equilibria`): starting from any internal
equilibrium `xStar` satisfying `(eq:inter_equilibria_properties)`, every discrete iterate equals
`xStar` independently of the stepsize sequence `hSeq`. -/
theorem rationalIterate_eq_self_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar)
    (hSeq : ℕ → ℝ) (n : ℕ) :
    rationalIterate f hSeq xStar n = xStar := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rationalIterate_succ, ih, rationalStep_eq_self_of_isInternalEquilibrium hx]

/-- Half-stage preservation of an internal equilibrium along
`Papers.arxiv_2507_22609.rationalHalfIterate`. -/
theorem rationalHalfIterate_eq_self_of_isInternalEquilibrium {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {xStar : EuclideanSpace ℝ (Fin N)} (hx : IsInternalEquilibrium f xStar)
    (hSeq : ℕ → ℝ) (n : ℕ) :
    rationalHalfIterate f hSeq xStar n = xStar := by
  rw [rationalHalfIterate_def, rationalIterate_eq_self_of_isInternalEquilibrium hx,
    rationalHalfStage_eq_self_of_isInternalEquilibrium hx]

end StructurePreservation

/-! ## 3. Smoothness of Excess Fitness, Increment Factorizations, and Uniform Step Lipschitz -/

section RegularityAndStability

/-- Local `ContDiffWithinAt` regularity is preserved by
`Papers.arxiv_2507_22609.replicatorExcess`. -/
theorem contDiffWithinAt_replicatorExcess {N : ℕ} {m : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {s : Set (EuclideanSpace ℝ (Fin N))} {x : EuclideanSpace ℝ (Fin N)}
    (hf : ContDiffWithinAt ℝ m f s x) :
    ContDiffWithinAt ℝ m (replicatorExcess f) s x := by
  have hproj : ∀ i : Fin N,
      ContDiffWithinAt ℝ m (fun y : EuclideanSpace ℝ (Fin N) ↦ y i) s x := fun i ↦ by
    change ContDiffWithinAt ℝ m (EuclideanSpace.proj (𝕜 := ℝ) i) s x
    exact (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffWithinAt
  have hfi : ∀ i : Fin N,
      ContDiffWithinAt ℝ m (fun y : EuclideanSpace ℝ (Fin N) ↦ f y i) s x := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffWithinAt.comp x hf (mapsTo_univ _ _)
  have hmean :
      ContDiffWithinAt ℝ m (fun y : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin N, y j * f y j) s x :=
    ContDiffWithinAt.sum fun j _ ↦ (hproj j).mul (hfi j)
  exact contDiffWithinAt_pi.mpr fun i ↦ (hfi i).sub hmean

/-- Setwise `ContDiffOn` regularity is preserved by `Papers.arxiv_2507_22609.replicatorExcess`. -/
theorem contDiffOn_replicatorExcess {N : ℕ} {m : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {s : Set (EuclideanSpace ℝ (Fin N))} (hf : ContDiffOn ℝ m f s) :
    ContDiffOn ℝ m (replicatorExcess f) s := fun x hx ↦
  contDiffWithinAt_replicatorExcess (hf x hx)

/-- Pointwise `ContDiffAt` regularity is preserved by
`Papers.arxiv_2507_22609.replicatorExcess`. -/
theorem contDiffAt_replicatorExcess {N : ℕ} {m : ℕ∞ω}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : ContDiffAt ℝ m f x) :
    ContDiffAt ℝ m (replicatorExcess f) x := by
  rw [← contDiffWithinAt_univ] at hf ⊢
  exact contDiffWithinAt_replicatorExcess hf

/-- Uniform bound on `|replicatorExcess f ξ i|` across `ODE.massSimplex (Fin N) 1` assuming
continuity of `f` on `ODE.massSimplex (Fin N) 1`. -/
theorem exists_bound_replicatorExcess_on_massSimplex {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f (ODE.massSimplex (Fin N) 1)) :
    ∃ M ≥ 0, ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ∀ i : Fin N, |replicatorExcess f ξ i| ≤ M := by
  have hex_cont : ContinuousOn (replicatorExcess f) (ODE.massSimplex (Fin N) 1) := by
    rw [continuousOn_pi]
    intro i
    have hx_c : ∀ j : Fin N, ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ξ j)
        (ODE.massSimplex (Fin N) 1) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.continuousOn
    have hf_c : ∀ j : Fin N, ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin N) ↦ f ξ j)
        (ODE.massSimplex (Fin N) 1) := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hf
    have hmean : ContinuousOn (fun ξ : EuclideanSpace ℝ (Fin N) ↦ ∑ j : Fin N, ξ j * f ξ j)
        (ODE.massSimplex (Fin N) 1) := by fun_prop
    exact (hf_c i).sub hmean
  obtain ⟨M, hM⟩ := (ODE.isCompact_massSimplex (Fin N) 1).bddAbove_image
    hex_cont.norm
  refine ⟨max M 0, le_max_right _ _, fun ξ hξ i ↦ ?_⟩
  have hnorm : ‖replicatorExcess f ξ‖ ≤ M := hM (mem_image_of_mem _ hξ)
  exact ((norm_le_pi_norm (replicatorExcess f ξ) i).trans hnorm).trans (le_max_left _ _)

private noncomputable def padeNormIncr {N : ℕ} (G : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  let S : ℝ := ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)
  let D : ℝ := ∑ j : Fin N, x j * pade22 (h * G x j)
  WithLp.toLp 2 fun i ↦ (x i * G x i * pade22Slope (h * G x i) - x i * S) / D

private lemma padeNormStep_eq_add_smul {N : ℕ} (G : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    (h : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) :
    simplexNormalize (WithLp.toLp 2 fun i ↦ x i * pade22 (h * G x i)) =
      x + h • padeNormIncr G h x := by
  let S : ℝ := ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)
  let D : ℝ := ∑ j : Fin N, x j * pade22 (h * G x j)
  have hD_pos : 0 < D := sum_mul_pade22_pos hx (fun j ↦ h * G x j)
  have hD_eq : D = 1 + h * S := by
    dsimp [D, S]
    calc ∑ j : Fin N, x j * pade22 (h * G x j)
        = ∑ j : Fin N, x j * (1 + (h * G x j) * pade22Slope (h * G x j)) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← eq_add_of_sub_eq' (pade22_sub_one (h * G x j))]
      _ = ∑ j : Fin N, (x j + h * (x j * G x j * pade22Slope (h * G x j))) := by
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin N, x j + h * ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ = 1 + h * S := by rw [hx.2]
  ext i
  rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, simplexNormalize_apply]
  change (x i * pade22 (h * G x i)) / D =
    x i + h * ((x i * G x i * pade22Slope (h * G x i) - x i * S) / D)
  have hp : pade22 (h * G x i) = 1 + (h * G x i) * pade22Slope (h * G x i) :=
    eq_add_of_sub_eq' (pade22_sub_one (h * G x i))
  field_simp [hD_pos.ne']
  rw [hD_eq, hp]
  ring

private lemma padeNormIncr_coord_bound {N : ℕ} (G : EuclideanSpace ℝ (Fin N) → Fin N → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hG : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ∀ i : Fin N, |G ξ i| ≤ M)
    (h : ℝ) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ ODE.massSimplex (Fin N) 1) (i : Fin N) :
    |padeNormIncr G h x i| ≤ 15 * (4 * M * (1 + (N : ℝ))) := by
  have hx_le : ∀ j : Fin N, |x j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hx.1 j)]
    calc x j ≤ ∑ k : Fin N, x k := Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ j)
      _ = 1 := hx.2
  have ha_le : ∀ j : Fin N, |x j * G x j * pade22Slope (h * G x j)| ≤ 4 * M := fun j ↦ by
    calc |x j * G x j * pade22Slope (h * G x j)|
        = |x j| * |G x j| * |pade22Slope (h * G x j)| := by simp only [abs_mul]
      _ ≤ 1 * M * 4 :=
          mul_le_mul (mul_le_mul (hx_le j) (hG x hx j) (abs_nonneg _) zero_le_one)
            (abs_pade22Slope_le_four _) (abs_nonneg _) (by positivity)
      _ = 4 * M := by ring
  have hS_le : |∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)| ≤ (N : ℝ) * (4 * M) := by
    calc |∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)|
        ≤ ∑ j : Fin N, |x j * G x j * pade22Slope (h * G x j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (4 * M) := Finset.sum_le_sum fun j _ ↦ ha_le j
      _ = (N : ℝ) * (4 * M) := by simp
  have hnum_le :
      |x i * G x i * pade22Slope (h * G x i) -
          x i * ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)| ≤
        4 * M * (1 + (N : ℝ)) := by
    calc |x i * G x i * pade22Slope (h * G x i) -
            x i * ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)|
        ≤ |x i * G x i * pade22Slope (h * G x i)| +
            |x i| * |∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)| := by
            rw [← abs_mul]; exact abs_sub _ _
      _ ≤ 4 * M + 1 * ((N : ℝ) * (4 * M)) :=
          add_le_add (ha_le i) (mul_le_mul (hx_le i) hS_le (abs_nonneg _) zero_le_one)
      _ = 4 * M * (1 + (N : ℝ)) := by ring
  have hD_ge : (1 : ℝ) / 15 ≤ ∑ j : Fin N, x j * pade22 (h * G x j) :=
    sum_mul_pade22_ge_inv_15 hx _
  have hD_pos : 0 < ∑ j : Fin N, x j * pade22 (h * G x j) := lt_of_lt_of_le (by norm_num) hD_ge
  change |(x i * G x i * pade22Slope (h * G x i) -
      x i * ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)) /
      ∑ j : Fin N, x j * pade22 (h * G x j)| ≤ _
  rw [abs_div, abs_of_pos hD_pos, div_le_iff₀ hD_pos]
  calc |x i * G x i * pade22Slope (h * G x i) -
          x i * ∑ j : Fin N, x j * G x j * pade22Slope (h * G x j)|
      ≤ 4 * M * (1 + (N : ℝ)) := hnum_le
    _ = (15 * (4 * M * (1 + (N : ℝ)))) * ((1 : ℝ) / 15) := by ring
    _ ≤ (15 * (4 * M * (1 + (N : ℝ)))) * ∑ j : Fin N, x j * pade22 (h * G x j) :=
        mul_le_mul_of_nonneg_left hD_ge (by positivity)

private lemma norm_le_nat_mul_of_coord_le {N : ℕ} {v : EuclideanSpace ℝ (Fin N)} {B : ℝ}
    (hB : 0 ≤ B) (hv : ∀ i : Fin N, |v i| ≤ B) : ‖v‖ ≤ (N : ℝ) * B := by
  have hN : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
    cases N with
    | zero => norm_num
    | succ n => push_cast; nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg N) hB),
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin N, (v i) ^ 2
      ≤ ∑ _ : Fin N, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (v i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
    _ = (N : ℝ) * B ^ 2 := by simp
    _ ≤ (N : ℝ) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_right hN (sq_nonneg B)
    _ = ((N : ℝ) * B) ^ 2 := by ring

private lemma abs_mul3_sub_le {u₁ u₂ v₁ v₂ w₁ w₂ Mu Mv Mw Lu Lv Lw d : ℝ}
    (hMu : 0 ≤ Mu) (hMv : 0 ≤ Mv) (_hMw : 0 ≤ Mw) (_hd : 0 ≤ d)
    (_hu₁ : |u₁| ≤ Mu) (hu₂ : |u₂| ≤ Mu) (hv₁ : |v₁| ≤ Mv) (hv₂ : |v₂| ≤ Mv)
    (hw₁ : |w₁| ≤ Mw) (_hw₂ : |w₂| ≤ Mw)
    (hdu : |u₁ - u₂| ≤ Lu * d) (hdv : |v₁ - v₂| ≤ Lv * d) (hdw : |w₁ - w₂| ≤ Lw * d) :
    |u₁ * v₁ * w₁ - u₂ * v₂ * w₂| ≤ (Lu * Mv * Mw + Mu * Lv * Mw + Mu * Mv * Lw) * d := by
  have h0du : 0 ≤ Lu * d := (abs_nonneg _).trans hdu
  have h0dv : 0 ≤ Lv * d := (abs_nonneg _).trans hdv
  have hid : u₁ * v₁ * w₁ - u₂ * v₂ * w₂ =
      (u₁ - u₂) * v₁ * w₁ + u₂ * (v₁ - v₂) * w₁ + u₂ * v₂ * (w₁ - w₂) := by ring
  rw [hid]
  calc |(u₁ - u₂) * v₁ * w₁ + u₂ * (v₁ - v₂) * w₁ + u₂ * v₂ * (w₁ - w₂)|
      ≤ |(u₁ - u₂) * v₁ * w₁| + |u₂ * (v₁ - v₂) * w₁| + |u₂ * v₂ * (w₁ - w₂)| :=
          abs_add_three _ _ _
    _ = |u₁ - u₂| * |v₁| * |w₁| + |u₂| * |v₁ - v₂| * |w₁| + |u₂| * |v₂| * |w₁ - w₂| := by
          simp only [abs_mul]
    _ ≤ (Lu * d) * Mv * Mw + Mu * (Lv * d) * Mw + Mu * Mv * (Lw * d) := by
          refine add_le_add (add_le_add ?_ ?_) ?_
          · exact mul_le_mul (mul_le_mul hdu hv₁ (abs_nonneg _) h0du)
              hw₁ (abs_nonneg _) (mul_nonneg h0du hMv)
          · exact mul_le_mul (mul_le_mul hu₂ hdv (abs_nonneg _) hMu)
              hw₁ (abs_nonneg _) (mul_nonneg hMu h0dv)
          · exact mul_le_mul (mul_le_mul hu₂ hv₂ (abs_nonneg _) hMu)
              hdw (abs_nonneg _) (mul_nonneg hMu hMv)
    _ = (Lu * Mv * Mw + Mu * Lv * Mw + Mu * Mv * Lw) * d := by ring

private lemma padeNormStep_uniform_lipschitz {N : ℕ}
    (G : ℝ → EuclideanSpace ℝ (Fin N) → Fin N → ℝ) (T M L : ℝ)
    (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hG_bdd : ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ∀ i : Fin N, |G h ξ i| ≤ M)
    (hG_lip : ∀ h ∈ Icc 0 T, ∀ ξ ∈ ODE.massSimplex (Fin N) 1,
      ∀ η ∈ ODE.massSimplex (Fin N) 1, ∀ i : Fin N, |G h ξ i - G h η i| ≤ L * ‖ξ - η‖) :
    ∃ Λ ≥ 0, ∀ h ∈ Icc 0 T, ∀ x ∈ ODE.massSimplex (Fin N) 1,
      ∀ y ∈ ODE.massSimplex (Fin N) 1,
        ‖simplexNormalize (WithLp.toLp 2 fun i ↦ x i * pade22 (h * G h x i)) -
          simplexNormalize (WithLp.toLp 2 fun i ↦ y i * pade22 (h * G h y i))‖ ≤
          (1 + h * Λ) * ‖x - y‖ := by
  let La : ℝ := M * 4 + L * 4 + M * (4 * (max T 0 * L))
  let Lnum : ℝ := La + 1 * ((N : ℝ) * (4 * M)) + (N : ℝ) * La
  let Mnum : ℝ := 4 * M * (1 + (N : ℝ))
  let LD : ℝ := (N : ℝ) * (15 + 32 * (max T 0 * L))
  let K : ℝ := 225 * (Lnum * 15 + Mnum * LD)
  let Λ : ℝ := (N : ℝ) * K
  refine ⟨Λ, by positivity, fun h hh x hx y hy ↦ ?_⟩
  have hT : 0 ≤ T := hh.1.trans hh.2
  have hh_max : |h| ≤ max T 0 := by rw [abs_of_nonneg hh.1]; exact hh.2.trans (le_max_left _ _)
  have hx_le : ∀ j : Fin N, |x j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hx.1 j)]
    calc x j ≤ ∑ k : Fin N, x k := Finset.single_le_sum (fun k _ ↦ hx.1 k) (Finset.mem_univ j)
      _ = 1 := hx.2
  have hy_le : ∀ j : Fin N, |y j| ≤ 1 := fun j ↦ by
    rw [abs_of_nonneg (hy.1 j)]
    calc y j ≤ ∑ k : Fin N, y k := Finset.single_le_sum (fun k _ ↦ hy.1 k) (Finset.mem_univ j)
      _ = 1 := hy.2
  have hxy_j : ∀ j : Fin N, |x j - y j| ≤ 1 * ‖x - y‖ := fun j ↦ by
    rw [one_mul]; simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j
  have hGxy : ∀ j : Fin N, |G h x j - G h y j| ≤ L * ‖x - y‖ := fun j ↦ hG_lip h hh x hx y hy j
  have hσ_lip : ∀ j : Fin N,
      |pade22Slope (h * G h x j) - pade22Slope (h * G h y j)| ≤
        4 * (max T 0 * L) * ‖x - y‖ := fun j ↦ by
    have h1 := lipschitzWith_pade22Slope.dist_le_mul (h * G h x j) (h * G h y j)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, ← mul_sub, abs_mul, abs_of_nonneg hh.1] at h1
    calc |pade22Slope (h * G h x j) - pade22Slope (h * G h y j)|
        ≤ 4 * (h * |G h x j - G h y j|) := h1
      _ ≤ 4 * (max T 0 * (L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hh.2.trans (le_max_left _ _)) (hGxy j) (abs_nonneg _) (le_max_right _ _))
            (by norm_num)
      _ = 4 * (max T 0 * L) * ‖x - y‖ := by ring
  have ha_lip : ∀ j : Fin N,
      |x j * G h x j * pade22Slope (h * G h x j) -
          y j * G h y j * pade22Slope (h * G h y j)| ≤ La * ‖x - y‖ := fun j ↦ by
    have hres := abs_mul3_sub_le zero_le_one hM (by norm_num : (0 : ℝ) ≤ 4) (norm_nonneg (x - y))
      (hx_le j) (hy_le j) (hG_bdd h hh x hx j) (hG_bdd h hh y hy j)
      (abs_pade22Slope_le_four _) (abs_pade22Slope_le_four _) (hxy_j j) (hGxy j) (hσ_lip j)
    simpa only [La, one_mul] using hres
  have hS_bdd_y : |∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)| ≤ (N : ℝ) * (4 * M) := by
    calc |∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)|
        ≤ ∑ j : Fin N, |y j * G h y j * pade22Slope (h * G h y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin N, |y j| * |G h y j| * |pade22Slope (h * G h y j)| := by
          simp only [abs_mul, le_rfl]
      _ ≤ ∑ _ : Fin N, (1 * M * 4) := Finset.sum_le_sum fun j _ ↦
          mul_le_mul (mul_le_mul (hy_le j) (hG_bdd h hh y hy j) (abs_nonneg _) zero_le_one)
            (abs_pade22Slope_le_four _) (abs_nonneg _) (by positivity)
      _ = (N : ℝ) * (4 * M) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hS_lip :
      |∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
          ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)| ≤ (N : ℝ) * La * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin N, (x j * G h x j * pade22Slope (h * G h x j) -
            y j * G h y j * pade22Slope (h * G h y j))|
        ≤ ∑ j : Fin N, |x j * G h x j * pade22Slope (h * G h x j) -
            y j * G h y j * pade22Slope (h * G h y j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, La * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ ha_lip j
      _ = (N : ℝ) * La * ‖x - y‖ := by simp; ring
  have hnum_y : ∀ i : Fin N,
      |y i * G h y i * pade22Slope (h * G h y i) -
          y i * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)| ≤ Mnum := fun i ↦ by
    have h1 : |y i * G h y i * pade22Slope (h * G h y i)| ≤ 4 * M := by
      calc |y i * G h y i * pade22Slope (h * G h y i)|
          = |y i| * |G h y i| * |pade22Slope (h * G h y i)| := by simp only [abs_mul]
        _ ≤ 1 * M * 4 :=
            mul_le_mul (mul_le_mul (hy_le i) (hG_bdd h hh y hy i) (abs_nonneg _) zero_le_one)
              (abs_pade22Slope_le_four _) (abs_nonneg _) (by positivity)
        _ = 4 * M := by ring
    calc |y i * G h y i * pade22Slope (h * G h y i) -
            y i * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)|
        ≤ |y i * G h y i * pade22Slope (h * G h y i)| +
            |y i| * |∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)| := by
            rw [← abs_mul]; exact abs_sub _ _
      _ ≤ 4 * M + 1 * ((N : ℝ) * (4 * M)) :=
          add_le_add h1 (mul_le_mul (hy_le i) hS_bdd_y (abs_nonneg _) zero_le_one)
      _ = Mnum := by dsimp [Mnum]; ring
  have hnum_lip : ∀ i : Fin N,
      |(x i * G h x i * pade22Slope (h * G h x i) -
            x i * ∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j)) -
          (y i * G h y i * pade22Slope (h * G h y i) -
            y i * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j))| ≤ Lnum * ‖x - y‖ :=
    fun i ↦ by
      have hid :
          (x i * G h x i * pade22Slope (h * G h x i) -
              x i * ∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j)) -
            (y i * G h y i * pade22Slope (h * G h y i) -
              y i * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)) =
            (x i * G h x i * pade22Slope (h * G h x i) -
              y i * G h y i * pade22Slope (h * G h y i)) -
            ((x i - y i) * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j) +
              x i * (∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
                ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j))) := by ring
      rw [hid]
      have hterm2 :
          |(x i - y i) * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)| ≤
            1 * ((N : ℝ) * (4 * M)) * ‖x - y‖ := by
        rw [abs_mul]
        calc |x i - y i| * |∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)|
            ≤ (1 * ‖x - y‖) * ((N : ℝ) * (4 * M)) :=
              mul_le_mul (hxy_j i) hS_bdd_y (abs_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))
          _ = 1 * ((N : ℝ) * (4 * M)) * ‖x - y‖ := by ring
      have hterm3 :
          |x i * (∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
              ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j))| ≤
            1 * ((N : ℝ) * La * ‖x - y‖) := by
        rw [abs_mul]
        exact mul_le_mul (hx_le i) hS_lip (abs_nonneg _) zero_le_one
      have hsum_tri :
          |(x i - y i) * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j) +
              x i * (∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
                ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j))| ≤
            |(x i - y i) * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)| +
              |x i * (∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
                ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j))| :=
        abs_add_le _ _
      calc |(x i * G h x i * pade22Slope (h * G h x i) -
              y i * G h y i * pade22Slope (h * G h y i)) -
            ((x i - y i) * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j) +
              x i * (∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
                ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)))|
          ≤ |x i * G h x i * pade22Slope (h * G h x i) -
              y i * G h y i * pade22Slope (h * G h y i)| +
              |(x i - y i) * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j) +
                x i * (∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j) -
                  ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j))| := abs_sub _ _
        _ ≤ La * ‖x - y‖ +
              (1 * ((N : ℝ) * (4 * M)) * ‖x - y‖ + 1 * ((N : ℝ) * La * ‖x - y‖)) :=
            add_le_add (ha_lip i) (hsum_tri.trans (add_le_add hterm2 hterm3))
        _ = Lnum * ‖x - y‖ := by dsimp [Lnum]; ring
  have hDx_ge : (1 : ℝ) / 15 ≤ ∑ j : Fin N, x j * pade22 (h * G h x j) :=
    sum_mul_pade22_ge_inv_15 hx _
  have hDy_ge : (1 : ℝ) / 15 ≤ ∑ j : Fin N, y j * pade22 (h * G h y j) :=
    sum_mul_pade22_ge_inv_15 hy _
  have hDy_le : ∑ j : Fin N, y j * pade22 (h * G h y j) ≤ 15 := sum_mul_pade22_le_15 hy _
  have hDx_pos : 0 < ∑ j : Fin N, x j * pade22 (h * G h x j) := lt_of_lt_of_le (by norm_num) hDx_ge
  have hDy_pos : 0 < ∑ j : Fin N, y j * pade22 (h * G h y j) := lt_of_lt_of_le (by norm_num) hDy_ge
  have hρ_lip : ∀ j : Fin N,
      |pade22 (h * G h x j) - pade22 (h * G h y j)| ≤ 32 * (max T 0 * L) * ‖x - y‖ := fun j ↦ by
    have h1 := lipschitzWith_pade22.dist_le_mul (h * G h x j) (h * G h y j)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_ofNat, ← mul_sub, abs_mul, abs_of_nonneg hh.1] at h1
    calc |pade22 (h * G h x j) - pade22 (h * G h y j)|
        ≤ 32 * (h * |G h x j - G h y j|) := h1
      _ ≤ 32 * (max T 0 * (L * ‖x - y‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (hh.2.trans (le_max_left _ _)) (hGxy j) (abs_nonneg _) (le_max_right _ _))
            (by norm_num)
      _ = 32 * (max T 0 * L) * ‖x - y‖ := by ring
  have hD_lip :
      |∑ j : Fin N, x j * pade22 (h * G h x j) - ∑ j : Fin N, y j * pade22 (h * G h y j)| ≤
        LD * ‖x - y‖ := by
    rw [← Finset.sum_sub_distrib]
    calc |∑ j : Fin N, (x j * pade22 (h * G h x j) - y j * pade22 (h * G h y j))|
        ≤ ∑ j : Fin N, |x j * pade22 (h * G h x j) - y j * pade22 (h * G h y j)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, (15 + 32 * (max T 0 * L)) * ‖x - y‖ := Finset.sum_le_sum fun j _ ↦ by
            have hid :
                x j * pade22 (h * G h x j) - y j * pade22 (h * G h y j) =
                  (x j - y j) * pade22 (h * G h x j) +
                    y j * (pade22 (h * G h x j) - pade22 (h * G h y j)) := by ring
            rw [hid]
            have hp_le : |pade22 (h * G h x j)| ≤ 15 := by
              rw [abs_of_pos (pade22_pos _)]; exact pade22_le_15 _
            have htri := abs_add_le ((x j - y j) * pade22 (h * G h x j))
              (y j * (pade22 (h * G h x j) - pade22 (h * G h y j)))
            simp only [abs_mul] at htri
            calc |(x j - y j) * pade22 (h * G h x j) +
                    y j * (pade22 (h * G h x j) - pade22 (h * G h y j))|
                ≤ |x j - y j| * |pade22 (h * G h x j)| +
                    |y j| * |pade22 (h * G h x j) - pade22 (h * G h y j)| := htri
              _ ≤ (1 * ‖x - y‖) * 15 + 1 * (32 * (max T 0 * L) * ‖x - y‖) :=
                  add_le_add
                    (mul_le_mul (hxy_j j) hp_le (abs_nonneg _)
                      (mul_nonneg zero_le_one (norm_nonneg _)))
                    (mul_le_mul (hy_le j) (hρ_lip j) (abs_nonneg _) zero_le_one)
              _ = (15 + 32 * (max T 0 * L)) * ‖x - y‖ := by ring
      _ = LD * ‖x - y‖ := by simp [LD]; ring
  have hincr_coord : ∀ i : Fin N,
      |padeNormIncr (G h) h x i - padeNormIncr (G h) h y i| ≤ K * ‖x - y‖ := fun i ↦ by
    dsimp [padeNormIncr]
    let nx := x i * G h x i * pade22Slope (h * G h x i) -
      x i * ∑ j : Fin N, x j * G h x j * pade22Slope (h * G h x j)
    let ny := y i * G h y i * pade22Slope (h * G h y i) -
      y i * ∑ j : Fin N, y j * G h y j * pade22Slope (h * G h y j)
    let dx := ∑ j : Fin N, x j * pade22 (h * G h x j)
    let dy := ∑ j : Fin N, y j * pade22 (h * G h y j)
    change |nx / dx - ny / dy| ≤ K * ‖x - y‖
    have hdx0 : dx ≠ 0 := hDx_pos.ne'
    have hdy0 : dy ≠ 0 := hDy_pos.ne'
    have hsub : nx / dx - ny / dy = ((nx - ny) * dy + ny * (dy - dx)) / (dx * dy) := by
      field_simp [hdx0, hdy0]
      ring
    rw [hsub, abs_div, abs_of_pos (mul_pos hDx_pos hDy_pos), div_le_iff₀ (mul_pos hDx_pos hDy_pos)]
    have hnum_bd : |(nx - ny) * dy + ny * (dy - dx)| ≤ (Lnum * 15 + Mnum * LD) * ‖x - y‖ := by
      have hdy_abs : |dy| ≤ 15 := by rw [abs_of_pos hDy_pos]; exact hDy_le
      have hdxdy : |dy - dx| ≤ LD * ‖x - y‖ := by rw [abs_sub_comm]; exact hD_lip
      have htri := abs_add_le ((nx - ny) * dy) (ny * (dy - dx))
      simp only [abs_mul] at htri
      calc |(nx - ny) * dy + ny * (dy - dx)|
          ≤ |nx - ny| * |dy| + |ny| * |dy - dx| := htri
        _ ≤ (Lnum * ‖x - y‖) * 15 + Mnum * (LD * ‖x - y‖) :=
            add_le_add
              (mul_le_mul (hnum_lip i) hdy_abs (abs_nonneg _)
                (mul_nonneg (by positivity) (norm_nonneg _)))
              (mul_le_mul (hnum_y i) hdxdy (abs_nonneg _) (by positivity))
        _ = (Lnum * 15 + Mnum * LD) * ‖x - y‖ := by ring
    have hden_ge : (1 : ℝ) / 225 ≤ dx * dy := by
      have hmul : (1 / 15 : ℝ) * (1 / 15) ≤ dx * dy :=
        mul_le_mul hDx_ge hDy_ge (by norm_num) hDx_pos.le
      linarith
    calc |(nx - ny) * dy + ny * (dy - dx)|
        ≤ (Lnum * 15 + Mnum * LD) * ‖x - y‖ := hnum_bd
      _ = (K * ‖x - y‖) * ((1 : ℝ) / 225) := by dsimp [K]; ring
      _ ≤ (K * ‖x - y‖) * (dx * dy) := mul_le_mul_of_nonneg_left hden_ge (by positivity)
  have hincr_norm : ‖padeNormIncr (G h) h x - padeNormIncr (G h) h y‖ ≤ Λ * ‖x - y‖ := by
    have hbd := norm_le_nat_mul_of_coord_le (B := K * ‖x - y‖)
      (mul_nonneg (by positivity) (norm_nonneg (x - y))) fun i ↦ by
        rw [PiLp.sub_apply]
        exact hincr_coord i
    simpa only [Λ, mul_assoc] using hbd
  rw [padeNormStep_eq_add_smul (G h) h hx, padeNormStep_eq_add_smul (G h) h hy]
  calc ‖x + h • padeNormIncr (G h) h x - (y + h • padeNormIncr (G h) h y)‖
      = ‖(x - y) + h • (padeNormIncr (G h) h x - padeNormIncr (G h) h y)‖ := by
          congr 1; simp only [smul_sub]; abel
    _ ≤ ‖x - y‖ + ‖h • (padeNormIncr (G h) h x - padeNormIncr (G h) h y)‖ := norm_add_le _ _
    _ = ‖x - y‖ + h * ‖padeNormIncr (G h) h x - padeNormIncr (G h) h y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hh.1]
    _ ≤ ‖x - y‖ + h * (Λ * ‖x - y‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hincr_norm hh.1)
    _ = (1 + h * Λ) * ‖x - y‖ := by ring

/-- Uniform `O(|h|)` displacement bound `‖rationalHalfStage f h x - x‖ ≤ C * |h|` on
`ODE.massSimplex (Fin N) 1` when `f` is continuous on `ODE.massSimplex (Fin N) 1`. -/
theorem rationalHalfStage_sub_self_norm_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f (ODE.massSimplex (Fin N) 1)) :
    ∃ C ≥ 0, ∀ h : ℝ, ∀ x ∈ ODE.massSimplex (Fin N) 1,
      ‖rationalHalfStage f h x - x‖ ≤ C * |h| := by
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf
  refine ⟨(N : ℝ) * (15 * (4 * (M / 2) * (1 + (N : ℝ)))), by positivity, fun h x hx ↦ ?_⟩
  have hhalf_eq :
      rationalHalfStage f h x =
        simplexNormalize
          (WithLp.toLp 2 fun i ↦ x i * pade22 (h * ((1 / 2 : ℝ) * replicatorExcess f x i))) := by
    ext i
    simp [rationalHalfStage_apply, div_eq_mul_inv]
    ring_nf
  rw [hhalf_eq, padeNormStep_eq_add_smul (fun ξ i ↦ (1 / 2 : ℝ) * replicatorExcess f ξ i) h hx,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |h|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
  refine norm_le_nat_mul_of_coord_le (by positivity) fun i ↦ ?_
  refine padeNormIncr_coord_bound (fun ξ i ↦ (1 / 2 : ℝ) * replicatorExcess f ξ i)
    (by positivity) (fun ξ hξ j ↦ ?_) h hx i
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc (1 / 2 : ℝ) * |replicatorExcess f ξ j|
      ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_left (hG ξ hξ j) (by norm_num)
    _ = M / 2 := by ring

/-- Uniform `O(|h|)` displacement bound `‖rationalStep f h x - x‖ ≤ C * |h|` on
`ODE.massSimplex (Fin N) 1` when `f` is continuous on `ODE.massSimplex (Fin N) 1`. -/
theorem rationalStep_sub_self_norm_le {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ContinuousOn f (ODE.massSimplex (Fin N) 1)) :
    ∃ C ≥ 0, ∀ h : ℝ, ∀ x ∈ ODE.massSimplex (Fin N) 1,
      ‖rationalStep f h x - x‖ ≤ C * |h| := by
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf
  refine ⟨(N : ℝ) * (15 * (4 * M * (1 + (N : ℝ)))), by positivity, fun h x hx ↦ ?_⟩
  rw [rationalStep_def,
    padeNormStep_eq_add_smul (fun ξ i ↦ replicatorExcess f (rationalHalfStage f h ξ) i) h hx,
    add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_comm |h|]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg h)
  refine norm_le_nat_mul_of_coord_le (by positivity) fun i ↦ ?_
  exact padeNormIncr_coord_bound (fun ξ i ↦ replicatorExcess f (rationalHalfStage f h ξ) i) hM
    (fun ξ hξ j ↦ hG _ (mem_massSimplex_rationalHalfStage f h hξ) j) h hx i

/-- Uniform `(1 + h * Λ)`-Lipschitz regularity of `Papers.arxiv_2507_22609.rationalHalfStage` on
`ODE.massSimplex (Fin N) 1` for `h ∈ [0, T]` under `C¹` fitness regularity. -/
theorem exists_step_lipschitz_rationalHalfStage {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ Λ ≥ 0, ∀ h ∈ Icc 0 T, ∀ x ∈ ODE.massSimplex (Fin N) 1,
      ∀ y ∈ ODE.massSimplex (Fin N) 1,
        ‖rationalHalfStage f h x - rationalHalfStage f h y‖ ≤ (1 + h * Λ) * ‖x - y‖ := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    (fun ξ hξ ↦ contDiffAt_replicatorExcess (hf ξ hξ))
  obtain ⟨Λ, hΛ, hstep⟩ := padeNormStep_uniform_lipschitz
    (fun _ ξ i ↦ (1 / 2 : ℝ) * replicatorExcess f ξ i) T (M / 2) ((L : ℝ) / 2)
    (by positivity) (by positivity)
    (fun _ _ ξ hξ i ↦ by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      calc (1 / 2 : ℝ) * |replicatorExcess f ξ i|
          ≤ (1 / 2 : ℝ) * M := mul_le_mul_of_nonneg_left (hG ξ hξ i) (by norm_num)
        _ = M / 2 := by ring)
    (fun _ _ ξ hξ η hη i ↦ by
      rw [← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hdist := hL.dist_le_mul ξ hξ η hη
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hi : |replicatorExcess f ξ i - replicatorExcess f η i| ≤ (L : ℝ) * ‖ξ - η‖ :=
        (norm_le_pi_norm (replicatorExcess f ξ - replicatorExcess f η) i).trans hdist
      calc (1 / 2 : ℝ) * |replicatorExcess f ξ i - replicatorExcess f η i|
          ≤ (1 / 2 : ℝ) * ((L : ℝ) * ‖ξ - η‖) := mul_le_mul_of_nonneg_left hi (by norm_num)
        _ = (L : ℝ) / 2 * ‖ξ - η‖ := by ring)
  refine ⟨Λ, hΛ, fun h hh x hx y hy ↦ ?_⟩
  have h1 := hstep h hh x hx y hy
  have heq : ∀ z : EuclideanSpace ℝ (Fin N),
      rationalHalfStage f h z =
        simplexNormalize
          (WithLp.toLp 2 fun i ↦ z i * pade22 (h * ((1 / 2 : ℝ) * replicatorExcess f z i))) :=
    fun z ↦ by
      ext i
      simp [rationalHalfStage_apply, div_eq_mul_inv]
      ring_nf
  rwa [heq x, heq y]

/-- Uniform `(1 + h * Λ)`-Lipschitz regularity of the two-stage rational integrator
`Papers.arxiv_2507_22609.rationalStep` on `ODE.massSimplex (Fin N) 1` for `h ∈ [0, T]` under `C¹`
fitness regularity. -/
theorem exists_step_lipschitz_rationalStep {N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf : ∀ ξ ∈ ODE.massSimplex (Fin N) 1, ContDiffAt ℝ 1 f ξ) (T : ℝ) :
    ∃ Λ ≥ 0, ∀ h ∈ Icc 0 T, ∀ x ∈ ODE.massSimplex (Fin N) 1,
      ∀ y ∈ ODE.massSimplex (Fin N) 1,
        ‖rationalStep f h x - rationalStep f h y‖ ≤ (1 + h * Λ) * ‖x - y‖ := by
  have hf_cont : ContinuousOn f (ODE.massSimplex (Fin N) 1) := fun ξ hξ ↦
    (hf ξ hξ).continuousAt.continuousWithinAt
  obtain ⟨M, hM, hG⟩ := exists_bound_replicatorExcess_on_massSimplex hf_cont
  obtain ⟨L, hL⟩ := exists_lipschitzOnWith_of_contDiffAt_massSimplex
    (fun ξ hξ ↦ contDiffAt_replicatorExcess (hf ξ hξ))
  obtain ⟨Λ₁, hΛ₁, hhalf_lip⟩ := exists_step_lipschitz_rationalHalfStage hf T
  let L₂ : ℝ := (L : ℝ) * (1 + max T 0 * Λ₁)
  obtain ⟨Λ, hΛ, hstep⟩ := padeNormStep_uniform_lipschitz
    (fun h ξ i ↦ replicatorExcess f (rationalHalfStage f h ξ) i) T M L₂
    hM (by positivity)
    (fun h _ ξ hξ i ↦ hG _ (mem_massSimplex_rationalHalfStage f h hξ) i)
    (fun h hh ξ hξ η hη i ↦ by
      have hdist := hL.dist_le_mul (rationalHalfStage f h ξ)
        (mem_massSimplex_rationalHalfStage f h hξ) (rationalHalfStage f h η)
        (mem_massSimplex_rationalHalfStage f h hη)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      have hi : |replicatorExcess f (rationalHalfStage f h ξ) i -
          replicatorExcess f (rationalHalfStage f h η) i| ≤
          (L : ℝ) * ‖rationalHalfStage f h ξ - rationalHalfStage f h η‖ :=
        (norm_le_pi_norm
          (replicatorExcess f (rationalHalfStage f h ξ) -
            replicatorExcess f (rationalHalfStage f h η)) i).trans hdist
      have hh2 := hhalf_lip h hh ξ hξ η hη
      have h1L : 1 + h * Λ₁ ≤ 1 + max T 0 * Λ₁ := by
        gcongr
        exact hh.2.trans (le_max_left _ _)
      calc |replicatorExcess f (rationalHalfStage f h ξ) i -
            replicatorExcess f (rationalHalfStage f h η) i|
          ≤ (L : ℝ) * ((1 + h * Λ₁) * ‖ξ - η‖) :=
              hi.trans (mul_le_mul_of_nonneg_left hh2 (NNReal.coe_nonneg L))
        _ ≤ (L : ℝ) * ((1 + max T 0 * Λ₁) * ‖ξ - η‖) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1L (norm_nonneg _)) (NNReal.coe_nonneg L)
        _ = L₂ * ‖ξ - η‖ := by dsimp [L₂]; ring)
  exact ⟨Λ, hΛ, fun h hh x hx y hy ↦ by simpa only [rationalStep_def] using hstep h hh x hx y hy⟩

end RegularityAndStability

end Papers.arxiv_2507_22609
