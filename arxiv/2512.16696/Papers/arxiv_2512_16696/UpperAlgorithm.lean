module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2512_16696.UpperHitting

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Iterative Policy-Improvement Algorithm for Upper Hitting Probabilities

This module formalizes the iterative algorithm with row-wise tiebreaking for computing upper
hitting probabilities of imprecise Markov chains on finite state spaces, its `nonReachSet`
invariance and monotone convergence to `upperHitProb`, the three-state simplex example showing the
necessity of row-wise tiebreaking, a three-state relative-interior initialization counterexample
showing why extreme-point iterates require compatible initialization when tiebreaking is active,
the strict-vector-increase vs. finite-stabilization dichotomy, an infinite-extreme-point parabolic
credal counterexample to literal coordinatewise strict monotonicity, and finite-step stabilization
bounded by the number of extreme points of `𝒯`.

## Main declarations

- `Papers.«arxiv-2512.16696».IsUpperAlgoSeq`,
  `Papers.«arxiv-2512.16696».IsUpperExtremeAlgoSeq`: specification of the iterative upper hitting
  probability algorithm with row-wise tiebreaking (and extreme-point iterates
  `T (n + 1) ∈ 𝒯.extremePoints ℝ`).
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_isUpperAlgoSeq`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq_of_credal`: existence
  of valid algorithm trajectories from general and extreme-point initial matrices.
- `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.nonReachSet_subset_succ`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.nonReachSet_eq_nonUpperReach`: step-by-step
  `nonReachSet` inclusion and invariance `nonReachSet (T n) A = nonUpperReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.monotone`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.tendsto_upperHitProb`,
  `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.isLeast_limit`: monotonicity and convergence of `(p n)`
  to the least nonnegative Bellman solution `upperHitProb 𝒯 A`.
- `Papers.«arxiv-2512.16696».tiebreakCounterexampleCredal`,
  `Papers.«arxiv-2512.16696».tiebreakMat1`, `Papers.«arxiv-2512.16696».tiebreakMat2`,
  `Papers.«arxiv-2512.16696».not_hitProb_tiebreakMat1_le_tiebreakMat2`: three-state credal example
  demonstrating failure of monotonicity without tiebreaking.
- `Papers.«arxiv-2512.16696».interiorInitMatrix`, `Papers.«arxiv-2512.16696».interiorInitCredal`,
  `Papers.«arxiv-2512.16696».exists_credal_interior_no_extremePoint_tiebreak`: three-state credal
  Markov set with a relative-interior starting matrix `T₀` for which no extreme point `T₁`
  simultaneously attains `upperTransOp` and satisfies row-wise tiebreaking.
- `Papers.«arxiv-2512.16696».IsUpperAlgoSeq.strictMono_or_eventually_eq`,
  `Papers.«arxiv-2512.16696».parabolaMatrix`, `Papers.«arxiv-2512.16696».infParabolaCredal`,
  `Papers.«arxiv-2512.16696».exists_isUpperExtremeAlgoSeq_not_coordStrictMono_and_not_eventually_eq`
  — strict vector monotonicity vs. finite stabilization, together with an infinite-extreme-point
  credal witness refuting literal coordinatewise strict increase.
- `Papers.«arxiv-2512.16696».IsUpperExtremeAlgoSeq.exists_lt_ncard_extremePoints_eq`: stabilization
  in strictly fewer than `(𝒯.extremePoints ℝ).ncard` steps when `𝒯` has finitely many extreme
  points.

## Source correspondence

- `main.tex`:
  - `\label{mainupprop}` (Section 4.2, lines 1290–1298, 1345–1400): `IsUpperAlgoSeq`,
    `IsUpperExtremeAlgoSeq`, `IsCredalMarkovSet.exists_isUpperAlgoSeq`,
    `IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq`,
    `IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq_of_credal`,
    `IsUpperAlgoSeq.monotone`, `IsUpperAlgoSeq.tendsto_upperHitProb`,
    `IsUpperAlgoSeq.isLeast_limit`.
  - `\label{inclu_lemma}` (Section 4.2, lines 1300–1344):
    `IsUpperAlgoSeq.nonReachSet_subset_succ`, `IsUpperAlgoSeq.nonReachSet_eq_nonUpperReach`.
  - `\label{eq:condupperprob}` and Section 4.2.1 example (lines 1401–1436):
    `tiebreakCounterexampleCredal`, `isCredalMarkovSet_tiebreakCounterexampleCredal`,
    `tiebreakMat1`, `tiebreakMat2`, `tiebreakMat1_mem_extremePoints`, `nonReachSet_tiebreakMat1`,
    `hitProb_tiebreakMat1`, `tiebreakMat2_mem_extremePoints`,
    `tiebreakMat2_mulVec_hitProb_eq_upperTransOp`, `hitProb_tiebreakMat2`,
    `not_hitProb_tiebreakMat1_le_tiebreakMat2`.
  - `\label{cor:431}` (Section 5.3, lines 1477–1485):
    `IsUpperAlgoSeq.strictMono_or_eventually_eq`,
    `IsUpperExtremeAlgoSeq.strictMono_or_eventually_eq`.
  - `\label{cor:432}` (Section 5.3, lines 1488–1495):
    `IsUpperExtremeAlgoSeq.exists_lt_ncard_extremePoints_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open Filter Set
open scoped Matrix Topology Papers.arxiv_2512_16696

/-! ### 1. Upper algorithm predicates, existence, `nonReachSet` invariance, and convergence (§4.2)
-/

section UpperAlgoDefs

variable {X : Type*} [Fintype X]

/-- Specification of an upper hitting-probability policy-improvement sequence `(T, p)` with
row-wise tiebreaking on `(𝒯, A)`: `T 0 ∈ 𝒯` has `nonReachSet (T 0) A = nonUpperReach 𝒯 A`, each
`p n` is the least nonnegative solution of `q = 𝟙_A + 𝟙_{Aᶜ} · (T n *ᵥ q)`, and each `T (n + 1) ∈ 𝒯`
attains `upperTransOp 𝒯 (p n)` while keeping every row `T n x` that already attains
`upperTransOp 𝒯 (p n) x`. -/
def IsUpperAlgoSeq (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ) : Prop :=
  T 0 ∈ 𝒯 ∧
    nonReachSet (T 0) A = nonUpperReach 𝒯 A ∧
    (∀ n : ℕ,
      IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)} (p n)) ∧
    (∀ n : ℕ, T (n + 1) ∈ 𝒯) ∧
    (∀ n : ℕ, T (n + 1) *ᵥ p n = upperTransOp 𝒯 (p n)) ∧
    ∀ (n : ℕ) (x : X), (T n *ᵥ p n) x = upperTransOp 𝒯 (p n) x → T (n + 1) x = T n x

theorem isUpperAlgoSeq_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ) :
    IsUpperAlgoSeq 𝒯 A T p ↔
      T 0 ∈ 𝒯 ∧ nonReachSet (T 0) A = nonUpperReach 𝒯 A ∧
        (∀ n : ℕ,
          IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)} (p n)) ∧
        (∀ n : ℕ, T (n + 1) ∈ 𝒯) ∧ (∀ n : ℕ, T (n + 1) *ᵥ p n = upperTransOp 𝒯 (p n)) ∧
        ∀ (n : ℕ) (x : X), (T n *ᵥ p n) x = upperTransOp 𝒯 (p n) x → T (n + 1) x = T n x :=
  Iff.rfl

@[simp, grind =] theorem isUpperAlgoSeq_iff {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} :
    IsUpperAlgoSeq 𝒯 A T p ↔
      T 0 ∈ 𝒯 ∧ nonReachSet (T 0) A = nonUpperReach 𝒯 A ∧
        (∀ n : ℕ,
          IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)} (p n)) ∧
        (∀ n : ℕ, T (n + 1) ∈ 𝒯) ∧ (∀ n : ℕ, T (n + 1) *ᵥ p n = upperTransOp 𝒯 (p n)) ∧
        ∀ (n : ℕ) (x : X), (T n *ᵥ p n) x = upperTransOp 𝒯 (p n) x → T (n + 1) x = T n x :=
  Iff.rfl

/-- Refinement of `IsUpperAlgoSeq` requiring every subsequent transition matrix `T (n + 1)` to be
an extreme point of `𝒯`. -/
def IsUpperExtremeAlgoSeq (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ) : Prop :=
  IsUpperAlgoSeq 𝒯 A T p ∧ ∀ n : ℕ, T (n + 1) ∈ 𝒯.extremePoints ℝ

theorem isUpperExtremeAlgoSeq_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ) :
    IsUpperExtremeAlgoSeq 𝒯 A T p ↔
      IsUpperAlgoSeq 𝒯 A T p ∧ ∀ n : ℕ, T (n + 1) ∈ 𝒯.extremePoints ℝ := Iff.rfl

@[simp, grind =] theorem isUpperExtremeAlgoSeq_iff {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} :
    IsUpperExtremeAlgoSeq 𝒯 A T p ↔
      IsUpperAlgoSeq 𝒯 A T p ∧ ∀ n : ℕ, T (n + 1) ∈ 𝒯.extremePoints ℝ := Iff.rfl

/-- Every matrix `T n` in an `IsUpperAlgoSeq` belongs to `𝒯`. -/
theorem IsUpperAlgoSeq.mem_credal {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsUpperAlgoSeq 𝒯 A T p) (n : ℕ) :
    T n ∈ 𝒯 := by rcases n with _ | m; exacts [hseq.1, hseq.2.2.2.1 m]

end UpperAlgoDefs

section UpperAlgorithmTheory

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- When `𝒯 ⊆ Matrix.rowStochastic ℝ X`, the `n`-th iterate `p n` of an `IsUpperAlgoSeq` equals
`hitProb (T n) A`. -/
theorem IsUpperAlgoSeq.apply_eq_hitProb {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) (n : ℕ) :
    p n = hitProb (T n) A :=
  (hseq.2.2.1 n).unique (isLeast_hitProb (h𝒯 (hseq.mem_credal n)) A)

/-- When `𝒯 ⊆ Matrix.rowStochastic ℝ X`, the `n`-th iterate `p n` of an `IsUpperExtremeAlgoSeq`
equals `hitProb (T n) A`. -/
theorem IsUpperExtremeAlgoSeq.apply_eq_hitProb {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperExtremeAlgoSeq 𝒯 A T p) (n : ℕ) :
    p n = hitProb (T n) A :=
  hseq.1.apply_eq_hitProb h𝒯 n

/-- From any starting matrix `T₀ ∈ 𝒯` with `nonReachSet T₀ A = nonUpperReach 𝒯 A` in a credal
Markov set `𝒯`, there exists a valid trajectory `(T, p)` of `IsUpperAlgoSeq` starting at `T 0 = T₀`.
-/
theorem IsCredalMarkovSet.exists_isUpperAlgoSeq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ 𝒯)
    (hC₀ : nonReachSet T₀ A = nonUpperReach 𝒯 A) :
    ∃ (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ), T 0 = T₀ ∧ IsUpperAlgoSeq 𝒯 A T p := by
  let next (M : {M : Matrix X X ℝ // M ∈ 𝒯}) : {M : Matrix X X ℝ // M ∈ 𝒯} :=
    ⟨(h𝒯.exists_tiebreak_mulVec_eq_upperTransOp M.2 (hitProb M.1 A)).choose,
      (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp M.2 (hitProb M.1 A)).choose_spec.1⟩
  let Mseq : ℕ → {M : Matrix X X ℝ // M ∈ 𝒯} := Nat.rec ⟨T₀, hT₀⟩ fun _ M ↦ next M
  let T : ℕ → Matrix X X ℝ := fun n ↦ (Mseq n).1
  refine ⟨T, fun n ↦ hitProb (T n) A, rfl, hT₀, hC₀,
    fun n ↦ isLeast_hitProb (h𝒯.subset_rowStochastic (Mseq n).2) A,
    fun n ↦ (Mseq (n + 1)).2,
    fun n ↦ (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp
      (Mseq n).2 (hitProb (Mseq n).1 A)).choose_spec.2.1,
    fun n x hx ↦ (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp
      (Mseq n).2 (hitProb (Mseq n).1 A)).choose_spec.2.2.1 x hx⟩

/-- From any extreme starting matrix `T₀ ∈ 𝒯.extremePoints ℝ` with
`nonReachSet T₀ A = nonUpperReach 𝒯 A` in a credal Markov set `𝒯`, there exists a valid trajectory
`(T, p)` of `IsUpperExtremeAlgoSeq` starting at `T 0 = T₀`. -/
theorem IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ 𝒯.extremePoints ℝ)
    (hC₀ : nonReachSet T₀ A = nonUpperReach 𝒯 A) :
    ∃ (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ), T 0 = T₀ ∧ IsUpperExtremeAlgoSeq 𝒯 A T p := by
  let next (M : {M : Matrix X X ℝ // M ∈ 𝒯.extremePoints ℝ}) :
      {M : Matrix X X ℝ // M ∈ 𝒯.extremePoints ℝ} :=
    have hM : M.1 ∈ 𝒯 := extremePoints_subset M.2
    ⟨(h𝒯.exists_tiebreak_mulVec_eq_upperTransOp hM (hitProb M.1 A)).choose,
      (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp hM (hitProb M.1 A)).choose_spec.2.2.2.2 M.2⟩
  let Mseq : ℕ → {M : Matrix X X ℝ // M ∈ 𝒯.extremePoints ℝ} := Nat.rec ⟨T₀, hT₀⟩ fun _ M ↦ next M
  let T : ℕ → Matrix X X ℝ := fun n ↦ (Mseq n).1
  have hT_ext : ∀ n : ℕ, T n ∈ 𝒯.extremePoints ℝ := fun n ↦ (Mseq n).2
  refine ⟨T, fun n ↦ hitProb (T n) A, rfl, ⟨⟨extremePoints_subset hT₀, hC₀,
    fun n ↦ isLeast_hitProb (h𝒯.subset_rowStochastic (extremePoints_subset (hT_ext n))) A,
    fun n ↦ extremePoints_subset (hT_ext (n + 1)),
    fun n ↦ (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp
      (extremePoints_subset (Mseq n).2) (hitProb (Mseq n).1 A)).choose_spec.2.1,
    fun n x hx ↦ (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp
      (extremePoints_subset (Mseq n).2) (hitProb (Mseq n).1 A)).choose_spec.2.2.1 x hx⟩,
    fun n ↦ hT_ext (n + 1)⟩⟩

/-- On every credal Markov set `𝒯` and target `A`, there exists an `IsUpperExtremeAlgoSeq`
initialized at an extreme point `T 0 ∈ 𝒯.extremePoints ℝ`. -/
theorem IsCredalMarkovSet.exists_isUpperExtremeAlgoSeq_of_credal {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    ∃ (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ),
      T 0 ∈ 𝒯.extremePoints ℝ ∧ IsUpperExtremeAlgoSeq 𝒯 A T p := by
  obtain ⟨T₀, hT₀_ext, hC₀⟩ := h𝒯.exists_mem_extremePoints_nonReachSet_eq_nonUpperReach A
  obtain ⟨T, p, hT0, hseq⟩ := h𝒯.exists_isUpperExtremeAlgoSeq hT₀_ext hC₀
  exact ⟨T, p, hT0 ▸ hT₀_ext, hseq⟩

/-- Along any `IsUpperAlgoSeq` on a set of row-stochastic matrices `𝒯`, the non-reaching sets are
nonincreasing: `nonReachSet (T (n + 1)) A ⊆ nonReachSet (T n) A`. -/
theorem IsUpperAlgoSeq.nonReachSet_subset_succ {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) (n : ℕ) :
    nonReachSet (T (n + 1)) A ⊆ nonReachSet (T n) A := by
  have hp_eq := hseq.apply_eq_hitProb h𝒯 n
  have hsucc_eq := hseq.2.2.2.2.1 n
  refine nonReachSet_subset_of_mulVec_hitProb_le_and_tiebreak
    (h𝒯 (hseq.mem_credal n)) (h𝒯 (hseq.mem_credal (n + 1))) ?_ (fun x hx ↦ ?_)
  · rw [← hp_eq, hsucc_eq]; exact mulVec_le_upperTransOp h𝒯 (hseq.mem_credal n) (p n)
  · rw [← hp_eq, hsucc_eq] at hx; exact hseq.2.2.2.2.2 n x hx

/-- Along any `IsUpperAlgoSeq` on a set of row-stochastic matrices `𝒯`, every iterate satisfies
`nonReachSet (T n) A = nonUpperReach 𝒯 A`. -/
theorem IsUpperAlgoSeq.nonReachSet_eq_nonUpperReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) (n : ℕ) :
    nonReachSet (T n) A = nonUpperReach 𝒯 A := by
  induction n with
  | zero => exact hseq.2.1
  | succ n ih =>
    exact Subset.antisymm ((hseq.nonReachSet_subset_succ h𝒯 n).trans ih.subset)
      (nonUpperReach_subset_nonReachSet h𝒯 (hseq.mem_credal (n + 1)) A)

/-- Monotonicity: for any `IsUpperAlgoSeq` on a set of row-stochastic matrices `𝒯`, `(p n)` is
nondecreasing (`Monotone p`). -/
theorem IsUpperAlgoSeq.monotone {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) :
    Monotone p := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  rw [hseq.apply_eq_hitProb h𝒯 n, hseq.apply_eq_hitProb h𝒯 (n + 1)]
  refine hitProb_le_of_nonReachSet_eq_and_mulVec_le
    (h𝒯 (hseq.mem_credal n)) (h𝒯 (hseq.mem_credal (n + 1)))
    ((hseq.nonReachSet_eq_nonUpperReach h𝒯 (n + 1)).trans
      (hseq.nonReachSet_eq_nonUpperReach h𝒯 n).symm) ?_
  rw [← hseq.apply_eq_hitProb h𝒯 n, hseq.2.2.2.2.1 n]
  exact mulVec_le_upperTransOp h𝒯 (hseq.mem_credal n) (p n)

/-- Convergence of the upper algorithm: on a credal Markov set `𝒯`, any `IsUpperAlgoSeq`
converges pointwise (`Tendsto p atTop (𝓝 (upperHitProb 𝒯 A))`) to `upperHitProb 𝒯 A`. -/
theorem IsUpperAlgoSeq.tendsto_upperHitProb {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) :
    Tendsto p atTop (𝓝 (upperHitProb 𝒯 A)) :=
  (h𝒯.tendsto_upperHitProb_and_bellman_of_monotone hseq.mem_credal
    (hseq.apply_eq_hitProb h𝒯.subset_rowStochastic) (hseq.monotone h𝒯.subset_rowStochastic)
    hseq.2.2.2.2.1).1

/-- Combined convergence and minimal-Bellman characterization of the limit of any `IsUpperAlgoSeq`
on a credal Markov set `𝒯`. -/
theorem IsUpperAlgoSeq.isLeast_limit {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) :
    Tendsto p atTop (𝓝 (upperHitProb 𝒯 A)) ∧
      IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 q}
        (upperHitProb 𝒯 A) :=
  ⟨hseq.tendsto_upperHitProb h𝒯, h𝒯.isLeast_upperHitProb A⟩

/-- Monotonicity of `(p n)` for any `IsUpperExtremeAlgoSeq`. -/
theorem IsUpperExtremeAlgoSeq.monotone {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperExtremeAlgoSeq 𝒯 A T p) : Monotone p := hseq.1.monotone h𝒯

/-- Convergence of `(p n)` to `upperHitProb 𝒯 A` for any `IsUpperExtremeAlgoSeq` on a credal Markov
set `𝒯`. -/
theorem IsUpperExtremeAlgoSeq.tendsto_upperHitProb {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperExtremeAlgoSeq 𝒯 A T p) :
    Tendsto p atTop (𝓝 (upperHitProb 𝒯 A)) := hseq.1.tendsto_upperHitProb h𝒯

/-- Combined convergence and minimal-Bellman characterization of the limit of any
`IsUpperExtremeAlgoSeq` on a credal Markov set `𝒯`. -/
theorem IsUpperExtremeAlgoSeq.isLeast_limit {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperExtremeAlgoSeq 𝒯 A T p) :
    Tendsto p atTop (𝓝 (upperHitProb 𝒯 A)) ∧
      IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 q}
        (upperHitProb 𝒯 A) := hseq.1.isLeast_limit h𝒯

end UpperAlgorithmTheory

/-! ### 2. Necessity of tiebreaking (§4.2.1) and relative-interior starting matrix counterexample -/

section SharedFin3Helpers

private lemma absorbing_mem_nonReachSet {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.rowStochastic ℝ (Fin 3)) {i : Fin 3} {A : Set (Fin 3)} (hiA : i ∉ A)
    (hloop : ∀ j : Fin 3, M i j = if j = i then 1 else 0) :
    i ∈ nonReachSet M A := by
  rw [mem_nonReachSet_iff_forall_pow_eq_zero hM]
  refine ⟨hiA, fun y hyA n ↦ ?_⟩
  have hpow : ∀ (k : ℕ) (j : Fin 3), (M ^ k) i j = if j = i then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro j; by_cases h : i = j <;> simp [h, eq_comm]
    | succ k ih =>
      intro j; rw [pow_succ, Matrix.mul_apply]; simp [ih, hloop j]
  have hyi : y ≠ i := fun h ↦ hiA (h ▸ hyA)
  simp [hpow n y, hyi]

end SharedFin3Helpers

section TiebreakCounterexample

/-- Three-state credal Markov set on `Fin 3` in which states `0` and `2` are absorbing (`(1, 0, 0)`
and `(0, 0, 1)`) and row `1` ranges over the full probability simplex on `Fin 3`. -/
def tiebreakCounterexampleCredal : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  {T ∈ Matrix.rowStochastic ℝ (Fin 3) | T 0 = ![1, 0, 0] ∧ T 2 = ![0, 0, 1]}

theorem tiebreakCounterexampleCredal_def :
    tiebreakCounterexampleCredal =
      {T ∈ Matrix.rowStochastic ℝ (Fin 3) | T 0 = ![1, 0, 0] ∧ T 2 = ![0, 0, 1]} := rfl

/-- Initial extreme transition matrix `T₁` on `Fin 3` sending state `1` deterministically to target
state `2`. -/
def tiebreakMat1 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else if j = 2 then 1 else 0

theorem tiebreakMat1_def :
    tiebreakMat1 =
      Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else 0) else if j = 2 then 1 else 0 := rfl

/-- Second extreme transition matrix `T₂ = 1` on `Fin 3` keeping state `1` in a self-loop. -/
def tiebreakMat2 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else 0

theorem tiebreakMat2_def :
    tiebreakMat2 = Matrix.of fun i j ↦ if i = j then 1 else 0 := rfl

/-- `tiebreakCounterexampleCredal` is a credal Markov set on `Fin 3`. -/
theorem isCredalMarkovSet_tiebreakCounterexampleCredal :
    IsCredalMarkovSet tiebreakCounterexampleCredal := by
  rw [isCredalMarkovSet_iff]
  have h1_mem : tiebreakMat2 ∈ tiebreakCounterexampleCredal :=
    ⟨by rw [Matrix.mem_rowStochastic_iff_sum]
        exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [tiebreakMat2],
          fun i ↦ by fin_cases i <;> simp [tiebreakMat2]⟩,
      by ext j; fin_cases j <;> simp [tiebreakMat2],
      by ext j; fin_cases j <;> simp [tiebreakMat2]⟩
  refine ⟨fun _ h ↦ h.1, ⟨tiebreakMat2, h1_mem⟩, ?_, ?_, ?_⟩
  · have hcube : IsCompact (Set.univ.pi fun _ : Fin 3 ↦ Set.univ.pi fun _ : Fin 3 ↦
        Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    let ofMat : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → Fin 3 → ℝ) := fun M i j ↦ M i j
    have hof_cont : Continuous ofMat := continuous_id
    refine IsCompact.of_isClosed_subset hcube ?_ fun M hM _ _ _ _ ↦
      ⟨Matrix.nonneg_of_mem_rowStochastic hM.1, Matrix.le_one_of_mem_rowStochastic hM.1⟩
    have hcl_stoch :
        IsClosed (Matrix.rowStochastic ℝ (Fin 3) : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
      have heq : (Matrix.rowStochastic ℝ (Fin 3) : Set (Matrix (Fin 3) (Fin 3) ℝ)) =
          (⋂ (i : Fin 3) (j : Fin 3), {M | 0 ≤ ofMat M i j}) ∩
            ⋂ i : Fin 3, {M | ∑ j : Fin 3, ofMat M i j = 1} := by
        ext M; simp [Matrix.mem_rowStochastic_iff_sum, ofMat]
      rw [heq]
      refine (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        (isClosed_Ici (a := (0 : ℝ))).preimage ?_).inter
        (isClosed_iInter fun i ↦ isClosed_eq ?_
          (continuous_const : Continuous fun _ : Matrix (Fin 3) (Fin 3) ℝ ↦ (1 : ℝ)))
      · exact (by fun_prop : Continuous fun F : Fin 3 → Fin 3 → ℝ ↦ F i j).comp hof_cont
      · exact (by fun_prop : Continuous fun F : Fin 3 → Fin 3 → ℝ ↦ ∑ j : Fin 3, F i j).comp
          hof_cont
    exact hcl_stoch.inter
      ((isClosed_eq ((by fun_prop : Continuous fun F : Fin 3 → Fin 3 → ℝ ↦ F 0).comp hof_cont)
          continuous_const).inter
        (isClosed_eq ((by fun_prop : Continuous fun F : Fin 3 → Fin 3 → ℝ ↦ F 2).comp hof_cont)
          continuous_const))
  · intro A hA B hB a b ha hb hab
    exact ⟨Matrix.convex_rowStochastic hA.1 hB.1 ha hb hab,
      by ext j; simp [congrFun hA.2.1 j, congrFun hB.2.1 j, ← add_mul, hab],
      by ext j; simp [congrFun hA.2.2 j, congrFun hB.2.2 j, ← add_mul, hab]⟩
  · rw [hasSeparatelySpecifiedRows_def]; intro F hF
    exact ⟨Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun i _ ↦ Matrix.nonneg_of_mem_rowStochastic (hF i).1,
          fun i ↦ Matrix.sum_row_of_mem_rowStochastic (hF i).1 i⟩,
      by ext j; exact congrFun (hF 0).2.1 j, by ext j; exact congrFun (hF 2).2.2 j⟩

private lemma mem_extremePoints_of_zero_one {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ tiebreakCounterexampleCredal) (h01 : ∀ i j, M i j = 0 ∨ M i j = 1) :
    M ∈ tiebreakCounterexampleCredal.extremePoints ℝ := by
  refine ⟨hM, fun A hA B hB hseg ↦ ?_⟩
  rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hseg; ext i j
  have hA0 : 0 ≤ A i j := Matrix.nonneg_of_mem_rowStochastic hA.1
  have hB0 : 0 ≤ B i j := Matrix.nonneg_of_mem_rowStochastic hB.1
  have hA1 : A i j ≤ 1 := Matrix.le_one_of_mem_rowStochastic hA.1
  have hB1 : B i j ≤ 1 := Matrix.le_one_of_mem_rowStochastic hB.1
  have hij := congrFun (congrFun hcomb i) j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hij
  rcases h01 i j with h0 | h1
  · rw [h0] at hij ⊢; nlinarith
  · rw [h1] at hij ⊢; nlinarith

/-- `tiebreakMat1` is an extreme point of `tiebreakCounterexampleCredal`. -/
theorem tiebreakMat1_mem_extremePoints :
    tiebreakMat1 ∈ tiebreakCounterexampleCredal.extremePoints ℝ :=
  mem_extremePoints_of_zero_one
    ⟨Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [tiebreakMat1],
          fun i ↦ by fin_cases i <;> simp [tiebreakMat1]⟩,
      by ext j; fin_cases j <;> simp [tiebreakMat1],
      by ext j; fin_cases j <;> simp [tiebreakMat1]⟩
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [tiebreakMat1]

/-- `tiebreakMat2` is an extreme point of `tiebreakCounterexampleCredal`. -/
theorem tiebreakMat2_mem_extremePoints :
    tiebreakMat2 ∈ tiebreakCounterexampleCredal.extremePoints ℝ :=
  mem_extremePoints_of_zero_one
    ⟨Matrix.mem_rowStochastic_iff_sum.mpr
        ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [tiebreakMat2],
          fun i ↦ by fin_cases i <;> simp [tiebreakMat2]⟩,
      by ext j; fin_cases j <;> simp [tiebreakMat2],
      by ext j; fin_cases j <;> simp [tiebreakMat2]⟩
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [tiebreakMat2]

private lemma zero_mem_nonReachSet_tiebreakCounterexample {T : Matrix (Fin 3) (Fin 3) ℝ}
    (hT : T ∈ tiebreakCounterexampleCredal) : (0 : Fin 3) ∈ nonReachSet T {2} :=
  absorbing_mem_nonReachSet hT.1 (by simp) fun j ↦ by
    have := congrFun hT.2.1 j; fin_cases j <;> simpa using this

/-- Under `tiebreakMat1`, `nonReachSet tiebreakMat1 {2} = nonUpperReach
tiebreakCounterexampleCredal {2}`. -/
theorem nonReachSet_tiebreakMat1 :
    nonReachSet tiebreakMat1 {2} = nonUpperReach tiebreakCounterexampleCredal {2} := by
  have hC := isCredalMarkovSet_tiebreakCounterexampleCredal
  have h1_mem : tiebreakMat1 ∈ tiebreakCounterexampleCredal :=
    extremePoints_subset tiebreakMat1_mem_extremePoints
  refine Subset.antisymm (fun x hx ↦ ?_)
    (nonUpperReach_subset_nonReachSet hC.subset_rowStochastic h1_mem {2})
  fin_cases x
  · rw [hC.nonUpperReach_eq_biInter_nonReachSet, mem_iInter₂]
    exact fun _ hT ↦ zero_mem_nonReachSet_tiebreakCounterexample hT
  · exfalso
    have hpos : 0 < (tiebreakMat1 ^ 1) 1 2 := by simp [tiebreakMat1]
    have hzero := ((mem_nonReachSet_iff_forall_pow_eq_zero h1_mem.1).mp hx).2 2
      (mem_singleton 2) 1
    dsimp only at hzero; exact hpos.ne' hzero
  · exact absurd (mem_singleton (2 : Fin 3)) hx.1

/-- Under `tiebreakMat1`, the hitting probability vector of target `{2}` is `![0, 1, 1]`. -/
theorem hitProb_tiebreakMat1 : hitProb tiebreakMat1 {2} = ![0, 1, 1] := by
  have h1_mem : tiebreakMat1 ∈ tiebreakCounterexampleCredal :=
    extremePoints_subset tiebreakMat1_mem_extremePoints
  ext x; fin_cases x
  · exact (hitProb_eq_zero_iff_mem_nonReachSet h1_mem.1).mpr
      (zero_mem_nonReachSet_tiebreakCounterexample h1_mem)
  · dsimp only
    rw [hitProb_apply_of_notMem h1_mem.1 (by simp), Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      hitProb_eq_one_of_mem tiebreakMat1 (mem_singleton 2)]
    simp [tiebreakMat1]
  · exact hitProb_eq_one_of_mem tiebreakMat1 (mem_singleton 2)

/-- `tiebreakMat2` attains `upperTransOp tiebreakCounterexampleCredal (hitProb tiebreakMat1 {2})`.
-/
theorem tiebreakMat2_mulVec_hitProb_eq_upperTransOp :
    tiebreakMat2 *ᵥ hitProb tiebreakMat1 {2} =
      upperTransOp tiebreakCounterexampleCredal (hitProb tiebreakMat1 {2}) := by
  have hC := isCredalMarkovSet_tiebreakCounterexampleCredal
  have h2_mem : tiebreakMat2 ∈ tiebreakCounterexampleCredal :=
    extremePoints_subset tiebreakMat2_mem_extremePoints
  rw [hitProb_tiebreakMat1]
  refine le_antisymm (mulVec_le_upperTransOp hC.subset_rowStochastic h2_mem ![0, 1, 1]) fun x ↦ ?_
  rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_; rintro _ ⟨T, hT, rfl⟩
  fin_cases x
  · simp [tiebreakMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      congrFun hT.2.1 0, congrFun hT.2.1 1, congrFun hT.2.1 2]
  · dsimp only
    simp only [tiebreakMat2, Matrix.of_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, mul_one, zero_add]
    have hsum := Matrix.sum_row_of_mem_rowStochastic hT.1 1
    rw [Fin.sum_univ_three] at hsum
    have h0 : 0 ≤ T 1 0 := Matrix.nonneg_of_mem_rowStochastic hT.1
    norm_num; linarith
  · simp [tiebreakMat2, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      congrFun hT.2.2 0, congrFun hT.2.2 1, congrFun hT.2.2 2]

/-- Under `tiebreakMat2`, the hitting probability vector of target `{2}` drops to `![0, 0, 1]`. -/
theorem hitProb_tiebreakMat2 : hitProb tiebreakMat2 {2} = ![0, 0, 1] := by
  have h2_mem : tiebreakMat2 ∈ tiebreakCounterexampleCredal :=
    extremePoints_subset tiebreakMat2_mem_extremePoints
  ext x; fin_cases x
  · exact (hitProb_eq_zero_iff_mem_nonReachSet h2_mem.1).mpr
      (zero_mem_nonReachSet_tiebreakCounterexample h2_mem)
  · exact (hitProb_eq_zero_iff_mem_nonReachSet h2_mem.1).mpr
      (absorbing_mem_nonReachSet h2_mem.1 (by simp) fun j ↦ by fin_cases j <;> simp [tiebreakMat2])
  · exact hitProb_eq_one_of_mem tiebreakMat2 (mem_singleton 2)

/-- Without row-wise tiebreaking, moving from `tiebreakMat1` to the maximizer `tiebreakMat2`
strictly decreases the hitting probability vector. -/
theorem not_hitProb_tiebreakMat1_le_tiebreakMat2 :
    ¬ hitProb tiebreakMat1 {2} ≤ hitProb tiebreakMat2 {2} := by
  rw [hitProb_tiebreakMat1, hitProb_tiebreakMat2]; intro hle
  have h1 := hle 1; norm_num at h1

end TiebreakCounterexample

section InteriorInitCounterexample

/-- Parameterized `3 × 3` matrix on `Fin 3` with absorbing rows `0` and `2` and row `1`
interpolating between `(1 / 2, 0, 1 / 2)` (`α = 0`) and `(1 / 4, 1 / 2, 1 / 4)` (`α = 1`). -/
noncomputable def interiorInitMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then
      (if j = 0 then 1 / 2 - α / 4 else if j = 1 then α / 2 else 1 / 2 - α / 4)
    else if j = 2 then 1 else 0

theorem interiorInitMatrix_def (α : ℝ) :
    interiorInitMatrix α =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then
          (if j = 0 then 1 / 2 - α / 4 else if j = 1 then α / 2 else 1 / 2 - α / 4)
        else if j = 2 then 1 else 0 := rfl

/-- The credal Markov set `{interiorInitMatrix α | α ∈ [0, 1]}` on `Fin 3`. -/
noncomputable def interiorInitCredal : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  interiorInitMatrix '' Set.Icc 0 1

theorem interiorInitCredal_def : interiorInitCredal = interiorInitMatrix '' Set.Icc 0 1 := rfl

/-- `interiorInitCredal` is a credal Markov set on `Fin 3`. -/
theorem isCredalMarkovSet_interiorInitCredal : IsCredalMarkovSet interiorInitCredal := by
  rw [isCredalMarkovSet_iff]
  refine ⟨?_, (nonempty_Icc.mpr zero_le_one).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨α, ⟨hα₀, hα₁⟩, rfl⟩
    rw [SetLike.mem_coe, Matrix.mem_rowStochastic_iff_sum]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [interiorInitMatrix] <;> linarith,
      fun i ↦ by (fin_cases i <;> simp [interiorInitMatrix, Fin.sum_univ_three]); ring⟩
  · refine isCompact_Icc.image (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    dsimp only [interiorInitMatrix, Matrix.of_apply]; split_ifs <;> fun_prop
  · rintro _ ⟨α, ⟨hα₀, hα₁⟩, rfl⟩ _ ⟨β, ⟨hβ₀, hβ₁⟩, rfl⟩ a b ha hb hab
    refine ⟨a * α + b * β, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [interiorInitMatrix] <;> linarith
  · rw [hasSeparatelySpecifiedRows_def]; intro F hF; obtain ⟨α₁, hα₁, hF₁⟩ := hF 1
    refine ⟨α₁, hα₁, ?_⟩; ext x y
    by_cases hx : x = 1
    · subst hx; simpa using congrFun (congrFun hF₁ 1) y
    · obtain ⟨αx, -, hFx⟩ := hF x
      have hrow : interiorInitMatrix αx x y = interiorInitMatrix α₁ x y := by
        fin_cases x <;> simp [interiorInitMatrix] at hx ⊢
      simp only [Matrix.of_apply]; rw [← congrFun (congrFun hFx x) y, hrow]

/-- Witness that on `interiorInitCredal` with nonempty target `{0}`, the midpoint matrix
`T₀ = interiorInitMatrix (1 / 2)` belongs to `𝒯`, has every row in the relative interior
`intrinsicInterior ℝ (rowCredal 𝒯 x)`, satisfies
`0 < T₀ x y ↔ 0 < upperTransOp 𝒯 (({y}).indicator 1) x` and
`nonReachSet T₀ {0} = nonUpperReach 𝒯 {0}`, yet no extreme point `T₁ ∈ 𝒯.extremePoints ℝ`
simultaneously attains `upperTransOp 𝒯 (hitProb T₀ {0})` and preserves optimal rows of `T₀`. -/
theorem exists_credal_interior_no_extremePoint_tiebreak :
    let 𝒯 := interiorInitCredal
    let A : Set (Fin 3) := {0}
    let T₀ := interiorInitMatrix (1 / 2)
    IsCredalMarkovSet 𝒯 ∧
      A.Nonempty ∧
      T₀ ∈ 𝒯 ∧
      (∀ x : Fin 3, T₀ x ∈ intrinsicInterior ℝ (rowCredal 𝒯 x)) ∧
      (∀ x y : Fin 3, 0 < T₀ x y ↔ 0 < upperTransOp 𝒯 (({y} : Set (Fin 3)).indicator 1) x) ∧
      nonReachSet T₀ A = nonUpperReach 𝒯 A ∧
      ¬ ∃ T₁ ∈ 𝒯.extremePoints ℝ,
          T₁ *ᵥ hitProb T₀ A = upperTransOp 𝒯 (hitProb T₀ A) ∧
          ∀ x : Fin 3, (T₀ *ᵥ hitProb T₀ A) x = upperTransOp 𝒯 (hitProb T₀ A) x → T₁ x = T₀ x := by
  dsimp only
  have hC := isCredalMarkovSet_interiorInitCredal
  have hT₀_mem : interiorInitMatrix (1 / 2) ∈ interiorInitCredal := ⟨1 / 2, by norm_num, rfl⟩
  have hint : ∀ x : Fin 3,
      interiorInitMatrix (1 / 2) x ∈ intrinsicInterior ℝ (rowCredal interiorInitCredal x) := by
    intro x; fin_cases x
    · change interiorInitMatrix (1 / 2) 0 ∈ intrinsicInterior ℝ (rowCredal interiorInitCredal 0)
      have hrow0 : rowCredal interiorInitCredal 0 = {interiorInitMatrix (1 / 2) 0} := by
        ext v; simp only [mem_rowCredal_iff, mem_singleton_iff]
        refine ⟨?_, fun hv ↦ ⟨interiorInitMatrix (1 / 2), hT₀_mem, hv.symm⟩⟩
        rintro ⟨_, ⟨α, -, rfl⟩, rfl⟩; ext j; fin_cases j <;> simp [interiorInitMatrix]
      rw [hrow0, intrinsicInterior_singleton]; exact mem_singleton _
    · let C₁ := rowCredal interiorInitCredal 1
      obtain ⟨u, hu_int⟩ := (hC.nonempty_rowCredal 1).intrinsicInterior (hC.convex_rowCredal 1)
      obtain ⟨_, ⟨β, ⟨hβ₀, hβ₁⟩, rfl⟩, rfl⟩ :=
        mem_rowCredal_iff.mp (intrinsicInterior_subset hu_int)
      have hconv₁ := hC.convex_rowCredal 1
      rcases lt_trichotomy β (1 / 2) with hlt | rfl | hgt
      · have h1β : 0 < 1 - β := by linarith
        have hhalfβ : 0 < 1 / 2 - β := by linarith
        have h1β_ne : 1 - β ≠ 0 := h1β.ne'
        have hseg : interiorInitMatrix (1 / 2) 1 ∈
            openSegment ℝ (interiorInitMatrix β 1) (interiorInitMatrix 1 1) := by
          refine ⟨(1 / 2) / (1 - β), (1 / 2 - β) / (1 - β), div_pos (by norm_num) h1β,
            div_pos hhalfβ h1β, by field_simp [h1β_ne]; ring, ?_⟩
          ext j; fin_cases j <;> simp [interiorInitMatrix] <;> field_simp [h1β_ne] <;> ring
        exact hconv₁.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hu_int (subset_intrinsicClosure (mem_rowCredal_iff.mpr
            ⟨interiorInitMatrix 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩)) hseg
      · exact hu_int
      · have hβ_pos : 0 < β := by linarith
        have hβhalf : 0 < β - 1 / 2 := by linarith
        have hβ_ne : β ≠ 0 := hβ_pos.ne'
        have hseg : interiorInitMatrix (1 / 2) 1 ∈
            openSegment ℝ (interiorInitMatrix (0 : ℝ) 1) (interiorInitMatrix β 1) := by
          refine ⟨(β - 1 / 2) / β, (1 / 2) / β, div_pos hβhalf hβ_pos,
            div_pos (by norm_num) hβ_pos, by field_simp [hβ_ne]; ring, ?_⟩
          ext j; fin_cases j <;> simp [interiorInitMatrix] <;> field_simp [hβ_ne] <;> ring
        rw [openSegment_symm] at hseg
        exact hconv₁.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
          hu_int (subset_intrinsicClosure (mem_rowCredal_iff.mpr
            ⟨interiorInitMatrix 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩)) hseg
    · change interiorInitMatrix (1 / 2) 2 ∈ intrinsicInterior ℝ (rowCredal interiorInitCredal 2)
      have hrow2 : rowCredal interiorInitCredal 2 = {interiorInitMatrix (1 / 2) 2} := by
        ext v; simp only [mem_rowCredal_iff, mem_singleton_iff]
        refine ⟨?_, fun hv ↦ ⟨interiorInitMatrix (1 / 2), hT₀_mem, hv.symm⟩⟩
        rintro ⟨_, ⟨α, -, rfl⟩, rfl⟩; ext j; fin_cases j <;> simp [interiorInitMatrix]
      rw [hrow2, intrinsicInterior_singleton]; exact mem_singleton _
  obtain ⟨hpos_iff, hnonReach⟩ :=
    hC.pos_iff_upperTransOp_pos_of_mem_intrinsicInterior hT₀_mem hint {0}
  refine ⟨hC, singleton_nonempty 0, hT₀_mem, hint, hpos_iff, hnonReach, ?_⟩
  have hp₀ : hitProb (interiorInitMatrix (1 / 2)) {0} = ![1, 1 / 2, 0] := by
    have hT₀_stoch := hC.subset_rowStochastic hT₀_mem
    have h0_eq : hitProb (interiorInitMatrix (1 / 2)) {0} 0 = 1 :=
      hitProb_eq_one_of_mem _ (mem_singleton 0)
    have h2_eq : hitProb (interiorInitMatrix (1 / 2)) {0} 2 = 0 :=
      (hitProb_eq_zero_iff_mem_nonReachSet hT₀_stoch).mpr
        (absorbing_mem_nonReachSet hT₀_stoch (by simp) fun j ↦ by
          fin_cases j <;> simp [interiorInitMatrix])
    let q1 := hitProb (interiorInitMatrix (1 / 2)) {0} 1
    have h1_bell : q1 = interiorInitMatrix (1 / 2) 1 0 * 1 +
        interiorInitMatrix (1 / 2) 1 1 * q1 + interiorInitMatrix (1 / 2) 1 2 * 0 := by
      have hb := hitProb_apply_of_notMem hT₀_stoch (show (1 : Fin 3) ∉ ({0} : Set (Fin 3)) by simp)
      rwa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h0_eq, h2_eq] at hb
    simp only [interiorInitMatrix, Matrix.of_apply, ↓reduceIte, Fin.reduceEq] at h1_bell
    ext i; fin_cases i
    · exact h0_eq
    · change q1 = 1 / 2; linarith
    · exact h2_eq
  rintro ⟨T₁, hT₁_ext, -, htie⟩
  have hconst : ∀ M ∈ interiorInitCredal, (M *ᵥ ![1, (1 / 2 : ℝ), 0]) 1 = 1 / 2 := by
    rintro _ ⟨α, -, rfl⟩; simp [interiorInitMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  have hopt1 : (interiorInitMatrix (1 / 2) *ᵥ hitProb (interiorInitMatrix (1 / 2)) {0}) 1 =
      upperTransOp interiorInitCredal (hitProb (interiorInitMatrix (1 / 2)) {0}) 1 := by
    rw [hp₀, hconst _ hT₀_mem, upperTransOp_apply]; symm
    exact le_antisymm
      (csSup_le (hC.nonempty.image _) (by rintro _ ⟨M, hM, rfl⟩; exact (hconst M hM).le))
      ((hconst _ hT₀_mem).symm.trans_le
        (mulVec_le_upperTransOp hC.subset_rowStochastic hT₀_mem ![1, 1 / 2, 0] 1))
  have hT₁_row_ext : interiorInitMatrix (1 / 2) 1 ∈
      (rowCredal interiorInitCredal 1).extremePoints ℝ :=
    htie 1 hopt1 ▸ (extremePoints_eq_pi_rowCredal hC.hasSSR ▸ hT₁_ext) 1 (mem_univ 1)
  have hmid : interiorInitMatrix (1 / 2) 1 ∈
      openSegment ℝ (interiorInitMatrix 0 1) (interiorInitMatrix 1 1) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by ext j; fin_cases j <;> simp [interiorInitMatrix] <;> norm_num⟩
  have heq01 : interiorInitMatrix 0 1 = interiorInitMatrix (1 / 2) 1 :=
    hT₁_row_ext.2
      (mem_rowCredal_iff.mpr ⟨interiorInitMatrix 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, rfl⟩)
      (mem_rowCredal_iff.mpr ⟨interiorInitMatrix 1, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, rfl⟩) hmid
  have hcoord := congrFun heq01 1
  simp only [interiorInitMatrix, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq] at hcoord
  norm_num at hcoord

end InteriorInitCounterexample

/-! ### 3. Iteration bounds, strict vector increase, and infinite-parabola counterexample (§5.3) -/

section IterationBounds

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Along any `IsUpperAlgoSeq` on a credal Markov set `𝒯`, either `(p n)` is strictly increasing
in the vector order (`p n < p (n + 1)` for all `n : ℕ`) or there exists `nstar : ℕ` such that
`p n < p (n + 1)` for all `n < nstar` and `p k = upperHitProb 𝒯 A` for all `k ≥ nstar`. -/
theorem IsUpperAlgoSeq.strictMono_or_eventually_eq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperAlgoSeq 𝒯 A T p) :
    (∀ n : ℕ, p n < p (n + 1)) ∨
      ∃ nstar : ℕ, (∀ n < nstar, p n < p (n + 1)) ∧ ∀ k ≥ nstar, p k = upperHitProb 𝒯 A := by
  classical
  have hmono : Monotone p := hseq.monotone h𝒯.subset_rowStochastic
  by_cases hex : ∃ n : ℕ, p n = p (n + 1)
  · right
    let nstar := Nat.find hex
    have hnstar_eq : p nstar = p (nstar + 1) := Nat.find_spec hex
    refine ⟨nstar, fun n hn ↦ lt_of_le_of_ne (hmono (Nat.le_succ n)) (Nat.find_min hex hn),
      fun k hk ↦ ?_⟩
    have hbell_succ :=
      hitProb_eq_bellman (h𝒯.subset_rowStochastic (hseq.mem_credal (nstar + 1))) A
    rw [← hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (nstar + 1), ← hnstar_eq,
      hseq.2.2.2.2.1 nstar] at hbell_succ
    have hp_nn : 0 ≤ p nstar :=
      hseq.apply_eq_hitProb h𝒯.subset_rowStochastic nstar ▸ fun x ↦ (hitProb_mem_Icc _ A x).1
    have hpk_le : p k ≤ upperHitProb 𝒯 A :=
      hseq.apply_eq_hitProb h𝒯.subset_rowStochastic k ▸
        hitProb_le_upperHitProb (hseq.mem_credal k) A
    exact le_antisymm hpk_le (((h𝒯.isLeast_upperHitProb A).2 ⟨hp_nn, hbell_succ⟩).trans (hmono hk))
  · push Not at hex; exact Or.inl fun n ↦ lt_of_le_of_ne (hmono (Nat.le_succ n)) (hex n)

/-- Specialization of `IsUpperAlgoSeq.strictMono_or_eventually_eq` to `IsUpperExtremeAlgoSeq`. -/
theorem IsUpperExtremeAlgoSeq.strictMono_or_eventually_eq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperExtremeAlgoSeq 𝒯 A T p) :
    (∀ n : ℕ, p n < p (n + 1)) ∨
      ∃ nstar : ℕ, (∀ n < nstar, p n < p (n + 1)) ∧ ∀ k ≥ nstar, p k = upperHitProb 𝒯 A :=
  hseq.1.strictMono_or_eventually_eq h𝒯

/-- When `𝒯` is a credal Markov set with finitely many extreme points,
`1 ≤ (𝒯.extremePoints ℝ).ncard` and any `IsUpperExtremeAlgoSeq` stabilizes at `upperHitProb 𝒯 A`
in strictly fewer than `(𝒯.extremePoints ℝ).ncard` iterations
(`∃ n < m, ∀ k ≥ n, p k = upperHitProb 𝒯 A`). -/
theorem IsUpperExtremeAlgoSeq.exists_lt_ncard_extremePoints_eq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hseq : IsUpperExtremeAlgoSeq 𝒯 A T p) (hfin : (𝒯.extremePoints ℝ).Finite) :
    1 ≤ (𝒯.extremePoints ℝ).ncard ∧
      ∃ n < (𝒯.extremePoints ℝ).ncard, ∀ k ≥ n, p k = upperHitProb 𝒯 A := by
  classical
  let m := (𝒯.extremePoints ℝ).ncard
  obtain ⟨E₀, hE₀_ext, -⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp 0
  refine ⟨(Set.ncard_pos hfin).mpr ⟨E₀, hE₀_ext⟩, ?_⟩
  by_contra! hno
  have hstrict_upto : ∀ n < m, p n < p (n + 1) := by
    rcases hseq.strictMono_or_eventually_eq h𝒯 with hall | ⟨nstar, hlt, heq⟩
    · exact fun n _ ↦ hall n
    · have hm_le : m ≤ nstar := not_lt.mp fun hlt_m ↦
        let ⟨k, hk_ge, hk_ne⟩ := hno nstar hlt_m; hk_ne (heq k hk_ge)
      exact fun n hn ↦ hlt n (hn.trans_le hm_le)
  have hlt_chain : ∀ ⦃i j : ℕ⦄, i < j → j ≤ m → p i < p j := fun i j hij hjm ↦ by
    induction j with
    | zero => omega
    | succ j ih =>
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hij'
      · exact hstrict_upto i (Nat.lt_of_succ_le hjm)
      · exact (ih hij' (Nat.le_of_succ_le hjm)).trans (hstrict_upto j (Nat.lt_of_succ_le hjm))
  let f : Fin m → Matrix X X ℝ := fun i ↦ T (i.1 + 1)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have hp_lt := hlt_chain (Nat.succ_lt_succ h) (Nat.succ_le_of_lt j.2)
      rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (i.1 + 1),
        hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (j.1 + 1)] at hp_lt
      exact hp_lt.ne (congrArg (fun M ↦ hitProb M A) hij)
    · have hp_lt := hlt_chain (Nat.succ_lt_succ h) (Nat.succ_le_of_lt i.2)
      rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (j.1 + 1),
        hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (i.1 + 1)] at hp_lt
      exact hp_lt.ne (congrArg (fun M ↦ hitProb M A) hij.symm)
  have himg_eq : (Finset.univ : Finset (Fin m)).image f = hfin.toFinset :=
    Finset.eq_of_subset_of_card_le
      (fun M hM ↦ by
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hM
        exact hfin.mem_toFinset.mpr (hseq.2 i.1))
      (by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
          exact (Set.ncard_eq_toFinset_card (𝒯.extremePoints ℝ) hfin).ge)
  let q : X → ℝ := fun x ↦ sInf ((fun S : Matrix X X ℝ ↦ hitProb S A x) '' 𝒯)
  have hq_le : ∀ S ∈ 𝒯, q ≤ hitProb S A := fun S hS x ↦
    csInf_le ⟨0, by rintro _ ⟨M, -, rfl⟩; exact (hitProb_mem_Icc M A x).1⟩ ⟨S, hS, rfl⟩
  have hq_nn : 0 ≤ q := fun x ↦
    le_csInf (h𝒯.nonempty.image _) (by rintro _ ⟨S, -, rfl⟩; exact (hitProb_mem_Icc S A x).1)
  have hq_A : ∀ x ∈ A, 1 ≤ q x := fun x hx ↦
    le_csInf (h𝒯.nonempty.image _) (by rintro _ ⟨S, -, rfl⟩; exact (hitProb_eq_one_of_mem S hx).ge)
  have hq_sub : ∀ x ∉ A, lowerTransOp 𝒯 q x ≤ q x := fun x hx ↦ by
    refine le_csInf (h𝒯.nonempty.image _) ?_; rintro _ ⟨S, hS, rfl⟩
    have hS_stoch := h𝒯.subset_rowStochastic hS
    have hdiff := Matrix.nonneg_mulVec_of_mem_rowStochastic hS_stoch (sub_nonneg.mpr (hq_le S hS)) x
    rw [Matrix.mulVec_sub, Pi.sub_apply] at hdiff
    exact (lowerTransOp_le_mulVec h𝒯.subset_rowStochastic hS q x).trans
      ((by linarith : (S *ᵥ q) x ≤ (S *ᵥ hitProb S A) x).trans_eq
        (hitProb_apply_of_notMem hS_stoch hx).symm)
  obtain ⟨Emin, hEmin_ext, hEmin_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp q
  have hEmin_le_p0 : hitProb Emin A ≤ p 0 := by
    rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic 0]
    exact (hitProb_le_of_superharmonic (h𝒯.subset_rowStochastic (extremePoints_subset hEmin_ext))
      hq_nn hq_A fun x hx ↦ (congrFun hEmin_eq x).trans_le (hq_sub x hx)).trans
      (hq_le (T 0) hseq.1.1)
  have hEmin_in : Emin ∈ (Finset.univ : Finset (Fin m)).image f := by
    rw [himg_eq]; exact hfin.mem_toFinset.mpr hEmin_ext
  obtain ⟨i, -, hi_eq⟩ := Finset.mem_image.mp hEmin_in
  have hp_i_le : p (i.1 + 1) ≤ p 0 := by
    rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (i.1 + 1)]
    change hitProb (f i) A ≤ p 0; rwa [hi_eq]
  exact not_lt_of_ge hp_i_le (hlt_chain (Nat.succ_pos i.1) (Nat.succ_le_of_lt i.2))

end IterationBounds

section InfiniteParabolaCounterexample

private lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : Set E} (hK : IsCompact K) :
    IsCompact (convexHull ℝ K) := by
  classical
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩; · simp
  let d := Module.finrank ℝ E + 1
  let Δ : Set (Fin d → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_compact : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ fun w hw i _ ↦
      ⟨hw.1 i, (Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)).trans_eq hw.2⟩
    have hΔ_eq : Δ = (⋂ i : Fin d, {w : Fin d → ℝ | 0 ≤ w i}) ∩
        {w : Fin d → ℝ | ∑ i : Fin d, w i = 1} := by ext w; simp [Δ]
    rw [hΔ_eq]
    exact (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i)).inter
      (isClosed_eq (by fun_prop : Continuous fun w : Fin d → ℝ ↦ ∑ i : Fin d, w i) continuous_const)
  let P : Set ((Fin d → ℝ) × (Fin d → E)) := Δ ×ˢ Set.univ.pi fun _ : Fin d ↦ K
  let Φ : ((Fin d → ℝ) × (Fin d → E)) → E := fun p ↦ ∑ i : Fin d, p.1 i • p.2 i
  have hΦ_cont : Continuous Φ := by fun_prop
  have hEq : convexHull ℝ K = Φ '' P := by
    refine Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨ι, hfin_ι, z, w, hzK, haff, hw_pos, hw1, hsum⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let _ : Fintype ι := hfin_ι
      have hcard_le : Fintype.card ι ≤ d :=
        haff.card_le_finrank_succ.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      let e : ι ↪ Fin d := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard_le)
      let w' : Fin d → ℝ := fun j ↦ if h : ∃ i : ι, e i = j then w h.choose else 0
      let z' : Fin d → E := fun j ↦ if h : ∃ i : ι, e i = j then z h.choose else x₀
      have hw'_apply : ∀ i : ι, w' (e i) = w i := fun i ↦ by
        have hex : ∃ a : ι, e a = e i := ⟨i, rfl⟩
        simp only [w', hex, ↓reduceDIte]; exact congrArg w (e.injective hex.choose_spec)
      have hz'_apply : ∀ i : ι, z' (e i) = z i := fun i ↦ by
        have hex : ∃ a : ι, e a = e i := ⟨i, rfl⟩
        simp only [z', hex, ↓reduceDIte]; exact congrArg z (e.injective hex.choose_spec)
      have hsub_map : (Finset.univ : Finset ι).map e ⊆ Finset.univ := Finset.subset_univ _
      have hw'_sum : ∑ j : Fin d, w' j = 1 := by
        rw [← Finset.sum_subset hsub_map]
        · rw [Finset.sum_map]; exact (Finset.sum_congr rfl fun i _ ↦ hw'_apply i).trans hw1
        · intro j _ hj_not
          simp [w', show ¬ ∃ i : ι, e i = j from fun ⟨i, hi⟩ ↦
            hj_not (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)]
      refine ⟨(w', z'), ⟨⟨fun j ↦ by by_cases h : ∃ i : ι, e i = j <;> simp [w', h, (hw_pos _).le],
          hw'_sum⟩, fun j _ ↦ ?_⟩, ?_⟩
      · by_cases h : ∃ i : ι, e i = j <;> simp only [z', h, ↓reduceDIte]
        exacts [hzK (mem_range_self _), hx₀]
      · dsimp only [Φ]; rw [← Finset.sum_subset hsub_map]
        · rw [Finset.sum_map]
          exact (Finset.sum_congr rfl fun i _ ↦ by rw [hw'_apply i, hz'_apply i]).trans hsum
        · intro j _ hj_not
          simp [w', show ¬ ∃ i : ι, e i = j from fun ⟨i, hi⟩ ↦
            hj_not (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)]
    · rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hzK⟩, rfl⟩
      exact (convex_convexHull ℝ K).sum_mem (fun i _ ↦ hw0 i) hw1
        fun i _ ↦ subset_convexHull ℝ K (hzK i (mem_univ i))
  rw [hEq]; exact (hΔ_compact.prod (isCompact_univ_pi fun _ ↦ hK)).image hΦ_cont

/-- Sequence of `3 × 3` parabolic transition matrices on `Fin 3` (`k : ℕ`, step `2^-(k + 1)`):
row `0` is `(1 - t - t^2, t, t^2)` for `t = (2⁻¹)^(k + 1)`, while states `1` and `2` are absorbing.
-/
noncomputable def parabolaMatrix (k : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let t : ℝ := (2⁻¹ : ℝ) ^ (k + 1)
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 - t - t ^ 2 else if j = 1 then t else t ^ 2)
    else if i = j then 1 else 0

theorem parabolaMatrix_def (k : ℕ) :
    parabolaMatrix k =
      (let t : ℝ := (2⁻¹ : ℝ) ^ (k + 1)
       Matrix.of fun i j ↦
         if i = 0 then (if j = 0 then 1 - t - t ^ 2 else if j = 1 then t else t ^ 2)
         else if i = j then 1 else 0) := rfl

/-- Compact convex credal Markov set on `Fin 3` generated by `1` and `parabolaMatrix k` (`k : ℕ`).
-/
noncomputable def infParabolaCredal : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  convexHull ℝ (insert 1 (Set.range parabolaMatrix))

theorem infParabolaCredal_def :
    infParabolaCredal = convexHull ℝ (insert 1 (Set.range parabolaMatrix)) := rfl

private lemma inv_two_pow_succ_bounds (k : ℕ) :
    0 < (2⁻¹ : ℝ) ^ (k + 1) ∧ (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 / 2 :=
  ⟨by positivity, by
    calc (2⁻¹ : ℝ) ^ (k + 1) = (2⁻¹ : ℝ) ^ k * (1 / 2) := by rw [pow_succ]; norm_num
      _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right
          (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
      _ = 1 / 2 := one_mul _⟩

private lemma parabolaGen_subset_rowStochastic_and_rows :
    ∀ M ∈ insert (1 : Matrix (Fin 3) (Fin 3) ℝ) (Set.range parabolaMatrix),
      M ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ M 1 = ![0, 1, 0] ∧ M 2 = ![0, 0, 1] := by
  rintro M (rfl | ⟨k, rfl⟩)
  · refine ⟨(Matrix.rowStochastic ℝ (Fin 3)).one_mem, ?_, ?_⟩ <;>
      (ext j; fin_cases j <;> simp [Matrix.one_apply])
  · obtain ⟨ht_pos, ht_le⟩ := inv_two_pow_succ_bounds k
    refine ⟨Matrix.mem_rowStochastic_iff_sum.mpr ⟨fun i j ↦ ?_, fun i ↦ ?_⟩,
      by ext j; fin_cases j <;> simp [parabolaMatrix],
      by ext j; fin_cases j <;> simp [parabolaMatrix]⟩
    · dsimp only [parabolaMatrix, Matrix.of_apply]
      split_ifs <;> [nlinarith; exact ht_pos.le; positivity; exact zero_le_one; exact le_rfl]
    · (fin_cases i <;> simp [parabolaMatrix, Fin.sum_univ_three]); ring

private lemma infParabolaCredal_rows {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : M ∈ infParabolaCredal) :
    M ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ M 1 = ![0, 1, 0] ∧ M 2 = ![0, 0, 1] := by
  refine convexHull_min
    (t := {N | N ∈ Matrix.rowStochastic ℝ (Fin 3) ∧ N 1 = ![0, 1, 0] ∧ N 2 = ![0, 0, 1]})
    (fun N hN ↦ parabolaGen_subset_rowStochastic_and_rows N hN) ?_ hM
  intro A hA B hB a b ha hb hab
  exact ⟨Matrix.convex_rowStochastic hA.1 hB.1 ha hb hab,
    by ext j; simp [congrFun hA.2.1 j, congrFun hB.2.1 j, ← add_mul, hab],
    by ext j; simp [congrFun hA.2.2 j, congrFun hB.2.2 j, ← add_mul, hab]⟩

/-- `infParabolaCredal` is a credal Markov set on `Fin 3`. -/
theorem isCredalMarkovSet_infParabolaCredal : IsCredalMarkovSet infParabolaCredal := by
  rw [isCredalMarkovSet_iff]
  have htend_raw : Tendsto (fun k : ℕ ↦ fun i j ↦ parabolaMatrix k i j) atTop
      (𝓝 fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) := by
    rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
    have ht0 : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_add_atTop_nat 1)
    fin_cases i <;> fin_cases j <;> simp only [parabolaMatrix, Matrix.of_apply, Matrix.one_apply,
      ↓reduceIte, Fin.isValue]
    · simpa using (tendsto_const_nhds.sub ht0).sub (ht0.pow 2)
    · exact ht0
    · simpa using ht0.pow 2
    all_goals exact tendsto_const_nhds
  have hcompact : IsCompact infParabolaCredal := by
    let rawGen : Set (Fin 3 → Fin 3 → ℝ) :=
      insert (fun i j ↦ (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (Set.range fun k : ℕ ↦ fun i j ↦ parabolaMatrix k i j)
    let toMat : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
      { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have himg : toMat '' rawGen = insert 1 (Set.range parabolaMatrix) := by
      ext M; simp only [mem_image, rawGen, mem_insert_iff, mem_range]
      exact ⟨fun ⟨_, h, hM⟩ ↦ h.elim (fun h1 ↦ Or.inl (hM ▸ h1 ▸ rfl))
          fun ⟨k, hk⟩ ↦ Or.inr ⟨k, hM ▸ hk ▸ rfl⟩,
        fun h ↦ h.elim (fun h1 ↦ ⟨_, Or.inl rfl, h1.symm⟩) fun ⟨k, hk⟩ ↦ ⟨_, Or.inr ⟨k, rfl⟩, hk⟩⟩
    rw [infParabolaCredal_def, ← himg, ← toMat.image_convexHull]
    exact (isCompact_convexHull_of_isCompact htend_raw.isCompact_insert_range).image continuous_id
  refine ⟨fun _ hM ↦ (infParabolaCredal_rows hM).1, ⟨1, subset_convexHull ℝ _ (mem_insert 1 _)⟩,
    hcompact, convex_convexHull ℝ _, ?_⟩
  rw [hasSeparatelySpecifiedRows_def]; intro F hF
  have heq : Matrix.of (fun x y ↦ F x x y) = F 0 := by
    ext x y; fin_cases x
    · rfl
    · simp [(infParabolaCredal_rows (hF 1)).2.1, (infParabolaCredal_rows (hF 0)).2.1]
    · simp [(infParabolaCredal_rows (hF 2)).2.2, (infParabolaCredal_rows (hF 0)).2.2]
  rw [heq]; exact hF 0

private lemma parabolaMatrix_strict_max (k : ℕ) :
    let v : ℝ := (2⁻¹ : ℝ) ^ k
    let f : Fin 3 → ℝ := ![1 / (1 + v), 1, 0]
    ∀ M ∈ insert (1 : Matrix (Fin 3) (Fin 3) ℝ) (Set.range parabolaMatrix),
      (M *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 ∧
      ((parabolaMatrix k *ᵥ f) 0 ≤ (M *ᵥ f) 0 → M = parabolaMatrix k) := by
  intro v f M hM
  have hv_pos : 0 < v := by positivity
  have hv1_pos : 0 < 1 + v := by linarith
  have hv1_ne : 1 + v ≠ 0 := hv1_pos.ne'
  have hf0 : f 0 = 1 / (1 + v) := rfl; have hf1 : f 1 = 1 := rfl; have hf2 : f 2 = 0 := rfl
  have hk_val : (parabolaMatrix k *ᵥ f) 0 = (1 + (v / 2) * v - (v / 2) ^ 2) / (1 + v) := by
    have htk : (2⁻¹ : ℝ) ^ (k + 1) = v / 2 := by rw [pow_succ]; dsimp [v]; ring
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hf0, hf1, hf2]
    simp only [parabolaMatrix, htk, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
    field_simp [hv1_ne]; ring
  rcases hM with rfl | ⟨j, rfl⟩
  · have h1_val : ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ f) 0 = 1 / (1 + v) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hf0, hf1, hf2]; simp
    have hdiff : (parabolaMatrix k *ᵥ f) 0 - ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ f) 0 =
        (v / 2) ^ 2 / (1 + v) := by rw [hk_val, h1_val]; field_simp [hv1_ne]; ring
    have hpos : 0 < (v / 2) ^ 2 / (1 + v) := by positivity
    exact ⟨by linarith, fun _ ↦ by exfalso; linarith⟩
  · let u : ℝ := (2⁻¹ : ℝ) ^ (j + 1)
    have hj_val : (parabolaMatrix j *ᵥ f) 0 = (1 + u * v - u ^ 2) / (1 + v) := by
      rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hf0, hf1, hf2]
      simp only [parabolaMatrix, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq]
      dsimp only [u]; field_simp [hv1_ne]; ring
    have hdiff : (parabolaMatrix k *ᵥ f) 0 - (parabolaMatrix j *ᵥ f) 0 =
        (u - v / 2) ^ 2 / (1 + v) := by rw [hk_val, hj_val]; field_simp [hv1_ne]; ring
    have hnn : 0 ≤ (u - v / 2) ^ 2 / (1 + v) := div_nonneg (sq_nonneg _) hv1_pos.le
    refine ⟨by linarith, fun hge ↦ ?_⟩
    have huv : u = v / 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((div_eq_zero_iff.mp (le_antisymm (by linarith) hnn)).resolve_right hv1_ne))
    have hpow_eq : (2⁻¹ : ℝ) ^ (j + 1) = (2⁻¹ : ℝ) ^ (k + 1) := by
      rw [show (2⁻¹ : ℝ) ^ (j + 1) = u from rfl, huv, pow_succ]; dsimp only [v]; ring
    have hjk : j = k := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (pow_lt_pow_right_of_lt_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
          (Nat.add_lt_add_right hlt 1)).ne hpow_eq.symm
      · exact (pow_lt_pow_right_of_lt_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
          (Nat.add_lt_add_right hgt 1)).ne hpow_eq
    rw [hjk]

private lemma parabolaMatrix_mem_extremePoints (k : ℕ) :
    parabolaMatrix k ∈ infParabolaCredal.extremePoints ℝ := by
  let v : ℝ := (2⁻¹ : ℝ) ^ k
  let f : Fin 3 → ℝ := ![1 / (1 + v), 1, 0]
  have hmax_hull : ∀ X ∈ infParabolaCredal,
      (X *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 ∧
      ((parabolaMatrix k *ᵥ f) 0 ≤ (X *ᵥ f) 0 → X = parabolaMatrix k) := fun X hX ↦ by
    obtain ⟨ι, hfin_ι, z, w, hzK, -, hw_pos, hw1, rfl⟩ := eq_pos_convex_span_of_mem_convexHull hX
    let _ : Fintype ι := hfin_ι
    have hlin : ((∑ i : ι, w i • z i) *ᵥ f) 0 = ∑ i : ι, w i * (z i *ᵥ f) 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    have hterm_le : ∀ i : ι, (z i *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 :=
      fun i ↦ (parabolaMatrix_strict_max k (z i) (hzK (mem_range_self i))).1
    have hle : ∑ i : ι, w i * (z i *ᵥ f) 0 ≤ (parabolaMatrix k *ᵥ f) 0 := calc
      ∑ i : ι, w i * (z i *ᵥ f) 0 ≤ ∑ i : ι, w i * (parabolaMatrix k *ᵥ f) 0 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hterm_le i) (hw_pos i).le
      _ = (parabolaMatrix k *ᵥ f) 0 := by rw [← Finset.sum_mul, hw1, one_mul]
    rw [hlin]; refine ⟨hle, fun hge ↦ ?_⟩
    have hsum_diff : ∑ i : ι, w i * ((parabolaMatrix k *ᵥ f) 0 - (z i *ᵥ f) 0) = 0 := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]; linarith
    have hzi_eq : ∀ i : ι, z i = parabolaMatrix k := fun i ↦ by
      have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
        mul_nonneg (hw_pos a).le (sub_nonneg.mpr (hterm_le a))).mp hsum_diff i (Finset.mem_univ i)
      exact (parabolaMatrix_strict_max k (z i) (hzK (mem_range_self i))).2
        ((mul_eq_zero.mp hi0).elim (fun hw0 ↦ absurd hw0 (hw_pos i).ne')
          fun hsub0 ↦ (sub_eq_zero.mp hsub0).le)
    calc ∑ i : ι, w i • z i = ∑ i : ι, w i • parabolaMatrix k :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hzi_eq i]
      _ = (∑ i : ι, w i) • parabolaMatrix k := Finset.sum_smul.symm
      _ = parabolaMatrix k := by rw [hw1, one_smul]
  refine ⟨subset_convexHull ℝ _ (mem_insert_of_mem _ (mem_range_self k)),
    fun A hA B hB hseg ↦ ?_⟩
  rw [openSegment_eq_image] at hseg; obtain ⟨t, ⟨ht0, ht1⟩, hcomb⟩ := hseg
  have hcomb_val : (((1 - t) • A + t • B) *ᵥ f) 0 = (parabolaMatrix k *ᵥ f) 0 :=
    congrArg (fun M ↦ (M *ᵥ f) 0) hcomb
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hcomb_val
  exact (hmax_hull A hA).2 (by nlinarith [(hmax_hull A hA).1, (hmax_hull B hB).1])

/-- Witness that on the credal Markov set `infParabolaCredal` with nonempty target `{1}`, the
trajectory `T k = parabolaMatrix k` and `p k = ![1 / (1 + (2⁻¹)^(k + 1)), 1, 0]` is a valid
`IsUpperExtremeAlgoSeq` initialized at an extreme point `T 0 ∈ infParabolaCredal.extremePoints ℝ`
that neither satisfies literal coordinatewise strict increase (`∀ n x, p n x < p (n + 1) x`) nor
stabilizes in finitely many iterations (`∃ nstar, ∀ k ≥ nstar, p k = upperHitProb ...`). -/
theorem exists_isUpperExtremeAlgoSeq_not_coordStrictMono_and_not_eventually_eq :
    let 𝒯 := infParabolaCredal
    let A : Set (Fin 3) := {1}
    IsCredalMarkovSet 𝒯 ∧
      A.Nonempty ∧
      ∃ (T : ℕ → Matrix (Fin 3) (Fin 3) ℝ) (p : ℕ → Fin 3 → ℝ),
        T 0 ∈ 𝒯.extremePoints ℝ ∧
        IsUpperExtremeAlgoSeq 𝒯 A T p ∧
        ¬ (∀ (n : ℕ) (x : Fin 3), p n x < p (n + 1) x) ∧
        ¬ ∃ nstar : ℕ, ∀ k ≥ nstar, p k = upperHitProb 𝒯 A := by
  dsimp only
  have hC := isCredalMarkovSet_infParabolaCredal
  let p : ℕ → Fin 3 → ℝ := fun k ↦ ![1 / (1 + (2⁻¹ : ℝ) ^ (k + 1)), 1, 0]
  have h2_nr : ∀ M ∈ infParabolaCredal, (2 : Fin 3) ∈ nonReachSet M {1} := fun M hM ↦ by
    obtain ⟨hM_stoch, -, hM2⟩ := infParabolaCredal_rows hM
    exact absorbing_mem_nonReachSet hM_stoch (by simp) fun j ↦ by
      have := congrFun hM2 j; fin_cases j <;> simpa using this
  have hp_eq_hit : ∀ k : ℕ, p k = hitProb (parabolaMatrix k) {1} := fun k ↦ by
    have hk_mem : parabolaMatrix k ∈ infParabolaCredal :=
      extremePoints_subset (parabolaMatrix_mem_extremePoints k)
    have hk_stoch := hC.subset_rowStochastic hk_mem
    have h1_eq : hitProb (parabolaMatrix k) {1} 1 = 1 := hitProb_eq_one_of_mem _ (mem_singleton 1)
    have h2_eq : hitProb (parabolaMatrix k) {1} 2 = 0 :=
      (hitProb_eq_zero_iff_mem_nonReachSet hk_stoch).mpr (h2_nr _ hk_mem)
    let q0 := hitProb (parabolaMatrix k) {1} 0
    have h0_bell : q0 = parabolaMatrix k 0 0 * q0 + parabolaMatrix k 0 1 * 1 +
        parabolaMatrix k 0 2 * 0 := by
      have hb := hitProb_apply_of_notMem hk_stoch (show (0 : Fin 3) ∉ ({1} : Set (Fin 3)) by simp)
      rwa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, h1_eq, h2_eq] at hb
    simp only [parabolaMatrix, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq,
      mul_one, mul_zero, add_zero] at h0_bell
    obtain ⟨ht_pos, _⟩ := inv_two_pow_succ_bounds k
    have h0_val : q0 = 1 / (1 + (2⁻¹ : ℝ) ^ (k + 1)) := by
      let t := (2⁻¹ : ℝ) ^ (k + 1)
      have ht_ne : t ≠ 0 := ht_pos.ne'
      have ht1_ne : 1 + t ≠ 0 := by dsimp only [t]; linarith
      have hlin : t * (1 + t) * q0 = t := by
        change (2⁻¹ ^ (k + 1)) * (1 + 2⁻¹ ^ (k + 1)) * q0 = 2⁻¹ ^ (k + 1); nlinarith [h0_bell]
      apply mul_left_cancel₀ (mul_ne_zero ht_ne ht1_ne)
      rw [hlin]; change t = t * (1 + t) * (1 / (1 + t)); field_simp [ht1_ne]
    ext x; fin_cases x <;> [exact h0_val.symm; exact h1_eq.symm; exact h2_eq.symm]
  have hnonReach0 : nonReachSet (parabolaMatrix 0) {1} = nonUpperReach infParabolaCredal {1} := by
    have h0_mem : parabolaMatrix 0 ∈ infParabolaCredal :=
      extremePoints_subset (parabolaMatrix_mem_extremePoints 0)
    refine Subset.antisymm (fun x hx ↦ ?_)
      (nonUpperReach_subset_nonReachSet hC.subset_rowStochastic h0_mem {1})
    fin_cases x
    · exfalso
      have hpos : 0 < (parabolaMatrix 0 ^ 1) 0 1 := by simp [parabolaMatrix]
      have hzero := ((mem_nonReachSet_iff_forall_pow_eq_zero (hC.subset_rowStochastic h0_mem)).mp
        hx).2 1 (mem_singleton 1) 1
      dsimp only at hzero; exact hpos.ne' hzero
    · exact absurd (mem_singleton (1 : Fin 3)) hx.1
    · rw [hC.nonUpperReach_eq_biInter_nonReachSet, mem_iInter₂]; exact h2_nr
  have hsucc_opt : ∀ k : ℕ,
      parabolaMatrix (k + 1) *ᵥ p k = upperTransOp infParabolaCredal (p k) := fun k ↦ by
    have hk1_mem : parabolaMatrix (k + 1) ∈ infParabolaCredal :=
      extremePoints_subset (parabolaMatrix_mem_extremePoints (k + 1))
    refine le_antisymm (mulVec_le_upperTransOp hC.subset_rowStochastic hk1_mem (p k)) fun x ↦ ?_
    rw [upperTransOp_apply]; refine csSup_le (hC.nonempty.image _) ?_; rintro _ ⟨M, hM, rfl⟩
    fin_cases x
    · refine convexHull_min (s := insert 1 (Set.range parabolaMatrix))
        (t := {N | (N *ᵥ p k) 0 ≤ (parabolaMatrix (k + 1) *ᵥ p k) 0})
        (fun N hN ↦ (parabolaMatrix_strict_max (k + 1) N hN).1) ?_ hM
      intro A hA B hB a b ha hb hab
      change (A *ᵥ p k) 0 ≤ _ at hA; change (B *ᵥ p k) 0 ≤ _ at hB
      change ((a • A + b • B) *ᵥ p k) 0 ≤ _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Pi.add_apply,
        Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      calc a * (A *ᵥ p k) 0 + b * (B *ᵥ p k) 0
          ≤ a * (parabolaMatrix (k + 1) *ᵥ p k) 0 + b * (parabolaMatrix (k + 1) *ᵥ p k) 0 :=
            add_le_add (mul_le_mul_of_nonneg_left hA ha) (mul_le_mul_of_nonneg_left hB hb)
        _ = (parabolaMatrix (k + 1) *ᵥ p k) 0 := by rw [← add_mul, hab, one_mul]
    · change M 1 ⬝ᵥ p k ≤ parabolaMatrix (k + 1) 1 ⬝ᵥ p k
      rw [(infParabolaCredal_rows hM).2.1, (infParabolaCredal_rows hk1_mem).2.1]
    · change M 2 ⬝ᵥ p k ≤ parabolaMatrix (k + 1) 2 ⬝ᵥ p k
      rw [(infParabolaCredal_rows hM).2.2, (infParabolaCredal_rows hk1_mem).2.2]
  have htie : ∀ (k : ℕ) (x : Fin 3),
      (parabolaMatrix k *ᵥ p k) x = upperTransOp infParabolaCredal (p k) x →
      parabolaMatrix (k + 1) x = parabolaMatrix k x := fun k x hx_eq ↦ by
    rw [← congrFun (hsucc_opt k) x] at hx_eq; fin_cases x
    · exfalso
      have heq := (parabolaMatrix_strict_max (k + 1) (parabolaMatrix k)
        (mem_insert_of_mem _ (mem_range_self k))).2 hx_eq.ge
      have h01 := congrFun (congrFun heq 0) 1
      simp only [parabolaMatrix, Matrix.of_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq] at h01
      exact (pow_lt_pow_right_of_lt_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)
        (show k + 1 < k + 1 + 1 by omega)).ne h01.symm
    · ext j; fin_cases j <;> simp [parabolaMatrix]
    · ext j; fin_cases j <;> simp [parabolaMatrix]
  have hseq : IsUpperExtremeAlgoSeq infParabolaCredal {1} parabolaMatrix p :=
    ⟨⟨extremePoints_subset (parabolaMatrix_mem_extremePoints 0), hnonReach0,
      fun k ↦ hp_eq_hit k ▸ isLeast_hitProb
        (hC.subset_rowStochastic (extremePoints_subset (parabolaMatrix_mem_extremePoints k))) {1},
      fun k ↦ extremePoints_subset (parabolaMatrix_mem_extremePoints (k + 1)),
      hsucc_opt, htie⟩, fun k ↦ parabolaMatrix_mem_extremePoints (k + 1)⟩
  refine ⟨hC, singleton_nonempty 1, parabolaMatrix, p, parabolaMatrix_mem_extremePoints 0, hseq,
    fun hall ↦ lt_irrefl (1 : ℝ) (hall 0 1), ?_⟩
  rintro ⟨nstar, hstab⟩
  have heq : p nstar 0 = p (nstar + 1) 0 := by
    rw [hstab nstar le_rfl, hstab (nstar + 1) (Nat.le_succ nstar)]
  dsimp only [p, Matrix.cons_val_zero] at heq
  have hpow_lt : (2⁻¹ : ℝ) ^ (nstar + 2) < (2⁻¹ : ℝ) ^ (nstar + 1) :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self (nstar + 1))
  have hpos2 : 0 < 1 + (2⁻¹ : ℝ) ^ (nstar + 2) := by positivity
  linarith [one_div_lt_one_div_of_lt hpos2 (by linarith :
    1 + (2⁻¹ : ℝ) ^ (nstar + 2) < 1 + (2⁻¹ : ℝ) ^ (nstar + 1))]

end InfiniteParabolaCounterexample

end Papers.arxiv_2512_16696
