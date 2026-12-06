module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Intrinsic
public import Papers.arxiv_2512_16696.PreciseChain
public import Papers.arxiv_2512_16696.Reachability

/-!
# Upper Hitting Probabilities and Bellman Characterization for Imprecise Markov Chains

This module formalizes upper hitting probabilities for imprecise Markov chains on finite state
spaces, their measure-theoretic representation via upper conditional expectations and probabilities
over homogeneous Markov path laws, the non-upper-reaching state set `nonUpperReach` and its
characterization as the intersection of `nonReachSet T A` over `T ∈ 𝒯`, starting transition
matrices achieving `nonReachSet T₁ A = nonUpperReach 𝒯 A` (both via relative-interior rows and via
extreme points of `𝒯`), reusable row-wise tiebreaking and monotone hitting-probability comparison
steps, the nonlinear Bellman fixed-point and minimal nonnegative solution characterization of
`upperHitProb`, repaired uniqueness under uniform `nonReachSet` agreement together with a
three-state credal counterexample to unconditional boundary-value uniqueness, and the equivalence
between upper reachability and positive upper hitting probability.

## Main declarations

- `Papers.«arxiv-2512.16696».upperHitProb`,
  `Papers.«arxiv-2512.16696».upperHitProb_eq_upperCondExpect_markovStartMeasure`,
  `Papers.«arxiv-2512.16696».upperHitProb_eq_upperCondProb_markovStartMeasure`: upper hitting
  probability envelope and its bridge to `upperCondExpect` and `upperCondProb` on path space.
- `Papers.«arxiv-2512.16696».nonUpperReach`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.nonUpperReach_eq_biInter_nonReachSet`,
  `Papers.«arxiv-2512.16696».nonUpperReach_subset_nonReachSet`: non-upper-reaching states and their
  intersection formula across `𝒯`.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_mem_forall_row_mem_intrinsicInterior`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.pos_iff_upperTransOp_pos_of_mem_intrinsicInterior`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_mem_pos_iff_upperTransOp_pos`,
  `IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonUpperReach`: relative-interior and
  extreme-point starting matrices with `nonReachSet T₁ A = nonUpperReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».nonReachSet_subset_of_mulVec_hitProb_le_and_tiebreak`,
  `Papers.«arxiv-2512.16696».hitProb_le_of_nonReachSet_subset_and_mulVec_le`,
  `Papers.«arxiv-2512.16696».hitProb_le_of_nonReachSet_eq_and_mulVec_le`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.tendsto_upperHitProb_and_bellman_of_monotone`:
  one-step tiebreaking inclusion, monotone hitting-probability comparison, and monotone Bellman
  limit engine.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.upperHitProb_eq_bellman`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.isLeast_upperHitProb`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.eq_upperHitProb_of_bellman_of_forall_nonReachSet_eq`:
  Bellman fixed-point equation, least nonnegative solution property, and uniqueness when every
  `T ∈ 𝒯` has `nonReachSet T A = nonUpperReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».upperBellmanCounterexampleMatrix`,
  `Papers.«arxiv-2512.16696».upperBellmanCounterexampleCredal`,
  `Papers.«arxiv-2512.16696».exists_credal_ne_upperHitProb_of_bellman`: three-state credal Markov
  set witnessing multiple `[0, 1]`-valued solutions to the upper Bellman equation with prescribed
  values `1` on `A` and `0` on `nonUpperReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.upperReaches_iff_upperHitProb_pos`: characterization
  of upper reachability by strict positivity of `upperHitProb`.

## Source correspondence

- `main.tex`:
  - Section 2.5 (lines 567–582): `upperHitProb`, `bddAbove_image_hitProb`,
    `hitProb_le_upperHitProb`, `upperHitProb_mem_Icc`,
    `upperHitProb_eq_upperCondExpect_markovStartMeasure`,
    `upperHitProb_eq_upperCondProb_markovStartMeasure`.
  - `\label{def:defW}`, `\label{lemma:426}` (Section 3.3, lines 960–981): `nonUpperReach`,
    `IsCredalMarkovSet.nonUpperReach_eq_biInter_nonReachSet`, `nonUpperReach_subset_nonReachSet`.
  - Section 5.2.2 (lines 1289, 1460–1474):
    `IsCredalMarkovSet.exists_mem_forall_row_mem_intrinsicInterior`,
    `IsCredalMarkovSet.pos_iff_upperTransOp_pos_of_mem_intrinsicInterior`,
    `IsCredalMarkovSet.exists_mem_pos_iff_upperTransOp_pos`,
    `IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonUpperReach`.
  - `\label{prop:427}`, `\label{eq:system_uprob}` (Section 3.3, lines 988–1049):
    `IsCredalMarkovSet.upperHitProb_eq_one_of_mem`,
    `IsCredalMarkovSet.upperHitProb_eq_zero_of_mem_nonUpperReach`,
    `IsCredalMarkovSet.upperHitProb_pos_of_mem_sdiff`,
    `IsCredalMarkovSet.upperHitProb_pos_and_le_one_of_mem_sdiff`,
    `IsCredalMarkovSet.upperHitProb_eq_zero_iff_mem_nonUpperReach`,
    `IsCredalMarkovSet.upperHitProb_le_of_superharmonic`,
    `IsCredalMarkovSet.upperHitProb_eq_bellman`,
    `IsCredalMarkovSet.isLeast_upperHitProb`,
    `IsCredalMarkovSet.eq_upperHitProb_of_bellman_of_forall_nonReachSet_eq`.
  - Section 3.4 (line 1057): `IsCredalMarkovSet.upperReaches_iff_upperHitProb_pos`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open Filter MeasureTheory ProbabilityTheory Set
open scoped Matrix Topology Papers.arxiv_2512_16696

/-! ### 1. Upper hitting probability envelope and measure-theoretic bridge (§2.5) -/

section UpperHitProbEnvelope

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The upper hitting probability vector `p̄^𝒯(x) = sup_{T ∈ 𝒯} p^T(x)` of a target set `A` with
respect to a set of transition matrices `𝒯`. -/
noncomputable def upperHitProb (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) : ℝ :=
  sSup ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯)

theorem upperHitProb_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    upperHitProb 𝒯 A = fun x ↦ sSup ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) := rfl

@[simp, grind =] theorem upperHitProb_apply (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) :
    upperHitProb 𝒯 A x = sSup ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) := rfl

@[simp] theorem upperHitProb_singleton (T : Matrix X X ℝ) (A : Set X) :
    upperHitProb {T} A = hitProb T A := by ext x; simp

/-- For any set of matrices `𝒯`, `{hitProb T A x | T ∈ 𝒯}` is bounded above by `1`. -/
theorem bddAbove_image_hitProb (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) :
    BddAbove ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) :=
  ⟨1, by rintro _ ⟨T, -, rfl⟩; exact (hitProb_mem_Icc T A x).2⟩

/-- Every matrix `T ∈ 𝒯` has hitting probability bounded above by `upperHitProb 𝒯 A`. -/
theorem hitProb_le_upperHitProb {𝒯 : Set (Matrix X X ℝ)} {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (A : Set X) : hitProb T A ≤ upperHitProb 𝒯 A :=
  fun x ↦ le_csSup (bddAbove_image_hitProb 𝒯 A x) ⟨T, hT, rfl⟩

/-- For any nonempty set of transition matrices `𝒯`, `upperHitProb 𝒯 A x` lies in `[0, 1]`. -/
theorem upperHitProb_mem_Icc {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (A : Set X) (x : X) :
    0 ≤ upperHitProb 𝒯 A x ∧ upperHitProb 𝒯 A x ≤ 1 := by
  have ⟨T₀, hT₀⟩ := hne
  exact ⟨(hitProb_mem_Icc T₀ A x).1.trans (hitProb_le_upperHitProb hT₀ A x),
    csSup_le (hne.image _) (by rintro _ ⟨T, -, rfl⟩; exact (hitProb_mem_Icc T A x).2)⟩

/-- For any nonempty set of transition matrices `𝒯` and `x ∈ A`, `upperHitProb 𝒯 A x = 1`. -/
theorem upperHitProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) {A : Set X}
    {x : X} (hx : x ∈ A) : upperHitProb 𝒯 A x = 1 := by
  obtain ⟨T₀, hT₀⟩ := hne
  exact le_antisymm (upperHitProb_mem_Icc ⟨T₀, hT₀⟩ A x).2
    ((hitProb_eq_one_of_mem T₀ hx).symm.trans_le (hitProb_le_upperHitProb hT₀ A x))

section MeasurableBridge

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- Representation of `upperHitProb 𝒯 A x` as the upper conditional expectation of
`hittingIndicator A` given `{ω | ω 0 = x}` over `{markovStartMeasure T x | T ∈ 𝒯}`. -/
theorem upperHitProb_eq_upperCondExpect_markovStartMeasure (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (x : X) :
    upperHitProb 𝒯 A x =
      upperCondExpect ((fun T : Matrix X X ℝ ↦ markovStartMeasure T x) '' 𝒯)
        (hittingIndicator A) {ω | ω 0 = x} := by
  rw [upperHitProb_apply, upperCondExpect_def, Set.image_image]; congr 1; ext r
  simp only [mem_image]
  refine ⟨fun ⟨T, hT, hr⟩ ↦ ⟨T, hT, ?_⟩, fun ⟨T, hT, hr⟩ ↦ ⟨T, hT, ?_⟩⟩
  · rwa [← processHitProb_def, ← hitProb_eq_processHitProb_markovStartMeasure]
  · rwa [hitProb_eq_processHitProb_markovStartMeasure, processHitProb_def]

/-- Representation of `upperHitProb 𝒯 A x` as the upper conditional probability of hitting `A`
in `ℕ` steps (and, when `x ∉ A`, in positive time `n + 1`) given `{ω | ω 0 = x}` over
`{markovStartMeasure T x | T ∈ 𝒯}`. -/
theorem upperHitProb_eq_upperCondProb_markovStartMeasure (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (x : X) :
    upperHitProb 𝒯 A x =
      upperCondProb ((fun T : Matrix X X ℝ ↦ markovStartMeasure T x) '' 𝒯)
        (⋃ n : ℕ, {ω | ω n ∈ A}) {ω | ω 0 = x} ∧
    (x ∉ A →
      upperHitProb 𝒯 A x =
        upperCondProb ((fun T : Matrix X X ℝ ↦ markovStartMeasure T x) '' 𝒯)
          (⋃ n : ℕ, {ω | ω (n + 1) ∈ A}) {ω | ω 0 = x}) := by
  have hE₀ : MeasurableSet (⋃ n : ℕ, {ω : ℕ → X | ω n ∈ A}) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply n)
  have hE₁ : MeasurableSet (⋃ n : ℕ, {ω : ℕ → X | ω (n + 1) ∈ A}) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply (n + 1))
  refine ⟨?_, fun hx ↦ ?_⟩
  · rw [upperCondProb_eq_sSup_cond_toReal _ hE₀, Set.image_image, upperHitProb_apply]
    congr 1; ext r; simp only [mem_image]
    exact ⟨fun ⟨T, hT, hr⟩ ↦ ⟨T, hT, by
        rwa [← (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).1,
          ← hitProb_eq_processHitProb_markovStartMeasure]⟩,
      fun ⟨T, hT, hr⟩ ↦ ⟨T, hT, by
        rwa [hitProb_eq_processHitProb_markovStartMeasure,
          (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).1]⟩⟩
  · rw [upperCondProb_eq_sSup_cond_toReal _ hE₁, Set.image_image, upperHitProb_apply]
    congr 1; ext r; simp only [mem_image]
    exact ⟨fun ⟨T, hT, hr⟩ ↦ ⟨T, hT, by
        rwa [← (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).2 hx,
          ← hitProb_eq_processHitProb_markovStartMeasure]⟩,
      fun ⟨T, hT, hr⟩ ↦ ⟨T, hT, by
        rwa [hitProb_eq_processHitProb_markovStartMeasure,
          (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).2 hx]⟩⟩

end MeasurableBridge

end UpperHitProbEnvelope

/-! ### 2. Non-upper-reaching states `nonUpperReach` and intersection formula (§3.3) -/

section NonUpperReachDefs

variable {X : Type*} [Fintype X]

/-- The set `𝒲_𝒯 = {x ∈ Aᶜ | ¬ UpperReaches 𝒯 A x}` of states outside `A` from which `A` is not
upper reachable. -/
def nonUpperReach (𝒯 : Set (Matrix X X ℝ)) (A : Set X) : Set X :=
  {x ∈ Aᶜ | ¬ UpperReaches 𝒯 A x}

theorem nonUpperReach_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    nonUpperReach 𝒯 A = {x ∈ Aᶜ | ¬ UpperReaches 𝒯 A x} := rfl

@[simp, grind =] theorem mem_nonUpperReach_iff {𝒯 : Set (Matrix X X ℝ)} {A : Set X} {x : X} :
    x ∈ nonUpperReach 𝒯 A ↔ x ∈ Aᶜ ∧ ¬ UpperReaches 𝒯 A x := Iff.rfl

/-- Every state in `nonUpperReach 𝒯 A` lies in `Aᶜ`. -/
theorem nonUpperReach_subset_compl (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    nonUpperReach 𝒯 A ⊆ Aᶜ := fun _ hx ↦ hx.1

end NonUpperReachDefs

section NonUpperReachIntersection

variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma mulVec_pow_le_upperTransOp_iterate {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (g : X → ℝ) (n : ℕ) (x : X) :
    ((T ^ n) *ᵥ g) x ≤ ((upperTransOp 𝒯)^[n] g) x := by
  have _ : Nonempty X := ⟨x⟩
  have hU : IsUpperTransitionOp (upperTransOp 𝒯) := isUpperTransitionOp_upperTransOp h𝒯 ⟨T, hT⟩
  have hiter : ∀ k : ℕ, (T ^ k) *ᵥ g ≤ (upperTransOp 𝒯)^[k] g := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, Function.iterate_succ', Function.comp_apply]
      exact (mulVec_le_upperTransOp h𝒯 hT _).trans (hU.mono ih)
  exact hiter n x

/-- For any `T ∈ 𝒯` in a set of row-stochastic matrices `𝒯`, `nonUpperReach 𝒯 A ⊆ nonReachSet T A`.
-/
theorem nonUpperReach_subset_nonReachSet {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (A : Set X) :
    nonUpperReach 𝒯 A ⊆ nonReachSet T A := by
  intro x hx; rw [mem_nonUpperReach_iff] at hx
  rw [mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero (h𝒯 hT)]
  refine ⟨hx.1, fun n ↦ ?_⟩
  have hnn : 0 ≤ ((T ^ n) *ᵥ A.indicator 1) x :=
    Matrix.nonneg_mulVec_of_mem_rowStochastic ((Matrix.rowStochastic ℝ X).pow_mem (h𝒯 hT) n)
      (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) x
  exact le_antisymm (not_lt.mp fun hpos ↦ hx.2 (upperReaches_iff.mpr
    ⟨n, lt_of_lt_of_le hpos (mulVec_pow_le_upperTransOp_iterate h𝒯 hT _ n x)⟩)) hnn

/-- On a credal Markov set `𝒯`, `nonUpperReach 𝒯 A` equals `⋂ T ∈ 𝒯, nonReachSet T A`. -/
theorem IsCredalMarkovSet.nonUpperReach_eq_biInter_nonReachSet {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    nonUpperReach 𝒯 A = ⋂ T ∈ 𝒯, nonReachSet T A := by
  refine Subset.antisymm (subset_iInter₂ fun T hT ↦
    nonUpperReach_subset_nonReachSet h𝒯.subset_rowStochastic hT A) fun x hx ↦ ?_
  rw [mem_iInter₂] at hx; obtain ⟨T₀, hT₀⟩ := h𝒯.nonempty
  rw [mem_nonUpperReach_iff, h𝒯.upperReaches_iff_exists_mem_pow_pos]
  refine ⟨(mem_nonReachSet_iff.mp (hx T₀ hT₀)).1, fun ⟨n, T, hT, hpos⟩ ↦ hpos.ne' ?_⟩
  exact ((mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero (h𝒯.subset_rowStochastic hT)).mp
    (hx T hT)).2 n

end NonUpperReachIntersection

/-! ### 3. Starting matrices for upper hitting probabilities (§5.2.2) -/

section StartingMatrices

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
private lemma mulVec_singleton_indicator_one (M : Matrix X X ℝ) (y x : X) :
    (M *ᵥ ({y} : Set X).indicator 1) x = M x y := by
  classical simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- On a credal Markov set `𝒯`, if `T₁ ∈ 𝒯` has positive transition weights on every edge with
positive one-step upper probability, then `nonReachSet T₁ A = nonUpperReach 𝒯 A`. -/
theorem IsCredalMarkovSet.nonReachSet_eq_nonUpperReach_of_pos_iff {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {T₁ : Matrix X X ℝ} (hT₁ : T₁ ∈ 𝒯)
    (hpos : ∀ x y : X, 0 < T₁ x y ↔ 0 < upperTransOp 𝒯 (({y} : Set X).indicator 1) x)
    (A : Set X) :
    nonReachSet T₁ A = nonUpperReach 𝒯 A := by
  refine Subset.antisymm ?_ (nonUpperReach_subset_nonReachSet h𝒯.subset_rowStochastic hT₁ A)
  rw [h𝒯.nonUpperReach_eq_biInter_nonReachSet]; intro x hx₁; rw [mem_iInter₂]; intro T hT
  rw [mem_nonReachSet_iff] at hx₁ ⊢
  refine ⟨hx₁.1, fun y hyA hreach ↦ hx₁.2 y hyA ?_⟩
  rw [simpleReaches_def] at hreach ⊢; obtain ⟨n, γ, h0, hlast, hinj, hstep⟩ := hreach
  refine ⟨n, γ, h0, hlast, hinj, fun k ↦ (hpos _ _).mpr ?_⟩
  have hle := mulVec_le_upperTransOp h𝒯.subset_rowStochastic hT
    (({γ k.succ} : Set X).indicator 1) (γ k.castSucc)
  rw [mulVec_singleton_indicator_one] at hle; exact (hstep k).trans_le hle

/-- Every credal Markov set `𝒯` contains a matrix `T₁ ∈ 𝒯` whose `x`-th row lies in the relative
interior `intrinsicInterior ℝ (rowCredal 𝒯 x)` for every state `x : X`. -/
theorem IsCredalMarkovSet.exists_mem_forall_row_mem_intrinsicInterior {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) :
    ∃ T₁ ∈ 𝒯, ∀ x : X, T₁ x ∈ intrinsicInterior ℝ (rowCredal 𝒯 x) := by
  have hex : ∀ x : X, ∃ F ∈ 𝒯, F x ∈ intrinsicInterior ℝ (rowCredal 𝒯 x) := fun x ↦ by
    obtain ⟨r, hr⟩ := (h𝒯.nonempty_rowCredal x).intrinsicInterior (h𝒯.convex_rowCredal x)
    obtain ⟨F, hF, rfl⟩ := mem_rowCredal_iff.mp (intrinsicInterior_subset hr)
    exact ⟨F, hF, hr⟩
  choose F hF_mem hF_int using hex
  refine ⟨Matrix.of fun x y ↦ F x x y, h𝒯.hasSSR F hF_mem, fun x ↦ ?_⟩
  have hrow : (Matrix.of fun u v ↦ F u u v) x = F x x := by ext y; rfl
  rw [hrow]; exact hF_int x

/-- If `T₁ ∈ 𝒯` has `T₁ x ∈ intrinsicInterior ℝ (rowCredal 𝒯 x)` for all `x : X`, then
`0 < T₁ x y ↔ 0 < upperTransOp 𝒯 (({y}).indicator 1) x` and `nonReachSet T₁ A = nonUpperReach 𝒯 A`.
-/
theorem IsCredalMarkovSet.pos_iff_upperTransOp_pos_of_mem_intrinsicInterior
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) {T₁ : Matrix X X ℝ} (hT₁ : T₁ ∈ 𝒯)
    (hint : ∀ x : X, T₁ x ∈ intrinsicInterior ℝ (rowCredal 𝒯 x)) (A : Set X) :
    (∀ x y : X, 0 < T₁ x y ↔ 0 < upperTransOp 𝒯 (({y} : Set X).indicator 1) x) ∧
      nonReachSet T₁ A = nonUpperReach 𝒯 A := by
  have hiff : ∀ x y : X, 0 < T₁ x y ↔ 0 < upperTransOp 𝒯 (({y} : Set X).indicator 1) x := by
    intro x y; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hle := mulVec_le_upperTransOp h𝒯.subset_rowStochastic hT₁
        (({y} : Set X).indicator 1) x
      rw [mulVec_singleton_indicator_one] at hle; exact h.trans_le hle
    · rw [upperTransOp_apply] at h
      obtain ⟨_, ⟨S, hS, rfl⟩, hS_pos⟩ := (lt_csSup_iff
        (bddAbove_image_mulVec_of_subset_rowStochastic h𝒯.subset_rowStochastic _ x)
        (h𝒯.nonempty.image _)).mp h
      dsimp only at hS_pos; rw [mulVec_singleton_indicator_one] at hS_pos
      have hT₁_nn : 0 ≤ T₁ x y := Matrix.nonneg_of_mem_rowStochastic (h𝒯.subset_rowStochastic hT₁)
      by_contra hnot_pos
      have hT₁_zero : T₁ x y = 0 := le_antisymm (not_lt.mp hnot_pos) hT₁_nn
      let C : Set (X → ℝ) := rowCredal 𝒯 x
      obtain ⟨rA, hrA_int, hrA_coe⟩ := mem_intrinsicInterior.mp (hint x)
      have hs_aff : S x ∈ affineSpan ℝ C :=
        subset_affineSpan ℝ C (mem_rowCredal_iff.mpr ⟨S, hS, rfl⟩)
      have hr_aff : T₁ x ∈ affineSpan ℝ C := hrA_coe ▸ rA.2
      let γ : ℝ → affineSpan ℝ C := fun t ↦
        ⟨AffineMap.lineMap (S x) (T₁ x) t, AffineMap.lineMap_mem t hs_aff hr_aff⟩
      have hγ_cont : Continuous γ := by
        refine Continuous.subtype_mk ?_ _
        have hfn : ⇑(AffineMap.lineMap (S x) (T₁ x)) = fun t : ℝ ↦ (1 - t) • S x + t • T₁ x :=
          funext fun t ↦ AffineMap.lineMap_apply_module (S x) (T₁ x) t
        rw [hfn]; fun_prop
      have hγ1 : γ 1 = rA := Subtype.ext (by simp [γ, hrA_coe])
      have hnhds : γ ⁻¹' interior ((↑) ⁻¹' C : Set (affineSpan ℝ C)) ∈ 𝓝 (1 : ℝ) :=
        hγ_cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hγ1.symm ▸ hrA_int))
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hnhds
      let t₀ : ℝ := 1 + δ / 2
      have ht₀_ball : t₀ ∈ Metric.ball (1 : ℝ) δ := by
        rw [Metric.mem_ball, Real.dist_eq, show t₀ - 1 = δ / 2 by ring,
          abs_of_pos (half_pos hδ_pos)]
        linarith
      have hmemC : (γ t₀ : X → ℝ) ∈ C := Set.mem_preimage.mp (interior_subset (hδ_ball ht₀_ball))
      obtain ⟨M, hM, hM_eq⟩ := mem_rowCredal_iff.mp hmemC
      have hMy_nn : 0 ≤ (γ t₀ : X → ℝ) y :=
        hM_eq ▸ Matrix.nonneg_of_mem_rowStochastic (h𝒯.subset_rowStochastic hM)
      have hval : (γ t₀ : X → ℝ) y = (1 - t₀) * S x y + t₀ * T₁ x y := by
        change AffineMap.lineMap (S x) (T₁ x) t₀ y = _
        rw [AffineMap.lineMap_apply_module]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hval, hT₁_zero, mul_zero, add_zero] at hMy_nn
      linarith [mul_neg_of_neg_of_pos (show 1 - t₀ < 0 by dsimp [t₀]; linarith) hS_pos]
  exact ⟨hiff, h𝒯.nonReachSet_eq_nonUpperReach_of_pos_iff hT₁ hiff A⟩

/-- Every credal Markov set `𝒯` contains a starting matrix `T₁ ∈ 𝒯` satisfying
`0 < T₁ x y ↔ 0 < upperTransOp 𝒯 (({y}).indicator 1) x` and `nonReachSet T₁ A = nonUpperReach 𝒯 A`.
-/
theorem IsCredalMarkovSet.exists_mem_pos_iff_upperTransOp_pos {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    ∃ T₁ ∈ 𝒯,
      (∀ x y : X, 0 < T₁ x y ↔ 0 < upperTransOp 𝒯 (({y} : Set X).indicator 1) x) ∧
      nonReachSet T₁ A = nonUpperReach 𝒯 A := by
  obtain ⟨T₁, hT₁, hint⟩ := h𝒯.exists_mem_forall_row_mem_intrinsicInterior
  exact ⟨T₁, hT₁, h𝒯.pos_iff_upperTransOp_pos_of_mem_intrinsicInterior hT₁ hint A⟩

private noncomputable def urBfsSeq (𝒯 : Set (Matrix X X ℝ)) (A : Set X) : ℕ → Set X
  | 0 => A
  | k + 1 => urBfsSeq 𝒯 A k ∪ {x | 0 < upperTransOp 𝒯 ((urBfsSeq 𝒯 A k).indicator 1) x}

omit [DecidableEq X] in
private lemma urBfsSeq_mono (𝒯 : Set (Matrix X X ℝ)) (A : Set X) : Monotone (urBfsSeq 𝒯 A) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

omit [DecidableEq X] in
private lemma exists_urBfsSeq_eq_succ (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    ∃ k ≤ Fintype.card X, urBfsSeq 𝒯 A k = urBfsSeq 𝒯 A (k + 1) := by
  classical
  by_contra! hne
  have hcard : ∀ m ≤ Fintype.card X + 1, m ≤ (urBfsSeq 𝒯 A m).toFinset.card := fun m hm ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      refine Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hm)) (Finset.card_lt_card ?_))
      rw [Set.toFinset_ssubset_toFinset]
      exact ssubset_of_subset_of_ne (urBfsSeq_mono 𝒯 A (Nat.le_succ m))
        (hne m (Nat.le_of_succ_le_succ hm))
  have := (hcard (Fintype.card X + 1) le_rfl).trans (Finset.card_le_univ _)
  omega

/-- Every credal Markov set `𝒯` contains an extreme point `T₁ ∈ 𝒯.extremePoints ℝ` such that
`nonReachSet T₁ A = nonUpperReach 𝒯 A`. -/
theorem IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonUpperReach
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    ∃ T₁ ∈ 𝒯.extremePoints ℝ, nonReachSet T₁ A = nonUpperReach 𝒯 A := by
  classical
  obtain ⟨K, -, hK_eq⟩ := exists_urBfsSeq_eq_succ 𝒯 A
  let S : Set X := urBfsSeq 𝒯 A K
  have hA_sub_S : A ⊆ S := urBfsSeq_mono 𝒯 A (Nat.zero_le K)
  obtain ⟨E₀, hE₀_ext, -⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp 0
  choose E hE_ext hE_eq using fun k : ℕ ↦
    h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp ((urBfsSeq 𝒯 A k).indicator 1)
  let rowChoice : X → Matrix X X ℝ := fun x ↦
    if hx : x ∈ S \ A then E (Nat.find (⟨K, hx.1⟩ : ∃ m : ℕ, x ∈ urBfsSeq 𝒯 A m) - 1) else E₀
  let T₁ : Matrix X X ℝ := Matrix.of fun x y ↦ rowChoice x x y
  have hT₁_ext : T₁ ∈ 𝒯.extremePoints ℝ := by
    rw [extremePoints_eq_pi_rowCredal h𝒯.hasSSR]; intro x _
    have hrow : T₁ x = (rowChoice x) x := by ext y; rfl
    rw [hrow]
    by_cases hx : x ∈ S \ A
    · simp only [rowChoice, hx, ↓reduceDIte]
      exact (extremePoints_eq_pi_rowCredal h𝒯.hasSSR ▸
        hE_ext (Nat.find (⟨K, hx.1⟩ : ∃ m : ℕ, x ∈ urBfsSeq 𝒯 A m) - 1)) x (mem_univ x)
    · simp only [rowChoice, hx, ↓reduceDIte]
      exact (extremePoints_eq_pi_rowCredal h𝒯.hasSSR ▸ hE₀_ext) x (mem_univ x)
  refine ⟨T₁, hT₁_ext, Subset.antisymm ?_
    (nonUpperReach_subset_nonReachSet h𝒯.subset_rowStochastic (extremePoints_subset hT₁_ext) A)⟩
  have hreach_S : ∀ k ≤ K, ∀ x ∈ urBfsSeq 𝒯 A k, ∃ y ∈ A, SimpleReaches T₁ x y := by
    intro k; induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkK x hxk
      by_cases hxA : x ∈ A
      · exact ⟨x, hxA, .refl T₁ x⟩
      · have hxSA : x ∈ S \ A := ⟨urBfsSeq_mono 𝒯 A hkK hxk, hxA⟩
        let hex : ∃ m : ℕ, x ∈ urBfsSeq 𝒯 A m := ⟨K, hxSA.1⟩
        let m := Nat.find hex
        have hm_spec : x ∈ urBfsSeq 𝒯 A m := Nat.find_spec hex
        have hm_le_k : m ≤ k := Nat.find_min' hex hxk
        have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by
          rw [hm0] at hm_spec; exact hxA hm_spec
        let j := m - 1
        have hmj : j + 1 = m := Nat.sub_add_cancel hm_pos
        have hj_lt_k : j < k := by omega
        have hx_not_j : x ∉ urBfsSeq 𝒯 A j := Nat.find_min hex (by omega)
        have hup_pos : 0 < upperTransOp 𝒯 ((urBfsSeq 𝒯 A j).indicator 1) x :=
          (hmj ▸ hm_spec).resolve_left hx_not_j
        have hT₁_row : T₁ x = E j x := by
          ext y; dsimp only [T₁, rowChoice, Matrix.of_apply]; rw [dite_eq_left hxSA]
        have hmul_pos : 0 < (T₁ *ᵥ (urBfsSeq 𝒯 A j).indicator 1) x := by
          change 0 < T₁ x ⬝ᵥ _; rw [hT₁_row]; change 0 < (E j *ᵥ _) x; rwa [congrFun (hE_eq j) x]
        have hT₁_nn : ∀ u v, 0 ≤ T₁ u v := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic
          (h𝒯.subset_rowStochastic (extremePoints_subset hT₁_ext))
        obtain ⟨z, -, hz_prod⟩ := (Finset.sum_pos_iff_of_nonneg fun u _ ↦
          mul_nonneg (hT₁_nn x u) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)).mp hmul_pos
        have hz_mem : z ∈ urBfsSeq 𝒯 A j := by
          by_contra hz_not; simp [Set.indicator_of_notMem hz_not] at hz_prod
        have hT₁xz : 0 < T₁ x z := by simpa [Set.indicator_of_mem hz_mem] using hz_prod
        obtain ⟨y, hyA, hzy⟩ := ih j hj_lt_k (hj_lt_k.le.trans hkK) z hz_mem
        exact ⟨y, hyA, ((simpleReaches_iff_reflTransGen T₁ x z).mpr (.single hT₁xz)).trans hzy⟩
  have hcompl_S : Sᶜ ⊆ nonUpperReach 𝒯 A := by
    rw [h𝒯.nonUpperReach_eq_biInter_nonReachSet]; intro x hx_notS; rw [mem_iInter₂]; intro T hT
    have hT_stoch := h𝒯.subset_rowStochastic hT
    have hT_nn : ∀ u v, 0 ≤ T u v := fun _ _ ↦ Matrix.nonneg_of_mem_rowStochastic hT_stoch
    have hTS_zero : ∀ z ∉ S, ∀ w ∈ S, T z w = 0 := fun z hz w hw ↦ by
      have hz_not_succ : z ∉ urBfsSeq 𝒯 A (K + 1) := by rwa [← hK_eq]
      have hup_le : upperTransOp 𝒯 (S.indicator 1) z ≤ 0 :=
        not_lt.mp fun hpos ↦ hz_not_succ (Or.inr hpos)
      have hsum0 : (T *ᵥ S.indicator 1) z = 0 := le_antisymm
        ((mulVec_le_upperTransOp h𝒯.subset_rowStochastic hT (S.indicator 1) z).trans hup_le)
        (Matrix.nonneg_mulVec_of_mem_rowStochastic hT_stoch
          (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u) z)
      simpa [Set.indicator_of_mem hw] using (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
        mul_nonneg (hT_nn z u) (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u)).mp
          hsum0 w (Finset.mem_univ w)
    have hpow_S : ∀ (n : ℕ) (z : X), z ∉ S → ((T ^ n) *ᵥ S.indicator 1) z = 0 := fun n ↦ by
      induction n with
      | zero => intro z hz; simp [Set.indicator_of_notMem hz]
      | succ n ih =>
        intro z hz; rw [pow_succ', ← Matrix.mulVec_mulVec]; refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hw : w ∈ S <;> [simp [hTS_zero z hz w hw]; rw [ih w hw, mul_zero]]
    rw [mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero hT_stoch]
    refine ⟨fun hxA ↦ hx_notS (hA_sub_S hxA), fun n ↦ ?_⟩
    have hTn_stoch := (Matrix.rowStochastic ℝ X).pow_mem hT_stoch n
    have hA_le_S : (A.indicator 1 : X → ℝ) ≤ S.indicator 1 :=
      Set.indicator_le_indicator_of_subset hA_sub_S (fun _ ↦ zero_le_one)
    have hsub := Matrix.nonneg_mulVec_of_mem_rowStochastic hTn_stoch (sub_nonneg.mpr hA_le_S) x
    rw [Matrix.mulVec_sub, Pi.sub_apply, hpow_S n x hx_notS] at hsub
    exact le_antisymm (by linarith) (Matrix.nonneg_mulVec_of_mem_rowStochastic hTn_stoch
      (fun u ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) u) x)
  intro x hxC; refine hcompl_S fun hxS ↦ ?_
  obtain ⟨y, hyA, hxy⟩ := hreach_S K le_rfl x hxS
  exact (mem_nonReachSet_iff.mp hxC).2 y hyA hxy

end StartingMatrices

/-! ### 4. Tiebreaking step, monotone comparison, and Bellman characterization (§3.3, §4.2) -/

section TiebreakAndMonotoneStep

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- One-step tiebreaking inclusion: if `T` and `T'` are row-stochastic matrices satisfying
`T *ᵥ hitProb T A ≤ T' *ᵥ hitProb T A` and preserving every row `T x` that already attains
`(T' *ᵥ hitProb T A) x`, then `nonReachSet T' A ⊆ nonReachSet T A`. -/
theorem nonReachSet_subset_of_mulVec_hitProb_le_and_tiebreak {T T' : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) (hT' : T' ∈ Matrix.rowStochastic ℝ X) {A : Set X}
    (hle : T *ᵥ hitProb T A ≤ T' *ᵥ hitProb T A)
    (htie : ∀ x : X, (T *ᵥ hitProb T A) x = (T' *ᵥ hitProb T A) x → T' x = T x) :
    nonReachSet T' A ⊆ nonReachSet T A := by
  let p := hitProb T A
  suffices hreach : ∀ (N : ℕ) (x : X),
      (Finset.univ.filter fun w : X ↦ p x < p w).card = N →
      x ∉ nonReachSet T A → x ∉ nonReachSet T' A by
    intro x hx'; by_contra hx; exact hreach _ x rfl hx hx'
  intro N; induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro x hcard hx
    by_cases hxA : x ∈ A
    · exact fun hx' ↦ (nonReachSet_subset_compl T' A hx') hxA
    · obtain ⟨m, γ, hm1, h0, hlast, _, hstep⟩ :=
        exists_simplePath_hitProb_monotone hT ⟨hxA, hx⟩
      have hp_mono : ∀ i : Fin (m + 1), p x ≤ p (γ i) := by
        intro ⟨i, hi⟩; induction i with
        | zero => simp [h0]
        | succ i ihi => exact (ihi (by omega)).trans (hstep ⟨i, by omega⟩).2
      by_cases hall : ∀ k : Fin m, (T *ᵥ p) (γ k.castSucc) = (T' *ᵥ p) (γ k.castSucc)
      · have hchain : ∀ j : Fin (m + 1), Relation.ReflTransGen T'.supportDigraph.Adj x (γ j) := by
          intro ⟨j, hj⟩; induction j with
          | zero => simp only [Fin.zero_eta, h0]; exact .refl
          | succ j ihj =>
            let kj : Fin m := ⟨j, by omega⟩
            have hrow := congrFun (htie (γ kj.castSucc) (hall kj)) (γ kj.succ)
            exact (ihj (by omega)).tail ((Matrix.supportDigraph_adj _ _ _).mpr
              (hrow.symm ▸ (hstep kj).1))
        exact fun hx' ↦ (mem_nonReachSet_iff.mp hx').2 (γ (Fin.last m)) hlast
          ((simpleReaches_iff_reflTransGen T' x _).mpr (hchain (Fin.last m)))
      · push Not at hall; obtain ⟨k0, hk0⟩ := hall
        let bad := Finset.univ.filter fun k : Fin m ↦
          (T *ᵥ p) (γ k.castSucc) ≠ (T' *ᵥ p) (γ k.castSucc)
        have hbad_ne : bad.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ k0, hk0⟩⟩
        let kstar : Fin m := bad.min' hbad_ne
        have hkstar_lt : kstar.1 < m := kstar.2
        have hkstar_ne : (T *ᵥ p) (γ kstar.castSucc) ≠ (T' *ᵥ p) (γ kstar.castSucc) :=
          (Finset.mem_filter.mp (Finset.min'_mem bad hbad_ne)).2
        have hkstar_min : ∀ j : Fin m, j < kstar →
            (T *ᵥ p) (γ j.castSucc) = (T' *ᵥ p) (γ j.castSucc) := fun j hj ↦ by
          by_contra hj_ne
          exact not_le_of_gt hj
            (Finset.min'_le bad j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ne⟩))
        let u : X := γ kstar.castSucc
        have hxu : SimpleReaches T' x u := by
          rw [simpleReaches_iff_reflTransGen]
          have hpref : ∀ (t : ℕ) (ht : t ≤ kstar.1),
              Relation.ReflTransGen T'.supportDigraph.Adj x (γ ⟨t, by omega⟩) := fun t ↦ by
            induction t with
            | zero => intro _; simp only [Fin.zero_eta, h0]; exact .refl
            | succ t iht =>
              intro ht; have ht_lt : t < kstar.1 := Nat.lt_of_succ_le ht
              let jt : Fin m := ⟨t, ht_lt.trans hkstar_lt⟩
              have hrow := congrFun (htie (γ jt.castSucc) (hkstar_min jt (Fin.mk_lt_mk.mpr ht_lt)))
                (γ jt.succ)
              exact (iht ht_lt.le).tail ((Matrix.supportDigraph_adj _ _ _).mpr
                (hrow.symm ▸ (hstep jt).1))
          exact hpref kstar.1 le_rfl
        by_cases huA : u ∈ A
        · exact fun hx' ↦ (mem_nonReachSet_iff.mp hx').2 u huA hxu
        · have hpu_lt : p u < (T' *ᵥ p) u :=
            (hitProb_apply_of_notMem hT huA).trans_lt (lt_of_le_of_ne (hle u) hkstar_ne)
          have hex_z : ∃ z : X, 0 < T' u z ∧ p u < p z := by
            by_contra! hall_le
            have hsum_le : (T' *ᵥ p) u ≤ p u := calc
              (T' *ᵥ p) u ≤ ∑ z : X, T' u z * p u := Finset.sum_le_sum fun z _ ↦ by
                  rcases eq_or_lt_of_le (Matrix.nonneg_of_mem_rowStochastic hT' (i := u) (j := z))
                    with h0 | hpos
                  · simp [← h0]
                  · exact mul_le_mul_of_nonneg_left (hall_le z hpos) hpos.le
              _ = p u := by
                  rw [← Finset.sum_mul, Matrix.sum_row_of_mem_rowStochastic hT' u, one_mul]
            exact not_lt_of_ge hsum_le hpu_lt
          obtain ⟨z, hT'uz, hpuz⟩ := hex_z
          have hp_xz : p x < p z := (hp_mono kstar.castSucc).trans_lt hpuz
          have hz_notC : z ∉ nonReachSet T A :=
            (hitProb_pos_iff_notMem_nonReachSet hT).mp ((hitProb_mem_Icc T A x).1.trans_lt hp_xz)
          have hcard_lt : (Finset.univ.filter fun w : X ↦ p z < p w).card < N := by
            rw [← hcard]; refine Finset.card_lt_card ⟨fun w hw ↦ ?_, fun hsub ↦ ?_⟩
            · rw [Finset.mem_filter] at hw ⊢; exact ⟨hw.1, hp_xz.trans hw.2⟩
            · exact lt_irrefl (p z) (Finset.mem_filter.mp
                (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hp_xz⟩))).2
          have hz_notC' : z ∉ nonReachSet T' A := ih _ hcard_lt z rfl hz_notC
          have hxz : SimpleReaches T' x z := hxu.trans
            ((simpleReaches_iff_reflTransGen T' u z).mpr
              (.single ((Matrix.supportDigraph_adj T' u z).mpr hT'uz)))
          by_cases hzA : z ∈ A
          · exact fun hx' ↦ (mem_nonReachSet_iff.mp hx').2 z hzA hxz
          · have hex_y : ∃ y ∈ A, SimpleReaches T' z y := by
              by_contra! hnone; exact hz_notC' (mem_nonReachSet_iff.mpr ⟨hzA, hnone⟩)
            obtain ⟨y, hyA, hzy⟩ := hex_y
            exact fun hx' ↦ (mem_nonReachSet_iff.mp hx').2 y hyA (hxz.trans hzy)

/-- Monotone hitting-probability comparison: if `T` and `T'` are row-stochastic matrices with
`nonReachSet T' A ⊆ nonReachSet T A` and `(T *ᵥ hitProb T A) x ≤ (T' *ᵥ hitProb T A) x` for all
`x ∈ Aᶜ \ nonReachSet T A`, then `hitProb T A ≤ hitProb T' A`. -/
theorem hitProb_le_of_nonReachSet_subset_and_mulVec_le {T T' : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) (hT' : T' ∈ Matrix.rowStochastic ℝ X) {A : Set X}
    (hsub : nonReachSet T' A ⊆ nonReachSet T A)
    (hle : ∀ x ∈ Aᶜ \ nonReachSet T A, (T *ᵥ hitProb T A) x ≤ (T' *ᵥ hitProb T A) x) :
    hitProb T A ≤ hitProb T' A := by
  classical
  let S := nonReachSet T A
  have hu_le : vecRestrict (Aᶜ \ S) (hitProb T A) ≤
      matRestrict (Aᶜ \ S) T' *ᵥ vecRestrict (Aᶜ \ S) (hitProb T A) +
        vecRestrict (Aᶜ \ S) (T' *ᵥ A.indicator 1) := by
    rw [← vecRestrict_mulVec_eq_matRestrict_add T' (nonReachSet_subset_compl T A)
      (fun _ hx ↦ hitProb_eq_one_of_mem T hx)
      (fun _ hx ↦ (hitProb_eq_zero_iff_mem_nonReachSet hT).mpr hx)]
    intro x; rw [vecRestrict_apply, vecRestrict_apply, hitProb_apply_of_notMem hT x.2.1]
    exact hle x.1 x.2
  have hv_ge : matRestrict (Aᶜ \ S) T' *ᵥ vecRestrict (Aᶜ \ S) (hitProb T' A) +
      vecRestrict (Aᶜ \ S) (T' *ᵥ A.indicator 1) ≤ vecRestrict (Aᶜ \ S) (hitProb T' A) := by
    intro x
    rw [Pi.add_apply, vecRestrict_apply, vecRestrict_apply, hitProb_apply_of_notMem hT' x.2.1,
      ← opRestrict_mulVec_eq_matRestrict, opRestrict_apply, ← Pi.add_apply, ← Matrix.mulVec_add]
    have hpt_ge : vecExtend (Aᶜ \ S) (vecRestrict (Aᶜ \ S) (hitProb T' A)) + A.indicator 1 ≤
        hitProb T' A := fun y ↦ by
      rw [vecExtend_vecRestrict]
      by_cases hyA : y ∈ A
      · simp [hyA, show y ∉ Aᶜ \ S from fun h ↦ h.1 hyA, hitProb_eq_one_of_mem T' hyA]
      · by_cases hyS : y ∈ S
        · simp [hyA, show y ∉ Aᶜ \ S from fun h ↦ h.2 hyS, (hitProb_mem_Icc T' A y).1]
        · simp [hyA, show y ∈ Aᶜ \ S from ⟨hyA, hyS⟩]
    have hdiff := Matrix.nonneg_mulVec_of_mem_rowStochastic hT' (sub_nonneg.mpr hpt_ge) x.1
    rw [Matrix.mulVec_sub, Pi.sub_apply] at hdiff; linarith
  have hres_le : vecRestrict (Aᶜ \ S) (hitProb T A) ≤ vecRestrict (Aᶜ \ S) (hitProb T' A) :=
    (le_inv_one_sub_matRestrict_mulVec_of_le hT' hsub hu_le).trans
      (inv_one_sub_matRestrict_mulVec_le_of_le hT' hsub hv_ge)
  intro x; by_cases hxA : x ∈ A
  · rw [hitProb_eq_one_of_mem T hxA, hitProb_eq_one_of_mem T' hxA]
  · by_cases hxS : x ∈ S
    · rw [(hitProb_eq_zero_iff_mem_nonReachSet hT).mpr hxS]; exact (hitProb_mem_Icc T' A x).1
    · exact hres_le ⟨x, hxA, hxS⟩

/-- Specialization of `hitProb_le_of_nonReachSet_subset_and_mulVec_le` when
`nonReachSet T' A = nonReachSet T A` and `T *ᵥ hitProb T A ≤ T' *ᵥ hitProb T A`. -/
theorem hitProb_le_of_nonReachSet_eq_and_mulVec_le {T T' : Matrix X X ℝ}
    (hT : T ∈ Matrix.rowStochastic ℝ X) (hT' : T' ∈ Matrix.rowStochastic ℝ X) {A : Set X}
    (heq : nonReachSet T' A = nonReachSet T A) (hle : T *ᵥ hitProb T A ≤ T' *ᵥ hitProb T A) :
    hitProb T A ≤ hitProb T' A :=
  hitProb_le_of_nonReachSet_subset_and_mulVec_le hT hT' heq.subset fun x _ ↦ hle x

end TiebreakAndMonotoneStep

section UpperBellmanCharacterization

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- On a credal Markov set `𝒯`, `upperHitProb 𝒯 A x = 1` for every `x ∈ A`. -/
theorem IsCredalMarkovSet.upperHitProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ A) :
    upperHitProb 𝒯 A x = 1 :=
  Papers.arxiv_2512_16696.upperHitProb_eq_one_of_mem h𝒯.nonempty hx

/-- On a credal Markov set `𝒯`, `upperHitProb 𝒯 A x = 0` for every `x ∈ nonUpperReach 𝒯 A`. -/
theorem IsCredalMarkovSet.upperHitProb_eq_zero_of_mem_nonUpperReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ nonUpperReach 𝒯 A) :
    upperHitProb 𝒯 A x = 0 := by
  refine le_antisymm (csSup_le (h𝒯.nonempty.image _) ?_) (upperHitProb_mem_Icc h𝒯.nonempty A x).1
  rintro _ ⟨T, hT, rfl⟩
  exact ((hitProb_eq_zero_iff_mem_nonReachSet (h𝒯.subset_rowStochastic hT)).mpr
    (nonUpperReach_subset_nonReachSet h𝒯.subset_rowStochastic hT A hx)).le

/-- On a credal Markov set `𝒯`, `0 < upperHitProb 𝒯 A x` for every `x ∈ Aᶜ \ nonUpperReach 𝒯 A`.
-/
theorem IsCredalMarkovSet.upperHitProb_pos_of_mem_sdiff {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ Aᶜ \ nonUpperReach 𝒯 A) :
    0 < upperHitProb 𝒯 A x := by
  have hx_not_inter : x ∉ ⋂ T ∈ 𝒯, nonReachSet T A :=
    h𝒯.nonUpperReach_eq_biInter_nonReachSet A ▸ hx.2
  rw [mem_iInter₂] at hx_not_inter; push Not at hx_not_inter
  obtain ⟨T, hT, hx_notC⟩ := hx_not_inter
  exact lt_of_lt_of_le
    ((hitProb_pos_iff_notMem_nonReachSet (h𝒯.subset_rowStochastic hT)).mpr hx_notC)
    (hitProb_le_upperHitProb hT A x)

/-- On a credal Markov set `𝒯`, `0 < upperHitProb 𝒯 A x ≤ 1` for every
`x ∈ Aᶜ \ nonUpperReach 𝒯 A`. -/
theorem IsCredalMarkovSet.upperHitProb_pos_and_le_one_of_mem_sdiff {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ Aᶜ \ nonUpperReach 𝒯 A) :
    0 < upperHitProb 𝒯 A x ∧ upperHitProb 𝒯 A x ≤ 1 :=
  ⟨h𝒯.upperHitProb_pos_of_mem_sdiff hx, (upperHitProb_mem_Icc h𝒯.nonempty A x).2⟩

/-- On a credal Markov set `𝒯`, `upperHitProb 𝒯 A x = 0` iff `x ∈ nonUpperReach 𝒯 A`. -/
theorem IsCredalMarkovSet.upperHitProb_eq_zero_iff_mem_nonUpperReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} :
    upperHitProb 𝒯 A x = 0 ↔ x ∈ nonUpperReach 𝒯 A := by
  refine ⟨fun h0 ↦ ?_, h𝒯.upperHitProb_eq_zero_of_mem_nonUpperReach⟩
  have hxA : x ∈ Aᶜ := fun hxA ↦ by linarith [h𝒯.upperHitProb_eq_one_of_mem hxA]
  by_contra hxW; exact (h𝒯.upperHitProb_pos_of_mem_sdiff ⟨hxA, hxW⟩).ne' h0

/-- Superharmonic upper bound: any nonnegative vector `v : X → ℝ` satisfying
`A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 v ≤ v` dominates `upperHitProb 𝒯 A` pointwise. -/
theorem IsCredalMarkovSet.upperHitProb_le_of_superharmonic {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {v : X → ℝ} (hv0 : 0 ≤ v)
    (hsub : A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 v ≤ v) :
    upperHitProb 𝒯 A ≤ v := by
  intro x; refine csSup_le (h𝒯.nonempty.image _) ?_; rintro _ ⟨T, hT, rfl⟩
  refine hitProb_le_of_superharmonic (h𝒯.subset_rowStochastic hT) hv0
    (fun y hy ↦ ?_) (fun y hy ↦ ?_) x
  · have hy_le := hsub y
    simpa only [Pi.add_apply, Pi.mul_apply, Set.indicator_of_mem hy,
      Set.indicator_of_notMem (show y ∉ Aᶜ from not_notMem.mpr hy), Pi.one_apply, zero_mul,
      add_zero] using hy_le
  · have hy_le := hsub y; have hyc : y ∈ Aᶜ := hy
    simp only [Pi.add_apply, Pi.mul_apply, Set.indicator_of_notMem hy,
      Set.indicator_of_mem hyc, Pi.one_apply, one_mul, zero_add] at hy_le
    exact (mulVec_le_upperTransOp h𝒯.subset_rowStochastic hT v y).trans hy_le

/-- Monotone Bellman limit engine: if `T : ℕ → Matrix X X ℝ` in a credal Markov set `𝒯` and
`p : ℕ → X → ℝ` satisfy `p n = hitProb (T n) A`, `Monotone p`, and
`T (n + 1) *ᵥ p n = upperTransOp 𝒯 (p n)`, then `p` converges pointwise to `upperHitProb 𝒯 A` and
`upperHitProb 𝒯 A` solves the upper Bellman fixed-point equation. -/
theorem IsCredalMarkovSet.tendsto_upperHitProb_and_bellman_of_monotone {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ}
    (hT_mem : ∀ n : ℕ, T n ∈ 𝒯) (hp_hit : ∀ n : ℕ, p n = hitProb (T n) A) (hp_mono : Monotone p)
    (hT_succ_eq : ∀ n : ℕ, T (n + 1) *ᵥ p n = upperTransOp 𝒯 (p n)) :
    Tendsto p atTop (𝓝 (upperHitProb 𝒯 A)) ∧
      upperHitProb 𝒯 A = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 (upperHitProb 𝒯 A) := by
  cases isEmpty_or_nonempty X with
  | inl hEmpty =>
    refine ⟨?_, by ext x; exact IsEmpty.elim hEmpty x⟩
    rw [Subsingleton.elim p (fun _ ↦ upperHitProb 𝒯 A)]; exact tendsto_const_nhds
  | inr _ =>
    have hT_stoch : ∀ n : ℕ, T n ∈ Matrix.rowStochastic ℝ X :=
      fun n ↦ h𝒯.subset_rowStochastic (hT_mem n)
    let pstar : X → ℝ := fun x ↦ ⨆ n : ℕ, p n x
    have hbdd_coord : ∀ x : X, BddAbove (Set.range fun n : ℕ ↦ p n x) := fun x ↦
      ⟨1, by rintro _ ⟨n, rfl⟩; dsimp only; rw [hp_hit n]; exact (hitProb_mem_Icc (T n) A x).2⟩
    have htend_coord : ∀ x : X, Tendsto (fun n : ℕ ↦ p n x) atTop (𝓝 (pstar x)) :=
      fun x ↦ tendsto_atTop_ciSup (fun i j hij ↦ hp_mono hij x) (hbdd_coord x)
    have htend : Tendsto p atTop (𝓝 pstar) := tendsto_pi_nhds.mpr htend_coord
    have hpstar_le_upper : pstar ≤ upperHitProb 𝒯 A := fun x ↦
      ciSup_le fun n ↦ hp_hit n ▸ hitProb_le_upperHitProb (hT_mem n) A x
    have hpstar_nn : 0 ≤ pstar := fun x ↦ by
      have h0 : 0 ≤ p 0 x := by rw [hp_hit 0]; exact (hitProb_mem_Icc (T 0) A x).1
      exact h0.trans (le_ciSup (hbdd_coord x) 0)
    have hU : IsUpperTransitionOp (upperTransOp 𝒯) :=
      isUpperTransitionOp_upperTransOp h𝒯.subset_rowStochastic h𝒯.nonempty
    have hpstar_bell : pstar = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 pstar := by
      ext x; by_cases hxA : x ∈ A
      · have hp1 : ∀ n : ℕ, p n x = 1 := fun n ↦ by
          rw [hp_hit n]; exact hitProb_eq_one_of_mem (T n) hxA
        have hx1 : pstar x = 1 := tendsto_nhds_unique (htend_coord x)
          (by simpa only [hp1] using tendsto_const_nhds)
        simp [hxA, hx1]
      · have hxc : x ∈ Aᶜ := hxA
        simp only [Pi.add_apply, Pi.mul_apply, Set.indicator_of_notMem hxA,
          Set.indicator_of_mem hxc, Pi.one_apply, one_mul, zero_add]
        have hdiff_zero :
            Tendsto (fun n : ℕ ↦ p (n + 1) x - upperTransOp 𝒯 pstar x) atTop (𝓝 0) := by
          have hnorm1 : Tendsto (fun n : ℕ ↦ ‖p (n + 1) - p n‖) atTop (𝓝 0) := by
            simpa only [Function.comp_apply, sub_self, norm_zero] using
              ((htend.comp (tendsto_add_atTop_nat 1)).sub htend).norm
          have hnorm2 : Tendsto (fun n : ℕ ↦ ‖p n - pstar‖) atTop (𝓝 0) :=
            tendsto_iff_norm_sub_tendsto_zero.mp htend
          refine squeeze_zero_norm (fun n ↦ ?_) (by simpa using hnorm1.add hnorm2)
          rw [Real.norm_eq_abs]
          have hp_succ : p (n + 1) x = (T (n + 1) *ᵥ p (n + 1)) x := by
            rw [hp_hit (n + 1)]; exact hitProb_apply_of_notMem (hT_stoch (n + 1)) hxA
          have hstep1 : |(T (n + 1) *ᵥ p (n + 1)) x - (T (n + 1) *ᵥ p n) x| ≤
              ‖p (n + 1) - p n‖ := by
            refine le_trans ?_
              ((isUpperTransitionOp_mulVec (hT_stoch (n + 1))).norm_sub_le (p (n + 1)) (p n))
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (T (n + 1) *ᵥ p (n + 1) - T (n + 1) *ᵥ p n) x
          have hstep2 : |upperTransOp 𝒯 (p n) x - upperTransOp 𝒯 pstar x| ≤ ‖p n - pstar‖ := by
            refine le_trans ?_ (hU.norm_sub_le (p n) pstar)
            simpa [Real.norm_eq_abs] using
              norm_le_pi_norm (upperTransOp 𝒯 (p n) - upperTransOp 𝒯 pstar) x
          rw [← congrFun (hT_succ_eq n) x] at hstep2; rw [hp_succ]
          calc |(T (n + 1) *ᵥ p (n + 1)) x - upperTransOp 𝒯 pstar x|
              = |((T (n + 1) *ᵥ p (n + 1)) x - (T (n + 1) *ᵥ p n) x) +
                  ((T (n + 1) *ᵥ p n) x - upperTransOp 𝒯 pstar x)| := by ring_nf
            _ ≤ |(T (n + 1) *ᵥ p (n + 1)) x - (T (n + 1) *ᵥ p n) x| +
                  |(T (n + 1) *ᵥ p n) x - upperTransOp 𝒯 pstar x| := abs_add_le _ _
            _ ≤ ‖p (n + 1) - p n‖ + ‖p n - pstar‖ := add_le_add hstep1 hstep2
        have htend_rhs : Tendsto (fun n : ℕ ↦ p (n + 1) x) atTop (𝓝 (upperTransOp 𝒯 pstar x)) := by
          simpa using hdiff_zero.add (tendsto_const_nhds (x := upperTransOp 𝒯 pstar x))
        exact tendsto_nhds_unique ((htend_coord x).comp (tendsto_add_atTop_nat 1)) htend_rhs
    have heq : pstar = upperHitProb 𝒯 A :=
      le_antisymm hpstar_le_upper (h𝒯.upperHitProb_le_of_superharmonic hpstar_nn hpstar_bell.ge)
    exact ⟨heq ▸ htend, heq ▸ hpstar_bell⟩

/-- Bellman fixed-point equation `upperHitProb 𝒯 A = A.indicator 1 + Aᶜ.indicator 1 *
upperTransOp 𝒯 (upperHitProb 𝒯 A)` on a credal Markov set `𝒯`. -/
theorem IsCredalMarkovSet.upperHitProb_eq_bellman {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    upperHitProb 𝒯 A = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 (upperHitProb 𝒯 A) := by
  obtain ⟨T₀, hT₀, -, hC₀⟩ := h𝒯.exists_mem_pos_iff_upperTransOp_pos A
  let next (M : {M : Matrix X X ℝ // M ∈ 𝒯}) : {M : Matrix X X ℝ // M ∈ 𝒯} :=
    ⟨(h𝒯.exists_tiebreak_mulVec_eq_upperTransOp M.2 (hitProb M.1 A)).choose,
      (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp M.2 (hitProb M.1 A)).choose_spec.1⟩
  let Mseq : ℕ → {M : Matrix X X ℝ // M ∈ 𝒯} := Nat.rec ⟨T₀, hT₀⟩ fun _ M ↦ next M
  let T : ℕ → Matrix X X ℝ := fun n ↦ (Mseq n).1
  let p : ℕ → X → ℝ := fun n ↦ hitProb (T n) A
  have hT_mem : ∀ n : ℕ, T n ∈ 𝒯 := fun n ↦ (Mseq n).2
  have hT_stoch : ∀ n : ℕ, T n ∈ Matrix.rowStochastic ℝ X :=
    fun n ↦ h𝒯.subset_rowStochastic (hT_mem n)
  have hT_succ_eq : ∀ n : ℕ, T (n + 1) *ᵥ p n = upperTransOp 𝒯 (p n) := fun n ↦
    (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp (Mseq n).2 (hitProb (Mseq n).1 A)).choose_spec.2.1
  have hT_tie : ∀ (n : ℕ) (x : X),
      (T n *ᵥ p n) x = (T (n + 1) *ᵥ p n) x → T (n + 1) x = T n x := fun n x hx ↦ by
    rw [congrFun (hT_succ_eq n) x] at hx
    exact (h𝒯.exists_tiebreak_mulVec_eq_upperTransOp
      (Mseq n).2 (hitProb (Mseq n).1 A)).choose_spec.2.2.1 x hx
  have hC_eq : ∀ n : ℕ, nonReachSet (T n) A = nonUpperReach 𝒯 A := fun n ↦ by
    induction n with
    | zero => exact hC₀
    | succ n ih =>
      refine Subset.antisymm ?_
        (nonUpperReach_subset_nonReachSet h𝒯.subset_rowStochastic (hT_mem (n + 1)) A)
      rw [← ih]
      refine nonReachSet_subset_of_mulVec_hitProb_le_and_tiebreak
        (hT_stoch n) (hT_stoch (n + 1)) ?_ (hT_tie n)
      rw [hT_succ_eq n]; exact mulVec_le_upperTransOp h𝒯.subset_rowStochastic (hT_mem n) (p n)
  have hp_mono : Monotone p := monotone_nat_of_le_succ fun n ↦ by
    refine hitProb_le_of_nonReachSet_eq_and_mulVec_le (hT_stoch n) (hT_stoch (n + 1))
      ((hC_eq (n + 1)).trans (hC_eq n).symm) ?_
    rw [hT_succ_eq n]; exact mulVec_le_upperTransOp h𝒯.subset_rowStochastic (hT_mem n) (p n)
  exact (h𝒯.tendsto_upperHitProb_and_bellman_of_monotone hT_mem (fun _ ↦ rfl) hp_mono hT_succ_eq).2

/-- `upperHitProb 𝒯 A` is the least nonnegative solution of
`p = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 p` on a credal Markov set `𝒯`. -/
theorem IsCredalMarkovSet.isLeast_upperHitProb {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    IsLeast {p : X → ℝ | 0 ≤ p ∧ p = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 p}
      (upperHitProb 𝒯 A) :=
  ⟨⟨fun x ↦ (upperHitProb_mem_Icc h𝒯.nonempty A x).1, h𝒯.upperHitProb_eq_bellman A⟩,
    fun _ ⟨hp0, hp_eq⟩ ↦ h𝒯.upperHitProb_le_of_superharmonic hp0 hp_eq.ge⟩

/-- Uniqueness of the upper Bellman system under uniform non-reachability agreement: if every
`T ∈ 𝒯` satisfies `nonReachSet T A = nonUpperReach 𝒯 A`, then any vector `p : X → ℝ` solving
`p = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 p` with `p = 1` on `A` and `p = 0` on
`nonUpperReach 𝒯 A` equals `upperHitProb 𝒯 A`. -/
theorem IsCredalMarkovSet.eq_upperHitProb_of_bellman_of_forall_nonReachSet_eq
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X}
    (hC : ∀ T ∈ 𝒯, nonReachSet T A = nonUpperReach 𝒯 A) {p : X → ℝ}
    (hp : p = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 p)
    (hpA : ∀ x ∈ A, p x = 1) (hpW : ∀ x ∈ nonUpperReach 𝒯 A, p x = 0) :
    p = upperHitProb 𝒯 A := by
  classical
  let S := nonUpperReach 𝒯 A
  have hSA : S ⊆ Aᶜ := nonUpperReach_subset_compl 𝒯 A
  obtain ⟨Tstar, hTstar_ext, hTstar_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp p
  have hTstar_mem : Tstar ∈ 𝒯 := extremePoints_subset hTstar_ext
  have hTstar_stoch : Tstar ∈ Matrix.rowStochastic ℝ X := h𝒯.subset_rowStochastic hTstar_mem
  have hCS : nonReachSet Tstar A ⊆ S := (hC Tstar hTstar_mem).subset
  have hfixed : vecRestrict (Aᶜ \ S) p =
      matRestrict (Aᶜ \ S) Tstar *ᵥ vecRestrict (Aᶜ \ S) p +
        vecRestrict (Aᶜ \ S) (Tstar *ᵥ A.indicator 1) := by
    refine (funext fun x ↦ ?_).trans (vecRestrict_mulVec_eq_matRestrict_add Tstar hSA hpA hpW)
    rw [vecRestrict_apply, vecRestrict_apply]
    have hx_bell := congrFun hp x.1
    simpa only [Pi.add_apply, Pi.mul_apply, Set.indicator_of_notMem x.2.1,
      Set.indicator_of_mem x.2.1, Pi.one_apply, one_mul, zero_add, ← congrFun hTstar_eq x.1]
      using hx_bell
  have hres_eq : vecRestrict (Aᶜ \ S) p = vecRestrict (Aᶜ \ S) (hitProb Tstar A) :=
    (le_antisymm (le_inv_one_sub_matRestrict_mulVec_of_le hTstar_stoch hCS hfixed.le)
      (inv_one_sub_matRestrict_mulVec_le_of_le hTstar_stoch hCS hfixed.ge)).trans
      (vecRestrict_hitProb_eq_inv_one_sub_mulVec_of_subset hTstar_stoch hCS hSA fun x hxS ↦
        (hitProb_eq_zero_iff_mem_nonReachSet hTstar_stoch).mpr
          ((hC Tstar hTstar_mem).symm ▸ hxS)).symm
  have hp_eq_hit : p = hitProb Tstar A := by
    ext x; by_cases hxA : x ∈ A
    · rw [hpA x hxA, hitProb_eq_one_of_mem Tstar hxA]
    · by_cases hxS : x ∈ S
      · rw [hpW x hxS, (hitProb_eq_zero_iff_mem_nonReachSet hTstar_stoch).mpr
          ((hC Tstar hTstar_mem).symm ▸ hxS)]
      · exact congrFun hres_eq ⟨x, hxA, hxS⟩
  exact le_antisymm (hp_eq_hit ▸ hitProb_le_upperHitProb hTstar_mem A)
    ((h𝒯.isLeast_upperHitProb A).2 ⟨hp_eq_hit ▸ fun x ↦ (hitProb_mem_Icc Tstar A x).1, hp⟩)

/-! ### 5. Section 3.4: Upper reachability characterization via `upperHitProb` -/

/-- On a credal Markov set `𝒯`, `A` is upper reachable from `x` iff `0 < upperHitProb 𝒯 A x`. -/
theorem IsCredalMarkovSet.upperReaches_iff_upperHitProb_pos {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} :
    UpperReaches 𝒯 A x ↔ 0 < upperHitProb 𝒯 A x := by
  by_cases hxA : x ∈ A
  · exact ⟨fun _ ↦ by rw [h𝒯.upperHitProb_eq_one_of_mem hxA]; exact zero_lt_one,
      fun _ ↦ upperReaches_iff.mpr ⟨0, by simp [hxA]⟩⟩
  · have hxc : x ∈ Aᶜ := hxA
    refine ⟨fun hur ↦ h𝒯.upperHitProb_pos_of_mem_sdiff ⟨hxc, fun hW ↦ hW.2 hur⟩, fun hpos ↦ ?_⟩
    by_contra hnot; exact hpos.ne' (h𝒯.upperHitProb_eq_zero_of_mem_nonUpperReach ⟨hxc, hnot⟩)

end UpperBellmanCharacterization

/-! ### 6. Counterexample to unconditional boundary-value uniqueness in the upper Bellman system -/

section UpperBellmanCounterexample

/-- Parameterized `3 × 3` row-stochastic matrix on `Fin 3` with absorbing states `0` and `2` and
row `1` equal to `((1 - α) / 4, α, 3 * (1 - α) / 4)`. -/
noncomputable def upperBellmanCounterexampleMatrix (α : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then
      (if j = 0 then (1 - α) / 4 else if j = 1 then α else 3 * (1 - α) / 4)
    else if j = 2 then 1 else 0

theorem upperBellmanCounterexampleMatrix_def (α : ℝ) :
    upperBellmanCounterexampleMatrix α =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then 1 else 0)
        else if i = 1 then
          (if j = 0 then (1 - α) / 4 else if j = 1 then α else 3 * (1 - α) / 4)
        else if j = 2 then 1 else 0 := rfl

/-- The credal Markov set `{upperBellmanCounterexampleMatrix α | α ∈ [0, 1]}` on `Fin 3`. -/
noncomputable def upperBellmanCounterexampleCredal : Set (Matrix (Fin 3) (Fin 3) ℝ) :=
  upperBellmanCounterexampleMatrix '' Set.Icc 0 1

theorem upperBellmanCounterexampleCredal_def :
    upperBellmanCounterexampleCredal = upperBellmanCounterexampleMatrix '' Set.Icc 0 1 := rfl

/-- `upperBellmanCounterexampleCredal` is a credal Markov set on `Fin 3`. -/
theorem isCredalMarkovSet_upperBellmanCounterexampleCredal :
    IsCredalMarkovSet upperBellmanCounterexampleCredal := by
  rw [isCredalMarkovSet_iff]
  refine ⟨?_, (nonempty_Icc.mpr zero_le_one).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨α, ⟨hα₀, hα₁⟩, rfl⟩
    rw [SetLike.mem_coe, Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [upperBellmanCounterexampleMatrix] <;>
        linarith, fun i ↦ by
        (fin_cases i <;> simp [upperBellmanCounterexampleMatrix, Fin.sum_univ_three]); ring⟩
  · refine isCompact_Icc.image (continuous_pi fun i ↦ continuous_pi fun j ↦ ?_)
    dsimp only [upperBellmanCounterexampleMatrix, Matrix.of_apply]; split_ifs <;> fun_prop
  · rintro _ ⟨α, ⟨hα₀, hα₁⟩, rfl⟩ _ ⟨β, ⟨hβ₀, hβ₁⟩, rfl⟩ a b ha hb hab
    refine ⟨a * α + b * β, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperBellmanCounterexampleMatrix] <;> linarith
  · rw [hasSeparatelySpecifiedRows_def]; intro F hF; obtain ⟨α₁, hα₁, hF₁⟩ := hF 1
    refine ⟨α₁, hα₁, ?_⟩; ext x y
    by_cases hx : x = 1
    · subst hx; simpa using congrFun (congrFun hF₁ 1) y
    · obtain ⟨αx, -, hFx⟩ := hF x
      have hrow : upperBellmanCounterexampleMatrix αx x y =
          upperBellmanCounterexampleMatrix α₁ x y := by
        fin_cases x <;> simp [upperBellmanCounterexampleMatrix] at hx ⊢
      simp only [Matrix.of_apply]; rw [← congrFun (congrFun hFx x) y, hrow]

private lemma upperBellmanCounterexampleMatrix_mem_rowStochastic {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    upperBellmanCounterexampleMatrix α ∈ Matrix.rowStochastic ℝ (Fin 3) :=
  isCredalMarkovSet_upperBellmanCounterexampleCredal.subset_rowStochastic ⟨α, hα, rfl⟩

private lemma two_mem_nonReachSet_upperBellmanCounterexampleMatrix {α : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    (2 : Fin 3) ∈ nonReachSet (upperBellmanCounterexampleMatrix α) {0} := by
  rw [mem_nonReachSet_iff_forall_pow_eq_zero
    (upperBellmanCounterexampleMatrix_mem_rowStochastic hα)]
  refine ⟨by simp, fun y hy n ↦ ?_⟩; rw [mem_singleton_iff.mp hy]
  have hpow2 : ∀ (k : ℕ) (j : Fin 3),
      (upperBellmanCounterexampleMatrix α ^ k) 2 j = if j = 2 then 1 else 0 := fun k ↦ by
    induction k with
    | zero => intro j; fin_cases j <;> simp
    | succ k ih =>
      intro j; rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]; simp only [ih]
      fin_cases j <;> simp [upperBellmanCounterexampleMatrix]
  simp [hpow2 n 0]

/-- For target `{0}`, `nonUpperReach upperBellmanCounterexampleCredal {0} = {2}`. -/
theorem nonUpperReach_upperBellmanCounterexampleCredal :
    nonUpperReach upperBellmanCounterexampleCredal {0} = {2} := by
  have hC := isCredalMarkovSet_upperBellmanCounterexampleCredal
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · fin_cases x
    · exact absurd (mem_singleton (0 : Fin 3)) hx.1
    · exfalso
      refine hx.2 (hC.upperReaches_iff_exists_mem_pow_pos.mpr
        ⟨1, upperBellmanCounterexampleMatrix 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, ?_⟩)
      rw [pow_one, mulVec_singleton_indicator_one]; simp [upperBellmanCounterexampleMatrix]
    · exact mem_singleton 2
  · rw [mem_singleton_iff.mp hx, hC.nonUpperReach_eq_biInter_nonReachSet, mem_iInter₂]
    rintro _ ⟨α, hα, rfl⟩; exact two_mem_nonReachSet_upperBellmanCounterexampleMatrix hα

/-- For target `{0}`, `upperHitProb upperBellmanCounterexampleCredal {0} = ![1, 1 / 4, 0]`. -/
theorem upperHitProb_upperBellmanCounterexampleCredal :
    upperHitProb upperBellmanCounterexampleCredal {0} = ![1, 1 / 4, 0] := by
  have hC := isCredalMarkovSet_upperBellmanCounterexampleCredal
  have h1 : upperHitProb upperBellmanCounterexampleCredal {0} 1 = 1 / 4 := by
    refine le_antisymm (csSup_le (hC.nonempty.image _) ?_) ?_
    · rintro _ ⟨_, ⟨α, hα, rfl⟩, rfl⟩
      refine hitProb_le_of_superharmonic (upperBellmanCounterexampleMatrix_mem_rowStochastic hα)
        (p := ![1, 1 / 4, 0]) (fun i ↦ by fin_cases i <;> norm_num)
        (fun i hi ↦ by rw [mem_singleton_iff.mp hi]; norm_num) (fun i hi ↦ ?_) 1
      fin_cases i
      · exact absurd (mem_singleton 0) hi
      · simp [upperBellmanCounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
        linarith
      · simp [upperBellmanCounterexampleMatrix, Matrix.mulVec, dotProduct]
    · have h0_mem : upperBellmanCounterexampleMatrix 0 ∈ upperBellmanCounterexampleCredal :=
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have hT0 := upperBellmanCounterexampleMatrix_mem_rowStochastic ⟨le_rfl, zero_le_one⟩
      have hp0_1 : hitProb (upperBellmanCounterexampleMatrix 0) {0} 1 = 1 / 4 := by
        have hbell := hitProb_apply_of_notMem hT0 (show (1 : Fin 3) ∉ ({0} : Set (Fin 3)) by simp)
        have hhit0 : hitProb (upperBellmanCounterexampleMatrix 0) {0} 0 = 1 :=
          hitProb_eq_one_of_mem _ (mem_singleton 0)
        have hhit2 : hitProb (upperBellmanCounterexampleMatrix 0) {0} 2 = 0 :=
          (hitProb_eq_zero_iff_mem_nonReachSet hT0).mpr
            (two_mem_nonReachSet_upperBellmanCounterexampleMatrix ⟨le_rfl, zero_le_one⟩)
        rw [hbell, Matrix.mulVec, dotProduct, Fin.sum_univ_three, hhit0, hhit2]
        simp [upperBellmanCounterexampleMatrix]
      exact hp0_1 ▸ hitProb_le_upperHitProb h0_mem {0} 1
  ext x; fin_cases x
  · exact hC.upperHitProb_eq_one_of_mem (mem_singleton 0)
  · exact h1
  · simpa using hC.upperHitProb_eq_zero_of_mem_nonUpperReach
      (by rw [nonUpperReach_upperBellmanCounterexampleCredal]; exact mem_singleton 2)

/-- Witness that on `upperBellmanCounterexampleCredal` with nonempty target `{0}`, the vector
`p = ![1, 1 / 2, 0]` takes values in `[0, 1]`, satisfies `p = 1` on `{0}`, `p = 0` on
`nonUpperReach`, `0 < p ≤ 1` on `{0}ᶜ \ nonUpperReach`, and solves the upper Bellman fixed-point
equation, yet `p ≠ upperHitProb upperBellmanCounterexampleCredal {0}`. -/
theorem exists_credal_ne_upperHitProb_of_bellman :
    let 𝒯 := upperBellmanCounterexampleCredal
    let A : Set (Fin 3) := {0}
    let p : Fin 3 → ℝ := ![1, 1 / 2, 0]
    IsCredalMarkovSet 𝒯 ∧
      A.Nonempty ∧
      (∀ x, p x ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ A, p x = 1) ∧
      (∀ x ∈ nonUpperReach 𝒯 A, p x = 0) ∧
      (∀ x ∈ Aᶜ \ nonUpperReach 𝒯 A, 0 < p x ∧ p x ≤ 1) ∧
      p = A.indicator 1 + Aᶜ.indicator 1 * upperTransOp 𝒯 p ∧
      p ≠ upperHitProb 𝒯 A := by
  dsimp only
  have hC := isCredalMarkovSet_upperBellmanCounterexampleCredal
  have hup1 : upperTransOp upperBellmanCounterexampleCredal ![1, 1 / 2, 0] 1 = 1 / 2 := by
    rw [upperTransOp_apply]
    refine le_antisymm (csSup_le (hC.nonempty.image _) ?_) ?_
    · rintro _ ⟨_, ⟨α, ⟨hα₀, hα₁⟩, rfl⟩, rfl⟩
      simp [upperBellmanCounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      linarith
    · refine le_trans ?_ (mulVec_le_upperTransOp hC.subset_rowStochastic
        ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩ ![1, 1 / 2, 0] 1)
      simp [upperBellmanCounterexampleMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hup2 : upperTransOp upperBellmanCounterexampleCredal ![1, 1 / 2, 0] 2 = 0 := by
    rw [upperTransOp_apply]
    refine le_antisymm (csSup_le (hC.nonempty.image _) ?_) ?_
    · rintro _ ⟨_, ⟨α, -, rfl⟩, rfl⟩
      simp [upperBellmanCounterexampleMatrix, Matrix.mulVec, dotProduct]
    · refine le_trans ?_ (mulVec_le_upperTransOp hC.subset_rowStochastic
        ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ![1, 1 / 2, 0] 2)
      simp [upperBellmanCounterexampleMatrix, Matrix.mulVec, dotProduct]
  refine ⟨hC, singleton_nonempty 0, fun x ↦ by fin_cases x <;> norm_num,
    fun x hx ↦ by rw [mem_singleton_iff.mp hx]; simp, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · rw [nonUpperReach_upperBellmanCounterexampleCredal, mem_singleton_iff] at hx; subst hx; simp
  · rw [nonUpperReach_upperBellmanCounterexampleCredal] at hx; fin_cases x
    · exact absurd (mem_singleton 0) hx.1
    · norm_num
    · exact absurd (mem_singleton 2) hx.2
  · have hbell_coord : ∀ i : Fin 3, (![1, (1 / 2 : ℝ), 0] : Fin 3 → ℝ) i =
        (({0} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ) i +
          ({0} : Set (Fin 3))ᶜ.indicator (1 : Fin 3 → ℝ) i *
            upperTransOp upperBellmanCounterexampleCredal ![1, 1 / 2, 0] i) := fun i ↦ by
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨k, rfl⟩
        · change (1 / 2 : ℝ) = ({0} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ) 1 +
            ({0} : Set (Fin 3))ᶜ.indicator (1 : Fin 3 → ℝ) 1 *
              upperTransOp upperBellmanCounterexampleCredal ![1, 1 / 2, 0] 1
          rw [hup1]; simp
        · have hk0 : k = 0 := Subsingleton.elim k 0; subst hk0
          change (0 : ℝ) = ({0} : Set (Fin 3)).indicator (1 : Fin 3 → ℝ) 2 +
            ({0} : Set (Fin 3))ᶜ.indicator (1 : Fin 3 → ℝ) 2 *
              upperTransOp upperBellmanCounterexampleCredal ![1, 1 / 2, 0] 2
          rw [hup2]; simp
    ext x; exact hbell_coord x
  · rw [upperHitProb_upperBellmanCounterexampleCredal]; intro heq
    have h1 := congrFun heq 1; norm_num at h1

end UpperBellmanCounterexample

end Papers.arxiv_2512_16696
