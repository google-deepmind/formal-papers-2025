module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2512_16696.LowerHitting

/-!
# Iterative Computation of Lower Hitting Probabilities for Imprecise Markov Chains

This module formalizes the policy-iteration-style algorithm for computing lower hitting
probabilities of imprecise Markov chains on finite state spaces: constructing a valid starting
extreme transition matrix from the stabilized backward-reachability sequence `(LR1)`, invariance of
the non-reaching set across all algorithm iterations, monotone nonincreasing convergence of the
precise hitting probability iterates to the unique minimal nonnegative Bellman solution
`lowerHitProb 𝒯 A`, the strict-decrease-until-stabilization dichotomy, and finite-step stabilization
within the cardinality of the extreme points of `𝒯`.

## Main declarations

- `IsCredalMarkovSet.compl_lrSeq_stop_eq_nonLowerReach`,
  `IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonLowerReach`:
  identification of `nonLowerReach 𝒯 A` as the complement of `lrSeq 𝒯 A (lrStopIndex 𝒯 A)` and
  existence of an extreme starting matrix `T₁` with `nonReachSet T₁ A = nonLowerReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».IsLowerAlgoSeq`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_isLowerAlgoSeq`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_isLowerAlgoSeq_of_credal`: predicate and
  existence for iterative sequences `(T_n, p_n)_{n ∈ ℕ}` computing lower hitting probabilities.
- `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.nonReachSet_eq_nonLowerReach`: invariance
  `nonReachSet (T n) A = nonLowerReach 𝒯 A` for every iteration `n : ℕ`.
- `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.antitone`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.tendsto_lowerHitProb`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.isLeast_limit`: nonincreasing monotonicity and
  convergence of `p` to `lowerHitProb 𝒯 A`, the least nonnegative solution of the lower Bellman
  equation.
- `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.strictAnti_or_eventually_eq`,
  `Papers.«arxiv-2512.16696».IsLowerAlgoSeq.exists_lt_ncard_extremePoints_eq`: strict decrease up to
  an exact stabilization step and stabilization in at most `(𝒯.extremePoints ℝ).ncard` iterations
  when `𝒯` has finitely many extreme points.

## Source correspondence

- `main.tex`:
  - Section 4.1 (line 1195) and Section 5.2.1 (lines 1450–1459):
    `IsCredalMarkovSet.compl_lrSeq_stop_eq_nonLowerReach`,
    `IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonLowerReach`.
  - Section 4.1, `\label{prop:424algolow}`, `\label{eq:lowhitprob2}` (lines 1196–1210, 1234–1285):
    `IsLowerAlgoSeq`, `IsLowerAlgoSeq.mem_credal`, `IsLowerAlgoSeq.apply_eq_hitProb`,
    `IsCredalMarkovSet.exists_isLowerAlgoSeq`,
    `IsCredalMarkovSet.exists_isLowerAlgoSeq_of_credal`, `IsLowerAlgoSeq.antitone`,
    `IsLowerAlgoSeq.tendsto_lowerHitProb`, `IsLowerAlgoSeq.isLeast_limit`.
  - Section 4.1, `\label{lemma:ctnat}`, `\label{eq:skibidi}` (lines 1211–1233):
    `IsLowerAlgoSeq.nonReachSet_eq_nonLowerReach`.
  - Section 5.3, `\label{cor:431}` (lower half, lines 1478–1485):
    `IsLowerAlgoSeq.strictAnti_or_eventually_eq`.
  - Section 5.3, `\label{cor:432}` (lower half, lines 1488–1495):
    `IsLowerAlgoSeq.exists_lt_ncard_extremePoints_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open Filter Set
open scoped Matrix Topology Papers.arxiv_2512_16696

section LowerAlgorithm

variable {X : Type*} [Fintype X] [DecidableEq X]

/-! ### 1. Starting Matrix from Stabilized Backward Reachability (§4.1 & §5.2.1) -/

/-- On a credal Markov set `𝒯`, the complement of the stabilized backward lower-reachability set
`lrSeq 𝒯 A (lrStopIndex 𝒯 A)` equals `nonLowerReach 𝒯 A`. -/
theorem IsCredalMarkovSet.compl_lrSeq_stop_eq_nonLowerReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    (lrSeq 𝒯 A (lrStopIndex 𝒯 A))ᶜ = nonLowerReach 𝒯 A := by
  ext x
  rw [mem_compl_iff, ← lowerReachesLR1_iff, ← h𝒯.lowerReachesLR0_iff_lowerReachesLR1,
    mem_nonLowerReach_iff]
  refine ⟨fun hnot ↦ ⟨fun hxA ↦ hnot fun T _ ↦ ⟨0, by simp [hxA]⟩, hnot⟩, fun h ↦ h.2⟩

/-- On a credal Markov set `𝒯`, the extreme transition matrix obtained at stabilization of
`lrSeq 𝒯 A` has zero one-step transition mass from `nonLowerReach 𝒯 A` into
`lrSeq 𝒯 A (lrStopIndex 𝒯 A)` and satisfies `nonReachSet T₁ A = nonLowerReach 𝒯 A`. -/
theorem IsCredalMarkovSet.exists_mem_extremePoints_nonReachSet_eq_nonLowerReach
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    ∃ T₁ ∈ 𝒯.extremePoints ℝ,
      (∀ x ∈ nonLowerReach 𝒯 A, (T₁ *ᵥ (lrSeq 𝒯 A (lrStopIndex 𝒯 A)).indicator 1) x = 0) ∧
      nonReachSet T₁ A = nonLowerReach 𝒯 A := by
  obtain ⟨T₁, hT₁_ext, hone, hpow⟩ := h𝒯.exists_mem_extremePoints_compl_lrSeq_closed A
  have hT₁_mem : T₁ ∈ 𝒯 := extremePoints_subset hT₁_ext
  have hT₁_stoch := h𝒯.subset_rowStochastic hT₁_mem
  have hcompl := h𝒯.compl_lrSeq_stop_eq_nonLowerReach A
  refine ⟨T₁, hT₁_ext, fun x hx ↦ hone x (by rwa [← hcompl] at hx), Subset.antisymm ?_ ?_⟩
  · exact nonReachSet_subset_nonLowerReach h𝒯.subset_rowStochastic hT₁_mem A
  · intro x hx
    have hx_not : x ∉ lrSeq 𝒯 A (lrStopIndex 𝒯 A) := by rwa [← hcompl] at hx
    exact (mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero hT₁_stoch).mpr
      ⟨nonLowerReach_subset_compl 𝒯 A hx, hpow x hx_not⟩

/-! ### 2. Iterative Lower Algorithm Sequences and Non-Reaching Set Invariance (§4.1) -/

/-- Iterative sequence `(T_n, p_n)_{n ∈ ℕ}` for computing `lowerHitProb 𝒯 A`: initialized at
`T 0 ∈ 𝒯` with `nonReachSet (T 0) A = nonLowerReach 𝒯 A`, each `p n` is the least nonnegative
solution of `q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)`, and each `T (n + 1)` is an extreme
point of `𝒯` satisfying `T (n + 1) *ᵥ p n = lowerTransOp 𝒯 (p n)`. -/
def IsLowerAlgoSeq (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (T : ℕ → Matrix X X ℝ)
    (p : ℕ → X → ℝ) : Prop :=
  T 0 ∈ 𝒯 ∧ nonReachSet (T 0) A = nonLowerReach 𝒯 A ∧
    (∀ n : ℕ,
      IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)} (p n)) ∧
    (∀ n : ℕ, T (n + 1) ∈ 𝒯.extremePoints ℝ) ∧
    ∀ n : ℕ, T (n + 1) *ᵥ p n = lowerTransOp 𝒯 (p n)

theorem isLowerAlgoSeq_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (T : ℕ → Matrix X X ℝ)
    (p : ℕ → X → ℝ) :
    IsLowerAlgoSeq 𝒯 A T p ↔
      T 0 ∈ 𝒯 ∧ nonReachSet (T 0) A = nonLowerReach 𝒯 A ∧
        (∀ n : ℕ,
          IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)} (p n)) ∧
        (∀ n : ℕ, T (n + 1) ∈ 𝒯.extremePoints ℝ) ∧
        ∀ n : ℕ, T (n + 1) *ᵥ p n = lowerTransOp 𝒯 (p n) := Iff.rfl

@[simp, grind =]
theorem isLowerAlgoSeq_iff {𝒯 : Set (Matrix X X ℝ)} {A : Set X} {T : ℕ → Matrix X X ℝ}
    {p : ℕ → X → ℝ} :
    IsLowerAlgoSeq 𝒯 A T p ↔
      T 0 ∈ 𝒯 ∧ nonReachSet (T 0) A = nonLowerReach 𝒯 A ∧
        (∀ n : ℕ,
          IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * (T n *ᵥ q)} (p n)) ∧
        (∀ n : ℕ, T (n + 1) ∈ 𝒯.extremePoints ℝ) ∧
        ∀ n : ℕ, T (n + 1) *ᵥ p n = lowerTransOp 𝒯 (p n) := Iff.rfl

/-- Every transition matrix `T n` in a lower algorithm sequence belongs to `𝒯`. -/
theorem IsLowerAlgoSeq.mem_credal {𝒯 : Set (Matrix X X ℝ)} {A : Set X} {T : ℕ → Matrix X X ℝ}
    {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p) (n : ℕ) :
    T n ∈ 𝒯 := by
  rcases n with _ | m
  · exact hseq.1
  · exact extremePoints_subset (hseq.2.2.2.1 m)

/-- When `𝒯 ⊆ Matrix.rowStochastic ℝ X`, every iterate `p n` of a lower algorithm sequence equals
`hitProb (T n) A`. -/
theorem IsLowerAlgoSeq.apply_eq_hitProb {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (n : ℕ) :
    p n = hitProb (T n) A :=
  (hseq.2.2.1 n).unique (isLeast_hitProb (h𝒯 (hseq.mem_credal n)) A)

/-- Given any starting matrix `T₀ ∈ 𝒯` on a credal Markov set `𝒯` satisfying
`nonReachSet T₀ A = nonLowerReach 𝒯 A`, there exists a lower algorithm sequence `(T, p)` with
`T 0 = T₀`. -/
theorem IsCredalMarkovSet.exists_isLowerAlgoSeq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {T₀ : Matrix X X ℝ} (hT₀ : T₀ ∈ 𝒯)
    (hC₀ : nonReachSet T₀ A = nonLowerReach 𝒯 A) :
    ∃ (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ), T 0 = T₀ ∧ IsLowerAlgoSeq 𝒯 A T p := by
  let step : Matrix X X ℝ → Matrix X X ℝ := fun M ↦
    Classical.choose (h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp (hitProb M A))
  have hstep : ∀ M : Matrix X X ℝ, step M ∈ 𝒯.extremePoints ℝ ∧
      step M *ᵥ hitProb M A = lowerTransOp 𝒯 (hitProb M A) :=
    fun M ↦ Classical.choose_spec
      (h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp (hitProb M A))
  let T : ℕ → Matrix X X ℝ := fun n ↦ Nat.rec T₀ (fun _ M ↦ step M) n
  let p : ℕ → X → ℝ := fun n ↦ hitProb (T n) A
  have hT_mem : ∀ n : ℕ, T n ∈ 𝒯 := fun n ↦ by
    rcases n with _ | m
    · exact hT₀
    · exact extremePoints_subset (hstep (T m)).1
  refine ⟨T, p, rfl, hT₀, hC₀, ?_, fun n ↦ (hstep (T n)).1, fun n ↦ (hstep (T n)).2⟩
  intro n
  exact isLeast_hitProb (h𝒯.subset_rowStochastic (hT_mem n)) A

/-- Every credal Markov set `𝒯` admits a lower algorithm sequence `(T, p)` for any target `A`. -/
theorem IsCredalMarkovSet.exists_isLowerAlgoSeq_of_credal {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    ∃ (T : ℕ → Matrix X X ℝ) (p : ℕ → X → ℝ), IsLowerAlgoSeq 𝒯 A T p := by
  obtain ⟨T₀, hT₀_ext, -, hC₀⟩ := h𝒯.exists_mem_extremePoints_nonReachSet_eq_nonLowerReach A
  obtain ⟨T, p, -, hseq⟩ := h𝒯.exists_isLowerAlgoSeq (extremePoints_subset hT₀_ext) hC₀
  exact ⟨T, p, hseq⟩

/-- Along any lower algorithm sequence `(T, p)` on a credal Markov set `𝒯`, the non-reaching set
`nonReachSet (T n) A` equals `nonLowerReach 𝒯 A` for every `n : ℕ`. -/
theorem IsLowerAlgoSeq.nonReachSet_eq_nonLowerReach {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : IsCredalMarkovSet 𝒯) (n : ℕ) :
    nonReachSet (T n) A = nonLowerReach 𝒯 A := by
  induction n with
  | zero => exact hseq.2.1
  | succ n ih =>
    have hTn_mem := hseq.mem_credal n
    have hTn_stoch := h𝒯.subset_rowStochastic hTn_mem
    have hTsucc_mem := hseq.mem_credal (n + 1)
    have hTsucc_stoch := h𝒯.subset_rowStochastic hTsucc_mem
    have hpn : p n = hitProb (T n) A := hseq.apply_eq_hitProb h𝒯.subset_rowStochastic n
    refine Subset.antisymm
      (nonReachSet_subset_nonLowerReach h𝒯.subset_rowStochastic hTsucc_mem A) ?_
    have hclosed : ∀ z ∈ nonLowerReach 𝒯 A, ∀ y ∉ nonLowerReach 𝒯 A, T (n + 1) z y = 0 := by
      intro z hz y hy
      have hz_notA : z ∉ A := nonLowerReach_subset_compl 𝒯 A hz
      have hz_C : z ∈ nonReachSet (T n) A := ih ▸ hz
      have hpn_z : p n z = 0 := by
        rw [hpn]
        exact (hitProb_eq_zero_iff_mem_nonReachSet hTn_stoch).mpr hz_C
      have hTn_z : (T n *ᵥ p n) z = 0 := by
        rw [hpn, ← hitProb_apply_of_notMem hTn_stoch hz_notA, ← hpn, hpn_z]
      have hle_zero : (T (n + 1) *ᵥ p n) z ≤ 0 := by
        rw [congr_fun (hseq.2.2.2.2 n) z]
        exact (lowerTransOp_le_mulVec h𝒯.subset_rowStochastic hTn_mem (p n) z).trans hTn_z.le
      have hpn_nn : ∀ w : X, 0 ≤ p n w := fun w ↦ by
        rw [hpn]; exact (hitProb_mem_Icc (T n) A w).1
      have hge_zero : 0 ≤ (T (n + 1) *ᵥ p n) z :=
        Matrix.nonneg_mulVec_of_mem_rowStochastic hTsucc_stoch hpn_nn z
      have hsum_zero : ∑ w : X, T (n + 1) z w * p n w = 0 := le_antisymm hle_zero hge_zero
      have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
        mul_nonneg (Matrix.nonneg_of_mem_rowStochastic hTsucc_stoch) (hpn_nn w)).mp hsum_zero
        y (Finset.mem_univ y)
      have hy_pos : 0 < p n y := by
        rw [hpn]
        exact (hitProb_pos_iff_notMem_nonReachSet hTn_stoch).mpr (ih.symm ▸ hy)
      exact (mul_eq_zero.mp hterm_zero).resolve_right hy_pos.ne'
    have hpow_zero : ∀ (k : ℕ), ∀ z ∈ nonLowerReach 𝒯 A,
        ((T (n + 1) ^ k) *ᵥ A.indicator 1) z = 0 := by
      intro k
      induction k with
      | zero =>
        intro z hz
        have hz_notA : z ∉ A := nonLowerReach_subset_compl 𝒯 A hz
        simp [Set.indicator_of_notMem hz_notA]
      | succ k ihk =>
        intro z hz
        rw [pow_succ', ← Matrix.mulVec_mulVec]
        simp only [Matrix.mulVec, dotProduct]
        refine Finset.sum_eq_zero fun y _ ↦ ?_
        by_cases hy : y ∈ nonLowerReach 𝒯 A
        · exact mul_eq_zero_of_right (T (n + 1) z y) (ihk y hy)
        · simp [hclosed z hz y hy]
    intro x hx
    exact (mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero hTsucc_stoch).mpr
      ⟨nonLowerReach_subset_compl 𝒯 A hx, fun k ↦ hpow_zero k x hx⟩

/-! ### 3. Monotone Convergence to the Minimal Bellman Solution (§4.1) -/

/-- Along any lower algorithm sequence `(T, p)` on a credal Markov set `𝒯`, the vector sequence
`p` is nonincreasing (`Antitone p`). -/
theorem IsLowerAlgoSeq.antitone {𝒯 : Set (Matrix X X ℝ)} {A : Set X} {T : ℕ → Matrix X X ℝ}
    {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p) (h𝒯 : IsCredalMarkovSet 𝒯) :
    Antitone p := by
  classical
  refine antitone_nat_of_succ_le fun n ↦ ?_
  let S := nonLowerReach 𝒯 A
  have hSA : S ⊆ Aᶜ := nonLowerReach_subset_compl 𝒯 A
  have hTn_mem := hseq.mem_credal n
  have hTn_stoch := h𝒯.subset_rowStochastic hTn_mem
  have hTsucc_stoch := h𝒯.subset_rowStochastic (hseq.mem_credal (n + 1))
  have hpn : p n = hitProb (T n) A := hseq.apply_eq_hitProb h𝒯.subset_rowStochastic n
  have hpsucc : p (n + 1) = hitProb (T (n + 1)) A :=
    hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (n + 1)
  have hpn_A : ∀ z ∈ A, p n z = 1 := fun z hz ↦ hpn ▸ hitProb_eq_one_of_mem (T n) hz
  have hpn_S : ∀ z ∈ S, p n z = 0 := fun z hz ↦ by
    rw [hpn, hitProb_eq_zero_iff_mem_nonReachSet hTn_stoch, hseq.nonReachSet_eq_nonLowerReach h𝒯 n]
    exact hz
  have hpsucc_A : ∀ z ∈ A, p (n + 1) z = 1 :=
    fun z hz ↦ hpsucc ▸ hitProb_eq_one_of_mem (T (n + 1)) hz
  have hpsucc_S : ∀ z ∈ S, p (n + 1) z = 0 := fun z hz ↦ by
    rw [hpsucc, hitProb_eq_zero_iff_mem_nonReachSet hTsucc_stoch,
      hseq.nonReachSet_eq_nonLowerReach h𝒯 (n + 1)]
    exact hz
  have hCS_succ : nonReachSet (T (n + 1)) A ⊆ S :=
    (hseq.nonReachSet_eq_nonLowerReach h𝒯 (n + 1)).le
  have hsuper : matRestrict (Aᶜ \ S) (T (n + 1)) *ᵥ vecRestrict (Aᶜ \ S) (p n) +
      vecRestrict (Aᶜ \ S) (T (n + 1) *ᵥ A.indicator 1) ≤ vecRestrict (Aᶜ \ S) (p n) := by
    rw [← vecRestrict_mulVec_eq_matRestrict_add (T (n + 1)) hSA hpn_A hpn_S]
    intro x
    rw [vecRestrict_apply, vecRestrict_apply, congr_fun (hseq.2.2.2.2 n) x.1]
    have hpn_x : p n x.1 = (T n *ᵥ p n) x.1 := by
      rw [hpn, hitProb_apply_of_notMem hTn_stoch x.2.1]
    rw [hpn_x]
    exact lowerTransOp_le_mulVec h𝒯.subset_rowStochastic hTn_mem (p n) x.1
  have hres_le : vecRestrict (Aᶜ \ S) (p (n + 1)) ≤ vecRestrict (Aᶜ \ S) (p n) := by
    have hclosed_succ := vecRestrict_hitProb_eq_inv_one_sub_mulVec_of_subset hTsucc_stoch
      hCS_succ hSA (fun z hz ↦ hpsucc ▸ hpsucc_S z hz)
    rw [hpsucc, hclosed_succ]
    exact inv_one_sub_matRestrict_mulVec_le_of_le hTsucc_stoch hCS_succ hsuper
  intro x
  by_cases hxA : x ∈ A
  · rw [hpsucc_A x hxA, hpn_A x hxA]
  · by_cases hxS : x ∈ S
    · rw [hpsucc_S x hxS, hpn_S x hxS]
    · exact hres_le ⟨x, hxA, hxS⟩

/-- Along any lower algorithm sequence `(T, p)` on a credal Markov set `𝒯`, the sequence `p`
converges to `lowerHitProb 𝒯 A` as `n → ∞`. -/
theorem IsLowerAlgoSeq.tendsto_lowerHitProb {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : IsCredalMarkovSet 𝒯) :
    Tendsto p atTop (𝓝 (lowerHitProb 𝒯 A)) := by
  let pstar : X → ℝ := fun x ↦ ⨅ n : ℕ, p n x
  have hp_coord : ∀ x : X, Tendsto (fun n : ℕ ↦ p n x) atTop (𝓝 (pstar x)) := fun x ↦ by
    refine tendsto_atTop_ciInf (fun m n hmn ↦ hseq.antitone h𝒯 hmn x) ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩; dsimp only
    rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic n]
    exact (hitProb_mem_Icc (T n) A x).1
  have hp_lim : Tendsto p atTop (𝓝 pstar) := tendsto_pi_nhds.mpr hp_coord
  have hpstar_A : ∀ x ∈ A, pstar x = 1 := fun x hx ↦ by
    have hconst : (fun n : ℕ ↦ p n x) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
      rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic n]
      exact hitProb_eq_one_of_mem (T n) hx
    exact tendsto_nhds_unique (hp_coord x) (hconst ▸ tendsto_const_nhds)
  have hpstar_S : ∀ x ∈ nonLowerReach 𝒯 A, pstar x = 0 := fun x hx ↦ by
    have hconst : (fun n : ℕ ↦ p n x) = fun _ ↦ (0 : ℝ) := funext fun n ↦ by
      have hTn_stoch := h𝒯.subset_rowStochastic (hseq.mem_credal n)
      rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic n,
        hitProb_eq_zero_iff_mem_nonReachSet hTn_stoch, hseq.nonReachSet_eq_nonLowerReach h𝒯 n]
      exact hx
    exact tendsto_nhds_unique (hp_coord x) (hconst ▸ tendsto_const_nhds)
  have hpstar_bell : pstar = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 pstar := by
    cases isEmpty_or_nonempty X with
    | inl _ => exact Subsingleton.elim _ _
    | inr _ =>
      let rhs : X → ℝ := A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 pstar
      have hL := isLowerTransitionOp_lowerTransOp h𝒯.subset_rowStochastic h𝒯.nonempty
      have hind_mul_norm : ∀ u v : X → ℝ,
          ‖Aᶜ.indicator (1 : X → ℝ) * u - Aᶜ.indicator 1 * v‖ ≤ ‖u - v‖ := fun u v ↦ by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg (u - v))).mpr fun x ↦ ?_
        by_cases hx : x ∈ Aᶜ
        · simpa [hx] using norm_le_pi_norm (u - v) x
        · simp [hx, norm_nonneg (u - v)]
      have hbound : ∀ n : ℕ,
          ‖pstar - rhs‖ ≤ ‖pstar - p (n + 1)‖ + ‖p (n + 1) - p n‖ + ‖p n - pstar‖ := fun n ↦ by
        have hTsucc_stoch := h𝒯.subset_rowStochastic (hseq.mem_credal (n + 1))
        have hL_succ := isLowerTransitionOp_mulVec hTsucc_stoch
        have hp_succ_bell : p (n + 1) =
            A.indicator 1 + Aᶜ.indicator 1 * (T (n + 1) *ᵥ p (n + 1)) := (hseq.2.2.1 (n + 1)).1.2
        have hdiff_eq : p (n + 1) - rhs =
            Aᶜ.indicator 1 * (T (n + 1) *ᵥ p (n + 1)) - Aᶜ.indicator 1 * lowerTransOp 𝒯 pstar := by
          ext x
          have hx := congr_fun hp_succ_bell x
          simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, rhs] at hx ⊢
          linarith
        have hstep1 : ‖pstar - rhs‖ ≤
            ‖pstar - p (n + 1)‖ + ‖T (n + 1) *ᵥ p (n + 1) - lowerTransOp 𝒯 pstar‖ := by
          calc
            ‖pstar - rhs‖ ≤ ‖pstar - p (n + 1)‖ + ‖p (n + 1) - rhs‖ :=
              norm_sub_le_norm_sub_add_norm_sub pstar (p (n + 1)) rhs
            _ ≤ ‖pstar - p (n + 1)‖ + ‖T (n + 1) *ᵥ p (n + 1) - lowerTransOp 𝒯 pstar‖ := by
              rw [hdiff_eq]
              exact add_le_add le_rfl (hind_mul_norm _ _)
        have hstep2 : ‖T (n + 1) *ᵥ p (n + 1) - lowerTransOp 𝒯 pstar‖ ≤
            ‖p (n + 1) - p n‖ + ‖p n - pstar‖ := by
          calc
            ‖T (n + 1) *ᵥ p (n + 1) - lowerTransOp 𝒯 pstar‖
              ≤ ‖T (n + 1) *ᵥ p (n + 1) - lowerTransOp 𝒯 (p n)‖ +
                  ‖lowerTransOp 𝒯 (p n) - lowerTransOp 𝒯 pstar‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
            _ = ‖T (n + 1) *ᵥ p (n + 1) - T (n + 1) *ᵥ p n‖ +
                  ‖lowerTransOp 𝒯 (p n) - lowerTransOp 𝒯 pstar‖ := by
                rw [← hseq.2.2.2.2 n]
            _ ≤ ‖p (n + 1) - p n‖ + ‖p n - pstar‖ :=
                add_le_add (hL_succ.norm_sub_le _ _) (hL.norm_sub_le _ _)
        linarith
      have hlim_succ : Tendsto (fun n : ℕ ↦ p (n + 1)) atTop (𝓝 pstar) :=
        hp_lim.comp (tendsto_add_atTop_nat 1)
      have hzero1 : Tendsto (fun n : ℕ ↦ ‖pstar - p (n + 1)‖) atTop (𝓝 0) := by
        simpa using ((tendsto_const_nhds (x := pstar)).sub hlim_succ).norm
      have hzero2 : Tendsto (fun n : ℕ ↦ ‖p (n + 1) - p n‖) atTop (𝓝 0) := by
        simpa using (hlim_succ.sub hp_lim).norm
      have hzero3 : Tendsto (fun n : ℕ ↦ ‖p n - pstar‖) atTop (𝓝 0) := by
        simpa using (hp_lim.sub (tendsto_const_nhds (x := pstar))).norm
      have hzero_sum : Tendsto
          (fun n : ℕ ↦ ‖pstar - p (n + 1)‖ + ‖p (n + 1) - p n‖ + ‖p n - pstar‖)
          atTop (𝓝 0) := by
        simpa using (hzero1.add hzero2).add hzero3
      have hnorm_le_zero : ‖pstar - rhs‖ ≤ 0 :=
        ge_of_tendsto hzero_sum (Eventually.of_forall hbound)
      exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm_le_zero)
  have hpstar_eq : pstar = lowerHitProb 𝒯 A :=
    h𝒯.eq_lowerHitProb_of_bellman hpstar_bell hpstar_A hpstar_S
  exact hpstar_eq ▸ hp_lim

/-- Any limit `pstar` of a lower algorithm sequence `(T, p)` on a credal Markov set `𝒯` equals
`lowerHitProb 𝒯 A` and is the least nonnegative solution of
`q = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 q`. -/
theorem IsLowerAlgoSeq.isLeast_limit {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : IsCredalMarkovSet 𝒯) {pstar : X → ℝ} (hlim : Tendsto p atTop (𝓝 pstar)) :
    pstar = lowerHitProb 𝒯 A ∧
      IsLeast {q : X → ℝ | 0 ≤ q ∧ q = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 q}
        pstar := by
  have heq : pstar = lowerHitProb 𝒯 A := tendsto_nhds_unique hlim (hseq.tendsto_lowerHitProb h𝒯)
  exact ⟨heq, heq ▸ h𝒯.isLeast_lowerHitProb A⟩

/-! ### 4. Stabilization Dichotomy and Finite Extreme-Point Iteration Bound (§5.3) -/

private lemma eq_lowerHitProb_of_succ_eq {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : IsCredalMarkovSet 𝒯) {n₀ : ℕ} (heq : p (n₀ + 1) = p n₀) :
    ∀ k ≥ n₀, p k = lowerHitProb 𝒯 A := by
  have hp_bell : p n₀ = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 (p n₀) := by
    have h := (hseq.2.2.1 (n₀ + 1)).1.2
    rw [heq, hseq.2.2.2.2 n₀] at h
    exact h
  have hpn₀ : p n₀ = hitProb (T n₀) A := hseq.apply_eq_hitProb h𝒯.subset_rowStochastic n₀
  have hp_A : ∀ x ∈ A, p n₀ x = 1 := fun x hx ↦ hpn₀ ▸ hitProb_eq_one_of_mem (T n₀) hx
  have hp_S : ∀ x ∈ nonLowerReach 𝒯 A, p n₀ x = 0 := fun x hx ↦ by
    have hTn₀_stoch := h𝒯.subset_rowStochastic (hseq.mem_credal n₀)
    rw [hpn₀, hitProb_eq_zero_iff_mem_nonReachSet hTn₀_stoch,
      hseq.nonReachSet_eq_nonLowerReach h𝒯 n₀]
    exact hx
  have hpn₀_eq : p n₀ = lowerHitProb 𝒯 A :=
    h𝒯.eq_lowerHitProb_of_bellman hp_bell hp_A hp_S
  intro k hk
  refine le_antisymm ?_ ?_
  · exact (hseq.antitone h𝒯 hk).trans_eq hpn₀_eq
  · rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic k]
    exact lowerHitProb_le_hitProb (hseq.mem_credal k) A

/-- Along any lower algorithm sequence `(T, p)` on a credal Markov set `𝒯`, either `p (n + 1) < p n`
for every `n : ℕ`, or there exists `nstar : ℕ` such that `p (n + 1) < p n` for all `n < nstar` and
`p k = lowerHitProb 𝒯 A` for all `k ≥ nstar`. -/
theorem IsLowerAlgoSeq.strictAnti_or_eventually_eq {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : IsCredalMarkovSet 𝒯) :
    (∀ n : ℕ, p (n + 1) < p n) ∨
      ∃ nstar : ℕ, (∀ n < nstar, p (n + 1) < p n) ∧ ∀ k ≥ nstar, p k = lowerHitProb 𝒯 A := by
  classical
  by_cases hex : ∃ n : ℕ, p (n + 1) = p n
  · refine Or.inr ⟨Nat.find hex, fun n hn ↦ ?_,
      eq_lowerHitProb_of_succ_eq hseq h𝒯 (Nat.find_spec hex)⟩
    exact lt_of_le_of_ne (hseq.antitone h𝒯 (Nat.le_succ n)) (Nat.find_min hex hn)
  · push Not at hex
    exact Or.inl fun n ↦ lt_of_le_of_ne (hseq.antitone h𝒯 (Nat.le_succ n)) (hex n)

/-- When a credal Markov set `𝒯` has finitely many extreme points, `(𝒯.extremePoints ℝ).ncard ≥ 1`
and any lower algorithm sequence `(T, p)` stabilizes to `lowerHitProb 𝒯 A` at some index
`n < (𝒯.extremePoints ℝ).ncard`. -/
theorem IsLowerAlgoSeq.exists_lt_ncard_extremePoints_eq {𝒯 : Set (Matrix X X ℝ)} {A : Set X}
    {T : ℕ → Matrix X X ℝ} {p : ℕ → X → ℝ} (hseq : IsLowerAlgoSeq 𝒯 A T p)
    (h𝒯 : IsCredalMarkovSet 𝒯) (hfin : (𝒯.extremePoints ℝ).Finite) :
    1 ≤ (𝒯.extremePoints ℝ).ncard ∧
      ∃ n < (𝒯.extremePoints ℝ).ncard, ∀ k ≥ n, p k = lowerHitProb 𝒯 A := by
  classical
  let E := 𝒯.extremePoints ℝ
  let m := E.ncard
  have hE_ne : E.Nonempty :=
    let ⟨M, hM, _⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp 0; ⟨M, hM⟩
  have hm_pos : 1 ≤ m := Nat.succ_le_of_lt ((Set.ncard_pos hfin).mpr hE_ne)
  refine ⟨hm_pos, ?_⟩
  by_contra hno
  have hstep_lt : ∀ n < m, p (n + 1) < p n := by
    rcases hseq.strictAnti_or_eventually_eq h𝒯 with hall | ⟨nstar, hlt, heq⟩
    · exact fun n _ ↦ hall n
    · have hm_le : m ≤ nstar := by
        by_contra hlt_m
        exact hno ⟨nstar, not_le.mp hlt_m, heq⟩
      exact fun n hn ↦ hlt n (hn.trans_le hm_le)
  have hlt_chain : ∀ b ≤ m, ∀ a < b, p b < p a := by
    intro b
    induction b with
    | zero => intro _ a ha; exact absurd ha (Nat.not_lt_zero a)
    | succ c ih =>
      intro hc_le a ha_lt
      have hc_lt_m : c < m := Nat.lt_of_succ_le hc_le
      rcases Nat.lt_succ_iff_lt_or_eq.mp ha_lt with ha_c | ha_eq
      · exact (hstep_lt c hc_lt_m).trans (ih hc_lt_m.le a ha_c)
      · exact ha_eq ▸ hstep_lt c hc_lt_m
  let φ : Fin m → Matrix X X ℝ := fun i ↦ T (i.1 + 1)
  have hφ_inj : Function.Injective φ := fun i j hij ↦ by
    dsimp only [φ] at hij
    have hp_eq : p (i.1 + 1) = p (j.1 + 1) := by
      rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (i.1 + 1),
        hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (j.1 + 1), hij]
    rcases lt_trichotomy i j with hij_lt | rfl | hji_lt
    · exact absurd hp_eq (hlt_chain (j.1 + 1) (Nat.succ_le_of_lt j.2)
        (i.1 + 1) (Nat.succ_lt_succ hij_lt)).ne'
    · rfl
    · exact absurd hp_eq (hlt_chain (i.1 + 1) (Nat.succ_le_of_lt i.2)
        (j.1 + 1) (Nat.succ_lt_succ hji_lt)).ne
  have hφ_sub : Set.range φ ⊆ E := by
    rintro _ ⟨i, rfl⟩
    exact hseq.2.2.2.1 i.1
  have hφ_ncard : (Set.range φ).ncard = m := by
    rw [Set.ncard_range_of_injective hφ_inj, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hφ_eq : Set.range φ = E :=
    Set.eq_of_subset_of_ncard_le hφ_sub (by rw [hφ_ncard]) hfin
  obtain ⟨Estar, hE_ext, hE_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_upperTransOp (p 0)
  have hE_mem : Estar ∈ 𝒯 := extremePoints_subset hE_ext
  have hE_stoch := h𝒯.subset_rowStochastic hE_mem
  have hT₀_stoch := h𝒯.subset_rowStochastic hseq.1
  have hp₀_eq : p 0 = hitProb (T 0) A := hseq.apply_eq_hitProb h𝒯.subset_rowStochastic 0
  let S := nonLowerReach 𝒯 A
  have hSA : S ⊆ Aᶜ := nonLowerReach_subset_compl 𝒯 A
  have hCS_E : nonReachSet Estar A ⊆ S :=
    nonReachSet_subset_nonLowerReach h𝒯.subset_rowStochastic hE_mem A
  have hp₀_A : ∀ z ∈ A, p 0 z = 1 := fun z hz ↦ hp₀_eq ▸ hitProb_eq_one_of_mem (T 0) hz
  have hp₀_S : ∀ z ∈ S, p 0 z = 0 := fun z hz ↦ by
    rw [hp₀_eq, hitProb_eq_zero_iff_mem_nonReachSet hT₀_stoch, hseq.2.1]
    exact hz
  have hp₀_sub : vecRestrict (Aᶜ \ S) (p 0) ≤
      matRestrict (Aᶜ \ S) Estar *ᵥ vecRestrict (Aᶜ \ S) (p 0) +
        vecRestrict (Aᶜ \ S) (Estar *ᵥ A.indicator 1) := by
    rw [← vecRestrict_mulVec_eq_matRestrict_add Estar hSA hp₀_A hp₀_S]
    intro x
    rw [vecRestrict_apply, vecRestrict_apply, congr_fun hE_eq x.1]
    have hp₀_x : p 0 x.1 = (T 0 *ᵥ p 0) x.1 := by
      rw [hp₀_eq, hitProb_apply_of_notMem hT₀_stoch x.2.1]
    rw [hp₀_x]
    exact mulVec_le_upperTransOp h𝒯.subset_rowStochastic hseq.1 (p 0) x.1
  have hqE_dom : vecExtend (Aᶜ \ S) (vecRestrict (Aᶜ \ S) (hitProb Estar A)) + A.indicator 1 ≤
      hitProb Estar A := fun z ↦ by
    rw [vecExtend_vecRestrict, Pi.add_apply]
    by_cases hzA : z ∈ A
    · have hz_not : z ∉ Aᶜ \ S := fun h ↦ h.1 hzA
      rw [Set.indicator_of_notMem hz_not, Set.indicator_of_mem hzA, Pi.one_apply, zero_add,
        hitProb_eq_one_of_mem Estar hzA]
    · by_cases hzS : z ∈ S
      · have hz_not : z ∉ Aᶜ \ S := fun h ↦ h.2 hzS
        rw [Set.indicator_of_notMem hz_not, Set.indicator_of_notMem hzA, add_zero]
        exact (hitProb_mem_Icc Estar A z).1
      · have hz_mem : z ∈ Aᶜ \ S := ⟨hzA, hzS⟩
        rw [Set.indicator_of_mem hz_mem, Set.indicator_of_notMem hzA, add_zero]
  have hqE_super : matRestrict (Aᶜ \ S) Estar *ᵥ vecRestrict (Aᶜ \ S) (hitProb Estar A) +
      vecRestrict (Aᶜ \ S) (Estar *ᵥ A.indicator 1) ≤ vecRestrict (Aᶜ \ S) (hitProb Estar A) := by
    intro x
    have hneX : Nonempty X := ⟨x.1⟩
    have hm := (isLowerTransitionOp_mulVec hE_stoch).mono hqE_dom x.1
    rw [Matrix.mulVec_add, Pi.add_apply] at hm
    have hop := congr_fun (opRestrict_mulVec_eq_matRestrict (Aᶜ \ S) Estar
      (vecRestrict (Aᶜ \ S) (hitProb Estar A))) x
    rw [opRestrict_apply] at hop
    have hqE_x : (Estar *ᵥ hitProb Estar A) x.1 = hitProb Estar A x.1 :=
      (hitProb_apply_of_notMem hE_stoch x.2.1).symm
    simp only [Pi.add_apply, vecRestrict_apply]
    linarith
  have hp₀_le_qE : p 0 ≤ hitProb Estar A := by
    have hres_le : vecRestrict (Aᶜ \ S) (p 0) ≤ vecRestrict (Aᶜ \ S) (hitProb Estar A) :=
      (le_inv_one_sub_matRestrict_mulVec_of_le hE_stoch hCS_E hp₀_sub).trans
        (inv_one_sub_matRestrict_mulVec_le_of_le hE_stoch hCS_E hqE_super)
    intro x
    by_cases hxA : x ∈ A
    · rw [hp₀_A x hxA, hitProb_eq_one_of_mem Estar hxA]
    · by_cases hxS : x ∈ S
      · rw [hp₀_S x hxS]; exact (hitProb_mem_Icc Estar A x).1
      · exact hres_le ⟨x, hxA, hxS⟩
  have hE_in_range : Estar ∈ Set.range φ := hφ_eq.symm ▸ hE_ext
  obtain ⟨i, hi_eq⟩ := hE_in_range
  dsimp only [φ] at hi_eq
  have hpi_eq : p (i.1 + 1) = hitProb Estar A := by
    rw [hseq.apply_eq_hitProb h𝒯.subset_rowStochastic (i.1 + 1), hi_eq]
  have hp_lt_p₀ : p (i.1 + 1) < p 0 :=
    hlt_chain (i.1 + 1) (Nat.succ_le_of_lt i.2) 0 (Nat.succ_pos i.1)
  exact not_lt_of_ge (hp₀_le_qE.trans_eq hpi_eq.symm) hp_lt_p₀

end LowerAlgorithm

end Papers.arxiv_2512_16696
