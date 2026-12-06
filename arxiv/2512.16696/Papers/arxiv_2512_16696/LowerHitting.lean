module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marco Sangalli, Rick Reubsaet, Erik Quaeghebeur, and Thomas Krak, "Computing Lower and Upper
Hitting Probabilities for Imprecise Markov Chains", arXiv:2512.16696 (v2, 2026-03-17),
https://arxiv.org/abs/2512.16696. Original paper copyright (c) 2025-2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2512_16696.PreciseChain
public import Papers.arxiv_2512_16696.Reachability

/-!
# Lower Hitting Probabilities for Imprecise Markov Chains

This module formalizes lower hitting probabilities for imprecise Markov chains on finite state
spaces, their measure-theoretic representation as lower conditional expectations and lower
conditional hitting probabilities over families of homogeneous Markov path laws, the set of states
`nonLowerReach` that cannot lower reach a target set, its characterization as the union of precise
non-reaching sets, the nonlinear Bellman fixed-point characterization and uniqueness of the lower
hitting probability vector on credal Markov sets, extreme-point attainment of the lower hitting
probability vector, and the equivalence between lower reachability `(LR0)` and positive lower
hitting probability `(LRHP)`.

## Main declarations

- `Papers.«arxiv-2512.16696».lowerHitProb`: lower hitting probability envelope
  `x ↦ inf_{T ∈ 𝒯} hitProb T A x` across a set of transition matrices `𝒯`.
- `Papers.«arxiv-2512.16696».lowerHitProb_eq_lowerCondExpect_markovStartMeasure`,
  `Papers.«arxiv-2512.16696».lowerHitProb_eq_lowerCondProb_markovStartMeasure`,
  `Papers.«arxiv-2512.16696».lowerHitProb_eq_lowerCondProb_markovStartMeasure_pos_of_notMem`:
  representation of `lowerHitProb` as a lower conditional expectation of `hittingIndicator A` and
  as a lower conditional probability of visiting `A`.
- `Papers.«arxiv-2512.16696».nonLowerReach`,
  `Papers.«arxiv-2512.16696».nonLowerReach_eq_biUnion_nonReachSet`,
  `Papers.«arxiv-2512.16696».nonReachSet_subset_nonLowerReach`: the set `𝒜_𝒯` of states outside `A`
  not lower reaching `A` and its identity `𝒜_𝒯 = ⋃_{T ∈ 𝒯} 𝒞_T`.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerHitProb_eq_one_of_mem`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerHitProb_eq_zero_of_mem_nonLowerReach`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerHitProb_pos_and_le_one_of_mem_sdiff`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerHitProb_eq_zero_iff_mem_nonLowerReach`:
  boundary values and strict positivity of `lowerHitProb` on `Aᶜ \ nonLowerReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerHitProb_eq_bellman`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.isLeast_lowerHitProb`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.exists_mem_extremePoints_hitProb_eq_lowerHitProb`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.eq_lowerHitProb_of_bellman`: Bellman fixed-point
  equation, minimal nonnegative solution property, extreme-point attainment, and uniqueness under
  boundary conditions on `A` and `nonLowerReach 𝒯 A`.
- `Papers.«arxiv-2512.16696».LowerReachesHP`,
  `Papers.«arxiv-2512.16696».IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesHP`:
  hitting-probability lower reachability `(LRHP)` and its equivalence with `(LR0)` on credal Markov
  sets.

## Source correspondence

- `main.tex`:
  - Section 2.5 (lines 567–578): `lowerHitProb`, `lowerHitProb_singleton`,
    `bddBelow_image_hitProb`, `lowerHitProb_le_hitProb`, `lowerHitProb_mem_Icc`,
    `lowerHitProb_eq_lowerCondExpect_markovStartMeasure`,
    `lowerHitProb_eq_lowerCondProb_markovStartMeasure`,
    `lowerHitProb_eq_lowerCondProb_markovStartMeasure_pos_of_notMem`.
  - Section 3.2, `\label{lemma:422}` (lines 861–884): `nonLowerReach`,
    `mem_nonLowerReach_iff_exists_forall_pow_eq_zero`, `nonLowerReach_eq_biUnion_nonReachSet`,
    `nonReachSet_subset_nonLowerReach`.
  - Section 3.2, `\label{prop:423}`, `\label{eq:lowhitprob}` (lines 892–955):
    `IsCredalMarkovSet.lowerHitProb_eq_one_of_mem`,
    `IsCredalMarkovSet.lowerHitProb_eq_zero_of_mem_nonLowerReach`,
    `IsCredalMarkovSet.lowerHitProb_pos_of_mem_sdiff`,
    `IsCredalMarkovSet.lowerHitProb_pos_and_le_one_of_mem_sdiff`,
    `IsCredalMarkovSet.lowerHitProb_eq_zero_iff_mem_nonLowerReach`,
    `IsCredalMarkovSet.lowerHitProb_eq_bellman`, `IsCredalMarkovSet.isLeast_lowerHitProb`,
    `IsCredalMarkovSet.exists_mem_extremePoints_hitProb_eq_lowerHitProb`,
    `IsCredalMarkovSet.eq_lowerHitProb_of_bellman`.
  - Section 3.4, `(LRHP)` (lines 1050–1056): `LowerReachesHP`,
    `IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesHP`.
-/

@[expose] public section

namespace Papers.arxiv_2512_16696

open MeasureTheory ProbabilityTheory Set
open scoped Matrix Papers.arxiv_2512_16696

/-! ### 1. Lower Hitting Probability Envelope and Measure-Theoretic Representation (§2.5) -/

section LowerHitProbEnvelope

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Lower hitting probability `p̲^𝒯(x) = inf_{T ∈ 𝒯} p^T(x)` of a target set `A` starting at `x`
across a family `𝒯` of transition matrices. -/
noncomputable def lowerHitProb (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) : ℝ :=
  sInf ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯)

theorem lowerHitProb_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    lowerHitProb 𝒯 A = fun x ↦ sInf ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) := rfl

@[simp, grind =]
theorem lowerHitProb_apply (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) :
    lowerHitProb 𝒯 A x = sInf ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) := rfl

/-- Over a singleton matrix set `{T}`, `lowerHitProb {T} A` coincides with `hitProb T A`. -/
@[simp]
theorem lowerHitProb_singleton (T : Matrix X X ℝ) (A : Set X) :
    lowerHitProb {T} A = hitProb T A := by
  ext x; simp

/-- `0` is a lower bound for `{hitProb T A x | T ∈ 𝒯}`. -/
theorem zero_mem_lowerBounds_image_hitProb (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) :
    (0 : ℝ) ∈ lowerBounds ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) := by
  rintro _ ⟨T, -, rfl⟩
  exact (hitProb_mem_Icc T A x).1

/-- The family `{hitProb T A x | T ∈ 𝒯}` of precise hitting probabilities is bounded below. -/
theorem bddBelow_image_hitProb (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) :
    BddBelow ((fun T : Matrix X X ℝ ↦ hitProb T A x) '' 𝒯) :=
  ⟨0, zero_mem_lowerBounds_image_hitProb 𝒯 A x⟩

/-- For every `T ∈ 𝒯`, `lowerHitProb 𝒯 A` is pointwise bounded above by `hitProb T A`. -/
theorem lowerHitProb_le_hitProb {𝒯 : Set (Matrix X X ℝ)} {T : Matrix X X ℝ} (hT : T ∈ 𝒯)
    (A : Set X) :
    lowerHitProb 𝒯 A ≤ hitProb T A :=
  fun x ↦ csInf_le (bddBelow_image_hitProb 𝒯 A x) ⟨T, hT, rfl⟩

/-- For any nonempty set of transition matrices `𝒯`, `lowerHitProb 𝒯 A x` lies in `[0, 1]`. -/
theorem lowerHitProb_mem_Icc {𝒯 : Set (Matrix X X ℝ)} (hne : 𝒯.Nonempty) (A : Set X) (x : X) :
    0 ≤ lowerHitProb 𝒯 A x ∧ lowerHitProb 𝒯 A x ≤ 1 := by
  have h0 : 0 ≤ lowerHitProb 𝒯 A x :=
    le_csInf (hne.image _) (zero_mem_lowerBounds_image_hitProb 𝒯 A x)
  obtain ⟨T, hT⟩ := hne
  exact ⟨h0, (lowerHitProb_le_hitProb hT A x).trans (hitProb_mem_Icc T A x).2⟩

section MeasureBridge

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- `lowerHitProb 𝒯 A x` equals the lower conditional expectation of `hittingIndicator A` given
`{ω | ω 0 = x}` over the family of homogeneous Markov path measures `{markovStartMeasure T x}` for
`T ∈ 𝒯`. -/
theorem lowerHitProb_eq_lowerCondExpect_markovStartMeasure (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (x : X) :
    lowerHitProb 𝒯 A x =
      lowerCondExpect ((fun T : Matrix X X ℝ ↦ markovStartMeasure T x) '' 𝒯)
        (hittingIndicator A) {ω | ω 0 = x} := by
  rw [lowerHitProb_apply, lowerCondExpect_def, ← Set.image_comp]
  congr 2; ext T
  rw [Function.comp_apply, hitProb_eq_processHitProb_markovStartMeasure, processHitProb_def]

/-- `lowerHitProb 𝒯 A x` equals the lower conditional probability of visiting `A` at some time
`n : ℕ` given `{ω | ω 0 = x}` over `{markovStartMeasure T x | T ∈ 𝒯}`. -/
theorem lowerHitProb_eq_lowerCondProb_markovStartMeasure (𝒯 : Set (Matrix X X ℝ)) (A : Set X)
    (x : X) :
    lowerHitProb 𝒯 A x =
      lowerCondProb ((fun T : Matrix X X ℝ ↦ markovStartMeasure T x) '' 𝒯)
        (⋃ n : ℕ, {ω | ω n ∈ A}) {ω | ω 0 = x} := by
  have hE : MeasurableSet (⋃ n : ℕ, {ω : ℕ → X | ω n ∈ A}) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply n)
  rw [lowerHitProb_apply, lowerCondProb_eq_sInf_cond_toReal _ hE, ← Set.image_comp]
  congr 2; ext T
  rw [Function.comp_apply, hitProb_eq_processHitProb_markovStartMeasure,
    (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).1]

/-- For `x ∉ A`, `lowerHitProb 𝒯 A x` equals the lower conditional probability of visiting `A` at
some positive step `n + 1` given `{ω | ω 0 = x}` over `{markovStartMeasure T x | T ∈ 𝒯}`. -/
theorem lowerHitProb_eq_lowerCondProb_markovStartMeasure_pos_of_notMem (𝒯 : Set (Matrix X X ℝ))
    {A : Set X} {x : X} (hx : x ∉ A) :
    lowerHitProb 𝒯 A x =
      lowerCondProb ((fun T : Matrix X X ℝ ↦ markovStartMeasure T x) '' 𝒯)
        (⋃ n : ℕ, {ω | ω (n + 1) ∈ A}) {ω | ω 0 = x} := by
  have hE : MeasurableSet (⋃ n : ℕ, {ω : ℕ → X | ω (n + 1) ∈ A}) :=
    MeasurableSet.iUnion fun n ↦ MeasurableSet.of_discrete.preimage (measurable_pi_apply (n + 1))
  rw [lowerHitProb_apply, lowerCondProb_eq_sInf_cond_toReal _ hE, ← Set.image_comp]
  congr 2; ext T
  rw [Function.comp_apply, hitProb_eq_processHitProb_markovStartMeasure,
    (processHitProb_eq_cond_iUnion (markovStartMeasure T x) A x).2 hx]

end MeasureBridge

/-! ### 2. Non-Lower-Reaching States and Union of Precise Non-Reaching Sets (§3.2) -/

/-- Set `𝒜_𝒯 = {x ∈ Aᶜ | ¬ LowerReachesLR0 𝒯 A x}` of states outside `A` that do not lower reach
the target set `A` with respect to `𝒯`. -/
def nonLowerReach (𝒯 : Set (Matrix X X ℝ)) (A : Set X) : Set X :=
  {x ∈ Aᶜ | ¬ LowerReachesLR0 𝒯 A x}

theorem nonLowerReach_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    nonLowerReach 𝒯 A = {x ∈ Aᶜ | ¬ LowerReachesLR0 𝒯 A x} := rfl

@[simp, grind =]
theorem mem_nonLowerReach_iff {𝒯 : Set (Matrix X X ℝ)} {A : Set X} {x : X} :
    x ∈ nonLowerReach 𝒯 A ↔ x ∈ Aᶜ ∧ ¬ LowerReachesLR0 𝒯 A x := Iff.rfl

/-- Every state in `nonLowerReach 𝒯 A` lies outside `A`. -/
theorem nonLowerReach_subset_compl (𝒯 : Set (Matrix X X ℝ)) (A : Set X) :
    nonLowerReach 𝒯 A ⊆ Aᶜ :=
  fun _ hx ↦ hx.1

/-- For a set `𝒯` of row-stochastic matrices, `x ∈ nonLowerReach 𝒯 A` holds if and only if
`x ∈ Aᶜ` and there exists `T ∈ 𝒯` such that `((T ^ n) *ᵥ A.indicator 1) x = 0` for all `n : ℕ`. -/
theorem mem_nonLowerReach_iff_exists_forall_pow_eq_zero {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {A : Set X} {x : X} :
    x ∈ nonLowerReach 𝒯 A ↔
      x ∈ Aᶜ ∧ ∃ T ∈ 𝒯, ∀ n : ℕ, ((T ^ n) *ᵥ A.indicator 1) x = 0 := by
  rw [mem_nonLowerReach_iff, lowerReachesLR0_iff]
  push Not
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨T, hT, hle⟩
    refine ⟨T, hT, fun n ↦ le_antisymm (hle n) ?_⟩
    exact Matrix.nonneg_mulVec_of_mem_rowStochastic
      ((Matrix.rowStochastic ℝ X).pow_mem (h𝒯 hT) n)
      (fun y ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) y) x
  · rintro ⟨T, hT, hzero⟩
    exact ⟨T, hT, fun n ↦ (hzero n).le⟩

/-- For any set `𝒯` of row-stochastic matrices, `nonLowerReach 𝒯 A` equals the union of
`nonReachSet T A` over all `T ∈ 𝒯`. -/
theorem nonLowerReach_eq_biUnion_nonReachSet {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (A : Set X) :
    nonLowerReach 𝒯 A = ⋃ T ∈ 𝒯, nonReachSet T A := by
  ext x
  rw [mem_nonLowerReach_iff_exists_forall_pow_eq_zero h𝒯, mem_iUnion₂]
  refine ⟨fun ⟨hxA, T, hT, hzero⟩ ↦
    ⟨T, hT, (mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero (h𝒯 hT)).mpr ⟨hxA, hzero⟩⟩, ?_⟩
  rintro ⟨T, hT, hxT⟩
  obtain ⟨hxA, hzero⟩ := (mem_nonReachSet_iff_forall_mulVec_indicator_eq_zero (h𝒯 hT)).mp hxT
  exact ⟨hxA, T, hT, hzero⟩

/-- For every `T ∈ 𝒯` in a set `𝒯` of row-stochastic matrices, `nonReachSet T A` is contained in
`nonLowerReach 𝒯 A`. -/
theorem nonReachSet_subset_nonLowerReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) {T : Matrix X X ℝ} (hT : T ∈ 𝒯) (A : Set X) :
    nonReachSet T A ⊆ nonLowerReach 𝒯 A := by
  rw [nonLowerReach_eq_biUnion_nonReachSet h𝒯 A]
  exact fun _ hx ↦ mem_biUnion hT hx

/-! ### 3. Bellman Characterization, Attainment, and Uniqueness on Credal Sets (§3.2) -/

/-- On a credal Markov set `𝒯`, `lowerHitProb 𝒯 A x = 1` for every target state `x ∈ A`. -/
theorem IsCredalMarkovSet.lowerHitProb_eq_one_of_mem {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ A) :
    lowerHitProb 𝒯 A x = 1 := by
  refine le_antisymm (lowerHitProb_mem_Icc h𝒯.nonempty A x).2 ?_
  refine le_csInf (h𝒯.nonempty.image _) ?_
  rintro _ ⟨T, -, rfl⟩
  exact (hitProb_eq_one_of_mem T hx).ge

/-- On a credal Markov set `𝒯`, `lowerHitProb 𝒯 A x = 0` for every `x ∈ nonLowerReach 𝒯 A`. -/
theorem IsCredalMarkovSet.lowerHitProb_eq_zero_of_mem_nonLowerReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ nonLowerReach 𝒯 A) :
    lowerHitProb 𝒯 A x = 0 := by
  rw [nonLowerReach_eq_biUnion_nonReachSet h𝒯.subset_rowStochastic A, mem_iUnion₂] at hx
  obtain ⟨T, hT, hxT⟩ := hx
  have hzero : hitProb T A x = 0 :=
    (hitProb_eq_zero_iff_mem_nonReachSet (h𝒯.subset_rowStochastic hT)).mpr hxT
  exact le_antisymm ((lowerHitProb_le_hitProb hT A x).trans hzero.le)
    (lowerHitProb_mem_Icc h𝒯.nonempty A x).1

private lemma lowerHitProb_pos_of_mem_lrSeq {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : 𝒯 ⊆ Matrix.rowStochastic ℝ X) (hne : 𝒯.Nonempty) (A : Set X) :
    ∀ (k : ℕ) {z : X}, z ∈ lrSeq 𝒯 A k → 0 < lowerHitProb 𝒯 A z := by
  classical
  have hone_of_mem : ∀ {z : X}, z ∈ A → 0 < lowerHitProb 𝒯 A z := fun hz ↦ by
    refine lt_of_lt_of_le zero_lt_one (le_csInf (hne.image _) ?_)
    rintro _ ⟨T, -, rfl⟩
    exact (hitProb_eq_one_of_mem T hz).ge
  intro k
  induction k with
  | zero =>
    intro z hz
    rw [lrSeq_zero] at hz
    exact hone_of_mem hz
  | succ k ih =>
    intro z hz
    rcases mem_lrSeq_succ_iff.mp hz with hzk | hpos
    · exact ih hzk
    · by_cases hzA : z ∈ A
      · exact hone_of_mem hzA
      · have hneX : Nonempty X := ⟨z⟩
        have hL : IsLowerTransitionOp (lowerTransOp 𝒯) := isLowerTransitionOp_lowerTransOp h𝒯 hne
        have hSk_ne : (lrSeq 𝒯 A k).toFinset.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty, Set.toFinset_eq_empty] at hEmpty
          have hzero : (lrSeq 𝒯 A k).indicator (1 : X → ℝ) = 0 := by ext w; simp [hEmpty]
          rw [hzero, hL.map_zero] at hpos
          exact lt_irrefl 0 hpos
        let c := (lrSeq 𝒯 A k).toFinset.inf' hSk_ne (lowerHitProb 𝒯 A)
        have hc_pos : 0 < c :=
          (Finset.lt_inf'_iff _).mpr fun w hw ↦ ih (Set.mem_toFinset.mp hw)
        have hle_inf : c * lowerTransOp 𝒯 ((lrSeq 𝒯 A k).indicator 1) z ≤ lowerHitProb 𝒯 A z := by
          refine le_csInf (hne.image _) ?_
          rintro _ ⟨T, hT, rfl⟩; dsimp only
          have hT_stoch := h𝒯 hT
          have hbound : c • (lrSeq 𝒯 A k).indicator (1 : X → ℝ) ≤ hitProb T A := fun w ↦ by
            by_cases hw : w ∈ lrSeq 𝒯 A k
            · rw [Pi.smul_apply, Set.indicator_of_mem hw, Pi.one_apply, smul_eq_mul, mul_one]
              exact (Finset.inf'_le _ (Set.mem_toFinset.mpr hw)).trans
                (lowerHitProb_le_hitProb hT A w)
            · rw [Pi.smul_apply, Set.indicator_of_notMem hw, smul_zero]
              exact (hitProb_mem_Icc T A w).1
          calc
            c * lowerTransOp 𝒯 ((lrSeq 𝒯 A k).indicator 1) z
              ≤ c * (T *ᵥ (lrSeq 𝒯 A k).indicator 1) z :=
                mul_le_mul_of_nonneg_left (lowerTransOp_le_mulVec h𝒯 hT _ z) hc_pos.le
            _ = (T *ᵥ (c • (lrSeq 𝒯 A k).indicator 1)) z := by
                rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            _ ≤ (T *ᵥ hitProb T A) z := (isLowerTransitionOp_mulVec hT_stoch).mono hbound z
            _ = hitProb T A z := (hitProb_apply_of_notMem hT_stoch hzA).symm
        exact lt_of_lt_of_le (mul_pos hc_pos hpos) hle_inf

/-- On a credal Markov set `𝒯`, `0 < lowerHitProb 𝒯 A x` for every `x ∈ Aᶜ \ nonLowerReach 𝒯 A`. -/
theorem IsCredalMarkovSet.lowerHitProb_pos_of_mem_sdiff {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ Aᶜ \ nonLowerReach 𝒯 A) :
    0 < lowerHitProb 𝒯 A x := by
  have hLR0 : LowerReachesLR0 𝒯 A x := by
    by_contra hnot
    exact hx.2 ⟨hx.1, hnot⟩
  have hLR1 : x ∈ lrSeq 𝒯 A (lrStopIndex 𝒯 A) :=
    h𝒯.lowerReachesLR0_iff_lowerReachesLR1.mp hLR0
  exact lowerHitProb_pos_of_mem_lrSeq h𝒯.subset_rowStochastic h𝒯.nonempty A (lrStopIndex 𝒯 A) hLR1

/-- On a credal Markov set `𝒯`, `0 < lowerHitProb 𝒯 A x` and `lowerHitProb 𝒯 A x ≤ 1` for every
`x ∈ Aᶜ \ nonLowerReach 𝒯 A`. -/
theorem IsCredalMarkovSet.lowerHitProb_pos_and_le_one_of_mem_sdiff {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} (hx : x ∈ Aᶜ \ nonLowerReach 𝒯 A) :
    0 < lowerHitProb 𝒯 A x ∧ lowerHitProb 𝒯 A x ≤ 1 :=
  ⟨h𝒯.lowerHitProb_pos_of_mem_sdiff hx, (lowerHitProb_mem_Icc h𝒯.nonempty A x).2⟩

/-- On a credal Markov set `𝒯`, `lowerHitProb 𝒯 A x = 0` if and only if
`x ∈ nonLowerReach 𝒯 A`. -/
theorem IsCredalMarkovSet.lowerHitProb_eq_zero_iff_mem_nonLowerReach {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} :
    lowerHitProb 𝒯 A x = 0 ↔ x ∈ nonLowerReach 𝒯 A := by
  refine ⟨fun hzero ↦ ?_, h𝒯.lowerHitProb_eq_zero_of_mem_nonLowerReach⟩
  by_cases hxA : x ∈ A
  · exfalso
    have hone := h𝒯.lowerHitProb_eq_one_of_mem hxA
    linarith
  · by_contra hx_not
    exact (h𝒯.lowerHitProb_pos_of_mem_sdiff ⟨hxA, hx_not⟩).ne' hzero

private lemma bellman_attainment_and_fixedPoint {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    (∃ T ∈ 𝒯.extremePoints ℝ, hitProb T A = lowerHitProb 𝒯 A) ∧
      lowerHitProb 𝒯 A = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 (lowerHitProb 𝒯 A) := by
  let p := lowerHitProb 𝒯 A
  let q : X → ℝ := A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p
  have hp_nonneg : 0 ≤ p := fun x ↦ (lowerHitProb_mem_Icc h𝒯.nonempty A x).1
  have hq_nonneg : 0 ≤ q := fun x ↦ by
    have hneX : Nonempty X := ⟨x⟩
    have hL := isLowerTransitionOp_lowerTransOp h𝒯.subset_rowStochastic h𝒯.nonempty
    exact add_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
      (mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x)
        (hL.nonneg_of_nonneg hp_nonneg x))
  have hq_le_p : q ≤ p := fun x ↦ by
    have hneX : Nonempty X := ⟨x⟩
    have hL := isLowerTransitionOp_lowerTransOp h𝒯.subset_rowStochastic h𝒯.nonempty
    refine le_csInf (h𝒯.nonempty.image _) ?_
    rintro _ ⟨T, hT, rfl⟩; dsimp only
    have hT_stoch := h𝒯.subset_rowStochastic hT
    have hstep : lowerTransOp 𝒯 p x ≤ (T *ᵥ hitProb T A) x :=
      (hL.mono (lowerHitProb_le_hitProb hT A) x).trans
        (lowerTransOp_le_mulVec h𝒯.subset_rowStochastic hT (hitProb T A) x)
    calc
      q x ≤ A.indicator 1 x + Aᶜ.indicator 1 x * (T *ᵥ hitProb T A) x :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hstep (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x))
      _ = hitProb T A x := (congr_fun (hitProb_eq_bellman hT_stoch A) x).symm
  have hLq_le_Lp : lowerTransOp 𝒯 q ≤ lowerTransOp 𝒯 p := fun x ↦ by
    have hneX : Nonempty X := ⟨x⟩
    exact (isLowerTransitionOp_lowerTransOp h𝒯.subset_rowStochastic h𝒯.nonempty).mono hq_le_p x
  obtain ⟨Tstar, hTstar_ext, hTstar_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp q
  have hTstar_mem : Tstar ∈ 𝒯 := extremePoints_subset hTstar_ext
  have hTstar_stoch := h𝒯.subset_rowStochastic hTstar_mem
  have hhit_le_q : hitProb Tstar A ≤ q := by
    refine hitProb_le_of_superharmonic hTstar_stoch hq_nonneg (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · simp [q, hx]
    · have hx' : x ∈ Aᶜ := hx
      calc
        (Tstar *ᵥ q) x = lowerTransOp 𝒯 q x := congr_fun hTstar_eq x
        _ ≤ lowerTransOp 𝒯 p x := hLq_le_Lp x
        _ = q x := by simp [q, hx, hx']
  have hp_le_hit : p ≤ hitProb Tstar A := lowerHitProb_le_hitProb hTstar_mem A
  have hhit_eq_p : hitProb Tstar A = p := le_antisymm (hhit_le_q.trans hq_le_p) hp_le_hit
  have hp_eq_q : p = q := le_antisymm (hp_le_hit.trans hhit_le_q) hq_le_p
  exact ⟨⟨Tstar, hTstar_ext, hhit_eq_p⟩, hp_eq_q⟩

/-- On a credal Markov set `𝒯`, there exists an extreme point `T ∈ 𝒯.extremePoints ℝ` attaining the
entire lower hitting probability vector: `hitProb T A = lowerHitProb 𝒯 A`. -/
theorem IsCredalMarkovSet.exists_mem_extremePoints_hitProb_eq_lowerHitProb
    {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    ∃ T ∈ 𝒯.extremePoints ℝ, hitProb T A = lowerHitProb 𝒯 A :=
  (bellman_attainment_and_fixedPoint h𝒯 A).1

/-- On a credal Markov set `𝒯`, `lowerHitProb 𝒯 A` solves the nonlinear Bellman fixed-point
equation `lowerHitProb 𝒯 A = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 (lowerHitProb 𝒯 A)`. -/
theorem IsCredalMarkovSet.lowerHitProb_eq_bellman {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    lowerHitProb 𝒯 A = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 (lowerHitProb 𝒯 A) :=
  (bellman_attainment_and_fixedPoint h𝒯 A).2

/-- On a credal Markov set `𝒯`, `lowerHitProb 𝒯 A` is the least nonnegative solution of
`p = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p`. -/
theorem IsCredalMarkovSet.isLeast_lowerHitProb {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) (A : Set X) :
    IsLeast {p : X → ℝ | 0 ≤ p ∧ p = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p}
      (lowerHitProb 𝒯 A) := by
  refine ⟨⟨fun x ↦ (lowerHitProb_mem_Icc h𝒯.nonempty A x).1, h𝒯.lowerHitProb_eq_bellman A⟩, ?_⟩
  rintro v ⟨hv0, hv_eq⟩
  obtain ⟨Tv, hTv_ext, hTv_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp v
  have hTv_mem : Tv ∈ 𝒯 := extremePoints_subset hTv_ext
  have hTv_stoch := h𝒯.subset_rowStochastic hTv_mem
  have hv_bell : v = A.indicator 1 + Aᶜ.indicator 1 * (Tv *ᵥ v) := by
    rwa [hTv_eq]
  exact (lowerHitProb_le_hitProb hTv_mem A).trans ((isLeast_hitProb hTv_stoch A).2 ⟨hv0, hv_bell⟩)

private lemma le_of_bellman_solutions {𝒯 : Set (Matrix X X ℝ)} (h𝒯 : IsCredalMarkovSet 𝒯)
    {A : Set X} {p₁ p₂ : X → ℝ}
    (hp₁_bell : p₁ = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p₁)
    (hp₁A : ∀ x ∈ A, p₁ x = 1) (hp₁0 : ∀ x ∈ nonLowerReach 𝒯 A, p₁ x = 0)
    (hp₂_bell : p₂ = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p₂)
    (hp₂A : ∀ x ∈ A, p₂ x = 1) (hp₂0 : ∀ x ∈ nonLowerReach 𝒯 A, p₂ x = 0) :
    p₁ ≤ p₂ := by
  classical
  let S := nonLowerReach 𝒯 A
  have hSA : S ⊆ Aᶜ := nonLowerReach_subset_compl 𝒯 A
  obtain ⟨T₂, hT₂_ext, hT₂_eq⟩ := h𝒯.exists_mem_extremePoints_mulVec_eq_lowerTransOp p₂
  have hT₂_mem : T₂ ∈ 𝒯 := extremePoints_subset hT₂_ext
  have hT₂_stoch := h𝒯.subset_rowStochastic hT₂_mem
  have hCS : nonReachSet T₂ A ⊆ S :=
    nonReachSet_subset_nonLowerReach h𝒯.subset_rowStochastic hT₂_mem A
  have hp₁_sub : vecRestrict (Aᶜ \ S) p₁ ≤
      matRestrict (Aᶜ \ S) T₂ *ᵥ vecRestrict (Aᶜ \ S) p₁ +
        vecRestrict (Aᶜ \ S) (T₂ *ᵥ A.indicator 1) := by
    rw [← vecRestrict_mulVec_eq_matRestrict_add T₂ hSA hp₁A hp₁0]
    intro x
    have hx_notA : x.1 ∉ A := x.2.1
    have hx' : x.1 ∈ Aᶜ := hx_notA
    have hp₁x : p₁ x.1 = lowerTransOp 𝒯 p₁ x.1 := by
      have h := congr_fun hp₁_bell x.1
      simpa [hx_notA, hx'] using h
    rw [vecRestrict_apply, vecRestrict_apply, hp₁x]
    exact lowerTransOp_le_mulVec h𝒯.subset_rowStochastic hT₂_mem p₁ x.1
  have hp₂_fix : vecRestrict (Aᶜ \ S) p₂ =
      matRestrict (Aᶜ \ S) T₂ *ᵥ vecRestrict (Aᶜ \ S) p₂ +
        vecRestrict (Aᶜ \ S) (T₂ *ᵥ A.indicator 1) := by
    rw [← vecRestrict_mulVec_eq_matRestrict_add T₂ hSA hp₂A hp₂0]
    ext x
    have hx_notA : x.1 ∉ A := x.2.1
    have hx' : x.1 ∈ Aᶜ := hx_notA
    have hp₂x : p₂ x.1 = lowerTransOp 𝒯 p₂ x.1 := by
      have h := congr_fun hp₂_bell x.1
      simpa [hx_notA, hx'] using h
    rw [vecRestrict_apply, vecRestrict_apply, hp₂x, ← congr_fun hT₂_eq x.1]
  have hres_le : vecRestrict (Aᶜ \ S) p₁ ≤ vecRestrict (Aᶜ \ S) p₂ :=
    (le_inv_one_sub_matRestrict_mulVec_of_le hT₂_stoch hCS hp₁_sub).trans
      (inv_one_sub_matRestrict_mulVec_le_of_le hT₂_stoch hCS hp₂_fix.ge)
  intro x
  by_cases hxA : x ∈ A
  · rw [hp₁A x hxA, hp₂A x hxA]
  · by_cases hxS : x ∈ S
    · rw [hp₁0 x hxS, hp₂0 x hxS]
    · exact hres_le ⟨x, hxA, hxS⟩

/-- Uniqueness of the lower hitting probability vector on a credal Markov set `𝒯`: any `p : X → ℝ`
solving `p = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p` with `p = 1` on `A` and `p = 0` on
`nonLowerReach 𝒯 A` equals `lowerHitProb 𝒯 A`. -/
theorem IsCredalMarkovSet.eq_lowerHitProb_of_bellman {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {p : X → ℝ}
    (hp_bell : p = A.indicator 1 + Aᶜ.indicator 1 * lowerTransOp 𝒯 p)
    (hpA : ∀ x ∈ A, p x = 1) (hp0 : ∀ x ∈ nonLowerReach 𝒯 A, p x = 0) :
    p = lowerHitProb 𝒯 A :=
  le_antisymm
    (le_of_bellman_solutions h𝒯 hp_bell hpA hp0 (h𝒯.lowerHitProb_eq_bellman A)
      (fun _ hx ↦ h𝒯.lowerHitProb_eq_one_of_mem hx)
      (fun _ hx ↦ h𝒯.lowerHitProb_eq_zero_of_mem_nonLowerReach hx))
    (le_of_bellman_solutions h𝒯 (h𝒯.lowerHitProb_eq_bellman A)
      (fun _ hx ↦ h𝒯.lowerHitProb_eq_one_of_mem hx)
      (fun _ hx ↦ h𝒯.lowerHitProb_eq_zero_of_mem_nonLowerReach hx) hp_bell hpA hp0)

/-! ### 4. Equivalence of `(LR0)` and Hitting-Probability Lower Reachability `(LRHP)` (§3.4) -/

/-- Lower reachability `(LRHP)` formulated via hitting probabilities: `x` lower reaches `A` with
respect to `𝒯` if `0 < lowerHitProb 𝒯 A x`. -/
def LowerReachesHP (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) : Prop :=
  0 < lowerHitProb 𝒯 A x

theorem lowerReachesHP_def (𝒯 : Set (Matrix X X ℝ)) (A : Set X) (x : X) :
    LowerReachesHP 𝒯 A x ↔ 0 < lowerHitProb 𝒯 A x := Iff.rfl

@[simp, grind =]
theorem lowerReachesHP_iff {𝒯 : Set (Matrix X X ℝ)} {A : Set X} {x : X} :
    LowerReachesHP 𝒯 A x ↔ 0 < lowerHitProb 𝒯 A x := Iff.rfl

/-- On a credal Markov set `𝒯`, lower reachability `(LR0)` is equivalent to positive lower hitting
probability `(LRHP)`. -/
theorem IsCredalMarkovSet.lowerReachesLR0_iff_lowerReachesHP {𝒯 : Set (Matrix X X ℝ)}
    (h𝒯 : IsCredalMarkovSet 𝒯) {A : Set X} {x : X} :
    LowerReachesLR0 𝒯 A x ↔ LowerReachesHP 𝒯 A x := by
  by_cases hxA : x ∈ A
  · rw [lowerReachesHP_iff, h𝒯.lowerHitProb_eq_one_of_mem hxA]
    exact ⟨fun _ ↦ zero_lt_one, fun _ T _ ↦ ⟨0, by simp [hxA]⟩⟩
  · have hx_compl : x ∈ Aᶜ := hxA
    rw [lowerReachesHP_iff]
    refine ⟨fun hLR0 ↦ ?_, fun hpos ↦ ?_⟩
    · have hx_not : x ∉ nonLowerReach 𝒯 A := fun hmem ↦ hmem.2 hLR0
      exact h𝒯.lowerHitProb_pos_of_mem_sdiff ⟨hx_compl, hx_not⟩
    · by_contra hnot
      have hzero := h𝒯.lowerHitProb_eq_zero_of_mem_nonLowerReach ⟨hx_compl, hnot⟩
      exact hpos.ne' hzero

end LowerHitProbEnvelope

end Papers.arxiv_2512_16696
