module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Phil Pollett, "A note on the state
   occupancy distribution for Markov chains", arXiv:2503.17647,
   https://arxiv.org/abs/2503.17647v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.Occupation
public import TauCeti.Probability.ConditionalProbability
public import PaperLib.Probability.MarkovChain.MartinBoundary.GreenKernel
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# State Occupancy Distribution for Countable-State Markov Chains: General Setup

Formalization under standard Lean axioms of Section 1 ("The general setup") of Phil Pollett,
"A note on the state occupancy distribution for Markov chains" (`arXiv:2503.17647`).

Given a discrete-time homogeneous Markov chain $(X_n, n \ge 0)$ on a countable measurable state
space $S$ with transition kernel $\kappa$ (or stochastic matrix $P = (p_{ij})_{i, j \in S}$) and a
target subset $U \subseteq S$, we study the positive-time occupancy count
$N_n = \sum_{m=1}^n \mathbf{1}_{\{X_m \in U\}}$, the conditional occupancy probabilities
$g_i(n, k) = \mathbb{P}(N_n = k \mid X_0 = i)$, their representation via bounded linear operators
on the Banach space $\ell^\infty(S, \mathbb{R})$, their generating functions $G_i(t, k)$ and
$G(t, k)$ for $|t| < 1$, and the $2 \times 2$ block operator decomposition across $U$ and $U^c$.

## Main declarations

* `Papers.arxiv_2503_17647.occupancyCount`: positive-time visit count
  $N_n(x) = \sum_{m=1}^n \mathbf{1}_U(x_m)$ and pathwise/measurable API (`occupancyCount_succ`,
  `occupancyCount_succ_shift`, `occupancyCount_compl_add`, `occupancyCount_singleton_eq_visitCount`,
  `measurable_occupancyCount`).
* `Papers.arxiv_2503_17647.occupancyProb`: conditional occupancy probability $g_i(n, k)$,
  conditional-probability bridge `cond_occupancyCount_eq_occupancyProb`, first-step recurrences
  `occupancyProb_succ_succ`, `occupancyProb_rec`, `occupancyProb_self_rec`,
  `occupancyProb_zero_rec`, and matrix bridge `occupancyProb_transitionKernelOfMatrix_rec`.
* `Papers.arxiv_2503_17647.onesVec`, `Papers.arxiv_2503_17647.occupancyVec`,
  `Papers.arxiv_2503_17647.transitionOpCLM`, `Papers.arxiv_2503_17647.visitOpCLM`,
  `Papers.arxiv_2503_17647.avoidOpCLM`: bounded $\ell^\infty(S, \mathbb{R})$ vectors and
  operators $\mathbf{1}, g(n, k), P, A, B$, with `visitOpCLM_add_avoidOpCLM`, `occupancyVec_rec`,
  `occupancyVec_self_eq_pow`, and `occupancyVec_zero_eq_pow`.
* `Papers.arxiv_2503_17647.occupancyGenFun`, `Papers.arxiv_2503_17647.occupancyGenVec`:
  generating functions $G_i(t, k)$ and $G(t, k)$, with `occupancyGenVec_zero_eq_inverse`,
  `occupancyGenVec_step`, `occupancyGenVec_rec`, and `occupancyGenVec_eq_pow`.
* `Papers.arxiv_2503_17647.lpSplitCLM`, `Papers.arxiv_2503_17647.blockOpCLM`,
  `Papers.arxiv_2503_17647.subOpUU`, `Papers.arxiv_2503_17647.subOpUUc`,
  `Papers.arxiv_2503_17647.subOpUcU`, `Papers.arxiv_2503_17647.subOpUcUc`,
  `Papers.arxiv_2503_17647.schurOpV`, `Papers.arxiv_2503_17647.schurOpW`: block partition and
  block-matrix formulas for $P, A, B, B^n, (I - t B)^{-1}$, and $[(I - t B)^{-1} A]^k$.
* `Papers.arxiv_2503_17647.rightShiftKernel`: infinite-state Markov chain benchmark on `ℕ`.

## Source correspondence

* Section 1, `\label{Nn}` (`main.tex` lines 45–55): `occupancyCount` and pathwise identities.
* Section 1 (`main.tex` lines 58–74, 130): `occupancyProb`, `cond_occupancyCount_eq_occupancyProb`,
  `occupancyProb_zero_zero`, and first-step conditioning recurrences.
* Section 1, `\label{gn0}` (`main.tex` lines 75–118): `onesVec`, `occupancyVec`,
  `transitionOpCLM`, `visitOpCLM`, `avoidOpCLM`, `occupancyVec_rec`, `occupancyVec_self_eq_pow`,
  `occupancyVec_zero_eq_pow`.
* Section 1, `\label{Gtk}` (`main.tex` lines 125–148): `occupancyGenFun`, `occupancyGenVec`,
  `occupancyGenVec_zero_eq_inverse`, `occupancyGenVec_step`, `occupancyGenVec_rec`,
  `occupancyGenVec_eq_pow`.
* Section 1, `\label{IBt}` (`main.tex` lines 76–105, 149–186): `lpSplitCLM`, `blockOpCLM`,
  `transitionOpCLM_eq_blockOpCLM`, `visitOpCLM_eq_blockOpCLM`, `avoidOpCLM_eq_blockOpCLM`,
  `avoidOpCLM_pow_eq_blockOpCLM`, `inverse_one_sub_smul_avoidOpCLM_eq_blockOpCLM`, `schurOpV`,
  `schurOpW`, `pow_inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM`,
  `pow_inverse_avoidOpCLM_mul_visitOpCLM_eq_mul_blockOpCLM`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology Ring

namespace Papers.arxiv_2503_17647

/-! ### 1. Positive-time occupancy count -/

section OccupancyCount

variable {S S' : Type*}

/-- Positive-time occupancy count $N_n(x) = \sum_{m=1}^n \mathbf{1}_U(x_m)$ of `U : Set S` along
`x : ℕ → S` over times `1, …, n`, excluding the initial state `x 0`. -/
def occupancyCount (U : Set S) (x : ℕ → S) (n : ℕ) : ℕ :=
  ∑ m ∈ Finset.Icc 1 n, U.indicator 1 (x m)

/-- Defining equation for `occupancyCount`. -/
theorem occupancyCount_def (U : Set S) (x : ℕ → S) (n : ℕ) :
    occupancyCount U x n = ∑ m ∈ Finset.Icc 1 n, U.indicator 1 (x m) := by rfl

/-- At horizon `0`, the positive-time occupancy count vanishes. -/
@[simp, grind =]
theorem occupancyCount_zero (U : Set S) (x : ℕ → S) : occupancyCount U x 0 = 0 := by
  simp [occupancyCount]

/-- One-step forward recursion for `occupancyCount` at time `n + 1`. -/
theorem occupancyCount_succ (U : Set S) (x : ℕ → S) (n : ℕ) :
    occupancyCount U x (n + 1) = occupancyCount U x n + U.indicator 1 (x (n + 1)) := by
  rw [occupancyCount, occupancyCount, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

/-- At horizon `1`, `occupancyCount` is the indicator of `x 1 ∈ U`. -/
@[simp, grind =]
theorem occupancyCount_one (U : Set S) (x : ℕ → S) :
    occupancyCount U x 1 = U.indicator 1 (x 1) := by
  rw [occupancyCount_succ, occupancyCount_zero, zero_add]

/-- First-step shift decomposition `N_{n+1}(x) = \mathbf{1}_U(x_1) + N_n(\theta x)`. -/
theorem occupancyCount_succ_shift (U : Set S) (x : ℕ → S) (n : ℕ) :
    occupancyCount U x (n + 1) =
      U.indicator 1 (x 1) + occupancyCount U (TauCeti.Probability.shift S x) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [occupancyCount_succ, ih, add_assoc]; congr 1; rw [occupancyCount_succ]; rfl

/-- The occupancy count up to time `n` never exceeds `n`. -/
theorem occupancyCount_le (U : Set S) (x : ℕ → S) (n : ℕ) : occupancyCount U x n ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [occupancyCount_succ]
    have hind : U.indicator (1 : S → ℕ) (x (n + 1)) ≤ 1 := by
      by_cases hx : x (n + 1) ∈ U <;> simp [hx]
    omega

/-- The occupancy counts of `Uᶜ` and `U` up to time `n` sum to `n`. -/
theorem occupancyCount_compl_add (U : Set S) (x : ℕ → S) (n : ℕ) :
    occupancyCount Uᶜ x n + occupancyCount U x n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [occupancyCount_succ, occupancyCount_succ]
    have hpt : (Uᶜ : Set S).indicator (1 : S → ℕ) (x (n + 1)) +
        U.indicator (1 : S → ℕ) (x (n + 1)) = 1 := by by_cases hx : x (n + 1) ∈ U <;> simp [hx]
    omega

/-- For a singleton `{y}`, `occupancyCount` agrees with `TauCeti.visitCount` on `m ↦ x (m + 1)`. -/
theorem occupancyCount_singleton_eq_visitCount (y : S) (x : ℕ → S) (n : ℕ) :
    occupancyCount ({y} : Set S) x n = TauCeti.visitCount (fun m ↦ x (m + 1)) y n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [occupancyCount_succ, ih, TauCeti.visitCount_succ]; by_cases hx : x (n + 1) = y <;> simp [hx]

/-- Preimage functoriality of `occupancyCount` along any state map `f : S → S'`. -/
theorem occupancyCount_preimage (f : S → S') (U' : Set S') (x : ℕ → S) (n : ℕ) :
    occupancyCount (f ⁻¹' U') x n = occupancyCount U' (f ∘ x) n :=
  Finset.sum_congr rfl fun m _ ↦ by by_cases hx : f (x m) ∈ U' <;> simp [hx]

/-- Equivariance of `occupancyCount` along an equivalence `e : S ≃ S'`. -/
theorem occupancyCount_comp_equiv (e : S ≃ S') (U' : Set S') (x : ℕ → S) (n : ℕ) :
    occupancyCount (e ⁻¹' U') x n = occupancyCount U' (e ∘ x) n :=
  occupancyCount_preimage e U' x n

/-- Path-space measurability of `occupancyCount` on a countable measurable state space. -/
theorem measurable_occupancyCount [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (U : Set S) (n : ℕ) : Measurable fun x : ℕ → S ↦ occupancyCount U x n := by
  induction n with
  | zero => simp [measurable_const]
  | succ n ih =>
    simp_rw [occupancyCount_succ]
    exact ih.add ((measurable_of_countable (U.indicator (1 : S → ℕ))).comp
      (measurable_pi_apply (n + 1)))

end OccupancyCount

/-! ### 2. Conditional occupancy probabilities and first-step recurrences -/

section OccupancyProbBasic

private lemma probReal_le_one' {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A : Set α) : μ.real A ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

variable {S : Type*} [MeasurableSpace S]

/-- Conditional occupancy probability $g_i(n, k) = \mathbb{P}_i(N_n = k)$ started at `i : S`. -/
def occupancyProb (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n k : ℕ) : ℝ :=
  (markovChainLaw (Measure.dirac i) κ).real {x : ℕ → S | occupancyCount U x n = k}

/-- Defining equation for `occupancyProb`. -/
theorem occupancyProb_def (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n k : ℕ) :
    occupancyProb κ U i n k =
      (markovChainLaw (Measure.dirac i) κ).real {x : ℕ → S | occupancyCount U x n = k} := by rfl

/-- At horizon `0` and visit count `0`, the occupancy probability is `1`. -/
@[simp, grind =]
theorem occupancyProb_zero_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    occupancyProb κ U i 0 0 = 1 := by simp [occupancyProb]

/-- At horizon `0`, the occupancy probability of any positive count `k ≠ 0` is `0`. -/
theorem occupancyProb_zero_of_ne_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {k : ℕ} (hk : k ≠ 0) : occupancyProb κ U i 0 k = 0 := by simp [occupancyProb, hk.symm]

/-- For `n < k`, the occupancy probability vanishes since at most `n` visits occur in `n` steps. -/
theorem occupancyProb_eq_zero_of_lt (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {n k : ℕ} (h : n < k) : occupancyProb κ U i n k = 0 := by
  have hempty : {x : ℕ → S | occupancyCount U x n = k} = ∅ := by
    ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    have hle := occupancyCount_le U x n; omega
  simp [occupancyProb, hempty]

/-- Every occupancy probability is nonnegative. -/
theorem occupancyProb_nonneg (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n k : ℕ) :
    0 ≤ occupancyProb κ U i n k := measureReal_nonneg

/-- Every occupancy probability is at most `1`. -/
theorem occupancyProb_le_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n k : ℕ) :
    occupancyProb κ U i n k ≤ 1 := probReal_le_one' _ _

/-- Complement symmetry: for `k ≤ n`, `occupancyProb κ Uᶜ i n k = occupancyProb κ U i n (n - k)`. -/
theorem occupancyProb_compl (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {n k : ℕ} (hk : k ≤ n) : occupancyProb κ Uᶜ i n k = occupancyProb κ U i n (n - k) := by
  unfold occupancyProb; congr 1; ext x
  have hsum := occupancyCount_compl_add U x n; simp only [mem_ofPred_eq]; omega

end OccupancyProbBasic

section OccupancyProbCountable

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma measurableSet_coord_eq {ι α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    (m : ι) (j : α) : MeasurableSet {x : ι → α | x m = j} :=
  (measurableSet_singleton j).preimage (measurable_pi_apply m)

private lemma summable_measureReal_singleton (μ : Measure S) [IsFiniteMeasure μ] :
    Summable fun j : S ↦ μ.real {j} := by
  have h : ∑' j : S, μ {j} = μ Set.univ := by
    simpa using (lintegral_countable' (μ := μ) fun _ ↦ (1 : ℝ≥0∞)).symm
  exact ENNReal.summable_toReal (h.trans_lt (measure_lt_top μ Set.univ)).ne

private lemma tsum_subtype_measureReal_singleton (μ : Measure S) [IsFiniteMeasure μ] (A : Set S) :
    ∑' j : A, μ.real {(j : S)} = μ.real A := by
  have hunion : (⋃ j : A, ({(j : S)} : Set S)) = A := by ext s; simp
  have hdisj : Pairwise fun i j : A ↦ Disjoint ({(i : S)} : Set S) {(j : S)} := fun i j hij ↦ by
    simp [Subtype.ext_iff.not.mp hij]
  have hm : μ A = ∑' j : A, μ {(j : S)} := by
    conv_lhs => rw [← hunion]
    exact measure_iUnion hdisj fun _ ↦ measurableSet_singleton _
  rw [measureReal_def, hm, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top μ _]; rfl

private lemma tsum_measureReal_singleton_eq_one (μ : Measure S) [IsProbabilityMeasure μ] :
    ∑' j : S, μ.real {j} = 1 := by
  have h := tsum_subtype_measureReal_singleton μ Set.univ
  rw [probReal_univ] at h
  exact ((Equiv.Set.univ S).tsum_eq fun j : S ↦ μ.real {j}).symm.trans h

/-- For fixed `i` and `n`, the occupancy probabilities over `0 ≤ k ≤ n` sum to `1`. -/
theorem sum_occupancyProb_Icc_eq_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) : ∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k = 1 := by
  let E : ℕ → Set (ℕ → S) := fun k ↦ {x : ℕ → S | occupancyCount U x n = k}
  have hmeas : ∀ k ∈ Finset.Icc 0 n, MeasurableSet (E k) := fun k _ ↦
    measurable_occupancyCount U n (measurableSet_singleton k)
  have hdisj : (↑(Finset.Icc 0 n) : Set ℕ).PairwiseDisjoint E := fun _ _ _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.symm.trans hx₂)
  have hunion : (⋃ k ∈ Finset.Icc 0 n, E k) = Set.univ := by
    ext x
    simp only [mem_iUnion, Finset.mem_Icc, zero_le, true_and, mem_univ, iff_true, E, mem_ofPred_eq]
    exact ⟨occupancyCount U x n, occupancyCount_le U x n, rfl⟩
  calc ∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k
      = (markovChainLaw (Measure.dirac i) κ).real (⋃ k ∈ Finset.Icc 0 n, E k) :=
        (measureReal_biUnion_finset hdisj hmeas).symm
    _ = 1 := by rw [hunion, probReal_univ]

omit [Countable S] [MeasurableSingletonClass S] in
/-- State-space relabeling equivariance: if `e : S ≃ᵐ S'` intertwines `κ` and `κ'`, then
`occupancyProb` for `e ⁻¹' U'` at `i` coincides with `occupancyProb` for `U'` at `e i`. -/
theorem occupancyProb_preimage_measurableEquiv {S' : Type*} [Countable S'] [MeasurableSpace S']
    [MeasurableSingletonClass S'] (κ : Kernel S S) [IsMarkovKernel κ]
    (κ' : Kernel S' S') [IsMarkovKernel κ'] (e : S ≃ᵐ S')
    (he : ∀ s, (κ s).map e = κ' (e s)) (U' : Set S') (i : S) (n k : ℕ) :
    occupancyProb κ (e ⁻¹' U') i n k = occupancyProb κ' U' (e i) n k := by
  have hmap := Measure.markovChainLaw_map_comp (Measure.dirac i) κ κ' e.measurable he
  rw [Measure.map_dirac' e.measurable] at hmap
  have hmeasE : MeasurableSet {y : ℕ → S' | occupancyCount U' y n = k} :=
    measurable_occupancyCount U' n (measurableSet_singleton k)
  have hmeasF : Measurable fun x : ℕ → S ↦ fun m ↦ e (x m) :=
    Measurable.of_eval fun m ↦ e.measurable.comp (measurable_pi_apply m)
  have hpre : ((fun x : ℕ → S ↦ fun m ↦ e (x m)) ⁻¹' {y : ℕ → S' | occupancyCount U' y n = k}) =
      {x : ℕ → S | occupancyCount (e ⁻¹' U') x n = k} := by
    ext x; exact eq_iff_iff.mp (congrArg (· = k) (occupancyCount_preimage e U' x n).symm)
  unfold occupancyProb
  rw [← hmap, Measure.real, Measure.real, Measure.map_apply hmeasF hmeasE, hpre]

omit [Countable S] in
private lemma markovChainLaw_inter_coord_zero (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S)
    (i : S) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    markovChainLaw ν κ ({x : ℕ → S | x 0 = i} ∩ E) =
      ν {i} * markovChainLaw (Measure.dirac i) κ E := by
  have hA₀ : MeasurableSet {x : ℕ → S | x 0 = i} := measurableSet_coord_eq 0 i
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply (hA₀.inter hE) κ.markovChainKernel.aemeasurable]
  have hker : (fun s : S ↦ κ.markovChainKernel s ({x : ℕ → S | x 0 = i} ∩ E)) =
      ({i} : Set S).indicator (fun _ ↦ markovChainLaw (Measure.dirac i) κ E) := by
    ext s; rw [Kernel.markovChainKernel_apply]
    by_cases hsi : s = i
    · subst hsi; rw [indicator_of_mem (mem_singleton s)]
      refine measure_congr ?_
      filter_upwards [markovChainLaw_dirac_ae_apply_zero κ s] with x hx using by simp [hx]
    · rw [indicator_of_notMem hsi]; refine measure_mono_null Set.inter_subset_left ?_
      refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp (markovChainLaw_dirac_ae_apply_zero κ s))
      exact fun hxs ↦ hsi (hxs.symm.trans hx)
  rw [hker, lintegral_indicator_const (measurableSet_singleton i), mul_comm]

/-- **Conditional probability bridge**: for any Markov chain realization `X : ℕ → Ω → S` with path
law `markovChainLaw ν κ` under a finite measure `P` and `P {ω | X 0 ω = i} ≠ 0`,
`(P[|{ω | X 0 ω = i}]).real {ω | occupancyCount U (X · ω) n = k} = occupancyProb κ U i n k`. -/
theorem cond_occupancyCount_eq_occupancyProb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ν : Measure S} {X : ℕ → Ω → S} (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {i : S} (n k : ℕ)
    (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P) (hi : P {ω | X 0 ω = i} ≠ 0) :
    (P[|{ω | X 0 ω = i}]).real {ω | occupancyCount U (fun m ↦ X m ω) n = k} =
      occupancyProb κ U i n k := by
  let Φ : Ω → (ℕ → S) := fun ω m ↦ X m ω
  let A₀ : Set (ℕ → S) := {x | x 0 = i}
  let E : Set (ℕ → S) := {x | occupancyCount U x n = k}
  have hA₀ : MeasurableSet A₀ := measurableSet_coord_eq 0 i
  have hE : MeasurableSet E := measurable_occupancyCount U n (measurableSet_singleton k)
  have hnullE : NullMeasurableSet (Φ ⁻¹' E) (P.restrict (Φ ⁻¹' A₀)) :=
    (hX.aemeasurable.nullMeasurableSet_preimage hE).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have hmass₀ : P (Φ ⁻¹' A₀) = ν {i} := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hA₀, hX.map_eq,
      Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp]
  have hinter : P (Φ ⁻¹' E ∩ Φ ⁻¹' A₀) = ν {i} * markovChainLaw (Measure.dirac i) κ E := by
    rw [← preimage_inter, Set.inter_comm,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable (hA₀.inter hE), hX.map_eq]
    exact markovChainLaw_inter_coord_zero κ ν i hE
  have hν0 : ν {i} ≠ 0 := hmass₀ ▸ hi
  have hνtop : ν {i} ≠ ⊤ := hmass₀ ▸ measure_ne_top P (Φ ⁻¹' A₀)
  change (P[|Φ ⁻¹' A₀]).real (Φ ⁻¹' E) = (markovChainLaw (Measure.dirac i) κ).real E
  rw [Measure.real, Measure.real, ProbabilityTheory.cond, _root_.smul_apply,
    Measure.restrict_apply₀ hnullE, smul_eq_mul, hmass₀, hinter, ← mul_assoc,
    ENNReal.inv_mul_cancel hν0 hνtop, one_mul]

/-- Variant of `cond_occupancyCount_eq_occupancyProb` assuming `[IsFiniteMeasure ν]` on the
initial distribution. -/
theorem cond_occupancyCount_eq_occupancyProb_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure S} [IsFiniteMeasure ν] {X : ℕ → Ω → S}
    (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) {i : S} (n k : ℕ)
    (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P) (hi : P {ω | X 0 ω = i} ≠ 0) :
    (P[|{ω | X 0 ω = i}]).real {ω | occupancyCount U (fun m ↦ X m ω) n = k} =
      occupancyProb κ U i n k := by
  let _ : IsFiniteMeasure P := hX.isFiniteMeasure
  exact cond_occupancyCount_eq_occupancyProb κ U n k hX hi

omit [Countable S] in
private lemma markovChainLaw_dirac_inter_shift (κ : Kernel S S) [IsMarkovKernel κ] (i j : S)
    {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    markovChainLaw (Measure.dirac i) κ ({x : ℕ → S | x 1 = j} ∩ (shift S) ⁻¹' E) =
      κ i {j} * markovChainLaw (Measure.dirac j) κ E := by
  let A : Set (Fin 2 → S) := {w | w 1 = j}
  have hA : MeasurableSet A := measurableSet_coord_eq 1 j
  have hpreA : ((fun x : ℕ → S ↦ fun m : Fin 2 ↦ x m.1) ⁻¹' A) = {x : ℕ → S | x 1 = j} := rfl
  have hshift := Measure.markovChainLaw_restrict_map_shift_iterate (Measure.dirac i) κ 1 hA
  rw [Function.iterate_one, hpreA] at hshift
  have hinit : ((markovChainLaw (Measure.dirac i) κ).restrict {x : ℕ → S | x 1 = j}).map
      (fun x ↦ x 1) = κ i {j} • Measure.dirac j := by
    ext C hC
    rw [Measure.map_apply (measurable_pi_apply 1) hC,
      Measure.restrict_apply ((measurable_pi_apply 1) hC), _root_.smul_apply, smul_eq_mul,
      Measure.dirac_apply' j hC]
    by_cases hj : j ∈ C
    · have hset : ((fun x : ℕ → S ↦ x 1) ⁻¹' C ∩ {x : ℕ → S | x 1 = j}) =
          {x : ℕ → S | x 1 = j} := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, and_iff_right_iff_imp]
        rintro rfl; exact hj
      rw [hset, indicator_of_mem hj, Pi.one_apply, mul_one,
        Measure.markovChainLaw_setOf_apply_eq_comp, pow_one, Measure.dirac_bind κ.measurable]
    · have hset : ((fun x : ℕ → S ↦ x 1) ⁻¹' C ∩ {x : ℕ → S | x 1 = j}) = ∅ := by
        ext x; simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_empty_iff_false,
          iff_false, not_and]
        rintro hx rfl; exact hj hx
      rw [hset, measure_empty, indicator_of_notMem hj, mul_zero]
  rw [Set.inter_comm, ← Measure.restrict_apply (hE.preimage measurable_shift),
    ← Measure.map_apply measurable_shift hE, hshift, hinit, Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hE κ.markovChainKernel.aemeasurable, lintegral_smul_measure,
    lintegral_dirac' _ (κ.markovChainKernel.measurable_coe hE), smul_eq_mul,
    Kernel.markovChainKernel_apply]

private lemma occupancyProb_succ_eq_tsum_split (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (i : S) (n m : ℕ) :
    occupancyProb κ U i (n + 1) m =
      (∑' j : U, (κ i).real {(j : S)} *
        (markovChainLaw (Measure.dirac (j : S)) κ).real
          {y : ℕ → S | 1 + occupancyCount U y n = m}) +
      (∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} *
        (markovChainLaw (Measure.dirac (j : S)) κ).real
          {y : ℕ → S | occupancyCount U y n = m}) := by
  let P₀ := markovChainLaw (Measure.dirac i) κ
  let E : Set (ℕ → S) := {x | occupancyCount U x (n + 1) = m}
  have hE : MeasurableSet E := measurable_occupancyCount U (n + 1) (measurableSet_singleton m)
  have hpart : (⋃ j : S, ({x : ℕ → S | x 1 = j} ∩ E)) = E := by ext x; simp
  have hdisj : Pairwise fun j₁ j₂ : S ↦
      Disjoint ({x : ℕ → S | x 1 = j₁} ∩ E) ({x : ℕ → S | x 1 = j₂} ∩ E) := fun _ _ hne ↦
    Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ hne (hx₁.1.symm.trans hx₂.1)
  have hmE : P₀ E = ∑' j : S, P₀ ({x : ℕ → S | x 1 = j} ∩ E) := by
    conv_lhs => rw [← hpart]
    exact measure_iUnion hdisj fun j ↦ (measurableSet_coord_eq 1 j).inter hE
  have hreal : P₀.real E = ∑' j : S, P₀.real ({x : ℕ → S | x 1 = j} ∩ E) := by
    rw [Measure.real, hmE, ENNReal.tsum_toReal_eq fun _ ↦ measure_ne_top P₀ _]; rfl
  let f : S → ℝ := fun j ↦ P₀.real ({x : ℕ → S | x 1 = j} ∩ E)
  have hf_sum : Summable f := ENNReal.summable_toReal (hmE ▸ measure_ne_top P₀ E)
  have hsplit : ∑' j : S, f j = (∑' j : U, f j.1) + (∑' j : (Uᶜ : Set S), f j.1) := by
    rw [tsum_subtype, tsum_subtype, ← Summable.tsum_add (hf_sum.indicator U) (hf_sum.indicator Uᶜ)]
    refine tsum_congr fun j ↦ ?_; by_cases hj : j ∈ U <;> simp [hj]
  change P₀.real E = _; rw [hreal, hsplit]; congr 1
  · refine tsum_congr fun ⟨j, hj⟩ ↦ ?_
    have hset : ({x : ℕ → S | x 1 = j} ∩ E) =
        {x : ℕ → S | x 1 = j} ∩ (shift S) ⁻¹' {y : ℕ → S | 1 + occupancyCount U y n = m} := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, E, occupancyCount_succ_shift]
      exact and_congr_right fun hx1 ↦ by rw [hx1, indicator_of_mem hj, Pi.one_apply]
    have hmeas1 : MeasurableSet {y : ℕ → S | 1 + occupancyCount U y n = m} :=
      (measurable_const.add (measurable_occupancyCount U n)) (measurableSet_singleton m)
    change (markovChainLaw (Measure.dirac i) κ).real ({x : ℕ → S | x 1 = j} ∩ E) = _
    rw [hset, Measure.real, markovChainLaw_dirac_inter_shift κ i j hmeas1, ENNReal.toReal_mul]; rfl
  · refine tsum_congr fun ⟨j, hj⟩ ↦ ?_
    have hset : ({x : ℕ → S | x 1 = j} ∩ E) =
        {x : ℕ → S | x 1 = j} ∩ (shift S) ⁻¹' {y : ℕ → S | occupancyCount U y n = m} := by
      ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, E, occupancyCount_succ_shift]
      have hj' : j ∉ U := hj
      exact and_congr_right fun hx1 ↦ by rw [hx1, indicator_of_notMem hj', zero_add]
    have hmeas0 : MeasurableSet {y : ℕ → S | occupancyCount U y n = m} :=
      measurable_occupancyCount U n (measurableSet_singleton m)
    change (markovChainLaw (Measure.dirac i) κ).real ({x : ℕ → S | x 1 = j} ∩ E) = _
    rw [hset, Measure.real, markovChainLaw_dirac_inter_shift κ i j hmeas0, ENNReal.toReal_mul]; rfl

/-- Forward first-step recurrence for `occupancyProb` at `(n + 1, k + 1)` for all `n k : ℕ`. -/
theorem occupancyProb_succ_succ (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n k : ℕ) :
    occupancyProb κ U i (n + 1) (k + 1) =
      (∑' j : U, (κ i).real {(j : S)} * occupancyProb κ U j n k) +
      (∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} * occupancyProb κ U j n (k + 1)) := by
  rw [occupancyProb_succ_eq_tsum_split]; congr 1
  refine tsum_congr fun j ↦ ?_; unfold occupancyProb; congr 2; ext y; simp only [mem_ofPred_eq]
  omega

/-- First-step conditioning recurrence for `occupancyProb κ U i n k` for `1 ≤ n` and `1 ≤ k`
(generalizing `2 ≤ n` and `1 ≤ k ≤ n - 1`). -/
theorem occupancyProb_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    occupancyProb κ U i n k =
      (∑' j : U, (κ i).real {(j : S)} * occupancyProb κ U j (n - 1) (k - 1)) +
      (∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} * occupancyProb κ U j (n - 1) k) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn, ← Nat.sub_add_cancel hk]
  simpa [Nat.sub_add_cancel hk] using occupancyProb_succ_succ κ U i (n - 1) (k - 1)

/-- All-visits forward recurrence at `(n + 1, n + 1)`. -/
theorem occupancyProb_self_succ (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    occupancyProb κ U i (n + 1) (n + 1) =
      ∑' j : U, (κ i).real {(j : S)} * occupancyProb κ U j n n := by
  rw [occupancyProb_succ_succ]
  have hzero : (∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} * occupancyProb κ U j n (n + 1)) = 0 := by
    simp [occupancyProb_eq_zero_of_lt κ U _ (Nat.lt_succ_self n)]
  rw [hzero, add_zero]

/-- All-visits first-step recurrence for `1 ≤ n` (in particular, `2 ≤ n`). -/
theorem occupancyProb_self_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {n : ℕ} (hn : 1 ≤ n) :
    occupancyProb κ U i n n =
      ∑' j : U, (κ i).real {(j : S)} * occupancyProb κ U j (n - 1) (n - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]; exact occupancyProb_self_succ κ U i (n - 1)

/-- Zero-visits forward recurrence at `(n + 1, 0)`. -/
theorem occupancyProb_zero_succ (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    occupancyProb κ U i (n + 1) 0 =
      ∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} * occupancyProb κ U j n 0 := by
  rw [occupancyProb_succ_eq_tsum_split]
  have h0 : (∑' j : U, (κ i).real {(j : S)} * (markovChainLaw (Measure.dirac (j : S)) κ).real
      {y : ℕ → S | 1 + occupancyCount U y n = 0}) = 0 := by simp
  rw [h0, zero_add]; rfl

/-- Zero-visits first-step recurrence for `1 ≤ n` (in particular, `2 ≤ n`). -/
theorem occupancyProb_zero_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {n : ℕ} (hn : 1 ≤ n) :
    occupancyProb κ U i n 0 =
      ∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} * occupancyProb κ U j (n - 1) 0 := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]; exact occupancyProb_zero_succ κ U i (n - 1)

/-- At horizon `1`, `occupancyProb κ U i 1 1 = ∑' j : U, (κ i).real {j}`. -/
theorem occupancyProb_one_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    occupancyProb κ U i 1 1 = ∑' j : U, (κ i).real {(j : S)} := by
  simpa using occupancyProb_self_succ κ U i 0

/-- At horizon `1`, `occupancyProb κ U i 1 1` equals `(κ i).real U`. -/
theorem occupancyProb_one_one_eq_real (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    occupancyProb κ U i 1 1 = (κ i).real U := by
  rw [occupancyProb_one_one, tsum_subtype_measureReal_singleton]

/-- At horizon `1`, `occupancyProb κ U i 1 0 = 1 - occupancyProb κ U i 1 1`. -/
theorem occupancyProb_one_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    occupancyProb κ U i 1 0 = 1 - occupancyProb κ U i 1 1 := by
  have hsum := sum_occupancyProb_Icc_eq_one κ U i 1
  have hIcc : (Finset.Icc 0 1 : Finset ℕ) = {0, 1} := rfl
  rw [hIcc, Finset.sum_pair (by decide)] at hsum; linarith

/-- At horizon `1`, `occupancyProb κ U i 1 0 = ∑' j : Uᶜ, (κ i).real {j}`. -/
theorem occupancyProb_one_zero_eq_tsum (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    occupancyProb κ U i 1 0 = ∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} := by
  simpa using occupancyProb_zero_succ κ U i 0

/-- Real singleton evaluation of `Kernel.transitionKernelOfMatrix P` for row-stochastic `P`. -/
theorem transitionKernelOfMatrix_real_singleton {P : S → S → ℝ}
    (hP : Kernel.IsStochasticMatrix P) (i j : S) :
    (Kernel.transitionKernelOfMatrix P i).real {j} = P i j := by
  rw [Measure.real, Kernel.transitionKernelOfMatrix_apply_singleton,
    ENNReal.toReal_ofReal (hP.nonneg i j)]

/-- Stochastic-matrix form of the first-step occupancy recurrence with explicit entries `P i j`. -/
theorem occupancyProb_transitionKernelOfMatrix_rec {P : S → S → ℝ}
    (hP : Kernel.IsStochasticMatrix P) [IsMarkovKernel (Kernel.transitionKernelOfMatrix P)]
    (U : Set S) (i : S) {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    occupancyProb (Kernel.transitionKernelOfMatrix P) U i n k =
      (∑' j : U, P i j *
        occupancyProb (Kernel.transitionKernelOfMatrix P) U j (n - 1) (k - 1)) +
      (∑' j : (Uᶜ : Set S), P i j *
        occupancyProb (Kernel.transitionKernelOfMatrix P) U j (n - 1) k) := by
  rw [occupancyProb_rec (Kernel.transitionKernelOfMatrix P) U i hn hk]
  simp_rw [transitionKernelOfMatrix_real_singleton hP]

end OccupancyProbCountable

/-! ### 3. Bounded $\ell^\infty(S, \mathbb{R})$ column vectors and transition operators -/

section LpVectors

private def mkSubStochasticCLM {I J : Type*} (K : I → J → ℝ)
    (hnonneg : ∀ i j, 0 ≤ K i j) (hsum : ∀ i, Summable (K i)) (hle : ∀ i, ∑' j : J, K i j ≤ 1) :
    lp (fun _ : J ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : I ↦ ℝ) ⊤ :=
  have hterm_le : ∀ (v : lp (fun _ : J ↦ ℝ) ⊤) (i : I) (j : J), ‖K i j * v j‖ ≤ K i j * ‖v‖ :=
    fun v i j ↦ by
      rw [norm_mul, Real.norm_eq_abs (K i j), abs_of_nonneg (hnonneg i j)]
      exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero v j) (hnonneg i j)
  have hrow_summable : ∀ (v : lp (fun _ : J ↦ ℝ) ⊤) (i : I), Summable fun j : J ↦ K i j * v j :=
    fun v i ↦ Summable.of_norm_bounded ((hsum i).mul_right ‖v‖) (hterm_le v i)
  have hrow_bound : ∀ (v : lp (fun _ : J ↦ ℝ) ⊤) (i : I), ‖∑' j : J, K i j * v j‖ ≤ ‖v‖ :=
    fun v i ↦ by
      have hns : Summable fun j : J ↦ ‖K i j * v j‖ :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hterm_le v i) ((hsum i).mul_right ‖v‖)
      calc ‖∑' j : J, K i j * v j‖
          ≤ ∑' j : J, ‖K i j * v j‖ := norm_tsum_le_tsum_norm hns
        _ ≤ ∑' j : J, K i j * ‖v‖ :=
            Summable.tsum_le_tsum (hterm_le v i) hns ((hsum i).mul_right ‖v‖)
        _ = (∑' j : J, K i j) * ‖v‖ := tsum_mul_right
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right (hle i) (norm_nonneg v)
        _ = ‖v‖ := one_mul ‖v‖
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨fun i ↦ ∑' j : J, K i j * v j,
        ⟨‖v‖, by rintro _ ⟨i, rfl⟩; exact hrow_bound v i⟩⟩
      map_add' := fun u v ↦ by
        ext i; change ∑' j : J, K i j * (u j + v j) = _; simp_rw [mul_add]
        exact Summable.tsum_add (hrow_summable u i) (hrow_summable v i)
      map_smul' := fun c v ↦ by
        ext i; change ∑' j : J, K i j * (c * v j) = c * ∑' j : J, K i j * v j
        simp_rw [mul_left_comm (K i _) c]; exact tsum_mul_left }
    1 (fun v ↦ by rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg v) (hrow_bound v))

private lemma norm_mkSubStochasticCLM_le_one {I J : Type*} (K : I → J → ℝ)
    (hnonneg : ∀ i j, 0 ≤ K i j) (hsum : ∀ i, Summable (K i)) (hle : ∀ i, ∑' j : J, K i j ≤ 1) :
    ‖mkSubStochasticCLM K hnonneg hsum hle‖ ≤ 1 := by
  unfold mkSubStochasticCLM; exact LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The all-ones bounded column vector $\mathbf{1} \in \ell^\infty(S, \mathbb{R})$. -/
def onesVec {S : Type*} : lp (fun _ : S ↦ ℝ) ⊤ := 1

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply {S : Type*} (i : S) : (onesVec : lp (fun _ : S ↦ ℝ) ⊤) i = 1 := by rfl

/-- The $\ell^\infty$-norm of `onesVec` is at most `1`. -/
theorem norm_onesVec_le_one {S : Type*} : ‖(onesVec : lp (fun _ : S ↦ ℝ) ⊤)‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun _ ↦ by simp

variable {S : Type*} [MeasurableSpace S]

/-- Bounded column vector $g(n, k) = (g_i(n, k))_{i \in S} \in \ell^\infty(S, \mathbb{R})$ of
state occupancy probabilities. -/
def occupancyVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) :
    lp (fun _ : S ↦ ℝ) ⊤ :=
  ⟨fun i ↦ occupancyProb κ U i n k, ⟨1, by
    rintro _ ⟨i, rfl⟩; dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (occupancyProb_nonneg κ U i n k)]
    exact occupancyProb_le_one κ U i n k⟩⟩

/-- Coordinate evaluation of `occupancyVec`. -/
@[simp, grind =]
theorem occupancyVec_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) (i : S) :
    occupancyVec κ U n k i = occupancyProb κ U i n k := by rfl

/-- At `(0, 0)`, the occupancy probability vector is the all-ones vector `onesVec`. -/
@[simp, grind =]
theorem occupancyVec_zero_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    occupancyVec κ U 0 0 = onesVec := by ext i; simp

/-- For `n < k`, the occupancy probability vector vanishes. -/
theorem occupancyVec_eq_zero_of_lt (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n k : ℕ} (h : n < k) : occupancyVec κ U n k = 0 := by
  ext i; simp [occupancyProb_eq_zero_of_lt κ U i h]

/-- The $\ell^\infty$-norm of `occupancyVec κ U n k` is at most `1`. -/
theorem norm_occupancyVec_le_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) :
    ‖occupancyVec κ U n k‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun i ↦ by
    rw [occupancyVec_apply, Real.norm_eq_abs, abs_of_nonneg (occupancyProb_nonneg κ U i n k)]
    exact occupancyProb_le_one κ U i n k

end LpVectors

section LpTransitionOperators

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Bounded Markov transition operator
$P : \ell^\infty(S, \mathbb{R}) \to \ell^\infty(S, \mathbb{R})$. -/
def transitionOpCLM (κ : Kernel S S) [IsMarkovKernel κ] :
    lp (fun _ : S ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : S ↦ ℝ) ⊤ :=
  mkSubStochasticCLM (fun i j : S ↦ (κ i).real {j}) (fun _ _ ↦ measureReal_nonneg)
    (fun i ↦ summable_measureReal_singleton (κ i))
    (fun i ↦ (tsum_measureReal_singleton_eq_one (κ i)).le)

/-- Coordinate evaluation of `transitionOpCLM`. -/
@[simp, grind =]
theorem transitionOpCLM_apply (κ : Kernel S S) [IsMarkovKernel κ]
    (v : lp (fun _ : S ↦ ℝ) ⊤) (i : S) :
    transitionOpCLM κ v i = ∑' j : S, (κ i).real {j} * v j := by rfl

/-- The operator norm of `transitionOpCLM κ` is at most `1`. -/
theorem norm_transitionOpCLM_le_one (κ : Kernel S S) [IsMarkovKernel κ] :
    ‖transitionOpCLM κ‖ ≤ 1 := by
  unfold transitionOpCLM; exact norm_mkSubStochasticCLM_le_one _ _ _ _

/-- `transitionOpCLM κ` fixes the all-ones vector `onesVec`. -/
@[simp, grind =]
theorem transitionOpCLM_onesVec (κ : Kernel S S) [IsMarkovKernel κ] :
    transitionOpCLM κ onesVec = onesVec := by
  ext i; simp [tsum_measureReal_singleton_eq_one (κ i)]

/-- Restricted transition operator $A$ counting transitions into $U$:
`(visitOpCLM κ U v) i = ∑' j : U, (κ i).real {j} * v j`. -/
def visitOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    lp (fun _ : S ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : S ↦ ℝ) ⊤ :=
  mkSubStochasticCLM (fun i j : S ↦ U.indicator (fun s ↦ (κ i).real {s}) j)
    (fun _ j ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) j)
    (fun i ↦ (summable_measureReal_singleton (κ i)).indicator U)
    (fun i ↦ by
      rw [← tsum_subtype U fun s ↦ (κ i).real {s}, tsum_subtype_measureReal_singleton]
      exact probReal_le_one' (κ i) U)

/-- Subtype-series coordinate formula for `visitOpCLM`. -/
@[simp, grind =]
theorem visitOpCLM_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (v : lp (fun _ : S ↦ ℝ) ⊤) (i : S) :
    visitOpCLM κ U v i = ∑' j : U, (κ i).real {(j : S)} * v (j : S) := by
  rw [tsum_subtype U fun j : S ↦ (κ i).real {j} * v j]
  change ∑' j : S, U.indicator (fun s ↦ (κ i).real {s}) j * v j = _
  refine tsum_congr fun j ↦ ?_; by_cases hj : j ∈ U <;> simp [hj]

/-- Full-space conditional-expression coordinate formula for `visitOpCLM`. -/
theorem visitOpCLM_apply_eq_tsum_ite (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    [DecidablePred (· ∈ U)] (v : lp (fun _ : S ↦ ℝ) ⊤) (i : S) :
    visitOpCLM κ U v i = ∑' j : S, (if j ∈ U then (κ i).real {j} else 0) * v j := by
  change ∑' j : S, U.indicator (fun s ↦ (κ i).real {s}) j * v j = _
  refine tsum_congr fun j ↦ ?_; by_cases hj : j ∈ U <;> simp [hj]

/-- The operator norm of `visitOpCLM κ U` is at most `1`. -/
theorem norm_visitOpCLM_le_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    ‖visitOpCLM κ U‖ ≤ 1 := by
  unfold visitOpCLM; exact norm_mkSubStochasticCLM_le_one _ _ _ _

/-- Restricted transition operator $B$ counting transitions into $U^c$:
`(avoidOpCLM κ U v) i = ∑' j : Uᶜ, (κ i).real {j} * v j`. -/
def avoidOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    lp (fun _ : S ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : S ↦ ℝ) ⊤ := visitOpCLM κ Uᶜ

/-- Subtype-series coordinate formula for `avoidOpCLM`. -/
@[simp, grind =]
theorem avoidOpCLM_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (v : lp (fun _ : S ↦ ℝ) ⊤) (i : S) :
    avoidOpCLM κ U v i = ∑' j : (Uᶜ : Set S), (κ i).real {(j : S)} * v (j : S) := by
  unfold avoidOpCLM; exact visitOpCLM_apply κ Uᶜ v i

/-- Full-space conditional-expression coordinate formula for `avoidOpCLM`. -/
theorem avoidOpCLM_apply_eq_tsum_ite (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    [DecidablePred (· ∈ Uᶜ)] (v : lp (fun _ : S ↦ ℝ) ⊤) (i : S) :
    avoidOpCLM κ U v i = ∑' j : S, (if j ∈ Uᶜ then (κ i).real {j} else 0) * v j := by
  unfold avoidOpCLM; exact visitOpCLM_apply_eq_tsum_ite κ Uᶜ v i

/-- The operator norm of `avoidOpCLM κ U` is at most `1`. -/
theorem norm_avoidOpCLM_le_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    ‖avoidOpCLM κ U‖ ≤ 1 := by
  unfold avoidOpCLM; exact norm_visitOpCLM_le_one κ Uᶜ

/-- Decomposition $A + B = P$ of the full transition operator. -/
theorem visitOpCLM_add_avoidOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    visitOpCLM κ U + avoidOpCLM κ U = transitionOpCLM κ :=
  ContinuousLinearMap.ext fun v ↦ lp.ext <| funext fun i ↦ by
    let f : S → ℝ := fun j ↦ (κ i).real {j} * v j
    have hf : Summable f :=
      Summable.of_norm_bounded ((summable_measureReal_singleton (κ i)).mul_right ‖v‖) fun j ↦ by
        rw [norm_mul, Real.norm_eq_abs ((κ i).real {j}), abs_of_nonneg measureReal_nonneg]
        exact mul_le_mul_of_nonneg_left
          (lp.norm_apply_le_norm ENNReal.top_ne_zero v j) measureReal_nonneg
    change visitOpCLM κ U v i + avoidOpCLM κ U v i = transitionOpCLM κ v i
    rw [visitOpCLM_apply, avoidOpCLM_apply, transitionOpCLM_apply]
    change (∑' j : U, f j.1) + (∑' j : (Uᶜ : Set S), f j.1) = ∑' j : S, f j
    rw [tsum_subtype, tsum_subtype, ← Summable.tsum_add (hf.indicator U) (hf.indicator Uᶜ)]
    refine tsum_congr fun j ↦ ?_; by_cases hj : j ∈ U <;> simp [hj]

/-- Commuted form $B + A = P$ of `visitOpCLM_add_avoidOpCLM`. -/
theorem avoidOpCLM_add_visitOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    avoidOpCLM κ U + visitOpCLM κ U = transitionOpCLM κ := by
  rw [add_comm, visitOpCLM_add_avoidOpCLM]

/-- Vector identity $g(1, 0) = B \mathbf{1}$ at horizon `1`. -/
theorem occupancyVec_one_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    occupancyVec κ U 1 0 = avoidOpCLM κ U onesVec := by
  ext i; simp [occupancyProb_one_zero_eq_tsum]

/-- Vector identity $g(1, 1) = A \mathbf{1}$ at horizon `1`. -/
theorem occupancyVec_one_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    occupancyVec κ U 1 1 = visitOpCLM κ U onesVec := by
  ext i; simp [occupancyProb_one_one]

/-- Forward operator recurrence $g(n + 1, k + 1) = A g(n, k) + B g(n, k + 1)$ for all `n k : ℕ`. -/
theorem occupancyVec_succ_succ (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) :
    occupancyVec κ U (n + 1) (k + 1) =
      visitOpCLM κ U (occupancyVec κ U n k) + avoidOpCLM κ U (occupancyVec κ U n (k + 1)) := by
  ext i; simp [occupancyProb_succ_succ]

/-- Operator recurrence $g(n, k) = A g(n - 1, k - 1) + B g(n - 1, k)$ for `1 ≤ n` and `1 ≤ k`
(generalizing `2 ≤ n` and `1 ≤ k ≤ n - 1`). -/
theorem occupancyVec_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    occupancyVec κ U n k =
      visitOpCLM κ U (occupancyVec κ U (n - 1) (k - 1)) +
      avoidOpCLM κ U (occupancyVec κ U (n - 1) k) := by
  ext i; simp [occupancyProb_rec κ U i hn hk]

/-- All-visits vector recurrence $g(n, n) = A g(n - 1, n - 1)$ for `1 ≤ n`. -/
theorem occupancyVec_self_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n : ℕ} (hn : 1 ≤ n) :
    occupancyVec κ U n n = visitOpCLM κ U (occupancyVec κ U (n - 1) (n - 1)) := by
  ext i; simp [occupancyProb_self_rec κ U i hn]

/-- Closed operator-power formula $g(n, n) = A^n \mathbf{1}$ for all `n : ℕ`. -/
theorem occupancyVec_self_eq_pow (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    occupancyVec κ U n n = (visitOpCLM κ U ^ n) onesVec := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [occupancyVec_self_rec κ U (Nat.le_add_left 1 n), Nat.add_sub_cancel, ih, pow_succ']; rfl

/-- Zero-visits vector recurrence $g(n, 0) = B g(n - 1, 0)$ for `1 ≤ n`. -/
theorem occupancyVec_zero_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n : ℕ} (hn : 1 ≤ n) :
    occupancyVec κ U n 0 = avoidOpCLM κ U (occupancyVec κ U (n - 1) 0) := by
  ext i; simp [occupancyProb_zero_rec κ U i hn]

/-- Closed operator-power formula $g(n, 0) = B^n \mathbf{1}$ for all `n : ℕ`. -/
theorem occupancyVec_zero_eq_pow (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    occupancyVec κ U n 0 = (avoidOpCLM κ U ^ n) onesVec := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [occupancyVec_zero_rec κ U (Nat.le_add_left 1 n), Nat.add_sub_cancel, ih, pow_succ']; rfl

end LpTransitionOperators

/-! ### 4. Generating functions and Banach-algebra resolvent formulas -/

section GeneratingFunctionsBasic

private def natAddSubtypeEquiv (k : ℕ) : ℕ ≃ {n : ℕ // k ≤ n} where
  toFun m := ⟨m + k, Nat.le_add_left k m⟩
  invFun n := n.1 - k
  left_inv m := Nat.add_sub_cancel m k
  right_inv n := Subtype.ext (Nat.sub_add_cancel n.2)

private lemma norm_smul_lt_one_of_norm_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {t : ℝ} (ht : |t| < 1) : ‖t • T‖ < 1 :=
  calc ‖t • T‖ = |t| * ‖T‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left hT (abs_nonneg t)
    _ = |t| := mul_one |t|
    _ < 1 := ht

private lemma isUnit_one_sub_smul_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {t : ℝ} (ht : |t| < 1) :
    IsUnit (1 - t • T) :=
  isUnit_one_sub_of_norm_lt_one (norm_smul_lt_one_of_norm_le_one hT ht)

private lemma inverse_one_sub_smul_eq_tsum_of_norm_le_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : ‖T‖ ≤ 1) {t : ℝ} (ht : |t| < 1) :
    Ring.inverse (1 - t • T) = ∑' n : ℕ, (t • T) ^ n :=
  (geom_series_eq_inverse (t • T) (norm_smul_lt_one_of_norm_le_one hT ht)).symm

variable {S : Type*} [MeasurableSpace S]

/-- Scalar occupancy generating function
$G_i(t, k) = \sum_{n = k}^\infty g_i(n, k) t^{n - k}$ at initial state `i : S`. -/
def occupancyGenFun (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (t : ℝ) (k : ℕ) : ℝ :=
  ∑' n : {n : ℕ // k ≤ n}, occupancyProb κ U i n.1 k * t ^ (n.1 - k)

/-- Defining equation for `occupancyGenFun`. -/
theorem occupancyGenFun_def (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (t : ℝ)
    (k : ℕ) :
    occupancyGenFun κ U i t k =
      ∑' n : {n : ℕ // k ≤ n}, occupancyProb κ U i n.1 k * t ^ (n.1 - k) := by rfl

/-- Reindexed series representation $G_i(t, k) = \sum_{m = 0}^\infty g_i(m + k, k) t^m$. -/
theorem occupancyGenFun_eq_tsum_add (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (t : ℝ) (k : ℕ) :
    occupancyGenFun κ U i t k = ∑' m : ℕ, occupancyProb κ U i (m + k) k * t ^ m := by
  rw [occupancyGenFun_def, ← (natAddSubtypeEquiv k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [natAddSubtypeEquiv]

/-- For `|t| < 1`, the reindexed series `m ↦ g_i(m + k, k) * t ^ m` is summable. -/
theorem summable_occupancyGenFun_add (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    Summable fun m : ℕ ↦ occupancyProb κ U i (m + k) k * t ^ m := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun m ↦ ?_
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (occupancyProb_nonneg κ U i (m + k) k),
    Real.norm_eq_abs, abs_pow]
  exact mul_le_of_le_one_left (pow_nonneg (abs_nonneg t) m) (occupancyProb_le_one κ U i (m + k) k)

/-- For `|t| < 1`, the subtype-indexed generating series for `occupancyGenFun` is summable. -/
theorem summable_occupancyGenFun (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    Summable fun n : {n : ℕ // k ≤ n} ↦ occupancyProb κ U i n.1 k * t ^ (n.1 - k) := by
  rw [← (natAddSubtypeEquiv k).summable_iff]
  convert summable_occupancyGenFun_add κ U i ht k using 1
  ext m; simp [natAddSubtypeEquiv]

/-- `HasSum` witness for `occupancyGenFun` in reindexed `m + k` coordinates when `|t| < 1`. -/
theorem hasSum_occupancyGenFun_add (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ occupancyProb κ U i (m + k) k * t ^ m) (occupancyGenFun κ U i t k) := by
  rw [occupancyGenFun_eq_tsum_add]; exact (summable_occupancyGenFun_add κ U i ht k).hasSum

/-- Vector occupancy generating function
$G(t, k) = \sum_{n = k}^\infty t^{n - k} g(n, k) \in \ell^\infty(S, \mathbb{R})$. -/
def occupancyGenVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (t : ℝ) (k : ℕ) :
    lp (fun _ : S ↦ ℝ) ⊤ :=
  ∑' n : {n : ℕ // k ≤ n}, (t ^ (n.1 - k)) • occupancyVec κ U n.1 k

/-- Defining equation for `occupancyGenVec`. -/
theorem occupancyGenVec_def (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (t : ℝ) (k : ℕ) :
    occupancyGenVec κ U t k =
      ∑' n : {n : ℕ // k ≤ n}, (t ^ (n.1 - k)) • occupancyVec κ U n.1 k := by rfl

/-- Reindexed vector series representation $G(t, k) = \sum_{m = 0}^\infty t^m g(m + k, k)$. -/
theorem occupancyGenVec_eq_tsum_add (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (t : ℝ)
    (k : ℕ) : occupancyGenVec κ U t k = ∑' m : ℕ, (t ^ m) • occupancyVec κ U (m + k) k := by
  rw [occupancyGenVec_def, ← (natAddSubtypeEquiv k).tsum_eq]
  exact tsum_congr fun m ↦ by simp [natAddSubtypeEquiv]

/-- For `|t| < 1`, the reindexed vector series `m ↦ (t ^ m) • occupancyVec κ U (m + k) k` is
summable in $\ell^\infty(S, \mathbb{R})$. -/
theorem summable_occupancyGenVec_add (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    Summable fun m : ℕ ↦ (t ^ m) • occupancyVec κ U (m + k) k := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun m ↦ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg t) m)
    (norm_occupancyVec_le_one κ U (m + k) k)

/-- Coordinatewise evaluation of `occupancyGenVec`: for `|t| < 1`, the `i`-th entry of `G(t, k)`
is `G_i(t, k)`. -/
theorem occupancyGenVec_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) (k : ℕ) (i : S) :
    occupancyGenVec κ U t k i = occupancyGenFun κ U i t k := by
  rw [occupancyGenVec_eq_tsum_add, occupancyGenFun_eq_tsum_add]
  have hev := (lp.evalCLM ℝ (fun _ : S ↦ ℝ) ⊤ i).map_tsum (summable_occupancyGenVec_add κ U ht k)
  change (lp.evalCLM ℝ (fun _ : S ↦ ℝ) ⊤ i)
      (∑' m : ℕ, (t ^ m) • occupancyVec κ U (m + k) k) = _
  rw [hev]; exact tsum_congr fun m ↦ mul_comm (t ^ m) (occupancyProb κ U i (m + k) k)

end GeneratingFunctionsBasic

section GeneratingFunctionsOperators

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For `|t| < 1`, `1 - t • avoidOpCLM κ U` is invertible on $\ell^\infty(S, \mathbb{R})$. -/
theorem isUnit_one_sub_smul_avoidOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) : IsUnit (1 - t • avoidOpCLM κ U) :=
  isUnit_one_sub_smul_of_norm_le_one (norm_avoidOpCLM_le_one κ U) ht

/-- Neumann series $(I - t B)^{-1} = \sum_{n=0}^\infty (t B)^n$ for `|t| < 1`. -/
theorem inverse_one_sub_smul_avoidOpCLM_eq_tsum (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) :
    Ring.inverse (1 - t • avoidOpCLM κ U) = ∑' n : ℕ, (t • avoidOpCLM κ U) ^ n :=
  inverse_one_sub_smul_eq_tsum_of_norm_le_one (norm_avoidOpCLM_le_one κ U) ht

/-- Neumann series $(I - t B)^{-1} = \sum_{n=0}^\infty t^n B^n$ for `|t| < 1`. -/
theorem inverse_one_sub_smul_avoidOpCLM_eq_tsum_smul_pow (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {t : ℝ} (ht : |t| < 1) :
    Ring.inverse (1 - t • avoidOpCLM κ U) = ∑' n : ℕ, (t ^ n) • (avoidOpCLM κ U ^ n) := by
  rw [inverse_one_sub_smul_avoidOpCLM_eq_tsum κ U ht]
  exact tsum_congr fun n ↦ smul_pow t (avoidOpCLM κ U) n

/-- Right-inverse identity $(I - t B)(I - t B)^{-1} = I$ for `|t| < 1`. -/
theorem mul_inverse_one_sub_smul_avoidOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) :
    (1 - t • avoidOpCLM κ U) * Ring.inverse (1 - t • avoidOpCLM κ U) = 1 :=
  Ring.mul_inverse_cancel _ (isUnit_one_sub_smul_avoidOpCLM κ U ht)

/-- Left-inverse identity $(I - t B)^{-1}(I - t B) = I$ for `|t| < 1`. -/
theorem inverse_mul_one_sub_smul_avoidOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) :
    Ring.inverse (1 - t • avoidOpCLM κ U) * (1 - t • avoidOpCLM κ U) = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_one_sub_smul_avoidOpCLM κ U ht)

/-- Zero-visits generating vector as a power series
$G(t, 0) = \sum_{n=0}^\infty t^n B^n \mathbf{1}$. -/
theorem occupancyGenVec_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (t : ℝ) :
    occupancyGenVec κ U t 0 = ∑' n : ℕ, (t ^ n) • ((avoidOpCLM κ U ^ n) onesVec) := by
  rw [occupancyGenVec_eq_tsum_add]
  exact tsum_congr fun n ↦ by rw [Nat.add_zero, occupancyVec_zero_eq_pow]

/-- Closed resolvent formula $G(t, 0) = (I - t B)^{-1} \mathbf{1}$ for `|t| < 1`. -/
theorem occupancyGenVec_zero_eq_inverse (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) :
    occupancyGenVec κ U t 0 = Ring.inverse (1 - t • avoidOpCLM κ U) onesVec := by
  have hsum : Summable fun n : ℕ ↦ (t • avoidOpCLM κ U) ^ n :=
    summable_geometric_of_norm_lt_one
      (norm_smul_lt_one_of_norm_le_one (norm_avoidOpCLM_le_one κ U) ht)
  rw [occupancyGenVec_zero, inverse_one_sub_smul_avoidOpCLM_eq_tsum κ U ht]
  have hev := (ContinuousLinearMap.apply ℝ (lp (fun _ : S ↦ ℝ) ⊤) onesVec).map_tsum hsum
  change _ = (ContinuousLinearMap.apply ℝ (lp (fun _ : S ↦ ℝ) ⊤) onesVec)
    (∑' n : ℕ, (t • avoidOpCLM κ U) ^ n)
  rw [hev]; exact tsum_congr fun n ↦ by rw [smul_pow]; rfl

/-- Generating-function step equation $G(t, k) = A G(t, k - 1) + t B G(t, k)$ for `|t| < 1` and
`1 ≤ k`. -/
theorem occupancyGenVec_step (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) {k : ℕ} (hk : 1 ≤ k) :
    occupancyGenVec κ U t k =
      visitOpCLM κ U (occupancyGenVec κ U t (k - 1)) +
      (t • avoidOpCLM κ U) (occupancyGenVec κ U t k) := by
  set j := k - 1; have hkj : k = j + 1 := (Nat.sub_add_cancel hk).symm; rw [hkj]
  have hsum_j := summable_occupancyGenVec_add κ U ht j
  have hsum_succ := summable_occupancyGenVec_add κ U ht (j + 1)
  have hA : Summable fun m : ℕ ↦ visitOpCLM κ U ((t ^ m) • occupancyVec κ U (m + j) j) :=
    (visitOpCLM κ U).summable hsum_j
  have hB : Summable fun m : ℕ ↦ avoidOpCLM κ U ((t ^ m) • occupancyVec κ U (m + j) (j + 1)) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg t) ht) fun m ↦ ?_
    calc ‖avoidOpCLM κ U ((t ^ m) • occupancyVec κ U (m + j) (j + 1))‖
        ≤ ‖avoidOpCLM κ U‖ * ‖(t ^ m) • occupancyVec κ U (m + j) (j + 1)‖ :=
          (avoidOpCLM κ U).le_opNorm _
      _ ≤ 1 * (|t| ^ m * 1) := by
          refine mul_le_mul (norm_avoidOpCLM_le_one κ U) ?_ (norm_nonneg _) zero_le_one
          rw [norm_smul, Real.norm_eq_abs, abs_pow]
          exact mul_le_mul_of_nonneg_left
            (norm_occupancyVec_le_one κ U (m + j) (j + 1)) (pow_nonneg (abs_nonneg t) m)
      _ = |t| ^ m := by ring
  have hterm : (fun m : ℕ ↦ (t ^ m) • occupancyVec κ U (m + (j + 1)) (j + 1)) =
      fun m : ℕ ↦ visitOpCLM κ U ((t ^ m) • occupancyVec κ U (m + j) j) +
        avoidOpCLM κ U ((t ^ m) • occupancyVec κ U (m + j) (j + 1)) := by
    ext m; rw [show m + (j + 1) = (m + j) + 1 from by omega, occupancyVec_succ_succ, smul_add,
      map_smul, map_smul]
  conv_lhs => rw [occupancyGenVec_eq_tsum_add κ U t (j + 1), hterm, Summable.tsum_add hA hB]
  congr 1
  · rw [← (visitOpCLM κ U).map_tsum hsum_j, ← occupancyGenVec_eq_tsum_add]
  · rw [hB.tsum_eq_zero_add]
    have h0 : avoidOpCLM κ U ((t ^ 0) • occupancyVec κ U (0 + j) (j + 1)) = 0 := by
      rw [zero_add, occupancyVec_eq_zero_of_lt κ U (Nat.lt_succ_self j), smul_zero, map_zero]
    rw [h0, zero_add, occupancyGenVec_eq_tsum_add κ U t (j + 1),
      (t • avoidOpCLM κ U).map_tsum hsum_succ]
    refine tsum_congr fun m ↦ ?_
    rw [smul_apply, ← map_smul, smul_smul, pow_succ',
      show m + 1 + j = m + (j + 1) from by omega]

/-- Resolvent recurrence $G(t, k) = (I - t B)^{-1} A G(t, k - 1)$ for `|t| < 1` and `1 ≤ k`. -/
theorem occupancyGenVec_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) {k : ℕ} (hk : 1 ≤ k) :
    occupancyGenVec κ U t k =
      (Ring.inverse (1 - t • avoidOpCLM κ U) * visitOpCLM κ U)
        (occupancyGenVec κ U t (k - 1)) := by
  have hsub : (1 - t • avoidOpCLM κ U) (occupancyGenVec κ U t k) =
      visitOpCLM κ U (occupancyGenVec κ U t (k - 1)) := by
    change occupancyGenVec κ U t k - (t • avoidOpCLM κ U) (occupancyGenVec κ U t k) = _
    exact sub_eq_iff_eq_add.mpr (occupancyGenVec_step κ U ht hk)
  calc occupancyGenVec κ U t k
      = (Ring.inverse (1 - t • avoidOpCLM κ U) * (1 - t • avoidOpCLM κ U))
          (occupancyGenVec κ U t k) := by rw [inverse_mul_one_sub_smul_avoidOpCLM κ U ht]; rfl
    _ = Ring.inverse (1 - t • avoidOpCLM κ U)
          ((1 - t • avoidOpCLM κ U) (occupancyGenVec κ U t k)) := rfl
    _ = (Ring.inverse (1 - t • avoidOpCLM κ U) * visitOpCLM κ U)
          (occupancyGenVec κ U t (k - 1)) := by rw [hsub]; rfl

/-- Closed formula $G(t, k) = [(I - t B)^{-1} A]^k (I - t B)^{-1} \mathbf{1}$ for `|t| < 1`. -/
theorem occupancyGenVec_eq_pow (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) (k : ℕ) :
    occupancyGenVec κ U t k =
      ((Ring.inverse (1 - t • avoidOpCLM κ U) * visitOpCLM κ U) ^ k *
        Ring.inverse (1 - t • avoidOpCLM κ U)) onesVec := by
  induction k with
  | zero => rw [pow_zero, one_mul]; exact occupancyGenVec_zero_eq_inverse κ U ht
  | succ k ih =>
    rw [occupancyGenVec_rec κ U ht (Nat.le_add_left 1 k), Nat.add_sub_cancel, ih, pow_succ',
      mul_assoc]; rfl

end GeneratingFunctionsOperators

/-! ### 5. Block-partitioned operators on $U$ and $U^c$ -/

section PureBlockAlgebra

variable {S : Type*}

private def lpRestrict {S : Type*} (A : Set S) (v : lp (fun _ : S ↦ ℝ) ⊤) :
    lp (fun _ : A ↦ ℝ) ⊤ :=
  ⟨fun i : A ↦ v i.1, ⟨‖v‖, by
    rintro _ ⟨i, rfl⟩; exact lp.norm_apply_le_norm ENNReal.top_ne_zero v i.1⟩⟩

private def lpGlueFn {S : Type*} (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) (s : S) : ℝ :=
  @dite ℝ (s ∈ U) (Classical.propDecidable (s ∈ U)) (fun hs ↦ p.1 ⟨s, hs⟩) (fun hs ↦ p.2 ⟨s, hs⟩)

private lemma lpGlueFn_of_mem {S : Type*} (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) {s : S} (hs : s ∈ U) :
    lpGlueFn U p s = p.1 ⟨s, hs⟩ := by unfold lpGlueFn; exact dite_eq_left hs

private lemma lpGlueFn_of_notMem {S : Type*} (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) {s : S} (hs : s ∉ U) :
    lpGlueFn U p s = p.2 ⟨s, hs⟩ := by unfold lpGlueFn; exact dite_eq_right hs

private lemma norm_lpGlueFn_le {S : Type*} (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) (s : S) :
    ‖lpGlueFn U p s‖ ≤ ‖p‖ := by
  by_cases hs : s ∈ U
  · rw [lpGlueFn_of_mem U p hs]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.1 ⟨s, hs⟩).trans (norm_fst_le p)
  · rw [lpGlueFn_of_notMem U p hs]
    exact (lp.norm_apply_le_norm ENNReal.top_ne_zero p.2 ⟨s, hs⟩).trans (norm_snd_le p)

private def lpGlue {S : Type*} (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) : lp (fun _ : S ↦ ℝ) ⊤ :=
  ⟨lpGlueFn U p, ⟨‖p‖, by rintro _ ⟨s, rfl⟩; exact norm_lpGlueFn_le U p s⟩⟩

/-- Continuous linear equivalence splitting $\ell^\infty(S, \mathbb{R})$ into
$\ell^\infty(U, \mathbb{R}) \times \ell^\infty(U^c, \mathbb{R})$. -/
def lpSplitCLM (U : Set S) :
    lp (fun _ : S ↦ ℝ) ⊤ ≃L[ℝ] lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ :=
  LinearEquiv.toContinuousLinearEquivOfBounds
    { toFun := fun v ↦ (lpRestrict U v, lpRestrict Uᶜ v)
      map_add' := fun _ _ ↦ by ext <;> rfl
      map_smul' := fun _ _ ↦ by ext <;> rfl
      invFun := lpGlue U
      left_inv := fun _ ↦ by
        ext s; by_cases hs : s ∈ U
        · exact lpGlueFn_of_mem U _ hs
        · exact lpGlueFn_of_notMem U _ hs
      right_inv := fun p ↦
        Prod.ext (lp.ext <| funext fun ⟨_, hs⟩ ↦ lpGlueFn_of_mem U p hs)
          (lp.ext <| funext fun ⟨_, hs⟩ ↦ lpGlueFn_of_notMem U p hs) }
    1 1
    (fun v ↦ by
      rw [one_mul, Prod.norm_def]
      exact max_le
        (lp.norm_le_of_forall_le (norm_nonneg v) fun i ↦
          lp.norm_apply_le_norm ENNReal.top_ne_zero v i.1)
        (lp.norm_le_of_forall_le (norm_nonneg v) fun i ↦
          lp.norm_apply_le_norm ENNReal.top_ne_zero v i.1))
    (fun p ↦ by rw [one_mul]; exact lp.norm_le_of_forall_le (norm_nonneg p) (norm_lpGlueFn_le U p))

/-- First component of `lpSplitCLM U v` evaluated on `U`. -/
@[simp, grind =]
theorem lpSplitCLM_fst_apply (U : Set S) (v : lp (fun _ : S ↦ ℝ) ⊤) (i : U) :
    (lpSplitCLM U v).1 i = v i.1 := by rfl

/-- Second component of `lpSplitCLM U v` evaluated on `Uᶜ`. -/
@[simp, grind =]
theorem lpSplitCLM_snd_apply (U : Set S) (v : lp (fun _ : S ↦ ℝ) ⊤) (i : (Uᶜ : Set S)) :
    (lpSplitCLM U v).2 i = v i.1 := by rfl

/-- Evaluation of `(lpSplitCLM U).symm p` on `s ∈ U`. -/
theorem lpSplitCLM_symm_apply_of_mem (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) {s : S} (hs : s ∈ U) :
    (lpSplitCLM U).symm p s = p.1 ⟨s, hs⟩ := by unfold lpSplitCLM; exact lpGlueFn_of_mem U p hs

/-- Evaluation of `(lpSplitCLM U).symm p` on `s ∉ U`. -/
theorem lpSplitCLM_symm_apply_of_notMem (U : Set S)
    (p : lp (fun _ : U ↦ ℝ) ⊤ × lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) {s : S} (hs : s ∉ U) :
    (lpSplitCLM U).symm p s = p.2 ⟨s, hs⟩ := by unfold lpSplitCLM; exact lpGlueFn_of_notMem U p hs

/-- Bounded $2 \times 2$ block operator on $\ell^\infty(S, \mathbb{R})$ across $U$ and $U^c$. -/
def blockOpCLM (U : Set S)
    (T₁₁ : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤)
    (T₁₂ : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤)
    (T₂₁ : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤)
    (T₂₂ : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) :
    lp (fun _ : S ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : S ↦ ℝ) ⊤ :=
  (lpSplitCLM U).symm.toContinuousLinearMap.comp
    (((T₁₁.comp (.fst ℝ _ _) + T₁₂.comp (.snd ℝ _ _)).prod
      (T₂₁.comp (.fst ℝ _ _) + T₂₂.comp (.snd ℝ _ _))).comp
      (lpSplitCLM U).toContinuousLinearMap)

/-- Action of `blockOpCLM` in split `(U, Uᶜ)` coordinates. -/
@[simp, grind =]
theorem lpSplitCLM_blockOpCLM_apply (U : Set S)
    (T₁₁ : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤)
    (T₁₂ : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤)
    (T₂₁ : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤)
    (T₂₂ : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤)
    (v : lp (fun _ : S ↦ ℝ) ⊤) :
    lpSplitCLM U (blockOpCLM U T₁₁ T₁₂ T₂₁ T₂₂ v) =
      (T₁₁ (lpSplitCLM U v).1 + T₁₂ (lpSplitCLM U v).2,
       T₂₁ (lpSplitCLM U v).1 + T₂₂ (lpSplitCLM U v).2) := by simp [blockOpCLM]

private lemma ext_of_lpSplitCLM (U : Set S)
    {L R : lp (fun _ : S ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : S ↦ ℝ) ⊤}
    (h : ∀ v, lpSplitCLM U (L v) = lpSplitCLM U (R v)) : L = R :=
  ContinuousLinearMap.ext fun v ↦ (lpSplitCLM U).injective (h v)

/-- Identity block matrix $\begin{pmatrix} I & 0 \\ 0 & I \end{pmatrix} = I$. -/
@[simp]
theorem blockOpCLM_one (U : Set S) : blockOpCLM U 1 0 0 1 = 1 :=
  ext_of_lpSplitCLM U fun _ ↦ by simp

/-- Zero block matrix $\begin{pmatrix} 0 & 0 \\ 0 & 0 \end{pmatrix} = 0$. -/
@[simp]
theorem blockOpCLM_zero (U : Set S) : blockOpCLM U 0 0 0 0 = 0 :=
  ext_of_lpSplitCLM U fun _ ↦ by simp

section BlockAlgebraLemmas

variable (U : Set S)
  (A₁₁ B₁₁ : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤)
  (A₁₂ B₁₂ : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤)
  (A₂₁ B₂₁ : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤)
  (A₂₂ B₂₂ : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤)

/-- Addition of $2 \times 2$ block operators. -/
theorem blockOpCLM_add :
    blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ + blockOpCLM U B₁₁ B₁₂ B₂₁ B₂₂ =
      blockOpCLM U (A₁₁ + B₁₁) (A₁₂ + B₁₂) (A₂₁ + B₂₁) (A₂₂ + B₂₂) :=
  ext_of_lpSplitCLM U fun v ↦ by
    change lpSplitCLM U (blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ v + blockOpCLM U B₁₁ B₁₂ B₂₁ B₂₂ v) = _
    rw [map_add, lpSplitCLM_blockOpCLM_apply, lpSplitCLM_blockOpCLM_apply,
      lpSplitCLM_blockOpCLM_apply, Prod.mk_add_mk]
    exact Prod.ext (by simp; abel) (by simp; abel)

/-- Scalar multiplication of a $2 \times 2$ block operator. -/
theorem blockOpCLM_smul (c : ℝ) :
    c • blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ =
      blockOpCLM U (c • A₁₁) (c • A₁₂) (c • A₂₁) (c • A₂₂) :=
  ext_of_lpSplitCLM U fun v ↦ by
    change lpSplitCLM U (c • blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ v) = _
    rw [map_smul, lpSplitCLM_blockOpCLM_apply, lpSplitCLM_blockOpCLM_apply]; simp [smul_add]

/-- Subtraction of $2 \times 2$ block operators. -/
theorem blockOpCLM_sub :
    blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ - blockOpCLM U B₁₁ B₁₂ B₂₁ B₂₂ =
      blockOpCLM U (A₁₁ - B₁₁) (A₁₂ - B₁₂) (A₂₁ - B₂₁) (A₂₂ - B₂₂) := by
  have hneg : -blockOpCLM U B₁₁ B₁₂ B₂₁ B₂₂ = blockOpCLM U (-B₁₁) (-B₁₂) (-B₂₁) (-B₂₂) := by
    simpa using blockOpCLM_smul U B₁₁ B₁₂ B₂₁ B₂₂ (-1)
  simp only [sub_eq_add_neg, hneg, blockOpCLM_add]

/-- Multiplication (composition) of $2 \times 2$ block operators. -/
theorem blockOpCLM_mul :
    blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ * blockOpCLM U B₁₁ B₁₂ B₂₁ B₂₂ =
      blockOpCLM U
        (A₁₁ * B₁₁ + A₁₂.comp B₂₁) (A₁₁.comp B₁₂ + A₁₂.comp B₂₂)
        (A₂₁.comp B₁₁ + A₂₂.comp B₂₁) (A₂₁.comp B₁₂ + A₂₂.comp B₂₂) :=
  ext_of_lpSplitCLM U fun v ↦ by
    change lpSplitCLM U (blockOpCLM U A₁₁ A₁₂ A₂₁ A₂₂ (blockOpCLM U B₁₁ B₁₂ B₂₁ B₂₂ v)) = _
    rw [lpSplitCLM_blockOpCLM_apply, lpSplitCLM_blockOpCLM_apply, lpSplitCLM_blockOpCLM_apply]
    refine Prod.ext ?_ ?_ <;>
    · simp only [map_add, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_def]
      abel

end BlockAlgebraLemmas

end PureBlockAlgebra

section BlockVectors

variable {S : Type*} [MeasurableSpace S]

/-- Restriction $g_U(n, k) \in \ell^\infty(U, \mathbb{R})$ of `occupancyVec` to `U`. -/
def occupancyVecU (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) :
    lp (fun _ : U ↦ ℝ) ⊤ := (lpSplitCLM U (occupancyVec κ U n k)).1

/-- Coordinate evaluation of `occupancyVecU`. -/
@[simp, grind =]
theorem occupancyVecU_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) (i : U) :
    occupancyVecU κ U n k i = occupancyProb κ U i.1 n k := by rfl

/-- Restriction $g_{U^c}(n, k) \in \ell^\infty(U^c, \mathbb{R})$ of `occupancyVec` to `U^c`. -/
def occupancyVecUc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) :
    lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ := (lpSplitCLM U (occupancyVec κ U n k)).2

/-- Coordinate evaluation of `occupancyVecUc`. -/
@[simp, grind =]
theorem occupancyVecUc_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ)
    (i : (Uᶜ : Set S)) : occupancyVecUc κ U n k i = occupancyProb κ U i.1 n k := by rfl

/-- Block-vector decomposition $g(n, k) = (g_U(n, k), g_{U^c}(n, k))$. -/
theorem lpSplitCLM_occupancyVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n k : ℕ) :
    lpSplitCLM U (occupancyVec κ U n k) = (occupancyVecU κ U n k, occupancyVecUc κ U n k) := by
  exact Prod.ext rfl rfl

end BlockVectors

section BlockTransitionOperators

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Block sub-operator $P_{UU} : \ell^\infty(U, \mathbb{R}) \to \ell^\infty(U, \mathbb{R})$. -/
def subOpUU (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤ :=
  mkSubStochasticCLM (fun (i j : U) ↦ (κ i.1).real {j.1}) (fun _ _ ↦ measureReal_nonneg)
    (fun i ↦ (summable_measureReal_singleton (κ i.1)).comp_injective Subtype.val_injective)
    (fun i ↦ (tsum_subtype_measureReal_singleton (κ i.1) U).trans_le (probReal_le_one' (κ i.1) U))

/-- Coordinate evaluation of `subOpUU`. -/
@[simp, grind =]
theorem subOpUU_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (v : lp (fun _ : U ↦ ℝ) ⊤) (i : U) :
    subOpUU κ U v i = ∑' j : U, (κ i.1).real {j.1} * v j := by rfl

/-- The operator norm of `subOpUU κ U` is at most `1`. -/
theorem norm_subOpUU_le_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    ‖subOpUU κ U‖ ≤ 1 := by unfold subOpUU; exact norm_mkSubStochasticCLM_le_one _ _ _ _

/-- Block sub-operator $P_{UU^c} : \ell^\infty(U^c, \mathbb{R}) \to \ell^\infty(U, \mathbb{R})$. -/
def subOpUUc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤ :=
  mkSubStochasticCLM (fun (i : U) (j : (Uᶜ : Set S)) ↦ (κ i.1).real {j.1})
    (fun _ _ ↦ measureReal_nonneg)
    (fun i ↦ (summable_measureReal_singleton (κ i.1)).comp_injective Subtype.val_injective)
    (fun i ↦ (tsum_subtype_measureReal_singleton (κ i.1) Uᶜ).trans_le
      (probReal_le_one' (κ i.1) Uᶜ))

/-- Coordinate evaluation of `subOpUUc`. -/
@[simp, grind =]
theorem subOpUUc_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (v : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) (i : U) :
    subOpUUc κ U v i = ∑' j : (Uᶜ : Set S), (κ i.1).real {j.1} * v j := by rfl

/-- Block sub-operator $P_{U^c U} : \ell^\infty(U, \mathbb{R}) \to \ell^\infty(U^c, \mathbb{R})$. -/
def subOpUcU (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ :=
  mkSubStochasticCLM (fun (i : (Uᶜ : Set S)) (j : U) ↦ (κ i.1).real {j.1})
    (fun _ _ ↦ measureReal_nonneg)
    (fun i ↦ (summable_measureReal_singleton (κ i.1)).comp_injective Subtype.val_injective)
    (fun i ↦ (tsum_subtype_measureReal_singleton (κ i.1) U).trans_le (probReal_le_one' (κ i.1) U))

/-- Coordinate evaluation of `subOpUcU`. -/
@[simp, grind =]
theorem subOpUcU_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (v : lp (fun _ : U ↦ ℝ) ⊤) (i : (Uᶜ : Set S)) :
    subOpUcU κ U v i = ∑' j : U, (κ i.1).real {j.1} * v j := by rfl

/-- Block sub-operator
$P_{U^c U^c} : \ell^\infty(U^c, \mathbb{R}) \to \ell^\infty(U^c, \mathbb{R})$. -/
def subOpUcUc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ := subOpUU κ Uᶜ

/-- Coordinate evaluation of `subOpUcUc`. -/
@[simp, grind =]
theorem subOpUcUc_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (v : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) (i : (Uᶜ : Set S)) :
    subOpUcUc κ U v i = ∑' j : (Uᶜ : Set S), (κ i.1).real {j.1} * v j := by rfl

/-- The operator norm of `subOpUcUc κ U` is at most `1`. -/
theorem norm_subOpUcUc_le_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    ‖subOpUcUc κ U‖ ≤ 1 := by unfold subOpUcUc; exact norm_subOpUU_le_one κ Uᶜ

/-- Block-operator decomposition $A = \begin{pmatrix} P_{UU} & 0 \\ P_{U^c U} & 0 \end{pmatrix}$. -/
theorem visitOpCLM_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    visitOpCLM κ U = blockOpCLM U (subOpUU κ U) 0 (subOpUcU κ U) 0 :=
  ext_of_lpSplitCLM U fun v ↦ by
    rw [lpSplitCLM_blockOpCLM_apply]
    refine Prod.ext (lp.ext <| funext fun _ ↦ ?_) (lp.ext <| funext fun _ ↦ ?_) <;> simp

/-- Block-operator decomposition
$B = \begin{pmatrix} 0 & P_{UU^c} \\ 0 & P_{U^c U^c} \end{pmatrix}$. -/
theorem avoidOpCLM_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    avoidOpCLM κ U = blockOpCLM U 0 (subOpUUc κ U) 0 (subOpUcUc κ U) :=
  ext_of_lpSplitCLM U fun v ↦ by
    rw [lpSplitCLM_blockOpCLM_apply]
    refine Prod.ext (lp.ext <| funext fun _ ↦ ?_) (lp.ext <| funext fun _ ↦ ?_) <;> simp

/-- Block-operator decomposition
$P = \begin{pmatrix} P_{UU} & P_{UU^c} \\ P_{U^c U} & P_{U^c U^c} \end{pmatrix}$. -/
theorem transitionOpCLM_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    transitionOpCLM κ =
      blockOpCLM U (subOpUU κ U) (subOpUUc κ U) (subOpUcU κ U) (subOpUcUc κ U) := by
  rw [← visitOpCLM_add_avoidOpCLM κ U, visitOpCLM_eq_blockOpCLM, avoidOpCLM_eq_blockOpCLM,
    blockOpCLM_add]; simp

/-- Block-operator power formula for $B^n$ (`1 ≤ n`). -/
theorem avoidOpCLM_pow_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n : ℕ} (hn : 1 ≤ n) :
    avoidOpCLM κ U ^ n =
      blockOpCLM U 0 ((subOpUUc κ U).comp (subOpUcUc κ U ^ (n - 1))) 0 (subOpUcUc κ U ^ n) := by
  set m := n - 1; have hnm : n = m + 1 := (Nat.sub_add_cancel hn).symm; rw [hnm]
  induction m with
  | zero =>
    have hc : (subOpUUc κ U).comp (1 : lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ →L[ℝ]
        lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤) = subOpUUc κ U := by ext v i; rfl
    simpa [hc] using avoidOpCLM_eq_blockOpCLM κ U
  | succ m ih =>
    rw [pow_succ (avoidOpCLM κ U) (m + 1), ih, avoidOpCLM_eq_blockOpCLM κ U, blockOpCLM_mul]
    have h12 : ((subOpUUc κ U).comp (subOpUcUc κ U ^ m)).comp (subOpUcUc κ U) =
        (subOpUUc κ U).comp (subOpUcUc κ U ^ (m + 1)) := by
      ext v i; simp [pow_succ, ContinuousLinearMap.mul_def]
    have h22 : (subOpUcUc κ U ^ (m + 1)).comp (subOpUcUc κ U) = subOpUcUc κ U ^ (m + 1 + 1) := by
      rw [← ContinuousLinearMap.mul_def, ← pow_succ]
    simp [h12, h22]

/-- For `|t| < 1`, `1 - t • subOpUcUc κ U` is invertible on $\ell^\infty(U^c, \mathbb{R})$. -/
theorem isUnit_one_sub_smul_subOpUcUc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {t : ℝ} (ht : |t| < 1) : IsUnit (1 - t • subOpUcUc κ U) :=
  isUnit_one_sub_smul_of_norm_le_one (norm_subOpUcUc_le_one κ U) ht

/-- Block-triangular resolvent identity for $(I - t B)^{-1}$ when `|t| < 1`. -/
theorem inverse_one_sub_smul_avoidOpCLM_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {t : ℝ} (ht : |t| < 1) :
    Ring.inverse (1 - t • avoidOpCLM κ U) =
      blockOpCLM U 1 (t • (subOpUUc κ U).comp (Ring.inverse (1 - t • subOpUcUc κ U)))
        0 (Ring.inverse (1 - t • subOpUcUc κ U)) := by
  let R₂₂ := Ring.inverse (1 - t • subOpUcUc κ U)
  let M := blockOpCLM U 1 (t • (subOpUUc κ U).comp R₂₂) 0 R₂₂
  have hR₂₂ : (1 - t • subOpUcUc κ U).comp R₂₂ = 1 := by
    rw [← ContinuousLinearMap.mul_def]
    exact Ring.mul_inverse_cancel _ (isUnit_one_sub_smul_subOpUcUc κ U ht)
  have h1B : 1 - t • avoidOpCLM κ U =
      blockOpCLM U 1 (-(t • subOpUUc κ U)) 0 (1 - t • subOpUcUc κ U) := by
    rw [← blockOpCLM_one U, avoidOpCLM_eq_blockOpCLM κ U, blockOpCLM_smul, blockOpCLM_sub]; simp
  have hmul : (1 - t • avoidOpCLM κ U) * M = 1 := by
    rw [h1B, blockOpCLM_mul]
    have h12 : (1 : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤).comp
          (t • (subOpUUc κ U).comp R₂₂) + (-(t • subOpUUc κ U)).comp R₂₂ = 0 := by ext v i; simp
    rw [h12, hR₂₂]; simp
  calc Ring.inverse (1 - t • avoidOpCLM κ U)
      = Ring.inverse (1 - t • avoidOpCLM κ U) * ((1 - t • avoidOpCLM κ U) * M) := by
        rw [hmul, mul_one]
    _ = (Ring.inverse (1 - t • avoidOpCLM κ U) * (1 - t • avoidOpCLM κ U)) * M :=
        (mul_assoc _ _ _).symm
    _ = M := by rw [inverse_mul_one_sub_smul_avoidOpCLM κ U ht, one_mul]

/-- Schur-complement operator $V = P_{UU} + t P_{UU^c} (I - t P_{U^c U^c})^{-1} P_{U^c U}$. -/
def schurOpV (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (t : ℝ) :
    lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤ :=
  subOpUU κ U +
    t • ((subOpUUc κ U).comp ((Ring.inverse (1 - t • subOpUcUc κ U)).comp (subOpUcU κ U)))

/-- Entrance-return operator $W = (I - t P_{U^c U^c})^{-1} P_{U^c U}$. -/
def schurOpW (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (t : ℝ) :
    lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤ :=
  (Ring.inverse (1 - t • subOpUcUc κ U)).comp (subOpUcU κ U)

/-- Block representation $(I - t B)^{-1} A = \begin{pmatrix} V & 0 \\ W & 0 \end{pmatrix}$. -/
theorem inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {t : ℝ} (ht : |t| < 1) :
    Ring.inverse (1 - t • avoidOpCLM κ U) * visitOpCLM κ U =
      blockOpCLM U (schurOpV κ U t) 0 (schurOpW κ U t) 0 := by
  rw [inverse_one_sub_smul_avoidOpCLM_eq_blockOpCLM κ U ht, visitOpCLM_eq_blockOpCLM κ U,
    blockOpCLM_mul]
  have h11 : (1 : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤) * subOpUU κ U +
      (t • (subOpUUc κ U).comp (Ring.inverse (1 - t • subOpUcUc κ U))).comp (subOpUcU κ U) =
      schurOpV κ U t := by unfold schurOpV; ext v i; simp
  have h21 : (0 : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : (Uᶜ : Set S) ↦ ℝ) ⊤).comp (subOpUU κ U) +
      (Ring.inverse (1 - t • subOpUcUc κ U)).comp (subOpUcU κ U) = schurOpW κ U t := by
    unfold schurOpW; simp
  rw [h11, h21]; simp

/-- Block-matrix formula for $[(I - t B)^{-1} A]^k$ when `|t| < 1` and `1 ≤ k`. -/
theorem pow_inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {t : ℝ} (ht : |t| < 1) {k : ℕ} (hk : 1 ≤ k) :
    (Ring.inverse (1 - t • avoidOpCLM κ U) * visitOpCLM κ U) ^ k =
      blockOpCLM U (schurOpV κ U t ^ k) 0
        ((schurOpW κ U t).comp (schurOpV κ U t ^ (k - 1))) 0 := by
  rw [inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM κ U ht]
  set m := k - 1; have hkm : k = m + 1 := (Nat.sub_add_cancel hk).symm; rw [hkm]
  induction m with
  | zero =>
    have hw : (schurOpW κ U t).comp
        (1 : lp (fun _ : U ↦ ℝ) ⊤ →L[ℝ] lp (fun _ : U ↦ ℝ) ⊤) = schurOpW κ U t := by ext v i; rfl
    simp [hw]
  | succ m ih =>
    rw [pow_succ _ (m + 1), ih, blockOpCLM_mul]
    have h11 : schurOpV κ U t ^ (m + 1) * schurOpV κ U t = schurOpV κ U t ^ (m + 1 + 1) :=
      (pow_succ _ _).symm
    have h21 : ((schurOpW κ U t).comp (schurOpV κ U t ^ m)).comp (schurOpV κ U t) =
        (schurOpW κ U t).comp (schurOpV κ U t ^ (m + 1)) := by
      ext v i; simp [pow_succ, ContinuousLinearMap.mul_def]
    simp [h11, h21]

/-- Factored block-matrix formula for $[(I - t B)^{-1} A]^k$ when `|t| < 1` and `1 ≤ k`. -/
theorem pow_inverse_avoidOpCLM_mul_visitOpCLM_eq_mul_blockOpCLM (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {t : ℝ} (ht : |t| < 1) {k : ℕ} (hk : 1 ≤ k) :
    (Ring.inverse (1 - t • avoidOpCLM κ U) * visitOpCLM κ U) ^ k =
      blockOpCLM U (schurOpV κ U t) 0 (schurOpW κ U t) 0 *
        blockOpCLM U (schurOpV κ U t ^ (k - 1)) 0 0 0 := by
  rw [pow_inverse_avoidOpCLM_mul_visitOpCLM_eq_blockOpCLM κ U ht hk, blockOpCLM_mul]
  have hpow : schurOpV κ U t * schurOpV κ U t ^ (k - 1) = schurOpV κ U t ^ k := by
    conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  simp [hpow]

end BlockTransitionOperators

/-! ### 6. Infinite-state Markov chain benchmark on $\mathbb{N}$ -/

section Benchmark

/-- Deterministic right-shift Markov kernel `m ↦ m + 1` on the infinite state space `ℕ`. -/
def rightShiftKernel : Kernel ℕ ℕ :=
  Kernel.transitionKernelOfMatrix Kernel.rightShiftMatrix

/-- `rightShiftKernel` is a Markov transition kernel on `ℕ`. -/
instance isMarkovKernel_rightShiftKernel : IsMarkovKernel rightShiftKernel :=
  Kernel.isMarkovKernel_transitionKernelOfMatrix Kernel.isStochasticMatrix_rightShiftMatrix

private lemma rightShiftKernel_real_singleton (u v : ℕ) :
    (rightShiftKernel u).real {v} = if v = u + 1 then 1 else 0 := by
  rw [rightShiftKernel, transitionKernelOfMatrix_real_singleton
    Kernel.isStochasticMatrix_rightShiftMatrix,
    ← Kernel.matrixPow_one Kernel.isStochasticMatrix_rightShiftMatrix u v,
    Kernel.matrixPow_rightShiftMatrix]

/-- Starting from `i ≥ 1` on `ℕ`, the right-shift chain never visits `{1}` at positive times. -/
theorem occupancyProb_rightShiftKernel_singleton_one_zero {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    occupancyProb rightShiftKernel ({1} : Set ℕ) i n 0 = 1 := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [occupancyProb_zero_succ]
    have hi1 : i + 1 ∈ (({1} : Set ℕ)ᶜ : Set ℕ) := by simp; omega
    rw [tsum_eq_single ⟨i + 1, hi1⟩]
    · simp [rightShiftKernel_real_singleton, ih (by omega : 1 ≤ i + 1)]
    · rintro ⟨j, _⟩ hne
      have hji : j ≠ i + 1 := fun h ↦ hne (Subtype.ext h)
      simp [rightShiftKernel_real_singleton, hji]

/-- Starting from `0` on `ℕ`, the right-shift chain visits `{1}` once for every `n ≥ 1`. -/
theorem occupancyProb_rightShiftKernel_singleton_one_from_zero {n : ℕ} (hn : 1 ≤ n) :
    occupancyProb rightShiftKernel ({1} : Set ℕ) 0 n 1 = 1 := by
  rw [← Nat.sub_add_cancel hn, occupancyProb_succ_succ]
  have hU : (∑' j : ({1} : Set ℕ), (rightShiftKernel 0).real {(j : ℕ)} *
      occupancyProb rightShiftKernel ({1} : Set ℕ) j (n - 1) 0) = 1 := by
    rw [tsum_eq_single ⟨1, mem_singleton 1⟩]
    · simp [rightShiftKernel_real_singleton,
        occupancyProb_rightShiftKernel_singleton_one_zero le_rfl (n - 1)]
    · rintro ⟨j, hj⟩ hne; exact False.elim (hne (Subtype.ext (mem_singleton_iff.mp hj)))
  have hUc : (∑' j : (({1} : Set ℕ)ᶜ : Set ℕ), (rightShiftKernel 0).real {(j : ℕ)} *
      occupancyProb rightShiftKernel ({1} : Set ℕ) j (n - 1) 1) = 0 := by
    refine (tsum_congr fun ⟨j, hj⟩ ↦ ?_).trans tsum_zero
    have hj1 : j ≠ 1 := hj; simp [rightShiftKernel_real_singleton, hj1]
  rw [hU, hUc, add_zero]

/-- Explicit generating function on `ℕ`: for `|t| < 1`,
`occupancyGenFun rightShiftKernel {1} 0 t 1 = (1 - t)⁻¹`. -/
theorem occupancyGenFun_rightShiftKernel_singleton_one_from_zero {t : ℝ} (ht : |t| < 1) :
    occupancyGenFun rightShiftKernel ({1} : Set ℕ) 0 t 1 = (1 - t)⁻¹ := by
  rw [occupancyGenFun_eq_tsum_add]
  have hcongr : (fun m : ℕ ↦
      occupancyProb rightShiftKernel ({1} : Set ℕ) 0 (m + 1) 1 * t ^ m) = fun m : ℕ ↦ t ^ m := by
    ext m
    rw [occupancyProb_rightShiftKernel_singleton_one_from_zero (Nat.le_add_left 1 m), one_mul]
  rw [hcongr, tsum_geometric_of_abs_lt_one ht]

end Benchmark

end Papers.arxiv_2503_17647
