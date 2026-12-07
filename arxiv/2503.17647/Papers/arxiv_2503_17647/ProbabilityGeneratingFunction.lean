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

public import Papers.arxiv_2503_17647.GeneralSetup
public import TauCeti.Probability.GeneratingFunction
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Conditional Probability Generating Functions and Expected Occupancy Times

Formalization under standard Lean axioms of Section 3 ("Concluding remarks") of Phil Pollett,
"A note on the state occupancy distribution for Markov chains" (`arXiv:2503.17647`).

Given a discrete-time homogeneous Markov chain $(X_n, n \ge 0)$ on a countable measurable state
space $S$ with transition kernel $\kappa$ and target subset $U \subseteq S$, we study the
conditional probability generating function $H_i(n, z) = \mathbb{E}(z^{N_n} \mid X_0 = i)$ of the
positive-time occupancy count $N_n = \sum_{m=1}^n \mathbf{1}_{\{X_m \in U\}}$, the corresponding
bounded column vector $H(n, z) \in \ell^\infty(S, \mathbb{R})$, its operator recurrence and matrix
power representation $(B + A z)^n \mathbf{1}$, the non-commutativity of the restricted transition
operators $A$ and $B$, and the expected occupancy vector $e(n) = (e_i(n))_{i \in S}$ obtained by
differentiating $H(n, z)$ and letting $z \uparrow 1$.

## Main declarations

* `Papers.arxiv_2503_17647.occupancyPGF`, `Papers.arxiv_2503_17647.occupancyPGFVec`:
  conditional probability generating function $H_i(n, z)$ defined via `TauCeti.Probability.pgf`
  and its $\ell^\infty(S, \mathbb{R})$ column vector $H(n, z)$, with realization bridge
  `cond_pgf_occupancyCount_eq_occupancyPGF`, polynomial expansion `occupancyPGF_eq_sum_Icc`, and
  coordinate evaluation `occupancyPGFVec_apply`.
* `Papers.arxiv_2503_17647.occupancyPGFVec_one`,
  `Papers.arxiv_2503_17647.occupancyPGFVec_succ`,
  `Papers.arxiv_2503_17647.occupancyPGFVec_rec`,
  `Papers.arxiv_2503_17647.occupancyPGFVec_eq_pow`: forward operator recurrence
  $H(n, z) = (B + A z) H(n - 1, z)$ and operator-power formula $H(n, z) = (B + A z)^n \mathbf{1}$.
* `Papers.arxiv_2503_17647.visitOpCLM_mul_avoidOpCLM_ne_rightShiftKernel`: explicit infinite-state
  witness that the restricted transition operators $A$ and $B$ do not commute in general.
* `Papers.arxiv_2503_17647.expectedOccupancy`,
  `Papers.arxiv_2503_17647.expectedOccupancyVec`: conditional expected occupancy time
  $e_i(n) = \mathbb{E}(N_n \mid X_0 = i)$ and its $\ell^\infty(S, \mathbb{R})$ vector $e(n)$, with
  conditional-expectation bridge `cond_integral_occupancyCount_eq_expectedOccupancy`, singleton
  potential bridge `expectedOccupancy_singleton_eq_sum`, and moment sum
  `expectedOccupancy_eq_sum_Icc`.
* `Papers.arxiv_2503_17647.hasDerivAt_occupancyPGF_one`,
  `Papers.arxiv_2503_17647.tendsto_deriv_occupancyPGF_nhdsLT_one`,
  `Papers.arxiv_2503_17647.hasDerivAt_occupancyPGFVec_one`,
  `Papers.arxiv_2503_17647.tendsto_deriv_occupancyPGFVec_nhdsLT_one`: recovery of $e_i(n)$ and
  $e(n)$ by differentiating $H_i(n, z)$ and $H(n, z)$ and taking $z \uparrow 1$.
* `Papers.arxiv_2503_17647.expectedOccupancyVec_one`,
  `Papers.arxiv_2503_17647.expectedOccupancyVec_rec`,
  `Papers.arxiv_2503_17647.expectedOccupancyVec_eq_sum_pow`: recurrence
  $e(n) = P e(n - 1) + A \mathbf{1}$ with $e(1) = A \mathbf{1}$ and finite potential-operator sum
  $e(n) = (I + P + \dots + P^{n - 1}) A \mathbf{1}$.

## Source correspondence

* Section 3 (`main.tex` lines 422–428): `occupancyPGF`, `cond_pgf_occupancyCount_eq_occupancyPGF`,
  `occupancyPGF_eq_sum_Icc`, `occupancyPGFVec`, `occupancyPGFVec_apply`.
* Section 3, `\label{Hnz}` (`main.tex` lines 429–437): `occupancyPGFVec_zero`,
  `occupancyPGFVec_one`, `occupancyPGFVec_succ`, `occupancyPGFVec_rec`, `occupancyPGFVec_eq_pow`,
  `visitOpCLM_mul_avoidOpCLM_ne_rightShiftKernel`.
* Section 3 (`main.tex` lines 438–446): `expectedOccupancy`, `expectedOccupancyVec`,
  `cond_integral_occupancyCount_eq_expectedOccupancy`, `expectedOccupancy_singleton_eq_sum`,
  `expectedOccupancy_eq_sum_Icc`, `hasDerivAt_occupancyPGF`, `hasDerivAt_occupancyPGF_one`,
  `tendsto_deriv_occupancyPGF_nhdsLT_one`, `hasDerivAt_occupancyPGFVec_one`,
  `tendsto_deriv_occupancyPGFVec_nhdsLT_one`, `expectedOccupancyVec_one`,
  `expectedOccupancyVec_succ`, `expectedOccupancyVec_rec`, `expectedOccupancyVec_eq_sum_pow`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open TauCeti TauCeti.Probability
open scoped ENNReal NNReal BigOperators Topology Ring

namespace Papers.arxiv_2503_17647

/-! ### 1. Conditional probability generating function $H_i(n, z)$ and vector $H(n, z)$ -/

section OccupancyPGFBasic

variable {S : Type*} [MeasurableSpace S]

/-- Conditional probability generating function
$H_i(n, z) = \mathbb{E}_i(z^{N_n})$ of the positive-time occupancy count `occupancyCount U · n`
started at `i : S`, defined via `TauCeti.Probability.pgf`. -/
def occupancyPGF (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) (z : ℝ) : ℝ :=
  TauCeti.Probability.pgf (fun x : ℕ → S ↦ occupancyCount U x n)
    (markovChainLaw (Measure.dirac i) κ) z

/-- Defining equation for `occupancyPGF`. -/
theorem occupancyPGF_def (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ)
    (z : ℝ) :
    occupancyPGF κ U i n z =
      TauCeti.Probability.pgf (fun x : ℕ → S ↦ occupancyCount U x n)
        (markovChainLaw (Measure.dirac i) κ) z := by rfl

/-- Evaluated at `z = 1`, the conditional probability generating function equals `1`. -/
@[simp, grind =]
theorem occupancyPGF_one_right (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    occupancyPGF κ U i n 1 = 1 := by
  rw [occupancyPGF_def, TauCeti.Probability.pgf_one, probReal_univ]

/-- At horizon `n = 0`, the conditional probability generating function is identically `1`. -/
@[simp, grind =]
theorem occupancyPGF_zero_horizon (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (z : ℝ) : occupancyPGF κ U i 0 z = 1 := by
  rw [occupancyPGF_def]
  have h0 : (fun x : ℕ → S ↦ occupancyCount U x 0) = fun _ ↦ 0 := by
    ext x; exact occupancyCount_zero U x
  rw [h0, TauCeti.Probability.pgf_const, probReal_univ, pow_zero, mul_one]

/-- Bounded column vector $H(n, z) = \sum_{k=0}^n z^k g(n, k) \in \ell^\infty(S, \mathbb{R})$
associated with the occupancy probability vectors `occupancyVec κ U n k`. -/
def occupancyPGFVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) (z : ℝ) :
    lp (fun _ : S ↦ ℝ) ⊤ :=
  ∑ k ∈ Finset.Icc 0 n, (z ^ k) • occupancyVec κ U n k

/-- Defining equation for `occupancyPGFVec`. -/
theorem occupancyPGFVec_def (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) (z : ℝ) :
    occupancyPGFVec κ U n z = ∑ k ∈ Finset.Icc 0 n, (z ^ k) • occupancyVec κ U n k := by rfl

/-- At horizon `n = 0`, `occupancyPGFVec κ U 0 z` is the all-ones vector `onesVec`. -/
@[simp, grind =]
theorem occupancyPGFVec_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (z : ℝ) :
    occupancyPGFVec κ U 0 z = onesVec := by
  rw [occupancyPGFVec_def]
  simp

end OccupancyPGFBasic

section ConditionalLawHelper

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma markovChainLaw_inter_init (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S)
    (i : S) {E : Set (ℕ → S)} (hE : MeasurableSet E) :
    markovChainLaw ν κ ({x : ℕ → S | x 0 = i} ∩ E) =
      ν {i} * markovChainLaw (Measure.dirac i) κ E := by
  have hA₀ : MeasurableSet {x : ℕ → S | x 0 = i} :=
    (measurableSet_singleton i).preimage (measurable_pi_apply 0)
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

/-- Under conditional probability `P[|{ω | X 0 ω = i}]`, a Markov chain realization `X` with law
`markovChainLaw ν κ` has conditional path law `markovChainLaw (Measure.dirac i) κ`. -/
private lemma hasLaw_cond_init {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ν : Measure S} {X : ℕ → Ω → S} (κ : Kernel S S) [IsMarkovKernel κ]
    {i : S} (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P)
    (hi : P {ω | X 0 ω = i} ≠ 0) :
    HasLaw (fun ω m ↦ X m ω) (markovChainLaw (Measure.dirac i) κ) (P[|{ω | X 0 ω = i}]) := by
  let Φ : Ω → (ℕ → S) := fun ω m ↦ X m ω
  let A₀ : Set (ℕ → S) := {x | x 0 = i}
  have hA₀ : MeasurableSet A₀ := (measurableSet_singleton i).preimage (measurable_pi_apply 0)
  have haem : AEMeasurable Φ (P[|Φ ⁻¹' A₀]) := by
    rw [ProbabilityTheory.cond]
    exact hX.aemeasurable.restrict.smul_measure _
  have hmass₀ : P (Φ ⁻¹' A₀) = ν {i} := by
    rw [← Measure.map_apply_of_aemeasurable hX.aemeasurable hA₀, hX.map_eq,
      Measure.markovChainLaw_setOf_apply_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp]
  have hν0 : ν {i} ≠ 0 := hmass₀ ▸ hi
  have hνtop : ν {i} ≠ ⊤ := hmass₀ ▸ measure_ne_top P (Φ ⁻¹' A₀)
  refine ⟨haem, Measure.ext fun E hE ↦ ?_⟩
  have hnullE : NullMeasurableSet (Φ ⁻¹' E) (P.restrict (Φ ⁻¹' A₀)) :=
    (hX.aemeasurable.nullMeasurableSet_preimage hE).mono_ac
      Measure.restrict_le_self.absolutelyContinuous
  have hinter : P (Φ ⁻¹' E ∩ Φ ⁻¹' A₀) = ν {i} * markovChainLaw (Measure.dirac i) κ E := by
    rw [← preimage_inter, Set.inter_comm,
      ← Measure.map_apply_of_aemeasurable hX.aemeasurable (hA₀.inter hE), hX.map_eq]
    exact markovChainLaw_inter_init κ ν i hE
  change (P[|Φ ⁻¹' A₀].map Φ) E = markovChainLaw (Measure.dirac i) κ E
  rw [Measure.map_apply_of_aemeasurable haem hE, ProbabilityTheory.cond, _root_.smul_apply,
    Measure.restrict_apply₀ hnullE, smul_eq_mul, hmass₀, hinter, ← mul_assoc,
    ENNReal.inv_mul_cancel hν0 hνtop, one_mul]

end ConditionalLawHelper

section OccupancyPGFCountable

private lemma Icc_zero_eq_range_succ (m : ℕ) : Finset.Icc 0 m = Finset.range (m + 1) := by
  ext k
  simp only [Finset.mem_Icc, zero_le, true_and, Finset.mem_range]
  omega

private lemma integrable_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} {m : ℕ} (hg : ∀ k < m, Integrable (g k) μ) :
    Integrable (fun x ↦ ∑ k ∈ Finset.range m, g k x) μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)).add (hg m (Nat.lt_succ_self m))

private lemma integral_sum_range {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : ℕ → α → ℝ} {m : ℕ} (hg : ∀ k < m, Integrable (g k) μ) :
    (∫ x, (∑ k ∈ Finset.range m, g k x) ∂μ) = ∑ k ∈ Finset.range m, ∫ x, g k x ∂μ := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range fun k hk ↦ hg k (Nat.lt_succ_of_lt hk))
      (hg m (Nat.lt_succ_self m)), ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)]

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Finite-support expectation decomposition of `φ (occupancyCount U x n)` under the Dirac-started
Markov chain law. -/
private lemma integral_comp_occupancyCount (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (i : S) (n : ℕ) (φ : ℕ → ℝ) :
    (∫ x, φ (occupancyCount U x n) ∂markovChainLaw (Measure.dirac i) κ) =
      ∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k * φ k := by
  let E : ℕ → Set (ℕ → S) := fun k ↦ {x : ℕ → S | occupancyCount U x n = k}
  have hE : ∀ k, MeasurableSet (E k) := fun k ↦
    measurable_occupancyCount U n (measurableSet_singleton k)
  have hpt : (fun x : ℕ → S ↦ φ (occupancyCount U x n)) =
      fun x ↦ ∑ k ∈ Finset.range (n + 1), (E k).indicator (fun _ ↦ φ k) x := by
    ext x
    symm
    rw [← Icc_zero_eq_range_succ n, Finset.sum_eq_single (occupancyCount U x n)]
    · simp [E]
    · intro k _ hne
      exact indicator_of_notMem (fun hx : occupancyCount U x n = k ↦ hne hx.symm) _
    · intro hmem
      exact False.elim (hmem (Finset.mem_Icc.mpr ⟨Nat.zero_le _, occupancyCount_le U x n⟩))
  rw [hpt, integral_sum_range fun k _ ↦ (integrable_const (φ k)).indicator (hE k),
    Icc_zero_eq_range_succ n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_indicator_const (φ k) (hE k), smul_eq_mul, ← occupancyProb_def]

/-- **Conditional PGF realization bridge**: for any Markov chain realization `X : ℕ → Ω → S` with
path law `markovChainLaw ν κ` under a finite measure `P` and `P {ω | X 0 ω = i} ≠ 0`, the PGF of
`occupancyCount U (X · ω) n` under `P[|{ω | X 0 ω = i}]` equals `occupancyPGF κ U i n z`. -/
theorem cond_pgf_occupancyCount_eq_occupancyPGF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {ν : Measure S} {X : ℕ → Ω → S} (κ : Kernel S S) [IsMarkovKernel κ]
    (U : Set S) {i : S} (n : ℕ) (z : ℝ)
    (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P) (hi : P {ω | X 0 ω = i} ≠ 0) :
    TauCeti.Probability.pgf (fun ω ↦ occupancyCount U (fun m ↦ X m ω) n)
      (P[|{ω | X 0 ω = i}]) z = occupancyPGF κ U i n z := by
  have hcond := hasLaw_cond_init κ hX hi
  have hm : Measurable fun x : ℕ → S ↦ z ^ occupancyCount U x n :=
    (measurable_occupancyCount U n).const_pow z
  rw [TauCeti.Probability.pgf_def, occupancyPGF_def, TauCeti.Probability.pgf_def,
    ← hcond.map_eq, integral_map hcond.aemeasurable hm.aestronglyMeasurable]

/-- Variant of `cond_pgf_occupancyCount_eq_occupancyPGF` assuming `[IsFiniteMeasure ν]` on the
initial distribution. -/
theorem cond_pgf_occupancyCount_eq_occupancyPGF_of_isFiniteMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ν : Measure S} [IsFiniteMeasure ν] {X : ℕ → Ω → S}
    (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) {i : S} (n : ℕ) (z : ℝ)
    (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P) (hi : P {ω | X 0 ω = i} ≠ 0) :
    TauCeti.Probability.pgf (fun ω ↦ occupancyCount U (fun m ↦ X m ω) n)
      (P[|{ω | X 0 ω = i}]) z = occupancyPGF κ U i n z := by
  let _ : IsFiniteMeasure P := hX.isFiniteMeasure
  exact cond_pgf_occupancyCount_eq_occupancyPGF κ U n z hX hi

/-- Finite polynomial expansion $H_i(n, z) = \sum_{k=0}^n g_i(n, k) z^k$, valid for every `z : ℝ`
(and in particular for `|z| < 1`). -/
theorem occupancyPGF_eq_sum_Icc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) (z : ℝ) :
    occupancyPGF κ U i n z = ∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k * z ^ k := by
  rw [occupancyPGF_def, TauCeti.Probability.pgf_def]
  exact integral_comp_occupancyCount κ U i n (fun k ↦ z ^ k)

/-- Evaluated at `z = 0`, `occupancyPGF κ U i n 0` recovers the zero-visit probability
`occupancyProb κ U i n 0`. -/
theorem occupancyPGF_zero_right (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    occupancyPGF κ U i n 0 = occupancyProb κ U i n 0 := by
  rw [occupancyPGF_eq_sum_Icc, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [zero_pow hk0, mul_zero]
  · simp

/-- Coordinate evaluation of `occupancyPGFVec`: the `i`-th entry of $H(n, z)$ is $H_i(n, z)$. -/
@[simp, grind =]
theorem occupancyPGFVec_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) (z : ℝ)
    (i : S) :
    occupancyPGFVec κ U n z i = occupancyPGF κ U i n z := by
  rw [occupancyPGFVec_def, occupancyPGF_eq_sum_Icc]
  have hev := map_sum (lp.evalCLM ℝ (fun _ : S ↦ ℝ) ⊤ i)
    (fun k ↦ (z ^ k) • occupancyVec κ U n k) (Finset.Icc 0 n)
  change (lp.evalCLM ℝ (fun _ : S ↦ ℝ) ⊤ i)
      (∑ k ∈ Finset.Icc 0 n, (z ^ k) • occupancyVec κ U n k) = _
  rw [hev]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change z ^ k * occupancyVec κ U n k i = occupancyProb κ U i n k * z ^ k
    rw [occupancyVec_apply, mul_comm]

/-- Evaluated at `z = 1`, `occupancyPGFVec κ U n 1` equals the all-ones vector `onesVec`. -/
@[simp, grind =]
theorem occupancyPGFVec_one_right (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    occupancyPGFVec κ U n 1 = onesVec := by
  ext i
  simp

/-! ### 2. Operator recurrence, matrix-power formula, and non-commutativity of $A$ and $B$ -/

/-- Forward operator step $H(n + 1, z) = (B + A z) H(n, z)$ in $\ell^\infty(S, \mathbb{R})$ for
every `n : ℕ` and `z : ℝ`. -/
theorem occupancyPGFVec_succ (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) (z : ℝ) :
    occupancyPGFVec κ U (n + 1) z =
      (avoidOpCLM κ U + z • visitOpCLM κ U) (occupancyPGFVec κ U n z) := by
  rw [occupancyPGFVec_def, occupancyPGFVec_def, Icc_zero_eq_range_succ (n + 1),
    Icc_zero_eq_range_succ n, Finset.sum_range_succ']
  have h0 : (z ^ 0) • occupancyVec κ U (n + 1) 0 =
      avoidOpCLM κ U ((z ^ 0) • occupancyVec κ U n 0) := by
    rw [pow_zero, one_smul, one_smul, occupancyVec_zero_rec κ U (Nat.le_add_left 1 n),
      Nat.add_sub_cancel]
  have hstep : (∑ k ∈ Finset.range (n + 1), (z ^ (k + 1)) • occupancyVec κ U (n + 1) (k + 1)) =
      (∑ k ∈ Finset.range (n + 1),
        (z • visitOpCLM κ U) ((z ^ k) • occupancyVec κ U n k)) +
      (∑ k ∈ Finset.range (n + 1),
        avoidOpCLM κ U ((z ^ (k + 1)) • occupancyVec κ U n (k + 1))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [occupancyVec_succ_succ, smul_add, ← map_smul (avoidOpCLM κ U)]
    congr 1
    rw [pow_succ', mul_smul, ← map_smul, ← smul_apply]
  rw [h0, hstep, add_assoc]
  have hB : (∑ k ∈ Finset.range (n + 1),
        avoidOpCLM κ U ((z ^ (k + 1)) • occupancyVec κ U n (k + 1))) +
      avoidOpCLM κ U ((z ^ 0) • occupancyVec κ U n 0) =
      avoidOpCLM κ U (∑ k ∈ Finset.range (n + 1), (z ^ k) • occupancyVec κ U n k) := by
    rw [← Finset.sum_range_succ' (fun k ↦ avoidOpCLM κ U ((z ^ k) • occupancyVec κ U n k)) (n + 1),
      Finset.sum_range_succ, occupancyVec_eq_zero_of_lt κ U (Nat.lt_succ_self n), smul_zero,
      map_zero, add_zero, ← map_sum]
  rw [hB, ← map_sum, add_comm, ← add_apply]

/-- Initial horizon-`1` operator identity $H(1, z) = (B + A z) \mathbf{1}$. -/
theorem occupancyPGFVec_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (z : ℝ) :
    occupancyPGFVec κ U 1 z = (avoidOpCLM κ U + z • visitOpCLM κ U) onesVec := by
  simpa using occupancyPGFVec_succ κ U 0 z

/-- Operator recurrence $H(n, z) = (B + A z) H(n - 1, z)$ for `1 ≤ n` (in particular, `2 ≤ n`). -/
theorem occupancyPGFVec_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    occupancyPGFVec κ U n z =
      (avoidOpCLM κ U + z • visitOpCLM κ U) (occupancyPGFVec κ U (n - 1) z) := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  exact occupancyPGFVec_succ κ U (n - 1) z

/-- Closed operator-power representation $H(n, z) = (B + A z)^n \mathbf{1}$ for all `n : ℕ` and
`z : ℝ`. -/
theorem occupancyPGFVec_eq_pow (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) (z : ℝ) :
    occupancyPGFVec κ U n z = ((avoidOpCLM κ U + z • visitOpCLM κ U) ^ n) onesVec := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [occupancyPGFVec_succ, ih, pow_succ']
    rfl

/-- Coordinatewise operator-power representation of $H_i(n, z)$ as the `i`-th entry of
$(B + A z)^n \mathbf{1}$. -/
theorem occupancyPGF_eq_pow_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) (z : ℝ) :
    occupancyPGF κ U i n z = (((avoidOpCLM κ U + z • visitOpCLM κ U) ^ n) onesVec) i := by
  rw [← occupancyPGFVec_apply, occupancyPGFVec_eq_pow]

/-- Explicit infinite-state witness on `ℕ` that the restricted transition operators $A$ and $B$ do
not commute: for `rightShiftKernel` and target set `{1}`, $A B \ne B A$. -/
theorem visitOpCLM_mul_avoidOpCLM_ne_rightShiftKernel :
    visitOpCLM rightShiftKernel ({1} : Set ℕ) * avoidOpCLM rightShiftKernel ({1} : Set ℕ) ≠
      avoidOpCLM rightShiftKernel ({1} : Set ℕ) * visitOpCLM rightShiftKernel ({1} : Set ℕ) := by
  let A := visitOpCLM rightShiftKernel ({1} : Set ℕ)
  let B := avoidOpCLM rightShiftKernel ({1} : Set ℕ)
  have hAB0 : ((A * B) onesVec) 0 = 1 := by
    change A (B onesVec) 0 = 1
    rw [← occupancyVec_one_zero rightShiftKernel ({1} : Set ℕ), visitOpCLM_apply]
    have hcongr : (fun j : ({1} : Set ℕ) ↦ (rightShiftKernel 0).real {(j : ℕ)} *
        occupancyVec rightShiftKernel ({1} : Set ℕ) 1 0 (j : ℕ)) =
        fun j : ({1} : Set ℕ) ↦ (rightShiftKernel 0).real {(j : ℕ)} *
          (onesVec : lp (fun _ : ℕ ↦ ℝ) ⊤) (j : ℕ) := by
      ext ⟨j, hj⟩
      rw [mem_singleton_iff] at hj
      subst hj
      rw [occupancyVec_apply,
        occupancyProb_rightShiftKernel_singleton_one_zero le_rfl 1, onesVec_apply]
    rw [hcongr, ← visitOpCLM_apply, ← occupancyVec_one_one, occupancyVec_apply]
    exact occupancyProb_rightShiftKernel_singleton_one_from_zero le_rfl
  have h21 : occupancyVec rightShiftKernel ({1} : Set ℕ) 2 1 =
      (A * B) onesVec + (B * A) onesVec := by
    simpa [A, B, occupancyVec_one_zero, occupancyVec_one_one, mul_apply_eq_comp] using
      occupancyVec_succ_succ rightShiftKernel ({1} : Set ℕ) 1 0
  have h21_0 := congrArg (fun v : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ v 0) h21
  change occupancyVec rightShiftKernel ({1} : Set ℕ) 2 1 0 =
    ((A * B) onesVec) 0 + ((B * A) onesVec) 0 at h21_0
  rw [occupancyVec_apply,
    occupancyProb_rightShiftKernel_singleton_one_from_zero (by decide : 1 ≤ 2), hAB0] at h21_0
  have hBA0 : ((B * A) onesVec) 0 = 0 := by linarith
  intro hcomm
  have heq : ((A * B) onesVec) 0 = ((B * A) onesVec) 0 := by rw [hcomm]
  linarith

end OccupancyPGFCountable

/-! ### 3. Expected occupancy times, differentiation at $z \uparrow 1$, and potential sum -/

section ExpectedOccupancyBasic

variable {S : Type*} [MeasurableSpace S]

/-- Conditional expected occupancy time $e_i(n) = \mathbb{E}_i(N_n)$ up to time `n` started from
state `i : S`. -/
def expectedOccupancy (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) : ℝ :=
  ∫ x, (occupancyCount U x n : ℝ) ∂markovChainLaw (Measure.dirac i) κ

/-- Defining equation for `expectedOccupancy`. -/
theorem expectedOccupancy_def (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    expectedOccupancy κ U i n =
      ∫ x, (occupancyCount U x n : ℝ) ∂markovChainLaw (Measure.dirac i) κ := by rfl

/-- At horizon `n = 0`, the expected occupancy time vanishes. -/
@[simp, grind =]
theorem expectedOccupancy_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    expectedOccupancy κ U i 0 = 0 := by
  rw [expectedOccupancy_def]
  simp

/-- Expected occupancy times are nonnegative. -/
theorem expectedOccupancy_nonneg (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) : 0 ≤ expectedOccupancy κ U i n := by
  rw [expectedOccupancy_def]
  exact integral_nonneg fun _ ↦ Nat.cast_nonneg _

/-- Expected occupancy up to horizon `n` is bounded above by `n`. -/
theorem expectedOccupancy_le (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    expectedOccupancy κ U i n ≤ n := by
  rw [expectedOccupancy_def]
  calc ∫ x, (occupancyCount U x n : ℝ) ∂markovChainLaw (Measure.dirac i) κ
      ≤ ‖∫ x, (occupancyCount U x n : ℝ) ∂markovChainLaw (Measure.dirac i) κ‖ :=
        Real.le_norm_self _
    _ ≤ (n : ℝ) * (markovChainLaw (Measure.dirac i) κ).real Set.univ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast occupancyCount_le U x n)
    _ = n := by rw [probReal_univ, mul_one]

/-- Bounded column vector $e(n) = (e_i(n))_{i \in S} \in \ell^\infty(S, \mathbb{R})$ of conditional
expected occupancy times. -/
def expectedOccupancyVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    lp (fun _ : S ↦ ℝ) ⊤ :=
  ⟨fun i ↦ expectedOccupancy κ U i n, ⟨n, by
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg (expectedOccupancy_nonneg κ U i n)]
    exact expectedOccupancy_le κ U i n⟩⟩

/-- Coordinate evaluation of `expectedOccupancyVec`. -/
@[simp, grind =]
theorem expectedOccupancyVec_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ)
    (i : S) : expectedOccupancyVec κ U n i = expectedOccupancy κ U i n := by rfl

/-- At horizon `n = 0`, `expectedOccupancyVec κ U 0` is the zero vector. -/
@[simp, grind =]
theorem expectedOccupancyVec_zero (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    expectedOccupancyVec κ U 0 = 0 := by
  ext i
  simp

/-- The $\ell^\infty$-norm of `expectedOccupancyVec κ U n` is at most `n`. -/
theorem norm_expectedOccupancyVec_le (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    ‖expectedOccupancyVec κ U n‖ ≤ n :=
  lp.norm_le_of_forall_le (Nat.cast_nonneg n) fun i ↦ by
    rw [expectedOccupancyVec_apply, Real.norm_eq_abs,
      abs_of_nonneg (expectedOccupancy_nonneg κ U i n)]
    exact expectedOccupancy_le κ U i n

/-- For a singleton target `{y}`, `expectedOccupancy` equals the sum of positive-time transition
probabilities $\sum_{m=0}^{n-1} (\kappa^{m+1})_i(\{y\})$. -/
theorem expectedOccupancy_singleton_eq_sum [MeasurableSingletonClass S]
    (κ : Kernel S S) [IsMarkovKernel κ] (y i : S) (n : ℕ) :
    expectedOccupancy κ ({y} : Set S) i n =
      ∑ m ∈ Finset.range n, ((κ ^ (m + 1)) i).real {y} := by
  rw [expectedOccupancy_def]
  simp_rw [occupancyCount_singleton_eq_visitCount]
  exact Kernel.integral_visitCount_succ_markovChainLaw_dirac κ i y n

end ExpectedOccupancyBasic

section ExpectedOccupancyCountable

variable {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Conditional expectation bridge**: for any Markov chain realization `X : ℕ → Ω → S` with path
law `markovChainLaw ν κ` under a finite measure `P` and `P {ω | X 0 ω = i} ≠ 0`, the conditional
expectation of `occupancyCount U (X · ω) n` under `P[|{ω | X 0 ω = i}]` equals
`expectedOccupancy κ U i n`. -/
theorem cond_integral_occupancyCount_eq_expectedOccupancy {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {ν : Measure S} {X : ℕ → Ω → S}
    (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) {i : S} (n : ℕ)
    (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P) (hi : P {ω | X 0 ω = i} ≠ 0) :
    (∫ ω, (occupancyCount U (fun m ↦ X m ω) n : ℝ) ∂(P[|{ω | X 0 ω = i}])) =
      expectedOccupancy κ U i n := by
  have hcond := hasLaw_cond_init κ hX hi
  have hm : Measurable fun x : ℕ → S ↦ (occupancyCount U x n : ℝ) :=
    (measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (measurable_occupancyCount U n)
  rw [expectedOccupancy_def, ← hcond.map_eq,
    integral_map hcond.aemeasurable hm.aestronglyMeasurable]

/-- Variant of `cond_integral_occupancyCount_eq_expectedOccupancy` assuming `[IsFiniteMeasure ν]`
on the initial distribution. -/
theorem cond_integral_occupancyCount_eq_expectedOccupancy_of_isFiniteMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {ν : Measure S} [IsFiniteMeasure ν] {X : ℕ → Ω → S}
    (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) {i : S} (n : ℕ)
    (hX : HasLaw (fun ω m ↦ X m ω) (markovChainLaw ν κ) P) (hi : P {ω | X 0 ω = i} ≠ 0) :
    (∫ ω, (occupancyCount U (fun m ↦ X m ω) n : ℝ) ∂(P[|{ω | X 0 ω = i}])) =
      expectedOccupancy κ U i n := by
  let _ : IsFiniteMeasure P := hX.isFiniteMeasure
  exact cond_integral_occupancyCount_eq_expectedOccupancy κ U n hX hi

/-- Finite moment expansion $e_i(n) = \sum_{k=0}^n k \, g_i(n, k)$. -/
theorem expectedOccupancy_eq_sum_Icc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) :
    expectedOccupancy κ U i n =
      ∑ k ∈ Finset.Icc 0 n, (k : ℝ) * occupancyProb κ U i n k := by
  rw [expectedOccupancy_def, integral_comp_occupancyCount κ U i n (fun k ↦ (k : ℝ))]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Vector finite-sum expansion $e(n) = \sum_{k=0}^n k \, g(n, k)$ in
$\ell^\infty(S, \mathbb{R})$. -/
theorem expectedOccupancyVec_eq_sum_Icc (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    expectedOccupancyVec κ U n = ∑ k ∈ Finset.Icc 0 n, (k : ℝ) • occupancyVec κ U n k := by
  ext i
  rw [expectedOccupancyVec_apply, expectedOccupancy_eq_sum_Icc]
  have hev := map_sum (lp.evalCLM ℝ (fun _ : S ↦ ℝ) ⊤ i)
    (fun k : ℕ ↦ (k : ℝ) • occupancyVec κ U n k) (Finset.Icc 0 n)
  change _ = (lp.evalCLM ℝ (fun _ : S ↦ ℝ) ⊤ i)
    (∑ k ∈ Finset.Icc 0 n, (k : ℝ) • occupancyVec κ U n k)
  rw [hev]
  exact Finset.sum_congr rfl fun k _ ↦ by
    change (k : ℝ) * occupancyProb κ U i n k = (k : ℝ) * occupancyVec κ U n k i
    rw [occupancyVec_apply]

private lemma insert_zero_Icc_one (n : ℕ) :
    insert (0 : ℕ) (Finset.Icc 1 n) = Finset.Icc 0 n := by
  ext k
  simp only [Finset.mem_insert, Finset.mem_Icc, zero_le, true_and]
  omega

/-- Derivative of `occupancyPGF κ U i n` at any `z : ℝ`:
$\frac{\partial}{\partial z} H_i(n, z) = \sum_{k=1}^n k \, g_i(n, k) z^{k-1}$. -/
theorem hasDerivAt_occupancyPGF (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) (z : ℝ) :
    HasDerivAt (occupancyPGF κ U i n)
      (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * occupancyProb κ U i n k * z ^ (k - 1)) z := by
  have hfn : occupancyPGF κ U i n =
      fun w ↦ ∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k * w ^ k :=
    funext (occupancyPGF_eq_sum_Icc κ U i n)
  rw [hfn]
  have hd0 := HasDerivAt.sum (u := Finset.Icc 0 n) fun k _ ↦
    (hasDerivAt_pow k z).const_mul (occupancyProb κ U i n k)
  have hsum_fn : (∑ k ∈ Finset.Icc 0 n, fun w : ℝ ↦ occupancyProb κ U i n k * w ^ k) =
      fun w : ℝ ↦ ∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k * w ^ k :=
    funext fun w ↦ Finset.sum_apply w _ _
  rw [hsum_fn] at hd0
  have hval : (∑ k ∈ Finset.Icc 0 n, occupancyProb κ U i n k * ((k : ℝ) * z ^ (k - 1))) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * occupancyProb κ U i n k * z ^ (k - 1) := by
    rw [← insert_zero_Icc_one n, Finset.sum_insert (by simp)]
    simp only [CharP.cast_eq_zero, zero_mul, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  exact hval ▸ hd0

/-- Explicit formula for `deriv (occupancyPGF κ U i n) z` at any `z : ℝ`. -/
theorem deriv_occupancyPGF (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) (z : ℝ) :
    deriv (occupancyPGF κ U i n) z =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * occupancyProb κ U i n k * z ^ (k - 1) :=
  (hasDerivAt_occupancyPGF κ U i n z).deriv

/-- Differentiating `occupancyPGF κ U i n` at `z = 1` recovers `expectedOccupancy κ U i n`. -/
theorem hasDerivAt_occupancyPGF_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) :
    HasDerivAt (occupancyPGF κ U i n) (expectedOccupancy κ U i n) 1 := by
  have hd := hasDerivAt_occupancyPGF κ U i n 1
  have hval : (∑ k ∈ Finset.Icc 1 n, (k : ℝ) * occupancyProb κ U i n k * (1 : ℝ) ^ (k - 1)) =
      expectedOccupancy κ U i n := by
    rw [expectedOccupancy_eq_sum_Icc, ← insert_zero_Icc_one n, Finset.sum_insert (by simp)]
    simp
  exact hval ▸ hd

/-- The derivative of `occupancyPGF κ U i n` at `1` equals `expectedOccupancy κ U i n`. -/
@[simp, grind =]
theorem deriv_occupancyPGF_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) (n : ℕ) :
    deriv (occupancyPGF κ U i n) 1 = expectedOccupancy κ U i n :=
  (hasDerivAt_occupancyPGF_one κ U i n).deriv

/-- Left-limit moment recovery: as $z \uparrow 1$, `deriv (occupancyPGF κ U i n) z` converges to
`expectedOccupancy κ U i n`. -/
theorem tendsto_deriv_occupancyPGF_nhdsLT_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (i : S) (n : ℕ) :
    Tendsto (deriv (occupancyPGF κ U i n)) (𝓝[<] 1) (𝓝 (expectedOccupancy κ U i n)) := by
  have hcont : Continuous (deriv (occupancyPGF κ U i n)) := by
    rw [funext (deriv_occupancyPGF κ U i n)]
    fun_prop
  simpa [deriv_occupancyPGF_one] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

omit [Countable S] [MeasurableSingletonClass S] in
/-- Fréchet/scalar derivative of the vector PGF `occupancyPGFVec κ U n` in
$\ell^\infty(S, \mathbb{R})$ at any `z : ℝ`. -/
theorem hasDerivAt_occupancyPGFVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ)
    (z : ℝ) :
    HasDerivAt (occupancyPGFVec κ U n)
      (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * z ^ (k - 1)) • occupancyVec κ U n k) z := by
  have hfn : occupancyPGFVec κ U n =
      fun w ↦ ∑ k ∈ Finset.Icc 0 n, (w ^ k) • occupancyVec κ U n k :=
    funext (occupancyPGFVec_def κ U n)
  rw [hfn]
  have hd0 := HasDerivAt.sum (u := Finset.Icc 0 n) fun k _ ↦
    (hasDerivAt_pow k z).smul_const (occupancyVec κ U n k)
  have hsum_fn : (∑ k ∈ Finset.Icc 0 n, fun w : ℝ ↦ (w ^ k) • occupancyVec κ U n k) =
      fun w : ℝ ↦ ∑ k ∈ Finset.Icc 0 n, (w ^ k) • occupancyVec κ U n k :=
    funext fun w ↦ Finset.sum_apply w _ _
  rw [hsum_fn] at hd0
  have hval : (∑ k ∈ Finset.Icc 0 n, ((k : ℝ) * z ^ (k - 1)) • occupancyVec κ U n k) =
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * z ^ (k - 1)) • occupancyVec κ U n k := by
    rw [← insert_zero_Icc_one n, Finset.sum_insert (by simp)]
    simp
  exact hval ▸ hd0

omit [Countable S] [MeasurableSingletonClass S] in
/-- Explicit formula for `deriv (occupancyPGFVec κ U n) z` in $\ell^\infty(S, \mathbb{R})$. -/
theorem deriv_occupancyPGFVec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) (z : ℝ) :
    deriv (occupancyPGFVec κ U n) z =
      ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * z ^ (k - 1)) • occupancyVec κ U n k :=
  (hasDerivAt_occupancyPGFVec κ U n z).deriv

/-- Differentiating `occupancyPGFVec κ U n` at `z = 1` in $\ell^\infty(S, \mathbb{R})$ recovers
`expectedOccupancyVec κ U n`. -/
theorem hasDerivAt_occupancyPGFVec_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    HasDerivAt (occupancyPGFVec κ U n) (expectedOccupancyVec κ U n) 1 := by
  have hd := hasDerivAt_occupancyPGFVec κ U n 1
  have hval : (∑ k ∈ Finset.Icc 1 n, ((k : ℝ) * (1 : ℝ) ^ (k - 1)) • occupancyVec κ U n k) =
      expectedOccupancyVec κ U n := by
    rw [expectedOccupancyVec_eq_sum_Icc, ← insert_zero_Icc_one n, Finset.sum_insert (by simp)]
    simp
  exact hval ▸ hd

/-- The derivative of `occupancyPGFVec κ U n` at `1` equals `expectedOccupancyVec κ U n`. -/
@[simp, grind =]
theorem deriv_occupancyPGFVec_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    deriv (occupancyPGFVec κ U n) 1 = expectedOccupancyVec κ U n :=
  (hasDerivAt_occupancyPGFVec_one κ U n).deriv

/-- Vector left-limit moment recovery in $\ell^\infty(S, \mathbb{R})$: as $z \uparrow 1$,
`deriv (occupancyPGFVec κ U n) z` converges to `expectedOccupancyVec κ U n`. -/
theorem tendsto_deriv_occupancyPGFVec_nhdsLT_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    (n : ℕ) :
    Tendsto (deriv (occupancyPGFVec κ U n)) (𝓝[<] 1) (𝓝 (expectedOccupancyVec κ U n)) := by
  have hcont : Continuous (deriv (occupancyPGFVec κ U n)) := by
    rw [funext (deriv_occupancyPGFVec κ U n)]
    fun_prop
  simpa [deriv_occupancyPGFVec_one] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds

/-! ### 4. Expected occupancy recurrence and finite potential-operator sum -/

/-- Forward operator recurrence $e(n + 1) = P e(n) + A \mathbf{1}$ obtained by differentiating
$H(n + 1, z) = (B + A z) H(n, z)$ at $z = 1$. -/
theorem expectedOccupancyVec_succ (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    expectedOccupancyVec κ U (n + 1) =
      transitionOpCLM κ (expectedOccupancyVec κ U n) + visitOpCLM κ U onesVec := by
  have hL := hasDerivAt_occupancyPGFVec_one κ U (n + 1)
  have hfn : occupancyPGFVec κ U (n + 1) = fun z ↦
      avoidOpCLM κ U (occupancyPGFVec κ U n z) +
        z • visitOpCLM κ U (occupancyPGFVec κ U n z) := by
    ext z i
    rw [occupancyPGFVec_succ]
    rfl
  have hB : HasDerivAt (fun z ↦ avoidOpCLM κ U (occupancyPGFVec κ U n z))
      (avoidOpCLM κ U (expectedOccupancyVec κ U n)) 1 :=
    (avoidOpCLM κ U).hasFDerivAt.comp_hasDerivAt 1 (hasDerivAt_occupancyPGFVec_one κ U n)
  have hA0 : HasDerivAt (fun z ↦ visitOpCLM κ U (occupancyPGFVec κ U n z))
      (visitOpCLM κ U (expectedOccupancyVec κ U n)) 1 :=
    (visitOpCLM κ U).hasFDerivAt.comp_hasDerivAt 1 (hasDerivAt_occupancyPGFVec_one κ U n)
  have hA : HasDerivAt (fun z : ℝ ↦ z • visitOpCLM κ U (occupancyPGFVec κ U n z))
      ((1 : ℝ) • visitOpCLM κ U (expectedOccupancyVec κ U n) +
        (1 : ℝ) • visitOpCLM κ U (occupancyPGFVec κ U n 1)) 1 :=
    (hasDerivAt_id (1 : ℝ)).smul hA0
  rw [hfn] at hL
  have heq := hL.unique (hB.add hA)
  rw [one_smul, one_smul, occupancyPGFVec_one_right, ← add_assoc, ← add_apply,
    avoidOpCLM_add_visitOpCLM] at heq
  exact heq

/-- Initial horizon-`1` expected occupancy formula $e(1) = A \mathbf{1}$. -/
theorem expectedOccupancyVec_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) :
    expectedOccupancyVec κ U 1 = visitOpCLM κ U onesVec := by
  simpa using expectedOccupancyVec_succ κ U 0

/-- Expected occupancy recurrence $e(n) = P e(n - 1) + A \mathbf{1}$ for `1 ≤ n` (in particular,
`2 ≤ n`). -/
theorem expectedOccupancyVec_rec (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S)
    {n : ℕ} (hn : 1 ≤ n) :
    expectedOccupancyVec κ U n =
      transitionOpCLM κ (expectedOccupancyVec κ U (n - 1)) + visitOpCLM κ U onesVec := by
  conv_lhs => rw [← Nat.sub_add_cancel hn]
  exact expectedOccupancyVec_succ κ U (n - 1)

/-- Closed finite potential-operator sum $e(n) = (I + P + \dots + P^{n - 1}) A \mathbf{1}$ for all
`n : ℕ` (and in particular for `1 ≤ n`). -/
theorem expectedOccupancyVec_eq_sum_pow (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (n : ℕ) :
    expectedOccupancyVec κ U n =
      (∑ m ∈ Finset.range n, transitionOpCLM κ ^ m) (visitOpCLM κ U onesVec) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [expectedOccupancyVec_succ, ih, Finset.sum_range_succ']
    simp only [pow_succ', pow_zero, ← Finset.mul_sum, add_apply, mul_apply_eq_comp,
      one_apply_eq_self]

/-- Coordinatewise expected occupancy formula at horizon `1`: $e_i(1) = (A \mathbf{1})_i$. -/
theorem expectedOccupancy_one (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S) :
    expectedOccupancy κ U i 1 = visitOpCLM κ U onesVec i := by
  rw [← expectedOccupancyVec_apply, expectedOccupancyVec_one]

/-- Coordinatewise finite potential-operator sum for $e_i(n)$. -/
theorem expectedOccupancy_eq_sum_pow_apply (κ : Kernel S S) [IsMarkovKernel κ] (U : Set S) (i : S)
    (n : ℕ) :
    expectedOccupancy κ U i n =
      ((∑ m ∈ Finset.range n, transitionOpCLM κ ^ m) (visitOpCLM κ U onesVec)) i := by
  rw [← expectedOccupancyVec_apply, expectedOccupancyVec_eq_sum_pow]

end ExpectedOccupancyCountable

/-! ### 5. Infinite-state benchmark evaluations on `rightShiftKernel` -/

section RightShiftBenchmark

private lemma eq_zero_of_sum_eq_one_of_eq_one {s : Finset ℕ} {f : ℕ → ℝ} {k₀ : ℕ}
    (hnonneg : ∀ k ∈ s, 0 ≤ f k) (hsum : ∑ k ∈ s, f k = 1) (hk₀ : k₀ ∈ s) (hf₀ : f k₀ = 1) :
    ∀ k ∈ s, k ≠ k₀ → f k = 0 := by
  have herase : ∑ k ∈ s.erase k₀, f k = 0 := by
    have hadd := Finset.add_sum_erase s f hk₀
    linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun k hk ↦
    hnonneg k (Finset.mem_of_mem_erase hk)).mp herase
  intro k hk hne
  exact hall k (Finset.mem_erase.mpr ⟨hne, hk⟩)

/-- Starting from `i ≥ 1` on `ℕ`, the conditional PGF of `{1}` under `rightShiftKernel` is `1`. -/
theorem occupancyPGF_rightShiftKernel_singleton_one_zero {i : ℕ} (hi : 1 ≤ i) (n : ℕ) (z : ℝ) :
    occupancyPGF rightShiftKernel ({1} : Set ℕ) i n z = 1 := by
  have hzero := eq_zero_of_sum_eq_one_of_eq_one
    (fun k _ ↦ occupancyProb_nonneg rightShiftKernel ({1} : Set ℕ) i n k)
    (sum_occupancyProb_Icc_eq_one rightShiftKernel ({1} : Set ℕ) i n)
    (Finset.mem_Icc.mpr ⟨ le_rfl, Nat.zero_le n ⟩)
    (occupancyProb_rightShiftKernel_singleton_one_zero hi n)
  rw [occupancyPGF_eq_sum_Icc, Finset.sum_eq_single 0]
  · rw [occupancyProb_rightShiftKernel_singleton_one_zero hi n, pow_zero, mul_one]
  · intro k hk hne
    rw [hzero k hk hne, zero_mul]
  · simp

/-- Starting from `0` on `ℕ`, for `1 ≤ n`, the conditional PGF of `{1}` under `rightShiftKernel`
is `z`. -/
theorem occupancyPGF_rightShiftKernel_singleton_one_from_zero {n : ℕ} (hn : 1 ≤ n) (z : ℝ) :
    occupancyPGF rightShiftKernel ({1} : Set ℕ) 0 n z = z := by
  have hzero := eq_zero_of_sum_eq_one_of_eq_one
    (fun k _ ↦ occupancyProb_nonneg rightShiftKernel ({1} : Set ℕ) 0 n k)
    (sum_occupancyProb_Icc_eq_one rightShiftKernel ({1} : Set ℕ) 0 n)
    (Finset.mem_Icc.mpr ⟨Nat.zero_le 1, hn⟩)
    (occupancyProb_rightShiftKernel_singleton_one_from_zero hn)
  rw [occupancyPGF_eq_sum_Icc, Finset.sum_eq_single 1]
  · rw [occupancyProb_rightShiftKernel_singleton_one_from_zero hn, pow_one, one_mul]
  · intro k hk hne
    rw [hzero k hk hne, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_Icc.mpr ⟨Nat.zero_le 1, hn⟩))

/-- Starting from `i ≥ 1` on `ℕ`, the expected occupancy of `{1}` under `rightShiftKernel` is
`0`. -/
theorem expectedOccupancy_rightShiftKernel_singleton_one_zero {i : ℕ} (hi : 1 ≤ i) (n : ℕ) :
    expectedOccupancy rightShiftKernel ({1} : Set ℕ) i n = 0 := by
  rw [← deriv_occupancyPGF_one]
  have hfn : occupancyPGF rightShiftKernel ({1} : Set ℕ) i n = fun _ ↦ (1 : ℝ) :=
    funext (occupancyPGF_rightShiftKernel_singleton_one_zero hi n)
  rw [hfn, deriv_const]

/-- Starting from `0` on `ℕ`, for `1 ≤ n`, the expected occupancy of `{1}` under
`rightShiftKernel` is `1`. -/
theorem expectedOccupancy_rightShiftKernel_singleton_one_from_zero {n : ℕ} (hn : 1 ≤ n) :
    expectedOccupancy rightShiftKernel ({1} : Set ℕ) 0 n = 1 := by
  rw [← deriv_occupancyPGF_one]
  have hfn : occupancyPGF rightShiftKernel ({1} : Set ℕ) 0 n = id :=
    funext (occupancyPGF_rightShiftKernel_singleton_one_from_zero hn)
  rw [hfn, deriv_id]

end RightShiftBenchmark

end Papers.arxiv_2503_17647
