module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amaury Lambert, Emmanuel Schertzer, Yannic
   Wenzel, "Geometry and stability of species complexes: larger species speciate less often",
   arXiv:2503.22784 (v3), https://arxiv.org/abs/2503.22784. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.MarkovProcess.MatrixUniformization
public import PaperLib.Probability.SkorokhodSpace.HalfLine
public import Mathlib.MeasureTheory.Measure.Tight
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Renewal.Exponential.Basic

import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Compactness.Compact
import TauCeti.MeasureTheory.MeasurableSpace.Eval

/-!
# Uniformized Finite-State Continuous-Time Markov Chains in Skorokhod Space

Canonical Poisson-uniformized construction of finite-state continuous-time Markov jump processes
on `CtmcSample d := (ℕ → Fin d) × (ℕ → ℝ)`, their càdlàg realizations in `SkorokhodSpace E`,
Borel `AEMeasurable` regularity via piecewise-linear time-change continuity on `ValidClockGrid`,
and single-process tightness in `SkorokhodSpace E`.

## Main declarations

* `Papers.«arxiv-2503.22784».CtmcSample`, `Papers.«arxiv-2503.22784».ctmcClock`,
  `Papers.«arxiv-2503.22784».ctmcCount`, `Papers.«arxiv-2503.22784».unifRowStochastic`,
  `Papers.«arxiv-2503.22784».unifFinKernel`, `Papers.«arxiv-2503.22784».finInitPMF`,
  `Papers.«arxiv-2503.22784».finInitMeasure`, `Papers.«arxiv-2503.22784».ctmcMeasure`,
  `Papers.«arxiv-2503.22784».ctmcPath`, `Papers.«arxiv-2503.22784».ctmcSkorokhodPath`.
* `Papers.«arxiv-2503.22784».isCadlag_comp_monotone_rightConst`,
  `Papers.«arxiv-2503.22784».isCadlag_comp_ctmcPath`, `Papers.«arxiv-2503.22784».isCadlag_ctmcPath`,
  `Papers.«arxiv-2503.22784».ValidClockGrid`, `Papers.«arxiv-2503.22784».gridStepPath`,
  `Papers.«arxiv-2503.22784».continuous_gridStepPath`,
  `Papers.«arxiv-2503.22784».aemeasurable_ctmcSkorokhodPath`,
  `Papers.«arxiv-2503.22784».isTightMeasureSet_singleton_ctmcSkorokhodPath`.

## Source correspondence

- `main.tex` (`arXiv:2503.22784v3`):
  - Supporting infrastructure for SI Section `\label{chap:master_eq_part}`: continuous-time
    finite-state Markov jump process realization in Skorokhod space $\mathbb{D}$.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal Matrix NNReal

namespace Papers.arxiv_2503_22784

/-! ### 1. Uniformized CTMC Sample Space, Measure, and Càdlàg Path -/

section UniformizedCTMC

/-- Canonical product sample space `(ℕ → Fin d) × (ℕ → ℝ)` supporting a uniformized discrete-time
Markov chain together with independent exponential inter-arrival times. -/
abbrev CtmcSample (d : ℕ) : Type := (ℕ → Fin d) × (ℕ → ℝ)

/-- Nonnegative inter-arrival clock sequence extracted from the second factor of `CtmcSample d`. -/
noncomputable def ctmcClock {d : ℕ} (k : ℕ) (ω : CtmcSample d) : ℝ≥0 :=
  Real.toNNReal (ω.2 k)

/-- Definitional expansion of `ctmcClock`. -/
theorem ctmcClock_def {d : ℕ} (k : ℕ) (ω : CtmcSample d) :
    ctmcClock k ω = Real.toNNReal (ω.2 k) := rfl

/-- Measurability of the `k`-th inter-arrival clock coordinate on `CtmcSample d`. -/
@[fun_prop]
theorem measurable_ctmcClock {d : ℕ} (k : ℕ) : Measurable (ctmcClock (d := d) k) :=
  measurable_real_toNNReal.comp ((measurable_pi_apply k).comp measurable_snd)

/-- Poisson jump count `N_t(ω)` up to time `t : ℝ≥0` on `CtmcSample d`. -/
noncomputable def ctmcCount {d : ℕ} (t : ℝ≥0) (ω : CtmcSample d) : ℕ :=
  renewalCountNat (ctmcClock (d := d)) t ω

/-- Definitional expansion of `ctmcCount`. -/
theorem ctmcCount_def {d : ℕ} (t : ℝ≥0) (ω : CtmcSample d) :
    ctmcCount t ω = renewalCountNat (ctmcClock (d := d)) t ω := rfl

/-- Measurability of the jump count `ctmcCount t` on `CtmcSample d`. -/
@[fun_prop]
theorem measurable_ctmcCount {d : ℕ} (t : ℝ≥0) : Measurable (ctmcCount (d := d) t) :=
  measurable_renewalCountNat (measurable_ctmcClock (d := d)) t

/-- Monotonicity of the jump count path `t ↦ ctmcCount t ω`. -/
theorem monotone_ctmcCount {d : ℕ} (ω : CtmcSample d) :
    Monotone (fun t : ℝ≥0 ↦ ctmcCount t ω) :=
  monotone_renewalCountNat (ctmcClock (d := d)) ω

/-- Local right-constancy of the jump count path `t ↦ ctmcCount t ω`. -/
theorem eventually_ctmcCount_eq_nhdsGE {d : ℕ} (t : ℝ≥0) (ω : CtmcSample d) :
    ∀ᶠ s in 𝓝[≥] t, ctmcCount s ω = ctmcCount t ω :=
  eventually_renewalCountNat_eq_nhdsGE (ctmcClock (d := d)) t ω

/-- Any function factoring through a monotone, locally right-constant `ℕ`-valued process is
càdlàg on `ℝ≥0`. -/
theorem isCadlag_comp_monotone_rightConst {E : Type*} [TopologicalSpace E]
    (f : ℕ → E) {N : ℝ≥0 → ℕ} (hmono : Monotone N)
    (hrc : ∀ t : ℝ≥0, ∀ᶠ s in 𝓝[≥] t, N s = N t) :
    IsCadlag (fun t : ℝ≥0 ↦ f (N t)) where
  isRightContinuous t := by
    have h1 : ∀ᶠ s in 𝓝[>] t, f (N s) = f (N t) :=
      ((hrc t).filter_mono (nhdsWithin_mono t Ioi_subset_Ici_self)).mono fun _ hs ↦ congrArg f hs
    exact tendsto_const_nhds.congr' (h1.mono fun _ hs ↦ hs.symm)
  tendsto_nhdsLT t := by
    rcases eq_zero_or_pos t with rfl | ht
    · refine ⟨f (N 0), ?_⟩
      have hemp : (Iio (0 : ℝ≥0)) = ∅ := by ext x; simp
      rw [hemp, nhdsWithin_empty]
      exact tendsto_bot
    · let S_t : Set ℕ := Set.range (fun s : Iio t ↦ N s.1)
      have hne : S_t.Nonempty := ⟨N 0, ⟨0, ht⟩, rfl⟩
      have hbdd : BddAbove S_t := ⟨N t, by rintro _ ⟨s, rfl⟩; exact hmono s.2.le⟩
      have hmem : sSup S_t ∈ S_t := Nat.sSup_mem hne hbdd
      rcases hmem with ⟨⟨s₀, hs₀⟩, hs₀_eq⟩
      refine ⟨f (sSup S_t), tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT hs₀] with s hs
      have hle : N s ≤ sSup S_t := le_csSup hbdd ⟨⟨s, hs.2⟩, rfl⟩
      have hge : sSup S_t ≤ N s := hs₀_eq ▸ hmono hs.1.le
      exact congrArg f (le_antisymm hle hge).symm

/-- Uniformized row-stochastic matrix on `Fin (Fintype.card S)` associated with off-diagonal rates
`q : S → S → ℝ` and uniformization rate `Λ > 0`. -/
noncomputable def unifRowStochastic {S : Type*} [Fintype S] [DecidableEq S]
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ) :
    Matrix.rowStochastic ℝ≥0 (Fin (Fintype.card S)) :=
  let e := Fintype.equivFin S
  let Q := ProbabilityTheory.jumpRateMatrix q
  have hQ : Q.IsMarkovGenerator := (Matrix.isMarkovGenerator_jumpRateMatrix_iff q).mpr hq
  have hdep : ∀ x : S, Matrix.departureRate Q x ≤ Λ := fun x ↦ by
    rw [Matrix.departureRate_def]
    calc ∑ y ∈ Finset.univ.erase x, Q x y
        = ∑ y ∈ Finset.univ.erase x, q x y :=
          Finset.sum_congr rfl fun y hy ↦
            ProbabilityTheory.jumpRateMatrix_of_ne q (Finset.ne_of_mem_erase hy).symm
      _ ≤ Λ := hbound x
  have hstoch := Matrix.isStochasticMatrix_uniformizedChain hQ hΛ hdep
  let P_nn : Matrix (Fin (Fintype.card S)) (Fin (Fintype.card S)) ℝ≥0 :=
    fun a b ↦ ⟨Matrix.uniformizedChain Q Λ (e.symm a) (e.symm b), hstoch.nonneg _ _⟩
  ⟨P_nn, (Matrix.mem_rowStochastic_iff_sum).mpr ⟨fun _ _ ↦ zero_le, fun a ↦
    Subtype.ext ((map_sum NNReal.toRealHom (fun b ↦ P_nn a b) Finset.univ).trans
      ((e.symm.sum_comp (fun x ↦ Matrix.uniformizedChain Q Λ (e.symm a) x)).trans
        (hstoch.row_sum (e.symm a))))⟩⟩

/-- Matrix powers of `unifRowStochastic` match powers of `Matrix.uniformizedChain`. -/
theorem unifRowStochastic_pow_val {S : Type*} [Fintype S] [DecidableEq S]
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ)
    (m : ℕ) (a b : Fin (Fintype.card S)) :
    (((unifRowStochastic q hq hΛ hbound) ^ m).val a b : ℝ) =
      (Matrix.uniformizedChain (ProbabilityTheory.jumpRateMatrix q) Λ ^ m)
        ((Fintype.equivFin S).symm a) ((Fintype.equivFin S).symm b) := by
  let e := Fintype.equivFin S
  let U := Matrix.uniformizedChain (ProbabilityTheory.jumpRateMatrix q) Λ
  induction m generalizing a b with
  | zero =>
    simp only [pow_zero, Submonoid.coe_one, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  | succ m ih =>
    rw [pow_succ, Submonoid.coe_mul, Matrix.mul_apply, NNReal.coe_sum, pow_succ, Matrix.mul_apply]
    rw [← Equiv.sum_comp e.symm (fun z ↦ (U ^ m) (e.symm a) z * U z (e.symm b))]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [NNReal.coe_mul, ih a c]
    rfl

/-- Uniformized transition kernel on `Fin (Fintype.card S)` associated with off-diagonal rates
`q : S → S → ℝ` and uniformization rate `Λ > 0`. -/
noncomputable abbrev unifFinKernel {S : Type*} [Fintype S] [DecidableEq S]
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ) :
    Kernel (Fin (Fintype.card S)) (Fin (Fintype.card S)) :=
  Matrix.rowStochastic.toKernel (unifRowStochastic q hq hΛ hbound)

/-- Initial `PMF` on `Fin (Fintype.card S)` induced by a probability weight vector `ν : S → ℝ`. -/
noncomputable def finInitPMF {S : Type*} [Fintype S]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1) :
    PMF (Fin (Fintype.card S)) :=
  let e := Fintype.equivFin S
  PMF.ofFintype (fun a : Fin (Fintype.card S) ↦ ENNReal.ofReal (ν (e.symm a))) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hν_nn (e.symm a))]
    have hsum : (∑ a : Fin (Fintype.card S), ν (e.symm a)) = ∑ x : S, ν x :=
      Equiv.sum_comp e.symm ν
    rw [hsum, hν_sum, ENNReal.ofReal_one])

/-- Initial probability measure on `Fin (Fintype.card S)` induced by `ν : S → ℝ`. -/
noncomputable def finInitMeasure {S : Type*} [Fintype S]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1) :
    Measure (Fin (Fintype.card S)) :=
  (finInitPMF ν hν_nn hν_sum).toMeasure

instance isProbabilityMeasure_finInitMeasure {S : Type*} [Fintype S]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1) :
    IsProbabilityMeasure (finInitMeasure ν hν_nn hν_sum) :=
  PMF.toMeasure.isProbabilityMeasure _

/-- Canonical probability measure on `CtmcSample (Fintype.card S)` realizing the continuous-time
Markov jump process with off-diagonal rates `q`, uniformization rate `Λ`, and initial distribution
`ν`. -/
noncomputable def ctmcMeasure {S : Type*} [Fintype S] [DecidableEq S]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ) :
    Measure (CtmcSample (Fintype.card S)) :=
  (markovChainLaw (finInitMeasure ν hν_nn hν_sum) (unifFinKernel q hq hΛ hbound)).prod
    (Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure Λ)

instance isProbabilityMeasure_ctmcMeasure {S : Type*} [Fintype S] [DecidableEq S]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ) :
    IsProbabilityMeasure (ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure Λ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  dsimp only [ctmcMeasure]
  infer_instance

/-- Continuous-time Markov jump process `Z_t(ω) ∈ S` constructed via Poisson uniformization. -/
noncomputable def ctmcPath (S : Type*) [Fintype S]
    (t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) : S :=
  (Fintype.equivFin S).symm (ω.1 (ctmcCount t ω))

/-- Definitional expansion of `ctmcPath`. -/
theorem ctmcPath_def (S : Type*) [Fintype S]
    (t : ℝ≥0) (ω : CtmcSample (Fintype.card S)) :
    ctmcPath S t ω = (Fintype.equivFin S).symm (ω.1 (ctmcCount t ω)) := rfl

/-- Measurability of `ctmcPath S t` for any measurable finite state space `S`. -/
@[fun_prop]
theorem measurable_ctmcPath {S : Type*} [Fintype S] [MeasurableSpace S] (t : ℝ≥0) :
    Measurable (ctmcPath S t) := by
  have h1 : Measurable (fun ω : CtmcSample (Fintype.card S) ↦ ω.1 (ctmcCount t ω)) :=
    (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply k).comp measurable_fst).eval_index
      (measurable_ctmcCount t)
  exact (measurable_of_countable _).comp h1

/-- Every sample path `t ↦ g (ctmcPath S t ω)` into any topological space `E` is càdlàg. -/
theorem isCadlag_comp_ctmcPath {S E : Type*} [Fintype S] [TopologicalSpace E]
    (g : S → E) (ω : CtmcSample (Fintype.card S)) :
    IsCadlag (fun t : ℝ≥0 ↦ g (ctmcPath S t ω)) :=
  isCadlag_comp_monotone_rightConst (fun n : ℕ ↦ g ((Fintype.equivFin S).symm (ω.1 n)))
    (monotone_ctmcCount ω) (fun t ↦ eventually_ctmcCount_eq_nhdsGE t ω)

/-- Càdlàg Skorokhod-space path `t ↦ g (ctmcPath S t ω)` in `SkorokhodSpace E`. -/
noncomputable def ctmcSkorokhodPath {S E : Type*} [Fintype S] [TopologicalSpace E]
    (g : S → E) (ω : CtmcSample (Fintype.card S)) : SkorokhodSpace E :=
  ⟨fun t ↦ g (ctmcPath S t ω), isCadlag_comp_ctmcPath g ω⟩

@[simp, grind =]
theorem ctmcSkorokhodPath_apply {S E : Type*} [Fintype S] [TopologicalSpace E]
    (g : S → E) (ω : CtmcSample (Fintype.card S)) (t : ℝ≥0) :
    ctmcSkorokhodPath g ω t = g (ctmcPath S t ω) := rfl

/-- Every sample path `t ↦ ctmcPath S t ω` in any topological finite state space `S` is càdlàg. -/
theorem isCadlag_ctmcPath {S : Type*} [Fintype S] [TopologicalSpace S]
    (ω : CtmcSample (Fintype.card S)) :
    IsCadlag (fun t : ℝ≥0 ↦ ctmcPath S t ω) :=
  isCadlag_comp_ctmcPath id ω

end UniformizedCTMC

/-! ### 2. Piecewise-Linear Time-Change Continuity, Measurability, and Single-CTMC Tightness -/

section SkorokhodRegularity

private noncomputable def pwLinearReal (t t' : ℕ → ℝ) (M : ℕ) (x : ℝ) : ℝ :=
  (∑ k ∈ Finset.range M,
    ((t (k + 1) - t k) / (t' (k + 1) - t' k)) * (min x (t' (k + 1)) - min x (t' k))) +
    (max x (t' M) - t' M)

private lemma pwLinearReal_zero (t : ℕ → ℝ) {t' : ℕ → ℝ} (M : ℕ)
    (ht'0 : t' 0 = 0) (ht' : StrictMono t') :
    pwLinearReal t t' M 0 = 0 := by
  have h0 : ∀ k : ℕ, 0 ≤ t' k := fun k ↦ ht'0 ▸ ht'.monotone (Nat.zero_le k)
  simp only [pwLinearReal, min_eq_left (h0 _), max_eq_right (h0 M), sub_self, mul_zero,
    Finset.sum_const_zero, add_zero]

private lemma pwLinearReal_sub_apply (t : ℕ → ℝ) {t' : ℕ → ℝ} {M j : ℕ}
    (ht' : StrictMono t') (hj : j < M) {x : ℝ} (hx_ge : t' j ≤ x) (hx_le : x ≤ t' (j + 1)) :
    pwLinearReal t t' M x - pwLinearReal t t' M (t' j) =
      ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) := by
  have hmax : max x (t' M) - t' M - (max (t' j) (t' M) - t' M) = 0 := by
    rw [max_eq_right (hx_le.trans (ht'.monotone hj)),
      max_eq_right (ht'.monotone hj.le)]
    ring
  simp only [pwLinearReal]
  rw [add_sub_add_comm, hmax, add_zero, ← Finset.sum_sub_distrib]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun hmem ↦ ?_)).trans ?_
  · rcases lt_or_gt_of_ne hkj with hlt | hgt
    · have hk1 : t' (k + 1) ≤ t' j := ht'.monotone hlt
      rw [min_eq_right (hk1.trans hx_ge),
        min_eq_right ((ht'.monotone (Nat.le_succ k)).trans (hk1.trans hx_ge)),
        min_eq_right hk1, min_eq_right ((ht'.monotone (Nat.le_succ k)).trans hk1), sub_self]
    · have hk0 : t' (j + 1) ≤ t' k := ht'.monotone hgt
      rw [min_eq_left (hx_le.trans hk0),
        min_eq_left (hx_le.trans (hk0.trans (ht'.monotone (Nat.le_succ k)))),
        min_eq_left ((ht'.monotone (Nat.le_succ j)).trans hk0),
        min_eq_left ((ht'.monotone (Nat.le_succ j)).trans
          (hk0.trans (ht'.monotone (Nat.le_succ k))))]
      ring
  · exact absurd (Finset.mem_range.mpr hj) hmem
  · rw [min_eq_left hx_le, min_eq_right hx_ge, min_eq_left (ht'.monotone (Nat.le_succ j)),
      min_eq_left le_rfl, sub_self, mul_zero, sub_zero]

private lemma pwLinearReal_apply_node {t t' : ℕ → ℝ} (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht' : StrictMono t') :
    ∀ j ≤ M, pwLinearReal t t' M (t' j) = t j
  | 0, _ => by rw [ht'0, pwLinearReal_zero t M ht'0 ht', ht0]
  | j + 1, hj => by
    have hdiff := pwLinearReal_sub_apply t ht' (Nat.lt_of_succ_le hj)
      (ht'.monotone (Nat.le_succ j)) le_rfl
    have ih := pwLinearReal_apply_node M ht0 ht'0 ht' j (Nat.le_of_succ_le hj)
    have hcancel : (t (j + 1) - t j) / (t' (j + 1) - t' j) * (t' (j + 1) - t' j) =
        t (j + 1) - t j :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr (ht' (Nat.lt_succ_self j)).ne')
    linarith

private lemma pwLinearReal_on_Icc {t t' : ℕ → ℝ} (M : ℕ) {j : ℕ}
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht' : StrictMono t')
    (hj : j < M) {x : ℝ} (hx_ge : t' j ≤ x) (hx_le : x ≤ t' (j + 1)) :
    pwLinearReal t t' M x =
      t j + ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) := by
  have hdiff := pwLinearReal_sub_apply t ht' hj hx_ge hx_le
  have hnode := pwLinearReal_apply_node M ht0 ht'0 ht' j hj.le
  linarith

private lemma pwLinearReal_on_Icc_succ {t t' : ℕ → ℝ} (M : ℕ) {j : ℕ}
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht' : StrictMono t')
    (hj : j ≤ M) {x : ℝ} (hx_ge : t' j ≤ x) (hx_le : x ≤ t' (j + 1)) :
    pwLinearReal t t' (M + 1) x =
      t j + ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) :=
  pwLinearReal_on_Icc (M + 1) ht0 ht'0 ht' (Nat.lt_succ_of_le hj) hx_ge hx_le

private lemma pwLinearReal_on_Ici {t t' : ℕ → ℝ} (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht' : StrictMono t')
    {x : ℝ} (hx : t' M ≤ x) :
    pwLinearReal t t' M x = t M + (x - t' M) := by
  have hdiff : pwLinearReal t t' M x - pwLinearReal t t' M (t' M) = x - t' M := by
    simp only [pwLinearReal]
    rw [add_sub_add_comm, max_eq_left hx, max_eq_left le_rfl, sub_self, sub_zero,
      ← Finset.sum_sub_distrib, Finset.sum_eq_zero, zero_add]
    intro k hk
    have hk1 : t' (k + 1) ≤ t' M := ht'.monotone (Finset.mem_range.mp hk)
    rw [min_eq_right (hk1.trans hx),
      min_eq_right ((ht'.monotone (Nat.le_succ k)).trans (hk1.trans hx)),
      min_eq_right hk1, min_eq_right ((ht'.monotone (Nat.le_succ k)).trans hk1), sub_self]
  have hnode := pwLinearReal_apply_node M ht0 ht'0 ht' M le_rfl
  linarith

private lemma exists_interval_of_le_succ_node {t' : ℕ → ℝ} (ht'0 : t' 0 = 0)
    (ht' : StrictMono t') :
    ∀ (M : ℕ) {x : ℝ}, 0 ≤ x → x ≤ t' (M + 1) →
      ∃ j ≤ M, t' j ≤ x ∧ x ≤ t' (j + 1)
  | 0, x, hx0, hx1 => ⟨0, le_rfl, ht'0 ▸ hx0, hx1⟩
  | M + 1, x, hx0, hx2 => by
    rcases le_or_gt x (t' (M + 1)) with hx_le | hx_gt
    · obtain ⟨j, hj, h1, h2⟩ := exists_interval_of_le_succ_node ht'0 ht' M hx0 hx_le
      exact ⟨j, Nat.le_succ_of_le hj, h1, h2⟩
    · exact ⟨M + 1, le_rfl, hx_gt.le, hx2⟩

private lemma pwLinearReal_nonneg {t t' : ℕ → ℝ} (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht : StrictMono t) (ht' : StrictMono t')
    {x : ℝ} (hx0 : 0 ≤ x) :
    0 ≤ pwLinearReal t t' (M + 1) x := by
  rcases le_or_gt x (t' (M + 1)) with hxM | hxM
  · obtain ⟨j, hj, h1, h2⟩ := exists_interval_of_le_succ_node ht'0 ht' M hx0 hxM
    rw [pwLinearReal_on_Icc_succ M ht0 ht'0 ht' hj h1 h2]
    have htj : 0 ≤ t j := ht0 ▸ ht.monotone (Nat.zero_le j)
    have hnum : 0 ≤ t (j + 1) - t j := sub_nonneg.mpr (ht.monotone (Nat.le_succ j))
    have hden : 0 < t' (j + 1) - t' j := sub_pos.mpr (ht' (Nat.lt_succ_self j))
    have hx_sub : 0 ≤ x - t' j := sub_nonneg.mpr h1
    positivity
  · rw [pwLinearReal_on_Ici (M + 1) ht0 ht'0 ht' hxM.le]
    have htM : 0 ≤ t (M + 1) := ht0 ▸ ht.monotone (Nat.zero_le (M + 1))
    linarith

private lemma pwLinearReal_strictMonoOn_nonneg {t t' : ℕ → ℝ} (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht : StrictMono t) (ht' : StrictMono t') :
    StrictMonoOn (pwLinearReal t t' (M + 1)) (Ici 0) := by
  have hpiece : ∀ j ≤ M,
      StrictMonoOn (pwLinearReal t t' (M + 1)) (Icc (t' j) (t' (j + 1))) := by
    intro j hj x hx y hy hxy
    rw [pwLinearReal_on_Icc_succ M ht0 ht'0 ht' hj hx.1 hx.2,
      pwLinearReal_on_Icc_succ M ht0 ht'0 ht' hj hy.1 hy.2]
    have hslope : 0 < (t (j + 1) - t j) / (t' (j + 1) - t' j) :=
      div_pos (sub_pos.mpr (ht (Nat.lt_succ_self j))) (sub_pos.mpr (ht' (Nat.lt_succ_self j)))
    linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (t' j)) hslope]
  have htail : StrictMonoOn (pwLinearReal t t' (M + 1)) (Ici (t' (M + 1))) := by
    intro x hx y hy hxy
    rw [pwLinearReal_on_Ici (M + 1) ht0 ht'0 ht' hx,
      pwLinearReal_on_Ici (M + 1) ht0 ht'0 ht' hy]
    linarith
  have hlt_node : ∀ j ≤ M + 1, ∀ x ∈ Ici (0 : ℝ), x < t' j →
      pwLinearReal t t' (M + 1) x < t j := by
    intro j hj x hx0 hx
    obtain ⟨k, hk, h1, h2⟩ := exists_interval_of_le_succ_node ht'0 ht' M hx0
      (hx.le.trans (ht'.monotone hj))
    have hkj : k < j := by
      by_contra! hle
      exact not_lt_of_ge ((ht'.monotone hle).trans h1) hx
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hkj) with h_eq | h_lt
    · rw [← h_eq] at hx ⊢
      rw [← pwLinearReal_apply_node (M + 1) ht0 ht'0 ht' (k + 1) (Nat.succ_le_succ hk)]
      exact hpiece k hk ⟨h1, h2⟩ ⟨h1.trans hx.le, le_rfl⟩ hx
    · have hle_k1 : pwLinearReal t t' (M + 1) x ≤ t (k + 1) := by
        rcases eq_or_lt_of_le h2 with rfl | hx_lt
        · rw [pwLinearReal_apply_node (M + 1) ht0 ht'0 ht' (k + 1) (Nat.succ_le_succ hk)]
        · exact (hpiece k hk ⟨h1, h2⟩ ⟨h1.trans hx_lt.le, le_rfl⟩ hx_lt).le.trans
            (pwLinearReal_apply_node (M + 1) ht0 ht'0 ht' (k + 1) (Nat.succ_le_succ hk)).le
      exact hle_k1.trans_lt (ht h_lt)
  have hge_node : ∀ j ≤ M, ∀ y ∈ Icc (t' j) (t' (j + 1)), t j ≤ pwLinearReal t t' (M + 1) y := by
    intro j hj y hy
    rcases eq_or_lt_of_le hy.1 with rfl | hgt
    · rw [pwLinearReal_apply_node (M + 1) ht0 ht'0 ht' j (Nat.le_succ_of_le hj)]
    · rw [← pwLinearReal_apply_node (M + 1) ht0 ht'0 ht' j (Nat.le_succ_of_le hj)]
      exact (hpiece j hj ⟨le_rfl, ht'.monotone (Nat.le_succ j)⟩ hy hgt).le
  intro x hx0 y hy0 hxy
  rcases le_or_gt y (t' (M + 1)) with hyM | hyM
  · obtain ⟨jy, hjy, hy1, hy2⟩ := exists_interval_of_le_succ_node ht'0 ht' M hy0 hyM
    rcases le_or_gt (t' jy) x with hx_ge | hx_lt
    · exact hpiece jy hjy ⟨hx_ge, hxy.le.trans hy2⟩ ⟨hy1, hy2⟩ hxy
    · exact (hlt_node jy (Nat.le_succ_of_le hjy) x hx0 hx_lt).trans_le
        (hge_node jy hjy y ⟨hy1, hy2⟩)
  · rcases le_or_gt (t' (M + 1)) x with hxM | hxM
    · exact htail hxM hyM.le hxy
    · have h1 := hlt_node (M + 1) le_rfl x hx0 hxM
      have h2 : t (M + 1) < pwLinearReal t t' (M + 1) y := by
        rw [pwLinearReal_on_Ici (M + 1) ht0 ht'0 ht' hyM.le]
        linarith
      exact h1.trans h2

private lemma pwLinearReal_left_inv {t t' : ℕ → ℝ} (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht : StrictMono t) (ht' : StrictMono t')
    {x : ℝ} (hx0 : 0 ≤ x) :
    pwLinearReal t' t (M + 1) (pwLinearReal t t' (M + 1) x) = x := by
  rcases le_or_gt x (t' (M + 1)) with hxM | hxM
  · obtain ⟨j, hj, h1, h2⟩ := exists_interval_of_le_succ_node ht'0 ht' M hx0 hxM
    have hval := pwLinearReal_on_Icc_succ M ht0 ht'0 ht' hj h1 h2
    have hnum_nn : 0 ≤ t (j + 1) - t j := sub_nonneg.mpr (ht.monotone (Nat.le_succ j))
    have hden_pos : 0 < t' (j + 1) - t' j := sub_pos.mpr (ht' (Nat.lt_succ_self j))
    have hx_sub_nn : 0 ≤ x - t' j := sub_nonneg.mpr h1
    have hy1 : t j ≤ pwLinearReal t t' (M + 1) x := by
      rw [hval]
      linarith [show 0 ≤ ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) by positivity]
    have hy2 : pwLinearReal t t' (M + 1) x ≤ t (j + 1) := by
      rw [hval]
      have hfrac : (x - t' j) / (t' (j + 1) - t' j) ≤ 1 :=
        (div_le_one hden_pos).mpr (sub_le_sub_right h2 _)
      have hmul : ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) ≤ t (j + 1) - t j := by
        calc ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j)
            = (t (j + 1) - t j) * ((x - t' j) / (t' (j + 1) - t' j)) := by ring
          _ ≤ (t (j + 1) - t j) * 1 := mul_le_mul_of_nonneg_left hfrac hnum_nn
          _ = t (j + 1) - t j := mul_one _
      linarith
    rw [pwLinearReal_on_Icc_succ M ht'0 ht0 ht hj hy1 hy2, hval]
    have ht_ne : t (j + 1) - t j ≠ 0 := sub_ne_zero.mpr (ht (Nat.lt_succ_self j)).ne'
    have ht'_ne : t' (j + 1) - t' j ≠ 0 := hden_pos.ne'
    field_simp [ht_ne, ht'_ne]
    ring
  · have hval := pwLinearReal_on_Ici (M + 1) ht0 ht'0 ht' hxM.le
    have hyM : t (M + 1) ≤ pwLinearReal t t' (M + 1) x := by rw [hval]; linarith
    rw [pwLinearReal_on_Ici (M + 1) ht'0 ht0 ht hyM, hval]
    ring

private lemma pwLinearReal_sub_abs_le {t t' : ℕ → ℝ} (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht' : StrictMono t')
    {δ : ℝ} (hδ : ∀ k ≤ M + 1, |t k - t' k| ≤ δ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxM : x ≤ t' (M + 1)) :
    |pwLinearReal t t' (M + 1) x - x| ≤ δ := by
  obtain ⟨j, hj, h1, h2⟩ := exists_interval_of_le_succ_node ht'0 ht' M hx0 hxM
  rw [pwLinearReal_on_Icc_succ M ht0 ht'0 ht' hj h1 h2]
  have hden_pos : 0 < t' (j + 1) - t' j := sub_pos.mpr (ht' (Nat.lt_succ_self j))
  set θ : ℝ := (x - t' j) / (t' (j + 1) - t' j)
  have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr h1) hden_pos.le
  have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (sub_le_sub_right h2 _)
  have hid : t j + ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) - x =
      (1 - θ) * (t j - t' j) + θ * (t (j + 1) - t' (j + 1)) := by
    have hmul : θ * (t' (j + 1) - t' j) = x - t' j := div_mul_cancel₀ _ hden_pos.ne'
    have hdiff : ((t (j + 1) - t j) / (t' (j + 1) - t' j)) * (x - t' j) =
        θ * (t (j + 1) - t j) := by
      dsimp only [θ]; ring
    rw [hdiff]
    calc t j + θ * (t (j + 1) - t j) - x
        = (1 - θ) * (t j - t' j) + θ * (t (j + 1) - t' (j + 1)) +
            (θ * (t' (j + 1) - t' j) - (x - t' j)) := by ring
      _ = (1 - θ) * (t j - t' j) + θ * (t (j + 1) - t' (j + 1)) := by rw [hmul, sub_self, add_zero]
  rw [hid]
  calc |(1 - θ) * (t j - t' j) + θ * (t (j + 1) - t' (j + 1))|
      ≤ |(1 - θ) * (t j - t' j)| + |θ * (t (j + 1) - t' (j + 1))| := abs_add_le _ _
    _ = (1 - θ) * |t j - t' j| + θ * |t (j + 1) - t' (j + 1)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1), abs_of_nonneg hθ0]
    _ ≤ (1 - θ) * δ + θ * δ := by
        gcongr
        · exact hδ j (Nat.le_succ_of_le hj)
        · exact hδ (j + 1) (Nat.succ_le_succ hj)
    _ = δ := by ring

private noncomputable def pwLinearOrderIso (t t' : ℕ → ℝ≥0) (M : ℕ)
    (ht0 : t 0 = 0) (ht'0 : t' 0 = 0) (ht : StrictMono t) (ht' : StrictMono t') :
    ℝ≥0 ≃o ℝ≥0 :=
  have htr0 : (fun k ↦ (t k : ℝ)) 0 = 0 := by simp [ht0]
  have ht'r0 : (fun k ↦ (t' k : ℝ)) 0 = 0 := by simp [ht'0]
  have htr : StrictMono (fun k ↦ (t k : ℝ)) := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht h)
  have ht'r : StrictMono (fun k ↦ (t' k : ℝ)) := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht' h)
  { toFun := fun x ↦
      Real.toNNReal (pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) x)
    invFun := fun y ↦
      Real.toNNReal (pwLinearReal (fun k ↦ (t' k : ℝ)) (fun k ↦ (t k : ℝ)) (M + 1) y)
    left_inv := fun x ↦ NNReal.coe_injective (by
      have h1 : 0 ≤ pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) x :=
        pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg x)
      have h2 : 0 ≤ pwLinearReal (fun k ↦ (t' k : ℝ)) (fun k ↦ (t k : ℝ)) (M + 1)
          (Real.toNNReal (pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) x)) :=
        pwLinearReal_nonneg M ht'r0 htr0 ht'r htr (NNReal.coe_nonneg _)
      change (Real.toNNReal (pwLinearReal (fun k ↦ (t' k : ℝ)) (fun k ↦ (t k : ℝ)) (M + 1)
        (Real.toNNReal (pwLinearReal (fun k ↦ (t k : ℝ))
          (fun k ↦ (t' k : ℝ)) (M + 1) x))) : ℝ) = x
      rw [Real.coe_toNNReal _ h2, Real.coe_toNNReal _ h1]
      exact pwLinearReal_left_inv M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg x))
    right_inv := fun y ↦ NNReal.coe_injective (by
      have h1 : 0 ≤ pwLinearReal (fun k ↦ (t' k : ℝ)) (fun k ↦ (t k : ℝ)) (M + 1) y :=
        pwLinearReal_nonneg M ht'r0 htr0 ht'r htr (NNReal.coe_nonneg y)
      have h2 : 0 ≤ pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1)
          (Real.toNNReal (pwLinearReal (fun k ↦ (t' k : ℝ)) (fun k ↦ (t k : ℝ)) (M + 1) y)) :=
        pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg _)
      change (Real.toNNReal (pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1)
        (Real.toNNReal (pwLinearReal (fun k ↦ (t' k : ℝ))
          (fun k ↦ (t k : ℝ)) (M + 1) y))) : ℝ) = y
      rw [Real.coe_toNNReal _ h2, Real.coe_toNNReal _ h1]
      exact pwLinearReal_left_inv M ht'r0 htr0 ht'r htr (NNReal.coe_nonneg y))
    map_rel_iff' := fun {x y} ↦ by
      have hx : 0 ≤ pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) x :=
        pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg x)
      have hy : 0 ≤ pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) y :=
        pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg y)
      change Real.toNNReal (pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) x) ≤
        Real.toNNReal (pwLinearReal (fun k ↦ (t k : ℝ)) (fun k ↦ (t' k : ℝ)) (M + 1) y) ↔ x ≤ y
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hx, Real.coe_toNNReal _ hy]
      exact (pwLinearReal_strictMonoOn_nonneg M htr0 ht'r0 htr ht'r).le_iff_le
        (NNReal.coe_nonneg x) (NNReal.coe_nonneg y) }

/-- Any sequence in `ℝ≥0` diverging to `+∞` eventually exceeds any `s : ℝ≥0`. -/
theorem tendsto_exists_gt_nnreal {t : ℕ → ℝ≥0} (ht : Tendsto t atTop atTop) (s : ℝ≥0) :
    ∃ n : ℕ, s < t n := by
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp ht (s + 1)).exists
  exact ⟨n, lt_of_lt_of_le (lt_add_of_pos_right s zero_lt_one) hn⟩

/-- Index `n` such that `t n ≤ s < t (n + 1)` for a strictly increasing diverging sequence `t`. -/
noncomputable def stepIndexOf (t : ℕ → ℝ≥0) (ht : Tendsto t atTop atTop) (s : ℝ≥0) : ℕ :=
  Nat.find (tendsto_exists_gt_nnreal ht s) - 1

private lemma stepIndexOf_spec {t : ℕ → ℝ≥0} (ht0 : t 0 = 0)
    (ht : Tendsto t atTop atTop) (s : ℝ≥0) :
    t (stepIndexOf t ht s) ≤ s ∧ s < t (stepIndexOf t ht s + 1) := by
  classical
  have hex := tendsto_exists_gt_nnreal ht s
  set k := Nat.find hex
  have hk_ne : k ≠ 0 := fun h0 ↦ by
    have hspec := Nat.find_spec hex
    rw [show Nat.find hex = 0 from h0, ht0] at hspec
    exact not_lt_of_ge s.2 hspec
  have hk_eq : stepIndexOf t ht s + 1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk_ne)
  refine ⟨?_, ?_⟩
  · by_contra! hlt
    exact Nat.find_min hex (by omega : stepIndexOf t ht s < k) hlt
  · rw [hk_eq]
    exact Nat.find_spec hex

private lemma stepIndexOf_eq_of_mem_Ico {t : ℕ → ℝ≥0} (ht_mono : StrictMono t)
    (ht : Tendsto t atTop atTop) {s : ℝ≥0} {n : ℕ} (h1 : t n ≤ s) (h2 : s < t (n + 1)) :
    stepIndexOf t ht s = n := by
  classical
  have hex := tendsto_exists_gt_nnreal ht s
  have hle : Nat.find hex ≤ n + 1 := Nat.find_le h2
  have hgt : n < Nat.find hex := by
    by_contra! h
    exact not_lt_of_ge ((ht_mono.monotone h).trans h1) (Nat.find_spec hex)
  dsimp only [stepIndexOf]
  omega

/-- Every step function `s ↦ f (stepIndexOf t ht s)` on a strictly increasing diverging grid is
càdlàg. -/
theorem isCadlag_stepFun {E : Type*} [TopologicalSpace E] (f : ℕ → E)
    {t : ℕ → ℝ≥0} (ht0 : t 0 = 0) (ht_mono : StrictMono t) (ht : Tendsto t atTop atTop) :
    IsCadlag (fun s : ℝ≥0 ↦ f (stepIndexOf t ht s)) := by
  refine isCadlag_comp_monotone_rightConst f (fun s₁ s₂ hs ↦ ?_) (fun s ↦ ?_)
  · by_contra! hlt
    have h1 := (stepIndexOf_spec ht0 ht s₂).2
    have h2 := (stepIndexOf_spec ht0 ht s₁).1
    have h3 : t (stepIndexOf t ht s₂ + 1) ≤ t (stepIndexOf t ht s₁) :=
      ht_mono.monotone (Nat.succ_le_of_lt hlt)
    exact not_lt_of_ge hs ((h1.trans_le h3).trans_le h2)
  · obtain ⟨h1, h2⟩ := stepIndexOf_spec ht0 ht s
    filter_upwards [Ico_mem_nhdsGE h2] with u hu
    exact stepIndexOf_eq_of_mem_Ico ht_mono ht (h1.trans hu.1) hu.2

/-- Subspace of valid jump-time grids `(y, t)` with `t 0 = 0`, `StrictMono t`, and `t n → ∞`. -/
def ValidClockGrid (d : ℕ) : Set ((ℕ → Fin d) × (ℕ → ℝ≥0)) :=
  {p | p.2 0 = 0 ∧ StrictMono p.2 ∧ Tendsto p.2 atTop atTop}

/-- Càdlàg step path in `SkorokhodSpace E` associated to a valid jump-time grid. -/
noncomputable def gridStepPath {d : ℕ} {E : Type*} [TopologicalSpace E]
    (g : Fin d → E) (p : ValidClockGrid d) : SkorokhodSpace E :=
  ⟨fun s ↦ g (p.1.1 (stepIndexOf p.1.2 p.2.2.2 s)),
    isCadlag_stepFun (fun n ↦ g (p.1.1 n)) p.2.1 p.2.2.1 p.2.2.2⟩

/-- Continuity of `gridStepPath g : ValidClockGrid d → SkorokhodSpace E` in the Skorokhod $J_1$
topology. -/
theorem continuous_gridStepPath {d : ℕ} {E : Type*} [PseudoMetricSpace E]
    (g : Fin d → E) :
    Continuous (gridStepPath g) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨⟨y, t⟩, ht0, ht_mono, ht_lim⟩
  dsimp only at ht0 ht_mono ht_lim
  rw [ContinuousAt, SkorokhodSpace.tendsto_iff_forall_skorokhodCostAt]
  intro T ε hε
  obtain ⟨M, hM⟩ := tendsto_exists_gt_nnreal ht_lim (T + 1)
  have hne : (Finset.range (M + 1)).Nonempty :=
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ M)⟩
  let δ_gap : ℝ := (Finset.range (M + 1)).inf' hne (fun k ↦ (t (k + 1) : ℝ) - (t k : ℝ))
  have hδ_gap_pos : 0 < δ_gap := by
    rw [Finset.lt_inf'_iff]
    intro k _
    exact sub_pos.mpr (NNReal.coe_lt_coe.mpr (ht_mono (Nat.lt_succ_self k)))
  let δ : ℝ := min (min (ε / 2) (1 / 2)) (δ_gap / 3)
  have hδ_pos : 0 < δ := lt_min (lt_min (half_pos hε) (by norm_num)) (by positivity)
  let U_open : Set ((ℕ → Fin d) × (ℕ → ℝ≥0)) :=
    (⋂ k ∈ Finset.range (M + 2), {p : (ℕ → Fin d) × (ℕ → ℝ≥0) | p.1 k = y k}) ∩
      (⋂ k ∈ Finset.range (M + 2), {p : (ℕ → Fin d) × (ℕ → ℝ≥0) | dist (p.2 k) (t k) < δ})
  have hU_open : IsOpen U_open := by
    refine IsOpen.inter (isOpen_biInter_finset fun k _ ↦ ?_) (isOpen_biInter_finset fun k _ ↦ ?_)
    · have hk : Continuous (fun p : (ℕ → Fin d) × (ℕ → ℝ≥0) ↦ p.1 k) :=
        (continuous_apply (ι := ℕ) (A := fun _ ↦ Fin d) k).comp continuous_fst
      exact (isOpen_discrete {y k}).preimage hk
    · have hk : Continuous (fun p : (ℕ → Fin d) × (ℕ → ℝ≥0) ↦ p.2 k) :=
        (continuous_apply (ι := ℕ) (A := fun _ ↦ ℝ≥0) k).comp continuous_snd
      exact isOpen_lt (continuous_dist.comp (hk.prodMk continuous_const)) continuous_const
  have hmem_nhds : Subtype.val ⁻¹' U_open ∈
      𝓝 (⟨⟨y, t⟩, ht0, ht_mono, ht_lim⟩ : ValidClockGrid d) :=
    (hU_open.preimage continuous_subtype_val).mem_nhds
      ⟨Set.mem_iInter₂.mpr fun _ _ ↦ rfl, Set.mem_iInter₂.mpr fun _ _ ↦ by simpa using hδ_pos⟩
  filter_upwards [hmem_nhds] with ⟨⟨y', t'⟩, ht'0, ht'_mono, ht'_lim⟩ ⟨hy_eq, ht_close⟩
  dsimp only at ht'0 ht'_mono ht'_lim
  have hy_eq' : ∀ k ≤ M + 1, y' k = y k := fun k hk ↦
    Set.mem_iInter₂.mp hy_eq k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have ht_close' : ∀ k ≤ M + 1, dist (t' k) (t k) < δ := fun k hk ↦
    Set.mem_iInter₂.mp ht_close k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  let tr : ℕ → ℝ := fun k ↦ (t k : ℝ)
  let t'r : ℕ → ℝ := fun k ↦ (t' k : ℝ)
  have htr0 : tr 0 = 0 := by simp [tr, ht0]
  have ht'r0 : t'r 0 = 0 := by simp [t'r, ht'0]
  have htr : StrictMono tr := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht_mono h)
  have ht'r : StrictMono t'r := fun _ _ h ↦ NNReal.coe_lt_coe.mpr (ht'_mono h)
  let γ : SkorokhodSpace.TimeChange := pwLinearOrderIso t t' M ht0 ht'0 ht_mono ht'_mono
  have ht'M : T < t' (M + 1) := by
    have h1 := ht_close' (M + 1) le_rfl
    rw [NNReal.dist_eq, abs_lt] at h1
    have hδ_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : (T : ℝ) + 1 < (t (M + 1) : ℝ) := by
      have := NNReal.coe_lt_coe.mpr hM
      push_cast at this
      linarith [NNReal.coe_lt_coe.mpr (ht_mono (Nat.lt_succ_self M))]
    rw [← NNReal.coe_lt_coe]
    linarith
  refine ⟨γ, max_lt ?_ ?_⟩
  · have htd_le : SkorokhodSpace.timeDistortion γ T ≤ δ :=
      SkorokhodSpace.timeDistortion_le fun s hs ↦ by
        have hsM : (s : ℝ) ≤ t'r (M + 1) := NNReal.coe_le_coe.mpr (hs.trans ht'M.le)
        have hγs : (γ s : ℝ) = pwLinearReal tr t'r (M + 1) (s : ℝ) :=
          Real.coe_toNNReal _ (pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg s))
        rw [hγs]
        exact pwLinearReal_sub_abs_le M htr0 ht'r0 ht'r
          (fun k hk ↦ by simpa [tr, t'r, NNReal.dist_eq, abs_sub_comm] using (ht_close' k hk).le)
          (NNReal.coe_nonneg s) hsM
    exact htd_le.trans_lt (((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε))
  · have hsup_le : SkorokhodSpace.distSupAt (gridStepPath g ⟨⟨y, t⟩, ht0, ht_mono, ht_lim⟩)
        (gridStepPath g ⟨⟨y', t'⟩, ht'0, ht'_mono, ht'_lim⟩) γ T ≤ 0 :=
      SkorokhodSpace.distSupAt_le fun s hs ↦ by
        have hsM : s ≤ t' (M + 1) := hs.trans ht'M.le
        obtain ⟨j, hj, h1, h2⟩ := exists_interval_of_le_succ_node ht'r0 ht'r M
          (NNReal.coe_nonneg s) (NNReal.coe_le_coe.mpr hsM)
        have h1' : t' j ≤ s := NNReal.coe_le_coe.mp h1
        have h2' : s ≤ t' (j + 1) := NNReal.coe_le_coe.mp h2
        rcases eq_or_lt_of_le h2' with rfl | hs_lt
        · have hγ_node : γ (t' (j + 1)) = t (j + 1) := NNReal.coe_injective (by
            have hnn := pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg (t' (j + 1)))
            have hcoe : (γ (t' (j + 1)) : ℝ) =
                (Real.toNNReal (pwLinearReal tr t'r (M + 1) (t' (j + 1) : ℝ)) : ℝ) := rfl
            rw [hcoe, Real.coe_toNNReal _ hnn]
            exact pwLinearReal_apply_node (M + 1) htr0 ht'r0 ht'r (j + 1) (Nat.succ_le_succ hj))
          have hidx' : stepIndexOf t' ht'_lim (t' (j + 1)) = j + 1 :=
            stepIndexOf_eq_of_mem_Ico ht'_mono ht'_lim le_rfl (ht'_mono (Nat.lt_succ_self (j + 1)))
          have hidx : stepIndexOf t ht_lim (γ (t' (j + 1))) = j + 1 := by
            rw [hγ_node]
            exact stepIndexOf_eq_of_mem_Ico ht_mono ht_lim le_rfl
              (ht_mono (Nat.lt_succ_self (j + 1)))
          simp [gridStepPath, hidx, hidx', hy_eq' (j + 1) (Nat.succ_le_succ hj)]
        · have hidx' : stepIndexOf t' ht'_lim s = j :=
            stepIndexOf_eq_of_mem_Ico ht'_mono ht'_lim h1' hs_lt
          have hγs_eq : (γ s : ℝ) = pwLinearReal tr t'r (M + 1) (s : ℝ) :=
            Real.coe_toNNReal _ (pwLinearReal_nonneg M htr0 ht'r0 htr ht'r (NNReal.coe_nonneg s))
          have hγ_ge : t j ≤ γ s := by
            rw [← NNReal.coe_le_coe, hγs_eq]
            have hpiece := pwLinearReal_on_Icc_succ M htr0 ht'r0 ht'r hj h1 h2
            have hnum : 0 ≤ tr (j + 1) - tr j := sub_nonneg.mpr (htr.monotone (Nat.le_succ j))
            have hden : 0 < t'r (j + 1) - t'r j := sub_pos.mpr (ht'r (Nat.lt_succ_self j))
            have hx_sub : 0 ≤ (s : ℝ) - t'r j := sub_nonneg.mpr h1
            have hterm : 0 ≤ ((tr (j + 1) - tr j) / (t'r (j + 1) - t'r j)) *
                ((s : ℝ) - t'r j) := by positivity
            change tr j ≤ pwLinearReal tr t'r (M + 1) (s : ℝ)
            linarith
          have hγ_lt : γ s < t (j + 1) := by
            rw [← NNReal.coe_lt_coe, hγs_eq]
            have hpiece := pwLinearReal_on_Icc_succ M htr0 ht'r0 ht'r hj h1 h2
            have hnum : 0 < tr (j + 1) - tr j := sub_pos.mpr (htr (Nat.lt_succ_self j))
            have hden : 0 < t'r (j + 1) - t'r j := sub_pos.mpr (ht'r (Nat.lt_succ_self j))
            have hfrac : ((s : ℝ) - t'r j) / (t'r (j + 1) - t'r j) < 1 :=
              (div_lt_one hden).mpr (sub_lt_sub_right (NNReal.coe_lt_coe.mpr hs_lt) _)
            have hmul : ((tr (j + 1) - tr j) / (t'r (j + 1) - t'r j)) *
                ((s : ℝ) - t'r j) < tr (j + 1) - tr j := by
              calc ((tr (j + 1) - tr j) / (t'r (j + 1) - t'r j)) * ((s : ℝ) - t'r j)
                  = (tr (j + 1) - tr j) * (((s : ℝ) - t'r j) / (t'r (j + 1) - t'r j)) := by ring
                _ < (tr (j + 1) - tr j) * 1 := mul_lt_mul_of_pos_left hfrac hnum
                _ = tr (j + 1) - tr j := mul_one _
            change pwLinearReal tr t'r (M + 1) (s : ℝ) < tr (j + 1)
            linarith
          have hidx : stepIndexOf t ht_lim (γ s) = j :=
            stepIndexOf_eq_of_mem_Ico ht_mono ht_lim hγ_ge hγ_lt
          simp [gridStepPath, hidx, hidx', hy_eq' j (Nat.le_succ_of_le hj)]
    exact hsup_le.trans_lt hε

/-- Every Skorokhod-space path `ctmcSkorokhodPath g` into any pseudometric space `E` is
almost-everywhere Borel measurable under `ctmcMeasure`. -/
theorem aemeasurable_ctmcSkorokhodPath {S E : Type*} [Fintype S] [DecidableEq S]
    [PseudoMetricSpace E]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ)
    (g : S → E) :
    AEMeasurable (ctmcSkorokhodPath (S := S) g) (ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound) := by
  classical
  let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let P_pois : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure Λ
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure Λ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  let T_pois : ℕ → (ℕ → ℝ) → ℝ≥0 := fun k w ↦ Real.toNNReal (w k)
  have hT_meas : ∀ k, Measurable (T_pois k) :=
    fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)
  have hT_indep : iIndepFun T_pois P_pois :=
    iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)
  have hT_law : ∀ k : ℕ,
      HasLaw (fun w ↦ (T_pois k w : ℝ)) (ProbabilityTheory.expMeasure Λ) P_pois :=
    fun k ↦ by
      have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (ProbabilityTheory.expMeasure Λ) P_pois :=
        ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
      exact hev.congr ((ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦
        Real.coe_toNNReal (w k) hw.le)
  have hpos_ae : ∀ᵐ w ∂P_pois, ∀ k : ℕ, 0 < T_pois k w :=
    ae_all_iff.mpr fun k ↦ (ae_pos_of_hasLaw_expMeasure (hT_law k)).mono
      fun w hw ↦ NNReal.coe_pos.mp hw
  have hlim_ae : ∀ᵐ w ∂P_pois, Tendsto (fun n ↦ arrival T_pois n w) atTop atTop :=
    ae_tendsto_arrival_atTop_of_expMeasure (r := ⟨Λ, hΛ.le⟩) hT_indep hT_law
  let G : Set (CtmcSample (Fintype.card S)) :=
    (⋂ k : ℕ, {ω | (0 : ℝ≥0) < ctmcClock k ω}) ∩
      {ω | Tendsto (fun n ↦ arrival (ctmcClock (d := Fintype.card S)) n ω) atTop atTop}
  have hG_meas : MeasurableSet G :=
    (MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (measurable_ctmcClock k)).inter
      (measurableSet_tendsto atTop
        (measurable_arrival (measurable_ctmcClock (d := Fintype.card S))))
  have hG_ae : ∀ᵐ ω ∂μ, ω ∈ G := by
    have h1 : ∀ᵐ w ∂P_pois,
        (∀ k, 0 < T_pois k w) ∧ Tendsto (fun n ↦ arrival T_pois n w) atTop atTop :=
      hpos_ae.and hlim_ae
    rw [ae_iff] at h1 ⊢
    let B : Set (ℕ → ℝ) :=
      ((⋂ k : ℕ, {w | (0 : ℝ≥0) < T_pois k w}) ∩
        {w | Tendsto (fun n ↦ arrival T_pois n w) atTop atTop})ᶜ
    have hB_meas : MeasurableSet B :=
      ((MeasurableSet.iInter fun k ↦ measurableSet_lt measurable_const (hT_meas k)).inter
        (measurableSet_tendsto atTop (measurable_arrival hT_meas))).compl
    have hsub : {ω : CtmcSample (Fintype.card S) | ω ∉ G} = Prod.snd ⁻¹' B := by
      ext ⟨y, w⟩
      have harr : ∀ n : ℕ,
          arrival (ctmcClock (d := Fintype.card S)) n (y, w) = arrival T_pois n w :=
        fun n ↦ by
          induction n with
          | zero => simp [arrival_zero]
          | succ n ih => simp [arrival_succ, ih, ctmcClock_def, T_pois]
      simp only [mem_ofPred_eq, mem_preimage, G, B, mem_compl_iff, mem_inter_iff, mem_iInter,
        T_pois, harr]
      rfl
    have h1' : P_pois B = 0 := by
      convert h1 using 2
      ext w
      simp only [B, mem_compl_iff, mem_inter_iff, mem_iInter]
      rfl
    rw [hsub]
    dsimp only [μ, ctmcMeasure]
    rw [Measure.prod_apply_symm
      (μ := markovChainLaw (finInitMeasure ν hν_nn hν_sum) (unifFinKernel q hq hΛ hbound))
      (ν := P_pois) (hB_meas.preimage measurable_snd)]
    have hind : ∀ w : ℕ → ℝ,
        (markovChainLaw (finInitMeasure ν hν_nn hν_sum) (unifFinKernel q hq hΛ hbound))
          ((fun y : ℕ → Fin (Fintype.card S) ↦ (y, w)) ⁻¹' (Prod.snd ⁻¹' B)) =
          B.indicator 1 w := by
      intro w
      by_cases hw : w ∈ B
      · have hpre : ((fun y : ℕ → Fin (Fintype.card S) ↦ (y, w)) ⁻¹' (Prod.snd ⁻¹' B)) =
            Set.univ := by ext y; simp [hw]
        rw [hpre, measure_univ, Set.indicator_of_mem hw, Pi.one_apply]
      · have hpre : ((fun y : ℕ → Fin (Fintype.card S) ↦ (y, w)) ⁻¹' (Prod.snd ⁻¹' B)) =
            ∅ := by ext y; simp [hw]
        rw [hpre, measure_empty, Set.indicator_of_notMem hw]
    simp_rw [hind]
    rw [lintegral_indicator_one hB_meas]
    exact h1'
  have h_ne_S : Nonempty S := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp [Finset.univ_eq_empty] at hν_sum
  let x₀ : S := Classical.arbitrary S
  let u₀ : ValidClockGrid (Fintype.card S) :=
    ⟨⟨fun _ ↦ Fintype.equivFin S x₀, fun n ↦ (n : ℝ≥0)⟩,
      by simp, fun _ _ h ↦ Nat.cast_lt.mpr h, tendsto_natCast_atTop_atTop⟩
  let embed : CtmcSample (Fintype.card S) → ValidClockGrid (Fintype.card S) := fun ω ↦
    if h : ω ∈ G then
      ⟨⟨ω.1, fun n ↦ arrival (ctmcClock (d := Fintype.card S)) n ω⟩,
        arrival_zero _ _,
        strictMono_nat_of_lt_succ fun n ↦ by
          simpa [arrival_succ] using (Set.mem_iInter.mp h.1 n),
        h.2⟩
    else u₀
  have hembed_val : Measurable (fun ω ↦ (embed ω).1) := by
    have heq : (fun ω ↦ (embed ω).1) = fun ω ↦
        if ω ∈ G then (ω.1, fun n ↦ arrival (ctmcClock (d := Fintype.card S)) n ω) else u₀.1 := by
      funext ω
      dsimp only [embed]
      by_cases h : ω ∈ G
      · rw [dite_eq_left h, ite_eq_left h]
      · rw [dite_eq_right h, ite_eq_right h]
    rw [heq]
    exact Measurable.ite hG_meas
      (measurable_fst.prodMk (measurable_pi_iff.mpr fun n ↦
        measurable_arrival (measurable_ctmcClock (d := Fintype.card S)) n))
      measurable_const
  have hcomp_meas : Measurable (gridStepPath (fun a ↦ g ((Fintype.equivFin S).symm a)) ∘ embed) :=
    (continuous_gridStepPath (fun a ↦ g ((Fintype.equivFin S).symm a))).measurable.comp
      (hembed_val.subtype_mk)
  refine hcomp_meas.aemeasurable.congr (hG_ae.mono fun ω hω ↦ ?_)
  apply SkorokhodSpace.ext
  intro s
  have hω_pos : ∀ n : ℕ, 0 < ctmcClock n ω := fun n ↦ Set.mem_iInter.mp hω.1 n
  simp only [Function.comp_apply, gridStepPath, embed, dite_eq_left hω, SkorokhodSpace.coe_mk,
    ctmcSkorokhodPath_apply, ctmcPath_def, ctmcCount_def]
  exact congrArg (fun n ↦ g ((Fintype.equivFin S).symm (ω.1 n)))
    (stepIndexOf_eq_of_mem_Ico
      (strictMono_nat_of_lt_succ fun n ↦ by simpa [arrival_succ] using hω_pos n)
      hω.2
      (arrival_renewalCountNat_le hω.2 s)
      (lt_arrival_renewalCountNat_succ hω.2 s))

private lemma arrival_eq_sum_range {α : Type*} (T : ℕ → α → ℝ≥0) (n : ℕ) (w : α) :
    arrival T n w = ∑ j ∈ Finset.range n, T j w := by
  induction n with
  | zero => simp [arrival_zero]
  | succ n ih => rw [arrival_succ, Finset.sum_range_succ, ih]

/-- Tightness of a single uniformized CTMC law `(ctmcMeasure ...).map (ctmcSkorokhodPath g)` in
`SkorokhodSpace E`, proved via Tychonoff compactness on the uniformized sample space and
Skorokhod $J_1$ continuity of `gridStepPath`. -/
theorem isTightMeasureSet_singleton_ctmcSkorokhodPath {S E : Type*} [Fintype S] [DecidableEq S]
    [PseudoMetricSpace E]
    (ν : S → ℝ) (hν_nn : ∀ x, 0 ≤ ν x) (hν_sum : ∑ x, ν x = 1)
    (q : S → S → ℝ) (hq : ProbabilityTheory.HasNonnegOffDiag q)
    {Λ : ℝ} (hΛ : 0 < Λ) (hbound : ∀ x : S, ∑ y ∈ Finset.univ.erase x, q x y ≤ Λ)
    (g : S → E) :
    IsTightMeasureSet
      {(ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound).map (ctmcSkorokhodPath (S := S) g)} := by
  classical
  let d := Fintype.card S
  let μ := ctmcMeasure ν hν_nn hν_sum q hq hΛ hbound
  let P_pois : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.expMeasure Λ
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure Λ) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hΛ
  have : IsProbabilityMeasure P_pois := by dsimp only [P_pois]; infer_instance
  let T_pois : ℕ → (ℕ → ℝ) → ℝ≥0 := fun k w ↦ Real.toNNReal (w k)
  have hT_meas : ∀ k, Measurable (T_pois k) :=
    fun k ↦ measurable_real_toNNReal.comp (measurable_pi_apply k)
  have hT_indep : iIndepFun T_pois P_pois :=
    iIndepFun_infinitePi (X := fun _ x ↦ Real.toNNReal x) (fun _ ↦ measurable_real_toNNReal)
  have hT_law : ∀ k : ℕ,
      HasLaw (fun w ↦ (T_pois k w : ℝ)) (ProbabilityTheory.expMeasure Λ) P_pois :=
    fun k ↦ by
      have hev : HasLaw (fun w : ℕ → ℝ ↦ w k) (ProbabilityTheory.expMeasure Λ) P_pois :=
        ⟨(measurable_pi_apply k).aemeasurable, Measure.infinitePi_map_eval _ k⟩
      exact hev.congr ((ae_pos_of_hasLaw_expMeasure hev).mono fun w hw ↦
        Real.coe_toNNReal (w k) hw.le)
  have hlim_ae : ∀ᵐ w ∂P_pois, Tendsto (fun n ↦ arrival T_pois n w) atTop atTop :=
    ae_tendsto_arrival_atTop_of_expMeasure (r := ⟨Λ, hΛ.le⟩) hT_indep hT_law
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let η : ℝ≥0∞ := min ε 1
  have hη_pos : 0 < η := lt_min hε zero_lt_one
  have hη_le : η ≤ ε := min_le_left ε 1
  have hη_div_pos (m : ℕ) : 0 < η / (2 : ℝ≥0∞) ^ m :=
    ENNReal.div_pos hη_pos.ne' (ENNReal.pow_ne_top (by norm_num))
  have hab_ex (n : ℕ) :
      ∃ a b : ℝ≥0, 0 < a ∧ a ≤ b ∧
        P_pois {w | T_pois n w ∉ Icc a b} ≤ η / (2 : ℝ≥0∞) ^ (n + 3) := by
    have hlow_zero : P_pois (⋂ m : ℕ, {w | T_pois n w ≤ 1 / ((m : ℝ≥0) + 1)}) = 0 := by
      have hsub : (⋂ m : ℕ, {w | T_pois n w ≤ 1 / ((m : ℝ≥0) + 1)}) ⊆ {w | T_pois n w = 0} := by
        intro w hw
        have hle : ∀ m : ℕ, (T_pois n w : ℝ) ≤ 1 / ((m : ℝ) + 1) := fun m ↦ by
          have := Set.mem_iInter.mp hw m
          exact_mod_cast this
        have ht0 : (T_pois n w : ℝ) ≤ 0 :=
          ge_of_tendsto (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
            (Eventually.of_forall hle)
        exact NNReal.coe_injective (le_antisymm ht0 (NNReal.coe_nonneg _))
      refine measure_mono_null hsub ?_
      have hpos : ∀ᵐ w ∂P_pois, 0 < T_pois n w :=
        (ae_pos_of_hasLaw_expMeasure (hT_law n)).mono fun w hw ↦ NNReal.coe_pos.mp hw
      rw [ae_iff] at hpos
      exact measure_mono_null (fun w hw ↦ by simp [hw]) hpos
    have hlow_tend :
        Tendsto (fun m : ℕ ↦ P_pois {w | T_pois n w ≤ 1 / ((m : ℝ≥0) + 1)}) atTop (𝓝 0) := by
      rw [← hlow_zero]
      exact tendsto_measure_iInter_atTop
        (fun m ↦ (measurableSet_le (hT_meas n) measurable_const).nullMeasurableSet)
        (fun i j hij w hw ↦ hw.trans (one_div_le_one_div_of_le (by positivity) (by gcongr)))
        ⟨0, measure_ne_top P_pois _⟩
    obtain ⟨m₁, hm₁⟩ := (hlow_tend.eventually (Iio_mem_nhds (hη_div_pos (n + 4)))).exists
    have hhi_empty : (⋂ m : ℕ, {w : ℕ → ℝ | (m : ℝ≥0) < T_pois n w}) = ∅ := by
      ext w
      simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact exists_nat_ge (T_pois n w)
    have hhi_tend :
        Tendsto (fun m : ℕ ↦ P_pois {w : ℕ → ℝ | (m : ℝ≥0) < T_pois n w}) atTop (𝓝 0) := by
      rw [← measure_empty (μ := P_pois), ← hhi_empty]
      exact tendsto_measure_iInter_atTop
        (fun m ↦ (measurableSet_lt measurable_const (hT_meas n)).nullMeasurableSet)
        (fun i j hij w hw ↦ lt_of_le_of_lt (Nat.cast_le.mpr hij) hw)
        ⟨0, measure_ne_top P_pois _⟩
    obtain ⟨m₂, hm₂⟩ := (hhi_tend.eventually (Iio_mem_nhds (hη_div_pos (n + 4)))).exists
    let a : ℝ≥0 := 1 / ((m₁ : ℝ≥0) + 1)
    let b : ℝ≥0 := max a (m₂ : ℝ≥0)
    refine ⟨a, b, by positivity, le_max_left _ _, ?_⟩
    have hsub : {w | T_pois n w ∉ Icc a b} ⊆
        {w | T_pois n w ≤ a} ∪ {w | (m₂ : ℝ≥0) < T_pois n w} := by
      intro w hw
      simp only [mem_ofPred_eq, mem_Icc, not_and_or, not_le] at hw
      rcases hw with hlt | hgt
      · exact Or.inl hlt.le
      · exact Or.inr ((le_max_right a (m₂ : ℝ≥0)).trans_lt hgt)
    calc P_pois {w | T_pois n w ∉ Icc a b}
        ≤ P_pois ({w | T_pois n w ≤ a} ∪ {w | (m₂ : ℝ≥0) < T_pois n w}) := measure_mono hsub
      _ ≤ P_pois {w | T_pois n w ≤ a} + P_pois {w | (m₂ : ℝ≥0) < T_pois n w} :=
          measure_union_le _ _
      _ ≤ η / (2 : ℝ≥0∞) ^ (n + 4) + η / (2 : ℝ≥0∞) ^ (n + 4) := add_le_add hm₁.le hm₂.le
      _ = η / (2 : ℝ≥0∞) ^ (n + 3) := by
          rw [← two_mul, show n + 4 = (n + 3) + 1 by omega, pow_succ, ENNReal.div_eq_inv_mul,
            ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (ENNReal.pow_ne_top (by norm_num))),
            ← mul_assoc, ← mul_assoc, mul_comm (2 : ℝ≥0∞), mul_assoc, mul_assoc,
            ← mul_assoc (2 : ℝ≥0∞), ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  choose a b ha_pos hab hP_ab using hab_ex
  have hN_ex (k : ℕ) :
      ∃ N : ℕ, P_pois {w | arrival T_pois N w < (k : ℝ≥0)} ≤ η / (2 : ℝ≥0∞) ^ (k + 3) := by
    have hinter_zero : P_pois (⋂ m : ℕ, {w | arrival T_pois m w < (k : ℝ≥0)}) = 0 := by
      have hsub : (⋂ m : ℕ, {w | arrival T_pois m w < (k : ℝ≥0)}) ⊆
          {w | ¬ Tendsto (fun m ↦ arrival T_pois m w) atTop atTop} := by
        intro w hw hlim
        obtain ⟨m, hm⟩ := (tendsto_atTop.mp hlim (k : ℝ≥0)).exists
        exact not_lt_of_ge hm (Set.mem_iInter.mp hw m)
      rw [ae_iff] at hlim_ae
      exact measure_mono_null hsub hlim_ae
    have htend :
        Tendsto (fun m : ℕ ↦ P_pois {w | arrival T_pois m w < (k : ℝ≥0)}) atTop (𝓝 0) := by
      rw [← hinter_zero]
      exact tendsto_measure_iInter_atTop
        (fun m ↦
          (measurableSet_lt (measurable_arrival hT_meas m) measurable_const).nullMeasurableSet)
        (fun i j hij w hw ↦ lt_of_le_of_lt (by
          rw [arrival_eq_sum_range, arrival_eq_sum_range]
          exact Finset.sum_le_sum_of_subset (f := fun r ↦ T_pois r w) (Finset.range_mono hij)) hw)
        ⟨0, measure_ne_top P_pois _⟩
    obtain ⟨N, hN⟩ := (htend.eventually (Iio_mem_nhds (hη_div_pos (k + 3)))).exists
    exact ⟨N, hN.le⟩
  choose N hP_N using hN_ex
  let C_clock : Set (ℕ → ℝ≥0) :=
    (Set.univ.pi fun n ↦ Icc (a n) (b n)) ∩
      ⋂ k : ℕ, {u : ℕ → ℝ≥0 | (k : ℝ≥0) ≤ ∑ j ∈ Finset.range (N k), u j}
  have hC_clock : IsCompact C_clock := by
    refine (isCompact_univ_pi fun n ↦ isCompact_Icc).inter_right ?_
    exact isClosed_iInter fun k ↦ isClosed_le continuous_const
      (continuous_finsetSum _ fun j _ ↦ continuous_apply j)
  let C_prod : Set ((ℕ → Fin d) × (ℕ → ℝ≥0)) := (Set.univ : Set (ℕ → Fin d)) ×ˢ C_clock
  have hC_prod : IsCompact C_prod := isCompact_univ.prod hC_clock
  let toGrid : (ℕ → Fin d) × (ℕ → ℝ≥0) → (ℕ → Fin d) × (ℕ → ℝ≥0) :=
    fun p ↦ (p.1, fun n ↦ ∑ j ∈ Finset.range n, p.2 j)
  have htoGrid_cont : Continuous toGrid :=
    continuous_fst.prodMk (continuous_pi fun n ↦
      continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_snd)
  have htoGrid_mem : ∀ p ∈ C_prod, toGrid p ∈ ValidClockGrid d := by
    rintro ⟨y, u⟩ ⟨_, hu_pi, hu_arr⟩
    refine ⟨by simp [toGrid], strictMono_nat_of_lt_succ fun n ↦ ?_, tendsto_atTop_atTop.mpr ?_⟩
    · dsimp only [toGrid]
      rw [Finset.sum_range_succ]
      exact lt_add_of_pos_right _ ((ha_pos n).trans_le (hu_pi n trivial).1)
    · intro x
      obtain ⟨k, hk⟩ := exists_nat_ge x
      refine ⟨N k, fun n hn ↦ ?_⟩
      dsimp only [toGrid]
      have hk_le : (k : ℝ≥0) ≤ ∑ j ∈ Finset.range (N k), u j := Set.mem_iInter.mp hu_arr k
      exact hk.trans (hk_le.trans (Finset.sum_le_sum_of_subset (Finset.range_mono hn)))
  let Φ : C_prod → ValidClockGrid d := fun p ↦ ⟨toGrid p.1, htoGrid_mem p.1 p.2⟩
  have hΦ_cont : Continuous Φ := (htoGrid_cont.comp continuous_subtype_val).subtype_mk _
  have : CompactSpace C_prod := isCompact_iff_compactSpace.mp hC_prod
  let K : Set (SkorokhodSpace E) :=
    Set.range (gridStepPath (fun a ↦ g ((Fintype.equivFin S).symm a)) ∘ Φ)
  have hK : IsCompact K := isCompact_range ((continuous_gridStepPath _).comp hΦ_cont)
  refine ⟨closure K, hK.closure, ?_⟩
  rintro _ rfl
  rw [Measure.map_apply_of_aemeasurable
    (aemeasurable_ctmcSkorokhodPath ν hν_nn hν_sum q hq hΛ hbound g)
    isClosed_closure.measurableSet.compl]
  let B_bad : Set (ℕ → ℝ) :=
    (⋃ n : ℕ, {w | T_pois n w ∉ Icc (a n) (b n)}) ∪
      (⋃ k : ℕ, {w | arrival T_pois (N k) w < (k : ℝ≥0)})
  have hB_meas : MeasurableSet B_bad :=
    (MeasurableSet.iUnion fun n ↦ (hT_meas n measurableSet_Icc).compl).union
      (MeasurableSet.iUnion fun k ↦
        measurableSet_lt (measurable_arrival hT_meas (N k)) measurable_const)
  have hsub : ctmcSkorokhodPath (S := S) g ⁻¹' (closure K)ᶜ ⊆ Prod.snd ⁻¹' B_bad := by
    rintro ⟨y, w⟩ hnot
    by_contra hw_good
    apply hnot
    apply subset_closure
    have hu_pi : (fun n ↦ T_pois n w) ∈ Set.univ.pi fun n ↦ Icc (a n) (b n) := by
      intro n _
      by_contra hmem
      exact hw_good (Or.inl (Set.mem_iUnion.mpr ⟨n, hmem⟩))
    have hu_arr : (fun n ↦ T_pois n w) ∈
        ⋂ k : ℕ, {u : ℕ → ℝ≥0 | (k : ℝ≥0) ≤ ∑ j ∈ Finset.range (N k), u j} := by
      refine Set.mem_iInter.mpr fun k ↦ ?_
      by_contra hlt
      have hlt' : ∑ j ∈ Finset.range (N k), T_pois j w < (k : ℝ≥0) := not_le.mp hlt
      rw [← arrival_eq_sum_range T_pois (N k) w] at hlt'
      exact hw_good (Or.inr (Set.mem_iUnion.mpr ⟨k, hlt'⟩))
    refine ⟨⟨(y, fun n ↦ T_pois n w), ⟨trivial, hu_pi, hu_arr⟩⟩, ?_⟩
    apply SkorokhodSpace.ext
    intro s
    have harr_eq : (fun n ↦ ∑ j ∈ Finset.range n, T_pois j w) =
        fun n ↦ arrival (ctmcClock (d := d)) n (y, w) := by
      ext n
      rw [← arrival_eq_sum_range T_pois n w]
      induction n with
      | zero => simp [arrival_zero]
      | succ n ih => simp [arrival_succ, ih, ctmcClock_def, T_pois]
    have hgrid := htoGrid_mem (y, fun n ↦ T_pois n w) ⟨trivial, hu_pi, hu_arr⟩
    have hlim : Tendsto (fun n ↦ arrival (ctmcClock (d := d)) n (y, w)) atTop atTop :=
      harr_eq ▸ hgrid.2.2
    simp only [Function.comp_apply, gridStepPath, Φ, toGrid, SkorokhodSpace.coe_mk,
      ctmcSkorokhodPath_apply, ctmcPath_def, ctmcCount_def]
    refine congrArg (fun n ↦ g ((Fintype.equivFin S).symm (y n))) ?_
    exact stepIndexOf_eq_of_mem_Ico hgrid.2.1 hgrid.2.2
      (by dsimp only [toGrid]; rw [congrFun harr_eq]; exact arrival_renewalCountNat_le hlim s)
      (by dsimp only [toGrid]; rw [congrFun harr_eq]; exact lt_arrival_renewalCountNat_succ hlim s)
  have hprod_snd : μ (Prod.snd ⁻¹' B_bad) = P_pois B_bad := by
    have hpre : (Prod.snd ⁻¹' B_bad : Set (CtmcSample d)) = Set.univ ×ˢ B_bad := by
      ext ⟨y, w⟩; simp
    dsimp only [μ, ctmcMeasure]
    rw [hpre, Measure.prod_prod, measure_univ, one_mul]
  have htsum_geom : ∑' n : ℕ, η / (2 : ℝ≥0∞) ^ (n + 3) = η * (1 / 4 : ℝ≥0∞) := by
    have hterm (n : ℕ) : η / (2 : ℝ≥0∞) ^ (n + 3) = (η * (2⁻¹ : ℝ≥0∞) ^ 3) * (2⁻¹ : ℝ≥0∞) ^ n := by
      rw [ENNReal.div_eq_inv_mul, pow_add, ENNReal.mul_inv (Or.inl (by positivity))
        (Or.inl (ENNReal.pow_ne_top (by norm_num))), ENNReal.inv_pow, ENNReal.inv_pow]
      ring
    simp_rw [hterm]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    have hgeo : (1 - (2⁻¹ : ℝ≥0∞))⁻¹ = 2 := by
      rw [inv_eq_iff_eq_inv]
      refine ENNReal.sub_eq_of_eq_add (by norm_num) ?_
      rw [← two_mul, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
    rw [hgeo, mul_assoc]
    congr 1
    rw [pow_succ, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one,
      sq, one_div, ← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    norm_num
  calc μ (ctmcSkorokhodPath (S := S) g ⁻¹' (closure K)ᶜ)
      ≤ μ (Prod.snd ⁻¹' B_bad) := measure_mono hsub
    _ = P_pois B_bad := hprod_snd
    _ ≤ P_pois (⋃ n : ℕ, {w | T_pois n w ∉ Icc (a n) (b n)}) +
          P_pois (⋃ k : ℕ, {w | arrival T_pois (N k) w < (k : ℝ≥0)}) :=
        measure_union_le _ _
    _ ≤ (∑' n : ℕ, P_pois {w | T_pois n w ∉ Icc (a n) (b n)}) +
          (∑' k : ℕ, P_pois {w | arrival T_pois (N k) w < (k : ℝ≥0)}) :=
        add_le_add (measure_iUnion_le _) (measure_iUnion_le _)
    _ ≤ (∑' n : ℕ, η / (2 : ℝ≥0∞) ^ (n + 3)) + (∑' k : ℕ, η / (2 : ℝ≥0∞) ^ (k + 3)) :=
        add_le_add (tsum_le_tsum hP_ab) (tsum_le_tsum hP_N)
    _ = η * (1 / 4 : ℝ≥0∞) + η * (1 / 4 : ℝ≥0∞) := by rw [htsum_geom]
    _ ≤ η := by
        rw [← mul_add]
        have hhalf : (1 / 4 : ℝ≥0∞) + 1 / 4 ≤ 1 := by
          calc (1 / 4 : ℝ≥0∞) + 1 / 4
              = 2 * (1 / 4 : ℝ≥0∞) := (two_mul _).symm
            _ ≤ 4 * (1 / 4 : ℝ≥0∞) := by gcongr; norm_num
            _ = 1 := by rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
        calc η * ((1 / 4 : ℝ≥0∞) + 1 / 4)
            ≤ η * 1 := by gcongr
          _ = η := mul_one η
    _ ≤ ε := hη_le

end SkorokhodRegularity

end Papers.arxiv_2503_22784
