module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thanh Nguyen, Haoyu Song, Young-San Lin, "A
   few good choices", arXiv:2506.22133 (v2), https://arxiv.org/abs/2506.22133. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.DependentRounding
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2506_22133.Defs
public import Papers.arxiv_2506_22133.LindahlExistence
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Algebra.Field.GeomSum

/-!
# Scaled Lindahl Committee Rounding and Iterative Construction

This module formalizes randomized Lindahl committees, dependent-rounding Chernoff bounds,
$t$-covering aggregate-price inequalities, the one-shot repeated-sampling committee bound, and the
iterative SLEO rounding algorithm for $(t, \alpha)$-undominated sets, entirely under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2506.22133».isProbabilityMeasure_uniform_income`,
  `ae_mem_Icc_uniform_income`, `continuous_cdf_uniform_income`, `integral_id_uniform_income`,
  `integral_id_uniform_income_lt_one`: probability, support, continuous CDF, and expectation
  properties of the uniform income distribution $\mathbf{U}[1 - \varepsilon, 1]$.
- `Papers.«arxiv-2506.22133».IsRandomizedLindahlCommittee`,
  `exists_randomizedLindahlCommittee`: randomized $(B, s, \varepsilon)$-Lindahl committees via
  $s$-SLEO and dependent rounding (`def:rand-com`).
- `Papers.«arxiv-2506.22133».rounding_probability_bound`: negative-correlation Chernoff tail bound
  $\omega(\gamma, t)$ for the support intersection size (`claim:rounding-probability`).
- `Papers.«arxiv-2506.22133».exists_good_committee_of_sleo`: existence of a committee of size in
  $[t, \lceil B \rceil]$ containing all saturated candidates and leaving at most
  $\omega(\gamma, t) |V|$ voters not $t$-covered (`claim:deviating_people`).
- `Papers.«arxiv-2506.22133».sleo_aggregate_price_le`, `sleo_tCovered_deviating_le`: aggregate
  price bound and $t$-covered deviation bound for outside candidates (`claim:t-cover`).
- `Papers.«arxiv-2506.22133».exists_tAlpha_undominated_of_repeated_sampling`,
  `exists_tAlpha_undominated_card_eq_of_repeated_sampling`: one-shot
  $(t, \alpha / (1 - \varepsilon))$-undominated committee existence (`thm:repeated-sampling`).
- `Papers.«arxiv-2506.22133».initialBudget`, `stepBudget`, `iterativeSteps`,
  `IterativeRoundingTrace`, `exists_iterativeRoundingTrace`, `iterative_geometric_bound`,
  `algorithm_correctness_general`, `algorithm_correctness`,
  `exists_tAlpha_undominated_of_iterative`: the iterative SLEO rounding procedure, its geometric
  decay invariant, and its correctness and size bounds (`alg:iterative`, `lemma:geometric`,
  `clm:algorithm-correctness`).

## Source correspondence and formalization repairs

- `generalized.tex:122-397` (`def:rand-com`, `claim:rounding-probability`,
  `claim:deviating_people`, `claim:t-cover`, `thm:repeated-sampling`, `alg:iterative`,
  `lemma:geometric`, `clm:algorithm-correctness`) and `appendix.tex:341-381`
  (`app:pf-clm:algorithm-correctness`).
- As recorded in `Defs.lean`, `IsTCovered` uses the repaired weak preference relation
  $c \succeq_v a_v$ so that `claim:deviating_people` and `claim:t-cover` hold jointly.
- In `clm:algorithm-correctness`, the geometric budget decay requires $\tau > 1$ (since $\tau = 1$
  causes division by zero and non-termination), and keeping the finite geometric tail
  $B_{L-1}/(\tau - 1) \ge \gamma t / (\tau - 1)$ yields the sharp universal bound with additive
  term $1 - \gamma t / (\tau - 1)$ (`algorithm_correctness_general`), which reduces to the exact
  stated bound whenever $1 < \tau \le 1 + \gamma t$ (`algorithm_correctness`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22133

open MeasureTheory ProbabilityTheory Set

/-! ### Uniform income distribution $\mathbf{U}[1 - \varepsilon, 1]$ -/

section UniformIncome

/-- For $0 < \varepsilon$, the uniform distribution $\mathbf{U}[1 - \varepsilon, 1]$ is a
probability measure. -/
theorem isProbabilityMeasure_uniform_income {ε : ℝ} (hε0 : 0 < ε) :
    IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 - ε) 1) :=
  TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith)

/-- For $\varepsilon \le 1$, the uniform distribution $\mathbf{U}[1 - \varepsilon, 1]$ is
almost everywhere supported in $[0, 1]$. -/
theorem ae_mem_Icc_uniform_income {ε : ℝ} (hε1 : ε ≤ 1) :
    ∀ᵐ b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1), b ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 - ε) (b := 1)] with b hb
  exact ⟨by linarith [hb.1], hb.2⟩

/-- For $0 < \varepsilon$, the CDF of $\mathbf{U}[1 - \varepsilon, 1]$ is continuous. -/
theorem continuous_cdf_uniform_income {ε : ℝ} (hε0 : 0 < ε) :
    Continuous (ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (1 - ε) 1)) := by
  have heq : ProbabilityTheory.cdf (TauCeti.Probability.uniformMeasure (1 - ε) 1) =
      fun x : ℝ ↦ min 1 (max 0 ((x - (1 - ε)) / ε)) := by
    funext x
    rw [TauCeti.Probability.cdf_uniformMeasure (by linarith : (1 - ε : ℝ) < 1)]
    have hden : (1 : ℝ) - (1 - ε) = ε := by ring
    rw [hden]
    split_ifs with h1 h2
    · have hle : (x - (1 - ε)) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hε0.le
      rw [max_eq_left hle, min_eq_right zero_le_one]
    · have hge : 1 ≤ (x - (1 - ε)) / ε := (one_le_div hε0).mpr (by linarith)
      rw [max_eq_right (zero_le_one.trans hge), min_eq_left hge]
    · push Not at h1 h2
      have hpos : 0 ≤ (x - (1 - ε)) / ε := div_nonneg (by linarith) hε0.le
      have hle1 : (x - (1 - ε)) / ε ≤ 1 := (div_le_one hε0).mpr (by linarith)
      rw [max_eq_right hpos, min_eq_right hle1]
  rw [heq]
  exact continuous_const.min
    (continuous_const.max ((continuous_id.sub continuous_const).div_const ε))

/-- For $0 < \varepsilon$, the expected value of $\mathbf{U}[1 - \varepsilon, 1]$ equals
$1 - \varepsilon / 2$. -/
theorem integral_id_uniform_income {ε : ℝ} (hε0 : 0 < ε) :
    ∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1) = 1 - ε / 2 := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (by linarith : (1 - ε : ℝ) < 1)]
  ring

/-- For $0 < \varepsilon$, the expected value of $\mathbf{U}[1 - \varepsilon, 1]$ is strictly
less than $1$. -/
theorem integral_id_uniform_income_lt_one {ε : ℝ} (hε0 : 0 < ε) :
    ∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1) < 1 := by
  rw [integral_id_uniform_income hε0]
  linarith

end UniformIncome

/-! ### Randomized Lindahl committees and Chernoff rounding bound -/

section RandomizedCommittee

variable {V A : Type*}

/-- A randomized $(B, s, \varepsilon)$-Lindahl committee consists of an $s$-SLEO
$(\mathbf{x}, \mathbf{y}, \mathbf{p})$ with budget $B$ and uniform income distribution
$\mathbf{U}[1 - \varepsilon, 1]$ together with a dependent rounding `P` of $\mathbf{y}$
(`def:rand-com`). -/
def IsRandomizedLindahlCommittee [Fintype V] [Fintype A] (pref : V → LinearOrder A)
    (B s ε : ℝ) (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ)
    (P : PMF (Finset A)) : Prop :=
  IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - ε) 1) B s x y p ∧
    ProbabilityTheory.IsDependentRounding y P

lemma isRandomizedLindahlCommittee_def [Fintype V] [Fintype A] (pref : V → LinearOrder A)
    (B s ε : ℝ) (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ)
    (P : PMF (Finset A)) :
    IsRandomizedLindahlCommittee pref B s ε x y p P =
      (IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - ε) 1) B s x y p ∧
        ProbabilityTheory.IsDependentRounding y P) :=
  rfl

@[simp, grind =]
lemma isRandomizedLindahlCommittee_iff [Fintype V] [Fintype A] {pref : V → LinearOrder A}
    {B s ε : ℝ} {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    {P : PMF (Finset A)} :
    IsRandomizedLindahlCommittee pref B s ε x y p P ↔
      IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - ε) 1) B s x y p ∧
        ProbabilityTheory.IsDependentRounding y P :=
  Iff.rfl

/-- Existence of a randomized $(B, s, \varepsilon)$-Lindahl committee for $0 < B \le |A|$,
$s > 0$, and $0 < \varepsilon < 1$. -/
theorem exists_randomizedLindahlCommittee [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {B s ε : ℝ}
    (hB0 : 0 < B) (hBA : B ≤ Fintype.card A) (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ x y p P, IsRandomizedLindahlCommittee pref B s ε x y p P := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 - ε) 1) :=
    isProbabilityMeasure_uniform_income hε0
  obtain ⟨x, y, p, hsleo⟩ := exists_scaled_leo pref (ae_mem_Icc_uniform_income hε1.le)
    (continuous_cdf_uniform_income hε0) hB0 hBA hs
  have hy : ∀ a : A, y a ∈ Set.Icc (0 : ℝ) 1 := by
    rw [isScaledLEO_def] at hsleo
    exact hsleo.2.2.2.1
  obtain ⟨P, hdep⟩ := ProbabilityTheory.exists_dependentRounding hy
  exact ⟨x, y, p, P, hsleo, hdep⟩

private lemma sum_coe_eq_sum_withBot_sub_bot [Fintype A] (f : WithBot A → ℝ) :
    ∑ a : A, f (a : WithBot A) = (∑ z : WithBot A, f z) - f ⊥ := by
  classical
  have huniv : (Finset.univ : Finset (WithBot A)) =
      insert ⊥ (Finset.univ.image ((↑) : A → WithBot A)) := by
    ext z
    cases z with
    | bot => simp
    | coe a => simp
  rw [huniv, Finset.sum_insert (by simp),
    Finset.sum_image (fun a₁ _ a₂ _ h ↦ WithBot.coe_injective h)]
  ring

/-- Negative-correlation Chernoff bound for a randomized $(B, \gamma t, \varepsilon)$-Lindahl
committee (`claim:rounding-probability`): if $x_{v,\emptyset} = 0$, the probability that the
rounded committee meets voter `v`'s demand support in fewer than $t$ candidates is at most
$\omega(\gamma, t)$. -/
theorem rounding_probability_bound [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {t : ℕ} {γ B ε : ℝ}
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ} {P : PMF (Finset A)}
    (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hrc : IsRandomizedLindahlCommittee pref B (γ * (t : ℝ)) ε x y p P)
    {v : V} (hx_bot : x v ⊥ = 0) :
    ProbabilityTheory.finsetPMFProb P
      {C | Set.ncard {a : A | a ∈ C ∧ 0 < x v (a : WithBot A)} < t} ≤ omega γ t := by
  classical
  rcases isRandomizedLindahlCommittee_iff.mp hrc with ⟨hsleo, hdep⟩
  rw [isScaledLEO_def] at hsleo
  rcases hsleo with ⟨_, hp_bot, hx_Icc, _, hx_eq, hmc, _⟩
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 - ε) 1) :=
    isProbabilityMeasure_uniform_income hε0
  set S : Finset A := Finset.univ.filter fun a : A ↦ 0 < x v (a : WithBot A)
  have hsum_all : ∑ z : WithBot A, x v z = 1 := by
    simp_rw [hx_eq v]
    exact sum_randomDemandProb_eq_one pref (ae_mem_Icc_uniform_income hε1.le) (hp_bot v)
  have hsum_A : ∑ a : A, x v (a : WithBot A) = 1 := by
    rw [sum_coe_eq_sum_withBot_sub_bot, hsum_all, hx_bot, sub_zero]
  have hsum_S : ∑ a ∈ S, x v (a : WithBot A) = 1 := by
    rw [← hsum_A]
    refine Finset.sum_subset (Finset.subset_univ S) fun a _ haS ↦ ?_
    have hnot : ¬ 0 < x v (a : WithBot A) := fun hpos ↦
      haS (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩)
    exact le_antisymm (not_lt.mp hnot) (hx_Icc v (a : WithBot A)).1
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  set μ : ℝ := γ * (t : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hμ_le : μ ≤ ∑ a ∈ S, y a := by
    calc
      μ = μ * ∑ a ∈ S, x v (a : WithBot A) := by rw [hsum_S, mul_one]
      _ = ∑ a ∈ S, μ * x v (a : WithBot A) := Finset.mul_sum S _ μ
      _ ≤ ∑ a ∈ S, y a := Finset.sum_le_sum fun a _ ↦ (hmc v a).1
  set δ : ℝ := (μ - ((t : ℝ) - 1)) / μ
  have h1δ : 1 - δ = ((t : ℝ) - 1) / μ := by
    simp only [δ]
    field_simp [hμ_pos.ne']
    ring
  have hδ0 : 0 ≤ δ := div_nonneg (by nlinarith) hμ_pos.le
  have hδ1 : δ < 1 := by
    have hpos : 0 < 1 - δ := by
      rw [h1δ]
      exact div_pos (by linarith) hμ_pos
    linarith
  have h1δ_mul : (1 - δ) * μ = (t : ℝ) - 1 := by
    rw [h1δ, div_mul_cancel₀ _ hμ_pos.ne']
  have hevent : {C : Finset A | Set.ncard {a : A | a ∈ C ∧ 0 < x v (a : WithBot A)} < t} =
      {C : Finset A | (((C : Set A) ∩ (S : Set A)).ncard : ℝ) ≤ (1 - δ) * μ} := by
    ext C
    have hset : {a : A | a ∈ C ∧ 0 < x v (a : WithBot A)} = (C : Set A) ∩ (S : Set A) := by
      ext a
      simp [S]
    simp only [Set.mem_ofPred_eq, hset, h1δ_mul]
    constructor
    · intro hlt
      have hsucc : ((C : Set A) ∩ (S : Set A)).ncard + 1 ≤ t := hlt
      have hcast : (((((C : Set A) ∩ (S : Set A)).ncard + 1 : ℕ) : ℝ)) ≤ (t : ℝ) :=
        Nat.cast_le.mpr hsucc
      push_cast at hcast
      linarith
    · intro hle
      have hcast : (((((C : Set A) ∩ (S : Set A)).ncard + 1 : ℕ) : ℝ)) ≤ (t : ℝ) := by
        push_cast
        linarith
      exact Nat.cast_le.mp hcast
  have hrhs : (Real.exp (-δ) / (1 - δ) ^ (1 - δ)) ^ μ = omega γ t := by
    rw [omega_def, h1δ]
    have hδ_eq : δ = (γ * (t : ℝ) - (t : ℝ) + 1) / (γ * (t : ℝ)) := by
      simp only [δ, μ]
      ring
    rw [hδ_eq]
  rw [hevent, ← hrhs]
  exact hdep.prob_ncard_inter_le_chernoff S hμ_le hδ0 hδ1

private lemma prefersExtLe_boundary_of_pos_randomDemandProb [Fintype A]
    {pref : V → LinearOrder A} {ε : ℝ} {v : V} {pv : WithBot A → ℝ}
    (hbot : pv ⊥ = 0) (hε1 : ε < 1) {z : WithBot A}
    (hz : 0 < randomDemandProb pref (TauCeti.Probability.uniformMeasure (1 - ε) 1) v pv z) :
    prefersExtLe pref v z (boundaryCandidate pref v pv ε) := by
  by_contra hnot
  have hsub : {b : ℝ | voterDemand pref v pv b = z} ⊆ (Set.Ioc (1 - ε) 1)ᶜ := by
    intro b hb hmem
    have hprice : pv (boundaryCandidate pref v pv ε) ≤ b :=
      (boundaryCandidate_price_le hbot hε1.le).trans hmem.1.le
    have hpref : prefersExtLe pref v (voterDemand pref v pv b)
        (boundaryCandidate pref v pv ε) :=
      prefersExtLe_voterDemand hprice
    rw [hb] at hpref
    exact hnot hpref
  have hzero_compl :
      TauCeti.Probability.uniformMeasure (1 - ε) 1 (Set.Ioc (1 - ε) 1)ᶜ = 0 :=
    ae_iff.mp (TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 1 - ε) (b := 1))
  have hzero :
      TauCeti.Probability.uniformMeasure (1 - ε) 1 {b : ℝ | voterDemand pref v pv b = z} = 0 :=
    measure_mono_null hsub hzero_compl
  rw [randomDemandProb_def, measureReal_def, hzero, ENNReal.toReal_zero] at hz
  exact lt_irrefl 0 hz

/-- Existence of a good rounded committee from a $\gamma t$-SLEO (`claim:deviating_people`, under
the repaired weak $t$-covering relation `IsTCovered`): there exists a committee $C$ of size in
$[t, \lceil B \rceil]$ containing all saturated candidates ($y_a = 1$) and failing to $t$-cover
at most $\omega(\gamma, t) |V|$ voters. -/
theorem exists_good_committee_of_sleo [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {t : ℕ} {γ B ε : ℝ}
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hB : γ * (t : ℝ) ≤ B) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsleo : IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - ε) 1)
      B (γ * (t : ℝ)) x y p) :
    ∃ C : Finset A, t ≤ C.card ∧ C.card ≤ Nat.ceil B ∧
      (Set.ncard {v : V | ¬ IsTCovered pref p ε t C v} : ℝ) ≤ omega γ t * (Fintype.card V : ℝ) ∧
      ∀ a : A, y a = 1 → a ∈ C := by
  classical
  have hsleo' := hsleo
  rw [isScaledLEO_def] at hsleo'
  rcases hsleo' with ⟨_, hp_bot, _, hy_Icc, hx_eq, _, hy_opt⟩
  have hy_sum : ∑ a : A, y a = B := (mem_scaledProducerFeasible_iff.mp
    (mem_scaledProducerOptimal_iff.mp hy_opt).1).2
  obtain ⟨P, hdep⟩ := ProbabilityTheory.exists_dependentRounding hy_Icc
  have hrc : IsRandomizedLindahlCommittee pref B (γ * (t : ℝ)) ε x y p P := ⟨hsleo, hdep⟩
  have htR : (t : ℝ) ≤ B := by
    have : (t : ℝ) ≤ γ * (t : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) t]
    linarith
  have hsupp_card : ∀ C ∈ P.support, t ≤ C.card ∧ C.card ≤ Nat.ceil B := by
    intro C hC
    rcases hdep.card_mem_floor_ceil hC with hfl | hce
    · rw [hy_sum] at hfl
      rw [hfl]
      exact ⟨Nat.le_floor htR, Nat.floor_le_ceil B⟩
    · rw [hy_sum] at hce
      rw [hce]
      exact ⟨(Nat.le_floor htR).trans (Nat.floor_le_ceil B), le_rfl⟩
  have hprob_v : ∀ v : V,
      ProbabilityTheory.finsetPMFProb P {C | ¬ IsTCovered pref p ε t C v} ≤ omega γ t := by
    intro v
    by_cases hbot_bnd : boundaryCandidate pref v (p v) ε = ⊥
    · have hdisj : Disjoint P.support {C | ¬ IsTCovered pref p ε t C v} := by
        refine Set.disjoint_left.mpr fun C hC hnot ↦ hnot ?_
        rw [isTCovered_iff, hbot_bnd]
        have hset : {c : A | c ∈ C ∧ prefersExtLe pref v (c : WithBot A) ⊥} = (C : Set A) := by
          ext c
          simp [prefersExtLe_bot]
        rw [hset, Set.ncard_coe_finset]
        exact (hsupp_card C hC).1
      rw [(ProbabilityTheory.finsetPMFProb_eq_zero_iff P _).mpr hdisj]
      exact (omega_pos hγ ht).le
    · have hx_bot : x v ⊥ = 0 := by
        rw [hx_eq v ⊥]
        refine le_antisymm ?_ (randomDemandProb_nonneg _ _ _ _ _)
        by_contra hlt
        have hpos : 0 < randomDemandProb pref (TauCeti.Probability.uniformMeasure (1 - ε) 1)
            v (p v) ⊥ := not_le.mp hlt
        have hle := prefersExtLe_boundary_of_pos_randomDemandProb (hp_bot v) hε1 hpos
        obtain ⟨a₀, ha₀⟩ := WithBot.ne_bot_iff_exists.mp hbot_bnd
        rw [← ha₀] at hle
        exact (not_prefersExtLe_iff.mpr (prefersExt_coe_bot a₀)) hle
      have hsub : {C : Finset A | ¬ IsTCovered pref p ε t C v} ⊆
          {C : Finset A | Set.ncard {a : A | a ∈ C ∧ 0 < x v (a : WithBot A)} < t} := by
        intro C hnot
        rw [Set.mem_ofPred_eq, isTCovered_iff, not_le] at hnot
        have hsubA : {a : A | a ∈ C ∧ 0 < x v (a : WithBot A)} ⊆
            {a : A | a ∈ C ∧ prefersExtLe pref v (a : WithBot A)
              (boundaryCandidate pref v (p v) ε)} := by
          intro a ⟨haC, hpos⟩
          rw [hx_eq v (a : WithBot A)] at hpos
          exact ⟨haC, prefersExtLe_boundary_of_pos_randomDemandProb (hp_bot v) hε1 hpos⟩
        have hfin : {a : A | a ∈ C ∧ prefersExtLe pref v (a : WithBot A)
            (boundaryCandidate pref v (p v) ε)}.Finite :=
          C.finite_toSet.subset fun _ h ↦ h.1
        exact lt_of_le_of_lt (Set.ncard_le_ncard hsubA hfin) hnot
      exact (ProbabilityTheory.finsetPMFProb_mono P hsub).trans
        (rounding_probability_bound ht hγ hε0 hε1 hrc hx_bot)
  have hcount : ∀ C : Finset A,
      (Set.ncard {v : V | ¬ IsTCovered pref p ε t C v} : ℝ) =
        ∑ v : V, ({D : Finset A | ¬ IsTCovered pref p ε t D v}).indicator
          (1 : Finset A → ℝ) C := by
    intro C
    have hset : {v : V | ¬ IsTCovered pref p ε t C v} =
        ↑(Finset.univ.filter fun v : V ↦ ¬ IsTCovered pref p ε t C v) := by
      ext v
      simp
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : IsTCovered pref p ε t C v
    · have hnot : C ∉ {D : Finset A | ¬ IsTCovered pref p ε t D v} := by simpa using hv
      rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.mpr fun h ↦ (h hv).elim, Nat.cast_zero]
    · have hmem : C ∈ {D : Finset A | ¬ IsTCovered pref p ε t D v} := hv
      rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun h ↦ (h hv).elim, Pi.one_apply,
        Nat.cast_one]
  have hexpect : ProbabilityTheory.finsetPMFExpect P
      (fun C ↦ (Set.ncard {v : V | ¬ IsTCovered pref p ε t C v} : ℝ)) ≤
      omega γ t * (Fintype.card V : ℝ) := by
    simp_rw [hcount]
    rw [ProbabilityTheory.finsetPMFExpect_sum]
    calc
      ∑ v : V, ProbabilityTheory.finsetPMFExpect P
          (({D : Finset A | ¬ IsTCovered pref p ε t D v}).indicator (1 : Finset A → ℝ))
          = ∑ v : V, ProbabilityTheory.finsetPMFProb P
              {D : Finset A | ¬ IsTCovered pref p ε t D v} :=
            Finset.sum_congr rfl fun v _ ↦
              (ProbabilityTheory.finsetPMFProb_eq_expect_indicator P _).symm
      _ ≤ ∑ _v : V, omega γ t := Finset.sum_le_sum fun v _ ↦ hprob_v v
      _ = omega γ t * (Fintype.card V : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  obtain ⟨C, hC_supp, hC_le⟩ := ProbabilityTheory.exists_support_le_finsetPMFExpect P
    (fun C ↦ (Set.ncard {v : V | ¬ IsTCovered pref p ε t C v} : ℝ))
  exact ⟨C, (hsupp_card C hC_supp).1, (hsupp_card C hC_supp).2, hC_le.trans hexpect,
    fun a ha ↦ hdep.mem_support_of_eq_one ha hC_supp⟩

end RandomizedCommittee

/-! ### Aggregate price bound, $t$-covering bound, and repeated-sampling theorem -/

section CoveringAndRepeatedSampling

variable {V A : Type*}

/-- Aggregate-price upper bound for an outside candidate (`claim:t-cover`, part (i)): in any
$s$-SLEO with uniform income $\mathbf{U}[1 - \varepsilon, 1]$ and budget $B > 0$, every candidate
$c \notin C$ (where $C$ contains all saturated candidates $y_a = 1$) has aggregate price at most
$(s |V| / B) \cdot \mathbb{E}[\mathbf{U}[1 - \varepsilon, 1]]$. -/
theorem sleo_aggregate_price_le [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {B s ε : ℝ}
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (hB : 0 < B) (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsleo : IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - ε) 1) B s x y p)
    {C : Finset A} (hC : ∀ a : A, y a = 1 → a ∈ C) {c : A} (hc : c ∉ C) :
    ∑ v : V, p v (c : WithBot A) ≤
      s * (Fintype.card V : ℝ) / B *
        (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) := by
  classical
  rw [isScaledLEO_def] at hsleo
  rcases hsleo with ⟨_, hp_bot, _, hy_Icc, hx_eq, hmc, hy_opt⟩
  rcases mem_scaledProducerOptimal_iff.mp hy_opt with ⟨hy_feas, hy_max⟩
  have hy_sum : ∑ a : A, y a = B := (mem_scaledProducerFeasible_iff.mp hy_feas).2
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 - ε) 1) :=
    isProbabilityMeasure_uniform_income hε0
  have hrev_le : producerRevenue p y ≤
      s * (Fintype.card V : ℝ) *
        (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) := by
    have hswap : producerRevenue p y =
        ∑ v : V, ∑ a : A, p v (a : WithBot A) * y a := by
      rw [producerRevenue_def]
      simp_rw [Finset.sum_mul]
      exact Finset.sum_comm
    have hv_le : ∀ v : V, ∑ a : A, p v (a : WithBot A) * y a ≤
        s * (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) := by
      intro v
      have hterm : ∀ a : A, p v (a : WithBot A) * y a =
          s * (p v (a : WithBot A) *
            randomDemandProb pref (TauCeti.Probability.uniformMeasure (1 - ε) 1)
              v (p v) (a : WithBot A)) := by
        intro a
        rcases (hmc v a).1.eq_or_lt with heq | hlt
        · rw [← heq, hx_eq v (a : WithBot A)]
          ring
        · rw [(hmc v a).2 hlt]
          ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left
        (expected_spending_le_integral pref (ae_mem_Icc_uniform_income hε1.le) (hp_bot v)) hs.le
    rw [hswap]
    calc
      ∑ v : V, ∑ a : A, p v (a : WithBot A) * y a
          ≤ ∑ _v : V, s * (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) :=
            Finset.sum_le_sum fun v _ ↦ hv_le v
      _ = s * (Fintype.card V : ℝ) *
            (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
  have hyc_lt : y c < 1 := lt_of_le_of_ne (hy_Icc c).2 fun heq ↦ hc (hC c heq)
  have hprice_le : ∀ a' : A, 0 < y a' →
      ∑ v : V, p v (c : WithBot A) ≤ ∑ v : V, p v (a' : WithBot A) := by
    intro a' ha'
    by_cases hca' : a' = c
    · subst hca'; exact le_rfl
    · set δ : ℝ := min (1 - y c) (y a')
      have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hyc_lt) ha'
      set z : A → ℝ := fun a ↦ if a = c then y c + δ else if a = a' then y a' - δ else y a
      have hz_feas : z ∈ scaledProducerFeasible B := by
        rw [mem_scaledProducerFeasible_iff]
        refine ⟨fun a ↦ ?_, ?_⟩
        · by_cases hac : a = c
          · subst hac
            simp only [z, ite_true]
            exact ⟨by linarith [(hy_Icc a).1], by linarith [min_le_left (1 - y a) (y a')]⟩
          · by_cases haa' : a = a'
            · subst haa'
              simp only [z, hac, ite_false, ite_true]
              exact ⟨by linarith [min_le_right (1 - y c) (y a)], by linarith [(hy_Icc a).2]⟩
            · simp only [z, hac, haa', ite_false]
              exact hy_Icc a
        · have hrew : ∀ a : A, z a =
              y a + (if a = c then δ else 0) + (if a = a' then -δ else 0) := by
            intro a
            by_cases hac : a = c
            · subst hac; simp [z, Ne.symm hca']
            · by_cases haa' : a = a'
              · subst haa'; simp [z, hac]; ring
              · simp [z, hac, haa']
          simp_rw [hrew]
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hy_sum]
          simp
      have hrev_z : producerRevenue p z = producerRevenue p y +
          δ * ((∑ v : V, p v (c : WithBot A)) - ∑ v : V, p v (a' : WithBot A)) := by
        rw [producerRevenue_def, producerRevenue_def]
        set P : A → ℝ := fun a ↦ ∑ v : V, p v (a : WithBot A)
        change ∑ a : A, P a * z a = (∑ a : A, P a * y a) + δ * (P c - P a')
        have hrew : ∀ a : A, P a * z a =
            P a * y a + (if a = c then P c * δ else 0) + (if a = a' then -(P a' * δ) else 0) := by
          intro a
          by_cases hac : a = c
          · subst hac; simp [z, Ne.symm hca']; ring
          · by_cases haa' : a = a'
            · subst haa'; simp [z, hac]; ring
            · simp [z, hac, haa']
        simp_rw [hrew]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp
        ring
      have hle : producerRevenue p z ≤ producerRevenue p y := hy_max z hz_feas
      rw [hrev_z] at hle
      have hmul : δ * ((∑ v : V, p v (c : WithBot A)) - ∑ v : V, p v (a' : WithBot A)) ≤ 0 := by
        linarith
      nlinarith
  have hrev_ge : (∑ v : V, p v (c : WithBot A)) * B ≤ producerRevenue p y := by
    rw [← hy_sum, Finset.mul_sum, producerRevenue_def]
    refine Finset.sum_le_sum fun a' _ ↦ ?_
    rcases (hy_Icc a').1.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_right (hprice_le a' hpos) hpos.le
  have hB_le : (∑ v : V, p v (c : WithBot A)) * B ≤
      s * (Fintype.card V : ℝ) *
        (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) :=
    hrev_ge.trans hrev_le
  have hdiv : ∑ v : V, p v (c : WithBot A) ≤
      (s * (Fintype.card V : ℝ) *
        (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1))) / B :=
    (le_div_iff₀ hB).mpr hB_le
  linarith [show (s * (Fintype.card V : ℝ) *
      (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1))) / B =
      s * (Fintype.card V : ℝ) / B *
        (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) by ring]

/-- Deviation upper bound among $t$-covered voters (`claim:t-cover`, part (ii)): for any outside
candidate $c \notin C$ (where $C$ contains all saturated candidates), at most
$\frac{s}{B(1 - \varepsilon)} |V|$ voters are $t$-covered by $C$ and $t$-prefer $c$ to $C$. -/
theorem sleo_tCovered_deviating_le [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {t : ℕ} {B s ε : ℝ}
    {x : V → WithBot A → ℝ} {y : A → ℝ} {p : V → WithBot A → ℝ}
    (hB : 0 < B) (hs : 0 < s) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hsleo : IsScaledLEO pref (TauCeti.Probability.uniformMeasure (1 - ε) 1) B s x y p)
    {C : Finset A} (hC : ∀ a : A, y a = 1 → a ∈ C) {c : A} (hc : c ∉ C) :
    (Set.ncard {v : V | IsTCovered pref p ε t C v ∧ TPrefersCandidate pref t v c C} : ℝ) ≤
      s / (B * (1 - ε)) * (Fintype.card V : ℝ) := by
  classical
  have hsleo' := hsleo
  rw [isScaledLEO_def] at hsleo'
  rcases hsleo' with ⟨hp_Icc, hp_bot, _, _, _, _, _⟩
  set D : Set V := {v : V | IsTCovered pref p ε t C v ∧ TPrefersCandidate pref t v c C}
  have hprice_gt : ∀ v ∈ D, 1 - ε < p v (c : WithBot A) := by
    intro v ⟨hcov, hdev⟩
    rw [isTCovered_iff] at hcov
    rw [tPrefersCandidate_iff] at hdev
    have hpref : prefersExt pref v (c : WithBot A) (boundaryCandidate pref v (p v) ε) := by
      by_contra hnot
      have hle : prefersExtLe pref v (boundaryCandidate pref v (p v) ε) (c : WithBot A) :=
        not_prefersExt_iff.mp hnot
      have hsub : {d : A | d ∈ C ∧ prefersExtLe pref v (d : WithBot A)
          (boundaryCandidate pref v (p v) ε)} ⊆ {d : A | d ∈ C ∧ prefers pref v d c} := by
        intro d ⟨hdC, hd_bnd⟩
        have hdc_le : prefersLe pref v d c :=
          prefersExtLe_coe_coe.mp (prefersExtLe_trans hd_bnd hle)
        have hne : d ≠ c := fun heq ↦ hc (heq ▸ hdC)
        exact ⟨hdC, prefers_iff_prefersLe_and_ne.mpr ⟨hdc_le, hne⟩⟩
      have hfin : {d : A | d ∈ C ∧ prefers pref v d c}.Finite :=
        C.finite_toSet.subset fun _ h ↦ h.1
      have hcard_le := Set.ncard_le_ncard hsub hfin
      omega
    exact high_price_of_prefersExt_boundary (hp_bot v) hε1.le hpref
  set DF : Finset V := Finset.univ.filter fun v : V ↦ v ∈ D
  have hDF_eq : (DF : Set V) = D := by
    ext v
    simp [DF]
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hsum_ge : (Set.ncard D : ℝ) * (1 - ε) ≤ ∑ v : V, p v (c : WithBot A) := by
    rw [← hDF_eq, Set.ncard_coe_finset]
    calc
      (DF.card : ℝ) * (1 - ε) = ∑ _v ∈ DF, (1 - ε) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ DF, p v (c : WithBot A) :=
        Finset.sum_le_sum fun v hv ↦ (hprice_gt v (Finset.mem_filter.mp hv).2).le
      _ ≤ ∑ v : V, p v (c : WithBot A) :=
        Finset.sum_le_univ_sum_of_nonneg fun v ↦ (hp_Icc v (c : WithBot A)).1
  have hagg := sleo_aggregate_price_le hB hs hε0 hε1 hsleo hC hc
  have hint_le : ∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1) ≤ 1 :=
    (integral_id_uniform_income_lt_one hε0).le
  have hcoeff_nn : 0 ≤ s * (Fintype.card V : ℝ) / B := by positivity
  have hbound : (Set.ncard D : ℝ) * (1 - ε) ≤ s * (Fintype.card V : ℝ) / B := by
    calc
      (Set.ncard D : ℝ) * (1 - ε) ≤ ∑ v : V, p v (c : WithBot A) := hsum_ge
      _ ≤ s * (Fintype.card V : ℝ) / B *
            (∫ b, b ∂(TauCeti.Probability.uniformMeasure (1 - ε) 1)) := hagg
      _ ≤ s * (Fintype.card V : ℝ) / B * 1 := mul_le_mul_of_nonneg_left hint_le hcoeff_nn
      _ = s * (Fintype.card V : ℝ) / B := mul_one _
  have hdiv : (Set.ncard D : ℝ) ≤ (s * (Fintype.card V : ℝ) / B) / (1 - ε) :=
    (le_div_iff₀ h1ε_pos).mpr hbound
  linarith [show (s * (Fintype.card V : ℝ) / B) / (1 - ε) =
      s / (B * (1 - ε)) * (Fintype.card V : ℝ) by field_simp [hB.ne', h1ε_pos.ne']]

/-- One-shot repeated-sampling existence theorem (`thm:repeated-sampling`): if $\gamma \ge 1$,
$B \ge \gamma t$ with $B \le |A|$, and $\gamma t / B + \omega(\gamma, t) \le \alpha$, then there
exists a $(t, \alpha / (1 - \varepsilon))$-undominated committee of size at most $B$. -/
theorem exists_tAlpha_undominated_of_repeated_sampling [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {α γ ε : ℝ} {t B : ℕ}
    (ht : 2 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ : 1 ≤ γ) (hB_ge : γ * (t : ℝ) ≤ (B : ℝ)) (hBA : B ≤ Fintype.card A)
    (hcond : γ * (t : ℝ) / (B : ℝ) + omega γ t ≤ α) :
    ∃ C : Finset A, C.card ≤ B ∧ IsTAlphaUndominated pref t (α / (1 - ε)) C := by
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 - ε) 1) :=
    isProbabilityMeasure_uniform_income hε0
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hs_pos : 0 < γ * (t : ℝ) := by positivity
  have hB_pos : (0 : ℝ) < (B : ℝ) := lt_of_lt_of_le hs_pos hB_ge
  have hBA_real : (B : ℝ) ≤ (Fintype.card A : ℝ) := Nat.cast_le.mpr hBA
  obtain ⟨x, y, p, hsleo⟩ := exists_scaled_leo pref (ae_mem_Icc_uniform_income hε1.le)
    (continuous_cdf_uniform_income hε0) hB_pos hBA_real hs_pos
  obtain ⟨C, hcard_ge, hcard_le, huncov, hsat⟩ :=
    exists_good_committee_of_sleo ht hγ hB_ge hε0 hε1 hsleo
  rw [Nat.ceil_natCast] at hcard_le
  refine ⟨C, hcard_le, isTAlphaUndominated_iff_real.mpr ⟨hcard_ge, fun c hc ↦ ?_⟩⟩
  have hsub : {v : V | TPrefersCandidate pref t v c C} ⊆
      {v : V | IsTCovered pref p ε t C v ∧ TPrefersCandidate pref t v c C} ∪
        {v : V | ¬ IsTCovered pref p ε t C v} := by
    intro v hv
    by_cases hcov : IsTCovered pref p ε t C v
    · exact Or.inl ⟨hcov, hv⟩
    · exact Or.inr hcov
  have hsplit : (Set.ncard {v : V | TPrefersCandidate pref t v c C} : ℝ) ≤
      (Set.ncard {v : V | IsTCovered pref p ε t C v ∧ TPrefersCandidate pref t v c C} : ℝ) +
        (Set.ncard {v : V | ¬ IsTCovered pref p ε t C v} : ℝ) := by
    have hnat : Set.ncard {v : V | TPrefersCandidate pref t v c C} ≤
        Set.ncard {v : V | IsTCovered pref p ε t C v ∧ TPrefersCandidate pref t v c C} +
          Set.ncard {v : V | ¬ IsTCovered pref p ε t C v} :=
      (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    exact_mod_cast hnat
  have hcov_le := sleo_tCovered_deviating_le (t := t) hB_pos hs_pos hε0 hε1 hsleo hsat hc
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hω_le : omega γ t ≤ omega γ t / (1 - ε) := by
    rw [le_div_iff₀ h1ε_pos]
    nlinarith [(omega_pos hγ ht).le]
  have hrate : (γ * (t : ℝ)) / ((B : ℝ) * (1 - ε)) + omega γ t ≤ α / (1 - ε) := by
    calc
      (γ * (t : ℝ)) / ((B : ℝ) * (1 - ε)) + omega γ t
          ≤ (γ * (t : ℝ)) / ((B : ℝ) * (1 - ε)) + omega γ t / (1 - ε) := by linarith
      _ = (γ * (t : ℝ) / (B : ℝ) + omega γ t) / (1 - ε) := by
            field_simp [hB_pos.ne', h1ε_pos.ne']
      _ ≤ α / (1 - ε) := div_le_div_of_nonneg_right hcond h1ε_pos.le
  calc
    (Set.ncard {v : V | TPrefersCandidate pref t v c C} : ℝ)
        ≤ (γ * (t : ℝ)) / ((B : ℝ) * (1 - ε)) * (Fintype.card V : ℝ) +
            omega γ t * (Fintype.card V : ℝ) := hsplit.trans (add_le_add hcov_le huncov)
    _ = ((γ * (t : ℝ)) / ((B : ℝ) * (1 - ε)) + omega γ t) * (Fintype.card V : ℝ) := by ring
    _ ≤ (α / (1 - ε)) * (Fintype.card V : ℝ) :=
          mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg _)

/-- Exact-cardinality version of the repeated-sampling theorem (`thm:repeated-sampling`):
enlarging the committee to exact size $B \le |A|$ preserves $(t, \alpha/(1-\varepsilon))$-
undominance. -/
theorem exists_tAlpha_undominated_card_eq_of_repeated_sampling [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {α γ ε : ℝ} {t B : ℕ}
    (ht : 2 ≤ t) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hγ : 1 ≤ γ) (hB_ge : γ * (t : ℝ) ≤ (B : ℝ)) (hBA : B ≤ Fintype.card A)
    (hcond : γ * (t : ℝ) / (B : ℝ) + omega γ t ≤ α) :
    ∃ C : Finset A, C.card = B ∧ IsTAlphaUndominated pref t (α / (1 - ε)) C := by
  obtain ⟨C, hCB, hund⟩ := exists_tAlpha_undominated_of_repeated_sampling pref ht
    hε0 hε1 hγ hB_ge hBA hcond
  obtain ⟨C', hsub, hcard⟩ := exists_superset_card_eq hCB hBA
  exact ⟨C', hcard, hund.mono hsub⟩

end CoveringAndRepeatedSampling

/-! ### Iterative SLEO rounding algorithm and correctness -/

section IterativeAlgorithm

variable {V A : Type*}

/-- Initial budget
$B_0 = \gamma \cdot \frac{1}{1 - \omega(\gamma, t)\tau} \cdot \frac{t}{\alpha}$
of the iterative SLEO rounding algorithm (`alg:iterative`). -/
noncomputable def initialBudget (α γ τ : ℝ) (t : ℕ) : ℝ :=
  γ * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α)

lemma initialBudget_def (α γ τ : ℝ) (t : ℕ) :
    initialBudget α γ τ t = γ * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) :=
  rfl

/-- Round-$i$ budget $B_i = B_0 / \tau^i$ of the iterative SLEO rounding algorithm
(`alg:iterative`). -/
noncomputable def stepBudget (α γ τ : ℝ) (t i : ℕ) : ℝ :=
  initialBudget α γ τ t / τ ^ i

lemma stepBudget_def (α γ τ : ℝ) (t i : ℕ) :
    stepBudget α γ τ t i = initialBudget α γ τ t / τ ^ i :=
  rfl

/-- Total number of iterations $L = \lfloor \log_\tau (B_0 / (\gamma t)) \rfloor + 1$ executed by
the iterative SLEO rounding algorithm (`alg:iterative`), indexing rounds $i = 0, \dots, L - 1$. -/
noncomputable def iterativeSteps (α γ τ : ℝ) (t : ℕ) : ℕ :=
  Nat.floor (Real.logb τ (initialBudget α γ τ t / (γ * (t : ℝ)))) + 1

lemma iterativeSteps_def (α γ τ : ℝ) (t : ℕ) :
    iterativeSteps α γ τ t =
      Nat.floor (Real.logb τ (initialBudget α γ τ t / (γ * (t : ℝ)))) + 1 :=
  rfl

/-- The ratio $B_0 / (\gamma t)$ simplifies to $1 / ((1 - \omega(\gamma, t)\tau)\alpha)$. -/
theorem initialBudget_div_scale {α γ τ : ℝ} {t : ℕ} (ht : 2 ≤ t) (hγ : 1 ≤ γ) :
    initialBudget α γ τ t / (γ * (t : ℝ)) = 1 / ((1 - omega γ t * τ) * α) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hγ_ne : γ ≠ 0 := by linarith
  have ht_ne : (t : ℝ) ≠ 0 := by linarith
  rw [initialBudget_def]
  field_simp [hγ_ne, ht_ne]

/-- The initial budget $B_0$ is strictly positive under the algorithm parameters. -/
theorem initialBudget_pos {α γ τ : ℝ} {t : ℕ} (hα0 : 0 < α) (ht : 2 ≤ t) (hγ : 1 ≤ γ)
    (hωτ : omega γ t * τ < 1) :
    0 < initialBudget α γ τ t := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hden : 0 < 1 - omega γ t * τ := sub_pos.mpr hωτ
  rw [initialBudget_def]
  positivity

/-- The iterative algorithm always executes at least one round. -/
theorem iterativeSteps_pos (α γ τ : ℝ) (t : ℕ) : 0 < iterativeSteps α γ τ t := by
  rw [iterativeSteps_def]
  exact Nat.succ_pos _

/-- In every active round $i < L$, the round budget satisfies $B_i \ge \gamma t$. -/
theorem stepBudget_ge_of_lt_iterativeSteps {α γ τ : ℝ} {t : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hτ : 1 < τ)
    (hωτ : omega γ t * τ < 1) {i : ℕ} (hi : i < iterativeSteps α γ τ t) :
    γ * (t : ℝ) ≤ stepBudget α γ τ t i := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hs_pos : 0 < γ * (t : ℝ) := by positivity
  have hω_pos : 0 < omega γ t := omega_pos hγ ht
  have hden_pos : 0 < 1 - omega γ t * τ := sub_pos.mpr hωτ
  have hden_lt : 1 - omega γ t * τ < 1 := by nlinarith
  have hratio_gt : 1 < initialBudget α γ τ t / (γ * (t : ℝ)) := by
    rw [initialBudget_div_scale ht hγ, one_lt_div (mul_pos hden_pos hα0)]
    nlinarith
  have hratio_pos : 0 < initialBudget α γ τ t / (γ * (t : ℝ)) := zero_lt_one.trans hratio_gt
  have hq_nn : 0 ≤ Real.logb τ (initialBudget α γ τ t / (γ * (t : ℝ))) :=
    (Real.logb_pos hτ hratio_gt).le
  have hi_le : (i : ℝ) ≤ Real.logb τ (initialBudget α γ τ t / (γ * (t : ℝ))) := by
    rw [iterativeSteps_def] at hi
    exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)).trans (Nat.floor_le hq_nn)
  have hpow_le : τ ^ i ≤ initialBudget α γ τ t / (γ * (t : ℝ)) := by
    rw [← Real.rpow_natCast]
    exact (Real.le_logb_iff_rpow_le hτ hratio_pos).mp hi_le
  have hτ_pos : 0 < τ ^ i := pow_pos (zero_lt_one.trans hτ) i
  rw [stepBudget_def, le_div_iff₀ hτ_pos]
  exact (le_div_iff₀ hs_pos).mp hpow_le |> fun h ↦ by linarith

/-- Immediately after the final active round, the budget drops strictly below $\gamma t$:
$B_L < \gamma t$. -/
theorem stepBudget_iterativeSteps_lt {α γ τ : ℝ} {t : ℕ}
    (hα0 : 0 < α) (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hτ : 1 < τ) (hωτ : omega γ t * τ < 1) :
    stepBudget α γ τ t (iterativeSteps α γ τ t) < γ * (t : ℝ) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hs_pos : 0 < γ * (t : ℝ) := by positivity
  have hden_pos : 0 < 1 - omega γ t * τ := sub_pos.mpr hωτ
  have hratio_pos : 0 < initialBudget α γ τ t / (γ * (t : ℝ)) := by
    rw [initialBudget_div_scale ht hγ]
    positivity
  have hlt_q : Real.logb τ (initialBudget α γ τ t / (γ * (t : ℝ))) <
      (iterativeSteps α γ τ t : ℝ) := by
    rw [iterativeSteps_def]
    push_cast
    exact Nat.lt_floor_add_one _
  have hlt_pow : initialBudget α γ τ t / (γ * (t : ℝ)) < τ ^ iterativeSteps α γ τ t := by
    rw [← Real.rpow_natCast]
    exact (Real.logb_lt_iff_lt_rpow hτ hratio_pos).mp hlt_q
  have hτ_pos : 0 < τ ^ iterativeSteps α γ τ t := pow_pos (zero_lt_one.trans hτ) _
  rw [stepBudget_def, div_lt_iff₀ hτ_pos]
  exact (div_lt_iff₀ hs_pos).mp hlt_pow |> fun h ↦ by linarith

/-- An execution trace of the iterative SLEO rounding algorithm (`alg:iterative`) across its
$L = \mathrm{iterativeSteps}(\alpha, \gamma, \tau, t)$ active rounds. -/
structure IterativeRoundingTrace [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) (α γ τ ε : ℝ) (t : ℕ) where
  /-- Remaining uncovered voter set $V_i$ at the beginning of round $i$. -/
  V_seq : ℕ → Finset V
  /-- Committee $C_i$ selected in round $i$. -/
  C_seq : ℕ → Finset A
  /-- Voter demand allocation in round $i$ (active on $V_i$). -/
  x_seq : ℕ → V → WithBot A → ℝ
  /-- Fractional candidate allocation $y^{(i)}$ in round $i$. -/
  y_seq : ℕ → A → ℝ
  /-- Personalized prices $p^{(i)}$ in round $i$ (active on $V_i$). -/
  p_seq : ℕ → V → WithBot A → ℝ
  /-- Initial voter set $V_0 = V$. -/
  V_zero : V_seq 0 = Finset.univ
  /-- Each active round $i < L$ produces a $\gamma t$-SLEO for voter set $V_i$ with budget
  $B_i$ and uniform income distribution $\mathbf{U}[1 - \varepsilon, 1]$. -/
  sleo : ∀ i < iterativeSteps α γ τ t,
    IsScaledLEO (fun v : ↥(V_seq i) ↦ pref v.1)
      (TauCeti.Probability.uniformMeasure (1 - ε) 1)
      (stepBudget α γ τ t i) (γ * (t : ℝ))
      (fun v ↦ x_seq i v.1) (y_seq i) (fun v ↦ p_seq i v.1)
  /-- Each active round committee contains at least $t$ candidates. -/
  card_ge : ∀ i < iterativeSteps α γ τ t, t ≤ (C_seq i).card
  /-- Each active round committee has size at most $\lceil B_i \rceil$. -/
  card_le : ∀ i < iterativeSteps α γ τ t, (C_seq i).card ≤ Nat.ceil (stepBudget α γ τ t i)
  /-- Each active round committee includes every saturated candidate ($y^{(i)}_a = 1$). -/
  sat_mem : ∀ i < iterativeSteps α γ τ t, ∀ a : A, y_seq i a = 1 → a ∈ C_seq i
  /-- Each active round leaves at most $\omega(\gamma, t) |V_i|$ voters uncovered. -/
  uncovered_le : ∀ i < iterativeSteps α γ τ t,
    ((V_seq (i + 1)).card : ℝ) ≤ omega γ t * ((V_seq i).card : ℝ)
  /-- The next voter set consists of voters in $V_i$ not $t$-covered by $C_i$. -/
  V_succ : ∀ i < iterativeSteps α γ τ t,
    ∀ v : V, v ∈ V_seq (i + 1) ↔
      v ∈ V_seq i ∧ ¬ IsTCovered pref (p_seq i) ε t (C_seq i) v

/-- Output committee $C = \bigcup_{i=0}^{L-1} C_i$ produced by an iterative rounding trace. -/
noncomputable def IterativeRoundingTrace.outputCommittee [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t) : Finset A := by
  classical
  exact (Finset.range (iterativeSteps α γ τ t)).biUnion tr.C_seq

@[simp, grind =]
theorem IterativeRoundingTrace.mem_outputCommittee_iff [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t) {a : A} :
    a ∈ tr.outputCommittee ↔ ∃ i < iterativeSteps α γ τ t, a ∈ tr.C_seq i := by
  classical
  simp [IterativeRoundingTrace.outputCommittee]

/-- Each round committee $C_i$ ($i < L$) is a subset of the final output committee. -/
theorem IterativeRoundingTrace.subset_outputCommittee [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t) {i : ℕ} (hi : i < iterativeSteps α γ τ t) :
    tr.C_seq i ⊆ tr.outputCommittee :=
  fun _ ha ↦ tr.mem_outputCommittee_iff.mpr ⟨i, hi, ha⟩

/-- The output committee cardinality is bounded by the sum of the round committee sizes. -/
theorem IterativeRoundingTrace.card_outputCommittee_le_sum [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t) :
    tr.outputCommittee.card ≤
      ∑ i ∈ Finset.range (iterativeSteps α γ τ t), (tr.C_seq i).card := by
  classical
  exact Finset.card_biUnion_le

private lemma boundaryCandidate_subtype_eq [Fintype A] {pref : V → LinearOrder A}
    {S : Finset V} {pv : WithBot A → ℝ} {ε : ℝ} (v : ↥S)
    (hbot : pv ⊥ = 0) (hε1 : ε ≤ 1) :
    boundaryCandidate (fun u : ↥S ↦ pref u.1) v pv ε = boundaryCandidate pref v.1 pv ε := by
  rw [boundaryCandidate_def, boundaryCandidate_def]
  have hle : pv ⊥ ≤ 1 - ε := by linarith
  have hspec := (voterDemand_eq_iff (pref := pref) (v := v.1) hle).mp rfl
  refine (voterDemand_eq_iff (pref := fun u : ↥S ↦ pref u.1) (v := v) hle).mpr ⟨hspec.1, ?_⟩
  intro y hy
  exact hspec.2 y hy

private lemma isTCovered_subtype_iff [Fintype A] {pref : V → LinearOrder A}
    {S : Finset V} {p_sub : ↥S → WithBot A → ℝ} {p_full : V → WithBot A → ℝ}
    {ε : ℝ} {t : ℕ} {C : Finset A} (v : ↥S)
    (hp_eq : p_full v.1 = p_sub v) (hbot : p_sub v ⊥ = 0) (hε1 : ε ≤ 1) :
    IsTCovered (fun u : ↥S ↦ pref u.1) p_sub ε t C v ↔
      IsTCovered pref p_full ε t C v.1 := by
  rw [isTCovered_iff, isTCovered_iff, hp_eq, boundaryCandidate_subtype_eq v hbot hε1]
  rfl

private lemma tPrefersCandidate_subtype_iff {pref : V → LinearOrder A}
    {S : Finset V} {t : ℕ} {a : A} {C : Finset A} (v : ↥S) :
    TPrefersCandidate (fun u : ↥S ↦ pref u.1) t v a C ↔ TPrefersCandidate pref t v.1 a C := by
  simp [tPrefersCandidate_iff, prefers_iff]

/-- Existence of an execution trace of the iterative SLEO rounding algorithm whenever
$B_0 \le |A|$. -/
theorem exists_iterativeRoundingTrace [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {α γ τ ε : ℝ} {t : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hτ : 1 < τ)
    (hωτ : omega γ t * τ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hBA : initialBudget α γ τ t ≤ Fintype.card A) :
    Nonempty (IterativeRoundingTrace pref α γ τ ε t) := by
  classical
  let _ : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 - ε) 1) :=
    isProbabilityMeasure_uniform_income hε0
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hs_pos : 0 < γ * (t : ℝ) := by positivity
  have hstep : ∀ (i : ℕ) (_ : i < iterativeSteps α γ τ t) (S : Finset V),
      ∃ (C : Finset A) (x : V → WithBot A → ℝ) (y : A → ℝ) (p : V → WithBot A → ℝ),
        IsScaledLEO (fun v : ↥S ↦ pref v.1)
          (TauCeti.Probability.uniformMeasure (1 - ε) 1)
          (stepBudget α γ τ t i) (γ * (t : ℝ))
          (fun v ↦ x v.1) y (fun v ↦ p v.1) ∧
        t ≤ C.card ∧
        C.card ≤ Nat.ceil (stepBudget α γ τ t i) ∧
        (∀ a : A, y a = 1 → a ∈ C) ∧
        (((S.filter fun v ↦ ¬ IsTCovered pref p ε t C v).card : ℝ) ≤
          omega γ t * (S.card : ℝ)) := by
    intro i hi S
    have hBi_ge : γ * (t : ℝ) ≤ stepBudget α γ τ t i :=
      stepBudget_ge_of_lt_iterativeSteps hα0 hα1 ht hγ hτ hωτ hi
    have hBi_pos : 0 < stepBudget α γ τ t i := lt_of_lt_of_le hs_pos hBi_ge
    have hBi_le : stepBudget α γ τ t i ≤ Fintype.card A := by
      have hpow_ge : (1 : ℝ) ≤ τ ^ i := one_le_pow₀ hτ.le
      have hB0_pos : 0 < initialBudget α γ τ t := initialBudget_pos hα0 ht hγ hωτ
      have hle_B0 : stepBudget α γ τ t i ≤ initialBudget α γ τ t := by
        rw [stepBudget_def]
        exact div_le_self hB0_pos.le hpow_ge
      exact hle_B0.trans hBA
    obtain ⟨x_sub, y_i, p_sub, hsleo⟩ := exists_scaled_leo (fun v : ↥S ↦ pref v.1)
      (ae_mem_Icc_uniform_income hε1.le) (continuous_cdf_uniform_income hε0)
      hBi_pos hBi_le hs_pos
    obtain ⟨C_i, hcard_ge, hcard_le, huncov, hsat⟩ :=
      exists_good_committee_of_sleo ht hγ hBi_ge hε0 hε1 hsleo
    let x_i : V → WithBot A → ℝ := fun v ↦ if hv : v ∈ S then x_sub ⟨v, hv⟩ else 0
    let p_i : V → WithBot A → ℝ := fun v ↦ if hv : v ∈ S then p_sub ⟨v, hv⟩ else 0
    have hx_sub_eq : (fun v : ↥S ↦ x_i v.1) = x_sub := by
      funext v; simp [x_i, v.2]
    have hp_sub_eq : (fun v : ↥S ↦ p_i v.1) = p_sub := by
      funext v; simp [p_i, v.2]
    have hp_bot : ∀ v : ↥S, p_sub v ⊥ = 0 := by
      have h := hsleo
      rw [isScaledLEO_def] at h
      exact h.2.1
    have hcard_eq : (S.filter fun v ↦ ¬ IsTCovered pref p_i ε t C_i v).card =
        Set.ncard {v : ↥S | ¬ IsTCovered (fun u : ↥S ↦ pref u.1) p_sub ε t C_i v} := by
      have himg : Subtype.val ''
          {v : ↥S | ¬ IsTCovered (fun u : ↥S ↦ pref u.1) p_sub ε t C_i v} =
          ↑(S.filter fun v ↦ ¬ IsTCovered pref p_i ε t C_i v) := by
        ext v
        simp only [Set.mem_image, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
        constructor
        · rintro ⟨⟨u, hu⟩, hnot, rfl⟩
          refine ⟨hu, ?_⟩
          have hpv : p_i u = p_sub ⟨u, hu⟩ := by simp [p_i, hu]
          rwa [← isTCovered_subtype_iff ⟨u, hu⟩ hpv (hp_bot ⟨u, hu⟩) hε1.le]
        · rintro ⟨hvS, hnot⟩
          refine ⟨⟨v, hvS⟩, ?_, rfl⟩
          have hpv : p_i v = p_sub ⟨v, hvS⟩ := by simp [p_i, hvS]
          rwa [isTCovered_subtype_iff ⟨v, hvS⟩ hpv (hp_bot ⟨v, hvS⟩) hε1.le]
      rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
    refine ⟨C_i, x_i, y_i, p_i, ?_, hcard_ge, hcard_le, hsat, ?_⟩
    · rwa [hx_sub_eq, hp_sub_eq]
    · rw [hcard_eq]
      simpa only [Fintype.card_coe] using huncov
  let chooseC (i : ℕ) (S : Finset V) : Finset A :=
    if hi : i < iterativeSteps α γ τ t then (hstep i hi S).choose else ∅
  let chooseX (i : ℕ) (S : Finset V) : V → WithBot A → ℝ :=
    if hi : i < iterativeSteps α γ τ t then (hstep i hi S).choose_spec.choose else 0
  let chooseY (i : ℕ) (S : Finset V) : A → ℝ :=
    if hi : i < iterativeSteps α γ τ t then (hstep i hi S).choose_spec.choose_spec.choose else 0
  let chooseP (i : ℕ) (S : Finset V) : V → WithBot A → ℝ :=
    if hi : i < iterativeSteps α γ τ t then
      (hstep i hi S).choose_spec.choose_spec.choose_spec.choose
    else 0
  let V_seq : ℕ → Finset V := Nat.rec Finset.univ fun i S ↦
    S.filter fun v ↦ ¬ IsTCovered pref (chooseP i S) ε t (chooseC i S) v
  refine ⟨⟨V_seq, fun i ↦ chooseC i (V_seq i), fun i ↦ chooseX i (V_seq i),
    fun i ↦ chooseY i (V_seq i), fun i ↦ chooseP i (V_seq i), rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi
    simpa only [chooseC, chooseX, chooseY, chooseP, hi, ↓reduceDIte] using
      (hstep i hi (V_seq i)).choose_spec.choose_spec.choose_spec.choose_spec.1
  · intro i hi
    simpa only [chooseC, hi, ↓reduceDIte] using
      (hstep i hi (V_seq i)).choose_spec.choose_spec.choose_spec.choose_spec.2.1
  · intro i hi
    simpa only [chooseC, hi, ↓reduceDIte] using
      (hstep i hi (V_seq i)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  · intro i hi a ha
    have ha' : (hstep i hi (V_seq i)).choose_spec.choose_spec.choose a = 1 := by
      simpa only [chooseY, hi, ↓reduceDIte] using ha
    simpa only [chooseC, hi, ↓reduceDIte] using
      (hstep i hi (V_seq i)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1 a ha'
  · intro i hi
    simpa only [V_seq, chooseC, chooseP, hi, ↓reduceDIte] using
      (hstep i hi (V_seq i)).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  · intro i _ v
    simp [V_seq]

/-- Inductive geometric decay of the uncovered voter sets: $|V_i| \le \omega(\gamma, t)^i |V|$
for every $i \le L$. -/
theorem IterativeRoundingTrace.card_V_seq_le [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t) (ht : 2 ≤ t) (hγ : 1 ≤ γ)
    {i : ℕ} (hi : i ≤ iterativeSteps α γ τ t) :
    ((tr.V_seq i).card : ℝ) ≤ omega γ t ^ i * (Fintype.card V : ℝ) := by
  induction i with
  | zero =>
    rw [tr.V_zero, Finset.card_univ, pow_zero, one_mul]
  | succ k ih =>
    have hk_lt : k < iterativeSteps α γ τ t := Nat.lt_of_succ_le hi
    calc
      ((tr.V_seq (k + 1)).card : ℝ)
          ≤ omega γ t * ((tr.V_seq k).card : ℝ) := tr.uncovered_le k hk_lt
      _ ≤ omega γ t * (omega γ t ^ k * (Fintype.card V : ℝ)) :=
            mul_le_mul_of_nonneg_left (ih hk_lt.le) (omega_pos hγ ht).le
      _ = omega γ t ^ (k + 1) * (Fintype.card V : ℝ) := by rw [pow_succ']; ring

/-- Geometric decay of covered deviating voters across rounds (`lemma:geometric`): in round
$i < L$, for any candidate $a \notin C_i$, the number of voters in $V_i$ who are $t$-covered by
$C_i$ and $t$-prefer $a$ to $C_i$ is at most
$\frac{\gamma t}{1 - \varepsilon} (\omega(\gamma, t)\tau)^i \frac{|V|}{B_0}$. -/
theorem iterative_geometric_bound [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hτ : 1 < τ)
    (hωτ : omega γ t * τ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    {i : ℕ} (hi : i < iterativeSteps α γ τ t) {a : A} (ha : a ∉ tr.C_seq i) :
    (Set.ncard {v : V | v ∈ tr.V_seq i ∧
        IsTCovered pref (tr.p_seq i) ε t (tr.C_seq i) v ∧
        TPrefersCandidate pref t v a (tr.C_seq i)} : ℝ) ≤
      (γ * (t : ℝ) / (1 - ε)) * (omega γ t * τ) ^ i *
        ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hs_pos : 0 < γ * (t : ℝ) := by positivity
  have hBi_ge : γ * (t : ℝ) ≤ stepBudget α γ τ t i :=
    stepBudget_ge_of_lt_iterativeSteps hα0 hα1 ht hγ hτ hωτ hi
  have hBi_pos : 0 < stepBudget α γ τ t i := lt_of_lt_of_le hs_pos hBi_ge
  have hsleo := tr.sleo i hi
  have hp_bot : ∀ v : ↥(tr.V_seq i), tr.p_seq i v.1 ⊥ = 0 := by
    have h := hsleo
    rw [isScaledLEO_def] at h
    exact h.2.1
  have hsub_le := sleo_tCovered_deviating_le (t := t) hBi_pos hs_pos hε0 hε1 hsleo
    (tr.sat_mem i hi) ha
  have hncard_eq :
      Set.ncard {v : V | v ∈ tr.V_seq i ∧
          IsTCovered pref (tr.p_seq i) ε t (tr.C_seq i) v ∧
          TPrefersCandidate pref t v a (tr.C_seq i)} =
        Set.ncard {v : ↥(tr.V_seq i) |
          IsTCovered (fun u : ↥(tr.V_seq i) ↦ pref u.1) (fun u ↦ tr.p_seq i u.1)
            ε t (tr.C_seq i) v ∧
          TPrefersCandidate (fun u : ↥(tr.V_seq i) ↦ pref u.1) t v a (tr.C_seq i)} := by
    have himg : Subtype.val ''
        {v : ↥(tr.V_seq i) |
          IsTCovered (fun u : ↥(tr.V_seq i) ↦ pref u.1) (fun u ↦ tr.p_seq i u.1)
            ε t (tr.C_seq i) v ∧
          TPrefersCandidate (fun u : ↥(tr.V_seq i) ↦ pref u.1) t v a (tr.C_seq i)} =
        {v : V | v ∈ tr.V_seq i ∧
          IsTCovered pref (tr.p_seq i) ε t (tr.C_seq i) v ∧
          TPrefersCandidate pref t v a (tr.C_seq i)} := by
      ext v
      simp only [Set.mem_image, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨⟨u, hu⟩, ⟨hcov, hdev⟩, rfl⟩
        exact ⟨hu, (isTCovered_subtype_iff ⟨u, hu⟩ rfl (hp_bot ⟨u, hu⟩) hε1.le).mp hcov,
          (tPrefersCandidate_subtype_iff ⟨u, hu⟩).mp hdev⟩
      · rintro ⟨hv, hcov, hdev⟩
        exact ⟨⟨v, hv⟩, ⟨(isTCovered_subtype_iff ⟨v, hv⟩ rfl (hp_bot ⟨v, hv⟩) hε1.le).mpr hcov,
          (tPrefersCandidate_subtype_iff ⟨v, hv⟩).mpr hdev⟩, rfl⟩
    rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hB0_pos : 0 < initialBudget α γ τ t := initialBudget_pos hα0 ht hγ hωτ
  have hτ_pos : 0 < τ ^ i := pow_pos (zero_lt_one.trans hτ) i
  have hVi_le := tr.card_V_seq_le ht hγ hi.le
  rw [hncard_eq]
  calc
    (Set.ncard {v : ↥(tr.V_seq i) |
        IsTCovered (fun u : ↥(tr.V_seq i) ↦ pref u.1) (fun u ↦ tr.p_seq i u.1)
          ε t (tr.C_seq i) v ∧
        TPrefersCandidate (fun u : ↥(tr.V_seq i) ↦ pref u.1) t v a (tr.C_seq i)} : ℝ)
        ≤ (γ * (t : ℝ)) / (stepBudget α γ τ t i * (1 - ε)) *
            (Fintype.card ↥(tr.V_seq i) : ℝ) := hsub_le
    _ = (γ * (t : ℝ)) / (stepBudget α γ τ t i * (1 - ε)) * ((tr.V_seq i).card : ℝ) := by
          rw [Fintype.card_coe]
    _ ≤ (γ * (t : ℝ)) / (stepBudget α γ τ t i * (1 - ε)) *
          (omega γ t ^ i * (Fintype.card V : ℝ)) :=
          mul_le_mul_of_nonneg_left hVi_le (by positivity)
    _ = (γ * (t : ℝ) / (1 - ε)) * (omega γ t * τ) ^ i *
          ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
          rw [stepBudget_def, mul_pow]
          field_simp [hB0_pos.ne', hτ_pos.ne', h1ε_pos.ne']

private lemma ncard_biUnion_range_le {α : Type*} (n : ℕ) (f : ℕ → Set α) :
    Set.ncard (⋃ i ∈ Finset.range n, f i) ≤ ∑ i ∈ Finset.range n, Set.ncard (f i) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self]
    have hunion : (⋃ i ∈ insert k (Finset.range k), f i) =
        f k ∪ ⋃ i ∈ Finset.range k, f i := by
      ext x
      simp
    rw [hunion]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma mem_V_seq_or_covered [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t)
    {k : ℕ} (hk : k ≤ iterativeSteps α γ τ t) (v : V) :
    v ∈ tr.V_seq k ∨
      ∃ i < k, v ∈ tr.V_seq i ∧ IsTCovered pref (tr.p_seq i) ε t (tr.C_seq i) v := by
  induction k with
  | zero =>
    left
    rw [tr.V_zero]
    exact Finset.mem_univ v
  | succ m ih =>
    have hm_lt : m < iterativeSteps α γ τ t := Nat.lt_of_succ_le hk
    rcases ih hm_lt.le with hv | ⟨i, him, hvi, hcov⟩
    · by_cases hcov : IsTCovered pref (tr.p_seq m) ε t (tr.C_seq m) v
      · exact Or.inr ⟨m, Nat.lt_succ_self m, hv, hcov⟩
      · exact Or.inl ((tr.V_succ m hm_lt v).mpr ⟨hv, hcov⟩)
    · exact Or.inr ⟨i, Nat.lt_succ_of_lt him, hvi, hcov⟩

/-- Universal correctness and sharp size bound for the iterative SLEO rounding algorithm
(`clm:algorithm-correctness`, valid for all $\tau > 1$): the output committee is
$(t, \alpha / (1 - \varepsilon))$-undominated and has size at most
$\frac{\gamma \tau}{\tau - 1} \frac{1}{1 - \omega(\gamma, t)\tau} \frac{t}{\alpha}
+ \log_\tau \bigl(\frac{1}{(1 - \omega(\gamma, t)\tau)\alpha}\bigr)
+ \bigl(1 - \frac{\gamma t}{\tau - 1}\bigr)$. -/
theorem algorithm_correctness_general [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ) (hτ : 1 < τ)
    (hωτ : omega γ t * τ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsTAlphaUndominated pref t (α / (1 - ε)) tr.outputCommittee ∧
      (tr.outputCommittee.card : ℝ) ≤
        (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) +
          Real.logb τ (1 / ((1 - omega γ t * τ) * α)) +
          (1 - γ * (t : ℝ) / (τ - 1)) := by
  set L : ℕ := iterativeSteps α γ τ t
  have hL_pos : 0 < L := iterativeSteps_pos α γ τ t
  have htR : (2 : ℝ) ≤ (t : ℝ) := Nat.ofNat_le_cast.mpr ht
  have hs_pos : 0 < γ * (t : ℝ) := by positivity
  have hB0_pos : 0 < initialBudget α γ τ t := initialBudget_pos hα0 ht hγ hωτ
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hω_pos : 0 < omega γ t := omega_pos hγ ht
  have hτ_pos : 0 < τ := zero_lt_one.trans hτ
  have hden_pos : 0 < 1 - omega γ t * τ := sub_pos.mpr hωτ
  constructor
  · rw [isTAlphaUndominated_iff_real]
    refine ⟨(tr.card_ge 0 hL_pos).trans (Finset.card_le_card (tr.subset_outputCommittee hL_pos)),
      fun a ha ↦ ?_⟩
    set E : ℕ → Set V := fun i ↦
      {v : V | v ∈ tr.V_seq i ∧
        IsTCovered pref (tr.p_seq i) ε t (tr.C_seq i) v ∧
        TPrefersCandidate pref t v a (tr.C_seq i)}
    have hsub : {v : V | TPrefersCandidate pref t v a tr.outputCommittee} ⊆
        (⋃ i ∈ Finset.range L, E i) ∪ (tr.V_seq L : Set V) := by
      intro v hv
      rcases mem_V_seq_or_covered tr le_rfl v with hvL | ⟨i, hiL, hvi, hcov⟩
      · exact Or.inr hvL
      · refine Or.inl (Set.mem_biUnion (Finset.mem_range.mpr hiL) ?_)
        exact ⟨hvi, hcov, tPrefersCandidate_anti (tr.subset_outputCommittee hiL) hv⟩
    have hsplit_nat : Set.ncard {v : V | TPrefersCandidate pref t v a tr.outputCommittee} ≤
        (∑ i ∈ Finset.range L, Set.ncard (E i)) + (tr.V_seq L).card := by
      calc
        Set.ncard {v : V | TPrefersCandidate pref t v a tr.outputCommittee}
            ≤ Set.ncard ((⋃ i ∈ Finset.range L, E i) ∪ (tr.V_seq L : Set V)) :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Set.ncard (⋃ i ∈ Finset.range L, E i) + Set.ncard (tr.V_seq L : Set V) :=
              Set.ncard_union_le _ _
        _ ≤ (∑ i ∈ Finset.range L, Set.ncard (E i)) + (tr.V_seq L).card := by
              rw [Set.ncard_coe_finset]
              exact Nat.add_le_add_right (ncard_biUnion_range_le L E) _
    have hsplit : (Set.ncard {v : V | TPrefersCandidate pref t v a tr.outputCommittee} : ℝ) ≤
        (∑ i ∈ Finset.range L, (Set.ncard (E i) : ℝ)) + ((tr.V_seq L).card : ℝ) := by
      exact_mod_cast hsplit_nat
    set r : ℝ := omega γ t * τ
    set c : ℝ := (γ * (t : ℝ) / (1 - ε)) * ((Fintype.card V : ℝ) / initialBudget α γ τ t)
    have hc_nn : 0 ≤ c := by positivity
    have hr_nn : 0 ≤ r := by positivity
    have hterm_le : ∀ i ∈ Finset.range L, (Set.ncard (E i) : ℝ) ≤ c * r ^ i := by
      intro i hi
      have hiL : i < L := Finset.mem_range.mp hi
      have ha_i : a ∉ tr.C_seq i := fun h ↦ ha (tr.subset_outputCommittee hiL h)
      have hgeo := iterative_geometric_bound tr hα0 hα1 ht hγ hτ hωτ hε0 hε1 hiL ha_i
      linarith [show (γ * (t : ℝ) / (1 - ε)) * (omega γ t * τ) ^ i *
          ((Fintype.card V : ℝ) / initialBudget α γ τ t) = c * r ^ i by simp only [c, r]; ring]
    have htail_le : ((tr.V_seq L).card : ℝ) ≤ c * r ^ L := by
      have hBL_lt : stepBudget α γ τ t L < γ * (t : ℝ) :=
        stepBudget_iterativeSteps_lt hα0 ht hγ hτ hωτ
      have hscale_le : γ * (t : ℝ) ≤ γ * (t : ℝ) / (1 - ε) := by
        rw [le_div_iff₀ h1ε_pos]
        nlinarith
      have hτL_pos : 0 < τ ^ L := pow_pos hτ_pos L
      have hrew : omega γ t ^ L * (Fintype.card V : ℝ) =
          stepBudget α γ τ t L * r ^ L * ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
        rw [stepBudget_def]
        simp only [r, mul_pow]
        field_simp [hB0_pos.ne', hτL_pos.ne']
      calc
        ((tr.V_seq L).card : ℝ) ≤ omega γ t ^ L * (Fintype.card V : ℝ) :=
          tr.card_V_seq_le ht hγ le_rfl
        _ = stepBudget α γ τ t L * r ^ L * ((Fintype.card V : ℝ) / initialBudget α γ τ t) := hrew
        _ ≤ (γ * (t : ℝ)) * r ^ L * ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
              have hfac : 0 ≤ r ^ L * ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
                positivity
              nlinarith
        _ ≤ (γ * (t : ℝ) / (1 - ε)) * r ^ L * ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
              have hfac : 0 ≤ r ^ L * ((Fintype.card V : ℝ) / initialBudget α γ τ t) := by
                positivity
              nlinarith
        _ = c * r ^ L := by simp only [c]; ring
    have hgeom : ∑ i ∈ Finset.range (L + 1), r ^ i ≤ 1 / (1 - r) := by
      have hr_ne : r ≠ 1 := ne_of_lt hωτ
      rw [geom_sum_eq hr_ne]
      have hrew : (r ^ (L + 1) - 1) / (r - 1) = (1 - r ^ (L + 1)) / (1 - r) := by
        field_simp [sub_ne_zero.mpr hr_ne, sub_ne_zero.mpr hr_ne.symm]
        ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (L + 1)]) hden_pos.le
    have hfinal : c * (1 / (1 - r)) = (α / (1 - ε)) * (Fintype.card V : ℝ) := by
      have hden_ne : 1 - omega γ t * τ ≠ 0 := hden_pos.ne'
      simp only [c, r, initialBudget_def]
      field_simp [h1ε_pos.ne', hden_ne, hα0.ne', (show γ ≠ 0 by linarith),
        (show (t : ℝ) ≠ 0 by linarith)]
    calc
      (Set.ncard {v : V | TPrefersCandidate pref t v a tr.outputCommittee} : ℝ)
          ≤ (∑ i ∈ Finset.range L, (Set.ncard (E i) : ℝ)) + ((tr.V_seq L).card : ℝ) := hsplit
      _ ≤ (∑ i ∈ Finset.range L, c * r ^ i) + c * r ^ L :=
            add_le_add (Finset.sum_le_sum hterm_le) htail_le
      _ = ∑ i ∈ Finset.range (L + 1), c * r ^ i := (Finset.sum_range_succ _ L).symm
      _ = c * ∑ i ∈ Finset.range (L + 1), r ^ i := (Finset.mul_sum _ _ c).symm
      _ ≤ c * (1 / (1 - r)) := mul_le_mul_of_nonneg_left hgeom hc_nn
      _ = (α / (1 - ε)) * (Fintype.card V : ℝ) := hfinal
  · have hsum_card : (tr.outputCommittee.card : ℝ) ≤
        ∑ i ∈ Finset.range L, (stepBudget α γ τ t i + 1) := by
      have h1 : (tr.outputCommittee.card : ℝ) ≤
          ∑ i ∈ Finset.range L, ((tr.C_seq i).card : ℝ) := by
        exact_mod_cast tr.card_outputCommittee_le_sum
      refine h1.trans (Finset.sum_le_sum fun i hi ↦ ?_)
      have hiL : i < L := Finset.mem_range.mp hi
      have hBi_nn : 0 ≤ stepBudget α γ τ t i := by
        rw [stepBudget_def]
        exact div_nonneg hB0_pos.le (pow_nonneg hτ_pos.le i)
      have hceil_le : ((Nat.ceil (stepBudget α γ τ t i) : ℕ) : ℝ) ≤
          stepBudget α γ τ t i + 1 := (Nat.ceil_lt_add_one hBi_nn).le
      exact (Nat.cast_le.mpr (tr.card_le i hiL)).trans hceil_le
    have hgeom_inv : ∑ i ∈ Finset.range L, stepBudget α γ τ t i =
        initialBudget α γ τ t * (τ / (τ - 1)) -
          stepBudget α γ τ t (L - 1) / (τ - 1) := by
      have hinv_ne : (1 / τ : ℝ) ≠ 1 := by
        intro h
        have : τ = 1 := by field_simp [hτ_pos.ne'] at h; linarith
        linarith
      have hrew : ∀ i : ℕ, stepBudget α γ τ t i = initialBudget α γ τ t * (1 / τ) ^ i := by
        intro i
        rw [stepBudget_def, one_div, inv_pow, div_eq_mul_inv]
      simp_rw [hrew, ← Finset.mul_sum]
      rw [geom_sum_eq hinv_ne]
      set m : ℕ := L - 1
      have hL_eq : L = m + 1 := (Nat.sub_add_cancel hL_pos).symm
      have hτ_sub_ne : τ - 1 ≠ 0 := by linarith
      have h1τ_ne : 1 - τ ≠ 0 := by linarith
      have hτ_pow_ne : τ ^ m ≠ 0 := (pow_pos hτ_pos m).ne'
      rw [hL_eq, pow_succ]
      simp only [one_div, inv_pow]
      have hinv_sub : τ⁻¹ - 1 ≠ 0 := by
        simpa only [one_div] using hinv_ne |> sub_ne_zero.mpr
      field_simp [hτ_pos.ne', hτ_sub_ne, h1τ_ne, hτ_pow_ne, hinv_sub]
      ring
    have hlast_ge : γ * (t : ℝ) ≤ stepBudget α γ τ t (L - 1) :=
      stepBudget_ge_of_lt_iterativeSteps hα0 hα1 ht hγ hτ hωτ (Nat.sub_lt hL_pos zero_lt_one)
    have hτ_sub_pos : 0 < τ - 1 := sub_pos.mpr hτ
    have htail_ge : γ * (t : ℝ) / (τ - 1) ≤ stepBudget α γ τ t (L - 1) / (τ - 1) :=
      div_le_div_of_nonneg_right hlast_ge hτ_sub_pos.le
    have hden_lt : 1 - omega γ t * τ < 1 := by nlinarith
    have hratio_gt : 1 < initialBudget α γ τ t / (γ * (t : ℝ)) := by
      rw [initialBudget_div_scale ht hγ, one_lt_div (mul_pos hden_pos hα0)]
      nlinarith
    have hq_nn : 0 ≤ Real.logb τ (initialBudget α γ τ t / (γ * (t : ℝ))) :=
      (Real.logb_pos hτ hratio_gt).le
    have hL_le : (L : ℝ) ≤ Real.logb τ (1 / ((1 - omega γ t * τ) * α)) + 1 := by
      simp only [L, iterativeSteps_def]
      push_cast
      rw [← initialBudget_div_scale ht hγ]
      linarith [Nat.floor_le hq_nn]
    have hB0_mul : initialBudget α γ τ t * (τ / (τ - 1)) =
        (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) := by
      rw [initialBudget_def]
      ring
    calc
      (tr.outputCommittee.card : ℝ)
          ≤ ∑ i ∈ Finset.range L, (stepBudget α γ τ t i + 1) := hsum_card
      _ = (∑ i ∈ Finset.range L, stepBudget α γ τ t i) + (L : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_one]
      _ = initialBudget α γ τ t * (τ / (τ - 1)) -
            stepBudget α γ τ t (L - 1) / (τ - 1) + (L : ℝ) := by rw [hgeom_inv]
      _ ≤ initialBudget α γ τ t * (τ / (τ - 1)) - γ * (t : ℝ) / (τ - 1) +
            (Real.logb τ (1 / ((1 - omega γ t * τ) * α)) + 1) := by linarith
      _ = (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) +
            Real.logb τ (1 / ((1 - omega γ t * τ) * α)) +
            (1 - γ * (t : ℝ) / (τ - 1)) := by rw [hB0_mul]; ring

/-- Correctness and exact paper size bound for the iterative SLEO rounding algorithm
(`clm:algorithm-correctness`, when $1 < \tau \le 1 + \gamma t$): the discarded finite geometric
tail $\ge \gamma t / (\tau - 1) \ge 1$ absorbs the rounding offset, giving the exact stated size
bound. -/
theorem algorithm_correctness [Fintype V] [Fintype A]
    {pref : V → LinearOrder A} {α γ τ ε : ℝ} {t : ℕ}
    (tr : IterativeRoundingTrace pref α γ τ ε t)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ)
    (hτ1 : 1 < τ) (hτ2 : τ ≤ 1 + γ * (t : ℝ))
    (hωτ : omega γ t * τ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) :
    IsTAlphaUndominated pref t (α / (1 - ε)) tr.outputCommittee ∧
      (tr.outputCommittee.card : ℝ) ≤
        (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) +
          Real.logb τ (1 / ((1 - omega γ t * τ) * α)) := by
  obtain ⟨hund, hsize⟩ :=
    algorithm_correctness_general tr hα0 hα1 ht hγ hτ1 hωτ hε0 hε1
  have hτ_sub_pos : 0 < τ - 1 := sub_pos.mpr hτ1
  have hge_one : 1 ≤ γ * (t : ℝ) / (τ - 1) := (one_le_div hτ_sub_pos).mpr (by linarith)
  exact ⟨hund, by linarith⟩

/-- Existential corollary of iterative SLEO rounding (`alg:iterative`,
`clm:algorithm-correctness`): whenever $B_0 \le |A|$ and $1 < \tau \le 1 + \gamma t$ with
$\omega(\gamma, t)\tau < 1$, there exists a $(t, \alpha / (1 - \varepsilon))$-undominated
committee meeting the iterative size bound. -/
theorem exists_tAlpha_undominated_of_iterative [Fintype V] [Fintype A]
    (pref : V → LinearOrder A) {α γ τ ε : ℝ} {t : ℕ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ht : 2 ≤ t) (hγ : 1 ≤ γ)
    (hτ1 : 1 < τ) (hτ2 : τ ≤ 1 + γ * (t : ℝ))
    (hωτ : omega γ t * τ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hBA : initialBudget α γ τ t ≤ Fintype.card A) :
    ∃ C : Finset A,
      IsTAlphaUndominated pref t (α / (1 - ε)) C ∧
      (C.card : ℝ) ≤
        (γ * τ / (τ - 1)) * (1 / (1 - omega γ t * τ)) * ((t : ℝ) / α) +
          Real.logb τ (1 / ((1 - omega γ t * τ) * α)) := by
  obtain ⟨tr⟩ := exists_iterativeRoundingTrace pref hα0 hα1 ht hγ hτ1 hωτ hε0 hε1 hBA
  exact ⟨tr.outputCommittee, algorithm_correctness tr hα0 hα1 ht hγ hτ1 hτ2 hωτ hε0 hε1⟩

end IterativeAlgorithm

end Papers.arxiv_2506_22133
