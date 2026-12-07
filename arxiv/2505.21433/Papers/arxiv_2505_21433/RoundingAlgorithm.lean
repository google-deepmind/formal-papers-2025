module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nadym Mallek, Kirill Simonov, "Optimal
   Approximations for the Requirement Cut Problem on Sparse Graph Classes", arXiv:2505.21433,
   https://arxiv.org/abs/2505.21433. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2505_21433.Defs
import CslibFrontier.Probability.Chernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2505_21433.LemmaILP
import Papers.arxiv_2505_21433.LinearProgram

/-!
# Randomized LP Rounding Algorithm, Chernoff Core, and Steiner Multicut Guarantee

This module formalizes the sound core of Section 4.2 of Mallek and Simonov, *Optimal
Approximations for the Requirement Cut Problem on Sparse Graph Classes* (`arXiv:2505.21433`,
`main.tex:450-645`):

- **Algorithm `alg:RRRC`** (`roundingDist`, `cutOfOutcome`, `main.tex:453-469`): independent
  edge sampling with probability `min 1 (d(e) / α)` via `Cslib.Probability.PMF.pi` and
  `PMF.bernoulli`.
- **Expected Cost Lemma** (`expected_cutCost_le`, `expected_cutCost_scaledMetric_le`,
  `main.tex:478-484`): `E[c(C)] ≤ (1 / α) ∑ c_e d_e` (and `≤ (2 / α) · LP_opt` for
  `d = min (2 · d*) 1`).
- **Claim `clm:enoughcut`** (`expected_treeCutCount_ge`, `main.tex:514-533`): for every
  `S_i`-Steiner tree `t` with `d(t) ≥ r_i - 1` and `0 < α ≤ 1`, `E[Y_t] ≥ r_i - 1`.
- **Chernoff Steiner-Tree-Cutting Guarantee** (`prob_treeCutCount_le_sub_two`,
  `prob_some_minimal_steiner_tree_undercut_le`, `main.tex:537-635`): using
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`, for `0 < α ≤ 1 / 4` and `σ ≥ 3`, Algorithm 1
  cuts every minimal `S_i`-Steiner tree in `G` at least `r_i - 1` times with failure probability
  at most `σ ^ (-(c / 2 - 1))`.
- **Steiner Multicut (`r_i = 2`) Specialization** (`steiner_multicut_rounding_guarantee`): when
  every group has requirement `r_i = 2`, Algorithm 1 produces a feasible Requirement Cut with
  failure probability at most `σ ^ (-(c / 2 - 1))` and expected cost at most
  `2 c log(σ) · LP_opt`.

For the refutation of the general-`r_i` claim Lemma `lem:anygroupsat` (`main.tex:486-489`),
see `Papers.arxiv_2505_21433.LemmaAnyGroupSatDisproof`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_21433

open SimpleGraph

section AlgorithmAndExpectation

variable {V : Type*}

/-- Edge inclusion probability `min 1 (max 0 (d e / α))` in Algorithm `alg:RRRC`
(`main.tex:461-466`), equal to `P(x_e ≤ d(e))` when `x_e ~ Uniform(0, α)` for `α > 0`,
`0 ≤ d(e)`. -/
noncomputable def edgeCutProb (d : Sym2 V → ℝ) (α : ℝ) (e : Sym2 V) : NNReal :=
  ⟨min 1 (max 0 (d e / α)), le_min zero_le_one (le_max_left 0 _)⟩

/-- `edgeCutProb` is always at most `1`. -/
theorem edgeCutProb_le_one (d : Sym2 V → ℝ) (α : ℝ) (e : Sym2 V) :
    edgeCutProb d α e ≤ 1 := by
  change min (1 : ℝ) (max 0 (d e / α)) ≤ 1
  exact min_le_left _ _

/-- Real value of `edgeCutProb` when `0 ≤ d e` and `0 < α`. -/
theorem edgeCutProb_coe_eq {d : Sym2 V → ℝ} {α : ℝ} {e : Sym2 V}
    (hd : 0 ≤ d e) (hα : 0 < α) :
    ((edgeCutProb d α e : NNReal) : ℝ) = min 1 (d e / α) := by
  unfold edgeCutProb
  change min (1 : ℝ) (max 0 (d e / α)) = min 1 (d e / α)
  rw [max_eq_right (div_nonneg hd hα.le)]

/-- Bernoulli `PMF` on `Bool` returning `true` with probability `p` and `false` with
probability `1 - p`. -/
noncomputable def bernoulliPMF (p : NNReal) (hp : p ≤ 1) : PMF Bool :=
  ⟨fun b ↦ if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal), by
    have hsum : (∑ b : Bool, if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal)) = 1 := by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.coe_add, add_tsub_cancel_of_le hp,
        ENNReal.coe_one]
    exact hsum ▸ hasSum_fintype _⟩

/-- Evaluation of `bernoulliPMF`. -/
theorem bernoulliPMF_apply (p : NNReal) (hp : p ≤ 1) (b : Bool) :
    bernoulliPMF p hp b = if b then (p : ENNReal) else ((1 - p : NNReal) : ENNReal) := by
  rfl

/-- The randomized rounding distribution of Algorithm `alg:RRRC` (`main.tex:453-469`): an
independent Bernoulli draw on each edge `e ∈ G.edgeFinset` with probability
`edgeCutProb d α e`. -/
noncomputable def roundingDist (G : SimpleGraph V) [Fintype G.edgeSet]
    (d : Sym2 V → ℝ) (α : ℝ) : PMF (G.edgeFinset → Bool) :=
  Cslib.Probability.PMF.pi fun e : G.edgeFinset ↦
    bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1)

/-- Pointwise probability mass of `roundingDist`. -/
theorem roundingDist_apply (G : SimpleGraph V) [Fintype G.edgeSet] (d : Sym2 V → ℝ) (α : ℝ)
    (ω : G.edgeFinset → Bool) :
    roundingDist G d α ω =
      ∏ e : G.edgeFinset,
        bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1) (ω e) := by
  unfold roundingDist
  rw [Cslib.Probability.PMF.pi_apply]

/-- The finite edge cut `C ⊆ G.edgeSet` selected by an outcome `ω : G.edgeFinset → Bool`. -/
def cutOfOutcome (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (ω : G.edgeFinset → Bool) : Finset (Sym2 V) :=
  (Finset.univ.filter fun e : G.edgeFinset ↦ ω e = true).image Subtype.val

/-- Every cut returned by `cutOfOutcome` is a subset of `G.edgeSet`. -/
theorem cutOfOutcome_subset_edgeSet (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (ω : G.edgeFinset → Bool) :
    (cutOfOutcome G ω : Set (Sym2 V)) ⊆ G.edgeSet := by
  intro e he
  rw [Finset.mem_coe] at he
  obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
  exact SimpleGraph.mem_edgeFinset.mp e'.2

/-- Membership characterization for `cutOfOutcome`. -/
theorem mem_cutOfOutcome_iff (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq V]
    (ω : G.edgeFinset → Bool) (e : G.edgeFinset) :
    e.1 ∈ cutOfOutcome G ω ↔ ω e = true := by
  unfold cutOfOutcome
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨e', he', hval⟩
    have : e' = e := Subtype.ext hval
    rwa [← this]
  · intro h
    exact ⟨e, h, rfl⟩

/-- Expectation of a real-valued function under a finite `PMF`. -/
noncomputable def pmfExpect {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) : ℝ :=
  ∑ a : α, (p a).toReal * f a

/-- Formula for `pmfExpect` as a finite sum. -/
theorem pmfExpect_eq_sum {α : Type*} [Fintype α] (p : PMF α) (f : α → ℝ) :
    pmfExpect p f = ∑ a : α, (p a).toReal * f a := by
  rfl

/-- Probability of an event `E : Set α` under a `PMF α`. -/
noncomputable def pmfProb {α : Type*} (p : PMF α) (E : Set α) : ℝ :=
  (p.toOuterMeasure E).toReal

/-- Formula for `pmfProb` as a finite sum over `E`. -/
theorem pmfProb_eq_sum {α : Type*} [Fintype α] (p : PMF α) (E : Set α) [DecidablePred (· ∈ E)] :
    pmfProb p E = ∑ a ∈ Finset.univ.filter (· ∈ E), (p a).toReal := by
  unfold pmfProb
  rw [PMF.toOuterMeasure_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ by
      by_cases ha : a ∈ E
      · simp [Set.indicator_of_mem ha, p.apply_ne_top a]
      · simp [Set.indicator_of_notMem ha])]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ E
  · simp [ha]
  · simp [ha]

/-- Monotonicity of `pmfProb` with respect to set inclusion. -/
theorem pmfProb_mono {α : Type*} (p : PMF α) {E₁ E₂ : Set α} (h : E₁ ⊆ E₂) :
    pmfProb p E₁ ≤ pmfProb p E₂ := by
  unfold pmfProb
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp [p.tsum_coe]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top ENNReal.one_ne_top
      ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq huniv))
    (p.toOuterMeasure.mono h)

/-- Complement rule for `pmfProb` on a finite type. -/
theorem pmfProb_compl {α : Type*} [Finite α] (p : PMF α) (E : Set α) :
    pmfProb p Eᶜ = 1 - pmfProb p E := by
  classical
  have : Fintype α := Fintype.ofFinite α
  rw [pmfProb_eq_sum, pmfProb_eq_sum]
  have htot : ∑ a : α, (p a).toReal = 1 := by
    have h1 : (∑ a : α, p a) = 1 := by simpa [tsum_fintype] using p.tsum_coe
    have h2 : (∑ a : α, (p a).toReal) = (∑ a : α, p a).toReal :=
      (ENNReal.toReal_sum fun a _ ↦ p.apply_ne_top a).symm
    rw [h2, h1, ENNReal.toReal_one]
  have hpart :
      (∑ a ∈ Finset.univ.filter (· ∈ E), (p a).toReal) +
        (∑ a ∈ Finset.univ.filter (· ∈ Eᶜ), (p a).toReal) =
      ∑ a : α, (p a).toReal := by
    rw [← Finset.sum_union]
    · congr 1
      ext a
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, Set.mem_compl_iff,
        true_and]
      exact iff_true_intro (em (a ∈ E))
    · rw [Finset.disjoint_left]
      intro a h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  linarith

/-- Finite union bound for `pmfProb`. -/
theorem pmfProb_biUnion_le {α ι : Type*} (p : PMF α) (s : Finset ι)
    (E : ι → Set α) :
    pmfProb p (⋃ i ∈ s, E i) ≤ ∑ i ∈ s, pmfProb p (E i) := by
  classical
  have huniv : p.toOuterMeasure Set.univ = 1 := by
    rw [PMF.toOuterMeasure_apply]
    simp [p.tsum_coe]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    unfold pmfProb
    simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ i ∈ insert a s, E i) = E a ∪ ⋃ i ∈ s, E i := by
      ext x
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
      constructor
      · rintro ⟨i, rfl | hi, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨i, hi, hx⟩
      · rintro (hx | ⟨i, hi, hx⟩)
        · exact ⟨a, Or.inl rfl, hx⟩
        · exact ⟨i, Or.inr hi, hx⟩
    rw [hunion]
    have h2 : pmfProb p (E a ∪ ⋃ i ∈ s, E i) ≤ pmfProb p (E a) + pmfProb p (⋃ i ∈ s, E i) := by
      unfold pmfProb
      have hsub := MeasureTheory.measure_union_le (μ := p.toOuterMeasure) (E a) (⋃ i ∈ s, E i)
      have hne1 : p.toOuterMeasure (E a) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq huniv)
      have hne2 : p.toOuterMeasure (⋃ i ∈ s, E i) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top
          ((p.toOuterMeasure.mono (Set.subset_univ _)).trans_eq huniv)
      calc (p.toOuterMeasure (E a ∪ ⋃ i ∈ s, E i)).toReal
          ≤ (p.toOuterMeasure (E a) + p.toOuterMeasure (⋃ i ∈ s, E i)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hsub
        _ = (p.toOuterMeasure (E a)).toReal + (p.toOuterMeasure (⋃ i ∈ s, E i)).toReal :=
            ENNReal.toReal_add hne1 hne2
    linarith

/-- Expectation of a Bernoulli indicator `b ↦ if b then w else 0`. -/
private lemma sum_bernoulli_ite (p : NNReal) (hp : p ≤ 1) (w : ℝ) :
    ∑ b : Bool, (bernoulliPMF p hp b).toReal * (if b = true then w else 0) =
      (p : ℝ) * w := by
  rw [Fintype.sum_bool]
  simp only [bernoulliPMF_apply, ↓reduceIte, Bool.false_eq_true, mul_zero,
    add_zero, ENNReal.coe_toReal]

/-- **Expected Cost Lemma** (`main.tex:478-484`): The expected cost of the random cut returned by
Algorithm `alg:RRRC` satisfies `E[c(C)] ≤ (1 / α) · ∑_{e ∈ E} c_e d_e`. -/
theorem expected_cutCost_le [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {c d : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) (hd : ∀ e, 0 ≤ d e) {α : ℝ} (hα : 0 < α) :
    pmfExpect (roundingDist G d α) (fun ω ↦ cutCost c (cutOfOutcome G ω)) ≤
      (1 / α) * ∑ e ∈ G.edgeFinset, c e * d e := by
  classical
  have hcut : ∀ ω : G.edgeFinset → Bool,
      cutCost c (cutOfOutcome G ω) =
        ∑ e : G.edgeFinset, if ω e = true then c e.1 else 0 := by
    intro ω
    rw [cutCost_eq_sum]
    unfold cutOfOutcome
    rw [Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h), Finset.sum_filter]
  unfold pmfExpect roundingDist
  simp_rw [hcut]
  rw [Cslib.Probability.PMF.sum_pi_mul_sum (score := fun (e : G.edgeFinset) (b : Bool) ↦
    if b = true then c e.1 else 0)]
  have hterm : ∀ e : G.edgeFinset,
      ∑ b : Bool,
        (bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1) b).toReal *
          (if b = true then c e.1 else 0) =
        min 1 (d e.1 / α) * c e.1 := by
    intro e
    rw [sum_bernoulli_ite, edgeCutProb_coe_eq (hd e.1) hα]
  simp_rw [hterm]
  calc ∑ e : G.edgeFinset, min 1 (d e.1 / α) * c e.1
      ≤ ∑ e : G.edgeFinset, (d e.1 / α) * c e.1 := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (hc e.1)
    _ = (1 / α) * ∑ e ∈ G.edgeFinset, c e * d e := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort G.edgeFinset]
        apply Finset.sum_congr rfl
        intro e _
        ring

/-- Expected cost corollary for the rescaled LP metric `d = min (2 · d*) 1`
(`main.tex:408`, `main.tex:479`): `E[c(C)] ≤ (2 / α) · LP_opt`. -/
theorem expected_cutCost_scaledMetric_le [DecidableEq V] {g : ℕ}
    {I : RequirementCutInstance V g} [Fintype I.G.edgeSet] {d : V → V → ℝ}
    (hd : IsBoundedSemiMetric d) {α : ℝ} (hα : 0 < α) :
    pmfExpect (roundingDist I.G (sym2Dist (scaledMetric d)) α)
        (fun ω ↦ cutCost I.cost (cutOfOutcome I.G ω)) ≤
      (2 / α) * lpObj I d := by
  have h1 := expected_cutCost_le (G := I.G) I.cost_nonneg
    (fun e ↦ (hd.scaledMetric.sym2Dist_mem_Icc e).1) hα
  rw [lpObj_eq_sum]
  calc pmfExpect (roundingDist I.G (sym2Dist (scaledMetric d)) α)
          (fun ω ↦ cutCost I.cost (cutOfOutcome I.G ω))
      ≤ (1 / α) * ∑ e ∈ I.G.edgeFinset, I.cost e * sym2Dist (scaledMetric d) e := h1
    _ ≤ (1 / α) * ∑ e ∈ I.G.edgeFinset, I.cost e * (2 * sym2Dist d e) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) (by positivity)
        refine mul_le_mul_of_nonneg_left ?_ (I.cost_nonneg e)
        induction e using Sym2.ind with
        | _ u v =>
          rw [hd.scaledMetric.sym2Dist_mk, scaledMetric_apply, hd.sym2Dist_mk]
          exact min_le_left _ _
    _ = (2 / α) * ∑ e ∈ I.G.edgeFinset, I.cost e * sym2Dist d e := by
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring

/-- Random variable `Y_t` counting how many edges of a subgraph `T` are selected in the cut
(`main.tex:509-512`). -/
noncomputable def treeCutCount (G : SimpleGraph V) [Fintype G.edgeSet] (T : G.Subgraph)
    (ω : G.edgeFinset → Bool) : ℝ := by
  classical
  exact ∑ e : G.edgeFinset, if e.1 ∈ T.edgeSet ∧ ω e = true then (1 : ℝ) else 0

/-- `treeCutCount` equals the cardinality `(T.edgeSet ∩ cutOfOutcome G ω).ncard`. -/
theorem treeCutCount_eq_ncard [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (T : G.Subgraph) (ω : G.edgeFinset → Bool) :
    treeCutCount G T ω = ((T.edgeSet ∩ (cutOfOutcome G ω : Set (Sym2 V))).ncard : ℝ) := by
  classical
  unfold treeCutCount
  have hfin : (T.edgeSet ∩ (cutOfOutcome G ω : Set (Sym2 V))).toFinset =
      (Finset.univ.filter fun e : G.edgeFinset ↦ e.1 ∈ T.edgeSet ∧ ω e = true).image
        Subtype.val := by
    ext e
    simp only [Set.mem_toFinset, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨heT, heC⟩
      have heG : e ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.mpr (T.edgeSet_subset heT)
      exact ⟨⟨e, heG⟩, ⟨heT, (mem_cutOfOutcome_iff G ω ⟨e, heG⟩).mp heC⟩, rfl⟩
    · rintro ⟨e', ⟨heT, hω⟩, rfl⟩
      exact ⟨heT, (mem_cutOfOutcome_iff G ω e').mpr hω⟩
  rw [Set.ncard_eq_toFinset_card', hfin,
    Finset.card_image_of_injective _ Subtype.val_injective, Finset.sum_ite, Finset.sum_const_zero,
    add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Claim `clm:enoughcut`** (`main.tex:514-533`): For any subgraph `T` with
`d(T) ≥ r - 1`, `d(e) ∈ [0, 1]`, and `0 < α ≤ 1`, the expected number of cut edges in `T` under
Algorithm `alg:RRRC` is at least `r - 1`. -/
theorem expected_treeCutCount_ge [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : G.Subgraph} {d : Sym2 V → ℝ} {α : ℝ} {r : ℕ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hd : ∀ e ∈ T.edgeSet, d e ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ((r - 1 : ℕ) : ℝ) ≤ steinerTreeLength T d) :
    ((r - 1 : ℕ) : ℝ) ≤ pmfExpect (roundingDist G d α) (treeCutCount G T) := by
  classical
  have : Finite T.edgeSet :=
    Set.Finite.to_subtype ((Set.toFinite G.edgeSet).subset T.edgeSet_subset)
  have : Fintype T.edgeSet := Fintype.ofFinite _
  unfold pmfExpect roundingDist treeCutCount
  rw [Cslib.Probability.PMF.sum_pi_mul_sum (score := fun (e : G.edgeFinset) (b : Bool) ↦
    if e.1 ∈ T.edgeSet ∧ b = true then (1 : ℝ) else 0)]
  have hterm : ∀ e : G.edgeFinset,
      (if e.1 ∈ T.edgeSet then d e.1 else 0) ≤
        ∑ b : Bool,
          (bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1) b).toReal *
            (if e.1 ∈ T.edgeSet ∧ b = true then (1 : ℝ) else 0) := by
    intro e
    by_cases heT : e.1 ∈ T.edgeSet
    · simp only [heT, true_and, ↓reduceIte]
      rw [sum_bernoulli_ite, mul_one, edgeCutProb_coe_eq (hd e.1 heT).1 hα0]
      refine le_min (hd e.1 heT).2 ?_
      rw [le_div_iff₀ hα0]
      nlinarith [(hd e.1 heT).1]
    · simp [heT]
  have hT_eq : steinerTreeLength T d =
      ∑ e : G.edgeFinset, if e.1 ∈ T.edgeSet then d e.1 else 0 := by
    rw [steinerTreeLength_eq_sum]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have himg : T.edgeSet.toFinset =
        (Finset.univ.filter fun e : G.edgeFinset ↦ e.1 ∈ T.edgeSet).image Subtype.val := by
      ext e
      simp only [Set.mem_toFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro heT
        exact ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr (T.edgeSet_subset heT)⟩, heT, rfl⟩
      · rintro ⟨e', he', rfl⟩; exact he'
    rw [himg, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
  calc ((r - 1 : ℕ) : ℝ)
      ≤ steinerTreeLength T d := hsum
    _ = ∑ e : G.edgeFinset, if e.1 ∈ T.edgeSet then d e.1 else 0 := hT_eq
    _ ≤ _ := Finset.sum_le_sum fun e _ ↦ hterm e

end AlgorithmAndExpectation

section ChernoffAndSteinerMulticut

variable {V : Type*}

/-- Shared Chernoff core for `prob_treeCutCount_le_sub_two` and
`prob_treeCutCount_le_zero_of_req_two`. When `r = 2`, the residual requirement is `r' = 2` so
`δ = 1` without needing `α ≤ 1 / 4`. -/
private lemma prob_treeCutCount_le_sub_two_aux {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : G.Subgraph} {d : Sym2 V → ℝ} {α : ℝ} {r : ℕ} (hα0 : 0 < α)
    (hr_or : r = 2 ∨ α ≤ 1 / 4) (hr : 2 ≤ r)
    (hd : ∀ e ∈ T.edgeSet, d e ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ((r - 1 : ℕ) : ℝ) ≤ steinerTreeLength T d) :
    pmfProb (roundingDist G d α) {ω | treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ)} ≤
      Real.exp (-(1 / (2 * α))) := by
  classical
  have : Finite T.edgeSet :=
    Set.Finite.to_subtype ((Set.toFinite G.edgeSet).subset T.edgeSet_subset)
  have : Fintype T.edgeSet := Fintype.ofFinite _
  let C₁ : Finset G.edgeFinset := Finset.univ.filter fun e ↦ e.1 ∈ T.edgeSet ∧ α ≤ d e.1
  let T₂ : Finset G.edgeFinset := Finset.univ.filter fun e ↦ e.1 ∈ T.edgeSet ∧ d e.1 < α
  have hsupport_C₁ : ∀ ω ∈ (roundingDist G d α).support, ∀ e ∈ C₁, ω e = true := by
    intro ω hω e he
    have hmem := (Cslib.Probability.PMF.mem_support_pi_iff _ ω).mp hω e
    have heT : e.1 ∈ T.edgeSet := (Finset.mem_filter.mp he).2.1
    have hαle : α ≤ d e.1 := (Finset.mem_filter.mp he).2.2
    have hprob1 : edgeCutProb d α e.1 = 1 := by
      apply NNReal.coe_injective
      rw [edgeCutProb_coe_eq (hd e.1 heT).1 hα0, NNReal.coe_one, min_eq_left]
      exact (one_le_div hα0).mpr hαle
    rw [PMF.mem_support_iff, bernoulliPMF_apply] at hmem
    cases hb : ω e
    · exfalso
      rw [hb, hprob1, tsub_self] at hmem
      simp at hmem
    · rfl
  have hsplit : ∀ ω ∈ (roundingDist G d α).support,
      treeCutCount G T ω =
        (C₁.card : ℝ) + ∑ e : G.edgeFinset, if e ∈ T₂ ∧ ω e = true then (1 : ℝ) else 0 := by
    intro ω hω
    unfold treeCutCount
    have hdisj : Disjoint C₁ T₂ := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2.2
      have := (Finset.mem_filter.mp h2).2.2
      linarith
    have hunion : (Finset.univ.filter fun e : G.edgeFinset ↦ e.1 ∈ T.edgeSet) = C₁ ∪ T₂ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, C₁, T₂]
      constructor
      · intro heT
        rcases le_or_gt α (d e.1) with h | h
        · exact Or.inl ⟨heT, h⟩
        · exact Or.inr ⟨heT, h⟩
      · rintro (⟨heT, _⟩ | ⟨heT, _⟩) <;> exact heT
    have hlhs :
        (∑ e : G.edgeFinset, if e.1 ∈ T.edgeSet ∧ ω e = true then (1 : ℝ) else 0) =
          ∑ e ∈ C₁ ∪ T₂, if ω e = true then (1 : ℝ) else 0 := by
      rw [← hunion, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro e _
      by_cases h1 : e.1 ∈ T.edgeSet <;> by_cases h2 : ω e = true <;> simp [h1, h2]
    rw [hlhs, Finset.sum_union hdisj]
    congr 1
    · calc ∑ e ∈ C₁, (if ω e = true then (1 : ℝ) else 0)
          = ∑ _e ∈ C₁, (1 : ℝ) :=
            Finset.sum_congr rfl fun e he ↦ by simp [hsupport_C₁ ω hω e he]
        _ = (C₁.card : ℝ) := by simp
    · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_ite, Finset.sum_const_zero,
        add_zero, Finset.sum_const, Finset.sum_const]
      congr 2
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hk : r - 1 ≤ C₁.card
  · have hzero : pmfProb (roundingDist G d α)
        {ω | treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ)} = 0 := by
      rw [pmfProb_eq_sum]
      apply Finset.sum_eq_zero
      intro ω hω
      by_cases hsupp : ω ∈ (roundingDist G d α).support
      · exfalso
        have hle : treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ) := (Finset.mem_filter.mp hω).2
        rw [hsplit ω hsupp] at hle
        have hnonneg : 0 ≤ ∑ e : G.edgeFinset, if e ∈ T₂ ∧ ω e = true then (1 : ℝ) else 0 :=
          Finset.sum_nonneg fun e _ ↦ by split_ifs <;> norm_num
        have hk_r : ((r - 1 : ℕ) : ℝ) ≤ (C₁.card : ℝ) := by exact_mod_cast hk
        have hlt_r : ((r - 2 : ℕ) : ℝ) < ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show r - 2 < r - 1 by omega)
        linarith
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero]
    rw [hzero]
    exact (Real.exp_pos _).le
  · push Not at hk
    let r' : ℕ := r - C₁.card
    have hr' : 2 ≤ r' := by omega
    have hT_sum_split : steinerTreeLength T d =
        (∑ e ∈ C₁, d e.1) + ∑ e ∈ T₂, d e.1 := by
      rw [steinerTreeLength_eq_sum]
      have hdisj : Disjoint C₁ T₂ := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have := (Finset.mem_filter.mp h1).2.2
        have := (Finset.mem_filter.mp h2).2.2
        linarith
      have himg : T.edgeSet.toFinset = (C₁ ∪ T₂).image Subtype.val := by
        ext e
        simp only [Set.mem_toFinset, Finset.mem_image, Finset.mem_union, Finset.mem_filter,
          Finset.mem_univ, true_and, C₁, T₂]
        constructor
        · intro heT
          refine ⟨⟨e, SimpleGraph.mem_edgeFinset.mpr (T.edgeSet_subset heT)⟩, ?_, rfl⟩
          rcases le_or_gt α (d e) with h | h
          · exact Or.inl ⟨heT, h⟩
          · exact Or.inr ⟨heT, h⟩
        · rintro ⟨e', ⟨heT, _⟩ | ⟨heT, _⟩, rfl⟩ <;> exact heT
      rw [himg, Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h), Finset.sum_union hdisj]
    have hC₁_sum_le : ∑ e ∈ C₁, d e.1 ≤ (C₁.card : ℝ) := by
      calc ∑ e ∈ C₁, d e.1 ≤ ∑ _e ∈ C₁, (1 : ℝ) :=
            Finset.sum_le_sum fun e he ↦ (hd e.1 (Finset.mem_filter.mp he).2.1).2
        _ = (C₁.card : ℝ) := by simp
    have hT₂_sum_ge : ((r' - 1 : ℕ) : ℝ) ≤ ∑ e ∈ T₂, d e.1 := by
      have hsub_eq : ((r' - 1 : ℕ) : ℝ) = ((r - 1 : ℕ) : ℝ) - (C₁.card : ℝ) := by
        have hnat : r' - 1 + C₁.card = r - 1 := by omega
        have hcast : ((r' - 1 : ℕ) : ℝ) + (C₁.card : ℝ) = ((r - 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
      linarith
    let score : G.edgeFinset → Bool → ℝ := fun e b ↦ if e ∈ T₂ ∧ b = true then 1 else 0
    have hscore : ∀ e b, b ∈ (bernoulliPMF (edgeCutProb d α e.1)
        (edgeCutProb_le_one d α e.1)).support → score e b ∈ Set.Icc (0 : ℝ) 1 := by
      intro e b _
      dsimp only [score]
      split_ifs <;> norm_num
    let μ : ℝ := ((r' - 1 : ℕ) : ℝ) / α
    have hμ_pos : 0 < μ := by
      have h1 : (0 : ℝ) < ((r' - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r' - 1 by omega)
      exact div_pos h1 hα0
    have hmean_ge :
        μ ≤ ∑ e : G.edgeFinset, ∑ b : Bool,
          (bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1) b).toReal *
            score e b := by
      have hterm : ∀ e : G.edgeFinset,
          ∑ b : Bool,
            (bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1) b).toReal *
              score e b =
            if e ∈ T₂ then d e.1 / α else 0 := by
        intro e
        by_cases he : e ∈ T₂
        · have heT : e.1 ∈ T.edgeSet := (Finset.mem_filter.mp he).2.1
          have hlt : d e.1 < α := (Finset.mem_filter.mp he).2.2
          simp only [score, he, true_and, ↓reduceIte]
          rw [sum_bernoulli_ite, mul_one, edgeCutProb_coe_eq (hd e.1 heT).1 hα0,
            min_eq_right ((div_le_one hα0).mpr hlt.le)]
        · simp [score, he]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.filter_mem_eq_inter,
        Finset.univ_inter, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right hT₂_sum_ge hα0.le
    let δ : ℝ := 1 - ((r' - 2 : ℕ) : ℝ) / μ
    have hr'1_pos : (0 : ℝ) < ((r' - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < r' - 1 by omega)
    have hδ_eq : δ = 1 - α * (((r' - 2 : ℕ) : ℝ) / ((r' - 1 : ℕ) : ℝ)) := by
      dsimp only [δ, μ]
      field_simp
    have hfrac_lt : ((r' - 2 : ℕ) : ℝ) / ((r' - 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one hr'1_pos]
      exact_mod_cast (show r' - 2 ≤ r' - 1 by omega)
    have hδ_ge : 1 - α ≤ δ := by
      rw [hδ_eq]
      nlinarith
    have hδ_nonneg : 0 ≤ δ := by
      rcases hr_or with rfl | hα4
      · have hr'2 : r' = 2 := by omega
        simp [hδ_eq, hr'2]
      · linarith
    have h1sub : (1 - δ) * μ = ((r' - 2 : ℕ) : ℝ) := by
      dsimp only [δ]
      field_simp
      ring
    have hprob_le :
        pmfProb (roundingDist G d α) {ω | treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ)} ≤
          pmfProb (roundingDist G d α)
            {ω | ∑ e : G.edgeFinset, score e (ω e) ≤ (1 - δ) * μ} := by
      rw [pmfProb_eq_sum, pmfProb_eq_sum]
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun ω _ ↦ ?_
      by_cases hsupp : ω ∈ (roundingDist G d α).support
      · by_cases h1 : treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ)
        · have h2 : ∑ e : G.edgeFinset, score e (ω e) ≤ (1 - δ) * μ := by
            rw [h1sub]
            rw [hsplit ω hsupp] at h1
            have hr'2 : ((r' - 2 : ℕ) : ℝ) = ((r - 2 : ℕ) : ℝ) - (C₁.card : ℝ) := by
              have hnat : r' - 2 + C₁.card = r - 2 := by omega
              have hcast : ((r' - 2 : ℕ) : ℝ) + (C₁.card : ℝ) = ((r - 2 : ℕ) : ℝ) := by
                exact_mod_cast hnat
              linarith
            dsimp only [score]
            linarith
          simp only [Set.mem_ofPred_eq, h1, h2, ↓reduceIte, le_rfl]
        · simp only [Set.mem_ofPred_eq, h1, ↓reduceIte]
          split_ifs
          · exact ENNReal.toReal_nonneg
          · exact le_rfl
      · rw [(PMF.apply_eq_zero_iff _ _).mpr hsupp, ENNReal.toReal_zero]
        split_ifs <;> exact le_rfl
    have hchernoff :=
      Cslib.Probability.PMF.pi_sum_le_one_sub_mul
        (fun e : G.edgeFinset ↦
          bernoulliPMF (edgeCutProb d α e.1) (edgeCutProb_le_one d α e.1))
        score hscore hmean_ge hδ_nonneg
    have hexp_le : 1 / (2 * α) ≤ δ ^ 2 * μ / 2 := by
      by_cases hr2 : r' = 2
      · have hδ1 : δ = 1 := by simp [hδ_eq, hr2]
        have hμ1 : μ = 1 / α := by simp [μ, hr2]
        rw [hδ1, hμ1]
        ring_nf
        exact le_rfl
      · have hr'3 : 3 ≤ r' := by omega
        have hα4 : α ≤ 1 / 4 := by
          rcases hr_or with rfl | hα4
          · exfalso; omega
          · exact hα4
        have hμ2 : 2 / α ≤ μ := by
          dsimp only [μ]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (show 2 ≤ r' - 1 by omega)) hα0.le
        have hδ34 : (3 / 4 : ℝ) ≤ δ := by linarith
        have hδsq : (1 / 2 : ℝ) ≤ δ ^ 2 := by nlinarith
        have hprod : (1 / 2 : ℝ) * (2 / α) ≤ δ ^ 2 * μ :=
          mul_le_mul hδsq hμ2 (by positivity) (by positivity)
        have hhalf : 1 / (2 * α) = (1 / 2 * (2 / α)) / 2 := by ring
        linarith
    calc pmfProb (roundingDist G d α) {ω | treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ)}
        ≤ pmfProb (roundingDist G d α)
            {ω | ∑ e : G.edgeFinset, score e (ω e) ≤ (1 - δ) * μ} := hprob_le
      _ ≤ Real.exp (-(δ ^ 2 * μ / 2)) := hchernoff
      _ ≤ Real.exp (-(1 / (2 * α))) := Real.exp_le_exp.mpr (by linarith)

/-- **Chernoff Bound for a Single Steiner Tree** (valid core of `main.tex:537-629`): For
`0 < α ≤ 1 / 4`, `2 ≤ r`, and a subgraph `T` of `G` with `d(e) ∈ [0, 1]` and `d(T) ≥ r - 1`,
Algorithm `alg:RRRC` cuts fewer than `r - 1` edges of `T` with probability at most
`exp (-1 / (2 α))`. -/
theorem prob_treeCutCount_le_sub_two {G : SimpleGraph V} [Fintype G.edgeSet] {T : G.Subgraph}
    {d : Sym2 V → ℝ} {α : ℝ} {r : ℕ} (hα0 : 0 < α) (hα4 : α ≤ 1 / 4) (hr : 2 ≤ r)
    (hd : ∀ e ∈ T.edgeSet, d e ∈ Set.Icc (0 : ℝ) 1)
    (hsum : ((r - 1 : ℕ) : ℝ) ≤ steinerTreeLength T d) :
    pmfProb (roundingDist G d α) {ω | treeCutCount G T ω ≤ ((r - 2 : ℕ) : ℝ)} ≤
      Real.exp (-(1 / (2 * α))) :=
  prob_treeCutCount_le_sub_two_aux hα0 (Or.inr hα4) hr hd hsum

/-- When `r = 2`, the Chernoff bound holds for every `0 < α` (without `α ≤ 1 / 4`). -/
theorem prob_treeCutCount_le_zero_of_req_two {G : SimpleGraph V} [Fintype G.edgeSet]
    {T : G.Subgraph} {d : Sym2 V → ℝ} {α : ℝ} (hα0 : 0 < α)
    (hd : ∀ e ∈ T.edgeSet, d e ∈ Set.Icc (0 : ℝ) 1)
    (hsum : (1 : ℝ) ≤ steinerTreeLength T d) :
    pmfProb (roundingDist G d α) {ω | treeCutCount G T ω ≤ 0} ≤
      Real.exp (-(1 / (2 * α))) :=
  by simpa using prob_treeCutCount_le_sub_two_aux hα0 (Or.inl rfl) le_rfl hd (by simpa using hsum)

/-- `1 < Real.log 3`, used so that `α = 1 / (c · log σ) ≤ 1 / 4` whenever `c ≥ 4` and `σ ≥ 3`. -/
theorem one_lt_log_three : (1 : ℝ) < Real.log 3 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
  linarith [Real.exp_one_lt_d9]

/-- For `σ ≥ 3`, `c ≥ 4`, and `α = 1 / (c · log σ)`, we have `0 < α ≤ 1 / 4` and
`exp (-1 / (2 α)) = σ ^ (-(c / 2))`. -/
theorem alpha_bounds_and_exp {σ : ℕ} {c : ℝ} (hσ : 3 ≤ σ) (hc : 4 ≤ c) :
    let α : ℝ := 1 / (c * Real.log (σ : ℝ))
    0 < α ∧ α ≤ 1 / 4 ∧ Real.exp (-(1 / (2 * α))) = (σ : ℝ) ^ (-(c / 2)) := by
  intro α
  have hσ_r : (3 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith
  have hlog_gt1 : 1 < Real.log (σ : ℝ) :=
    one_lt_log_three.trans_le (Real.log_le_log (by norm_num) hσ_r)
  have hdenom_ge4 : 4 ≤ c * Real.log (σ : ℝ) := by nlinarith
  have hα0 : 0 < α := by
    dsimp only [α]
    positivity
  have hα4 : α ≤ 1 / 4 := by
    dsimp only [α]
    exact one_div_le_one_div_of_le (by norm_num) hdenom_ge4
  have hexp : Real.exp (-(1 / (2 * α))) = (σ : ℝ) ^ (-(c / 2)) := by
    rw [Real.rpow_def_of_pos hσ_pos]
    congr 1
    dsimp only [α]
    field_simp
  exact ⟨hα0, hα4, hexp⟩

/-- **Union Bound over All Minimal Steiner Trees in `G`** (valid core of `main.tex:631-635`):
For any Requirement Cut instance `I` with `Relaxed LP` feasible solution `d*`,
`σ = sigma I.G I.terminals ≥ 3`, `c ≥ 4`, and `α = 1 / (c · log σ)`, the probability that
Algorithm `alg:RRRC` (with `d = min (2 · d*) 1`) cuts some minimal `S_i`-Steiner tree in `I.G`
fewer than `r_i - 1` times is at most `σ ^ (-(c / 2 - 1))`. -/
theorem prob_some_minimal_steiner_tree_undercut_le [Finite V] {g : ℕ}
    {I : RequirementCutInstance V g} [Fintype I.G.edgeSet] {d : V → V → ℝ}
    (hd : IsRelaxedLPFeasible I d) {c : ℝ} (hc : 4 ≤ c)
    (hσ : 3 ≤ sigma I.G I.terminals) :
    let σ : ℕ := sigma I.G I.terminals
    let α : ℝ := 1 / (c * Real.log (σ : ℝ))
    pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
      {ω | ∃ (i : Fin g) (T : I.G.Subgraph),
        IsMinimalSteinerTree I.G (I.terminals i) T ∧
        treeCutCount I.G T ω ≤ ((I.req i - 2 : ℕ) : ℝ)} ≤
      (σ : ℝ) ^ (-(c / 2 - 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro σ α
  obtain ⟨hα0, hα4, hexp⟩ := alpha_bounds_and_exp hσ hc
  obtain ⟨hd_met, _⟩ := (isRelaxedLPFeasible_iff I d).mp hd
  have : ∀ i : Fin g,
      Fintype {T : I.G.Subgraph // IsMinimalSteinerTree I.G (I.terminals i) T} :=
    fun _ ↦ Fintype.ofFinite _
  let Idx := Σ i : Fin g, {T : I.G.Subgraph // IsMinimalSteinerTree I.G (I.terminals i) T}
  have hcard_Idx : Fintype.card Idx = σ := by
    dsimp only [σ, Idx]
    rw [sigma_eq_sum, Fintype.card_sigma]
    apply Finset.sum_congr rfl
    intro i _
    rw [minimalSteinerTreeCount_eq_natCard, Nat.card_eq_fintype_card]
  have hevent :
      {ω | ∃ (i : Fin g) (T : I.G.Subgraph),
        IsMinimalSteinerTree I.G (I.terminals i) T ∧
        treeCutCount I.G T ω ≤ ((I.req i - 2 : ℕ) : ℝ)} =
      ⋃ idx ∈ (Finset.univ : Finset Idx),
        {ω | treeCutCount I.G idx.2.1 ω ≤ ((I.req idx.1 - 2 : ℕ) : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
    constructor
    · rintro ⟨i, T, hT, hcut⟩
      exact ⟨⟨i, ⟨T, hT⟩⟩, hcut⟩
    · rintro ⟨⟨i, ⟨T, hT⟩⟩, hcut⟩
      exact ⟨i, T, hT, hcut⟩
  rw [hevent]
  have hunion := pmfProb_biUnion_le (roundingDist I.G (sym2Dist (scaledMetric d)) α)
    (Finset.univ : Finset Idx)
    (fun idx ↦ {ω | treeCutCount I.G idx.2.1 ω ≤ ((I.req idx.1 - 2 : ℕ) : ℝ)})
  have heach : ∀ idx : Idx,
      pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
        {ω | treeCutCount I.G idx.2.1 ω ≤ ((I.req idx.1 - 2 : ℕ) : ℝ)} ≤
        (σ : ℝ) ^ (-(c / 2)) := by
    intro ⟨i, ⟨T, hT⟩⟩
    rw [← hexp]
    exact prob_treeCutCount_le_sub_two hα0 hα4 (I.two_le_req i)
      (fun e _ ↦ hd_met.scaledMetric.sym2Dist_mem_Icc e)
      (subgraph_steinerTree_length_ge_req_sub_one hd i hT.isSteinerTree)
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by
    have : (3 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
    linarith
  calc pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
          (⋃ idx ∈ (Finset.univ : Finset Idx),
            {ω | treeCutCount I.G idx.2.1 ω ≤ ((I.req idx.1 - 2 : ℕ) : ℝ)})
      ≤ ∑ idx : Idx, pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
          {ω | treeCutCount I.G idx.2.1 ω ≤ ((I.req idx.1 - 2 : ℕ) : ℝ)} := hunion
    _ ≤ ∑ _idx : Idx, (σ : ℝ) ^ (-(c / 2)) := Finset.sum_le_sum fun idx _ ↦ heach idx
    _ = (σ : ℝ) * (σ : ℝ) ^ (-(c / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, hcard_Idx, nsmul_eq_mul]
    _ = (σ : ℝ) ^ (-(c / 2 - 1)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (σ : ℝ)]
        rw [← Real.rpow_add hσ_pos]
        congr 1
        ring

/-- **Steiner Multicut (`r_i = 2`) Specialization**: When every terminal group has requirement
`r_i = 2`, Algorithm `alg:RRRC` (with `d = min (2 · d*) 1` and `α = 1 / (c · log σ)`) satisfies
both:
1. expected cost at most `2 c · log(σ) · LP_opt`, and
2. probability of returning an infeasible Requirement Cut at most `σ ^ (-(c / 2 - 1))`. -/
theorem steiner_multicut_rounding_guarantee [Finite V] [DecidableEq V] {g : ℕ}
    {I : RequirementCutInstance V g} [Fintype I.G.edgeSet] {d : V → V → ℝ}
    (hd : IsRelaxedLPFeasible I d) (hreq2 : ∀ i : Fin g, I.req i = 2)
    {c : ℝ} (hc : 4 ≤ c) (hσ : 3 ≤ sigma I.G I.terminals) :
    let σ : ℕ := sigma I.G I.terminals
    let α : ℝ := 1 / (c * Real.log (σ : ℝ))
    pmfExpect (roundingDist I.G (sym2Dist (scaledMetric d)) α)
        (fun ω ↦ cutCost I.cost (cutOfOutcome I.G ω)) ≤
      2 * c * Real.log (σ : ℝ) * lpObj I d ∧
    pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
        {ω | ¬IsFeasibleCut I (cutOfOutcome I.G ω)} ≤
      (σ : ℝ) ^ (-(c / 2 - 1)) := by
  intro σ α
  obtain ⟨hα0, _, _⟩ := alpha_bounds_and_exp hσ hc
  obtain ⟨hd_met, _⟩ := (isRelaxedLPFeasible_iff I d).mp hd
  refine ⟨?_, ?_⟩
  · have hcost := expected_cutCost_scaledMetric_le (I := I) hd_met hα0
    have hcoeff : 2 / α = 2 * c * Real.log (σ : ℝ) := by
      dsimp only [α]
      field_simp
    rwa [hcoeff] at hcost
  · have hsub :
        {ω | ¬IsFeasibleCut I (cutOfOutcome I.G ω)} ⊆
          {ω | ∃ (i : Fin g) (T : I.G.Subgraph),
            IsMinimalSteinerTree I.G (I.terminals i) T ∧
            treeCutCount I.G T ω ≤ ((I.req i - 2 : ℕ) : ℝ)} := by
      intro ω hnot
      rw [Set.mem_ofPred_eq, isFeasibleCut_iff] at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot (cutOfOutcome_subset_edgeSet I.G ω)
      have hnot2 : ¬(2 ≤ terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 V))
          (I.terminals i)) := by
        rw [← hreq2 i]
        omega
      rw [two_le_terminalComponentCount_iff_all_minimal_steiner_cut
        (I.terminals_nonempty i)] at hnot2
      push Not at hnot2
      obtain ⟨T, hTmin, hempty⟩ := hnot2
      refine ⟨i, T, hTmin, ?_⟩
      rw [treeCutCount_eq_ncard, hempty, Set.ncard_empty, Nat.cast_zero, hreq2 i]
      norm_num
    exact (pmfProb_mono _ hsub).trans (prob_some_minimal_steiner_tree_undercut_le hd hc hσ)

/-- **Steiner Multicut (`r_i = 2`) Specialization for `σ ≥ 2`**: When every terminal group has
requirement `r_i = 2`, the rounding guarantee holds for every `σ ≥ 2` and `0 < c` (since `r' = 2`
does not require `α ≤ 1 / 4`, only `log σ > 0`). -/
theorem steiner_multicut_rounding_guarantee_of_two_le [Finite V] [DecidableEq V] {g : ℕ}
    {I : RequirementCutInstance V g} [Fintype I.G.edgeSet] {d : V → V → ℝ}
    (hd : IsRelaxedLPFeasible I d) (hreq2 : ∀ i : Fin g, I.req i = 2)
    {c : ℝ} (hc : 0 < c) (hσ : 2 ≤ sigma I.G I.terminals) :
    let σ : ℕ := sigma I.G I.terminals
    let α : ℝ := 1 / (c * Real.log (σ : ℝ))
    pmfExpect (roundingDist I.G (sym2Dist (scaledMetric d)) α)
        (fun ω ↦ cutCost I.cost (cutOfOutcome I.G ω)) ≤
      2 * c * Real.log (σ : ℝ) * lpObj I d ∧
    pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
        {ω | ¬IsFeasibleCut I (cutOfOutcome I.G ω)} ≤
      (σ : ℝ) ^ (-(c / 2 - 1)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  intro σ α
  have hσ_r : (2 : ℝ) ≤ (σ : ℝ) := by exact_mod_cast hσ
  have hσ_pos : (0 : ℝ) < (σ : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (σ : ℝ) := Real.log_pos (by linarith)
  have hα0 : 0 < α := by
    dsimp only [α]
    positivity
  have hexp : Real.exp (-(1 / (2 * α))) = (σ : ℝ) ^ (-(c / 2)) := by
    rw [Real.rpow_def_of_pos hσ_pos]
    congr 1
    dsimp only [α]
    field_simp
  obtain ⟨hd_met, _⟩ := (isRelaxedLPFeasible_iff I d).mp hd
  refine ⟨?_, ?_⟩
  · have hcost := expected_cutCost_scaledMetric_le (I := I) hd_met hα0
    have hcoeff : 2 / α = 2 * c * Real.log (σ : ℝ) := by
      dsimp only [α]
      field_simp
    rwa [hcoeff] at hcost
  · have : ∀ i : Fin g,
        Fintype {T : I.G.Subgraph // IsMinimalSteinerTree I.G (I.terminals i) T} :=
      fun _ ↦ Fintype.ofFinite _
    let Idx := Σ i : Fin g, {T : I.G.Subgraph // IsMinimalSteinerTree I.G (I.terminals i) T}
    have hcard_Idx : Fintype.card Idx = σ := by
      dsimp only [σ, Idx]
      rw [sigma_eq_sum, Fintype.card_sigma]
      apply Finset.sum_congr rfl
      intro i _
      rw [minimalSteinerTreeCount_eq_natCard, Nat.card_eq_fintype_card]
    have hsub :
        {ω | ¬IsFeasibleCut I (cutOfOutcome I.G ω)} ⊆
          ⋃ idx ∈ (Finset.univ : Finset Idx),
            {ω | treeCutCount I.G idx.2.1 ω ≤ 0} := by
      intro ω hnot
      rw [Set.mem_ofPred_eq, isFeasibleCut_iff] at hnot
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot (cutOfOutcome_subset_edgeSet I.G ω)
      have hnot2 : ¬(2 ≤ terminalComponentCount I.G (cutOfOutcome I.G ω : Set (Sym2 V))
          (I.terminals i)) := by
        rw [← hreq2 i]
        omega
      rw [two_le_terminalComponentCount_iff_all_minimal_steiner_cut
        (I.terminals_nonempty i)] at hnot2
      push Not at hnot2
      obtain ⟨T, hTmin, hempty⟩ := hnot2
      simp only [Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      refine ⟨⟨i, ⟨T, hTmin⟩⟩, ?_⟩
      rw [Set.mem_ofPred_eq, treeCutCount_eq_ncard, hempty, Set.ncard_empty, Nat.cast_zero]
    have hunion := pmfProb_biUnion_le (roundingDist I.G (sym2Dist (scaledMetric d)) α)
      (Finset.univ : Finset Idx)
      (fun idx ↦ {ω | treeCutCount I.G idx.2.1 ω ≤ 0})
    have heach : ∀ idx : Idx,
        pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
          {ω | treeCutCount I.G idx.2.1 ω ≤ 0} ≤ (σ : ℝ) ^ (-(c / 2)) := by
      intro ⟨i, ⟨T, hT⟩⟩
      rw [← hexp]
      have hlen : (1 : ℝ) ≤ steinerTreeLength T (sym2Dist (scaledMetric d)) := by
        simpa [hreq2 i] using subgraph_steinerTree_length_ge_req_sub_one hd i hT.isSteinerTree
      exact prob_treeCutCount_le_zero_of_req_two hα0
        (fun e _ ↦ hd_met.scaledMetric.sym2Dist_mem_Icc e) hlen
    calc pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
            {ω | ¬IsFeasibleCut I (cutOfOutcome I.G ω)}
        ≤ pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
            (⋃ idx ∈ (Finset.univ : Finset Idx),
              {ω | treeCutCount I.G idx.2.1 ω ≤ 0}) := pmfProb_mono _ hsub
      _ ≤ ∑ idx : Idx, pmfProb (roundingDist I.G (sym2Dist (scaledMetric d)) α)
            {ω | treeCutCount I.G idx.2.1 ω ≤ 0} := hunion
      _ ≤ ∑ _idx : Idx, (σ : ℝ) ^ (-(c / 2)) := Finset.sum_le_sum fun idx _ ↦ heach idx
      _ = (σ : ℝ) * (σ : ℝ) ^ (-(c / 2)) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_Idx, nsmul_eq_mul]
      _ = (σ : ℝ) ^ (-(c / 2 - 1)) := by
          conv_lhs => arg 1; rw [← Real.rpow_one (σ : ℝ)]
          rw [← Real.rpow_add hσ_pos]
          congr 1
          ring

end ChernoffAndSteinerMulticut

end Papers.arxiv_2505_21433
