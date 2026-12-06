module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julien Sorci, "Analyzing and improving a
   classical Betti number estimation algorithm", arXiv:2509.16171v1,
   https://arxiv.org/abs/2509.16171. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.SimpleGraph
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2509_16171.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Independent-Edge Random Graph Infrastructure

Shared probabilistic infrastructure for the multipartite Erdős–Rényi random graph `G_{n,k,p}`
(Definition 3, `main.tex:494-497`) and the standard Erdős–Rényi random graph `G_{n,p}`
(Definition 4, `main.tex:601-604`) of `arXiv:2509.16171v1`:

- `EdgeIdx`, `not_isDiag_mk_iff`, `edgeBoolToGraph`, `edgeBoolToGraph_adj_iff`,
  `edgeBoolToGraph_bijective`: canonical bijection between Boolean edge indicators on unordered
  pairs of distinct vertices and `SimpleGraph (Fin n)`.
- `indepEdgeGraphMeasure`: product Bernoulli distribution pushed forward to `SimpleGraph (Fin n)`.
- `edgeWeight`, `indepEdgeGraphMeasure_real_apply`, `sum_edgeWeight_prod_disjoint`,
  `iIndepFun_indepEdgeGraphMeasure_of_disjoint`: exact finite-sum probability formula,
  factorization over pairwise disjoint edge sets, and mutual independence (`iIndepFun`).
- `cliqueEdges`, `indepEdgeGraphMeasure_isClique_and_event`: exact conditioning on `G.IsClique σ`
  for any event determined by edges outside `cliqueEdges σ`.
- `binomial_lower_tail_chernoff`: multiplicative Chernoff lower-tail inequality for binomial sums.
-/

public section

namespace Papers.arxiv_2509_16171

open MeasureTheory ProbabilityTheory Finset

/-- Unordered pairs of distinct vertices on `Fin n`. -/
@[nolint defsWithUnderscore]
abbrev EdgeIdx (n : ℕ) := {e : Sym2 (Fin n) // ¬ e.IsDiag}

/-- An unordered pair `s(u, v)` is non-diagonal iff `u ≠ v`. -/
theorem not_isDiag_mk_iff {n : ℕ} {u v : Fin n} :
    ¬ (s(u, v) : Sym2 (Fin n)).IsDiag ↔ u ≠ v := by
  simp [Sym2.mk_isDiag_iff]

/-- Construct a `SimpleGraph (Fin n)` from Boolean indicators on unordered pairs of distinct
vertices. -/
@[nolint defsWithUnderscore]
def edgeBoolToGraph {n : ℕ} (ω : EdgeIdx n → Bool) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, ω ⟨s(u, v), not_isDiag_mk_iff.mpr h⟩ = true
  symm := ⟨fun u v ⟨h, hω⟩ ↦ ⟨h.symm, by simpa [Sym2.eq_swap] using hω⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization for `edgeBoolToGraph`. -/
theorem edgeBoolToGraph_adj_iff {n : ℕ} (ω : EdgeIdx n → Bool) (u v : Fin n) :
    (edgeBoolToGraph ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), not_isDiag_mk_iff.mpr h⟩ = true :=
  Iff.rfl

/-- Inverse map from `SimpleGraph (Fin n)` to Boolean edge indicators. -/
@[nolint defsWithUnderscore]
noncomputable def graphToEdgeBool {n : ℕ} (G : SimpleGraph (Fin n)) : EdgeIdx n → Bool :=
  fun e ↦ @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)

/-- `graphToEdgeBool` is a two-sided inverse to `edgeBoolToGraph`. -/
theorem edgeBoolToGraph_leftInverse {n : ℕ} :
    Function.LeftInverse (@graphToEdgeBool n) (@edgeBoolToGraph n) := by
  intro ω
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : u ≠ v := not_isDiag_mk_iff.mp he
    simp only [graphToEdgeBool, SimpleGraph.mem_edgeSet, edgeBoolToGraph_adj_iff]
    by_cases hω : ω ⟨s(u, v), he⟩ = true
    · simp [huv, hω]
    · have hfalse : ω ⟨s(u, v), he⟩ = false := Bool.eq_false_iff.mpr hω
      simp [huv, hfalse]

/-- `edgeBoolToGraph` is a right inverse to `graphToEdgeBool`. -/
theorem edgeBoolToGraph_rightInverse {n : ℕ} :
    Function.RightInverse (@graphToEdgeBool n) (@edgeBoolToGraph n) := by
  classical
  intro G
  ext u v
  simp only [edgeBoolToGraph_adj_iff, graphToEdgeBool, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨_, h⟩
    exact of_decide_eq_true h
  · intro hadj
    exact ⟨G.ne_of_adj hadj, decide_eq_true hadj⟩

/-- `edgeBoolToGraph` is a bijection between `EdgeIdx n → Bool` and `SimpleGraph (Fin n)`. -/
theorem edgeBoolToGraph_bijective (n : ℕ) :
    Function.Bijective (@edgeBoolToGraph n) :=
  ⟨edgeBoolToGraph_leftInverse.injective, edgeBoolToGraph_rightInverse.surjective⟩

/-- `edgeBoolToGraph` is measurable with respect to `SimpleGraph`'s measurable space. -/
theorem measurable_edgeBoolToGraph (n : ℕ) : Measurable (@edgeBoolToGraph n) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  exact Measurable.of_discrete

/-- Every set of graphs on `Fin n` is measurable (since `SimpleGraph (Fin n)` is finite and
generated by coordinate projections `Adj u v`). -/
theorem measurableSet_simpleGraph_fin {n : ℕ} (A : Set (SimpleGraph (Fin n))) :
    MeasurableSet A := by
  classical
  have hsing : ∀ G : SimpleGraph (Fin n), MeasurableSet ({G} : Set (SimpleGraph (Fin n))) := by
    intro G
    have heq : ({G} : Set (SimpleGraph (Fin n))) =
        ⋂ u : Fin n, ⋂ v : Fin n, {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} := by
      ext H
      simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      constructor
      · rintro rfl u v; rfl
      · intro h; ext u v; exact h u v
    rw [heq]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    have hm : Measurable (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) :=
      (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
    have hset : {H : SimpleGraph (Fin n) | H.Adj u v ↔ G.Adj u v} =
        (fun H : SimpleGraph (Fin n) ↦ H.Adj u v) ⁻¹' {p : Prop | p ↔ G.Adj u v} := rfl
    rw [hset]
    exact hm (MeasurableSet.of_discrete)
  have hunion : A = ⋃ G ∈ A.toFinite.toFinset, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  rw [hunion]
  exact Finset.measurableSet_biUnion _ fun G _ ↦ hsing G

/-- Product probability measure on Boolean edge indicators `EdgeIdx n → Bool` with independent
edge probabilities `prob : EdgeIdx n → Set.Icc (0 : ℝ) 1`. -/
@[nolint defsWithUnderscore]
noncomputable def indepEdgePiMeasure {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) : Measure (EdgeIdx n → Bool) :=
  Measure.pi fun e : EdgeIdx n ↦ ProbabilityTheory.bernoulliMeasure true false (prob e)

/-- `indepEdgePiMeasure` is a probability measure. -/
instance isProbabilityMeasure_indepEdgePiMeasure {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (indepEdgePiMeasure prob) := by
  unfold indepEdgePiMeasure
  infer_instance

/-- Independent-edge random graph distribution on `SimpleGraph (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def indepEdgeGraphMeasure {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) : Measure (SimpleGraph (Fin n)) :=
  Measure.map edgeBoolToGraph (indepEdgePiMeasure prob)

/-- `indepEdgeGraphMeasure` is a probability measure. -/
instance isProbabilityMeasure_indepEdgeGraphMeasure {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (indepEdgeGraphMeasure prob) := by
  constructor
  rw [indepEdgeGraphMeasure, Measure.map_apply (measurable_edgeBoolToGraph n) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

/-- Single-edge Bernoulli probability weight. -/
@[nolint defsWithUnderscore]
def singleEdgeWeight (p : Set.Icc (0 : ℝ) 1) (b : Bool) : ℝ :=
  if b then (p : ℝ) else 1 - (p : ℝ)

/-- `singleEdgeWeight` evaluated at `true`. -/
theorem singleEdgeWeight_true (p : Set.Icc (0 : ℝ) 1) :
    singleEdgeWeight p true = (p : ℝ) := by
  rfl

/-- `singleEdgeWeight` evaluated at `false`. -/
theorem singleEdgeWeight_false (p : Set.Icc (0 : ℝ) 1) :
    singleEdgeWeight p false = 1 - (p : ℝ) := by
  rfl

/-- `singleEdgeWeight` is nonnegative. -/
theorem singleEdgeWeight_nonneg (p : Set.Icc (0 : ℝ) 1) (b : Bool) :
    0 ≤ singleEdgeWeight p b := by
  cases b
  · simp only [singleEdgeWeight, Bool.false_eq_true, ↓reduceIte]; linarith [p.2.2]
  · simp only [singleEdgeWeight, ↓reduceIte]; exact p.2.1

/-- `singleEdgeWeight` sums to `1` over `Bool`. -/
theorem sum_singleEdgeWeight (p : Set.Icc (0 : ℝ) 1) :
    ∑ b : Bool, singleEdgeWeight p b = 1 := by
  simp [singleEdgeWeight]

/-- Exact probability weight of an edge configuration `ω : EdgeIdx n → Bool`. -/
@[nolint defsWithUnderscore]
def edgeWeight {n : ℕ} (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (ω : EdgeIdx n → Bool) : ℝ :=
  ∏ e : EdgeIdx n, singleEdgeWeight (prob e) (ω e)

/-- Product formula for `edgeWeight`. -/
theorem edgeWeight_eq {n : ℕ} (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (ω : EdgeIdx n → Bool) :
    edgeWeight prob ω = ∏ e : EdgeIdx n, singleEdgeWeight (prob e) (ω e) := by
  rfl

/-- `edgeWeight` is nonnegative. -/
theorem edgeWeight_nonneg {n : ℕ} (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1)
    (ω : EdgeIdx n → Bool) :
    0 ≤ edgeWeight prob ω :=
  Finset.prod_nonneg fun e _ ↦ singleEdgeWeight_nonneg (prob e) (ω e)

/-- Singleton real measure under `indepEdgePiMeasure` equals `edgeWeight`. -/
theorem indepEdgePiMeasure_real_singleton {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (ω : EdgeIdx n → Bool) :
    (indepEdgePiMeasure prob).real {ω} = edgeWeight prob ω := by
  have hpi : ({ω} : Set (EdgeIdx n → Bool)) = Set.univ.pi fun e ↦ ({ω e} : Set Bool) := by
    ext η
    simp [funext_iff]
  rw [measureReal_def, indepEdgePiMeasure, hpi, Measure.pi_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  cases h : ω e
  · rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem _
      (measurableSet_singleton false) (by simp) (by simp)]
    simp [singleEdgeWeight]
  · rw [← measureReal_def, ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem _
      (measurableSet_singleton true) (by simp) (by simp)]
    simp [singleEdgeWeight]

/-- Real measure of any event under `indepEdgePiMeasure` equals the finite sum of `edgeWeight`. -/
theorem indepEdgePiMeasure_real_apply {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (A : Set (EdgeIdx n → Bool))
    [DecidablePred (· ∈ A)] :
    (indepEdgePiMeasure prob).real A =
      ∑ ω ∈ Finset.univ.filter (· ∈ A), edgeWeight prob ω := by
  have hunion : A = ⋃ ω ∈ Finset.univ.filter (· ∈ A), ({ω} : Set (EdgeIdx n → Bool)) := by
    ext ω; simp
  conv_lhs => rw [hunion]
  rw [measureReal_biUnion_finset]
  · refine Finset.sum_congr rfl fun ω _ ↦ indepEdgePiMeasure_real_singleton prob ω
  · intro ω₁ _ ω₂ _ hne
    exact Set.disjoint_singleton.mpr hne
  · intro _ _; exact measurableSet_singleton _

/-- Real measure of any graph event under `indepEdgeGraphMeasure` pulls back to
`indepEdgePiMeasure`. -/
theorem indepEdgeGraphMeasure_real_apply {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (A : Set (SimpleGraph (Fin n))) :
    (indepEdgeGraphMeasure prob).real A =
      (indepEdgePiMeasure prob).real (edgeBoolToGraph ⁻¹' A) := by
  rw [measureReal_def, measureReal_def, indepEdgeGraphMeasure,
    Measure.map_apply (measurable_edgeBoolToGraph n) (measurableSet_simpleGraph_fin A)]

/-- Expectation under `indepEdgeGraphMeasure` equals the weighted sum of `edgeWeight`. -/
theorem integral_indepEdgeGraphMeasure {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (f : SimpleGraph (Fin n) → ℝ) :
    ∫ G, f G ∂(indepEdgeGraphMeasure prob) =
      ∑ ω : EdgeIdx n → Bool, edgeWeight prob ω * f (edgeBoolToGraph ω) := by
  have hm : AEStronglyMeasurable f (indepEdgeGraphMeasure prob) := by
    refine Measurable.aestronglyMeasurable ?_
    intro s _
    exact measurableSet_simpleGraph_fin (f ⁻¹' s)
  rw [indepEdgeGraphMeasure, integral_map (measurable_edgeBoolToGraph n).aemeasurable hm,
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [indepEdgePiMeasure_real_singleton, smul_eq_mul]

/-- Factoring a finite product sum over a subset `S : Finset (EdgeIdx n)` and its complement:
if `f` depends only on coordinates in `S` and `g` depends only on coordinates in `Sᶜ`, then
`\sum_\omega w(\omega) f(\omega|_S) g(\omega|_{S^c}) =
(\sum_{\omega_1} w_S(\omega_1) f(\omega_1)) (\sum_{\omega_2} w_{S^c}(\omega_2) g(\omega_2))`. -/
theorem sum_edgeWeight_mul_split {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (S : Finset (EdgeIdx n))
    (f : ({e : EdgeIdx n // e ∈ S} → Bool) → ℝ)
    (g : ({e : EdgeIdx n // e ∉ S} → Bool) → ℝ) :
    ∑ ω : EdgeIdx n → Bool,
        edgeWeight prob ω * f (fun e ↦ ω e.1) * g (fun e ↦ ω e.1) =
      (∑ ω₁ : {e : EdgeIdx n // e ∈ S} → Bool,
          (∏ e : {e : EdgeIdx n // e ∈ S}, singleEdgeWeight (prob e.1) (ω₁ e)) * f ω₁) *
      (∑ ω₂ : {e : EdgeIdx n // e ∉ S} → Bool,
          (∏ e : {e : EdgeIdx n // e ∉ S}, singleEdgeWeight (prob e.1) (ω₂ e)) * g ω₂) := by
  classical
  let equiv : (EdgeIdx n → Bool) ≃
      ({e : EdgeIdx n // e ∈ S} → Bool) × ({e : EdgeIdx n // e ∉ S} → Bool) :=
    { toFun := fun ω ↦ (fun e ↦ ω e.1, fun e ↦ ω e.1)
      invFun := fun p e ↦ if h : e ∈ S then p.1 ⟨e, h⟩ else p.2 ⟨e, h⟩
      left_inv := fun ω ↦ funext fun e ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun ⟨ω₁, ω₂⟩ ↦ Prod.ext
        (funext fun ⟨e, he⟩ ↦ by simp [he])
        (funext fun ⟨e, he⟩ ↦ by simp [he]) }
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type', ← Equiv.sum_comp equiv]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have hw : edgeWeight prob ω =
      (∏ e : {e : EdgeIdx n // e ∈ S}, singleEdgeWeight (prob e.1) (ω e.1)) *
      (∏ e : {e : EdgeIdx n // e ∉ S}, singleEdgeWeight (prob e.1) (ω e.1)) := by
    unfold edgeWeight
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S)]
    congr 1
    · refine (Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_).symm
      · intro e _; simp [e.2]
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
    · refine (Finset.prod_bij (fun e _ ↦ e.1) ?_ ?_ ?_ ?_).symm
      · intro e _; simp [e.2]
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro e he; exact ⟨⟨e, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, rfl⟩
      · intro _ _; rfl
  dsimp only [equiv, Equiv.coe_fn_mk]
  rw [hw]
  ring

/-- Marginal weight sum over any subset `S : Finset (EdgeIdx n)` equals `1`. -/
theorem sum_prod_singleEdgeWeight_eq_one {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (S : Finset (EdgeIdx n)) :
    ∑ ω : {e : EdgeIdx n // e ∈ S} → Bool,
      ∏ e : {e : EdgeIdx n // e ∈ S}, singleEdgeWeight (prob e.1) (ω e) = 1 := by
  classical
  have h := Fintype.prod_sum (fun (e : {e : EdgeIdx n // e ∈ S}) (b : Bool) ↦
    singleEdgeWeight (prob e.1) b)
  rw [← h]
  refine Finset.prod_eq_one fun e _ ↦ sum_singleEdgeWeight (prob e.1)

/-- Marginal weight sum over the complement of `S` equals `1`. -/
theorem sum_prod_singleEdgeWeight_compl_eq_one {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (S : Finset (EdgeIdx n)) :
    ∑ ω : {e : EdgeIdx n // e ∉ S} → Bool,
      ∏ e : {e : EdgeIdx n // e ∉ S}, singleEdgeWeight (prob e.1) (ω e) = 1 := by
  classical
  have h := Fintype.prod_sum (fun (e : {e : EdgeIdx n // e ∉ S}) (b : Bool) ↦
    singleEdgeWeight (prob e.1) b)
  rw [← h]
  refine Finset.prod_eq_one fun e _ ↦ sum_singleEdgeWeight (prob e.1)

/-- Set of unordered pairs of distinct vertices inside a vertex subset `σ : Finset (Fin n)`. -/
@[nolint defsWithUnderscore]
def cliqueEdges {n : ℕ} (σ : Finset (Fin n)) : Finset (EdgeIdx n) :=
  Finset.univ.filter fun e : EdgeIdx n ↦ ∀ v ∈ e.1, v ∈ σ

/-- Membership characterization for `cliqueEdges`. -/
theorem mem_cliqueEdges_iff {n : ℕ} {σ : Finset (Fin n)} {e : EdgeIdx n} :
    e ∈ cliqueEdges σ ↔ ∀ v ∈ e.1, v ∈ σ := by
  simp [cliqueEdges]

/-- Finite union bound for `Measure.real` indexed by a `Finset`. -/
theorem measureReal_finset_biUnion_le {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.set_biUnion_insert]
    exact (measureReal_union_le _ _).trans (add_le_add le_rfl ih)

/-- `edgeBoolToGraph ω` makes `σ` a clique iff every edge in `cliqueEdges σ` is `true`. -/
theorem isClique_edgeBoolToGraph_iff {n : ℕ} (ω : EdgeIdx n → Bool) (σ : Finset (Fin n)) :
    (edgeBoolToGraph ω).IsClique (σ : Set (Fin n)) ↔
      ∀ e ∈ cliqueEdges σ, ω e = true := by
  constructor
  · intro hcl e he
    rcases e with ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := not_isDiag_mk_iff.mp hnd
      have hmem := (Finset.mem_filter.mp he).2
      have hu : u ∈ σ := hmem u (Sym2.mem_mk_left u v)
      have hv : v ∈ σ := hmem v (Sym2.mem_mk_right u v)
      exact (hcl hu hv huv).2
  · intro hall u hu v hv huv
    refine ⟨huv, hall ⟨s(u, v), not_isDiag_mk_iff.mpr huv⟩ ?_⟩
    rw [cliqueEdges, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hu
    · exact hv

/-- Cardinality of `cliqueEdges σ` is `σ.card.choose 2`. -/
theorem card_cliqueEdges {n : ℕ} (σ : Finset (Fin n)) :
    (cliqueEdges σ).card = σ.card.choose 2 := by
  classical
  rw [← Finset.card_powersetCard 2 σ]
  refine Finset.card_bij
    (fun (e : EdgeIdx n) _ ↦ Finset.univ.filter fun v : Fin n ↦ v ∈ e.1)
    ?_ ?_ ?_
  · intro ⟨e, hnd⟩ he
    rw [Finset.mem_powersetCard]
    induction e using Sym2.ind with
    | _ u v =>
      have hmem := (Finset.mem_filter.mp he).2
      have huv : u ≠ v := not_isDiag_mk_iff.mp hnd
      have hpair : (Finset.univ.filter fun w : Fin n ↦ w ∈ s(u, v)) = {u, v} := by
        ext w; simp [Sym2.mem_iff]
      dsimp only at hmem ⊢
      rw [hpair]
      refine ⟨?_, Finset.card_pair huv⟩
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hwu | hwv
      · rw [hwu]; exact hmem u (Sym2.mem_mk_left u v)
      · rw [hwv]; exact hmem v (Sym2.mem_mk_right u v)
  · intro ⟨e₁, hnd₁⟩ _ ⟨e₂, hnd₂⟩ _ hEq
    apply Subtype.ext
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        dsimp only at hEq ⊢
        have h1 : u₁ ∈ s(u₂, v₂) := by
          have : u₁ ∈ Finset.univ.filter (fun w : Fin n ↦ w ∈ s(u₁, v₁)) := by simp
          rw [hEq] at this
          exact (Finset.mem_filter.mp this).2
        have h2 : v₁ ∈ s(u₂, v₂) := by
          have : v₁ ∈ Finset.univ.filter (fun w : Fin n ↦ w ∈ s(u₁, v₁)) := by simp
          rw [hEq] at this
          exact (Finset.mem_filter.mp this).2
        have hne1 : u₁ ≠ v₁ := not_isDiag_mk_iff.mp hnd₁
        rcases Sym2.mem_iff.mp h1 with rfl | rfl <;> rcases Sym2.mem_iff.mp h2 with h2' | h2'
        · exact absurd h2'.symm hne1
        · rw [h2']
        · rw [h2', Sym2.eq_swap]
        · exact absurd h2'.symm hne1
  · intro s hs
    rw [Finset.mem_powersetCard] at hs
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hs.2
    refine ⟨⟨s(u, v), not_isDiag_mk_iff.mpr huv⟩, ?_, ?_⟩
    · rw [cliqueEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, fun w hw ↦ ?_⟩
      rcases Sym2.mem_iff.mp hw with rfl | rfl
      · exact hs.1 (by simp)
      · exact hs.1 (by simp)
    · ext w; simp [Sym2.mem_iff]

/-- Exact probability that `σ` is a clique in `indepEdgeGraphMeasure prob`. -/
theorem indepEdgeGraphMeasure_isClique {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (σ : Finset (Fin n)) :
    (indepEdgeGraphMeasure prob).real {G : SimpleGraph (Fin n) | G.IsClique (σ : Set (Fin n))} =
      ∏ e ∈ cliqueEdges σ, (prob e : ℝ) := by
  classical
  rw [indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply]
  let f : ({e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool) → ℝ :=
    fun ω₁ ↦ if ∀ e, ω₁ e = true then 1 else 0
  have hsum :
      ∑ ω ∈ Finset.univ.filter (· ∈ edgeBoolToGraph ⁻¹'
          {G : SimpleGraph (Fin n) | G.IsClique (σ : Set (Fin n))}), edgeWeight prob ω =
        ∑ ω : EdgeIdx n → Bool, edgeWeight prob ω * f (fun e ↦ ω e.1) * (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, isClique_edgeBoolToGraph_iff, mul_one, f]
    by_cases h1 : ∀ e ∈ cliqueEdges σ, ω e = true
    · have h2 : ∀ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, ω e.1 = true := fun e ↦ h1 e.1 e.2
      simp only [eq_true h1, eq_true h2, ↓reduceIte, mul_one]
    · have h2 : ¬ ∀ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, ω e.1 = true :=
        fun h ↦ h1 fun e he ↦ h ⟨e, he⟩
      simp only [h1, h2, ↓reduceIte, mul_zero]
  rw [hsum, sum_edgeWeight_mul_split prob (cliqueEdges σ) f (fun _ ↦ 1),
    show (∑ ω₂ : {e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool,
        (∏ e : {e : EdgeIdx n // e ∉ cliqueEdges σ}, singleEdgeWeight (prob e.1) (ω₂ e)) * 1) =
        1 by
      simp_rw [mul_one]
      exact sum_prod_singleEdgeWeight_compl_eq_one prob (cliqueEdges σ),
    mul_one]
  have honly :
      ∑ ω₁ : {e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool,
          (∏ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, singleEdgeWeight (prob e.1) (ω₁ e)) *
            f ω₁ =
        ∏ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, (prob e.1 : ℝ) := by
    rw [Finset.sum_eq_single (fun _ ↦ true)]
    · dsimp only [f]
      simp only [implies_true, ↓reduceIte, mul_one, singleEdgeWeight]
    · intro ω₁ _ hne
      have hnot : ¬ ∀ e, ω₁ e = true := fun h ↦ hne (funext h)
      dsimp only [f]
      simp only [hnot, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [honly]
  exact Finset.prod_coe_sort (cliqueEdges σ) (fun e ↦ (prob e : ℝ))

/-- Exact joint probability of `{G.IsClique σ}` and any event `B` determined solely by edges
outside `cliqueEdges σ`: they are independent, so `Pr[IsClique σ ∧ B] = Pr[IsClique σ] * Pr[B]`. -/
theorem indepEdgeGraphMeasure_isClique_and_compl {n : ℕ}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1) (σ : Finset (Fin n))
    (B : Set (SimpleGraph (Fin n)))
    (hB : ∃ P : ({e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool) → Prop,
      ∀ ω : EdgeIdx n → Bool, edgeBoolToGraph ω ∈ B ↔ P (fun e ↦ ω e.1)) :
    (indepEdgeGraphMeasure prob).real
        ({G : SimpleGraph (Fin n) | G.IsClique (σ : Set (Fin n))} ∩ B) =
      (∏ e ∈ cliqueEdges σ, (prob e : ℝ)) * (indepEdgeGraphMeasure prob).real B := by
  classical
  obtain ⟨P, hP⟩ := hB
  let f : ({e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool) → ℝ :=
    fun ω₁ ↦ if ∀ e, ω₁ e = true then 1 else 0
  let g : ({e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool) → ℝ :=
    fun ω₂ ↦ if P ω₂ then 1 else 0
  have hB_val : (indepEdgeGraphMeasure prob).real B =
      ∑ ω₂ : {e : EdgeIdx n // e ∉ cliqueEdges σ} → Bool,
        (∏ e : {e : EdgeIdx n // e ∉ cliqueEdges σ},
          singleEdgeWeight (prob e.1) (ω₂ e)) * g ω₂ := by
    rw [indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply, Finset.sum_filter]
    have hrew :
        ∑ ω : EdgeIdx n → Bool,
            (if ω ∈ edgeBoolToGraph ⁻¹' B then edgeWeight prob ω else 0) =
          ∑ ω : EdgeIdx n → Bool, edgeWeight prob ω * (1 : ℝ) * g (fun e ↦ ω e.1) := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      simp only [Set.mem_preimage, hP ω, g, mul_one]
      split_ifs <;> ring
    rw [hrew, sum_edgeWeight_mul_split prob (cliqueEdges σ) (fun _ ↦ 1) g]
    have h1 : (∑ ω₁ : {e : EdgeIdx n // e ∈ cliqueEdges σ} → Bool,
        (∏ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, singleEdgeWeight (prob e.1) (ω₁ e)) * 1) =
        1 := by
      simp_rw [mul_one]
      exact sum_prod_singleEdgeWeight_eq_one prob (cliqueEdges σ)
    rw [h1, one_mul]
  rw [hB_val, indepEdgeGraphMeasure_real_apply, indepEdgePiMeasure_real_apply, Finset.sum_filter]
  have hrew :
      ∑ ω : EdgeIdx n → Bool,
          (if ω ∈ edgeBoolToGraph ⁻¹' ({G | G.IsClique (σ : Set (Fin n))} ∩ B) then
            edgeWeight prob ω else 0) =
        ∑ ω : EdgeIdx n → Bool,
          edgeWeight prob ω * f (fun e ↦ ω e.1) * g (fun e ↦ ω e.1) := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_ofPred_eq, isClique_edgeBoolToGraph_iff,
      hP ω, f, g]
    by_cases h1 : ∀ e ∈ cliqueEdges σ, ω e = true
    · have h1' : ∀ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, ω e.1 = true := fun e ↦ h1 e.1 e.2
      by_cases h2 : P (fun e ↦ ω e.1)
      · simp only [eq_true h1, eq_true h1', h2, and_self, ↓reduceIte, mul_one]
      · simp only [h1', h2, and_false, ↓reduceIte, mul_zero]
    · have h1' : ¬ ∀ e : {e : EdgeIdx n // e ∈ cliqueEdges σ}, ω e.1 = true :=
        fun h ↦ h1 fun e he ↦ h ⟨e, he⟩
      by_cases h2 : P (fun e ↦ ω e.1)
      · simp only [h1, h1', h2, false_and, ↓reduceIte, mul_zero, zero_mul]
      · simp only [h1, h1', h2, false_and, ↓reduceIte, mul_zero]
  rw [hrew, sum_edgeWeight_mul_split prob (cliqueEdges σ) f g]
  congr 1
  rw [Finset.sum_eq_single (fun _ ↦ true)]
  · dsimp only [f]
    simp only [implies_true, ↓reduceIte, mul_one, singleEdgeWeight]
    exact Finset.prod_coe_sort (cliqueEdges σ) (fun e ↦ (prob e : ℝ))
  · intro ω₁ _ hne
    have hnot : ¬ ∀ e, ω₁ e = true := fun h ↦ hne (funext h)
    dsimp only [f]
    simp only [hnot, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Mutual independence of functions depending on pairwise disjoint edge subsets under
`indepEdgePiMeasure`. -/
theorem iIndepFun_indepEdgePiMeasure_of_disjoint {n : ℕ} {ι : Type*}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1)
    (E : ι → Finset (EdgeIdx n)) (hdisj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (f : ∀ i, ({e : EdgeIdx n // e ∈ E i} → Bool) → β i) :
    iIndepFun (fun i (ω : EdgeIdx n → Bool) ↦ f i (fun e ↦ ω e.1)) (indepEdgePiMeasure prob) := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets _
  have hreal :
      ∀ T : Finset ι,
        (indepEdgePiMeasure prob).real
            (⋂ i ∈ T, (fun ω : EdgeIdx n → Bool ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i) =
          ∏ i ∈ T, (indepEdgePiMeasure prob).real
            ((fun ω : EdgeIdx n → Bool ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i) := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      have hdisj_a : ∀ i ∈ s, Disjoint (E a) (E i) :=
        fun i hi ↦ hdisj (fun h ↦ ha (h ▸ hi))
      have hcompl : ∀ i ∈ s, ∀ e ∈ E i, e ∉ E a :=
        fun i hi e he ↦ Finset.disjoint_right.mp (hdisj_a i hi) he
      let fa : ({e : EdgeIdx n // e ∈ E a} → Bool) → ℝ :=
        fun ω₁ ↦ if f a ω₁ ∈ sets a then 1 else 0
      let gs : ({e : EdgeIdx n // e ∉ E a} → Bool) → ℝ :=
        fun ω₂ ↦
          if ∀ (i : ι) (hi : i ∈ s), f i (fun e ↦ ω₂ ⟨e.1, hcompl i hi e.1 e.2⟩) ∈ sets i
          then 1 else 0
      have hlhs :
          (indepEdgePiMeasure prob).real
              (⋂ i ∈ insert a s, (fun ω ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i) =
            ∑ ω : EdgeIdx n → Bool,
              edgeWeight prob ω * fa (fun e ↦ ω e.1) * gs (fun e ↦ ω e.1) := by
        rw [indepEdgePiMeasure_real_apply, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        simp only [Set.mem_iInter, Set.mem_preimage, Finset.mem_insert, forall_eq_or_imp, fa, gs]
        by_cases h1 : f a (fun e ↦ ω e.1) ∈ sets a <;>
        by_cases h2 : ∀ (i : ι) (_ : i ∈ s), f i (fun e ↦ ω e.1) ∈ sets i <;>
        simp [h1, h2]
      have ha_val :
          (indepEdgePiMeasure prob).real ((fun ω ↦ f a (fun e ↦ ω e.1)) ⁻¹' sets a) =
            ∑ ω₁ : {e : EdgeIdx n // e ∈ E a} → Bool,
              (∏ e : {e : EdgeIdx n // e ∈ E a}, singleEdgeWeight (prob e.1) (ω₁ e)) * fa ω₁ := by
        rw [indepEdgePiMeasure_real_apply, Finset.sum_filter]
        have hrew :
            ∑ ω : EdgeIdx n → Bool,
                (if ω ∈ (fun ω ↦ f a (fun e ↦ ω e.1)) ⁻¹' sets a then edgeWeight prob ω else 0) =
              ∑ ω : EdgeIdx n → Bool, edgeWeight prob ω * fa (fun e ↦ ω e.1) * (1 : ℝ) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [Set.mem_preimage, fa, mul_one]
          split_ifs <;> ring
        rw [hrew, sum_edgeWeight_mul_split prob (E a) fa (fun _ ↦ 1)]
        have h1 : (∑ ω₂ : {e : EdgeIdx n // e ∉ E a} → Bool,
            (∏ e : {e : EdgeIdx n // e ∉ E a}, singleEdgeWeight (prob e.1) (ω₂ e)) * 1) = 1 := by
          simp_rw [mul_one]
          exact sum_prod_singleEdgeWeight_compl_eq_one prob (E a)
        rw [h1, mul_one]
      have hs_val :
          (indepEdgePiMeasure prob).real (⋂ i ∈ s, (fun ω ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i) =
            ∑ ω₂ : {e : EdgeIdx n // e ∉ E a} → Bool,
              (∏ e : {e : EdgeIdx n // e ∉ E a}, singleEdgeWeight (prob e.1) (ω₂ e)) * gs ω₂ := by
        rw [indepEdgePiMeasure_real_apply, Finset.sum_filter]
        have hrew :
            ∑ ω : EdgeIdx n → Bool,
                (if ω ∈ ⋂ i ∈ s, (fun ω ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i then
                  edgeWeight prob ω else 0) =
              ∑ ω : EdgeIdx n → Bool, edgeWeight prob ω * (1 : ℝ) * gs (fun e ↦ ω e.1) := by
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          simp only [Set.mem_iInter, Set.mem_preimage, gs, mul_one]
          split_ifs <;> ring
        rw [hrew, sum_edgeWeight_mul_split prob (E a) (fun _ ↦ 1) gs]
        have h1 : (∑ ω₁ : {e : EdgeIdx n // e ∈ E a} → Bool,
            (∏ e : {e : EdgeIdx n // e ∈ E a}, singleEdgeWeight (prob e.1) (ω₁ e)) * 1) = 1 := by
          simp_rw [mul_one]
          exact sum_prod_singleEdgeWeight_eq_one prob (E a)
        rw [h1, one_mul]
      rw [hlhs, sum_edgeWeight_mul_split prob (E a) fa gs, ← ha_val, ← hs_val, ih,
        Finset.prod_insert ha]
  have hfin1 : (indepEdgePiMeasure prob)
      (⋂ i ∈ S, (fun ω : EdgeIdx n → Bool ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i) ≠ ⊤ :=
    measure_ne_top _ _
  have hfin2 : (∏ i ∈ S, (indepEdgePiMeasure prob)
      ((fun ω : EdgeIdx n → Bool ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i)) ≠ ⊤ :=
    ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _
  rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, ENNReal.toReal_prod]
  exact hreal S

/-- Mutual independence on `SimpleGraph (Fin n)` under `indepEdgeGraphMeasure` for functions
depending on pairwise disjoint edge subsets. -/
theorem iIndepFun_indepEdgeGraphMeasure_of_disjoint {n : ℕ} {ι : Type*}
    (prob : EdgeIdx n → Set.Icc (0 : ℝ) 1)
    (E : ι → Finset (EdgeIdx n)) (hdisj : Pairwise fun i j ↦ Disjoint (E i) (E j))
    {β : ι → Type*} [∀ i, MeasurableSpace (β i)]
    (g : ∀ i, SimpleGraph (Fin n) → β i)
    (hdep : ∀ i, ∃ f : ({e : EdgeIdx n // e ∈ E i} → Bool) → β i,
      ∀ ω : EdgeIdx n → Bool, g i (edgeBoolToGraph ω) = f (fun e ↦ ω e.1)) :
    iIndepFun g (indepEdgeGraphMeasure prob) := by
  choose f hf using hdep
  have hpi := iIndepFun_indepEdgePiMeasure_of_disjoint prob E hdisj f
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hpi ⊢
  intro S sets hsets
  have hpre : ∀ i, edgeBoolToGraph ⁻¹' (g i ⁻¹' sets i) =
      (fun ω : EdgeIdx n → Bool ↦ f i (fun e ↦ ω e.1)) ⁻¹' sets i := by
    intro i; ext ω; simp [hf i ω]
  rw [indepEdgeGraphMeasure,
    Measure.map_apply (measurable_edgeBoolToGraph n) (measurableSet_simpleGraph_fin _)]
  simp_rw [Set.preimage_iInter, hpre]
  rw [hpi S hsets]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.map_apply (measurable_edgeBoolToGraph n) (measurableSet_simpleGraph_fin _), hpre]

/-! ### Multiplicative Chernoff Lower Tail for Binomial Sums -/

/-- Multiplicative Chernoff lower-tail inequality for binomial sums: for all `m : ℕ`,
`q ∈ [0, 1]`, and `δ ≥ 0`,
`\sum_{i \le (1-\delta) m q} \binom{m}{i} q^i (1-q)^{m-i} \le \exp(-\delta^2 m q / 2)`. -/
theorem binomial_lower_tail_chernoff (m : ℕ) {q δ : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ0 : 0 ≤ δ) :
    ∑ i ∈ Finset.range (m + 1),
        (if (i : ℝ) ≤ (1 - δ) * ((m : ℝ) * q) then
          (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) else 0) ≤
      Real.exp (-(δ ^ 2 * ((m : ℝ) * q) / 2)) := by
  -- Exponential Markov at `t = δ ≥ 0`.
  have hmarkov :
      ∑ i ∈ Finset.range (m + 1),
          (if (i : ℝ) ≤ (1 - δ) * ((m : ℝ) * q) then
            (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) else 0) ≤
        Real.exp (δ * ((1 - δ) * ((m : ℝ) * q))) * (1 - q + q * Real.exp (-δ)) ^ m := by
    have hbinom :
        (1 - q + q * Real.exp (-δ)) ^ m =
          ∑ i ∈ Finset.range (m + 1),
            (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) * Real.exp (-(δ * (i : ℝ))) := by
      have h := add_pow (q * Real.exp (-δ)) (1 - q) m
      rw [add_comm (1 - q) (q * Real.exp (-δ)), h]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mul_pow, ← Real.exp_nat_mul]
      have hexp : (i : ℝ) * (-δ) = -(δ * (i : ℝ)) := by ring
      rw [hexp]; ring
    rw [hbinom, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hwt_nn : 0 ≤ (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq0 _)) (pow_nonneg (by linarith) _)
    split_ifs with hi
    · have hexp_ge : (1 : ℝ) ≤ Real.exp (δ * ((1 - δ) * ((m : ℝ) * q))) *
          Real.exp (-(δ * (i : ℝ))) := by
        rw [← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc
        (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i)
          = (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) * 1 := (mul_one _).symm
        _ ≤ (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) *
              (Real.exp (δ * ((1 - δ) * ((m : ℝ) * q))) * Real.exp (-(δ * (i : ℝ)))) :=
            mul_le_mul_of_nonneg_left hexp_ge hwt_nn
        _ = Real.exp (δ * ((1 - δ) * ((m : ℝ) * q))) *
              ((m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) * Real.exp (-(δ * (i : ℝ)))) := by
            ring
    · exact mul_nonneg (Real.exp_nonneg _) (mul_nonneg hwt_nn (Real.exp_nonneg _))
  -- Elementary algebraic bound: for `δ ≥ 0`, `exp(-δ) ≤ 1 - δ + δ^2 / 2`.
  have hexp_quad : Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 := by
    have hsum : 1 + δ + δ ^ 2 / 2 ≤ Real.exp δ := by
      have h := Real.sum_le_exp_of_nonneg hδ0 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hpos1 : 0 < 1 + δ + δ ^ 2 / 2 := by nlinarith [sq_nonneg δ]
    have hprod : (1 : ℝ) ≤ (1 + δ + δ ^ 2 / 2) * (1 - δ + δ ^ 2 / 2) := by
      have h4 : 0 ≤ δ ^ 4 / 4 := by positivity
      linarith [show (1 + δ + δ ^ 2 / 2) * (1 - δ + δ ^ 2 / 2) = 1 + δ ^ 4 / 4 by ring]
    have hinv1 : (Real.exp δ)⁻¹ ≤ (1 + δ + δ ^ 2 / 2)⁻¹ :=
      inv_anti₀ hpos1 hsum
    have hinv2 : (1 + δ + δ ^ 2 / 2)⁻¹ ≤ 1 - δ + δ ^ 2 / 2 := by
      rw [inv_le_iff_one_le_mul₀' hpos1]
      exact hprod
    rw [Real.exp_neg]
    exact hinv1.trans hinv2
  have hmgf : (1 - q + q * Real.exp (-δ)) ^ m ≤
      Real.exp (((-δ + δ ^ 2 / 2) * ((m : ℝ) * q))) := by
    have hbase_nn : 0 ≤ 1 - q + q * Real.exp (-δ) := by
      have : 0 ≤ q * Real.exp (-δ) := mul_nonneg hq0 (Real.exp_nonneg _)
      linarith
    have hbase_le : 1 - q + q * Real.exp (-δ) ≤ Real.exp (q * (-δ + δ ^ 2 / 2)) := by
      have h1 : 1 - q + q * Real.exp (-δ) ≤ 1 + q * (-δ + δ ^ 2 / 2) := by nlinarith
      exact h1.trans (by linarith [Real.add_one_le_exp (q * (-δ + δ ^ 2 / 2))])
    calc
      (1 - q + q * Real.exp (-δ)) ^ m
        ≤ (Real.exp (q * (-δ + δ ^ 2 / 2))) ^ m := pow_le_pow_left₀ hbase_nn hbase_le m
      _ = Real.exp ((-δ + δ ^ 2 / 2) * ((m : ℝ) * q)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  calc
    ∑ i ∈ Finset.range (m + 1),
        (if (i : ℝ) ≤ (1 - δ) * ((m : ℝ) * q) then
          (m.choose i : ℝ) * q ^ i * (1 - q) ^ (m - i) else 0)
      ≤ Real.exp (δ * ((1 - δ) * ((m : ℝ) * q))) * (1 - q + q * Real.exp (-δ)) ^ m := hmarkov
    _ ≤ Real.exp (δ * ((1 - δ) * ((m : ℝ) * q))) *
          Real.exp ((-δ + δ ^ 2 / 2) * ((m : ℝ) * q)) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (-(δ ^ 2 * ((m : ℝ) * q) / 2)) := by
        rw [← Real.exp_add]; congr 1; ring

end Papers.arxiv_2509_16171
