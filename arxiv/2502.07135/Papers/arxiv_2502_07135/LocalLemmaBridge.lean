module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Galanis, Leslie Ann Goldberg,
   Xusheng Zhang, "One-Shot Learning for k-SAT", arXiv:2502.07135,
   https://arxiv.org/abs/2502.07135, DOI: https://doi.org/10.1016/j.ic.2025.105385. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07135.Defs
public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import PaperLib.Probability.Percolation.BernoulliProduct

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lovász Local Lemma Bridge, Flippability Lower Bound, and Bernoulli MGF Helpers

Connects `gibbsEventProb` to `bernoulliHomMeasure` and `LovaszLocalLemma`, using standard Lean
axioms only.

## Main declarations

- `Papers.arxiv_2502_07135.sigmoidUnit`, `bernoulliHomMeasure_real_singleton_eq_gibbsWeight`,
  `gibbsEventProb_eq_div_satisfies`, `clauseUnsatEvent`, `clauseDepDigraph`,
  `isEventDependencyDigraph_clauseUnsatEvent`, `card_outNeighborFinsetIn_clauseDepDigraph_le`,
  `bernoulliHomMeasure_real_clauseUnsatEvent_le`
- `Papers.arxiv_2502_07135.lem_LLL_GJL19_sat`, `lem_LLL_GJL19_translate` (`Lemma 26, [GJL19]`)
- `Papers.arxiv_2502_07135.nbrVars`, `KSATFormula.IsLocallyFlippable`, `lem_flippable_sat`,
  `lem_flippable`, `lll_satisfies_lower_bound`
- `Papers.arxiv_2502_07135.bernoulliHomMeasure_mgf_falseCount`,
  `bernoulliHomMeasure_real_falseCount_ge_le`, `bernoulliHomMeasure_mgf_trueCount`,
  `bernoulliHomMeasure_real_trueCount_ge_le`

## Source correspondence

- `arxiv_sub3.tex`: `§2.2`.
-/

public section

namespace Papers.arxiv_2502_07135

open Finset MeasureTheory ProbabilityTheory BooleanFunction TauCeti.Probability

/-! ### 1. Product Bernoulli Measure and Weighted $k$-SAT Gibbs Measure -/

/-- Marginal Bernoulli probability $e^\beta / (e^\beta + 1) \in [0, 1]$. -/
noncomputable def sigmoidUnit (β : ℝ) : unitInterval :=
  ⟨Real.exp β / (Real.exp β + 1), div_nonneg (Real.exp_pos β).le (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩

/-- Definitional unfolding of `sigmoidUnit`. -/
lemma sigmoidUnit_def (β : ℝ) : sigmoidUnit β = ⟨Real.exp β / (Real.exp β + 1),
    div_nonneg (Real.exp_pos β).le (by positivity),
    (div_le_one (by positivity)).mpr (by linarith)⟩ := by rfl

/-- Coercion of `sigmoidUnit β` to `ℝ`. -/
@[simp] lemma sigmoidUnit_coe (β : ℝ) :
    (sigmoidUnit β : ℝ) = Real.exp β / (Real.exp β + 1) := by rfl

/-- Complement `1 - (sigmoidUnit β : ℝ) = 1 / (Real.exp β + 1)`. -/
lemma one_sub_sigmoidUnit_coe (β : ℝ) :
    1 - (sigmoidUnit β : ℝ) = 1 / (Real.exp β + 1) := by
  rw [sigmoidUnit_coe]; field_simp [(show Real.exp β + 1 ≠ 0 by positivity)]; ring

/-- `max (sigmoidUnit β : ℝ) (1 - (sigmoidUnit β : ℝ))` equals `e^|β| / (e^|β| + 1)`. -/
lemma max_sigmoidUnit_eq (β : ℝ) :
    max (sigmoidUnit β : ℝ) (1 - (sigmoidUnit β : ℝ)) = Real.exp |β| / (Real.exp |β| + 1) := by
  have hneg : 1 - (sigmoidUnit β : ℝ) = (sigmoidUnit (-β) : ℝ) := by
    rw [one_sub_sigmoidUnit_coe, sigmoidUnit_coe, Real.exp_neg]
    field_simp [(Real.exp_pos β).ne']; ring
  have hmono {a b : ℝ} (hab : a ≤ b) : (sigmoidUnit a : ℝ) ≤ (sigmoidUnit b : ℝ) := by
    rw [sigmoidUnit_coe, sigmoidUnit_coe, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [Real.exp_le_exp.mpr hab]
  rw [hneg]; refine le_antisymm (max_le (hmono (le_abs_self β)) (hmono (neg_le_abs β))) ?_
  rcases le_total 0 β with hβ | hβ <;> simp [hβ, abs_of_nonneg, abs_of_nonpos]

/-- Rewriting `(e^|β| / (e^|β| + 1)) ^ k` as `(1 + e^(-|β|)) ^ (-(k : ℝ))`. -/
lemma exp_abs_div_add_one_pow_eq (β : ℝ) (k : ℕ) :
    (Real.exp |β| / (Real.exp |β| + 1)) ^ k = (1 + Real.exp (-|β|)) ^ (-(k : ℝ)) := by
  rw [show Real.exp |β| / (Real.exp |β| + 1) = (1 + Real.exp (-|β|))⁻¹ by
    rw [Real.exp_neg, eq_comm, inv_eq_iff_eq_inv, inv_div]; field_simp [(Real.exp_pos |β|).ne'],
    ← Real.rpow_natCast _ k, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]

/-- Finite-volume sum formula for `bernoulliHomMeasure (Fin n) p`. -/
lemma bernoulliHomMeasure_real_eq_sum {n : ℕ} (p : unitInterval) (A : Set (Fin n → Bool)) :
    (bernoulliHomMeasure (Fin n) p).real A =
      ∑ σ : Fin n → Bool, A.indicator (fun τ ↦ (bernoulliHomMeasure (Fin n) p).real {τ}) σ := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_apply, tsum_fintype]
  exact sum_congr rfl fun τ _ ↦ by
    by_cases hτ : τ ∈ A <;> simp [hτ, bernoulliProdMeasure_real_singleton]

/-- Singleton probability under `bernoulliHomMeasure (Fin n) (sigmoidUnit β)` via `gibbsWeight`. -/
theorem bernoulliHomMeasure_real_singleton_eq_gibbsWeight {n : ℕ} (β : ℝ) (σ : Fin n → Bool) :
    (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real {σ} =
      gibbsWeight β σ / (Real.exp β + 1) ^ n := by
  rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton]
  have hterm (i : Fin n) : (if σ i = true then (sigmoidUnit β : ℝ) else 1 - (sigmoidUnit β : ℝ)) =
      (if σ i = true then Real.exp β else 1) / (Real.exp β + 1) := by
    cases σ i <;> [rw [one_sub_sigmoidUnit_coe, one_div]; rw [sigmoidUnit_coe]] <;> simp
  simp_rw [hterm, prod_div_distrib, prod_const, card_univ, Fintype.card_fin]
  congr 1; rw [prod_ite, prod_const, prod_const_one, mul_one, ← trueCount_def,
    ← Real.exp_nat_mul, mul_comm, gibbsWeight_def]

/-- Exact formula for `(bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real {σ | Φ.Satisfies σ}`. -/
lemma bernoulliHomMeasure_real_satisfies_eq {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ) :
    (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real {σ | Φ.Satisfies σ} =
      gibbsPartition Φ β / (Real.exp β + 1) ^ n := by
  rw [bernoulliHomMeasure_real_eq_sum, gibbsPartition_def, sum_div]
  refine sum_congr rfl fun σ _ ↦ ?_; by_cases hσ : Φ.Satisfies σ
  · rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hσ),
      bernoulliHomMeasure_real_singleton_eq_gibbsWeight]; split_ifs; rfl
  · rw [Set.indicator_of_notMem fun h ↦ hσ (Set.mem_ofPred_eq.mp h)]; split_ifs; simp

/-- Restricting an event inside `gibbsEventProb` to satisfying assignments leaves it unchanged. -/
lemma gibbsEventProb_inter_satisfies {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    (E : Set (Fin n → Bool)) :
    gibbsEventProb Φ β (E ∩ {σ | Φ.Satisfies σ}) = gibbsEventProb Φ β E := by
  classical
  rw [gibbsEventProb_def, gibbsEventProb_def]; refine sum_congr rfl fun σ _ ↦ ?_
  by_cases hσ : Φ.Satisfies σ <;> [split_ifs <;> simp_all;
    (rw [gibbsProb_of_not_satisfies hσ]; split_ifs <;> rfl)]

/-- Positivity of `(bernoulliHomMeasure (Fin n) p).real {σ | Φ.Satisfies σ}` gives `Satisfiable`. -/
lemma isSatisfiable_of_bernoulliHomMeasure_real_satisfies_pos {n k : ℕ} {Φ : KSATFormula n k}
    {p : unitInterval} (hpos : 0 < (bernoulliHomMeasure (Fin n) p).real {σ | Φ.Satisfies σ}) :
    Φ.IsSatisfiable := by
  by_contra hns; rw [Set.eq_empty_iff_forall_notMem.mpr fun σ h ↦ hns
    (KSATFormula.isSatisfiable_iff.mpr ⟨σ, Set.mem_ofPred_eq.mp h⟩), measureReal_empty] at hpos
  exact lt_irrefl 0 hpos

/-- Conditioning `bernoulliHomMeasure (Fin n) (sigmoidUnit β)` on `{σ | Φ.Satisfies σ}` recovers
`gibbsEventProb Φ β`. -/
theorem gibbsEventProb_eq_div_satisfies {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    (E : Set (Fin n → Bool))
    (hpos : 0 < (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real {σ | Φ.Satisfies σ}) :
    gibbsEventProb Φ β E =
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (E ∩ {σ | Φ.Satisfies σ}) /
        (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real {σ | Φ.Satisfies σ} := by
  classical
  have hpow : (Real.exp β + 1) ^ n ≠ 0 := by positivity
  rw [bernoulliHomMeasure_real_satisfies_eq] at hpos ⊢
  have hZ : gibbsPartition Φ β ≠ 0 := ((div_pos_iff_of_pos_right (by positivity)).mp hpos).ne'
  rw [eq_div_iff hpos.ne', bernoulliHomMeasure_real_eq_sum, gibbsEventProb_def, sum_mul]
  refine sum_congr rfl fun σ _ ↦ ?_; by_cases hm : σ ∈ E ∩ {τ | Φ.Satisfies τ}
  · rw [Set.indicator_of_mem hm, bernoulliHomMeasure_real_singleton_eq_gibbsWeight, gibbsProb_def]
    have hE := hm.1; have hσ := Set.mem_ofPred_eq.mp hm.2; split_ifs; field_simp [hZ, hpow]
  · rw [Set.indicator_of_notMem hm, mul_eq_zero]; left; split_ifs with hE
    exacts [gibbsProb_of_not_satisfies fun hs ↦ hm ⟨hE, Set.mem_ofPred_eq.mpr hs⟩, rfl]

/-! ### 2. Clause Unsatisfaction Events and Event Dependency Digraph -/

private lemma literal_eval_eq_false_iff_var {n : ℕ} (l : Literal n) (σ : Fin n → Bool) :
    l.eval σ = false ↔ σ l.var = !l.polarity := by
  rw [Literal.eval_eq_false_iff]; cases σ l.var <;> cases l.polarity <;> simp

/-- The event that a disjunctive clause `c` is unsatisfied by `σ`. -/
def clauseUnsatEvent {n : ℕ} (c : Finset (Literal n)) : Set (Fin n → Bool) :=
  {σ | evalClause c σ = false}

/-- Definitional unfolding of `clauseUnsatEvent`. -/
lemma clauseUnsatEvent_def {n : ℕ} (c : Finset (Literal n)) :
    clauseUnsatEvent c = {σ | evalClause c σ = false} := by rfl

/-- Membership characterization for `clauseUnsatEvent`. -/
@[simp, grind =] lemma mem_clauseUnsatEvent_iff {n : ℕ} {c : Finset (Literal n)}
    {σ : Fin n → Bool} : σ ∈ clauseUnsatEvent c ↔ evalClause c σ = false := by
  rw [clauseUnsatEvent_def, Set.mem_ofPred_eq]

/-- Satisfying assignments avoid `clauseUnsatEvent c` for every `c ∈ Φ.clauses`. -/
lemma satisfies_eq_biInter_compl_clauseUnsatEvent {n k : ℕ} (Φ : KSATFormula n k) :
    {σ : Fin n → Bool | Φ.Satisfies σ} = ⋂ c ∈ Φ.clauses, (clauseUnsatEvent c)ᶜ := by
  ext σ; simp only [Set.mem_ofPred_eq, KSATFormula.satisfies_iff, Set.mem_iInter,
    Set.mem_compl_iff, mem_clauseUnsatEvent_iff, Bool.ne_false_iff]

/-- Dependency digraph on clauses: distinct clauses sharing a variable are adjacent. -/
def clauseDepDigraph (n : ℕ) : Digraph (Finset (Literal n)) where
  Adj c₁ c₂ := c₁ ≠ c₂ ∧ ¬ Disjoint (clauseVars c₁) (clauseVars c₂)

/-- Definitional unfolding of `clauseDepDigraph`. -/
lemma clauseDepDigraph_def (n : ℕ) : clauseDepDigraph n =
    ⟨fun c₁ c₂ ↦ c₁ ≠ c₂ ∧ ¬ Disjoint (clauseVars c₁) (clauseVars c₂)⟩ := by rfl

/-- Adjacency characterization for `clauseDepDigraph`. -/
@[simp, grind =] lemma clauseDepDigraph_adj {n : ℕ} {c₁ c₂ : Finset (Literal n)} :
    (clauseDepDigraph n).Adj c₁ c₂ ↔ c₁ ≠ c₂ ∧ ¬ Disjoint (clauseVars c₁) (clauseVars c₂) := by
  rw [clauseDepDigraph_def]

private lemma measurableSet_blockSigma_clauseUnsatEvent {n : ℕ} (c : Finset (Literal n)) :
    MeasurableSet[blockSigma (fun v (σ : Fin n → Bool) ↦ σ v) (clauseVars c : Set (Fin n))]
      (clauseUnsatEvent c) := by
  let Ξ : Fin n → (Fin n → Bool) → Bool := fun v σ ↦ σ v
  rw [show clauseUnsatEvent c = ⋂ l ∈ c, Ξ l.var ⁻¹' ({!l.polarity} : Set Bool) by
    ext σ; simp only [mem_clauseUnsatEvent_iff, evalClause_eq_false_iff, Set.mem_iInter,
      Set.mem_preimage, Set.mem_singleton_iff, Ξ, literal_eval_eq_false_iff_var]]
  exact @MeasurableSet.biInter _ _ (blockSigma Ξ (clauseVars c : Set (Fin n))) _ _ c.countable_toSet
    fun l hl ↦ (measurableSet_singleton (!l.polarity)).preimage (measurable_blockSigma_of_mem
      (Z := Ξ) (Finset.mem_coe.mpr (mem_clauseVars_iff.mpr ⟨l, hl, rfl⟩)))

/-- `clauseDepDigraph n` is an event dependency digraph for `clauseUnsatEvent`. -/
theorem isEventDependencyDigraph_clauseUnsatEvent (n : ℕ) (p : unitInterval) :
    IsEventDependencyDigraph (clauseDepDigraph n) clauseUnsatEvent
      (bernoulliHomMeasure (Fin n) p) :=
  isEventDependencyDigraph_of_blockSigma (Ξ := fun v (σ : Fin n → Bool) ↦ σ v)
    (fun v ↦ measurable_pi_apply v)
    (by rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _)
    (fun c : Finset (Literal n) ↦ (clauseVars c : Set (Fin n)))
    measurableSet_blockSigma_clauseUnsatEvent
    fun _ _ hne hnd ↦ clauseDepDigraph_adj.mpr ⟨hne.symm, Finset.disjoint_coe.not.mp hnd⟩

private lemma card_filter_not_disjoint_le {n k d : ℕ} {Φ : KSATFormula n k} (hΦ : Φ.InClass d)
    (S : Finset (Fin n)) :
    (Φ.clauses.filter (fun j ↦ ¬ Disjoint S (clauseVars j))).card ≤ S.card * d :=
  (card_le_card fun j hj ↦ let ⟨v, hvS, hvj⟩ := not_disjoint_iff.mp (Finset.mem_filter.mp hj).2
    mem_biUnion.mpr ⟨v, hvS, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1, hvj⟩⟩).trans
    (card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ d) fun v _ ↦ by
      rw [← Φ.varDegree_def]; exact KSATFormula.inClass_iff.mp hΦ v).trans_eq
      (by rw [sum_const, smul_eq_mul])))

/-- Every clause in a degree-`≤ d` formula intersects at most `k * d` clauses of `Φ`. -/
lemma card_filter_not_disjoint_clauseVars_le {n k d : ℕ} {Φ : KSATFormula n k}
    (hΦ : Φ.InClass d) {c : Finset (Literal n)} (hc : c ∈ Φ.clauses) :
    (Φ.clauses.filter (fun j ↦ ¬ Disjoint (clauseVars c) (clauseVars j))).card ≤ k * d :=
  (card_filter_not_disjoint_le hΦ (clauseVars c)).trans_eq
    (by rw [Φ.card_clauseVars_eq hc, mul_comm])

/-- Out-degree bound `((clauseDepDigraph n).outNeighborFinsetIn Φ.clauses c).card ≤ k * d`. -/
lemma card_outNeighborFinsetIn_clauseDepDigraph_le {n k d : ℕ} {Φ : KSATFormula n k}
    (hΦ : Φ.InClass d) {c : Finset (Literal n)} (hc : c ∈ Φ.clauses) :
    ((clauseDepDigraph n).outNeighborFinsetIn Φ.clauses c).card ≤ k * d :=
  (card_le_card fun _ hj ↦ by
    rw [Digraph.mem_outNeighborFinsetIn, clauseDepDigraph_adj] at hj
    exact Finset.mem_filter.mpr ⟨hj.1, hj.2.2.2⟩).trans
    (card_filter_not_disjoint_clauseVars_le hΦ hc)

private lemma bernoulliHomMeasure_real_all_eval_false_le {n : ℕ} {c : Finset (Literal n)}
    (hc_dist : Term.HasDistinctVars c) {S : Finset (Fin n)} (hS : S ⊆ clauseVars c)
    (p : unitInterval) :
    (bernoulliHomMeasure (Fin n) p).real {σ | ∀ l ∈ c, l.var ∈ S → l.eval σ = false} ≤
      (max (p : ℝ) (1 - (p : ℝ))) ^ S.card := by
  classical
  let badPol : Fin n → Bool := fun v ↦
    if h : ∃ l ∈ c, l.var = v then !(Classical.choose h).polarity else false
  have hbad {l : Literal n} (hl : l ∈ c) : badPol l.var = !l.polarity := by
    dsimp only [badPol]; split_ifs with h
    · rw [(Term.hasDistinctVars_iff c).mp hc_dist _
        (Classical.choose_spec h).1 l hl (Classical.choose_spec h).2]
    · exact absurd ⟨l, hl, rfl⟩ h
  have heq : {σ : Fin n → Bool | ∀ l ∈ c, l.var ∈ S → l.eval σ = false} =
      ⋂ v ∈ S, (fun σ : Fin n → Bool ↦ σ v) ⁻¹' ({badPol v} : Set Bool) := by
    ext σ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      literal_eval_eq_false_iff_var]
    refine ⟨fun h v hv ↦ ?_, fun h l hl hv ↦ ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_clauseVars_iff.mp (hS hv); rw [hbad hl]; exact h l hl hv
    · have := h l.var hv; rwa [hbad hl] at this
  have hind : iIndepFun (fun v (σ : Fin n → Bool) ↦ σ v) (bernoulliHomMeasure (Fin n) p) := by
    rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
  rw [heq, measureReal_def, hind.measure_inter_preimage_eq_mul S
    (fun v _ ↦ measurableSet_singleton (badPol v)), ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  refine (prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun v _ ↦ ?_).trans_eq (by rw [prod_const])
  change (bernoulliHomMeasure (Fin n) p).real {σ : Fin n → Bool | σ v = badPol v} ≤ _
  rw [bernoulliHomMeasure_def]; cases badPol v
  · rw [bernoulliProdMeasure_real_eval_false]; exact le_max_right _ _
  · rw [bernoulliProdMeasure_real_eval_true]; exact le_max_left _ _

/-- Upper bound on `(bernoulliHomMeasure (Fin n) p).real (clauseUnsatEvent c)`. -/
theorem bernoulliHomMeasure_real_clauseUnsatEvent_le {n k : ℕ} {Φ : KSATFormula n k}
    {c : Finset (Literal n)} (hc : c ∈ Φ.clauses) (p : unitInterval) :
    (bernoulliHomMeasure (Fin n) p).real (clauseUnsatEvent c) ≤
      (max (p : ℝ) (1 - (p : ℝ))) ^ k := by
  rw [show clauseUnsatEvent c =
      {σ : Fin n → Bool | ∀ l ∈ c, l.var ∈ clauseVars c → l.eval σ = false} by
    ext σ; simp only [mem_clauseUnsatEvent_iff, evalClause_eq_false_iff, Set.mem_ofPred_eq]
    exact ⟨fun h l hl _ ↦ h l hl, fun h l hl ↦ h l hl (mem_clauseVars_iff.mpr ⟨l, hl, rfl⟩)⟩,
    ← Φ.card_clauseVars_eq hc]
  exact bernoulliHomMeasure_real_all_eval_false_le (Φ.hasDistinctVars c hc) Subset.rfl p

/-- Specialized clause unsatisfaction probability bound for `sigmoidUnit β`. -/
theorem bernoulliHomMeasure_sigmoidUnit_clauseUnsatEvent_le {n k : ℕ} {Φ : KSATFormula n k}
    {c : Finset (Literal n)} (hc : c ∈ Φ.clauses) (β : ℝ) :
    (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (clauseUnsatEvent c) ≤
      (Real.exp |β| / (Real.exp |β| + 1)) ^ k := by
  rw [← max_sigmoidUnit_eq]; exact bernoulliHomMeasure_real_clauseUnsatEvent_le hc (sigmoidUnit β)

/-! ### 3. GJL19 Lovász Local Lemma Translation (`lem_LLL_GJL19`) -/

private lemma lll_cond_to_digraph {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    {x : Finset (Literal n) → ℝ} (hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1)
    (hcond : ∀ c ∈ Φ.clauses,
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (clauseUnsatEvent c) ≤
        x c * ∏ j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint (clauseVars c) (clauseVars j)),
          (1 - x j)) :
    ∀ c ∈ Φ.clauses,
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (clauseUnsatEvent c) ≤
        x c * ∏ j ∈ (clauseDepDigraph n).outNeighborFinsetIn Φ.clauses c, (1 - x j) :=
  fun c hc ↦ (hcond c hc).trans (mul_le_mul_of_nonneg_left (prod_le_prod_of_subset_of_le_one₀
    (fun j hj ↦ by rw [Digraph.mem_outNeighborFinsetIn, clauseDepDigraph_adj] at hj
                   exact Finset.mem_filter.mpr ⟨hj.1, hj.2.2.2⟩)
    (fun j hj ↦ sub_nonneg.mpr (hx j (Finset.mem_filter.mp hj).1).2.le)
    (fun j hj _ ↦ sub_le_self 1 (hx j (Finset.mem_filter.mp hj).1).1)) (hx c hc).1)

private lemma measureReal_biInter_compl_clause_ge_prod {n k : ℕ} (Φ : KSATFormula n k)
    (β : ℝ) {x : Finset (Literal n) → ℝ} (hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1)
    (hA : ∀ c ∈ Φ.clauses,
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (clauseUnsatEvent c) ≤
        x c * ∏ j ∈ (clauseDepDigraph n).outNeighborFinsetIn Φ.clauses c, (1 - x j))
    (T : Finset (Finset (Literal n))) (hT : T ⊆ Φ.clauses) :
    ∀ U : Finset (Finset (Literal n)), U ⊆ Φ.clauses → Disjoint U T →
      (∏ j ∈ U, (1 - x j)) *
          (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (⋂ c ∈ T, (clauseUnsatEvent c)ᶜ) ≤
        (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real
          (⋂ c ∈ U ∪ T, (clauseUnsatEvent c)ᶜ) := by
  classical
  have hD := isEventDependencyDigraph_clauseUnsatEvent n (sigmoidUnit β)
  intro U; induction U using Finset.induction with
  | empty => intro _ _; simp
  | insert a U' haU' ih =>
    intro haU hdisj
    have haΦ : a ∈ Φ.clauses := haU (mem_insert_self a U')
    have hU'Φ : U' ⊆ Φ.clauses := (subset_insert a U').trans haU
    have hind := asymmetric_lovasz_local_lemma_inductive hD hx hA (union_subset hU'Φ hT)
      haΦ (by simp [haU', disjoint_left.mp hdisj (mem_insert_self a U')])
    have hsdiff : (⋂ c ∈ insert a (U' ∪ T), (clauseUnsatEvent c)ᶜ) =
        (⋂ c ∈ U' ∪ T, (clauseUnsatEvent c)ᶜ) \
          (clauseUnsatEvent a ∩ ⋂ c ∈ U' ∪ T, (clauseUnsatEvent c)ᶜ) := by
      ext σ; simp only [Set.mem_iInter, mem_insert, Set.mem_compl_iff, Set.mem_sdiff,
        Set.mem_inter_iff]; grind
    have hms : MeasurableSet (clauseUnsatEvent a ∩ ⋂ c ∈ U' ∪ T, (clauseUnsatEvent c)ᶜ) :=
      (hD.measurableSet a).inter (MeasurableSet.biInter (U' ∪ T).countable_toSet
        fun c _ ↦ (hD.measurableSet c).compl)
    rw [insert_union, hsdiff, measureReal_sdiff Set.inter_subset_right hms (measure_ne_top _ _),
      prod_insert haU']
    linarith [mul_le_mul_of_nonneg_left (ih hU'Φ (disjoint_left.mpr fun j hj ↦
      disjoint_left.mp hdisj (mem_insert_of_mem hj))) (sub_nonneg.mpr (hx a haΦ).2.le)]

/-- Asymmetric Lovász Local Lemma satisfiability criterion (`Lemma 26, [GJL19]`). -/
theorem lem_LLL_GJL19_sat {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    (x : Finset (Literal n) → ℝ) (hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1)
    (hcond : ∀ c ∈ Φ.clauses,
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (clauseUnsatEvent c) ≤
        x c * ∏ j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint (clauseVars c) (clauseVars j)),
          (1 - x j)) :
    Φ.IsSatisfiable := by
  have hpos := asymmetric_lovasz_local_lemma_pos
    (isEventDependencyDigraph_clauseUnsatEvent n (sigmoidUnit β)) hx
    (lll_cond_to_digraph Φ β hx hcond)
  rw [← satisfies_eq_biInter_compl_clauseUnsatEvent] at hpos
  exact isSatisfiable_of_bernoulliHomMeasure_real_satisfies_pos hpos

/-- Asymmetric Lovász Local Lemma Gibbs-to-product translation bound (`Lemma 26, [GJL19]`). -/
theorem lem_LLL_GJL19_translate {n k : ℕ} (Φ : KSATFormula n k) (β : ℝ)
    (x : Finset (Literal n) → ℝ) (hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1)
    (hcond : ∀ c ∈ Φ.clauses,
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real (clauseUnsatEvent c) ≤
        x c * ∏ j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint (clauseVars c) (clauseVars j)),
          (1 - x j))
    (S : Finset (Fin n)) (E : Set (Fin n → Bool))
    (hE : ∀ σ₁ σ₂, (∀ v ∈ S, σ₁ v = σ₂ v) → (σ₁ ∈ E ↔ σ₂ ∈ E)) :
    gibbsEventProb Φ β E ≤
      (bernoulliHomMeasure (Fin n) (sigmoidUnit β)).real E *
        ∏ j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint S (clauseVars j)), (1 - x j)⁻¹ := by
  let μ := bernoulliHomMeasure (Fin n) (sigmoidUnit β)
  have hA := lll_cond_to_digraph Φ β hx hcond
  have hpos : 0 < μ.real {σ | Φ.Satisfies σ} :=
    satisfies_eq_biInter_compl_clauseUnsatEvent Φ ▸ asymmetric_lovasz_local_lemma_pos
      (isEventDependencyDigraph_clauseUnsatEvent n (sigmoidUnit β)) hx hA
  let Γ := Φ.clauses.filter (fun j ↦ ¬ Disjoint S (clauseVars j))
  let T := Φ.clauses.filter (fun j ↦ Disjoint S (clauseVars j))
  have hunion : Γ ∪ T = Φ.clauses := by
    ext j; simp only [Γ, T, mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hj ↦ by
      by_cases hd : Disjoint S (clauseVars j) <;> [exact .inr ⟨hj, hd⟩; exact .inl ⟨hj, hd⟩]⟩
  have hind : IndepSet E (⋂ c ∈ T, (clauseUnsatEvent c)ᶜ) μ := by
    have hΞ : iIndepFun (fun v (σ : Fin n → Bool) ↦ σ v) μ := by
      dsimp only [μ]; rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
    have hEm : MeasurableSet[blockSigma (fun v (σ : Fin n → Bool) ↦ σ v) (S : Set (Fin n))] E := by
      rw [blockSigma_coe_eq_comap_finset_restrict]
      refine ⟨(fun σ ↦ S.restrict (fun v ↦ σ v)) '' E,
        by rw [measurableSpace_pi_bool_eq_top]; exact MeasurableSpace.measurableSet_top, ?_⟩
      ext σ; simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun ⟨σ', hσ', hp⟩ ↦ (hE σ' σ fun v hv ↦ congrFun hp ⟨v, hv⟩).mp hσ',
        fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
    refine (indep_blockSigma_of_disjoint hΞ (fun v ↦ measurable_pi_apply v)
      (S := (S : Set (Fin n))) (T := ⋃ c ∈ T, (clauseVars c : Set (Fin n)))
      (Set.disjoint_iUnion₂_right.mpr fun c hc ↦
        Finset.disjoint_coe.mpr (Finset.mem_filter.mp hc).2)).indepSet_of_measurableSet hEm
      (@MeasurableSet.biInter _ _ _ _ _ T.countable_toSet fun c hc ↦ (blockSigma_mono
        (Set.subset_biUnion_of_mem hc) _ (measurableSet_blockSigma_clauseUnsatEvent c)).compl)
  have hsub : E ∩ {σ | Φ.Satisfies σ} ⊆ E ∩ ⋂ c ∈ T, (clauseUnsatEvent c)ᶜ := by
    rw [satisfies_eq_biInter_compl_clauseUnsatEvent]
    exact Set.inter_subset_inter_right E (Set.biInter_subset_biInter_left (filter_subset _ _))
  have hupper : μ.real (E ∩ {σ | Φ.Satisfies σ}) ≤
      μ.real E * μ.real (⋂ c ∈ T, (clauseUnsatEvent c)ᶜ) :=
    (measureReal_mono hsub (measure_ne_top _ _)).trans_eq (by
      rw [measureReal_def, hind.measure_inter_eq_mul, ENNReal.toReal_mul, ← measureReal_def,
        ← measureReal_def])
  have hlower : (∏ j ∈ Γ, (1 - x j)) * μ.real (⋂ c ∈ T, (clauseUnsatEvent c)ᶜ) ≤
      μ.real {σ | Φ.Satisfies σ} := by
    have hge := measureReal_biInter_compl_clause_ge_prod Φ β hx hA T (filter_subset _ _) Γ
      (filter_subset _ _) (disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2)
    rwa [hunion, ← satisfies_eq_biInter_compl_clauseUnsatEvent] at hge
  have hprod_pos : 0 < ∏ j ∈ Γ, (1 - x j) :=
    prod_pos fun j hj ↦ sub_pos.mpr (hx j (filter_subset _ _ hj)).2
  rw [gibbsEventProb_eq_div_satisfies Φ β E hpos, div_le_iff₀ hpos, prod_inv_distrib]
  exact (hupper.trans_eq (by field_simp [hprod_pos.ne'])).trans
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlower measureReal_nonneg)
      (inv_nonneg.mpr hprod_pos.le)).trans_eq (by ring))

/-! ### 4. Flippable Variable Lower Bound (`lem_flippable`) -/

/-- Variables other than `v` sharing a clause with `v` in `Φ`. -/
def nbrVars {n k : ℕ} (Φ : KSATFormula n k) (v : Fin n) : Finset (Fin n) :=
  (Φ.clauses.filter (fun c ↦ v ∈ clauseVars c)).biUnion clauseVars \ {v}

/-- Definitional unfolding of `nbrVars`. -/
lemma nbrVars_def {n k : ℕ} (Φ : KSATFormula n k) (v : Fin n) : nbrVars Φ v =
    (Φ.clauses.filter (fun c ↦ v ∈ clauseVars c)).biUnion clauseVars \ {v} := by rfl

/-- Membership characterization of `nbrVars`. -/
@[simp, grind =] lemma mem_nbrVars_iff {n k : ℕ} {Φ : KSATFormula n k} {v w : Fin n} :
    w ∈ nbrVars Φ v ↔ w ≠ v ∧ ∃ c ∈ Φ.clauses, v ∈ clauseVars c ∧ w ∈ clauseVars c := by
  rw [nbrVars_def, mem_sdiff, mem_singleton, mem_biUnion]; simp only [Finset.mem_filter]
  exact ⟨fun ⟨⟨c, ⟨hc, hv⟩, hw⟩, hne⟩ ↦ ⟨hne, c, hc, hv, hw⟩,
    fun ⟨hne, c, hc, hv, hw⟩ ↦ ⟨⟨c, ⟨hc, hv⟩, hw⟩, hne⟩⟩

namespace KSATFormula

/-- Variable `v` is **locally flippable** in `σ` for `Φ` if every clause containing `v` is
already satisfied by a literal on a variable other than `v`. -/
def IsLocallyFlippable {n k : ℕ} (Φ : KSATFormula n k) (σ : Fin n → Bool) (v : Fin n) : Prop :=
  ∀ c ∈ Φ.clauses, v ∈ clauseVars c → ∃ l ∈ c, l.var ≠ v ∧ l.eval σ = true

/-- Definitional unfolding of `KSATFormula.IsLocallyFlippable`. -/
lemma isLocallyFlippable_def {n k : ℕ} (Φ : KSATFormula n k) (σ : Fin n → Bool) (v : Fin n) :
    Φ.IsLocallyFlippable σ v =
      (∀ c ∈ Φ.clauses, v ∈ clauseVars c → ∃ l ∈ c, l.var ≠ v ∧ l.eval σ = true) := by rfl

/-- Characterization of `KSATFormula.IsLocallyFlippable`. -/
@[simp, grind =] lemma isLocallyFlippable_iff {n k : ℕ} {Φ : KSATFormula n k}
    {σ : Fin n → Bool} {v : Fin n} : Φ.IsLocallyFlippable σ v ↔
      ∀ c ∈ Φ.clauses, v ∈ clauseVars c → ∃ l ∈ c, l.var ≠ v ∧ l.eval σ = true := by
  rw [isLocallyFlippable_def]

/-- Decidability of `KSATFormula.IsLocallyFlippable`. -/
instance instDecidableIsLocallyFlippable {n k : ℕ} (Φ : KSATFormula n k) (σ : Fin n → Bool)
    (v : Fin n) : Decidable (Φ.IsLocallyFlippable σ v) :=
  decidable_of_iff (∀ c ∈ Φ.clauses, v ∈ clauseVars c → ∃ l ∈ c, l.var ≠ v ∧ l.eval σ = true)
    isLocallyFlippable_iff.symm

/-- Every locally flippable variable in a satisfying assignment is flippable. -/
lemma isFlippable_of_isLocallyFlippable {n k : ℕ} {Φ : KSATFormula n k} {σ : Fin n → Bool}
    {v : Fin n} (hσ : Φ.Satisfies σ) (hloc : Φ.IsLocallyFlippable σ v) :
    Φ.IsFlippable σ v := by
  rw [isFlippable_iff]; refine ⟨hσ, satisfies_iff.mpr fun c hc ↦ evalClause_eq_true_iff.mpr ?_⟩
  by_cases hv : v ∈ clauseVars c
  · obtain ⟨l, hlc, hne, hl⟩ := isLocallyFlippable_iff.mp hloc c hc hv
    exact ⟨l, hlc, by rw [Literal.eval_eq_true_iff] at hl ⊢; rwa [flipVar_of_ne σ hne]⟩
  · obtain ⟨l, hlc, hl⟩ := evalClause_eq_true_iff.mp (satisfies_iff.mp hσ c hc)
    have hne : l.var ≠ v := fun h ↦ hv (h ▸ mem_clauseVars_iff.mpr ⟨l, hlc, rfl⟩)
    exact ⟨l, hlc, by rw [Literal.eval_eq_true_iff] at hl ⊢; rwa [flipVar_of_ne σ hne]⟩

end KSATFormula

/-- `{σ | ¬ Φ.IsLocallyFlippable σ v}` is `blockSigma` measurable on `nbrVars Φ v`. -/
lemma measurableSet_blockSigma_not_isLocallyFlippable {n k : ℕ} (Φ : KSATFormula n k)
    (v : Fin n) :
    MeasurableSet[blockSigma (fun w (σ : Fin n → Bool) ↦ σ w) (nbrVars Φ v : Set (Fin n))]
      {σ | ¬ Φ.IsLocallyFlippable σ v} := by
  let Ξ : Fin n → (Fin n → Bool) → Bool := fun w σ ↦ σ w
  rw [show {σ : Fin n → Bool | ¬ Φ.IsLocallyFlippable σ v} =
      ⋃ c ∈ Φ.clauses.filter (fun c ↦ v ∈ clauseVars c),
        ⋂ l ∈ c.filter (fun l ↦ l.var ≠ v), Ξ l.var ⁻¹' ({!l.polarity} : Set Bool) by
    ext σ; simp only [Set.mem_ofPred_eq, KSATFormula.isLocallyFlippable_iff, not_forall,
      not_exists, not_and, Set.mem_iUnion, Finset.mem_filter, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Ξ, ← Bool.eq_false_iff, literal_eval_eq_false_iff_var]
    exact exists_congr fun c ↦ ⟨fun ⟨hc, hv, h⟩ ↦ ⟨⟨hc, hv⟩, fun l hl ↦ h l hl.1 hl.2⟩,
      fun ⟨⟨hc, hv⟩, h⟩ ↦ ⟨hc, hv, fun l hlc hne ↦ h l ⟨hlc, hne⟩⟩⟩]
  refine @MeasurableSet.biUnion _ _ _ _ _
    (Φ.clauses.filter (fun c ↦ v ∈ clauseVars c)).countable_toSet fun c hc ↦
      @MeasurableSet.biInter _ _ _ _ _ (c.filter (fun l ↦ l.var ≠ v)).countable_toSet fun l hl ↦
        (measurableSet_singleton (!l.polarity)).preimage (measurable_blockSigma_of_mem (Z := Ξ)
          (by rw [Finset.mem_coe, mem_nbrVars_iff]; rw [Finset.mem_filter] at hc hl
              exact ⟨hl.2, c, hc.1, hc.2, mem_clauseVars_iff.mpr ⟨l, hl.1, rfl⟩⟩))

private def closedNbr {n k : ℕ} (Φ : KSATFormula n k) (v : Fin n) : Finset (Fin n) :=
  insert v (nbrVars Φ v)

private lemma mem_closedNbr_comm {n k : ℕ} {Φ : KSATFormula n k} {v w : Fin n} :
    w ∈ closedNbr Φ v ↔ v ∈ closedNbr Φ w := by
  simp only [closedNbr, mem_insert, mem_nbrVars_iff]
  constructor <;> rintro (rfl | ⟨hne, c, hc, h1, h2⟩) <;>
    first | exact .inl rfl | exact .inr ⟨hne.symm, c, hc, h2, h1⟩

private lemma card_closedNbr_le {n k d : ℕ} {Φ : KSATFormula n k} (hΦ : Φ.InClass d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (v : Fin n) : (closedNbr Φ v).card ≤ d * k := by
  have hnbr : (nbrVars Φ v).card ≤ d * (k - 1) := by
    refine (card_le_card fun w hw ↦ let ⟨hne, c, hc, hv, hw'⟩ := mem_nbrVars_iff.mp hw
      mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, hv⟩,
        mem_sdiff.mpr ⟨hw', notMem_singleton.mpr hne⟩⟩).trans
      (card_biUnion_le.trans ((sum_le_sum (g := fun _ ↦ k - 1) fun c hc ↦ by
        rw [Finset.mem_filter] at hc
        rw [sdiff_singleton_eq_erase, card_erase_of_mem hc.2, Φ.card_clauseVars_eq hc.1]).trans ?_))
    rw [sum_const, smul_eq_mul, ← Φ.varDegree_def]
    exact Nat.mul_le_mul_right _ (KSATFormula.inClass_iff.mp hΦ v)
  have h2 : d * (k - 1) + 1 ≤ d * k := by
    nth_rw 2 [← Nat.sub_add_cancel hk]; rw [mul_add, mul_one]; omega
  exact (card_insert_le _ _).trans ((Nat.add_le_add_right hnbr 1).trans h2)

private lemma card_biUnion_closedNbr_le {n k d : ℕ} {Φ : KSATFormula n k} (hΦ : Φ.InClass d)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (T : Finset (Fin n)) :
    (T.biUnion (closedNbr Φ)).card ≤ T.card * (d * k) :=
  card_biUnion_le.trans ((sum_le_sum fun u _ ↦ card_closedNbr_le hΦ hd hk u).trans_eq
    (by rw [sum_const, smul_eq_mul]))

private lemma exists_pairwise_disjoint_closedNbr {n k d : ℕ} {Φ : KSATFormula n k}
    (hΦ : Φ.InClass d) (hd : 1 ≤ d) (hk : 1 ≤ k) : ∃ U : Finset (Fin n),
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (closedNbr Φ u) (closedNbr Φ v)) ∧
      n ≤ U.card * (d ^ 2 * k ^ 2) := by
  classical
  let good := univ.filter fun U : Finset (Fin n) ↦
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (closedNbr Φ u) (closedNbr Φ v)
  obtain ⟨U, hUgood, hUmax⟩ := exists_max_image good card ⟨∅, mem_filter.mpr ⟨mem_univ _, by simp⟩⟩
  have hU := (mem_filter.mp hUgood).2; refine ⟨U, hU, ?_⟩
  have hcover : (univ : Finset (Fin n)) ⊆
      U.biUnion (fun u ↦ (closedNbr Φ u).biUnion (closedNbr Φ)) := fun w _ ↦ by
    rw [mem_biUnion]; by_cases hw : w ∈ U
    · exact ⟨w, hw, mem_biUnion.mpr ⟨w, mem_insert_self w _, mem_insert_self w _⟩⟩
    · have hnot : insert w U ∉ good := fun hm ↦ by
        have hle := hUmax _ hm; rw [card_insert_of_notMem hw] at hle; omega
      rw [mem_filter] at hnot; push Not at hnot
      obtain ⟨u, hu, v, hv, huv, hnd⟩ := hnot (mem_univ _)
      obtain ⟨u', hu', hnd'⟩ : ∃ u' ∈ U, ¬ Disjoint (closedNbr Φ u') (closedNbr Φ w) := by
        rcases mem_insert.mp hu with rfl | huU <;> rcases mem_insert.mp hv with rfl | hvU
        exacts [absurd rfl huv, ⟨v, hvU, fun hd' ↦ hnd hd'.symm⟩,
          ⟨u, huU, hnd⟩, absurd (hU u huU v hvU huv) hnd]
      obtain ⟨z, hzu', hzw⟩ := not_disjoint_iff.mp hnd'
      exact ⟨u', hu', mem_biUnion.mpr ⟨z, hzu', mem_closedNbr_comm.mp hzw⟩⟩
  exact (Fintype.card_fin n).symm.trans_le ((card_le_card hcover).trans (card_biUnion_le.trans
    ((sum_le_sum (g := fun _ ↦ d ^ 2 * k ^ 2) fun u _ ↦
      (card_biUnion_closedNbr_le hΦ hd hk (closedNbr Φ u)).trans
        ((Nat.mul_le_mul_right _ (card_closedNbr_le hΦ hd hk u)).trans_eq (by ring))).trans_eq
      (by rw [sum_const, smul_eq_mul]))))

private lemma measureReal_biInter_blockSigma_eq_prod {n : ℕ} {ι : Type*} (p : unitInterval)
    (S : ι → Set (Fin n)) (B : ι → Set (Fin n → Bool))
    (hB : ∀ i, MeasurableSet[blockSigma (fun v (σ : Fin n → Bool) ↦ σ v) (S i)] (B i))
    (T : Finset ι) (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) :
    (bernoulliHomMeasure (Fin n) p).real (⋂ i ∈ T, B i) =
      ∏ i ∈ T, (bernoulliHomMeasure (Fin n) p).real (B i) := by
  classical
  let Ξ : Fin n → (Fin n → Bool) → Bool := fun v σ ↦ σ v
  have hΞ : iIndepFun Ξ (bernoulliHomMeasure (Fin n) p) := by
    rw [bernoulliHomMeasure_def]; exact iIndepFun_eval_bernoulliProdMeasure _
  induction T using Finset.induction with
  | empty => simp [measureReal_def]
  | insert a T' ha ih =>
    have hind := indep_blockSigma_of_disjoint hΞ (fun v ↦ measurable_pi_apply v)
      (Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hdisj a (mem_insert_self a T') i
        (mem_insert_of_mem hi) (fun h ↦ ha (h ▸ hi)))
    have hT'm : MeasurableSet[blockSigma Ξ (⋃ i ∈ T', S i)] (⋂ i ∈ T', B i) :=
      @MeasurableSet.biInter _ _ _ _ _ T'.countable_toSet fun i hi ↦
        blockSigma_mono (Set.subset_biUnion_of_mem hi) _ (hB i)
    rw [show (⋂ i ∈ insert a T', B i) = B a ∩ ⋂ i ∈ T', B i by ext σ; simp [Set.mem_iInter],
      measureReal_def, (hind.indepSet_of_measurableSet (hB a) hT'm).measure_inter_eq_mul,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
      ih (fun i hi j hj ↦ hdisj i (mem_insert_of_mem hi) j (mem_insert_of_mem hj)), prod_insert ha]

private lemma measureReal_not_isLocallyFlippable_le {n k d : ℕ} {Φ : KSATFormula n k}
    (hΦ : Φ.InClass d) (βstar : ℝ) (v : Fin n) :
    (bernoulliHomMeasure (Fin n) (sigmoidUnit βstar)).real {σ | ¬ Φ.IsLocallyFlippable σ v} ≤
      (d : ℝ) * (Real.exp |βstar| / (Real.exp |βstar| + 1)) ^ (k - 1) := by
  have hsub : {σ : Fin n → Bool | ¬ Φ.IsLocallyFlippable σ v} ⊆
      ⋃ c ∈ Φ.clauses.filter (fun c ↦ v ∈ clauseVars c),
        {σ | ∀ l ∈ c, l.var ∈ clauseVars c \ {v} → l.eval σ = false} := fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq, KSATFormula.isLocallyFlippable_iff, not_forall, not_exists,
      not_and, Set.mem_iUnion, Finset.mem_filter] at hσ ⊢
    obtain ⟨c, hc, hv, h⟩ := hσ
    exact ⟨c, ⟨hc, hv⟩, fun l hl hm ↦
      Bool.eq_false_iff.mpr (h l hl (notMem_singleton.mp (mem_sdiff.mp hm).2))⟩
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ((sum_le_sum
    (g := fun _ ↦ (Real.exp |βstar| / (Real.exp |βstar| + 1)) ^ (k - 1)) fun c hc ↦ by
      rw [Finset.mem_filter] at hc
      have hle := bernoulliHomMeasure_real_all_eval_false_le (Φ.hasDistinctVars c hc.1)
        (sdiff_subset : clauseVars c \ {v} ⊆ clauseVars c) (sigmoidUnit βstar)
      have hcard : (clauseVars c \ {v}).card = k - 1 := by
        rw [sdiff_singleton_eq_erase, card_erase_of_mem hc.2, Φ.card_clauseVars_eq hc.1]
      rwa [hcard, max_sigmoidUnit_eq] at hle).trans ?_)
  rw [sum_const, nsmul_eq_mul, ← Φ.varDegree_def]; gcongr
  exact_mod_cast KSATFormula.inClass_iff.mp hΦ v

private lemma one_div_two_exp_one_le_one_sub_inv_pow {m : ℕ} (hm : 2 ≤ m) :
    1 / (2 * Real.exp 1) ≤ (1 - 1 / (m : ℝ)) ^ m := by
  have hm_ge : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by simpa using Nat.cast_sub (show 1 ≤ m by omega)
  have heq : 1 - 1 / (m : ℝ) = (1 + 1 / ((m - 1 : ℕ) : ℝ))⁻¹ := by
    rw [hm1]; field_simp [(show (m : ℝ) ≠ 0 by linarith), (show (m : ℝ) - 1 ≠ 0 by linarith)]; ring
  rw [heq, inv_pow, one_div]; refine (inv_le_inv₀ (by positivity) (by positivity)).mpr ?_
  have h1 : (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ (m - 1) ≤ Real.exp 1 := by
    simpa [one_div] using Real.one_add_inv_pow_le_exp (n := m - 1)
  have h2 : 1 + 1 / ((m - 1 : ℕ) : ℝ) ≤ 2 := by
    have : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m - 1 by omega)
    linarith [div_le_one_of_le₀ this (by positivity : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ))]
  exact (congrArg (fun j : ℕ ↦ (1 + 1 / ((m - 1 : ℕ) : ℝ)) ^ j) (by omega : m = (m - 1) + 1)).trans
    (pow_succ _ _) ▸ (mul_le_mul h1 h2 (by positivity) (Real.exp_pos 1).le).trans_eq (mul_comm _ 2)

private lemma flippable_exp_tail_arith {R m n d k : ℕ} (hm_ge : (2 / 3 : ℝ) * R ≤ m)
    (hU_card : n ≤ R * (d ^ 2 * k ^ 2)) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (2 * Real.exp 1) ^ R * (2 * Real.exp (-3) / Real.sqrt 3) ^ m ≤
      Real.exp (-(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ)) := by
  let C : ℝ := 2 * Real.exp (-3) / Real.sqrt 3
  have he1 : (2.71 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hC_le : C ≤ 1 := by
    have he3 : (8 : ℝ) < Real.exp 3 := by
      rw [show Real.exp 3 = (Real.exp 1) ^ 3 by rw [← Real.exp_nat_mul]; norm_num]
      exact lt_of_le_of_lt (by norm_num) (pow_lt_pow_left₀ he1 (by norm_num) (by norm_num))
    have h2e : 2 * Real.exp (-3) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos 3)]; linarith
    exact div_le_one_of_le₀
      (h2e.trans (Real.sqrt_one ▸ Real.sqrt_le_sqrt (by norm_num))) (by positivity)
  have hcore : (2 * Real.exp 1) ^ 3 * C ^ 2 ≤ Real.exp (-(1 / 2)) := by
    refine le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) ?_
    have hsq3 : (Real.sqrt 3) ^ 4 = 9 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    have hpow2 : ((2 * Real.exp 1) ^ 3 * C ^ 2) ^ 2 = (1024 / 9) * (Real.exp 6)⁻¹ := by
      dsimp only [C]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow, div_pow, mul_pow, hsq3,
        ← Real.exp_nat_mul, ← Real.exp_nat_mul]
      calc (2 : ℝ) ^ 6 * Real.exp (↑6 * 1) * (2 ^ 4 * Real.exp (↑4 * -3) / 9)
          = (1024 / 9) * (Real.exp (↑6 * 1) * Real.exp (↑4 * -3)) := by ring
        _ = (1024 / 9) * (Real.exp 6)⁻¹ := by
            rw [← Real.exp_add, show (↑6 * 1 + ↑4 * -3 : ℝ) = -6 by norm_num, Real.exp_neg]
    have he5 : (1024 / 9 : ℝ) ≤ Real.exp 5 := by
      rw [show Real.exp 5 = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
      exact (by norm_num : (1024 / 9 : ℝ) ≤ 2.71 ^ 5).trans
        (pow_le_pow_left₀ (by norm_num) he1.le 5)
    rw [hpow2, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num,
      Real.exp_neg 1, mul_inv_le_iff₀ (Real.exp_pos 6),
      show Real.exp 6 = Real.exp 1 * Real.exp 5 by rw [← Real.exp_add]; norm_num,
      inv_mul_cancel_left₀ (Real.exp_pos 1).ne']; exact he5
  have hm3 : 2 * R ≤ 3 * m := by exact_mod_cast (by linarith : (2 : ℝ) * R ≤ 3 * m)
  refine le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0) (by positivity) ?_
  calc ((2 * Real.exp 1) ^ R * C ^ m) ^ 3
      = ((2 * Real.exp 1) ^ 3) ^ R * C ^ (3 * m) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm R 3, mul_comm m 3, pow_mul]
    _ ≤ ((2 * Real.exp 1) ^ 3 * C ^ 2) ^ R :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hC_le hm3)
          (by positivity)).trans_eq (by ring)
    _ ≤ Real.exp (-(1 / 2 : ℝ) * R) := by
        simpa [← Real.exp_nat_mul, mul_comm] using pow_le_pow_left₀ (by positivity) hcore R
    _ ≤ (Real.exp (-(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ))) ^ 3 := by
        rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_
        have hn : (n : ℝ) ≤ (R : ℝ) * ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by exact_mod_cast hU_card
        rw [show ((3 : ℕ) : ℝ) * (-(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * n) =
          -(n / (2 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) by ring, neg_mul, neg_le_neg_iff,
          div_le_iff₀ (by positivity)]; nlinarith

private lemma lll_x_cond_of_flippable_hyp {n k d : ℕ} {βstar : ℝ} (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    (Φ : KSATFormula n k) (hΦ : Φ.InClass d) :
    ∀ c ∈ Φ.clauses,
      (bernoulliHomMeasure (Fin n) (sigmoidUnit βstar)).real (clauseUnsatEvent c) ≤
        (1 / ((d : ℝ) ^ 2 * (k : ℝ) + 1)) *
          ∏ _j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint (clauseVars c) (clauseVars j)),
            (1 - 1 / ((d : ℝ) ^ 2 * (k : ℝ) + 1)) := by
  intro c hc; let M : ℕ := d ^ 2 * k
  have hM_eq : (M : ℝ) = (d : ℝ) ^ 2 * (k : ℝ) := by simp [M]
  have hk_pos : (0 : ℝ) < k := by positivity
  have h1_M : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by simp [M]; nlinarith)
  have hbase_pos : 0 < 1 + Real.exp (-|βstar|) := by positivity
  have h2' : Real.exp 6 * ((d : ℝ) ^ 2 * k) ≤ (1 + Real.exp (-|βstar|)) ^ k := by
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ d) hcond 2)
      (mul_nonneg hk_pos.le (Real.exp_pos 6).le)
    rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le, ← Real.exp_nat_mul,
      show (2 : ℕ) * (3 : ℝ) = 6 by norm_num,
      ← Real.rpow_natCast ((1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul hbase_pos.le, show ((k : ℝ) / 2) * (2 : ℕ) = (k : ℝ) by ring,
      Real.rpow_natCast] at h2
    refine (by ring : Real.exp 6 * ((d : ℝ) ^ 2 * k) = (d : ℝ) ^ 2 * (k * Real.exp 6)) ▸
      h2.trans_eq ?_
    field_simp [(Real.exp_pos 6).ne', hk_pos.ne']
  have he6 : 4 * Real.exp 1 ≤ Real.exp 6 := by
    have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he5 : (4 : ℝ) ≤ Real.exp 5 := by
      rw [show Real.exp 5 = (Real.exp 1) ^ 5 by rw [← Real.exp_nat_mul]; norm_num]
      exact (by norm_num : (4 : ℝ) ≤ 2 ^ 5).trans (pow_le_pow_left₀ (by norm_num) he1.le 5)
    rw [show (6 : ℝ) = 1 + 5 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
  have hinv_pow : (1 + Real.exp (-|βstar|)) ^ (-(k : ℝ)) ≤
      (1 / (2 * Real.exp 1)) * (1 / ((M : ℝ) + 1)) := by
    rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast, one_div, one_div, ← mul_inv]
    exact inv_anti₀ (by positivity) ((by nlinarith [Real.exp_pos 1] :
      2 * Real.exp 1 * ((M : ℝ) + 1) ≤ Real.exp 6 * ((d : ℝ) ^ 2 * k)).trans h2')
  have hbern : 1 / (2 * Real.exp 1) ≤ (1 - 1 / ((M : ℝ) + 1)) ^ (d * k) := by
    have hdk_le : ((d * k : ℕ) : ℝ) ≤ (M : ℝ) + 1 := by
      rw [hM_eq]; push_cast; nlinarith [show (1 : ℝ) ≤ d from Nat.one_le_cast.mpr (by omega)]
    have hnn : 0 ≤ 1 - 1 / ((d * k : ℕ) : ℝ) := sub_nonneg.mpr
      ((div_le_one (by positivity)).mpr (by exact_mod_cast (by nlinarith : 1 ≤ d * k)))
    exact (one_div_two_exp_one_le_one_sub_inv_pow (by nlinarith)).trans
      (pow_le_pow_left₀ hnn (by gcongr) (d * k))
  have hprod : (1 - 1 / ((M : ℝ) + 1)) ^ (d * k) ≤
      ∏ _j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint (clauseVars c) (clauseVars j)),
        (1 - 1 / ((M : ℝ) + 1)) := by
    rw [prod_const]
    exact pow_le_pow_of_le_one (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by linarith)))
      (sub_le_self _ (by positivity))
      (by simpa [mul_comm] using card_filter_not_disjoint_clauseVars_le hΦ hc)
  rw [← hM_eq]
  refine ((bernoulliHomMeasure_sigmoidUnit_clauseUnsatEvent_le hc βstar).trans_eq
    (exp_abs_div_add_one_pow_eq βstar k)).trans (hinv_pow.trans ?_)
  exact (mul_le_mul_of_nonneg_right (hbern.trans hprod) (by positivity)).trans_eq (mul_comm _ _)

private lemma flippable_local_prob_le_C {d k : ℕ} {βstar : ℝ} (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2)) :
    (d : ℝ) * (Real.exp |βstar| / (Real.exp |βstar| + 1)) ^ (k - 1) ≤
      2 * Real.exp (-3) / Real.sqrt 3 := by
  have hrk : (Real.exp |βstar| / (Real.exp |βstar| + 1)) ^ (k - 1) ≤
      2 * (Real.exp |βstar| / (Real.exp |βstar| + 1)) ^ k := by
    have hhalf : 1 / 2 ≤ Real.exp |βstar| / (Real.exp |βstar| + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      linarith [Real.one_le_exp (abs_nonneg βstar)]
    nth_rw 2 [← (by omega : (k - 1) + 1 = k)]; rw [pow_succ]
    nlinarith [pow_nonneg (by positivity : 0 ≤ Real.exp |βstar| / (Real.exp |βstar| + 1)) (k - 1)]
  have hbase_pos : 0 < 1 + Real.exp (-|βstar|) := by positivity
  have hstep : (d : ℝ) * (Real.exp |βstar| / (Real.exp |βstar| + 1)) ^ (k - 1) ≤
      (2 * Real.exp (-3) / Real.sqrt k) * (1 + Real.exp (-|βstar|)) ^ (-((k : ℝ) / 2)) := by
    refine (mul_le_mul_of_nonneg_left hrk (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm (d : ℝ) 2, exp_abs_div_add_one_pow_eq]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcond (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity : 0 ≤ (1 + Real.exp (-|βstar|)) ^ (-(k : ℝ)))).trans_eq ?_
    rw [mul_assoc, mul_assoc, ← Real.rpow_add hbase_pos,
      show (k : ℝ) / 2 + -(k : ℝ) = -((k : ℝ) / 2) by ring, Real.exp_neg 3]; ring
  have hinv_le : (1 + Real.exp (-|βstar|)) ^ (-((k : ℝ) / 2)) ≤ 1 := by
    rw [Real.rpow_neg hbase_pos.le]
    exact inv_le_one_of_one_le₀
      (Real.one_le_rpow (by linarith [Real.exp_pos (-|βstar|)]) (by positivity))
  refine hstep.trans ((mul_le_mul_of_nonneg_left hinv_le (by positivity)).trans ?_)
  rw [mul_one]; exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by norm_num))
    (Real.sqrt_le_sqrt (by exact_mod_cast hk))

private lemma flippable_prod_inv_le_exp {n k d : ℕ} {Φ : KSATFormula n k} (hΦ : Φ.InClass d)
    (hd1 : 1 ≤ d) (hk1 : 1 ≤ k) (U : Finset (Fin n)) :
    ∏ _j ∈ Φ.clauses.filter (fun j ↦ ¬ Disjoint (U.biUnion (closedNbr Φ)) (clauseVars j)),
        (1 - (1 / ((d : ℝ) ^ 2 * (k : ℝ) + 1)))⁻¹ ≤ (Real.exp 1) ^ U.card := by
  let S : Finset (Fin n) := U.biUnion (closedNbr Φ); let M : ℕ := d ^ 2 * k
  have hM_eq : (M : ℝ) = (d : ℝ) ^ 2 * (k : ℝ) := by simp [M]
  have hΓ_card : (Φ.clauses.filter (fun j ↦ ¬ Disjoint S (clauseVars j))).card ≤ U.card * M :=
    (card_filter_not_disjoint_le hΦ S).trans ((Nat.mul_le_mul_right d
      (card_biUnion_closedNbr_le hΦ hd1 hk1 U)).trans_eq (by simp [M]; ring))
  have hinv_eq : (1 - (1 / ((M : ℝ) + 1)))⁻¹ = 1 + 1 / (M : ℝ) := by
    have hpos : (0 : ℝ) < M := by dsimp [M]; positivity
    field_simp [hpos.ne']; ring
  rw [prod_const, ← hM_eq, hinv_eq]
  refine (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hΓ_card).trans ?_
  rw [mul_comm, pow_mul]
  exact pow_le_pow_left₀ (by positivity)
    (by simpa [one_div] using Real.one_add_inv_pow_le_exp (n := M)) U.card

private lemma sum_ite_one_eq_card_filter {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] : (∑ x ∈ s, if P x then (1 : ℝ) else 0) = ((s.filter P).card : ℝ) := by
  rw [card_filter, Nat.cast_sum]; simp

/-- Under the local-lemma condition on `(d, k, β*)`, any `Φ ∈ Φ_{n,k,d}` is satisfiable. -/
theorem lem_flippable_sat {n k d : ℕ} (βstar : ℝ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) : Φ.IsSatisfiable :=
  lem_LLL_GJL19_sat Φ βstar (fun _ ↦ 1 / ((d : ℝ) ^ 2 * (k : ℝ) + 1))
    (fun _ _ ↦ ⟨by positivity,
      (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < d ^ 2 * k + 1 by nlinarith))⟩)
    (lll_x_cond_of_flippable_hyp hd hk hcond Φ hΦ)

private lemma flippable_bad_prob_le {n k d : ℕ} {βstar : ℝ} (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) (U : Finset (Fin n))
    (hU_disj : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → Disjoint (closedNbr Φ u) (closedNbr Φ v)) :
    (bernoulliHomMeasure (Fin n) (sigmoidUnit βstar)).real
        {σ | (∑ v ∈ U, if Φ.IsLocallyFlippable σ v then (1 : ℝ) else 0) < (U.card : ℝ) / 3} ≤
      (2 : ℝ) ^ U.card * (2 * Real.exp (-3) / Real.sqrt 3) ^ ((2 * U.card) / 3 + 1) := by
  classical
  let R := U.card; let m := (2 * R) / 3 + 1; let C := 2 * Real.exp (-3) / Real.sqrt 3
  have hE_sub : {σ : Fin n → Bool |
        (∑ v ∈ U, if Φ.IsLocallyFlippable σ v then (1 : ℝ) else 0) < (R : ℝ) / 3} ⊆
      ⋃ T ∈ U.powersetCard m, ⋂ v ∈ T, {σ | ¬ Φ.IsLocallyFlippable σ v} := fun σ hσ ↦ by
    simp only [Set.mem_ofPred_eq, sum_ite_one_eq_card_filter] at hσ
    have hpart := U.card_filter_add_card_filter_not (fun v ↦ Φ.IsLocallyFlippable σ v)
    have hlt : 3 * (U.filter (fun v ↦ Φ.IsLocallyFlippable σ v)).card < R := by
      exact_mod_cast (by linarith :
        3 * ((U.filter (fun v ↦ Φ.IsLocallyFlippable σ v)).card : ℝ) < (R : ℝ))
    obtain ⟨T, hT_sub, hT_card⟩ := exists_subset_card_eq
      (show m ≤ (U.filter (fun v ↦ ¬ Φ.IsLocallyFlippable σ v)).card by omega)
    exact Set.mem_iUnion₂.mpr ⟨T, mem_powersetCard.mpr ⟨hT_sub.trans (filter_subset _ _), hT_card⟩,
      Set.mem_iInter₂.mpr fun v hv ↦ (Finset.mem_filter.mp (hT_sub hv)).2⟩
  refine ((measureReal_mono hE_sub (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans ((sum_le_sum (g := fun _ ↦ C ^ m) fun T hT ↦ by
      rw [mem_powersetCard] at hT
      rw [measureReal_biInter_blockSigma_eq_prod (sigmoidUnit βstar)
        (fun v ↦ (nbrVars Φ v : Set (Fin n))) (fun v ↦ {σ | ¬ Φ.IsLocallyFlippable σ v})
        (measurableSet_blockSigma_not_isLocallyFlippable Φ) T fun u hu v hv huv ↦
          Finset.disjoint_coe.mpr ((hU_disj u (hT.1 hu) v (hT.1 hv) huv).mono
            (subset_insert _ _) (subset_insert _ _))]
      refine (prod_le_prod₀ (fun _ _ ↦ measureReal_nonneg) fun v _ ↦
        measureReal_not_isLocallyFlippable_le hΦ βstar v).trans ?_
      rw [prod_const, hT.2]
      exact pow_le_pow_left₀ (by positivity) (flippable_local_prob_le_C hk hcond) m).trans ?_)
  rw [sum_const, nsmul_eq_mul, card_powersetCard]; gcongr; exact_mod_cast Nat.choose_le_two_pow R m

/-- Under the local-lemma condition on `(d, k, β*)`, a random Gibbs sample from
`Φ ∈ Φ_{n,k,d}` has `Ω(n)` flippable variables with probability `1 - e^(-Ω(n))`
(`arxiv_sub3.tex:409-419`). -/
theorem lem_flippable {n k d : ℕ} (βstar : ℝ) (hd : 3 ≤ d) (hk : 3 ≤ k)
    (hcond : (d : ℝ) ≤ (1 / (Real.exp 3 * Real.sqrt k)) *
      (1 + Real.exp (-|βstar|)) ^ ((k : ℝ) / 2))
    {Φ : KSATFormula n k} (hΦ : Φ.InClass d) :
    gibbsEventProb Φ βstar
        {σ | (n : ℝ) / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤ (flippableCount Φ σ : ℝ)} ≥
      1 - Real.exp (-(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ)) := by
  classical
  obtain ⟨U, hU_disj, hU_card⟩ :=
    exists_pairwise_disjoint_closedNbr hΦ (by omega : 1 ≤ d) (by omega : 1 ≤ k)
  let R : ℕ := U.card; let x : Finset (Literal n) → ℝ := fun _ ↦ 1 / ((d : ℝ) ^ 2 * (k : ℝ) + 1)
  have hx : ∀ c ∈ Φ.clauses, 0 ≤ x c ∧ x c < 1 := fun _ _ ↦ ⟨by positivity,
    (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < d ^ 2 * k + 1 by nlinarith))⟩
  let E : Set (Fin n → Bool) :=
    {σ | (∑ v ∈ U, if Φ.IsLocallyFlippable σ v then (1 : ℝ) else 0) < (R : ℝ) / 3}
  let S : Finset (Fin n) := U.biUnion (closedNbr Φ)
  have hE_det : ∀ σ₁ σ₂, (∀ w ∈ S, σ₁ w = σ₂ w) → (σ₁ ∈ E ↔ σ₂ ∈ E) := by
    have hdir {τ₁ τ₂ : Fin n → Bool} (hτ : ∀ w ∈ S, τ₁ w = τ₂ w) {v : Fin n} (hv : v ∈ U)
        (h : Φ.IsLocallyFlippable τ₁ v) : Φ.IsLocallyFlippable τ₂ v := fun c hc hvc ↦ by
      obtain ⟨l, hlc, hne, hl⟩ := KSATFormula.isLocallyFlippable_iff.mp h c hc hvc
      have hw : l.var ∈ S := mem_biUnion.mpr ⟨v, hv, mem_insert_of_mem
        (mem_nbrVars_iff.mpr ⟨hne, c, hc, hvc, mem_clauseVars_iff.mpr ⟨l, hlc, rfl⟩⟩)⟩
      exact ⟨l, hlc, hne, by rw [Literal.eval_eq_true_iff] at hl ⊢; rw [← hτ l.var hw, hl]⟩
    intro σ₁ σ₂ hσ; simp only [E, Set.mem_ofPred_eq]
    have hsum : (∑ v ∈ U, if Φ.IsLocallyFlippable σ₁ v then (1 : ℝ) else 0) =
        ∑ v ∈ U, if Φ.IsLocallyFlippable σ₂ v then (1 : ℝ) else 0 := sum_congr rfl fun v hv ↦ by
      simp only [iff_iff_eq.mp ⟨hdir hσ hv, hdir (fun w hw ↦ (hσ w hw).symm) hv⟩]
    rw [hsum]
  have hm_ge : (2 / 3 : ℝ) * (R : ℝ) ≤ (((2 * R) / 3 + 1 : ℕ) : ℝ) := by
    linarith [show (2 : ℝ) * R ≤ 3 * (((2 * R) / 3 + 1 : ℕ) : ℝ) by
      exact_mod_cast (show 2 * R ≤ 3 * ((2 * R) / 3 + 1) by omega)]
  have hE_bound : gibbsEventProb Φ βstar E ≤
      Real.exp (-(1 / (6 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2)) * (n : ℝ)) :=
    (lem_LLL_GJL19_translate Φ βstar x hx (lll_x_cond_of_flippable_hyp hd hk hcond Φ hΦ)
      S E hE_det).trans (((mul_le_mul (flippable_bad_prob_le hk hcond hΦ U hU_disj)
      (flippable_prod_inv_le_exp hΦ (by omega) (by omega) U)
      (prod_nonneg fun j hj ↦
        inv_nonneg.mpr (sub_nonneg.mpr (hx j (Finset.mem_filter.mp hj).1).2.le))
      (by positivity)).trans_eq (by rw [mul_pow]; ring)).trans
      (flippable_exp_tail_arith hm_ge hU_card (by omega) (by omega)))
  have hcompl_sub : Eᶜ ∩ {σ | Φ.Satisfies σ} ⊆
      {σ | (n : ℝ) / (3 * (d : ℝ) ^ 2 * (k : ℝ) ^ 2) ≤ (flippableCount Φ σ : ℝ)} := by
    intro σ ⟨hnotE, hsat⟩
    simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt,
      sum_ite_one_eq_card_filter] at hnotE
    have hUr : (n : ℝ) ≤ (R : ℝ) * ((d : ℝ) ^ 2 * (k : ℝ) ^ 2) := by exact_mod_cast hU_card
    refine ((div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)).trans
      (hnotE.trans ?_)
    rw [flippableCount_def]; exact_mod_cast card_le_card fun v hv ↦ Finset.mem_filter.mpr
      ⟨mem_univ v, KSATFormula.isFlippable_of_isLocallyFlippable
        (Set.mem_ofPred_eq.mp hsat) (Finset.mem_filter.mp hv).2⟩
  refine ((sub_le_sub_left hE_bound 1).trans_eq ?_).trans (gibbsEventProb_mono hcompl_sub)
  rw [gibbsEventProb_inter_satisfies, gibbsEventProb_compl (lem_flippable_sat βstar hd hk hcond hΦ)]

/-! ### 5. Symmetric LLL Lower Bound and Binomial MGF / Chernoff Bounds -/

/-- Symmetric LLL satisfiability and product-measure probability lower bound (`exp(-2n/k^2)`). -/
theorem lll_satisfies_lower_bound {n k d : ℕ} (Φ : KSATFormula n k) (hΦ : Φ.InClass d)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (p : unitInterval)
    (hcrit : Real.exp 1 * (max (p : ℝ) (1 - (p : ℝ))) ^ k * ((k * d : ℕ) + 1 : ℝ) ≤ 1) :
    Φ.IsSatisfiable ∧
      Real.exp (-2 * (n : ℝ) / ((k : ℝ) ^ 2)) ≤
        (bernoulliHomMeasure (Fin n) p).real {σ | Φ.Satisfies σ} := by
  have hL := symmetric_lovasz_local_lemma_exp_le_of_one_le
    (isEventDependencyDigraph_clauseUnsatEvent n p) (Nat.mul_pos hk hd) (J := Φ.clauses)
    (p := (max (p : ℝ) (1 - (p : ℝ))) ^ k)
    (fun c hc ↦ bernoulliHomMeasure_real_clauseUnsatEvent_le hc p)
    (fun c hc ↦ card_outNeighborFinsetIn_clauseDepDigraph_le hΦ hc) hcrit
  rw [← satisfies_eq_biInter_compl_clauseUnsatEvent] at hL
  have hbase : Real.exp (-(1 / ((k : ℝ) * (d : ℝ)))) ≤ 1 - 1 / ((k * d : ℕ) + 1 : ℝ) := by
    rw [show 1 - 1 / ((k * d : ℕ) + 1 : ℝ) = (1 + 1 / ((k : ℝ) * (d : ℝ)))⁻¹ by
      push_cast; field_simp [(show (k : ℝ) ≠ 0 by positivity), (show (d : ℝ) ≠ 0 by positivity)]
      ring, Real.exp_neg]
    exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr
      (by linarith [Real.add_one_le_exp (1 / ((k : ℝ) * (d : ℝ)))])
  have hpow : Real.exp (-(Φ.clauses.card : ℝ) / ((k : ℝ) * (d : ℝ))) ≤
      (1 - 1 / ((k * d : ℕ) + 1 : ℝ)) ^ Φ.clauses.card := by
    rw [show -(Φ.clauses.card : ℝ) / ((k : ℝ) * (d : ℝ)) =
      (Φ.clauses.card : ℕ) * -(1 / ((k : ℝ) * (d : ℝ))) by ring, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hbase _
  have hexp_le : Real.exp (-2 * (n : ℝ) / ((k : ℝ) ^ 2)) ≤
      Real.exp (-(Φ.clauses.card : ℝ) / ((k : ℝ) * (d : ℝ))) := Real.exp_le_exp.mpr (by
    have hcl : (k : ℝ) * (Φ.clauses.card : ℝ) ≤ (n : ℝ) * (d : ℝ) := by
      exact_mod_cast Φ.mul_card_clauses_le hΦ
    have hdiv : (Φ.clauses.card : ℝ) / ((k : ℝ) * (d : ℝ)) ≤ (n : ℝ) / ((k : ℝ) ^ 2) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
    have hnn : 0 ≤ (n : ℝ) / ((k : ℝ) ^ 2) := by positivity
    linarith [show -2 * (n : ℝ) / ((k : ℝ) ^ 2) = -2 * ((n : ℝ) / ((k : ℝ) ^ 2)) by ring,
      show -(Φ.clauses.card : ℝ) / ((k : ℝ) * (d : ℝ)) =
        -((Φ.clauses.card : ℝ) / ((k : ℝ) * (d : ℝ))) by ring])
  have hlow := hexp_le.trans (hpow.trans hL)
  exact ⟨isSatisfiable_of_bernoulliHomMeasure_real_satisfies_pos ((Real.exp_pos _).trans_le hlow),
    hlow⟩

private lemma chernoff_count_ge_le {n : ℕ} (p : unitInterval) (f : (Fin n → Bool) → ℕ)
    {t B : ℝ} (ht : 1 ≤ t) (c : ℝ)
    (hmgf : ∑ σ : Fin n → Bool, (bernoulliHomMeasure (Fin n) p).real {σ} * t ^ f σ = B ^ n) :
    (bernoulliHomMeasure (Fin n) p).real {σ | c ≤ (f σ : ℝ)} ≤ B ^ n / t ^ c := by
  classical
  have ht_pos : 0 < t := by linarith
  rw [le_div_iff₀ (Real.rpow_pos_of_pos ht_pos c), bernoulliHomMeasure_real_eq_sum, sum_mul, ← hmgf]
  refine sum_le_sum fun σ _ ↦ ?_; by_cases hσ : c ≤ (f σ : ℝ)
  · rw [Set.indicator_of_mem (Set.mem_ofPred_eq.mpr hσ : σ ∈ {τ : Fin n → Bool | c ≤ (f τ : ℝ)})]
    exact mul_le_mul_of_nonneg_left
      ((Real.rpow_natCast t (f σ)).symm ▸ Real.rpow_le_rpow_of_exponent_le ht hσ)
      measureReal_nonneg
  · rw [Set.indicator_of_notMem (fun h ↦ hσ (Set.mem_ofPred_eq.mp h) :
      σ ∉ {τ : Fin n → Bool | c ≤ (f τ : ℝ)}), zero_mul]
    exact mul_nonneg measureReal_nonneg (pow_nonneg ht_pos.le _)

private lemma bernoulliHomMeasure_sum_prod {n : ℕ} (p : unitInterval) (f : Bool → ℝ) :
    ∑ σ : Fin n → Bool, (bernoulliHomMeasure (Fin n) p).real {σ} * ∏ i : Fin n, f (σ i) =
      ((p : ℝ) * f true + (1 - (p : ℝ)) * f false) ^ n := by
  have hterm (σ : Fin n → Bool) :
      (bernoulliHomMeasure (Fin n) p).real {σ} * ∏ i : Fin n, f (σ i) =
        ∏ i : Fin n, if σ i = true then (p : ℝ) * f true else (1 - (p : ℝ)) * f false := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_real_singleton, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ ↦ ?_; cases σ i <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun (_ : Fin n) (b : Bool) ↦
    if b = true then (p : ℝ) * f true else (1 - (p : ℝ)) * f false]
  simp [prod_const]

/-- Exact moment generating function of `falseCount` under `bernoulliHomMeasure (Fin n) p`. -/
theorem bernoulliHomMeasure_mgf_falseCount (n : ℕ) (p : unitInterval) (t : ℝ) :
    ∑ σ : Fin n → Bool, (bernoulliHomMeasure (Fin n) p).real {σ} * t ^ falseCount σ =
      ((p : ℝ) + (1 - (p : ℝ)) * t) ^ n := by
  have hpow (σ : Fin n → Bool) :
      t ^ falseCount σ = ∏ i : Fin n, if σ i = true then (1 : ℝ) else t := by
    have hf : univ.filter (fun i : Fin n ↦ ¬ σ i = true) =
        univ.filter (fun i : Fin n ↦ σ i = false) := by ext i; cases σ i <;> simp
    rw [prod_ite, prod_const_one, one_mul, prod_const, hf, falseCount_def]
  simp_rw [hpow]
  simpa using bernoulliHomMeasure_sum_prod p (fun b ↦ if b = true then (1 : ℝ) else t)

/-- Chernoff upper tail bound on `falseCount` under `bernoulliHomMeasure (Fin n) p` for `t ≥ 1`. -/
theorem bernoulliHomMeasure_real_falseCount_ge_le (n : ℕ) (p : unitInterval) {t : ℝ} (ht : 1 ≤ t)
    (c : ℝ) :
    (bernoulliHomMeasure (Fin n) p).real {σ | c ≤ (falseCount σ : ℝ)} ≤
      ((p : ℝ) + (1 - (p : ℝ)) * t) ^ n / t ^ c :=
  chernoff_count_ge_le p falseCount ht c (bernoulliHomMeasure_mgf_falseCount n p t)

/-- Exact moment generating function of `trueCount` under `bernoulliHomMeasure (Fin n) p`. -/
theorem bernoulliHomMeasure_mgf_trueCount (n : ℕ) (p : unitInterval) (t : ℝ) :
    ∑ σ : Fin n → Bool, (bernoulliHomMeasure (Fin n) p).real {σ} * t ^ trueCount σ =
      ((p : ℝ) * t + (1 - (p : ℝ))) ^ n := by
  have hpow (σ : Fin n → Bool) :
      t ^ trueCount σ = ∏ i : Fin n, if σ i = true then t else (1 : ℝ) := by
    rw [prod_ite, prod_const_one, mul_one, prod_const, trueCount_def]
  simp_rw [hpow]
  simpa using bernoulliHomMeasure_sum_prod p (fun b ↦ if b = true then t else (1 : ℝ))

/-- Chernoff upper tail bound on `trueCount` under `bernoulliHomMeasure (Fin n) p` for `t ≥ 1`. -/
theorem bernoulliHomMeasure_real_trueCount_ge_le (n : ℕ) (p : unitInterval) {t : ℝ} (ht : 1 ≤ t)
    (c : ℝ) :
    (bernoulliHomMeasure (Fin n) p).real {σ | c ≤ (trueCount σ : ℝ)} ≤
      ((p : ℝ) * t + (1 - (p : ℝ))) ^ n / t ^ c :=
  chernoff_count_ge_le p trueCount ht c (bernoulliHomMeasure_mgf_trueCount n p t)

end Papers.arxiv_2502_07135
