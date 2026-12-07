module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thi Kim Nhung Dang, Benedikt Peterseim,
   Milan Lopuhaä-Zwakenberg, Mariëlle Stoelinga, "Fuzzy Fault Trees: the Fast and the Formal",
   arXiv:2507.02886 (v2), https://arxiv.org/abs/2507.02886v2, DOI:
   https://doi.org/10.1007/978-3-032-05792-1_14. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_02886.FaultTree

import Mathlib.Probability.Independence.InfinitePi

/-!
# Crisp Fault Tree Reliability, Uniform Coupling Monotonicity, and Bottom-Up Calculation

This module formalizes Section 2.1, Section 5.1, and Appendix A.2 of
*Fuzzy Fault Trees: the Fast and the Formal* (`arXiv:2507.02886v2`) under standard Lean axioms:

1. **Independent Bernoulli product measures and uniform coupling monotonicity**:
   `bernoulliProdMeasure`, `bernoulliProb`, multilinear polynomial expansion and continuity, the
   product uniform distribution `uniformCubeMeasure` on `ι → unitInterval`, the exact coupling
   identity `coe_bernoulliProb_eq_uniformCoupling`, and monotonicity of `bernoulliProb` for
   monotone Boolean functions (`bernoulliProb_mono` and `bernoulliProb_fin_mono`, following the
   monotone composition proof on $\bigotimes \mathrm{Unif}[0, 1]$ in Appendix A.2).
2. **Crisp fault tree unreliability and cut-set expansion**:
   `FaultTree.ProbStatusVec`, `FaultTree.nodeUnreliability`, `FaultTree.unreliability`, law
   invariance for arbitrary mutually independent Bernoulli random vectors
   (`FaultTree.unreliability_eq_prob_of_iIndepFun`), the cut-set sum-product formula
   (`FaultTree.coe_unreliability_eq_sum_cutSets`), continuity, monotonicity, and subtree-restricted
   node unreliability `FaultTree.restrictedNodeUnreliability`.
3. **Crisp bottom-up algorithm on tree-structured fault trees**:
   recursive gate evaluation `FaultTree.crispBottomUp` and exact node- and root-level correctness on
   tree-structured fault trees (`FaultTree.IsTreeStructured.nodeUnreliability_eq_crispBottomUp` and
   `FaultTree.IsTreeStructured.unreliability_eq_crispBottomUp_root`).

## Main declarations

- `Papers.arxiv_2507_02886.bernoulliProdMeasure`, `Papers.arxiv_2507_02886.bernoulliProb`,
  `Papers.arxiv_2507_02886.uniformCubeMeasure`,
  `Papers.arxiv_2507_02886.coe_bernoulliProb_eq_uniformCoupling`,
  `Papers.arxiv_2507_02886.bernoulliProb_mono`,
  `Papers.arxiv_2507_02886.bernoulliProb_fin_mono`
- `Papers.arxiv_2507_02886.FaultTree.ProbStatusVec`,
  `Papers.arxiv_2507_02886.FaultTree.nodeUnreliability`,
  `Papers.arxiv_2507_02886.FaultTree.unreliability`,
  `Papers.arxiv_2507_02886.FaultTree.unreliability_eq_prob_of_iIndepFun`,
  `Papers.arxiv_2507_02886.FaultTree.coe_unreliability_eq_sum_cutSets`,
  `Papers.arxiv_2507_02886.FaultTree.restrictedNodeUnreliability`
- `Papers.arxiv_2507_02886.FaultTree.crispBottomUp`,
  `Papers.arxiv_2507_02886.FaultTree.IsTreeStructured.nodeUnreliability_eq_crispBottomUp`,
  `Papers.arxiv_2507_02886.FaultTree.IsTreeStructured.unreliability_eq_crispBottomUp_root`

## Source correspondence

- `sections/FTs.tex`: `\label{def:unreliability}` (`FaultTree.ProbStatusVec`,
  `FaultTree.unreliability`, `FaultTree.unreliability_eq_prob_of_iIndepFun`); `\label{eq:UT}`
  (`FaultTree.coe_unreliability_eq_sum_cutSets_ite`, `FaultTree.coe_unreliability_eq_sum_cutSets`).
- `sections/calculation.tex`: `\label{eq:prob_laws}` (`FaultTree.crispBottomUp`,
  `FaultTree.IsTreeStructured.nodeUnreliability_eq_crispBottomUp`,
  `FaultTree.IsTreeStructured.unreliability_eq_crispBottomUp_root`).
- `sections/appendix.tex`: `\label{lemma:monotonicity}` (`uniformCubeMeasure`,
  `coe_bernoulliProb_eq_uniformCoupling`, `bernoulliProb_fin_mono`, `bernoulliProb_mono`,
  `FaultTree.unreliability_mono`, `FaultTree.continuous_unreliability`).

## Formalization Notes

None.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory Relation

namespace Papers.arxiv_2507_02886

section BernoulliReliability

/-- Product measure $\bigotimes_{i \in \iota} \mathrm{Bern}(p_i)$ of independent Bernoulli
distributions on `ι → Bool`, where coordinate `i` takes value `true` with probability `p i` and
`false` with probability `1 - p i`. -/
noncomputable def bernoulliProdMeasure {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    Measure (ι → Bool) :=
  Measure.pi fun i ↦ bernoulliMeasure true false (p i)

lemma bernoulliProdMeasure_def {ι : Type*} [Fintype ι] (p : ι → unitInterval) :
    bernoulliProdMeasure p = Measure.pi fun i ↦ bernoulliMeasure true false (p i) := by rfl

/-- The Bernoulli product measure `bernoulliProdMeasure p` is a probability measure. -/
instance instIsProbabilityMeasureBernoulliProdMeasure {ι : Type*} [Fintype ι]
    (p : ι → unitInterval) : IsProbabilityMeasure (bernoulliProdMeasure p) := by
  rw [bernoulliProdMeasure_def]; infer_instance

private lemma bernoulliMeasure_real_singleton_bool (q : unitInterval) (x : Bool) :
    (bernoulliMeasure true false q).real {x} = if x then (q : ℝ) else 1 - (q : ℝ) := by
  cases x
  · rw [ite_eq_right Bool.false_ne_true]
    exact bernoulliMeasure_real_apply_of_notMem_of_mem q (MeasurableSet.singleton false)
      (by simp) (by simp)
  · rw [ite_eq_left rfl]
    exact bernoulliMeasure_real_apply_of_mem_of_notMem q (MeasurableSet.singleton true)
      (by simp) (by simp)

/-- Real mass of a singleton outcome `b : ι → Bool` under `bernoulliProdMeasure p`. -/
theorem bernoulliProdMeasure_real_singleton {ι : Type*} [Fintype ι] (p : ι → unitInterval)
    (b : ι → Bool) :
    (bernoulliProdMeasure p).real {b} =
      ∏ i : ι, if b i then (p i : ℝ) else 1 - (p i : ℝ) := by
  rw [measureReal_def, bernoulliProdMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, bernoulliMeasure_real_singleton_bool]

/-- Probability in `unitInterval` that a Boolean function `f : (ι → Bool) → Bool` evaluates to
`true` under `bernoulliProdMeasure p`. -/
noncomputable def bernoulliProb {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (p : ι → unitInterval) : unitInterval :=
  ⟨(bernoulliProdMeasure p).real {b | f b = true}, ⟨measureReal_nonneg, measureReal_le_one⟩⟩

lemma bernoulliProb_def {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (p : ι → unitInterval) :
    bernoulliProb f p =
      ⟨(bernoulliProdMeasure p).real {b | f b = true},
        ⟨measureReal_nonneg, measureReal_le_one⟩⟩ := by rfl

@[simp]
theorem coe_bernoulliProb {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (p : ι → unitInterval) :
    (bernoulliProb f p : ℝ) = (bernoulliProdMeasure p).real {b | f b = true} := by rfl

/-- Multilinear polynomial expansion of `bernoulliProb f p` over all Boolean vectors `b`. -/
theorem coe_bernoulliProb_eq_sum {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (p : ι → unitInterval) :
    (bernoulliProb f p : ℝ) =
      ∑ b : ι → Bool,
        if f b = true then ∏ i : ι, (if b i then (p i : ℝ) else 1 - (p i : ℝ)) else 0 := by
  let S : Finset (ι → Bool) := Finset.univ.filter fun b ↦ f b = true
  have hS : (S : Set (ι → Bool)) = {b | f b = true} := by
    ext b; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]; rfl
  rw [coe_bernoulliProb, ← hS, ← sum_measureReal_singleton S, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hb
  · exact bernoulliProdMeasure_real_singleton p b
  · rfl

/-- Every `bernoulliProb f` is continuous on `ι → unitInterval`, as a multilinear polynomial in the
coordinates `p i`. -/
@[continuity, fun_prop]
theorem continuous_bernoulliProb {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool) :
    Continuous (bernoulliProb f) := by
  have hval : (fun p ↦ (bernoulliProdMeasure p).real {b | f b = true}) = fun p ↦
      ∑ b ∈ Finset.univ.filter (fun b ↦ f b = true),
        ∏ i : ι, ((p i : ℝ) ^ (b i).toNat * (1 - (p i : ℝ)) ^ (1 - (b i).toNat)) := by
    ext p; rw [← coe_bernoulliProb, coe_bernoulliProb_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs
    · exact Finset.prod_congr rfl fun i _ ↦ by cases b i <;> simp
    · rfl
  refine Continuous.subtype_mk ?_ _; rw [hval]; fun_prop

/-- Joint product measure $Q = \bigotimes_{i \in \iota} \mathrm{Unif}[0, 1]$ of independent
uniform random variables on `unitInterval`. -/
noncomputable def uniformCubeMeasure (ι : Type*) [Fintype ι] : Measure (ι → unitInterval) :=
  Measure.pi fun _ : ι ↦ (volume : Measure unitInterval)

lemma uniformCubeMeasure_def (ι : Type*) [Fintype ι] :
    uniformCubeMeasure ι = Measure.pi fun _ : ι ↦ (volume : Measure unitInterval) := by rfl

/-- `uniformCubeMeasure ι` is a probability measure on `ι → unitInterval`. -/
instance instIsProbabilityMeasureUniformCubeMeasure (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (uniformCubeMeasure ι) := by
  rw [uniformCubeMeasure_def]; infer_instance

private lemma preimage_decide_le_true (q : unitInterval) :
    (fun x : unitInterval ↦ decide (x ≤ q)) ⁻¹' {true} = Set.Iic q := by ext x; simp

private lemma preimage_decide_le_false (q : unitInterval) :
    (fun x : unitInterval ↦ decide (x ≤ q)) ⁻¹' {false} = Set.Ioi q := by ext x; simp

private lemma measurable_decide_le (q : unitInterval) :
    Measurable (fun x : unitInterval ↦ decide (x ≤ q)) := by
  classical
  intro s _
  have hs : s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b; cases b <;> simp
  rw [hs, Set.preimage_union]
  refine MeasurableSet.union ?_ ?_ <;> split_ifs
  · rw [preimage_decide_le_true]; exact measurableSet_Iic
  · simp
  · rw [preimage_decide_le_false]; exact measurableSet_Ioi
  · simp

private lemma map_volume_decide_le_eq_bernoulliMeasure (q : unitInterval) :
    (volume : Measure unitInterval).map (fun x ↦ decide (x ≤ q)) =
      bernoulliMeasure true false q := by
  classical
  refine Measure.ext fun s _ ↦ ?_
  have hs : s = (if true ∈ s then {true} else ∅) ∪ (if false ∈ s then {false} else ∅) := by
    ext b; cases b <;> simp
  have hdisj : Disjoint (if true ∈ s then ({true} : Set Bool) else ∅)
      (if false ∈ s then ({false} : Set Bool) else ∅) := by
    split_ifs <;> simp
  have hm2 : MeasurableSet (if false ∈ s then ({false} : Set Bool) else ∅) :=
    MeasurableSet.of_discrete
  rw [hs, measure_union hdisj hm2, measure_union hdisj hm2]
  congr 1
  · split_ifs
    · rw [Measure.map_apply (measurable_decide_le q) (MeasurableSet.singleton true),
        preimage_decide_le_true, unitInterval.volume_Iic,
        bernoulliMeasure_apply q (MeasurableSet.singleton true)]
      simp only [Set.mem_singleton_iff, ↓reduceIte, ENNReal.ofReal_eq_coe_nnreal q.2.1]; rfl
    · simp
  · split_ifs
    · rw [Measure.map_apply (measurable_decide_le q) (MeasurableSet.singleton false),
        preimage_decide_le_false, unitInterval.volume_Ioi,
        bernoulliMeasure_apply q (MeasurableSet.singleton false)]
      simp only [Set.mem_singleton_iff, Bool.true_eq_false, ↓reduceIte,
        ENNReal.ofReal_eq_coe_nnreal (unitInterval.one_sub_nonneg q)]; rfl
    · simp

/-- **Uniform-cube coupling representation**: for every Boolean function `f : (ι → Bool) → Bool` and
probability vector `p : ι → unitInterval`, `bernoulliProb f p` equals the probability under
`Q = uniformCubeMeasure ι` of `{x | f (fun i ↦ decide (x i ≤ p i)) = true}`. -/
theorem coe_bernoulliProb_eq_uniformCoupling {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool)
    (p : ι → unitInterval) :
    (bernoulliProb f p : ℝ) =
      (uniformCubeMeasure ι).real
        {x : ι → unitInterval | f (fun i ↦ decide (x i ≤ p i)) = true} := by
  have hmap : (uniformCubeMeasure ι).map (fun (x : ι → unitInterval) i ↦ decide (x i ≤ p i)) =
      bernoulliProdMeasure p := by
    simp only [uniformCubeMeasure_def, bernoulliProdMeasure_def, ← Measure.infinitePi_eq_pi]
    rw [Measure.infinitePi_map_pi _ fun i ↦ measurable_decide_le (p i)]
    simp_rw [map_volume_decide_le_eq_bernoulliMeasure]
  have hmeas : Measurable (fun (x : ι → unitInterval) i ↦ decide (x i ≤ p i)) :=
    measurable_pi_iff.mpr fun i ↦ (measurable_decide_le (p i)).comp (measurable_pi_apply i)
  rw [coe_bernoulliProb, ← hmap, map_measureReal_apply hmeas MeasurableSet.of_discrete]
  rfl

/-- **Monotonicity of Bernoulli acceptance probability** on any finite index type `ι`: if
`f : (ι → Bool) → Bool` is monotone, then `bernoulliProb f` is monotone, proved via the monotone
uniform coupling `x ↦ (decide (x i ≤ p i))_i` under `uniformCubeMeasure ι`. -/
theorem bernoulliProb_mono {ι : Type*} [Fintype ι] {f : (ι → Bool) → Bool} (hf : Monotone f) :
    Monotone (bernoulliProb f) := by
  intro p q hpq
  rw [← Subtype.coe_le_coe, coe_bernoulliProb_eq_uniformCoupling,
    coe_bernoulliProb_eq_uniformCoupling]
  refine measureReal_mono (fun x hx ↦ ?_)
  have hle : (fun i ↦ decide (x i ≤ p i)) ≤ fun i ↦ decide (x i ≤ q i) := fun i ↦ by
    by_cases hxp : x i ≤ p i
    · simp [hxp, hxp.trans (hpq i)]
    · simp [hxp]
  exact top_unique (hx ▸ hf hle : true ≤ f (fun i ↦ decide (x i ≤ q i)))

/-- `Fin n` specialization of `bernoulliProb_mono`: if `f : (Fin n → Bool) → Bool` is monotone in
the product order, then `bernoulliProb f : (Fin n → unitInterval) → unitInterval` is monotone. -/
theorem bernoulliProb_fin_mono (n : ℕ) {f : (Fin n → Bool) → Bool} (hf : Monotone f) :
    Monotone (bernoulliProb f) :=
  bernoulliProb_mono hf

/-- Precomposing a Boolean function along an injective coordinate map corresponds to restricting
`bernoulliProb` to those coordinates. -/
theorem bernoulliProb_comp_of_injective {α ι : Type*} [Fintype α] [Fintype ι] {e : α → ι}
    (he : Function.Injective e) (g : (α → Bool) → Bool) (p : ι → unitInterval) :
    bernoulliProb (fun b ↦ g (fun a ↦ b (e a))) p = bernoulliProb g (fun a ↦ p (e a)) := by
  ext
  have hmap : (bernoulliProdMeasure p).map (fun b a ↦ b (e a)) =
      bernoulliProdMeasure (fun a ↦ p (e a)) := by
    simp only [bernoulliProdMeasure_def, ← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj he
  have hmeas : Measurable (fun (b : ι → Bool) (a : α) ↦ b (e a)) := by fun_prop
  rw [coe_bernoulliProb, coe_bernoulliProb, ← hmap,
    map_measureReal_apply hmeas MeasurableSet.of_discrete]
  rfl

namespace FaultTree
section UnreliabilityAndBottomUp
variable {V : Type*} [Fintype V] (T : FaultTree V)

/-- A probabilistic status vector assigning a failure probability in `unitInterval` ($[0, 1]$) to
each basic event of `T`. -/
abbrev ProbStatusVec : Type _ := T.BasicEvent → unitInterval

/-- Failure probability at node `v` under independent basic-event probabilities `p`. -/
noncomputable def nodeUnreliability (v : V) (p : T.ProbStatusVec) : unitInterval :=
  bernoulliProb (T.structureFunc v) p

lemma nodeUnreliability_def (v : V) (p : T.ProbStatusVec) :
    T.nodeUnreliability v p = bernoulliProb (T.structureFunc v) p := by rfl

/-- System unreliability $U_T(\vec{p})$ of a fault tree `T` with respect to probabilistic status
vector `p`. -/
noncomputable def unreliability (p : T.ProbStatusVec) : unitInterval :=
  bernoulliProb T.rootStructureFunc p

lemma unreliability_def (p : T.ProbStatusVec) :
    T.unreliability p = bernoulliProb T.rootStructureFunc p := by rfl

/-- System unreliability equals node unreliability at `T.root`. -/
theorem unreliability_eq_nodeUnreliability_root (p : T.ProbStatusVec) :
    T.unreliability p = T.nodeUnreliability T.root p := by
  rw [unreliability_def, nodeUnreliability_def]
  exact congrArg (fun f ↦ bernoulliProb f p) (funext T.rootStructureFunc_def)

/-- Law invariance of `T.unreliability p`: for any measurable space `(Ω, P)` and any family
`B : T.BasicEvent → Ω → Bool` of mutually independent Bernoulli random variables with parameters
`p v`, the probability that `T.rootStructureFunc (B · ω) = true` equals `T.unreliability p`. -/
theorem unreliability_eq_prob_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (p : T.ProbStatusVec) (B : T.BasicEvent → Ω → Bool)
    (hIndep : iIndepFun B P)
    (hLaw : ∀ v : T.BasicEvent, HasLaw (B v) (bernoulliMeasure true false (p v)) P) :
    P.real {ω | T.rootStructureFunc (fun v ↦ B v ω) = true} = (T.unreliability p : ℝ) := by
  rw [T.unreliability_def, coe_bernoulliProb, bernoulliProdMeasure_def]
  exact (hIndep.hasLaw_pi hLaw).measureReal_eq (p := fun b ↦ T.rootStructureFunc b = true)
    MeasurableSet.of_discrete

/-- Cut-set sum-product expansion of `T.unreliability p` using Boolean `if`-weights. -/
theorem coe_unreliability_eq_sum_cutSets_ite (p : T.ProbStatusVec) :
    (T.unreliability p : ℝ) =
      ∑ b ∈ T.cutSets, ∏ v : T.BasicEvent, if b v then (p v : ℝ) else 1 - (p v : ℝ) := by
  rw [unreliability_def, coe_bernoulliProb_eq_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext b; simp

/-- Cut-set sum-product expansion of `T.unreliability p` in exponent form:
$$U_T(\vec{p}) = \sum_{\vec{b} \in \mathcal{C}_T} \prod_{v \in \mathrm{BE}_T}
  p_v^{b_v} (1 - p_v)^{1 - b_v}.$$ -/
theorem coe_unreliability_eq_sum_cutSets (p : T.ProbStatusVec) :
    (T.unreliability p : ℝ) =
      ∑ b ∈ T.cutSets,
        ∏ v : T.BasicEvent, (p v : ℝ) ^ (b v).toNat * (1 - (p v : ℝ)) ^ (1 - (b v).toNat) := by
  rw [T.coe_unreliability_eq_sum_cutSets_ite p]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  cases b v <;> simp

/-- System unreliability `T.unreliability` is monotonically increasing with respect to the
pointwise order on probabilistic status vectors. -/
theorem unreliability_mono : Monotone T.unreliability := by
  intro p q hpq
  rw [T.unreliability_def, T.unreliability_def]
  exact bernoulliProb_mono T.rootStructureFunc_mono hpq

/-- Node unreliability `T.nodeUnreliability v` is monotonically increasing with respect to the
pointwise order on probabilistic status vectors. -/
theorem nodeUnreliability_mono (v : V) : Monotone (T.nodeUnreliability v) := by
  intro p q hpq
  rw [T.nodeUnreliability_def, T.nodeUnreliability_def]
  exact bernoulliProb_mono (T.structureFunc_mono v) hpq

/-- System unreliability `T.unreliability` is continuous on `T.ProbStatusVec`. -/
@[continuity, fun_prop]
theorem continuous_unreliability : Continuous T.unreliability := by
  rw [funext T.unreliability_def]; exact continuous_bernoulliProb T.rootStructureFunc

/-- Node unreliability `T.nodeUnreliability v` is continuous on `T.ProbStatusVec`. -/
@[continuity, fun_prop]
theorem continuous_nodeUnreliability (v : V) : Continuous (T.nodeUnreliability v) := by
  rw [funext (T.nodeUnreliability_def v)]; exact continuous_bernoulliProb (T.structureFunc v)

/-- Subtree-restricted node unreliability at `v`, defined solely as a function of basic-event
probabilities in `T.descendantBE v`. -/
noncomputable def restrictedNodeUnreliability (v : V)
    (q : T.descendantBE v → unitInterval) : unitInterval :=
  bernoulliProb (T.restrictedStructureFunc v) q

lemma restrictedNodeUnreliability_def (v : V) (q : T.descendantBE v → unitInterval) :
    T.restrictedNodeUnreliability v q = bernoulliProb (T.restrictedStructureFunc v) q := by rfl

/-- `T.restrictedNodeUnreliability v` is monotone on `T.descendantBE v → unitInterval`. -/
theorem restrictedNodeUnreliability_mono (v : V) :
    Monotone (T.restrictedNodeUnreliability v) := by
  intro p q hpq
  rw [T.restrictedNodeUnreliability_def, T.restrictedNodeUnreliability_def]
  exact bernoulliProb_mono (T.restrictedStructureFunc_mono v) hpq

/-- `T.restrictedNodeUnreliability v` is continuous on `T.descendantBE v → unitInterval`. -/
@[continuity, fun_prop]
theorem continuous_restrictedNodeUnreliability (v : V) :
    Continuous (T.restrictedNodeUnreliability v) := by
  rw [funext (T.restrictedNodeUnreliability_def v)]
  exact continuous_bernoulliProb (T.restrictedStructureFunc v)

/-- Node unreliability `T.nodeUnreliability v p` factors through `T.restrictedNodeUnreliability v`
applied to the restriction of `p` to `T.descendantBE v`. -/
theorem nodeUnreliability_eq_restrictedNodeUnreliability (v : V) (p : T.ProbStatusVec) :
    T.nodeUnreliability v p = T.restrictedNodeUnreliability v (fun u ↦ p u.1) := by
  have hfun : T.structureFunc v = fun b ↦ T.restrictedStructureFunc v (fun u ↦ b u.1) :=
    funext (T.structureFunc_eq_restrictedStructureFunc v)
  rw [nodeUnreliability_def, hfun, restrictedNodeUnreliability_def]
  exact bernoulliProb_comp_of_injective Subtype.val_injective (T.restrictedStructureFunc v) p

/-- Node unreliability at `v` depends only on the failure probabilities of basic events in
`T.descendantBE v`. -/
theorem nodeUnreliability_congr_descendantBE {v : V} {p₁ p₂ : T.ProbStatusVec}
    (h : ∀ u ∈ T.descendantBE v, p₁ u = p₂ u) :
    T.nodeUnreliability v p₁ = T.nodeUnreliability v p₂ := by
  rw [T.nodeUnreliability_eq_restrictedNodeUnreliability v p₁,
    T.nodeUnreliability_eq_restrictedNodeUnreliability v p₂]
  exact congrArg (T.restrictedNodeUnreliability v) (funext fun u ↦ h u.1 u.2)

/-- At a basic event `v`, `T.restrictedNodeUnreliability v q` evaluates `q` at `⟨⟨v, hv⟩, _⟩`. -/
theorem restrictedNodeUnreliability_be {v : V} (hv : T.gateType v = .be)
    (q : T.descendantBE v → unitInterval) :
    T.restrictedNodeUnreliability v q =
      q ⟨⟨v, hv⟩, mem_descendantBE_iff.mpr .refl⟩ := by
  let u₀ : T.BasicEvent := ⟨v, hv⟩
  have hmem : u₀ ∈ T.descendantBE v := mem_descendantBE_iff.mpr .refl
  have hf : T.restrictedStructureFunc v = fun b ↦ b ⟨u₀, hmem⟩ := by
    ext b
    rw [T.restrictedStructureFunc_def, T.structureFunc_be hv]
    exact dite_eq_left (t := fun hu ↦ b ⟨u₀, hu⟩) hmem
  ext
  rw [restrictedNodeUnreliability_def, hf]
  have hinj : Function.Injective (fun _ : Unit ↦ (⟨u₀, hmem⟩ : T.descendantBE v)) :=
    fun _ _ _ ↦ rfl
  have hcomp := bernoulliProb_comp_of_injective hinj (fun f : Unit → Bool ↦ f ()) q
  change (bernoulliProb (fun b ↦ b ⟨u₀, hmem⟩) q : ℝ) = _
  rw [show (fun b : T.descendantBE v → Bool ↦ b ⟨u₀, hmem⟩) =
      fun b ↦ (fun f : Unit → Bool ↦ f ()) (fun _ ↦ b ⟨u₀, hmem⟩) from rfl, hcomp,
    coe_bernoulliProb_eq_sum]
  let e : Bool ≃ (Unit → Bool) := (Equiv.funUnique Unit Bool).symm
  rw [← Equiv.sum_comp e, Fintype.sum_bool]
  simp [e]; rfl

private lemma coe_prod_unitInterval {α : Type*} (s : Finset α) (f : α → unitInterval) :
    ((∏ x ∈ s, f x : unitInterval) : ℝ) = ∏ x ∈ s, (f x : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.prod_cons, ih]

/-- Recursive crisp bottom-up probability evaluation at node `v` for probabilistic status vector
`p`, assigning `p v` at basic events, `1 - ∏ (1 - p_w)` at `OR` gates, and `∏ p_w` at `AND`
gates. -/
noncomputable def crispBottomUp (p : T.ProbStatusVec) (v : V) : unitInterval :=
  T.wellFounded_adj_flip.fix
    (fun u rec ↦
      match hu : T.gateType u with
      | .be => p ⟨u, hu⟩
      | .or => unitInterval.symm
          (∏ w ∈ (T.children u).attach, unitInterval.symm (rec w.1 (mem_children_iff.mp w.2)))
      | .and => ∏ w ∈ (T.children u).attach, rec w.1 (mem_children_iff.mp w.2)) v

private lemma crispBottomUp_unfold (p : T.ProbStatusVec) (v : V) :
    T.crispBottomUp p v =
      match hv : T.gateType v with
      | .be => p ⟨v, hv⟩
      | .or => unitInterval.symm
          (∏ w ∈ (T.children v).attach, unitInterval.symm (T.crispBottomUp p w.1))
      | .and => ∏ w ∈ (T.children v).attach, T.crispBottomUp p w.1 :=
  T.wellFounded_adj_flip.fix_eq _ v

/-- At a basic event `v`, `T.crispBottomUp p v` equals `p ⟨v, hv⟩`. -/
theorem crispBottomUp_be (p : T.ProbStatusVec) {v : V} (hv : T.gateType v = .be) :
    T.crispBottomUp p v = p ⟨v, hv⟩ := by
  rw [T.crispBottomUp_unfold p v]; split <;> simp_all

/-- At an `OR` gate `v`, `T.crispBottomUp p v` equals
`unitInterval.symm (∏ w ∈ T.children v, unitInterval.symm (T.crispBottomUp p w))`. -/
theorem crispBottomUp_or (p : T.ProbStatusVec) {v : V} (hv : T.gateType v = .or) :
    T.crispBottomUp p v =
      unitInterval.symm (∏ w ∈ T.children v, unitInterval.symm (T.crispBottomUp p w)) := by
  rw [T.crispBottomUp_unfold p v]
  split <;> [simp_all;
    rw [Finset.prod_attach (T.children v) fun w ↦ unitInterval.symm (T.crispBottomUp p w)];
    simp_all]

/-- Real-valued unfolding of `T.crispBottomUp p v` at an `OR` gate:
$p_v = 1 - \prod_{w \in ch(v)} (1 - p_w)$. -/
theorem coe_crispBottomUp_or (p : T.ProbStatusVec) {v : V} (hv : T.gateType v = .or) :
    (T.crispBottomUp p v : ℝ) = 1 - ∏ w ∈ T.children v, (1 - (T.crispBottomUp p w : ℝ)) := by
  rw [T.crispBottomUp_or p hv, unitInterval.coe_symm_eq, coe_prod_unitInterval]
  simp only [unitInterval.coe_symm_eq]

/-- At an `AND` gate `v`, `T.crispBottomUp p v` equals `∏ w ∈ T.children v, T.crispBottomUp p w`. -/
theorem crispBottomUp_and (p : T.ProbStatusVec) {v : V} (hv : T.gateType v = .and) :
    T.crispBottomUp p v = ∏ w ∈ T.children v, T.crispBottomUp p w := by
  rw [T.crispBottomUp_unfold p v]
  split <;> [simp_all; simp_all;
    exact Finset.prod_attach (T.children v) fun w ↦ T.crispBottomUp p w]

/-- Real-valued unfolding of `T.crispBottomUp p v` at an `AND` gate:
$p_v = \prod_{w \in ch(v)} p_w$. -/
theorem coe_crispBottomUp_and (p : T.ProbStatusVec) {v : V} (hv : T.gateType v = .and) :
    (T.crispBottomUp p v : ℝ) = ∏ w ∈ T.children v, (T.crispBottomUp p w : ℝ) := by
  rw [T.crispBottomUp_and p hv, coe_prod_unitInterval]

private lemma map_bernoulliProdMeasure_children {T : FaultTree V} (hT : T.IsTreeStructured)
    {v : V} (hv : T.gateType v ≠ .be) (q : T.descendantBE v → unitInterval) :
    (bernoulliProdMeasure q).map
      (fun (b : T.descendantBE v → Bool) (w : T.children v) (u : T.descendantBE w.1) ↦
        b (hT.sigmaChildrenDescendantEquiv hv ⟨w, u⟩)) =
      Measure.pi fun w : T.children v ↦
        bernoulliProdMeasure (fun u : T.descendantBE w.1 ↦
          q (hT.sigmaChildrenDescendantEquiv hv ⟨w, u⟩)) := by
  let e := hT.sigmaChildrenDescendantEquiv hv
  let f₁ : (T.descendantBE v → Bool) → ((Σ w : T.children v, T.descendantBE w.1) → Bool) :=
    fun b x ↦ b (e x)
  let f₂ : ((Σ w : T.children v, T.descendantBE w.1) → Bool) →
      ∀ w : T.children v, T.descendantBE w.1 → Bool :=
    MeasurableEquiv.piCurry fun (_ : T.children v) (_ : _) ↦ Bool
  have hcomp : (fun (b : T.descendantBE v → Bool) (w : T.children v) (u : T.descendantBE w.1) ↦
      b (e ⟨w, u⟩)) = f₂ ∘ f₁ := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop)]
  have hf₁ : (bernoulliProdMeasure q).map f₁ = bernoulliProdMeasure (fun x ↦ q (e x)) := by
    simp only [bernoulliProdMeasure_def, ← Measure.infinitePi_eq_pi, f₁]
    exact Measure.map_infinitePi_infinitePi_of_inj e.injective
  rw [hf₁]
  simp only [bernoulliProdMeasure_def, ← Measure.infinitePi_eq_pi, f₂]
  exact Measure.infinitePi_map_piCurry
    (fun (w : T.children v) (u : T.descendantBE w.1) ↦
      bernoulliMeasure true false (q (e ⟨w, u⟩)))

private lemma restrictedStructureFunc_child_eq {T : FaultTree V} (hT : T.IsTreeStructured)
    {v : V} (hv : T.gateType v ≠ .be) (b : T.descendantBE v → Bool) (w : T.children v) :
    T.structureFunc w.1 (fun u ↦
      @dite Bool (u ∈ T.descendantBE v) (Classical.dec _) (fun hu ↦ b ⟨u, hu⟩) (fun _ ↦ false)) =
      T.restrictedStructureFunc w.1
        (fun u ↦ b (hT.sigmaChildrenDescendantEquiv hv ⟨w, u⟩)) := by
  rw [T.restrictedStructureFunc_def]
  refine T.structureFunc_eq_of_eqOn_descendantBE fun u hu ↦ ?_
  have huv : u ∈ T.descendantBE v := mem_descendantBE_iff.mpr <|
    ReflTransGen.head (mem_children_iff.mp w.2) (mem_descendantBE_iff.mp hu)
  rw [dite_eq_left huv, dite_eq_left hu]
  exact congrArg b (Subtype.ext (hT.sigmaChildrenDescendantEquiv_coe hv ⟨w, ⟨u, hu⟩⟩).symm)

private lemma bool_set_false_eq_compl {α : Type*} (g : α → Bool) :
    ({x : α | g x = false} : Set α) = ({x : α | g x = true} : Set α)ᶜ := by ext x; simp

/-- Subtree-restricted recurrence at an `AND` gate in a tree-structured fault tree:
`T.restrictedNodeUnreliability v q` factors as the product of child restricted unreliabilities. -/
theorem IsTreeStructured.restrictedNodeUnreliability_and {T : FaultTree V}
    (hT : T.IsTreeStructured) {v : V} (hv : T.gateType v = .and)
    (q : T.descendantBE v → unitInterval) :
    T.restrictedNodeUnreliability v q =
      ∏ w : T.children v,
        T.restrictedNodeUnreliability w.1
          (fun u ↦ q (hT.sigmaChildrenDescendantEquiv (by simp [hv]) ⟨w, u⟩)) := by
  have hv_ne : T.gateType v ≠ .be := by simp [hv]
  let e := hT.sigmaChildrenDescendantEquiv hv_ne
  let Φ : (T.descendantBE v → Bool) → ∀ w : T.children v, T.descendantBE w.1 → Bool :=
    fun b w u ↦ b (e ⟨w, u⟩)
  have hpre : {b : T.descendantBE v → Bool | T.restrictedStructureFunc v b = true} =
      Φ ⁻¹' (Set.univ.pi fun w : T.children v ↦
        {bw | T.restrictedStructureFunc w.1 bw = true}) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [T.restrictedStructureFunc_def, T.structureFunc_and_eq_true_iff hv]
    refine ⟨fun h w ↦ ?_, fun h w hw ↦ ?_⟩
    · rw [← restrictedStructureFunc_child_eq hT hv_ne b w]; exact h w.1 w.2
    · rw [restrictedStructureFunc_child_eq hT hv_ne b ⟨w, hw⟩]; exact h ⟨w, hw⟩
  ext
  rw [restrictedNodeUnreliability_def, coe_bernoulliProb, hpre,
    ← map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete,
    map_bernoulliProdMeasure_children hT hv_ne q, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod, coe_prod_unitInterval]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [T.restrictedNodeUnreliability_def, coe_bernoulliProb, measureReal_def]

/-- Real-valued subtree-restricted recurrence at an `AND` gate in a tree-structured fault tree. -/
theorem IsTreeStructured.coe_restrictedNodeUnreliability_and {T : FaultTree V}
    (hT : T.IsTreeStructured) {v : V} (hv : T.gateType v = .and)
    (q : T.descendantBE v → unitInterval) :
    (T.restrictedNodeUnreliability v q : ℝ) =
      ∏ w : T.children v,
        (T.restrictedNodeUnreliability w.1
          (fun u ↦ q (hT.sigmaChildrenDescendantEquiv (by simp [hv]) ⟨w, u⟩)) : ℝ) := by
  rw [hT.restrictedNodeUnreliability_and hv q, coe_prod_unitInterval]

/-- Subtree-restricted recurrence at an `OR` gate in a tree-structured fault tree:
`T.restrictedNodeUnreliability v q` factors via `unitInterval.symm` across child restricted
unreliabilities. -/
theorem IsTreeStructured.restrictedNodeUnreliability_or {T : FaultTree V}
    (hT : T.IsTreeStructured) {v : V} (hv : T.gateType v = .or)
    (q : T.descendantBE v → unitInterval) :
    T.restrictedNodeUnreliability v q =
      unitInterval.symm (∏ w : T.children v,
        unitInterval.symm (T.restrictedNodeUnreliability w.1
          (fun u ↦ q (hT.sigmaChildrenDescendantEquiv (by simp [hv]) ⟨w, u⟩)))) := by
  have hv_ne : T.gateType v ≠ .be := by simp [hv]
  let e := hT.sigmaChildrenDescendantEquiv hv_ne
  let Φ : (T.descendantBE v → Bool) → ∀ w : T.children v, T.descendantBE w.1 → Bool :=
    fun b w u ↦ b (e ⟨w, u⟩)
  have hpre : {b : T.descendantBE v → Bool | T.restrictedStructureFunc v b = false} =
      Φ ⁻¹' (Set.univ.pi fun w : T.children v ↦
        {bw | T.restrictedStructureFunc w.1 bw = false}) := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left]
    rw [T.restrictedStructureFunc_def, T.structureFunc_or_eq_false_iff hv]
    refine ⟨fun h w ↦ ?_, fun h w hw ↦ ?_⟩
    · rw [← restrictedStructureFunc_child_eq hT hv_ne b w]; exact h w.1 w.2
    · rw [restrictedStructureFunc_child_eq hT hv_ne b ⟨w, hw⟩]; exact h ⟨w, hw⟩
  ext
  have hfalse : (bernoulliProdMeasure q).real
      {b : T.descendantBE v → Bool | T.restrictedStructureFunc v b = false} =
      ∏ w : T.children v, (1 - (T.restrictedNodeUnreliability w.1 (fun u ↦ q (e ⟨w, u⟩)) : ℝ)) := by
    rw [hpre, ← map_measureReal_apply (by fun_prop) MeasurableSet.of_discrete,
      map_bernoulliProdMeasure_children hT hv_ne q, measureReal_def, Measure.pi_pi,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← measureReal_def, bool_set_false_eq_compl (T.restrictedStructureFunc w.1),
      probReal_compl_eq_one_sub MeasurableSet.of_discrete,
      T.restrictedNodeUnreliability_def, coe_bernoulliProb]
  have htrue : (bernoulliProdMeasure q).real
      {b : T.descendantBE v → Bool | T.restrictedStructureFunc v b = true} =
      1 - (bernoulliProdMeasure q).real
        {b : T.descendantBE v → Bool | T.restrictedStructureFunc v b = false} := by
    rw [bool_set_false_eq_compl (T.restrictedStructureFunc v),
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]; ring
  rw [restrictedNodeUnreliability_def, coe_bernoulliProb, htrue, hfalse,
    unitInterval.coe_symm_eq, coe_prod_unitInterval]
  simp only [unitInterval.coe_symm_eq]; rfl

/-- Real-valued subtree-restricted recurrence at an `OR` gate in a tree-structured fault tree. -/
theorem IsTreeStructured.coe_restrictedNodeUnreliability_or {T : FaultTree V}
    (hT : T.IsTreeStructured) {v : V} (hv : T.gateType v = .or)
    (q : T.descendantBE v → unitInterval) :
    (T.restrictedNodeUnreliability v q : ℝ) =
      1 - ∏ w : T.children v,
        (1 - (T.restrictedNodeUnreliability w.1
          (fun u ↦ q (hT.sigmaChildrenDescendantEquiv (by simp [hv]) ⟨w, u⟩)) : ℝ)) := by
  rw [hT.restrictedNodeUnreliability_or hv q, unitInterval.coe_symm_eq, coe_prod_unitInterval]
  simp only [unitInterval.coe_symm_eq]

/-- **Crisp bottom-up correctness (node level)**: in a tree-structured fault tree `T`, the exact
probabilistic failure probability `T.nodeUnreliability v p` equals the bottom-up value
`T.crispBottomUp p v` at every vertex `v`. -/
theorem IsTreeStructured.nodeUnreliability_eq_crispBottomUp {T : FaultTree V}
    (hT : T.IsTreeStructured) (p : T.ProbStatusVec) (v : V) :
    T.nodeUnreliability v p = T.crispBottomUp p v := by
  refine T.adj_induction
    (motive := fun u ↦ T.nodeUnreliability u p = T.crispBottomUp p u) (fun u ih ↦ ?_) v
  rw [T.nodeUnreliability_eq_restrictedNodeUnreliability u p]
  rcases hu : T.gateType u with _ | _ | _
  · rw [T.restrictedNodeUnreliability_be hu, T.crispBottomUp_be p hu]
  · rw [hT.restrictedNodeUnreliability_or hu, T.crispBottomUp_or p hu]
    congr 1
    rw [← Finset.prod_attach (T.children u) fun w ↦ unitInterval.symm (T.crispBottomUp p w)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    congr 1; rw [← ih w.1 w.2, T.nodeUnreliability_eq_restrictedNodeUnreliability w.1 p]
    exact congrArg (T.restrictedNodeUnreliability w.1)
      (funext fun b ↦ congrArg p (hT.sigmaChildrenDescendantEquiv_coe (by simp [hu]) ⟨w, b⟩))
  · rw [hT.restrictedNodeUnreliability_and hu, T.crispBottomUp_and p hu]
    rw [← Finset.prod_attach (T.children u) fun w ↦ T.crispBottomUp p w]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [← ih w.1 w.2, T.nodeUnreliability_eq_restrictedNodeUnreliability w.1 p]
    exact congrArg (T.restrictedNodeUnreliability w.1)
      (funext fun b ↦ congrArg p (hT.sigmaChildrenDescendantEquiv_coe (by simp [hu]) ⟨w, b⟩))

/-- **Crisp bottom-up correctness (system level)**: in a tree-structured fault tree `T`, the system
unreliability $U_T(\vec{p})$ equals `T.crispBottomUp p T.root`. -/
theorem IsTreeStructured.unreliability_eq_crispBottomUp_root {T : FaultTree V}
    (hT : T.IsTreeStructured) (p : T.ProbStatusVec) :
    T.unreliability p = T.crispBottomUp p T.root := by
  rw [T.unreliability_eq_nodeUnreliability_root p]
  exact hT.nodeUnreliability_eq_crispBottomUp p T.root

end UnreliabilityAndBottomUp
end FaultTree
end BernoulliReliability
end Papers.arxiv_2507_02886
