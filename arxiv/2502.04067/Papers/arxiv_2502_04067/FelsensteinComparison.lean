module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew J. Penn, Neil Scheidwasser, Mark P.
   Khurana, Christl A. Donnelly, David A. Duchêne, Samir Bhatt, "Generalised Bayesian
   distance-based phylogenetics for the genomics era", arXiv:2502.04067 (v1),
   https://arxiv.org/abs/2502.04067. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_04067.TreeLikelihood
public import Papers.arxiv_2502_04067.EntropyAsymptotics
public import PaperLib.InformationTheory.Entropy.Conditional
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Analytical Comparison to Felsenstein's Likelihood and Generalized Bayes Calibration

Formalization of the analytical comparison between entropic and Felsenstein likelihoods
(`eq:approx1`, `lem:k2`, `eq:distribution_difference`, and generalized Bayes KL calibration) of
Penn, Scheidwasser, Khurana, Donnelly, Duchêne, and Bhatt (`arXiv:2502.04067v1`) under standard
Lean axioms, together with Erratum 4 counterexamples and joint four-taxon DNA non-vacuity.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory SimpleGraph Topology
open scoped BigOperators

namespace Papers.arxiv_2502_04067

/-! ### 1. Joint site measure, chain rule, and asymptotic entropy ratio (`eq:approx1`) -/

section ChainRuleAndAsymptotics

variable {α V : Type*}

/-- Restriction of a full-tree site pattern `g : V → α` to internal (non-leaf) vertices of `G`. -/
def internalRestrict (G : SimpleGraph V) (g : V → α) : {v : V // v ∉ G.leafSet} → α :=
  fun v ↦ g v.1

/-- Definitional expansion of `internalRestrict`. -/
theorem internalRestrict_def (G : SimpleGraph V) :
    internalRestrict (α := α) G = fun g v ↦ g v.1 := by rfl

/-- Evaluation of `internalRestrict` at an internal vertex `v`. -/
@[simp] theorem internalRestrict_apply (G : SimpleGraph V) (g : V → α)
    (v : {v : V // v ∉ G.leafSet}) : internalRestrict G g v = g v.1 := by rfl

/-- Single-site Felsenstein marginal entropy `H(X) = ∑ l₀, negMulLog (λ_F(l₀, U, b))`. -/
noncomputable def felsensteinSiteEntropy [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) : ℝ := by
  classical
  exact ∑ l₀ : G.leafSet → α, Real.negMulLog (felsensteinSiteLikelihood M hG b r l₀)

/-- Definitional expansion of `felsensteinSiteEntropy`. -/
theorem felsensteinSiteEntropy_def [Fintype α] [Fintype V] (M : ReversibleSubstitutionCTMC α)
    {G : SimpleGraph V} [Fintype (G.leafSet → α)] (hG : G.IsTree) (b : V → V → ℝ) (r : V) :
    felsensteinSiteEntropy M hG b r =
      ∑ l₀ : G.leafSet → α, Real.negMulLog (felsensteinSiteLikelihood M hG b r l₀) := by
  dsimp only [felsensteinSiteEntropy]
  exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl

/-- Joint probability measure on full-tree site patterns `V → α`. -/
noncomputable def sitePatternMeasure [Fintype α] [Fintype V] [MeasurableSpace (V → α)]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) : Measure (V → α) := by
  classical
  exact (isProbDist_sitePatternProb M hG hb r).toPMF.toMeasure

/-- Definitional expansion of `sitePatternMeasure`. -/
theorem sitePatternMeasure_def [Fintype α] [Fintype V] [Fintype (V → α)]
    [MeasurableSpace (V → α)] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    sitePatternMeasure M hG hb r = (isProbDist_sitePatternProb M hG hb r).toPMF.toMeasure := by
  dsimp only [sitePatternMeasure]; congr 1

/-- `sitePatternMeasure` is a probability measure. -/
theorem isProbabilityMeasure_sitePatternMeasure [Fintype α] [Fintype V]
    [MeasurableSpace (V → α)] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    IsProbabilityMeasure (sitePatternMeasure M hG hb r) := by
  dsimp only [sitePatternMeasure]; infer_instance

/-- Under nonnegative branch lengths, `felsensteinSiteEntropy` equals the `pmfShannonEntropyReal`
of `felsensteinSiteLikelihood`. -/
theorem felsensteinSiteEntropy_eq_pmfShannonEntropyReal [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} [Fintype (G.leafSet → α)]
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    felsensteinSiteEntropy M hG b r =
      InformationTheory.pmfShannonEntropyReal
        (isProbDist_felsensteinSiteLikelihood M hG hb r).toPMF := by
  rw [felsensteinSiteEntropy_def, InformationTheory.pmfShannonEntropyReal_def]
  exact Finset.sum_congr rfl fun l₀ _ ↦ by
    rw [ProbabilityTheory.IsProbDist.toReal_toPMF_apply]

/-- Conditional entropy `H(Y | X)` of internal states given leaf states under the joint site
measure with discrete measurable spaces. -/
noncomputable def internalCondEntropy [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) : ℝ := by
  let mV : MeasurableSpace (V → α) := ⊤
  let mL : MeasurableSpace (G.leafSet → α) := ⊤
  let mI : MeasurableSpace ({v : V // v ∉ G.leafSet} → α) := ⊤
  classical
  exact InformationTheory.condEntropyRVReal
    (internalRestrict G) (leafRestrict G) (sitePatternMeasure M hG hb r)

private def leafInternalEquiv (G : SimpleGraph V) (α : Type*)
    [DecidablePred (· ∈ G.leafSet)] :
    (V → α) ≃ (G.leafSet → α) × ({v : V // v ∉ G.leafSet} → α) where
  toFun g := (leafRestrict G g, internalRestrict G g)
  invFun p v := if hv : v ∈ G.leafSet then p.1 ⟨v, hv⟩ else p.2 ⟨v, hv⟩
  left_inv g := funext fun v ↦ by by_cases hv : v ∈ G.leafSet <;> simp [hv]
  right_inv p := by
    ext x <;> simp [x.2]

private noncomputable def leafInternalMeasurableEquiv (G : SimpleGraph V) (α : Type*)
    [Finite α] [Finite V]
    [MeasurableSpace (V → α)] [MeasurableSingletonClass (V → α)]
    [MeasurableSpace (G.leafSet → α)] [MeasurableSingletonClass (G.leafSet → α)]
    [MeasurableSpace ({v : V // v ∉ G.leafSet} → α)]
    [MeasurableSingletonClass ({v : V // v ∉ G.leafSet} → α)]
    [DecidablePred (· ∈ G.leafSet)] :
    (V → α) ≃ᵐ (G.leafSet → α) × ({v : V // v ∉ G.leafSet} → α) :=
  ⟨leafInternalEquiv G α, measurable_of_finite _, measurable_of_finite _⟩

/-- Chain rule decomposition `H(X, Y) = H(X) + H(Y | X)` for leaf and internal site patterns
under `sitePatternMeasure`. -/
theorem shannonEntropyRVReal_leaf_internal_eq_add [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [MeasurableSpace (V → α)] [MeasurableSpace (G.leafSet → α)]
    [MeasurableSingletonClass (G.leafSet → α)]
    [MeasurableSpace ({v : V // v ∉ G.leafSet} → α)]
    [MeasurableSingletonClass ({v : V // v ∉ G.leafSet} → α)]
    [Fintype (G.leafSet → α)] [Fintype ({v : V // v ∉ G.leafSet} → α)]
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V)
    (hX : AEMeasurable (leafRestrict G) (sitePatternMeasure M hG hb r))
    (hY : AEMeasurable (internalRestrict G) (sitePatternMeasure M hG hb r)) :
    InformationTheory.shannonEntropyRVReal
        (fun g ↦ (leafRestrict G g, internalRestrict G g)) (sitePatternMeasure M hG hb r) =
      InformationTheory.shannonEntropyRVReal (leafRestrict G) (sitePatternMeasure M hG hb r) +
        InformationTheory.condEntropyRVReal
          (internalRestrict G) (leafRestrict G) (sitePatternMeasure M hG hb r) := by
  have : IsProbabilityMeasure (sitePatternMeasure M hG hb r) :=
    isProbabilityMeasure_sitePatternMeasure M hG hb r
  exact InformationTheory.shannonEntropyRVReal_prod_eq_left hX hY

/-- Nonnegativity of internal conditional entropy `0 ≤ H(Y | X)`. -/
theorem condEntropyRVReal_internal_leaf_nonneg [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [MeasurableSpace (V → α)] [MeasurableSpace (G.leafSet → α)]
    [MeasurableSingletonClass (G.leafSet → α)]
    [MeasurableSpace ({v : V // v ∉ G.leafSet} → α)]
    [MeasurableSingletonClass ({v : V // v ∉ G.leafSet} → α)]
    [Fintype (G.leafSet → α)] [Fintype ({v : V // v ∉ G.leafSet} → α)]
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    0 ≤ InformationTheory.condEntropyRVReal
      (internalRestrict G) (leafRestrict G) (sitePatternMeasure M hG hb r) := by
  have : IsProbabilityMeasure (sitePatternMeasure M hG hb r) :=
    isProbabilityMeasure_sitePatternMeasure M hG hb r
  exact InformationTheory.condEntropyRVReal_nonneg _ _ _

/-- Monotonicity `H(X) ≤ H(X, Y)` from leaf patterns to full-tree patterns. -/
theorem shannonEntropyRVReal_leaf_le_leaf_internal [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [MeasurableSpace (V → α)] [MeasurableSpace (G.leafSet → α)]
    [MeasurableSingletonClass (G.leafSet → α)]
    [MeasurableSpace ({v : V // v ∉ G.leafSet} → α)]
    [MeasurableSingletonClass ({v : V // v ∉ G.leafSet} → α)]
    [Fintype (G.leafSet → α)] [Fintype ({v : V // v ∉ G.leafSet} → α)]
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V)
    (hX : AEMeasurable (leafRestrict G) (sitePatternMeasure M hG hb r))
    (hY : AEMeasurable (internalRestrict G) (sitePatternMeasure M hG hb r)) :
    InformationTheory.shannonEntropyRVReal (leafRestrict G) (sitePatternMeasure M hG hb r) ≤
      InformationTheory.shannonEntropyRVReal
        (fun g ↦ (leafRestrict G g, internalRestrict G g)) (sitePatternMeasure M hG hb r) := by
  linarith [shannonEntropyRVReal_leaf_internal_eq_add M hG hb r hX hY,
    condEntropyRVReal_internal_leaf_nonneg M hG hb r]

/-- Joint entropy `H(X, Y)` of `(leafRestrict G, internalRestrict G)` equals
`-M.treeExpectedLogLikelihood hG b r`. -/
theorem shannonEntropyRVReal_leaf_internal_eq_neg_treeExpectedLogLikelihood [Fintype α]
    [Fintype V] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [MeasurableSpace (V → α)] [MeasurableSingletonClass (V → α)]
    [MeasurableSpace (G.leafSet → α)] [MeasurableSingletonClass (G.leafSet → α)]
    [MeasurableSpace ({v : V // v ∉ G.leafSet} → α)]
    [MeasurableSingletonClass ({v : V // v ∉ G.leafSet} → α)]
    [Fintype (G.leafSet → α)] [Fintype ({v : V // v ∉ G.leafSet} → α)]
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    InformationTheory.shannonEntropyRVReal
        (fun g ↦ (leafRestrict G g, internalRestrict G g)) (sitePatternMeasure M hG hb r) =
      -treeExpectedLogLikelihood M hG b r := by
  classical
  have : IsProbabilityMeasure (sitePatternMeasure M hG hb r) :=
    isProbabilityMeasure_sitePatternMeasure M hG hb r
  let e := leafInternalMeasurableEquiv G α
  have hcomp : (fun g ↦ (leafRestrict G g, internalRestrict G g)) = (e ∘ id) := rfl
  rw [hcomp, InformationTheory.shannonEntropyRVReal_comp_equiv e aemeasurable_id,
    InformationTheory.shannonEntropyRVReal_def, Measure.map_id, sitePatternMeasure_def,
    InformationTheory.shannonEntropyReal_toMeasure,
    treeExpectedLogLikelihood_eq_neg_pmfShannonEntropyReal M hG hb r, neg_neg]

/-- Leaf marginal entropy `H(X)` equals `pmfShannonEntropyReal` of `felsensteinSiteLikelihood`
(and hence `felsensteinSiteEntropy M hG b r`). -/
theorem shannonEntropyRVReal_leaf_eq_pmfShannonEntropyReal [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    [MeasurableSpace (V → α)] [MeasurableSingletonClass (V → α)]
    [MeasurableSpace (G.leafSet → α)] [MeasurableSingletonClass (G.leafSet → α)]
    [Fintype (G.leafSet → α)]
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    InformationTheory.shannonEntropyRVReal (leafRestrict G) (sitePatternMeasure M hG hb r) =
      InformationTheory.pmfShannonEntropyReal
        (isProbDist_felsensteinSiteLikelihood M hG hb r).toPMF := by
  classical
  have hmap : ((sitePatternMeasure M hG hb r).map (leafRestrict G)) =
      (isProbDist_felsensteinSiteLikelihood M hG hb r).toPMF.toMeasure := by
    rw [sitePatternMeasure_def, PMF.toMeasure_map _ _ (measurable_of_finite _)]
    congr 1; ext l₀
    rw [PMF.map_apply, tsum_fintype]
    simp only [ProbabilityTheory.IsProbDist.toPMF_apply]
    rw [felsensteinSiteLikelihood_apply,
      ENNReal.ofReal_sum_of_nonneg fun h _ ↦ (isProbDist_sitePatternProb M hG hb r).nonneg h,
      Finset.sum_filter]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [eq_comm]
  rw [InformationTheory.shannonEntropyRVReal_def, hmap,
    InformationTheory.shannonEntropyReal_toMeasure]

/-- Exact discrete decomposition `-treeExpectedLogLikelihood = felsensteinSiteEntropy +
internalCondEntropy` and nonnegativity `0 ≤ internalCondEntropy`, `felsensteinSiteEntropy ≤
-treeExpectedLogLikelihood`. -/
theorem treeExpectedLogLikelihood_eq_neg_felsensteinSiteEntropy_sub_internalCondEntropy
    [Fintype α] [Fintype V] (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    -treeExpectedLogLikelihood M hG b r =
        felsensteinSiteEntropy M hG b r + internalCondEntropy M hG hb r ∧
      0 ≤ internalCondEntropy M hG hb r ∧
      felsensteinSiteEntropy M hG b r ≤ -treeExpectedLogLikelihood M hG b r := by
  let mV : MeasurableSpace (V → α) := ⊤
  let mL : MeasurableSpace (G.leafSet → α) := ⊤
  let mI : MeasurableSpace ({v : V // v ∉ G.leafSet} → α) := ⊤
  classical
  have hchain := shannonEntropyRVReal_leaf_internal_eq_add M hG hb r
    (measurable_of_finite _).aemeasurable (measurable_of_finite _).aemeasurable
  have hjoint := shannonEntropyRVReal_leaf_internal_eq_neg_treeExpectedLogLikelihood M hG hb r
  have hleaf := shannonEntropyRVReal_leaf_eq_pmfShannonEntropyReal M hG hb r
  rw [← felsensteinSiteEntropy_eq_pmfShannonEntropyReal M hG hb r] at hleaf
  have hnn : 0 ≤ internalCondEntropy M hG hb r :=
    condEntropyRVReal_internal_leaf_nonneg M hG hb r
  have heq : -treeExpectedLogLikelihood M hG b r =
      felsensteinSiteEntropy M hG b r + internalCondEntropy M hG hb r := by
    dsimp only [internalCondEntropy]; linarith
  exact ⟨heq, hnn, by linarith⟩

/-- On a nontrivial alphabet, the stationary Shannon entropy is strictly positive. -/
theorem stationaryEntropy_pos [Fintype α] [Nontrivial α] (M : ReversibleSubstitutionCTMC α) :
    0 < M.stationaryEntropy := by
  classical
  obtain ⟨a₀⟩ := M.nonempty
  obtain ⟨b₀, hb₀⟩ := exists_ne a₀
  have hle : M.π a₀ + M.π b₀ ≤ 1 := by
    rw [← M.sum_stationary, ← Finset.sum_pair hb₀.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
      M.stationary_nonneg _
  have hlt1 : M.π a₀ < 1 := by linarith [M.stationary_pos b₀]
  have hterm_pos : 0 < Real.negMulLog (M.π a₀) := by
    rw [Real.negMulLog, neg_mul, Left.neg_pos_iff]
    exact mul_neg_of_pos_of_neg (M.stationary_pos a₀)
      (Real.log_neg (M.stationary_pos a₀) hlt1)
  have hsum : M.stationaryEntropy = ∑ a : α, Real.negMulLog (M.π a) := by
    rw [M.stationaryEntropy_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.negMulLog]
  rw [hsum]
  refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, hterm_pos⟩
  exact Real.negMulLog_nonneg (M.stationary_nonneg a)
    (M.isProbDist.le_one a)

private lemma tree_const_of_parent_eq {G : SimpleGraph V} (hG : G.IsTree) (r : V) (g : V → α)
    (hpar : ∀ v, v ≠ r → g (hG.treeParent r v) = g v) : ∀ u v : V, g u = g v := by
  have hroot : ∀ n : ℕ, ∀ v : V, G.vertexLength r v = n → g v = g r := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro v hv
      by_cases hvr : v = r
      · subst hvr; rfl
      · have hlen := hG.vertexLength_treeParent_add_one hvr
        have hlt : G.vertexLength r (hG.treeParent r v) < n := by omega
        exact (hpar v hvr).symm.trans (ih _ hlt _ rfl)
  intro u v; exact (hroot _ u rfl).trans (hroot _ v rfl).symm

private lemma leafSet_nonempty_of_nontrivial [Finite V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.IsTree) : G.leafSet.Nonempty := by
  have := Fintype.ofFinite V
  obtain ⟨r⟩ := (inferInstance : Nonempty V)
  obtain ⟨y, hy⟩ := exists_ne r
  obtain ⟨x, _, hmax⟩ := Finset.univ.exists_max_image (G.vertexLength r) ⟨r, Finset.mem_univ r⟩
  have hxr : x ≠ r := by
    intro h
    have hlt := hG.vertexLength_pos_of_ne hy
    have hrr := G.vertexLength_self r
    have hle := hmax y (Finset.mem_univ y)
    rw [h] at hle; omega
  refine ⟨x, ?_⟩
  rw [SimpleGraph.mem_leafSet_iff, SimpleGraph.isLeaf_iff]
  refine ⟨hG.treeParent r x, (hG.isChild_treeParent hxr).adj.symm, fun w hw ↦ ?_⟩
  rcases (hG.adj_iff_isChild_or_isChild (o := r)).mp hw with hxw | hwx
  · have hlen := hxw.vertexLength_eq
    have hle := hmax w (Finset.mem_univ w); omega
  · exact ((hG.treeParent_eq_iff hxr).mpr hwx).symm

/-- Low-rate limit (`t → 0⁺`): site-pattern probabilities converge to `M.π (g r)` on constant
patterns and `0` on non-constant patterns. -/
theorem tendsto_sitePatternProb_nhdsGT_zero [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) (g : V → α) :
    Tendsto (fun t : ℝ ↦ sitePatternProb M hG (fun u v ↦ t * b u v) r g) (𝓝[>] 0)
      (𝓝 (by classical exact if ∀ u v, g u = g v then M.π (g r) else 0)) := by
  classical
  have hcont : Continuous fun t : ℝ ↦ sitePatternProb M hG (fun u v ↦ t * b u v) r g := by
    simp_rw [sitePatternProb_apply]
    refine continuous_const.mul (continuous_finsetProd _ fun v _ ↦ ?_)
    exact (M.continuous_transitionProb _ _).comp (continuous_id.mul continuous_const)
  have h0 : sitePatternProb M hG (fun u v ↦ (0 : ℝ) * b u v) r g =
      if ∀ u v, g u = g v then M.π (g r) else 0 := by
    simp_rw [sitePatternProb_apply, zero_mul, M.transitionProb_zero]
    split_ifs with hconst
    · have hp : (∏ v ∈ Finset.univ.erase r,
          if g (hG.treeParent r v) = g v then (1 : ℝ) else 0) = 1 :=
        Finset.prod_eq_one fun v _ ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hconst _ _) h
      rw [hp, mul_one]
    · have hex : ∃ v ∈ Finset.univ.erase r, g (hG.treeParent r v) ≠ g v := by
        by_contra hnone; push Not at hnone
        exact hconst (tree_const_of_parent_eq hG r g fun v hv ↦
          hnone v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩))
      obtain ⟨v, hv, hne⟩ := hex
      rw [Finset.prod_eq_zero hv (ite_eq_right_iff.mpr fun h ↦ absurd h hne), mul_zero]
  simpa only [h0] using (hcont.continuousAt.tendsto (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds

/-- Low-rate limit (`t → 0⁺`) of full-tree entropy: `-E(U, t b) → H(π)`. -/
theorem tendsto_neg_treeExpectedLogLikelihood_nhdsGT_zero [Fintype α] [Fintype V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) :
    Tendsto (fun t : ℝ ↦ -treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r) (𝓝[>] 0)
      (𝓝 M.stationaryEntropy) := by
  classical
  have hlim : M.stationaryEntropy = ∑ g : V → α,
      Real.negMulLog (if ∀ u v, g u = g v then M.π (g r) else 0) := by
    have hinj : Function.Injective (fun a : α ↦ (fun _ : V ↦ a)) :=
      fun a₁ a₂ h ↦ congrFun h r
    have hsum_const : ∑ g ∈ Finset.univ.image (fun a : α ↦ (fun _ : V ↦ a)),
        Real.negMulLog (if ∀ u v, g u = g v then M.π (g r) else 0) = M.stationaryEntropy := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ hinj h), M.stationaryEntropy_def,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.negMulLog]
    rw [← Finset.sum_subset (Finset.subset_univ _) fun g _ hg ↦ ?_, hsum_const]
    have hnc : ¬ ∀ u v : V, g u = g v := by
      intro hc; apply hg
      exact Finset.mem_image.mpr ⟨g r, Finset.mem_univ _, funext fun v ↦ hc r v⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc, Real.negMulLog_zero]
  rw [hlim]
  have heq : (fun t : ℝ ↦ -treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r) =
      fun t : ℝ ↦ ∑ g : V → α,
        Real.negMulLog (sitePatternProb M hG (fun u v ↦ t * b u v) r g) := by
    ext t; rw [treeExpectedLogLikelihood_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [Real.negMulLog]
  rw [heq]
  exact tendsto_finsetSum Finset.univ fun g _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_sitePatternProb_nhdsGT_zero M hG b r g)

/-- Low-rate limit (`t → 0⁺`) of Felsenstein marginal entropy on a nontrivial tree:
`H(X)(t) → H(π)`. -/
theorem tendsto_felsensteinSiteEntropy_nhdsGT_zero [Fintype α] [Fintype V] [Nontrivial V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) :
    Tendsto (fun t : ℝ ↦ felsensteinSiteEntropy M hG (fun u v ↦ t * b u v) r) (𝓝[>] 0)
      (𝓝 M.stationaryEntropy) := by
  classical
  obtain ⟨v₀, hv₀⟩ := leafSet_nonempty_of_nontrivial hG
  have hleaf_lim : ∀ l₀ : G.leafSet → α,
      Tendsto (fun t : ℝ ↦ felsensteinSiteLikelihood M hG (fun u v ↦ t * b u v) r l₀) (𝓝[>] 0)
        (𝓝 (if ∀ u v : G.leafSet, l₀ u = l₀ v then M.π (l₀ ⟨v₀, hv₀⟩) else 0)) := by
    intro l₀
    have hsum : Tendsto (fun t : ℝ ↦ felsensteinSiteLikelihood M hG (fun u v ↦ t * b u v) r l₀)
        (𝓝[>] 0) (𝓝 (∑ g ∈ Finset.univ.filter (fun g : V → α ↦ leafRestrict G g = l₀),
          if ∀ u v : V, g u = g v then M.π (g r) else 0)) := by
      simp_rw [felsensteinSiteLikelihood_apply]
      exact tendsto_finsetSum _ fun g _ ↦ tendsto_sitePatternProb_nhdsGT_zero M hG b r g
    have hsum_eq : (∑ g ∈ Finset.univ.filter (fun g : V → α ↦ leafRestrict G g = l₀),
        if ∀ u v : V, g u = g v then M.π (g r) else 0) =
        if ∀ u v : G.leafSet, l₀ u = l₀ v then M.π (l₀ ⟨v₀, hv₀⟩) else 0 := by
      split_ifs with hconst
      · let g₀ : V → α := fun _ ↦ l₀ ⟨v₀, hv₀⟩
        have hg₀_mem : g₀ ∈ Finset.univ.filter (fun g : V → α ↦ leafRestrict G g = l₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun u ↦ by
            rw [leafRestrict_apply]; exact (hconst u ⟨v₀, hv₀⟩).symm⟩
        rw [← Finset.add_sum_erase _ _ hg₀_mem, Finset.sum_eq_zero, add_zero]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd (fun _ _ ↦ rfl) h
        · intro g hg
          obtain ⟨hgne, hg_mem⟩ := Finset.mem_erase.mp hg
          have hleaf_eq := (Finset.mem_filter.mp hg_mem).2
          have hnc : ¬ ∀ u v : V, g u = g v := by
            intro hc; apply hgne; ext v
            have hgv₀ : g v₀ = l₀ ⟨v₀, hv₀⟩ :=
              (leafRestrict_apply G g ⟨v₀, hv₀⟩).symm.trans (congrFun hleaf_eq ⟨v₀, hv₀⟩)
            exact (hc v v₀).trans hgv₀
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hnc
      · refine Finset.sum_eq_zero fun g hg ↦ ?_
        have hleaf_eq := (Finset.mem_filter.mp hg).2
        have hnc : ¬ ∀ u v : V, g u = g v := by
          intro hc; apply hconst; intro u v
          rw [← hleaf_eq, leafRestrict_apply, leafRestrict_apply]
          exact hc u.1 v.1
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hnc
    rw [hsum_eq] at hsum; exact hsum
  have hlim : M.stationaryEntropy = ∑ l₀ : G.leafSet → α,
      Real.negMulLog (if ∀ u v : G.leafSet, l₀ u = l₀ v then M.π (l₀ ⟨v₀, hv₀⟩) else 0) := by
    have hinj : Function.Injective (fun a : α ↦ (fun _ : G.leafSet ↦ a)) :=
      fun a₁ a₂ h ↦ congrFun h ⟨v₀, hv₀⟩
    have hsum_const : ∑ l₀ ∈ Finset.univ.image (fun a : α ↦ (fun _ : G.leafSet ↦ a)),
        Real.negMulLog (if ∀ u v : G.leafSet, l₀ u = l₀ v then M.π (l₀ ⟨v₀, hv₀⟩) else 0) =
        M.stationaryEntropy := by
      rw [Finset.sum_image (fun a₁ _ a₂ _ h ↦ hinj h), M.stationaryEntropy_def,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [Real.negMulLog]
    rw [← Finset.sum_subset (Finset.subset_univ _) fun l₀ _ hl₀ ↦ ?_, hsum_const]
    have hnc : ¬ ∀ u v : G.leafSet, l₀ u = l₀ v := by
      intro hc; apply hl₀
      exact Finset.mem_image.mpr ⟨l₀ ⟨v₀, hv₀⟩, Finset.mem_univ _, funext fun u ↦ hc ⟨v₀, hv₀⟩ u⟩
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnc, Real.negMulLog_zero]
  rw [hlim]; simp_rw [felsensteinSiteEntropy_def]
  exact tendsto_finsetSum Finset.univ fun l₀ _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp (hleaf_lim l₀)

/-- Low-rate limit (`t → 0⁺`) of internal conditional entropy `H(Y | X) → 0`. -/
theorem tendsto_internalCondEntropy_nhdsGT_zero [Fintype α] [Fintype V] [Nontrivial V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) {b : V → V → ℝ}
    (hb : ∀ u v, G.Adj u v → 0 ≤ b u v) (r : V) :
    Tendsto (fun t : ℝ ↦ internalCondEntropy M hG
        (fun u v huv ↦ mul_nonneg (le_max_right t 0) (hb u v huv)) r) (𝓝[>] 0) (𝓝 0) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      -treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r -
          felsensteinSiteEntropy M hG (fun u v ↦ t * b u v) r =
        internalCondEntropy M hG
          (fun u v huv ↦ mul_nonneg (le_max_right t 0) (hb u v huv)) r := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hb_eq : (fun u v ↦ max t 0 * b u v) = (fun u v ↦ t * b u v) := by simp [max_eq_left ht.le]
    have hdecomp := (treeExpectedLogLikelihood_eq_neg_felsensteinSiteEntropy_sub_internalCondEntropy
      M hG (fun u v huv ↦ mul_nonneg (le_max_right t 0) (hb u v huv)) r).1
    have h1 : -treeExpectedLogLikelihood M hG (fun u v ↦ max t 0 * b u v) r =
        -treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r := by rw [hb_eq]
    have h2 : felsensteinSiteEntropy M hG (fun u v ↦ max t 0 * b u v) r =
        felsensteinSiteEntropy M hG (fun u v ↦ t * b u v) r := by rw [hb_eq]
    linarith
  refine Tendsto.congr' hev ?_
  simpa only [sub_self] using (tendsto_neg_treeExpectedLogLikelihood_nhdsGT_zero M hG b r).sub
    (tendsto_felsensteinSiteEntropy_nhdsGT_zero M hG b r)

/-- Low-rate limit (`t → 0⁺`) of the entropy ratio `H(X) / H(X, Y) → 1`. -/
theorem tendsto_entropy_ratio_nhdsGT_zero [Fintype α] [Fintype V] [Nontrivial α] [Nontrivial V]
    (M : ReversibleSubstitutionCTMC α) {G : SimpleGraph V} (hG : G.IsTree) (b : V → V → ℝ)
    (r : V) :
    Tendsto (fun t : ℝ ↦ felsensteinSiteEntropy M hG (fun u v ↦ t * b u v) r /
        (-treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r)) (𝓝[>] 0) (𝓝 1) := by
  have hpos := (stationaryEntropy_pos M).ne'
  have hdiv := (tendsto_felsensteinSiteEntropy_nhdsGT_zero M hG b r).div
    (tendsto_neg_treeExpectedLogLikelihood_nhdsGT_zero M hG b r) hpos
  rw [div_self hpos] at hdiv
  exact hdiv

/-- High-rate limit (`t → ∞`) of full-tree site-pattern probabilities:
`p(g, U, t b) → ∏ v, π(g v)`. -/
theorem tendsto_sitePatternProb_atTop [Fintype α] [Fintype V]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_pos : ∀ u v, G.Adj u v → 0 < b u v) (r : V)
    (g : V → α) :
    Tendsto (fun t : ℝ ↦ sitePatternProb M hG (fun u v ↦ t * b u v) r g) atTop
      (𝓝 (∏ v : V, M.π (g v))) := by
  classical
  simp_rw [sitePatternProb_apply]
  rw [← Finset.mul_prod_erase Finset.univ (fun v ↦ M.π (g v)) (Finset.mem_univ r)]
  refine tendsto_const_nhds.mul (tendsto_finsetProd _ fun v hv ↦ ?_)
  have hadj := hG.adj_treeParent (Finset.ne_of_mem_erase hv)
  have hmul : Tendsto (fun t : ℝ ↦ t * b (hG.treeParent r v) v) atTop atTop :=
    tendsto_id.atTop_mul_const (hb_pos _ _ hadj)
  exact (tendsto_transitionProb_atTop hM (g (hG.treeParent r v)) (g v)).comp hmul

/-- High-rate limit (`t → ∞`) of Felsenstein's single-site marginal likelihood:
`λ_F(l₀, U, t b) → ∏ v : G.leafSet, π(l₀ v)`. -/
theorem tendsto_felsensteinSiteLikelihood_atTop [Fintype α] [Fintype V]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {G : SimpleGraph V}
    [Fintype G.leafSet] (hG : G.IsTree) {b : V → V → ℝ} (hb_pos : ∀ u v, G.Adj u v → 0 < b u v)
    (r : V) (l₀ : G.leafSet → α) :
    Tendsto (fun t : ℝ ↦ felsensteinSiteLikelihood M hG (fun u v ↦ t * b u v) r l₀) atTop
      (𝓝 (∏ v : G.leafSet, M.π (l₀ v))) := by
  classical
  have hsum : Tendsto
      (fun t : ℝ ↦ felsensteinSiteLikelihood M hG (fun u v ↦ t * b u v) r l₀) atTop
      (𝓝 (∑ g ∈ Finset.univ.filter (fun g : V → α ↦ leafRestrict G g = l₀),
        ∏ v : V, M.π (g v))) := by
    simp_rw [felsensteinSiteLikelihood_apply]
    exact tendsto_finsetSum _ fun g _ ↦ tendsto_sitePatternProb_atTop hM hG hb_pos r g
  have hbij : ∑ g ∈ Finset.univ.filter (fun g : V → α ↦ leafRestrict G g = l₀),
      ∏ v : V, M.π (g v) =
      ∑ y : {v : V // v ∉ G.leafSet} → α,
        (∏ v : G.leafSet, M.π (l₀ v)) * ∏ v : {v : V // v ∉ G.leafSet}, M.π (y v) := by
    refine Finset.sum_bij (fun g _ ↦ internalRestrict G g) (fun _ _ ↦ Finset.mem_univ _)
      ?_ ?_ ?_
    · intro g₁ hg₁ g₂ hg₂ heq; ext v
      by_cases hv : v ∈ G.leafSet
      · have h1 : g₁ v = l₀ ⟨v, hv⟩ := by
          rw [← leafRestrict_apply G g₁ ⟨v, hv⟩]
          exact congrFun (Finset.mem_filter.mp hg₁).2 ⟨v, hv⟩
        have h2 : g₂ v = l₀ ⟨v, hv⟩ := by
          rw [← leafRestrict_apply G g₂ ⟨v, hv⟩]
          exact congrFun (Finset.mem_filter.mp hg₂).2 ⟨v, hv⟩
        exact h1.trans h2.symm
      · exact congrFun heq ⟨v, hv⟩
    · intro y _
      refine ⟨(leafInternalEquiv G α).symm (l₀, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        funext fun v ↦ by simp only [leafRestrict_apply, leafInternalEquiv, Equiv.coe_fn_symm_mk,
          v.2, ↓reduceDIte]⟩, funext fun v ↦ by
        simp only [internalRestrict_apply, leafInternalEquiv, Equiv.coe_fn_symm_mk,
          v.2, ↓reduceDIte]⟩
    · intro g hg
      have heq_l := (Finset.mem_filter.mp hg).2
      have hsplit : (∏ v : V, M.π (g v)) =
          (∏ v : G.leafSet, M.π (g v.1)) * ∏ v : {v : V // v ∉ G.leafSet}, M.π (g v.1) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ G.leafSet) fun v ↦ M.π (g v)]
        congr 1
        · exact Finset.prod_subtype (p := (· ∈ G.leafSet))
            (Finset.univ.filter (· ∈ G.leafSet)) (by intro v; simp) fun v ↦ M.π (g v)
        · exact Finset.prod_subtype (p := (· ∉ G.leafSet))
            (Finset.univ.filter (· ∉ G.leafSet)) (by intro v; simp) fun v ↦ M.π (g v)
      rw [hsplit]; congr 1
      exact Finset.prod_congr rfl fun v _ ↦ by rw [← leafRestrict_apply G g v, heq_l]
  rw [hbij, ← Finset.mul_sum, ← Fintype.prod_sum,
    show (∏ _ : {v : V // v ∉ G.leafSet}, ∑ a : α, M.π a) = 1 from
      Finset.prod_eq_one fun _ _ ↦ M.sum_stationary, mul_one] at hsum
  exact hsum

private lemma sum_negMulLog_prod_stationary [Fintype α] {ι : Type*} [Fintype ι] [Fintype (ι → α)]
    (M : ReversibleSubstitutionCTMC α) :
    ∑ f : ι → α, Real.negMulLog (∏ i : ι, M.π (f i)) =
      (Fintype.card ι : ℝ) * M.stationaryEntropy := by
  classical
  have hterm : ∀ f : ι → α, Real.negMulLog (∏ i : ι, M.π (f i)) =
      ∑ i : ι, -(∏ j : ι, M.π (f j)) * Real.log (M.π (f i)) := fun f ↦ by
    rw [Real.negMulLog, Real.log_prod fun i _ ↦ (M.stationary_pos _).ne', neg_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hslice : ∀ i : ι, (∑ f : ι → α, -(∏ j : ι, M.π (f j)) * Real.log (M.π (f i))) =
      M.stationaryEntropy := fun i ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun f : ι → α ↦ f i) (fun _ _ ↦ Finset.mem_univ _), M.stationaryEntropy_def,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hbij : ∑ f ∈ Finset.univ.filter (fun f : ι → α ↦ f i = a),
        -(∏ j : ι, M.π (f j)) * Real.log (M.π (f i)) =
        -(M.π a * Real.log (M.π a)) *
          ∑ g : {j : ι // j ≠ i} → α, ∏ j : {j : ι // j ≠ i}, M.π (g j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun f _ j ↦ f j.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
      · intro f₁ hf₁ f₂ hf₂ heq; ext j
        by_cases hj : j = i
        · subst hj; exact (Finset.mem_filter.mp hf₁).2.trans (Finset.mem_filter.mp hf₂).2.symm
        · exact congrFun heq ⟨j, hj⟩
      · intro g _
        refine ⟨fun j ↦ if hj : j = i then a else g ⟨j, hj⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, funext fun j ↦ by simp [j.2]⟩
      · intro f hf
        have hfi : f i = a := (Finset.mem_filter.mp hf).2
        have hprod : (∏ j : ι, M.π (f j)) =
            M.π a * ∏ j : {j : ι // j ≠ i}, M.π (f j.1) := by
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ M.π (f j)) (Finset.mem_univ i), hfi]
          congr 1
          exact Finset.prod_subtype (p := (· ≠ i)) (Finset.univ.erase i)
            (fun j ↦ Finset.mem_erase.trans (and_iff_left (Finset.mem_univ j)))
            fun j ↦ M.π (f j)
        rw [hfi, hprod]; ring
    rw [hbij, ← Fintype.prod_sum,
      show (∏ _ : {j : ι // j ≠ i}, ∑ c : α, M.π c) = 1 from
        Finset.prod_eq_one fun _ _ ↦ M.sum_stationary, mul_one]
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- High-rate limit (`t → ∞`) of full-tree entropy: `-E(U, t b) → |V| * H(π)`. -/
theorem tendsto_neg_treeExpectedLogLikelihood_atTop [Fintype α] [Fintype V]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_pos : ∀ u v, G.Adj u v → 0 < b u v) (r : V) :
    Tendsto (fun t : ℝ ↦ -treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r) atTop
      (𝓝 ((Fintype.card V : ℝ) * M.stationaryEntropy)) := by
  classical
  have heq : (fun t : ℝ ↦ -treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r) =
      fun t : ℝ ↦ ∑ g : V → α,
        Real.negMulLog (sitePatternProb M hG (fun u v ↦ t * b u v) r g) := by
    ext t; rw [treeExpectedLogLikelihood_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun g _ ↦ by simp [Real.negMulLog]
  rw [heq, ← sum_negMulLog_prod_stationary (ι := V) M]
  exact tendsto_finsetSum Finset.univ fun g _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_sitePatternProb_atTop hM hG hb_pos r g)

/-- High-rate limit (`t → ∞`) of Felsenstein marginal entropy: `H(X)(t) → |L| * H(π)`. -/
theorem tendsto_felsensteinSiteEntropy_atTop [Fintype α] [Fintype V]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_pos : ∀ u v, G.Adj u v → 0 < b u v) (r : V) :
    Tendsto (fun t : ℝ ↦ felsensteinSiteEntropy M hG (fun u v ↦ t * b u v) r) atTop
      (𝓝 ((G.leafFinset.card : ℝ) * M.stationaryEntropy)) := by
  classical
  have : Fintype G.leafSet := Fintype.ofFinite _
  have hcard : Fintype.card G.leafSet = G.leafFinset.card := by
    rw [← Fintype.card_coe G.leafFinset]
    exact Fintype.card_congr
      (Equiv.subtypeEquivRight fun x ↦ Set.ext_iff.mp G.coe_leafFinset.symm x)
  rw [← hcard, ← sum_negMulLog_prod_stationary (ι := G.leafSet) M]
  simp_rw [felsensteinSiteEntropy_def]
  exact tendsto_finsetSum Finset.univ fun l₀ _ ↦
    Real.continuous_negMulLog.continuousAt.tendsto.comp
      (tendsto_felsensteinSiteLikelihood_atTop hM hG hb_pos r l₀)

/-- High-rate limit (`t → ∞`) of the entropy ratio: `H(X)(t) / H(X, Y)(t) → |L| / |V|`. -/
theorem tendsto_entropy_ratio_atTop [Fintype α] [Fintype V] [Nontrivial α] [Nontrivial V]
    {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates) {G : SimpleGraph V}
    (hG : G.IsTree) {b : V → V → ℝ} (hb_pos : ∀ u v, G.Adj u v → 0 < b u v) (r : V) :
    Tendsto (fun t : ℝ ↦ felsensteinSiteEntropy M hG (fun u v ↦ t * b u v) r /
        (-treeExpectedLogLikelihood M hG (fun u v ↦ t * b u v) r)) atTop
      (𝓝 ((G.leafFinset.card : ℝ) / (Fintype.card V : ℝ))) := by
  have hden_ne : (Fintype.card V : ℝ) * M.stationaryEntropy ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (stationaryEntropy_pos M).ne'
  have hlim := (tendsto_felsensteinSiteEntropy_atTop hM hG hb_pos r).div
    (tendsto_neg_treeExpectedLogLikelihood_atTop hM hG hb_pos r) hden_ne
  rwa [mul_div_mul_right _ _ (stationaryEntropy_pos M).ne'] at hlim

/-- On an unrooted binary tree, `|L| / |V| = |L| / (2 |L| - 2)` and lies in `(1 / 2, 1]`. -/
theorem card_leafFinset_div_card_verts_mem_Ioc [Fintype V] {G : SimpleGraph V}
    (hG : G.IsUnrootedBinaryTree) :
    (G.leafFinset.card : ℝ) / (Fintype.card V : ℝ) =
        (G.leafFinset.card : ℝ) / (2 * (G.leafFinset.card : ℝ) - 2) ∧
      (G.leafFinset.card : ℝ) / (Fintype.card V : ℝ) ∈ Set.Ioc (1 / 2 : ℝ) 1 := by
  have hrel : (Fintype.card V : ℝ) = 2 * (G.leafFinset.card : ℝ) - 2 := by
    have hnat := hG.card_verts_add_two_eq_two_mul_card_leafFinset
    have hcast : (Fintype.card V : ℝ) + 2 = 2 * (G.leafFinset.card : ℝ) := by exact_mod_cast hnat
    linarith
  have hleaf2 : (2 : ℝ) ≤ G.leafFinset.card := by exact_mod_cast hG.two_le_card_leafFinset
  have hVpos : (0 : ℝ) < Fintype.card V := by linarith
  rw [hrel]
  refine ⟨rfl, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]; linarith
  · rw [div_le_one (by linarith)]; linarith

/-- As the number of leaves `n → ∞`, `n / (2 n - 2) → 1 / 2`. -/
theorem tendsto_binaryTree_leaf_div_verts_atTop :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / (2 * (n : ℝ) - 2)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      1 / (2 - 2 / (n : ℝ)) = (n : ℝ) / (2 * (n : ℝ) - 2) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
  refine Tendsto.congr' heq ?_
  have h0 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (2 : ℝ) - (2 : ℝ) / (n : ℝ)) atTop (𝓝 (2 - 0)) :=
    tendsto_const_nhds.sub h0
  rw [sub_zero] at hsub
  exact tendsto_const_nhds.div hsub (by norm_num)

end ChainRuleAndAsymptotics

/-! ### 2. `lem:k2` variational algebra, exponential threshold fix, and Erratum 4 -/

section LemmaK2AndErratum4

/-- Cross-entropy / Gibbs identity: for distributions `p, q` with `supp(p) ⊆ supp(q)`,
`∑ p log q = ∑ p log p - D_KL(p ‖ q)`. -/
theorem sum_mul_log_eq_sub_discreteKLDiv {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    ∑ i : ι, p i * Real.log (q i) =
      (∑ i : ι, p i * Real.log (p i)) - InformationTheory.discreteKLDiv p q := by
  rw [InformationTheory.discreteKLDiv_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hpi : p i = 0
  · simp [hpi]
  · have hqi : q i ≠ 0 := mt (hsupp i) hpi
    rw [Real.log_div hpi hqi]; ring

/-- Gibbs inequality for cross-entropy on the probability simplex:
`∑ p log q ≤ ∑ p log p` (equivalently `-∑ p log p ≤ -∑ p log q`). -/
theorem sum_mul_log_le_self {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp₀ : ∀ i, 0 ≤ p i) (hq₀ : ∀ i, 0 ≤ q i) (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1)
    (hsupp : ∀ i, q i = 0 → p i = 0) :
    ∑ i : ι, p i * Real.log (q i) ≤ ∑ i : ι, p i * Real.log (p i) := by
  rw [sum_mul_log_eq_sub_discreteKLDiv hsupp]
  linarith [InformationTheory.discreteKLDiv_nonneg hp₀ hq₀ hp₁ hq₁ hsupp]

/-- Derivative of the `lem:k2` Lagrangian summand `(p_i - lam x) log x - mu x` at `q_i > 0`. -/
theorem hasDerivAt_k2Lagrangian (pi qi lam mu : ℝ) (hqi : 0 < qi) :
    HasDerivAt (fun x : ℝ ↦ (pi - lam * x) * Real.log x - mu * x)
      (pi / qi - lam * (1 + Real.log qi) - mu) qi := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ pi - lam * x) (0 - lam * 1) qi :=
    (hasDerivAt_const qi pi).sub ((hasDerivAt_id qi).const_mul lam)
  have hd2 : HasDerivAt Real.log qi⁻¹ qi := Real.hasDerivAt_log hqi.ne'
  have hd3 : HasDerivAt (fun x : ℝ ↦ mu * x) (mu * 1) qi := (hasDerivAt_id qi).const_mul mu
  refine ((hd1.mul hd2).sub hd3).congr_deriv ?_
  field_simp [hqi.ne']; ring

/-- Elimination of `mu` from the `lem:k2` stationary-point equation (`Appendix.tex:307-327`). -/
theorem k2_lagrange_multiplier_eq {ι : Type*} [Fintype ι] {p q : ι → ℝ} {lam mu : ℝ}
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1)
    (hstat : ∀ i, p i = q i * (lam * (1 + Real.log (q i)) + mu)) :
    let C := ∑ i : ι, q i * Real.log (q i)
    mu = 1 - (C + 1) * lam ∧ ∀ i, p i = q i * (lam * Real.log (q i) + (1 - C * lam)) := by
  intro C
  have hsum : (1 : ℝ) = lam * 1 + lam * C + mu * 1 := by
    calc (1 : ℝ) = ∑ i : ι, p i := hp₁.symm
      _ = ∑ i : ι, (lam * q i + lam * (q i * Real.log (q i)) + mu * q i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hstat i]; ring
      _ = lam * (∑ i, q i) + lam * C + mu * (∑ i, q i) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, C]
      _ = lam * 1 + lam * C + mu * 1 := by rw [hq₁]
  have hmu : mu = 1 - (C + 1) * lam := by linarith
  refine ⟨hmu, fun i ↦ ?_⟩
  rw [hstat i, hmu]; ring

/-- Exact chi-square identity at the `lem:k2` stationary point (`Appendix.tex:350` repaired). -/
theorem k2_stationary_chiSq_ratio {ι : Type*} [Fintype ι] {p q : ι → ℝ} {lam C : ℝ}
    (hp₁ : ∑ i, p i = 1) (hq₁ : ∑ i, q i = 1)
    (hstat : ∀ i, p i = q i * (lam * Real.log (q i) + (1 - C * lam))) :
    ∑ i : ι, p i ^ 2 / q i = lam * (∑ i : ι, p i * Real.log (q i)) + (1 - C * lam) ∧
      ∑ i : ι, (p i - q i) ^ 2 / q i = (∑ i : ι, p i ^ 2 / q i) - 1 ∧
      (lam ≠ 0 → C ≠ 0 →
        (∑ i : ι, p i * Real.log (q i)) / C =
          1 + (∑ i : ι, (p i - q i) ^ 2 / q i) / (lam * C)) := by
  have hsq : ∑ i : ι, p i ^ 2 / q i =
      lam * (∑ i : ι, p i * Real.log (q i)) + (1 - C * lam) := by
    have hterm : ∀ i : ι, p i ^ 2 / q i =
        lam * (p i * Real.log (q i)) + (1 - C * lam) * p i := fun i ↦ by
      by_cases hqi : q i = 0
      · have hpi : p i = 0 := by rw [hstat i, hqi, zero_mul]
        simp [hqi, hpi]
      · calc p i ^ 2 / q i = p i * (p i / q i) := by ring
          _ = p i * (lam * Real.log (q i) + (1 - C * lam)) := by
              rw [hstat i]; field_simp [hqi]
          _ = lam * (p i * Real.log (q i)) + (1 - C * lam) * p i := by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp₁, mul_one]
  have hchi : ∑ i : ι, (p i - q i) ^ 2 / q i = (∑ i : ι, p i ^ 2 / q i) - 1 := by
    have hterm : ∀ i : ι, (p i - q i) ^ 2 / q i = p i ^ 2 / q i - 2 * p i + q i := fun i ↦ by
      by_cases hqi : q i = 0
      · have hpi : p i = 0 := by rw [hstat i, hqi, zero_mul]
        simp [hqi, hpi]
      · field_simp [hqi]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hp₁, hq₁]
    ring
  refine ⟨hsq, hchi, fun hlam hC ↦ ?_⟩
  field_simp [hlam, hC]; linarith

/-- Repaired exponential-threshold relation for `lem:k2` (`Appendix.tex:345` fixes `γ * φ` to
`γ / φ`). -/
theorem k2_exp_threshold_iff {ι : Type*} [Fintype ι] [Nonempty ι] {C phi gamma lam : ℝ}
    (hC_eq : C = phi * Real.log (1 / (Fintype.card ι : ℝ))) (hC : C ≠ 0) (hphi : phi ≠ 0)
    (hfrac : 1 - gamma / phi ≠ 0) :
    Real.exp (C - 1 / lam) = (1 / (Fintype.card ι : ℝ)) ^ gamma ↔
      lam = 1 / (C * (1 - gamma / phi)) := by
  have hpos : (0 : ℝ) < 1 / (Fintype.card ι : ℝ) :=
    one_div_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  rw [Real.rpow_def_of_pos hpos, Real.exp_eq_exp]
  have hlog : Real.log (1 / (Fintype.card ι : ℝ)) = C / phi := by
    rw [hC_eq]; field_simp [hphi]
  rw [hlog]
  constructor
  · intro h
    by_cases hlam : lam = 0
    · simp only [hlam, div_zero, sub_zero] at h
      have h0 : C * (1 - gamma / phi) = 0 := by
        rw [show C * (1 - gamma / phi) = C - (C / phi) * gamma by field_simp [hphi]]
        exact sub_eq_zero.mpr h
      exact absurd h0 (mul_ne_zero hC hfrac)
    · have hinv : 1 / lam = C * (1 - gamma / phi) := by
        rw [show 1 / lam = C - (C / phi) * gamma by linarith]; field_simp [hphi]
      have h1 : 1 = lam * (C * (1 - gamma / phi)) := by rw [← hinv]; field_simp [hlam]
      exact eq_div_of_mul_eq (mul_ne_zero hC hfrac) h1.symm
  · intro h
    have hlam : lam ≠ 0 := by rw [h]; exact one_div_ne_zero (mul_ne_zero hC hfrac)
    have hinv : 1 / lam = C * (1 - gamma / phi) := by rw [h, one_div_one_div]
    rw [hinv]; field_simp [hphi]; ring

private lemma jukesCantor4_pi (a : Fin 4) :
    (jukesCantorModel (Fin 4) 1 zero_le_one).π a = 1 / 4 := by
  rw [jukesCantorModel_π]; norm_num

private lemma jukesCantor4_P_diag (t : ℝ) (a : Fin 4) :
    (jukesCantorModel (Fin 4) 1 zero_le_one).transitionProb t a a =
      (1 + 3 * Real.exp (-4 * t)) / 4 := by
  rw [jukesCantorModel_transitionProb_diag]; norm_num

private lemma jukesCantor4_P_ne (t : ℝ) {a b : Fin 4} (hab : a ≠ b) :
    (jukesCantorModel (Fin 4) 1 zero_le_one).transitionProb t a b =
      (1 - Real.exp (-4 * t)) / 4 := by
  rw [jukesCantorModel_transitionProb_of_ne (Fin 4) 1 zero_le_one t hab]; norm_num

private lemma jukesCantor4_stationaryEntropy :
    (jukesCantorModel (Fin 4) 1 zero_le_one).stationaryEntropy = Real.log 4 := by
  rw [ReversibleSubstitutionCTMC.stationaryEntropy_def]
  simp only [jukesCantor4_pi, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, one_div,
    Real.log_inv]
  ring

private lemma card_edgeFinset_doubleStar_two_two :
    (SimpleGraph.doubleStar 2 2).edgeFinset.card = 5 := by
  have hT := SimpleGraph.isUnrootedBinaryTree_doubleStar_two_two
  have h1 := hT.card_edgeFinset_add_three_eq_two_mul_card_leafFinset
  rw [SimpleGraph.card_leafFinset_doubleStar_two_two] at h1
  omega

private lemma tree_crossEntropy_const_branches {α V : Type*} [Fintype α] [Fintype V]
    [DecidableEq V] {M : ReversibleSubstitutionCTMC α} (hM : M.HasPositiveRates)
    {G : SimpleGraph V} (hG : G.IsTree) (r : V) {t₁ t₂ : ℝ} (ht₂ : 0 < t₂) :
    -∑ g : V → α, sitePatternProb M hG (fun _ _ ↦ t₁) r g *
        Real.log (sitePatternProb M hG (fun _ _ ↦ t₂) r g) =
      M.stationaryEntropy + ((Fintype.card V : ℝ) - 1) *
        (-∑ a : α, ∑ c : α, M.π a * M.transitionProb t₁ a c *
          Real.log (M.transitionProb t₂ a c)) := by
  classical
  have hlog : ∀ g : V → α, Real.log (sitePatternProb M hG (fun _ _ ↦ t₂) r g) =
      Real.log (M.π (g r)) + ∑ v ∈ Finset.univ.erase r,
        Real.log (M.transitionProb t₂ (g (hG.treeParent r v)) (g v)) := fun g ↦ by
    have hprod_pos : 0 < ∏ v ∈ Finset.univ.erase r,
        M.transitionProb t₂ (g (hG.treeParent r v)) (g v) :=
      Finset.prod_pos fun v _ ↦ hM.transitionProb_pos ht₂ _ _
    rw [sitePatternProb_apply, Real.log_mul (M.stationary_pos (g r)).ne' hprod_pos.ne',
      Real.log_prod fun v hv h0 ↦ hprod_pos.ne' (Finset.prod_eq_zero hv h0)]
  simp_rw [hlog, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have hroot : (∑ g : V → α, sitePatternProb M hG (fun _ _ ↦ t₁) r g * Real.log (M.π (g r))) =
      -M.stationaryEntropy := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun g : V → α ↦ g r) (fun _ _ ↦ Finset.mem_univ _), M.stationaryEntropy_def, neg_neg]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_congr rfl fun g hg ↦ by rw [(Finset.mem_filter.mp hg).2], ← Finset.sum_mul]
    congr 1
    convert sum_sitePatternProb_filter_vertex M hG (b := fun _ _ ↦ t₁) (fun _ _ _ ↦ rfl) r r a
  have hedges : (∑ g : V → α, ∑ v ∈ Finset.univ.erase r,
      sitePatternProb M hG (fun _ _ ↦ t₁) r g *
        Real.log (M.transitionProb t₂ (g (hG.treeParent r v)) (g v))) =
      -((Fintype.card V : ℝ) - 1) * (-∑ a : α, ∑ c : α,
        M.π a * M.transitionProb t₁ a c * Real.log (M.transitionProb t₂ a c)) := by
    rw [Finset.sum_comm]
    have hterm : ∀ v ∈ Finset.univ.erase r, (∑ g : V → α,
        sitePatternProb M hG (fun _ _ ↦ t₁) r g *
          Real.log (M.transitionProb t₂ (g (hG.treeParent r v)) (g v))) =
        ∑ a : α, ∑ c : α, M.π a * M.transitionProb t₁ a c *
          Real.log (M.transitionProb t₂ a c) := fun v hv ↦ by
      let u := hG.treeParent r v
      have hdist : treeEvolutionaryDist hG (fun _ _ ↦ t₁) u v = t₁ := by
        rw [treeEvolutionaryDist_apply, ← hG.uniquePath_eq_of_isPath
          (Walk.IsPath.of_adj (hG.adj_treeParent (Finset.ne_of_mem_erase hv)))]; simp
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset α) ×ˢ Finset.univ) (g := fun g : V → α ↦ (g u, g v))
        (fun _ _ ↦ by simp), Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_congr rfl fun g hg ↦ by
          obtain ⟨hgu, hgv⟩ := Prod.mk.inj (Finset.mem_filter.mp hg).2; rw [hgu, hgv],
        ← Finset.sum_mul, show Finset.univ.filter (fun g : V → α ↦ (g u, g v) = (a, c)) =
          Finset.univ.filter (fun g : V → α ↦ g u = a ∧ g v = c) by ext g; simp [Prod.ext_iff]]
      congr 1
      convert (sum_sitePatternProb_filter_pair M hG (b := fun _ _ ↦ t₁)
        (fun _ _ _ ↦ rfl) r u v a c).trans (by rw [hdist])
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, nsmul_eq_mul]
    have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    rw [Nat.cast_sub hcard, Nat.cast_one]; ring
  rw [hroot, hedges]; ring

/-- **Erratum 4 Counterexamples (`lem:k2`, `Appendix.tex:345, 354, 360`)**:
1. On `Fin 4` with `φ = 1/2`, `γ = 1/4`, `C = (1/2) * log (1/4)`, the unique threshold multiplier
   is `2 / C ≠ 1 / (C * (1 - γ * φ))`.
2. On `q = ![1/2, 1/4, 1/8, 1/8]` with `lam = -(1/10)`, the exact stationary-point distribution
   `p` is strictly positive, sums to `1`, satisfies `(∑ p log q) / C = 1 + χ² / (lam * C) > 1`,
   violates `∑ p log q = C + 1 / lam` (`Appendix.tex:354`), and makes `C * (2 - γ * φ) < 0` for
   all `φ, γ ∈ (0, 1)` (`Appendix.tex:360`).
3. On `doubleStar 2 2` with `jukesCantorModel (Fin 4) 1` and mismatched branch lengths
   `b_true = 1` vs `b_alt = 1 / 100`, `(-∑ p log q) / H(q) > 2`. -/
theorem lem_k2_erratum4_counterexamples :
    (let phi : ℝ := 1 / 2
     let gamma : ℝ := 1 / 4
     let C : ℝ := phi * Real.log (1 / (Fintype.card (Fin 4) : ℝ))
     (∀ lam : ℝ, Real.exp (C - 1 / lam) = (1 / (Fintype.card (Fin 4) : ℝ)) ^ gamma ↔
       lam = 2 / C) ∧
     (2 / C ≠ 1 / (C * (1 - gamma * phi)))) ∧
    (let q : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
     let C : ℝ := ∑ i : Fin 4, q i * Real.log (q i)
     let lam : ℝ := -(1 / 10)
     let p : Fin 4 → ℝ := fun i ↦ q i * (lam * Real.log (q i) + (1 - C * lam))
     (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
     (∑ i, p i * Real.log (q i)) / C = 1 + (∑ i, (p i - q i) ^ 2 / q i) / (lam * C) ∧
     1 < (∑ i, p i * Real.log (q i)) / C ∧
     (∑ i, p i * Real.log (q i)) ≠ C + 1 / lam ∧
     (∀ phi ∈ Set.Ioo (0 : ℝ) 1, ∀ gamma ∈ Set.Ioo (0 : ℝ) 1, C * (2 - gamma * phi) < 0)) ∧
    (let hG := SimpleGraph.isUnrootedBinaryTree_doubleStar_two_two
     let M := jukesCantorModel (Fin 4) 1 zero_le_one
     let r : Option (Fin 2) ⊕ Option (Fin 2) := Sum.inl none
     let p := sitePatternProb M hG.isTree (fun _ _ ↦ (1 : ℝ)) r
     let q := sitePatternProb M hG.isTree (fun _ _ ↦ (1 / 100 : ℝ)) r
     2 < (-∑ g, p g * Real.log (q g)) / (-treeExpectedLogLikelihood M hG.isTree
       (fun _ _ ↦ (1 / 100 : ℝ)) r)) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only
    have hlog4 : Real.log (1 / (Fintype.card (Fin 4) : ℝ)) < 0 := by
      rw [Fintype.card_fin]; exact Real.log_neg (by norm_num) (by norm_num)
    have hC_ne : (1 / 2 : ℝ) * Real.log (1 / (Fintype.card (Fin 4) : ℝ)) ≠ 0 :=
      mul_ne_zero (by norm_num) hlog4.ne
    have heq_two : 1 / ((1 / 2 : ℝ) * Real.log (1 / (Fintype.card (Fin 4) : ℝ)) *
        (1 - (1 / 4 : ℝ) / (1 / 2))) =
        2 / ((1 / 2 : ℝ) * Real.log (1 / (Fintype.card (Fin 4) : ℝ))) := by
      field_simp [hC_ne]; ring
    refine ⟨fun lam ↦ ?_, fun h ↦ ?_⟩
    · rw [k2_exp_threshold_iff rfl hC_ne (by norm_num) (by norm_num), heq_two]
    · rw [div_eq_div_iff hC_ne (mul_ne_zero hC_ne (by norm_num))] at h
      have h0 : (2 * (1 - (1 / 4 : ℝ) * (1 / 2)) - 1) *
          ((1 / 2 : ℝ) * Real.log (1 / (Fintype.card (Fin 4) : ℝ))) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with hbad | hbad
      · norm_num at hbad
      · exact hC_ne hbad
  · dsimp only
    set q : Fin 4 → ℝ := ![1 / 2, 1 / 4, 1 / 8, 1 / 8]
    set C : ℝ := ∑ i : Fin 4, q i * Real.log (q i)
    set lam : ℝ := -(1 / 10)
    set p : Fin 4 → ℝ := fun i ↦ q i * (lam * Real.log (q i) + (1 - C * lam))
    have hq_pos : ∀ i, 0 < q i := fun i ↦ by fin_cases i <;> norm_num [q]
    have hq_sum : ∑ i, q i = 1 := by
      rw [Fin.sum_univ_four]; norm_num [q]
    have hlog_vals : Real.log (q 0) = -Real.log 2 ∧ Real.log (q 1) = -2 * Real.log 2 ∧
        Real.log (q 2) = -3 * Real.log 2 ∧ Real.log (q 3) = -3 * Real.log 2 := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [q, Real.log_inv]
      · simp [q, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      · simp [q, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      · simp [q, Real.log_inv, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    have hC_eq : C = -(7 / 4 : ℝ) * Real.log 2 := by
      rw [show C = q 0 * Real.log (q 0) + q 1 * Real.log (q 1) + q 2 * Real.log (q 2) +
          q 3 * Real.log (q 3) from Fin.sum_univ_four _]
      rw [hlog_vals.1, hlog_vals.2.1, hlog_vals.2.2.1, hlog_vals.2.2.2]
      norm_num [q]; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact Real.exp_one_gt_two
    have hC_neg : C < 0 := by rw [hC_eq]; nlinarith
    have hp_pos : ∀ i, 0 < p i := fun i ↦ by
      have hfac : 0 < lam * Real.log (q i) + (1 - C * lam) := by
        have hqi_log_nonpos : Real.log (q i) ≤ 0 :=
          Real.log_nonpos (hq_pos i).le (by fin_cases i <;> norm_num [q])
        have h1 : 0 ≤ lam * Real.log (q i) :=
          mul_nonneg_of_nonpos_of_nonpos (by norm_num [lam]) hqi_log_nonpos
        have h2 : 0 < 1 - C * lam := by rw [hC_eq]; dsimp only [lam]; nlinarith
        linarith
      exact mul_pos (hq_pos i) hfac
    have hp_sum : ∑ i, p i = 1 := by
      have hterm : ∀ i : Fin 4, p i = lam * (q i * Real.log (q i)) + (1 - C * lam) * q i :=
        fun i ↦ by dsimp only [p]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum]
      change lam * C + (1 - C * lam) * 1 = 1; ring
    have hstat_rat := k2_stationary_chiSq_ratio hp_sum hq_sum fun _ ↦ rfl
    have hchi_pos : 0 < ∑ i, (p i - q i) ^ 2 / q i := by
      have hp0_ne : p 0 ≠ q 0 := by
        dsimp only [p]; rw [hlog_vals.1, hC_eq]; dsimp only [lam]
        have hq0 : q 0 = 1 / 2 := by norm_num [q]
        rw [hq0]; intro heq; nlinarith
      refine Finset.sum_pos' (fun i _ ↦ div_nonneg (sq_nonneg _) (hq_pos i).le)
        ⟨0, Finset.mem_univ 0, div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hp0_ne)) (hq_pos 0)⟩
    have hlamC_pos : 0 < lam * C := mul_pos_of_neg_of_neg (by norm_num [lam]) hC_neg
    have hgt1 : 1 < (∑ i, p i * Real.log (q i)) / C := by
      rw [hstat_rat.2.2 (by norm_num [lam]) hC_neg.ne]
      linarith [div_pos hchi_pos hlamC_pos]
    have hne_drop : (∑ i, p i * Real.log (q i)) ≠ C + 1 / lam := by
      have hge : -3 ≤ ∑ i, p i * Real.log (q i) := by
        have hmin : ∀ i : Fin 4, -3 ≤ Real.log (q i) := by
          intro i
          fin_cases i
          · change -3 ≤ Real.log (q 0); rw [hlog_vals.1]; linarith
          · change -3 ≤ Real.log (q 1); rw [hlog_vals.2.1]; linarith
          · change -3 ≤ Real.log (q 2); rw [hlog_vals.2.2.1]; linarith
          · change -3 ≤ Real.log (q 3); rw [hlog_vals.2.2.2]; linarith
        calc (-3 : ℝ) = ∑ i, p i * (-3 : ℝ) := by rw [← Finset.sum_mul, hp_sum, one_mul]
          _ ≤ ∑ i, p i * Real.log (q i) := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (hmin i) (hp_pos i).le
      have hlt : C + 1 / lam < -3 := by dsimp only [lam]; linarith [hC_neg]
      linarith
    refine ⟨hp_pos, hp_sum, hstat_rat.2.2 (by norm_num [lam]) hC_neg.ne, hgt1, hne_drop,
      fun phi hphi gamma hgamma ↦ ?_⟩
    have hpos_fac : 0 < 2 - gamma * phi := by nlinarith [hphi.1, hphi.2, hgamma.1, hgamma.2]
    exact mul_neg_of_neg_of_pos hC_neg hpos_fac
  · dsimp only
    set G := SimpleGraph.doubleStar 2 2
    have hG := SimpleGraph.isUnrootedBinaryTree_doubleStar_two_two
    set M := jukesCantorModel (Fin 4) 1 zero_le_one
    have hM := jukesCantorModel_hasPositiveRates (Fin 4) zero_lt_one
    let r : Option (Fin 2) ⊕ Option (Fin 2) := Sum.inl none
    have hVcard : Fintype.card (Option (Fin 2) ⊕ Option (Fin 2)) = 6 := by decide
    have hEcard : ∀ (inst : Fintype ↑G.edgeSet),
        (@SimpleGraph.edgeFinset _ G inst).card = 5 := fun inst ↦ by
      rw [Subsingleton.elim inst _]
      exact card_edgeFinset_doubleStar_two_two
    have hHq_eq : -treeExpectedLogLikelihood M hG.isTree (fun _ _ ↦ (1 / 100 : ℝ)) r =
        Real.log 4 + 5 * M.branchEntropy (1 / 100) := by
      rw [treeExpectedLogLikelihood_eq_neg_stationaryEntropy_sub_sum_branchEntropy M hG.isTree
        (fun _ _ _ ↦ by norm_num) (fun _ _ ↦ rfl) r, jukesCantor4_stationaryEntropy,
        Finset.sum_congr rfl (g := fun _ ↦ M.branchEntropy (1 / 100)) fun e _ ↦
          Sym2.ind (fun _ _ ↦ rfl) e, Finset.sum_const, nsmul_eq_mul, hEcard _]
      ring
    have hexp_lo : (24 / 25 : ℝ) ≤ Real.exp (-(1 / 25 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 25 : ℝ))]
    have hexp_hi : Real.exp (-(1 / 25 : ℝ)) ≤ 25 / 26 := by
      rw [Real.exp_neg, ← one_div]
      exact (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).mpr
        (by linarith [Real.add_one_le_exp (1 / 25 : ℝ)])
    have hPoff_hi : M.transitionProb (1 / 100) 0 1 ≤ 1 / 100 := by
      rw [jukesCantor4_P_ne _ (by decide)]; norm_num; linarith
    have hlog2_lt : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]; exact Real.exp_one_gt_two
    have hS_ub : M.branchEntropy (1 / 100) ≤ 1 / 3 := by
      rw [M.branchEntropy_eq_sum_negMulLog]
      have hrow : ∀ a : Fin 4, ∑ b : Fin 4, Real.negMulLog (M.transitionProb (1 / 100) a b) ≤
          1 / 3 := fun a ↦ by
        have hdiag_t : Real.negMulLog (M.transitionProb (1 / 100) a a) ≤ 3 / 100 := by
          have hp_lo : (97 / 100 : ℝ) ≤ M.transitionProb (1 / 100) a a := by
            rw [jukesCantor4_P_diag]; norm_num; linarith
          have h1 : Real.log ((M.transitionProb (1 / 100) a a)⁻¹) ≤
              (M.transitionProb (1 / 100) a a)⁻¹ - 1 :=
            Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
          rw [Real.log_inv] at h1
          have hmul : M.transitionProb (1 / 100) a a *
              (-Real.log (M.transitionProb (1 / 100) a a)) ≤
              1 - M.transitionProb (1 / 100) a a := by
            have h2 := mul_le_mul_of_nonneg_left h1
              (by linarith : (0 : ℝ) ≤ M.transitionProb (1 / 100) a a)
            rwa [mul_sub, mul_one, mul_inv_cancel₀ (by linarith)] at h2
          rw [Real.negMulLog, neg_mul, ← mul_neg]
          linarith
        have hoff_t : ∀ b : Fin 4, b ≠ a →
            Real.negMulLog (M.transitionProb (1 / 100) a b) ≤ 7 / 100 := fun b hba ↦ by
          have hp_lo : (1 / 104 : ℝ) ≤ M.transitionProb (1 / 100) a b := by
            rw [jukesCantor4_P_ne _ hba.symm]; norm_num; linarith
          have hp_hi : M.transitionProb (1 / 100) a b ≤ 1 / 100 := by
            rw [jukesCantor4_P_ne _ hba.symm]; norm_num; linarith
          have hlog_lo : -7 ≤ Real.log (M.transitionProb (1 / 100) a b) := by
            have h1 : Real.log (1 / 128 : ℝ) ≤ Real.log (M.transitionProb (1 / 100) a b) :=
              Real.log_le_log (by norm_num) (by linarith)
            have h2 : Real.log (1 / 128 : ℝ) = -(7 : ℝ) * Real.log 2 := by
              rw [one_div, Real.log_inv, show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
              norm_num
            linarith [hlog2_lt]
          rw [Real.negMulLog, neg_mul]
          nlinarith [Real.log_nonpos (by linarith : (0 : ℝ) ≤ M.transitionProb (1 / 100) a b)
            (by linarith : M.transitionProb (1 / 100) a b ≤ 1)]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
        have hcard_er : (Finset.univ.erase a).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
        have hsum_off : ∑ b ∈ Finset.univ.erase a,
            Real.negMulLog (M.transitionProb (1 / 100) a b) ≤ 3 * (7 / 100) := by
          calc ∑ b ∈ Finset.univ.erase a, Real.negMulLog (M.transitionProb (1 / 100) a b)
              ≤ ∑ _b ∈ Finset.univ.erase a, (7 / 100 : ℝ) := Finset.sum_le_sum fun b hb ↦
                  hoff_t b (Finset.ne_of_mem_erase hb)
            _ = 3 * (7 / 100) := by simp [hcard_er]
        linarith
      calc ∑ a : Fin 4, ∑ b : Fin 4, M.π a * Real.negMulLog (M.transitionProb (1 / 100) a b)
          = ∑ a : Fin 4, (1 / 4 : ℝ) * ∑ b : Fin 4,
              Real.negMulLog (M.transitionProb (1 / 100) a b) :=
            Finset.sum_congr rfl fun a _ ↦ by rw [jukesCantor4_pi, ← Finset.mul_sum]
        _ ≤ ∑ _a : Fin 4, (1 / 4 : ℝ) * (1 / 3) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left (hrow a) (by norm_num)
        _ = 1 / 3 := by norm_num
    have hHq_ub : -treeExpectedLogLikelihood M hG.isTree (fun _ _ ↦ (1 / 100 : ℝ)) r < 4 := by
      have hlog4_lt : Real.log 4 < 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num; linarith
      rw [hHq_eq]; linarith
    have hHq_pos : 0 < -treeExpectedLogLikelihood M hG.isTree (fun _ _ ↦ (1 / 100 : ℝ)) r := by
      rw [hHq_eq]
      have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
      have hS_nn := M.branchEntropy_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)
      linarith
    have hP1_off : (1 / 5 : ℝ) ≤ M.transitionProb 1 0 1 := by
      rw [jukesCantor4_P_ne _ (by decide)]
      have hexp4 : Real.exp (-4 : ℝ) ≤ 1 / 16 := by
        have h4 : (16 : ℝ) ≤ Real.exp 4 := by
          calc (16 : ℝ) = 2 ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := by gcongr; exact Real.exp_one_gt_two.le
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h4
      norm_num; linarith
    have hlog100 : 4 ≤ -Real.log (M.transitionProb (1 / 100) 0 1) := by
      have h1 : Real.log (M.transitionProb (1 / 100) 0 1) ≤ Real.log (1 / 100 : ℝ) :=
        Real.log_le_log (hM.transitionProb_pos (by norm_num) 0 1) hPoff_hi
      have h3 : (4 : ℝ) ≤ Real.log 100 := by
        have h81 : Real.exp 4 ≤ 81 := by
          calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            _ ≤ 3 ^ 4 := by gcongr; exact Real.exp_one_lt_three.le
            _ = 81 := by norm_num
        calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
          _ ≤ Real.log 100 := Real.log_le_log (Real.exp_pos 4) (by linarith)
      rw [one_div, Real.log_inv] at h1; linarith
    have hcross_eq := tree_crossEntropy_const_branches hM hG.isTree r (t₁ := 1)
      (by norm_num : (0 : ℝ) < 1 / 100)
    have hcross_lb : 9 ≤ -∑ g, sitePatternProb M hG.isTree (fun _ _ ↦ (1 : ℝ)) r g *
        Real.log (sitePatternProb M hG.isTree (fun _ _ ↦ (1 / 100 : ℝ)) r g) := by
      rw [hcross_eq, hVcard, jukesCantor4_stationaryEntropy]
      have hedge_lb : (12 / 5 : ℝ) ≤ -∑ a : Fin 4, ∑ c : Fin 4,
          M.π a * M.transitionProb 1 a c * Real.log (M.transitionProb (1 / 100) a c) := by
        have hnn : ∀ a c : Fin 4, 0 ≤ -(M.π a * M.transitionProb 1 a c *
            Real.log (M.transitionProb (1 / 100) a c)) := fun a c ↦ by
          rw [neg_mul_eq_mul_neg]
          exact mul_nonneg
            (mul_nonneg (M.stationary_nonneg a) (M.transitionProb_nonneg zero_le_one a c))
            (neg_nonneg.mpr (Real.log_nonpos (M.transitionProb_nonneg (by norm_num) a c)
              (M.transitionProb_le_one (by norm_num) a c)))
        have hrow_lb : ∀ a : Fin 4, (3 / 5 : ℝ) ≤
            ∑ c : Fin 4, -(M.π a * M.transitionProb 1 a c *
              Real.log (M.transitionProb (1 / 100) a c)) := fun a ↦ by
          have heach : ∀ c ∈ Finset.univ.erase a, (1 / 5 : ℝ) ≤
              -(M.π a * M.transitionProb 1 a c * Real.log (M.transitionProb (1 / 100) a c)) := by
            intro c hc
            have hac : a ≠ c := (Finset.ne_of_mem_erase hc).symm
            have hp1_eq : M.transitionProb 1 a c = M.transitionProb 1 0 1 := by
              rw [jukesCantor4_P_ne _ hac, jukesCantor4_P_ne _ (by decide)]
            have hp2_eq : M.transitionProb (1 / 100) a c = M.transitionProb (1 / 100) 0 1 := by
              rw [jukesCantor4_P_ne _ hac, jukesCantor4_P_ne _ (by decide)]
            rw [jukesCantor4_pi, hp1_eq, hp2_eq, neg_mul_eq_mul_neg]
            calc (1 / 5 : ℝ) = (1 / 4 : ℝ) * (1 / 5) * 4 := by ring
              _ ≤ (1 / 4 : ℝ) * M.transitionProb 1 0 1 *
                    (-Real.log (M.transitionProb (1 / 100) 0 1)) := by gcongr
          have hcard_er : (Finset.univ.erase a).card = 3 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
          calc (3 / 5 : ℝ) = ∑ _c ∈ Finset.univ.erase a, (1 / 5 : ℝ) := by
                simp [hcard_er]; norm_num
            _ ≤ ∑ c ∈ Finset.univ.erase a,
                  -(M.π a * M.transitionProb 1 a c * Real.log (M.transitionProb (1 / 100) a c)) :=
                Finset.sum_le_sum heach
            _ ≤ ∑ c : Fin 4,
                  -(M.π a * M.transitionProb 1 a c * Real.log (M.transitionProb (1 / 100) a c)) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ ↦ hnn a c
        rw [← Finset.sum_neg_distrib]
        calc (12 / 5 : ℝ) = ∑ _a : Fin 4, (3 / 5 : ℝ) := by simp; norm_num
          _ ≤ ∑ a : Fin 4, -∑ c : Fin 4,
                M.π a * M.transitionProb 1 a c * Real.log (M.transitionProb (1 / 100) a c) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              rw [← Finset.sum_neg_distrib]; exact hrow_lb a
      have h4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
      nlinarith
    rw [lt_div_iff₀ hHq_pos]; linarith

end LemmaK2AndErratum4

/-! ### 3. Distribution ratio (`eq:distribution_difference`) and Generalized Bayes KL -/

section BranchRatioAndGenBayes

variable {V ι : Type*}

/-- Linear entropic distance approximation `d^S_{uv} = (s / τ) * Δ_{uv}` (`main.tex:388`). -/
noncomputable def linearEntropicDist (s tau : ℝ) (Δ : V → V → ℝ) (u v : V) : ℝ :=
  (s / tau) * Δ u v

/-- Definitional expansion of `linearEntropicDist`. -/
theorem linearEntropicDist_def (s tau : ℝ) (Δ : V → V → ℝ) :
    linearEntropicDist s tau Δ = fun u v ↦ (s / tau) * Δ u v := by rfl

/-- Applied expansion of `linearEntropicDist`. -/
@[simp] theorem linearEntropicDist_apply (s tau : ℝ) (Δ : V → V → ℝ) (u v : V) :
    linearEntropicDist s tau Δ u v = (s / tau) * Δ u v := by rfl

/-- Exact proportionality of `entropicLikelihood` under two branching models A and B
(`eq:distribution_difference`, `main.tex:388-391`). -/
theorem entropicLikelihood_linearEntropicDist_ratio [Fintype V] (N : ℕ) (G : SimpleGraph V)
    (Δ : V → V → ℝ) {sA tauA sB tauB : ℝ} (htauA : tauA ≠ 0) (hsB : sB ≠ 0) (htauB : tauB ≠ 0) :
    entropicLikelihood N G (linearEntropicDist sA tauA Δ) =
      ((sA / tauA) / (sB / tauB)) * entropicLikelihood N G (linearEntropicDist sB tauB Δ) := by
  have hscale : ∀ s tau : ℝ,
      entropicLikelihood N G (linearEntropicDist s tau Δ) =
        (s / tau) * entropicLikelihood N G Δ := fun s tau ↦ by
    rw [entropicLikelihood_eq_neg_mul_bmeTreeLength,
      show linearEntropicDist s tau Δ = (s / tau) • Δ from rfl,
      bmeTreeLength_smul, entropicLikelihood_eq_neg_mul_bmeTreeLength]
    ring
  rw [hscale sA tauA, hscale sB tauB]
  field_simp [htauA, hsB, htauB]

/-- Ratio of expected branch entropy to expected branch length under `Exp(θ)` equals the
linear-approximation slope `b = θ ∫_{(0, ∞)} θ S(s) exp(-θ s) ds = ∫_{(0, ∞)} S(s) θ^2 exp(-θ s) ds`
(`main.tex:305, 339`; note `main.tex:339` prints `b = (d_{ij} θ) ∫_0^∞ θ S(s) e^{-θ s} ds`,
which is the linear term `b d_{ij}` rather than the constant slope `b`). -/
theorem integral_branchEntropy_div_integral_id_expMeasure {α : Type*} [Fintype α]
    (M : ReversibleSubstitutionCTMC α) {θ : ℝ} (hθ : 0 < θ) :
    (∫ s, M.branchEntropy s ∂ProbabilityTheory.expMeasure θ) /
        (∫ s, s ∂ProbabilityTheory.expMeasure θ) =
      ∫ s in Set.Ioi (0 : ℝ), M.branchEntropy s * θ ^ 2 * Real.exp (-θ * s) := by
  rw [TauCeti.Probability.integral_id_expMeasure hθ, div_inv_eq_mul,
    TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hθ, mul_comm _ θ, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [smul_eq_mul]; ring_nf

/-- Generalized Bayes KL calibration objective
`D_KL(p_f ‖ w * p_* + (1 - w) * p_c)` (`main.tex:463`). -/
noncomputable def genBayesKL [Fintype ι] (pf pstar pc : ι → ℝ) (w : ℝ) : ℝ :=
  InformationTheory.discreteKLDiv pf (fun u ↦ w * pstar u + (1 - w) * pc u)

/-- Definitional expansion of `genBayesKL`. -/
theorem genBayesKL_def [Fintype ι] (pf pstar pc : ι → ℝ) :
    genBayesKL pf pstar pc =
      fun w ↦ InformationTheory.discreteKLDiv pf (fun u ↦ w * pstar u + (1 - w) * pc u) := by
  rfl

/-- Applied expansion of `genBayesKL`. -/
theorem genBayesKL_apply [Fintype ι] (pf pstar pc : ι → ℝ) (w : ℝ) :
    genBayesKL pf pstar pc w =
      InformationTheory.discreteKLDiv pf (fun u ↦ w * pstar u + (1 - w) * pc u) := by rfl

/-- Nonnegativity of `genBayesKL` for mixing weights `w ∈ [0, 1]`. -/
theorem genBayesKL_nonneg [Fintype ι] {pf pstar pc : ι → ℝ}
    (hpf_nn : ∀ u, 0 ≤ pf u) (hpstar_nn : ∀ u, 0 ≤ pstar u) (hpc_nn : ∀ u, 0 ≤ pc u)
    (hpf_sum : ∑ u, pf u = 1) (hpstar_sum : ∑ u, pstar u = 1) (hpc_sum : ∑ u, pc u = 1)
    (hsupp_star : ∀ u, pstar u = 0 → pf u = 0) (hsupp_c : ∀ u, pc u = 0 → pf u = 0)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ genBayesKL pf pstar pc w := by
  rw [genBayesKL_apply]
  refine InformationTheory.discreteKLDiv_nonneg hpf_nn ?_ hpf_sum ?_ ?_
  · intro u; exact add_nonneg (mul_nonneg hw.1 (hpstar_nn u))
      (mul_nonneg (sub_nonneg.mpr hw.2) (hpc_nn u))
  · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpstar_sum, hpc_sum]; ring
  · intro u hu
    have hw0 : 0 ≤ w * pstar u := mul_nonneg hw.1 (hpstar_nn u)
    have hc0 : 0 ≤ (1 - w) * pc u := mul_nonneg (sub_nonneg.mpr hw.2) (hpc_nn u)
    have h1 : w * pstar u = 0 := by linarith
    have h2 : (1 - w) * pc u = 0 := by linarith
    rcases eq_or_ne w 0 with rfl | hw_ne
    · exact hsupp_c u ((mul_eq_zero.mp h2).resolve_left (by norm_num))
    · exact hsupp_star u ((mul_eq_zero.mp h1).resolve_left hw_ne)

/-- Convexity of `w ↦ genBayesKL pf pstar pc w` on `Set.Icc 0 1`. -/
theorem convexOn_genBayesKL [Fintype ι] {pf pstar pc : ι → ℝ}
    (hpf_nn : ∀ u, 0 ≤ pf u) (hpstar_nn : ∀ u, 0 ≤ pstar u) (hpc_nn : ∀ u, 0 ≤ pc u)
    (hsupp_star : ∀ u, pstar u = 0 → pf u = 0) (hsupp_c : ∀ u, pc u = 0 → pf u = 0) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (genBayesKL pf pstar pc) := by
  have hmix_pos : ∀ {w : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 → ∀ {u : ι}, pf u ≠ 0 →
      0 < w * pstar u + (1 - w) * pc u := fun {w} hw {u} hpu ↦ by
    have hstar : 0 < pstar u := (hpstar_nn u).lt_of_ne' (mt (hsupp_star u) hpu)
    have hc : 0 < pc u := (hpc_nn u).lt_of_ne' (mt (hsupp_c u) hpu)
    rcases hw.1.eq_or_lt with rfl | hw_pos
    · linarith
    · have := mul_pos hw_pos hstar
      have := mul_nonneg (sub_nonneg.mpr hw.2) hc.le
      linarith
  have heq : ∀ {w : ℝ}, w ∈ Set.Icc (0 : ℝ) 1 → genBayesKL pf pstar pc w =
      ∑ u : ι, (pf u * Real.log (pf u) -
        pf u * Real.log (w * pstar u + (1 - w) * pc u)) := fun {w} hw ↦ by
    rw [genBayesKL_apply, InformationTheory.discreteKLDiv_eq_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hpu : pf u = 0
    · simp [hpu]
    · rw [Real.log_div hpu (hmix_pos hw hpu).ne']; ring
  refine ⟨convex_Icc 0 1, fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ ?_⟩
  have hw_comb : a • w₁ + b • w₂ ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hw₁ hw₂ ha hb hab
  rw [heq hw₁, heq hw₂, heq hw_comb]
  simp only [smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ ↦ ?_
  by_cases hpu : pf u = 0
  · simp [hpu]
  · have hm₁ : 0 < w₁ * pstar u + (1 - w₁) * pc u := hmix_pos hw₁ hpu
    have hm₂ : 0 < w₂ * pstar u + (1 - w₂) * pc u := hmix_pos hw₂ hpu
    have hconc := _root_.strictConcaveOn_log_Ioi.concaveOn.2 hm₁ hm₂ ha hb hab
    have hlin : a • (w₁ * pstar u + (1 - w₁) * pc u) + b • (w₂ * pstar u + (1 - w₂) * pc u) =
        (a • w₁ + b • w₂) * pstar u + (1 - (a • w₁ + b • w₂)) * pc u := by
      simp only [smul_eq_mul]
      linear_combination (pc u) * hab
    rw [hlin] at hconc
    simp only [smul_eq_mul] at hconc ⊢
    have hmul := mul_le_mul_of_nonneg_left hconc (hpf_nn u)
    calc pf u * Real.log (pf u) -
          pf u * Real.log ((a * w₁ + b * w₂) * pstar u + (1 - (a * w₁ + b * w₂)) * pc u)
        ≤ pf u * Real.log (pf u) -
          pf u * (a * Real.log (w₁ * pstar u + (1 - w₁) * pc u) +
            b * Real.log (w₂ * pstar u + (1 - w₂) * pc u)) := by linarith
      _ = a * (pf u * Real.log (pf u) - pf u * Real.log (w₁ * pstar u + (1 - w₁) * pc u)) +
          b * (pf u * Real.log (pf u) - pf u * Real.log (w₂ * pstar u + (1 - w₂) * pc u)) := by
          linear_combination -(pf u * Real.log (pf u)) * hab

/-- Unique minimizer at `w = 1` on `[0, 1]` when `p_* = p_f` and `p_c ≠ p_f` (`main.tex:472`):
`genBayesKL pf pf pc 1 = 0`, `0 < genBayesKL pf pf pc w` for `w ∈ [0, 1)`, and `w = 1` is the
unique zero on `[0, 1]`. -/
theorem genBayesKL_eq_zero_iff_one [Fintype ι] {pf pc : ι → ℝ}
    (hpf_pos : ∀ u, 0 < pf u) (hpc_pos : ∀ u, 0 < pc u)
    (hpf_sum : ∑ u, pf u = 1) (hpc_sum : ∑ u, pc u = 1) (hne : pc ≠ pf) :
    genBayesKL pf pf pc 1 = 0 ∧
      (∀ w ∈ Set.Ico (0 : ℝ) 1, 0 < genBayesKL pf pf pc w) ∧
      (∀ w ∈ Set.Icc (0 : ℝ) 1, genBayesKL pf pf pc w = 0 ↔ w = 1) := by
  have h1 : genBayesKL pf pf pc 1 = 0 := by
    rw [genBayesKL_apply, show (fun u ↦ (1 : ℝ) * pf u + (1 - 1) * pc u) = pf by
      ext u; ring, InformationTheory.discreteKLDiv_self]
  have hlt : ∀ w ∈ Set.Ico (0 : ℝ) 1, 0 < genBayesKL pf pf pc w := fun w hw ↦ by
    let q : ι → ℝ := fun u ↦ w * pf u + (1 - w) * pc u
    have hq_pos : ∀ u, 0 < q u := fun u ↦ by
      have := mul_nonneg hw.1 (hpf_pos u).le
      have := mul_pos (sub_pos.mpr hw.2) (hpc_pos u)
      dsimp only [q]; linarith
    have hq_sum : ∑ u, q u = 1 := by
      simp_rw [q, Finset.sum_add_distrib, ← Finset.mul_sum, hpf_sum, hpc_sum]; ring
    have hq_ne : q ≠ pf := by
      intro hq; apply hne; ext u
      have hu := congrFun hq u
      dsimp only [q] at hu
      have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw.2.ne'
      exact mul_left_cancel₀ h1w (by linarith)
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : ι, q u₀ ≠ pf u₀ := by
      by_contra hall; push Not at hall; exact hq_ne (funext hall)
    have hterm_nn : ∀ u, 0 ≤ pf u * Real.log (pf u / q u) - (pf u - q u) := fun u ↦ by
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos u) (hpf_pos u))
      rw [show Real.log (q u / pf u) = -Real.log (pf u / q u) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (hpf_pos u).le
      have hsimp : pf u * (q u / pf u - 1) = q u - pf u := by
        field_simp [(hpf_pos u).ne']
      linarith
    have hterm_pos : 0 < pf u₀ * Real.log (pf u₀ / q u₀) - (pf u₀ - q u₀) := by
      have hratio_ne : q u₀ / pf u₀ ≠ 1 := by
        intro hr; apply hu₀
        have := congrArg (· * pf u₀) hr
        rwa [div_mul_cancel₀ _ (hpf_pos u₀).ne', one_mul] at this
      have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq_pos u₀) (hpf_pos u₀)) hratio_ne
      rw [show Real.log (q u₀ / pf u₀) = -Real.log (pf u₀ / q u₀) by
        rw [← inv_div, Real.log_inv]] at hlog
      have hmul := mul_lt_mul_of_pos_left hlog (hpf_pos u₀)
      have hsimp : pf u₀ * (q u₀ / pf u₀ - 1) = q u₀ - pf u₀ := by
        field_simp [(hpf_pos u₀).ne']
      linarith
    have hsum_pos : 0 < ∑ u, (pf u * Real.log (pf u / q u) - (pf u - q u)) :=
      Finset.sum_pos' (fun u _ ↦ hterm_nn u) ⟨u₀, Finset.mem_univ u₀, hterm_pos⟩
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hpf_sum, hq_sum, sub_self, sub_zero,
      ← InformationTheory.discreteKLDiv_eq_sum] at hsum_pos
    exact hsum_pos
  refine ⟨h1, hlt, fun w hw ↦ ⟨fun h0 ↦ ?_, fun h ↦ h ▸ h1⟩⟩
  rcases hw.2.eq_or_lt with rfl | hw_lt
  · rfl
  · exact absurd h0 (hlt w ⟨hw.1, hw_lt⟩).ne'

/-- Shift invariance of the normalized Gibbs posterior (`main.tex:439, 457`): additive intercept
shifts `c` cancel under normalization. -/
theorem gibbsPosterior_shift_invariant {ι : Type*} [Fintype ι] (c m : ℝ) (l : ι → ℝ) :
    (fun u ↦ Real.exp (c + m * l u) / ∑ v : ι, Real.exp (c + m * l v)) =
      fun u ↦ Real.exp (m * l u) / ∑ v : ι, Real.exp (m * l v) := by
  ext u
  simp_rw [Real.exp_add, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (Real.exp_pos c).ne'

/-- **Joint Non-Vacuity Theorem**: on the four-taxon unrooted binary quartet tree `doubleStar 2 2`
with the four-state Jukes–Cantor model (`μ = 1`) and unit edge lengths, every positivity, tree,
and exact entropic likelihood hypothesis holds simultaneously. -/
theorem joint_nonvacuity_four_taxon_jukesCantor :
    let G := SimpleGraph.doubleStar 2 2
    let hG := SimpleGraph.isUnrootedBinaryTree_doubleStar_two_two
    let M := jukesCantorModel (Fin 4) 1 zero_le_one
    let b : (Option (Fin 2) ⊕ Option (Fin 2)) →
        (Option (Fin 2) ⊕ Option (Fin 2)) → ℝ := fun _ _ ↦ 1
    let r : Option (Fin 2) ⊕ Option (Fin 2) := Sum.inl none
    G.IsUnrootedBinaryTree ∧
      G.leafFinset.card = 4 ∧
      M.substitutionRate = 3 ∧
      0 < M.substitutionRate ∧
      M.stationaryEntropy = Real.log 4 ∧
      0 < M.stationaryEntropy ∧
      0 < M.branchEntropy 1 ∧
      (∀ g, 0 < sitePatternProb M hG.isTree b r g) ∧
      (∀ l₀, 0 < felsensteinSiteLikelihood M hG.isTree b r l₀) ∧
      entropicLikelihood 1 G (treeEntropicDist M hG.isTree b) = -5 * M.branchEntropy 1 := by
  dsimp only
  set G := SimpleGraph.doubleStar 2 2
  have hG := SimpleGraph.isUnrootedBinaryTree_doubleStar_two_two
  set M := jukesCantorModel (Fin 4) 1 zero_le_one
  have hM := jukesCantorModel_hasPositiveRates (Fin 4) zero_lt_one
  let b : (Option (Fin 2) ⊕ Option (Fin 2)) →
      (Option (Fin 2) ⊕ Option (Fin 2)) → ℝ := fun _ _ ↦ 1
  let r : Option (Fin 2) ⊕ Option (Fin 2) := Sum.inl none
  have hrate : M.substitutionRate = 3 := by
    rw [jukesCantorModel_substitutionRate]; norm_num
  have hstat : M.stationaryEntropy = Real.log 4 := jukesCantor4_stationaryEntropy
  have hstat_pos : 0 < M.stationaryEntropy := by
    rw [hstat]; exact Real.log_pos (by norm_num)
  have hbranch_pos : 0 < M.branchEntropy 1 := by
    rw [M.branchEntropy_eq_sum_negMulLog]
    have hnn : ∀ a c : Fin 4, 0 ≤ M.π a * Real.negMulLog (M.transitionProb 1 a c) :=
      fun a c ↦ mul_nonneg (M.stationary_nonneg a) (Real.negMulLog_nonneg
        (M.transitionProb_nonneg zero_le_one a c) (M.transitionProb_le_one zero_le_one a c))
    have hterm01 : 0 < M.π 0 * Real.negMulLog (M.transitionProb 1 0 1) := by
      have hp_pos : 0 < M.transitionProb 1 0 1 := hM.transitionProb_pos zero_lt_one 0 1
      have hp_lt1 : M.transitionProb 1 0 1 < 1 := by
        rw [jukesCantor4_P_ne _ (by decide)]
        have := Real.exp_pos (-4 : ℝ); linarith
      have hneg : 0 < Real.negMulLog (M.transitionProb 1 0 1) := by
        rw [Real.negMulLog, neg_mul, Left.neg_pos_iff]
        exact mul_neg_of_pos_of_neg hp_pos (Real.log_neg hp_pos hp_lt1)
      exact mul_pos (M.stationary_pos 0) hneg
    exact Finset.sum_pos' (fun a _ ↦ Finset.sum_nonneg fun c _ ↦ hnn a c)
      ⟨0, Finset.mem_univ 0, Finset.sum_pos' (fun c _ ↦ hnn 0 c)
        ⟨1, Finset.mem_univ 1, hterm01⟩⟩
  have hsite_pos : ∀ g, 0 < sitePatternProb M hG.isTree b r g :=
    fun g ↦ sitePatternProb_pos hM hG.isTree (fun _ _ _ ↦ zero_lt_one) r g
  have hfels_pos : ∀ l₀, 0 < felsensteinSiteLikelihood M hG.isTree b r l₀ := fun l₀ ↦ by
    classical
    rw [felsensteinSiteLikelihood_apply]
    let g₀ : (Option (Fin 2) ⊕ Option (Fin 2)) → Fin 4 :=
      fun v ↦ if hv : v ∈ G.leafSet then l₀ ⟨v, hv⟩ else 0
    have hg₀ : g₀ ∈ Finset.univ.filter (fun g ↦ leafRestrict G g = l₀) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, funext fun v ↦ by
        rw [leafRestrict_apply]; exact dite_eq_left v.2⟩
    exact Finset.sum_pos' (fun g _ ↦ (hsite_pos g).le) ⟨g₀, hg₀, hsite_pos g₀⟩
  have hent : entropicLikelihood 1 G (treeEntropicDist M hG.isTree b) = -5 * M.branchEntropy 1 := by
    have hE : ∀ (inst : Fintype ↑G.edgeSet),
        (@SimpleGraph.edgeFinset _ G inst).card = 5 := fun inst ↦ by
      rw [Subsingleton.elim inst _]
      exact card_edgeFinset_doubleStar_two_two
    rw [entropicLikelihood_treeEntropicDist_eq_neg_mul_sum_edge_branchEntropy 1 M hG
      (fun _ _ ↦ rfl), Finset.sum_congr rfl (g := fun _ ↦ M.branchEntropy 1) fun e _ ↦
        Sym2.ind (fun _ _ ↦ rfl) e, Finset.sum_const, nsmul_eq_mul, hE _]
    ring
  exact ⟨hG, SimpleGraph.card_leafFinset_doubleStar_two_two, hrate, by linarith, hstat,
    hstat_pos, hbranch_pos, hsite_pos, hfels_pos, hent⟩

end BranchRatioAndGenBayes

end Papers.arxiv_2502_04067
