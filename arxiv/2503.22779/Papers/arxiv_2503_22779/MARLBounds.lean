module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junkai Hu, Li Xia, "Policy Optimization and
   Multi-agent Reinforcement Learning for Mean-variance Team Stochastic Games", arXiv:2503.22779
   (v3), https://arxiv.org/abs/2503.22779v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22779.SensitivityDiff
public import PaperLib.InformationTheory.KullbackLeibler.ProductTotalVariation
public import PaperLib.Probability.MarkovChain.FundamentalMatrix

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Multi-Agent Value Decomposition and Trust-Region Bounds for MV-TSGs

This module formalizes the multi-agent sequential advantage decomposition, importance-sampling
advantage estimator, average-reward and mean-variance trust-region performance lower bounds, and
KL-regularized sequential policy improvement guarantees in Section 4
(`main.tex`, `arXiv:2503.22779v3`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.JointPolicy.patch`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.maQValue`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.maAdv`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.sum_maAdv_eq_mvAdv`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.expected_mvAdv_eq_sum_maAdv`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.expected_maAdv_eq_importance_sampled`:
  multi-agent state-action value and advantage functions, telescoping decomposition, and unbiased
  importance-sampling advantage estimator.
* `Papers.arxiv_2503_22779.agentPolicyMeasure`,
  `Papers.arxiv_2503_22779.jointPolicyMeasure`,
  `Papers.arxiv_2503_22779.klDiv_jointPolicyMeasure`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgPolicyTvDist`,
  `Papers.arxiv_2503_22779.agentPolicyKL`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.expectedAgentKL`:
  policy probability measures, finite product KL tensorization, state-averaged total variation,
  and expected per-agent KL divergence.
* `Papers.arxiv_2503_22779.TeamStochasticGame.avgSurrogateObj`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgAdvMaxAbs`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.abs_avgReward_sub_avgSurrogateObj_le`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgReward_trustRegion_lower`:
  two-sided average-reward trust-region bound proved from Kemeny hitting-time and deviation-matrix
  identities.
* `Papers.arxiv_2503_22779.TeamStochasticGame.mvSurrogateObj`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvAdvMaxAbs`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvTrustRegionMargin`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf_trustRegion_lower`:
  joint mean-variance trust-region performance lower bound.
* `Papers.arxiv_2503_22779.TeamStochasticGame.maSurrogateObj`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.maKLPenalty`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf_ma_trustRegion_lower`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.mvPerf_le_of_sequential_surrogate`:
  sequential multi-agent surrogate decomposition, KL trust-region lower bound, and monotonic
  improvement guarantee.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`):
* Definition `\label{def:ma-QA function}`: `TeamStochasticGame.maQValue`,
  `TeamStochasticGame.maAdv`.
* Equations `\label{eq:ad_decompostion}`, `\label{eq:MVPDF-firstterm}`:
  `TeamStochasticGame.sum_maAdv_eq`, `TeamStochasticGame.sum_maAdv_eq_mvAdv`,
  `TeamStochasticGame.expected_mvAdv_eq_sum_maAdv`.
* Proposition `\label{prop:A_estimator}`: `TeamStochasticGame.expected_maAdv_eq_importance_sampled`.
* Lemma `\label{lemma:trpo_joint}`: `TeamStochasticGame.avgReward_trustRegion_lower`.
* Theorem `\label{threm:mv_bounds}`:
  `TeamStochasticGame.mvPerf_trustRegion_lower`.
* Definition `\label{def:ma_surrogate}`: `TeamStochasticGame.maSurrogateObj`.
* Theorem `\label{threm:ma_bounds}` and Equation `\label{eq:mv_improvement}`:
  `TeamStochasticGame.mvPerf_ma_trustRegion_lower`,
  `TeamStochasticGame.mvPerf_le_of_sequential_surrogate`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators Matrix Topology ENNReal

namespace Papers.arxiv_2503_22779

/-! ### Part 1: Multi-Agent Value, Advantage Decomposition, and Estimator -/

section MultiAgentAdvantage

/-- Joint policy obtained from `μ` by replacing the policies of agents in `S_sub` with `μ'`. -/
def JointPolicy.patch {ι S : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) (S_sub : Finset ι) : JointPolicy ι S A :=
  fun i ↦ if i ∈ S_sub then μ' i else μ i

lemma JointPolicy.patch_def {ι S : Type*} [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    (μ μ' : JointPolicy ι S A) (S_sub : Finset ι) :
    μ.patch μ' S_sub = fun i ↦ if i ∈ S_sub then μ' i else μ i :=
  rfl

@[simp, grind =]
lemma JointPolicy.patch_apply_mem {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) {S_sub : Finset ι} {i : ι}
    (hi : i ∈ S_sub) : μ.patch μ' S_sub i = μ' i := by
  simp only [patch_def, hi, ↓reduceIte]

@[simp, grind =]
lemma JointPolicy.patch_apply_notMem {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) {S_sub : Finset ι} {i : ι}
    (hi : i ∉ S_sub) : μ.patch μ' S_sub i = μ i := by
  simp only [patch_def, hi, ↓reduceIte]

@[simp]
lemma JointPolicy.patch_empty {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) : μ.patch μ' ∅ = μ := by
  ext i s a; simp

@[simp]
lemma JointPolicy.patch_univ {ι S : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) : μ.patch μ' Finset.univ = μ' := by
  ext i s a; simp

lemma JointPolicy.patch_update_eq_patch_insert {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) (S_sub : Finset ι) (ih : ι) :
    (μ.patch μ' S_sub).update ih (μ' ih) = μ.patch μ' (insert ih S_sub) := by
  ext i s a
  by_cases hi : i = ih
  · subst hi; simp
  · simp [patch_def, Finset.mem_insert, hi]

lemma JointPolicy.patch_update_self_of_notMem {ι S : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) {S_sub : Finset ι} {ih : ι}
    (hih : ih ∉ S_sub) : (μ.patch μ' S_sub).update ih (μ ih) = μ.patch μ' S_sub := by
  ext i s a
  by_cases hi : i = ih
  · subst hi; simp [hih]
  · simp [JointPolicy.update_apply_ne _ hi]

/-- Joint action probability of a patched joint policy splits over `S_sub` and `S_subᶜ`. -/
lemma JointPolicy.jointProb_patch {ι S : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (μ μ' : JointPolicy ι S A) (S_sub : Finset ι) (s : S)
    (a : ∀ i, A i) :
    (μ.patch μ' S_sub).jointProb s a =
      (∏ i ∈ S_sub, μ' i s (a i)) * (∏ i ∈ S_subᶜ, μ i s (a i)) := by
  rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl S_sub]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by rw [JointPolicy.patch_apply_mem _ _ hi]
  · exact Finset.prod_congr rfl fun i hi ↦
      by rw [JointPolicy.patch_apply_notMem _ _ (Finset.mem_compl.mp hi)]

private lemma sum_patch_mul_of_congr {ι S : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (S_sub : Finset ι) (ν w₁ w₂ : JointPolicy ι S A) (s : S)
    (f : (∀ i, A i) → ℝ) (hf : ∀ a a', (∀ i ∈ S_sub, a i = a' i) → f a = f a') :
    ∑ a : ∀ i, A i, (w₁.patch ν S_sub).jointProb s a * f a =
      ∑ a : ∀ i, A i, (w₂.patch ν S_sub).jointProb s a * f a := by
  classical
  rcases isEmpty_or_nonempty (∀ i, A i) with hE | ⟨⟨b₀⟩⟩
  · simp
  · have hside (w : JointPolicy ι S A) :
        ∑ a : ∀ i, A i, (w.patch ν S_sub).jointProb s a * f a =
          ∑ a : ∀ i, A i, (w.patch ν S_sub).jointProb s a *
            f (fun i ↦ if i ∈ S_sub then a i else b₀ i) :=
      Finset.sum_congr rfl fun a _ ↦
        congrArg _ (hf a _ fun i hi ↦ by simp [hi])
    rw [hside w₁, hside w₂]
    let e := Equiv.piEquivPiSubtypeProd (fun i ↦ i ∈ S_sub) (fun i ↦ A i)
    rw [← Equiv.sum_comp e.symm, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    let c := fun i ↦ if hi : i ∈ S_sub then a₁ ⟨i, hi⟩ else b₀ i
    have hconst (w : JointPolicy ι S A) :
        ∑ a₂ : ∀ i : {i // i ∉ S_sub}, A i.1,
          (w.patch ν S_sub).jointProb s (e.symm (a₁, a₂)) *
            f (fun i ↦ if i ∈ S_sub then (e.symm (a₁, a₂)) i else b₀ i) =
        (∏ i : {i // i ∈ S_sub}, ν i.1 s (a₁ i)) *
          (∑ a₂ : ∀ i : {i // i ∉ S_sub}, A i.1, ∏ i : {i // i ∉ S_sub}, w i.1 s (a₂ i)) *
          f c := by
      have hpt (a₂ : ∀ i : {i // i ∉ S_sub}, A i.1) :
          (w.patch ν S_sub).jointProb s (e.symm (a₁, a₂)) *
            f (fun i ↦ if i ∈ S_sub then (e.symm (a₁, a₂)) i else b₀ i) =
          (∏ i : {i // i ∈ S_sub}, ν i.1 s (a₁ i)) * (∏ i : {i // i ∉ S_sub}, w i.1 s (a₂ i)) *
            f c := by
        have hfeq : f (fun i ↦ if i ∈ S_sub then (e.symm (a₁, a₂)) i else b₀ i) = f c := by
          refine hf _ _ fun i hi ↦ ?_
          dsimp only [c]
          rw [ite_eq_left hi, dite_eq_left hi]
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hi]
        rw [hfeq, JointPolicy.jointProb_apply,
          ← Fintype.prod_subtype_mul_prod_subtype (fun i ↦ i ∈ S_sub)
            (fun i ↦ (w.patch ν S_sub) i s ((e.symm (a₁, a₂)) i))]
        congr 2
        · refine Finset.prod_congr (by ext i; simp) fun i _ ↦ ?_
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.2]
        · refine Finset.prod_congr (by ext i; simp) fun i _ ↦ ?_
          have hni : i.1 ∉ S_sub := i.2
          simp [e, Equiv.piEquivPiSubtypeProd_symm_apply, hni]
      simp_rw [hpt, ← Finset.sum_mul, ← Finset.mul_sum]
    have hsum_one (w : JointPolicy ι S A) :
        ∑ a₂ : ∀ i : {i // i ∉ S_sub}, A i.1, ∏ i : {i // i ∉ S_sub}, w i.1 s (a₂ i) = 1 := by
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun i _ ↦ (w i.1).sum_eq_one s
    rw [hconst w₁, hconst w₂, hsum_one w₁, hsum_one w₂]

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- Multi-agent surrogate state-action value function $Q_{f, S}^{\bm{\mu}}(s, \bm{a}_S)$ obtained
by marginalizing over actions in $S^c$ under $\bm{\mu}_{S^c}$. -/
noncomputable def TeamStochasticGame.maQValue (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (S_sub : Finset ι) (s : S) (a : ∀ i, A i) : ℝ :=
  let _ : ∀ i, DecidableEq (A i) := fun i ↦ Classical.decEq (A i)
  ∑ b : ∀ i, A i, (∏ i ∈ S_sub, if b i = a i then (1 : ℝ) else 0) *
    (∏ i ∈ S_subᶜ, μ i s (b i)) * G.mvQValue β hG μ s b

lemma TeamStochasticGame.maQValue_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (S_sub : Finset ι) (s : S) (a : ∀ i, A i) :
    G.maQValue β hG μ S_sub s a =
      let _ : ∀ i, DecidableEq (A i) := fun i ↦ Classical.decEq (A i)
      ∑ b : ∀ i, A i, (∏ i ∈ S_sub, if b i = a i then (1 : ℝ) else 0) *
        (∏ i ∈ S_subᶜ, μ i s (b i)) * G.mvQValue β hG μ s b :=
  rfl

/-- Decidable-equality rewrite for `maQValue`. -/
lemma TeamStochasticGame.maQValue_eq_sum [∀ i, DecidableEq (A i)] (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (S_sub : Finset ι) (s : S) (a : ∀ i, A i) :
    G.maQValue β hG μ S_sub s a =
      ∑ b : ∀ i, A i, (∏ i ∈ S_sub, if b i = a i then (1 : ℝ) else 0) *
        (∏ i ∈ S_subᶜ, μ i s (b i)) * G.mvQValue β hG μ s b := by
  rw [maQValue_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 2
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases h : b i = a i <;> simp [h]

@[simp]
lemma TeamStochasticGame.maQValue_empty (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s : S) (a : ∀ i, A i) : G.maQValue β hG μ ∅ s a = G.mvValue β hG μ s := by
  rw [maQValue_def]
  have hrew : (∑ b : ∀ i, A i, (∏ i ∈ (∅ : Finset ι),
      @ite ℝ (b i = a i) (Classical.decEq (A i) (b i) (a i)) 1 0) *
      (∏ i ∈ (∅ : Finset ι)ᶜ, μ i s (b i)) * G.mvQValue β hG μ s b) =
      ∑ b : ∀ i, A i, μ.jointProb s b * G.mvQValue β hG μ s b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp [JointPolicy.jointProb_apply]
  rw [hrew, G.expected_mvQValue β hG μ s]

@[simp]
lemma TeamStochasticGame.maQValue_univ (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (s : S) (a : ∀ i, A i) : G.maQValue β hG μ Finset.univ s a = G.mvQValue β hG μ s a := by
  classical
  rw [maQValue_eq_sum]
  have hterm (b : ∀ i, A i) :
      (∏ i ∈ (Finset.univ : Finset ι), if b i = a i then (1 : ℝ) else 0) *
        (∏ i ∈ (Finset.univ : Finset ι)ᶜ, μ i s (b i)) * G.mvQValue β hG μ s b =
      if b = a then G.mvQValue β hG μ s b else 0 := by
    rw [Finset.compl_univ, Finset.prod_empty, mul_one, Finset.prod_boole]
    by_cases hba : b = a
    · subst hba; simp
    · have hex : ¬ ∀ i : ι, b i = a i := fun h ↦ hba (funext h)
      simp [hex, hba]
  simp_rw [hterm]
  simp

/-- `maQValue` depends on the action profile `a` only through coordinates in `S_sub`. -/
lemma TeamStochasticGame.maQValue_congr (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    {S_sub : Finset ι} (s : S) {a a' : ∀ i, A i} (h : ∀ i ∈ S_sub, a i = a' i) :
    G.maQValue β hG μ S_sub s a = G.maQValue β hG μ S_sub s a' := by
  classical
  rw [maQValue_eq_sum, maQValue_eq_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  congr 2
  exact Finset.prod_congr rfl fun i hi ↦ by rw [h i hi]

/-- Multi-agent surrogate advantage function
$A_{f, i_h}^{\bm{\mu}}(s, \bm{a}_{S}, a_{i_h}) =
Q_{f, S \cup \{i_h\}}^{\bm{\mu}}(s, \bm{a}) - Q_{f, S}^{\bm{\mu}}(s, \bm{a})$. -/
noncomputable def TeamStochasticGame.maAdv (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (S_sub : Finset ι) (ih : ι) (s : S) (a : ∀ i, A i) : ℝ :=
  G.maQValue β hG μ (insert ih S_sub) s a - G.maQValue β hG μ S_sub s a

lemma TeamStochasticGame.maAdv_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (S_sub : Finset ι) (ih : ι) (s : S) (a : ∀ i, A i) :
    G.maAdv β hG μ S_sub ih s a =
      G.maQValue β hG μ (insert ih S_sub) s a - G.maQValue β hG μ S_sub s a :=
  rfl

/-- `maAdv` depends on the action profile `a` only through coordinates in `insert ih S_sub`. -/
lemma TeamStochasticGame.maAdv_congr (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    {S_sub : Finset ι} {ih : ι} (s : S) {a a' : ∀ i, A i}
    (h : ∀ i ∈ insert ih S_sub, a i = a' i) :
    G.maAdv β hG μ S_sub ih s a = G.maAdv β hG μ S_sub ih s a' := by
  rw [maAdv_def, maAdv_def,
    G.maQValue_congr β hG μ s h,
    G.maQValue_congr β hG μ s (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]

@[simp]
lemma TeamStochasticGame.maAdv_of_mem (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    {S_sub : Finset ι} {ih : ι} (hih : ih ∈ S_sub) (s : S) (a : ∀ i, A i) :
    G.maAdv β hG μ S_sub ih s a = 0 := by
  rw [maAdv_def, Finset.insert_eq_of_mem hih, sub_self]

private lemma sum_prod_mul_maQValue (β : ℝ) (hG : G.IsErgodic) (μ ν : JointPolicy ι S A)
    (S_sub : Finset ι) (s : S) (w : ∀ i, A i → ℝ) (hw : ∀ i ∉ S_sub, ∑ x : A i, w i x = 1) :
    ∑ a : ∀ i, A i, (∏ i ∈ S_sub, ν i s (a i)) * (∏ i ∈ S_subᶜ, w i (a i)) *
        G.maQValue β hG μ S_sub s a =
      ∑ b : ∀ i, A i, (μ.patch ν S_sub).jointProb s b * G.mvQValue β hG μ s b := by
  classical
  simp_rw [G.maQValue_eq_sum β hG μ S_sub s, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfactor (a : ∀ i, A i) :
      (∏ i ∈ S_sub, ν i s (a i)) * (∏ i ∈ S_subᶜ, w i (a i)) *
          ((∏ i ∈ S_sub, if b i = a i then (1 : ℝ) else 0) *
            (∏ i ∈ S_subᶜ, μ i s (b i)) * G.mvQValue β hG μ s b) =
        ((∏ i ∈ S_sub, ν i s (a i) * (if b i = a i then (1 : ℝ) else 0)) *
          (∏ i ∈ S_subᶜ, w i (a i))) *
          ((∏ i ∈ S_subᶜ, μ i s (b i)) * G.mvQValue β hG μ s b) := by
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hfactor, ← Finset.sum_mul]
  let g (i : ι) (x : A i) : ℝ :=
    if i ∈ S_sub then ν i s x * (if b i = x then (1 : ℝ) else 0) else w i x
  have hprod_g (a : ∀ i, A i) :
      (∏ i ∈ S_sub, ν i s (a i) * (if b i = a i then (1 : ℝ) else 0)) *
        (∏ i ∈ S_subᶜ, w i (a i)) = ∏ i : ι, g i (a i) := by
    rw [← Finset.prod_mul_prod_compl S_sub]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [g, hi]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [g, Finset.mem_compl.mp hi]
  simp_rw [hprod_g, ← Fintype.prod_sum]
  have hinner (i : ι) : ∑ x : A i, g i x = if i ∈ S_sub then ν i s (b i) else 1 := by
    by_cases hi : i ∈ S_sub
    · simp only [g, hi, ↓reduceIte, mul_ite, mul_one, mul_zero]
      have hite : ∀ x : A i, (if b i = x then ν i s x else 0) =
          if x = b i then ν i s x else 0 := fun x ↦ by
        by_cases hbx : b i = x <;> simp [hbx, Ne.symm]
      simp_rw [hite]
      simp
    · simp only [g, hi, ↓reduceIte, hw i hi]
  simp_rw [hinner, Finset.prod_ite, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.prod_const_one, mul_one]
  rw [JointPolicy.jointProb_patch]
  ring

/-- The expected multi-agent advantage of agent `ih` under `μ ih` vanishes identically. -/
theorem TeamStochasticGame.expected_maAdv_eq_zero (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (S_sub : Finset ι) (ih : ι) (s : S) :
    ∑ a : ∀ i, A i, ((μ.patch μ' S_sub).update ih (μ ih)).jointProb s a *
        G.maAdv β hG μ S_sub ih s a = 0 := by
  by_cases hih : ih ∈ S_sub
  · simp [hih]
  · rw [JointPolicy.patch_update_self_of_notMem _ _ hih]
    simp_rw [G.maAdv_def, mul_sub, Finset.sum_sub_distrib]
    have hq_eq : (μ.patch μ' S_sub).jointProb s =
        fun a ↦ (∏ i ∈ insert ih S_sub, (μ.patch μ' S_sub) i s (a i)) *
          (∏ i ∈ (insert ih S_sub)ᶜ, μ i s (a i)) := by
      ext a
      rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl (insert ih S_sub)]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [JointPolicy.patch_apply_notMem _ _ (fun his ↦ (Finset.mem_compl.mp hi)
        (Finset.mem_insert_of_mem his))]
    have h1 : ∑ a : ∀ i, A i, (μ.patch μ' S_sub).jointProb s a *
          G.maQValue β hG μ (insert ih S_sub) s a =
        ∑ b : ∀ i, A i, (μ.patch (μ.patch μ' S_sub) (insert ih S_sub)).jointProb s b *
          G.mvQValue β hG μ s b := by
      simp_rw [hq_eq]
      exact sum_prod_mul_maQValue G β hG μ (μ.patch μ' S_sub) (insert ih S_sub) s
        (fun i ↦ μ i s) (fun i _ ↦ (μ i).sum_eq_one s)
    have hpatch_idem : μ.patch (μ.patch μ' S_sub) (insert ih S_sub) = μ.patch μ' S_sub := by
      ext i s' a'
      by_cases hi1 : i ∈ S_sub
      · simp [hi1, Finset.mem_insert_of_mem hi1]
      · by_cases hi2 : i = ih
        · subst hi2; simp [hi1]
        · simp [hi1, hi2]
    have h2 : ∑ a : ∀ i, A i, (μ.patch μ' S_sub).jointProb s a *
          G.maQValue β hG μ S_sub s a =
        ∑ b : ∀ i, A i, (μ.patch μ' S_sub).jointProb s b * G.mvQValue β hG μ s b := by
      conv_lhs => simp only [JointPolicy.jointProb_patch]
      exact sum_prod_mul_maQValue G β hG μ μ' S_sub s (fun i ↦ μ i s)
        (fun i _ ↦ (μ i).sum_eq_one s)
    rw [h1, hpatch_idem, h2, sub_self]

/-- Prefix telescoping identity for multi-agent advantage decomposition. -/
lemma TeamStochasticGame.sum_maAdv_take_eq (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (order : List ι) (n : ℕ) (hn : n ≤ order.length) (s : S) (a : ∀ i, A i) :
    ∑ k : Fin n, G.maAdv β hG μ (order.take k).toFinset (order[k.1]'(lt_of_lt_of_le k.isLt hn))
        s a =
      G.maQValue β hG μ (order.take n).toFinset s a - G.mvValue β hG μ s := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hm : m ≤ order.length := Nat.le_of_succ_le hn
    have hmlt : m < order.length := hn
    rw [Fin.sum_univ_castSucc]
    have hprev :
        ∑ k : Fin m, G.maAdv β hG μ (order.take (k.castSucc : Fin (m + 1))).toFinset
            (order[(k.castSucc : Fin (m + 1)).1]'(lt_of_lt_of_le k.castSucc.isLt hn)) s a =
          G.maQValue β hG μ (order.take m).toFinset s a - G.mvValue β hG μ s := by
      simpa [Fin.val_castSucc] using ih hm
    have htake : (order.take (m + 1)).toFinset =
        insert (order[m]'hmlt) (order.take m).toFinset := by
      rw [List.take_add_one, List.getElem?_eq_getElem hmlt, Option.toList_some,
        List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.union_comm, Finset.insert_eq]
    have hlast : G.maAdv β hG μ (order.take (Fin.last m)).toFinset
        (order[(Fin.last m).1]'(lt_of_lt_of_le (Fin.last m).isLt hn)) s a =
        G.maQValue β hG μ (order.take (m + 1)).toFinset s a -
          G.maQValue β hG μ (order.take m).toFinset s a := by
      simp only [Fin.val_last, G.maAdv_def, htake]
    rw [hprev, hlast]
    ring

/-- Accumulated multi-agent advantage along an ordered list `order` equals
$Q_{f, \mathrm{order}}^{\bm{\mu}}(s, \bm{a}) - V_f^{\bm{\mu}}(s)$. -/
theorem TeamStochasticGame.sum_maAdv_eq (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (order : List ι) (s : S) (a : ∀ i, A i) :
    ∑ k : Fin order.length, G.maAdv β hG μ (order.take k).toFinset order[k.1] s a =
      G.maQValue β hG μ order.toFinset s a - G.mvValue β hG μ s := by
  simpa [List.take_length] using G.sum_maAdv_take_eq β hG μ order order.length le_rfl s a

/-- Full-agent advantage decomposition: when `order` contains every agent, the sum of sequential
multi-agent advantages equals $A_f^{\bm{\mu}}(s, \bm{a})$. -/
theorem TeamStochasticGame.sum_maAdv_eq_mvAdv (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (order : List ι) (hmem : ∀ i : ι, i ∈ order)
    (s : S) (a : ∀ i, A i) :
    ∑ k : Fin order.length, G.maAdv β hG μ (order.take k).toFinset order[k.1] s a =
      G.mvAdv β hG μ s a := by
  have huniv : order.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr fun i ↦ List.mem_toFinset.mpr (hmem i)
  rw [G.sum_maAdv_eq, huniv, G.maQValue_univ, G.mvAdv_def]

/-- Multi-agent decomposition of the first term in the performance difference formula. -/
theorem TeamStochasticGame.expected_mvAdv_eq_sum_maAdv (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (order : List ι) (hmem : ∀ i : ι, i ∈ order) :
    (∑ s : S, G.stationary hG μ' s *
        ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a) =
      ∑ s : S, G.stationary hG μ' s *
        ∑ a : ∀ i, A i, μ'.jointProb s a *
          ∑ k : Fin order.length, G.maAdv β hG μ (order.take k).toFinset order[k.1] s a := by
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_)
  rw [G.sum_maAdv_eq_mvAdv β hG μ order hmem s a]

/-- Importance-sampling estimator for the expected multi-agent advantage of agent `ih`, under
support inclusion of `μ'` on `S_sub` and `μhat` on `ih` with respect to `μ`. -/
theorem TeamStochasticGame.expected_maAdv_eq_importance_sampled (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (S_sub : Finset ι) {ih : ι} (hih : ih ∉ S_sub)
    (μhat : AgentPolicy S (A ih)) (s : S)
    (hsupp_sub : ∀ i ∈ S_sub, ∀ ai : A i, μ i s ai = 0 → μ' i s ai = 0)
    (hsupp_ih : ∀ ai : A ih, μ ih s ai = 0 → μhat s ai = 0) :
    ∑ a : ∀ i, A i, ((μ.patch μ' S_sub).update ih μhat).jointProb s a *
        G.maAdv β hG μ S_sub ih s a =
      ∑ a : ∀ i, A i, μ.jointProb s a *
        ((μhat s (a ih) / μ ih s (a ih) - 1) *
          ((∏ i ∈ S_sub, μ' i s (a i)) / (∏ i ∈ S_sub, μ i s (a i))) *
          G.mvAdv β hG μ s a) := by
  let q₁ : JointPolicy ι S A := (μ.patch μ' S_sub).update ih μhat
  let q₂ : JointPolicy ι S A := μ.patch μ' S_sub
  have hL : ∑ a : ∀ i, A i, q₁.jointProb s a * G.maAdv β hG μ S_sub ih s a =
      ∑ b : ∀ i, A i, (q₁.jointProb s b - q₂.jointProb s b) * G.mvAdv β hG μ s b := by
    simp_rw [G.maAdv_def, mul_sub, Finset.sum_sub_distrib]
    have hq₁_split (a : ∀ i, A i) : q₁.jointProb s a =
        (∏ i ∈ insert ih S_sub, q₁ i s (a i)) * (∏ i ∈ (insert ih S_sub)ᶜ, μ i s (a i)) := by
      rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl (insert ih S_sub)]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hni : i ≠ ih := fun h ↦ (Finset.mem_compl.mp hi) (h ▸ Finset.mem_insert_self ih S_sub)
      have hns : i ∉ S_sub := fun h ↦ (Finset.mem_compl.mp hi) (Finset.mem_insert_of_mem h)
      simp [q₁, JointPolicy.update_apply_ne _ hni, hns]
    have hsum1 : ∑ a : ∀ i, A i, q₁.jointProb s a * G.maQValue β hG μ (insert ih S_sub) s a =
        ∑ b : ∀ i, A i, q₁.jointProb s b * G.mvQValue β hG μ s b := by
      have hpatch1 : μ.patch q₁ (insert ih S_sub) = q₁ := by
        ext i s' a'
        by_cases hi : i ∈ insert ih S_sub
        · simp [hi]
        · have hni : i ≠ ih := fun h ↦ hi (h ▸ Finset.mem_insert_self ih S_sub)
          have hns : i ∉ S_sub := fun h ↦ hi (Finset.mem_insert_of_mem h)
          simp [hi, q₁, JointPolicy.update_apply_ne _ hni, hns]
      conv_lhs => simp only [hq₁_split]
      rw [sum_prod_mul_maQValue G β hG μ q₁ (insert ih S_sub) s (fun i ↦ μ i s)
        (fun i _ ↦ (μ i).sum_eq_one s), hpatch1]
    have hq₂_split (a : ∀ i, A i) : q₁.jointProb s a =
        (∏ i ∈ S_sub, μ' i s (a i)) *
          (∏ i ∈ S_subᶜ, (if i = ih then μhat s (a ih) else μ i s (a i))) := by
      rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl S_sub]
      congr 1
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hni : i ≠ ih := fun h ↦ hih (h ▸ hi)
        simp [q₁, JointPolicy.update_apply_ne _ hni, hi]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hns : i ∉ S_sub := Finset.mem_compl.mp hi
        by_cases h_eq : i = ih
        · subst h_eq; simp [q₁]
        · simp [h_eq, q₁, hns]
    have hsum2 : ∑ a : ∀ i, A i, q₁.jointProb s a * G.maQValue β hG μ S_sub s a =
        ∑ b : ∀ i, A i, q₂.jointProb s b * G.mvQValue β hG μ s b := by
      let w : ∀ i, A i → ℝ := fun i ai ↦ if h : i = ih then μhat s (h ▸ ai) else μ i s ai
      have hw (i : ι) : ∑ x : A i, w i x = 1 := by
        by_cases h_eq : i = ih
        · subst h_eq; simp [w]
        · simp [w, h_eq]
      have hq₂_split' (a : ∀ i, A i) : q₁.jointProb s a =
          (∏ i ∈ S_sub, μ' i s (a i)) * (∏ i ∈ S_subᶜ, w i (a i)) := by
        rw [hq₂_split]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases h_eq : i = ih
        · subst h_eq; simp [w]
        · simp [w, h_eq]
      simp_rw [hq₂_split']
      exact sum_prod_mul_maQValue G β hG μ μ' S_sub s w fun i _ ↦ hw i
    rw [hsum1, hsum2]
    simp_rw [G.mvAdv_def, sub_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      q₁.sum_jointProb_eq_one s, q₂.sum_jointProb_eq_one s, one_mul]
    ring
  rw [hL]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← mul_assoc]
  congr 1
  have hμ_fac : μ.jointProb s a =
      μ ih s (a ih) * (∏ i ∈ S_sub, μ i s (a i)) * (∏ i ∈ (insert ih S_sub)ᶜ, μ i s (a i)) := by
    rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl (insert ih S_sub),
      Finset.prod_insert hih]
  have hq₁_fac : q₁.jointProb s a =
      μhat s (a ih) * (∏ i ∈ S_sub, μ' i s (a i)) * (∏ i ∈ (insert ih S_sub)ᶜ, μ i s (a i)) := by
    rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl (insert ih S_sub),
      Finset.prod_insert hih]
    congr 1
    · congr 1
      · simp [q₁]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hni : i ≠ ih := fun h ↦ hih (h ▸ hi)
        simp [q₁, JointPolicy.update_apply_ne _ hni, hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hni : i ≠ ih := fun h ↦ (Finset.mem_compl.mp hi) (h ▸ Finset.mem_insert_self ih S_sub)
      have hns : i ∉ S_sub := fun h ↦ (Finset.mem_compl.mp hi) (Finset.mem_insert_of_mem h)
      simp [q₁, JointPolicy.update_apply_ne _ hni, hns]
  have hq₂_fac : q₂.jointProb s a =
      μ ih s (a ih) * (∏ i ∈ S_sub, μ' i s (a i)) * (∏ i ∈ (insert ih S_sub)ᶜ, μ i s (a i)) := by
    rw [JointPolicy.jointProb_apply, ← Finset.prod_mul_prod_compl (insert ih S_sub),
      Finset.prod_insert hih]
    congr 1
    · congr 1
      · simp [q₂, hih]
      · refine Finset.prod_congr rfl fun i hi ↦ by simp [q₂, hi]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hns : i ∉ S_sub := fun h ↦ (Finset.mem_compl.mp hi) (Finset.mem_insert_of_mem h)
      simp [q₂, hns]
  rw [hq₁_fac, hq₂_fac, hμ_fac]
  by_cases hprod0 : ∏ i ∈ S_sub, μ i s (a i) = 0
  · obtain ⟨i₀, hi₀, hμ0⟩ := Finset.prod_eq_zero_iff.mp hprod0
    have hμ'0 : μ' i₀ s (a i₀) = 0 := hsupp_sub i₀ hi₀ (a i₀) hμ0
    have hprod'0 : ∏ i ∈ S_sub, μ' i s (a i) = 0 := Finset.prod_eq_zero hi₀ hμ'0
    simp [hprod0, hprod'0]
  · by_cases hih0 : μ ih s (a ih) = 0
    · have hhat0 : μhat s (a ih) = 0 := hsupp_ih (a ih) hih0
      simp [hih0, hhat0]
    · field_simp [hprod0, hih0]

end MultiAgentAdvantage

/-! ### Part 2: Policy Measures, Total Variation, and KL Tensorization -/

section MeasuresAndDivergences

/-- Probability measure on `B` induced by an individual policy `ν` at state `s`. -/
noncomputable def agentPolicyMeasure {S B : Type*} [Fintype B] [MeasurableSpace B]
    (ν : AgentPolicy S B) (s : S) : Measure B :=
  ∑ b : B, ENNReal.ofReal (ν s b) • Measure.dirac b

lemma agentPolicyMeasure_def {S B : Type*} [Fintype B] [MeasurableSpace B]
    (ν : AgentPolicy S B) (s : S) :
    agentPolicyMeasure ν s = ∑ b : B, ENNReal.ofReal (ν s b) • Measure.dirac b :=
  rfl

lemma agentPolicyMeasure_apply {S B : Type*} [Fintype B] [MeasurableSpace B]
    (ν : AgentPolicy S B) (s : S) (T : Set B) :
    agentPolicyMeasure ν s T = ∑ b : B, ENNReal.ofReal (ν s b) * Measure.dirac b T := by
  rw [agentPolicyMeasure_def]
  simp [smul_eq_mul]

/-- `agentPolicyMeasure ν s` is a probability measure on `B` at every state `s`. -/
instance isProbabilityMeasure_agentPolicyMeasure {S B : Type*} [Fintype B] [MeasurableSpace B]
    (ν : AgentPolicy S B) (s : S) : IsProbabilityMeasure (agentPolicyMeasure ν s) := by
  constructor
  rw [agentPolicyMeasure_apply]
  simp only [Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ ↦ ν.nonneg s b), ν.sum_eq_one s, ENNReal.ofReal_one]

@[simp]
lemma agentPolicyMeasure_real_singleton {S B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] (ν : AgentPolicy S B) (s : S) (b : B) :
    (agentPolicyMeasure ν s).real {b} = ν s b := by
  classical
  rw [measureReal_def, agentPolicyMeasure_apply]
  have hterm (x : B) :
      ENNReal.ofReal (ν s x) * Measure.dirac x ({b} : Set B) =
        if x = b then ENNReal.ofReal (ν s b) else 0 := by
    by_cases hxb : x = b
    · subst hxb; simp
    · simp [hxb]
  simp_rw [hterm]
  simp [ENNReal.toReal_ofReal (ν.nonneg s b)]

/-- Product probability measure on `∀ i, A i` induced by a joint policy `μ` at state `s`. -/
noncomputable def jointPolicyMeasure {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] (μ : JointPolicy ι S A) (s : S) :
    Measure (∀ i, A i) :=
  Measure.pi fun i ↦ agentPolicyMeasure (μ i) s

lemma jointPolicyMeasure_def {ι S : Type*} [Fintype ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, MeasurableSpace (A i)] (μ : JointPolicy ι S A) (s : S) :
    jointPolicyMeasure μ s = Measure.pi fun i ↦ agentPolicyMeasure (μ i) s :=
  rfl

/-- `jointPolicyMeasure μ s` is a probability measure on the joint action space `∀ i, A i`. -/
instance isProbabilityMeasure_jointPolicyMeasure {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] (μ : JointPolicy ι S A) (s : S) :
    IsProbabilityMeasure (jointPolicyMeasure μ s) := by
  rw [jointPolicyMeasure_def]; infer_instance

@[simp]
lemma jointPolicyMeasure_real_singleton {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (μ : JointPolicy ι S A) (s : S) (a : ∀ i, A i) :
    (jointPolicyMeasure μ s).real {a} = μ.jointProb s a := by
  rw [jointPolicyMeasure_def, measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod,
    JointPolicy.jointProb_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← measureReal_def, agentPolicyMeasure_real_singleton]

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (e : α ≃ᵐ β) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have hμ : (μ.map e).map e.symm = μ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have hν : (ν.map e).map e.symm = ν := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  calc klDiv μ ν = klDiv ((μ.map e).map e.symm) ((ν.map e).map e.symm) := by rw [hμ, hν]
    _ ≤ klDiv (μ.map e) (ν.map e) := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

private lemma klDiv_pi_fin_eq_sum :
    ∀ (n : ℕ) {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
      (P Q : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
      [∀ i, IsProbabilityMeasure (Q i)],
      klDiv (Measure.pi P) (Measure.pi Q) = ∑ i : Fin n, klDiv (P i) (Q i)
  | 0, X, _, P, Q, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    rw [Measure.pi_of_empty P, Measure.pi_of_empty Q, klDiv_self]
  | n + 1, X, _, P, Q, _, _ => by
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have hmP : (Measure.pi P).map e =
        (P 0).prod (Measure.pi fun j : Fin n ↦ P (Fin.succAbove 0 j)) :=
      (measurePreserving_piFinSuccAbove P 0).map_eq
    have hmQ : (Measure.pi Q).map e =
        (Q 0).prod (Measure.pi fun j : Fin n ↦ Q (Fin.succAbove 0 j)) :=
      (measurePreserving_piFinSuccAbove Q 0).map_eq
    rw [← klDiv_map_measurableEquiv e (Measure.pi P) (Measure.pi Q), hmP, hmQ,
      TauCeti.klDiv_prod_prod, klDiv_pi_fin_eq_sum n (fun j ↦ P (Fin.succAbove 0 j))
        (fun j ↦ Q (Fin.succAbove 0 j)), Fin.sum_univ_succ]
    rfl

private lemma klDiv_pi_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (P Q : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (P i)] [∀ i, IsProbabilityMeasure (Q i)] :
    klDiv (Measure.pi P) (Measure.pi Q) = ∑ i : ι, klDiv (P i) (Q i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let φ := MeasurableEquiv.piCongrLeft X e
  have hmP : (Measure.pi fun k ↦ P (e k)).map φ = Measure.pi P :=
    (measurePreserving_piCongrLeft P e).map_eq
  have hmQ : (Measure.pi fun k ↦ Q (e k)).map φ = Measure.pi Q :=
    (measurePreserving_piCongrLeft Q e).map_eq
  rw [← hmP, ← hmQ, klDiv_map_measurableEquiv φ, klDiv_pi_fin_eq_sum]
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

/-- Tensorization of relative entropy for product policy measures on `∀ i, A i`:
$D_{\mathrm{KL}}(\bm{\mu}'(\cdot \mid s) \,\|\, \bm{\mu}(\cdot \mid s)) =
\sum_{i} D_{\mathrm{KL}}(\mu'_i(\cdot \mid s) \,\|\, \mu_i(\cdot \mid s))$. -/
theorem klDiv_jointPolicyMeasure {ι S : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, MeasurableSpace (A i)]
    (μ' μ : JointPolicy ι S A) (s : S) :
    klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s) =
      ∑ i : ι, klDiv (agentPolicyMeasure (μ' i) s) (agentPolicyMeasure (μ i) s) := by
  rw [jointPolicyMeasure_def, jointPolicyMeasure_def]
  exact klDiv_pi_eq_sum (fun i ↦ agentPolicyMeasure (μ' i) s)
    (fun i ↦ agentPolicyMeasure (μ i) s)

private lemma measurableSpace_eq_top_of_finite {B : Type*} [Finite B]
    (m : MeasurableSpace B) [MeasurableSingletonClass B] : m = ⊤ := by
  ext s
  exact ⟨fun _ ↦ trivial, fun _ ↦ (Set.toFinite s).measurableSet⟩

private lemma agentPolicyMeasure_ac_of_support {S B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {ν' ν : AgentPolicy S B} {s : S}
    (hsupp : ∀ b : B, ν s b = 0 → ν' s b = 0) :
    agentPolicyMeasure ν' s ≪ agentPolicyMeasure ν s := by
  refine Measure.AbsolutelyContinuous.mk fun T _ hT ↦ ?_
  rw [← Set.Finite.coe_toFinset (Set.toFinite T), ← sum_measure_singleton]
  refine Finset.sum_eq_zero fun b hb ↦ ?_
  have hbT : b ∈ T := (Set.toFinite T).mem_toFinset.mp hb
  have hν_sing : agentPolicyMeasure ν s {b} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hbT) hT
  have hν_real : ν s b = 0 := by
    rw [← agentPolicyMeasure_real_singleton ν s b, measureReal_def, hν_sing, ENNReal.toReal_zero]
  have hν'_real : (agentPolicyMeasure ν' s).real {b} = 0 := by
    rw [agentPolicyMeasure_real_singleton, hsupp b hν_real]
  exact ((ENNReal.toReal_eq_zero_iff _).mp hν'_real).resolve_right (measure_ne_top _ _)

private lemma klDiv_agentPolicyMeasure_ne_top {S B : Type*} [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] {ν' ν : AgentPolicy S B} {s : S}
    (hsupp : ∀ b : B, ν s b = 0 → ν' s b = 0) :
    klDiv (agentPolicyMeasure ν' s) (agentPolicyMeasure ν s) ≠ ⊤ :=
  klDiv_ne_top (agentPolicyMeasure_ac_of_support hsupp) Integrable.of_finite

/-- Per-agent KL divergence $D_{\mathrm{KL}}(\nu'(\cdot \mid s) \,\|\, \nu(\cdot \mid s))$ in
`ℝ≥0∞`, canonically independent of measurable structure on the finite action space. -/
noncomputable def agentPolicyKL {S B : Type*} [Fintype B] (ν' ν : AgentPolicy S B) (s : S) :
    ℝ≥0∞ :=
  let _ : MeasurableSpace B := ⊤
  klDiv (agentPolicyMeasure ν' s) (agentPolicyMeasure ν s)

lemma agentPolicyKL_def {S B : Type*} [Fintype B] (ν' ν : AgentPolicy S B) (s : S) :
    agentPolicyKL ν' ν s =
      let _ : MeasurableSpace B := ⊤
      klDiv (agentPolicyMeasure ν' s) (agentPolicyMeasure ν s) :=
  rfl

lemma agentPolicyKL_eq_of_measurable {S B : Type*} [Fintype B] [mB : MeasurableSpace B]
    [MeasurableSingletonClass B] (ν' ν : AgentPolicy S B) (s : S) :
    agentPolicyKL ν' ν s = klDiv (agentPolicyMeasure ν' s) (agentPolicyMeasure ν s) := by
  obtain rfl : mB = ⊤ := measurableSpace_eq_top_of_finite mB
  rfl

@[simp]
lemma agentPolicyKL_self {S B : Type*} [Fintype B] (ν : AgentPolicy S B) (s : S) :
    agentPolicyKL ν ν s = 0 := by
  rw [agentPolicyKL_def]; exact klDiv_self _

lemma agentPolicyKL_ne_top_of_support {S B : Type*} [Fintype B] {ν' ν : AgentPolicy S B}
    {s : S} (hsupp : ∀ b : B, ν s b = 0 → ν' s b = 0) :
    agentPolicyKL ν' ν s ≠ ⊤ := by
  let _ : MeasurableSpace B := ⊤
  have hdisc : DiscreteMeasurableSpace B := ⟨fun _ ↦ trivial⟩
  rw [agentPolicyKL_eq_of_measurable]
  exact klDiv_agentPolicyMeasure_ne_top hsupp

/-- `agentPolicyKL ν' ν s` is finite (`≠ ⊤`) if and only if `ν' s` is supported within `ν s`. -/
theorem agentPolicyKL_ne_top_iff {S B : Type*} [Fintype B] (ν' ν : AgentPolicy S B) (s : S) :
    agentPolicyKL ν' ν s ≠ ⊤ ↔ ∀ b : B, ν s b = 0 → ν' s b = 0 := by
  refine ⟨fun hfin b hν0 ↦ ?_, agentPolicyKL_ne_top_of_support⟩
  let _ : MeasurableSpace B := ⊤
  have hdisc : DiscreteMeasurableSpace B := ⟨fun _ ↦ trivial⟩
  rw [agentPolicyKL_eq_of_measurable] at hfin
  have hac := (klDiv_ne_top_iff.mp hfin).1
  have hν_real : (agentPolicyMeasure ν s).real {b} = 0 := by
    rw [agentPolicyMeasure_real_singleton, hν0]
  have hν_meas : agentPolicyMeasure ν s {b} = 0 :=
    ((ENNReal.toReal_eq_zero_iff _).mp hν_real).resolve_right (measure_ne_top _ _)
  have hν'_meas : agentPolicyMeasure ν' s {b} = 0 := hac hν_meas
  rw [← agentPolicyMeasure_real_singleton ν' s b, measureReal_def, hν'_meas, ENNReal.toReal_zero]

section TSGDivergence

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- State-averaged total-variation distance
$D_{\mathrm{TV}}(\bm{\mu}', \bm{\mu}) =
\mathbb{E}_{s \sim \pi^{\bm{\mu}}}[D_{\mathrm{TV}}(\bm{\mu}'(\cdot \mid s) \,\|\,
\bm{\mu}(\cdot \mid s))]$. -/
noncomputable def TeamStochasticGame.avgPolicyTvDist (hG : G.IsErgodic)
    (μ' μ : JointPolicy ι S A) : ℝ :=
  let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
  ∑ s : S, G.stationary hG μ s *
    probTvDist (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)

lemma TeamStochasticGame.avgPolicyTvDist_def (hG : G.IsErgodic) (μ' μ : JointPolicy ι S A) :
    G.avgPolicyTvDist hG μ' μ =
      let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
      ∑ s : S, G.stationary hG μ s *
        probTvDist (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s) :=
  rfl

/-- Explicit finite-sum representation of `avgPolicyTvDist` as half the stationary-weighted $\ell^1$
distance of joint action probabilities. -/
theorem TeamStochasticGame.avgPolicyTvDist_eq_half_sum_abs (hG : G.IsErgodic)
    (μ' μ : JointPolicy ι S A) :
    G.avgPolicyTvDist hG μ' μ =
      ∑ s : S, G.stationary hG μ s *
        ((1 / 2 : ℝ) * ∑ a : ∀ i, A i, |μ'.jointProb s a - μ.jointProb s a|) := by
  let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
  have hdisc : ∀ i, DiscreteMeasurableSpace (A i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  rw [avgPolicyTvDist_def]
  refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
  rw [probTvDist_eq_half_sum_abs]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [jointPolicyMeasure_real_singleton, jointPolicyMeasure_real_singleton]

/-- Equivalence of `avgPolicyTvDist` with any `[MeasurableSpace (A i)]` carrying measurable
singletons. -/
theorem TeamStochasticGame.avgPolicyTvDist_eq_of_measurable
    [mA : ∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (hG : G.IsErgodic) (μ' μ : JointPolicy ι S A) :
    G.avgPolicyTvDist hG μ' μ =
      ∑ s : S, G.stationary hG μ s *
        probTvDist (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s) := by
  have hm : mA = fun _ ↦ ⊤ := funext fun i ↦ measurableSpace_eq_top_of_finite (mA i)
  subst hm
  rfl

lemma TeamStochasticGame.avgPolicyTvDist_nonneg (hG : G.IsErgodic) (μ' μ : JointPolicy ι S A) :
    0 ≤ G.avgPolicyTvDist hG μ' μ := by
  rw [G.avgPolicyTvDist_eq_half_sum_abs]
  exact Finset.sum_nonneg fun s _ ↦ mul_nonneg (G.stationary_nonneg hG μ s)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

@[simp]
lemma TeamStochasticGame.avgPolicyTvDist_self (hG : G.IsErgodic) (μ : JointPolicy ι S A) :
    G.avgPolicyTvDist hG μ μ = 0 := by
  rw [G.avgPolicyTvDist_eq_half_sum_abs]
  simp

/-- Stationary-weighted expected KL divergence for agent `i`:
$\mathbb{E}_{s \sim \pi^{\bm{\mu}}}[D_{\mathrm{KL}}(\mu'_i(\cdot \mid s) \,\|\,
\mu_i(\cdot \mid s))]$. -/
noncomputable def TeamStochasticGame.expectedAgentKL (hG : G.IsErgodic)
    (μ' μ : JointPolicy ι S A) (i : ι) : ℝ :=
  ∑ s : S, G.stationary hG μ s * (agentPolicyKL (μ' i) (μ i) s).toReal

lemma TeamStochasticGame.expectedAgentKL_def (hG : G.IsErgodic) (μ' μ : JointPolicy ι S A)
    (i : ι) :
    G.expectedAgentKL hG μ' μ i =
      ∑ s : S, G.stationary hG μ s * (agentPolicyKL (μ' i) (μ i) s).toReal :=
  rfl

lemma TeamStochasticGame.expectedAgentKL_nonneg (hG : G.IsErgodic) (μ' μ : JointPolicy ι S A)
    (i : ι) : 0 ≤ G.expectedAgentKL hG μ' μ i :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (G.stationary_nonneg hG μ s) ENNReal.toReal_nonneg

@[simp]
lemma TeamStochasticGame.expectedAgentKL_self (hG : G.IsErgodic) (μ : JointPolicy ι S A) (i : ι) :
    G.expectedAgentKL hG μ μ i = 0 := by
  simp [expectedAgentKL_def]

/-- Pinsker + Jensen + KL tensorization bound:
$2 D_{\mathrm{TV}}(\bm{\mu}', \bm{\mu}) \le
\sqrt{2 \sum_i \mathbb{E}_{s \sim \pi^{\bm{\mu}}}[D_{\mathrm{KL}}(\mu'_i(\cdot \mid s) \,\|\,
\mu_i(\cdot \mid s))]}$ under componentwise support inclusion. -/
theorem TeamStochasticGame.two_mul_avgPolicyTvDist_le_sqrt_sum_expectedAgentKL
    (hG : G.IsErgodic) (μ' μ : JointPolicy ι S A)
    (hsupp : ∀ s : S, ∀ i : ι, ∀ a : A i, μ i s a = 0 → μ' i s a = 0) :
    2 * G.avgPolicyTvDist hG μ' μ ≤
      √(2 * ∑ i : ι, G.expectedAgentKL hG μ' μ i) := by
  let _ : ∀ i, MeasurableSpace (A i) := fun _ ↦ ⊤
  have hdisc : ∀ i, DiscreteMeasurableSpace (A i) := fun _ ↦ ⟨fun _ ↦ trivial⟩
  have hfin_agent (s : S) (i : ι) :
      klDiv (agentPolicyMeasure (μ' i) s) (agentPolicyMeasure (μ i) s) ≠ ⊤ :=
    klDiv_agentPolicyMeasure_ne_top (hsupp s i)
  have hfin_joint (s : S) :
      klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s) ≠ ⊤ := by
    rw [klDiv_jointPolicyMeasure]
    exact ENNReal.sum_ne_top.mpr fun i _ ↦ hfin_agent s i
  have hpv (s : S) :
      probTvDist (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s) ≤
        √((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2) :=
    probTvDist_le_sqrt_half_klDiv (hfin_joint s)
  have htv_le : G.avgPolicyTvDist hG μ' μ ≤
      ∑ s : S, G.stationary hG μ s *
        √((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2) := by
    rw [G.avgPolicyTvDist_eq_of_measurable]
    exact Finset.sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (hpv s) (G.stationary_nonneg hG μ s)
  have hjensen :
      ∑ s : S, G.stationary hG μ s *
          √((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2) ≤
        √((∑ s : S, G.stationary hG μ s *
          (klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal) / 2) := by
    let f : S → ℝ := fun s ↦ √(G.stationary hG μ s)
    let g : S → ℝ := fun s ↦
      √(G.stationary hG μ s *
        ((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2))
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) f g
    have hfg (s : S) : f s * g s = G.stationary hG μ s *
        √((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2) := by
      dsimp only [f, g]
      rw [Real.sqrt_mul (G.stationary_nonneg hG μ s), ← mul_assoc,
        Real.mul_self_sqrt (G.stationary_nonneg hG μ s)]
    have hf2 : ∑ s : S, f s ^ 2 = 1 := by
      simp_rw [f, Real.sq_sqrt (G.stationary_nonneg hG μ _), G.sum_stationary_eq_one]
    have hg2 : ∑ s : S, g s ^ 2 = (∑ s : S, G.stationary hG μ s *
        (klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal) / 2 := by
      have hpt (s : S) : g s ^ 2 = G.stationary hG μ s *
          ((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2) :=
        Real.sq_sqrt (mul_nonneg (G.stationary_nonneg hG μ s)
          (div_nonneg ENNReal.toReal_nonneg (by norm_num)))
      simp_rw [hpt, Finset.sum_div, mul_div_assoc']
    simp_rw [hfg] at hcs
    rw [hf2, one_mul, hg2] at hcs
    have hsum_nn : 0 ≤ ∑ s : S, G.stationary hG μ s *
        √((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2) :=
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (G.stationary_nonneg hG μ s) (Real.sqrt_nonneg _)
    calc _ = √((∑ s : S, G.stationary hG μ s *
          √((klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal / 2)) ^ 2) :=
          (Real.sqrt_sq hsum_nn).symm
      _ ≤ _ := Real.sqrt_le_sqrt hcs
  have htensor :
      ∑ s : S, G.stationary hG μ s *
          (klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal =
        ∑ i : ι, G.expectedAgentKL hG μ' μ i := by
    have hpt (s : S) : (klDiv (jointPolicyMeasure μ' s) (jointPolicyMeasure μ s)).toReal =
        ∑ i : ι, (agentPolicyKL (μ' i) (μ i) s).toReal := by
      rw [klDiv_jointPolicyMeasure, ENNReal.toReal_sum (fun i _ ↦ hfin_agent s i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [agentPolicyKL_eq_of_measurable]
    simp_rw [hpt, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ rfl
  have hsqrt_eq : 2 * √((∑ i : ι, G.expectedAgentKL hG μ' μ i) / 2) =
      √(2 * ∑ i : ι, G.expectedAgentKL hG μ' μ i) := by
    have h2 : (2 : ℝ) = √(2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    calc 2 * √((∑ i : ι, G.expectedAgentKL hG μ' μ i) / 2)
        = √(2 ^ 2) * √((∑ i : ι, G.expectedAgentKL hG μ' μ i) / 2) := by rw [← h2]
      _ = √(2 ^ 2 * ((∑ i : ι, G.expectedAgentKL hG μ' μ i) / 2)) :=
          (Real.sqrt_mul (by norm_num) _).symm
      _ = √(2 * ∑ i : ι, G.expectedAgentKL hG μ' μ i) := by congr 1; ring
  have hstep := htv_le.trans hjensen
  rw [htensor] at hstep
  linarith [hstep, hsqrt_eq]

end TSGDivergence

end MeasuresAndDivergences

/-! ### Part 3: Trust-Region Performance Bounds and Sequential Improvement -/

section TrustRegionBounds

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] [DecidableEq S] [Nonempty S]
  {A : ι → Type*} [∀ i, Fintype (A i)] (G : TeamStochasticGame ι S A)

/-- First-order surrogate objective $\mathcal{L}_f^{\bm{\mu}}(\bm{\mu}') =
\mathbb{E}_{s \sim \pi^{\bm{\mu}}, \bm{a} \sim \bm{\mu}'}[A_f^{\bm{\mu}}(s, \bm{a})]$. -/
noncomputable def TeamStochasticGame.mvSurrogateObj (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) : ℝ :=
  ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a

lemma TeamStochasticGame.mvSurrogateObj_def (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    G.mvSurrogateObj β hG μ μ' =
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a :=
  rfl

/-- Average-reward surrogate objective $\mathcal{L}^{\bm{\mu}}(\bm{\mu}')$ (`β = 0` case). -/
noncomputable def TeamStochasticGame.avgSurrogateObj (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) : ℝ :=
  G.mvSurrogateObj 0 hG μ μ'

lemma TeamStochasticGame.avgSurrogateObj_def (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.avgSurrogateObj hG μ μ' =
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.avgAdv hG μ s a :=
  rfl

/-- Worst-state absolute expected surrogate advantage
$\epsilon_f = \max_s |\mathbb{E}_{\bm{a} \sim \bm{\mu}'}[A_f^{\bm{\mu}}(s, \bm{a})]|$. -/
noncomputable def TeamStochasticGame.mvAdvMaxAbs (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun s : S ↦ |∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a|)

lemma TeamStochasticGame.mvAdvMaxAbs_def (β : ℝ) (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.mvAdvMaxAbs β hG μ μ' =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s : S ↦ |∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a|) :=
  rfl

lemma TeamStochasticGame.mvAdvMaxAbs_nonneg (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) : 0 ≤ G.mvAdvMaxAbs β hG μ μ' := by
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact (abs_nonneg _).trans
    (Finset.le_sup' (fun s : S ↦ |∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a|)
      (Finset.mem_univ s₀))

/-- Worst-state absolute expected average-reward advantage $\epsilon_\eta$ (`β = 0` case). -/
noncomputable def TeamStochasticGame.avgAdvMaxAbs (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) : ℝ :=
  G.mvAdvMaxAbs 0 hG μ μ'

lemma TeamStochasticGame.avgAdvMaxAbs_def (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.avgAdvMaxAbs hG μ μ' =
      Finset.univ.sup' Finset.univ_nonempty
        (fun s : S ↦ |∑ a : ∀ i, A i, μ'.jointProb s a * G.avgAdv hG μ s a|) :=
  rfl

lemma TeamStochasticGame.avgAdvMaxAbs_nonneg (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    0 ≤ G.avgAdvMaxAbs hG μ μ' :=
  G.mvAdvMaxAbs_nonneg 0 hG μ μ'

private lemma l1_stationary_sub_le (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    ∑ s : S, |G.stationary hG μ' s - G.stationary hG μ s| ≤
      2 * (G.kemenyMax hG - 1) * G.avgPolicyTvDist hG μ' μ := by
  let _ : MeasurableSpace S := ⊤
  have hSdisc : DiscreteMeasurableSpace S := ⟨fun _ ↦ trivial⟩
  let P := G.transitionMatrix μ
  let P' := G.transitionMatrix μ'
  let π := G.stationary hG μ
  let π' := G.stationary hG μ'
  let hU' := G.isUnichainOf μ'.isProbDist_jointProb (hG μ')
  let hIrr' : P'.IsIrreducible := hG μ'
  let D' := hU'.deviationMatrix
  let κ' := Matrix.rowStochastic.toKernel
    (IsStochasticMatrix.toRowStochastic hU'.isStochasticMatrix)
  let v : S → ℝ := π ᵥ* (P' - P)
  have hπ_one_sub : π ᵥ* (1 - P) = 0 := by
    ext j
    simp only [Matrix.vecMul_sub, Matrix.vecMul_one, Pi.sub_apply, Pi.zero_apply]
    exact sub_eq_zero.mpr (congrFun (G.isStationaryMeasure_stationary hG μ) j).symm
  have hv_eq : v = -(π ᵥ* (1 - P')) := by
    have hmat : P' - P = (1 - P) - (1 - P') := by abel
    dsimp only [v]
    rw [hmat, Matrix.vecMul_sub, hπ_one_sub, zero_sub]
  have hvD : v ᵥ* D' = π' - π := by
    have hπ_statMat : π ᵥ* hU'.stationaryMatrix = π' := by
      ext j
      simp only [Matrix.vecMul, dotProduct, Matrix.IsUnichain.stationaryMatrix_apply,
        ← Finset.sum_mul, show ∑ s : S, π s = 1 from G.sum_stationary_eq_one hG μ, one_mul]
      rfl
    have hmul : (1 - P') * D' = 1 - hU'.stationaryMatrix := hU'.one_sub_mul_deviationMatrix
    rw [hv_eq, Matrix.neg_vecMul, Matrix.vecMul_vecMul, hmul,
      Matrix.vecMul_sub, Matrix.vecMul_one, hπ_statMat]
    ext j; simp only [Pi.neg_apply, Pi.sub_apply]; ring
  have hv_sum : ∑ i : S, v i = 0 := by
    have hrow (s : S) : ∑ j : S, (P' s j - P s j) = 0 := by
      rw [Finset.sum_sub_distrib, (G.isStochasticMatrix_transitionMatrix μ').row_sum s,
        (G.isStochasticMatrix_transitionMatrix μ).row_sum s, sub_self]
    simp only [v, Matrix.vecMul, dotProduct, Matrix.sub_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    simp_rw [← Finset.mul_sum, hrow s, mul_zero]
  have hD_hit (i j : S) : D' i j = D' j j - (κ'.meanHittingTime i j).toReal * π' j := by
    have hj : j ∈ hU'.uniqueClosedClass := hIrr'.uniqueClosedClass_eq_univ hU' ▸ Set.mem_univ j
    have hhit := hU'.toReal_meanHittingTime_eq_deviationMatrix i hj
    have hπ'j : 0 < π' j := G.stationary_pos hG μ' j
    change (κ'.meanHittingTime i j).toReal = (D' j j - D' i j) / π' j at hhit
    rw [hhit, div_mul_cancel₀ _ hπ'j.ne']
    ring
  have hπ_diff_eq (j : S) :
      π' j - π j = - ∑ i : S, v i * ((κ'.meanHittingTime i j).toReal * π' j) := by
    have hj := congrFun hvD j
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply] at hj
    have hsum_d : ∑ i : S, v i * D' i j =
        ∑ i : S, v i * (D' j j - (κ'.meanHittingTime i j).toReal * π' j) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hD_hit i j]
    rw [← hj, hsum_d]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv_sum, zero_mul, zero_sub]
  have hhit_l1 : ∑ j : S, |π' j - π j| ≤ hU'.kemenyConstant * ∑ i : S, |v i| := by
    calc ∑ j : S, |π' j - π j|
        = ∑ j : S, |∑ i : S, v i * ((κ'.meanHittingTime i j).toReal * π' j)| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hπ_diff_eq j, abs_neg]
      _ ≤ ∑ j : S, ∑ i : S, |v i| * ((κ'.meanHittingTime i j).toReal * π' j) := by
          refine Finset.sum_le_sum fun j _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul,
            abs_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (G.stationary_nonneg hG μ' j))]
      _ = ∑ i : S, |v i| * ∑ j : S, (κ'.meanHittingTime i j).toReal * π' j := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : S, |v i| * hU'.kemenyConstant := by
          refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
          exact hU'.sum_toReal_meanHittingTime_mul_stationary_of_isIrreducible hIrr' i
      _ = hU'.kemenyConstant * ∑ i : S, |v i| := by rw [← Finset.sum_mul, mul_comm]
  have hk_le : hU'.kemenyConstant ≤ G.kemenyMax hG - 1 := by
    rw [← G.kemenyConstant_sub_one_eq hG μ']
    exact sub_le_sub_right (G.kemenyConstant_le_kemenyMax hG μ') 1
  have hv_l1 : ∑ i : S, |v i| ≤ 2 * G.avgPolicyTvDist hG μ' μ := by
    have h1 : ∑ i : S, |v i| ≤ ∑ s : S, π s * ∑ i : S, |P' s i - P s i| := by
      calc ∑ i : S, |v i|
          = ∑ i : S, |∑ s : S, π s * (P' s i - P s i)| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp [v, Matrix.vecMul, dotProduct]
        _ ≤ ∑ i : S, ∑ s : S, π s * |P' s i - P s i| := by
            refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (G.stationary_nonneg hG μ s)]
        _ = ∑ s : S, π s * ∑ i : S, |P' s i - P s i| := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun s _ ↦ (Finset.mul_sum _ _ _).symm
    have h2 (s : S) : ∑ i : S, |P' s i - P s i| ≤
        ∑ a : ∀ k, A k, |μ'.jointProb s a - μ.jointProb s a| := by
      calc ∑ i : S, |P' s i - P s i|
          = ∑ i : S,
              |∑ a : ∀ k, A k, (μ'.jointProb s a - μ.jointProb s a) * G.transition s a i| := by
            refine Finset.sum_congr rfl fun i _ ↦ congrArg abs ?_
            simp_rw [P', P, G.transitionMatrix_apply, sub_mul, Finset.sum_sub_distrib]
        _ ≤ ∑ i : S, ∑ a : ∀ k, A k, |μ'.jointProb s a - μ.jointProb s a| * G.transition s a i := by
            refine Finset.sum_le_sum fun i _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ((G.isProbDist_transition s a).nonneg i)]
        _ = ∑ a : ∀ k, A k, |μ'.jointProb s a - μ.jointProb s a| * ∑ i : S, G.transition s a i := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ (Finset.mul_sum _ _ _).symm
        _ = ∑ a : ∀ k, A k, |μ'.jointProb s a - μ.jointProb s a| := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [(G.isProbDist_transition s a).sum_eq_one, mul_one]
    calc ∑ i : S, |v i|
        ≤ ∑ s : S, π s * ∑ i : S, |P' s i - P s i| := h1
      _ ≤ ∑ s : S, π s * ∑ a : ∀ k, A k, |μ'.jointProb s a - μ.jointProb s a| :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (h2 s) (G.stationary_nonneg hG μ s)
      _ = 2 * G.avgPolicyTvDist hG μ' μ := by
          rw [G.avgPolicyTvDist_eq_half_sum_abs, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          ring
  have hv_nn : 0 ≤ ∑ i : S, |v i| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hk_nn : 0 ≤ G.kemenyMax hG - 1 :=
    (hU'.kemenyConstant_nonneg_of_isIrreducible hIrr').trans hk_le
  calc ∑ s : S, |π' s - π s|
      ≤ hU'.kemenyConstant * ∑ i : S, |v i| := hhit_l1
    _ ≤ (G.kemenyMax hG - 1) * ∑ i : S, |v i| := mul_le_mul_of_nonneg_right hk_le hv_nn
    _ ≤ (G.kemenyMax hG - 1) * (2 * G.avgPolicyTvDist hG μ' μ) :=
        mul_le_mul_of_nonneg_left hv_l1 hk_nn
    _ = 2 * (G.kemenyMax hG - 1) * G.avgPolicyTvDist hG μ' μ := by ring

/-- Two-sided bound between the $\pi^{\bm{\mu}'}$-weighted and $\pi^{\bm{\mu}}$-weighted expected
surrogate advantage functions. -/
theorem TeamStochasticGame.abs_expected_mvAdv_diff_le (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    |(∑ s : S, G.stationary hG μ' s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a) -
        G.mvSurrogateObj β hG μ μ'| ≤
      2 * (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' * G.avgPolicyTvDist hG μ' μ := by
  have heq :
      (∑ s : S, G.stationary hG μ' s * ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a) -
          G.mvSurrogateObj β hG μ μ' =
        ∑ s : S, (G.stationary hG μ' s - G.stationary hG μ s) *
          ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a := by
    rw [mvSurrogateObj_def, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  rw [heq]
  calc |∑ s : S, (G.stationary hG μ' s - G.stationary hG μ s) *
          ∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a|
      ≤ ∑ s : S, |G.stationary hG μ' s - G.stationary hG μ s| *
          |∑ a : ∀ i, A i, μ'.jointProb s a * G.mvAdv β hG μ s a| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        exact Finset.sum_congr rfl fun s _ ↦ abs_mul _ _
    _ ≤ ∑ s : S, |G.stationary hG μ' s - G.stationary hG μ s| * G.mvAdvMaxAbs β hG μ μ' := by
        refine Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact Finset.le_sup'
          (fun s' : S ↦ |∑ a : ∀ i, A i, μ'.jointProb s' a * G.mvAdv β hG μ s' a|)
          (Finset.mem_univ s)
    _ = G.mvAdvMaxAbs β hG μ μ' * ∑ s : S, |G.stationary hG μ' s - G.stationary hG μ s| := by
        rw [← Finset.sum_mul, mul_comm]
    _ ≤ G.mvAdvMaxAbs β hG μ μ' * (2 * (G.kemenyMax hG - 1) * G.avgPolicyTvDist hG μ' μ) :=
        mul_le_mul_of_nonneg_left (l1_stationary_sub_le G hG μ μ') (G.mvAdvMaxAbs_nonneg β hG μ μ')
    _ = 2 * (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' * G.avgPolicyTvDist hG μ' μ := by ring

/-- Two-sided average-reward trust-region bound:
$|\eta^{\bm{\mu}'} - \eta^{\bm{\mu}} - \mathcal{L}^{\bm{\mu}}(\bm{\mu}')| \le
2(\kappa^* - 1) \epsilon_\eta D_{\mathrm{TV}}(\bm{\mu}', \bm{\mu})$. -/
theorem TeamStochasticGame.abs_avgReward_sub_avgSurrogateObj_le (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    |G.avgReward hG μ' - G.avgReward hG μ - G.avgSurrogateObj hG μ μ'| ≤
      2 * (G.kemenyMax hG - 1) * G.avgAdvMaxAbs hG μ μ' * G.avgPolicyTvDist hG μ' μ := by
  rw [G.avgReward_difference hG μ μ']
  exact G.abs_expected_mvAdv_diff_le 0 hG μ μ'

/-- Average-reward trust-region lower bound:
$\eta^{\bm{\mu}'} - \eta^{\bm{\mu}} \ge \mathcal{L}^{\bm{\mu}}(\bm{\mu}') -
2(\kappa^* - 1) \epsilon_\eta D_{\mathrm{TV}}(\bm{\mu}', \bm{\mu})$. -/
theorem TeamStochasticGame.avgReward_trustRegion_lower (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) :
    G.avgSurrogateObj hG μ μ' -
        2 * (G.kemenyMax hG - 1) * G.avgAdvMaxAbs hG μ μ' * G.avgPolicyTvDist hG μ' μ ≤
      G.avgReward hG μ' - G.avgReward hG μ := by
  linarith [(abs_sub_le_iff.mp (G.abs_avgReward_sub_avgSurrogateObj_le hG μ μ')).2]

/-- Trust-region lower bound magnitude $H$ on the mean-reward shift
$|\eta^{\bm{\mu}'} - \eta^{\bm{\mu}}|$. -/
noncomputable def TeamStochasticGame.mvTrustRegionMargin (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) : ℝ :=
  max 0 (max
    (G.avgSurrogateObj hG μ μ' -
      2 * (G.kemenyMax hG - 1) * G.avgAdvMaxAbs hG μ μ' * G.avgPolicyTvDist hG μ' μ)
    (-G.avgSurrogateObj hG μ μ' -
      2 * (G.kemenyMax hG - 1) * G.avgAdvMaxAbs hG μ μ' * G.avgPolicyTvDist hG μ' μ))

lemma TeamStochasticGame.mvTrustRegionMargin_def (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    G.mvTrustRegionMargin hG μ μ' =
      max 0 (max
        (G.avgSurrogateObj hG μ μ' -
          2 * (G.kemenyMax hG - 1) * G.avgAdvMaxAbs hG μ μ' * G.avgPolicyTvDist hG μ' μ)
        (-G.avgSurrogateObj hG μ μ' -
          2 * (G.kemenyMax hG - 1) * G.avgAdvMaxAbs hG μ μ' * G.avgPolicyTvDist hG μ' μ)) :=
  rfl

lemma TeamStochasticGame.mvTrustRegionMargin_nonneg (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A) :
    0 ≤ G.mvTrustRegionMargin hG μ μ' :=
  le_max_left _ _

/-- Mean-variance trust-region performance lower bound:
$J(\bm{\mu}') - J(\bm{\mu}) \ge \mathcal{L}_f^{\bm{\mu}}(\bm{\mu}') -
2(\kappa^* - 1)\epsilon_f D_{\mathrm{TV}}(\bm{\mu}', \bm{\mu}) + \beta H^2$. -/
theorem TeamStochasticGame.mvPerf_trustRegion_lower (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (hβ : 0 ≤ β) :
    G.mvSurrogateObj β hG μ μ' -
        2 * (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' * G.avgPolicyTvDist hG μ' μ +
        β * G.mvTrustRegionMargin hG μ μ' ^ 2 ≤
      G.mvPerf β hG μ' - G.mvPerf β hG μ := by
  have hdiff := G.mvPerf_difference β hG μ μ'
  have h1 := (abs_sub_le_iff.mp (G.abs_expected_mvAdv_diff_le β hG μ μ')).2
  have hη := abs_sub_le_iff.mp (G.abs_avgReward_sub_avgSurrogateObj_le hG μ μ')
  have hH_le_abs : G.mvTrustRegionMargin hG μ μ' ≤ |G.avgReward hG μ' - G.avgReward hG μ| := by
    rw [mvTrustRegionMargin_def]
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (by linarith [hη.2] : _ ≤ G.avgReward hG μ' - G.avgReward hG μ).trans (le_abs_self _)
    · exact (by linarith [hη.1] : _ ≤ -(G.avgReward hG μ' - G.avgReward hG μ)).trans (neg_le_abs _)
  have hH_sq : G.mvTrustRegionMargin hG μ μ' ^ 2 ≤ (G.avgReward hG μ' - G.avgReward hG μ) ^ 2 := by
    rw [← sq_abs (G.avgReward hG μ' - G.avgReward hG μ)]
    exact pow_le_pow_left₀ (G.mvTrustRegionMargin_nonneg hG μ μ') hH_le_abs 2
  have hquad : β * G.mvTrustRegionMargin hG μ μ' ^ 2 ≤
      β * (G.avgReward hG μ' - G.avgReward hG μ) ^ 2 := mul_le_mul_of_nonneg_left hH_sq hβ
  linarith

/-- Multi-agent surrogate objective for agent `ih` given prefix policies `μ'` on `S_sub` and
candidate policy `μhat` for agent `ih`:
$\mathcal{L}_{f, S, i_h}^{\bm{\mu}}(\bm{\mu}'_S, \hat{\mu}_{i_h})$. -/
noncomputable def TeamStochasticGame.maSurrogateObj (β : ℝ) (hG : G.IsErgodic)
    (μ : JointPolicy ι S A) (S_sub : Finset ι) (ih : ι) (μ' : JointPolicy ι S A)
    (μhat : AgentPolicy S (A ih)) : ℝ :=
  ∑ s : S, G.stationary hG μ s *
    ∑ a : ∀ i, A i, ((μ.patch μ' S_sub).update ih μhat).jointProb s a *
      G.maAdv β hG μ S_sub ih s a

lemma TeamStochasticGame.maSurrogateObj_def (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (S_sub : Finset ι) (ih : ι) (μ' : JointPolicy ι S A) (μhat : AgentPolicy S (A ih)) :
    G.maSurrogateObj β hG μ S_sub ih μ' μhat =
      ∑ s : S, G.stationary hG μ s *
        ∑ a : ∀ i, A i, ((μ.patch μ' S_sub).update ih μhat).jointProb s a *
          G.maAdv β hG μ S_sub ih s a :=
  rfl

@[simp]
lemma TeamStochasticGame.maSurrogateObj_self (β : ℝ) (hG : G.IsErgodic) (μ : JointPolicy ι S A)
    (S_sub : Finset ι) (ih : ι) (μ' : JointPolicy ι S A) :
    G.maSurrogateObj β hG μ S_sub ih μ' (μ ih) = 0 := by
  rw [maSurrogateObj_def]
  simp_rw [G.expected_maAdv_eq_zero]
  simp

/-- Sequential multi-agent surrogate sum equals the joint surrogate objective when `order` covers
all agents. -/
theorem TeamStochasticGame.sum_maSurrogateObj_eq_mvSurrogateObj (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (order : List ι) (hmem : ∀ i : ι, i ∈ order) :
    ∑ k : Fin order.length,
        G.maSurrogateObj β hG μ (order.take k).toFinset order[k.1] μ' (μ' order[k.1]) =
      G.mvSurrogateObj β hG μ μ' := by
  have hterm (k : Fin order.length) :
      G.maSurrogateObj β hG μ (order.take k).toFinset order[k.1] μ' (μ' order[k.1]) =
        ∑ s : S, G.stationary hG μ s * ∑ a : ∀ i, A i,
          μ'.jointProb s a * G.maAdv β hG μ (order.take k).toFinset order[k.1] s a := by
    rw [maSurrogateObj_def]
    refine Finset.sum_congr rfl fun s _ ↦ congrArg _ ?_
    rw [JointPolicy.patch_update_eq_patch_insert]
    have hμ' : μ'.patch μ' (insert order[k.1] (order.take k).toFinset) = μ' := by
      ext i s' a'
      by_cases hi : i ∈ insert order[k.1] (order.take k).toFinset <;> simp [hi]
    calc ∑ a : ∀ i, A i, (μ.patch μ' (insert order[k.1] (order.take k).toFinset)).jointProb s a *
            G.maAdv β hG μ (order.take k).toFinset order[k.1] s a
        = ∑ a : ∀ i, A i, (μ'.patch μ' (insert order[k.1] (order.take k).toFinset)).jointProb s a *
            G.maAdv β hG μ (order.take k).toFinset order[k.1] s a :=
          sum_patch_mul_of_congr (insert order[k.1] (order.take k).toFinset) μ' μ μ' s _
            (fun a a' h ↦ G.maAdv_congr β hG μ s h)
      _ = ∑ a : ∀ i, A i, μ'.jointProb s a *
            G.maAdv β hG μ (order.take k).toFinset order[k.1] s a := by rw [hμ']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp_rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [G.sum_maAdv_eq_mvAdv β hG μ order hmem s a]

/-- Per-agent KL trust-region penalty
$W(\hat{\mu}_i, \mu_i) = (\kappa^* - 1)\epsilon_f
\sqrt{2 \mathbb{E}_{s \sim \pi^{\bm{\mu}}}[D_{\mathrm{KL}}(\hat{\mu}_i(\cdot \mid s) \,\|\,
\mu_i(\cdot \mid s))]}$. -/
noncomputable def TeamStochasticGame.maKLPenalty (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (i : ι) (μhat : AgentPolicy S (A i)) : ℝ :=
  (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' *
    √(2 * ∑ s : S, G.stationary hG μ s * (agentPolicyKL μhat (μ i) s).toReal)

lemma TeamStochasticGame.maKLPenalty_def (β : ℝ) (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A)
    (i : ι) (μhat : AgentPolicy S (A i)) :
    G.maKLPenalty β hG μ μ' i μhat =
      (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' *
        √(2 * ∑ s : S, G.stationary hG μ s * (agentPolicyKL μhat (μ i) s).toReal) :=
  rfl

@[simp]
lemma TeamStochasticGame.maKLPenalty_self (β : ℝ) (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A)
    (i : ι) : G.maKLPenalty β hG μ μ' i (μ i) = 0 := by
  simp [maKLPenalty_def]

lemma TeamStochasticGame.maKLPenalty_nonneg (β : ℝ) (hG : G.IsErgodic) (μ μ' : JointPolicy ι S A)
    (i : ι) (μhat : AgentPolicy S (A i)) : 0 ≤ G.maKLPenalty β hG μ μ' i μhat := by
  have hk : 0 ≤ G.kemenyMax hG - 1 :=
    sub_nonneg.mpr ((G.one_le_kemenyConstant hG μ).trans (G.kemenyConstant_le_kemenyMax hG μ))
  exact mul_nonneg (mul_nonneg hk (G.mvAdvMaxAbs_nonneg β hG μ μ')) (Real.sqrt_nonneg _)

private lemma sqrt_sum_le_sum_sqrt {ι : Type*} (T : Finset ι) {f : ι → ℝ} (hf : ∀ i ∈ T, 0 ≤ f i) :
    √(∑ i ∈ T, f i) ≤ ∑ i ∈ T, √(f i) := by
  classical
  induction T using Finset.induction with
  | empty => simp
  | @insert a T ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a T)
    have hT0 : ∀ i ∈ T, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ T, f i := Finset.sum_nonneg hT0
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h2 : √(f a + ∑ i ∈ T, f i) ≤ √(f a) + √(∑ i ∈ T, f i) := by
      have hsq : f a + ∑ i ∈ T, f i ≤ (√(f a) + √(∑ i ∈ T, f i)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (f a), Real.sqrt_nonneg (∑ i ∈ T, f i),
          Real.sq_sqrt ha0, Real.sq_sqrt hsum0]
      exact (Real.sqrt_le_sqrt hsq).trans_eq
        (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
    linarith [h2, ih hT0]

/-- Multi-agent trust-region performance lower bound:
$J(\bm{\mu}') \ge J(\bm{\mu}) + \sum_{k} \bigl(\mathcal{L}_{f, i_{1:k}}^{\bm{\mu}}
(\bm{\mu}'_{i_{1:k-1}}, \mu'_{i_k}) - W(\mu'_{i_k}, \mu_{i_k})\bigr)$ under `0 ≤ β` and
componentwise support inclusion. -/
theorem TeamStochasticGame.mvPerf_ma_trustRegion_lower (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (hβ : 0 ≤ β)
    (hsupp : ∀ s : S, ∀ i : ι, ∀ a : A i, μ i s a = 0 → μ' i s a = 0)
    (order : List ι) (hnodup : order.Nodup) (hmem : ∀ i : ι, i ∈ order) :
    G.mvPerf β hG μ + ∑ k : Fin order.length,
        (G.maSurrogateObj β hG μ (order.take k).toFinset order[k.1] μ' (μ' order[k.1]) -
          G.maKLPenalty β hG μ μ' order[k.1] (μ' order[k.1])) ≤
      G.mvPerf β hG μ' := by
  have hmv := G.mvPerf_trustRegion_lower β hG μ μ' hβ
  have hH_nn : 0 ≤ β * G.mvTrustRegionMargin hG μ μ' ^ 2 := mul_nonneg hβ (sq_nonneg _)
  have htv := G.two_mul_avgPolicyTvDist_le_sqrt_sum_expectedAgentKL hG μ' μ hsupp
  have hsqrt : √(2 * ∑ i : ι, G.expectedAgentKL hG μ' μ i) ≤
      ∑ i : ι, √(2 * G.expectedAgentKL hG μ' μ i) := by
    rw [Finset.mul_sum]
    exact sqrt_sum_le_sum_sqrt Finset.univ fun i _ ↦
      mul_nonneg (by norm_num) (G.expectedAgentKL_nonneg hG μ' μ i)
  have hk_nn : 0 ≤ G.kemenyMax hG - 1 :=
    sub_nonneg.mpr ((G.one_le_kemenyConstant hG μ).trans (G.kemenyConstant_le_kemenyMax hG μ))
  have hpen : 2 * (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' * G.avgPolicyTvDist hG μ' μ ≤
      ∑ i : ι, G.maKLPenalty β hG μ μ' i (μ' i) := by
    have hcoeff : 0 ≤ (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' :=
      mul_nonneg hk_nn (G.mvAdvMaxAbs_nonneg β hG μ μ')
    calc 2 * (G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ' * G.avgPolicyTvDist hG μ' μ
        = ((G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ') * (2 * G.avgPolicyTvDist hG μ' μ) := by
          ring
      _ ≤ ((G.kemenyMax hG - 1) * G.mvAdvMaxAbs β hG μ μ') *
            ∑ i : ι, √(2 * G.expectedAgentKL hG μ' μ i) :=
          mul_le_mul_of_nonneg_left (htv.trans hsqrt) hcoeff
      _ = ∑ i : ι, G.maKLPenalty β hG μ μ' i (μ' i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [maKLPenalty_def, expectedAgentKL_def]
  have horder_bij :
      ∑ k : Fin order.length, G.maKLPenalty β hG μ μ' order[k.1] (μ' order[k.1]) =
        ∑ i : ι, G.maKLPenalty β hG μ μ' i (μ' i) := by
    refine Finset.sum_nbij (fun k : Fin order.length ↦ order[k.1])
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)
    · intro k₁ _ k₂ _ hk
      exact Fin.ext (hnodup.getElem_inj_iff.mp hk)
    · intro i _
      obtain ⟨k, hk, hki⟩ := List.mem_iff_getElem.mp (hmem i)
      exact ⟨⟨k, hk⟩, Finset.mem_univ _, hki⟩
  rw [Finset.sum_sub_distrib, G.sum_maSurrogateObj_eq_mvSurrogateObj β hG μ μ' order hmem,
    horder_bij]
  linarith

/-- Sequential monotonic improvement guarantee: if each agent's updated policy achieves at least
the trust-region surrogate value of retaining its previous policy `μ`, then `J(μ) ≤ J(μ')`. -/
theorem TeamStochasticGame.mvPerf_le_of_sequential_surrogate (β : ℝ) (hG : G.IsErgodic)
    (μ μ' : JointPolicy ι S A) (hβ : 0 ≤ β)
    (hsupp : ∀ s : S, ∀ i : ι, ∀ a : A i, μ i s a = 0 → μ' i s a = 0)
    (order : List ι) (hnodup : order.Nodup) (hmem : ∀ i : ι, i ∈ order)
    (hstep : ∀ k : Fin order.length,
      G.maSurrogateObj β hG μ (order.take k).toFinset order[k.1] μ' (μ order[k.1]) -
          G.maKLPenalty β hG μ μ' order[k.1] (μ order[k.1]) ≤
        G.maSurrogateObj β hG μ (order.take k).toFinset order[k.1] μ' (μ' order[k.1]) -
          G.maKLPenalty β hG μ μ' order[k.1] (μ' order[k.1])) :
    G.mvPerf β hG μ ≤ G.mvPerf β hG μ' := by
  have hlower := G.mvPerf_ma_trustRegion_lower β hG μ μ' hβ hsupp order hnodup hmem
  have hnonneg : 0 ≤ ∑ k : Fin order.length,
      (G.maSurrogateObj β hG μ (order.take k).toFinset order[k.1] μ' (μ' order[k.1]) -
        G.maKLPenalty β hG μ μ' order[k.1] (μ' order[k.1])) := by
    refine Finset.sum_nonneg fun k _ ↦ ?_
    have hk := hstep k
    simp only [maSurrogateObj_self, maKLPenalty_self, sub_self] at hk
    exact hk
  linarith

end TrustRegionBounds

end Papers.arxiv_2503_22779
