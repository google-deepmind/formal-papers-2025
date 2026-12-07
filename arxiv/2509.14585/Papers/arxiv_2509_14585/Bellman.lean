module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh Vu, Konstantinos Slavakis, "Online
   reinforcement learning via sparse Gaussian mixture model Q-functions", arXiv:2509.14585 (v3),
   https://arxiv.org/abs/2509.14585v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2509_14585.Defs

import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Integral

/-!
# Bellman Mappings and Contraction Theory on Bounded Measurable Q-Functions

This module formalizes Section II.A ("RL notation and basics on Bellman mappings") of Minh Vu and
Konstantinos Slavakis, *Online Reinforcement Learning via Sparse Gaussian Mixture Model
Q-Functions* (`arXiv:2509.14585v3`), under standard Lean axioms. All Bellman operators act on the
canonical Banach space `BoundedQFun S A = MeasureTheory.BoundedMeasurableFun (S × A)` for an
arbitrary measurable state space `S` (including continuous Euclidean state spaces
$\mathfrak{S} \subseteq \mathbb{R}^{D_s}$ equipped with the Borel $\sigma$-algebra) and measurable
action space `A`.

## Main declarations

* `Papers.arxiv_2509_14585.condExp`, `Papers.arxiv_2509_14585.measurable_condExp`:
  Conditional expectation operator $\mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}$ induced
  by a Markov transition kernel $P$, together with its boundedness, linearity, and measurability.
* `Papers.arxiv_2509_14585.policyBellmanOp`: Policy Bellman mapping
  $\mathcal{T}_\mu^\diamond \colon \mathcal{B} \to \mathcal{B}$ (Equation (1)).
* `Papers.arxiv_2509_14585.maxActionValue`, `Papers.arxiv_2509_14585.measurable_maxActionValue`,
  `Papers.arxiv_2509_14585.greedyBellmanOp`: Maximum action value and greedy Bellman mapping
  $\mathcal{T}^\diamond \colon \mathcal{B} \to \mathcal{B}$.
* `Papers.arxiv_2509_14585.bellmanFixedPointSet`,
  `Papers.arxiv_2509_14585.contractingWith_policyBellmanOp`,
  `Papers.arxiv_2509_14585.bellmanFixedPointSet_eq_singleton`: Fixed-point set, strict
  $\alpha$-contraction, and unique fixed point $Q_\mu^\diamond$ of $\mathcal{T}_\mu^\diamond$ for
  $\alpha \in [0, 1)$.
* `Papers.arxiv_2509_14585.greedyBellmanFixedPointSet`,
  `Papers.arxiv_2509_14585.contractingWith_greedyBellmanOp`,
  `Papers.arxiv_2509_14585.greedyBellmanFixedPointSet_eq_singleton`: Fixed-point set, strict
  $\alpha$-contraction, and unique fixed point of $\mathcal{T}^\diamond$ for $\alpha \in [0, 1)$.
* `Papers.arxiv_2509_14585.evalSGMMToBoundedQFun`,
  `Papers.arxiv_2509_14585.evalSGMMOnToBoundedQFun`: Embeddings of sparse GMM Q-functions into
  the Banach space `BoundedQFun`.
* `Papers.arxiv_2509_14585.exists_continuousState_bellmanFixedPoints_nonvacuous`: Concrete
  non-vacuity witness on the continuous Borel Euclidean state space $\mathbb{R}^2$ with finite
  action space `Fin 2`.

## Source correspondence

* Section II.A (`MV.tex`, lines 155–180): Equation (1), greedy
  Bellman mapping $\mathcal{T}^\diamond$, fixed-point set $\mathrm{Fix}\,\mathcal{T}_\mu^\diamond$,
  and strict $\alpha$-contraction / singleton fixed-point theorems for $\alpha \in [0, 1)$.
-/

public section

namespace Papers.arxiv_2509_14585

open MeasureTheory ProbabilityTheory PaperLib.MeasureTheory
open scoped ENNReal NNReal

/-! ### Norm and Distance Bounds on `BoundedQFun` -/

theorem BoundedQFun.abs_apply_le_norm {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (Q : BoundedQFun S A) (s : S) (a : A) : |Q (s, a)| ≤ ‖Q‖ :=
  BoundedMeasurableFun.abs_apply_le_norm Q (s, a)

theorem BoundedQFun.abs_sub_apply_le_dist {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (Q₁ Q₂ : BoundedQFun S A) (s : S) (a : A) :
    |Q₁ (s, a) - Q₂ (s, a)| ≤ dist Q₁ Q₂ := by
  rw [dist_eq_norm, ← BoundedMeasurableFun.sub_apply Q₁ Q₂ (s, a)]
  exact BoundedMeasurableFun.abs_apply_le_norm (Q₁ - Q₂) (s, a)

theorem BoundedQFun.dist_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    {Q₁ Q₂ : BoundedQFun S A} {C : ℝ} (hC : 0 ≤ C) :
    dist Q₁ Q₂ ≤ C ↔ ∀ sa : S × A, |Q₁ sa - Q₂ sa| ≤ C := by
  rw [dist_eq_norm, BoundedMeasurableFun.norm_le hC]
  simp only [BoundedMeasurableFun.sub_apply]

/-! ### Conditional Expectation Operator $\mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}$ -/

/-- The conditional expectation operator
$\mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}[f(\boldsymbol{s}')] =
\int f(s') \, d(P(s, a))(s')$ induced by a transition kernel $P$. -/
noncomputable def condExp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) (f : S → ℝ) (s : S) (a : A) : ℝ :=
  ∫ s', f s' ∂(P (s, a))

theorem condExp_def {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) (f : S → ℝ) (s : S) (a : A) :
    condExp P f s a = ∫ s', f s' ∂(P (s, a)) := by rfl

@[simp]
theorem condExp_const {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (c : ℝ) (s : S) (a : A) :
    condExp P (fun _ ↦ c) s a = c := by
  simp [condExp_def]

/-- Any measurable real-valued function bounded in absolute value by a constant is integrable with
respect to any finite measure. -/
theorem integrable_of_measurable_bounded {S : Type*} [MeasurableSpace S]
    (ν : Measure S) [IsFiniteMeasure ν] {f : S → ℝ} (hf : Measurable f)
    {M : ℝ} (hbdd : ∀ s', |f s'| ≤ M) : Integrable f ν := by
  refine (integrable_const M).mono' hf.aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun s' ↦ by simpa [Real.norm_eq_abs] using hbdd s'

/-- For a Markov transition kernel $P$, if $|f(s')| \le M$ for all $s' \in S$, then
$|\mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}[f(\boldsymbol{s}')]| \le M$. -/
theorem abs_condExp_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {f : S → ℝ} {M : ℝ}
    (hf : ∀ s', |f s'| ≤ M) (s : S) (a : A) :
    |condExp P f s a| ≤ M := by
  have hbound : ∀ᵐ s' ∂(P (s, a)), ‖f s'‖ ≤ M :=
    Filter.Eventually.of_forall fun s' ↦ by simpa [Real.norm_eq_abs] using hf s'
  simpa [condExp_def, Real.norm_eq_abs] using
    norm_integral_le_of_norm_le_const (μ := P (s, a)) hbound

/-- Linearity of `condExp` under subtraction for bounded measurable functions. -/
theorem condExp_sub {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {f₁ f₂ : S → ℝ} {M₁ M₂ : ℝ}
    (hf₁ : Measurable f₁) (hb₁ : ∀ s', |f₁ s'| ≤ M₁)
    (hf₂ : Measurable f₂) (hb₂ : ∀ s', |f₂ s'| ≤ M₂) (s : S) (a : A) :
    condExp P f₁ s a - condExp P f₂ s a = condExp P (fun s' ↦ f₁ s' - f₂ s') s a := by
  rw [condExp_def, condExp_def, condExp_def]
  exact (integral_sub (integrable_of_measurable_bounded (P (s, a)) hf₁ hb₁)
    (integrable_of_measurable_bounded (P (s, a)) hf₂ hb₂)).symm

/-- Pointwise bound on the difference of conditional expectations of two bounded measurable
functions. -/
theorem abs_condExp_sub_le {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {f₁ f₂ : S → ℝ} {M₁ M₂ M : ℝ}
    (hf₁ : Measurable f₁) (hb₁ : ∀ s', |f₁ s'| ≤ M₁)
    (hf₂ : Measurable f₂) (hb₂ : ∀ s', |f₂ s'| ≤ M₂)
    (hdiff : ∀ s', |f₁ s' - f₂ s'| ≤ M) (s : S) (a : A) :
    |condExp P f₁ s a - condExp P f₂ s a| ≤ M := by
  rw [condExp_sub P hf₁ hb₁ hf₂ hb₂ s a]
  exact abs_condExp_le P hdiff s a

/-- Measurability of the conditional expectation $(s, a) \mapsto
\mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}[f(\boldsymbol{s}')]$ for any measurable
function $f \colon S \to \mathbb{R}$ and transition kernel $P$. -/
theorem measurable_condExp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) {f : S → ℝ} (hf : Measurable f) :
    Measurable (fun sa : S × A ↦ condExp P f sa.1 sa.2) := by
  have hfun : (fun sa : S × A ↦ condExp P f sa.1 sa.2) = fun sa ↦ ∫ s', f s' ∂(P sa) := by
    ext sa
    exact condExp_def P f sa.1 sa.2
  rw [hfun]
  have hg : Measurable (fun sa : S × A ↦ ∫⁻ s', ‖f s'‖ₑ ∂(P sa)) :=
    (Measure.measurable_lintegral (continuous_eNorm.measurable.comp hf)).comp P.measurable
  have hpos : Measurable (fun sa : S × A ↦ (∫⁻ s', ENNReal.ofReal (f s') ∂(P sa)).toReal) :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.continuous_ofReal.measurable.comp hf)).comp
        P.measurable)
  have hneg :
      Measurable (fun sa : S × A ↦ (∫⁻ s', ENNReal.ofReal (-f s') ∂(P sa)).toReal) :=
    ENNReal.measurable_toReal.comp
      ((Measure.measurable_lintegral (ENNReal.continuous_ofReal.measurable.comp hf.neg)).comp
        P.measurable)
  have hfun' : (fun sa : S × A ↦ ∫ s', f s' ∂(P sa)) =
      fun sa ↦ if (∫⁻ s', ‖f s'‖ₑ ∂(P sa)) < ⊤ then
        (∫⁻ s', ENNReal.ofReal (f s') ∂(P sa)).toReal -
          (∫⁻ s', ENNReal.ofReal (-f s') ∂(P sa)).toReal
      else 0 := by
    ext sa
    by_cases hint : Integrable f (P sa)
    · have hlt : (∫⁻ s', ‖f s'‖ₑ ∂(P sa)) < ⊤ := hint.hasFiniteIntegral
      rw [ite_eq_left hlt, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
    · have hnot : ¬ (∫⁻ s', ‖f s'‖ₑ ∂(P sa)) < ⊤ := fun hlt ↦
        hint ⟨hf.aestronglyMeasurable, hlt⟩
      rw [ite_eq_right hnot, integral_undef hint]
  rw [hfun']
  exact Measurable.ite (measurableSet_lt hg measurable_const) (hpos.sub hneg) measurable_const

/-! ### Policy Bellman Mapping $\mathcal{T}_\mu^\diamond$ -/

/-- The classical policy Bellman mapping
$\mathcal{T}_\mu^\diamond \colon \mathcal{B} \to \mathcal{B}$ for a measurable deterministic
policy $\mu \colon \mathfrak{S} \to \mathfrak{A}$:
$(\mathcal{T}_\mu^\diamond Q)(\boldsymbol{s}, a) \coloneqq r(\boldsymbol{s}, a) +
\alpha \mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}[Q(\boldsymbol{s}',
\mu(\boldsymbol{s}'))]$. -/
noncomputable def policyBellmanOp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ)
    (μ : Policy S A) (hμ : Measurable μ) (Q : BoundedQFun S A) : BoundedQFun S A :=
  BoundedMeasurableFun.ofFun
    (fun sa ↦ r sa + α * condExp P (fun s' ↦ Q (s', μ s')) sa.1 sa.2)
    (by
      have hQμ : Measurable (fun s' : S ↦ Q (s', μ s')) :=
        Q.measurable.comp (measurable_id.prodMk hμ)
      exact r.measurable.add (measurable_const.mul (measurable_condExp P hQμ)))
    ⟨‖r‖ + |α| * ‖Q‖, fun sa ↦ by
      have hr : |r sa| ≤ ‖r‖ := BoundedMeasurableFun.abs_apply_le_norm r sa
      have hQ : |condExp P (fun s' ↦ Q (s', μ s')) sa.1 sa.2| ≤ ‖Q‖ :=
        abs_condExp_le P (fun s' ↦ BoundedQFun.abs_apply_le_norm Q s' (μ s')) sa.1 sa.2
      calc
        |r sa + α * condExp P (fun s' ↦ Q (s', μ s')) sa.1 sa.2|
          ≤ |r sa| + |α * condExp P (fun s' ↦ Q (s', μ s')) sa.1 sa.2| := abs_add_le _ _
        _ = |r sa| + |α| * |condExp P (fun s' ↦ Q (s', μ s')) sa.1 sa.2| := by rw [abs_mul]
        _ ≤ ‖r‖ + |α| * ‖Q‖ := add_le_add hr (mul_le_mul_of_nonneg_left hQ (abs_nonneg α))⟩

@[simp]
theorem policyBellmanOp_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ)
    (μ : Policy S A) (hμ : Measurable μ) (Q : BoundedQFun S A) (sa : S × A) :
    policyBellmanOp P r α μ hμ Q sa =
      r sa + α * condExp P (fun s' ↦ Q (s', μ s')) sa.1 sa.2 := by
  exact BoundedMeasurableFun.ofFun_apply _ _ _ sa

/-! ### Maximum Action Value and Greedy Bellman Mapping $\mathcal{T}^\diamond$ -/

/-- The maximum action value $\max_{a' \in \mathfrak{A}} Q(\boldsymbol{s}', a')$ over a finite
nonempty action space $\mathfrak{A}$. -/
noncomputable def maxActionValue {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s, a'))

theorem maxActionValue_def {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) :
    maxActionValue Q s = Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s, a')) := by rfl

theorem le_maxActionValue {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) (a : A) : Q (s, a) ≤ maxActionValue Q s :=
  Finset.le_sup' (fun a' ↦ Q (s, a')) (Finset.mem_univ a)

theorem maxActionValue_le {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) {M : ℝ} (hM : ∀ a, Q (s, a) ≤ M) :
    maxActionValue Q s ≤ M :=
  Finset.sup'_le Finset.univ_nonempty (fun a' ↦ Q (s, a')) (fun a' _ ↦ hM a')

theorem abs_maxActionValue_le {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S × A → ℝ) (s : S) {M : ℝ} (hM : ∀ a, |Q (s, a)| ≤ M) :
    |maxActionValue Q s| ≤ M := by
  rcases Classical.arbitrary A with a₀
  rw [abs_le]
  exact ⟨le_trans (abs_le.mp (hM a₀)).1 (le_maxActionValue Q s a₀),
    maxActionValue_le Q s fun a ↦ (abs_le.mp (hM a)).2⟩

theorem abs_maxActionValue_le_norm {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (Q : BoundedQFun S A) (s : S) :
    |maxActionValue Q s| ≤ ‖Q‖ :=
  abs_maxActionValue_le Q s (fun a ↦ BoundedQFun.abs_apply_le_norm Q s a)

theorem abs_maxActionValue_sub_maxActionValue_le {S A : Type*} [Fintype A] [Nonempty A]
    (Q₁ Q₂ : S × A → ℝ) (s : S) {M : ℝ} (hM : ∀ a, |Q₁ (s, a) - Q₂ (s, a)| ≤ M) :
    |maxActionValue Q₁ s - maxActionValue Q₂ s| ≤ M := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩ <;> rw [sub_le_iff_le_add]
  · refine maxActionValue_le Q₁ s fun a ↦ ?_
    linarith [(abs_le.mp (hM a)).2, le_maxActionValue Q₂ s a]
  · refine maxActionValue_le Q₂ s fun a ↦ ?_
    linarith [(abs_le.mp (hM a)).1, le_maxActionValue Q₁ s a]

theorem abs_maxActionValue_sub_le_dist {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (Q₁ Q₂ : BoundedQFun S A) (s : S) :
    |maxActionValue Q₁ s - maxActionValue Q₂ s| ≤ dist Q₁ Q₂ :=
  abs_maxActionValue_sub_maxActionValue_le Q₁ Q₂ s
    (fun a ↦ BoundedQFun.abs_sub_apply_le_dist Q₁ Q₂ s a)

private theorem measurable_finset_sup' {S A : Type*} [MeasurableSpace S]
    {t : Finset A} (ht : t.Nonempty) (f : A → S → ℝ) (hf : ∀ a ∈ t, Measurable (f a)) :
    Measurable (fun s ↦ t.sup' ht (fun a ↦ f a s)) := by
  induction ht using Finset.Nonempty.cons_induction with
  | singleton a =>
    simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a u ha hu ih =>
    have hfun : (fun s ↦ (u.cons a ha).sup' (Finset.cons_nonempty ha) (fun a' ↦ f a' s)) =
        fun s ↦ f a s ⊔ u.sup' hu (fun a' ↦ f a' s) := by
      ext s
      exact Finset.sup'_cons hu (fun a' ↦ f a' s)
    rw [hfun]
    exact (hf a (Finset.mem_cons_self a u)).sup
      (ih fun a' ha' ↦ hf a' (Finset.mem_cons_of_mem ha'))

/-- Measurability of the maximum action value $s \mapsto \max_{a' \in \mathfrak{A}} Q(s, a')$ for
any bounded measurable Q-function $Q$ and finite nonempty action space $\mathfrak{A}$. -/
theorem measurable_maxActionValue {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (Q : BoundedQFun S A) :
    Measurable (maxActionValue Q) := by
  have hfun :
      maxActionValue Q = fun s ↦ Finset.univ.sup' Finset.univ_nonempty (fun a' ↦ Q (s, a')) := by
    ext s
    exact maxActionValue_def Q s
  rw [hfun]
  exact measurable_finset_sup' Finset.univ_nonempty (fun a' s ↦ Q (s, a'))
    fun a' _ ↦ Q.measurable.comp (measurable_id.prodMk measurable_const)

/-- The greedy Bellman mapping $\mathcal{T}^\diamond \colon \mathcal{B} \to \mathcal{B}$:
$(\mathcal{T}^\diamond Q)(\boldsymbol{s}, a) \coloneqq r(\boldsymbol{s}, a) +
\alpha \mathbb{E}_{\boldsymbol{s}' \mid (\boldsymbol{s}, a)}[\max_{a' \in \mathfrak{A}}
Q(\boldsymbol{s}', a')]$. -/
noncomputable def greedyBellmanOp {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (Q : BoundedQFun S A) : BoundedQFun S A :=
  BoundedMeasurableFun.ofFun
    (fun sa ↦ r sa + α * condExp P (maxActionValue Q) sa.1 sa.2)
    (r.measurable.add (measurable_const.mul (measurable_condExp P (measurable_maxActionValue Q))))
    ⟨‖r‖ + |α| * ‖Q‖, fun sa ↦ by
      have hr : |r sa| ≤ ‖r‖ := BoundedMeasurableFun.abs_apply_le_norm r sa
      have hQ : |condExp P (maxActionValue Q) sa.1 sa.2| ≤ ‖Q‖ :=
        abs_condExp_le P (fun s' ↦ abs_maxActionValue_le_norm Q s') sa.1 sa.2
      calc
        |r sa + α * condExp P (maxActionValue Q) sa.1 sa.2|
          ≤ |r sa| + |α * condExp P (maxActionValue Q) sa.1 sa.2| := abs_add_le _ _
        _ = |r sa| + |α| * |condExp P (maxActionValue Q) sa.1 sa.2| := by rw [abs_mul]
        _ ≤ ‖r‖ + |α| * ‖Q‖ := add_le_add hr (mul_le_mul_of_nonneg_left hQ (abs_nonneg α))⟩

@[simp]
theorem greedyBellmanOp_apply {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] [Nonempty A] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (Q : BoundedQFun S A) (sa : S × A) :
    greedyBellmanOp P r α Q sa =
      r sa + α * condExp P (maxActionValue Q) sa.1 sa.2 := by
  exact BoundedMeasurableFun.ofFun_apply _ _ _ sa

/-! ### Fixed-Point Sets and Banach Contraction Theorems -/

section BellmanContraction

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- The fixed-point set $\mathrm{Fix}\,\mathcal{T}_\mu^\diamond \coloneqq
\{Q \in \mathcal{B} \mid Q = \mathcal{T}_\mu^\diamond Q\}$ of the policy Bellman mapping. -/
noncomputable def bellmanFixedPointSet (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (μ : Policy S A) (hμ : Measurable μ) :
    Set (BoundedQFun S A) :=
  Function.fixedPoints (policyBellmanOp P r α μ hμ)

@[simp]
theorem mem_bellmanFixedPointSet_iff (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (μ : Policy S A) (hμ : Measurable μ) (Q : BoundedQFun S A) :
    Q ∈ bellmanFixedPointSet P r α μ hμ ↔ policyBellmanOp P r α μ hμ Q = Q := by rfl

theorem bellmanFixedPointSet_eq_setOf (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (μ : Policy S A) (hμ : Measurable μ) :
    bellmanFixedPointSet P r α μ hμ =
      {Q : BoundedQFun S A | Q = policyBellmanOp P r α μ hμ Q} := by
  ext Q
  simp [mem_bellmanFixedPointSet_iff, eq_comm]

/-- The fixed-point set $\mathrm{Fix}\,\mathcal{T}^\diamond \coloneqq
\{Q \in \mathcal{B} \mid Q = \mathcal{T}^\diamond Q\}$ of the greedy Bellman mapping. -/
noncomputable def greedyBellmanFixedPointSet [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) : Set (BoundedQFun S A) :=
  Function.fixedPoints (greedyBellmanOp P r α)

@[simp]
theorem mem_greedyBellmanFixedPointSet_iff [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (Q : BoundedQFun S A) :
    Q ∈ greedyBellmanFixedPointSet P r α ↔ greedyBellmanOp P r α Q = Q := by rfl

theorem greedyBellmanFixedPointSet_eq_setOf [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) :
    greedyBellmanFixedPointSet P r α =
      {Q : BoundedQFun S A | Q = greedyBellmanOp P r α Q} := by
  ext Q
  simp [mem_greedyBellmanFixedPointSet_iff, eq_comm]

/-- Distance bound for the policy Bellman mapping $\mathcal{T}_\mu^\diamond$:
$\|\mathcal{T}_\mu^\diamond Q_1 - \mathcal{T}_\mu^\diamond Q_2\| \le |\alpha| \, \|Q_1 - Q_2\|$. -/
theorem dist_policyBellmanOp_le (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (μ : Policy S A) (hμ : Measurable μ)
    (Q₁ Q₂ : BoundedQFun S A) :
    dist (policyBellmanOp P r α μ hμ Q₁) (policyBellmanOp P r α μ hμ Q₂) ≤
      |α| * dist Q₁ Q₂ := by
  refine (BoundedQFun.dist_le (mul_nonneg (abs_nonneg α) dist_nonneg)).mpr fun sa ↦ ?_
  rw [policyBellmanOp_apply, policyBellmanOp_apply]
  have hsub :
      r sa + α * condExp P (fun s' ↦ Q₁ (s', μ s')) sa.1 sa.2 -
        (r sa + α * condExp P (fun s' ↦ Q₂ (s', μ s')) sa.1 sa.2) =
      α * (condExp P (fun s' ↦ Q₁ (s', μ s')) sa.1 sa.2 -
        condExp P (fun s' ↦ Q₂ (s', μ s')) sa.1 sa.2) := by ring
  rw [hsub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
  exact abs_condExp_sub_le P
    (Q₁.measurable.comp (measurable_id.prodMk hμ))
    (fun s' ↦ BoundedQFun.abs_apply_le_norm Q₁ s' (μ s'))
    (Q₂.measurable.comp (measurable_id.prodMk hμ))
    (fun s' ↦ BoundedQFun.abs_apply_le_norm Q₂ s' (μ s'))
    (fun s' ↦ BoundedQFun.abs_sub_apply_le_dist Q₁ Q₂ s' (μ s'))
    sa.1 sa.2

/-- The policy Bellman mapping $\mathcal{T}_\mu^\diamond$ is $\alpha$-Lipschitz for
$\alpha \ge 0$. -/
theorem lipschitzWith_policyBellmanOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (μ : Policy S A) (hμ : Measurable μ) :
    LipschitzWith ⟨α, hα₀⟩ (policyBellmanOp P r α μ hμ) := by
  refine LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_
  have h := dist_policyBellmanOp_le P r α μ hμ Q₁ Q₂
  rw [abs_of_nonneg hα₀] at h
  exact h

/-- For $\alpha \in [0, 1)$, the policy Bellman mapping $\mathcal{T}_\mu^\diamond$ is a strict
contraction on $\mathcal{B}$. -/
theorem contractingWith_policyBellmanOp (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : Policy S A) (hμ : Measurable μ) :
    ContractingWith ⟨α, hα₀⟩ (policyBellmanOp P r α μ hμ) :=
  ⟨by exact_mod_cast hα₁, lipschitzWith_policyBellmanOp P r α hα₀ μ hμ⟩

/-- The unique fixed point $Q_\mu^\diamond \in \mathrm{Fix}\,\mathcal{T}_\mu^\diamond$ of the
policy Bellman mapping for $\alpha \in [0, 1)$. -/
noncomputable def policyBellmanFixedPoint (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : Policy S A) (hμ : Measurable μ) : BoundedQFun S A :=
  ContractingWith.fixedPoint (policyBellmanOp P r α μ hμ)
    (contractingWith_policyBellmanOp P r α hα₀ hα₁ μ hμ)

theorem policyBellmanFixedPoint_isFixedPt (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : Policy S A) (hμ : Measurable μ) :
    policyBellmanOp P r α μ hμ (policyBellmanFixedPoint P r α hα₀ hα₁ μ hμ) =
      policyBellmanFixedPoint P r α hα₀ hα₁ μ hμ :=
  (contractingWith_policyBellmanOp P r α hα₀ hα₁ μ hμ).fixedPoint_isFixedPt

/-- Existence and uniqueness of the fixed point $Q_\mu^\diamond$ of $\mathcal{T}_\mu^\diamond$
for $\alpha \in [0, 1)$. -/
theorem existsUnique_policyBellmanFixedPoint (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : Policy S A) (hμ : Measurable μ) :
    ∃! Q : BoundedQFun S A, Q ∈ bellmanFixedPointSet P r α μ hμ := by
  refine ⟨policyBellmanFixedPoint P r α hα₀ hα₁ μ hμ,
    policyBellmanFixedPoint_isFixedPt P r α hα₀ hα₁ μ hμ, fun Q hQ ↦ ?_⟩
  exact (contractingWith_policyBellmanOp P r α hα₀ hα₁ μ hμ).fixedPoint_unique hQ

/-- For $\alpha \in [0, 1)$, the fixed-point set $\mathrm{Fix}\,\mathcal{T}_\mu^\diamond$ is the
singleton $\{Q_\mu^\diamond\}$. -/
theorem bellmanFixedPointSet_eq_singleton (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (μ : Policy S A) (hμ : Measurable μ) :
    bellmanFixedPointSet P r α μ hμ = {policyBellmanFixedPoint P r α hα₀ hα₁ μ hμ} := by
  ext Q
  simp only [mem_bellmanFixedPointSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hQ ↦ (contractingWith_policyBellmanOp P r α hα₀ hα₁ μ hμ).fixedPoint_unique hQ,
    fun h ↦ h ▸ policyBellmanFixedPoint_isFixedPt P r α hα₀ hα₁ μ hμ⟩

/-- Distance bound for the greedy Bellman mapping $\mathcal{T}^\diamond$:
$\|\mathcal{T}^\diamond Q_1 - \mathcal{T}^\diamond Q_2\| \le |\alpha| \, \|Q_1 - Q_2\|$. -/
theorem dist_greedyBellmanOp_le [Fintype A] [Nonempty A] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (r : BoundedQFun S A) (α : ℝ) (Q₁ Q₂ : BoundedQFun S A) :
    dist (greedyBellmanOp P r α Q₁) (greedyBellmanOp P r α Q₂) ≤ |α| * dist Q₁ Q₂ := by
  refine (BoundedQFun.dist_le (mul_nonneg (abs_nonneg α) dist_nonneg)).mpr fun sa ↦ ?_
  rw [greedyBellmanOp_apply, greedyBellmanOp_apply]
  have hsub :
      r sa + α * condExp P (maxActionValue Q₁) sa.1 sa.2 -
        (r sa + α * condExp P (maxActionValue Q₂) sa.1 sa.2) =
      α * (condExp P (maxActionValue Q₁) sa.1 sa.2 -
        condExp P (maxActionValue Q₂) sa.1 sa.2) := by ring
  rw [hsub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg α)
  exact abs_condExp_sub_le P
    (measurable_maxActionValue Q₁) (fun s' ↦ abs_maxActionValue_le_norm Q₁ s')
    (measurable_maxActionValue Q₂) (fun s' ↦ abs_maxActionValue_le_norm Q₂ s')
    (fun s' ↦ abs_maxActionValue_sub_le_dist Q₁ Q₂ s')
    sa.1 sa.2

/-- The greedy Bellman mapping $\mathcal{T}^\diamond$ is $\alpha$-Lipschitz for
$\alpha \ge 0$. -/
theorem lipschitzWith_greedyBellmanOp [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) :
    LipschitzWith ⟨α, hα₀⟩ (greedyBellmanOp P r α) := by
  refine LipschitzWith.of_dist_le_mul fun Q₁ Q₂ ↦ ?_
  have h := dist_greedyBellmanOp_le P r α Q₁ Q₂
  rw [abs_of_nonneg hα₀] at h
  exact h

/-- For $\alpha \in [0, 1)$, the greedy Bellman mapping $\mathcal{T}^\diamond$ is a strict
contraction on $\mathcal{B}$. -/
theorem contractingWith_greedyBellmanOp [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ContractingWith ⟨α, hα₀⟩ (greedyBellmanOp P r α) :=
  ⟨by exact_mod_cast hα₁, lipschitzWith_greedyBellmanOp P r α hα₀⟩

/-- The unique fixed point $Q^\diamond \in \mathrm{Fix}\,\mathcal{T}^\diamond$ of the greedy
Bellman mapping for $\alpha \in [0, 1)$. -/
noncomputable def greedyBellmanFixedPoint [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    BoundedQFun S A :=
  ContractingWith.fixedPoint (greedyBellmanOp P r α)
    (contractingWith_greedyBellmanOp P r α hα₀ hα₁)

theorem greedyBellmanFixedPoint_isFixedPt [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    greedyBellmanOp P r α (greedyBellmanFixedPoint P r α hα₀ hα₁) =
      greedyBellmanFixedPoint P r α hα₀ hα₁ :=
  (contractingWith_greedyBellmanOp P r α hα₀ hα₁).fixedPoint_isFixedPt

/-- Existence and uniqueness of the fixed point of $\mathcal{T}^\diamond$ for
$\alpha \in [0, 1)$. -/
theorem existsUnique_greedyBellmanFixedPoint [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    ∃! Q : BoundedQFun S A, Q ∈ greedyBellmanFixedPointSet P r α := by
  refine ⟨greedyBellmanFixedPoint P r α hα₀ hα₁,
    greedyBellmanFixedPoint_isFixedPt P r α hα₀ hα₁, fun Q hQ ↦ ?_⟩
  exact (contractingWith_greedyBellmanOp P r α hα₀ hα₁).fixedPoint_unique hQ

/-- For $\alpha \in [0, 1)$, the greedy Bellman fixed-point set $\mathrm{Fix}\,\mathcal{T}^\diamond$
is a singleton. -/
theorem greedyBellmanFixedPointSet_eq_singleton [Fintype A] [Nonempty A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (r : BoundedQFun S A) (α : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    greedyBellmanFixedPointSet P r α = {greedyBellmanFixedPoint P r α hα₀ hα₁} := by
  ext Q
  simp only [mem_greedyBellmanFixedPointSet_iff, Set.mem_singleton_iff]
  exact ⟨fun hQ ↦ (contractingWith_greedyBellmanOp P r α hα₀ hα₁).fixedPoint_unique hQ,
    fun h ↦ h ▸ greedyBellmanFixedPoint_isFixedPt P r α hα₀ hα₁⟩

end BellmanContraction

/-! ### Sparse GMM Q-Function Embedding into `BoundedQFun` -/

/-- Embed any sparse GMM Q-function $Q_{\boldsymbol{\Omega}}$ on $\mathbb{R}^{D_s} \times
\mathfrak{A}$ into the Banach space `BoundedQFun (StateVec Ds) A` equipped with the Borel
$\sigma$-algebra on $\mathbb{R}^{D_s}$ and discrete $\sigma$-algebra on the finite action space
$\mathfrak{A}$. -/
noncomputable def evalSGMMToBoundedQFun {Ds K J : ℕ} {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (Ω : SGMMParams Ds K J A) :
    BoundedQFun (StateVec Ds) A :=
  BoundedMeasurableFun.ofFun
    (Function.uncurry (evalSGMM Ω))
    (measurable_evalSGMM Ω)
    ⟨∑ k : Fin K, ∑ a' : A, |∏ j : Fin J, Ω.upsilon j k a'|,
      fun sa ↦ abs_evalSGMM_le_uniform Ω sa.1 sa.2⟩

@[simp]
theorem evalSGMMToBoundedQFun_apply {Ds K J : ℕ} {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (Ω : SGMMParams Ds K J A)
    (sa : StateVec Ds × A) :
    evalSGMMToBoundedQFun Ω sa = evalSGMM Ω sa.1 sa.2 := by
  exact BoundedMeasurableFun.ofFun_apply _ _ _ sa

/-- Embed the restriction of a sparse GMM Q-function $Q_{\boldsymbol{\Omega}}$ to a state space
subset $\mathfrak{S} \subseteq \mathbb{R}^{D_s}$ into `BoundedQFun S A`. -/
noncomputable def evalSGMMOnToBoundedQFun {Ds K J : ℕ} {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (S : Set (StateVec Ds))
    (Ω : SGMMParams Ds K J A) : BoundedQFun S A :=
  BoundedMeasurableFun.ofFun
    (evalSGMMOn S Ω)
    (measurable_evalSGMMOn S Ω)
    ⟨∑ k : Fin K, ∑ a' : A, |∏ j : Fin J, Ω.upsilon j k a'|,
      fun sa ↦ by
        rw [evalSGMMOn_apply]
        exact abs_evalSGMM_le_uniform Ω sa.1.1 sa.2⟩

@[simp]
theorem evalSGMMOnToBoundedQFun_apply {Ds K J : ℕ} {A : Type*} [Fintype A]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] (S : Set (StateVec Ds))
    (Ω : SGMMParams Ds K J A) (sa : S × A) :
    evalSGMMOnToBoundedQFun S Ω sa = evalSGMM Ω sa.1.1 sa.2 :=
  (BoundedMeasurableFun.ofFun_apply _ _ _ sa).trans (evalSGMMOn_apply S Ω sa)

/-! ### Continuous-State Non-Vacuity Witness -/

/-- Non-vacuity witness on the continuous Borel Euclidean state space $\mathbb{R}^2$ with finite
action space `Fin 2` and discount factor $\alpha = 1/2$: there exist a non-trivial Markov
transition kernel $P$, a non-constant sparse GMM bounded measurable reward $r$, and a non-constant
Borel-measurable policy $\mu$ such that both the policy Bellman mapping
$\mathcal{T}_\mu^\diamond$ and the greedy Bellman mapping $\mathcal{T}^\diamond$ admit unique fixed
points in `BoundedQFun (StateVec 2) (Fin 2)`. -/
theorem exists_continuousState_bellmanFixedPoints_nonvacuous :
    ∃ (P : Kernel (StateVec 2 × Fin 2) (StateVec 2)) (_ : IsMarkovKernel P)
      (r : BoundedQFun (StateVec 2) (Fin 2)) (μ : Policy (StateVec 2) (Fin 2))
      (hμ : Measurable μ),
      (∃ s₁ s₂, μ s₁ ≠ μ s₂) ∧
      (∃ sa₁ sa₂, r sa₁ ≠ r sa₂) ∧
      (∃! Q : BoundedQFun (StateVec 2) (Fin 2), Q ∈ bellmanFixedPointSet P r (1 / 2) μ hμ) ∧
      (∃! Q : BoundedQFun (StateVec 2) (Fin 2), Q ∈ greedyBellmanFixedPointSet P r (1 / 2)) := by
  let step : StateVec 2 × Fin 2 → StateVec 2 :=
    fun sa ↦ (1 / 2 : ℝ) • sa.1 + if sa.2 = 0 then 0 else EuclideanSpace.single 0 1
  have hstep : Measurable step := by
    have hsmul : Measurable (fun s : StateVec 2 ↦ (1 / 2 : ℝ) • s) :=
      (continuous_id.const_smul (1 / 2 : ℝ)).measurable
    refine (hsmul.comp measurable_fst).add ?_
    exact (Measurable.of_discrete (f := fun a : Fin 2 ↦
      if a = 0 then (0 : StateVec 2) else EuclideanSpace.single 0 1)).comp measurable_snd
  let P : Kernel (StateVec 2 × Fin 2) (StateVec 2) := Kernel.deterministic step hstep
  let Ω : SGMMParams 2 1 1 (Fin 2) :=
    { upsilon := fun _ _ a ↦ if a = 0 then 1 else 2
      means := fun _ ↦ 0
      covs := fun _ ↦ PDMatrix.one 2 }
  let r : BoundedQFun (StateVec 2) (Fin 2) := evalSGMMToBoundedQFun Ω
  let μ : Policy (StateVec 2) (Fin 2) := fun s ↦ if 0 ≤ s.ofLp 0 then 1 else 0
  have hcoord : Measurable (fun s : StateVec 2 ↦ s.ofLp 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.measurable
  have hμ : Measurable μ := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_le measurable_const hcoord
  have hα₀ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hα₁ : (1 / 2 : ℝ) < 1 := by norm_num
  refine ⟨P, inferInstance, r, μ, hμ, ?_, ?_,
    existsUnique_policyBellmanFixedPoint P r (1 / 2) hα₀ hα₁ μ hμ,
    existsUnique_greedyBellmanFixedPoint P r (1 / 2) hα₀ hα₁⟩
  · let sneg : StateVec 2 := WithLp.toLp 2 (fun _ : Fin 2 ↦ (-1 : ℝ))
    refine ⟨0, sneg, ?_⟩
    have h0 : μ 0 = 1 := by simp [μ]
    have h1 : μ sneg = 0 := by simp [μ, sneg]
    rw [h0, h1]
    decide
  · refine ⟨(0, 0), (0, 1), ?_⟩
    have hr0 : r (0, 0) = 1 := by simp [r, Ω, evalSGMM_def]
    have hr1 : r (0, 1) = 2 := by simp [r, Ω, evalSGMM_def]
    rw [hr0, hr1]
    norm_num

end Papers.arxiv_2509_14585
