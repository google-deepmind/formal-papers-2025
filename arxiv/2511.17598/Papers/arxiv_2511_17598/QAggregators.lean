module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhizuo Chen, Theodore T. Allen,
   "Non-stationary and Varying-discounting Markov Decision Processes for Reinforcement
   Learning", arXiv:2511.17598 (v2), https://arxiv.org/abs/2511.17598. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized Q-Learning Aggregators for Non-Stationary MDPs

This module formalizes the generalized Q-learning aggregator framework from Section 3.3 of
Zhizuo Chen and Theodore T. Allen, *Non-stationary and Varying-discounting Markov Decision
Processes for Reinforcement Learning* (`arXiv:2511.17598v2`), in Lean with standard Lean axioms.

## Main declarations

- `QTensor`, `maxActionQ`, `tensorMaxAbs`: action-value tensor representation
  $\mathbb{R}^{|A| \times n \times l}$, action maximization, and entrywise sup-norm.
- `IsMaxQPreserving`, `IsNonexpansiveQAgg`, `isMaxQPreserving_const_eq`: track-and-lag
  invariance and sup-norm nonexpansiveness conditions on generalized Q-learning aggregators.
- `abs_max_min_sub_max_min_le`, `abs_max_min_sub_max_min_le_univ`: sup-norm Lipschitz stability
  of max-min aggregation over arbitrary nonempty subsets of track-lag indices.
- `weightedQAgg`, `isMaxQPreserving_weightedQAgg`, `isNonexpansiveQAgg_weightedQAgg`: general
  convex-combination aggregator stability.
- `classicQAgg`, `averagedQAgg`, `maxminQAgg`, `wtAvgQAgg`, `ptMxmQAgg` (and their
  `IsMaxQPreserving` and `IsNonexpansiveQAgg` proofs): NVMDP-Q / classic Q-learning, Averaged
  Q-learning, Maxmin Q-learning, Weighted-Average Q-learning (WtAvg-Q), and
  Present-Track-Maxmin Q-learning (PTMxm-Q).

## Source correspondence

Compiled LaTeX labels from `NVMDP.tex` (`arXiv:2511.17598v2`):

- `tensor-geq-def-nvmdp` (Section 3.3): `QTensor`.
- `asm:geq-f-maxq-cond` (Assumption 3.1): `IsMaxQPreserving`.
- `asm:geq-f-absbnd-cond` (Assumption 3.2): `IsNonexpansiveQAgg`.
- `thm:maxmin-q-learn-inequal` (Lemma 3.4): `abs_max_min_sub_max_min_le` and
  `abs_max_min_sub_max_min_le_univ`.
- `algo:q-learn-nvmdp` and `geq-learn-clascmdp-upd` ($n = l = 1$, NVMDP-Q / classic Q-learning):
  `classicQAgg`, `isMaxQPreserving_classicQAgg`, `isNonexpansiveQAgg_classicQAgg`.
- `avg-q-learn-f` (Averaged Q-learning): `averagedQAgg`, `isMaxQPreserving_averagedQAgg`,
  `isNonexpansiveQAgg_averagedQAgg`.
- `mmx-q-learn-f` (Maxmin Q-learning): `maxminQAgg`, `isMaxQPreserving_maxminQAgg`,
  `isNonexpansiveQAgg_maxminQAgg`.
- `wta-q-learn-f` (Weighted-Average Q-learning, WtAvg-Q): `wtAvgQAgg`,
  `isMaxQPreserving_wtAvgQAgg`, `isNonexpansiveQAgg_wtAvgQAgg`.
- `ptm-q-learn-f` (Present-Track-Maxmin Q-learning, PTMxm-Q): `ptMxmQAgg`,
  `isMaxQPreserving_ptMxmQAgg`, `isNonexpansiveQAgg_ptMxmQAgg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_17598

/-- Action-value tensor $Q(s, \cdot) \in \mathbb{R}^{|A| \times n \times l}$ at a fixed state,
indexed by action $a \in A$, estimation track $i \in \mathrm{Fin}\, n$, and history lag
$j \in \mathrm{Fin}\, l$. -/
abbrev QTensor (A : Type*) (n l : ℕ) := A → Fin n → Fin l → ℝ

section Helpers

private lemma abs_sup'_sub_sup'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u v : ι → ℝ) :
    |s.sup' hs u - s.sup' hs v| ≤ s.sup' hs (fun x ↦ |u x - v x|) := by
  have half : ∀ f g : ι → ℝ,
      s.sup' hs f ≤ s.sup' hs g + s.sup' hs (fun x ↦ |f x - g x|) := by
    intro f g
    refine Finset.sup'_le hs _ fun x hx ↦ ?_
    have h1 : g x ≤ s.sup' hs g := Finset.le_sup' g hx
    have h2 : f x - g x ≤ |f x - g x| := le_abs_self _
    have h3 : |f x - g x| ≤ s.sup' hs (fun y ↦ |f y - g y|) :=
      Finset.le_sup' (fun y ↦ |f y - g y|) hx
    linarith
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [half u v]
  · have hcomm :
        s.sup' hs (fun x ↦ |v x - u x|) = s.sup' hs (fun x ↦ |u x - v x|) :=
      Finset.sup'_congr hs rfl fun x _ ↦ abs_sub_comm (v x) (u x)
    linarith [half v u, hcomm]

private lemma abs_inf'_sub_inf'_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (u v : ι → ℝ) :
    |s.inf' hs u - s.inf' hs v| ≤ s.sup' hs (fun x ↦ |u x - v x|) := by
  have half : ∀ f g : ι → ℝ,
      s.inf' hs f ≤ s.inf' hs g + s.sup' hs (fun x ↦ |f x - g x|) := by
    intro f g
    have hle : s.inf' hs f - s.sup' hs (fun x ↦ |f x - g x|) ≤ s.inf' hs g := by
      refine Finset.le_inf' hs _ fun x hx ↦ ?_
      have h1 : s.inf' hs f ≤ f x := Finset.inf'_le f hx
      have h2 : f x - g x ≤ |f x - g x| := le_abs_self _
      have h3 : |f x - g x| ≤ s.sup' hs (fun y ↦ |f y - g y|) :=
        Finset.le_sup' (fun y ↦ |f y - g y|) hx
      linarith
    linarith
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [half u v]
  · have hcomm :
        s.sup' hs (fun x ↦ |v x - u x|) = s.sup' hs (fun x ↦ |u x - v x|) :=
      Finset.sup'_congr hs rfl fun x _ ↦ abs_sub_comm (v x) (u x)
    linarith [half v u, hcomm]

end Helpers

section ActionMax

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Maximum of an action-value vector over a finite nonempty action space $A$. -/
def maxActionQ (q : A → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty q

theorem maxActionQ_def (q : A → ℝ) :
    maxActionQ q = Finset.univ.sup' Finset.univ_nonempty q :=
  rfl

theorem le_maxActionQ (q : A → ℝ) (a : A) : q a ≤ maxActionQ q :=
  Finset.le_sup' q (Finset.mem_univ a)

@[simp, grind =]
theorem maxActionQ_le_iff (q : A → ℝ) (c : ℝ) :
    maxActionQ q ≤ c ↔ ∀ a : A, q a ≤ c := by
  simp [maxActionQ]

@[simp]
theorem maxActionQ_const (c : ℝ) :
    maxActionQ (fun _ : A ↦ c) = c := by
  simp [maxActionQ]

private lemma abs_maxActionQ_sub_le (q q' : A → ℝ) :
    |maxActionQ q - maxActionQ q'| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |q a - q' a|) :=
  abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty q q'

end ActionMax

section Weighted

variable {A : Type*} [Fintype A] [Nonempty A] {n l : ℕ}

/-- General weighted Q-learning aggregator
$f_w(Q) = \max_{a \in A} \sum_{i, j} w(i, j) Q^{(i, j)}(a)$. -/
def weightedQAgg (w : Fin n → Fin l → ℝ) (Q : QTensor A n l) : ℝ :=
  maxActionQ (fun a ↦ ∑ i : Fin n, ∑ j : Fin l, w i j * Q a i j)

theorem weightedQAgg_def (w : Fin n → Fin l → ℝ) (Q : QTensor A n l) :
    weightedQAgg w Q = maxActionQ (fun a ↦ ∑ i : Fin n, ∑ j : Fin l, w i j * Q a i j) :=
  rfl

@[simp]
theorem weightedQAgg_const (w : Fin n → Fin l → ℝ) (hw : ∑ i : Fin n, ∑ j : Fin l, w i j = 1)
    (v : A → ℝ) :
    weightedQAgg w (fun a _ _ ↦ v a) = maxActionQ v := by
  have hfun : (fun a : A ↦ ∑ i : Fin n, ∑ j : Fin l, w i j * v a) = v := by
    ext a
    simp only [← Finset.sum_mul, hw, one_mul]
  rw [weightedQAgg_def, hfun]

/-- Sup-norm stability of max-min aggregation over any nonempty subset $F$ of track-lag pairs:
the difference between $\max_{a \in A} \min_{(i, j) \in F} Q^{(i, j)}(a)$ and
$\max_{a \in A} \min_{(i, j) \in F} {Q'}^{(i, j)}(a)$ is bounded in absolute value by
$\max_{a \in A,\, (i, j) \in F} |Q^{(i, j)}(a) - {Q'}^{(i, j)}(a)|$. -/
theorem abs_max_min_sub_max_min_le (Q Q' : QTensor A n l) (F : Finset (Fin n × Fin l))
    (hF : F.Nonempty) :
    |Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F.inf' hF (fun p ↦ Q a p.1 p.2)) -
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F.inf' hF (fun p ↦ Q' a p.1 p.2))| ≤
      (Finset.univ ×ˢ F).sup' (Finset.univ_nonempty.product hF)
        (fun q ↦ |Q q.1 q.2.1 q.2.2 - Q' q.1 q.2.1 q.2.2|) := by
  refine le_trans (abs_sup'_sub_sup'_le Finset.univ Finset.univ_nonempty _ _) ?_
  refine Finset.sup'_le _ _ fun a _ ↦ ?_
  refine le_trans (abs_inf'_sub_inf'_le F hF (fun p ↦ Q a p.1 p.2) (fun p ↦ Q' a p.1 p.2)) ?_
  refine Finset.sup'_le hF _ fun p hp ↦ ?_
  exact Finset.le_sup' (fun q : A × Fin n × Fin l ↦ |Q q.1 q.2.1 q.2.2 - Q' q.1 q.2.1 q.2.2|)
    (Finset.mk_mem_product (Finset.mem_univ a) hp)

end Weighted

section Core

variable {A : Type*} [Fintype A] [Nonempty A] {n l : ℕ} [NeZero n] [NeZero l]

/-- Entrywise maximum norm $\max_{a, i, j} |Q^{(i, j)}(a)|$ of an action-value tensor. -/
def tensorMaxAbs (Q : QTensor A n l) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2|)

theorem tensorMaxAbs_def (Q : QTensor A n l) :
    tensorMaxAbs Q =
      Finset.univ.sup' Finset.univ_nonempty (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2|) :=
  rfl

theorem abs_le_tensorMaxAbs (Q : QTensor A n l) (a : A) (i : Fin n) (j : Fin l) :
    |Q a i j| ≤ tensorMaxAbs Q :=
  Finset.le_sup' (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2|)
    (Finset.mem_univ (a, i, j))

theorem tensorMaxAbs_nonneg (Q : QTensor A n l) : 0 ≤ tensorMaxAbs Q := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  exact le_trans (abs_nonneg _)
    (abs_le_tensorMaxAbs Q a₀ ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos l⟩)

@[simp, grind =]
theorem tensorMaxAbs_le_iff (Q : QTensor A n l) (c : ℝ) :
    tensorMaxAbs Q ≤ c ↔ ∀ a i j, |Q a i j| ≤ c := by
  simp only [tensorMaxAbs, Finset.sup'_le_iff, Finset.mem_univ, forall_true_left, Prod.forall]

/-- Track-and-lag invariance condition on a generalized Q-learning aggregator: if all
estimation tracks and history lags agree for each action, the aggregator returns the global
maximum entry $\max_{a, i, j} Q^{(i, j)}(a)$. -/
def IsMaxQPreserving (f : QTensor A n l → ℝ) : Prop :=
  ∀ (Q : QTensor A n l), (∀ a i i' j j', Q a i j = Q a i' j') →
    f Q = Finset.univ.sup' Finset.univ_nonempty (fun p : A × Fin n × Fin l ↦ Q p.1 p.2.1 p.2.2)

theorem isMaxQPreserving_def (f : QTensor A n l → ℝ) :
    IsMaxQPreserving f =
      ∀ (Q : QTensor A n l), (∀ a i i' j j', Q a i j = Q a i' j') →
        f Q =
          Finset.univ.sup' Finset.univ_nonempty (fun p : A × Fin n × Fin l ↦ Q p.1 p.2.1 p.2.2) :=
  rfl

@[simp, grind =]
theorem isMaxQPreserving_iff (f : QTensor A n l → ℝ) :
    IsMaxQPreserving f ↔
      ∀ (Q : QTensor A n l), (∀ a i i' j j', Q a i j = Q a i' j') →
        f Q =
          Finset.univ.sup' Finset.univ_nonempty (fun p : A × Fin n × Fin l ↦ Q p.1 p.2.1 p.2.2) :=
  Iff.rfl

/-- If every track and lag of $Q$ equals $v(a)$ for each action $a$, any
track-and-lag-invariant aggregator evaluates to $\max_{a \in A} v(a)$. -/
theorem isMaxQPreserving_const_eq {f : QTensor A n l → ℝ} (hf : IsMaxQPreserving f)
    (Q : QTensor A n l) (v : A → ℝ) (hQ : ∀ a i j, Q a i j = v a) :
    f Q = maxActionQ v := by
  have hconst : ∀ a i i' j j', Q a i j = Q a i' j' := fun a i i' j j' ↦ by
    rw [hQ a i j, hQ a i' j']
  rw [hf Q hconst]
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [hQ]
    exact le_maxActionQ v p.1
  · rw [maxActionQ_le_iff]
    intro a
    rw [← hQ a ⟨0, NeZero.pos n⟩ ⟨0, NeZero.pos l⟩]
    exact Finset.le_sup' (fun p : A × Fin n × Fin l ↦ Q p.1 p.2.1 p.2.2)
      (Finset.mem_univ (a, ⟨0, NeZero.pos n⟩, ⟨0, NeZero.pos l⟩))

/-- A generalized Q-learning aggregator satisfies the track-and-lag invariance condition if and
only if it reduces to `maxActionQ v` on every tensor constant across tracks and lags. -/
theorem isMaxQPreserving_iff_const (f : QTensor A n l → ℝ) :
    IsMaxQPreserving f ↔ ∀ v : A → ℝ, f (fun a _ _ ↦ v a) = maxActionQ v := by
  refine ⟨fun hf v ↦ isMaxQPreserving_const_eq hf (fun a _ _ ↦ v a) v fun _ _ _ ↦ rfl, ?_⟩
  intro hconst Q hQ
  let i₀ : Fin n := ⟨0, NeZero.pos n⟩
  let j₀ : Fin l := ⟨0, NeZero.pos l⟩
  let v : A → ℝ := fun a ↦ Q a i₀ j₀
  have hQv : ∀ a i j, Q a i j = v a := fun a i j ↦ hQ a i i₀ j j₀
  have hQ_eq : Q = fun a _ _ ↦ v a := funext fun a ↦ funext fun i ↦ funext fun j ↦ hQv a i j
  rw [hQ_eq, hconst v]
  refine le_antisymm ?_ ?_
  · rw [maxActionQ_le_iff]
    intro a
    exact Finset.le_sup' (fun p : A × Fin n × Fin l ↦ v p.1)
      (Finset.mem_univ (a, i₀, j₀))
  · exact Finset.sup'_le _ _ fun p _ ↦ le_maxActionQ v p.1

/-- Entrywise sup-norm nonexpansiveness condition on a generalized Q-learning aggregator:
$|f(Q) - f(Q')| \le \max_{a, i, j} |Q^{(i, j)}(a) - {Q'}^{(i, j)}(a)|$. -/
def IsNonexpansiveQAgg (f : QTensor A n l → ℝ) : Prop :=
  ∀ (Q Q' : QTensor A n l),
    |f Q - f Q'| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|)

theorem isNonexpansiveQAgg_def (f : QTensor A n l → ℝ) :
    IsNonexpansiveQAgg f =
      ∀ (Q Q' : QTensor A n l),
        |f Q - f Q'| ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|) :=
  rfl

@[simp, grind =]
theorem isNonexpansiveQAgg_iff (f : QTensor A n l → ℝ) :
    IsNonexpansiveQAgg f ↔
      ∀ (Q Q' : QTensor A n l),
        |f Q - f Q'| ≤
          Finset.univ.sup' Finset.univ_nonempty
            (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|) :=
  Iff.rfl

/-- Characterization of sup-norm nonexpansiveness in terms of `tensorMaxAbs`. -/
theorem isNonexpansiveQAgg_iff_tensorMaxAbs (f : QTensor A n l → ℝ) :
    IsNonexpansiveQAgg f ↔ ∀ Q Q' : QTensor A n l, |f Q - f Q'| ≤ tensorMaxAbs (Q - Q') :=
  Iff.rfl

/-- Global entrywise sup-norm bound for max-min aggregation over any nonempty subset $F$ of
track-lag pairs. -/
theorem abs_max_min_sub_max_min_le_univ (Q Q' : QTensor A n l) (F : Finset (Fin n × Fin l))
    (hF : F.Nonempty) :
    |Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F.inf' hF (fun p ↦ Q a p.1 p.2)) -
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F.inf' hF (fun p ↦ Q' a p.1 p.2))| ≤
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|) := by
  refine le_trans (abs_max_min_sub_max_min_le Q Q' F hF) ?_
  refine Finset.sup'_le _ _ fun q _ ↦ ?_
  exact Finset.le_sup' (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|)
    (Finset.mem_univ q)

/-- Any weighted Q-learning aggregator whose weights sum to $1$ satisfies the track-and-lag
invariance condition. -/
theorem isMaxQPreserving_weightedQAgg {w : Fin n → Fin l → ℝ}
    (hw_sum : ∑ i : Fin n, ∑ j : Fin l, w i j = 1) :
    IsMaxQPreserving (weightedQAgg w : QTensor A n l → ℝ) :=
  (isMaxQPreserving_iff_const (weightedQAgg w)).mpr (weightedQAgg_const w hw_sum)

/-- Any convex-weighted Q-learning aggregator (nonnegative weights summing to $1$) is
nonexpansive in the entrywise maximum norm. -/
theorem isNonexpansiveQAgg_weightedQAgg {w : Fin n → Fin l → ℝ}
    (hw_nonneg : ∀ i j, 0 ≤ w i j) (hw_sum : ∑ i : Fin n, ∑ j : Fin l, w i j = 1) :
    IsNonexpansiveQAgg (weightedQAgg w : QTensor A n l → ℝ) := by
  intro Q Q'
  let M : ℝ :=
    Finset.univ.sup' Finset.univ_nonempty
      (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|)
  refine le_trans (abs_maxActionQ_sub_le _ _) ?_
  refine Finset.sup'_le _ _ fun a _ ↦ ?_
  have hdiff :
      (∑ i : Fin n, ∑ j : Fin l, w i j * Q a i j) -
        (∑ i : Fin n, ∑ j : Fin l, w i j * Q' a i j) =
        ∑ i : Fin n, ∑ j : Fin l, w i j * (Q a i j - Q' a i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdiff]
  have habs :
      |∑ i : Fin n, ∑ j : Fin l, w i j * (Q a i j - Q' a i j)| ≤
        ∑ i : Fin n, ∑ j : Fin l, w i j * |Q a i j - Q' a i j| := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [abs_mul, abs_of_nonneg (hw_nonneg i j)]
  refine le_trans habs ?_
  have hbound :
      ∑ i : Fin n, ∑ j : Fin l, w i j * |Q a i j - Q' a i j| ≤
        ∑ i : Fin n, ∑ j : Fin l, w i j * M := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun p : A × Fin n × Fin l ↦ |Q p.1 p.2.1 p.2.2 - Q' p.1 p.2.1 p.2.2|)
        (Finset.mem_univ (a, i, j)))
      (hw_nonneg i j)
  have hsum_M : ∑ i : Fin n, ∑ j : Fin l, w i j * M = M := by
    simp only [← Finset.sum_mul, hw_sum, one_mul]
  exact le_trans hbound hsum_M.le

end Core

section Variants

variable {A : Type*} [Fintype A] [Nonempty A]

/-- Classic Q-learning (and single-track single-lag NVMDP-Q-learning) aggregator
$f(Q) = \max_{a \in A} Q^{(0, 0)}(a)$ for $n = l = 1$. -/
def classicQAgg (Q : QTensor A 1 1) : ℝ :=
  maxActionQ (fun a ↦ Q a 0 0)

theorem classicQAgg_def (Q : QTensor A 1 1) :
    classicQAgg Q = maxActionQ (fun a ↦ Q a 0 0) :=
  rfl

@[simp]
theorem classicQAgg_const (v : A → ℝ) :
    classicQAgg (fun a _ _ ↦ v a) = maxActionQ v :=
  rfl

private lemma classicQAgg_eq_weightedQAgg :
    (classicQAgg : QTensor A 1 1 → ℝ) = weightedQAgg (fun _ _ ↦ 1) := by
  ext Q
  simp [classicQAgg, weightedQAgg]

/-- Classic Q-learning satisfies the track-and-lag invariance condition. -/
theorem isMaxQPreserving_classicQAgg :
    IsMaxQPreserving (classicQAgg : QTensor A 1 1 → ℝ) := by
  rw [classicQAgg_eq_weightedQAgg]
  exact isMaxQPreserving_weightedQAgg (by simp)

/-- Classic Q-learning is nonexpansive in the entrywise maximum norm. -/
theorem isNonexpansiveQAgg_classicQAgg :
    IsNonexpansiveQAgg (classicQAgg : QTensor A 1 1 → ℝ) := by
  rw [classicQAgg_eq_weightedQAgg]
  exact isNonexpansiveQAgg_weightedQAgg (fun _ _ ↦ zero_le_one) (by simp)

section GenericDims

variable {n l : ℕ}

/-- Averaged Q-learning aggregator
$f(Q) = \max_{a \in A} \frac{1}{nl} \sum_{i = 0}^{n - 1} \sum_{j = 0}^{l - 1} Q^{(i, j)}(a)$. -/
noncomputable def averagedQAgg (Q : QTensor A n l) : ℝ :=
  maxActionQ (fun a ↦ (1 / ((n : ℝ) * (l : ℝ))) * ∑ i : Fin n, ∑ j : Fin l, Q a i j)

theorem averagedQAgg_def (Q : QTensor A n l) :
    averagedQAgg Q =
      maxActionQ (fun a ↦ (1 / ((n : ℝ) * (l : ℝ))) * ∑ i : Fin n, ∑ j : Fin l, Q a i j) :=
  rfl

private lemma averagedQAgg_eq_weightedQAgg :
    (averagedQAgg : QTensor A n l → ℝ) = weightedQAgg (fun _ _ ↦ 1 / ((n : ℝ) * (l : ℝ))) := by
  ext Q
  simp only [averagedQAgg, weightedQAgg, Finset.mul_sum]

/-- Weighted-Average Q-learning (WtAvg-Q) aggregator for track $i$ with lag decay $\lambda$ and
current-track weight $\eta$. For $n = 1$, the current-track and other-track weights are set to
$1$ and $0$, respectively. -/
noncomputable def wtAvgQAgg (lam eta : ℝ) (i : Fin n) (Q : QTensor A n l) : ℝ :=
  let wSelf : ℝ := if n = 1 then 1 else eta
  let wOther : ℝ := if n = 1 then 0 else (1 - eta) / ((n : ℝ) - 1)
  maxActionQ fun a ↦
    wSelf * (∑ j : Fin l, lam ^ (j : ℕ) * ((1 - lam) / (1 - lam ^ l)) * Q a i j) +
    wOther * (∑ i' ∈ Finset.univ.erase i,
      ∑ j : Fin l, lam ^ (j : ℕ) * ((1 - lam) / (1 - lam ^ l)) * Q a i' j)

theorem wtAvgQAgg_def (lam eta : ℝ) (i : Fin n) (Q : QTensor A n l) :
    wtAvgQAgg lam eta i Q =
      let wSelf : ℝ := if n = 1 then 1 else eta
      let wOther : ℝ := if n = 1 then 0 else (1 - eta) / ((n : ℝ) - 1)
      maxActionQ fun a ↦
        wSelf * (∑ j : Fin l, lam ^ (j : ℕ) * ((1 - lam) / (1 - lam ^ l)) * Q a i j) +
        wOther * (∑ i' ∈ Finset.univ.erase i,
          ∑ j : Fin l, lam ^ (j : ℕ) * ((1 - lam) / (1 - lam ^ l)) * Q a i' j) :=
  rfl

private noncomputable def wtAvgTrackWeight (n : ℕ) (eta : ℝ) (i i' : Fin n) : ℝ :=
  if n = 1 then (if i' = i then 1 else 0)
  else (if i' = i then eta else (1 - eta) / ((n : ℝ) - 1))

private noncomputable def wtAvgLagWeight (l : ℕ) (lam : ℝ) (j : Fin l) : ℝ :=
  lam ^ (j : ℕ) * ((1 - lam) / (1 - lam ^ l))

private noncomputable def wtAvgWeight (n l : ℕ) (lam eta : ℝ) (i i' : Fin n) (j : Fin l) : ℝ :=
  wtAvgTrackWeight n eta i i' * wtAvgLagWeight l lam j

private lemma wtAvgQAgg_eq_weightedQAgg (lam eta : ℝ) (i : Fin n) :
    (wtAvgQAgg lam eta i : QTensor A n l → ℝ) = weightedQAgg (wtAvgWeight n l lam eta i) := by
  ext Q
  simp only [wtAvgQAgg, weightedQAgg]
  congr 1
  ext a
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  · simp only [wtAvgWeight, wtAvgTrackWeight, wtAvgLagWeight, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' hi' ↦ ?_
    have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [wtAvgWeight, wtAvgTrackWeight, wtAvgLagWeight, hne, ↓reduceIte]
    ring

end GenericDims

section NonzeroDims

variable {n l : ℕ} [NeZero n] [NeZero l]

private lemma averagedWeight_sum_one :
    ∑ _i : Fin n, ∑ _j : Fin l, (1 / ((n : ℝ) * (l : ℝ))) = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

@[simp]
theorem averagedQAgg_const (v : A → ℝ) :
    averagedQAgg (fun a _ _ ↦ v a : QTensor A n l) = maxActionQ v := by
  rw [averagedQAgg_eq_weightedQAgg]
  exact weightedQAgg_const (fun _ _ ↦ 1 / ((n : ℝ) * (l : ℝ))) averagedWeight_sum_one v

/-- Averaged Q-learning satisfies the track-and-lag invariance condition. -/
theorem isMaxQPreserving_averagedQAgg :
    IsMaxQPreserving (averagedQAgg : QTensor A n l → ℝ) := by
  rw [averagedQAgg_eq_weightedQAgg]
  exact isMaxQPreserving_weightedQAgg averagedWeight_sum_one

/-- Averaged Q-learning is nonexpansive in the entrywise maximum norm. -/
theorem isNonexpansiveQAgg_averagedQAgg :
    IsNonexpansiveQAgg (averagedQAgg : QTensor A n l → ℝ) := by
  rw [averagedQAgg_eq_weightedQAgg]
  exact isNonexpansiveQAgg_weightedQAgg (fun _ _ ↦ by positivity) averagedWeight_sum_one

/-- Maxmin Q-learning aggregator
$f(Q) = \max_{a \in A} \min_{i, j} Q^{(i, j)}(a)$. -/
def maxminQAgg (Q : QTensor A n l) : ℝ :=
  maxActionQ (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin l ↦ Q a p.1 p.2))

theorem maxminQAgg_def (Q : QTensor A n l) :
    maxminQAgg Q =
      maxActionQ
        (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun p : Fin n × Fin l ↦ Q a p.1 p.2)) :=
  rfl

@[simp]
theorem maxminQAgg_const (v : A → ℝ) :
    maxminQAgg (fun a _ _ ↦ v a : QTensor A n l) = maxActionQ v := by
  simp [maxminQAgg]

/-- Maxmin Q-learning satisfies the track-and-lag invariance condition. -/
theorem isMaxQPreserving_maxminQAgg :
    IsMaxQPreserving (maxminQAgg : QTensor A n l → ℝ) :=
  (isMaxQPreserving_iff_const _).mpr maxminQAgg_const

/-- Maxmin Q-learning is nonexpansive in the entrywise maximum norm. -/
theorem isNonexpansiveQAgg_maxminQAgg :
    IsNonexpansiveQAgg (maxminQAgg : QTensor A n l → ℝ) :=
  fun Q Q' ↦ abs_max_min_sub_max_min_le_univ Q Q' Finset.univ Finset.univ_nonempty

private lemma wtAvgTrackWeight_sum_one (eta : ℝ) (i : Fin n) :
    ∑ i' : Fin n, wtAvgTrackWeight n eta i i' = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  by_cases hn1 : n = 1
  · simp [wtAvgTrackWeight, hn1]
  · have hn_ge : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hn_gt : 1 < n := lt_of_le_of_ne hn_ge (Ne.symm hn1)
    have hsub_ne : (n : ℝ) - 1 ≠ 0 := by
      have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn_gt
      linarith
    have hcard : (Finset.univ.erase i).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub hn_ge]
    have herase :
        ∑ i' ∈ Finset.univ.erase i, wtAvgTrackWeight n eta i i' =
          ((n - 1 : ℕ) : ℝ) * ((1 - eta) / ((n : ℝ) - 1)) := by
      have hcongr :
          ∑ i' ∈ Finset.univ.erase i, wtAvgTrackWeight n eta i i' =
            ∑ _i' ∈ Finset.univ.erase i, ((1 - eta) / ((n : ℝ) - 1)) := by
        refine Finset.sum_congr rfl fun i' hi' ↦ ?_
        have hne : i' ≠ i := (Finset.mem_erase.mp hi').1
        simp [wtAvgTrackWeight, hn1, hne]
      rw [hcongr, Finset.sum_const, hcard, nsmul_eq_mul]
    rw [herase, hcast]
    simp only [wtAvgTrackWeight, hn1, ↓reduceIte]
    field_simp [hsub_ne]
    ring

private lemma wtAvgLagWeight_sum_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∑ j : Fin l, wtAvgLagWeight l lam j = 1 := by
  have hpow_lt : lam ^ l < 1 := pow_lt_one₀ hlam0.le hlam1 (NeZero.ne l)
  have hdenom_ne : 1 - lam ^ l ≠ 0 := by linarith
  have hgeom : (∑ k ∈ Finset.range l, lam ^ k) * (1 - lam) = 1 - lam ^ l := by
    have h := geom_sum_mul lam l
    linarith
  have hsum : (∑ j : Fin l, lam ^ (j : ℕ)) * (1 - lam) = 1 - lam ^ l := by
    rwa [Fin.sum_univ_eq_sum_range]
  simp only [wtAvgLagWeight, ← Finset.sum_mul]
  calc
    (∑ j : Fin l, lam ^ (j : ℕ)) * ((1 - lam) / (1 - lam ^ l))
        = ((∑ j : Fin l, lam ^ (j : ℕ)) * (1 - lam)) / (1 - lam ^ l) := by ring
    _ = (1 - lam ^ l) / (1 - lam ^ l) := by rw [hsum]
    _ = 1 := div_self hdenom_ne

private lemma wtAvgWeight_sum_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (eta : ℝ) (i : Fin n) :
    ∑ i' : Fin n, ∑ j : Fin l, wtAvgWeight n l lam eta i i' j = 1 := by
  simp only [wtAvgWeight, ← Finset.mul_sum, wtAvgLagWeight_sum_one hlam0 hlam1, mul_one]
  exact wtAvgTrackWeight_sum_one eta i

private lemma wtAvgWeight_nonneg {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1) (i i' : Fin n) (j : Fin l) :
    0 ≤ wtAvgWeight n l lam eta i i' j := by
  have htrack : 0 ≤ wtAvgTrackWeight n eta i i' := by
    unfold wtAvgTrackWeight
    by_cases hn1 : n = 1
    · by_cases heq : i' = i <;> simp [hn1, heq]
    · by_cases heq : i' = i
      · simp [hn1, heq, heta0.le]
      · simp only [hn1, heq, ↓reduceIte]
        have hn_ge : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
        have hn_gt : 1 < n := lt_of_le_of_ne hn_ge (Ne.symm hn1)
        have hsub_pos : 0 < (n : ℝ) - 1 := by
          have : (1 : ℝ) < (n : ℝ) := Nat.one_lt_cast.mpr hn_gt
          linarith
        exact div_nonneg (by linarith) hsub_pos.le
  have hlag : 0 ≤ wtAvgLagWeight l lam j := by
    have hpow_lt : lam ^ l < 1 := pow_lt_one₀ hlam0.le hlam1 (NeZero.ne l)
    exact mul_nonneg (pow_nonneg hlam0.le _) (div_nonneg (by linarith) (by linarith))
  exact mul_nonneg htrack hlag

@[simp]
theorem wtAvgQAgg_const {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (i : Fin n)
    (v : A → ℝ) :
    wtAvgQAgg lam eta i (fun a _ _ ↦ v a : QTensor A n l) = maxActionQ v := by
  rw [wtAvgQAgg_eq_weightedQAgg]
  exact weightedQAgg_const (wtAvgWeight n l lam eta i)
    (wtAvgWeight_sum_one hlam0 hlam1 eta i) v

/-- Weighted-Average Q-learning (WtAvg-Q) satisfies the track-and-lag invariance condition for any
lag decay $\lambda \in (0, 1)$, track weight $\eta \in \mathbb{R}$, and track $i$. -/
theorem isMaxQPreserving_wtAvgQAgg {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (i : Fin n) :
    IsMaxQPreserving (wtAvgQAgg lam eta i : QTensor A n l → ℝ) := by
  rw [wtAvgQAgg_eq_weightedQAgg]
  exact isMaxQPreserving_weightedQAgg (wtAvgWeight_sum_one hlam0 hlam1 eta i)

/-- Weighted-Average Q-learning (WtAvg-Q) is nonexpansive in the entrywise maximum norm whenever
$\lambda \in (0, 1)$ and $\eta \in (0, 1)$. -/
theorem isNonexpansiveQAgg_wtAvgQAgg {lam eta : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (heta0 : 0 < eta) (heta1 : eta < 1) (i : Fin n) :
    IsNonexpansiveQAgg (wtAvgQAgg lam eta i : QTensor A n l → ℝ) := by
  rw [wtAvgQAgg_eq_weightedQAgg]
  exact isNonexpansiveQAgg_weightedQAgg
    (wtAvgWeight_nonneg hlam0 hlam1 heta0 heta1 i)
    (wtAvgWeight_sum_one hlam0 hlam1 eta i)

end NonzeroDims

section PTMxm

variable {n l : ℕ} [NeZero l]

/-- Present-Track-Maxmin Q-learning (PTMxm-Q) aggregator for track $i$:
$f_i(Q) = \max_{a \in A} \min_{0 \le j < l} Q^{(i, j)}(a)$. -/
def ptMxmQAgg (i : Fin n) (Q : QTensor A n l) : ℝ :=
  maxActionQ (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin l ↦ Q a i j))

theorem ptMxmQAgg_def (i : Fin n) (Q : QTensor A n l) :
    ptMxmQAgg i Q =
      maxActionQ (fun a ↦ Finset.univ.inf' Finset.univ_nonempty (fun j : Fin l ↦ Q a i j)) :=
  rfl

@[simp]
theorem ptMxmQAgg_const (i : Fin n) (v : A → ℝ) :
    ptMxmQAgg i (fun a _ _ ↦ v a : QTensor A n l) = maxActionQ v := by
  simp [ptMxmQAgg]

variable [NeZero n]

/-- Present-Track-Maxmin Q-learning (PTMxm-Q) satisfies the track-and-lag invariance condition. -/
theorem isMaxQPreserving_ptMxmQAgg (i : Fin n) :
    IsMaxQPreserving (ptMxmQAgg i : QTensor A n l → ℝ) :=
  (isMaxQPreserving_iff_const _).mpr (ptMxmQAgg_const i)

/-- Present-Track-Maxmin Q-learning (PTMxm-Q) is nonexpansive in the entrywise maximum norm. -/
theorem isNonexpansiveQAgg_ptMxmQAgg (i : Fin n) :
    IsNonexpansiveQAgg (ptMxmQAgg i : QTensor A n l → ℝ) := by
  intro Q Q'
  let F : Finset (Fin n × Fin l) := ({i} : Finset (Fin n)) ×ˢ Finset.univ
  have hF : F.Nonempty := (Finset.singleton_nonempty i).product Finset.univ_nonempty
  have hinf : ∀ R : QTensor A n l, ∀ a : A,
      Finset.univ.inf' Finset.univ_nonempty (fun j : Fin l ↦ R a i j) =
        F.inf' hF (fun p : Fin n × Fin l ↦ R a p.1 p.2) := by
    intro R a
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hF _ fun p hp ↦ ?_
      have hp1 : p.1 = i := Finset.mem_singleton.mp (Finset.mem_product.mp hp).1
      rw [hp1]
      exact Finset.inf'_le (fun j : Fin l ↦ R a i j) (Finset.mem_univ p.2)
    · refine Finset.le_inf' Finset.univ_nonempty _ fun j _ ↦ ?_
      exact Finset.inf'_le (fun p : Fin n × Fin l ↦ R a p.1 p.2)
        (Finset.mk_mem_product (Finset.mem_singleton_self i) (Finset.mem_univ j))
  have hrew : ∀ R : QTensor A n l,
      ptMxmQAgg i R =
        Finset.univ.sup' Finset.univ_nonempty (fun a ↦ F.inf' hF (fun p ↦ R a p.1 p.2)) := by
    intro R
    simp only [ptMxmQAgg, maxActionQ, hinf R]
  rw [hrew Q, hrew Q']
  exact abs_max_min_sub_max_min_le_univ Q Q' F hF

end PTMxm

end Variants

end Papers.arxiv_2511_17598
