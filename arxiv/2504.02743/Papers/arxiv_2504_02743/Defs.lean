module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aneesh Raghavan, M. Umar B. Niazi, and Karl H.
   Johansson, "Sequential Binary Hypothesis Testing with Competing Agents under Information
   Asymmetry", arXiv:2504.02743 (v1), https://arxiv.org/abs/2504.02743. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Competitive Sequential Binary Hypothesis Testing: Core Carriers and Policies

This module formalizes the binary hypothesis space, agent indexing, belief simplex, signaling
policies, belief fusion policies, threshold decision policies, and cost/error functionals from
Section II (`Problem Formulation`) of Aneesh Raghavan, M. Umar B. Niazi, and Karl H. Johansson,
*"Sequential Binary Hypothesis Testing with Competing Agents under Information Asymmetry"*
(`arXiv:2504.02743v1`, `main-cdc2025.tex`):

1. **States of nature and competing agents**: `Papers.arxiv_2504_02743.State`
   ($\Theta = \{\theta^0, \theta^1\}$) and `Papers.arxiv_2504_02743.Agent`
   ($\{\mathsf{A}, \mathsf{B}\}$), with involutive complements `State.other` and `Agent.other`.
2. **Binary beliefs**: `Papers.arxiv_2504_02743.BinaryBelief` ($\Delta(\Theta)$), with state
   evaluations `BinaryBelief.prob`, belief inversion `BinaryBelief.invert` ($1 - \pi$), uniform
   belief `BinaryBelief.uniform`, minimum uncertainty `BinaryBelief.minProb`, convex mixtures
   `BinaryBelief.mix`, and canonical `PMF State` embedding `BinaryBelief.toPMF`.
3. **Belief signaling, belief fusion, decision policies, and error functionals**:
   - `signaledBelief` and `inducedSignaledBelief` (Eq. (1), lines 189--202 and 322--331).
   - `fusedBelief` and `pathwiseFusedBelief` (Eq. (2), line 207).
   - `Decision`, `decisionPolicy` (Eq. (3), line 219), and `mapDecisionPolicy` (Eq. (11), line 429).
   - `fusedErrorProb` (Eq. (5), line 252) and `stageCost` (Problem (4), line 236).

## Main declarations

- `Papers.arxiv_2504_02743.State`, `Papers.arxiv_2504_02743.Agent`
- `Papers.arxiv_2504_02743.BinaryBelief`, `Papers.arxiv_2504_02743.Decision`
- `Papers.arxiv_2504_02743.signaledBelief`, `Papers.arxiv_2504_02743.inducedSignaledBelief`
- `Papers.arxiv_2504_02743.fusedBelief`, `Papers.arxiv_2504_02743.pathwiseFusedBelief`
- `Papers.arxiv_2504_02743.decisionPolicy`, `Papers.arxiv_2504_02743.mapDecisionPolicy`
- `Papers.arxiv_2504_02743.fusedErrorProb`, `Papers.arxiv_2504_02743.stageCost`

## Source correspondence

Corresponds to `main-cdc2025.tex`, Section II-A (`Setup`,
lines 133--156), Section II-B (`Belief Signaling and Decision Policies`, lines 166--228),
Section II-C (`Problem Definition`, Problem (4) and Eq. (5),
lines 229--268), and the signaling matrix representation in Section III-A (lines 322--331).
-/

public section

namespace Papers.arxiv_2504_02743

open Filter Finset Function MeasureTheory Set Topology
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory

/-! ### States of nature and competing agents -/

/-- Binary state of nature $\theta \in \Theta = \{\theta^0, \theta^1\}$. -/
inductive State : Type
  | theta0 : State
  | theta1 : State
  deriving DecidableEq, Repr

namespace State

instance instFintype : Fintype State where
  elems := {theta0, theta1}
  complete x := by cases x <;> simp

instance instMeasurableSpace : MeasurableSpace State := ⊤

instance instMeasurableSingletonClass : MeasurableSingletonClass State :=
  ⟨fun _ ↦ trivial⟩

/-- Complementary state $\theta^{\sim k}$ of a binary state $\theta^k$. -/
@[expose] def other : State → State
  | theta0 => theta1
  | theta1 => theta0

@[simp, grind =] theorem other_theta0 : theta0.other = theta1 := rfl

@[simp, grind =] theorem other_theta1 : theta1.other = theta0 := rfl

@[simp, grind =] theorem other_other (k : State) : k.other.other = k := by
  cases k <;> rfl

@[simp] theorem other_ne (k : State) : k.other ≠ k := by
  cases k <;> decide

@[simp] theorem ne_other (k : State) : k ≠ k.other :=
  (other_ne k).symm

theorem other_injective : Function.Injective other := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem eq_or_eq_other (k j : State) : j = k ∨ j = k.other := by
  cases k <;> cases j <;> simp

@[simp] theorem card_eq_two : Fintype.card State = 2 := rfl

theorem univ_eq : (Finset.univ : Finset State) = {theta0, theta1} := rfl

theorem sum_univ (f : State → ℝ) : ∑ k : State, f k = f theta0 + f theta1 := by
  rw [univ_eq, Finset.sum_pair (by decide)]

theorem sum_univ_ennreal (f : State → ℝ≥0∞) : ∑ k : State, f k = f theta0 + f theta1 := by
  rw [univ_eq, Finset.sum_pair (by decide)]

theorem sum_pair_other (f : State → ℝ) (k : State) : f k + f k.other = f theta0 + f theta1 := by
  cases k <;> [rfl; exact add_comm _ _]

end State

/-- Two competing agents $\mathsf{A}$ and $\mathsf{B}$. -/
inductive Agent : Type
  | A : Agent
  | B : Agent
  deriving DecidableEq, Repr

namespace Agent

instance instFintype : Fintype Agent where
  elems := {A, B}
  complete x := by cases x <;> simp

instance instMeasurableSpace : MeasurableSpace Agent := ⊤

instance instMeasurableSingletonClass : MeasurableSingletonClass Agent :=
  ⟨fun _ ↦ trivial⟩

/-- Counterpart agent $\sim i$ of agent $i \in \{\mathsf{A}, \mathsf{B}\}$. -/
@[expose] def other : Agent → Agent
  | A => B
  | B => A

@[simp, grind =] theorem other_A : A.other = B := rfl

@[simp, grind =] theorem other_B : B.other = A := rfl

@[simp, grind =] theorem other_other (i : Agent) : i.other.other = i := by
  cases i <;> rfl

@[simp] theorem other_ne (i : Agent) : i.other ≠ i := by
  cases i <;> decide

@[simp] theorem ne_other (i : Agent) : i ≠ i.other :=
  (other_ne i).symm

theorem other_injective : Function.Injective other := by
  intro a b h
  cases a <;> cases b <;> simp_all

theorem eq_or_eq_other (i j : Agent) : j = i ∨ j = i.other := by
  cases i <;> cases j <;> simp

@[simp] theorem card_eq_two : Fintype.card Agent = 2 := rfl

end Agent

/-! ### Binary beliefs on `Θ` -/

/-- A probability distribution $\pi \in \Delta(\Theta)$ on the binary state space
$\Theta = \{\theta^0, \theta^1\}$, parameterized by $\pi(\theta^1) \in [0, 1]$ with
$\pi(\theta^0) = 1 - \pi(\theta^1)$. -/
@[ext]
structure BinaryBelief where
  /-- Probability mass assigned to the alternative state $\theta^1$. -/
  prob1 : ℝ
  /-- Nonnegativity $\pi(\theta^1) \ge 0$. -/
  nonneg : 0 ≤ prob1
  /-- Unit upper bound $\pi(\theta^1) \le 1$. -/
  le_one : prob1 ≤ 1

namespace BinaryBelief

/-- Evaluation $\pi(\theta^k)$ of a binary belief at state $k \in \{\theta^0, \theta^1\}$. -/
@[expose] def prob (π : BinaryBelief) : State → ℝ
  | State.theta0 => 1 - π.prob1
  | State.theta1 => π.prob1

@[simp, grind =] theorem prob_theta1 (π : BinaryBelief) : π.prob State.theta1 = π.prob1 := rfl

@[simp, grind =] theorem prob_theta0 (π : BinaryBelief) : π.prob State.theta0 = 1 - π.prob1 := rfl

theorem prob_nonneg (π : BinaryBelief) (k : State) : 0 ≤ π.prob k := by
  cases k
  · exact sub_nonneg.mpr π.le_one
  · exact π.nonneg

theorem prob_le_one (π : BinaryBelief) (k : State) : π.prob k ≤ 1 := by
  cases k
  · exact sub_le_self 1 π.nonneg
  · exact π.le_one

theorem prob_add_prob_other (π : BinaryBelief) (k : State) :
    π.prob k + π.prob k.other = 1 := by
  cases k <;> simp

@[simp] theorem prob_other_eq_one_sub (π : BinaryBelief) (k : State) :
    π.prob k.other = 1 - π.prob k := by
  linarith [prob_add_prob_other π k]

theorem prob_theta0_add_prob_theta1 (π : BinaryBelief) :
    π.prob State.theta0 + π.prob State.theta1 = 1 :=
  prob_add_prob_other π State.theta0

theorem ext_iff_prob {π₁ π₂ : BinaryBelief} (k : State) :
    π₁ = π₂ ↔ π₁.prob k = π₂.prob k := by
  refine ⟨fun h ↦ h ▸ rfl, fun h ↦ ?_⟩
  ext
  cases k
  · simp only [prob_theta0] at h; linarith
  · exact h

/-- Belief inversion $1 - \pi$, swapping the probabilities of $\theta^0$ and $\theta^1$. -/
@[expose] def invert (π : BinaryBelief) : BinaryBelief where
  prob1 := 1 - π.prob1
  nonneg := sub_nonneg.mpr π.le_one
  le_one := sub_le_self 1 π.nonneg

@[simp, grind =] theorem invert_prob1 (π : BinaryBelief) : π.invert.prob1 = 1 - π.prob1 := rfl

@[simp, grind =] theorem invert_prob (π : BinaryBelief) (k : State) :
    π.invert.prob k = π.prob k.other := by
  cases k <;> simp

@[simp, grind =] theorem invert_invert (π : BinaryBelief) : π.invert.invert = π := by
  ext; simp

/-- Maximum-uncertainty uniform belief $[1/2, 1/2]^T \in \Delta(\Theta)$. -/
@[expose] noncomputable def uniform : BinaryBelief where
  prob1 := 1 / 2
  nonneg := by norm_num
  le_one := by norm_num

@[simp, grind =] theorem uniform_prob1 : uniform.prob1 = 1 / 2 := rfl

@[simp, grind =] theorem uniform_prob (k : State) : uniform.prob k = 1 / 2 := by
  cases k <;> norm_num

@[simp] theorem invert_uniform : uniform.invert = uniform := by
  ext; norm_num

/-- Minimum component $\min(\pi(\theta^0), \pi(\theta^1))$ of a binary belief, representing the
instantaneous MAP error probability under $\pi$. -/
@[expose] def minProb (π : BinaryBelief) : ℝ :=
  min (π.prob State.theta0) (π.prob State.theta1)

theorem minProb_def (π : BinaryBelief) :
    π.minProb = min (π.prob State.theta0) (π.prob State.theta1) := rfl

theorem minProb_nonneg (π : BinaryBelief) : 0 ≤ π.minProb :=
  le_min (π.prob_nonneg State.theta0) (π.prob_nonneg State.theta1)

theorem minProb_le_half (π : BinaryBelief) : π.minProb ≤ 1 / 2 := by
  rw [minProb_def, min_le_iff]
  rcases le_total π.prob1 (1 / 2) with h | h
  · exact Or.inr h
  · exact Or.inl (by simp; linarith)

@[simp] theorem minProb_invert (π : BinaryBelief) : π.invert.minProb = π.minProb := by
  simp [minProb_def, min_comm]

@[simp] theorem minProb_uniform : uniform.minProb = 1 / 2 := by
  norm_num [minProb_def]

/-- Convex combination $w \pi_1 + (1 - w) \pi_2$ of two binary beliefs for $w \in [0, 1]$. -/
@[expose] def mix (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (π₁ π₂ : BinaryBelief) : BinaryBelief where
  prob1 := w * π₁.prob1 + (1 - w) * π₂.prob1
  nonneg := add_nonneg (mul_nonneg hw0 π₁.nonneg) (mul_nonneg (sub_nonneg.mpr hw1) π₂.nonneg)
  le_one := by
    have h1 : w * π₁.prob1 ≤ w * 1 := mul_le_mul_of_nonneg_left π₁.le_one hw0
    have h2 : (1 - w) * π₂.prob1 ≤ (1 - w) * 1 :=
      mul_le_mul_of_nonneg_left π₂.le_one (sub_nonneg.mpr hw1)
    linarith

@[simp, grind =] theorem mix_prob1 (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (π₁ π₂ : BinaryBelief) :
    (mix w hw0 hw1 π₁ π₂).prob1 = w * π₁.prob1 + (1 - w) * π₂.prob1 := rfl

@[simp, grind =] theorem mix_prob (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (π₁ π₂ : BinaryBelief) (k : State) :
    (mix w hw0 hw1 π₁ π₂).prob k = w * π₁.prob k + (1 - w) * π₂.prob k := by
  cases k <;> simp; ring

@[simp] theorem mix_one (hw0 : 0 ≤ (1 : ℝ)) (hw1 : (1 : ℝ) ≤ 1) (π₁ π₂ : BinaryBelief) :
    mix 1 hw0 hw1 π₁ π₂ = π₁ := by
  ext; simp

@[simp] theorem mix_zero (hw0 : 0 ≤ (0 : ℝ)) (hw1 : (0 : ℝ) ≤ 1) (π₁ π₂ : BinaryBelief) :
    mix 0 hw0 hw1 π₁ π₂ = π₂ := by
  ext; simp

@[simp] theorem mix_self (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (π : BinaryBelief) :
    mix w hw0 hw1 π π = π := by
  ext; simp; ring

/-- Clamping a real number $p \in \mathbb{R}$ into $[0, 1]$ to form a `BinaryBelief`. -/
@[expose] def clamped (p : ℝ) : BinaryBelief where
  prob1 := max 0 (min 1 p)
  nonneg := le_max_left 0 _
  le_one := max_le zero_le_one (min_le_left 1 p)

theorem clamped_def (p : ℝ) :
    clamped p = ⟨max 0 (min 1 p), le_max_left 0 _, max_le zero_le_one (min_le_left 1 p)⟩ := rfl

theorem clamped_prob1 (p : ℝ) : (clamped p).prob1 = max 0 (min 1 p) := rfl

theorem clamped_prob1_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (clamped p).prob1 = p := by
  simp [clamped, min_eq_right hp1, max_eq_right hp0]

theorem clamped_prob_of_mem_Icc {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : State) :
    (clamped p).prob k = match k with | State.theta0 => 1 - p | State.theta1 => p := by
  cases k <;> simp [clamped_prob1_of_mem_Icc hp0 hp1]

/-- Canonical embedding of a `BinaryBelief` as a `PMF State`. -/
@[expose] noncomputable def toPMF (π : BinaryBelief) : PMF State :=
  PMF.ofFintype (fun k ↦ ENNReal.ofReal (π.prob k)) (by
    rw [State.sum_univ_ennreal, ← ENNReal.ofReal_add (π.prob_nonneg State.theta0)
      (π.prob_nonneg State.theta1), prob_theta0_add_prob_theta1, ENNReal.ofReal_one])

@[simp] theorem toPMF_apply_toReal (π : BinaryBelief) (k : State) :
    (π.toPMF k).toReal = π.prob k := by
  simp [toPMF, ENNReal.toReal_ofReal (π.prob_nonneg k)]

end BinaryBelief

/-! ### Belief signaling, belief fusion, decision policy, and error functionals -/

/-- Pathwise belief signaling map (Eq. (1)): given local belief $\pi$ and coin
outcome `truthful : Bool` (`true` for Heads, `false` for Tails), reveals $\pi$ if `truthful` and
$1 - \pi$ otherwise. -/
@[expose] def signaledBelief (π : BinaryBelief) (truthful : Bool) : BinaryBelief :=
  if truthful then π else π.invert

@[simp, grind =] theorem signaledBelief_true (π : BinaryBelief) :
    signaledBelief π true = π := rfl

@[simp, grind =] theorem signaledBelief_false (π : BinaryBelief) :
    signaledBelief π false = π.invert := rfl

@[simp] theorem minProb_signaledBelief (π : BinaryBelief) (truthful : Bool) :
    (signaledBelief π truthful).minProb = π.minProb := by
  cases truthful <;> simp

/-- Induced belief distribution on $\Theta$ transmitted from agent $i$ to $\sim i$
(Eq. (1), lines 197--202 and 313--331) under truthfulness probability
$\alpha \in [0, 1]$: $\alpha \pi + (1 - \alpha)(1 - \pi)$. -/
@[expose] def inducedSignaledBelief (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : BinaryBelief) :
    BinaryBelief :=
  π.mix α hα0 hα1 π.invert

theorem inducedSignaledBelief_def (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : BinaryBelief) :
    inducedSignaledBelief α hα0 hα1 π = π.mix α hα0 hα1 π.invert := rfl

@[simp, grind =] theorem inducedSignaledBelief_prob (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (π : BinaryBelief) (k : State) :
    (inducedSignaledBelief α hα0 hα1 π).prob k = α * π.prob k + (1 - α) * π.prob k.other := by
  simp [inducedSignaledBelief_def]

/-- Matrix-vector form of the induced signaled belief distribution (lines 322--331):
$[\tilde{\pi}(\theta^1), \tilde{\pi}(\theta^0)]^T =
\begin{bsmallmatrix} \alpha & 1 - \alpha \\ 1 - \alpha & \alpha \end{bsmallmatrix}
[\pi(\theta^1), \pi(\theta^0)]^T$. -/
theorem inducedSignaledBelief_vec_eq (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (π : BinaryBelief) :
    (inducedSignaledBelief α hα0 hα1 π).prob State.theta1 =
      α * π.prob State.theta1 + (1 - α) * π.prob State.theta0 ∧
    (inducedSignaledBelief α hα0 hα1 π).prob State.theta0 =
      (1 - α) * π.prob State.theta1 + α * π.prob State.theta0 := by
  simp only [inducedSignaledBelief_prob, State.other_theta1, State.other_theta0]
  refine ⟨trivial, by ring⟩

theorem inducedSignaledBelief_half (h0 : 0 ≤ (1 / 2 : ℝ)) (h1 : (1 / 2 : ℝ) ≤ 1)
    (π : BinaryBelief) :
    inducedSignaledBelief (1 / 2) h0 h1 π = BinaryBelief.uniform := by
  ext; simp [inducedSignaledBelief_def]; ring

@[simp] theorem inducedSignaledBelief_one (h0 : 0 ≤ (1 : ℝ)) (h1 : (1 : ℝ) ≤ 1)
    (π : BinaryBelief) :
    inducedSignaledBelief 1 h0 h1 π = π :=
  BinaryBelief.mix_one h0 h1 π π.invert

@[simp] theorem inducedSignaledBelief_zero (h0 : 0 ≤ (0 : ℝ)) (h1 : (0 : ℝ) ≤ 1)
    (π : BinaryBelief) :
    inducedSignaledBelief 0 h0 h1 π = π.invert :=
  BinaryBelief.mix_zero h0 h1 π π.invert

@[simp] theorem inducedSignaledBelief_uniform (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    inducedSignaledBelief α hα0 hα1 BinaryBelief.uniform = BinaryBelief.uniform := by
  ext; simp [inducedSignaledBelief_def]

/-- Markov composition law for `inducedSignaledBelief`: cascading two binary symmetric signaling
channels with parameters $\alpha_1, \alpha_2 \in [0, 1]$ yields parameter
$\alpha_1 \alpha_2 + (1 - \alpha_1)(1 - \alpha_2) \in [0, 1]$. -/
theorem inducedSignaledBelief_comp (α₁ : ℝ) (h10 : 0 ≤ α₁) (h11 : α₁ ≤ 1)
    (α₂ : ℝ) (h20 : 0 ≤ α₂) (h21 : α₂ ≤ 1) (π : BinaryBelief) :
    inducedSignaledBelief α₁ h10 h11 (inducedSignaledBelief α₂ h20 h21 π) =
      inducedSignaledBelief (α₁ * α₂ + (1 - α₁) * (1 - α₂))
        (add_nonneg (mul_nonneg h10 h20) (mul_nonneg (sub_nonneg.mpr h11) (sub_nonneg.mpr h21)))
        (by nlinarith) π := by
  ext; simp [inducedSignaledBelief_def]; ring

/-- Belief fusion policy (Eq. (2)): convex combination
$\bar{\pi}^i_n = w^i_n \pi^i_n + (1 - w^i_n) \pi_{\mathrm{recv}}$ of an agent's own belief
$\pi^i_n$ and the counterpart's signaled belief distribution $\pi_{\mathrm{recv}}$ for
$w^i_n \in [0, 1]$. -/
@[expose] def fusedBelief (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (πOwn πRecv : BinaryBelief) :
    BinaryBelief :=
  πOwn.mix w hw0 hw1 πRecv

theorem fusedBelief_def (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (πOwn πRecv : BinaryBelief) :
    fusedBelief w hw0 hw1 πOwn πRecv = πOwn.mix w hw0 hw1 πRecv := rfl

@[simp, grind =] theorem fusedBelief_prob (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (πOwn πRecv : BinaryBelief) (k : State) :
    (fusedBelief w hw0 hw1 πOwn πRecv).prob k = w * πOwn.prob k + (1 - w) * πRecv.prob k :=
  BinaryBelief.mix_prob w hw0 hw1 πOwn πRecv k

@[simp] theorem fusedBelief_one (hw0 : 0 ≤ (1 : ℝ)) (hw1 : (1 : ℝ) ≤ 1)
    (πOwn πRecv : BinaryBelief) :
    fusedBelief 1 hw0 hw1 πOwn πRecv = πOwn :=
  BinaryBelief.mix_one hw0 hw1 πOwn πRecv

@[simp] theorem fusedBelief_zero (hw0 : 0 ≤ (0 : ℝ)) (hw1 : (0 : ℝ) ≤ 1)
    (πOwn πRecv : BinaryBelief) :
    fusedBelief 0 hw0 hw1 πOwn πRecv = πRecv :=
  BinaryBelief.mix_zero hw0 hw1 πOwn πRecv

/-- Pathwise belief fusion using the counterpart's realized signaled belief
`signaledBelief πOther truthful`. -/
@[expose] def pathwiseFusedBelief (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (πOwn πOther : BinaryBelief) (truthful : Bool) : BinaryBelief :=
  fusedBelief w hw0 hw1 πOwn (signaledBelief πOther truthful)

theorem pathwiseFusedBelief_def (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (πOwn πOther : BinaryBelief) (truthful : Bool) :
    pathwiseFusedBelief w hw0 hw1 πOwn πOther truthful =
      fusedBelief w hw0 hw1 πOwn (signaledBelief πOther truthful) := rfl

@[simp, grind =] theorem pathwiseFusedBelief_prob (w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (πOwn πOther : BinaryBelief) (truthful : Bool) (k : State) :
    (pathwiseFusedBelief w hw0 hw1 πOwn πOther truthful).prob k =
      w * πOwn.prob k + (1 - w) * (signaledBelief πOther truthful).prob k :=
  fusedBelief_prob w hw0 hw1 πOwn (signaledBelief πOther truthful) k

/-- Agent action at iteration $n$: either stop and declare a state
$D^i_n \in \{\theta^0, \theta^1\}$, or continue ($D^i_n = \varnothing$). -/
inductive Decision : Type
  | stop (state : State) : Decision
  | continue : Decision
  deriving DecidableEq, Repr

instance instFintypeDecision : Fintype Decision where
  elems := {Decision.stop State.theta0, Decision.stop State.theta1, Decision.continue}
  complete x := by
    cases x with
    | stop s => cases s <;> simp
    | «continue» => simp

/-- Threshold decision policy (Eq. (3)): stop and declare $\theta^1$ if
$\bar{\pi}(\theta^0) \le T_{\theta^0}$, stop and declare $\theta^0$ if
$\bar{\pi}(\theta^1) \le T_{\theta^1}$, and continue ($\varnothing$) otherwise. -/
@[expose] noncomputable def decisionPolicy (T₀ T₁ : ℝ) (π : BinaryBelief) : Decision :=
  if π.prob State.theta0 ≤ T₀ then Decision.stop State.theta1
  else if π.prob State.theta1 ≤ T₁ then Decision.stop State.theta0
  else Decision.continue

theorem decisionPolicy_def (T₀ T₁ : ℝ) (π : BinaryBelief) :
    decisionPolicy T₀ T₁ π =
      if π.prob State.theta0 ≤ T₀ then Decision.stop State.theta1
      else if π.prob State.theta1 ≤ T₁ then Decision.stop State.theta0
      else Decision.continue := rfl

theorem decisionPolicy_eq_continue_iff (T₀ T₁ : ℝ) (π : BinaryBelief) :
    decisionPolicy T₀ T₁ π = Decision.continue ↔
      T₀ < π.prob State.theta0 ∧ T₁ < π.prob State.theta1 := by
  rw [decisionPolicy_def]
  split_ifs with h0 h1
  · exact ⟨fun h ↦ by contradiction, fun ⟨hlt, _⟩ ↦ absurd h0 (not_le.mpr hlt)⟩
  · exact ⟨fun h ↦ by contradiction, fun ⟨_, hlt⟩ ↦ absurd h1 (not_le.mpr hlt)⟩
  · exact ⟨fun _ ↦ ⟨lt_of_not_ge h0, lt_of_not_ge h1⟩, fun _ ↦ rfl⟩

theorem decisionPolicy_eq_stop_theta1_iff (T₀ T₁ : ℝ) (π : BinaryBelief) :
    decisionPolicy T₀ T₁ π = Decision.stop State.theta1 ↔ π.prob State.theta0 ≤ T₀ := by
  rw [decisionPolicy_def]
  split_ifs with h0 h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by contradiction, fun hle ↦ absurd hle h0⟩
  · exact ⟨fun h ↦ by contradiction, fun hle ↦ absurd hle h0⟩

theorem decisionPolicy_eq_stop_theta0_of_sum_lt {T₀ T₁ : ℝ} (hsum : T₀ + T₁ < 1)
    (π : BinaryBelief) :
    decisionPolicy T₀ T₁ π = Decision.stop State.theta0 ↔ π.prob State.theta1 ≤ T₁ := by
  rw [decisionPolicy_def]
  split_ifs with h0 h1
  · have hsumπ := π.prob_theta0_add_prob_theta1
    exact ⟨fun h ↦ by contradiction, fun hle ↦ by linarith⟩
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ by contradiction, fun hle ↦ absurd hle h1⟩

/-- Maximum a posteriori (MAP) terminal decision policy (Eq. (11)): threshold policy at
$T_{\theta^0} = T_{\theta^1} = 1/2$, which always stops and declares the more probable state under
$\bar{\pi}$. -/
@[expose] noncomputable def mapDecisionPolicy (π : BinaryBelief) : Decision :=
  decisionPolicy (1 / 2) (1 / 2) π

theorem mapDecisionPolicy_def (π : BinaryBelief) :
    mapDecisionPolicy π = decisionPolicy (1 / 2) (1 / 2) π := rfl

@[simp] theorem mapDecisionPolicy_ne_continue (π : BinaryBelief) :
    mapDecisionPolicy π ≠ Decision.continue := by
  rw [ne_eq, mapDecisionPolicy_def, decisionPolicy_eq_continue_iff]
  intro ⟨h0, h1⟩
  have hsum := π.prob_theta0_add_prob_theta1
  linarith

theorem mapDecisionPolicy_eq_stop_theta1_iff (π : BinaryBelief) :
    mapDecisionPolicy π = Decision.stop State.theta1 ↔
      π.prob State.theta0 ≤ π.prob State.theta1 := by
  rw [mapDecisionPolicy_def, decisionPolicy_eq_stop_theta1_iff]
  have hsum := π.prob_theta0_add_prob_theta1
  constructor <;> intro h <;> linarith

theorem mapDecisionPolicy_eq_stop_theta0_iff (π : BinaryBelief) :
    mapDecisionPolicy π = Decision.stop State.theta0 ↔
      π.prob State.theta1 < π.prob State.theta0 := by
  rw [mapDecisionPolicy_def, decisionPolicy_def]
  have hsum := π.prob_theta0_add_prob_theta1
  split_ifs with h0 h1
  · exact ⟨fun h ↦ by contradiction, fun hlt ↦ by linarith⟩
  · exact ⟨fun _ ↦ by linarith, fun _ ↦ rfl⟩
  · exfalso; linarith

/-- Fused-belief conditional probability of error (Eq. (5)):
$\mathbf{1}_{D = \theta^1}\bar{\pi}(\theta^0) + \mathbf{1}_{D = \theta^0}\bar{\pi}(\theta^1)$. -/
@[expose] def fusedErrorProb (d : Decision) (πbar : BinaryBelief) : ℝ :=
  match d with
  | Decision.stop State.theta1 => πbar.prob State.theta0
  | Decision.stop State.theta0 => πbar.prob State.theta1
  | Decision.continue => 0

theorem fusedErrorProb_def (d : Decision) (πbar : BinaryBelief) :
    fusedErrorProb d πbar =
      match d with
      | Decision.stop State.theta1 => πbar.prob State.theta0
      | Decision.stop State.theta0 => πbar.prob State.theta1
      | Decision.continue => 0 := rfl

@[simp, grind =] theorem fusedErrorProb_stop_theta1 (πbar : BinaryBelief) :
    fusedErrorProb (Decision.stop State.theta1) πbar = πbar.prob State.theta0 := rfl

@[simp, grind =] theorem fusedErrorProb_stop_theta0 (πbar : BinaryBelief) :
    fusedErrorProb (Decision.stop State.theta0) πbar = πbar.prob State.theta1 := rfl

@[simp, grind =] theorem fusedErrorProb_continue (πbar : BinaryBelief) :
    fusedErrorProb Decision.continue πbar = 0 := rfl

/-- Expectation identity for `fusedErrorProb` (Eq. (5), lines 251--253):
$\mathbf{1}_{D = \theta^1}\bar{\pi}(\theta^0) + \mathbf{1}_{D = \theta^0}\bar{\pi}(\theta^1) =
\sum_{\theta \in \Theta} \bar{\pi}(\theta)\,\mathbf{1}_{D \ne \varnothing \land D \ne \theta}$. -/
theorem fusedErrorProb_eq_subjectiveExpectation (d : Decision) (πbar : BinaryBelief) :
    fusedErrorProb d πbar =
      ∑ k : State, πbar.prob k *
        if d ≠ Decision.continue ∧ d ≠ Decision.stop k then (1 : ℝ) else 0 := by
  rw [State.sum_univ]
  cases d with
  | stop s =>
    cases s <;> simp
  | «continue» =>
    simp

theorem fusedErrorProb_nonneg (d : Decision) (πbar : BinaryBelief) :
    0 ≤ fusedErrorProb d πbar := by
  cases d with
  | stop s => cases s <;> simp [πbar.nonneg, πbar.le_one]
  | «continue» => exact le_rfl

theorem fusedErrorProb_le_one (d : Decision) (πbar : BinaryBelief) :
    fusedErrorProb d πbar ≤ 1 := by
  cases d with
  | stop s => cases s <;> simp [πbar.nonneg, πbar.le_one]
  | «continue» => exact zero_le_one

/-- Under any threshold decision policy `decisionPolicy T₀ T₁ πbar` with $T_0, T_1 \le \beta$
($\beta \ge 0$), the fused-belief conditional error probability is at most $\beta$. -/
theorem fusedErrorProb_decisionPolicy_le {T₀ T₁ β : ℝ} (hT₀ : T₀ ≤ β) (hT₁ : T₁ ≤ β)
    (hβ : 0 ≤ β) (πbar : BinaryBelief) :
    fusedErrorProb (decisionPolicy T₀ T₁ πbar) πbar ≤ β := by
  rw [decisionPolicy_def]
  split_ifs with h0 h1
  · exact h0.trans hT₀
  · exact h1.trans hT₁
  · exact hβ

/-- Under the MAP policy `mapDecisionPolicy`, the fused-belief conditional error probability
equals $\min(\bar{\pi}(\theta^0), \bar{\pi}(\theta^1))$ and is at most $1/2$. -/
theorem fusedErrorProb_mapDecisionPolicy_eq_minProb (πbar : BinaryBelief) :
    fusedErrorProb (mapDecisionPolicy πbar) πbar = πbar.minProb := by
  rw [mapDecisionPolicy_def, decisionPolicy_def, BinaryBelief.minProb_def]
  have hsum := πbar.prob_theta0_add_prob_theta1
  split_ifs with h0 h1
  · rw [fusedErrorProb_stop_theta1, min_eq_left (by linarith)]
  · rw [fusedErrorProb_stop_theta0, min_eq_right (by linarith)]
  · exfalso; linarith

theorem fusedErrorProb_mapDecisionPolicy_le_half (πbar : BinaryBelief) :
    fusedErrorProb (mapDecisionPolicy πbar) πbar ≤ 1 / 2 :=
  (fusedErrorProb_mapDecisionPolicy_eq_minProb πbar).le.trans πbar.minProb_le_half

/-- Stage cost function (Problem (4), line 248):
$C^i(D^i_n) = n c^i \mathbf{1}_{D^i_n = \varnothing} +
\hat{c}^i \bigl[\mathbf{1}_{D^i_n = \theta^1}\bar{\pi}^i_n(\theta^0) +
\mathbf{1}_{D^i_n = \theta^0}\bar{\pi}^i_n(\theta^1)\bigr]$. -/
@[expose] def stageCost (c cHat : ℝ) (n : ℕ) (d : Decision) (πbar : BinaryBelief) : ℝ :=
  (match d with | Decision.continue => (n : ℝ) * c | Decision.stop _ => 0) +
    cHat * fusedErrorProb d πbar

theorem stageCost_def (c cHat : ℝ) (n : ℕ) (d : Decision) (πbar : BinaryBelief) :
    stageCost c cHat n d πbar =
      (match d with | Decision.continue => (n : ℝ) * c | Decision.stop _ => 0) +
        cHat * fusedErrorProb d πbar := rfl

@[simp, grind =] theorem stageCost_continue (c cHat : ℝ) (n : ℕ) (πbar : BinaryBelief) :
    stageCost c cHat n Decision.continue πbar = (n : ℝ) * c := by
  simp [stageCost_def]

@[simp, grind =] theorem stageCost_stop (c cHat : ℝ) (n : ℕ) (s : State) (πbar : BinaryBelief) :
    stageCost c cHat n (Decision.stop s) πbar =
      cHat * fusedErrorProb (Decision.stop s) πbar := by
  simp [stageCost_def]

end Papers.arxiv_2504_02743
