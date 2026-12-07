module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan De Gregorio, David Sánchez, Raúl
   Toral, "Information-theoretic analysis of temporal dependence in discrete stochastic
   processes: Application to precipitation predictability", arXiv:2510.11276 (v2),
   https://arxiv.org/abs/2510.11276, DOI: https://doi.org/10.1063/5.0307092. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_11276.BinaryMarkov
public import Papers.arxiv_2510_11276.Defs
public import Papers.arxiv_2510_11276.PeriodicMemory
public import Papers.arxiv_2510_11276.PredictabilityGain

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Interleaved Periodic-Stride Benchmarks (Fig. 7) and Proposition 5 Counterexample

Formalization of interleaved $q\tau$-order Markov chains, the Fig. 7 (`\label{fig:tau}`)
$m = 6$ benchmarks with $\tau = 2$ and $\tau = 3$, and the compiling counterexample refuting
the unrepaired statement of Proposition 5 (`\label{prop:general}`) in Appendix B
(`\label{sec:AppB}`) of Juan De Gregorio, David Sánchez, and Raúl Toral, *"Information-theoretic
analysis of temporal dependence in discrete stochastic processes: Application to precipitation
predictability"* (`arXiv:2510.11276v2`), formalized under standard Lean axioms.

## Main declarations

- `interleavedTransition`, `interleavedMeasure`, `interleavedProcess`,
  `isStationaryProcess_interleaved`, `hasPeriodicTransitionStride_interleaved`,
  `predictabilityGain_interleaved_non_div`, `blockEntropy_interleaved_le`,
  `predictabilityGain_interleaved_mul_sub_one`, `processMemory_interleaved_eq`: general
  interleaved $q\tau$-order Markov chain construction lifting a reduced $q$-order kernel, exact
  block-entropy decomposition across residue classes, preservation of predictability gain at
  indices $u = k\tau - 1$ ($1 \le k < q$), and minimal memory characterization $m = q\tau$.
- `fig5aMeasure`, `fig5aProcess`, `isStationaryProcess_fig5aProcess`,
  `processMemory_fig5aProcess`, `predictabilityGain_fig5aProcess_zero`,
  `predictabilityGain_fig5aProcess_pos`: Fig. 7(a) binary benchmark with memory $m = 6$ and stride
  $\tau = 2$ ($\mathcal{G}_u = 0$ for $u \notin \{1, 3, 5\}$ and $\mathcal{G}_1, \mathcal{G}_3,
  \mathcal{G}_5 > 0$).
- `fig5bMeasure`, `fig5bProcess`, `isStationaryProcess_fig5bProcess`,
  `processMemory_fig5bProcess`, `predictabilityGain_fig5bProcess_zero`,
  `predictabilityGain_fig5bProcess_pos`: Fig. 7(b) binary benchmark with memory $m = 6$ and stride
  $\tau = 3$ ($\mathcal{G}_u = 0$ for $u \notin \{2, 5\}$ and $\mathcal{G}_2, \mathcal{G}_5 > 0$).
- `prop5CounterexampleTransition`, `prop5CounterexampleStationary`,
  `prop5CounterexampleMeasure`, `prop5CounterexampleProcess`,
  `isStationaryProcess_prop5Counterexample`, `processMemory_prop5Counterexample`,
  `hasPeriodicTransitionStride_prop5Counterexample`,
  `unique_reduced_stationary_prop5Counterexample`,
  `predictabilityGain_prop5Counterexample_zero_pos`: strictly stationary binary chain of minimal
  memory $m = 4$ with divisor $\tau = 2$ and unique reduced stationary law where
  $\mathcal{G}_0 > 0$, refuting unrepaired Proposition 5.

## Source correspondence

Corresponds to Appendix B (`\label{sec:AppB}`, Eqs. (B1)–(B11), Proposition 5
`\label{prop:general}`, and Fig. 7 `\label{fig:tau}`) of
`main_v1.tex` (`arXiv:2510.11276v2`). See `README.md#formalization-notes` for the
Proposition 5 counterexample (`prop5CounterexampleProcess`).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2510_11276

section InterleavedMarkovChains

/-- Interleaved `m`th-order transition kernel lifting a reduced `q`-order kernel `Q_red` along
stride `τ` (`q * τ = m`). -/
def interleavedTransition {α : Type*} {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) : (Fin m → α) → PMF α :=
  fun w ↦ Q_red (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j)))

/-- Stationary Markov path measure on `ℕ → Fin m → α` for the interleaved `q * τ`-order Markov
chain lifted from `(Q_red, π_red)`. -/
def interleavedMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α)) :
    Measure (ℕ → Fin m → α) :=
  TauCeti.Probability.markovChainLaw (productBlockPMF hτ hqm π_red).toMeasure
    (orderMarkovKernel (interleavedTransition hτ hqm Q_red))

/-- Coordinate readout process of the interleaved `m`th-order Markov chain. -/
def interleavedProcess {α : Type*} {m : ℕ} (hm : 1 ≤ m) : ℕ → (ℕ → Fin m → α) → α :=
  orderMarkovProcess hm

/-- `interleavedMeasure hτ hqm Q_red π_red` is a probability measure. -/
instance isProbabilityMeasure_interleavedMeasure {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α)) :
    IsProbabilityMeasure (interleavedMeasure hτ hqm Q_red π_red) := by
  dsimp only [interleavedMeasure]
  infer_instance

/-- Strict stationarity of `interleavedProcess hm` under `interleavedMeasure` whenever `π_red` is
a stationary `q`-block law for `Q_red`. -/
theorem isStationaryProcess_interleaved {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red) :
    IsStationaryProcess (interleavedProcess hm)
      (interleavedMeasure hτ hqm Q_red π_red) :=
  isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw hm
    (interleavedTransition hτ hqm Q_red) (productBlockPMF hτ hqm π_red)
    (isStationaryBlockLaw_product_of_reduced hτ hq hm hqm Q_red π_red hπ_red)

/-- Every interleaved chain satisfies the periodic-stride transition condition. -/
theorem hasPeriodicTransitionStride_interleaved {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α)) :
    HasPeriodicTransitionStride (interleavedMeasure hτ hqm Q_red π_red)
      (interleavedProcess hm) m τ := by
  refine ⟨hτ, q, hqm, fun u v y hu hv huv ↦ ?_⟩
  dsimp only [interleavedMeasure, interleavedProcess]
  rw [condTransProb_orderMarkovProcess_eq hm _ (productBlockPMF hτ hqm π_red) u y hu,
    condTransProb_orderMarkovProcess_eq hm _ (productBlockPMF hτ hqm π_red) v y hv]
  have hfun : (fun j : Fin q ↦ u (strideEquiv hτ hqm (⟨0, hτ⟩, j))) =
      (fun j : Fin q ↦ v (strideEquiv hτ hqm (⟨0, hτ⟩, j))) := funext huv
  dsimp only [interleavedTransition]
  rw [hfun]

/-- Residue-class product factorization holds unconditionally for `interleavedMeasure`. -/
theorem hasResidueClassFactorization_interleaved {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α)) :
    HasResidueClassFactorization (interleavedMeasure hτ hqm Q_red π_red)
      (interleavedProcess hm) m τ := by
  refine ⟨hτ, q, hqm, fun z ↦ (π_red z).toReal, fun w ↦ ?_⟩
  dsimp only [interleavedMeasure, interleavedProcess]
  rw [blockProb_orderMarkovProcess_eq hm (interleavedTransition hτ hqm Q_red)
    (productBlockPMF hτ hqm π_red) w]
  simp [productBlockPMF_apply, ENNReal.toReal_prod]

/-- Vanishing of `predictabilityGain` at all indices `u` not of the form `k * τ - 1`
(`1 ≤ k ≤ m / τ`) for any interleaved chain. -/
theorem predictabilityGain_interleaved_non_div {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red)
    (u : ℕ) (hu : ¬ (u < m ∧ τ ∣ u + 1)) :
    predictabilityGain (interleavedMeasure hτ hqm Q_red π_red)
      (interleavedProcess hm) u = 0 :=
  predictabilityGain_eq_zero_of_residueClassFactorization
    (isStationaryProcess_interleaved hτ hq hm hqm Q_red π_red hπ_red)
    (hasMarkovMemory_orderMarkovProcess hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red))
    (hasResidueClassFactorization_interleaved hτ hm hqm Q_red π_red) u hu

private def iStrideLen (τ r : ℕ) (k : Fin τ) : ℕ :=
  if k.1 < r % τ then r / τ + 1 else r / τ

private lemma iStrideLen_le {τ q m r : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) (hrm : r ≤ m)
    (k : Fin τ) : iStrideLen τ r k ≤ q := by
  have hdiv : r % τ + r / τ * τ = r := Nat.mod_add_div' r τ
  dsimp only [iStrideLen]
  split_ifs with hk
  · exact Nat.lt_of_mul_lt_mul_right (by omega : r / τ * τ < q * τ)
  · exact Nat.le_of_mul_le_mul_right (by omega : r / τ * τ ≤ q * τ) hτ

private lemma fin_heq_of_eq' {m n : ℕ} (hmn : m = n) {a : Fin m} {b : Fin n}
    (hab : a.1 = b.1) : a ≍ b := by
  subst hmn; exact heq_of_eq (Fin.ext hab)

private def iPrefixStrideEquiv {τ : ℕ} (hτ : 1 ≤ τ) (r : ℕ) :
    ((k : Fin τ) × Fin (iStrideLen τ r k)) ≃ Fin r where
  toFun p := ⟨p.1.1 + p.2.1 * τ, by
    have hp1 := p.1.2; have hp2 := p.2.2
    have hdiv : r % τ + r / τ * τ = r := Nat.mod_add_div' r τ
    dsimp only [iStrideLen] at hp2
    split_ifs at hp2 with hk
    · have h2 : p.2.1 ≤ r / τ := Nat.lt_succ_iff.mp hp2
      have h3 : p.2.1 * τ ≤ r / τ * τ := Nat.mul_le_mul_right τ h2
      omega
    · have h2 : p.2.1 + 1 ≤ r / τ := hp2
      have h3 : (p.2.1 + 1) * τ ≤ (r / τ) * τ := Nat.mul_le_mul_right τ h2
      have h4 : p.2.1 * τ + τ = (p.2.1 + 1) * τ := by ring
      omega⟩
  invFun i := ⟨⟨i.1 % τ, Nat.mod_lt i.1 hτ⟩, ⟨i.1 / τ, by
    have hi := i.2
    have hdiv_i : i.1 % τ + i.1 / τ * τ = i.1 := Nat.mod_add_div' i.1 τ
    have hdiv_r : r % τ + r / τ * τ = r := Nat.mod_add_div' r τ
    dsimp only [iStrideLen]
    split_ifs with hk
    · by_contra! hge
      have h1 : (r / τ + 1) * τ ≤ (i.1 / τ) * τ := Nat.mul_le_mul_right τ hge
      have h2 : (r / τ + 1) * τ = r / τ * τ + τ := by ring
      have hmod : r % τ < τ := Nat.mod_lt r hτ
      omega
    · by_contra! hge
      have h1 : (r / τ) * τ ≤ (i.1 / τ) * τ := Nat.mul_le_mul_right τ hge
      omega⟩⟩
  left_inv p := by
    rcases p with ⟨k, j⟩
    have hk_val : (k.1 + j.1 * τ) % τ = k.1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]
    have hk_eq : (⟨(k.1 + j.1 * τ) % τ, Nat.mod_lt _ hτ⟩ : Fin τ) = k := Fin.ext hk_val
    refine Sigma.ext hk_eq (fin_heq_of_eq' (congrArg (iStrideLen τ r) hk_eq)
      (by dsimp; rw [Nat.add_mul_div_right _ _ hτ, Nat.div_eq_of_lt k.2, zero_add]))
  right_inv i := by ext; dsimp; exact Nat.mod_add_div' i.1 τ

private def iPrefixPiEquiv (α : Type*) {τ : ℕ} (hτ : 1 ≤ τ) (r : ℕ) :
    (∀ k : Fin τ, Fin (iStrideLen τ r k) → α) ≃ (Fin r → α) where
  toFun g i := g ((iPrefixStrideEquiv hτ r).symm i).1 ((iPrefixStrideEquiv hτ r).symm i).2
  invFun z k j := z (iPrefixStrideEquiv hτ r ⟨k, j⟩)
  left_inv g := by
    ext k j
    exact congrArg (fun p : (k' : Fin τ) × Fin (iStrideLen τ r k') ↦ g p.1 p.2)
      ((iPrefixStrideEquiv hτ r).left_inv ⟨k, j⟩)
  right_inv z := by
    ext i
    exact congrArg z ((iPrefixStrideEquiv hτ r).right_inv i)

private def iTupleStrideEquiv {α : Type*} {τ q m : ℕ} (hτ : 1 ≤ τ) (hqm : q * τ = m) :
    (Fin τ → Fin q → α) ≃ (Fin m → α) where
  toFun g i := g ((strideEquiv hτ hqm).symm i).1 ((strideEquiv hτ hqm).symm i).2
  invFun w k j := w (strideEquiv hτ hqm (k, j))
  left_inv g := by
    ext k j
    exact congrArg (fun p : Fin τ × Fin q ↦ g p.1 p.2) ((strideEquiv hτ hqm).left_inv (k, j))
  right_inv w := by
    ext i
    exact congrArg w ((strideEquiv hτ hqm).right_inv i)

private lemma iShannon_sum_prod {τ : ℕ} {β : Fin τ → Type*} [∀ k, Fintype (β k)]
    (p : ∀ k : Fin τ, β k → ℝ) (hp_sum : ∀ k, ∑ x : β k, p k x = 1) :
    (-∑ g : ∀ k : Fin τ, β k, (∏ k : Fin τ, p k (g k)) * Real.log (∏ k : Fin τ, p k (g k))) =
      ∑ k : Fin τ, (-∑ x : β k, p k x * Real.log (p k x)) := by
  induction τ with
  | zero => simp
  | succ τ ih =>
    let e : (β 0 × (∀ k : Fin τ, β k.succ)) ≃ (∀ k : Fin (τ + 1), β k) :=
      { toFun := fun q k ↦ Fin.cases q.1 q.2 k
        invFun := fun g ↦ (g 0, fun k ↦ g k.succ)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun g ↦ funext fun k ↦ by
          induction k using Fin.cases with
          | zero => rfl
          | succ _ => rfl }
    rw [← e.sum_comp, Fintype.sum_prod_type]
    let Q : (∀ k : Fin τ, β k.succ) → ℝ := fun g' ↦ ∏ k : Fin τ, p k.succ (g' k)
    have hQ_sum : ∑ g' : ∀ k : Fin τ, β k.succ, Q g' = 1 := by
      dsimp only [Q]
      rw [← Fintype.prod_sum (fun (k : Fin τ) (x : β k.succ) ↦ p k.succ x)]
      exact Finset.prod_eq_one fun k _ ↦ hp_sum k.succ
    have hprod_eq : ∀ x (g' : ∀ k : Fin τ, β k.succ),
        (∏ k : Fin (τ + 1), p k (e (x, g') k)) = p 0 x * Q g' := fun x g' ↦ by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hprod_eq]
    have hterm : ∀ x (g' : ∀ k : Fin τ, β k.succ),
        (p 0 x * Q g') * Real.log (p 0 x * Q g') =
          (p 0 x * Real.log (p 0 x)) * Q g' + p 0 x * (Q g' * Real.log (Q g')) := by
      intro x g'
      by_cases hx : p 0 x = 0
      · simp [hx]
      · by_cases hg : Q g' = 0
        · simp [hg]
        · rw [Real.log_mul hx hg]; ring
    simp_rw [hterm, Finset.sum_add_distrib]
    have hs1 : (∑ x : β 0, ∑ g' : ∀ k : Fin τ, β k.succ, (p 0 x * Real.log (p 0 x)) * Q g') =
        ∑ x : β 0, p 0 x * Real.log (p 0 x) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, hQ_sum, mul_one]
    have hs2 : (∑ x : β 0, ∑ g' : ∀ k : Fin τ, β k.succ, p 0 x * (Q g' * Real.log (Q g'))) =
        ∑ g' : ∀ k : Fin τ, β k.succ, Q g' * Real.log (Q g') := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun g' _ ↦ by rw [← Finset.sum_mul, hp_sum 0, one_mul]
    rw [hs1, hs2, neg_add, Fin.sum_univ_succ]
    congr 1
    exact ih (fun k ↦ p k.succ) (fun k ↦ hp_sum k.succ)

private lemma blockProb_interleaved_prefix_prod {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    {r : ℕ} (hrm : r ≤ m) (g : ∀ k : Fin τ, Fin (iStrideLen τ r k) → α) :
    blockProb (interleavedMeasure hτ hqm Q_red π_red) (interleavedProcess hm) r
        (iPrefixPiEquiv α hτ r g) =
      ∏ k : Fin τ,
        blockProb (TauCeti.Probability.markovChainLaw π_red.toMeasure (orderMarkovKernel Q_red))
          (orderMarkovProcess hq) (iStrideLen τ r k) (g k) := by
  classical
  dsimp only [interleavedMeasure, interleavedProcess]
  rw [blockProb_orderMarkovProcess_le hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red) hrm,
    ← (iTupleStrideEquiv hτ hqm).sum_comp]
  have hmatch : ∀ h : Fin τ → Fin q → α,
      (∀ i : Fin r,
        iTupleStrideEquiv hτ hqm h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = iPrefixPiEquiv α hτ r g i) ↔
        ∀ k : Fin τ, ∀ j : Fin (iStrideLen τ r k),
          h k ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩ = g k j := by
    intro h
    refine ⟨fun hi k j ↦ ?_, fun hkj i ↦ ?_⟩
    · have hij := hi (iPrefixStrideEquiv hτ r ⟨k, j⟩)
      have hidx : (⟨(iPrefixStrideEquiv hτ r ⟨k, j⟩).1,
          lt_of_lt_of_le (iPrefixStrideEquiv hτ r ⟨k, j⟩).2 hrm⟩ : Fin m) =
          strideEquiv hτ hqm (k, ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩) := rfl
      have hl : iTupleStrideEquiv hτ hqm h
          (strideEquiv hτ hqm (k, ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩)) =
          h k ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩ :=
        congrArg (fun p : Fin τ × Fin q ↦ h p.1 p.2) ((strideEquiv hτ hqm).left_inv _)
      have hr : iPrefixPiEquiv α hτ r g (iPrefixStrideEquiv hτ r ⟨k, j⟩) = g k j :=
        congrArg (fun p : (k' : Fin τ) × Fin (iStrideLen τ r k') ↦ g p.1 p.2)
          ((iPrefixStrideEquiv hτ r).left_inv ⟨k, j⟩)
      rw [hidx, hl, hr] at hij
      exact hij
    · obtain ⟨⟨k, j⟩, rfl⟩ := (iPrefixStrideEquiv hτ r).surjective i
      have hidx : (⟨(iPrefixStrideEquiv hτ r ⟨k, j⟩).1,
          lt_of_lt_of_le (iPrefixStrideEquiv hτ r ⟨k, j⟩).2 hrm⟩ : Fin m) =
          strideEquiv hτ hqm (k, ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩) := rfl
      have hl : iTupleStrideEquiv hτ hqm h
          (strideEquiv hτ hqm (k, ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩)) =
          h k ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩ :=
        congrArg (fun p : Fin τ × Fin q ↦ h p.1 p.2) ((strideEquiv hτ hqm).left_inv _)
      have hr : iPrefixPiEquiv α hτ r g (iPrefixStrideEquiv hτ r ⟨k, j⟩) = g k j :=
        congrArg (fun p : (k' : Fin τ) × Fin (iStrideLen τ r k') ↦ g p.1 p.2)
          ((iPrefixStrideEquiv hτ r).left_inv ⟨k, j⟩)
      rw [hidx, hl, hr, hkj k j]
  have hsummand : ∀ h : Fin τ → Fin q → α,
      (if (∀ i : Fin r,
          iTupleStrideEquiv hτ hqm h ⟨i.1, lt_of_lt_of_le i.2 hrm⟩ = iPrefixPiEquiv α hτ r g i)
        then (productBlockPMF hτ hqm π_red (iTupleStrideEquiv hτ hqm h)).toReal else 0) =
        ∏ k : Fin τ,
          if (∀ j : Fin (iStrideLen τ r k),
            h k ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩ = g k j)
          then (π_red (h k)).toReal else 0 := by
    intro h
    have hprod_pi : (productBlockPMF hτ hqm π_red (iTupleStrideEquiv hτ hqm h)).toReal =
        ∏ k : Fin τ, (π_red (h k)).toReal := by
      simp only [productBlockPMF_apply, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun k _ ↦ congrArg (fun z ↦ (π_red z).toReal) ?_
      ext j
      exact congrArg (fun p : Fin τ × Fin q ↦ h p.1 p.2) ((strideEquiv hτ hqm).left_inv (k, j))
    by_cases hp : ∀ k : Fin τ, ∀ j : Fin (iStrideLen τ r k),
        h k ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩ = g k j
    · rw [ite_eq_left ((hmatch h).2 hp), hprod_pi]
      exact Finset.prod_congr rfl fun k _ ↦ (ite_eq_left (hp k)).symm
    · rw [ite_eq_right (fun h0 ↦ hp ((hmatch h).1 h0))]
      push Not at hp; obtain ⟨k₀, hk₀⟩ := hp
      have hnk : ¬ ∀ j : Fin (iStrideLen τ r k₀),
          h k₀ ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k₀)⟩ = g k₀ j :=
        fun h0 ↦ hk₀.choose_spec (h0 hk₀.choose)
      exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (ite_eq_right hnk)).symm
  simp_rw [hsummand]
  rw [← Fintype.prod_sum (fun (k : Fin τ) (hk : Fin q → α) ↦
    if (∀ j : Fin (iStrideLen τ r k),
      hk ⟨j.1, lt_of_lt_of_le j.2 (iStrideLen_le hτ hqm hrm k)⟩ = g k j)
    then (π_red hk).toReal else 0)]
  exact Finset.prod_congr rfl fun k _ ↦
    (blockProb_orderMarkovProcess_le hq Q_red π_red (iStrideLen_le hτ hqm hrm k) (g k)).symm

/-- Exact block-entropy decomposition for `interleavedProcess hm` at block sizes `r ≤ m`:
$$H_r(\mathrm{full}) = \sum_{k=0}^{\tau - 1} H_{\mathrm{strideLen}(\tau, r, k)}(\mathrm{red}).$$ -/
theorem blockEntropy_interleaved_le {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red)
    {r : ℕ} (hrm : r ≤ m) :
    blockEntropy (interleavedMeasure hτ hqm Q_red π_red) (interleavedProcess hm) r =
      ∑ k : Fin τ,
        blockEntropy
          (TauCeti.Probability.markovChainLaw π_red.toMeasure (orderMarkovKernel Q_red))
          (orderMarkovProcess hq) (if k.1 < r % τ then r / τ + 1 else r / τ) := by
  let μ_red := TauCeti.Probability.markovChainLaw π_red.toMeasure (orderMarkovKernel Q_red)
  let X_red := orderMarkovProcess (α := α) hq
  have hstat_red := isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw hq Q_red π_red
    hπ_red
  rw [blockEntropy_eq_sum, ← (iPrefixPiEquiv α hτ r).sum_comp]
  simp_rw [blockProb_interleaved_prefix_prod hτ hq hm hqm Q_red π_red hrm]
  rw [iShannon_sum_prod _ (fun k ↦ sum_blockProb_eq_one hstat_red.aemeasurable (iStrideLen τ r k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (blockEntropy_eq_sum μ_red X_red (iStrideLen τ r k)).symm

/-- Exact predictability-gain transfer at all interior stride multiples `u = k * τ - 1`
(`1 ≤ k < q`): $\mathcal{G}_{k\tau - 1}(\mathrm{full}) = \mathcal{G}_{k - 1}(\mathrm{red})$. -/
theorem predictabilityGain_interleaved_mul_sub_one {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red)
    {k : ℕ} (hk1 : 1 ≤ k) (hkq : k < q) :
    predictabilityGain (interleavedMeasure hτ hqm Q_red π_red)
        (interleavedProcess hm) (k * τ - 1) =
      predictabilityGain
        (TauCeti.Probability.markovChainLaw π_red.toMeasure (orderMarkovKernel Q_red))
        (orderMarkovProcess hq) (k - 1) := by
  let μ := interleavedMeasure hτ hqm Q_red π_red
  let X := interleavedProcess (α := α) hm
  let μ_red := TauCeti.Probability.markovChainLaw π_red.toMeasure (orderMarkovKernel Q_red)
  let X_red := orderMarkovProcess (α := α) hq
  let H := blockEntropy μ_red X_red
  have hkτ_pos : 1 ≤ k * τ := Nat.mul_pos hk1 hτ
  have hu1_eq : (k * τ - 1) + 1 = k * τ := Nat.sub_add_cancel hkτ_pos
  have hu2_eq : (k * τ - 1) + 2 = k * τ + 1 := by omega
  have hq_sub : (q - 1).succ = q := Nat.sub_add_cancel hq
  have hu2_le : k * τ + 1 ≤ m := by
    calc k * τ + 1
        ≤ (q - 1) * τ + τ := Nat.add_le_add (Nat.mul_le_mul_right τ (Nat.le_pred_of_lt hkq)) hτ
      _ = (q - 1).succ * τ := (Nat.succ_mul (q - 1) τ).symm
      _ = q * τ := by rw [hq_sub]
      _ = m := hqm
  have hH0 : blockEntropy μ X (k * τ - 1) =
      ∑ c : Fin τ, H (if c.1 < (k * τ - 1) % τ then (k * τ - 1) / τ + 1 else (k * τ - 1) / τ) :=
    blockEntropy_interleaved_le hτ hq hm hqm Q_red π_red hπ_red (by omega)
  have hH1 : blockEntropy μ X ((k * τ - 1) + 1) =
      ∑ c : Fin τ, H (if c.1 < k * τ % τ then k * τ / τ + 1 else k * τ / τ) := by
    rw [hu1_eq]
    exact blockEntropy_interleaved_le hτ hq hm hqm Q_red π_red hπ_red (by omega)
  have hH2 : blockEntropy μ X ((k * τ - 1) + 2) =
      ∑ c : Fin τ, H (if c.1 < (k * τ + 1) % τ then (k * τ + 1) / τ + 1 else (k * τ + 1) / τ) := by
    rw [hu2_eq]
    exact blockEntropy_interleaved_le hτ hq hm hqm Q_red π_red hπ_red hu2_le
  have hkm1 : k * τ - 1 = (k - 1) * τ + (τ - 1) := by
    have hk_sub : (k - 1).succ = k := Nat.sub_add_cancel hk1
    have hmul : k * τ = (k - 1) * τ + τ := by
      calc k * τ = (k - 1).succ * τ := by rw [hk_sub]
        _ = (k - 1) * τ + τ := Nat.succ_mul (k - 1) τ
    omega
  have hdiv0 : (k * τ - 1) / τ = k - 1 := by
    rw [hkm1, mul_comm (k - 1) τ, Nat.mul_add_div hτ,
      Nat.div_eq_of_lt (Nat.sub_lt hτ zero_lt_one), add_zero]
  have hmod0 : (k * τ - 1) % τ = τ - 1 := by
    rw [hkm1, mul_comm (k - 1) τ, Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.sub_lt hτ zero_lt_one)]
  have hdiv1 : k * τ / τ = k := Nat.mul_div_left k hτ
  have hmod1 : k * τ % τ = 0 := Nat.mul_mod_left k τ
  rw [predictabilityGain_def, predictabilityGain_def, hH2, hH1, hH0]
  rw [show (k - 1) + 1 = k by omega, show (k - 1) + 2 = k + 1 by omega]
  simp only [hdiv0, hmod0, hdiv1, hmod1, Nat.not_lt_zero, ↓reduceIte, Nat.sub_add_cancel hk1]
  by_cases hτ1 : τ = 1
  · subst hτ1
    have hsum1 : ∀ f : Fin 1 → ℝ, ∑ c : Fin 1, f c = f 0 := fun f ↦ Fin.sum_univ_one f
    simp only [hsum1, Nat.mod_one, Nat.div_one, Fin.val_zero, lt_irrefl, ↓reduceIte, mul_one]; rfl
  · have hτ2 : 2 ≤ τ := by omega
    have hdiv2 : (k * τ + 1) / τ = k := by
      rw [mul_comm k τ, Nat.mul_add_div hτ, Nat.div_eq_of_lt (by omega), add_zero]
    have hmod2 : (k * τ + 1) % τ = 1 := by
      rw [mul_comm k τ, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    simp only [hdiv2, hmod2]
    let c₀ : Fin τ := ⟨0, hτ⟩
    let c₁ : Fin τ := ⟨τ - 1, Nat.sub_lt hτ zero_lt_one⟩
    have hc_ne : c₀ ≠ c₁ := fun h ↦ by
      have hv := congrArg Fin.val h; dsimp [c₀, c₁] at hv; omega
    have hterm : ∀ c : Fin τ,
        (H (if c.1 < 1 then k + 1 else k) - 2 * H k + H (if c.1 < τ - 1 then k else k - 1)) =
          if c = c₀ then H (k + 1) - H k else if c = c₁ then H (k - 1) - H k else 0 := by
      intro c
      rcases eq_or_ne c c₀ with rfl | hc0
      · have h0lt1 : (0 : ℕ) < 1 := zero_lt_one
        have h0lt : (0 : ℕ) < τ - 1 := by omega
        simp [c₀, h0lt1, h0lt]; ring
      · rcases eq_or_ne c c₁ with rfl | hc1
        · have hnot1 : ¬ (τ - 1 < 1) := by omega
          simp [c₁, hc_ne.symm, hnot1]; ring
        · have hv0 : c.1 ≠ 0 := fun h ↦ hc0 (Fin.ext h)
          have hv1 : c.1 ≠ τ - 1 := fun h ↦ hc1 (Fin.ext h)
          have h1 : ¬ (c.1 < 1) := by omega
          have h2 : c.1 < τ - 1 := by have := c.2; omega
          simp [hc0, hc1, h1, h2]; ring
    have hcomb : (∑ x : Fin τ, H (if x.1 < 1 then k + 1 else k)) -
        2 * (∑ x : Fin τ, H k) + (∑ x : Fin τ, H (if x.1 < τ - 1 then k else k - 1)) =
        H (k + 1) - 2 * H k + H (k - 1) := by
      calc (∑ x : Fin τ, H (if x.1 < 1 then k + 1 else k)) -
            2 * (∑ x : Fin τ, H k) + (∑ x : Fin τ, H (if x.1 < τ - 1 then k else k - 1))
          = ∑ c : Fin τ, (H (if c.1 < 1 then k + 1 else k) - 2 * H k +
              H (if c.1 < τ - 1 then k else k - 1)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        _ = ∑ c : Fin τ, (if c = c₀ then H (k + 1) - H k
              else if c = c₁ then H (k - 1) - H k else 0) :=
            Finset.sum_congr rfl fun c _ ↦ hterm c
        _ = H (k + 1) - 2 * H k + H (k - 1) := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀), ite_eq_left rfl]
            have hsum1 : ∀ x ∈ Finset.univ.erase c₀,
                (if x = c₀ then H (k + 1) - H k
                  else if x = c₁ then H (k - 1) - H k else 0) =
                if x = c₁ then H (k - 1) - H k else 0 :=
              fun x hx ↦ ite_eq_right (Finset.ne_of_mem_erase hx)
            rw [Finset.sum_congr rfl hsum1, Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_erase.2 ⟨hc_ne.symm, Finset.mem_univ c₁⟩)]
            ring
    rw [hcomb]

/-- Minimal memory order of an interleaved `q * τ`-order Markov chain is `m = q * τ` (and
`0 < predictabilityGain fullMeasure fullProcess (m - 1)`) whenever `Q_red` depends non-trivially
on its oldest coordinate on two supported `q`-blocks sharing their `(q - 1)`-suffix. -/
theorem processMemory_interleaved_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [DecidableEq α]
    {τ q m : ℕ} (hτ : 1 ≤ τ) (hq : 1 ≤ q) (hm : 1 ≤ m) (hqm : q * τ = m)
    (Q_red : (Fin q → α) → PMF α) (π_red : PMF (Fin q → α))
    (hπ_red : IsStationaryBlockLaw hq Q_red π_red)
    (z z' : Fin q → α) (y : α)
    (hz : 0 < (π_red z).toReal) (hz' : 0 < (π_red z').toReal)
    (hsuff : ∀ j : Fin (q - 1), z ⟨j.1 + 1, by omega⟩ = z' ⟨j.1 + 1, by omega⟩)
    (hne : (Q_red z y).toReal ≠ (Q_red z' y).toReal) :
    HasFiniteMemory (interleavedMeasure hτ hqm Q_red π_red) (interleavedProcess hm) ∧
      processMemory (interleavedMeasure hτ hqm Q_red π_red) (interleavedProcess hm) = m ∧
      0 < predictabilityGain (interleavedMeasure hτ hqm Q_red π_red)
        (interleavedProcess hm) (m - 1) := by
  let μ := interleavedMeasure hτ hqm Q_red π_red
  let X := interleavedProcess (α := α) hm
  refine processMemory_eq_of_hasMarkovMemory
    (isStationaryProcess_interleaved hτ hq hm hqm Q_red π_red hπ_red) hm
    (hasMarkovMemory_orderMarkovProcess hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red)) ?_
  intro hmem'
  let w : Fin m → α :=
    iTupleStrideEquiv hτ hqm (fun k j ↦ if k.1 = 0 then z j else z j)
  let w' : Fin m → α :=
    iTupleStrideEquiv hτ hqm (fun k j ↦ if k.1 = 0 then z' j else z j)
  have hw_prob : 0 < blockProb μ X m w := by
    dsimp only [μ, X, interleavedMeasure, interleavedProcess]
    rw [blockProb_orderMarkovProcess_eq hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red) w]
    simp only [productBlockPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_pos fun k _ ↦ ?_
    have hk_arg : (fun j : Fin q ↦ w (strideEquiv hτ hqm (k, j))) = z := funext fun j ↦ by
      simp [w, iTupleStrideEquiv]
    rw [hk_arg]; exact hz
  have hw'_prob : 0 < blockProb μ X m w' := by
    dsimp only [μ, X, interleavedMeasure, interleavedProcess]
    rw [blockProb_orderMarkovProcess_eq hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red) w']
    simp only [productBlockPMF_apply, ENNReal.toReal_prod]
    refine Finset.prod_pos fun k _ ↦ ?_
    by_cases hk : k.1 = 0
    · have hk_arg : (fun j : Fin q ↦ w' (strideEquiv hτ hqm (k, j))) = z' := funext fun j ↦ by
        simp [w', iTupleStrideEquiv, hk]
      rw [hk_arg]; exact hz'
    · have hk_arg : (fun j : Fin q ↦ w' (strideEquiv hτ hqm (k, j))) = z := funext fun j ↦ by
        simp [w', iTupleStrideEquiv, hk]
      rw [hk_arg]; exact hz
  have htail_eq : tailBlock (Nat.sub_le m 1) w = tailBlock (Nat.sub_le m 1) w' := by
    ext i
    have hidx_pos : 0 < m - (m - 1) + i.1 := by omega
    have hidx_lt : m - (m - 1) + i.1 < m := by omega
    let idx : Fin m := ⟨m - (m - 1) + i.1, hidx_lt⟩
    change (if ((strideEquiv hτ hqm).symm idx).1.1 = 0
        then z ((strideEquiv hτ hqm).symm idx).2
        else z ((strideEquiv hτ hqm).symm idx).2) =
      (if ((strideEquiv hτ hqm).symm idx).1.1 = 0
        then z' ((strideEquiv hτ hqm).symm idx).2
        else z ((strideEquiv hτ hqm).symm idx).2)
    by_cases hmod : ((strideEquiv hτ hqm).symm idx).1.1 = 0
    · have hmod0 : idx.1 % τ = 0 := hmod
      have hdiv_lt : idx.1 / τ < q := (Nat.div_lt_iff_lt_mul hτ).2 (hqm ▸ idx.2)
      have hdiv_pos : 1 ≤ idx.1 / τ := Nat.pos_of_ne_zero fun h0 ↦ by
        have hmod_add := Nat.mod_add_div' idx.1 τ
        have hmul0 : (idx.1 / τ) * τ = 0 := by rw [h0, Nat.zero_mul]
        rw [hmod0, hmul0, zero_add] at hmod_add
        exact hidx_pos.ne hmod_add
      let j : Fin (q - 1) := ⟨idx.1 / τ - 1, Nat.sub_lt_sub_right hdiv_pos hdiv_lt⟩
      have hj_eq : ((strideEquiv hτ hqm).symm idx).2 = ⟨j.1 + 1, by omega⟩ :=
        Fin.ext (Nat.sub_add_cancel hdiv_pos).symm
      rw [ite_eq_left hmod, ite_eq_left hmod, hj_eq, hsuff j]
    · rw [ite_eq_right hmod, ite_eq_right hmod]
  have hc1 := ((hasMarkovMemory_iff_condTransProb
    (isStationaryProcess_interleaved hτ hq hm hqm Q_red π_red hπ_red) (m - 1)).1
    hmem') m (Nat.sub_le m 1) w y hw_prob
  have hc2 := ((hasMarkovMemory_iff_condTransProb
    (isStationaryProcess_interleaved hτ hq hm hqm Q_red π_red hπ_red) (m - 1)).1
    hmem') m (Nat.sub_le m 1) w' y hw'_prob
  rw [htail_eq, ← hc2] at hc1
  dsimp only [μ, X, interleavedMeasure, interleavedProcess] at hc1
  rw [condTransProb_orderMarkovProcess_eq hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red) w y hw_prob,
    condTransProb_orderMarkovProcess_eq hm (interleavedTransition hτ hqm Q_red)
      (productBlockPMF hτ hqm π_red) w' y hw'_prob] at hc1
  have hw_arg : (fun j : Fin q ↦ w (strideEquiv hτ hqm (⟨0, hτ⟩, j))) = z := funext fun j ↦ by
    simp [w, iTupleStrideEquiv]
  have hw'_arg : (fun j : Fin q ↦ w' (strideEquiv hτ hqm (⟨0, hτ⟩, j))) = z' := funext fun j ↦ by
    simp [w', iTupleStrideEquiv]
  dsimp only [interleavedTransition] at hc1
  rw [hw_arg, hw'_arg] at hc1
  exact hne hc1

@[simp]
private lemma fin2_cons_zero {α : Type*} (a b : α) :
    @Fin.cons 1 (fun _ ↦ α) a (@Fin.cons 0 (fun _ ↦ α) b Fin.elim0) 0 = a := rfl

@[simp]
private lemma fin2_cons_one {α : Type*} (a b : α) :
    @Fin.cons 1 (fun _ ↦ α) a (@Fin.cons 0 (fun _ ↦ α) b Fin.elim0) 1 = b := rfl

@[simp]
private lemma fin3_cons_zero {α : Type*} (a b c : α) :
    @Fin.cons 2 (fun _ ↦ α) a
      (@Fin.cons 1 (fun _ ↦ α) b (@Fin.cons 0 (fun _ ↦ α) c Fin.elim0)) 0 = a := rfl

@[simp]
private lemma fin3_cons_one {α : Type*} (a b c : α) :
    @Fin.cons 2 (fun _ ↦ α) a
      (@Fin.cons 1 (fun _ ↦ α) b (@Fin.cons 0 (fun _ ↦ α) c Fin.elim0)) 1 = b := rfl

@[simp]
private lemma fin3_cons_two {α : Type*} (a b c : α) :
    @Fin.cons 2 (fun _ ↦ α) a
      (@Fin.cons 1 (fun _ ↦ α) b (@Fin.cons 0 (fun _ ↦ α) c Fin.elim0)) 2 = c := rfl

@[simp]
private lemma fin4_cons_zero {α : Type*} (a b c d : α) :
    @Fin.cons 3 (fun _ ↦ α) a (@Fin.cons 2 (fun _ ↦ α) b
      (@Fin.cons 1 (fun _ ↦ α) c (@Fin.cons 0 (fun _ ↦ α) d Fin.elim0))) 0 = a := rfl

@[simp]
private lemma fin4_cons_one {α : Type*} (a b c d : α) :
    @Fin.cons 3 (fun _ ↦ α) a (@Fin.cons 2 (fun _ ↦ α) b
      (@Fin.cons 1 (fun _ ↦ α) c (@Fin.cons 0 (fun _ ↦ α) d Fin.elim0))) 1 = b := rfl

@[simp]
private lemma fin4_cons_two {α : Type*} (a b c d : α) :
    @Fin.cons 3 (fun _ ↦ α) a (@Fin.cons 2 (fun _ ↦ α) b
      (@Fin.cons 1 (fun _ ↦ α) c (@Fin.cons 0 (fun _ ↦ α) d Fin.elim0))) 2 = c := rfl

@[simp]
private lemma fin4_cons_three {α : Type*} (a b c d : α) :
    @Fin.cons 3 (fun _ ↦ α) a (@Fin.cons 2 (fun _ ↦ α) b
      (@Fin.cons 1 (fun _ ↦ α) c (@Fin.cons 0 (fun _ ↦ α) d Fin.elim0))) 3 = d := rfl

private lemma iSum_fin_succ {α M : Type*} [Fintype α] [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → α) → M) :
    ∑ u : Fin (n + 1) → α, f u = ∑ x : α, ∑ v : Fin n → α, f (Fin.cons x v) := by
  let e : α × (Fin n → α) ≃ (Fin (n + 1) → α) :=
    { toFun := fun p ↦ Fin.cons p.1 p.2
      invFun := fun w ↦ (w 0, tailBlock (Nat.le_succ n) w)
      left_inv := fun p ↦ by
        ext i
        · rfl
        · simp only [tailBlock_apply]
          have hi : (⟨(n + 1) - n + i.1, by omega⟩ : Fin (n + 1)) = i.succ :=
            Fin.ext (by dsimp; omega)
          rw [hi, Fin.cons_succ]
      right_inv := fun w ↦ funext fun i ↦ by
        induction i using Fin.cases with
        | zero => rfl
        | succ j =>
          dsimp only; rw [Fin.cons_succ, tailBlock_apply]
          exact congrArg w (Fin.ext (by dsimp; omega)) }
  exact (Equiv.sum_comp e f).symm.trans (Fintype.sum_prod_type _)

private lemma iSum_fin_zero {α M : Type*} [AddCommMonoid M] [Fintype (Fin 0 → α)]
    (f : (Fin 0 → α) → M) : ∑ u : Fin 0 → α, f u = f Fin.elim0 := by
  rw [Fintype.sum_unique]; congr 1

private lemma iSum_fin_two {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 2 → α) → M) :
    ∑ u : Fin 2 → α, f u = ∑ a : α, ∑ b : α, f (Fin.cons a (Fin.cons b Fin.elim0)) := by
  rw [iSum_fin_succ]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [iSum_fin_succ]; exact Finset.sum_congr rfl fun b _ ↦ iSum_fin_zero _

private lemma iSum_fin_three {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 3 → α) → M) :
    ∑ u : Fin 3 → α, f u =
      ∑ a : α, ∑ b : α, ∑ c : α, f (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0))) := by
  rw [iSum_fin_succ]; exact Finset.sum_congr rfl fun a _ ↦ iSum_fin_two _

private lemma iSum_fin_four {α M : Type*} [Fintype α] [AddCommMonoid M]
    (f : (Fin 4 → α) → M) :
    ∑ u : Fin 4 → α, f u =
      ∑ a : α, ∑ b : α, ∑ c : α, ∑ d : α,
        f (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))) := by
  rw [iSum_fin_succ]; exact Finset.sum_congr rfl fun a _ ↦ iSum_fin_three _

private lemma iFin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> decide

/-- Reduced $3$rd-order binary transition kernel for the `m = 6`, `τ = 2` interleaved benchmark
`fig5aProcess`. -/
def fig5aRedTransition : (Fin 3 → Fin 2) → PMF (Fin 2) :=
  fun u ↦
    if u 0 = 0 then
      if u 1 = 0 then
        if u 2 = 0 then fin2PMF (4 / 5) (by norm_num) (by norm_num)
        else fin2PMF (1 / 4) (by norm_num) (by norm_num)
      else
        if u 2 = 0 then fin2PMF (1 / 2) (by norm_num) (by norm_num)
        else fin2PMF (3 / 4) (by norm_num) (by norm_num)
    else
      if u 1 = 0 then
        if u 2 = 0 then fin2PMF (1 / 2) (by norm_num) (by norm_num)
        else fin2PMF (1 / 2) (by norm_num) (by norm_num)
      else
        if u 2 = 0 then fin2PMF (3 / 4) (by norm_num) (by norm_num)
        else fin2PMF (1 / 4) (by norm_num) (by norm_num)

/-- Real-valued stationary $3$-block weights for `fig5aRedTransition` (`denominator 17`). -/
def fig5aRedStatReal (u : Fin 3 → Fin 2) : ℝ :=
  if u 0 = 0 then
    if u 1 = 0 then if u 2 = 0 then 5 / 17 else 2 / 17
    else if u 2 = 0 then 1 / 17 else 2 / 17
  else
    if u 1 = 0 then if u 2 = 0 then 2 / 17 else 1 / 17
    else if u 2 = 0 then 2 / 17 else 2 / 17

/-- Stationary $3$-block distribution of `fig5aRedTransition`. -/
def fig5aRedStationary : PMF (Fin 3 → Fin 2) :=
  realPMF fig5aRedStatReal (fun u ↦ by dsimp [fig5aRedStatReal]; split_ifs <;> positivity) (by
    rw [iSum_fin_three, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, fig5aRedStatReal, fin3_cons_zero, fin3_cons_one, fin3_cons_two]
    norm_num)

@[simp]
private lemma fig5aRedStationary_toReal (u : Fin 3 → Fin 2) :
    (fig5aRedStationary u).toReal = fig5aRedStatReal u := realPMF_toReal _ _ _ u

private lemma isStationaryBlockLaw_fig5aRed :
    IsStationaryBlockLaw (by omega : 1 ≤ 3) fig5aRedTransition fig5aRedStationary := by
  intro v
  rw [fig5aRedStationary_toReal, iSum_fin_three, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  simp only [fig5aRedStationary_toReal, Nat.reduceSub, Fin.forall_fin_two,
    fin3_cons_zero, fin3_cons_one, fin3_cons_two, fig5aRedStatReal, fig5aRedTransition]
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2) Fin.elim0)) := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  rcases iFin2_cases (v 0) with hv0 | hv0 <;>
    rcases iFin2_cases (v 1) with hv1 | hv1 <;>
    rcases iFin2_cases (v 2) with hv2 | hv2 <;>
    · simp only [hv0, hv1, hv2, fin3_cons_zero, fin3_cons_one, fin3_cons_two]
      norm_num

/-- Stationary Markov path measure on `ℕ → Fin 6 → Fin 2` for the `m = 6`, `τ = 2` interleaved
benchmark `fig5aProcess`. -/
def fig5aMeasure : Measure (ℕ → Fin 6 → Fin 2) :=
  interleavedMeasure (by omega : 1 ≤ 2) (rfl : 3 * 2 = 6)
    fig5aRedTransition fig5aRedStationary

/-- Coordinate readout process for the `m = 6`, `τ = 2` interleaved benchmark `fig5aMeasure`. -/
def fig5aProcess (n : ℕ) (ω : ℕ → Fin 6 → Fin 2) : Fin 2 :=
  interleavedProcess (by omega : 1 ≤ 6) n ω

/-- `fig5aMeasure` is a probability measure. -/
instance isProbabilityMeasure_fig5aMeasure : IsProbabilityMeasure fig5aMeasure := by
  dsimp only [fig5aMeasure, interleavedMeasure]
  infer_instance

/-- Strict stationarity of `fig5aProcess` under `fig5aMeasure`. -/
theorem isStationaryProcess_fig5aProcess : IsStationaryProcess fig5aProcess fig5aMeasure :=
  isStationaryProcess_interleaved (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (by omega : 1 ≤ 6)
    (rfl : 3 * 2 = 6) fig5aRedTransition fig5aRedStationary isStationaryBlockLaw_fig5aRed

/-- Minimal memory order of `fig5aProcess` is `m = 6`, with `0 < predictabilityGain ... 5`. -/
theorem processMemory_fig5aProcess :
    HasFiniteMemory fig5aMeasure fig5aProcess ∧
      processMemory fig5aMeasure fig5aProcess = 6 ∧
      0 < predictabilityGain fig5aMeasure fig5aProcess 5 := by
  let z0 : Fin 3 → Fin 2 := Fin.cons 0 (Fin.cons 0 (Fin.cons 0 Fin.elim0))
  let z1 : Fin 3 → Fin 2 := Fin.cons 1 (Fin.cons 0 (Fin.cons 0 Fin.elim0))
  refine processMemory_interleaved_eq (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (by omega : 1 ≤ 6)
    (rfl : 3 * 2 = 6) fig5aRedTransition fig5aRedStationary isStationaryBlockLaw_fig5aRed z0 z1 0
    (by norm_num [z0, fig5aRedStatReal]) (by norm_num [z1, fig5aRedStatReal])
    (fun j ↦ by fin_cases j <;> rfl) ?_
  norm_num [z0, z1, fig5aRedTransition]

/-- For `fig5aProcess` (`m = 6`, `τ = 2`), `predictabilityGain` vanishes at all `u` not of the form
`2 * k - 1` (in particular at `u = 0, 2, 4` and all `u ≥ 6`). -/
theorem predictabilityGain_fig5aProcess_zero (u : ℕ) (hu : ¬ (u < 6 ∧ 2 ∣ u + 1)) :
    predictabilityGain fig5aMeasure fig5aProcess u = 0 :=
  predictabilityGain_interleaved_non_div (by omega : 1 ≤ 2) (by omega : 1 ≤ 3) (by omega : 1 ≤ 6)
    (rfl : 3 * 2 = 6) fig5aRedTransition fig5aRedStationary isStationaryBlockLaw_fig5aRed u hu

private lemma fig5aRed_prefix1_iff (a b c : Fin 2) :
    (∀ i : Fin 1,
      (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) : Fin 3 → Fin 2) ⟨i.1, by omega⟩ = 0) ↔
      a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma fig5aRed_prefix2_iff (a b c : Fin 2) :
    (∀ i : Fin 2,
      (Fin.cons a (Fin.cons b (Fin.cons c Fin.elim0)) : Fin 3 → Fin 2) ⟨i.1, by omega⟩ = 0) ↔
      (a = 0 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- For `fig5aProcess` (`m = 6`, `τ = 2`), all three stride peaks `u = 1, 3, 5` have strictly
positive predictability gain. -/
theorem predictabilityGain_fig5aProcess_pos :
    0 < predictabilityGain fig5aMeasure fig5aProcess 1 ∧
      0 < predictabilityGain fig5aMeasure fig5aProcess 3 ∧
      0 < predictabilityGain fig5aMeasure fig5aProcess 5 := by
  have h5 : 0 < predictabilityGain fig5aMeasure fig5aProcess 5 :=
    processMemory_fig5aProcess.2.2
  let μ_red := TauCeti.Probability.markovChainLaw fig5aRedStationary.toMeasure
    (orderMarkovKernel fig5aRedTransition)
  let X_red := orderMarkovProcess (α := Fin 2) (by omega : 1 ≤ 3)
  have hstat_red := isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw
    (by omega : 1 ≤ 3) fig5aRedTransition fig5aRedStationary isStationaryBlockLaw_fig5aRed
  have hbp1 : blockProb μ_red X_red 1 (fun _ : Fin 1 ↦ (0 : Fin 2)) = 10 / 17 := by
    rw [blockProb_orderMarkovProcess_le (by omega : 1 ≤ 3) fig5aRedTransition
        fig5aRedStationary (by omega : 1 ≤ 3),
      iSum_fin_three, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, fig5aRedStationary_toReal, fig5aRed_prefix1_iff, fig5aRedStatReal,
      fin3_cons_zero, fin3_cons_one, fin3_cons_two]
    norm_num
  have hbp2 : blockProb μ_red X_red 2 (fun _ : Fin 2 ↦ (0 : Fin 2)) = 7 / 17 := by
    rw [blockProb_orderMarkovProcess_le (by omega : 1 ≤ 3) fig5aRedTransition
        fig5aRedStationary (by omega : 2 ≤ 3),
      iSum_fin_three, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, fig5aRedStationary_toReal, fig5aRed_prefix2_iff, fig5aRedStatReal,
      fin3_cons_zero, fin3_cons_one, fin3_cons_two]
    norm_num
  have hbp3 : blockProb μ_red X_red 3 (fun _ : Fin 3 ↦ (0 : Fin 2)) = 5 / 17 := by
    rw [blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 3) fig5aRedTransition
        fig5aRedStationary, fig5aRedStationary_toReal, fig5aRedStatReal]
    norm_num
  have hred0 : 0 < predictabilityGain μ_red X_red 0 := by
    refine lt_of_le_of_ne (predictabilityGain_nonneg hstat_red 0) fun heq ↦ ?_
    have hloc := (predictabilityGain_eq_zero_iff_localNullHyp hstat_red 0).1 heq.symm
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2)
    have hsnoc1 : Fin.snoc (tailBlock (Nat.le_succ 0) (fun _ : Fin 1 ↦ (0 : Fin 2)))
        (0 : Fin 2) = fun _ : Fin 1 ↦ (0 : Fin 2) := by ext i; fin_cases i; rfl
    have hsnoc2 : Fin.snoc (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2) =
        fun _ : Fin 2 ↦ (0 : Fin 2) := by ext i; fin_cases i <;> rfl
    rw [blockProb_zero_eq_one, hsnoc1, hsnoc2, hbp1, hbp2] at hloc
    norm_num at hloc
  have hred1 : 0 < predictabilityGain μ_red X_red 1 := by
    refine lt_of_le_of_ne (predictabilityGain_nonneg hstat_red 1) fun heq ↦ ?_
    have hloc := (predictabilityGain_eq_zero_iff_localNullHyp hstat_red 1).1 heq.symm
      (fun _ : Fin 2 ↦ (0 : Fin 2)) (0 : Fin 2)
    have htail : tailBlock (Nat.le_succ 1) (fun _ : Fin 2 ↦ (0 : Fin 2)) =
        fun _ : Fin 1 ↦ (0 : Fin 2) := by ext i; fin_cases i; rfl
    have hsnoc2 : Fin.snoc (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2) =
        fun _ : Fin 2 ↦ (0 : Fin 2) := by ext i; fin_cases i <;> rfl
    have hsnoc3 : Fin.snoc (fun _ : Fin 2 ↦ (0 : Fin 2)) (0 : Fin 2) =
        fun _ : Fin 3 ↦ (0 : Fin 2) := by ext i; fin_cases i <;> rfl
    rw [htail, hsnoc2, hsnoc3, hbp1, hbp2, hbp3] at hloc
    norm_num at hloc
  have h1 : predictabilityGain fig5aMeasure fig5aProcess 1 = predictabilityGain μ_red X_red 0 :=
    predictabilityGain_interleaved_mul_sub_one (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)
      (by omega : 1 ≤ 6) (rfl : 3 * 2 = 6) fig5aRedTransition fig5aRedStationary
      isStationaryBlockLaw_fig5aRed (k := 1) (by omega) (by omega)
  have h3 : predictabilityGain fig5aMeasure fig5aProcess 3 = predictabilityGain μ_red X_red 1 :=
    predictabilityGain_interleaved_mul_sub_one (by omega : 1 ≤ 2) (by omega : 1 ≤ 3)
      (by omega : 1 ≤ 6) (rfl : 3 * 2 = 6) fig5aRedTransition fig5aRedStationary
      isStationaryBlockLaw_fig5aRed (k := 2) (by omega) (by omega)
  exact ⟨h1 ▸ hred0, h3 ▸ hred1, h5⟩

/-- Reduced $2$nd-order binary transition kernel for the `m = 6`, `τ = 3` interleaved benchmark
`fig5bProcess`. -/
def fig5bRedTransition : (Fin 2 → Fin 2) → PMF (Fin 2) :=
  fun u ↦
    if u 0 = 0 then
      if u 1 = 0 then fin2PMF (3 / 4) (by norm_num) (by norm_num)
      else fin2PMF (1 / 2) (by norm_num) (by norm_num)
    else
      if u 1 = 0 then fin2PMF (1 / 2) (by norm_num) (by norm_num)
      else fin2PMF (1 / 2) (by norm_num) (by norm_num)

/-- Real-valued stationary $2$-block weights for `fig5bRedTransition` (`denominator 5`). -/
def fig5bRedStatReal (u : Fin 2 → Fin 2) : ℝ :=
  if u 0 = 0 ∧ u 1 = 0 then 2 / 5 else 1 / 5

/-- Stationary $2$-block distribution of `fig5bRedTransition`. -/
def fig5bRedStationary : PMF (Fin 2 → Fin 2) :=
  realPMF fig5bRedStatReal (fun u ↦ by dsimp [fig5bRedStatReal]; split_ifs <;> positivity) (by
    rw [iSum_fin_two, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, fig5bRedStatReal, fin2_cons_zero, fin2_cons_one]
    norm_num)

@[simp]
private lemma fig5bRedStationary_toReal (u : Fin 2 → Fin 2) :
    (fig5bRedStationary u).toReal = fig5bRedStatReal u := realPMF_toReal _ _ _ u

private lemma isStationaryBlockLaw_fig5bRed :
    IsStationaryBlockLaw (by omega : 1 ≤ 2) fig5bRedTransition fig5bRedStationary := by
  intro v
  rw [fig5bRedStationary_toReal, iSum_fin_two, Fin.sum_univ_two]
  simp_rw [Fin.sum_univ_two]
  simp only [fig5bRedStationary_toReal, Nat.reduceSub, Fin.forall_fin_one,
    fin2_cons_zero, fin2_cons_one, fig5bRedStatReal, fig5bRedTransition]
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) Fin.elim0) := by ext i; fin_cases i <;> rfl
  rw [hv]
  rcases iFin2_cases (v 0) with hv0 | hv0 <;> rcases iFin2_cases (v 1) with hv1 | hv1 <;>
    · simp only [hv0, hv1, fin2_cons_zero, fin2_cons_one]
      norm_num

/-- Stationary Markov path measure on `ℕ → Fin 6 → Fin 2` for the `m = 6`, `τ = 3` interleaved
benchmark `fig5bProcess`. -/
def fig5bMeasure : Measure (ℕ → Fin 6 → Fin 2) :=
  interleavedMeasure (by omega : 1 ≤ 3) (rfl : 2 * 3 = 6)
    fig5bRedTransition fig5bRedStationary

/-- Coordinate readout process for the `m = 6`, `τ = 3` interleaved benchmark `fig5bMeasure`. -/
def fig5bProcess (n : ℕ) (ω : ℕ → Fin 6 → Fin 2) : Fin 2 :=
  interleavedProcess (by omega : 1 ≤ 6) n ω

/-- `fig5bMeasure` is a probability measure. -/
instance isProbabilityMeasure_fig5bMeasure : IsProbabilityMeasure fig5bMeasure := by
  dsimp only [fig5bMeasure, interleavedMeasure]
  infer_instance

/-- Strict stationarity of `fig5bProcess` under `fig5bMeasure`. -/
theorem isStationaryProcess_fig5bProcess : IsStationaryProcess fig5bProcess fig5bMeasure :=
  isStationaryProcess_interleaved (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) (by omega : 1 ≤ 6)
    (rfl : 2 * 3 = 6) fig5bRedTransition fig5bRedStationary isStationaryBlockLaw_fig5bRed

/-- Minimal memory order of `fig5bProcess` is `m = 6`, with `0 < predictabilityGain ... 5`. -/
theorem processMemory_fig5bProcess :
    HasFiniteMemory fig5bMeasure fig5bProcess ∧
      processMemory fig5bMeasure fig5bProcess = 6 ∧
      0 < predictabilityGain fig5bMeasure fig5bProcess 5 := by
  let z0 : Fin 2 → Fin 2 := Fin.cons 0 (Fin.cons 0 Fin.elim0)
  let z1 : Fin 2 → Fin 2 := Fin.cons 1 (Fin.cons 0 Fin.elim0)
  refine processMemory_interleaved_eq (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) (by omega : 1 ≤ 6)
    (rfl : 2 * 3 = 6) fig5bRedTransition fig5bRedStationary isStationaryBlockLaw_fig5bRed z0 z1 0
    (by norm_num [z0, fig5bRedStatReal]) (by norm_num [z1, fig5bRedStatReal])
    (fun j ↦ by fin_cases j; rfl) ?_
  norm_num [z0, z1, fig5bRedTransition]

/-- For `fig5bProcess` (`m = 6`, `τ = 3`), `predictabilityGain` vanishes at all `u` not of the form
`3 * k - 1` (in particular at `u = 0, 1, 3, 4` and all `u ≥ 6`). -/
theorem predictabilityGain_fig5bProcess_zero (u : ℕ) (hu : ¬ (u < 6 ∧ 3 ∣ u + 1)) :
    predictabilityGain fig5bMeasure fig5bProcess u = 0 :=
  predictabilityGain_interleaved_non_div (by omega : 1 ≤ 3) (by omega : 1 ≤ 2) (by omega : 1 ≤ 6)
    (rfl : 2 * 3 = 6) fig5bRedTransition fig5bRedStationary isStationaryBlockLaw_fig5bRed u hu

private lemma fig5bRed_prefix1_iff (a b : Fin 2) :
    (∀ i : Fin 1,
      (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → Fin 2) ⟨i.1, by omega⟩ = 0) ↔ a = 0 := by
  fin_cases a <;> fin_cases b <;> decide

/-- For `fig5bProcess` (`m = 6`, `τ = 3`), both stride peaks `u = 2, 5` have strictly positive
predictability gain. -/
theorem predictabilityGain_fig5bProcess_pos :
    0 < predictabilityGain fig5bMeasure fig5bProcess 2 ∧
      0 < predictabilityGain fig5bMeasure fig5bProcess 5 := by
  have h5 : 0 < predictabilityGain fig5bMeasure fig5bProcess 5 :=
    processMemory_fig5bProcess.2.2
  let μ_red := TauCeti.Probability.markovChainLaw fig5bRedStationary.toMeasure
    (orderMarkovKernel fig5bRedTransition)
  let X_red := orderMarkovProcess (α := Fin 2) (by omega : 1 ≤ 2)
  have hstat_red := isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw
    (by omega : 1 ≤ 2) fig5bRedTransition fig5bRedStationary isStationaryBlockLaw_fig5bRed
  have hred0 : 0 < predictabilityGain μ_red X_red 0 := by
    refine lt_of_le_of_ne (predictabilityGain_nonneg hstat_red 0) fun heq ↦ ?_
    have hloc := (predictabilityGain_eq_zero_iff_localNullHyp hstat_red 0).1 heq.symm
      (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2)
    have hsnoc1 : Fin.snoc (tailBlock (Nat.le_succ 0) (fun _ : Fin 1 ↦ (0 : Fin 2)))
        (0 : Fin 2) = fun _ : Fin 1 ↦ (0 : Fin 2) := by ext i; fin_cases i; rfl
    have hsnoc2 : Fin.snoc (fun _ : Fin 1 ↦ (0 : Fin 2)) (0 : Fin 2) =
        fun _ : Fin 2 ↦ (0 : Fin 2) := by ext i; fin_cases i <;> rfl
    have hbp1 : blockProb μ_red X_red 1 (fun _ : Fin 1 ↦ (0 : Fin 2)) = 3 / 5 := by
      rw [blockProb_orderMarkovProcess_le (by omega : 1 ≤ 2) fig5bRedTransition
          fig5bRedStationary (by omega : 1 ≤ 2),
        iSum_fin_two, Fin.sum_univ_two]
      simp_rw [Fin.sum_univ_two, fig5bRedStationary_toReal, fig5bRed_prefix1_iff, fig5bRedStatReal,
        fin2_cons_zero, fin2_cons_one]
      norm_num
    have hbp2 : blockProb μ_red X_red 2 (fun _ : Fin 2 ↦ (0 : Fin 2)) = 2 / 5 := by
      rw [blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 2) fig5bRedTransition
          fig5bRedStationary, fig5bRedStationary_toReal, fig5bRedStatReal]
      norm_num
    rw [blockProb_zero_eq_one, hsnoc1, hsnoc2, hbp1, hbp2] at hloc
    norm_num at hloc
  have h2 : predictabilityGain fig5bMeasure fig5bProcess 2 = predictabilityGain μ_red X_red 0 :=
    predictabilityGain_interleaved_mul_sub_one (by omega : 1 ≤ 3) (by omega : 1 ≤ 2)
      (by omega : 1 ≤ 6) (rfl : 2 * 3 = 6) fig5bRedTransition fig5bRedStationary
      isStationaryBlockLaw_fig5bRed (k := 1) (by omega) (by omega)
  exact ⟨h2 ▸ hred0, h5⟩

end InterleavedMarkovChains

section CounterexampleProp5

/-- Transition kernel on `Fin 4 → Fin 2` (`m = 4`, `τ = 2`): `Q(u₀, u₁, u₂, u₃)` puts mass `1` on
`1 - u₀` (depending solely on `u₀`, hence on `(u₀, u₂)`). -/
def prop5CounterexampleTransition : (Fin 4 → Fin 2) → PMF (Fin 2) :=
  fun u ↦ PMF.pure (1 - u 0)

/-- Boolean membership indicator for the $8$ supported $4$-blocks along the periodic word
`(0, 0, 0, 1, 1, 1, 1, 0)^∞`. -/
def prop5WordMem (u : Fin 4 → Fin 2) : Bool :=
  (u 0 == 0 && u 1 == 0 && u 2 == 0 && u 3 == 1) ||
  (u 0 == 0 && u 1 == 0 && u 2 == 1 && u 3 == 1) ||
  (u 0 == 0 && u 1 == 1 && u 2 == 1 && u 3 == 1) ||
  (u 0 == 1 && u 1 == 1 && u 2 == 1 && u 3 == 1) ||
  (u 0 == 1 && u 1 == 1 && u 2 == 1 && u 3 == 0) ||
  (u 0 == 1 && u 1 == 1 && u 2 == 0 && u 3 == 0) ||
  (u 0 == 1 && u 1 == 0 && u 2 == 0 && u 3 == 0) ||
  (u 0 == 0 && u 1 == 0 && u 2 == 0 && u 3 == 0)

/-- Real-valued stationary $4$-block probability weight (`1 / 8` on the $8$ cyclic blocks, `0`
elsewhere). -/
def prop5StatReal (u : Fin 4 → Fin 2) : ℝ :=
  if prop5WordMem u then 1 / 8 else 0

private lemma prop5StatReal_cons (a b c d : Fin 2) :
    prop5StatReal (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))) =
      if (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
         (a = 0 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
         (a = 0 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
         (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1) ∨
         (a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 0) ∨
         (a = 1 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
         (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨
         (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)
      then 1 / 8 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> rfl

/-- Uniform stationary $4$-block distribution on the $8$ cyclic shifts of `(0,0,0,1,1,1,1,0)`. -/
def prop5CounterexampleStationary : PMF (Fin 4 → Fin 2) :=
  realPMF prop5StatReal (fun u ↦ by dsimp [prop5StatReal]; split_ifs <;> positivity) (by
    rw [iSum_fin_four, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop5StatReal_cons]
    norm_num)

@[simp]
private lemma prop5CounterexampleStationary_toReal (u : Fin 4 → Fin 2) :
    (prop5CounterexampleStationary u).toReal = prop5StatReal u :=
  realPMF_toReal _ _ _ u

/-- Stationary Markov path measure on `ℕ → Fin 4 → Fin 2` for `prop5CounterexampleTransition`. -/
def prop5CounterexampleMeasure : Measure (ℕ → Fin 4 → Fin 2) :=
  TauCeti.Probability.markovChainLaw prop5CounterexampleStationary.toMeasure
    (orderMarkovKernel prop5CounterexampleTransition)

/-- Coordinate process on `ℕ → Fin 2` for `prop5CounterexampleTransition` (`m = 4`, `τ = 2`). -/
def prop5CounterexampleProcess : ℕ → (ℕ → Fin 4 → Fin 2) → Fin 2 :=
  orderMarkovProcess (by omega : 1 ≤ 4)

/-- `prop5CounterexampleMeasure` is a probability measure. -/
instance isProbabilityMeasure_prop5CounterexampleMeasure :
    IsProbabilityMeasure prop5CounterexampleMeasure := by
  dsimp only [prop5CounterexampleMeasure]
  infer_instance

private lemma prop5Step_iff (a b c d v0 v1 v2 v3 : Fin 2) :
    (∀ i : Fin (4 - 1),
      (Fin.cons v0 (Fin.cons v1 (Fin.cons v2 (Fin.cons v3 Fin.elim0))) : Fin 4 → Fin 2)
        ⟨i.1, by omega⟩ =
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 2)
        ⟨i.1 + 1, by omega⟩) ↔
    (v0 = b ∧ v1 = c ∧ v2 = d) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;> fin_cases v3 <;> decide

private lemma prop5Prefix3_iff (a b c d : Fin 2) :
    (∀ i : Fin 3,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 2)
        ⟨i.1, by omega⟩ = 0) ↔ (a = 0 ∧ b = 0 ∧ c = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma prop5Prefix1_iff (a b c d : Fin 2) :
    (∀ i : Fin 1,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 2)
        ⟨i.1, by omega⟩ = 0) ↔ a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma prop5Prefix2_iff (a b c d : Fin 2) :
    (∀ i : Fin 2,
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 2)
        ⟨i.1, by omega⟩ = (Fin.cons 0 (Fin.cons 0 Fin.elim0) : Fin 2 → Fin 2) i) ↔
      (a = 0 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

private lemma pure_one_sub_toReal (a y : Fin 2) :
    (PMF.pure (1 - a) y).toReal = if y = 1 - a then 1 else 0 := by
  fin_cases a <;> fin_cases y <;> simp [PMF.pure_apply]

/-- Strict stationarity of `prop5CounterexampleProcess` under `prop5CounterexampleMeasure`. -/
theorem isStationaryProcess_prop5Counterexample :
    IsStationaryProcess prop5CounterexampleProcess prop5CounterexampleMeasure := by
  refine isStationaryProcess_orderMarkovProcess_of_isStationaryBlockLaw (by omega : 1 ≤ 4)
    prop5CounterexampleTransition prop5CounterexampleStationary fun v ↦ ?_
  rw [prop5CounterexampleStationary_toReal, iSum_fin_four]
  have hv : v = Fin.cons (v 0) (Fin.cons (v 1) (Fin.cons (v 2) (Fin.cons (v 3) Fin.elim0))) := by
    ext i; fin_cases i <;> rfl
  have hlast : v ⟨4 - 1, by decide⟩ = v 3 := rfl
  rw [hlast]
  have hterm : ∀ a b c d : Fin 2,
      (prop5CounterexampleStationary
        (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))))).toReal *
        (if (∀ i : Fin (4 - 1),
            v ⟨i.1, by omega⟩ =
              (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 2)
                ⟨i.1 + 1, by omega⟩)
          then (prop5CounterexampleTransition
            (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))) (v 3)).toReal
          else 0) =
      prop5StatReal (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0)))) *
        (if (v 0 = b ∧ v 1 = c ∧ v 2 = d)
          then (if v 3 = 1 - a then 1 else 0) else 0) := by
    intro a b c d
    rw [prop5CounterexampleStationary_toReal]
    congr 1
    have hstep : (∀ i : Fin (4 - 1),
        v ⟨i.1, by omega⟩ =
          (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d Fin.elim0))) : Fin 4 → Fin 2)
            ⟨i.1 + 1, by omega⟩) ↔ (v 0 = b ∧ v 1 = c ∧ v 2 = d) := by
      conv_lhs => rw [hv]
      exact prop5Step_iff a b c d (v 0) (v 1) (v 2) (v 3)
    by_cases hc : v 0 = b ∧ v 1 = c ∧ v 2 = d
    · rw [ite_eq_left (hstep.2 hc), ite_eq_left hc]
      exact pure_one_sub_toReal a (v 3)
    · rw [ite_eq_right (fun h0 ↦ hc (hstep.1 h0)), ite_eq_right hc]
  simp_rw [hterm, prop5StatReal_cons, Fin.sum_univ_two]
  rw [hv, prop5StatReal_cons]
  rcases iFin2_cases (v 0) with hv0 | hv0 <;>
    rcases iFin2_cases (v 1) with hv1 | hv1 <;>
    rcases iFin2_cases (v 2) with hv2 | hv2 <;>
    rcases iFin2_cases (v 3) with hv3 | hv3 <;>
    · simp only [hv0, hv1, hv2, hv3, fin4_cons_zero, fin4_cons_one, fin4_cons_two, fin4_cons_three]
      norm_num

/-- Minimal memory order of `prop5CounterexampleProcess` is `m = 4`. -/
theorem processMemory_prop5Counterexample :
    HasFiniteMemory prop5CounterexampleMeasure prop5CounterexampleProcess ∧
      processMemory prop5CounterexampleMeasure prop5CounterexampleProcess = 4 ∧
      0 < predictabilityGain prop5CounterexampleMeasure prop5CounterexampleProcess 3 := by
  refine processMemory_eq_of_hasMarkovMemory isStationaryProcess_prop5Counterexample (by omega)
    (hasMarkovMemory_orderMarkovProcess (by omega) prop5CounterexampleTransition
      prop5CounterexampleStationary) ?_
  rw [hasMarkovMemory_def]; push Not
  let w : Fin 4 → Fin 2 := Fin.cons 1 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 Fin.elim0)))
  refine ⟨4, by omega, w, 1, ?_⟩
  have hproc : prop5CounterexampleProcess = orderMarkovProcess (by omega : 1 ≤ 4) := rfl
  have hsnoc : blockProb prop5CounterexampleMeasure prop5CounterexampleProcess 5
      (Fin.snoc w (1 : Fin 2) : Fin 5 → Fin 2) = 0 := by
    rw [prop5CounterexampleMeasure, hproc,
      blockProb_orderMarkovProcess_succ_eq (by omega : 1 ≤ 4) prop5CounterexampleTransition
        prop5CounterexampleStationary w 1]
    have hw0 : w 0 = 1 := rfl
    simp [prop5CounterexampleTransition, hw0, PMF.pure_apply]
  have htail_eq : ∀ i : Fin 3, tailBlock (by omega : 3 ≤ 4) w i = 0 := fun i ↦ by
    fin_cases i <;> rfl
  have htail_prob :
      blockProb prop5CounterexampleMeasure prop5CounterexampleProcess 3
        (tailBlock (by omega : 3 ≤ 4) w) = 1 / 4 := by
    rw [prop5CounterexampleMeasure, hproc,
      blockProb_orderMarkovProcess_le (by omega : 1 ≤ 4) prop5CounterexampleTransition
        prop5CounterexampleStationary (by omega : 3 ≤ 4) (tailBlock (by omega : 3 ≤ 4) w),
      iSum_fin_four, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop5CounterexampleStationary_toReal, prop5StatReal_cons,
      htail_eq, prop5Prefix3_iff]
    norm_num
  have hw_prob : blockProb prop5CounterexampleMeasure prop5CounterexampleProcess 4 w = 1 / 8 := by
    rw [prop5CounterexampleMeasure, hproc,
      blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 4) prop5CounterexampleTransition
        prop5CounterexampleStationary w, prop5CounterexampleStationary_toReal]
    dsimp [w]; rw [prop5StatReal_cons]; norm_num
  have hsnoc_tail : (Fin.snoc (tailBlock (by omega : 3 ≤ 4) w) (1 : Fin 2) : Fin 4 → Fin 2) =
      Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 1 Fin.elim0))) := by
    ext i; fin_cases i <;> rfl
  have hsnoc_tail_prob :
      blockProb prop5CounterexampleMeasure prop5CounterexampleProcess 4
        (Fin.snoc (tailBlock (by omega : 3 ≤ 4) w) (1 : Fin 2) : Fin 4 → Fin 2) = 1 / 8 := by
    rw [hsnoc_tail, prop5CounterexampleMeasure, hproc,
      blockProb_orderMarkovProcess_eq (by omega : 1 ≤ 4) prop5CounterexampleTransition
        prop5CounterexampleStationary, prop5CounterexampleStationary_toReal, prop5StatReal_cons]
    norm_num
  rw [hsnoc, htail_prob, hw_prob, hsnoc_tail_prob]
  norm_num

/-- `prop5CounterexampleProcess` satisfies `HasPeriodicTransitionStride` with `m = 4` and divisor
`τ = 2` (`q = 2`). -/
theorem hasPeriodicTransitionStride_prop5Counterexample :
    HasPeriodicTransitionStride prop5CounterexampleMeasure prop5CounterexampleProcess 4 2 := by
  refine ⟨by omega, 2, rfl, fun u v y hu hv huv ↦ ?_⟩
  dsimp only [prop5CounterexampleMeasure, prop5CounterexampleProcess]
  rw [condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 4) prop5CounterexampleTransition
      prop5CounterexampleStationary u y hu,
    condTransProb_orderMarkovProcess_eq (by omega : 1 ≤ 4) prop5CounterexampleTransition
      prop5CounterexampleStationary v y hv]
  have hu0 : u 0 = v 0 := huv 0
  simp [prop5CounterexampleTransition, hu0]

private lemma prop5RedStep_iff (a b c d : Fin 2) :
    (∀ i : Fin (2 - 1),
      (Fin.cons c (Fin.cons d Fin.elim0) : Fin 2 → Fin 2) ⟨i.1, by omega⟩ =
        (Fin.cons a (Fin.cons b Fin.elim0) : Fin 2 → Fin 2) ⟨i.1 + 1, by omega⟩) ↔
    b = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide

/-- The reduced `2`nd-order chain `Q_red(z₀, z₁) = δ_{1 - z₀}` of `prop5CounterexampleProcess`
has a unique stationary `2`-block distribution, even though the full `4`-block stationary law is
non-unique. -/
theorem unique_reduced_stationary_prop5Counterexample :
    ∀ π₁ π₂ : PMF (Fin 2 → Fin 2),
      IsStationaryBlockLaw (by omega : 1 ≤ 2) (fun z : Fin 2 → Fin 2 ↦ PMF.pure (1 - z 0)) π₁ →
      IsStationaryBlockLaw (by omega : 1 ≤ 2) (fun z : Fin 2 → Fin 2 ↦ PMF.pure (1 - z 0)) π₂ →
      π₁ = π₂ := by
  have huniq : ∀ π : PMF (Fin 2 → Fin 2),
      IsStationaryBlockLaw (by omega : 1 ≤ 2) (fun z : Fin 2 → Fin 2 ↦ PMF.pure (1 - z 0)) π →
      ∀ z : Fin 2 → Fin 2, (π z).toReal = 1 / 4 := by
    intro π hπ z
    let z00 : Fin 2 → Fin 2 := Fin.cons 0 (Fin.cons 0 Fin.elim0)
    let z01 : Fin 2 → Fin 2 := Fin.cons 0 (Fin.cons 1 Fin.elim0)
    let z10 : Fin 2 → Fin 2 := Fin.cons 1 (Fin.cons 0 Fin.elim0)
    let z11 : Fin 2 → Fin 2 := Fin.cons 1 (Fin.cons 1 Fin.elim0)
    have hstat : ∀ c d : Fin 2,
        (π (Fin.cons c (Fin.cons d Fin.elim0))).toReal =
          ∑ a : Fin 2, ∑ b : Fin 2,
            (π (Fin.cons a (Fin.cons b Fin.elim0))).toReal *
              (if b = c then if d = 1 - a then 1 else 0 else 0) := fun c d ↦ by
      have h := hπ (Fin.cons c (Fin.cons d Fin.elim0))
      rw [iSum_fin_two] at h
      refine h.trans (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
      have hstep := prop5RedStep_iff a b c d
      have hpure := pure_one_sub_toReal a d
      by_cases hbc : b = c
      · rw [ite_eq_left (hstep.2 hbc), ite_eq_left hbc]; exact congrArg _ hpure
      · rw [ite_eq_right (fun h0 ↦ hbc (hstep.1 h0)), ite_eq_right hbc]
    have h00 := hstat 0 0; have h01 := hstat 0 1; have h10 := hstat 1 0; have h11 := hstat 1 1
    rw [Fin.sum_univ_two] at h00 h01 h10 h11
    simp_rw [Fin.sum_univ_two] at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    have hsum : ∑ u : Fin 2 → Fin 2, (π u).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun u _ ↦ π.apply_ne_top u]
      exact (ENNReal.toReal_eq_one_iff _).2 (by simpa using π.tsum_coe)
    rw [iSum_fin_two, Fin.sum_univ_two] at hsum
    simp_rw [Fin.sum_univ_two] at hsum
    change (π z00).toReal + (π z01).toReal + ((π z10).toReal + (π z11).toReal) = 1 at hsum
    have hz : z = Fin.cons (z 0) (Fin.cons (z 1) Fin.elim0) := by ext i; fin_cases i <;> rfl
    rw [hz]
    rcases iFin2_cases (z 0) with h0 | h0 <;> rcases iFin2_cases (z 1) with h1 | h1
    · rw [h0, h1]; change (π z00).toReal = 1 / 4; linarith
    · rw [h0, h1]; change (π z01).toReal = 1 / 4; linarith
    · rw [h0, h1]; change (π z10).toReal = 1 / 4; linarith
    · rw [h0, h1]; change (π z11).toReal = 1 / 4; linarith
  intro π₁ π₂ h1 h2
  ext z
  exact (ENNReal.toReal_eq_toReal_iff' (π₁.apply_ne_top z) (π₂.apply_ne_top z)).1
    ((huniq π₁ h1 z).trans (huniq π₂ h2 z).symm)

/-- Non-unique periodic-stride witness: `prop5CounterexampleProcess` has minimal memory `m = 4`,
divisor `τ = 2 ∣ 4`, and satisfies `HasPeriodicTransitionStride` identically while
`0 < predictabilityGain prop5CounterexampleMeasure prop5CounterexampleProcess 0` even though
`¬ (0 < 4 ∧ 2 ∣ 0 + 1)`. -/
theorem predictabilityGain_prop5Counterexample_zero_pos :
    0 < predictabilityGain prop5CounterexampleMeasure prop5CounterexampleProcess 0 := by
  refine lt_of_le_of_ne (predictabilityGain_nonneg isStationaryProcess_prop5Counterexample 0)
    fun heq ↦ ?_
  have hloc := (predictabilityGain_eq_zero_iff_localNullHyp
    isStationaryProcess_prop5Counterexample 0).1 heq.symm
  let w0 : Fin 1 → Fin 2 := fun _ ↦ 0
  have hspec := hloc w0 0
  have hproc : prop5CounterexampleProcess = orderMarkovProcess (by omega : 1 ≤ 4) := rfl
  have hw0_zero : ∀ i : Fin 1, w0 i = 0 := fun _ ↦ rfl
  have hbp1 : blockProb prop5CounterexampleMeasure prop5CounterexampleProcess 1 w0 = 1 / 2 := by
    rw [prop5CounterexampleMeasure, hproc,
      blockProb_orderMarkovProcess_le (by omega : 1 ≤ 4) prop5CounterexampleTransition
        prop5CounterexampleStationary (by omega : 1 ≤ 4) w0,
      iSum_fin_four, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop5CounterexampleStationary_toReal, prop5StatReal_cons,
      hw0_zero, prop5Prefix1_iff]
    norm_num
  have hsnoc1 : (Fin.snoc (tailBlock (Nat.le_succ 0) w0) (0 : Fin 2) : Fin 1 → Fin 2) = w0 := by
    ext i; fin_cases i; rfl
  have hsnoc2 : (Fin.snoc w0 (0 : Fin 2) : Fin 2 → Fin 2) =
      Fin.cons 0 (Fin.cons 0 Fin.elim0) := by
    ext i; fin_cases i <;> rfl
  have hbp2 : blockProb prop5CounterexampleMeasure prop5CounterexampleProcess 2
      (Fin.snoc w0 (0 : Fin 2) : Fin 2 → Fin 2) = 3 / 8 := by
    rw [hsnoc2, prop5CounterexampleMeasure, hproc,
      blockProb_orderMarkovProcess_le (by omega : 1 ≤ 4) prop5CounterexampleTransition
        prop5CounterexampleStationary (by omega : 2 ≤ 4),
      iSum_fin_four, Fin.sum_univ_two]
    simp_rw [Fin.sum_univ_two, prop5CounterexampleStationary_toReal, prop5StatReal_cons,
      prop5Prefix2_iff]
    norm_num
  rw [blockProb_zero_eq_one, hsnoc1, hbp1, hbp2] at hspec
  norm_num at hspec

end CounterexampleProp5

end Papers.arxiv_2510_11276

end
