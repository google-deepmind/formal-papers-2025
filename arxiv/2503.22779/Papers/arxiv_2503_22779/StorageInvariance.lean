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

public import Papers.arxiv_2503_22779.Model

/-!
# Product Markov Chains and Storage-Invariance Theory for Team Stochastic Games

This module formalizes finite-state product Markov transition matrices together with structural
storage-conservation and exogenous average-reward invariance theorems for team stochastic games
from Section 5 and Appendix C of `main.tex` (`arXiv:2503.22779v3`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22779.prodTransitionMatrix`: product Markov transition matrix of
  independent finite-state Markov chains, preserving stochasticity, stationarity, and
  irreducibility.
* `Papers.arxiv_2503_22779.TeamStochasticGame.stationary_expected_discharge_eq_zero`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgReward_eq_of_storageConservation`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.stationary_reward_eq_exog_of_proj`,
  `Papers.arxiv_2503_22779.TeamStochasticGame.avgReward_invariant_of_exog`: general
  storage-conservation vanishing under any stationary measure and long-run average reward
  invariance across all joint policies under exogenous state decoupling.

## Source correspondence

`main.tex` (`arXiv:2503.22779v3`), Section `\label{sec:exp_results}`,
Subsection `\label{sec:exp_model based}`, and Appendix `\label{sec:app_setting_details}`:
* Storage dynamics $E_{i, t+1} = E_{i, t} - c_{i, t}$ and policy invariance of the long-run
  average exchanged power under zero curtailment (Corollary `\label{coro:eq_eta_NE}`):
  `TeamStochasticGame.stationary_expected_discharge_eq_zero`,
  `TeamStochasticGame.avgReward_eq_of_storageConservation`,
  `TeamStochasticGame.avgReward_invariant_of_exog`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Papers.arxiv_2503_22779

/-! ### Part 1: Markov-Chain Aperiodicity and Product Chains -/

section MarkovHelpers

/-- Any nonnegative square matrix with strictly positive diagonal entries has strictly positive
diagonal entries in every power `P ^ k`. -/
lemma pow_diag_pos_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hdiag : ∀ i, 0 < P i i) (i : S) (k : ℕ) :
    0 < (P ^ k) i i := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_pos' (fun j _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hnn k i j) (hnn j i)) ?_
    exact ⟨i, Finset.mem_univ i, mul_pos ih (hdiag i)⟩

/-- Any nonnegative square matrix with strictly positive diagonal entries is aperiodic. -/
lemma isAperiodic_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) (hdiag : ∀ i, 0 < P i i) : P.IsAperiodic :=
  fun i ↦ ⟨0, fun k _ ↦ pow_diag_pos_of_diag_pos hnn hdiag i k⟩

/-- A matrix whose entries are all strictly positive is irreducible. -/
lemma isIrreducible_of_pos {S : Type*} [Finite S] {P : Matrix S S ℝ}
    (hpos : ∀ i j, 0 < P i j) : P.IsIrreducible := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j ↦ (hpos i j).le)]
  exact fun i j ↦ ⟨1, Nat.zero_lt_one, by simpa using hpos i j⟩

/-- If `P` is irreducible with strictly positive diagonal entries, then for some `K ≥ 1`, every
power `P ^ k` with `K ≤ k` is entrywise strictly positive. -/
lemma exists_pow_pos_of_isIrreducible_of_diag_pos {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hIrr : P.IsIrreducible) (hdiag : ∀ x, 0 < P x x) :
    ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k → ∀ x y : S, 0 < (P ^ k) x y := by
  choose m hm0 hm using (Matrix.isIrreducible_iff_exists_pow_pos hIrr.nonneg).mp hIrr
  set K : ℕ := (Finset.univ.sup fun p : S × S ↦ m p.1 p.2) + 1
  refine ⟨K, Nat.succ_pos _, fun k hk x y ↦ ?_⟩
  have hmxy : m x y ≤ k :=
    (Finset.le_sup (f := fun p : S × S ↦ m p.1 p.2) (Finset.mem_univ (x, y))).trans
      (Nat.le_of_succ_le hk)
  rw [show k = m x y + (k - m x y) by omega]
  exact Matrix.pow_apply_add_pos_of_pos hIrr.nonneg (hm x y)
    (pow_diag_pos_of_diag_pos hIrr.nonneg hdiag y (k - m x y))

/-- If `∀ i j, 0 ≤ P i j` and a sequence of `m` transitions has strictly positive weights, then
`(P ^ m) (f 0) (f m) > 0`. -/
lemma pow_pos_of_pos_chain {S : Type*} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ}
    (hnn : ∀ i j, 0 ≤ P i j) {m : ℕ} (f : ℕ → S)
    (hstep : ∀ t, t < m → 0 < P (f t) (f (t + 1))) :
    0 < (P ^ m) (f 0) (f m) := by
  induction m with
  | zero => simp [pow_zero]
  | succ m ih =>
    have h1 := ih (fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht))
    have h2 : 0 < (P ^ 1) (f m) (f (m + 1)) := by
      simpa using hstep m (Nat.lt_succ_self m)
    simpa [Nat.add_comm] using Matrix.pow_apply_add_pos_of_pos hnn h1 h2

/-- If `C : S → Prop` is closed under positive-weight transitions of nonnegative matrix `P`,
and `C s₀` holds while `¬ C s₁`, then `P` is not irreducible. -/
lemma not_isIrreducible_of_closed_subset {S : Type*} [Finite S]
    {P : Matrix S S ℝ} (hnn : ∀ i j, 0 ≤ P i j) (C : S → Prop)
    (hclosed : ∀ s s', C s → ¬ C s' → P s s' = 0)
    {s₀ s₁ : S} (hs₀ : C s₀) (hs₁ : ¬ C s₁) : ¬ P.IsIrreducible := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  intro hIrr
  have hpow : ∀ k : ℕ, ∀ s' : S, ¬ C s' → (P ^ k) s₀ s' = 0 := by
    intro k
    induction k with
    | zero =>
      intro s' hs'
      rw [pow_zero, Matrix.one_apply]
      have hne : s₀ ≠ s' := fun h ↦ hs' (h ▸ hs₀)
      simp [hne]
    | succ k ih =>
      intro s' hs'
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      by_cases ht : C t
      · rw [hclosed t s' ht hs', mul_zero]
      · rw [ih t ht, zero_mul]
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn] at hIrr
  obtain ⟨m, _, hm⟩ := hIrr s₀ s₁
  rw [hpow m s₁ hs₁] at hm
  exact lt_irrefl 0 hm

/-- Independent product transition matrix over a finite index family `ι`:
`prodTransitionMatrix P x x' = ∏ i, P i (x i) (x' i)`. -/
def prodTransitionMatrix {ι : Type*} [Fintype ι] {S : ι → Type*}
    (P : ∀ i, Matrix (S i) (S i) ℝ) : Matrix (∀ i, S i) (∀ i, S i) ℝ :=
  Matrix.of fun x x' ↦ ∏ i : ι, P i (x i) (x' i)

lemma prodTransitionMatrix_def {ι : Type*} [Fintype ι] {S : ι → Type*}
    (P : ∀ i, Matrix (S i) (S i) ℝ) :
    prodTransitionMatrix P = Matrix.of fun x x' ↦ ∏ i : ι, P i (x i) (x' i) :=
  rfl

@[simp, grind =]
lemma prodTransitionMatrix_apply {ι : Type*} [Fintype ι] {S : ι → Type*}
    (P : ∀ i, Matrix (S i) (S i) ℝ) (x x' : ∀ i, S i) :
    prodTransitionMatrix P x x' = ∏ i : ι, P i (x i) (x' i) :=
  rfl

/-- Product of row-stochastic matrices is row-stochastic. -/
lemma isStochasticMatrix_prodTransitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {P : ∀ i, Matrix (S i) (S i) ℝ}
    (hP : ∀ i, IsStochasticMatrix (P i)) :
    IsStochasticMatrix (prodTransitionMatrix P) := by
  refine ⟨fun x x' ↦ Finset.prod_nonneg fun i _ ↦ (hP i).nonneg (x i) (x' i), fun x ↦ ?_⟩
  simp only [prodTransitionMatrix_apply]
  rw [← Fintype.prod_sum fun i y ↦ P i (x i) y]
  simp [(hP _).row_sum]

/-- Entrywise powers of `prodTransitionMatrix P` factorize as products of component powers. -/
lemma prodTransitionMatrix_pow_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
    (P : ∀ i, Matrix (S i) (S i) ℝ) (k : ℕ) (x x' : ∀ i, S i) :
    (prodTransitionMatrix P ^ k) x x' = ∏ i : ι, (P i ^ k) (x i) (x' i) := by
  induction k generalizing x x' with
  | zero =>
    classical
    simp only [pow_zero, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, forall_true_left]
    simp [funext_iff]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, prodTransitionMatrix_apply, ← Finset.prod_mul_distrib,
      ← Fintype.prod_sum (fun i y ↦ (P i ^ k) (x i) y * P i y (x' i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [pow_succ, Matrix.mul_apply]

/-- Product of stationary measures is stationary for `prodTransitionMatrix P`. -/
lemma isStationaryMeasure_prodTransitionMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : ι → Type*} [∀ i, Fintype (S i)] {P : ∀ i, Matrix (S i) (S i) ℝ}
    {π : ∀ i, S i → ℝ} (hπ : ∀ i, IsStationaryMeasure (P i) (π i)) :
    IsStationaryMeasure (prodTransitionMatrix P) (fun x ↦ ∏ i : ι, π i (x i)) := by
  rw [isStationaryMeasure_iff]
  ext x'
  simp only [Matrix.vecMul, dotProduct, prodTransitionMatrix_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i xi ↦ π i xi * P i xi (x' i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simpa [Matrix.vecMul, dotProduct] using congrFun (hπ i) (x' i)

/-- Product of irreducible nonnegative matrices with positive diagonals is irreducible. -/
lemma isIrreducible_prodTransitionMatrix_of_diag_pos {ι : Type*} [Fintype ι]
    {S : ι → Type*} [∀ i, Finite (S i)] {P : ∀ i, Matrix (S i) (S i) ℝ}
    (hIrr : ∀ i, (P i).IsIrreducible) (hdiag : ∀ i x, 0 < P i x x) :
    (prodTransitionMatrix P).IsIrreducible := by
  classical
  let _ : DecidableEq ι := Classical.decEq ι
  let _ : ∀ i, Fintype (S i) := fun i ↦ Fintype.ofFinite (S i)
  let _ : ∀ i, DecidableEq (S i) := fun i ↦ Classical.decEq (S i)
  have hnn : ∀ x x', 0 ≤ prodTransitionMatrix P x x' :=
    fun x x' ↦ Finset.prod_nonneg fun i _ ↦ (hIrr i).nonneg (x i) (x' i)
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  choose k hk0 hk using fun i ↦ exists_pow_pos_of_isIrreducible_of_diag_pos (hIrr i) (hdiag i)
  set K : ℕ := (Finset.univ.sup k) + 1
  intro x x'
  refine ⟨K, Nat.succ_pos _, ?_⟩
  rw [prodTransitionMatrix_pow_apply]
  refine Finset.prod_pos fun i _ ↦ hk i K
    ((Finset.le_sup (f := k) (Finset.mem_univ i)).trans (Nat.le_succ _)) (x i) (x' i)

end MarkovHelpers

/-! ### Part 2: Storage Conservation and Exogenous Invariance for Team Stochastic Games -/

section StructuralTheorems

variable {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
  {A : ι → Type*} [∀ i, Fintype (A i)]

/-- **Storage conservation vanishing under any stationary measure**: if transitioning from `s`
under `a` to `s'` with positive probability enforces
`storageLevel i s' = storageLevel i s - discharge i s a`, then the stationary expected discharge
vanishes under every stationary measure `π` of `P^μ`. -/
theorem TeamStochasticGame.stationary_expected_discharge_eq_zero
    (G : TeamStochasticGame ι S A)
    (storageLevel : ι → S → ℝ) (discharge : ι → S → (∀ j, A j) → ℝ) (i : ι)
    (hcons : ∀ s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (μ : JointPolicy ι S A) {π : S → ℝ}
    (hπ : IsStationaryMeasure (G.transitionMatrix μ) π) :
    ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a = 0 := by
  have hstep (s : S) (a : ∀ j, A j) :
      ∑ s' : S, G.transition s a s' * storageLevel i s' = storageLevel i s - discharge i s a := by
    calc ∑ s' : S, G.transition s a s' * storageLevel i s'
        = ∑ s' : S, G.transition s a s' * (storageLevel i s - discharge i s a) := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          by_cases h0 : G.transition s a s' = 0
          · simp [h0]
          · rw [hcons s a s' h0]
      _ = (∑ s' : S, G.transition s a s') * (storageLevel i s - discharge i s a) :=
          (Finset.sum_mul _ _ _).symm
      _ = storageLevel i s - discharge i s a := by
          rw [(G.isProbDist_transition s a).sum_eq_one, one_mul]
  have hsum_next :
      ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a *
          ∑ s' : S, G.transition s a s' * storageLevel i s' =
        ∑ s' : S, π s' * storageLevel i s' := by
    calc ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a *
            ∑ s' : S, G.transition s a s' * storageLevel i s'
        = ∑ s : S, ∑ a : ∀ j, A j, ∑ s' : S,
            (π s * (μ.jointProb s a * G.transition s a s')) * storageLevel i s' := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s' _ ↦ by ring
      _ = ∑ s : S, ∑ s' : S, ∑ a : ∀ j, A j,
            (π s * (μ.jointProb s a * G.transition s a s')) * storageLevel i s' :=
          Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ s' : S, ∑ s : S, ∑ a : ∀ j, A j,
            (π s * (μ.jointProb s a * G.transition s a s')) * storageLevel i s' := Finset.sum_comm
      _ = ∑ s' : S, (∑ s : S, π s * G.transitionMatrix μ s s') * storageLevel i s' := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          simp only [TeamStochasticGame.transitionMatrix_apply, Finset.sum_mul, Finset.mul_sum,
            mul_assoc]
      _ = ∑ s' : S, π s' * storageLevel i s' := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          simpa [Matrix.vecMul, dotProduct] using congrArg (· * storageLevel i s') (congrFun hπ s')
  have hsum_diff :
      ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * (storageLevel i s - discharge i s a) =
        (∑ s : S, π s * storageLevel i s) -
          ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_jointProb_eq_one,
      one_mul]
  have heq :
      (∑ s : S, π s * storageLevel i s) -
          ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a =
        ∑ s' : S, π s' * storageLevel i s' := by
    rw [← hsum_diff]
    calc ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * (storageLevel i s - discharge i s a)
        = ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a *
            ∑ s' : S, G.transition s a s' * storageLevel i s' := by
          refine Finset.sum_congr rfl fun s _ ↦ congrArg (π s * ·)
            (Finset.sum_congr rfl fun a _ ↦ congrArg (μ.jointProb s a * ·) (hstep s a).symm)
      _ = ∑ s' : S, π s' * storageLevel i s' := hsum_next
  linarith

/-- Ergodic specialization of `TeamStochasticGame.stationary_expected_discharge_eq_zero`. -/
theorem TeamStochasticGame.stationary_ergodic_expected_discharge_eq_zero
    [DecidableEq S] [Nonempty S]
    (G : TeamStochasticGame ι S A) (hG : G.IsErgodic)
    (storageLevel : ι → S → ℝ) (discharge : ι → S → (∀ j, A j) → ℝ) (i : ι)
    (hcons : ∀ s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (μ : JointPolicy ι S A) :
    ∑ s : S, G.stationary hG μ s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a = 0 :=
  G.stationary_expected_discharge_eq_zero storageLevel discharge i hcons μ
    (G.isStationaryMeasure_stationary hG μ)

/-- Under storage conservation, the stationary expected reward of any stationary measure `π`
equals the stationary expectation of `baseReward`, eliminating all storage discharge terms. -/
theorem TeamStochasticGame.stationary_avgReward_eq_of_storageConservation
    (G : TeamStochasticGame ι S A)
    (storageLevel : ι → S → ℝ) (discharge : ι → S → (∀ j, A j) → ℝ)
    (baseReward : S → (∀ j, A j) → ℝ)
    (hcons : ∀ i s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (hrew : ∀ s a, G.reward s a = baseReward s a + ∑ i : ι, discharge i s a)
    (μ : JointPolicy ι S A) {π : S → ℝ}
    (hπ : IsStationaryMeasure (G.transitionMatrix μ) π) :
    ∑ s : S, π s * G.expectedReward μ s =
      ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * baseReward s a := by
  have hdecomp :
      ∑ s : S, π s * G.expectedReward μ s =
        (∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * baseReward s a) +
          ∑ i : ι, ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a := by
    calc ∑ s : S, π s * G.expectedReward μ s
        = ∑ s : S, π s * ∑ a : ∀ j, A j,
            μ.jointProb s a * (baseReward s a + ∑ i : ι, discharge i s a) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [TeamStochasticGame.expectedReward_apply, hrew]
      _ = (∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * baseReward s a) +
            ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * ∑ i : ι, discharge i s a := by
          simp only [mul_add, Finset.sum_add_distrib]
      _ = (∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * baseReward s a) +
            ∑ i : ι, ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a := by
          congr 1
          calc ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * ∑ i : ι, discharge i s a
              = ∑ s : S, π s * ∑ i : ι, ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a := by
                refine Finset.sum_congr rfl fun s _ ↦ congrArg (π s * ·) ?_
                simp_rw [Finset.mul_sum]
                exact Finset.sum_comm
            _ = ∑ s : S, ∑ i : ι, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a :=
                Finset.sum_congr rfl fun s _ ↦ Finset.mul_sum _ _ _
            _ = ∑ i : ι, ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a :=
                Finset.sum_comm
  rw [hdecomp]
  have hzero : ∀ i ∈ (Finset.univ : Finset ι),
      ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * discharge i s a = 0 :=
    fun i _ ↦ G.stationary_expected_discharge_eq_zero storageLevel discharge i (hcons i) μ hπ
  rw [Finset.sum_eq_zero hzero, add_zero]

/-- **Average-reward reduction under storage conservation**: under ergodicity and storage
conservation, `G.avgReward hG μ` equals the stationary expectation of `baseReward`. -/
theorem TeamStochasticGame.avgReward_eq_of_storageConservation
    [DecidableEq S] [Nonempty S]
    (G : TeamStochasticGame ι S A) (hG : G.IsErgodic)
    (storageLevel : ι → S → ℝ) (discharge : ι → S → (∀ j, A j) → ℝ)
    (baseReward : S → (∀ j, A j) → ℝ)
    (hcons : ∀ i s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (hrew : ∀ s a, G.reward s a = baseReward s a + ∑ i : ι, discharge i s a)
    (μ : JointPolicy ι S A) :
    G.avgReward hG μ =
      ∑ s : S, G.stationary hG μ s * ∑ a : ∀ j, A j, μ.jointProb s a * baseReward s a := by
  change ∑ s : S, G.stationary hG μ s * G.expectedReward μ s = _
  exact G.stationary_avgReward_eq_of_storageConservation storageLevel discharge baseReward
    hcons hrew μ (G.isStationaryMeasure_stationary hG μ)

/-- If a projection `exogProj : S → S_exog` has exogenous marginal transition matrix `P_exog`
independent of joint actions, then the pushforward of any stationary probability measure `π` for
`G.transitionMatrix μ` equals `hExog.stationary`. -/
theorem TeamStochasticGame.stationary_exogProj_eq
    {S_exog : Type*} [Fintype S_exog] [DecidableEq S_exog]
    (G : TeamStochasticGame ι S A) (exogProj : S → S_exog)
    (P_exog : Matrix S_exog S_exog ℝ) (hExog : P_exog.IsUnichain)
    (hexog_trans : ∀ s a x',
      (∑ s' : S, if exogProj s' = x' then G.transition s a s' else 0) = P_exog (exogProj s) x')
    (μ : JointPolicy ι S A) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (G.transitionMatrix μ) π) :
    (fun x' : S_exog ↦ ∑ s : S, if exogProj s = x' then π s else 0) = hExog.stationary := by
  let πExog : S_exog → ℝ := fun x' ↦ ∑ s : S, if exogProj s = x' then π s else 0
  have hExogProb : IsProbDist πExog := by
    refine isProbDist_iff.mpr ⟨fun x' ↦ Finset.sum_nonneg fun s _ ↦ ?_, ?_⟩
    · split_ifs
      · exact hπ_prob.nonneg s
      · exact le_rfl
    · calc ∑ x' : S_exog, πExog x'
          = ∑ s : S, ∑ x' : S_exog, if exogProj s = x' then π s else 0 := Finset.sum_comm
        _ = ∑ s : S, π s := by simp
        _ = 1 := hπ_prob.sum_eq_one
  have hExogStat : IsStationaryMeasure P_exog πExog := by
    rw [isStationaryMeasure_iff]
    ext x'
    simp only [Matrix.vecMul, dotProduct, πExog]
    calc ∑ x : S_exog, (∑ s : S, if exogProj s = x then π s else 0) * P_exog x x'
        = ∑ x : S_exog, ∑ s : S,
            (if exogProj s = x then π s * P_exog (exogProj s) x' else 0) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ by split_ifs with hx <;> simp [hx]
      _ = ∑ s : S, ∑ x : S_exog,
            (if exogProj s = x then π s * P_exog (exogProj s) x' else 0) := Finset.sum_comm
      _ = ∑ s : S, π s * P_exog (exogProj s) x' := by simp
      _ = ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a *
            ∑ s' : S, (if exogProj s' = x' then G.transition s a s' else 0) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          simp only [hexog_trans, ← Finset.sum_mul, μ.sum_jointProb_eq_one, one_mul]
      _ = ∑ s' : S, if exogProj s' = x' then
            ∑ s : S, π s * G.transitionMatrix μ s s' else 0 := by
          calc ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a *
                  ∑ s' : S, (if exogProj s' = x' then G.transition s a s' else 0)
              = ∑ s : S, ∑ a : ∀ j, A j, ∑ s' : S,
                  (if exogProj s' = x' then
                    π s * (μ.jointProb s a * G.transition s a s') else 0) := by
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun s' _ ↦ by split_ifs <;> ring
            _ = ∑ s : S, ∑ s' : S, ∑ a : ∀ j, A j,
                  (if exogProj s' = x' then
                    π s * (μ.jointProb s a * G.transition s a s') else 0) :=
                Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
            _ = ∑ s' : S, ∑ s : S, ∑ a : ∀ j, A j,
                  (if exogProj s' = x' then
                    π s * (μ.jointProb s a * G.transition s a s') else 0) := Finset.sum_comm
            _ = ∑ s' : S, if exogProj s' = x' then
                  ∑ s : S, π s * G.transitionMatrix μ s s' else 0 := by
                refine Finset.sum_congr rfl fun s' _ ↦ ?_
                split_ifs with hs'
                · refine Finset.sum_congr rfl fun s _ ↦ ?_
                  simp only [TeamStochasticGame.transitionMatrix_apply, Finset.mul_sum]
                · simp
      _ = ∑ s' : S, if exogProj s' = x' then π s' else 0 := by
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          split_ifs
          · simpa [Matrix.vecMul, dotProduct] using congrFun hπ_stat s'
          · rfl
  exact hExog.eq_stationary hExogProb hExogStat

/-- Under storage conservation and exogenous transition/base-reward projection onto `S_exog`, the
stationary expected reward of any stationary probability distribution `π` for `G.transitionMatrix μ`
equals `∑ x : S_exog, hExog.stationary x * g x`, independent of `μ` and `π`. -/
theorem TeamStochasticGame.stationary_reward_eq_exog_of_proj
    {S_exog : Type*} [Fintype S_exog] [DecidableEq S_exog]
    (G : TeamStochasticGame ι S A) (exogProj : S → S_exog)
    (P_exog : Matrix S_exog S_exog ℝ) (hExog : P_exog.IsUnichain)
    (hexog_trans : ∀ s a x',
      (∑ s' : S, if exogProj s' = x' then G.transition s a s' else 0) = P_exog (exogProj s) x')
    (storageLevel : ι → S → ℝ) (discharge : ι → S → (∀ j, A j) → ℝ)
    (g : S_exog → ℝ)
    (hcons : ∀ i s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (hrew : ∀ s a, G.reward s a = g (exogProj s) + ∑ i : ι, discharge i s a)
    (μ : JointPolicy ι S A) {π : S → ℝ}
    (hπ_prob : IsProbDist π) (hπ_stat : IsStationaryMeasure (G.transitionMatrix μ) π) :
    ∑ s : S, π s * G.expectedReward μ s = ∑ x : S_exog, hExog.stationary x * g x := by
  rw [G.stationary_avgReward_eq_of_storageConservation storageLevel discharge
    (fun s _ ↦ g (exogProj s)) hcons hrew μ hπ_stat]
  have hExogDist := G.stationary_exogProj_eq exogProj P_exog hExog hexog_trans μ hπ_prob hπ_stat
  calc ∑ s : S, π s * ∑ a : ∀ j, A j, μ.jointProb s a * g (exogProj s)
      = ∑ s : S, π s * g (exogProj s) := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [← Finset.sum_mul, μ.sum_jointProb_eq_one, one_mul]
    _ = ∑ s : S, ∑ x : S_exog, (if exogProj s = x then π s * g x else 0) :=
        Finset.sum_congr rfl fun s _ ↦ by simp
    _ = ∑ x : S_exog, (∑ s : S, if exogProj s = x then π s else 0) * g x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
    _ = ∑ x : S_exog, hExog.stationary x * g x :=
        Finset.sum_congr rfl fun x _ ↦ congrArg (· * g x) (congrFun hExogDist x)

/-- When `S = S_exog × S_stor` decomposes into an exogenous component driven by unichain `P_exog`
and a storage-conserving component, with base reward `g x` depending only on `x : S_exog`, the
long-run average reward `G.avgReward hG μ` equals `∑ x, hExog.stationary x * g x`. -/
theorem TeamStochasticGame.avgReward_eq_exog
    {S_exog S_stor : Type*} [Fintype S_exog] [DecidableEq S_exog] [Fintype S_stor]
    [DecidableEq S_stor] [Nonempty S_exog] [Nonempty S_stor]
    (G : TeamStochasticGame ι (S_exog × S_stor) A) (hG : G.IsErgodic)
    (P_exog : Matrix S_exog S_exog ℝ) (hExog : P_exog.IsUnichain)
    (hexog_trans : ∀ x e a x', ∑ e' : S_stor, G.transition (x, e) a (x', e') = P_exog x x')
    (storageLevel : ι → S_exog × S_stor → ℝ)
    (discharge : ι → S_exog × S_stor → (∀ j, A j) → ℝ) (g : S_exog → ℝ)
    (hcons : ∀ i s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (hrew : ∀ x e a, G.reward (x, e) a = g x + ∑ i : ι, discharge i (x, e) a)
    (μ : JointPolicy ι (S_exog × S_stor) A) :
    G.avgReward hG μ = ∑ x : S_exog, hExog.stationary x * g x := by
  have hproj : ∀ (s : S_exog × S_stor) a x',
      (∑ s' : S_exog × S_stor, if s'.1 = x' then G.transition s a s' else 0) = P_exog s.1 x' := by
    rintro ⟨x, e⟩ a x'
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y : S_exog,
        (∑ e' : S_stor, if y = x' then G.transition (x, e) a (y, e') else 0) =
          if y = x' then ∑ e' : S_stor, G.transition (x, e) a (y, e') else 0 := by
      intro y; split_ifs <;> simp
    simp_rw [h1]
    simp [Finset.sum_ite_eq', hexog_trans x e a x']
  change ∑ s : S_exog × S_stor, G.stationary hG μ s * G.expectedReward μ s = _
  exact G.stationary_reward_eq_exog_of_proj Prod.fst P_exog hExog hproj storageLevel discharge g
    hcons (fun ⟨x, e⟩ a ↦ hrew x e a) μ (G.isProbDist_stationary hG μ)
    (G.isStationaryMeasure_stationary hG μ)

/-- **Storage policy invariance theorem**: in any ergodic TSG on `S_exog × S_stor` whose
exogenous marginal transitions via unichain `P_exog` and whose reward equals `g x + ∑ i, c_i`
under storage conservation, `G.avgReward hG μ` is identical across all joint policies `μ`. -/
theorem TeamStochasticGame.avgReward_invariant_of_exog
    {S_exog S_stor : Type*} [Fintype S_exog] [DecidableEq S_exog] [Fintype S_stor]
    [DecidableEq S_stor] [Nonempty S_exog] [Nonempty S_stor]
    (G : TeamStochasticGame ι (S_exog × S_stor) A) (hG : G.IsErgodic)
    (P_exog : Matrix S_exog S_exog ℝ) (hExog : P_exog.IsUnichain)
    (hexog_trans : ∀ x e a x', ∑ e' : S_stor, G.transition (x, e) a (x', e') = P_exog x x')
    (storageLevel : ι → S_exog × S_stor → ℝ)
    (discharge : ι → S_exog × S_stor → (∀ j, A j) → ℝ) (g : S_exog → ℝ)
    (hcons : ∀ i s a s', G.transition s a s' ≠ 0 →
      storageLevel i s' = storageLevel i s - discharge i s a)
    (hrew : ∀ x e a, G.reward (x, e) a = g x + ∑ i : ι, discharge i (x, e) a)
    (μ₁ μ₂ : JointPolicy ι (S_exog × S_stor) A) :
    G.avgReward hG μ₁ = G.avgReward hG μ₂ := by
  rw [G.avgReward_eq_exog hG P_exog hExog hexog_trans storageLevel discharge g hcons hrew μ₁,
    G.avgReward_eq_exog hG P_exog hExog hexog_trans storageLevel discharge g hcons hrew μ₂]

end StructuralTheorems

end Papers.arxiv_2503_22779
