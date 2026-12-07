module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Joschka Boedecker, "Solving
   Inverse Problem for Multi-armed Bandits via Convex Optimization", arXiv:2501.18945 (v3),
   https://arxiv.org/abs/2501.18945. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Mathlib.LinearAlgebra.Matrix.Diagonal

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Inverse Multi-Armed Bandit Behavior Models and Recursion Elimination

Formalization of Sections 1 and 2.1 of Hao Zhu and Joschka Boedecker, *"Solving Inverse Problem
for Multi-armed Bandits via Convex Optimization"* (`arXiv:2501.18945v3`).

## Main declarations

- `oneHotAction`, `IsOneHotAction`: standard basis action indicator vectors `y(t) ∈ {e₁, ..., eₘ}`.
- `actionProb`, `stepLogLik`, `imabObjective`: softmax action selection probabilities, single-step
  log-likelihood, and negative log-likelihood objective `J`, together with the log-sum-exp identity
  `imabObjective_eq_sum_logSumExp_sub` and non-negativity `imabObjective_nonneg`.
- `IsParamFeasible`, `imabMatA`, `imabMatB`, `valueRec`, `valueTrajectory`: forgetting Q-learning
  parameter domain `0 ≤ αᵢ ≤ 1`, `0 ≤ βᵢ` and recursive value-function dynamics
  `x(t) = A x(t - 1) + B u(t)` with `x(0) = 0`.
- `rowDecay`, `kernelMatrix`, `paddedRewardMatrix`, `matrixTrajectory`, `matrixObjective`:
  unrolled exponential-decay matrix `F` and zero-padded reversed reward matrices `Ũ(t)`.
- `valueTrajectory_apply`, `valueTrajectory_eq_matrixTrajectory`,
  `imabObjective_trajectory_eq_matrix`: closed-form unrolling `x(t) = diag(F Ũ(t))` and
  exact equivalence between the recursive IMAB problem and its recursion-eliminated form.
- `multiSubrewardTrajectory`, `multiSubrewardMatrixTrajectory`,
  `multiSubrewardTrajectory_eq_matrix`: multi-subreward extension with linear combination weights.

## Source correspondence

- `oneHotAction` / `IsOneHotAction`: `main.tex`, `\eqref{eq:y_t}`.
- `actionProb`: `main.tex`, `\eqref{eq:pi}`.
- `stepLogLik`, `imabObjective`: `main.tex`,
  `\eqref{eq:prob_init_obj}` and `\S\ref{sec:cvx_analysis}`.
- `valueRec`, `valueTrajectory`, `kernelMatrix`, `paddedRewardMatrix`:
  `main.tex`, `\eqref{eq:v_update}`, `\eqref{prob:inv_bandit}`,
  `\eqref{eq:F}`, `\eqref{eq:tilde_U_t}`, and `\eqref{prob:inv_bandit_eliminate_recursion}`.
- `multiSubrewardTrajectory`: `main.tex`,
  `\eqref{prob:fq_learning_ext}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_18945

open scoped Matrix

/-! ### Action encoding, softmax probabilities, and log-likelihood objective -/

/-- One-hot encoding `eₐ ∈ ℝᵐ` of a chosen arm `a : Fin m`. -/
noncomputable def oneHotAction (m : ℕ) (a : Fin m) : Fin m → ℝ :=
  Pi.single a 1

lemma oneHotAction_def (m : ℕ) (a : Fin m) :
    oneHotAction m a = Pi.single a 1 := by
  unfold oneHotAction; rfl

@[simp]
lemma oneHotAction_apply_self (m : ℕ) (a : Fin m) :
    oneHotAction m a a = 1 := by
  simp [oneHotAction]

@[simp]
lemma oneHotAction_apply_of_ne {m : ℕ} {a i : Fin m} (h : i ≠ a) :
    oneHotAction m a i = 0 := by
  simp [oneHotAction, h]

@[simp]
lemma oneHotAction_dotProduct {m : ℕ} (a : Fin m) (v : Fin m → ℝ) :
    oneHotAction m a ⬝ᵥ v = v a := by
  classical
  simp [dotProduct, oneHotAction, Pi.single_apply]

@[simp]
lemma dotProduct_oneHotAction {m : ℕ} (v : Fin m → ℝ) (a : Fin m) :
    v ⬝ᵥ oneHotAction m a = v a := by
  rw [dotProduct_comm, oneHotAction_dotProduct]

/-- Predicate asserting that `y ∈ ℝᵐ` is one of the standard basis vectors `e₁, ..., eₘ`. -/
def IsOneHotAction {m : ℕ} (y : Fin m → ℝ) : Prop :=
  ∃ a : Fin m, y = oneHotAction m a

lemma isOneHotAction_def {m : ℕ} (y : Fin m → ℝ) :
    IsOneHotAction y = ∃ a : Fin m, y = oneHotAction m a := by
  unfold IsOneHotAction; rfl

lemma isOneHotAction_iff {m : ℕ} {y : Fin m → ℝ} :
    IsOneHotAction y ↔ ∃ a : Fin m, y = oneHotAction m a :=
  Iff.rfl

@[simp]
theorem isOneHotAction_oneHotAction (m : ℕ) (a : Fin m) :
    IsOneHotAction (oneHotAction m a) :=
  ⟨a, rfl⟩

/-- Softmax action selection probability `exp(xᵢ) / ∑ⱼ exp(xⱼ)` given value vector `x ∈ ℝᵐ`. -/
noncomputable def actionProb {m : ℕ} (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  Finset.univ.softmax x i

lemma actionProb_def {m : ℕ} (x : Fin m → ℝ) :
    actionProb x = Finset.univ.softmax x := by
  unfold actionProb; rfl

@[simp]
lemma actionProb_apply {m : ℕ} (x : Fin m → ℝ) (i : Fin m) :
    actionProb x i = Real.exp (x i) / ∑ j : Fin m, Real.exp (x j) :=
  Finset.softmax_apply Finset.univ x i

/-- Positivity of every softmax action probability when the action set is nonempty. -/
theorem actionProb_pos {m : ℕ} [NeZero m] (x : Fin m → ℝ) (i : Fin m) :
    0 < actionProb x i :=
  Finset.softmax_pos Finset.univ_nonempty x i

/-- Softmax action probabilities sum to `1` over all `m` arms when `m ≥ 1`. -/
theorem sum_actionProb_eq_one {m : ℕ} [NeZero m] (x : Fin m → ℝ) :
    ∑ i : Fin m, actionProb x i = 1 :=
  Finset.sum_softmax Finset.univ_nonempty x

/-- Single-step log-likelihood `log (yᵀ softmax(x))` of observing action indicator `y` under
value vector `x`. -/
noncomputable def stepLogLik {m : ℕ} (x y : Fin m → ℝ) : ℝ :=
  Real.log (y ⬝ᵥ actionProb x)

lemma stepLogLik_def {m : ℕ} (x y : Fin m → ℝ) :
    stepLogLik x y = Real.log (y ⬝ᵥ actionProb x) := by
  unfold stepLogLik; rfl

/-- When `y = eₐ` is a standard basis vector, `stepLogLik x y` simplifies to
`xₐ - log ∑ᵢ exp(xᵢ)`. -/
theorem stepLogLik_oneHotAction {m : ℕ} (x : Fin m → ℝ) (a : Fin m) :
    stepLogLik x (oneHotAction m a) = x a - Finset.univ.logSumExp x := by
  let _ : Nonempty (Fin m) := ⟨a⟩
  rw [stepLogLik_def, oneHotAction_dotProduct, actionProb_def]
  exact Finset.log_softmax Finset.univ_nonempty x a

/-- Single-step log-likelihood of a one-hot action is non-positive. -/
theorem stepLogLik_oneHotAction_nonpos {m : ℕ} (x : Fin m → ℝ) (a : Fin m) :
    stepLogLik x (oneHotAction m a) ≤ 0 := by
  rw [stepLogLik_oneHotAction]
  linarith [Finset.le_logSumExp x (Finset.mem_univ a)]

/-- Negative log-likelihood objective `J = -∑ₜ ℓ(x(t), y(t))` over a horizon of length `n`. -/
noncomputable def imabObjective {m n : ℕ} (y x : Fin n → Fin m → ℝ) : ℝ :=
  -∑ t : Fin n, stepLogLik (x t) (y t)

lemma imabObjective_def {m n : ℕ} (y x : Fin n → Fin m → ℝ) :
    imabObjective y x = -∑ t : Fin n, stepLogLik (x t) (y t) := by
  unfold imabObjective; rfl

/-- Log-sum-exp reformulation `J = ∑ₜ (log ∑ᵢ exp(xᵢ(t)) - y(t)ᵀ x(t))` when every `y(t)` is a
standard basis vector. -/
theorem imabObjective_eq_sum_logSumExp_sub {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (x : Fin n → Fin m → ℝ) :
    imabObjective y x = ∑ t : Fin n, (Finset.univ.logSumExp (x t) - y t ⬝ᵥ x t) := by
  rw [imabObjective_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rcases hy t with ⟨a, ha⟩
  rw [ha, stepLogLik_oneHotAction, oneHotAction_dotProduct]
  ring

/-- Non-negativity `0 ≤ J` of the negative log-likelihood objective on any trajectory when every
`y(t)` is a standard basis vector. -/
theorem imabObjective_nonneg {m n : ℕ} {y : Fin n → Fin m → ℝ}
    (hy : ∀ t : Fin n, IsOneHotAction (y t)) (x : Fin n → Fin m → ℝ) :
    0 ≤ imabObjective y x := by
  rw [imabObjective_def, neg_nonneg]
  refine Finset.sum_nonpos fun t _ ↦ ?_
  rcases hy t with ⟨a, ha⟩
  rw [ha]
  exact stepLogLik_oneHotAction_nonpos (x t) a

/-! ### Recursive value-function dynamics and parameter domain -/

/-- Parameter feasibility `0 ≤ αᵢ ≤ 1` and `0 ≤ βᵢ` for all `i : Fin m`. -/
def IsParamFeasible {m : ℕ} (α β : Fin m → ℝ) : Prop :=
  (∀ i : Fin m, 0 ≤ α i ∧ α i ≤ 1) ∧ (∀ i : Fin m, 0 ≤ β i)

lemma isParamFeasible_def {m : ℕ} (α β : Fin m → ℝ) :
    IsParamFeasible α β = ((∀ i : Fin m, 0 ≤ α i ∧ α i ≤ 1) ∧ (∀ i : Fin m, 0 ≤ β i)) := by
  unfold IsParamFeasible; rfl

lemma isParamFeasible_iff {m : ℕ} {α β : Fin m → ℝ} :
    IsParamFeasible α β ↔ (∀ i : Fin m, 0 ≤ α i ∧ α i ≤ 1) ∧ (∀ i : Fin m, 0 ≤ β i) :=
  Iff.rfl

/-- Shared scalar parameters `(α, β)` across all arms belong to `IsParamFeasible` whenever
`0 ≤ α ≤ 1` and `0 ≤ β`. -/
theorem sharedParam_isParamFeasible (m : ℕ) {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) :
    IsParamFeasible (fun _ : Fin m ↦ α) (fun _ : Fin m ↦ β) :=
  ⟨fun _ ↦ ⟨hα0, hα1⟩, fun _ ↦ hβ⟩

/-- State transition matrix `A = I - diag(α₁, ..., αₘ)`. -/
def imabMatA {m : ℕ} (α : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  1 - Matrix.diagonal α

lemma imabMatA_def {m : ℕ} (α : Fin m → ℝ) :
    imabMatA α = 1 - Matrix.diagonal α := by
  unfold imabMatA; rfl

@[simp]
lemma imabMatA_apply_self {m : ℕ} (α : Fin m → ℝ) (i : Fin m) :
    imabMatA α i i = 1 - α i := by
  simp [imabMatA]

@[simp]
lemma imabMatA_apply_of_ne {m : ℕ} (α : Fin m → ℝ) {i j : Fin m} (h : i ≠ j) :
    imabMatA α i j = 0 := by
  simp [imabMatA, h]

/-- Input gain matrix `B = diag(α₁ β₁, ..., αₘ βₘ)`. -/
def imabMatB {m : ℕ} (α β : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.diagonal (fun i ↦ α i * β i)

lemma imabMatB_def {m : ℕ} (α β : Fin m → ℝ) :
    imabMatB α β = Matrix.diagonal (fun i ↦ α i * β i) := by
  unfold imabMatB; rfl

@[simp]
lemma imabMatB_apply_self {m : ℕ} (α β : Fin m → ℝ) (i : Fin m) :
    imabMatB α β i i = α i * β i := by
  simp [imabMatB]

@[simp]
lemma imabMatB_apply_of_ne {m : ℕ} (α β : Fin m → ℝ) {i j : Fin m} (h : i ≠ j) :
    imabMatB α β i j = 0 := by
  simp [imabMatB, h]

/-- Recursive state sequence `x(0) = 0`, `x(t + 1) = A x(t) + B u(t + 1)` indexed by `k : ℕ`. -/
def valueRec {m n : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (u : Fin n → Fin m → ℝ) :
    ℕ → Fin m → ℝ
  | 0 => 0
  | k + 1 =>
    if h : k < n then
      A *ᵥ valueRec A B u k + B *ᵥ u ⟨k, h⟩
    else
      valueRec A B u k

@[simp]
lemma valueRec_zero {m n : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (u : Fin n → Fin m → ℝ) :
    valueRec A B u 0 = 0 := by
  unfold valueRec; rfl

lemma valueRec_succ_of_lt {m n : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (u : Fin n → Fin m → ℝ)
    {k : ℕ} (hk : k < n) :
    valueRec A B u (k + 1) = A *ᵥ valueRec A B u k + B *ᵥ u ⟨k, hk⟩ := by
  simp [valueRec, hk]

/-- General diagonal value trajectory `x(t)` for `A = diag(a₁, ..., aₘ)` and
`B = diag(b₁, ..., bₘ)` in Problem `(4)`. -/
def generalTrajectory {m n : ℕ} (a b : Fin m → ℝ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    Fin m → ℝ :=
  valueRec (Matrix.diagonal a) (Matrix.diagonal b) u (t.1 + 1)

lemma generalTrajectory_def {m n : ℕ} (a b : Fin m → ℝ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    generalTrajectory a b u t = valueRec (Matrix.diagonal a) (Matrix.diagonal b) u (t.1 + 1) := by
  unfold generalTrajectory; rfl

/-- Value function trajectory `x(t)` for `t : Fin n` under diagonal parameters `(α, β)` and
reward signal sequence `u`. -/
def valueTrajectory {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    Fin m → ℝ :=
  valueRec (imabMatA α) (imabMatB α β) u (t.1 + 1)

lemma valueTrajectory_def {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ) (t : Fin n) :
    valueTrajectory α β u t = valueRec (imabMatA α) (imabMatB α β) u (t.1 + 1) := by
  unfold valueTrajectory; rfl

/-- Problem `(5)` (`valueTrajectory`) is the specialization of general diagonal Problem `(4)`
(`generalTrajectory`) with `aᵢ = 1 - αᵢ` and `bᵢ = αᵢ βᵢ`. -/
theorem valueTrajectory_eq_generalTrajectory {m n : ℕ} (α β : Fin m → ℝ)
    (u : Fin n → Fin m → ℝ) :
    valueTrajectory α β u = generalTrajectory (fun i ↦ 1 - α i) (fun i ↦ α i * β i) u := by
  have hA : imabMatA α = Matrix.diagonal (fun i ↦ 1 - α i) := by
    ext i j
    by_cases hij : i = j <;> simp [imabMatA, hij]
  ext t i
  rw [valueTrajectory_def, generalTrajectory_def, hA, imabMatB_def]

lemma valueTrajectory_zero {m n : ℕ} [NeZero n] (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ) :
    valueTrajectory α β u ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ =
      imabMatB α β *ᵥ u ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := by
  rw [valueTrajectory_def, valueRec_succ_of_lt _ _ _ (Nat.pos_of_ne_zero (NeZero.ne n)),
    valueRec_zero, Matrix.mulVec_zero, zero_add]

lemma valueTrajectory_succ {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    {k : ℕ} (hk : k + 1 < n) :
    valueTrajectory α β u ⟨k + 1, hk⟩ =
      imabMatA α *ᵥ valueTrajectory α β u ⟨k, Nat.lt_of_succ_lt hk⟩ +
        imabMatB α β *ᵥ u ⟨k + 1, hk⟩ := by
  simp [valueTrajectory, valueRec, hk]

private lemma mulVec_imabMatA_apply {m : ℕ} (α v : Fin m → ℝ) (i : Fin m) :
    (imabMatA α *ᵥ v) i = (1 - α i) * v i := by
  simp only [imabMatA, Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  ring

private lemma mulVec_imabMatB_apply {m : ℕ} (α β v : Fin m → ℝ) (i : Fin m) :
    (imabMatB α β *ᵥ v) i = α i * β i * v i := by
  simp [imabMatB, Matrix.mulVec_diagonal]

private lemma valueRec_apply_eq_sum {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    (k : ℕ) (hk : k ≤ n) (i : Fin m) :
    valueRec (imabMatA α) (imabMatB α β) u k i =
      ∑ s ∈ Finset.range k, (1 - α i) ^ (k - 1 - s) * (α i * β i) *
        (if hs : s < n then u ⟨s, hs⟩ i else 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkn : k < n := Nat.lt_of_succ_le hk
    rw [valueRec_succ_of_lt _ _ _ hkn, Pi.add_apply, mulVec_imabMatA_apply, mulVec_imabMatB_apply,
      ih (Nat.le_of_lt hkn), Finset.sum_range_succ, Finset.mul_sum]
    simp only [hkn, ↓reduceDIte, Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    have hsk : s < k := Finset.mem_range.mp hs
    have hexp : k - 1 - s + 1 = k - s := by omega
    rw [← mul_assoc, ← mul_assoc, ← pow_succ', hexp]

/-- Closed-form unrolling of the recursive value function:
`xᵢ(t) = ∑_{s ≤ t} (1 - αᵢ)^{t - s} αᵢ βᵢ uᵢ(s)`. -/
theorem valueTrajectory_apply {m n : ℕ} (α β : Fin m → ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) (i : Fin m) :
    valueTrajectory α β u t i =
      ∑ s ∈ Finset.Iic t, (1 - α i) ^ (t.1 - s.1) * (α i * β i) * u s i := by
  rw [valueTrajectory_def, valueRec_apply_eq_sum α β u (t.1 + 1) (Nat.succ_le_of_lt t.2) i]
  refine Finset.sum_nbij' (fun s ↦ if hs : s < n then ⟨s, hs⟩ else t) (fun s : Fin n ↦ s.1)
    ?_ ?_ ?_ ?_ ?_
  · intro s hs
    have hst : s < t.1 + 1 := Finset.mem_range.mp hs
    have hsn : s < n := by omega
    simp only [hsn, ↓reduceDIte, Finset.mem_Iic, Fin.le_def]
    omega
  · intro s hs
    rw [Finset.mem_range]
    have hst : s.1 ≤ t.1 := Fin.le_def.mp (Finset.mem_Iic.mp hs)
    omega
  · intro s hs
    have hst := Finset.mem_range.mp hs
    have hsn : s < n := by omega
    simp [hsn]
  · intro s _
    simp
  · intro s hs
    have hst := Finset.mem_range.mp hs
    have hsn : s < n := by omega
    simp [hsn]

/-! ### Unrolled exponential-decay matrix `F` and padded reward history `Ũ(t)` -/

/-- Single-arm exponential-decay kernel row `j ↦ (1 - α)ʲ α β` for `j : Fin n`. -/
def rowDecay {n : ℕ} (α β : ℝ) (j : Fin n) : ℝ :=
  (1 - α) ^ j.1 * (α * β)

lemma rowDecay_def {n : ℕ} (α β : ℝ) :
    rowDecay (n := n) α β = fun j : Fin n ↦ (1 - α) ^ j.1 * (α * β) := by
  unfold rowDecay; rfl

@[simp]
lemma rowDecay_apply {n : ℕ} (α β : ℝ) (j : Fin n) :
    rowDecay α β j = (1 - α) ^ j.1 * (α * β) := by
  unfold rowDecay; rfl

/-- Exponential-decay kernel matrix `F ∈ ℝ^{m × n}` with entries `F_{i,j} = (1 - αᵢ)ʲ αᵢ βᵢ`. -/
def kernelMatrix {m n : ℕ} (α β : Fin m → ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  fun i j ↦ rowDecay (α i) (β i) j

lemma kernelMatrix_def {m n : ℕ} (α β : Fin m → ℝ) :
    kernelMatrix (n := n) α β = fun i j ↦ rowDecay (α i) (β i) j := by
  unfold kernelMatrix; rfl

@[simp]
lemma kernelMatrix_apply {m n : ℕ} (α β : Fin m → ℝ) (i : Fin m) (j : Fin n) :
    kernelMatrix α β i j = (1 - α i) ^ j.1 * (α i * β i) := by
  unfold kernelMatrix rowDecay; rfl

/-- Zero-padded reversed reward matrix `Ũ(t) ∈ ℝ^{n × m}` whose `j`-th row (`j ≤ t`) is `u(t - j)ᵀ`
and `0` for `j > t`. -/
def paddedRewardMatrix {m n : ℕ} (u : Fin n → Fin m → ℝ) (t : Fin n) :
    Matrix (Fin n) (Fin m) ℝ :=
  fun j i ↦ if j.1 ≤ t.1 then u ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩ i else 0

lemma paddedRewardMatrix_def {m n : ℕ} (u : Fin n → Fin m → ℝ) (t : Fin n) :
    paddedRewardMatrix u t =
      fun j i ↦ if j.1 ≤ t.1 then u ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩ i else 0 := by
  unfold paddedRewardMatrix; rfl

@[simp]
lemma paddedRewardMatrix_apply_of_le {m n : ℕ} (u : Fin n → Fin m → ℝ) (t j : Fin n)
    (h : j.1 ≤ t.1) (i : Fin m) :
    paddedRewardMatrix u t j i = u ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩ i := by
  simp [paddedRewardMatrix, h]

@[simp]
lemma paddedRewardMatrix_apply_of_gt {m n : ℕ} (u : Fin n → Fin m → ℝ) (t j : Fin n)
    (h : t.1 < j.1) (i : Fin m) :
    paddedRewardMatrix u t j i = 0 := by
  simp [paddedRewardMatrix, not_le.mpr h]

/-- Matrix-parameterized value trajectory `x(t) = diag(G Ũ(t))` for `G ∈ ℝ^{m × n}`. -/
def matrixTrajectory {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) : Fin m → ℝ :=
  Matrix.diag (G * paddedRewardMatrix u t)

lemma matrixTrajectory_def {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) :
    matrixTrajectory G u t = Matrix.diag (G * paddedRewardMatrix u t) := by
  unfold matrixTrajectory; rfl

@[simp]
lemma matrixTrajectory_apply {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → Fin m → ℝ)
    (t : Fin n) (i : Fin m) :
    matrixTrajectory G u t i = ∑ j : Fin n, G i j * paddedRewardMatrix u t j i := by
  simp [matrixTrajectory, Matrix.diag, Matrix.mul_apply]

/-- Matrix-parameterized negative log-likelihood objective `J(diag(G Ũ(·)))`. -/
noncomputable def matrixObjective {m n : ℕ} (y u : Fin n → Fin m → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  imabObjective y (matrixTrajectory G u)

lemma matrixObjective_def {m n : ℕ} (y u : Fin n → Fin m → ℝ)
    (G : Matrix (Fin m) (Fin n) ℝ) :
    matrixObjective y u G = imabObjective y (matrixTrajectory G u) := by
  unfold matrixObjective; rfl

/-- Recursion elimination identity: `x(t) = diag(F Ũ(t))` for `F = kernelMatrix α β`. -/
theorem valueTrajectory_eq_matrixTrajectory {m n : ℕ} (α β : Fin m → ℝ)
    (u : Fin n → Fin m → ℝ) :
    valueTrajectory α β u = matrixTrajectory (kernelMatrix α β) u := by
  ext t i
  have hsub : Finset.filter (fun j : Fin n ↦ j.1 ≤ t.1) Finset.univ ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [valueTrajectory_apply, matrixTrajectory_apply, ← Finset.sum_subset hsub]
  · refine Finset.sum_nbij' (fun s : Fin n ↦ ⟨t.1 - s.1, Nat.sub_lt_of_lt t.2⟩)
      (fun j : Fin n ↦ ⟨t.1 - j.1, Nat.sub_lt_of_lt t.2⟩) ?_ ?_ ?_ ?_ ?_
    · intro s _
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, Nat.sub_le t.1 s.1⟩
    · intro j _
      rw [Finset.mem_Iic, Fin.le_def]
      exact Nat.sub_le t.1 j.1
    · intro s hs
      ext
      exact Nat.sub_sub_self (Fin.le_def.mp (Finset.mem_Iic.mp hs))
    · intro j hj
      ext
      exact Nat.sub_sub_self (Finset.mem_filter.mp hj).2
    · intro s hs
      have hst : s.1 ≤ t.1 := Fin.le_def.mp (Finset.mem_Iic.mp hs)
      have hle : t.1 - s.1 ≤ t.1 := Nat.sub_le t.1 s.1
      rw [kernelMatrix_apply, paddedRewardMatrix_apply_of_le _ _ _ hle]
      have hfin : (⟨t.1 - (t.1 - s.1), Nat.sub_lt_of_lt t.2⟩ : Fin n) = s := by
        ext; exact Nat.sub_sub_self hst
      rw [hfin]
  · intro j _ hj
    rw [Finset.mem_filter, not_and] at hj
    have hgt : t.1 < j.1 := not_le.mp (hj (Finset.mem_univ j))
    rw [paddedRewardMatrix_apply_of_gt _ _ _ hgt, mul_zero]

/-- Exact objective equivalence between the recursive IMAB problem and its recursion-eliminated
form. -/
theorem imabObjective_trajectory_eq_matrix {m n : ℕ} (y u : Fin n → Fin m → ℝ)
    (α β : Fin m → ℝ) :
    imabObjective y (valueTrajectory α β u) = matrixObjective y u (kernelMatrix α β) := by
  rw [matrixObjective_def, valueTrajectory_eq_matrixTrajectory]

/-! ### Multi-subreward extension -/

/-- Weighted multi-subreward value trajectory `x(t) = ∑ᵣ wᵣ z⁽ʳ⁾(t)` across `k` subreward
channels. -/
def multiSubrewardTrajectory {m n k : ℕ} (w : Fin k → ℝ) (α β : Fin k → Fin m → ℝ)
    (u : Fin k → Fin n → Fin m → ℝ) (t : Fin n) : Fin m → ℝ :=
  fun i ↦ ∑ r : Fin k, w r * valueTrajectory (α r) (β r) (u r) t i

lemma multiSubrewardTrajectory_def {m n k : ℕ} (w : Fin k → ℝ) (α β : Fin k → Fin m → ℝ)
    (u : Fin k → Fin n → Fin m → ℝ) (t : Fin n) :
    multiSubrewardTrajectory w α β u t =
      fun i ↦ ∑ r : Fin k, w r * valueTrajectory (α r) (β r) (u r) t i := by
  unfold multiSubrewardTrajectory; rfl

/-- Matrix-parameterized multi-subreward trajectory `x(t) = ∑ᵣ wᵣ diag(G⁽ʳ⁾ Ũ⁽ʳ⁾(t))`. -/
def multiSubrewardMatrixTrajectory {m n k : ℕ} (w : Fin k → ℝ)
    (G : Fin k → Matrix (Fin m) (Fin n) ℝ) (u : Fin k → Fin n → Fin m → ℝ) (t : Fin n) :
    Fin m → ℝ :=
  fun i ↦ ∑ r : Fin k, w r * matrixTrajectory (G r) (u r) t i

lemma multiSubrewardMatrixTrajectory_def {m n k : ℕ} (w : Fin k → ℝ)
    (G : Fin k → Matrix (Fin m) (Fin n) ℝ) (u : Fin k → Fin n → Fin m → ℝ) (t : Fin n) :
    multiSubrewardMatrixTrajectory w G u t =
      fun i ↦ ∑ r : Fin k, w r * matrixTrajectory (G r) (u r) t i := by
  unfold multiSubrewardMatrixTrajectory; rfl

/-- Recursion elimination for the multi-subreward IMAB formulation. -/
theorem multiSubrewardTrajectory_eq_matrix {m n k : ℕ} (w : Fin k → ℝ)
    (α β : Fin k → Fin m → ℝ) (u : Fin k → Fin n → Fin m → ℝ) :
    multiSubrewardTrajectory w α β u =
      multiSubrewardMatrixTrajectory w (fun r ↦ kernelMatrix (α r) (β r)) u := by
  ext t i
  simp [multiSubrewardTrajectory, multiSubrewardMatrixTrajectory,
    valueTrajectory_eq_matrixTrajectory]

end Papers.arxiv_2501_18945
