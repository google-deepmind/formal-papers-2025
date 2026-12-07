module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kehan Long, Jorge Cortés, Nikolay Atanasov,
   "Certifying Stability of Reinforcement Learning Policies using Generalized Lyapunov
   Functions", arXiv:2505.10947 (v4), https://arxiv.org/abs/2505.10947. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Papers.arxiv_2505_10947.Defs

import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences

/-!
# Generalized Lyapunov Asymptotic Stability, Exponential Decay, and Classical Construction

Stability guarantees and structural reductions for generalized multi-step Lyapunov functions in
discrete-time nonlinear control systems (`arXiv:2505.10947v4`), proved under standard Lean axioms:

- Return-step decrease and multiplicative decay helpers (`exists_step_lt_of_generalizedDecrease`,
  `exists_step_le_mul_of_generalizedDecay`).
- Local asymptotic stability of the origin from a generalized $M$-step Lyapunov function on an
  open forward-invariant domain, closed-loop Lipschitz policy corollary, and global asymptotic
  stability under radial unboundedness
  (`isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction`,
  `isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction`,
  `isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded`).
- Classical one-step Lyapunov asymptotic stability corollaries
  (`isDiscreteLocallyAsymptoticallyStable_of_isLyapunovFunction`,
  `isDiscreteGloballyAsymptoticallyStable_of_isLyapunovFunction_radiallyUnbounded`).
- Local and global discrete-time exponential stability under polynomial norm bounds and linear
  generalized multi-step decay (`isDiscreteExponentiallyStableIn_of_generalizedLinearDecay`,
  `isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay`,
  `isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay`).
- Reduction to $k$-inductive decrease for single-step indicator weights
  (`generalizedResidual_kInductive`, `isGeneralizedLyapunovFunction_kInductive_iff`).
- Explicit construction of a classical one-step Lyapunov function from a constant-weight
  generalized Lyapunov function via tail-sum weights (`constructedLyapunov`,
  `isLyapunovFunction_constructedLyapunov`, `isLyapunovFunction_constructedLyapunov_normalized`).
- Practical positive-definite candidate architecture and $M$-scaled softmax step weights
  (`practicalLyapunovCandidate`, `softmaxScaledWeights`).

## Main declarations

- `exists_step_lt_of_generalizedDecrease`
- `exists_step_le_mul_of_generalizedDecay`
- `isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction`
- `isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction`
- `isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded`
- `isDiscreteLocallyAsymptoticallyStable_of_isLyapunovFunction`
- `isDiscreteExponentiallyStableIn_of_generalizedLinearDecay`
- `isDiscreteExponentiallyStableIn_closedLoop_of_generalizedLinearDecay`
- `isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay`
- `isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay`
- `generalizedResidual_kInductive`
- `constructedLyapunov`
- `isLyapunovFunction_constructedLyapunov`
- `isLyapunovFunction_constructedLyapunov_normalized`
- `practicalLyapunovCandidate`
- `softmaxScaledWeights`

## Source correspondence

Compiled source `main.tex` (`arXiv:2505.10947v4`):
- Theorem 2.2: `isDiscreteLocallyAsymptoticallyStable_of_isLyapunovFunction`,
  `isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isLyapunovFunction`,
  `isDiscreteGloballyAsymptoticallyStable_of_isLyapunovFunction_radiallyUnbounded`.
- Theorem 4.2 and Appendix A:
  `isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction`,
  `isDiscreteLocallyAsymptoticallyStableIn_of_isGeneralizedLyapunovFunction`,
  `isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction`,
  `isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded`.
- Remark A.1 (sharp linear-decay repair):
  `isDiscreteExponentiallyStableIn_of_generalizedLinearDecay`,
  `isDiscreteExponentiallyStable_univ_of_generalizedLinearDecay`,
  `isDiscreteExponentiallyStableIn_closedLoop_of_generalizedLinearDecay`,
  `isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay`,
  `isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay`.
- Remark 4.3 ($k$-inductive verification, `main.tex:380-387`):
  `generalizedResidual_kInductive`, `isGeneralizedLyapunovFunction_kInductive_iff`.
- Appendix B (Assumption B.1, Eqs. (31), (33), (36), (38)):
  `isGeneralizedLyapunovFunction_normalizedWeights`, `constructedLyapunov`,
  `constructedLyapunov_ge_self`, `tendsto_constructedLyapunov_cocompact`,
  `constructedLyapunov_diff_eq`, `isLyapunovFunction_constructedLyapunov`,
  `isLyapunovFunction_constructedLyapunov_normalized`.
- Eq. (16) (`main.tex:494-505`): `practicalLyapunovCandidate`,
  `softmaxScaledWeights`.

## Formalization Notes

See `README.md#formalization-notes` for details:
- In Appendix A, a generalized Lyapunov function without
  radial unboundedness guarantees *local* asymptotic stability (via compact-annulus level
  separation and return-time compactness) rather than global attractivity on arbitrary open
  domains, and `V(x_{k_{j+1}}) < V(x_{k_j})` does not imply `‖x_{k_{j+1}}‖ ≤ ‖x_{k_j}‖` for
  non-radial `V`. Both local asymptotic stability on general open `X` and global asymptotic
  stability on `Set.univ` under radial unboundedness are proved here.
- In Remark A.1, exponential stability requires linear
  generalized decay `-c * V(x)` (`c > 0`) rather than an arbitrary sublinear class-$\mathcal{K}$
  rate. Under the standing closed-loop assumptions (`LocallyLipschitzOn` `f` and
  `LipschitzOnWith` `π`), local linear growth near `0` holds automatically, giving local
  exponential stability without an extra growth hypothesis; global exponential stability on
  `Set.univ` additionally assumes a global linear growth bound on `g`.
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology

/-! ### Multi-step minimum-return decrease helpers -/

section ReturnStepHelpers

/-- If a non-negative weighted average of $M$ future nonnegative values of $V$ with weight sum at
least $M$ is strictly less than $V(x)$, then at least one step $i \in \{0, \dots, M-1\}$ achieves
strict decrease $V(g^{i+1}(x)) < V(x)$. -/
theorem exists_step_lt_of_generalizedDecrease {E : Type*} {g : E → E} {M : ℕ}
    {σ : E → Fin M → ℝ} {V : E → ℝ} {x : E}
    (hM : 0 < M)
    (hσ_nn : ∀ i : Fin M, 0 ≤ σ x i)
    (hσ_sum : (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hV_nn : ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] x))
    (hdec : (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) < V x) :
    ∃ i : Fin M, V (g^[i.1 + 1] x) < V x := by
  by_contra! hge
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum_nn : 0 ≤ ∑ i : Fin M, σ x i * V (g^[i.1 + 1] x) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ_nn i) (hV_nn i)
  have hVx_pos : 0 < V x := lt_of_le_of_lt (div_nonneg hsum_nn hM_pos.le) hdec
  have hlow : (M : ℝ) * V x ≤ ∑ i : Fin M, σ x i * V (g^[i.1 + 1] x) := calc
    (M : ℝ) * V x ≤ (∑ i : Fin M, σ x i) * V x :=
      mul_le_mul_of_nonneg_right hσ_sum hVx_pos.le
    _ = ∑ i : Fin M, σ x i * V x := Finset.sum_mul _ _ _
    _ ≤ ∑ i : Fin M, σ x i * V (g^[i.1 + 1] x) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hge i) (hσ_nn i)
  have hle : V x ≤ (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) :=
    (le_div_iff₀ hM_pos).mpr (by linarith)
  exact not_lt_of_ge hle hdec

/-- If a non-negative weighted average of $M$ future nonnegative values of $V$ with weight sum at
least $M$ is at most $\theta V(x)$, then at least one step $i \in \{0, \dots, M-1\}$ satisfies
$V(g^{i+1}(x)) \le \theta V(x)$. -/
theorem exists_step_le_mul_of_generalizedDecay {E : Type*} {g : E → E} {M : ℕ}
    {σ : E → Fin M → ℝ} {V : E → ℝ} {θ : ℝ} {x : E}
    (hM : 0 < M)
    (hσ_nn : ∀ i : Fin M, 0 ≤ σ x i)
    (hσ_sum : (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hV_nn : ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] x))
    (hdec : (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) ≤ θ * V x) :
    ∃ i : Fin M, V (g^[i.1 + 1] x) ≤ θ * V x := by
  by_contra! hgt
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsum_nn : 0 ≤ ∑ i : Fin M, σ x i * V (g^[i.1 + 1] x) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hσ_nn i) (hV_nn i)
  have hθV_nn : 0 ≤ θ * V x := le_trans (div_nonneg hsum_nn hM_pos.le) hdec
  have hex_pos : ∃ i₀ ∈ (Finset.univ : Finset (Fin M)), 0 < σ x i₀ := by
    by_contra! hall_le
    have h0 : ∑ i : Fin M, σ x i ≤ 0 := Finset.sum_nonpos fun i hi ↦ hall_le i hi
    linarith
  obtain ⟨i₀, hi₀_mem, hi₀_pos⟩ := hex_pos
  have hstrict : (∑ i : Fin M, σ x i) * (θ * V x) <
      ∑ i : Fin M, σ x i * V (g^[i.1 + 1] x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_lt_sum
      (fun i _ ↦ mul_le_mul_of_nonneg_left (hgt i).le (hσ_nn i))
      ⟨i₀, hi₀_mem, mul_lt_mul_of_pos_left (hgt i₀) hi₀_pos⟩
  have hM_lt : (M : ℝ) * (θ * V x) < ∑ i : Fin M, σ x i * V (g^[i.1 + 1] x) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hσ_sum hθV_nn) hstrict
  have hlt_div : θ * V x < (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) :=
    (lt_div_iff₀ hM_pos).mpr (by linarith)
  exact not_le_of_gt hlt_div hdec

private noncomputable def minStepVal {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x : E) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (fun i : Fin M ↦ V (g^[i.1 + 1] x))

private noncomputable def minStepIdx {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x : E) : Fin M :=
  (Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    (fun i : Fin M ↦ V (g^[i.1 + 1] x))).choose

private lemma minStepIdx_spec {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x : E) :
    V (g^[(minStepIdx g hM V x).1 + 1] x) = minStepVal g hM V x :=
  (Finset.exists_mem_eq_inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩
    (fun i : Fin M ↦ V (g^[i.1 + 1] x))).choose_spec.2.symm

private lemma minStepVal_le {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x : E) (i : Fin M) :
    minStepVal g hM V x ≤ V (g^[i.1 + 1] x) :=
  Finset.inf'_le _ (Finset.mem_univ i)

private noncomputable def returnTime {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) : ℕ → ℕ
  | 0 => 0
  | j + 1 =>
      let k := returnTime g hM V x₀ j
      k + ((minStepIdx g hM V (g^[k] x₀)).1 + 1)

private lemma returnTime_succ_gt {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) (j : ℕ) :
    returnTime g hM V x₀ j < returnTime g hM V x₀ (j + 1) := by
  simp only [returnTime]
  omega

private lemma returnTime_succ_le {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) (j : ℕ) :
    returnTime g hM V x₀ (j + 1) ≤ returnTime g hM V x₀ j + M := by
  simp only [returnTime]
  have hi : (minStepIdx g hM V (g^[returnTime g hM V x₀ j] x₀)).1 < M :=
    (minStepIdx g hM V (g^[returnTime g hM V x₀ j] x₀)).2
  omega

private lemma le_returnTime {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) (j : ℕ) :
    j ≤ returnTime g hM V x₀ j := by
  induction j with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    have hlt := returnTime_succ_gt g hM V x₀ j
    omega

private lemma returnTime_le_mul {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) (j : ℕ) :
    returnTime g hM V x₀ j ≤ M * j := by
  induction j with
  | zero => simp [returnTime]
  | succ j ih =>
    calc
      returnTime g hM V x₀ (j + 1) ≤ returnTime g hM V x₀ j + M :=
        returnTime_succ_le g hM V x₀ j
      _ ≤ M * j + M := Nat.add_le_add_right ih M
      _ = M * (j + 1) := by ring

private lemma strictMono_returnTime {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) :
    StrictMono (returnTime g hM V x₀) :=
  strictMono_nat_of_lt_succ (returnTime_succ_gt g hM V x₀)

private lemma exists_returnTime_interval {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) (t : ℕ) :
    ∃ j : ℕ, returnTime g hM V x₀ j ≤ t ∧ t < returnTime g hM V x₀ (j + 1) := by
  induction t with
  | zero =>
    refine ⟨0, ?_, returnTime_succ_gt g hM V x₀ 0⟩
    simp [returnTime]
  | succ t ih =>
    obtain ⟨j, hle, hlt⟩ := ih
    by_cases hnext : t + 1 < returnTime g hM V x₀ (j + 1)
    · exact ⟨j, Nat.le_succ_of_le hle, hnext⟩
    · have heq : t + 1 = returnTime g hM V x₀ (j + 1) := by omega
      exact ⟨j + 1, heq.symm.le, heq ▸ returnTime_succ_gt g hM V x₀ (j + 1)⟩

private lemma eval_iterate_returnTime_succ {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    (V : E → ℝ) (x₀ : E) (j : ℕ) :
    V (g^[returnTime g hM V x₀ (j + 1)] x₀) =
      minStepVal g hM V (g^[returnTime g hM V x₀ j] x₀) := by
  simp only [returnTime]
  rw [Nat.add_comm (returnTime g hM V x₀ j), Function.iterate_add_apply,
    minStepIdx_spec g hM V (g^[returnTime g hM V x₀ j] x₀)]

end ReturnStepHelpers

/-! ### Asymptotic stability via generalized and classical Lyapunov functions -/

section AsymptoticStability

private lemma IsGeneralizedLyapunovFunction.pos_M {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hV : IsGeneralizedLyapunovFunction g X M σ V) : 0 < M :=
  (isGeneralizedLyapunovFunction_iff.mp hV).1

private lemma continuousOn_iterate_of_mapsTo {E : Type*} [TopologicalSpace E]
    {g : E → E} {X : Set E} (hg : ContinuousOn g X) (hmaps : Set.MapsTo g X X) (m : ℕ) :
    ContinuousOn (g^[m]) X := by
  induction m with
  | zero => exact continuousOn_id
  | succ m ih =>
    rw [Function.iterate_succ']
    exact hg.comp ih (hmaps.iterate m)

private lemma continuousAt_iterate_zero {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} (hX_open : IsOpen X) (h0X : (0 : E) ∈ X)
    (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X) (m : ℕ) :
    ContinuousAt (g^[m]) 0 :=
  (continuousOn_iterate_of_mapsTo hg_cont hmaps m).continuousAt (hX_open.mem_nhds h0X)

private lemma continuousOn_finset_inf' {E ι : Type*} [TopologicalSpace E]
    {X : Set E} (s : Finset ι) (hs : s.Nonempty) {F : ι → E → ℝ}
    (hF : ∀ i ∈ s, ContinuousOn (F i) X) :
    ContinuousOn (fun x ↦ s.inf' hs (fun i ↦ F i x)) X := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    simpa using hF i (Finset.mem_singleton_self i)
  | cons i t hit hne ih =>
    have hFi : ContinuousOn (F i) X := hF i (Finset.mem_cons_self i t)
    have hFt : ContinuousOn (fun x ↦ t.inf' hne (fun j ↦ F j x)) X :=
      ih (fun j hj ↦ hF j (Finset.mem_cons_of_mem hj))
    have heq : (fun x ↦ (Finset.cons i t hit).inf' (Finset.cons_nonempty hit) (fun j ↦ F j x)) =
        fun x ↦ min (F i x) (t.inf' hne (fun j ↦ F j x)) := by
      ext x
      exact Finset.inf'_cons hne _
    rw [heq]
    exact hFi.inf hFt

private lemma minStepVal_lt_of_ne_zero {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hmaps : Set.MapsTo g X X)
    (hV : IsGeneralizedLyapunovFunction g X M σ V)
    {y : E} (hy : y ∈ X) (hy0 : y ≠ 0) :
    minStepVal g hV.pos_M V y < V y := by
  have hV_nn : ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] y) :=
    fun i ↦ hV.nonneg (hmaps.iterate (i.1 + 1) hy)
  obtain ⟨hM, _, _, _, hσ_nn, hσ_sum, hdec⟩ := isGeneralizedLyapunovFunction_iff.mp hV
  obtain ⟨i, hi⟩ := exists_step_lt_of_generalizedDecrease hM (hσ_nn y hy) (hσ_sum y hy)
    hV_nn (hdec y hy hy0)
  exact lt_of_le_of_lt (minStepVal_le g hM V y i) hi

private lemma minStepVal_le_self {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hg0 : g 0 = 0) (hmaps : Set.MapsTo g X X)
    (hV : IsGeneralizedLyapunovFunction g X M σ V)
    {y : E} (hy : y ∈ X) :
    minStepVal g hV.pos_M V y ≤ V y := by
  by_cases hy0 : y = 0
  · subst hy0
    have hV0 : V 0 = 0 := (isGeneralizedLyapunovFunction_iff.mp hV).2.2.1
    let i₀ : Fin M := ⟨0, hV.pos_M⟩
    calc
      minStepVal g hV.pos_M V 0 ≤ V (g^[i₀.1 + 1] 0) :=
        minStepVal_le g hV.pos_M V 0 i₀
      _ = V 0 := by rw [iterate_zero_of_map_zero hg0]
      _ = 0 := hV0
      _ ≤ V 0 := hV0.ge
  · exact (minStepVal_lt_of_ne_zero hmaps hV hy hy0).le

private lemma tendsto_iterate_zero_of_compact_return {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X)
    (hg0 : g 0 = 0) (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X)
    (hV : IsGeneralizedLyapunovFunction g X M σ V)
    {x₀ : E} {K : Set E} (hK : IsCompact K) (hKX : K ⊆ X)
    (hret : ∀ j : ℕ, g^[returnTime g hV.pos_M V x₀ j] x₀ ∈ K) :
    Tendsto (fun t : ℕ ↦ g^[t] x₀) atTop (𝓝 0) := by
  have hM : 0 < M := hV.pos_M
  have hV_cont : ContinuousOn V X := (isGeneralizedLyapunovFunction_iff.mp hV).2.1
  let u : ℕ → ℝ := fun j ↦ V (g^[returnTime g hM V x₀ j] x₀)
  have hk_memX : ∀ j : ℕ, g^[returnTime g hM V x₀ j] x₀ ∈ X := fun j ↦ hKX (hret j)
  have hu_step : ∀ j : ℕ, u (j + 1) = minStepVal g hM V (g^[returnTime g hM V x₀ j] x₀) :=
    eval_iterate_returnTime_succ g hM V x₀
  have hu_anti : Antitone u := antitone_nat_of_succ_le fun j ↦ by
    rw [hu_step j]
    exact minStepVal_le_self hg0 hmaps hV (hk_memX j)
  have hu_bdd : BddBelow (Set.range u) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact hV.nonneg (hk_memX j)
  have hu_conv : Tendsto u atTop (𝓝 (⨅ j, u j)) := tendsto_atTop_ciInf hu_anti hu_bdd
  let L : ℝ := ⨅ j, u j
  have hmin_cont : ContinuousOn (minStepVal g hM V) X := by
    refine continuousOn_finset_inf' Finset.univ ⟨⟨0, hM⟩, Finset.mem_univ _⟩ ?_
    intro i _
    exact hV_cont.comp (continuousOn_iterate_of_mapsTo hg_cont hmaps (i.1 + 1))
      (hmaps.iterate (i.1 + 1))
  have hk_zero : Tendsto (fun j : ℕ ↦ g^[returnTime g hM V x₀ j] x₀) atTop (𝓝 0) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨η, hη_pos, hfar⟩ := hnot
    choose idx hidx_ge hidx_dist using fun n : ℕ ↦ hfar n
    have hmemK : ∀ n : ℕ, g^[returnTime g hM V x₀ (idx n)] x₀ ∈ K := fun n ↦ hret (idx n)
    obtain ⟨xstar, hxstar_K, φ, hφ_mono, hsub_conv⟩ := hK.tendsto_subseq hmemK
    have hxstar_X : xstar ∈ X := hKX hxstar_K
    have hnorm_conv :
        Tendsto (fun r : ℕ ↦ dist (g^[returnTime g hM V x₀ (idx (φ r))] x₀) 0) atTop
          (𝓝 (dist xstar 0)) :=
      hsub_conv.dist tendsto_const_nhds
    have hdist_ge : η ≤ dist xstar 0 :=
      ge_of_tendsto hnorm_conv (Filter.Eventually.of_forall fun r ↦ hidx_dist (φ r))
    have hxstar_ne : xstar ≠ 0 := by
      intro h0
      subst h0
      simp only [dist_self] at hdist_ge
      linarith
    have hidxφ_atTop : Tendsto (fun r : ℕ ↦ idx (φ r)) atTop atTop :=
      tendsto_atTop_mono (fun r ↦ hidx_ge (φ r)) hφ_mono.tendsto_atTop
    have hu_sub1 : Tendsto (fun r : ℕ ↦ u (idx (φ r))) atTop (𝓝 L) :=
      hu_conv.comp hidxφ_atTop
    have hu_sub1' : Tendsto (fun r : ℕ ↦ u (idx (φ r))) atTop (𝓝 (V xstar)) := by
      have hwithin :
          Tendsto (fun r : ℕ ↦ g^[returnTime g hM V x₀ (idx (φ r))] x₀) atTop (𝓝[X] xstar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_conv
          (Filter.Eventually.of_forall fun r ↦ hk_memX (idx (φ r)))
      exact (hV_cont xstar hxstar_X).tendsto.comp hwithin
    have hVxstar : V xstar = L := tendsto_nhds_unique hu_sub1' hu_sub1
    have hu_sub2 : Tendsto (fun r : ℕ ↦ u (idx (φ r) + 1)) atTop (𝓝 L) :=
      hu_conv.comp ((tendsto_add_atTop_nat 1).comp hidxφ_atTop)
    have hu_sub2' : Tendsto (fun r : ℕ ↦ u (idx (φ r) + 1)) atTop
        (𝓝 (minStepVal g hM V xstar)) := by
      have hwithin :
          Tendsto (fun r : ℕ ↦ g^[returnTime g hM V x₀ (idx (φ r))] x₀) atTop (𝓝[X] xstar) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsub_conv
          (Filter.Eventually.of_forall fun r ↦ hk_memX (idx (φ r)))
      have hcomp := (hmin_cont xstar hxstar_X).tendsto.comp hwithin
      simpa only [Function.comp_def, ← hu_step] using hcomp
    have hmin_xstar : minStepVal g hM V xstar = L := tendsto_nhds_unique hu_sub2' hu_sub2
    have hlt := minStepVal_lt_of_ne_zero hmaps hV hxstar_X hxstar_ne
    linarith
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hstep_δ : ∀ r : Fin M, ∃ δ > 0, ∀ y : E, ‖y‖ < δ → ‖g^[r.1] y‖ < ε := by
    intro r
    have hcont_r := continuousAt_iterate_zero hX_open h0X hmaps hg_cont r.1
    rw [Metric.continuousAt_iff] at hcont_r
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_r ε hε
    refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
    have hd := hδ (by simpa [dist_zero_right] using hy)
    simpa [iterate_zero_of_map_zero hg0 r.1, dist_zero_right] using hd
  choose δf hδf_pos hδf_bound using hstep_δ
  let δ := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ δf
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff _).mpr fun r _ ↦ hδf_pos r
  rw [Metric.tendsto_atTop] at hk_zero
  obtain ⟨J, hJ⟩ := hk_zero δ hδ_pos
  refine ⟨returnTime g hM V x₀ J, fun t ht ↦ ?_⟩
  obtain ⟨j, hkj_le, ht_lt⟩ := exists_returnTime_interval g hM V x₀ t
  have hj_ge : J ≤ j := by
    by_contra hlt
    have hle1 : j + 1 ≤ J := by omega
    have hle_k : returnTime g hM V x₀ (j + 1) ≤ returnTime g hM V x₀ J :=
      (strictMono_returnTime g hM V x₀).monotone hle1
    omega
  have hk_norm : ‖g^[returnTime g hM V x₀ j] x₀‖ < δ := by
    simpa [dist_zero_right] using hJ j hj_ge
  have hdiff_lt : t - returnTime g hM V x₀ j < M := by
    have hstep_le := returnTime_succ_le g hM V x₀ j
    omega
  let r : Fin M := ⟨t - returnTime g hM V x₀ j, hdiff_lt⟩
  have h_r : ‖g^[returnTime g hM V x₀ j] x₀‖ < δf r :=
    lt_of_lt_of_le hk_norm (Finset.inf'_le _ (Finset.mem_univ r))
  have ht_eq : g^[t] x₀ = g^[r.1] (g^[returnTime g hM V x₀ j] x₀) := by
    have hsum : r.1 + returnTime g hM V x₀ j = t := Nat.sub_add_cancel hkj_le
    rw [← Function.iterate_add_apply, hsum]
  rw [dist_zero_right, ht_eq]
  exact hδf_bound r _ h_r

/-- A generalized $M$-step Lyapunov function on an open forward-invariant domain $X$ containing
the equilibrium $0$ certifies discrete-time local asymptotic stability of $0$. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X) (hg0 : g 0 = 0)
    (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X)
    (hV : IsGeneralizedLyapunovFunction g X M σ V) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0 := by
  have hM : 0 < M := hV.pos_M
  have hV_full := isGeneralizedLyapunovFunction_iff.mp hV
  have hV_cont : ContinuousOn V X := hV_full.2.1
  have hV0 : V 0 = 0 := hV_full.2.2.1
  have hV_pos : ∀ x ∈ X, x ≠ 0 → 0 < V x := hV_full.2.2.2.1
  obtain ⟨rX, hrX_pos, hrX_sub⟩ := Metric.isOpen_iff.mp hX_open 0 h0X
  have hstab : ∀ ε > 0, ∃ δ > 0, ∀ x : E, ‖x - 0‖ < δ → ∀ t : ℕ, ‖g^[t] x - 0‖ < ε := by
    intro ε hε
    let ε₀ : ℝ := min ε (rX / 2)
    have hε₀_pos : 0 < ε₀ := lt_min hε (half_pos hrX_pos)
    have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
    have hcb_sub : Metric.closedBall (0 : E) ε₀ ⊆ X := by
      intro y hy
      apply hrX_sub
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hy
      exact lt_of_le_of_lt hy (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrX_pos))
    have hstep_r : ∀ i ∈ Finset.range (M + 1),
        ∃ ri > 0, ∀ y : E, ‖y‖ < ri → ‖g^[i] y‖ < ε₀ := by
      intro i _
      have hci := continuousAt_iterate_zero hX_open h0X hmaps hg_cont i
      rw [Metric.continuousAt_iff] at hci
      obtain ⟨ri, hri_pos, hri⟩ := hci ε₀ hε₀_pos
      refine ⟨ri, hri_pos, fun y hy ↦ ?_⟩
      have hd := hri (by simpa [dist_zero_right] using hy)
      simpa [iterate_zero_of_map_zero hg0 i, dist_zero_right] using hd
    choose rf hrf_pos hrf_bound using hstep_r
    have hrng_ne : (Finset.range (M + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos M)⟩
    let r_min := (Finset.range (M + 1)).inf' hrng_ne (fun i ↦
      if hi : i ∈ Finset.range (M + 1) then rf i hi else 1)
    have hr_min_pos : 0 < r_min := by
      rw [Finset.lt_inf'_iff]
      intro i hi
      simp [hi, hrf_pos i hi]
    let r : ℝ := min (ε₀ / 2) r_min
    have hr_pos : 0 < r := lt_min (half_pos hε₀_pos) hr_min_pos
    have hr_lt_ε₀ : r < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀_pos)
    have hr_step : ∀ y : E, ‖y‖ < r → ∀ i ≤ M, ‖g^[i] y‖ < ε₀ := by
      intro y hy i hi
      have hi_mem : i ∈ Finset.range (M + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
      have hy_rf : ‖y‖ < rf i hi_mem := by
        have hle1 : r ≤ r_min := min_le_right _ _
        have hle2 : r_min ≤ if h : i ∈ Finset.range (M + 1) then rf i h else 1 :=
          Finset.inf'_le _ hi_mem
        simp only [hi_mem, ↓reduceDIte] at hle2
        exact lt_of_lt_of_le hy (le_trans hle1 hle2)
      exact hrf_bound i hi_mem y hy_rf
    let A : Set E := Metric.closedBall (0 : E) ε₀ ∩ {y : E | r ≤ ‖y‖}
    have hA_compact : IsCompact A :=
      (isCompact_closedBall (0 : E) ε₀).inter_right (isClosed_le continuous_const continuous_norm)
    have hA_subX : A ⊆ X := fun y hy ↦ hcb_sub hy.1
    have hc_exists : ∃ c > 0, ∀ y : E, ‖y‖ ≤ ε₀ → V y < c → ‖y‖ < r := by
      by_cases hAne : A.Nonempty
      · obtain ⟨ymin, hymin_A, hymin_min⟩ :=
          hA_compact.exists_isMinOn hAne (hV_cont.mono hA_subX)
        have hymin_ne : ymin ≠ 0 := by
          intro h0
          subst h0
          have hrle : r ≤ ‖(0 : E)‖ := hymin_A.2
          simp only [norm_zero] at hrle
          linarith
        refine ⟨V ymin, hV_pos ymin (hA_subX hymin_A) hymin_ne, fun y hy_le hy_lt ↦ ?_⟩
        by_contra hge
        have hyA : y ∈ A :=
          ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hy_le, not_lt.mp hge⟩
        exact not_le_of_gt hy_lt (hymin_min hyA)
      · refine ⟨1, zero_lt_one, fun y hy_le _ ↦ ?_⟩
        by_contra hge
        exact hAne ⟨y, by simpa [Metric.mem_closedBall, dist_zero_right] using hy_le,
          not_lt.mp hge⟩
    obtain ⟨c, hc_pos, hc_sep⟩ := hc_exists
    have hV_cont0 : ContinuousAt V 0 := hV_cont.continuousAt (hX_open.mem_nhds h0X)
    rw [Metric.continuousAt_iff] at hV_cont0
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hV_cont0 c hc_pos
    let δ : ℝ := min r δ₁
    have hδ_pos : 0 < δ := lt_min hr_pos hδ₁_pos
    refine ⟨δ, hδ_pos, fun x₀ hx₀ t ↦ ?_⟩
    simp only [sub_zero] at hx₀ ⊢
    have hx₀_r : ‖x₀‖ < r := lt_of_lt_of_le hx₀ (min_le_left _ _)
    have hx₀_V : V x₀ < c := by
      have hd := hδ₁ (by simpa [dist_zero_right] using lt_of_lt_of_le hx₀ (min_le_right _ _))
      rw [hV0, Real.dist_0_eq_abs] at hd
      exact lt_of_le_of_lt (le_abs_self _) hd
    have hk_inv : ∀ j : ℕ,
        ‖g^[returnTime g hM V x₀ j] x₀‖ < r ∧ V (g^[returnTime g hM V x₀ j] x₀) < c := by
      intro j
      induction j with
      | zero => exact ⟨hx₀_r, hx₀_V⟩
      | succ j ih =>
        obtain ⟨hnorm_j, hVj⟩ := ih
        have hy_X : g^[returnTime g hM V x₀ j] x₀ ∈ X :=
          hcb_sub (by
            rw [Metric.mem_closedBall, dist_zero_right]
            exact le_of_lt (lt_trans hnorm_j hr_lt_ε₀))
        let m := (minStepIdx g hM V (g^[returnTime g hM V x₀ j] x₀)).1 + 1
        have hm_le : m ≤ M :=
          Nat.succ_le_of_lt (minStepIdx g hM V (g^[returnTime g hM V x₀ j] x₀)).2
        have hnext_eq :
            g^[returnTime g hM V x₀ (j + 1)] x₀ = g^[m] (g^[returnTime g hM V x₀ j] x₀) := by
          simp only [returnTime]
          rw [Nat.add_comm (returnTime g hM V x₀ j), Function.iterate_add_apply]
        have hnorm_next : ‖g^[returnTime g hM V x₀ (j + 1)] x₀‖ < ε₀ := by
          rw [hnext_eq]
          exact hr_step (g^[returnTime g hM V x₀ j] x₀) hnorm_j m hm_le
        have hV_next : V (g^[returnTime g hM V x₀ (j + 1)] x₀) < c := by
          rw [eval_iterate_returnTime_succ g hM V x₀ j]
          exact lt_of_le_of_lt (minStepVal_le_self hg0 hmaps hV hy_X) hVj
        exact ⟨hc_sep _ hnorm_next.le hV_next, hV_next⟩
    obtain ⟨j, hkj_le, ht_lt⟩ := exists_returnTime_interval g hM V x₀ t
    have hdiff_le : t - returnTime g hM V x₀ j ≤ M := by
      have hstep_le := returnTime_succ_le g hM V x₀ j
      omega
    have ht_eq : g^[t] x₀ = g^[t - returnTime g hM V x₀ j] (g^[returnTime g hM V x₀ j] x₀) := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkj_le]
    rw [ht_eq]
    exact lt_of_lt_of_le (hr_step _ (hk_inv j).1 _ hdiff_le) hε₀_le_ε
  rw [Dynamics.isDiscreteLocallyAsymptoticallyStable_iff_norm]
  refine ⟨hstab, ?_⟩
  let ε₀ : ℝ := rX / 2
  have hε₀_pos : 0 < ε₀ := half_pos hrX_pos
  have hcb_sub : Metric.closedBall (0 : E) ε₀ ⊆ X := by
    intro y hy
    apply hrX_sub
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hy
    exact lt_of_le_of_lt hy (half_lt_self hrX_pos)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := hstab ε₀ hε₀_pos
  refine ⟨δ₀, hδ₀_pos, fun x₀ hx₀ ↦ ?_⟩
  have hx₀_cb : ∀ t : ℕ, g^[t] x₀ ∈ Metric.closedBall (0 : E) ε₀ := by
    intro t
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_lt (by simpa [sub_zero] using hδ₀_bound x₀ hx₀ t)
  have hconv := tendsto_iterate_zero_of_compact_return hX_open h0X hg0 hmaps hg_cont hV
    (isCompact_closedBall (0 : E) ε₀) hcb_sub (fun j ↦ hx₀_cb _)
  simpa [sub_zero] using hconv.norm

/-- Relative version of generalized Lyapunov local asymptotic stability on $X$. -/
theorem isDiscreteLocallyAsymptoticallyStableIn_of_isGeneralizedLyapunovFunction
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X) (hg0 : g 0 = 0)
    (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X)
    (hV : IsGeneralizedLyapunovFunction g X M σ V) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStableIn g X 0 :=
  (isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction
    hX_open h0X hg0 hmaps hg_cont hV).isDiscreteLocallyAsymptoticallyStableIn X

/-- Closed-loop generalized Lyapunov asymptotic stability theorem for locally Lipschitz plant
dynamics $f : E \to U \to E$ and a Lipschitz control policy $\pi : E \to U$. -/
theorem isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction
    {E U : Type*} [NormedAddCommGroup E] [ProperSpace E] [PseudoMetricSpace U] [Zero U]
    {f : E → U → E} {π : E → U} {X : Set E} {U_set : Set U}
    {K : NNReal} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X)
    (hf_lip : LocallyLipschitzOn (X ×ˢ U_set) (Function.uncurry f))
    (hf_maps : Set.MapsTo (Function.uncurry f) (X ×ˢ U_set) X)
    (hπ_lip : LipschitzOnWith K π X)
    (hπ_maps : Set.MapsTo π X U_set)
    (hπ0 : π 0 = 0) (hf0 : f 0 0 = 0)
    (hV : IsGeneralizedLyapunovFunction (closedLoopMap f π) X M σ V) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (closedLoopMap f π) 0 := by
  have hcl_maps : Set.MapsTo (closedLoopMap f π) X X := by
    intro x hx
    rw [closedLoopMap_apply]
    exact @hf_maps (x, π x) (Set.mem_prod.mpr ⟨hx, hπ_maps hx⟩)
  have hcl_cont : ContinuousOn (closedLoopMap f π) X := by
    rw [closedLoopMap_def]
    exact hf_lip.continuousOn.comp (continuousOn_id.prodMk hπ_lip.continuousOn)
      fun x hx ↦ Set.mem_prod.mpr ⟨hx, hπ_maps hx⟩
  exact isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction
    hX_open h0X (closedLoopMap_zero hπ0 hf0) hcl_maps hcl_cont hV

/-- Global asymptotic stability on the whole state space from a radially unbounded generalized
$M$-step Lyapunov function. -/
theorem isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    (hg0 : g 0 = 0) (hg_cont : Continuous g)
    (hV : IsGeneralizedLyapunovFunction g Set.univ M σ V)
    (hrad : Tendsto V (cocompact E) atTop) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn g Set.univ 0 := by
  have hloc := isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction
    isOpen_univ (Set.mem_univ 0) hg0 (Set.mapsTo_univ g _) hg_cont.continuousOn hV
  rw [Dynamics.isDiscreteGloballyAsymptoticallyStableIn_def]
  refine ⟨hloc.isDiscreteLyapunovStable.isDiscreteLyapunovStableIn Set.univ, fun x₀ _ ↦ ?_⟩
  have hV_cont : Continuous V :=
    continuousOn_univ.mp (isGeneralizedLyapunovFunction_iff.mp hV).2.1
  let S₀ : Set E := {y : E | V y ≤ V x₀}
  have hS₀_closed : IsClosed S₀ := isClosed_le hV_cont continuous_const
  have h_mem_cocompact : {y : E | V x₀ + 1 ≤ V y} ∈ cocompact E :=
    (tendsto_atTop.mp hrad) (V x₀ + 1)
  obtain ⟨K₀, hK₀_compact, hK₀_compl⟩ := Filter.mem_cocompact.mp h_mem_cocompact
  have hS₀_sub : S₀ ⊆ K₀ := by
    intro y hy
    by_contra hyK
    have hge : V x₀ + 1 ≤ V y := hK₀_compl hyK
    have hle : V y ≤ V x₀ := hy
    linarith
  have hS₀_compact : IsCompact S₀ := hK₀_compact.of_isClosed_subset hS₀_closed hS₀_sub
  have hret : ∀ j : ℕ, g^[returnTime g hV.pos_M V x₀ j] x₀ ∈ S₀ := by
    intro j
    change V (g^[returnTime g hV.pos_M V x₀ j] x₀) ≤ V x₀
    induction j with
    | zero => simp [returnTime]
    | succ j ih =>
      rw [eval_iterate_returnTime_succ g hV.pos_M V x₀ j]
      exact le_trans (minStepVal_le_self hg0 (Set.mapsTo_univ g _) hV (Set.mem_univ _)) ih
  exact tendsto_iterate_zero_of_compact_return isOpen_univ (Set.mem_univ 0) hg0
    (Set.mapsTo_univ g _) hg_cont.continuousOn hV hS₀_compact
    (Set.subset_univ S₀) hret

/-- Classical discrete-time Lyapunov theorem: a classical one-step Lyapunov function on an open
forward-invariant domain $X$ containing $0$ certifies local asymptotic stability of $0$. -/
theorem isDiscreteLocallyAsymptoticallyStable_of_isLyapunovFunction
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} {X : Set E} {V : E → ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X) (hg0 : g 0 = 0)
    (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X)
    (hV : IsLyapunovFunction g X V) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable g 0 :=
  isDiscreteLocallyAsymptoticallyStable_of_isGeneralizedLyapunovFunction
    hX_open h0X hg0 hmaps hg_cont
    ((isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one g X V).mp hV)

/-- Closed-loop version of classical Lyapunov local asymptotic stability. -/
theorem isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isLyapunovFunction
    {E U : Type*} [NormedAddCommGroup E] [ProperSpace E] [PseudoMetricSpace U] [Zero U]
    {f : E → U → E} {π : E → U} {X : Set E} {U_set : Set U}
    {K : NNReal} {V : E → ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X)
    (hf_lip : LocallyLipschitzOn (X ×ˢ U_set) (Function.uncurry f))
    (hf_maps : Set.MapsTo (Function.uncurry f) (X ×ˢ U_set) X)
    (hπ_lip : LipschitzOnWith K π X)
    (hπ_maps : Set.MapsTo π X U_set)
    (hπ0 : π 0 = 0) (hf0 : f 0 0 = 0)
    (hV : IsLyapunovFunction (closedLoopMap f π) X V) :
    Dynamics.IsDiscreteLocallyAsymptoticallyStable (closedLoopMap f π) 0 :=
  isDiscreteLocallyAsymptoticallyStable_closedLoop_of_isGeneralizedLyapunovFunction
    hX_open h0X hf_lip hf_maps hπ_lip hπ_maps hπ0 hf0
    ((isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one _ X V).mp hV)

/-- Global asymptotic stability on the whole space from a radially unbounded classical Lyapunov
function. -/
theorem isDiscreteGloballyAsymptoticallyStable_of_isLyapunovFunction_radiallyUnbounded
    {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {g : E → E} {V : E → ℝ}
    (hg0 : g 0 = 0) (hg_cont : Continuous g)
    (hV : IsLyapunovFunction g Set.univ V)
    (hrad : Tendsto V (cocompact E) atTop) :
    Dynamics.IsDiscreteGloballyAsymptoticallyStableIn g Set.univ 0 :=
  isDiscreteGloballyAsymptoticallyStable_of_isGeneralizedLyapunovFunction_radiallyUnbounded
    hg0 hg_cont
    ((isLyapunovFunction_iff_isGeneralizedLyapunovFunction_one g Set.univ V).mp hV) hrad

end AsymptoticStability

/-! ### Discrete-time exponential stability from linear generalized multi-step decay -/

section ExponentialStability

private lemma rpow_pow_comm_nonneg {a : ℝ} (ha : 0 ≤ a) (q : ℝ) (j : ℕ) :
    (a ^ j) ^ q = (a ^ q) ^ j := by
  rw [← Real.rpow_natCast a j, ← Real.rpow_mul ha, mul_comm, Real.rpow_mul ha, Real.rpow_natCast]

private lemma return_norm_decay_of_linearDecay {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    {β₁ β₂ p θ : ℝ}
    (hmaps : Set.MapsTo g X X)
    (hM : 0 < M) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hp : 0 < p) (hθ_pos : 0 < θ)
    (hV_bounds : ∀ x ∈ X, β₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ β₂ * ‖x‖ ^ p)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hθ_dec : ∀ x ∈ X, (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) ≤ θ * V x)
    {x₀ : E} (hx₀ : x₀ ∈ X) (j : ℕ) :
    ‖g^[returnTime g hM V x₀ j] x₀‖ ≤
      (β₂ / β₁) ^ (1 / p) * (θ ^ (1 / p)) ^ j * ‖x₀‖ := by
  have hV_nn_X : ∀ y ∈ X, 0 ≤ V y := fun y hy ↦
    le_trans (mul_nonneg hβ₁.le (Real.rpow_nonneg (norm_nonneg y) p)) (hV_bounds y hy).1
  have hk_decay : ∀ m : ℕ, V (g^[returnTime g hM V x₀ m] x₀) ≤ θ ^ m * V x₀ := by
    intro m
    induction m with
    | zero => simp [returnTime]
    | succ m ih =>
      let y := g^[returnTime g hM V x₀ m] x₀
      have hy_X : y ∈ X := hmaps.iterate (returnTime g hM V x₀ m) hx₀
      have hV_step_nn : ∀ i : Fin M, 0 ≤ V (g^[i.1 + 1] y) :=
        fun i ↦ hV_nn_X _ (hmaps.iterate (i.1 + 1) hy_X)
      obtain ⟨i, hi⟩ := exists_step_le_mul_of_generalizedDecay hM (hσ y hy_X).1 (hσ y hy_X).2
        hV_step_nn (hθ_dec y hy_X)
      calc
        V (g^[returnTime g hM V x₀ (m + 1)] x₀) = minStepVal g hM V y :=
          eval_iterate_returnTime_succ g hM V x₀ m
        _ ≤ θ * V y := le_trans (minStepVal_le g hM V y i) hi
        _ ≤ θ * (θ ^ m * V x₀) := mul_le_mul_of_nonneg_left ih hθ_pos.le
        _ = θ ^ (m + 1) * V x₀ := by ring
  have hy_X : g^[returnTime g hM V x₀ j] x₀ ∈ X := hmaps.iterate (returnTime g hM V x₀ j) hx₀
  have hp_inv_pos : 0 < 1 / p := one_div_pos.mpr hp
  have hp_ineq : ‖g^[returnTime g hM V x₀ j] x₀‖ ^ p ≤ (β₂ / β₁) * θ ^ j * ‖x₀‖ ^ p := by
    have h1 : β₁ * ‖g^[returnTime g hM V x₀ j] x₀‖ ^ p ≤ θ ^ j * (β₂ * ‖x₀‖ ^ p) :=
      le_trans (hV_bounds _ hy_X).1 (le_trans (hk_decay j)
        (mul_le_mul_of_nonneg_left (hV_bounds x₀ hx₀).2 (pow_nonneg hθ_pos.le j)))
    rw [← le_div_iff₀' hβ₁] at h1
    calc
      ‖g^[returnTime g hM V x₀ j] x₀‖ ^ p ≤ (θ ^ j * (β₂ * ‖x₀‖ ^ p)) / β₁ := h1
      _ = (β₂ / β₁) * θ ^ j * ‖x₀‖ ^ p := by ring
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) p) hp_ineq hp_inv_pos.le
  have h_lhs : (‖g^[returnTime g hM V x₀ j] x₀‖ ^ p) ^ (1 / p) =
      ‖g^[returnTime g hM V x₀ j] x₀‖ := by
    rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  have h_rhs : ((β₂ / β₁) * θ ^ j * ‖x₀‖ ^ p) ^ (1 / p) =
      (β₂ / β₁) ^ (1 / p) * (θ ^ (1 / p)) ^ j * ‖x₀‖ := by
    rw [Real.mul_rpow (mul_nonneg (div_nonneg hβ₂.le hβ₁.le) (pow_nonneg hθ_pos.le j))
      (Real.rpow_nonneg (norm_nonneg _) p),
      Real.mul_rpow (div_nonneg hβ₂.le hβ₁.le) (pow_nonneg hθ_pos.le j),
      rpow_pow_comm_nonneg hθ_pos.le (1 / p) j,
      ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
  rwa [h_lhs, h_rhs] at hrpow

/-- Local discrete-time exponential stability relative to a forward-invariant set $X$ from
polynomial norm bounds $\beta_1 \|x\|^p \le V(x) \le \beta_2 \|x\|^p$, local linear growth of $g$
near $0$, and linear generalized $M$-step decay. -/
theorem isDiscreteExponentiallyStableIn_of_generalizedLinearDecay
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    {β₁ β₂ p : ℝ}
    (hmaps : Set.MapsTo g X X)
    (hL : ∃ L : ℝ, ∃ r_L > (0 : ℝ), ∀ x ∈ X, ‖x‖ < r_L → ‖g x‖ ≤ L * ‖x‖)
    (hM : 0 < M) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hp : 0 < p)
    (hV_bounds : ∀ x ∈ X, β₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ β₂ * ‖x‖ ^ p)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hdec : ∃ c > (0 : ℝ), ∀ x ∈ X,
      (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) - V x ≤ -c * V x) :
    IsDiscreteExponentiallyStableIn g X 0 := by
  obtain ⟨L₀, r_L, hr_L_pos, hL₀_bound⟩ := hL
  obtain ⟨c, hc_pos, hc_dec⟩ := hdec
  let L : ℝ := max L₀ 1
  have hL_ge1 : 1 ≤ L := le_max_right L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hL_bound : ∀ x ∈ X, ‖x‖ < r_L → ‖g x‖ ≤ L * ‖x‖ := fun x hx hxn ↦
    le_trans (hL₀_bound x hx hxn) (mul_le_mul_of_nonneg_right (le_max_left L₀ 1) (norm_nonneg x))
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
  have hc'_le_half : c' ≤ 1 / 2 := min_le_right _ _
  let θ : ℝ := 1 - c'
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt1 : θ < 1 := by linarith
  have hM_real_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let K₀ : ℝ := (β₂ / β₁) ^ (1 / p)
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (div_pos hβ₂ hβ₁) _
  let μ : ℝ := θ ^ (1 / p)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hθ_pos _
  have hμ_lt1 : μ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 (one_div_pos.mpr hp)
  let ρ : ℝ := μ ^ (1 / (M : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hμ_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hμ_pos.le hμ_lt1 (one_div_pos.mpr hM_real_pos)
  have hρM : ρ ^ M = μ := by
    rw [← Real.rpow_natCast ρ M, ← Real.rpow_mul hμ_pos.le,
      one_div_mul_cancel hM_real_pos.ne', Real.rpow_one]
  let δ : ℝ := r_L / (K₀ * L ^ M)
  have hLM_pos : 0 < L ^ M := pow_pos hL_pos M
  have hδ_pos : 0 < δ := div_pos hr_L_pos (mul_pos hK₀_pos hLM_pos)
  let C : ℝ := L ^ M * K₀ * μ⁻¹
  have hC_pos : 0 < C := mul_pos (mul_pos hLM_pos hK₀_pos) (inv_pos.mpr hμ_pos)
  have hθ_dec : ∀ y ∈ X, (∑ i : Fin M, σ y i * V (g^[i.1 + 1] y)) / (M : ℝ) ≤ θ * V y := by
    intro y hy
    have hd := hc_dec y hy
    have hVy_nn : 0 ≤ V y :=
      le_trans (mul_nonneg hβ₁.le (Real.rpow_nonneg (norm_nonneg y) p)) (hV_bounds y hy).1
    have hmul : c' * V y ≤ c * V y := mul_le_mul_of_nonneg_right (min_le_left _ _) hVy_nn
    linarith
  rw [isDiscreteExponentiallyStableIn_iff]
  refine ⟨δ, hδ_pos, C, hC_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, fun x₀ hx₀ hx₀_norm t ↦ ?_⟩
  simp only [sub_zero] at hx₀_norm ⊢
  have hk_norm : ∀ j : ℕ, ‖g^[returnTime g hM V x₀ j] x₀‖ ≤ K₀ * μ ^ j * ‖x₀‖ :=
    return_norm_decay_of_linearDecay hmaps hM hβ₁ hβ₂ hp hθ_pos hV_bounds hσ hθ_dec hx₀
  have hinter_bound : ∀ j r : ℕ, r ≤ M →
      ‖g^[r] (g^[returnTime g hM V x₀ j] x₀)‖ ≤ L ^ r * ‖g^[returnTime g hM V x₀ j] x₀‖ := by
    intro j r hr
    have hbase_lt : ‖g^[returnTime g hM V x₀ j] x₀‖ < r_L / L ^ M := by
      have hμj_le1 : μ ^ j ≤ 1 := pow_le_one₀ hμ_pos.le hμ_lt1.le
      have hneK : K₀ ≠ 0 := hK₀_pos.ne'
      have hneL : L ^ M ≠ 0 := hLM_pos.ne'
      calc
        ‖g^[returnTime g hM V x₀ j] x₀‖ ≤ K₀ * μ ^ j * ‖x₀‖ := hk_norm j
        _ ≤ K₀ * 1 * ‖x₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hμj_le1 hK₀_pos.le)
            (norm_nonneg x₀)
        _ = K₀ * ‖x₀‖ := by ring
        _ < K₀ * δ := mul_lt_mul_of_pos_left hx₀_norm hK₀_pos
        _ = r_L / L ^ M := by
          dsimp [δ]
          field_simp
    induction r with
    | zero => simp
    | succ r ih =>
      have hr_le : r ≤ M := Nat.le_of_succ_le hr
      have h_ih := ih hr_le
      have hLr_le : L ^ r ≤ L ^ M := pow_le_pow_right₀ hL_ge1 hr_le
      have hy_lt : ‖g^[r] (g^[returnTime g hM V x₀ j] x₀)‖ < r_L := calc
        ‖g^[r] (g^[returnTime g hM V x₀ j] x₀)‖
            ≤ L ^ r * ‖g^[returnTime g hM V x₀ j] x₀‖ := h_ih
        _ ≤ L ^ M * ‖g^[returnTime g hM V x₀ j] x₀‖ :=
          mul_le_mul_of_nonneg_right hLr_le (norm_nonneg _)
        _ < L ^ M * (r_L / L ^ M) := mul_lt_mul_of_pos_left hbase_lt hLM_pos
        _ = r_L := mul_div_cancel₀ r_L hLM_pos.ne'
      have hy_X : g^[r] (g^[returnTime g hM V x₀ j] x₀) ∈ X :=
        (hmaps.iterate r) (hmaps.iterate (returnTime g hM V x₀ j) hx₀)
      rw [Function.iterate_succ_apply']
      calc
        ‖g (g^[r] (g^[returnTime g hM V x₀ j] x₀))‖
            ≤ L * ‖g^[r] (g^[returnTime g hM V x₀ j] x₀)‖ := hL_bound _ hy_X hy_lt
        _ ≤ L * (L ^ r * ‖g^[returnTime g hM V x₀ j] x₀‖) :=
          mul_le_mul_of_nonneg_left h_ih hL_pos.le
        _ = L ^ (r + 1) * ‖g^[returnTime g hM V x₀ j] x₀‖ := by rw [← mul_assoc, ← pow_succ']
  obtain ⟨j, hkj_le, ht_lt⟩ := exists_returnTime_interval g hM V x₀ t
  have hdiff_le : t - returnTime g hM V x₀ j ≤ M := by
    have hstep_le := returnTime_succ_le g hM V x₀ j
    omega
  have ht_le_Mj : t ≤ M * (j + 1) := by
    have hk_le := returnTime_le_mul g hM V x₀ (j + 1)
    omega
  have hμj_le_ρt : μ ^ j ≤ μ⁻¹ * ρ ^ t := by
    have hpow_le : ρ ^ (M * (j + 1)) ≤ ρ ^ t :=
      pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le ht_le_Mj
    have hsplit : ρ ^ (M * (j + 1)) = μ * μ ^ j := by
      rw [Nat.mul_succ, pow_add, pow_mul, hρM, mul_comm]
    rw [hsplit] at hpow_le
    exact (le_inv_mul_iff₀ hμ_pos).mpr hpow_le
  have ht_eq : g^[t] x₀ = g^[t - returnTime g hM V x₀ j] (g^[returnTime g hM V x₀ j] x₀) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkj_le]
  rw [ht_eq]
  calc
    ‖g^[t - returnTime g hM V x₀ j] (g^[returnTime g hM V x₀ j] x₀)‖
        ≤ L ^ (t - returnTime g hM V x₀ j) * ‖g^[returnTime g hM V x₀ j] x₀‖ :=
      hinter_bound j (t - returnTime g hM V x₀ j) hdiff_le
    _ ≤ L ^ M * ‖g^[returnTime g hM V x₀ j] x₀‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL_ge1 hdiff_le) (norm_nonneg _)
    _ ≤ L ^ M * (K₀ * μ ^ j * ‖x₀‖) :=
      mul_le_mul_of_nonneg_left (hk_norm j) hLM_pos.le
    _ ≤ L ^ M * (K₀ * (μ⁻¹ * ρ ^ t) * ‖x₀‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hμj_le_ρt hK₀_pos.le) (norm_nonneg x₀))
        hLM_pos.le
    _ = C * ρ ^ t * ‖x₀‖ := by ring

/-- When $X$ is an open neighborhood of $0$, local generalized linear decay on $X$ yields
unrestricted local discrete-time exponential stability on $E$. -/
theorem isDiscreteExponentiallyStable_univ_of_generalizedLinearDecay
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    {β₁ β₂ p : ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X) (hmaps : Set.MapsTo g X X)
    (hL : ∃ L : ℝ, ∃ r_L > (0 : ℝ), ∀ x ∈ X, ‖x‖ < r_L → ‖g x‖ ≤ L * ‖x‖)
    (hM : 0 < M) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hp : 0 < p)
    (hV_bounds : ∀ x ∈ X, β₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ β₂ * ‖x‖ ^ p)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hdec : ∃ c > (0 : ℝ), ∀ x ∈ X,
      (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) - V x ≤ -c * V x) :
    IsDiscreteExponentiallyStableIn g Set.univ 0 := by
  have hexpX := isDiscreteExponentiallyStableIn_of_generalizedLinearDecay
    hmaps hL hM hβ₁ hβ₂ hp hV_bounds hσ hdec
  rw [isDiscreteExponentiallyStableIn_iff] at hexpX ⊢
  obtain ⟨δ₁, hδ₁, C, hC, ρ, hρ, hbound⟩ := hexpX
  obtain ⟨rX, hrX_pos, hrX_sub⟩ := Metric.isOpen_iff.mp hX_open 0 h0X
  refine ⟨min δ₁ rX, lt_min hδ₁ hrX_pos, C, hC, ρ, hρ, fun x _ hx k ↦ ?_⟩
  have hxX : x ∈ X := hrX_sub (by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_lt_of_le (by simpa [sub_zero] using hx) (min_le_right _ _))
  exact hbound x hxX (lt_of_lt_of_le hx (min_le_left _ _)) k

/-- Global discrete-time exponential stability on the whole space from polynomial norm bounds,
global linear growth $\|g(x)\| \le L \|x\|$, and linear generalized $M$-step decay. -/
theorem isDiscreteGloballyExponentiallyStable_of_generalizedLinearDecay
    {E : Type*} [NormedAddCommGroup E]
    {g : E → E} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    {β₁ β₂ p : ℝ}
    (hL : ∃ L : ℝ, ∀ x : E, ‖g x‖ ≤ L * ‖x‖)
    (hM : 0 < M) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hp : 0 < p)
    (hV_bounds : ∀ x : E, β₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ β₂ * ‖x‖ ^ p)
    (hσ : ∀ x : E, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hdec : ∃ c > (0 : ℝ), ∀ x : E,
      (∑ i : Fin M, σ x i * V (g^[i.1 + 1] x)) / (M : ℝ) - V x ≤ -c * V x) :
    IsDiscreteGloballyExponentiallyStable g 0 := by
  obtain ⟨L₀, hL₀_bound⟩ := hL
  obtain ⟨c, hc_pos, hc_dec⟩ := hdec
  let L : ℝ := max L₀ 1
  have hL_ge1 : 1 ≤ L := le_max_right L₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hL_bound : ∀ x : E, ‖g x‖ ≤ L * ‖x‖ := fun x ↦
    le_trans (hL₀_bound x) (mul_le_mul_of_nonneg_right (le_max_left L₀ 1) (norm_nonneg x))
  let c' : ℝ := min c (1 / 2)
  have hc'_pos : 0 < c' := lt_min hc_pos (by norm_num)
  have hc'_le_half : c' ≤ 1 / 2 := min_le_right _ _
  let θ : ℝ := 1 - c'
  have hθ_pos : 0 < θ := by linarith
  have hθ_lt1 : θ < 1 := by linarith
  have hM_real_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  let K₀ : ℝ := (β₂ / β₁) ^ (1 / p)
  have hK₀_pos : 0 < K₀ := Real.rpow_pos_of_pos (div_pos hβ₂ hβ₁) _
  let μ : ℝ := θ ^ (1 / p)
  have hμ_pos : 0 < μ := Real.rpow_pos_of_pos hθ_pos _
  have hμ_lt1 : μ < 1 := Real.rpow_lt_one hθ_pos.le hθ_lt1 (one_div_pos.mpr hp)
  let ρ : ℝ := μ ^ (1 / (M : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hμ_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hμ_pos.le hμ_lt1 (one_div_pos.mpr hM_real_pos)
  have hρM : ρ ^ M = μ := by
    rw [← Real.rpow_natCast ρ M, ← Real.rpow_mul hμ_pos.le,
      one_div_mul_cancel hM_real_pos.ne', Real.rpow_one]
  have hLM_pos : 0 < L ^ M := pow_pos hL_pos M
  let C : ℝ := L ^ M * K₀ * μ⁻¹
  have hC_pos : 0 < C := mul_pos (mul_pos hLM_pos hK₀_pos) (inv_pos.mpr hμ_pos)
  have hθ_dec : ∀ y ∈ (Set.univ : Set E),
      (∑ i : Fin M, σ y i * V (g^[i.1 + 1] y)) / (M : ℝ) ≤ θ * V y := by
    intro y _
    have hd := hc_dec y
    have hVy_nn : 0 ≤ V y :=
      le_trans (mul_nonneg hβ₁.le (Real.rpow_nonneg (norm_nonneg y) p)) (hV_bounds y).1
    have hmul : c' * V y ≤ c * V y := mul_le_mul_of_nonneg_right (min_le_left _ _) hVy_nn
    linarith
  have hinter_global : ∀ r : ℕ, ∀ y : E, ‖g^[r] y‖ ≤ L ^ r * ‖y‖ := by
    intro r y
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      calc
        ‖g (g^[r] y)‖ ≤ L * ‖g^[r] y‖ := hL_bound _
        _ ≤ L * (L ^ r * ‖y‖) := mul_le_mul_of_nonneg_left ih hL_pos.le
        _ = L ^ (r + 1) * ‖y‖ := by rw [← mul_assoc, ← pow_succ']
  rw [isDiscreteGloballyExponentiallyStable_iff]
  refine ⟨C, hC_pos, ρ, ⟨hρ_pos, hρ_lt1⟩, fun x₀ t ↦ ?_⟩
  have hk_norm : ∀ j : ℕ, ‖g^[returnTime g hM V x₀ j] x₀‖ ≤ K₀ * μ ^ j * ‖x₀‖ :=
    return_norm_decay_of_linearDecay (Set.mapsTo_univ g _) hM hβ₁ hβ₂ hp hθ_pos
      (fun x _ ↦ hV_bounds x) (fun x _ ↦ hσ x) hθ_dec (Set.mem_univ x₀)
  obtain ⟨j, hkj_le, ht_lt⟩ := exists_returnTime_interval g hM V x₀ t
  have hdiff_le : t - returnTime g hM V x₀ j ≤ M := by
    have hstep_le := returnTime_succ_le g hM V x₀ j
    omega
  have ht_le_Mj : t ≤ M * (j + 1) := by
    have hk_le := returnTime_le_mul g hM V x₀ (j + 1)
    omega
  have hμj_le_ρt : μ ^ j ≤ μ⁻¹ * ρ ^ t := by
    have hpow_le : ρ ^ (M * (j + 1)) ≤ ρ ^ t :=
      pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le ht_le_Mj
    have hsplit : ρ ^ (M * (j + 1)) = μ * μ ^ j := by
      rw [Nat.mul_succ, pow_add, pow_mul, hρM, mul_comm]
    rw [hsplit] at hpow_le
    exact (le_inv_mul_iff₀ hμ_pos).mpr hpow_le
  have ht_eq : g^[t] x₀ = g^[t - returnTime g hM V x₀ j] (g^[returnTime g hM V x₀ j] x₀) := by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hkj_le]
  simp only [sub_zero, ht_eq]
  calc
    ‖g^[t - returnTime g hM V x₀ j] (g^[returnTime g hM V x₀ j] x₀)‖
        ≤ L ^ (t - returnTime g hM V x₀ j) * ‖g^[returnTime g hM V x₀ j] x₀‖ :=
      hinter_global (t - returnTime g hM V x₀ j) (g^[returnTime g hM V x₀ j] x₀)
    _ ≤ L ^ M * ‖g^[returnTime g hM V x₀ j] x₀‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL_ge1 hdiff_le) (norm_nonneg _)
    _ ≤ L ^ M * (K₀ * μ ^ j * ‖x₀‖) :=
      mul_le_mul_of_nonneg_left (hk_norm j) hLM_pos.le
    _ ≤ L ^ M * (K₀ * (μ⁻¹ * ρ ^ t) * ‖x₀‖) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hμj_le_ρt hK₀_pos.le) (norm_nonneg x₀))
        hLM_pos.le
    _ = C * ρ ^ t * ‖x₀‖ := by ring

private lemma closedLoopMap_localLinearGrowth
    {E U : Type*} [NormedAddCommGroup E] [PseudoMetricSpace U] [Zero U]
    {f : E → U → E} {π : E → U} {X : Set E} {U_set : Set U} {K : NNReal}
    (h0X : (0 : E) ∈ X)
    (hf_lip : LocallyLipschitzOn (X ×ˢ U_set) (Function.uncurry f))
    (hπ_lip : LipschitzOnWith K π X)
    (hπ_maps : Set.MapsTo π X U_set)
    (hπ0 : π 0 = 0) (hf0 : f 0 0 = 0) :
    ∃ L : ℝ, ∃ r_L > (0 : ℝ), ∀ x ∈ X, ‖x‖ < r_L → ‖closedLoopMap f π x‖ ≤ L * ‖x‖ := by
  have h0U : (0 : U) ∈ U_set := hπ0 ▸ hπ_maps h0X
  obtain ⟨Kf, t, ht_nhds, hf_t⟩ := hf_lip (Set.mk_mem_prod h0X h0U)
  rw [Metric.mem_nhdsWithin_iff] at ht_nhds
  obtain ⟨ε, hε_pos, ht_sub⟩ := ht_nhds
  let M_K : ℝ := max 1 (K : ℝ)
  have hMK_ge1 : 1 ≤ M_K := le_max_left 1 (K : ℝ)
  have hMK_pos : 0 < M_K := lt_of_lt_of_le zero_lt_one hMK_ge1
  refine ⟨(Kf : ℝ) * M_K, ε / M_K, div_pos hε_pos hMK_pos, fun x hx hxn ↦ ?_⟩
  have h0_mem : ((0 : E), (0 : U)) ∈ t :=
    ht_sub ⟨Metric.mem_ball_self hε_pos, Set.mk_mem_prod h0X h0U⟩
  have hdist_x : dist x 0 < ε := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hxn (div_le_self hε_pos.le hMK_ge1)
  have hdist_u : dist (π x) 0 < ε := by
    calc
      dist (π x) 0 = dist (π x) (π 0) := by rw [hπ0]
      _ ≤ (K : ℝ) * dist x 0 := hπ_lip.dist_le_mul x hx 0 h0X
      _ ≤ M_K * ‖x‖ := by
          rw [dist_zero_right]
          exact mul_le_mul_of_nonneg_right (le_max_right 1 (K : ℝ)) (norm_nonneg x)
      _ < M_K * (ε / M_K) := mul_lt_mul_of_pos_left hxn hMK_pos
      _ = ε := mul_div_cancel₀ ε hMK_pos.ne'
  have hx_mem : (x, π x) ∈ t := by
    refine ht_sub ⟨?_, Set.mk_mem_prod hx (hπ_maps hx)⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hdist_x hdist_u
  have hlip := hf_t.dist_le_mul (x, π x) hx_mem (0, 0) h0_mem
  have hcl0 : (Function.uncurry f) (0, 0) = 0 := hf0
  rw [closedLoopMap_apply]
  have hnorm_eq :
      ‖f x (π x)‖ = dist (Function.uncurry f (x, π x)) (Function.uncurry f (0, 0)) := by
    rw [hcl0, Function.uncurry_apply_pair, dist_zero_right]
  have hdist_pair : dist (x, π x) ((0 : E), (0 : U)) ≤ M_K * ‖x‖ := by
    rw [Prod.dist_eq, max_le_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_zero_right]
      exact le_mul_of_one_le_left (norm_nonneg x) hMK_ge1
    · calc
        dist (π x) 0 = dist (π x) (π 0) := by rw [hπ0]
        _ ≤ (K : ℝ) * dist x 0 := hπ_lip.dist_le_mul x hx 0 h0X
        _ ≤ M_K * ‖x‖ := by
            rw [dist_zero_right]
            exact mul_le_mul_of_nonneg_right (le_max_right 1 (K : ℝ)) (norm_nonneg x)
  calc
    ‖f x (π x)‖ = dist (Function.uncurry f (x, π x)) (Function.uncurry f (0, 0)) := hnorm_eq
    _ ≤ (Kf : ℝ) * dist (x, π x) ((0 : E), (0 : U)) := hlip
    _ ≤ (Kf : ℝ) * (M_K * ‖x‖) := mul_le_mul_of_nonneg_left hdist_pair Kf.coe_nonneg
    _ = ((Kf : ℝ) * M_K) * ‖x‖ := by ring

/-- Closed-loop local exponential stability relative to $X$ under the standing assumptions of
locally Lipschitz plant dynamics $f$ and Lipschitz policy $\pi$ (which automatically imply local
linear growth near $0$), together with polynomial norm bounds and linear generalized decay. -/
theorem isDiscreteExponentiallyStableIn_closedLoop_of_generalizedLinearDecay
    {E U : Type*} [NormedAddCommGroup E] [PseudoMetricSpace U] [Zero U]
    {f : E → U → E} {π : E → U} {X : Set E} {U_set : Set U}
    {K : NNReal} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    {β₁ β₂ p : ℝ}
    (h0X : (0 : E) ∈ X)
    (hf_lip : LocallyLipschitzOn (X ×ˢ U_set) (Function.uncurry f))
    (hf_maps : Set.MapsTo (Function.uncurry f) (X ×ˢ U_set) X)
    (hπ_lip : LipschitzOnWith K π X)
    (hπ_maps : Set.MapsTo π X U_set)
    (hπ0 : π 0 = 0) (hf0 : f 0 0 = 0)
    (hM : 0 < M) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hp : 0 < p)
    (hV_bounds : ∀ x ∈ X, β₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ β₂ * ‖x‖ ^ p)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hdec : ∃ c > (0 : ℝ), ∀ x ∈ X,
      (∑ i : Fin M, σ x i * V ((closedLoopMap f π)^[i.1 + 1] x)) / (M : ℝ) - V x ≤ -c * V x) :
    IsDiscreteExponentiallyStableIn (closedLoopMap f π) X 0 := by
  have hcl_maps : Set.MapsTo (closedLoopMap f π) X X := fun x hx ↦ by
    rw [closedLoopMap_apply]
    exact @hf_maps (x, π x) (Set.mem_prod.mpr ⟨hx, hπ_maps hx⟩)
  have hL := closedLoopMap_localLinearGrowth h0X hf_lip hπ_lip hπ_maps hπ0 hf0
  exact isDiscreteExponentiallyStableIn_of_generalizedLinearDecay
    hcl_maps hL hM hβ₁ hβ₂ hp hV_bounds hσ hdec

/-- Closed-loop Remark A.1 corollary on an open forward-invariant domain $X$ containing $0$:
locally Lipschitz plant dynamics $f$ and Lipschitz policy $\pi$ automatically provide local linear
growth near $0$, yielding unrestricted local exponential stability from polynomial norm bounds and
linear generalized decay. -/
theorem isDiscreteExponentiallyStable_closedLoop_of_generalizedLinearDecay
    {E U : Type*} [NormedAddCommGroup E] [PseudoMetricSpace U] [Zero U]
    {f : E → U → E} {π : E → U} {X : Set E} {U_set : Set U}
    {K : NNReal} {M : ℕ} {σ : E → Fin M → ℝ} {V : E → ℝ}
    {β₁ β₂ p : ℝ}
    (hX_open : IsOpen X) (h0X : (0 : E) ∈ X)
    (hf_lip : LocallyLipschitzOn (X ×ˢ U_set) (Function.uncurry f))
    (hf_maps : Set.MapsTo (Function.uncurry f) (X ×ˢ U_set) X)
    (hπ_lip : LipschitzOnWith K π X)
    (hπ_maps : Set.MapsTo π X U_set)
    (hπ0 : π 0 = 0) (hf0 : f 0 0 = 0)
    (hM : 0 < M) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂) (hp : 0 < p)
    (hV_bounds : ∀ x ∈ X, β₁ * ‖x‖ ^ p ≤ V x ∧ V x ≤ β₂ * ‖x‖ ^ p)
    (hσ : ∀ x ∈ X, (∀ i : Fin M, 0 ≤ σ x i) ∧ (M : ℝ) ≤ ∑ i : Fin M, σ x i)
    (hdec : ∃ c > (0 : ℝ), ∀ x ∈ X,
      (∑ i : Fin M, σ x i * V ((closedLoopMap f π)^[i.1 + 1] x)) / (M : ℝ) - V x ≤ -c * V x) :
    IsDiscreteExponentiallyStableIn (closedLoopMap f π) Set.univ 0 := by
  have hcl_maps : Set.MapsTo (closedLoopMap f π) X X := fun x hx ↦ by
    rw [closedLoopMap_apply]
    exact @hf_maps (x, π x) (Set.mem_prod.mpr ⟨hx, hπ_maps hx⟩)
  have hL := closedLoopMap_localLinearGrowth h0X hf_lip hπ_lip hπ_maps hπ0 hf0
  exact isDiscreteExponentiallyStable_univ_of_generalizedLinearDecay
    hX_open h0X hcl_maps hL hM hβ₁ hβ₂ hp hV_bounds hσ hdec

end ExponentialStability

/-! ### Reduction to $k$-inductive decrease -/

section KInduction

/-- Selecting weight $M$ at step $k_0 \in \mathrm{Fin}\,M$ and $0$ elsewhere reduces the
generalized multi-step residual to the single $(k_0 + 1)$-step residual
$V(g^{k_0+1}(x)) - (1 - \bar{\alpha}) V(x)$. -/
theorem generalizedResidual_kInductive {E : Type*} (g : E → E) {M : ℕ} (k₀ : Fin M)
    (V : E → ℝ) (αbar : ℝ) (x : E) :
    generalizedResidual g M (fun _ i ↦ if i = k₀ then (M : ℝ) else 0) V αbar x =
      V (g^[k₀.1 + 1] x) - (1 - αbar) * V x := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k₀.pos.ne'
  rw [generalizedResidual_apply]
  have hsum :
      (∑ i : Fin M, (if i = k₀ then (M : ℝ) else 0) * V (g^[i.1 + 1] x)) =
        (M : ℝ) * V (g^[k₀.1 + 1] x) := by
    simp [ite_mul]
  rw [hsum, mul_div_cancel_left₀ _ hM_ne]

/-- With indicator weight $\sigma_i = M \cdot \mathbf{1}_{i = k_0}$, `IsGeneralizedLyapunovFunction`
reduces exactly to $(k_0 + 1)$-step strict Lyapunov decrease. -/
theorem isGeneralizedLyapunovFunction_kInductive_iff {E : Type*} [TopologicalSpace E] [Zero E]
    (g : E → E) (X : Set E) {M : ℕ} (k₀ : Fin M) (V : E → ℝ) :
    IsGeneralizedLyapunovFunction g X M (fun _ i ↦ if i = k₀ then (M : ℝ) else 0) V ↔
      ContinuousOn V X ∧ V 0 = 0 ∧ (∀ x ∈ X, x ≠ 0 → 0 < V x) ∧
        (∀ x ∈ X, x ≠ 0 → V (g^[k₀.1 + 1] x) < V x) := by
  have hM : 0 < M := k₀.pos
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [isGeneralizedLyapunovFunction_iff]
  have hsum_w : (∑ i : Fin M, if i = k₀ then (M : ℝ) else 0) = (M : ℝ) := by simp
  have hsum_V : ∀ x : E,
      (∑ i : Fin M, (if i = k₀ then (M : ℝ) else 0) * V (g^[i.1 + 1] x)) / (M : ℝ) =
        V (g^[k₀.1 + 1] x) := by
    intro x
    have hs : (∑ i : Fin M, (if i = k₀ then (M : ℝ) else 0) * V (g^[i.1 + 1] x)) =
        (M : ℝ) * V (g^[k₀.1 + 1] x) := by simp [ite_mul]
    rw [hs, mul_div_cancel_left₀ _ hM_ne]
  constructor
  · rintro ⟨_, hcont, h0, hpos, _, _, hdec⟩
    refine ⟨hcont, h0, hpos, fun x hx hne ↦ ?_⟩
    have h := hdec x hx hne
    rwa [hsum_V x] at h
  · rintro ⟨hcont, h0, hpos, hdec⟩
    refine ⟨hM, hcont, h0, hpos, ?_, ?_, ?_⟩
    · intro _ _ i
      split_ifs
      · exact Nat.cast_nonneg M
      · exact le_rfl
    · intro _ _
      rw [hsum_w]
    · intro x hx hne
      rw [hsum_V x]
      exact hdec x hx hne

end KInduction

/-! ### Explicit construction of a classical Lyapunov function from constant weights -/

section ClassicalConstruction

private lemma continuousOn_sum {E ι : Type*} [TopologicalSpace E]
    {X : Set E} (s : Finset ι) {F : ι → E → ℝ} (hF : ∀ i ∈ s, ContinuousOn (F i) X) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, F i x) X := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuousOn_const
  | insert i t hit ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i t, F j x) = fun x ↦ F i x + ∑ j ∈ t, F j x := by
      ext x
      exact Finset.sum_insert hit
    rw [heq]
    exact (hF i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- Rescaling constant weights $\sigma$ with $\sum_i \sigma_i \ge M$ to `normalizedWeights M σ`
(whose sum is exactly $M$) preserves `IsGeneralizedLyapunovFunction` on any forward-invariant
domain $X$. -/
theorem isGeneralizedLyapunovFunction_normalizedWeights {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : Fin M → ℝ} {V : E → ℝ}
    (hmaps : Set.MapsTo g X X)
    (hV : IsGeneralizedLyapunovFunction g X M (fun _ ↦ σ) V) :
    IsGeneralizedLyapunovFunction g X M (fun _ ↦ normalizedWeights M σ) V := by
  have hV_nn_X : ∀ y ∈ X, 0 ≤ V y := fun y hy ↦ hV.nonneg hy
  rw [isGeneralizedLyapunovFunction_iff] at hV ⊢
  obtain ⟨hM, hcont, h0, hpos, hσ_nn, hσ_sum, hdec⟩ := hV
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨hM, hcont, h0, by simp, by simp, by simp, by simp⟩
  · have hnn : ∀ i : Fin M, 0 ≤ σ i := hσ_nn x₀ hx₀
    have hsum : (M : ℝ) ≤ ∑ i : Fin M, σ i := hσ_sum x₀ hx₀
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hS_pos : 0 < ∑ j : Fin M, σ j := lt_of_lt_of_le hM_pos hsum
    have hscale_le : (M : ℝ) / (∑ j : Fin M, σ j) ≤ 1 := (div_le_one hS_pos).mpr hsum
    refine ⟨hM, hcont, h0, hpos,
      fun _ _ i ↦ normalizedWeights_nonneg hM hnn hsum i,
      fun _ _ ↦ (sum_normalizedWeights hM hsum).ge,
      fun x hx hne ↦ ?_⟩
    have hrew : (∑ i : Fin M, normalizedWeights M σ i * V (g^[i.1 + 1] x)) / (M : ℝ) =
        ((M : ℝ) / ∑ j : Fin M, σ j) *
          ((∑ i : Fin M, σ i * V (g^[i.1 + 1] x)) / (M : ℝ)) := by
      simp only [normalizedWeights_apply, mul_assoc, ← Finset.mul_sum, mul_div_assoc]
    have havg_nn : 0 ≤ (∑ i : Fin M, σ i * V (g^[i.1 + 1] x)) / (M : ℝ) :=
      div_nonneg
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hnn i) (hV_nn_X _ (hmaps.iterate (i.1 + 1) hx)))
        hM_pos.le
    rw [hrew]
    exact lt_of_le_of_lt (mul_le_of_le_one_left havg_nn hscale_le) (hdec x hx hne)

/-- Explicit classical one-step Lyapunov function $W(x) = \sum_{j=0}^{M-1} a_j V(g^j(x))$ built
from a constant-weight generalized Lyapunov function via tail-sum weights
`classicalLyapunovWeight M σ`. -/
noncomputable def constructedLyapunov {E : Type*} (g : E → E) (M : ℕ) (σ : Fin M → ℝ)
    (V : E → ℝ) (x : E) : ℝ :=
  ∑ j : Fin M, classicalLyapunovWeight M σ j * V (g^[j.1] x)

/-- Definitional unfolding of `constructedLyapunov`. -/
theorem constructedLyapunov_def {E : Type*} (g : E → E) (M : ℕ) (σ : Fin M → ℝ) (V : E → ℝ) :
    constructedLyapunov g M σ V =
      fun x ↦ ∑ j : Fin M, classicalLyapunovWeight M σ j * V (g^[j.1] x) := by rfl

@[simp]
theorem constructedLyapunov_apply {E : Type*} (g : E → E) (M : ℕ) (σ : Fin M → ℝ)
    (V : E → ℝ) (x : E) :
    constructedLyapunov g M σ V x =
      ∑ j : Fin M, classicalLyapunovWeight M σ j * V (g^[j.1] x) := by rfl

/-- When $\sigma \ge 0$, $\sum_i \sigma_i = M$, and $V \ge 0$ on a forward-invariant set $X$, the
constructed function $W$ dominates $V$ pointwise on $X$. -/
theorem constructedLyapunov_ge_self {E : Type*} {g : E → E} {X : Set E} {M : ℕ}
    {σ : Fin M → ℝ} {V : E → ℝ}
    (hM : 0 < M) (hσ_nn : ∀ i : Fin M, 0 ≤ σ i) (hσ_sum : ∑ i : Fin M, σ i = (M : ℝ))
    (hmaps : Set.MapsTo g X X) (hV_nn : ∀ y ∈ X, 0 ≤ V y) :
    ∀ x ∈ X, V x ≤ constructedLyapunov g M σ V x := by
  intro x hx
  rw [constructedLyapunov_apply]
  let j₀ : Fin M := ⟨0, hM⟩
  have hle := Finset.single_le_sum
    (f := fun j : Fin M ↦ classicalLyapunovWeight M σ j * V (g^[j.1] x))
    (fun j _ ↦ mul_nonneg (classicalLyapunovWeight_nonneg hσ_nn j)
      (hV_nn _ (hmaps.iterate j.1 hx)))
    (Finset.mem_univ j₀)
  rw [show classicalLyapunovWeight M σ j₀ = 1 from classicalLyapunovWeight_zero_eq_one hM hσ_sum,
    one_mul] at hle
  exact hle

/-- Radial unboundedness transfers from $V$ to `constructedLyapunov g M σ V` when $V \ge 0$ and
$\sum_i \sigma_i = M$. -/
theorem tendsto_constructedLyapunov_cocompact {E : Type*} [TopologicalSpace E]
    {g : E → E} {M : ℕ} {σ : Fin M → ℝ} {V : E → ℝ}
    (hM : 0 < M) (hσ_nn : ∀ i : Fin M, 0 ≤ σ i) (hσ_sum : ∑ i : Fin M, σ i = (M : ℝ))
    (hV_nn : ∀ y : E, 0 ≤ V y)
    (hrad : Tendsto V (cocompact E) atTop) :
    Tendsto (constructedLyapunov g M σ V) (cocompact E) atTop := by
  have hge := constructedLyapunov_ge_self hM hσ_nn hσ_sum (Set.mapsTo_univ g _)
    (fun y _ ↦ hV_nn y)
  exact tendsto_atTop_mono (fun x ↦ hge x (Set.mem_univ x)) hrad

/-- Exact one-step difference identity: $W(g(x)) - W(x) = \frac{1}{M}\sum_{i=0}^{M-1} \sigma_i
V(g^{i+1}(x)) - V(x)$ whenever $\sum_i \sigma_i = M$. -/
theorem constructedLyapunov_diff_eq {E : Type*} (g : E → E) {M : ℕ} (hM : 0 < M)
    {σ : Fin M → ℝ} (hσ_sum : ∑ i : Fin M, σ i = (M : ℝ)) (V : E → ℝ) (x : E) :
    constructedLyapunov g M σ V (g x) - constructedLyapunov g M σ V x =
      (∑ i : Fin M, σ i * V (g^[i.1 + 1] x)) / (M : ℝ) - V x := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  simp_rw [constructedLyapunov_apply, ← Function.iterate_succ_apply g _ x]
  rw [sum_classicalLyapunovWeight_sub M σ (fun k ↦ V (g^[k] x)), hσ_sum,
    div_self hM_ne, one_mul, Function.iterate_zero_apply]

/-- If $V$ is a constant-weight generalized Lyapunov function with normalized weight sum
$\sum_i \sigma_i = M$, then `constructedLyapunov g M σ V` is a classical one-step Lyapunov
function on $X$. -/
theorem isLyapunovFunction_constructedLyapunov {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : Fin M → ℝ} {V : E → ℝ}
    (hg0 : g 0 = 0) (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X)
    (hV : IsGeneralizedLyapunovFunction g X M (fun _ ↦ σ) V)
    (hσ_sum : ∑ i : Fin M, σ i = (M : ℝ)) :
    IsLyapunovFunction g X (constructedLyapunov g M σ V) := by
  have hV_nn_X : ∀ y ∈ X, 0 ≤ V y := fun y hy ↦ hV.nonneg hy
  rw [isGeneralizedLyapunovFunction_iff] at hV
  obtain ⟨hM, hV_cont, hV0, hV_pos, hσ_nn, _, hdec⟩ := hV
  rw [isLyapunovFunction_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [constructedLyapunov_def]
    refine continuousOn_sum Finset.univ fun j _ ↦ ?_
    exact continuousOn_const.mul
      (hV_cont.comp (continuousOn_iterate_of_mapsTo hg_cont hmaps j.1) (hmaps.iterate j.1))
  · simp [constructedLyapunov_apply, iterate_zero_of_map_zero hg0, hV0]
  · intro x hx hne
    have hge := constructedLyapunov_ge_self hM (hσ_nn x hx) hσ_sum hmaps hV_nn_X x hx
    exact lt_of_lt_of_le (hV_pos x hx hne) hge
  · intro x hx hne
    have hdiff := constructedLyapunov_diff_eq g hM hσ_sum V x
    linarith [hdec x hx hne]

/-- For any constant-weight generalized Lyapunov function (with $\sum_i \sigma_i \ge M$),
normalizing the weights yields an explicit classical one-step Lyapunov function on $X$. -/
theorem isLyapunovFunction_constructedLyapunov_normalized {E : Type*} [TopologicalSpace E] [Zero E]
    {g : E → E} {X : Set E} {M : ℕ} {σ : Fin M → ℝ} {V : E → ℝ}
    (hg0 : g 0 = 0) (hmaps : Set.MapsTo g X X) (hg_cont : ContinuousOn g X)
    (hV : IsGeneralizedLyapunovFunction g X M (fun _ ↦ σ) V) :
    IsLyapunovFunction g X (constructedLyapunov g M (normalizedWeights M σ) V) := by
  rcases X.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hV0 : V 0 = 0 := (isGeneralizedLyapunovFunction_iff.mp hV).2.2.1
    rw [isLyapunovFunction_iff]
    exact ⟨continuousOn_empty _,
      by simp [constructedLyapunov_apply, iterate_zero_of_map_zero hg0, hV0],
      by simp, by simp⟩
  · have hV_norm := isGeneralizedLyapunovFunction_normalizedWeights hmaps hV
    have hV_iff := isGeneralizedLyapunovFunction_iff.mp hV
    have hsum : ∑ i : Fin M, normalizedWeights M σ i = (M : ℝ) :=
      sum_normalizedWeights hV_iff.1 (hV_iff.2.2.2.2.2.1 x₀ hx₀)
    exact isLyapunovFunction_constructedLyapunov hg0 hmaps hg_cont hV_norm hsum

end ClassicalConstruction

/-! ### Practical positive-definite candidate and scaled softmax weights -/

section PracticalArchitecture

/-- Practical positive-definite generalized Lyapunov candidate
$V(x) = |J(x) - J(0)| + |\varphi(x) - \varphi(0)| + \beta \|x\|^2$. -/
def practicalLyapunovCandidate {E : Type*} [SeminormedAddCommGroup E]
    (J φ : E → ℝ) (β : ℝ) (x : E) : ℝ :=
  |J x - J 0| + |φ x - φ 0| + β * ‖x‖ ^ 2

/-- Definitional unfolding of `practicalLyapunovCandidate`. -/
theorem practicalLyapunovCandidate_def {E : Type*} [SeminormedAddCommGroup E]
    (J φ : E → ℝ) (β : ℝ) :
    practicalLyapunovCandidate J φ β =
      fun x ↦ |J x - J 0| + |φ x - φ 0| + β * ‖x‖ ^ 2 := by rfl

@[simp]
theorem practicalLyapunovCandidate_apply {E : Type*} [SeminormedAddCommGroup E]
    (J φ : E → ℝ) (β : ℝ) (x : E) :
    practicalLyapunovCandidate J φ β x =
      |J x - J 0| + |φ x - φ 0| + β * ‖x‖ ^ 2 := by rfl

/-- `practicalLyapunovCandidate J φ β` vanishes at the origin `0`. -/
theorem practicalLyapunovCandidate_zero {E : Type*} [SeminormedAddCommGroup E]
    (J φ : E → ℝ) (β : ℝ) :
    practicalLyapunovCandidate J φ β 0 = 0 := by
  simp

/-- `practicalLyapunovCandidate J φ β` is non-negative when `0 ≤ β`. -/
theorem practicalLyapunovCandidate_nonneg {E : Type*} [SeminormedAddCommGroup E]
    {J φ : E → ℝ} {β : ℝ} (hβ : 0 ≤ β) (x : E) :
    0 ≤ practicalLyapunovCandidate J φ β x := by
  rw [practicalLyapunovCandidate_apply]
  positivity

/-- `practicalLyapunovCandidate J φ β` is strictly positive away from `0` when `0 < β`. -/
theorem practicalLyapunovCandidate_pos {E : Type*} [NormedAddCommGroup E]
    {J φ : E → ℝ} {β : ℝ} (hβ : 0 < β) {x : E} (hx : x ≠ 0) :
    0 < practicalLyapunovCandidate J φ β x := by
  rw [practicalLyapunovCandidate_apply]
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : 0 < β * ‖x‖ ^ 2 := mul_pos hβ (pow_pos hnx 2)
  have habs : 0 ≤ |J x - J 0| + |φ x - φ 0| := add_nonneg (abs_nonneg _) (abs_nonneg _)
  linarith

/-- Continuity of `practicalLyapunovCandidate J φ β` on `X` from continuity of `J` and `φ`. -/
theorem continuousOn_practicalLyapunovCandidate {E : Type*} [SeminormedAddCommGroup E]
    {J φ : E → ℝ} {β : ℝ} {X : Set E}
    (hJ : ContinuousOn J X) (hφ : ContinuousOn φ X) :
    ContinuousOn (practicalLyapunovCandidate J φ β) X := by
  rw [practicalLyapunovCandidate_def]
  exact (((hJ.sub continuousOn_const).abs).add ((hφ.sub continuousOn_const).abs)).add
    (continuousOn_const.mul (continuous_norm.continuousOn.pow 2))

/-- $M$-scaled softmax step weights
$\sigma_i(z) = M \frac{\exp(z_i)}{\sum_j \exp(z_j)}$. -/
noncomputable def softmaxScaledWeights (M : ℕ) (z : Fin M → ℝ) (i : Fin M) : ℝ :=
  (M : ℝ) * (Real.exp (z i) / ∑ j : Fin M, Real.exp (z j))

/-- Definitional unfolding of `softmaxScaledWeights`. -/
theorem softmaxScaledWeights_def (M : ℕ) (z : Fin M → ℝ) :
    softmaxScaledWeights M z =
      fun i ↦ (M : ℝ) * (Real.exp (z i) / ∑ j : Fin M, Real.exp (z j)) := by rfl

@[simp]
theorem softmaxScaledWeights_apply (M : ℕ) (z : Fin M → ℝ) (i : Fin M) :
    softmaxScaledWeights M z i =
      (M : ℝ) * (Real.exp (z i) / ∑ j : Fin M, Real.exp (z j)) := by rfl

/-- Each $M$-scaled softmax weight is non-negative. -/
theorem softmaxScaledWeights_nonneg {M : ℕ} (z : Fin M → ℝ) (i : Fin M) :
    0 ≤ softmaxScaledWeights M z i := by
  rw [softmaxScaledWeights_apply]
  exact mul_nonneg (Nat.cast_nonneg M)
    (div_nonneg (Real.exp_pos (z i)).le (Finset.sum_nonneg fun j _ ↦ (Real.exp_pos (z j)).le))

/-- When $M > 0$, each $M$-scaled softmax weight is strictly positive. -/
theorem softmaxScaledWeights_pos {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) (i : Fin M) :
    0 < softmaxScaledWeights M z i := by
  rw [softmaxScaledWeights_apply]
  have hsum_pos : 0 < ∑ j : Fin M, Real.exp (z j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  exact mul_pos (Nat.cast_pos.mpr hM) (div_pos (Real.exp_pos (z i)) hsum_pos)

/-- When $M > 0$, the $M$-scaled softmax weights sum to $M$. -/
theorem sum_softmaxScaledWeights {M : ℕ} (hM : 0 < M) (z : Fin M → ℝ) :
    ∑ i : Fin M, softmaxScaledWeights M z i = (M : ℝ) := by
  have hsum_pos : 0 < ∑ j : Fin M, Real.exp (z j) :=
    Finset.sum_pos (fun j _ ↦ Real.exp_pos (z j)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  simp only [softmaxScaledWeights_apply, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_self hsum_pos.ne', mul_one]

end PracticalArchitecture

end Papers.arxiv_2505_10947
