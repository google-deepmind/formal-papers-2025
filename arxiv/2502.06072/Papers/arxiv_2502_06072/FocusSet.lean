module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiangcheng Zhang, Yige Hong, Weina Wang,
   "Projection-based Lyapunov method for fully heterogeneous weakly-coupled MDPs",
   arXiv:2502.06072 (v6), https://arxiv.org/abs/2502.06072v6. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_06072.ExecutionLaw

/-!
# Focus Set Properties Under the ID Policy

This module defines the focus set $[N m(\bm{x})]$ (`focusCount` and `focusFrac`), the universal
focus-set constants $K_{\mathrm{conf}}$, $K_{\mathrm{mono}}$, and $K_{\mathrm{cov}}$, and formalizes
the four focus-set lemmas from Appendix G of `arXiv:2502.06072v6`:

* Lemma `lem:majority_conformal`: $\frac{1}{N} \mathbb{E}[(Nm(\bm{X}_t) - N_t^*)^+ \mid \bm{X}_t]
  \le K_{\mathrm{conf}} / \sqrt{N}$.
* Lemma `lem:focus set drift`: $\mathbb{E}[(h_{\mathrm{ID}}(\bm{X}_{t+1}, m(\bm{X}_t)) -
  \gamma h_{\mathrm{ID}}(\bm{X}_t, m(\bm{X}_t)))^+ \mid \bm{X}_t] \le
  (2 + K_{\mathrm{conf}}) C_h \sqrt{N}$.
* Lemma `lem:non-shrinking`: $\mathbb{E}[(m(\bm{X}_t) - m(\bm{X}_{t+1}))^+ \mid \bm{X}_t] \le
  K_{\mathrm{mono}} / \sqrt{N}$.
* Lemma `lem:coverage`: $1 - m(\bm{X}_t) \le \frac{1}{\eta_c N} h_{\mathrm{ID}}(\bm{X}_t,
  m(\bm{X}_t)) + K_{\mathrm{cov}} / N$.

## Main declarations

* `Papers.arxiv_2502_06072.WCMDP.focusCount`, `Papers.arxiv_2502_06072.WCMDP.focusFrac`:
  focus set size $N m(\bm{x})$ and fraction $m(\bm{x})$.
* `Papers.arxiv_2502_06072.WCMDP.kConf`, `Papers.arxiv_2502_06072.WCMDP.kMono`,
  `Papers.arxiv_2502_06072.WCMDP.kCov`: focus-set constants $K_{\mathrm{conf}}, K_{\mathrm{mono}},
  K_{\mathrm{cov}}$.
* `Papers.arxiv_2502_06072.WCMDP.majority_conformal`,
  `Papers.arxiv_2502_06072.WCMDP.focus_set_drift`,
  `Papers.arxiv_2502_06072.WCMDP.non_shrinking`,
  `Papers.arxiv_2502_06072.WCMDP.coverage`: conditional expectation and pointwise bounds.

## Source correspondence

Corresponds to Appendix E and Appendix G of
`arXiv:2502.06072v6`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Preorder ProbabilityTheory TauCeti TauCeti.Probability
open scoped BigOperators ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2502_06072

namespace WCMDP

/-! ### 1. Monotonicity of Remaining Budget and Focus Set Definition (`eq:focus set def`) -/

section FocusDefs

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

lemma remainingBudget_anti (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) (k : Fin K) {D₁ D₂ : Finset (Fin N)} (h : D₁ ⊆ D₂) :
    M.remainingBudget y k D₂ ≤ M.remainingBudget y k D₁ := by
  rw [remainingBudget_def, remainingBudget_def]
  have hcost := M.subsetExpectedCost_mono hy.nonneg k h
  have hcard : (D₁.card : ℝ) ≤ D₂.card := Nat.cast_le.mpr (Finset.card_le_card h)
  have hbud : 0 ≤ M.budget k / 3 := div_nonneg (M.budget_pos k).le (by norm_num)
  split_ifs
  · linarith
  · linarith [mul_le_mul_of_nonneg_left hcard hbud]

lemma remainingBudgetMin_anti (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    (hy : M.IsLPFeasible y) {D₁ D₂ : Finset (Fin N)} (h : D₁ ⊆ D₂) :
    M.remainingBudgetMin y D₂ ≤ M.remainingBudgetMin y D₁ :=
  M.le_remainingBudgetMin y D₁ fun k ↦
    (M.remainingBudgetMin_le y D₂ k).trans (M.remainingBudget_anti hy k h)

/-- Focus set cardinality $N m(\bm{x}) \in \{0, \dots, N\}$ (`eq:focus set def`): the largest
integer $n \le N$ such that $h_{\mathrm{ID}}(\bm{x}, n/N) \le \overline{C}^*([n])$. -/
noncomputable def focusCount (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) : ℕ :=
  by
    classical
    exact ((Finset.Iic N).filter fun n ↦
      M.idSubsetLyapunovCount y hy τ x n ≤ M.remainingBudgetMin y (prefixSet N n)).max'
        ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N), by
          rw [M.idSubsetLyapunovCount_zero, prefixSet_zero]
          exact M.remainingBudgetMin_nonneg hy ∅⟩⟩

lemma focusCount_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.focusCount y hy τ x =
      by
        classical
        exact ((Finset.Iic N).filter fun n ↦
          M.idSubsetLyapunovCount y hy τ x n ≤ M.remainingBudgetMin y (prefixSet N n)).max'
            ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N), by
              rw [M.idSubsetLyapunovCount_zero, prefixSet_zero]
              exact M.remainingBudgetMin_nonneg hy ∅⟩⟩ := by rfl

lemma focusCount_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.focusCount y hy τ x ≤ N := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.Iic N).filter fun n ↦
      M.idSubsetLyapunovCount y hy τ x n ≤ M.remainingBudgetMin y (prefixSet N n))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N), by
      rw [M.idSubsetLyapunovCount_zero, prefixSet_zero]
      exact M.remainingBudgetMin_nonneg hy ∅⟩⟩
  exact Finset.mem_Iic.mp (Finset.mem_filter.mp hmem).1

lemma idSubsetLyapunovCount_focusCount_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.idSubsetLyapunovCount y hy τ x (M.focusCount y hy τ x) ≤
      M.remainingBudgetMin y (prefixSet N (M.focusCount y hy τ x)) := by
  classical
  have hmem := Finset.max'_mem
    ((Finset.Iic N).filter fun n ↦
      M.idSubsetLyapunovCount y hy τ x n ≤ M.remainingBudgetMin y (prefixSet N n))
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le N), by
      rw [M.idSubsetLyapunovCount_zero, prefixSet_zero]
      exact M.remainingBudgetMin_nonneg hy ∅⟩⟩
  exact (Finset.mem_filter.mp hmem).2

lemma le_focusCount_iff (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) {n : ℕ} (hn : n ≤ N) :
    n ≤ M.focusCount y hy τ x ↔
      M.idSubsetLyapunovCount y hy τ x n ≤ M.remainingBudgetMin y (prefixSet N n) := by
  classical
  constructor
  · intro hle
    exact (M.idSubsetLyapunovCount_mono y hy τ x hle).trans
      ((M.idSubsetLyapunovCount_focusCount_le y hy τ x).trans
        (M.remainingBudgetMin_anti hy (prefixSet_mono hle)))
  · intro hcond
    exact Finset.le_max'
      ((Finset.Iic N).filter fun m ↦
        M.idSubsetLyapunovCount y hy τ x m ≤ M.remainingBudgetMin y (prefixSet N m))
      n (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr hn, hcond⟩)

lemma focusCount_succ_lt (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ)
    (h : M.focusCount y hy τ x < N) :
    M.remainingBudgetMin y (prefixSet N (M.focusCount y hy τ x + 1)) <
      M.idSubsetLyapunovCount y hy τ x (M.focusCount y hy τ x + 1) := by
  by_contra hle
  rw [not_lt] at hle
  have hle' := (M.le_focusCount_iff y hy τ x h).mpr hle
  omega

/-- Normalized focus fraction $m(\bm{x}) = (N m(\bm{x})) / N \in [0, 1]_N$ (`eq:focus set def`). -/
noncomputable def focusFrac (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) : ℝ :=
  (M.focusCount y hy τ x : ℝ) / N

lemma focusFrac_def (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.focusFrac y hy τ x = (M.focusCount y hy τ x : ℝ) / N := by rfl

lemma focusFrac_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    0 ≤ M.focusFrac y hy τ x :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg N)

lemma focusFrac_le_one (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.focusFrac y hy τ x ≤ 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [focusFrac_def, div_le_one hN]
  exact Nat.cast_le.mpr (M.focusCount_le y hy τ x)

lemma idSubsetLyapunov_focusFrac_eq (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x x' : Fin N → S → ℝ) :
    M.idSubsetLyapunov y hy τ x' (M.focusFrac y hy τ x) =
      M.idSubsetLyapunovCount y hy τ x' (M.focusCount y hy τ x) := by
  rw [focusFrac_def, M.idSubsetLyapunov_div_natCast y hy τ x']

lemma idSubsetLyapunov_focusFrac_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (τ : ℕ) (x : Fin N → S → ℝ) :
    M.idSubsetLyapunov y hy τ x (M.focusFrac y hy τ x) ≤
      M.remainingBudgetMin y (prefixSet N (M.focusCount y hy τ x)) := by
  rw [M.idSubsetLyapunov_focusFrac_eq]
  exact M.idSubsetLyapunovCount_focusCount_le y hy τ x

end FocusDefs

/-! ### 2. Focus-Set Constants $K_{\mathrm{conf}}, K_{\mathrm{mono}}, K_{\mathrm{cov}}$ -/

section FocusConsts

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Majority-conformity constant $K_{\mathrm{conf}} = (2 K c_{\max} + M_c) / \eta_c$. -/
noncomputable def kConf (M : WCMDP S A N K) : ℝ :=
  (2 * (K : ℝ) * M.cMax + M.reassignIntercept) / M.reassignSlope

lemma kConf_def (M : WCMDP S A N K) :
    M.kConf = (2 * (K : ℝ) * M.cMax + M.reassignIntercept) / M.reassignSlope := by rfl

lemma kConf_pos (M : WCMDP S A N K) : 0 < M.kConf :=
  div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K))
    M.cMax_nonneg) M.reassignIntercept_pos) M.reassignSlope_pos

@[simp]
lemma reindex_kConf (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) :
    (M.reindex σ).kConf = M.kConf := by
  rw [kConf_def, kConf_def, reindex_cMax, reindex_reassignIntercept, reindex_reassignSlope]

/-- Almost-non-shrinking constant
$K_{\mathrm{mono}} = ((2 + K_{\mathrm{conf}}) C_h + M_c) / \eta_c$. -/
noncomputable def kMono (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  ((2 + M.kConf) * M.lyapunovDriftConst τ + M.reassignIntercept) / M.reassignSlope

lemma kMono_def (M : WCMDP S A N K) (τ : ℕ) :
    M.kMono τ = ((2 + M.kConf) * M.lyapunovDriftConst τ + M.reassignIntercept) / M.reassignSlope :=
  by rfl

lemma kMono_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) : 0 < M.kMono τ :=
  div_pos (add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [M.kConf_pos])
    (M.lyapunovDriftConst_nonneg hτ)) M.reassignIntercept_pos) M.reassignSlope_pos

@[simp]
lemma reindex_kMono (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (τ : ℕ) :
    (M.reindex σ).kMono τ = M.kMono τ := by
  rw [kMono_def, kMono_def, reindex_kConf, reindex_lyapunovDriftConst, reindex_reassignIntercept,
    reindex_reassignSlope]

/-- Sufficient-coverage constant $K_{\mathrm{cov}} = (\eta_c + M_c + L_h) / \eta_c$. -/
noncomputable def kCov (M : WCMDP S A N K) (τ : ℕ) : ℝ :=
  (M.reassignSlope + M.reassignIntercept + M.lyapunovLipschitzConst τ) / M.reassignSlope

lemma kCov_def (M : WCMDP S A N K) (τ : ℕ) :
    M.kCov τ = (M.reassignSlope + M.reassignIntercept + M.lyapunovLipschitzConst τ) /
      M.reassignSlope := by rfl

lemma kCov_pos (M : WCMDP S A N K) {τ : ℕ} (hτ : 1 ≤ τ) : 0 < M.kCov τ :=
  div_pos (add_pos_of_pos_of_nonneg (add_pos M.reassignSlope_pos M.reassignIntercept_pos)
    (M.lyapunovLipschitzConst_nonneg hτ)) M.reassignSlope_pos

@[simp]
lemma reindex_kCov (M : WCMDP S A N K) (σ : Equiv.Perm (Fin N)) (τ : ℕ) :
    (M.reindex σ).kCov τ = M.kCov τ := by
  rw [kCov_def, kCov_def, reindex_reassignSlope, reindex_reassignIntercept,
    reindex_lyapunovLipschitzConst]

private lemma two_le_reassignIntercept_div_reassignSlope (M : WCMDP S A N K) :
    2 ≤ M.reassignIntercept / M.reassignSlope := by
  have hL : (1 : ℝ) ≤ M.reassignGroupSize := Nat.one_le_cast.mpr M.one_le_reassignGroupSize
  have hslope_le : M.reassignSlope ≤ M.reassignCostThreshold :=
    (min_le_right _ _).trans (div_le_self M.reassignCostThreshold_pos.le hL)
  rw [reassignIntercept_def, le_div_iff₀ M.reassignSlope_pos]
  linarith

private lemma absorb_rounding_one {n : ℕ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 2 ≤ B) {Z : ℝ} (hZ_le_n : Z ≤ n)
    (hZ_bound : Z ≤ A * Real.sqrt n + B + 1) :
    Z ≤ (A + B) * Real.sqrt n := by
  rcases lt_or_ge n 4 with hnlt | hnge
  · have hn2sq : (n : ℝ) ≤ 2 * Real.sqrt n := by
      have hnle3 : n ≤ 3 := by omega
      have hsq : (n : ℝ) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        have hnreal : (n : ℝ) ≤ 3 := by exact_mod_cast hnle3
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc
      Z ≤ (n : ℝ) := hZ_le_n
      _ ≤ 2 * Real.sqrt n := hn2sq
      _ ≤ (A + B) * Real.sqrt n :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)
  · have hsqrt2 : 2 ≤ Real.sqrt n := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hnge)
    have h1 : B + 1 ≤ B * Real.sqrt n := by nlinarith
    calc
      Z ≤ A * Real.sqrt n + B + 1 := hZ_bound
      _ = A * Real.sqrt n + (B + 1) := by ring
      _ ≤ A * Real.sqrt n + B * Real.sqrt n := add_le_add le_rfl h1
      _ = (A + B) * Real.sqrt n := by ring

end FocusConsts

/-! ### 3. Lemma `lem:majority_conformal` (Majority Conformity) -/

section MajorityConformity

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

/-- Cost-deviation random variable
$\Delta_t = \max_{k \in [K]} \max_{n \le N} |\sum_{i < n} (c_{k,i}(s_i, \widehat{a}_i) -
\langle X_i, c_{k,i}^* \rangle)|$ (`eq:deltat`). -/
noncomputable def costDeviation (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (aHat : Fin N → A) : ℝ :=
  (Finset.univ : Finset (Fin K)).sup' ⟨0, Finset.mem_univ 0⟩ fun k ↦
    (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le N)⟩ fun n ↦
      |∑ i ∈ prefixSet N n, (M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i))|

lemma costDeviation_nonneg (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (aHat : Fin N → A) :
    0 ≤ M.costDeviation y hy s aHat :=
  (abs_nonneg _).trans ((Finset.le_sup'
    (fun n ↦ |∑ i ∈ prefixSet N n, (M.cost 0 i (s i) (aHat i) - M.armCost y hy 0 i (s i))|)
    (Finset.mem_Iic.2 (Nat.zero_le N))).trans
      (Finset.le_sup' (fun k ↦ (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le N)⟩
        fun n ↦ |∑ i ∈ prefixSet N n, (M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i))|)
        (Finset.mem_univ 0)))

private lemma le_costDeviation (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (aHat : Fin N → A)
    (k : Fin K) {n : ℕ} (hn : n ≤ N) :
    |∑ i ∈ prefixSet N n, (M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i))| ≤
      M.costDeviation y hy s aHat :=
  (Finset.le_sup'
    (fun m ↦ |∑ i ∈ prefixSet N m, (M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i))|)
    (Finset.mem_Iic.2 hn)).trans
      (Finset.le_sup' (fun k' ↦ (Finset.Iic N).sup' ⟨0, Finset.mem_Iic.2 (Nat.zero_le N)⟩
        fun m ↦ |∑ i ∈ prefixSet N m, (M.cost k' i (s i) (aHat i) - M.armCost y hy k' i (s i))|)
        (Finset.mem_univ k))

private lemma expected_costDeviation_le (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) :
    (∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal * M.costDeviation y hy s aHat) ≤
      2 * (K : ℝ) * M.cMax * Real.sqrt N := by
  have hpoint : ∀ aHat : Fin N → A, M.costDeviation y hy s aHat ≤
      ∑ k : Fin K, partialSups (fun m (ω : Fin N → A) ↦
        |∑ i : Fin N, if i.1 < m then M.cost k i (s i) (ω i) - M.armCost y hy k i (s i) else 0|)
        N aHat := fun aHat ↦ by
    simp only [Pi.partialSups_apply]
    refine Finset.sup'_le ⟨0, Finset.mem_univ 0⟩ _ fun k _ ↦ ?_
    refine (Finset.sup'_le ⟨0, Finset.mem_Iic.2 (Nat.zero_le N)⟩ _ fun n hn ↦ ?_).trans
      (Finset.single_le_sum (fun k' _ ↦
        (abs_nonneg _).trans (le_partialSups (fun m ↦
          |∑ i : Fin N, if i.1 < m then
            M.cost k' i (s i) (aHat i) - M.armCost y hy k' i (s i) else 0|) N))
        (Finset.mem_univ k))
    have hsum_eq : (∑ i ∈ prefixSet N n, (M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i))) =
        ∑ i : Fin N, if i.1 < n then
          M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i) else 0 := by
      rw [← Finset.sum_filter]; rfl
    rw [hsum_eq]
    exact le_partialSups_of_le (fun m ↦
      |∑ i : Fin N, if i.1 < m then
        M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i) else 0|) (Finset.mem_Iic.mp hn)
  have hdoob : ∀ k : Fin K,
      (∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal *
        partialSups (fun m (ω : Fin N → A) ↦
          |∑ i : Fin N, if i.1 < m then M.cost k i (s i) (ω i) - M.armCost y hy k i (s i) else 0|)
          N aHat) ≤
        2 * M.cMax * Real.sqrt N := by
    intro k
    rw [idealActionPMF_def]
    refine prodPMF_expected_max_prefix_abs_sum_le N le_rfl
      (fun i ↦ M.singleArmPolicy y hy i (s i))
      (fun i a ↦ M.cost k i (s i) a - M.armCost y hy k i (s i))
      (fun i ↦ ?_) M.cMax_nonneg (fun i a ↦ ?_)
    · simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        M.sum_singleArmPolicy_eq_one y hy i (s i), one_mul]
      rw [sub_eq_zero]; rfl
    · have h1 := M.cost_nonneg k i (s i) a
      have h2 := M.cost_le_cMax k i (s i) a
      have h3 := M.armCost_nonneg y hy k i (s i)
      have h4 := M.armCost_le_cMax y hy k i (s i)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    (∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal * M.costDeviation y hy s aHat)
        ≤ ∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal *
            ∑ k : Fin K, partialSups (fun m (ω : Fin N → A) ↦
              |∑ i : Fin N, if i.1 < m then
                M.cost k i (s i) (ω i) - M.armCost y hy k i (s i) else 0|) N aHat :=
          Finset.sum_le_sum fun aHat _ ↦
            mul_le_mul_of_nonneg_left (hpoint aHat) ENNReal.toReal_nonneg
    _ = ∑ k : Fin K, ∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal *
          partialSups (fun m (ω : Fin N → A) ↦
            |∑ i : Fin N, if i.1 < m then
              M.cost k i (s i) (ω i) - M.armCost y hy k i (s i) else 0|) N aHat := by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
    _ ≤ ∑ _k : Fin K, 2 * M.cMax * Real.sqrt N := Finset.sum_le_sum fun k _ ↦ hdoob k
    _ = 2 * (K : ℝ) * M.cMax * Real.sqrt N := by simp; ring

private lemma vecDot_stateIndicator_armCost (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (k : Fin K) (i : Fin N) :
    vecDot (stateIndicator s i) (M.armCost y hy k i) = M.armCost y hy k i (s i) := by
  simp [vecDot_def, stateIndicator_apply]

private lemma conformingCount_ge_of_budget_gap (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) (aHat : Fin N → A) {n : ℕ} (hn : n ≤ N)
    (hgap : M.idSubsetLyapunovCount y hy τ (stateIndicator s) n + M.costDeviation y hy s aHat ≤
      M.remainingBudgetMin y (prefixSet N n)) :
    n ≤ M.conformingCount s aHat := by
  rw [M.le_conformingCount_iff s aHat hn, isConformingPrefix_iff]
  intro k
  have h1 :=
    M.abs_sum_armCost_sub_subsetExpectedCost_le hAss (isSystemStateDist_stateIndicator s) k n
  have h2 := M.le_costDeviation y hy s aHat k hn
  have h3 := M.remainingBudgetMin_le_budget_sub y k (prefixSet N n)
  have hvec : (∑ i ∈ prefixSet N n, vecDot (stateIndicator s i) (M.armCost y hy k i)) =
      ∑ i ∈ prefixSet N n, M.armCost y hy k i (s i) :=
    Finset.sum_congr rfl fun i _ ↦ M.vecDot_stateIndicator_armCost y hy s k i
  rw [hvec] at h1
  have h1' := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  have hsplit : ∑ i ∈ prefixSet N n, M.cost k i (s i) (aHat i) =
      (∑ i ∈ prefixSet N n, (M.cost k i (s i) (aHat i) - M.armCost y hy k i (s i))) +
      ((∑ i ∈ prefixSet N n, M.armCost y hy k i (s i)) - M.subsetExpectedCost y k (prefixSet N n)) +
      M.subsetExpectedCost y k (prefixSet N n) := by
    rw [Finset.sum_sub_distrib]; ring
  linarith

private lemma focusCount_sub_conformingCount_le_pointwise (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s : Fin N → S) (aHat : Fin N → A) :
    max (((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s) : ℝ) -
        (M.reassigned y hy).conformingCount s aHat) 0 ≤
      ((M.reassigned y hy).costDeviation (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy) s aHat + M.reassignIntercept) /
        M.reassignSlope + 1 := by
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  have hAss' := hAss.reindex (M.reassignPerm y hy)
  set mStar : ℕ := M'.focusCount y' hy' τ (stateIndicator s)
  have hmStar_le : mStar ≤ N := M'.focusCount_le y' hy' τ (stateIndicator s)
  have hslope_pos : 0 < M.reassignSlope := M.reassignSlope_pos
  have hnonneg_rhs :
      0 ≤ (M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope + 1 := by
    have h1 := M'.costDeviation_nonneg y' hy' s aHat
    have h2 := M.reassignIntercept_pos
    positivity
  refine max_le ?_ hnonneg_rhs
  set kNat : ℕ :=
    Nat.ceil ((M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope)
  have hkNat_ge : (M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope ≤
      (kNat : ℝ) := Nat.le_ceil _
  have hkNat_lt : (kNat : ℝ) <
      (M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope + 1 := by
    have hpos : 0 ≤ (M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope := by
      have h1 := M'.costDeviation_nonneg y' hy' s aHat
      have h2 := M.reassignIntercept_pos
      positivity
    exact Nat.ceil_lt_add_one hpos
  by_cases hm_le_k : mStar ≤ kNat
  · have h1 : (mStar : ℝ) ≤ kNat := Nat.cast_le.mpr hm_le_k
    have h2 : (0 : ℝ) ≤ (M'.conformingCount s aHat : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [not_le] at hm_le_k
    set n : ℕ := mStar - kNat
    have hn_le_mStar : n ≤ mStar := Nat.sub_le mStar kNat
    have hn_le_N : n ≤ N := hn_le_mStar.trans hmStar_le
    have hgap : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n +
        M'.costDeviation y' hy' s aHat ≤ M'.remainingBudgetMin y' (prefixSet N n) := by
      have h_id_mono : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n ≤
          M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) mStar :=
        M'.idSubsetLyapunovCount_mono y' hy' τ (stateIndicator s) hn_le_mStar
      have h_focus := M'.idSubsetLyapunovCount_focusCount_le y' hy' τ (stateIndicator s)
      have h_posC := M.remainingBudgetMin_sub_ge hy hn_le_mStar hmStar_le
      change M.reassignSlope * ((mStar : ℝ) - n) - M.reassignIntercept ≤
        M'.remainingBudgetMin y' (prefixSet N n) - M'.remainingBudgetMin y' (prefixSet N mStar)
        at h_posC
      have hmn_eq : (mStar : ℝ) - (n : ℝ) = (kNat : ℝ) := by
        have hnat : mStar - n = kNat := Nat.sub_sub_self hm_le_k.le
        rw [← Nat.cast_sub hn_le_mStar, hnat]
      rw [hmn_eq] at h_posC
      have hmul : M'.costDeviation y' hy' s aHat + M.reassignIntercept ≤
          M.reassignSlope * (kNat : ℝ) := by
        rw [← div_le_iff₀' hslope_pos]
        exact hkNat_ge
      linarith
    have hn_le_conf : n ≤ M'.conformingCount s aHat :=
      M'.conformingCount_ge_of_budget_gap hAss' s aHat hn_le_N hgap
    have hsub : (mStar : ℝ) - M'.conformingCount s aHat ≤ (mStar : ℝ) - n :=
      sub_le_sub_left (Nat.cast_le.mpr hn_le_conf) _
    have hmn_eq : (mStar : ℝ) - (n : ℝ) = (kNat : ℝ) := by
      have hnat : mStar - n = kNat := Nat.sub_sub_self hm_le_k.le
      rw [← Nat.cast_sub hn_le_mStar, hnat]
    linarith

lemma expected_pos_focusCount_sub_conformingCount_le (M : WCMDP S A N K)
    {y : Fin N → S → A → ℝ} {hy : M.IsLPFeasible y} {τ : ℕ}
    (hAss : M.IsUniformlyMixingUnichain y hy τ) (s : Fin N → S) :
    (1 / (N : ℝ)) * ∑ aHat : Fin N → A,
        ((M.reassigned y hy).idealActionPMF (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy) s aHat).toReal *
        max (((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s) : ℝ) -
          (M.reassigned y hy).conformingCount s aHat) 0 ≤
      M.kConf / Real.sqrt N := by
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hZ_le_N :
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) - M'.conformingCount s aHat) 0) ≤
      (N : ℝ) := by
    calc
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) - M'.conformingCount s aHat) 0)
          ≤ ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal * (N : ℝ) := by
            refine Finset.sum_le_sum fun aHat _ ↦
              mul_le_mul_of_nonneg_left (max_le ?_ (Nat.cast_nonneg N)) ENNReal.toReal_nonneg
            have hfc : (M'.focusCount y' hy' τ (stateIndicator s) : ℝ) ≤ N :=
              Nat.cast_le.mpr (M'.focusCount_le y' hy' τ (stateIndicator s))
            linarith [Nat.cast_nonneg (α := ℝ) (M'.conformingCount s aHat)]
      _ = (N : ℝ) := by rw [← Finset.sum_mul, M'.sum_idealActionPMF_one y' hy' s, one_mul]
  have hZ_bound :
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) - M'.conformingCount s aHat) 0) ≤
      (2 * (K : ℝ) * M.cMax / M.reassignSlope) * Real.sqrt N +
        (M.reassignIntercept / M.reassignSlope) + 1 := by
    have h1 :
        (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) - M'.conformingCount s aHat) 0) ≤
        ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ((M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope + 1) :=
      Finset.sum_le_sum fun aHat _ ↦ mul_le_mul_of_nonneg_left
        (M.focusCount_sub_conformingCount_le_pointwise hAss s aHat) ENNReal.toReal_nonneg
    have hsplit :
        (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ((M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope + 1)) =
        (1 / M.reassignSlope) *
          (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
            M'.costDeviation y' hy' s aHat) +
          (M.reassignIntercept / M.reassignSlope + 1) := by
      have hterm : ∀ aHat : Fin N → A,
          (M'.idealActionPMF y' hy' s aHat).toReal *
            ((M'.costDeviation y' hy' s aHat + M.reassignIntercept) / M.reassignSlope + 1) =
          (1 / M.reassignSlope) *
            ((M'.idealActionPMF y' hy' s aHat).toReal * M'.costDeviation y' hy' s aHat) +
          (M'.idealActionPMF y' hy' s aHat).toReal *
            (M.reassignIntercept / M.reassignSlope + 1) := fun aHat ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        M'.sum_idealActionPMF_one y' hy' s, one_mul]
    have hexp := M'.expected_costDeviation_le y' hy' s
    rw [M.reindex_cMax] at hexp
    have hm := mul_le_mul_of_nonneg_left hexp (one_div_nonneg.mpr M.reassignSlope_pos.le)
    have hcoeff : (1 / M.reassignSlope) * (2 * (K : ℝ) * M.cMax * Real.sqrt N) =
        (2 * (K : ℝ) * M.cMax / M.reassignSlope) * Real.sqrt N := by ring
    linarith
  have hA : 0 ≤ 2 * (K : ℝ) * M.cMax / M.reassignSlope :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg K)) M.cMax_nonneg)
      M.reassignSlope_pos.le
  have hZ := absorb_rounding_one hA M.two_le_reassignIntercept_div_reassignSlope hZ_le_N hZ_bound
  have hconst : 2 * (K : ℝ) * M.cMax / M.reassignSlope + M.reassignIntercept / M.reassignSlope =
      M.kConf := by
    rw [kConf_def, add_div]
  rw [hconst] at hZ
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  calc
    (1 / (N : ℝ)) * ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) - M'.conformingCount s aHat) 0
        ≤ (1 / (N : ℝ)) * (M.kConf * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hZ (one_div_nonneg.mpr hNpos.le)
    _ = M.kConf / Real.sqrt N := by
          have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
          rw [eq_div_iff hsqrt_pos.ne']
          calc
            (1 / (N : ℝ)) * (M.kConf * Real.sqrt N) * Real.sqrt N
                = (1 / (N : ℝ)) * M.kConf * (Real.sqrt N * Real.sqrt N) := by ring
            _ = (1 / (N : ℝ)) * M.kConf * N := by rw [hsq]
            _ = M.kConf := by rw [one_div, mul_right_comm, inv_mul_cancel₀ hNpos.ne', one_mul]

/-- **Lemma `lem:majority_conformal` (Majority conformity)**:
Under the ID policy on the reassigned WCMDP, for any initial state `s₀` and step `t`,
$$\frac{1}{N} \mathbb{E}\big[(N m(\bm{X}_t) - N_t^*)^+ \mid \sigma(\bm{X}_t)\big] \le
\frac{K_{\mathrm{conf}}}{\sqrt{N}} \quad \text{a.s.}$$ -/
theorem majority_conformal (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (s₀ : Fin N → S) (t : ℕ) :
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    let μ := M'.idExecLaw y' hy' s₀
    μ[fun ω ↦ (1 / (N : ℝ)) *
        max ((M'.focusCount y' hy' τ (stateIndicator (ω t).1) : ℝ) -
          M'.conformingCount (ω t).1 (ω t).2) 0 | stateSigma S A t]
      ≤ᵐ[μ] fun _ ↦ M.kConf / Real.sqrt N := by
  intro M' y' hy' μ
  filter_upwards [M'.condExp_idExecLaw_ideal y' hy' s₀ t (fun s aHat ↦ (1 / (N : ℝ)) *
    max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) - M'.conformingCount s aHat) 0)]
    with ω hω
  rw [hω]
  simp_rw [mul_left_comm _ (1 / (N : ℝ))]
  rw [← Finset.mul_sum]
  exact M.expected_pos_focusCount_sub_conformingCount_le hAss (ω t).1

end MajorityConformity

/-! ### 4. Lemmas `lem:focus set drift`, `lem:non-shrinking`, and `lem:coverage` -/

section FocusDriftNonShrinkingCoverage

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
  {N K : ℕ} [NeZero N] [NeZero K]

private noncomputable def armNextPMF (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' : S ↦ ENNReal.ofReal (M.kernel i s a s')) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun s' _ ↦ M.kernel_nonneg i s a s'),
      M.kernel_sum_eq_one, ENNReal.ofReal_one]

private lemma armNextPMF_toReal (M : WCMDP S A N K) (i : Fin N) (s : S) (a : A) (s' : S) :
    (armNextPMF M i s a s').toReal = M.kernel i s a s' := by
  rw [armNextPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal (M.kernel_nonneg i s a s')]

private noncomputable def armMarkovNextPMF (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (i : Fin N) : PMF S :=
  (M.singleArmPolicy y hy i (s i)).bind fun a ↦ armNextPMF M i (s i) a

private lemma armMarkovNextPMF_toReal (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s : Fin N → S) (i : Fin N) (s' : S) :
    (armMarkovNextPMF M y hy s i s').toReal = M.armTransitionMatrix y hy i (s i) s' := by
  rw [armMarkovNextPMF, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top
      ((M.singleArmPolicy y hy i (s i)).apply_ne_top a) ((armNextPMF M i (s i) a).apply_ne_top s')),
    M.armTransitionMatrix_apply y hy i (s i) s']
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [ENNReal.toReal_mul, armNextPMF_toReal, mul_comm]

private lemma nextStatePMF_eq_prodPMF (M : WCMDP S A N K) (s : Fin N → S) (a : Fin N → A) :
    M.nextStatePMF s a = prodPMF (fun i : Fin N ↦ armNextPMF M i (s i) (a i)) := by
  ext s'
  simp [nextStatePMF_apply, prodPMF_apply, armNextPMF, PMF.ofFintype_apply]

private lemma prodPMF_armMarkovNextPMF_toReal (M : WCMDP S A N K) (y : Fin N → S → A → ℝ)
    (hy : M.IsLPFeasible y) (s s' : Fin N → S) :
    (prodPMF (armMarkovNextPMF M y hy s) s').toReal =
      ∑ aHat : Fin N → A, (M.idealActionPMF y hy s aHat).toReal *
        (M.nextStatePMF s aHat s').toReal := by
  rw [prodPMF_toReal, idealActionPMF_def]
  simp_rw [prodPMF_toReal, nextStatePMF_toReal, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i a ↦ (M.singleArmPolicy y hy i (s i) a).toReal *
    M.kernel i (s i) a (s' i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [armMarkovNextPMF, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top
      ((M.singleArmPolicy y hy i (s i)).apply_ne_top a)
      ((armNextPMF M i (s i) a).apply_ne_top (s' i)))]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [ENNReal.toReal_mul, armNextPMF_toReal]

private noncomputable def coupledPairPMF (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A)
    (i : Fin N) : PMF (S × S) :=
  if i.1 < M.conformingCount s aHat then
    (armNextPMF M i (s i) (aHat i)).map fun u ↦ (u, u)
  else
    PMF.ofFintype (fun p : S × S ↦
      armNextPMF M i (s i) (M.idTruncate s aHat i) p.1 *
        armNextPMF M i (s i) (aHat i) p.2) <| by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,
        (tsum_fintype _).symm.trans (armNextPMF M i (s i) (aHat i)).tsum_coe, mul_one]
      exact (tsum_fintype _).symm.trans (armNextPMF M i (s i) (M.idTruncate s aHat i)).tsum_coe

private lemma coupledPairPMF_fst_sum (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A)
    (i : Fin N) (u : S) :
    (∑ v : S, (coupledPairPMF M s aHat i (u, v)).toReal) =
      (armNextPMF M i (s i) (M.idTruncate s aHat i) u).toReal := by
  dsimp only [coupledPairPMF]
  split_ifs with hi
  · simp only [idTruncate_apply, hi, ↓reduceIte]
    have hterm : ∀ v : S,
        (((armNextPMF M i (s i) (aHat i)).map fun w ↦ (w, w)) (u, v)).toReal =
          if v = u then (armNextPMF M i (s i) (aHat i) u).toReal else 0 := fun v ↦ by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hv : v = u
      · rw [hv, Finset.sum_eq_single u
          (fun w _ hw ↦ by simp [Prod.mk.injEq, hw.symm])
          (fun hmem ↦ absurd (Finset.mem_univ u) hmem)]
        simp
      · rw [Finset.sum_eq_zero (fun w _ ↦ by
          split_ifs with heq
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact absurd rfl hv
          · rfl), ENNReal.toReal_zero]
        simp [hv]
    simp_rw [hterm]
    simp
  · simp_rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ← Finset.mul_sum, sum_pmf_toReal, mul_one]

private lemma coupledPairPMF_snd_sum (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A)
    (i : Fin N) (v : S) :
    (∑ u : S, (coupledPairPMF M s aHat i (u, v)).toReal) =
      (armNextPMF M i (s i) (aHat i) v).toReal := by
  dsimp only [coupledPairPMF]
  split_ifs with hi
  · have hterm : ∀ u : S,
        (((armNextPMF M i (s i) (aHat i)).map fun w ↦ (w, w)) (u, v)).toReal =
          if u = v then (armNextPMF M i (s i) (aHat i) v).toReal else 0 := fun u ↦ by
      rw [PMF.map_apply, tsum_fintype]
      by_cases hu : u = v
      · rw [hu, Finset.sum_eq_single v
          (fun w _ hw ↦ by simp [Prod.mk.injEq, hw.symm])
          (fun hmem ↦ absurd (Finset.mem_univ v) hmem)]
        simp
      · rw [Finset.sum_eq_zero (fun w _ ↦ by
          split_ifs with heq
          · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact absurd rfl hu
          · rfl), ENNReal.toReal_zero]
        simp [hu]
    simp_rw [hterm]
    simp
  · simp_rw [PMF.ofFintype_apply, ENNReal.toReal_mul, ← Finset.sum_mul, sum_pmf_toReal, one_mul]

private lemma coupledPairPMF_agree_of_ne_zero (M : WCMDP S A N K) (s : Fin N → S)
    (aHat : Fin N → A) {i : Fin N} (hi : i.1 < M.conformingCount s aHat) {p : S × S}
    (hp : (coupledPairPMF M s aHat i p).toReal ≠ 0) : p.1 = p.2 := by
  dsimp only [coupledPairPMF] at hp
  simp only [hi, ↓reduceIte, PMF.map_apply, tsum_fintype] at hp
  by_contra hne
  rw [Finset.sum_eq_zero (fun b _ ↦ by
    split_ifs with heq
    · exact absurd (by rw [heq]) hne
    · rfl), ENNReal.toReal_zero] at hp
  exact hp rfl

private lemma sum_coupledProd_fst (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A)
    (f : (Fin N → S) → ℝ) :
    (∑ p : Fin N → S × S, (prodPMF (coupledPairPMF M s aHat) p).toReal * f (fun i ↦ (p i).1)) =
      ∑ s₁ : Fin N → S, (M.nextStatePMF s (M.idTruncate s aHat) s₁).toReal * f s₁ := by
  let e : (Fin N → S × S) ≃ (Fin N → S) × (Fin N → S) :=
    { toFun := fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
      invFun := fun q i ↦ (q.1 i, q.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  have he : ∀ s₁ s₂ : Fin N → S,
      (fun i ↦ ((e.symm (s₁, s₂)) i).1) = s₁ := fun _ _ ↦ rfl
  have hprod : ∀ s₁ s₂ : Fin N → S,
      (prodPMF (coupledPairPMF M s aHat) (e.symm (s₁, s₂))).toReal =
        ∏ i : Fin N, (coupledPairPMF M s aHat i (s₁ i, s₂ i)).toReal := fun s₁ s₂ ↦ by
    rw [prodPMF_toReal]
    rfl
  simp_rw [he, hprod, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ _ ↦ ?_
  congr 1
  rw [← Fintype.prod_sum (fun i v ↦ (coupledPairPMF M s aHat i (s₁ i, v)).toReal)]
  simp_rw [coupledPairPMF_fst_sum, nextStatePMF_eq_prodPMF, prodPMF_toReal]

private lemma sum_coupledProd_snd (M : WCMDP S A N K) (s : Fin N → S) (aHat : Fin N → A)
    (f : (Fin N → S) → ℝ) :
    (∑ p : Fin N → S × S, (prodPMF (coupledPairPMF M s aHat) p).toReal * f (fun i ↦ (p i).2)) =
      ∑ s₂ : Fin N → S, (M.nextStatePMF s aHat s₂).toReal * f s₂ := by
  let e : (Fin N → S × S) ≃ (Fin N → S) × (Fin N → S) :=
    { toFun := fun p ↦ (fun i ↦ (p i).1, fun i ↦ (p i).2)
      invFun := fun q i ↦ (q.1 i, q.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
  have he : ∀ s₁ s₂ : Fin N → S,
      (fun i ↦ ((e.symm (s₁, s₂)) i).2) = s₂ := fun _ _ ↦ rfl
  have hprod : ∀ s₁ s₂ : Fin N → S,
      (prodPMF (coupledPairPMF M s aHat) (e.symm (s₁, s₂))).toReal =
        ∏ i : Fin N, (coupledPairPMF M s aHat i (s₁ i, s₂ i)).toReal := fun s₁ s₂ ↦ by
    rw [prodPMF_toReal]
    rfl
  simp_rw [he, hprod, ← Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
  congr 1
  rw [← Fintype.prod_sum (fun i u ↦ (coupledPairPMF M s aHat i (u, s₂ i)).toReal)]
  simp_rw [coupledPairPMF_snd_sum, nextStatePMF_eq_prodPMF, prodPMF_toReal]

lemma expected_focus_set_drift_state (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) :
    (∑ aHat : Fin N → A,
        ((M.reassigned y hy).idealActionPMF (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy) s aHat).toReal *
      ∑ s' : Fin N → S,
        ((M.reassigned y hy).nextStatePMF s
          ((M.reassigned y hy).idTruncate s aHat) s').toReal *
        max ((M.reassigned y hy).idSubsetLyapunovCount (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s')
            ((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
              (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s)) -
          gammaMix τ * (M.reassigned y hy).idSubsetLyapunovCount (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s)
            ((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
              (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s))) 0) ≤
      (2 + M.kConf) * M.lyapunovDriftConst τ * Real.sqrt N := by
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  set n := M'.focusCount y' hy' τ (stateIndicator s)
  have hAss' := hAss.reindex (M.reassignPerm y hy)
  have hn_le : n ≤ N := M'.focusCount_le y' hy' τ (stateIndicator s)
  let Φ : (Fin N → S) → ℝ := fun u ↦
    max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator u) n -
      gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0
  have hcouple_term : ∀ aHat : Fin N → A,
      (∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal * Φ s') ≤
      (∑ s₂ : Fin N → S, (M'.nextStatePMF s aHat s₂).toReal * Φ s₂) +
        M.lyapunovDriftConst τ * max ((n : ℝ) - M'.conformingCount s aHat) 0 := by
    intro aHat
    rw [← sum_coupledProd_fst M' s aHat Φ, ← sum_coupledProd_snd M' s aHat Φ]
    have hprod_sum :
        (∑ p : Fin N → S × S, (prodPMF (coupledPairPMF M' s aHat) p).toReal *
          Φ (fun i ↦ (p i).2)) +
        M.lyapunovDriftConst τ * max ((n : ℝ) - M'.conformingCount s aHat) 0 =
        ∑ p : Fin N → S × S, (prodPMF (coupledPairPMF M' s aHat) p).toReal *
          (Φ (fun i ↦ (p i).2) +
            M.lyapunovDriftConst τ * max ((n : ℝ) - M'.conformingCount s aHat) 0) := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_prodPMF_one, one_mul]
    rw [hprod_sum]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hp0 : (prodPMF (coupledPairPMF M' s aHat) p).toReal = 0
    · rw [hp0, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
      have hagree : ∀ i : Fin N, i.1 < M'.conformingCount s aHat → (p i).1 = (p i).2 := by
        intro i hi
        refine coupledPairPMF_agree_of_ne_zero M' s aHat hi fun h0 ↦ hp0 ?_
        rw [prodPMF_toReal]
        exact Finset.prod_eq_zero (Finset.mem_univ i) h0
      have hpert := M'.idSubsetLyapunovCount_stateIndicator_sub_le hAss'
        (fun i ↦ (p i).1) (fun i ↦ (p i).2) hn_le hagree
      have hLip_le : M'.lyapunovLipschitzConst τ ≤ M.lyapunovDriftConst τ := by
        rw [← M.reindex_lyapunovDriftConst (M.reassignPerm y hy) τ]
        exact M'.lyapunovLipschitzConst_le_lyapunovDriftConst hAss'.tau_pos
      have hcast_le : ((n - M'.conformingCount s aHat : ℕ) : ℝ) ≤
          max ((n : ℝ) - M'.conformingCount s aHat) 0 := by
        by_cases hle : M'.conformingCount s aHat ≤ n
        · rw [Nat.cast_sub hle]; exact le_max_left _ _
        · rw [Nat.sub_eq_zero_of_le (not_le.mp hle).le, Nat.cast_zero]; exact le_max_right _ _
      have hpert' : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator fun i ↦ (p i).1) n -
          M'.idSubsetLyapunovCount y' hy' τ (stateIndicator fun i ↦ (p i).2) n ≤
          M.lyapunovDriftConst τ * max ((n : ℝ) - M'.conformingCount s aHat) 0 :=
        hpert.trans (mul_le_mul hLip_le hcast_le (Nat.cast_nonneg _)
          (M.lyapunovDriftConst_nonneg hAss.tau_pos))
      have hpos_rhs : 0 ≤ M.lyapunovDriftConst τ * max ((n : ℝ) - M'.conformingCount s aHat) 0 :=
        mul_nonneg (M.lyapunovDriftConst_nonneg hAss.tau_pos) (le_max_right _ _)
      have hpos_phi2 : 0 ≤ Φ (fun i ↦ (p i).2) := le_max_right _ _
      dsimp only [Φ]
      refine max_le ?_ (add_nonneg hpos_phi2 hpos_rhs)
      linarith [le_max_left (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator fun i ↦ (p i).2) n -
        gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0]
  have hstep1 :
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal * Φ s') ≤
      (∑ s₂ : Fin N → S, (prodPMF (armMarkovNextPMF M' y' hy' s) s₂).toReal * Φ s₂) +
        M.lyapunovDriftConst τ * ∑ aHat : Fin N → A,
          (M'.idealActionPMF y' hy' s aHat).toReal *
            max ((n : ℝ) - M'.conformingCount s aHat) 0 := by
    calc
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal * Φ s')
          ≤ ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
              ((∑ s₂ : Fin N → S, (M'.nextStatePMF s aHat s₂).toReal * Φ s₂) +
                M.lyapunovDriftConst τ * max ((n : ℝ) - M'.conformingCount s aHat) 0) :=
            Finset.sum_le_sum fun aHat _ ↦
              mul_le_mul_of_nonneg_left (hcouple_term aHat) ENNReal.toReal_nonneg
      _ = (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
              ∑ s₂ : Fin N → S, (M'.nextStatePMF s aHat s₂).toReal * Φ s₂) +
            M.lyapunovDriftConst τ * ∑ aHat : Fin N → A,
              (M'.idealActionPMF y' hy' s aHat).toReal *
                max ((n : ℝ) - M'.conformingCount s aHat) 0 := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun aHat _ ↦ by ring
      _ = (∑ s₂ : Fin N → S, (prodPMF (armMarkovNextPMF M' y' hy' s) s₂).toReal * Φ s₂) +
            M.lyapunovDriftConst τ * ∑ aHat : Fin N → A,
              (M'.idealActionPMF y' hy' s aHat).toReal *
                max ((n : ℝ) - M'.conformingCount s aHat) 0 := by
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s₂ _ ↦ ?_
            simp_rw [prodPMF_armMarkovNextPMF_toReal, Finset.sum_mul]
            exact Finset.sum_congr rfl fun aHat _ ↦ by ring
  have hdrift_ideal :
      (∑ s₂ : Fin N → S, (prodPMF (armMarkovNextPMF M' y' hy' s) s₂).toReal * Φ s₂) ≤
        2 * M.lyapunovDriftConst τ * Real.sqrt N := by
    rw [← M.reindex_lyapunovDriftConst (M.reassignPerm y hy) τ]
    exact M'.idSubsetLyapunovCount_drift hAss' s hn_le (armMarkovNextPMF M' y' hy' s)
      fun i _ s' ↦ armMarkovNextPMF_toReal M' y' hy' s i s'
  have hconf_bd :
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          max ((n : ℝ) - M'.conformingCount s aHat) 0) ≤ M.kConf * Real.sqrt N := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    have hexp := M.expected_pos_focusCount_sub_conformingCount_le hAss s
    have hmul := mul_le_mul_of_nonneg_left hexp hNpos.le
    calc
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          max ((n : ℝ) - M'.conformingCount s aHat) 0)
          = (N : ℝ) * ((1 / (N : ℝ)) * ∑ aHat : Fin N → A,
              (M'.idealActionPMF y' hy' s aHat).toReal *
                max ((n : ℝ) - M'.conformingCount s aHat) 0) := by
            rw [← mul_assoc, mul_one_div_cancel hNpos.ne', one_mul]
      _ ≤ (N : ℝ) * (M.kConf / Real.sqrt N) := hmul
      _ = M.kConf * Real.sqrt N := by
            have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
            have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
            rw [mul_div_assoc', div_eq_iff hsqrt_pos.ne']
            calc
              (N : ℝ) * M.kConf = (Real.sqrt N * Real.sqrt N) * M.kConf := by rw [hsq]
              _ = M.kConf * Real.sqrt N * Real.sqrt N := by ring
  have h2 := mul_le_mul_of_nonneg_left hconf_bd (M.lyapunovDriftConst_nonneg hAss.tau_pos)
  linarith

/-- **Lemma `lem:focus set drift` (Drift of $h_{\mathrm{ID}}$ at the current focus set)**:
Under the ID policy on the reassigned WCMDP,
$$\mathbb{E}\big[(h_{\mathrm{ID}}(\bm{X}_{t+1}, m(\bm{X}_t)) -
  \gamma h_{\mathrm{ID}}(\bm{X}_t, m(\bm{X}_t)))^+ \mid \sigma(\bm{X}_t)\big] \le
  (2 + K_{\mathrm{conf}}) C_h \sqrt{N} \quad \text{a.s.}$$ -/
theorem focus_set_drift (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (s₀ : Fin N → S) (t : ℕ) :
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    let μ := M'.idExecLaw y' hy' s₀
    μ[fun ω ↦ max (M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω (t + 1)).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) -
        gammaMix τ * M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1)
          (M'.focusFrac y' hy' τ (stateIndicator (ω t).1))) 0 | stateSigma S A t]
      ≤ᵐ[μ] fun _ ↦ (2 + M.kConf) * M.lyapunovDriftConst τ * Real.sqrt N := by
  intro M' y' hy' μ
  filter_upwards [M'.condExp_idExecLaw_step y' hy' s₀ t (fun s _ s' ↦
    max (M'.idSubsetLyapunov y' hy' τ (stateIndicator s')
          (M'.focusFrac y' hy' τ (stateIndicator s)) -
        gammaMix τ * M'.idSubsetLyapunov y' hy' τ (stateIndicator s)
          (M'.focusFrac y' hy' τ (stateIndicator s))) 0)] with ω hω
  rw [hω]
  simp_rw [M'.idSubsetLyapunov_focusFrac_eq y' hy' τ (stateIndicator (ω t).1)]
  exact M.expected_focus_set_drift_state hAss (ω t).1

private lemma focusCount_sub_next_le_pointwise (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (s s' : Fin N → S) :
    ((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
        (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s) : ℝ) -
      (M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
        (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s') ≤
      (max ((M.reassigned y hy).idSubsetLyapunovCount (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s')
            ((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
              (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s)) -
          (M.reassigned y hy).idSubsetLyapunovCount (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s)
            ((M.reassigned y hy).focusCount (M.reassignedLPSol y hy)
              (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s))) 0 +
        M.reassignIntercept) / M.reassignSlope + 1 := by
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  set n := M'.focusCount y' hy' τ (stateIndicator s)
  set n' : ℕ := M'.focusCount y' hy' τ (stateIndicator s')
  set D : ℝ := max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
    M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0
  have hn_le : n ≤ N := M'.focusCount_le y' hy' τ (stateIndicator s)
  have hD_nn : 0 ≤ D := le_max_right _ _
  have hslope_pos : 0 < M.reassignSlope := M.reassignSlope_pos
  set kNat : ℕ := Nat.ceil ((D + M.reassignIntercept) / M.reassignSlope)
  have hkNat_ge : (D + M.reassignIntercept) / M.reassignSlope ≤ (kNat : ℝ) := Nat.le_ceil _
  have hkNat_lt : (kNat : ℝ) < (D + M.reassignIntercept) / M.reassignSlope + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (add_nonneg hD_nn M.reassignIntercept_pos.le) hslope_pos.le)
  by_cases hn_le_k : n ≤ kNat
  · have h1 : (n : ℝ) ≤ kNat := Nat.cast_le.mpr hn_le_k
    have h2 : (0 : ℝ) ≤ (n' : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [not_le] at hn_le_k
    set mBar : ℕ := n - kNat
    have hmBar_le_n : mBar ≤ n := Nat.sub_le n kNat
    have hmBar_le_N : mBar ≤ N := hmBar_le_n.trans hn_le
    have hcond : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') mBar ≤
        M'.remainingBudgetMin y' (prefixSet N mBar) := by
      have h_id_mono : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') mBar ≤
          M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n :=
        M'.idSubsetLyapunovCount_mono y' hy' τ (stateIndicator s') hmBar_le_n
      have h_focus := M'.idSubsetLyapunovCount_focusCount_le y' hy' τ (stateIndicator s)
      have h_posC := M.remainingBudgetMin_sub_ge hy hmBar_le_n hn_le
      change M.reassignSlope * ((n : ℝ) - mBar) - M.reassignIntercept ≤
        M'.remainingBudgetMin y' (prefixSet N mBar) - M'.remainingBudgetMin y' (prefixSet N n)
        at h_posC
      have hmn_eq : (n : ℝ) - (mBar : ℝ) = (kNat : ℝ) := by
        have hnat : n - mBar = kNat := Nat.sub_sub_self hn_le_k.le
        rw [← Nat.cast_sub hmBar_le_n, hnat]
      rw [hmn_eq] at h_posC
      have hmul : D + M.reassignIntercept ≤ M.reassignSlope * (kNat : ℝ) := by
        rw [← div_le_iff₀' hslope_pos]; exact hkNat_ge
      have hD_ge := le_max_left (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0
      linarith
    have hmBar_le_n' : mBar ≤ n' :=
      (M'.le_focusCount_iff y' hy' τ (stateIndicator s') hmBar_le_N).mpr hcond
    have hsub : (n : ℝ) - n' ≤ (n : ℝ) - mBar := sub_le_sub_left (Nat.cast_le.mpr hmBar_le_n') _
    have hmn_eq : (n : ℝ) - (mBar : ℝ) = (kNat : ℝ) := by
      have hnat : n - mBar = kNat := Nat.sub_sub_self hn_le_k.le
      rw [← Nat.cast_sub hmBar_le_n, hnat]
    linarith

lemma expected_pos_focusFrac_sub_next_state (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) :
    (∑ aHat : Fin N → A,
        ((M.reassigned y hy).idealActionPMF (M.reassignedLPSol y hy)
          (M.isLPFeasible_reassignedLPSol y hy) s aHat).toReal *
      ∑ s' : Fin N → S,
        ((M.reassigned y hy).nextStatePMF s
          ((M.reassigned y hy).idTruncate s aHat) s').toReal *
        max ((M.reassigned y hy).focusFrac (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s) -
          (M.reassigned y hy).focusFrac (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s')) 0) ≤
      M.kMono τ / Real.sqrt N := by
  set M' := M.reassigned y hy
  set y' := M.reassignedLPSol y hy
  set hy' := M.isLPFeasible_reassignedLPSol y hy
  set n := M'.focusCount y' hy' τ (stateIndicator s)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hZ_le_N :
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
          max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0) ≤ (N : ℝ) := by
    calc
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0)
          ≤ ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
              ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal * (N : ℝ) := by
            refine Finset.sum_le_sum fun aHat _ ↦ mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun s' _ ↦
                mul_le_mul_of_nonneg_left (max_le ?_ (Nat.cast_nonneg N)) ENNReal.toReal_nonneg)
              ENNReal.toReal_nonneg
            have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (M'.focusCount_le y' hy' τ (stateIndicator s))
            linarith [Nat.cast_nonneg (α := ℝ) (M'.focusCount y' hy' τ (stateIndicator s'))]
      _ = (N : ℝ) := by
            simp_rw [← Finset.sum_mul, sum_pmf_toReal, one_mul, ← Finset.sum_mul,
              M'.sum_idealActionPMF_one y' hy' s, one_mul]
  have hdrift := M.expected_focus_set_drift_state hAss s
  have hdiff_le : ∀ s' : Fin N → S,
      max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 ≤
      max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
        gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 := fun s' ↦ by
    refine max_le ?_ (le_max_right _ _)
    have hγ : gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n ≤
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n :=
      mul_le_of_le_one_left (M'.idSubsetLyapunovCount_nonneg y' hy' τ (stateIndicator s) n)
        (gammaMix_lt_one hAss.tau_pos).le
    exact (sub_le_sub_left hγ _).trans (le_max_left _ _)
  have hZ_bound :
      (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
          max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0) ≤
      ((2 + M.kConf) * M.lyapunovDriftConst τ / M.reassignSlope) * Real.sqrt N +
        (M.reassignIntercept / M.reassignSlope) + 1 := by
    have h1 :
        (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0) ≤
        ∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            ((max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
              gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 +
              M.reassignIntercept) / M.reassignSlope + 1) := by
      refine Finset.sum_le_sum fun aHat _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun s' _ ↦
          mul_le_mul_of_nonneg_left (max_le ?_ ?_) ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg
      · exact (M.focusCount_sub_next_le_pointwise s s').trans
          (add_le_add (div_le_div_of_nonneg_right
            (add_le_add (hdiff_le s') le_rfl) M.reassignSlope_pos.le) le_rfl)
      · have h0 := M.reassignIntercept_pos.le
        have h1s := M.reassignSlope_pos.le
        have h2 : 0 ≤ max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
            gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 :=
          le_max_right _ _
        positivity
    have hinner : ∀ aHat : Fin N → A,
        (∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
          ((max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
            gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 +
            M.reassignIntercept) / M.reassignSlope + 1)) =
        (1 / M.reassignSlope) *
          (∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
              gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0) +
          (M.reassignIntercept / M.reassignSlope + 1) := fun aHat ↦ by
      have hterm : ∀ s' : Fin N → S,
          (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            ((max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
              gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 +
              M.reassignIntercept) / M.reassignSlope + 1) =
          (1 / M.reassignSlope) *
            ((M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
              max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
                gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0) +
          (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            (M.reassignIntercept / M.reassignSlope + 1) := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        sum_pmf_toReal, one_mul]
    have hsplit :
        (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
          ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
            ((max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
              gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0 +
              M.reassignIntercept) / M.reassignSlope + 1)) =
        (1 / M.reassignSlope) *
          (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
            ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
              max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
                gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0) +
          (M.reassignIntercept / M.reassignSlope + 1) := by
      have hterm : ∀ aHat : Fin N → A,
          (M'.idealActionPMF y' hy' s aHat).toReal *
            ((1 / M.reassignSlope) *
              (∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
                max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
                  gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0) +
              (M.reassignIntercept / M.reassignSlope + 1)) =
          (1 / M.reassignSlope) * ((M'.idealActionPMF y' hy' s aHat).toReal *
            ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
              max (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s') n -
                gammaMix τ * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n) 0) +
          (M'.idealActionPMF y' hy' s aHat).toReal *
            (M.reassignIntercept / M.reassignSlope + 1) := fun _ ↦ by ring
      simp_rw [hinner, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        M'.sum_idealActionPMF_one y' hy' s, one_mul]
    have hm := mul_le_mul_of_nonneg_left hdrift (one_div_nonneg.mpr M.reassignSlope_pos.le)
    have hcoeff : (1 / M.reassignSlope) * ((2 + M.kConf) * M.lyapunovDriftConst τ * Real.sqrt N) =
        ((2 + M.kConf) * M.lyapunovDriftConst τ / M.reassignSlope) * Real.sqrt N := by ring
    linarith
  have hA : 0 ≤ (2 + M.kConf) * M.lyapunovDriftConst τ / M.reassignSlope :=
    div_nonneg (mul_nonneg (by linarith [M.kConf_pos]) (M.lyapunovDriftConst_nonneg hAss.tau_pos))
      M.reassignSlope_pos.le
  have hZ := absorb_rounding_one hA M.two_le_reassignIntercept_div_reassignSlope hZ_le_N hZ_bound
  have hconst : (2 + M.kConf) * M.lyapunovDriftConst τ / M.reassignSlope +
      M.reassignIntercept / M.reassignSlope = M.kMono τ := by
    rw [kMono_def, add_div]
  rw [hconst] at hZ
  have hfrac_rew : ∀ s' : Fin N → S,
      max (M'.focusFrac y' hy' τ (stateIndicator s) -
        M'.focusFrac y' hy' τ (stateIndicator s')) 0 =
      (1 / (N : ℝ)) * max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0 := fun s' ↦ by
    change max (M'.focusFrac y' hy' τ (stateIndicator s) -
        M'.focusFrac y' hy' τ (stateIndicator s')) 0 =
      (1 / (N : ℝ)) * max ((M'.focusCount y' hy' τ (stateIndicator s) : ℝ) -
        M'.focusCount y' hy' τ (stateIndicator s')) 0
    rw [focusFrac_def, focusFrac_def, ← sub_div, div_eq_mul_inv, mul_comm _ (N : ℝ)⁻¹, ← one_div,
      ← mul_zero (1 / (N : ℝ)), ← mul_max_of_nonneg _ _ (one_div_nonneg.mpr hNpos.le), mul_zero]
  have hLHS :
      (∑ aHat : Fin N → A,
          ((M.reassigned y hy).idealActionPMF (M.reassignedLPSol y hy)
            (M.isLPFeasible_reassignedLPSol y hy) s aHat).toReal *
        ∑ s' : Fin N → S,
          ((M.reassigned y hy).nextStatePMF s
            ((M.reassigned y hy).idTruncate s aHat) s').toReal *
          max ((M.reassigned y hy).focusFrac (M.reassignedLPSol y hy)
              (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s) -
            (M.reassigned y hy).focusFrac (M.reassignedLPSol y hy)
              (M.isLPFeasible_reassignedLPSol y hy) τ (stateIndicator s')) 0) =
      (1 / (N : ℝ)) * (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
          max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0) := by
    change (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
          max (M'.focusFrac y' hy' τ (stateIndicator s) -
            M'.focusFrac y' hy' τ (stateIndicator s')) 0) = _
    symm
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun aHat _ ↦ ?_
    rw [mul_left_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun s' _ ↦ ?_)
    rw [mul_left_comm, ← hfrac_rew s']
  rw [hLHS]
  have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  calc
    (1 / (N : ℝ)) * (∑ aHat : Fin N → A, (M'.idealActionPMF y' hy' s aHat).toReal *
        ∑ s' : Fin N → S, (M'.nextStatePMF s (M'.idTruncate s aHat) s').toReal *
          max ((n : ℝ) - M'.focusCount y' hy' τ (stateIndicator s')) 0)
        ≤ (1 / (N : ℝ)) * (M.kMono τ * Real.sqrt N) :=
          mul_le_mul_of_nonneg_left hZ (one_div_nonneg.mpr hNpos.le)
    _ = M.kMono τ / Real.sqrt N := by
          have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
          rw [eq_div_iff hsqrt_pos.ne']
          calc
            (1 / (N : ℝ)) * (M.kMono τ * Real.sqrt N) * Real.sqrt N
                = (1 / (N : ℝ)) * M.kMono τ * (Real.sqrt N * Real.sqrt N) := by ring
            _ = (1 / (N : ℝ)) * M.kMono τ * N := by rw [hsq]
            _ = M.kMono τ := by rw [one_div, mul_right_comm, inv_mul_cancel₀ hNpos.ne', one_mul]

/-- **Lemma `lem:non-shrinking` (Almost non-shrinking of the focus set)**:
Under the ID policy on the reassigned WCMDP,
$$\mathbb{E}\big[(m(\bm{X}_t) - m(\bm{X}_{t+1}))^+ \mid \sigma(\bm{X}_t)\big] \le
\frac{K_{\mathrm{mono}}}{\sqrt{N}} \quad \text{a.s.}$$ -/
theorem non_shrinking (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (s₀ : Fin N → S) (t : ℕ) :
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    let μ := M'.idExecLaw y' hy' s₀
    μ[fun ω ↦ max (M'.focusFrac y' hy' τ (stateIndicator (ω t).1) -
        M'.focusFrac y' hy' τ (stateIndicator (ω (t + 1)).1)) 0 | stateSigma S A t]
      ≤ᵐ[μ] fun _ ↦ M.kMono τ / Real.sqrt N := by
  intro M' y' hy' μ
  filter_upwards [M'.condExp_idExecLaw_step y' hy' s₀ t (fun s _ s' ↦
    max (M'.focusFrac y' hy' τ (stateIndicator s) -
      M'.focusFrac y' hy' τ (stateIndicator s')) 0)] with ω hω
  rw [hω]
  exact M.expected_pos_focusFrac_sub_next_state hAss (ω t).1

/-- **Lemma `lem:coverage` (Sufficient coverage, pointwise on system states)**:
For every state profile `s : Fin N → S`, on the reassigned WCMDP,
$$1 - m(\bm{s}) \le \frac{1}{\eta_c N} h_{\mathrm{ID}}(\bm{s}, m(\bm{s})) +
\frac{K_{\mathrm{cov}}}{N}.$$ -/
theorem coverage_pointwise (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    (s : Fin N → S) :
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    1 - M'.focusFrac y' hy' τ (stateIndicator s) ≤
      (1 / (M.reassignSlope * N)) *
        M'.idSubsetLyapunov y' hy' τ (stateIndicator s)
          (M'.focusFrac y' hy' τ (stateIndicator s)) +
      M.kCov τ / N := by
  intro M' y' hy'
  have hAss' := hAss.reindex (M.reassignPerm y hy)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hslope_pos : 0 < M.reassignSlope := M.reassignSlope_pos
  set n := M'.focusCount y' hy' τ (stateIndicator s)
  rw [M'.idSubsetLyapunov_focusFrac_eq y' hy' τ (stateIndicator s), focusFrac_def]
  rcases Nat.eq_or_lt_of_le (M'.focusCount_le y' hy' τ (stateIndicator s)) with hN_eq | hlt
  · have h1 : 1 - (n : ℝ) / N = 0 := by rw [show n = N from hN_eq, div_self hNpos.ne', sub_self]
    rw [h1]
    have hhid := M'.idSubsetLyapunovCount_nonneg y' hy' τ (stateIndicator s) n
    have hkcov := (M.kCov_pos hAss.tau_pos).le
    positivity
  · have hn1_le : n + 1 ≤ N := hlt
    have hlt_bud := M'.focusCount_succ_lt y' hy' τ (stateIndicator s) hlt
    have hlip := M'.idSubsetLyapunovCount_sub_le hAss' (isSystemStateDist_stateIndicator s)
      hn1_le (M'.focusCount_le y' hy' τ (stateIndicator s))
    have hlip' : M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) (n + 1) ≤
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n + M.lyapunovLipschitzConst τ := by
      have h1 := (abs_le.mp hlip).2
      rw [M.reindex_lyapunovLipschitzConst] at h1
      have hcast : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
      rw [hcast, abs_of_pos one_pos, mul_one] at h1
      linarith
    have hposC := M.remainingBudgetMin_sub_ge hy hn1_le (le_rfl : N ≤ N)
    change M.reassignSlope * ((N : ℝ) - ((n + 1 : ℕ) : ℝ)) - M.reassignIntercept ≤
      M'.remainingBudgetMin y' (prefixSet N (n + 1)) - M'.remainingBudgetMin y' (prefixSet N N)
      at hposC
    have hremN_nn : 0 ≤ M'.remainingBudgetMin y' (prefixSet N N) :=
      M'.remainingBudgetMin_nonneg hy' (prefixSet N N)
    have hmain : M.reassignSlope * ((N : ℝ) - n) ≤
        M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n +
          (M.reassignSlope + M.reassignIntercept + M.lyapunovLipschitzConst τ) := by
      have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := Nat.cast_succ n
      rw [hcast] at hposC
      linarith
    have hden_pos : 0 < M.reassignSlope * N := mul_pos hslope_pos hNpos
    have hdiv := div_le_div_of_nonneg_right hmain hden_pos.le
    calc
      1 - (n : ℝ) / N = (M.reassignSlope * ((N : ℝ) - n)) / (M.reassignSlope * N) := by
          field_simp [hslope_pos.ne', hNpos.ne']
      _ ≤ (M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n +
            (M.reassignSlope + M.reassignIntercept + M.lyapunovLipschitzConst τ)) /
            (M.reassignSlope * N) := hdiv
      _ = (1 / (M.reassignSlope * N)) * M'.idSubsetLyapunovCount y' hy' τ (stateIndicator s) n +
            M.kCov τ / N := by
          rw [kCov_def]; field_simp [hslope_pos.ne', hNpos.ne']

/-- **Lemma `lem:coverage` (Sufficient coverage, almost surely along `idExecLaw`)**:
$$1 - m(\bm{X}_t) \le \frac{1}{\eta_c N} h_{\mathrm{ID}}(\bm{X}_t, m(\bm{X}_t)) +
\frac{K_{\mathrm{cov}}}{N} \quad \text{a.s.}$$ -/
theorem coverage (M : WCMDP S A N K) {y : Fin N → S → A → ℝ}
    {hy : M.IsLPFeasible y} {τ : ℕ} (hAss : M.IsUniformlyMixingUnichain y hy τ)
    [MeasurableSpace S] [DiscreteMeasurableSpace S]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (s₀ : Fin N → S) (t : ℕ) :
    let M' := M.reassigned y hy
    let y' := M.reassignedLPSol y hy
    let hy' := M.isLPFeasible_reassignedLPSol y hy
    ∀ᵐ ω ∂M'.idExecLaw y' hy' s₀,
      1 - M'.focusFrac y' hy' τ (stateIndicator (ω t).1) ≤
        (1 / (M.reassignSlope * N)) *
          M'.idSubsetLyapunov y' hy' τ (stateIndicator (ω t).1)
            (M'.focusFrac y' hy' τ (stateIndicator (ω t).1)) +
        M.kCov τ / N :=
  .of_forall fun ω ↦ M.coverage_pointwise hAss (ω t).1

end FocusDriftNonShrinkingCoverage

end WCMDP

end Papers.arxiv_2502_06072
