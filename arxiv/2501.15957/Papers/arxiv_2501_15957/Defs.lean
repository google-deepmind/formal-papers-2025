module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Zhu, Yuan Zhang, Joschka Boedecker,
   "Inverse Reinforcement Learning via Convex Optimization", arXiv:2501.15957 (v2),
   https://arxiv.org/abs/2501.15957v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.DobrushinSpan
public import PaperLib.Optimization.Minimax.OrthantL1Decomposition.Basic
public import PaperLib.Probability.Decision.MarkovDecisionProcess.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.Analysis.Convex.Function
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.Compact

/-!
# Convex Inverse Reinforcement Learning: MDP Foundations and Problem Formulation

Formalizes Sections 2.1 and 2.2 of Hao Zhu, Yuan Zhang, and Joschka Boedecker,
*Inverse Reinforcement Learning via Convex Optimization* (`arXiv:2501.15957v2`):

1. **Discounted MDP value equation and `PMF` bridge**: invertibility of `I - γ • P aStar` for
   row-stochastic `P aStar` and `|γ| < 1`, unique value vector `mdpValue P aStar γ r`, and
   identification with `ProbabilityTheory.policyValue`.
2. **Bellman optimality equivalence and policy-action reindexing**: arbitrary deterministic
   policies `π : S → A` reduce to a constant action `aStar` by row-wise action permutation, and
   `π(s) = aStar ∈ argmax_a (P_a *ᵥ v)_s` is equivalent to `(P aStar - P a) *ᵥ v ≥ 0` for all
   `a ≠ aStar` (and to `ProbabilityTheory.IsGreedyPolicy` / `policyValue = optValue` for
   `0 < γ < 1`).
3. **CIRL feasible sets and objectives**: `cirlFeasibleSet`, `cirlNonnegFeasibleSet`, feasibility of
   zero and constant reward vectors, convexity and compactness of the feasible set, margin objective
   `cirlMarginObj` (`J(r)`), regularized objective `cirlObj` (`J(r) + λ ‖r‖₁`), convexity,
   continuity, positive homogeneity, and global minimizer existence.

## Main declarations

* `Papers.arxiv_2501_15957.isUnit_one_sub_smul_of_mem_rowStochastic`,
  `Papers.arxiv_2501_15957.mdpValue`, `Papers.arxiv_2501_15957.eq_mdpValue_iff_bellman`,
  `Papers.arxiv_2501_15957.toPMF`, `Papers.arxiv_2501_15957.policyValue_toPMF_eq_mdpValue`.
* `Papers.arxiv_2501_15957.reindexPolicyP`,
  `Papers.arxiv_2501_15957.bellmanOptimal_tfae`,
  `Papers.arxiv_2501_15957.bellmanOptimal_iff_policyValue_eq_optValue`.
* `Papers.arxiv_2501_15957.cirlFeasibleSet`,
  `Papers.arxiv_2501_15957.cirlNonnegFeasibleSet`,
  `Papers.arxiv_2501_15957.const_mem_cirlFeasibleSet`,
  `Papers.arxiv_2501_15957.isCompact_cirlFeasibleSet`,
  `Papers.arxiv_2501_15957.cirlMarginObj`, `Papers.arxiv_2501_15957.cirlObj`,
  `Papers.arxiv_2501_15957.convexOn_cirlMarginObj`,
  `Papers.arxiv_2501_15957.convexOn_cirlObj`,
  `Papers.arxiv_2501_15957.exists_isMinOn_cirlObj`.

## Source correspondence

* `main.tex` (`arXiv:2501.15957v2`):
  *  (lines 50–62): finite MDP parameters `(S, A, P, r, γ)`.
  *  (lines 63–117), `\eqref{eq:value_fn}` (lines 69–72),
    `\eqref{eq:opt_cond}` (lines 74–79), `\eqref{prob:cirl_gen}` (lines 86–92),
    `\eqref{prob:cirl_sc}` (lines 107–113), convexity proof (lines 115–116).

## Formalization Notes

None for Sections 2.1–2.2 (`arXiv:2501.15957v2`).
-/

public section

namespace Papers.arxiv_2501_15957

open PaperLib
open scoped BigOperators Matrix

/-! ### 1. Finite MDP transition matrices, resolvent, and value equation -/

section MDPValue

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Invertibility of `I - γ • P` for any row-stochastic matrix `P` and `|γ| < 1`
(including `IsEmpty S` and `Nonempty S`). -/
theorem isUnit_one_sub_smul_of_mem_rowStochastic {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ : |γ| < 1) :
    IsUnit ((1 : Matrix S S ℝ) - γ • P) := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact (Subsingleton.elim ((1 : Matrix S S ℝ) - γ • P) 1).symm ▸ isUnit_one
  · exact Matrix.isUnit_one_sub_smul_of_mem_rowStochastic hP hγ

/-- Invertibility of `I - γ • P` for `P ∈ rowStochastic ℝ S` and `γ ∈ [0, 1)`. -/
theorem isUnit_one_sub_smul_of_nonneg_lt_one {P : Matrix S S ℝ}
    (hP : P ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    IsUnit ((1 : Matrix S S ℝ) - γ • P) :=
  isUnit_one_sub_smul_of_mem_rowStochastic hP (abs_lt.mpr ⟨by linarith, hγ₁⟩)

/-- The discounted value vector `v = (I - γ • P aStar)⁻¹ *ᵥ r` of a constant deterministic
policy `s ↦ aStar` under reward `r : S → ℝ`. -/
noncomputable def mdpValue {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ)
    (r : S → ℝ) : S → ℝ :=
  ((1 : Matrix S S ℝ) - γ • P aStar)⁻¹ *ᵥ r

/-- Definitional formula for `mdpValue`. -/
theorem mdpValue_def {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    mdpValue P aStar γ r = ((1 : Matrix S S ℝ) - γ • P aStar)⁻¹ *ᵥ r := by
  rfl

/-- `mdpValue` at `0` reward vanishes. -/
@[simp, grind =]
theorem mdpValue_zero {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    mdpValue P aStar γ 0 = 0 := by
  simp [mdpValue_def]

/-- Additivity of `mdpValue` in the reward vector. -/
@[simp, grind =]
theorem mdpValue_add {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r₁ r₂ : S → ℝ) :
    mdpValue P aStar γ (r₁ + r₂) = mdpValue P aStar γ r₁ + mdpValue P aStar γ r₂ := by
  simp [mdpValue_def, Matrix.mulVec_add]

/-- Scalar equivariance of `mdpValue` in the reward vector. -/
@[simp, grind =]
theorem mdpValue_smul {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ c : ℝ) (r : S → ℝ) :
    mdpValue P aStar γ (c • r) = c • mdpValue P aStar γ r := by
  simp [mdpValue_def, Matrix.mulVec_smul]

/-- Linearity of `r ↦ mdpValue P aStar γ r` as an `ℝ`-linear map. -/
noncomputable def mdpValueLin {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    (S → ℝ) →ₗ[ℝ] (S → ℝ) :=
  (((1 : Matrix S S ℝ) - γ • P aStar)⁻¹).mulVecLin

/-- Evaluation of `mdpValueLin` agrees with `mdpValue`. -/
@[simp, grind =]
theorem mdpValueLin_apply {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    mdpValueLin P aStar γ r = mdpValue P aStar γ r := by
  rfl

/-- Continuity of `r ↦ mdpValue P aStar γ r` with respect to the product topology on `S → ℝ`. -/
theorem continuous_mdpValue {A : Type*} (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    Continuous (mdpValue P aStar γ) := by
  have heq : mdpValue P aStar γ = fun r : S → ℝ ↦ ((1 : Matrix S S ℝ) - γ • P aStar)⁻¹ *ᵥ r :=
    funext (mdpValue_def P aStar γ)
  rw [heq]
  exact continuous_pi fun i ↦ continuous_finsetSum _ fun j _ ↦
    continuous_const.mul (continuous_apply j)

/-- Bellman evaluation equation `\eqref{eq:value_fn}`: for `P aStar ∈ rowStochastic ℝ S` and
`|γ| < 1`, `v = r + γ • (P aStar *ᵥ v)` if and only if `v = mdpValue P aStar γ r`. -/
theorem eq_mdpValue_iff_bellman {A : Type*} {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ : |γ| < 1)
    (r v : S → ℝ) :
    v = r + γ • (P aStar *ᵥ v) ↔ v = mdpValue P aStar γ r := by
  set M : Matrix S S ℝ := (1 : Matrix S S ℝ) - γ • P aStar
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_one_sub_smul_of_mem_rowStochastic hPa hγ)
  have hMv : ∀ w : S → ℝ, M *ᵥ w = w - γ • (P aStar *ᵥ w) := fun w ↦ by
    simp [M, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  constructor
  · intro hv
    have hEq : M *ᵥ v = r := by
      rw [hMv v]
      exact sub_eq_of_eq_add hv
    rw [mdpValue_def, ← hEq, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · intro hv
    subst hv
    have hEq : M *ᵥ (M⁻¹ *ᵥ r) = r := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
    rw [hMv (M⁻¹ *ᵥ r)] at hEq
    rw [mdpValue_def]
    exact eq_add_of_sub_eq hEq

/-- Value of a constant reward vector `fun _ ↦ c`: `(I - γ • P aStar)⁻¹ *ᵥ (fun _ ↦ c)` is the
constant vector `fun _ ↦ c / (1 - γ)`. -/
theorem mdpValue_const {A : Type*} {P : A → Matrix S S ℝ} {aStar : A}
    (hPa : P aStar ∈ Matrix.rowStochastic ℝ S) {γ : ℝ} (hγ : |γ| < 1) (c : ℝ) :
    mdpValue P aStar γ (fun _ ↦ c) = fun _ ↦ c / (1 - γ) := by
  have h1γ : 1 - γ ≠ 0 := by linarith [(abs_lt.mp hγ).2]
  symm
  refine (eq_mdpValue_iff_bellman hPa hγ _ _).mp ?_
  ext s
  have hrow : (P aStar *ᵥ (fun _ ↦ c / (1 - γ))) s = c / (1 - γ) := by
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
      Matrix.sum_row_of_mem_rowStochastic hPa s, one_mul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hrow]
  field_simp [h1γ]
  ring

end MDPValue

/-! ### 2. Canonical `PMF` kernel bridge and policy reindexing -/

section PMFBridge

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Converts a family of row-stochastic transition matrices `P : A → Matrix S S ℝ` into
Mathlib/TauCeti `PMF` transition distributions `S → A → PMF S`. -/
noncomputable def toPMF (P : A → Matrix S S ℝ) (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S)
    (s : S) (a : A) : PMF S :=
  PMF.ofFintype (fun s' ↦ ENNReal.ofReal (P a s s')) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ Matrix.nonneg_of_mem_rowStochastic (hP a)),
      Matrix.sum_row_of_mem_rowStochastic (hP a), ENNReal.ofReal_one])

/-- Evaluation of `toPMF` recovers the matrix transition probability `(P a s s')`. -/
@[simp, grind =]
theorem toPMF_toReal {P : A → Matrix S S ℝ} (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S)
    (s : S) (a : A) (s' : S) :
    (toPMF P hP s a s').toReal = P a s s' := by
  rw [toPMF, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (Matrix.nonneg_of_mem_rowStochastic (hP a))]

/-- `ProbabilityTheory.bellmanActionVal` on `toPMF` coincides with `r s + γ * (P a *ᵥ v) s`. -/
theorem bellmanActionVal_toPMF_eq {P : A → Matrix S S ℝ}
    (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (r : S → ℝ) (γ : ℝ) (v : S → ℝ)
    (s : S) (a : A) :
    ProbabilityTheory.bellmanActionVal (toPMF P hP) (fun s' _ ↦ r s') γ v s a =
      r s + γ * (P a *ᵥ v) s := by
  simp only [ProbabilityTheory.bellmanActionVal_def, toPMF_toReal, Matrix.mulVec, dotProduct]

/-- For a constant policy `fun _ ↦ aStar` and state-only reward `r`, `ProbabilityTheory.policyValue`
on `toPMF P hP` equals `mdpValue P aStar γ r`. -/
theorem policyValue_toPMF_eq_mdpValue {P : A → Matrix S S ℝ}
    (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (aStar : A) (r : S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.policyValue (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ (fun _ ↦ aStar) =
      mdpValue P aStar γ r := by
  symm
  refine ProbabilityTheory.policyValue_unique (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ _ ?_
  ext s
  have hbell := (eq_mdpValue_iff_bellman (hP aStar) (abs_lt.mpr ⟨by linarith, hγ₁⟩) r
    (mdpValue P aStar γ r)).mpr rfl
  have hrow := congrFun hbell s
  rw [ProbabilityTheory.policyBellmanOp_apply, bellmanActionVal_toPMF_eq]
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hrow.symm

end PMFBridge

section PolicyReindexing

variable {S A : Type*}

/-- Reindexes rows across `{P a}_{a ∈ A}` using `Equiv.swap aStar (π s)` at each state `s` so
that `π(s)` becomes the constant action `aStar` without changing the set of available action
transitions at any state (`main.tex` lines 66–67). -/
def reindexPolicyP [DecidableEq A] (P : A → Matrix S S ℝ) (π : S → A) (aStar : A) :
    A → Matrix S S ℝ :=
  fun a ↦ Matrix.of fun s s' ↦ P (Equiv.swap aStar (π s) a) s s'

/-- Definitional formula for `reindexPolicyP`. -/
theorem reindexPolicyP_def [DecidableEq A] (P : A → Matrix S S ℝ) (π : S → A) (aStar : A) :
    reindexPolicyP P π aStar =
      fun a ↦ Matrix.of fun s s' ↦ P (Equiv.swap aStar (π s) a) s s' := by
  rfl

/-- Entrywise evaluation of `reindexPolicyP`. -/
@[simp, grind =]
theorem reindexPolicyP_apply [DecidableEq A] (P : A → Matrix S S ℝ) (π : S → A) (aStar a : A)
    (s s' : S) :
    reindexPolicyP P π aStar a s s' = P (Equiv.swap aStar (π s) a) s s' := by
  rfl

/-- `reindexPolicyP` preserves row-stochasticity of every action transition matrix. -/
theorem reindexPolicyP_mem_rowStochastic [Fintype S] [DecidableEq S] [DecidableEq A]
    {P : A → Matrix S S ℝ} (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (π : S → A)
    (aStar a : A) :
    reindexPolicyP P π aStar a ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s s' ↦ Matrix.nonneg_of_mem_rowStochastic (hP _), fun s ↦ ?_⟩
  simpa using Matrix.sum_row_of_mem_rowStochastic (hP _) s

/-- Under `reindexPolicyP`, the `aStar`-row at state `s` equals the `π s`-row of `P`. -/
theorem reindexPolicyP_aStar_mulVec [Fintype S] [DecidableEq A] (P : A → Matrix S S ℝ)
    (π : S → A) (aStar : A) (v : S → ℝ) (s : S) :
    (reindexPolicyP P π aStar aStar *ᵥ v) s = (P (π s) *ᵥ v) s := by
  simp [Matrix.mulVec, dotProduct]

/-- Policy optimality for general `π : S → A` reduces equivalently to constant-action `aStar`
optimality for `reindexPolicyP P π aStar` (`main.tex` lines 66–67). -/
theorem policy_bellmanOptimal_iff_reindexPolicyP [Fintype S] [DecidableEq A]
    (P : A → Matrix S S ℝ) (π : S → A) (aStar : A) (v : S → ℝ) :
    (∀ s a, (P a *ᵥ v) s ≤ (P (π s) *ᵥ v) s) ↔
      ∀ s a, (reindexPolicyP P π aStar a *ᵥ v) s ≤ (reindexPolicyP P π aStar aStar *ᵥ v) s := by
  constructor
  · intro h s a
    rw [reindexPolicyP_aStar_mulVec]
    simpa [Matrix.mulVec, dotProduct] using h s (Equiv.swap aStar (π s) a)
  · intro h s a
    have h' := h s (Equiv.swap aStar (π s) a)
    rw [reindexPolicyP_aStar_mulVec] at h'
    simpa [Matrix.mulVec, dotProduct] using h'

/-- Under `0 ≤ γ < 1` and row-stochasticity, the value vector of an arbitrary policy `π` equals
`mdpValue (reindexPolicyP P π aStar) aStar γ r`. -/
theorem policyValue_toPMF_eq_mdpValue_reindexPolicyP [Fintype S] [DecidableEq S] [DecidableEq A]
    {P : A → Matrix S S ℝ} (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (π : S → A) (aStar : A)
    (r : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) :
    ProbabilityTheory.policyValue (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ π =
      mdpValue (reindexPolicyP P π aStar) aStar γ r := by
  symm
  refine ProbabilityTheory.policyValue_unique (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ π ?_
  ext s
  have hPa : reindexPolicyP P π aStar aStar ∈ Matrix.rowStochastic ℝ S :=
    reindexPolicyP_mem_rowStochastic hP π aStar aStar
  have hbell := (eq_mdpValue_iff_bellman hPa (abs_lt.mpr ⟨by linarith, hγ₁⟩) r
    (mdpValue (reindexPolicyP P π aStar) aStar γ r)).mpr rfl
  have hrow := congrFun hbell s
  rw [ProbabilityTheory.policyBellmanOp_apply, bellmanActionVal_toPMF_eq,
    ← reindexPolicyP_aStar_mulVec P π aStar]
  simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hrow.symm

end PolicyReindexing

/-! ### 3. Bellman optimality equivalence (`\eqref{eq:opt_cond}`) -/

section BellmanOptimality

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Core three-way Bellman optimality equivalence `\eqref{eq:opt_cond}` (`main.tex` lines 74–79)
for constant policy `aStar`: `aStar ∈ argmax_a (P_a *ᵥ v)_i` iff `P_a *ᵥ v ≤ P_aStar *ᵥ v` for all
`a ≠ aStar` iff `(P_aStar - P_a) *ᵥ (I - γ P_aStar)⁻¹ r ≥ 0` for all `a ≠ aStar`. -/
theorem bellmanOptimal_tfae (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    List.TFAE
      [∀ i a, (P a *ᵥ mdpValue P aStar γ r) i ≤ (P aStar *ᵥ mdpValue P aStar γ r) i,
       ∀ a, a ≠ aStar → P a *ᵥ mdpValue P aStar γ r ≤ P aStar *ᵥ mdpValue P aStar γ r,
       ∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r] := by
  tfae_have 1 → 2 := fun h a _ i ↦ h i a
  tfae_have 2 → 3 := fun h a ha i ↦ by
    rw [Pi.zero_apply, Matrix.sub_mulVec, Pi.sub_apply, sub_nonneg]
    exact h a ha i
  tfae_have 3 → 1 := fun h i a ↦ by
    by_cases ha : a = aStar
    · subst ha; exact le_rfl
    · have hi := h a ha i
      rw [Pi.zero_apply, Matrix.sub_mulVec, Pi.sub_apply, sub_nonneg] at hi
      exact hi
  tfae_finish

/-- For `0 < γ`, Bellman optimality `\eqref{eq:opt_cond}` is equivalent to
`ProbabilityTheory.IsGreedyPolicy` on the `PMF` MDP. -/
theorem bellmanOptimal_iff_isGreedyPolicy [Fintype A] [Nonempty A] {P : A → Matrix S S ℝ}
    (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (aStar : A) {γ : ℝ} (hγ₀ : 0 < γ)
    (r : S → ℝ) :
    (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ↔
      ProbabilityTheory.IsGreedyPolicy (toPMF P hP) (fun s _ ↦ r s) γ
        (mdpValue P aStar γ r) (fun _ ↦ aStar) := by
  have hiff :
      (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ↔
        ∀ i a, (P a *ᵥ mdpValue P aStar γ r) i ≤ (P aStar *ᵥ mdpValue P aStar γ r) i :=
    (bellmanOptimal_tfae P aStar γ r).out 3 1
  rw [hiff, ProbabilityTheory.isGreedyPolicy_iff_forall]
  refine forall₂_congr fun s a ↦ ?_
  rw [bellmanActionVal_toPMF_eq, bellmanActionVal_toPMF_eq]
  constructor
  · intro h
    exact add_le_add_right (mul_le_mul_of_nonneg_left h hγ₀.le) (r s)
  · intro h
    exact le_of_mul_le_mul_left ((add_le_add_iff_left (r s)).mp h) hγ₀

/-- For `0 ≤ γ < 1`, `IsGreedyPolicy` at `policyValue` is equivalent to attaining `optValue`. -/
theorem isGreedyPolicy_policyValue_iff_eq_optValue [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (aStar : A) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (r : S → ℝ) :
    ProbabilityTheory.IsGreedyPolicy (toPMF P hP) (fun s _ ↦ r s) γ
        (ProbabilityTheory.policyValue (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ (fun _ ↦ aStar))
        (fun _ ↦ aStar) ↔
      ProbabilityTheory.policyValue (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ (fun _ ↦ aStar) =
        ProbabilityTheory.optValue (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ := by
  constructor
  · intro hgreedy
    refine ProbabilityTheory.optValue_unique (toPMF P hP) (fun s _ ↦ r s) hγ₀ hγ₁ ?_
    rw [ProbabilityTheory.isGreedyPolicy_iff] at hgreedy
    rw [← hgreedy, ProbabilityTheory.policyBellmanOp_policyValue]
  · intro heq
    rw [ProbabilityTheory.isGreedyPolicy_iff, ProbabilityTheory.policyBellmanOp_policyValue,
      heq, ProbabilityTheory.optBellmanOp_optValue]

/-- For `0 < γ < 1`, the CIRL Bellman inequality constraints characterize exact MDP optimality
`policyValue = optValue` of the expert policy `fun _ ↦ aStar`. -/
theorem bellmanOptimal_iff_policyValue_eq_optValue [Fintype A] [Nonempty A]
    {P : A → Matrix S S ℝ} (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (aStar : A) {γ : ℝ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (r : S → ℝ) :
    (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ↔
      ProbabilityTheory.policyValue (toPMF P hP) (fun s _ ↦ r s) hγ₀.le hγ₁ (fun _ ↦ aStar) =
        ProbabilityTheory.optValue (toPMF P hP) (fun s _ ↦ r s) hγ₀.le hγ₁ := by
  rw [bellmanOptimal_iff_isGreedyPolicy hP aStar hγ₀ r,
    ← policyValue_toPMF_eq_mdpValue hP aStar r hγ₀.le hγ₁,
    isGreedyPolicy_policyValue_iff_eq_optValue hP aStar hγ₀.le hγ₁ r]

end BellmanOptimality

/-! ### 4. CIRL feasible sets and convex objective -/

section CIRLFormulation

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Nonempty set of non-expert actions `A \ {aStar}` under `[Nontrivial A]`. -/
theorem erase_univ_nonempty [Fintype A] [DecidableEq A] (aStar : A) [Nontrivial A] :
    (Finset.univ.erase aStar).Nonempty :=
  let ⟨b, hb⟩ := exists_ne aStar
  ⟨b, Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩⟩

/-- Feasibility predicate in the symmetric CIRL problem `\eqref{prob:cirl_gen}` /
`\eqref{prob:cirl_sc}` (`main.tex` lines 89–90, 110–111). -/
def cirlFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) : Set (S → ℝ) :=
  {r | (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ∧
    ∀ s, -rMax ≤ r s ∧ r s ≤ rMax}

/-- Definitional equality for `cirlFeasibleSet`. -/
theorem cirlFeasibleSet_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    cirlFeasibleSet P aStar γ rMax =
      {r | (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ∧
        ∀ s, -rMax ≤ r s ∧ r s ≤ rMax} := by
  rfl

/-- Membership characterization for `cirlFeasibleSet`. -/
@[simp, grind =]
theorem mem_cirlFeasibleSet_iff {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ} {r : S → ℝ} :
    r ∈ cirlFeasibleSet P aStar γ rMax ↔
      (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ∧
        ∀ s, -rMax ≤ r s ∧ r s ≤ rMax := by
  rfl

/-- Asymmetric nonnegative box feasible set `0 ≤ r ≤ rMax` noted in `main.tex` line 95 and used
by the auto-tuning routine (`media/lambda_autotune.py` line 28). -/
def cirlNonnegFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) : Set (S → ℝ) :=
  {r | (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ∧
    ∀ s, 0 ≤ r s ∧ r s ≤ rMax}

/-- Definitional equality for `cirlNonnegFeasibleSet`. -/
theorem cirlNonnegFeasibleSet_def (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    cirlNonnegFeasibleSet P aStar γ rMax =
      {r | (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ∧
        ∀ s, 0 ≤ r s ∧ r s ≤ rMax} := by
  rfl

/-- Membership characterization for `cirlNonnegFeasibleSet`. -/
@[simp, grind =]
theorem mem_cirlNonnegFeasibleSet_iff {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ}
    {r : S → ℝ} :
    r ∈ cirlNonnegFeasibleSet P aStar γ rMax ↔
      (∀ a, a ≠ aStar → 0 ≤ (P aStar - P a) *ᵥ mdpValue P aStar γ r) ∧
        ∀ s, 0 ≤ r s ∧ r s ≤ rMax := by
  rfl

/-- For `0 ≤ rMax`, `cirlNonnegFeasibleSet` is a subset of `cirlFeasibleSet`. -/
theorem cirlNonnegFeasibleSet_subset {P : A → Matrix S S ℝ} {aStar : A} {γ rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    cirlNonnegFeasibleSet P aStar γ rMax ⊆ cirlFeasibleSet P aStar γ rMax :=
  fun _ hr ↦ ⟨hr.1, fun s ↦ ⟨by linarith [(hr.2 s).1], (hr.2 s).2⟩⟩

/-- `0` always belongs to `cirlFeasibleSet` whenever `0 ≤ rMax`. -/
theorem zero_mem_cirlFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    (0 : S → ℝ) ∈ cirlFeasibleSet P aStar γ rMax := by
  refine ⟨fun a _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [mdpValue_zero, Matrix.mulVec_zero]
  · simp only [Pi.zero_apply]; exact ⟨by linarith, hrMax⟩

/-- `0` always belongs to `cirlNonnegFeasibleSet` whenever `0 ≤ rMax`. -/
theorem zero_mem_cirlNonnegFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ}
    (hrMax : 0 ≤ rMax) :
    (0 : S → ℝ) ∈ cirlNonnegFeasibleSet P aStar γ rMax :=
  ⟨fun _ _ ↦ by simp [mdpValue_zero, Matrix.mulVec_zero], fun _ ↦ ⟨le_rfl, hrMax⟩⟩

/-- Any constant reward vector `fun _ ↦ c` with `|c| ≤ rMax` lies in `cirlFeasibleSet`
(`main.tex` line 84). -/
theorem const_mem_cirlFeasibleSet {P : A → Matrix S S ℝ}
    (hP : ∀ a, P a ∈ Matrix.rowStochastic ℝ S) (aStar : A) {γ : ℝ} (hγ : |γ| < 1)
    {rMax c : ℝ} (hc : |c| ≤ rMax) :
    (fun _ : S ↦ c) ∈ cirlFeasibleSet P aStar γ rMax := by
  have hbox := abs_le.mp hc
  refine ⟨fun a _ s ↦ ?_, fun _ ↦ hbox⟩
  rw [mdpValue_const (hP aStar) hγ c, Pi.zero_apply, Matrix.sub_mulVec, Pi.sub_apply, sub_nonneg]
  simp only [Matrix.mulVec, dotProduct, ← Finset.sum_mul,
    Matrix.sum_row_of_mem_rowStochastic (hP a) s,
    Matrix.sum_row_of_mem_rowStochastic (hP aStar) s, one_mul, le_rfl]

/-- Convexity of `cirlFeasibleSet`. -/
theorem convex_cirlFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    Convex ℝ (cirlFeasibleSet P aStar γ rMax) := by
  rintro r₁ hr₁ r₂ hr₂ u v hu hv huv
  refine ⟨fun a ha s ↦ ?_, fun s ↦ ?_⟩
  · have hlin : ((P aStar - P a) *ᵥ mdpValue P aStar γ (u • r₁ + v • r₂)) s =
        u * ((P aStar - P a) *ᵥ mdpValue P aStar γ r₁) s +
          v * ((P aStar - P a) *ᵥ mdpValue P aStar γ r₂) s := by
      rw [mdpValue_add, mdpValue_smul, mdpValue_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
        Matrix.mulVec_smul]
      simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hlin]
    exact add_nonneg (mul_nonneg hu (hr₁.1 a ha s)) (mul_nonneg hv (hr₂.1 a ha s))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 := hr₁.2 s
    have h2 := hr₂.2 s
    refine ⟨?_, ?_⟩
    · nlinarith [show -rMax = u * (-rMax) + v * (-rMax) by
        rw [← add_mul, huv, one_mul]]
    · nlinarith [show rMax = u * rMax + v * rMax by rw [← add_mul, huv, one_mul]]

/-- Closedness of `cirlFeasibleSet` in the product topology on `S → ℝ`. -/
theorem isClosed_cirlFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    IsClosed (cirlFeasibleSet P aStar γ rMax) := by
  have heq : cirlFeasibleSet P aStar γ rMax =
      (⋂ (a : A) (_ : a ≠ aStar) (s : S),
          {r : S → ℝ | 0 ≤ ((P aStar - P a) *ᵥ mdpValue P aStar γ r) s}) ∩
        (⋂ s : S, {r : S → ℝ | -rMax ≤ r s} ∩ {r : S → ℝ | r s ≤ rMax}) := by
    ext r
    simp [cirlFeasibleSet, Pi.le_def]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun s ↦ ?_
    refine isClosed_le continuous_const ?_
    have hmul : Continuous fun v : S → ℝ ↦ ((P aStar - P a) *ᵥ v) s := by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact hmul.comp (continuous_mdpValue P aStar γ)
  · exact isClosed_iInter fun s ↦
      (isClosed_le continuous_const (continuous_apply s)).inter
        (isClosed_le (continuous_apply s) continuous_const)

/-- Compactness of `cirlFeasibleSet` in `S → ℝ`. -/
theorem isCompact_cirlFeasibleSet (P : A → Matrix S S ℝ) (aStar : A) (γ rMax : ℝ) :
    IsCompact (cirlFeasibleSet P aStar γ rMax) := by
  have hsub : cirlFeasibleSet P aStar γ rMax ⊆ Set.univ.pi (fun _ : S ↦ Set.Icc (-rMax) rMax) :=
    fun r hr s _ ↦ hr.2 s
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset
    (isClosed_cirlFeasibleSet P aStar γ rMax) hsub

/-- Statewise policy-advantage margin `((P aStar - P a) *ᵥ mdpValue P aStar γ r) i`. -/
noncomputable def cirlMarginDiff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A)
    (r : S → ℝ) (i : S) : ℝ :=
  ((P aStar - P a) *ᵥ mdpValue P aStar γ r) i

/-- Definitional formula for `cirlMarginDiff`. -/
theorem cirlMarginDiff_def (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A) (r : S → ℝ)
    (i : S) :
    cirlMarginDiff P aStar γ a r i = ((P aStar - P a) *ᵥ mdpValue P aStar γ r) i := by
  rfl

/-- `cirlMarginDiff` at `0` reward vanishes. -/
@[simp, grind =]
theorem cirlMarginDiff_zero (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A) (i : S) :
    cirlMarginDiff P aStar γ a 0 i = 0 := by
  simp [cirlMarginDiff_def, mdpValue_zero, Matrix.mulVec_zero]

/-- Additivity of `cirlMarginDiff` in `r`. -/
theorem cirlMarginDiff_add (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A)
    (r₁ r₂ : S → ℝ) (i : S) :
    cirlMarginDiff P aStar γ a (r₁ + r₂) i =
      cirlMarginDiff P aStar γ a r₁ i + cirlMarginDiff P aStar γ a r₂ i := by
  simp [cirlMarginDiff_def, mdpValue_add, Matrix.mulVec_add]

/-- Scalar equivariance of `cirlMarginDiff` in `r`. -/
theorem cirlMarginDiff_smul (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A)
    (c : ℝ) (r : S → ℝ) (i : S) :
    cirlMarginDiff P aStar γ a (c • r) i = c * cirlMarginDiff P aStar γ a r i := by
  simp [cirlMarginDiff_def, mdpValue_smul, Matrix.mulVec_smul]

/-- Continuity of `r ↦ cirlMarginDiff P aStar γ a r i`. -/
theorem continuous_cirlMarginDiff (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (a : A) (i : S) :
    Continuous fun r : S → ℝ ↦ cirlMarginDiff P aStar γ a r i := by
  have heq : (fun r : S → ℝ ↦ cirlMarginDiff P aStar γ a r i) =
      fun r : S → ℝ ↦ ((P aStar - P a) *ᵥ mdpValue P aStar γ r) i :=
    funext fun r ↦ cirlMarginDiff_def P aStar γ a r i
  rw [heq]
  have hmul : Continuous fun v : S → ℝ ↦ ((P aStar - P a) *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  exact hmul.comp (continuous_mdpValue P aStar γ)

/-- Primary CIRL margin objective `J(r)` from `\eqref{prob:cirl_sc}` (`main.tex` lines 99–103):
`J(r) = - ∑ i : S, inf_{a ∈ A \ {aStar}} ((P aStar - P a) *ᵥ (I - γ P aStar)⁻¹ r)_i`. -/
noncomputable def cirlMarginObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) : ℝ :=
  -∑ i : S, (Finset.univ.erase aStar).inf' (erase_univ_nonempty aStar)
    (fun a ↦ cirlMarginDiff P aStar γ a r i)

/-- Definitional formula for `cirlMarginObj`. -/
theorem cirlMarginObj_def [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    cirlMarginObj P aStar γ r =
      -∑ i : S, (Finset.univ.erase aStar).inf' (erase_univ_nonempty aStar)
        (fun a ↦ cirlMarginDiff P aStar γ a r i) := by
  rfl

/-- Equivalence of the two forms of `J(r)` in `main.tex` lines 100–102:
`- ∑ i, (p_{i, a*}^T v - sup_{a ≠ a*} p_{i, a}^T v) = J(r)`. -/
theorem cirlMarginObj_eq_neg_sum_sub_sup' [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    cirlMarginObj P aStar γ r =
      -∑ i : S, ((P aStar *ᵥ mdpValue P aStar γ r) i -
        (Finset.univ.erase aStar).sup' (erase_univ_nonempty aStar)
          (fun a ↦ (P a *ᵥ mdpValue P aStar γ r) i)) := by
  rw [cirlMarginObj_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne := erase_univ_nonempty aStar
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' hne
      (fun a ↦ (P a *ᵥ mdpValue P aStar γ r) i)
    rw [ha_eq]
    have hinf := Finset.inf'_le (fun b ↦ cirlMarginDiff P aStar γ b r i) ha
    simp only [cirlMarginDiff_def, Matrix.sub_mulVec, Pi.sub_apply] at hinf ⊢
    linarith
  · refine Finset.le_inf' hne _ fun a ha ↦ ?_
    have hsup := Finset.le_sup' (fun b ↦ (P b *ᵥ mdpValue P aStar γ r) i) ha
    simp only [cirlMarginDiff_def, Matrix.sub_mulVec, Pi.sub_apply]
    linarith

/-- Dual supremum representation of `cirlMarginObj`:
`J(r) = ∑ i : S, sup'_{a ≠ aStar} (- cirlMarginDiff P aStar γ a r i)`. -/
theorem cirlMarginObj_eq_sum_sup' [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) (r : S → ℝ) :
    cirlMarginObj P aStar γ r =
      ∑ i : S, (Finset.univ.erase aStar).sup' (erase_univ_nonempty aStar)
        (fun a ↦ -cirlMarginDiff P aStar γ a r i) := by
  rw [cirlMarginObj_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne := erase_univ_nonempty aStar
  refine le_antisymm ?_ ?_
  · rw [neg_le]
    refine Finset.le_inf' hne _ fun a ha ↦ ?_
    rw [neg_le]
    exact Finset.le_sup' (fun b ↦ -cirlMarginDiff P aStar γ b r i) ha
  · refine Finset.sup'_le hne _ fun a ha ↦ ?_
    rw [le_neg, neg_neg]
    exact Finset.inf'_le (fun b ↦ cirlMarginDiff P aStar γ b r i) ha

/-- `cirlMarginObj` vanishes at `0`. -/
@[simp, grind =]
theorem cirlMarginObj_zero [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    cirlMarginObj P aStar γ 0 = 0 := by
  rw [cirlMarginObj_def]
  simp [Finset.inf'_const]

/-- Positive homogeneity of `cirlMarginObj`: `J(c • r) = c * J(r)` for `0 ≤ c`. -/
theorem cirlMarginObj_smul_of_nonneg [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {c : ℝ} (hc : 0 ≤ c) (r : S → ℝ) :
    cirlMarginObj P aStar γ (c • r) = c * cirlMarginObj P aStar γ r := by
  rw [cirlMarginObj_eq_sum_sup', cirlMarginObj_eq_sum_sup', Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne := erase_univ_nonempty aStar
  refine le_antisymm ?_ ?_
  · refine Finset.sup'_le hne _ fun a ha ↦ ?_
    rw [cirlMarginDiff_smul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun b ↦ -cirlMarginDiff P aStar γ b r i) ha) hc
  · obtain ⟨a, ha, ha_eq⟩ := Finset.exists_mem_eq_sup' hne
      (fun b ↦ -cirlMarginDiff P aStar γ b r i)
    rw [ha_eq]
    have hsup := Finset.le_sup' (fun b ↦ -cirlMarginDiff P aStar γ b (c • r) i) ha
    rw [cirlMarginDiff_smul, ← mul_neg] at hsup
    exact hsup

private theorem convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Finset ι} {f : ι → E → ℝ} (hf : ∀ i ∈ s, ConvexOn ℝ Set.univ (f i)) :
    ConvexOn ℝ Set.univ (fun x ↦ ∑ i ∈ s, f i x) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ (hf i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab

/-- Global convexity of `cirlMarginObj` (`main.tex` line 116). -/
theorem convexOn_cirlMarginObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    ConvexOn ℝ Set.univ (cirlMarginObj P aStar γ) := by
  have heq : cirlMarginObj P aStar γ = fun r ↦
      ∑ i : S, TauCeti.finsetSupFun (Finset.univ.erase aStar) (erase_univ_nonempty aStar)
        (fun a x ↦ -cirlMarginDiff P aStar γ a x i) r := by
    ext r
    rw [cirlMarginObj_eq_sum_sup']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.finsetSupFun_def]
  rw [heq]
  refine convexOn_finset_sum fun i _ ↦ ?_
  refine TauCeti.convexOn_finsetSupFun (erase_univ_nonempty aStar) fun a _ ↦ ?_
  refine ⟨convex_univ, fun x _ y _ u v _ _ _ ↦ ?_⟩
  simp only [cirlMarginDiff_add, cirlMarginDiff_smul, smul_eq_mul]
  linarith

/-- Continuity of `cirlMarginObj` on `S → ℝ`. -/
theorem continuous_cirlMarginObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) :
    Continuous (cirlMarginObj P aStar γ) := by
  have heq : cirlMarginObj P aStar γ = fun r ↦
      ∑ i : S, TauCeti.finsetSupFun (Finset.univ.erase aStar) (erase_univ_nonempty aStar)
        (fun a x ↦ -cirlMarginDiff P aStar γ a x i) r := by
    ext r
    rw [cirlMarginObj_eq_sum_sup']
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.finsetSupFun_def]
  rw [heq]
  exact continuous_finsetSum _ fun i _ ↦ TauCeti.continuous_finsetSupFun
    (erase_univ_nonempty aStar) fun a _ ↦ (continuous_cirlMarginDiff P aStar γ a i).neg

/-- Full scalarized CIRL objective `J(r) + λ ‖r‖₁` from `\eqref{prob:cirl_gen}` and
`\eqref{prob:cirl_sc}` (`main.tex` lines 88, 109). -/
noncomputable def cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) (r : S → ℝ) : ℝ :=
  cirlMarginObj P aStar γ r + lam * Optimization.l1Norm r

/-- Definitional formula for `cirlObj`. -/
theorem cirlObj_def [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) (r : S → ℝ) :
    cirlObj P aStar γ lam r = cirlMarginObj P aStar γ r + lam * Optimization.l1Norm r := by
  rfl

/-- `cirlObj` vanishes at `0`. -/
@[simp, grind =]
theorem cirlObj_zero [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) :
    cirlObj P aStar γ lam 0 = 0 := by
  simp [cirlObj_def]

/-- Positive homogeneity of `cirlObj`: `cirlObj ... (c • r) = c * cirlObj ... r` for `0 ≤ c`. -/
theorem cirlObj_smul_of_nonneg [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) {c : ℝ} (hc : 0 ≤ c) (r : S → ℝ) :
    cirlObj P aStar γ lam (c • r) = c * cirlObj P aStar γ lam r := by
  rw [cirlObj_def, cirlObj_def, cirlMarginObj_smul_of_nonneg P aStar γ hc r]
  have hl1 : Optimization.l1Norm (c • r) = c * Optimization.l1Norm r := by
    simp only [Optimization.l1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hc,
      ← Finset.mul_sum]
  rw [hl1]
  ring

end CIRLFormulation

section L1Convexity

/-- Global convexity of `Optimization.l1Norm` on `S → ℝ`. -/
theorem convexOn_l1Norm_pi {S : Type*} [Fintype S] :
    ConvexOn ℝ Set.univ (Optimization.l1Norm (J := S)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simp only [Optimization.l1Norm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  calc |a * x s + b * y s| ≤ |a * x s| + |b * y s| := abs_add_le _ _
    _ = a * |x s| + b * |y s| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

end L1Convexity

section CIRLObjectiveConvexity

variable {S A : Type*} [Fintype S] [DecidableEq S]

/-- Global convexity of the scalarized CIRL objective `cirlObj` for `0 ≤ λ` (`main.tex` line
116). -/
theorem convexOn_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (cirlObj P aStar γ lam) := by
  have heq : cirlObj P aStar γ lam =
      fun r ↦ cirlMarginObj P aStar γ r + lam * Optimization.l1Norm r :=
    funext (cirlObj_def P aStar γ lam)
  rw [heq]
  exact (convexOn_cirlMarginObj P aStar γ).add (convexOn_l1Norm_pi.smul hlam)

/-- Continuity of `cirlObj` on `S → ℝ`. -/
theorem continuous_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ lam : ℝ) :
    Continuous (cirlObj P aStar γ lam) := by
  have heq : cirlObj P aStar γ lam =
      fun r ↦ cirlMarginObj P aStar γ r + lam * Optimization.l1Norm r :=
    funext (cirlObj_def P aStar γ lam)
  rw [heq]
  exact (continuous_cirlMarginObj P aStar γ).add
    (continuous_const.mul Optimization.continuous_l1Norm)

/-- Existence of an optimal solution to the CIRL problem `\eqref{prob:cirl_sc}` whenever
`0 ≤ rMax`. -/
theorem exists_isMinOn_cirlObj [Fintype A] [DecidableEq A] [Nontrivial A]
    (P : A → Matrix S S ℝ) (aStar : A) (γ : ℝ) {rMax : ℝ} (hrMax : 0 ≤ rMax) (lam : ℝ) :
    ∃ r ∈ cirlFeasibleSet P aStar γ rMax,
      IsMinOn (cirlObj P aStar γ lam) (cirlFeasibleSet P aStar γ rMax) r :=
  (isCompact_cirlFeasibleSet P aStar γ rMax).exists_isMinOn
    ⟨0, zero_mem_cirlFeasibleSet P aStar γ hrMax⟩
    (continuous_cirlObj P aStar γ lam).continuousOn

end CIRLObjectiveConvexity

end Papers.arxiv_2501_15957
