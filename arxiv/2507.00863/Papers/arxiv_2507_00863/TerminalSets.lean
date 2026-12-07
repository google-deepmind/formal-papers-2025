module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Amiri, Mehdi Hosseinzadeh, "REAP-T:
   A MATLAB Toolbox for Implementing Robust-to-Early Termination Model Predictive Control",
   arXiv:2507.00863, https://arxiv.org/abs/2507.00863v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00863.PredictionTerminalSet
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein

import Mathlib.Analysis.Matrix.Order

/-!
# Prediction-Based and Lyapunov-Based Terminal Constraint Sets

This module builds on `Papers.arxiv_2507_00863.PredictionTerminalSet` and formalizes the
Lyapunov-based terminal constraint set construction and conservatism comparison from Amiri and
Hosseinzadeh (*REAP-T: A MATLAB Toolbox for Implementing Robust-to-Early Termination Model
Predictive Control*, `arXiv:2507.00863`, Section 3.6):

1. **Prediction-based terminal constraint set and Algorithm 1**
   (in `Papers.arxiv_2507_00863.PredictionTerminalSet`):
   - `predTermState`, `predTermInput`, `predTerminalSet` ($\Omega_{\mathrm{pred}}(\omega^\ast)$),
     `maximalOutputAdmissibleSet` ($\mathcal{O}_\infty$), `algo1ConstraintFun`,
     `IsAlgo1TerminatedAt`, `algo1SupVal`, exactness
     `predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt`, positive invariance
     `isPositiveInvariantSet_predTerminalSet_of_isAlgo1TerminatedAt`, and finite termination
     `exists_isAlgo1TerminatedAt_of_isSchurStable`.
2. **Lyapunov-based terminal constraint set and conservatism comparison**:
   - Existence of a discrete-time quadratic Lyapunov matrix $\Psi \succ 0$ solving Stein's
     inequality $\Psi - (A + BK)^\top \Psi (A + BK) \succ 0$ (`exists_lyapMatrix_of_isSchurStable`).
   - Ellipsoidal constraint thresholds `lyapGamma` ($\Gamma_i$) over extended-real boxes and
     terminal set `lyapTerminalSet` ($\Omega_{\mathrm{lyap}}$) with target reference matching
     `q.2 = r`.
   - Quadratic Cauchy–Schwarz hyperplane bound `sq_dotProduct_le_quadForm_mul_inv`, extended-real
     and finite box containment `lyapTerminalSet_mem_extendedStateBox_and_inputBox` and
     `lyapTerminalSet_mem_stateBox_and_inputBox`, positive invariance
     `isPositiveInvariantSet_lyapTerminalSet`, conservatism inclusions
     $\Omega_{\mathrm{lyap}} \subseteq \mathcal{O}_\infty \subseteq
     \Omega_{\mathrm{pred}}(\omega^\ast)$ (`lyapTerminalSet_subset_maximalOutputAdmissibleSet`,
     `lyapTerminalSet_subset_predTerminalSet`), and a 2-state strict inclusion witness
     `exists_lyapTerminalSet_ssubset_predTerminalSet_witness`.

## Main declarations

- `exists_lyapMatrix_of_isSchurStable`, `lyapGamma`, `printedLyapGammaUpperInput`,
  `lyapTerminalSet`, `sq_dotProduct_le_quadForm_mul_inv`,
  `lyapTerminalSet_mem_extendedStateBox_and_inputBox`, `lyapTerminalSet_mem_stateBox_and_inputBox`,
  `isPositiveInvariantSet_lyapTerminalSet`, `lyapTerminalSet_subset_maximalOutputAdmissibleSet`,
  `lyapTerminalSet_subset_predTerminalSet`, `printedLyapGamma_counterexample`,
  `exists_lyapTerminalSet_ssubset_predTerminalSet_witness`.

## Source correspondence

Corresponds to `mainarXive.tex`, Section 3.6:
- Equation `(10)` (Maximal Output Admissible Set) and Algorithm 1: in `PredictionTerminalSet.lean`.
- Remarks 3.4 and 3.5: `isObservable_output_iff_kalmanRank` and finite termination of
  Algorithm 1.
- Lyapunov-based terminal set (Equations `(11)`–`(12)`) and Comparison:
  `exists_lyapMatrix_of_isSchurStable`, `lyapGamma`, `lyapTerminalSet`,
  `sq_dotProduct_le_quadForm_mul_inv`, `lyapTerminalSet_mem_extendedStateBox_and_inputBox`,
  `isPositiveInvariantSet_lyapTerminalSet`, `lyapTerminalSet_subset_maximalOutputAdmissibleSet`,
  `lyapTerminalSet_subset_predTerminalSet`,
  `exists_lyapTerminalSet_ssubset_predTerminalSet_witness`.

## Formalization Notes

Two statement discrepancies in Section 3.6 of `mainarXive.tex`
(`arXiv:2507.00863v1`) are documented and verified by explicit counterexamples:
1. For $\omega \ge 1$, the printed formula for $\hat{u}(\omega \mid x)$ adds
   $+(B\bar{\mathbf{u}}_r - BK\bar{\mathbf{x}}_r)$ instead of
   $+(\bar{\mathbf{u}}_r - K\bar{\mathbf{x}}_r)$, which is ill-typed when $n \neq p$ and violates
   the terminal feedback law and input box feasibility at steady state when $n = p$
   (`printedPredTermInput`, `printedPredTermInput_steadyState_counterexample`).
2. In the input-constraint cases ($i = 2n+1, \dots, 2(n+p)$) of $\Gamma_i$, the numerators are
   printed with $K\bar{\mathbf{u}}_r$ instead of $\bar{\mathbf{u}}_r$, which is ill-typed when
   $n \neq p$ and fails to enforce $u \in \mathcal{U}$ on the resulting ellipsoid when $n = p$
   (`printedLyapGammaUpperInput`, `printedLyapGamma_counterexample`).
-/

public section

open Filter Finset Set
open scoped Topology Matrix

namespace Papers.arxiv_2507_00863

section LyapunovTerminalSet

/-- Existence of a symmetric positive definite quadratic Lyapunov matrix $\Psi \succ 0$ solving
Stein's discrete-time Lyapunov inequality $\Psi - (A + BK)^\top \Psi (A + BK) \succ 0$ whenever
$A + BK$ is Schur stable. -/
theorem exists_lyapMatrix_of_isSchurStable {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    (sys : DiscreteLTISystem n p m) (K : Matrix p n ℝ)
    (hSchur : (sys.A + sys.B * K).IsSchurStable) :
    ∃ Ψ : Matrix n n ℝ, Ψ.PosDef ∧ (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef := by
  obtain ⟨Ψ, Q, hΨ, hQ, hPQ⟩ :=
    (Matrix.isSchurStable_iff_exists_posDef_steinLinearMap).mp hSchur
  exact ⟨Ψ, hΨ, hPQ ▸ hQ⟩

/-- Ellipsoidal level thresholds $\Gamma_i$ for the Lyapunov-based terminal constraint set
$\Omega_{\mathrm{lyap}}$ in `WithTop ℝ` over extended-real box bounds `xMin xMax : n → EReal` and
`uMin uMax : p → EReal` (returning `⊤` for unconstrained bounds or vanishing denominators, and
`↑(-1 : ℝ)` for impossible reversed infinite endpoints). -/
@[expose] noncomputable def lyapGamma {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) : (n ⊕ n) ⊕ (p ⊕ p) → WithTop ℝ
  | Sum.inl (Sum.inl i) =>
      match xMax i with
      | ⊤ => ⊤
      | ⊥ => ↑(-1 : ℝ)
      | (b : ℝ) => if Ψ⁻¹ i i = 0 then ⊤ else ↑((xr i - b) ^ 2 / (Ψ⁻¹ i i))
  | Sum.inl (Sum.inr i) =>
      match xMin i with
      | ⊥ => ⊤
      | ⊤ => ↑(-1 : ℝ)
      | (a : ℝ) => if Ψ⁻¹ i i = 0 then ⊤ else ↑((-xr i + a) ^ 2 / (Ψ⁻¹ i i))
  | Sum.inr (Sum.inl j) =>
      match uMax j with
      | ⊤ => ⊤
      | ⊥ => ↑(-1 : ℝ)
      | (b : ℝ) =>
          if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
          else ↑((ur j - b) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j))
  | Sum.inr (Sum.inr j) =>
      match uMin j with
      | ⊥ => ⊤
      | ⊤ => ↑(-1 : ℝ)
      | (a : ℝ) =>
          if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
          else ↑((-ur j + a) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j))

/-- Evaluation of `lyapGamma` on upper state index `Sum.inl (Sum.inl i)` with real endpoint `b`. -/
lemma lyapGamma_inl_inl_coe {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (b : ℝ) (hb : xMax i = (b : EReal)) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) =
      if Ψ⁻¹ i i = 0 then ⊤ else ↑((xr i - b) ^ 2 / (Ψ⁻¹ i i)) := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) =
      match xMax i with
      | ⊤ => ⊤ | ⊥ => ↑(-1 : ℝ) | (c : ℝ) =>
        if Ψ⁻¹ i i = 0 then ⊤ else ↑((xr i - c) ^ 2 / (Ψ⁻¹ i i)) := rfl
  rw [h, hb]; rfl

/-- Evaluation of `lyapGamma` on lower state index `Sum.inl (Sum.inr i)` with real endpoint `a`. -/
lemma lyapGamma_inl_inr_coe {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (a : ℝ) (ha : xMin i = (a : EReal)) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) =
      if Ψ⁻¹ i i = 0 then ⊤ else ↑((-xr i + a) ^ 2 / (Ψ⁻¹ i i)) := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) =
      match xMin i with
      | ⊥ => ⊤ | ⊤ => ↑(-1 : ℝ) | (c : ℝ) =>
        if Ψ⁻¹ i i = 0 then ⊤ else ↑((-xr i + c) ^ 2 / (Ψ⁻¹ i i)) := rfl
  rw [h, ha]; rfl

/-- Evaluation of `lyapGamma` on upper input index `Sum.inr (Sum.inl j)` with real endpoint `b`. -/
lemma lyapGamma_inr_inl_coe {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (b : ℝ) (hb : uMax j = (b : EReal)) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) =
      if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
      else ↑((ur j - b) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) =
      match uMax j with
      | ⊤ => ⊤ | ⊥ => ↑(-1 : ℝ) | (c : ℝ) =>
        if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤ else ↑((ur j - c) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := rfl
  rw [h, hb]; rfl

/-- Evaluation of `lyapGamma` on lower input index `Sum.inr (Sum.inr j)` with real endpoint `a`. -/
lemma lyapGamma_inr_inr_coe {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (a : ℝ) (ha : uMin j = (a : EReal)) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) =
      if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤
      else ↑((-ur j + a) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) =
      match uMin j with
      | ⊥ => ⊤ | ⊤ => ↑(-1 : ℝ) | (c : ℝ) =>
        if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤ else ↑((-ur j + c) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := rfl
  rw [h, ha]; rfl

/-- Evaluation of `lyapGamma` on upper state index `Sum.inl (Sum.inl i)` with `xMax i = ⊤`. -/
lemma lyapGamma_inl_inl_top {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (hb : xMax i = ⊤) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) = ⊤ := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inl i)) =
      match xMax i with
      | ⊤ => ⊤ | ⊥ => ↑(-1 : ℝ) | (c : ℝ) =>
        if Ψ⁻¹ i i = 0 then ⊤ else ↑((xr i - c) ^ 2 / (Ψ⁻¹ i i)) := rfl
  rw [h, hb]; rfl

/-- Evaluation of `lyapGamma` on lower state index `Sum.inl (Sum.inr i)` with `xMin i = ⊥`. -/
lemma lyapGamma_inl_inr_bot {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (i : n) (ha : xMin i = ⊥) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) = ⊤ := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inl (Sum.inr i)) =
      match xMin i with
      | ⊥ => ⊤ | ⊤ => ↑(-1 : ℝ) | (c : ℝ) =>
        if Ψ⁻¹ i i = 0 then ⊤ else ↑((-xr i + c) ^ 2 / (Ψ⁻¹ i i)) := rfl
  rw [h, ha]; rfl

/-- Evaluation of `lyapGamma` on upper input index `Sum.inr (Sum.inl j)` with `uMax j = ⊤`. -/
lemma lyapGamma_inr_inl_top {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (hb : uMax j = ⊤) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) = ⊤ := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inl j)) =
      match uMax j with
      | ⊤ => ⊤ | ⊥ => ↑(-1 : ℝ) | (c : ℝ) =>
        if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤ else ↑((ur j - c) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := rfl
  rw [h, hb]; rfl

/-- Evaluation of `lyapGamma` on lower input index `Sum.inr (Sum.inr j)` with `uMin j = ⊥`. -/
lemma lyapGamma_inr_inr_bot {n p : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (xr : n → ℝ) (ur : p → ℝ) (j : p) (ha : uMin j = ⊥) :
    lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) = ⊤ := by
  have h : lyapGamma K Ψ xMin xMax uMin uMax xr ur (Sum.inr (Sum.inr j)) =
      match uMin j with
      | ⊥ => ⊤ | ⊤ => ↑(-1 : ℝ) | (c : ℝ) =>
        if (K * Ψ⁻¹ * Kᵀ) j j = 0 then ⊤ else ↑((-ur j + c) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)) := rfl
  rw [h, ha]; rfl

/-- Literal printed upper-input threshold formula in the square-dimension case $n = p$. -/
@[expose] noncomputable def printedLyapGammaUpperInput {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (Ψ : Matrix n n ℝ) (uMax : n → ℝ) (ur : n → ℝ) (j : n) : ℝ :=
  ((K *ᵥ ur) j - uMax j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j)

/-- Definitional unfolding of `printedLyapGammaUpperInput`. -/
theorem printedLyapGammaUpperInput_def {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (Ψ : Matrix n n ℝ) (uMax : n → ℝ) (ur : n → ℝ) (j : n) :
    printedLyapGammaUpperInput K Ψ uMax ur j =
      ((K *ᵥ ur) j - uMax j) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) j j) := rfl

/-- Lyapunov-based terminal constraint set
$\Omega_{\mathrm{lyap}} = \{(x, r) : (x - \bar{\mathbf{x}}_r)^\top \Psi (x - \bar{\mathbf{x}}_r)
\le \Gamma_i,\; \forall i\}$. -/
@[expose] def lyapTerminalSet {n p m : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) : Set ((n → ℝ) × (m → ℝ)) :=
  {q : (n → ℝ) × (m → ℝ) |
    q.2 = r ∧
    ∀ idx, ↑((q.1 - xr) ⬝ᵥ (Ψ *ᵥ (q.1 - xr))) ≤
      lyapGamma K Ψ xMin xMax uMin uMax xr ur idx}

/-- Definitional unfolding of `lyapTerminalSet`. -/
theorem lyapTerminalSet_def {n p m : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix p n ℝ) (Ψ : Matrix n n ℝ)
    (xMin xMax : n → EReal) (uMin uMax : p → EReal)
    (r : m → ℝ) (xr : n → ℝ) (ur : p → ℝ) :
    lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur =
      {q : (n → ℝ) × (m → ℝ) |
        q.2 = r ∧
        ∀ idx, ↑((q.1 - xr) ⬝ᵥ (Ψ *ᵥ (q.1 - xr))) ≤
          lyapGamma K Ψ xMin xMax uMin uMax xr ur idx} := rfl

/-- Membership characterization for `lyapTerminalSet`. -/
@[simp, grind =]
lemma mem_lyapTerminalSet_iff {n p m : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ} {q : (n → ℝ) × (m → ℝ)} :
    q ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur ↔
      q.2 = r ∧
      ∀ idx, ↑((q.1 - xr) ⬝ᵥ (Ψ *ᵥ (q.1 - xr))) ≤
        lyapGamma K Ψ xMin xMax uMin uMax xr ur idx := Iff.rfl

/-- **Weighted Cauchy–Schwarz inequality for positive definite matrices**: for any `Ψ.PosDef` and
any vectors `c v : n → ℝ`,
$(c \cdot v)^2 \le (c \cdot \Psi^{-1} c)(v \cdot \Psi v)$. -/
theorem sq_dotProduct_le_quadForm_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef) (c v : n → ℝ) :
    (c ⬝ᵥ v) ^ 2 ≤ (c ⬝ᵥ (Ψ⁻¹ *ᵥ c)) * (v ⬝ᵥ (Ψ *ᵥ v)) := by
  have hdet : IsUnit Ψ.det := (Matrix.isUnit_iff_isUnit_det Ψ).mp hΨ.isUnit
  have hΨ_inv : Ψ *ᵥ (Ψ⁻¹ *ᵥ c) = c := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ψ hdet, Matrix.one_mulVec]
  have ha_nonneg : 0 ≤ c ⬝ᵥ (Ψ⁻¹ *ᵥ c) := by
    simpa using hΨ.inv.posSemidef.dotProduct_mulVec_nonneg c
  by_cases ha : c ⬝ᵥ (Ψ⁻¹ *ᵥ c) = 0
  · have hinv_zero : Ψ⁻¹ *ᵥ c = 0 :=
      (hΨ.inv.posSemidef.dotProduct_mulVec_zero_iff).mp (by simpa using ha)
    have hc_zero : c = 0 := by rw [← hΨ_inv, hinv_zero, Matrix.mulVec_zero]
    simp [hc_zero]
  · have ha_pos : 0 < c ⬝ᵥ (Ψ⁻¹ *ᵥ c) := lt_of_le_of_ne ha_nonneg (Ne.symm ha)
    let w : n → ℝ := Ψ⁻¹ *ᵥ c
    let t : ℝ := (c ⬝ᵥ v) / (c ⬝ᵥ w)
    have hquad : 0 ≤ (v - t • w) ⬝ᵥ (Ψ *ᵥ (v - t • w)) := by
      simpa using hΨ.posSemidef.dotProduct_mulVec_nonneg (v - t • w)
    have hΨ_symm : Ψᵀ = Ψ := Matrix.isHermitian_iff_isSymm.mp hΨ.isHermitian
    have hwv : w ⬝ᵥ (Ψ *ᵥ v) = c ⬝ᵥ v := by
      rw [Matrix.dotProduct_mulVec, ← hΨ_symm, Matrix.vecMul_transpose, hΨ_inv]
    have hvw : v ⬝ᵥ (Ψ *ᵥ w) = c ⬝ᵥ v := by
      rw [hΨ_inv, dotProduct_comm]
    have hww : w ⬝ᵥ (Ψ *ᵥ w) = c ⬝ᵥ w := by
      rw [hΨ_inv, dotProduct_comm]
    have hexpand :
        (v - t • w) ⬝ᵥ (Ψ *ᵥ (v - t • w)) =
          v ⬝ᵥ (Ψ *ᵥ v) - t * (v ⬝ᵥ (Ψ *ᵥ w)) -
            t * (w ⬝ᵥ (Ψ *ᵥ v)) + t * t * (w ⬝ᵥ (Ψ *ᵥ w)) := by
      simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hexpand, hvw, hwv, hww] at hquad
    have hmul : 0 ≤ (c ⬝ᵥ w) *
        (v ⬝ᵥ (Ψ *ᵥ v) - t * (c ⬝ᵥ v) - t * (c ⬝ᵥ v) + t * t * (c ⬝ᵥ w)) :=
      mul_nonneg ha_pos.le hquad
    have ht : (c ⬝ᵥ w) * t = c ⬝ᵥ v := mul_div_cancel₀ _ ha_pos.ne'
    have hident :
        (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v) - t * (c ⬝ᵥ v) - t * (c ⬝ᵥ v) + t * t * (c ⬝ᵥ w)) =
          (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v)) - (c ⬝ᵥ v) ^ 2 := by
      calc
        (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v) - t * (c ⬝ᵥ v) - t * (c ⬝ᵥ v) + t * t * (c ⬝ᵥ w))
            = (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v)) - 2 * ((c ⬝ᵥ w) * t) * (c ⬝ᵥ v) +
                ((c ⬝ᵥ w) * t) ^ 2 := by ring
        _ = (c ⬝ᵥ w) * (v ⬝ᵥ (Ψ *ᵥ v)) - (c ⬝ᵥ v) ^ 2 := by rw [ht]; ring
    linarith

private lemma coord_sub_le_of_sq_bound {x xr bound V d : ℝ}
    (hxr : xr ≤ bound) (hd : 0 ≤ d) (hcs : (x - xr) ^ 2 ≤ d * V)
    (hV : V ≤ (xr - bound) ^ 2 / d) :
    x ≤ bound := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [zero_mul] at hcs
    nlinarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hsq : (x - xr) ^ 2 ≤ (bound - xr) ^ 2 := by
      calc
        (x - xr) ^ 2 ≤ d * V := hcs
        _ ≤ d * ((xr - bound) ^ 2 / d) := mul_le_mul_of_nonneg_left hV hd
        _ = (bound - xr) ^ 2 := by rw [mul_div_cancel₀ _ hd_pos.ne']; ring
    have habs : x - xr ≤ bound - xr :=
      (abs_le_of_sq_le_sq' hsq (sub_nonneg.mpr hxr)).2
    linarith

private lemma bound_le_coord_of_sq_bound {x xr bound V d : ℝ}
    (hxr : bound ≤ xr) (hd : 0 ≤ d) (hcs : (x - xr) ^ 2 ≤ d * V)
    (hV : V ≤ (-xr + bound) ^ 2 / d) :
    bound ≤ x := by
  by_cases hd0 : d = 0
  · subst hd0
    rw [zero_mul] at hcs
    nlinarith
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hsq : (xr - x) ^ 2 ≤ (xr - bound) ^ 2 := by
      calc
        (xr - x) ^ 2 = (x - xr) ^ 2 := by ring
        _ ≤ d * V := hcs
        _ ≤ d * ((-xr + bound) ^ 2 / d) := mul_le_mul_of_nonneg_left hV hd
        _ = (xr - bound) ^ 2 := by rw [mul_div_cancel₀ _ hd_pos.ne']; ring
    have habs : xr - x ≤ xr - bound :=
      (abs_le_of_sq_le_sq' hsq (sub_nonneg.mpr hxr)).2
    linarith

/-- **Extended-real box feasibility of the Lyapunov terminal ellipsoid**: whenever `Ψ.PosDef`,
`xr ∈ extendedStateBox xMin xMax`, and `ur ∈ extendedInputBox uMin uMax`, every state `x` with
`(x, r) ∈ lyapTerminalSet ...` satisfies `x ∈ extendedStateBox xMin xMax` and
`ur + K *ᵥ (x - xr) ∈ extendedInputBox uMin uMax`. -/
theorem lyapTerminalSet_mem_extendedStateBox_and_inputBox
    {n p m : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax)
    {x : n → ℝ} (hx : (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) :
    x ∈ extendedStateBox xMin xMax ∧ (ur + K *ᵥ (x - xr)) ∈ extendedInputBox uMin uMax := by
  have hxr' := mem_extendedStateBox_iff.mp hxr
  have hur' := mem_extendedInputBox_iff.mp hur
  have hx' := (mem_lyapTerminalSet_iff.mp hx).2
  let V : ℝ := (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr))
  refine ⟨mem_extendedStateBox_iff.mpr fun i ↦ ?_, mem_extendedInputBox_iff.mpr fun j ↦ ?_⟩
  · let e : n → ℝ := Pi.single i 1
    have hdot : e ⬝ᵥ (x - xr) = x i - xr i := by simp [e, dotProduct, Pi.single_apply]
    have hquad : e ⬝ᵥ (Ψ⁻¹ *ᵥ e) = Ψ⁻¹ i i := by
      simp [e, dotProduct, Matrix.mulVec, Pi.single_apply]
    have hcs : (x i - xr i) ^ 2 ≤ Ψ⁻¹ i i * V := by
      simpa [hdot, hquad, V] using sq_dotProduct_le_quadForm_mul_inv hΨ e (x - xr)
    have hd_pos : 0 < Ψ⁻¹ i i := hΨ.inv.diag_pos
    refine ⟨?_, ?_⟩
    · cases hxmin : xMin i with
      | bot => exact bot_le
      | top => exact absurd (hxmin ▸ (hxr' i).1) (not_le_of_gt (EReal.coe_lt_top _))
      | coe a =>
        have hxa : a ≤ xr i := EReal.coe_le_coe_iff.mp (hxmin ▸ (hxr' i).1)
        have hlo := hx' (Sum.inl (Sum.inr i))
        rw [lyapGamma_inl_inr_coe K Ψ xMin xMax uMin uMax xr ur i a hxmin,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd_pos.ne'), WithTop.coe_le_coe] at hlo
        exact EReal.coe_le_coe_iff.mpr (bound_le_coord_of_sq_bound hxa hd_pos.le hcs hlo)
    · cases hxmax : xMax i with
      | top => exact le_top
      | bot => exact absurd (hxmax ▸ (hxr' i).2) (not_le_of_gt (EReal.bot_lt_coe _))
      | coe b =>
        have hxb : xr i ≤ b := EReal.coe_le_coe_iff.mp (hxmax ▸ (hxr' i).2)
        have hhi := hx' (Sum.inl (Sum.inl i))
        rw [lyapGamma_inl_inl_coe K Ψ xMin xMax uMin uMax xr ur i b hxmax,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd_pos.ne'), WithTop.coe_le_coe] at hhi
        exact EReal.coe_le_coe_iff.mpr (coord_sub_le_of_sq_bound hxb hd_pos.le hcs hhi)
  · let c : n → ℝ := fun i ↦ K j i
    have hdot : c ⬝ᵥ (x - xr) = (ur + K *ᵥ (x - xr)) j - ur j := by
      simp [c, dotProduct, Matrix.mulVec]
    have hquad : c ⬝ᵥ (Ψ⁻¹ *ᵥ c) = (K * Ψ⁻¹ * Kᵀ) j j := by
      simp only [c, dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hd_nonneg : 0 ≤ (K * Ψ⁻¹ * Kᵀ) j j :=
      hquad ▸ (by simpa using hΨ.inv.posSemidef.dotProduct_mulVec_nonneg c)
    have hcs : ((ur + K *ᵥ (x - xr)) j - ur j) ^ 2 ≤ (K * Ψ⁻¹ * Kᵀ) j j * V := by
      simpa [hdot, hquad, V] using sq_dotProduct_le_quadForm_mul_inv hΨ c (x - xr)
    by_cases h0 : (K * Ψ⁻¹ * Kᵀ) j j = 0
    · have hsq0 : ((ur + K *ᵥ (x - xr)) j - ur j) ^ 2 ≤ 0 := by simpa [h0] using hcs
      have heq : (ur + K *ᵥ (x - xr)) j = ur j :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
      exact heq ▸ hur' j
    · refine ⟨?_, ?_⟩
      · cases humin : uMin j with
        | bot => exact bot_le
        | top => exact absurd (humin ▸ (hur' j).1) (not_le_of_gt (EReal.coe_lt_top _))
        | coe a =>
          have hua : a ≤ ur j := EReal.coe_le_coe_iff.mp (humin ▸ (hur' j).1)
          have hlo := hx' (Sum.inr (Sum.inr j))
          rw [lyapGamma_inr_inr_coe K Ψ xMin xMax uMin uMax xr ur j a humin,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0), WithTop.coe_le_coe] at hlo
          exact EReal.coe_le_coe_iff.mpr (bound_le_coord_of_sq_bound hua hd_nonneg hcs hlo)
      · cases humax : uMax j with
        | top => exact le_top
        | bot => exact absurd (humax ▸ (hur' j).2) (not_le_of_gt (EReal.bot_lt_coe _))
        | coe b =>
          have hub : ur j ≤ b := EReal.coe_le_coe_iff.mp (humax ▸ (hur' j).2)
          have hhi := hx' (Sum.inr (Sum.inl j))
          rw [lyapGamma_inr_inl_coe K Ψ xMin xMax uMin uMax xr ur j b humax,
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0), WithTop.coe_le_coe] at hhi
          exact EReal.coe_le_coe_iff.mpr (coord_sub_le_of_sq_bound hub hd_nonneg hcs hhi)

/-- Finite-box specialization of `lyapTerminalSet_mem_extendedStateBox_and_inputBox`. -/
theorem lyapTerminalSet_mem_stateBox_and_inputBox
    {n p m : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ} (hΨ : Ψ.PosDef)
    {xMin xMax : n → ℝ} {uMin uMax : p → ℝ}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hxr : xr ∈ stateBox xMin xMax)
    (hur : ur ∈ inputBox uMin uMax)
    {x : n → ℝ} (hx : (x, r) ∈ lyapTerminalSet K Ψ
      (fun i ↦ (xMin i : EReal)) (fun i ↦ (xMax i : EReal))
      (fun j ↦ (uMin j : EReal)) (fun j ↦ (uMax j : EReal)) r xr ur) :
    x ∈ stateBox xMin xMax ∧ (ur + K *ᵥ (x - xr)) ∈ inputBox uMin uMax := by
  have h := lyapTerminalSet_mem_extendedStateBox_and_inputBox hΨ
    (extendedStateBox_coe_eq_stateBox xMin xMax ▸ hxr)
    (extendedInputBox_coe_eq_inputBox uMin uMax ▸ hur) hx
  rwa [extendedStateBox_coe_eq_stateBox, extendedInputBox_coe_eq_inputBox] at h

private lemma lyapTerminalSet_step
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    {x : n → ℝ} (hx : (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) :
    (sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)), r) ∈
      lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur := by
  have hdiff := closedLoop_sub_steadyState (K := K) hss x
  have htele := Matrix.dotProduct_steinLinearMap_mulVec (sys.A + sys.B * K) Ψ (x - xr)
  have hnonneg :
      0 ≤ (x - xr) ⬝ᵥ (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ *ᵥ (x - xr)) := by
    simpa using hStein.dotProduct_mulVec_nonneg (x - xr)
  have hdec :
      ((sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) - xr) ⬝ᵥ
          (Ψ *ᵥ ((sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr))) - xr)) ≤
        (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr)) := by
    rw [hdiff]
    linarith
  rw [mem_lyapTerminalSet_iff] at hx ⊢
  refine ⟨rfl, fun idx ↦ (WithTop.coe_le_coe.mpr hdec).trans (hx.2 idx)⟩

/-- **Positive invariance of the Lyapunov-based terminal constraint set**: whenever `(xr, ur)` is
a steady state for `r` inside `extendedStateBox xMin xMax × extendedInputBox uMin uMax`,
`Ψ.PosDef`, and `steinLinearMap (A + B * K) Ψ` is positive semidefinite,
`{x | (x, r) ∈ lyapTerminalSet ...}` is positive invariant under
`x ↦ A x + B (ur + K (x - xr))` inside `extendedStateBox xMin xMax`. -/
theorem isPositiveInvariantSet_lyapTerminalSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax) :
    Dynamics.IsPositiveInvariantSet
      (fun x ↦ sys.A *ᵥ x + sys.B *ᵥ (ur + K *ᵥ (x - xr)))
      (extendedStateBox xMin xMax)
      {x | (x, r) ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur} :=
  Dynamics.isPositiveInvariantSet_iff.mpr
    ⟨fun _ hx ↦ (lyapTerminalSet_mem_extendedStateBox_and_inputBox hΨ hxr hur hx).1,
      fun _ hx ↦ lyapTerminalSet_step hss hStein hx⟩

/-- **Conservatism inclusion ($\Omega_{\mathrm{lyap}} \subseteq \mathcal{O}_\infty$)**: every
point in `lyapTerminalSet` belongs to `maximalOutputAdmissibleSet`. -/
theorem lyapTerminalSet_subset_maximalOutputAdmissibleSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax) :
    lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur ⊆
      maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur := by
  rintro ⟨x, r'⟩ hx
  have hr : r' = r := (mem_lyapTerminalSet_iff.mp hx).1
  subst hr
  exact mem_maximalOutputAdmissibleSet_of_invariant
    (S := {z : n → ℝ | (z, r') ∈ lyapTerminalSet K Ψ xMin xMax uMin uMax r' xr ur})
    (fun z hz ↦ lyapTerminalSet_mem_extendedStateBox_and_inputBox hΨ hxr hur hz)
    (fun z hz ↦ lyapTerminalSet_step hss hStein hz) hx

/-- **Conservatism comparison
($\Omega_{\mathrm{lyap}} \subseteq \Omega_{\mathrm{pred}}(\omega^\ast)$)**:
for every horizon `ωStar : ℕ`, `lyapTerminalSet` is contained in `predTerminalSet ... ωStar`. -/
theorem lyapTerminalSet_subset_predTerminalSet
    {n p m : Type*} [Fintype n] [DecidableEq n] [Fintype p]
    {sys : DiscreteLTISystem n p m} {K : Matrix p n ℝ} {Ψ : Matrix n n ℝ}
    {xMin xMax : n → EReal} {uMin uMax : p → EReal}
    {r : m → ℝ} {xr : n → ℝ} {ur : p → ℝ}
    (hss : IsSteadyState sys r xr ur)
    (hΨ : Ψ.PosDef)
    (hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosSemidef)
    (hxr : xr ∈ extendedStateBox xMin xMax)
    (hur : ur ∈ extendedInputBox uMin uMax)
    (ωStar : ℕ) :
    lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur ⊆
      predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar :=
  (lyapTerminalSet_subset_maximalOutputAdmissibleSet hss hΨ hStein hxr hur).trans
    (maximalOutputAdmissibleSet_subset_predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar)

/-- Counterexample demonstrating that replacing $\bar{\mathbf{u}}_r$ by $K\bar{\mathbf{u}}_r$ in
`printedLyapGammaUpperInput` admits states whose terminal control input violates
`inputBox uMin uMax`. -/
theorem printedLyapGamma_counterexample :
    ∃ (sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1))
      (K Ψ : Matrix (Fin 1) (Fin 1) ℝ)
      (xMin xMax uMin uMax : Fin 1 → ℝ) (r xr ur x : Fin 1 → ℝ),
      Matrix.IsControllable sys.A sys.B ∧
      Matrix.IsObservable sys.A sys.C ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      Ψ.PosDef ∧
      (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef ∧
      IsSteadyState sys r xr ur ∧
      xr ∈ interior (stateBox xMin xMax) ∧
      ur ∈ interior (inputBox uMin uMax) ∧
      (∀ i : Fin 1,
        ↑((x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr))) ≤
          lyapGamma K Ψ (fun k ↦ (xMin k : EReal)) (fun k ↦ (xMax k : EReal))
            (fun j ↦ (uMin j : EReal)) (fun j ↦ (uMax j : EReal)) xr ur (Sum.inl (Sum.inl i)) ∧
        ↑((x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr))) ≤
          lyapGamma K Ψ (fun k ↦ (xMin k : EReal)) (fun k ↦ (xMax k : EReal))
            (fun j ↦ (uMin j : EReal)) (fun j ↦ (uMax j : EReal)) xr ur (Sum.inl (Sum.inr i)) ∧
        (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr)) ≤ printedLyapGammaUpperInput K Ψ uMax ur i ∧
        (x - xr) ⬝ᵥ (Ψ *ᵥ (x - xr)) ≤
          ((-K *ᵥ ur) i + uMin i) ^ 2 / ((K * Ψ⁻¹ * Kᵀ) i i)) ∧
      (ur + K *ᵥ (x - xr)) ∉ inputBox uMin uMax ∧
      (x, r) ∉ lyapTerminalSet K Ψ (fun k ↦ (xMin k : EReal)) (fun k ↦ (xMax k : EReal))
        (fun j ↦ (uMin j : EReal)) (fun j ↦ (uMax j : EReal)) r xr ur := by
  let sys : DiscreteLTISystem (Fin 1) (Fin 1) (Fin 1) := { A := 0, B := 1, C := 1, D := 0 }
  let K : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
  let Ψ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let xMin : Fin 1 → ℝ := ![-2]; let xMax : Fin 1 → ℝ := ![2]
  let uMin : Fin 1 → ℝ := ![-1]; let uMax : Fin 1 → ℝ := ![1]
  let r : Fin 1 → ℝ := ![1 / 2]; let xr : Fin 1 → ℝ := ![1 / 2]; let ur : Fin 1 → ℝ := ![1 / 2]
  let x : Fin 1 → ℝ := ![7 / 4]
  have hΨ : Ψ.PosDef := Matrix.PosDef.one
  have hStein_eq : Matrix.steinLinearMap (sys.A + sys.B * K) Ψ = (3 / 4 : ℝ) • 1 := by
    rw [Matrix.steinLinearMap_apply]
    ext i j; fin_cases i; fin_cases j; simp [sys, K, Ψ]; norm_num
  have hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef :=
    hStein_eq ▸ Matrix.PosDef.one.smul (by norm_num)
  have hxr : xr ∈ interior (stateBox xMin xMax) := by
    rw [mem_interior_stateBox_iff]; intro i; fin_cases i; norm_num [xMin, xMax, xr]
  have hur : ur ∈ interior (inputBox uMin uMax) := by
    rw [mem_interior_inputBox_iff]; intro i; fin_cases i; norm_num [uMin, uMax, ur]
  have hu_not_mem : (ur + K *ᵥ (x - xr)) ∉ inputBox uMin uMax := by
    intro hmem
    have h0 := (mem_inputBox_iff.mp hmem 0).2
    simp [K, ur, x, xr, uMax, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  refine ⟨sys, K, Ψ, xMin, xMax, uMin, uMax, r, xr, ur, x,
    ?_, ?_, ?_, hΨ, hStein, ?_, hxr, hur, ?_, hu_not_mem, ?_⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro z
    simpa [sys] using Matrix.mulVec_mem_reachableSubmodule sys.A sys.B z
  · rw [Matrix.isObservable_iff_forall_eq_zero]
    intro z hz
    simpa [sys] using hz 0
  · simpa [sys, K] using (Matrix.isSchurStable_smul_one (n := Fin 1) (r := 1 / 2) (by norm_num))
  · rw [isSteadyState_iff]
    refine ⟨?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [sys, r, xr, ur]
  · intro i
    fin_cases i
    dsimp
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lyapGamma_inl_inl_coe K Ψ _ _ _ _ xr ur 0 2 rfl,
        ite_eq_right_iff.mpr (fun h ↦ by simp [Ψ] at h), WithTop.coe_le_coe]
      simp [x, xr, Ψ, dotProduct]
      norm_num
    · rw [lyapGamma_inl_inr_coe K Ψ _ _ _ _ xr ur 0 (-2) rfl,
        ite_eq_right_iff.mpr (fun h ↦ by simp [Ψ] at h), WithTop.coe_le_coe]
      simp [x, xr, Ψ, dotProduct]
      norm_num
    · simp only [printedLyapGammaUpperInput_def]
      simp [K, x, xr, ur, uMax, Ψ, dotProduct, Matrix.mulVec]
      norm_num
    · simp [K, x, xr, ur, uMin, Ψ, dotProduct, Matrix.mulVec]
      norm_num
  · intro hx_mem
    exact hu_not_mem (lyapTerminalSet_mem_stateBox_and_inputBox hΨ
      (interior_subset hxr) (interior_subset hur) hx_mem).2

/-- Concrete 2-state, 2-input, 2-output witness demonstrating strict conservatism
$\Omega_{\mathrm{lyap}} \subsetneq \mathcal{O}_\infty = \Omega_{\mathrm{pred}}(0)$ on a
controllable, observable, Schur-stable system with non-degenerate feedback gain (`K ≠ 0` and
strictly positive `lyapGamma` denominators). -/
theorem exists_lyapTerminalSet_ssubset_predTerminalSet_witness :
    ∃ (sys : DiscreteLTISystem (Fin 2) (Fin 2) (Fin 2))
      (K Ψ : Matrix (Fin 2) (Fin 2) ℝ)
      (xMin xMax uMin uMax : Fin 2 → EReal) (r xr ur : Fin 2 → ℝ)
      (ωStar : ℕ),
      Matrix.IsControllable sys.A sys.B ∧
      Matrix.IsObservable sys.A sys.C ∧
      (sys.A + sys.B * K).IsSchurStable ∧
      Ψ.PosDef ∧
      (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef ∧
      (∀ j, 0 < (K * Ψ⁻¹ * Kᵀ) j j) ∧
      IsSteadyState sys r xr ur ∧
      xr ∈ interior (extendedStateBox xMin xMax) ∧
      ur ∈ interior (extendedInputBox uMin uMax) ∧
      IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur ωStar ∧
      predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar =
        maximalOutputAdmissibleSet sys K xMin xMax uMin uMax r xr ur ∧
      lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur ⊂
        predTerminalSet sys K xMin xMax uMin uMax r xr ur ωStar := by
  let sys : DiscreteLTISystem (Fin 2) (Fin 2) (Fin 2) :=
    { A := (1 / 2 : ℝ) • 1, B := 1, C := 1, D := 0 }
  let K : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 4 : ℝ) • 1
  let Ψ : Matrix (Fin 2) (Fin 2) ℝ := 1
  let xMinR : Fin 2 → ℝ := ![-1, -1]; let xMaxR : Fin 2 → ℝ := ![1, 1]
  let uMinR : Fin 2 → ℝ := ![-1, -1]; let uMaxR : Fin 2 → ℝ := ![1, 1]
  let xMin : Fin 2 → EReal := fun i ↦ (xMinR i : EReal)
  let xMax : Fin 2 → EReal := fun i ↦ (xMaxR i : EReal)
  let uMin : Fin 2 → EReal := fun j ↦ (uMinR j : EReal)
  let uMax : Fin 2 → EReal := fun j ↦ (uMaxR j : EReal)
  let r : Fin 2 → ℝ := ![0, 0]; let xr : Fin 2 → ℝ := ![0, 0]; let ur : Fin 2 → ℝ := ![0, 0]
  have hctrl : Matrix.IsControllable sys.A sys.B := by
    rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro z
    simpa [sys] using Matrix.mulVec_mem_reachableSubmodule sys.A sys.B z
  have hobs : Matrix.IsObservable sys.A sys.C := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro z hz
    simpa [sys] using hz 0
  have hAcl : sys.A + sys.B * K = (1 / 4 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys, K] <;> norm_num
  have hSchur : (sys.A + sys.B * K).IsSchurStable :=
    hAcl ▸ Matrix.isSchurStable_smul_one (n := Fin 2) (r := 1 / 4) (by norm_num)
  have hΨ : Ψ.PosDef := Matrix.PosDef.one
  have hStein_eq : Matrix.steinLinearMap (sys.A + sys.B * K) Ψ = (15 / 16 : ℝ) • 1 := by
    rw [Matrix.steinLinearMap_apply, hAcl]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ψ] <;> norm_num
  have hStein : (Matrix.steinLinearMap (sys.A + sys.B * K) Ψ).PosDef :=
    hStein_eq ▸ Matrix.PosDef.one.smul (by norm_num)
  have hDenom : ∀ j, 0 < (K * Ψ⁻¹ * Kᵀ) j j := fun j ↦ by
    fin_cases j <;> simp [K, Ψ]
  have hss : IsSteadyState sys r xr ur := by
    rw [isSteadyState_iff]
    refine ⟨?_, ?_⟩
    · ext i; fin_cases i <;> simp [sys, xr, ur, Matrix.smul_mulVec]
    · ext i; fin_cases i <;> simp [sys, r, xr, ur]
  have hxr : xr ∈ interior (extendedStateBox xMin xMax) := by
    rw [extendedStateBox_coe_eq_stateBox, mem_interior_stateBox_iff]
    intro i; fin_cases i <;> norm_num [xMinR, xMaxR, xr]
  have hur : ur ∈ interior (extendedInputBox uMin uMax) := by
    rw [extendedInputBox_coe_eq_inputBox, mem_interior_inputBox_iff]
    intro i; fin_cases i <;> norm_num [uMinR, uMaxR, ur]
  have hTerm : IsAlgo1TerminatedAt sys K xMin xMax uMin uMax xr ur 0 := by
    rw [isAlgo1TerminatedAt_iff]
    intro x hx
    have h0 := (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 0).mp
      fun idx ↦ hx idx 0 le_rfl
    have hx0 : ∀ i : Fin 2, -1 ≤ x i ∧ x i ≤ 1 := by
      simpa [predTermState_zero, extendedStateBox_coe_eq_stateBox, mem_stateBox_iff,
        xMin, xMax, xMinR, xMaxR] using h0.1
    refine (algo1ConstraintFun_nonpos_iff sys K xMin xMax uMin uMax xr ur x 1).mpr ⟨?_, ?_⟩
    · rw [extendedStateBox_coe_eq_stateBox, mem_stateBox_iff]
      intro i
      have hxi0 := hx0 0; have hxi1 := hx0 1
      fin_cases i <;>
        simp [predTermState_succ, sys, K, xr, ur, xMinR, xMaxR,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec] <;>
        constructor <;> linarith
    · rw [extendedInputBox_coe_eq_inputBox, mem_inputBox_iff]
      intro j
      have hxi0 := hx0 0; have hxi1 := hx0 1
      fin_cases j <;>
        simp [predTermInput_succ, sys, K, xr, ur, uMinR, uMaxR,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec] <;>
        constructor <;> linarith
  have hSub : lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur ⊆
      predTerminalSet sys K xMin xMax uMin uMax r xr ur 0 :=
    lyapTerminalSet_subset_predTerminalSet hss hΨ hStein.posSemidef
      (interior_subset hxr) (interior_subset hur) 0
  have hStrict : ¬ (predTerminalSet sys K xMin xMax uMin uMax r xr ur 0 ⊆
      lyapTerminalSet K Ψ xMin xMax uMin uMax r xr ur) := by
    intro hsup
    let corner : Fin 2 → ℝ := ![1, 1]
    have hcorner_pred :
        (corner, r) ∈ predTerminalSet sys K xMin xMax uMin uMax r xr ur 0 := by
      rw [mem_predTerminalSet_iff]
      refine ⟨rfl, fun ω hω ↦ ?_⟩
      obtain rfl : ω = 0 := Nat.le_zero.mp hω
      refine ⟨?_, ?_⟩
      · rw [extendedStateBox_coe_eq_stateBox, mem_stateBox_iff]
        intro i; fin_cases i <;> norm_num [predTermState_zero, corner, xMinR, xMaxR]
      · rw [extendedInputBox_coe_eq_inputBox, mem_inputBox_iff]
        intro j; fin_cases j <;> norm_num [predTermInput_zero, K, corner, xr, ur, uMinR, uMaxR,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_mulVec]
    have hcorner_lyap := ((mem_lyapTerminalSet_iff.mp (hsup hcorner_pred)).2) (Sum.inl (Sum.inl 0))
    rw [lyapGamma_inl_inl_coe K Ψ xMin xMax uMin uMax xr ur 0 (xMaxR 0) rfl] at hcorner_lyap
    simp [Ψ, corner, xr, xMaxR, dotProduct, Fin.sum_univ_two] at hcorner_lyap
    norm_num at hcorner_lyap
  exact ⟨sys, K, Ψ, xMin, xMax, uMin, uMax, r, xr, ur, 0,
    hctrl, hobs, hSchur, hΨ, hStein, hDenom, hss, hxr, hur, hTerm,
    predTerminalSet_eq_maximalOutputAdmissibleSet_of_isAlgo1TerminatedAt hTerm,
    ssubset_iff_subset_ne.mpr ⟨hSub, fun heq ↦ hStrict (heq ▸ Set.Subset.rfl)⟩⟩

end LyapunovTerminalSet

end Papers.arxiv_2507_00863

end
