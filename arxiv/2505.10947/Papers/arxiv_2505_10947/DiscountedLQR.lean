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

public import PaperLib.Optimization.Control.Riccati.InfiniteHorizon

import Papers.arxiv_2505_10947.Defs

/-!
# Discounted LQR: Riccati Equation, Bellman Optimality, and Monotonicity

Formalization of the discounted discrete-time linear quadratic regulator (LQR) problem, its
stabilizing algebraic Riccati equation (ARE), Bellman equation and infinite-horizon optimality,
and Loewner monotonicity $P_\gamma \preceq P_1$ from Section 3 of *Certifying Stability of
Reinforcement Learning Policies using Generalized Lyapunov Functions* (`arXiv:2505.10947v4`), proved
under standard Lean axioms on canonical `Mathlib` and `PaperLib` matrix-control carriers.

## Main declarations

- `Papers.arxiv_2505_10947.discountedRiccatiStep`
- `Papers.arxiv_2505_10947.discountedLqrGain`
- `Papers.arxiv_2505_10947.discountedClosedLoop`
- `Papers.arxiv_2505_10947.IsStabilizingDiscountedDARE`
- `Papers.arxiv_2505_10947.existsUnique_isStabilizingDiscountedDARE`
- `Papers.arxiv_2505_10947.le_discountedBellman`
- `Papers.arxiv_2505_10947.discountedBellman_eq`
- `Papers.arxiv_2505_10947.hasSum_discountedStageCost_of_isStabilizingDiscountedDARE`
- `Papers.arxiv_2505_10947.tsum_discountedStageCost_of_isStabilizingDiscountedDARE`
- `Papers.arxiv_2505_10947.le_tsum_discountedStageCost_of_isStabilizingDiscountedDARE`
- `Papers.arxiv_2505_10947.posSemidef_undiscounted_sub_discounted`

## Source correspondence

Compiled source `main.tex` (`arXiv:2505.10947v4`):
- Eq. (2), Eq. (5) (repaired), Eq. (6), Eq. (40) (Appendix C): `discountedRiccatiStep`,
  `discountedLqrGain`, `discountedClosedLoop`, `IsStabilizingDiscountedDARE`,
  `existsUnique_isStabilizingDiscountedDARE`, `le_discountedBellman`, `discountedBellman_eq`,
  `hasSum_discountedStageCost_of_isStabilizingDiscountedDARE`,
  `tsum_discountedStageCost_of_isStabilizingDiscountedDARE`,
  `le_tsum_discountedStageCost_of_isStabilizingDiscountedDARE`,
  `posSemidef_undiscounted_sub_discounted`.

## Formalization Notes

In `main.tex:282, 285`, the printed discounted ARE and optimal feedback gain omit factors of
$\gamma$ relative to Eq. (40) (Appendix C, `main.tex:1317`) and Example 3.3 (`main.tex:335`).
See `README.md#formalization-notes` and `Papers/arxiv_2505_10947/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2505_10947

open Filter Topology
open scoped Matrix

private lemma posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg {n : Type*} [Fintype n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (h : ∀ x : n → ℝ, 0 ≤ x ⬝ᵥ (S *ᵥ x)) : S.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr hS) fun x ↦ by
    simpa using h x

private lemma posSemidef_quad_nonneg {m : Type*} [Fintype m] {S : Matrix m m ℝ}
    (hS : S.PosSemidef) (v : m → ℝ) : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
  simpa only [star_trivial] using hS.dotProduct_mulVec_nonneg v

private lemma isSchurStable_smul_of_abs_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {c : ℝ} (hc : |c| ≤ 1) {M : Matrix n n ℝ} (hM : M.IsSchurStable) :
    (c • M).IsSchurStable := by
  rw [Matrix.isSchurStable_iff] at hM ⊢
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hij : Tendsto (fun k : ℕ ↦ ‖(M ^ k) i j‖) atTop (𝓝 0) := by
    simpa using ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hM) i)) j).norm
  change Tendsto (fun k : ℕ ↦ ((c • M) ^ k) i j) atTop (𝓝 0)
  refine squeeze_zero_norm (fun k ↦ ?_) hij
  rw [smul_pow, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
    Real.norm_eq_abs]
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_one₀ (abs_nonneg c) hc) (abs_nonneg ((M ^ k) i j))

/-! ### Discounted DARE, optimal gain, and closed-loop operators -/

section DiscountedOperators

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]

/-- The **discounted discrete-time Riccati operator** associated with discount factor $\gamma$ and
system $(A, B, Q, R)$, defined via $(\sqrt{\gamma} A, \sqrt{\gamma} B, Q, R)$. -/
noncomputable def discountedRiccatiStep (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.riccatiStep (Real.sqrt γ • A) (Real.sqrt γ • B) Q R P

/-- Definitional unfolding of `discountedRiccatiStep`. -/
theorem discountedRiccatiStep_def (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    discountedRiccatiStep γ A B Q R P =
      Matrix.riccatiStep (Real.sqrt γ • A) (Real.sqrt γ • B) Q R P := by rfl

@[simp]
theorem discountedRiccatiStep_apply (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i j : n) :
    discountedRiccatiStep γ A B Q R P i j =
      Matrix.riccatiStep (Real.sqrt γ • A) (Real.sqrt γ • B) Q R P i j := by rfl

/-- Explicit matrix formula for `discountedRiccatiStep` when $0 \le \gamma$:
$\mathcal{T}_\gamma(P) = Q + \gamma A^\top P A -
\gamma^2 A^\top P B (R + \gamma B^\top P B)^{-1} B^\top P A$. -/
theorem discountedRiccatiStep_eq {γ : ℝ} (hγ : 0 ≤ γ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    discountedRiccatiStep γ A B Q R P =
      Q + γ • (Aᵀ * P * A) -
        (γ ^ 2) • (Aᵀ * P * B * (R + γ • (Bᵀ * P * B))⁻¹ * (Bᵀ * P * A)) := by
  have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ
  rw [discountedRiccatiStep_def, Matrix.riccatiStep_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq, sq]

/-- The **discounted optimal LQR feedback gain** $K_\gamma^\star$ under $u_k^\star =
K_\gamma^\star x_k$. -/
noncomputable def discountedLqrGain (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix m n ℝ :=
  -Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P

/-- Definitional unfolding of `discountedLqrGain`. -/
theorem discountedLqrGain_def (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    discountedLqrGain γ A B R P =
      -Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P := by rfl

@[simp]
theorem discountedLqrGain_apply (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i : m) (j : n) :
    discountedLqrGain γ A B R P i j =
      -Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P i j := by rfl

/-- Explicit matrix formula for `discountedLqrGain` when $0 \le \gamma$:
$K_\gamma^\star = -(R + \gamma B^\top P B)^{-1} (\gamma B^\top P A)$. -/
theorem discountedLqrGain_eq {γ : ℝ} (hγ : 0 ≤ γ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    discountedLqrGain γ A B R P = -(R + γ • (Bᵀ * P * B))⁻¹ * (γ • (Bᵀ * P * A)) := by
  have hsq : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ
  rw [discountedLqrGain_def, Matrix.lqrGain_def, Matrix.lqrControlHessian_def]
  simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
    Matrix.neg_mul, smul_neg]

/-- The **discounted LQR closed-loop matrix** $F_\gamma^\star = A + B K_\gamma^\star$. -/
noncomputable def discountedClosedLoop (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Matrix n n ℝ :=
  A + B * discountedLqrGain γ A B R P

/-- Definitional unfolding of `discountedClosedLoop`. -/
theorem discountedClosedLoop_def (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    discountedClosedLoop γ A B R P = A + B * discountedLqrGain γ A B R P := by rfl

@[simp]
theorem discountedClosedLoop_apply (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) (i j : n) :
    discountedClosedLoop γ A B R P i j =
      A i j + (B * discountedLqrGain γ A B R P) i j := by rfl

/-- Rescaling `discountedClosedLoop` by $\sqrt{\gamma}$ recovers the closed-loop matrix of the
$\sqrt{\gamma}$-rescaled undiscounted LQR system. -/
theorem sqrt_smul_discountedClosedLoop (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    Real.sqrt γ • discountedClosedLoop γ A B R P =
      Real.sqrt γ • A -
        (Real.sqrt γ • B) * Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P := by
  rw [discountedClosedLoop_def, discountedLqrGain_def, Matrix.mul_neg, smul_add, smul_neg,
    Matrix.smul_mul, sub_eq_add_neg]

end DiscountedOperators

/-! ### Stabilizability, detectability, and stabilizing discounted DARE solutions -/

section DiscountedStabilizability

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [Fintype p]

/-- Scaling $(A, B)$ by any scalar $c$ with $|c| \le 1$ preserves stabilizability. -/
theorem isStabilizable_smul_of_abs_le_one {c : ℝ} (hc : |c| ≤ 1)
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} (hstab : A.IsStabilizable B) :
    (c • A).IsStabilizable (c • B) := by
  rw [Matrix.isStabilizable_iff] at hstab ⊢
  obtain ⟨K, hK⟩ := hstab
  refine ⟨K, ?_⟩
  rw [show c • A - (c • B) * K = c • (A - B * K) by rw [Matrix.smul_mul, smul_sub]]
  exact isSchurStable_smul_of_abs_le_one hc hK

/-- Scaling $A$ by any scalar $c$ with $|c| \le 1$ preserves detectability of $(A, C)$. -/
theorem isDetectable_smul_of_abs_le_one {c : ℝ} (hc : |c| ≤ 1)
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} (hdet : A.IsDetectable C) :
    (c • A).IsDetectable C := by
  rw [Matrix.isDetectable_iff] at hdet ⊢
  obtain ⟨L, hL⟩ := hdet
  refine ⟨c • L, ?_⟩
  rw [show c • A - (c • L) * C = c • (A - L * C) by rw [Matrix.smul_mul, smul_sub]]
  exact isSchurStable_smul_of_abs_le_one hc hL

end DiscountedStabilizability

section StabilizingDiscountedDARE

variable {n m p : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype p]

/-- A matrix `P` is a **stabilizing discounted DARE solution** for `(γ, A, B, Q, R)` if `P` is a
stabilizing DARE solution of `((√γ) • A, (√γ) • B, Q, R)`. -/
def IsStabilizingDiscountedDARE (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) : Prop :=
  Matrix.IsStabilizingDARE (Real.sqrt γ • A) (Real.sqrt γ • B) Q R P

/-- Definitional unfolding of `IsStabilizingDiscountedDARE`. -/
theorem isStabilizingDiscountedDARE_def (γ : ℝ) (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (Q : Matrix n n ℝ) (R : Matrix m m ℝ) (P : Matrix n n ℝ) :
    IsStabilizingDiscountedDARE γ A B Q R P =
      Matrix.IsStabilizingDARE (Real.sqrt γ • A) (Real.sqrt γ • B) Q R P := by rfl

@[simp]
theorem isStabilizingDiscountedDARE_iff {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ} :
    IsStabilizingDiscountedDARE γ A B Q R P ↔
      P.PosSemidef ∧ discountedRiccatiStep γ A B Q R P = P ∧
        (Real.sqrt γ • discountedClosedLoop γ A B R P).IsSchurStable := by
  rw [isStabilizingDiscountedDARE_def, Matrix.isStabilizingDARE_iff, discountedRiccatiStep_def,
    sqrt_smul_discountedClosedLoop]

/-- **Existence and uniqueness of the stabilizing discounted DARE solution** under `R.PosDef`,
stabilizability of `(A, B)`, detectability of `(A, C)`, and $\gamma \in (0, 1]$. -/
theorem existsUnique_isStabilizingDiscountedDARE
    {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hstab : A.IsStabilizable B) (hdet : A.IsDetectable C)
    (hγ : γ ∈ Set.Ioc (0 : ℝ) 1) :
    ∃! P : Matrix n n ℝ, IsStabilizingDiscountedDARE γ A B (Cᵀ * C) R P := by
  have hc : |Real.sqrt γ| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg γ)]; exact Real.sqrt_le_one.mpr hγ.2
  simp only [isStabilizingDiscountedDARE_def]
  exact Matrix.existsUnique_isStabilizingDARE hR
    (isStabilizable_smul_of_abs_le_one hc hstab) (isDetectable_smul_of_abs_le_one hc hdet)

/-- **Pointwise discounted Bellman inequality**: for any stabilizing discounted DARE solution `P`
with $0 \le \gamma$ and any $(x, u)$, $x^\top P x \le x^\top Q x + u^\top R u + \gamma (A x +
B u)^\top P (A x + B u)$. -/
theorem le_discountedBellman {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : IsStabilizingDiscountedDARE γ A B Q R P) (hγ : 0 ≤ γ)
    (x : n → ℝ) (u : m → ℝ) :
    x ⬝ᵥ (P *ᵥ x) ≤
      x ⬝ᵥ (Q *ᵥ x) + u ⬝ᵥ (R *ᵥ u) +
        γ * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) := by
  obtain ⟨hP_psd, hdare, -⟩ := isStabilizingDiscountedDARE_iff.mp hP
  rw [discountedRiccatiStep_def] at hdare
  have hstep := Matrix.le_lqr_step_cost (Real.sqrt γ • A) (Real.sqrt γ • B) Q hR hP_psd x u
  rw [hdare] at hstep
  have hnext : ((Real.sqrt γ • A) *ᵥ x + (Real.sqrt γ • B) *ᵥ u) ⬝ᵥ
        (P *ᵥ ((Real.sqrt γ • A) *ᵥ x + (Real.sqrt γ • B) *ᵥ u)) =
      γ * ((A *ᵥ x + B *ᵥ u) ⬝ᵥ (P *ᵥ (A *ᵥ x + B *ᵥ u))) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← smul_add, Matrix.mulVec_smul,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      Real.mul_self_sqrt hγ]
  rwa [hnext] at hstep

/-- **Discounted Bellman equation** along the optimal linear feedback $u = K_\gamma^\star x$:
$x^\top P_\gamma x = x^\top Q x + (K_\gamma^\star x)^\top R (K_\gamma^\star x) +
\gamma (F_\gamma^\star x)^\top P_\gamma (F_\gamma^\star x)$. -/
theorem discountedBellman_eq {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hR : R.PosDef) (hP : IsStabilizingDiscountedDARE γ A B Q R P) (hγ : 0 ≤ γ) (x : n → ℝ) :
    x ⬝ᵥ (P *ᵥ x) =
      x ⬝ᵥ (Q *ᵥ x) +
        (discountedLqrGain γ A B R P *ᵥ x) ⬝ᵥ (R *ᵥ (discountedLqrGain γ A B R P *ᵥ x)) +
        γ * ((discountedClosedLoop γ A B R P *ᵥ x) ⬝ᵥ
          (P *ᵥ (discountedClosedLoop γ A B R P *ᵥ x))) := by
  obtain ⟨hP_psd, hdare, -⟩ := isStabilizingDiscountedDARE_iff.mp hP
  rw [discountedRiccatiStep_def] at hdare
  let u := discountedLqrGain γ A B R P *ᵥ x
  have hu : u = -(Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P *ᵥ x) := by
    dsimp only [u]; rw [discountedLqrGain_def, Matrix.neg_mulVec]
  have hstep :=
    (Matrix.lqr_step_cost_eq_iff (Real.sqrt γ • A) (Real.sqrt γ • B) Q hR hP_psd x u).mpr hu
  rw [hdare] at hstep
  have hcl : (Real.sqrt γ • A) *ᵥ x + (Real.sqrt γ • B) *ᵥ u =
      Real.sqrt γ • (discountedClosedLoop γ A B R P *ᵥ x) := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, ← smul_add, discountedClosedLoop_def,
      Matrix.add_mulVec, Matrix.mulVec_mulVec]
  rw [hcl, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Real.mul_self_sqrt hγ] at hstep
  exact hstep.symm

/-- **Discounted infinite-horizon value representation**: along $x_k = (F_\gamma^\star)^k x_0$ with
$u_k^\star = K_\gamma^\star x_k$ and $0 \le \gamma$, $\sum_{k=0}^\infty \gamma^k (x_k^\top Q x_k +
(u_k^\star)^\top R u_k^\star) = x_0^\top P_\gamma x_0$. -/
theorem hasSum_discountedStageCost_of_isStabilizingDiscountedDARE
    {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : IsStabilizingDiscountedDARE γ A B Q R P) (hγ : 0 ≤ γ) (x₀ : n → ℝ) :
    let K := discountedLqrGain γ A B R P
    let F := discountedClosedLoop γ A B R P
    HasSum (fun k : ℕ ↦
      γ ^ k * (((F ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((F ^ k) *ᵥ x₀)) +
        (K *ᵥ ((F ^ k) *ᵥ x₀)) ⬝ᵥ (R *ᵥ (K *ᵥ ((F ^ k) *ᵥ x₀)))))
      (x₀ ⬝ᵥ (P *ᵥ x₀)) := by
  intro K F
  rw [isStabilizingDiscountedDARE_def] at hP
  refine (Matrix.hasSum_stageCost_of_isStabilizingDARE hQ hR hP x₀).congr_fun fun k ↦ ?_
  have hF : (Real.sqrt γ • A -
      (Real.sqrt γ • B) * Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P) ^ k =
      (Real.sqrt γ ^ k) • (F ^ k) := by rw [← sqrt_smul_discountedClosedLoop, smul_pow]
  have hK : -(Matrix.lqrGain (Real.sqrt γ • A) (Real.sqrt γ • B) R P *ᵥ
      (((Real.sqrt γ ^ k) • (F ^ k)) *ᵥ x₀)) = (Real.sqrt γ ^ k) • (K *ᵥ ((F ^ k) *ᵥ x₀)) := by
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, ← smul_neg, ← Matrix.neg_mulVec,
      ← discountedLqrGain_def]
  have hsqk : Real.sqrt γ ^ k * Real.sqrt γ ^ k = γ ^ k := by
    rw [← mul_pow, Real.mul_self_sqrt hγ]
  rw [hF, hK]
  simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, ← mul_assoc, hsqk, mul_add]

/-- **Discounted optimal value function equality**: $x_0^\top P_\gamma x_0$ equals the discounted
infinite-horizon quadratic cost under $u_k^\star = K_\gamma^\star x_k$. -/
theorem tsum_discountedStageCost_of_isStabilizingDiscountedDARE
    {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hP : IsStabilizingDiscountedDARE γ A B Q R P) (hγ : 0 ≤ γ) (x₀ : n → ℝ) :
    let K := discountedLqrGain γ A B R P
    let F := discountedClosedLoop γ A B R P
    ∑' k : ℕ,
      γ ^ k * (((F ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((F ^ k) *ᵥ x₀)) +
        (K *ᵥ ((F ^ k) *ᵥ x₀)) ⬝ᵥ (R *ᵥ (K *ᵥ ((F ^ k) *ᵥ x₀)))) =
      x₀ ⬝ᵥ (P *ᵥ x₀) :=
  (hasSum_discountedStageCost_of_isStabilizingDiscountedDARE hQ hR hP hγ x₀).tsum_eq

omit [DecidableEq n] [DecidableEq m] in
private lemma controlTrajectory_sqrt_smul {γ : ℝ}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (k : ℕ) :
    Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀
        (fun j ↦ (Real.sqrt γ ^ j) • u j) k =
      (Real.sqrt γ ^ k) • Matrix.controlTrajectory A B x₀ u k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Matrix.controlTrajectory_succ, Matrix.controlTrajectory_succ, ih, pow_succ',
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      smul_smul, smul_smul, ← smul_add]

/-- **Optimality of the discounted LQR value function**: for any input sequence `u` whose
$\sqrt{\gamma}$-discounted state trajectory converges to `0` and has summable discounted stage cost,
$x_0^\top P_\gamma x_0 \le \sum_{k=0}^\infty \gamma^k (x_k^\top Q x_k + u_k^\top R u_k)$. -/
theorem le_tsum_discountedStageCost_of_isStabilizingDiscountedDARE
    {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P : Matrix n n ℝ} (hR : R.PosDef)
    (hP : IsStabilizingDiscountedDARE γ A B Q R P) (hγ : 0 ≤ γ)
    {x₀ : n → ℝ} {u : ℕ → m → ℝ}
    (hx_lim : Tendsto
      (fun k : ℕ ↦ (Real.sqrt γ ^ k) • Matrix.controlTrajectory A B x₀ u k) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦
      γ ^ k * (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k)))) :
    x₀ ⬝ᵥ (P *ᵥ x₀) ≤
      ∑' k : ℕ, γ ^ k * (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k)) := by
  let utilde : ℕ → m → ℝ := fun j ↦ (Real.sqrt γ ^ j) • u j
  have htraj_eq :
      Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde =
        fun k : ℕ ↦ (Real.sqrt γ ^ k) • Matrix.controlTrajectory A B x₀ u k :=
    funext (controlTrajectory_sqrt_smul A B x₀ u)
  have hlim : Tendsto
      (Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde) atTop (𝓝 0) := by
    rw [htraj_eq]
    exact hx_lim
  have hterm : ∀ k : ℕ,
      Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k) +
        utilde k ⬝ᵥ (R *ᵥ utilde k) =
      γ ^ k * (Matrix.controlTrajectory A B x₀ u k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory A B x₀ u k) +
        u k ⬝ᵥ (R *ᵥ u k)) := by
    intro k
    have hsqk : Real.sqrt γ ^ k * Real.sqrt γ ^ k = γ ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt hγ]
    rw [controlTrajectory_sqrt_smul]
    dsimp only [utilde]
    simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      ← mul_assoc, hsqk, mul_add]
  have hsum' : Summable (fun k : ℕ ↦
      Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k ⬝ᵥ
          (Q *ᵥ Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k) +
        utilde k ⬝ᵥ (R *ᵥ utilde k)) := by
    simpa only [hterm] using hsum
  rw [isStabilizingDiscountedDARE_def] at hP
  have hle := Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hP hlim hsum'
  simpa only [hterm] using hle

/-- **Loewner monotonicity with respect to discounting** ($P_\gamma \preceq P_1$): for $Q \succeq
0$, $R \succ 0$, and $\gamma \in (0, 1]$, `(P₁ - Pγ).PosSemidef`. -/
theorem posSemidef_undiscounted_sub_discounted
    {γ : ℝ} {A : Matrix n n ℝ} {B : Matrix n m ℝ} {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    {P₁ Pγ : Matrix n n ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef) (hγ : γ ∈ Set.Ioc (0 : ℝ) 1)
    (hP₁ : Matrix.IsStabilizingDARE A B Q R P₁)
    (hPγ : IsStabilizingDiscountedDARE γ A B Q R Pγ) :
    (P₁ - Pγ).PosSemidef := by
  have hP₁_psd : P₁.PosSemidef := (Matrix.isStabilizingDARE_iff.mp hP₁).1
  have hPγ_psd : Pγ.PosSemidef := (isStabilizingDiscountedDARE_iff.mp hPγ).1
  refine posSemidef_of_isSymm_of_forall_dotProduct_mulVec_nonneg
    (hP₁_psd.isHermitian.isSymm.sub hPγ_psd.isHermitian.isSymm) fun x₀ ↦ ?_
  rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
  let K₁ := Matrix.lqrGain A B R P₁
  let A₁ := A - B * K₁
  let utilde : ℕ → m → ℝ := fun k ↦ (Real.sqrt γ ^ k) • (-(K₁ *ᵥ ((A₁ ^ k) *ᵥ x₀)))
  have htraj : ∀ k : ℕ, Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k =
      (((Real.sqrt γ • A₁) ^ k) *ᵥ x₀) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Matrix.controlTrajectory_succ, ih]; dsimp only [utilde]
      have hcl : A *ᵥ ((A₁ ^ k) *ᵥ x₀) + B *ᵥ (-(K₁ *ᵥ ((A₁ ^ k) *ᵥ x₀))) =
          (A₁ ^ (k + 1)) *ᵥ x₀ := by
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_neg]; dsimp only [A₁]
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec _ B K₁]; exact (sub_eq_add_neg _ _).symm
      rw [smul_pow, smul_pow, pow_succ', Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_smul, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, smul_smul,
        ← smul_add, hcl, Matrix.smul_mulVec]
  have hc : |Real.sqrt γ| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg γ)]; exact Real.sqrt_le_one.mpr hγ.2
  have hpow := Matrix.isSchurStable_iff.mp
    (isSchurStable_smul_of_abs_le_one hc (Matrix.isStabilizingDARE_iff.mp hP₁).2.2)
  have hx_lim : Tendsto
      (Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde) atTop (𝓝 0) := by
    rw [funext htraj]; refine tendsto_pi_nhds.mpr fun i ↦ ?_
    dsimp only [A₁, K₁]
    simpa only [Matrix.mulVec, dotProduct, Matrix.zero_apply, Pi.zero_apply, zero_mul,
      Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun j _ ↦
        ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hpow) i)) j).mul_const (x₀ j))
  let stage₁ : ℕ → ℝ := fun k ↦ ((A₁ ^ k) *ᵥ x₀) ⬝ᵥ (Q *ᵥ ((A₁ ^ k) *ᵥ x₀)) +
    (-(K₁ *ᵥ ((A₁ ^ k) *ᵥ x₀))) ⬝ᵥ (R *ᵥ (-(K₁ *ᵥ ((A₁ ^ k) *ᵥ x₀))))
  let stageγ : ℕ → ℝ := fun k ↦
    Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k ⬝ᵥ
      (Q *ᵥ Matrix.controlTrajectory (Real.sqrt γ • A) (Real.sqrt γ • B) x₀ utilde k) +
      utilde k ⬝ᵥ (R *ᵥ utilde k)
  have hstage_eq : ∀ k : ℕ, stageγ k = γ ^ k * stage₁ k := fun k ↦ by
    have hsqk : Real.sqrt γ ^ k * Real.sqrt γ ^ k = γ ^ k := by
      rw [← mul_pow, Real.mul_self_sqrt hγ.1.le]
    dsimp only [stageγ, stage₁, utilde]; rw [htraj k, smul_pow]
    simp only [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, ← mul_assoc, hsqk, mul_add]
  have hstage₁_nn : ∀ k : ℕ, 0 ≤ stage₁ k := fun k ↦
    add_nonneg (posSemidef_quad_nonneg hQ _) (posSemidef_quad_nonneg hR.posSemidef _)
  have hstage_le : ∀ k : ℕ, stageγ k ≤ stage₁ k := fun k ↦ by
    rw [hstage_eq k]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hγ.1.le hγ.2) (hstage₁_nn k)
  have hsum₁ : Summable stage₁ := Matrix.summable_stageCost_of_isStabilizingDARE hQ hR hP₁ x₀
  have hsumγ : Summable stageγ := Summable.of_nonneg_of_le
    (fun k ↦ by rw [hstage_eq k]; exact mul_nonneg (pow_nonneg hγ.1.le k) (hstage₁_nn k))
    hstage_le hsum₁
  rw [isStabilizingDiscountedDARE_def] at hPγ
  exact (Matrix.le_tsum_stageCost_of_isStabilizingDARE hR hPγ hx_lim hsumγ).trans
    ((hsumγ.tsum_le_tsum hstage_le hsum₁).trans_eq
      (Matrix.tsum_stageCost_of_isStabilizingDARE hQ hR hP₁ x₀))

end StabilizingDiscountedDARE

end Papers.arxiv_2505_10947
