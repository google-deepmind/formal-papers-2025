module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.LatticeIsing
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Basic

import Papers.arxiv_2504_09661.OnsagerIdentities
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# One-Dimensional Ising Models: Recursive Open Chain and Inductive Closed Ring

Formalization of Appendices 1 and 2 of "Ising 100: review of solutions" (`arXiv:2504.09661v1`),
covering two exact solution methods for the one-dimensional Ising model in an external magnetic
field on canonical `ProbabilityTheory.isingPartition` and `chainClosedPartition` carriers:

1. **Appendix 1 (`chapter:8`, Marchi–Vila recursive method)**: open-chain hyperbolic factorization,
   inductive spin elimination producing the recursion $(\alpha_k, \beta_k)$ and its $2 \times 2$
   matrix $A$, spectral diagonalization, closed-form partition function, and zero-field check.
2. **Appendix 2 (`chapter:9`, Wang et al. inductive method)**: periodic transfer matrix $T$ and
   trace formula $\mathrm{Tr}(T^N) = \lambda_+^N + \lambda_-^N$, boundary-spin $4$-vector
   $\vec{z}_N$ and $4 \times 4$ block-diagonal recurrence $M$, diagonal symmetrization of
   $M_{11}, M_{22}$ to $T$, exact equivalence $Z_N = \mathrm{Tr}(T^N)$ for $N \ge 1$ (bridged to
   `ProbabilityTheory.isingPartition` for $N \ge 3$), and the limit $Z_N^{1/N} \to \lambda_+$.

## Main declarations
- `chainOpenPartition`, `chainOpenPartition_eq_cosh_prod`, `marchiAlpha`, `marchiBeta`,
  `marchiMatrix`, `marchiVec_succ`, `chainTailSum`, `chainOpenPartition_elim`,
  `chainOpenPartition_eq_marchiAlpha`: Marchi–Vila spin-elimination recursion on the open 1D chain.
- `marchiDisc`, `marchiEig₁`, `marchiEig₂`, `marchiDisc_pos`, `marchiEig_add`, `marchiEig_mul`,
  `marchiEig₂_lt_marchiEig₁`, `marchiEig₂_pos`, `marchiEigMat`, `marchiMatrix_diag`, `marchiU₁`,
  `marchiU₁_def`, `marchiV₁`, `marchiV₁_def`, `marchiAlpha_closedForm`,
  `chainOpenPartition_closedForm`, `chainOpenPartition_zero_field`:
  spectral solution and closed-form open-chain partition function.
- `ringTransferMatrix`, `ringEigPos`, `ringEigNeg`, `ringEigPos_gt_abs_ringEigNeg`,
  `trace_ringTransferMatrix_pow`, `ringBoundaryPartition`, `ringPartitionVec`,
  `chainClosedPartition_eq_sum_ringPartitionVec`, `ringPartitionVec_one`, `wangBlock₁₁`,
  `wangBlock₁₁_apply`, `wangBlock₂₂`, `wangBlock₂₂_apply`, `wangRecurrenceMatrix`,
  `ringPartitionVec_succ`, `ringPartitionVec_eq_pow`, `sum_mulVec_eq_trace_colPair`,
  `wangBlock₁₁_eq_conj`, `wangBlock₂₂_eq_conj`,
  `chainClosedPartition_eq_trace_transferMatrix_pow`, `isingPartition_chainClosedCoupling_eq_trace`,
  `tendsto_chainClosedPartition_rpow_inv`: Wang et al. inductive ring solution and limit.

## Source correspondence
- Appendix 1 (`chapter:8`, lines 6387–6887, eqs. 6396–6883) and Appendix 2 (`chapter:9`, lines
  6888–7095, eqs. 6894–7094) of `arXiv:2504.09661v1`.

## Formalization notes
None in Appendices 1 and 2. (In Appendix 2, the intermediate line at eq. 7059 swaps the signs of
the two diagonal matrices conjugating $[\vec{z}_1(3:4), \vec{z}_1(3:4)]$, while the resulting
product at eq. 7086 and the final identity $Z_N = \mathrm{Tr}(T^N)$ are exact.)
-/

public section

namespace Papers.arxiv_2504_09661

open Real ProbabilityTheory Filter Topology
open scoped Matrix

/-! ### Part 1: Appendix 1 — Marchi–Vila Recursive 1D Open Chain -/

/-- Open 1D Ising chain partition function on `n + 1` spins (`n` bonds) via
`ProbabilityTheory.isingPartition` on `chainOpenCoupling (n + 1) J`. -/
noncomputable def chainOpenPartition (n : ℕ) (β J h : ℝ) : ℝ :=
  isingPartition β (chainOpenCoupling (n + 1) J) (fun _ ↦ h)

/-- Definitional formula for `chainOpenPartition`. -/
theorem chainOpenPartition_def (n : ℕ) (β J h : ℝ) :
    chainOpenPartition n β J h = isingPartition β (chainOpenCoupling (n + 1) J) (fun _ ↦ h) := by
  rfl

/-- Hyperbolic $\cosh$/$\tanh$ product expansion of the open 1D Ising chain partition function. -/
theorem chainOpenPartition_eq_cosh_prod (n : ℕ) (β J h : ℝ) :
    chainOpenPartition n β J h =
      (Real.cosh (β * J)) ^ n * (Real.cosh (β * h)) ^ (n + 1) *
        ∑ σ : Fin (n + 1) → Bool,
          (∏ i : Fin n,
            (1 + Real.tanh (β * J) * (isingSpin (σ i.castSucc) * isingSpin (σ i.succ)))) *
          (∏ i : Fin (n + 1), (1 + Real.tanh (β * h) * isingSpin (σ i))) := by
  classical
  rw [chainOpenPartition_def, isingPartition_def]
  have hfin : @Finset.univ (Fin (n + 1) → Bool) (Fintype.ofFinite (Fin (n + 1) → Bool)) =
      Finset.univ := by ext σ; simp
  rw [hfin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [isingBoltzmannWeight_def, isingHamiltonian_chainOpenCoupling]
  have hexp :
      -β * (-J * ∑ i : Fin n, isingSpin (σ i.castSucc) * isingSpin (σ i.succ) -
        h * ∑ i : Fin (n + 1), isingSpin (σ i)) =
      (∑ i : Fin n, β * J * (isingSpin (σ i.castSucc) * isingSpin (σ i.succ))) +
        (∑ i : Fin (n + 1), β * h * isingSpin (σ i)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
  rw [hexp, Real.exp_add, Real.exp_sum, Real.exp_sum]
  simp_rw [exp_mul_isingSpin_mul, exp_mul_isingSpin]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const]
  simp only [Finset.card_univ, Fintype.card_fin]
  ring

private def marchiState (ωJ ωh : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, ωh * ωJ)
  | k + 1 =>
      let p := marchiState ωJ ωh k
      (p.1 + p.2 * ωh, p.2 * ωJ + p.1 * ωJ * ωh)

/-- First Marchi–Vila recursive sequence (0-indexed: `marchiAlpha ωJ ωh k` corresponds to
1-indexed $\alpha_{k+1}$ with $\alpha_1 = 1$,
$\alpha_{k+2} = \alpha_{k+1} + \beta_{k+1}\omega_h$). -/
def marchiAlpha (ωJ ωh : ℝ) (k : ℕ) : ℝ := (marchiState ωJ ωh k).1

/-- Second Marchi–Vila recursive sequence (0-indexed: `marchiBeta ωJ ωh k` corresponds to the
1-indexed $\beta_{k+1}$ with $\beta_1 = \omega_h \omega_J$,
$\beta_{k+2} = \beta_{k+1}\omega_J + \alpha_{k+1}\omega_J\omega_h$). -/
def marchiBeta (ωJ ωh : ℝ) (k : ℕ) : ℝ := (marchiState ωJ ωh k).2

@[simp]
theorem marchiAlpha_zero (ωJ ωh : ℝ) : marchiAlpha ωJ ωh 0 = 1 := by rfl

@[simp]
theorem marchiBeta_zero (ωJ ωh : ℝ) : marchiBeta ωJ ωh 0 = ωh * ωJ := by rfl

@[simp]
theorem marchiAlpha_succ (ωJ ωh : ℝ) (k : ℕ) :
    marchiAlpha ωJ ωh (k + 1) = marchiAlpha ωJ ωh k + marchiBeta ωJ ωh k * ωh := by rfl

@[simp]
theorem marchiBeta_succ (ωJ ωh : ℝ) (k : ℕ) :
    marchiBeta ωJ ωh (k + 1) = marchiBeta ωJ ωh k * ωJ + marchiAlpha ωJ ωh k * ωJ * ωh := by rfl

/-- The $2 \times 2$ Marchi–Vila recursion matrix $A = \begin{pmatrix} 1 & \omega_h \\
\omega_h \omega_J & \omega_J \end{pmatrix}$. -/
def marchiMatrix (ωJ ωh : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => ωh | 1, 0 => ωh * ωJ | 1, 1 => ωJ

theorem marchiMatrix_apply (ωJ ωh : ℝ) (i j : Fin 2) :
    marchiMatrix ωJ ωh i j = match i, j with
      | 0, 0 => 1 | 0, 1 => ωh | 1, 0 => ωh * ωJ | 1, 1 => ωJ := by rfl

/-- Matrix form of the Marchi–Vila recursion step
$(\alpha_{k+2}, \beta_{k+2})^T = A (\alpha_{k+1}, \beta_{k+1})^T$. -/
theorem marchiVec_succ (ωJ ωh : ℝ) (k : ℕ) :
    ![marchiAlpha ωJ ωh (k + 1), marchiBeta ωJ ωh (k + 1)] =
      marchiMatrix ωJ ωh *ᵥ ![marchiAlpha ωJ ωh k, marchiBeta ωJ ωh k] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, marchiMatrix_apply] <;> ring

/-- Iterated matrix power formula for the Marchi–Vila sequence. -/
theorem marchiVec_eq_pow (ωJ ωh : ℝ) (n : ℕ) :
    ![marchiAlpha ωJ ωh n, marchiBeta ωJ ωh n] = (marchiMatrix ωJ ωh ^ n) *ᵥ ![1, ωh * ωJ] := by
  induction n with
  | zero => simp
  | succ k ih => rw [marchiVec_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Weighted tail spin sum on `m + 1` spins with leftmost boundary linear factor `a + b * σ_0`. -/
def chainTailSum (m : ℕ) (ωJ ωh a b : ℝ) : ℝ :=
  ∑ σ : Fin (m + 1) → Bool,
    (a + b * isingSpin (σ 0)) *
      (∏ i : Fin m, (1 + ωJ * (isingSpin (σ i.castSucc) * isingSpin (σ i.succ)))) *
      (∏ i : Fin (m + 1), (1 + ωh * isingSpin (σ i)))

/-- Base evaluation of `chainTailSum` on a single remaining spin. -/
theorem chainTailSum_zero (ωJ ωh a b : ℝ) :
    chainTailSum 0 ωJ ωh a b = 2 * (a + b * ωh) := by
  unfold chainTailSum
  let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  rw [Fintype.sum_equiv e _ (fun s ↦ (a + b * isingSpin s) * (1 + ωh * isingSpin s))]
  · rw [Fintype.sum_bool]; simp only [isingSpin_true, isingSpin_false]; ring
  · intro σ; simp [e]

/-- One-step spin elimination on `chainTailSum`: summing over the leftmost spin multiplies by `2`
and advances `(a, b)` via the Marchi–Vila recurrence. -/
theorem chainTailSum_succ (m : ℕ) (ωJ ωh a b : ℝ) :
    chainTailSum (m + 1) ωJ ωh a b =
      2 * chainTailSum m ωJ ωh (a + b * ωh) (b * ωJ + a * ωJ * ωh) := by
  unfold chainTailSum
  let e : (Fin (m + 2) → Bool) ≃ Bool × (Fin (m + 1) → Bool) :=
    { toFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
      invFun := fun p ↦ Fin.cons (α := fun _ ↦ Bool) p.1 p.2
      left_inv := fun σ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨s, τ⟩ ↦ by ext <;> rfl }
  rw [Fintype.sum_equiv e _ (fun p ↦
    ((a + b * isingSpin p.1) * (1 + ωJ * (isingSpin p.1 * isingSpin (p.2 0))) *
      (1 + ωh * isingSpin p.1)) *
      ((∏ i : Fin m, (1 + ωJ * (isingSpin (p.2 i.castSucc) * isingSpin (p.2 i.succ)))) *
        (∏ i : Fin (m + 1), (1 + ωh * isingSpin (p.2 i)))))]
  · rw [Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    dsimp only
    rw [← Finset.sum_mul, Fintype.sum_bool]
    simp only [isingSpin_true, isingSpin_false]
    ring
  · intro σ
    have hprod1 :
        ∏ i : Fin (m + 1), (1 + ωJ * (isingSpin (σ i.castSucc) * isingSpin (σ i.succ))) =
          (1 + ωJ * (isingSpin (σ 0) * isingSpin (σ (0 : Fin (m + 1)).succ))) *
            ∏ i : Fin m, (1 + ωJ * (isingSpin (σ i.castSucc.succ) * isingSpin (σ i.succ.succ))) :=
      Fin.prod_univ_succ _
    have hprod2 :
        ∏ i : Fin (m + 2), (1 + ωh * isingSpin (σ i)) =
          (1 + ωh * isingSpin (σ 0)) * ∏ i : Fin (m + 1), (1 + ωh * isingSpin (σ i.succ)) :=
      Fin.prod_univ_succ _
    have he1 : (e σ).1 = σ 0 := rfl
    have he2 : (e σ).2 = fun i ↦ σ i.succ := rfl
    rw [hprod1, hprod2, he1, he2]; ring

/-- Inductive spin-elimination theorem for the open 1D chain: after summing out the first `j` spins
($1 \le j \le n$), the partition function reduces to a tail sum on `n - j + 1` spins with
coefficients `marchiAlpha` and `marchiBeta` at index `j - 1` (paper's $\alpha_j, \beta_j$). -/
theorem chainOpenPartition_elim {n j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) (β J h : ℝ) :
    chainOpenPartition n β J h =
      2 ^ j * (Real.cosh (β * J)) ^ n * (Real.cosh (β * h)) ^ (n + 1) *
        chainTailSum (n - j) (Real.tanh (β * J)) (Real.tanh (β * h))
          (marchiAlpha (Real.tanh (β * J)) (Real.tanh (β * h)) (j - 1))
          (marchiBeta (Real.tanh (β * J)) (Real.tanh (β * h)) (j - 1)) := by
  have hbase :
      chainOpenPartition n β J h =
        (Real.cosh (β * J)) ^ n * (Real.cosh (β * h)) ^ (n + 1) *
          chainTailSum n (Real.tanh (β * J)) (Real.tanh (β * h)) 1 0 := by
    rw [chainOpenPartition_eq_cosh_prod]; congr 1; unfold chainTailSum
    exact Finset.sum_congr rfl fun σ _ ↦ by ring
  rw [hbase]
  suffices htail : ∀ j, 1 ≤ j → j ≤ n →
      chainTailSum n (Real.tanh (β * J)) (Real.tanh (β * h)) 1 0 =
        2 ^ j * chainTailSum (n - j) (Real.tanh (β * J)) (Real.tanh (β * h))
          (marchiAlpha (Real.tanh (β * J)) (Real.tanh (β * h)) (j - 1))
          (marchiBeta (Real.tanh (β * J)) (Real.tanh (β * h)) (j - 1)) by
    rw [htail j hj1 hjn]; ring
  intro j
  induction j with
  | zero => intro h0; omega
  | succ k ih =>
      intro _ hkn
      by_cases hk0 : k = 0
      · subst hk0
        have hn : n = (n - 1) + 1 := by omega
        conv_lhs => rw [hn]
        rw [chainTailSum_succ]
        simp only [Nat.add_sub_cancel, marchiAlpha_zero, marchiBeta_zero]
        congr 2 <;> ring
      · rw [ih (by omega) (by omega), show n - k = (n - (k + 1)) + 1 by omega, chainTailSum_succ]
        rw [← marchiAlpha_succ, ← marchiBeta_succ, show k - 1 + 1 = k by omega]
        simp only [Nat.add_sub_cancel]; ring

/-- Exact reduction of the open 1D Ising chain partition function on `n + 1` spins to
`marchiAlpha`: $Z_{n+1} = 2^{n+1} (\cosh \beta J)^n (\cosh \beta h)^{n+1} \alpha_{n+1}$. -/
theorem chainOpenPartition_eq_marchiAlpha (n : ℕ) (β J h : ℝ) :
    chainOpenPartition n β J h =
      2 ^ (n + 1) * (Real.cosh (β * J)) ^ n * (Real.cosh (β * h)) ^ (n + 1) *
        marchiAlpha (Real.tanh (β * J)) (Real.tanh (β * h)) n := by
  cases n with
  | zero =>
      rw [chainOpenPartition_eq_cosh_prod]
      have h0 :
          (∑ σ : Fin 1 → Bool,
            (∏ i : Fin 0,
              (1 + Real.tanh (β * J) * (isingSpin (σ i.castSucc) * isingSpin (σ i.succ)))) *
            (∏ i : Fin 1, (1 + Real.tanh (β * h) * isingSpin (σ i)))) =
          chainTailSum 0 (Real.tanh (β * J)) (Real.tanh (β * h)) 1 0 := by
        unfold chainTailSum; exact Finset.sum_congr rfl fun σ _ ↦ by ring
      rw [h0, chainTailSum_zero, marchiAlpha_zero]; ring
  | succ m =>
      rw [chainOpenPartition_elim (n := m + 1) (j := m + 1) (by omega) le_rfl]
      simp only [Nat.sub_self, Nat.add_sub_cancel]
      rw [chainTailSum_zero, ← marchiAlpha_succ]; ring

/-- Discriminant $\Delta = (1 - \omega_J)^2 + 4 \omega_J \omega_h^2$ of `marchiMatrix`. -/
def marchiDisc (ωJ ωh : ℝ) : ℝ := (1 - ωJ) ^ 2 + 4 * ωJ * ωh ^ 2

/-- Definitional formula for `marchiDisc`. -/
theorem marchiDisc_def (ωJ ωh : ℝ) :
    marchiDisc ωJ ωh = (1 - ωJ) ^ 2 + 4 * ωJ * ωh ^ 2 := by rfl

/-- Larger eigenvalue $\lambda_1 = \frac{1}{2}(1 + \omega_J + \sqrt{\Delta})$ of `marchiMatrix`. -/
noncomputable def marchiEig₁ (ωJ ωh : ℝ) : ℝ :=
  (1 + ωJ + Real.sqrt (marchiDisc ωJ ωh)) / 2

/-- Definitional formula for `marchiEig₁`. -/
theorem marchiEig₁_def (ωJ ωh : ℝ) :
    marchiEig₁ ωJ ωh = (1 + ωJ + Real.sqrt (marchiDisc ωJ ωh)) / 2 := by rfl

/-- Smaller eigenvalue $\lambda_2 = \frac{1}{2}(1 + \omega_J - \sqrt{\Delta})$ of `marchiMatrix`. -/
noncomputable def marchiEig₂ (ωJ ωh : ℝ) : ℝ :=
  (1 + ωJ - Real.sqrt (marchiDisc ωJ ωh)) / 2

/-- Definitional formula for `marchiEig₂`. -/
theorem marchiEig₂_def (ωJ ωh : ℝ) :
    marchiEig₂ ωJ ωh = (1 + ωJ - Real.sqrt (marchiDisc ωJ ωh)) / 2 := by rfl

/-- Strict positivity of the Marchi–Vila discriminant for $|\omega_J| < 1$ and
$|\omega_h| < 1$. -/
theorem marchiDisc_pos {ωJ ωh : ℝ} (hJ : |ωJ| < 1) (hh : |ωh| < 1) :
    0 < marchiDisc ωJ ωh := by
  rw [marchiDisc_def]; rw [abs_lt] at hJ hh
  by_cases hJ0 : 0 ≤ ωJ
  · have h1 : 0 < (1 - ωJ) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 ≤ 4 * ωJ * ωh ^ 2 := by positivity
    linarith
  · push Not at hJ0
    have _hrew : (1 - ωJ) ^ 2 + 4 * ωJ * ωh ^ 2 = (1 + ωJ) ^ 2 - 4 * ωJ * (1 - ωh ^ 2) := by ring
    have h1 : 0 < (1 + ωJ) ^ 2 := sq_pos_of_pos (by linarith)
    have h2 : 0 < 1 - ωh ^ 2 := by nlinarith
    nlinarith

/-- Sum of the Marchi–Vila eigenvalues: $\lambda_1 + \lambda_2 = 1 + \omega_J$. -/
theorem marchiEig_add (ωJ ωh : ℝ) : marchiEig₁ ωJ ωh + marchiEig₂ ωJ ωh = 1 + ωJ := by
  rw [marchiEig₁_def, marchiEig₂_def]; ring

/-- Difference of the Marchi–Vila eigenvalues: $\lambda_1 - \lambda_2 = \sqrt{\Delta}$. -/
theorem marchiEig_sub (ωJ ωh : ℝ) :
    marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh = Real.sqrt (marchiDisc ωJ ωh) := by
  rw [marchiEig₁_def, marchiEig₂_def]; ring

/-- Product of the Marchi–Vila eigenvalues: $\lambda_1 \lambda_2 = \omega_J (1 - \omega_h^2)$. -/
theorem marchiEig_mul {ωJ ωh : ℝ} (hΔ : 0 ≤ marchiDisc ωJ ωh) :
    marchiEig₁ ωJ ωh * marchiEig₂ ωJ ωh = ωJ * (1 - ωh ^ 2) := by
  rw [marchiEig₁_def, marchiEig₂_def]
  have hsq : Real.sqrt (marchiDisc ωJ ωh) ^ 2 = marchiDisc ωJ ωh := Real.sq_sqrt hΔ
  rw [marchiDisc_def] at hsq ⊢
  nlinarith

/-- Strict separation of the Marchi–Vila eigenvalues for $|\omega_J| < 1$ and $|\omega_h| < 1$. -/
theorem marchiEig₂_lt_marchiEig₁ {ωJ ωh : ℝ} (hJ : |ωJ| < 1) (hh : |ωh| < 1) :
    marchiEig₂ ωJ ωh < marchiEig₁ ωJ ωh := by
  have hsub := marchiEig_sub ωJ ωh
  have hpos : 0 < Real.sqrt (marchiDisc ωJ ωh) := Real.sqrt_pos.mpr (marchiDisc_pos hJ hh)
  linarith

/-- Positivity of $\lambda_2 > 0$ in the ferromagnetic regime $\omega_J > 0$, $|\omega_h| < 1$. -/
theorem marchiEig₂_pos {ωJ ωh : ℝ} (hJ0 : 0 < ωJ) (hh : |ωh| < 1) :
    0 < marchiEig₂ ωJ ωh := by
  have hΔ : 0 ≤ marchiDisc ωJ ωh := by rw [marchiDisc_def]; positivity
  have hprod : 0 < marchiEig₁ ωJ ωh * marchiEig₂ ωJ ωh := by
    rw [marchiEig_mul hΔ]; rw [abs_lt] at hh; exact mul_pos hJ0 (by nlinarith)
  have hpos1 : 0 < marchiEig₁ ωJ ωh := by
    rw [marchiEig₁_def]; linarith [Real.sqrt_nonneg (marchiDisc ωJ ωh)]
  nlinarith

/-- Characteristic determinant identity $\det(A - \lambda_1 I) = 0$. -/
theorem marchiEig₁_char {ωJ ωh : ℝ} (hΔ : 0 ≤ marchiDisc ωJ ωh) :
    (marchiMatrix ωJ ωh - marchiEig₁ ωJ ωh • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  have hadd := marchiEig_add ωJ ωh
  have hmul := marchiEig_mul hΔ
  have hq := congrArg (marchiEig₁ ωJ ωh * ·) hadd
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, marchiMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, Fin.zero_ne_one, h10, ↓reduceIte, mul_one, mul_zero, sub_zero]
  linarith

/-- Characteristic determinant identity $\det(A - \lambda_2 I) = 0$. -/
theorem marchiEig₂_char {ωJ ωh : ℝ} (hΔ : 0 ≤ marchiDisc ωJ ωh) :
    (marchiMatrix ωJ ωh - marchiEig₂ ωJ ωh • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  have hadd := marchiEig_add ωJ ωh
  have hmul := marchiEig_mul hΔ
  have hq := congrArg (marchiEig₂ ωJ ωh * ·) hadd
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, marchiMatrix_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fin.isValue, Fin.zero_ne_one, h10, ↓reduceIte, mul_one, mul_zero, sub_zero]
  linarith

/-- Eigenvector matrix $C = \begin{pmatrix} 1 & 1 \\ (\lambda_1 - 1)/\omega_h &
(\lambda_2 - 1)/\omega_h \end{pmatrix}$ diagonalizing `marchiMatrix ωJ ωh` for $\omega_h \ne 0$. -/
noncomputable def marchiEigMat (ωJ ωh : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => (marchiEig₁ ωJ ωh - 1) / ωh
    | 1, 1 => (marchiEig₂ ωJ ωh - 1) / ωh

theorem marchiEigMat_apply (ωJ ωh : ℝ) (i j : Fin 2) :
    marchiEigMat ωJ ωh i j = match i, j with
      | 0, 0 => 1 | 0, 1 => 1
      | 1, 0 => (marchiEig₁ ωJ ωh - 1) / ωh
      | 1, 1 => (marchiEig₂ ωJ ωh - 1) / ωh := by rfl

/-- Determinant of the eigenvector matrix `marchiEigMat ωJ ωh` for $\omega_h \ne 0$. -/
theorem marchiEigMat_det {ωJ ωh : ℝ} (hh0 : ωh ≠ 0) :
    (marchiEigMat ωJ ωh).det = -(marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh) / ωh := by
  rw [Matrix.det_fin_two]; simp only [marchiEigMat_apply, Fin.isValue]; field_simp [hh0]; ring

/-- Eigenvector matrix equation $A C = C \mathrm{diag}(\lambda_1, \lambda_2)$ for
$\omega_h \ne 0$. -/
theorem marchiMatrix_mul_eigMat {ωJ ωh : ℝ} (hΔ : 0 ≤ marchiDisc ωJ ωh) (hh0 : ωh ≠ 0) :
    marchiMatrix ωJ ωh * marchiEigMat ωJ ωh =
      marchiEigMat ωJ ωh * Matrix.diagonal ![marchiEig₁ ωJ ωh, marchiEig₂ ωJ ωh] := by
  have h10 : (1 : Fin 2) ≠ 0 := Fin.zero_ne_one.symm
  have hadd := marchiEig_add ωJ ωh
  have hmul := marchiEig_mul hΔ
  have hq1 : marchiEig₁ ωJ ωh * (marchiEig₁ ωJ ωh + marchiEig₂ ωJ ωh) =
      marchiEig₁ ωJ ωh * (1 + ωJ) := congrArg (marchiEig₁ ωJ ωh * ·) hadd
  have hq2 : marchiEig₂ ωJ ωh * (marchiEig₁ ωJ ωh + marchiEig₂ ωJ ωh) =
      marchiEig₂ ωJ ωh * (1 + ωJ) := congrArg (marchiEig₂ ωJ ωh * ·) hadd
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, marchiMatrix_apply, marchiEigMat_apply,
      Matrix.diagonal_apply, Fin.isValue, Fin.mk_zero, Fin.mk_one, Fin.zero_ne_one, h10,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero, zero_add] <;>
    field_simp [hh0] <;> linarith

/-- Similarity diagonalization $C^{-1} A C = \mathrm{diag}(\lambda_1, \lambda_2)$ for
$|\omega_J| < 1$, $|\omega_h| < 1$, and $\omega_h \ne 0$. -/
theorem marchiMatrix_diag {ωJ ωh : ℝ} (hJ : |ωJ| < 1) (hh : |ωh| < 1) (hh0 : ωh ≠ 0) :
    (marchiEigMat ωJ ωh)⁻¹ * marchiMatrix ωJ ωh * marchiEigMat ωJ ωh =
      Matrix.diagonal ![marchiEig₁ ωJ ωh, marchiEig₂ ωJ ωh] := by
  have hΔ : 0 < marchiDisc ωJ ωh := marchiDisc_pos hJ hh
  have hdet : IsUnit (marchiEigMat ωJ ωh).det := by
    rw [marchiEigMat_det hh0, isUnit_iff_ne_zero]
    exact div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr (marchiEig₂_lt_marchiEig₁ hJ hh).ne')) hh0
  rw [Matrix.mul_assoc, marchiMatrix_mul_eigMat hΔ.le hh0, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- First Marchi–Vila expansion coefficient
$u_1 = \frac{\omega_h^2 \omega_J - \lambda_2 + 1}{\lambda_1 - \lambda_2}$. -/
noncomputable def marchiU₁ (ωJ ωh : ℝ) : ℝ :=
  (ωh ^ 2 * ωJ - marchiEig₂ ωJ ωh + 1) / (marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh)

/-- Definitional formula for `marchiU₁`. -/
theorem marchiU₁_def (ωJ ωh : ℝ) :
    marchiU₁ ωJ ωh =
      (ωh ^ 2 * ωJ - marchiEig₂ ωJ ωh + 1) / (marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh) := by rfl

/-- Second Marchi–Vila expansion coefficient
$v_1 = \frac{-\omega_h^2 \omega_J + \lambda_1 - 1}{\lambda_1 - \lambda_2}$. -/
noncomputable def marchiV₁ (ωJ ωh : ℝ) : ℝ :=
  (-ωh ^ 2 * ωJ + marchiEig₁ ωJ ωh - 1) / (marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh)

/-- Definitional formula for `marchiV₁`. -/
theorem marchiV₁_def (ωJ ωh : ℝ) :
    marchiV₁ ωJ ωh =
      (-ωh ^ 2 * ωJ + marchiEig₁ ωJ ωh - 1) / (marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh) := by rfl

private lemma marchiAlpha_and_beta_closedForm {ωJ ωh : ℝ} (hJ : |ωJ| < 1) (hh : |ωh| < 1) (n : ℕ) :
    marchiAlpha ωJ ωh n =
      marchiEig₁ ωJ ωh ^ n * marchiU₁ ωJ ωh + marchiEig₂ ωJ ωh ^ n * marchiV₁ ωJ ωh ∧
    marchiBeta ωJ ωh n =
      ωh * ωJ / (marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh) *
        (marchiEig₁ ωJ ωh ^ (n + 1) - marchiEig₂ ωJ ωh ^ (n + 1)) := by
  have hΔ : 0 < marchiDisc ωJ ωh := marchiDisc_pos hJ hh
  have hdiff : marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh ≠ 0 :=
    sub_ne_zero.mpr (marchiEig₂_lt_marchiEig₁ hJ hh).ne'
  have hadd := marchiEig_add ωJ ωh
  have hmul := marchiEig_mul hΔ.le
  have hu :
      (ωh ^ 2 * ωJ - marchiEig₂ ωJ ωh + 1) + ωh ^ 2 * ωJ * marchiEig₁ ωJ ωh =
        marchiEig₁ ωJ ωh * (ωh ^ 2 * ωJ - marchiEig₂ ωJ ωh + 1) := by nlinarith
  have hv :
      (-ωh ^ 2 * ωJ + marchiEig₁ ωJ ωh - 1) - ωh ^ 2 * ωJ * marchiEig₂ ωJ ωh =
        marchiEig₂ ωJ ωh * (-ωh ^ 2 * ωJ + marchiEig₁ ωJ ωh - 1) := by nlinarith
  have hq1 : marchiEig₁ ωJ ωh * ωJ + (ωh ^ 2 * ωJ - marchiEig₂ ωJ ωh + 1) =
      marchiEig₁ ωJ ωh ^ 2 := by
    have := congrArg (marchiEig₁ ωJ ωh * ·) hadd; linarith
  have hq2 : -marchiEig₂ ωJ ωh * ωJ + (-ωh ^ 2 * ωJ + marchiEig₁ ωJ ωh - 1) =
      -(marchiEig₂ ωJ ωh ^ 2) := by
    have := congrArg (marchiEig₂ ωJ ωh * ·) hadd; linarith
  induction n with
  | zero =>
      simp only [marchiAlpha_zero, marchiBeta_zero, pow_zero, one_mul, marchiU₁_def, marchiV₁_def]
      constructor <;> (field_simp [hdiff]; ring)
  | succ k ih =>
      rcases ih with ⟨ihα, ihβ⟩
      rw [marchiAlpha_succ, marchiBeta_succ, ihα, ihβ, marchiU₁_def, marchiV₁_def]
      constructor
      · field_simp [hdiff]
        linear_combination (marchiEig₁ ωJ ωh ^ k) * hu + (marchiEig₂ ωJ ωh ^ k) * hv
      · field_simp [hdiff]
        linear_combination (ωh * ωJ * marchiEig₁ ωJ ωh ^ k) * hq1 +
          (ωh * ωJ * marchiEig₂ ωJ ωh ^ k) * hq2

/-- Closed-form spectral expression $\alpha_{n+1} = \lambda_1^n u_1 + \lambda_2^n v_1$ for all
$|\omega_J| < 1$ and $|\omega_h| < 1$ (valid also at $\omega_h = 0$). -/
theorem marchiAlpha_closedForm {ωJ ωh : ℝ} (hJ : |ωJ| < 1) (hh : |ωh| < 1) (n : ℕ) :
    marchiAlpha ωJ ωh n =
      marchiEig₁ ωJ ωh ^ n * marchiU₁ ωJ ωh + marchiEig₂ ωJ ωh ^ n * marchiV₁ ωJ ωh :=
  (marchiAlpha_and_beta_closedForm hJ hh n).1

/-- Closed-form spectral expression for $\beta_{n+1}$ when $\omega_h \ne 0$. -/
theorem marchiBeta_closedForm {ωJ ωh : ℝ} (hJ : |ωJ| < 1) (hh : |ωh| < 1) (hh0 : ωh ≠ 0) (n : ℕ) :
    marchiBeta ωJ ωh n =
      ((marchiEig₁ ωJ ωh - 1) / ωh) * marchiEig₁ ωJ ωh ^ n * marchiU₁ ωJ ωh +
      ((marchiEig₂ ωJ ωh - 1) / ωh) * marchiEig₂ ωJ ωh ^ n * marchiV₁ ωJ ωh := by
  rw [(marchiAlpha_and_beta_closedForm hJ hh n).2, marchiU₁_def, marchiV₁_def]
  have hdiff : marchiEig₁ ωJ ωh - marchiEig₂ ωJ ωh ≠ 0 :=
    sub_ne_zero.mpr (marchiEig₂_lt_marchiEig₁ hJ hh).ne'
  have hadd := marchiEig_add ωJ ωh
  have hmul := marchiEig_mul (marchiDisc_pos hJ hh).le
  have h1 : (marchiEig₁ ωJ ωh - 1) * (ωh ^ 2 * ωJ - marchiEig₂ ωJ ωh + 1) =
      ωh ^ 2 * ωJ * marchiEig₁ ωJ ωh := by nlinarith
  have h2 : (marchiEig₂ ωJ ωh - 1) * (-ωh ^ 2 * ωJ + marchiEig₁ ωJ ωh - 1) =
      -(ωh ^ 2 * ωJ * marchiEig₂ ωJ ωh) := by nlinarith
  field_simp [hdiff, hh0]
  linear_combination -(marchiEig₁ ωJ ωh ^ n) * h1 - (marchiEig₂ ωJ ωh ^ n) * h2

/-- **Main Theorem of Appendix 1**: exact closed-form Marchi–Vila partition function of the open
1D Ising chain on `n + 1` spins in an arbitrary external field `h`. -/
theorem chainOpenPartition_closedForm (n : ℕ) (β J h : ℝ) :
    chainOpenPartition n β J h =
      2 ^ (n + 1) * (Real.cosh (β * J)) ^ n * (Real.cosh (β * h)) ^ (n + 1) *
        (marchiEig₁ (Real.tanh (β * J)) (Real.tanh (β * h)) ^ n *
          marchiU₁ (Real.tanh (β * J)) (Real.tanh (β * h)) +
         marchiEig₂ (Real.tanh (β * J)) (Real.tanh (β * h)) ^ n *
          marchiV₁ (Real.tanh (β * J)) (Real.tanh (β * h))) := by
  rw [chainOpenPartition_eq_marchiAlpha,
    marchiAlpha_closedForm (abs_tanh_lt_one (β * J)) (abs_tanh_lt_one (β * h))]

/-- Zero-field specialization of the open 1D Ising chain partition function:
$Z_{n+1}(\beta, J, 0) = 2^{n+1} (\cosh \beta J)^n$. -/
theorem chainOpenPartition_zero_field (n : ℕ) (β J : ℝ) :
    chainOpenPartition n β J 0 = 2 ^ (n + 1) * Real.cosh (β * J) ^ n := by
  rw [chainOpenPartition_closedForm]
  have hsub_pos : 0 < 1 - Real.tanh (β * J) := by linarith [(abs_lt.mp (abs_tanh_lt_one (β * J))).2]
  have hsqrt : Real.sqrt (marchiDisc (Real.tanh (β * J)) 0) = 1 - Real.tanh (β * J) := by
    rw [marchiDisc_def, show (1 - Real.tanh (β * J)) ^ 2 + 4 * Real.tanh (β * J) * 0 ^ 2 =
      (1 - Real.tanh (β * J)) ^ 2 by ring, Real.sqrt_sq hsub_pos.le]
  have he1 : marchiEig₁ (Real.tanh (β * J)) 0 = 1 := by rw [marchiEig₁_def, hsqrt]; ring
  have he2 : marchiEig₂ (Real.tanh (β * J)) 0 = Real.tanh (β * J) := by
    rw [marchiEig₂_def, hsqrt]; ring
  have hu1 : marchiU₁ (Real.tanh (β * J)) 0 = 1 := by
    rw [marchiU₁_def, he1, he2]; field_simp [hsub_pos.ne']; ring
  have hv1 : marchiV₁ (Real.tanh (β * J)) 0 = 0 := by rw [marchiV₁_def, he1, he2]; ring
  simp only [mul_zero, Real.cosh_zero, one_pow, mul_one, Real.tanh_zero, he1, he2, hu1, hv1]
  ring

/-! ### Part 2: Appendix 2 — Wang et al. Inductive 1D Closed Ring -/

/-- Standard $2 \times 2$ transfer matrix $T = \begin{pmatrix} e^{\beta(J+h)} & e^{-\beta J} \\
e^{-\beta J} & e^{\beta(J-h)} \end{pmatrix}$ of the periodic 1D Ising ring. -/
noncomputable def ringTransferMatrix (β J h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.exp (β * (J + h)) | 0, 1 => Real.exp (-β * J)
    | 1, 0 => Real.exp (-β * J)      | 1, 1 => Real.exp (β * (J - h))

theorem ringTransferMatrix_apply (β J h : ℝ) (i j : Fin 2) :
    ringTransferMatrix β J h i j = match i, j with
      | 0, 0 => Real.exp (β * (J + h)) | 0, 1 => Real.exp (-β * J)
      | 1, 0 => Real.exp (-β * J)      | 1, 1 => Real.exp (β * (J - h)) := by rfl

/-- Dominant eigenvalue $\lambda_+ = e^{\beta J}(\cosh \beta h + \sqrt{\sinh^2 \beta h +
e^{-4\beta J}})$ of `ringTransferMatrix β J h`. -/
noncomputable def ringEigPos (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * (Real.cosh (β * h) + Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)))

/-- Definitional formula for `ringEigPos`. -/
theorem ringEigPos_def (β J h : ℝ) :
    ringEigPos β J h = Real.exp (β * J) *
      (Real.cosh (β * h) + Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))) := by rfl

/-- Subdominant eigenvalue $\lambda_- = e^{\beta J}(\cosh \beta h - \sqrt{\sinh^2 \beta h +
e^{-4\beta J}})$ of `ringTransferMatrix β J h`. -/
noncomputable def ringEigNeg (β J h : ℝ) : ℝ :=
  Real.exp (β * J) * (Real.cosh (β * h) - Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)))

/-- Definitional formula for `ringEigNeg`. -/
theorem ringEigNeg_def (β J h : ℝ) :
    ringEigNeg β J h = Real.exp (β * J) *
      (Real.cosh (β * h) - Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J))) := by rfl

/-- Strict positivity of the dominant transfer-matrix eigenvalue $\lambda_+ > 0$. -/
theorem ringEigPos_pos (β J h : ℝ) : 0 < ringEigPos β J h := by
  rw [ringEigPos_def]
  have _h1 : 0 < Real.exp (β * J) := Real.exp_pos _
  have _h2 : 0 < Real.cosh (β * h) := Real.cosh_pos _
  have _h3 : 0 ≤ Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)) := Real.sqrt_nonneg _
  positivity

/-- Strict dominance $|\lambda_-| < \lambda_+$ for all $\beta, J, h \in \mathbb{R}$. -/
theorem ringEigPos_gt_abs_ringEigNeg (β J h : ℝ) :
    |ringEigNeg β J h| < ringEigPos β J h := by
  rw [ringEigPos_def, ringEigNeg_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  have hc : 0 < Real.cosh (β * h) := Real.cosh_pos _
  have hr : 0 < Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)) :=
    Real.sqrt_pos.mpr (by positivity)
  rw [abs_lt]; constructor <;> linarith

/-- Trace identity $\lambda_+ + \lambda_- = \mathrm{Tr}(T)$. -/
theorem ringEig_add (β J h : ℝ) :
    ringEigPos β J h + ringEigNeg β J h = (ringTransferMatrix β J h).trace := by
  rw [ringEigPos_def, ringEigNeg_def, Matrix.trace_fin_two]
  simp only [ringTransferMatrix_apply, Fin.isValue, Real.cosh_eq]
  have h1 : Real.exp (β * J) * Real.exp (β * h) = Real.exp (β * (J + h)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (β * J) * Real.exp (-(β * h)) = Real.exp (β * (J - h)) := by
    rw [← Real.exp_add]; congr 1; ring
  linear_combination h1 + h2

/-- Determinant identity $\lambda_+ \lambda_- = \det(T)$. -/
theorem ringEig_mul (β J h : ℝ) :
    ringEigPos β J h * ringEigNeg β J h = (ringTransferMatrix β J h).det := by
  rw [ringEigPos_def, ringEigNeg_def, Matrix.det_fin_two]
  simp only [ringTransferMatrix_apply, Fin.isValue]
  have hsq : Real.sqrt (Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J)) ^ 2 =
      Real.sinh (β * h) ^ 2 + Real.exp (-4 * β * J) := Real.sq_sqrt (by positivity)
  have hch : Real.cosh (β * h) ^ 2 - Real.sinh (β * h) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have he1 :
      Real.exp (β * J) * Real.exp (β * J) = Real.exp (β * (J + h)) * Real.exp (β * (J - h)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have he2 : Real.exp (β * J) * Real.exp (β * J) * Real.exp (-4 * β * J) =
      Real.exp (-β * J) * Real.exp (-β * J) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  linear_combination -(Real.exp (β * J) ^ 2) * hsq + (Real.exp (β * J) ^ 2) * hch + he1 - he2

/-- Spectral trace formula for every power of the periodic 1D transfer matrix:
$\mathrm{Tr}(T^N) = \lambda_+^N + \lambda_-^N$. -/
theorem trace_ringTransferMatrix_pow (N : ℕ) (β J h : ℝ) :
    ((ringTransferMatrix β J h) ^ N).trace = ringEigPos β J h ^ N + ringEigNeg β J h ^ N := by
  let T := ringTransferMatrix β J h
  let s := ringEigPos β J h + ringEigNeg β J h
  let p := ringEigPos β J h * ringEigNeg β J h
  have hCH : T ^ 2 = s • T - p • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [show s = T.trace from ringEig_add β J h, show p = T.det from ringEig_mul β J h, sq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [T, Matrix.mul_apply, Matrix.trace_fin_two, Matrix.det_fin_two, Fin.sum_univ_two,
        ringTransferMatrix_apply] <;>
      ring
  have hrec : ∀ k : ℕ, (T ^ (k + 2)).trace = s * (T ^ (k + 1)).trace - p * (T ^ k).trace := by
    intro k
    have hpow : T ^ (k + 2) = s • (T ^ (k + 1)) - p • (T ^ k) := by
      calc T ^ (k + 2) = T ^ k * T ^ 2 := pow_add T k 2
        _ = T ^ k * (s • T - p • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by rw [hCH]
        _ = s • (T ^ (k + 1)) - p • (T ^ k) := by
              rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, ← pow_succ, Matrix.mul_one]
    rw [hpow, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
  suffices hpair : ∀ k : ℕ,
      (T ^ k).trace = ringEigPos β J h ^ k + ringEigNeg β J h ^ k ∧
      (T ^ (k + 1)).trace = ringEigPos β J h ^ (k + 1) + ringEigNeg β J h ^ (k + 1) from
    (hpair N).1
  intro k
  induction k with
  | zero =>
      refine ⟨by simp; norm_num, ?_⟩
      simpa only [zero_add, pow_one] using (ringEig_add β J h).symm
  | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec m, ih.2, ih.1]; dsimp only [s, p]; ring

/-- Boundary-spin sector partition function $Z_N^{b_1 b_N}$ of the periodic 1D Ising ring on
`Fin N`, filtering spin configurations with $\sigma_0 = b_1$ and $\sigma_{N-1} = b_N$
(for $N \ge 1$). -/
noncomputable def ringBoundaryPartition (N : ℕ) (β J h : ℝ) (b₁ bₙ : Bool) : ℝ :=
  if hN : 0 < N then
    ∑ σ ∈ Finset.univ.filter (fun σ : Fin N → Bool ↦
      σ ⟨0, hN⟩ = b₁ ∧ σ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ = bₙ),
      Real.exp (-β * chainClosedEnergy N J h σ)
  else 0

/-- Four-component boundary-spin partition vector
$\vec{z}_N = (Z_N^{\uparrow\uparrow}, Z_N^{\uparrow\downarrow}, Z_N^{\downarrow\uparrow},
Z_N^{\downarrow\downarrow})^T$. -/
noncomputable def ringPartitionVec (N : ℕ) (β J h : ℝ) : Fin 4 → ℝ :=
  ![ringBoundaryPartition N β J h true true, ringBoundaryPartition N β J h true false,
    ringBoundaryPartition N β J h false true, ringBoundaryPartition N β J h false false]

/-- Decomposition $Z_N = Z_N^{\uparrow\uparrow} + Z_N^{\uparrow\downarrow} +
Z_N^{\downarrow\uparrow} + Z_N^{\downarrow\downarrow}$ for $N \ge 1$. -/
theorem chainClosedPartition_eq_sum_ringPartitionVec {N : ℕ} (hN : 1 ≤ N) (β J h : ℝ) :
    chainClosedPartition N β J h = ∑ i : Fin 4, ringPartitionVec N β J h i := by
  have hpos : 0 < N := by omega
  rw [chainClosedPartition_def, Fin.sum_univ_four]
  simp only [ringPartitionVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, ringBoundaryPartition, hpos,
    ↓reduceDIte, Finset.sum_filter]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  cases h0 : σ ⟨0, hpos⟩ <;> cases h1 : σ ⟨N - 1, Nat.sub_lt hpos Nat.one_pos⟩ <;> simp

/-- Base case $N = 1$ of the boundary-spin vector:
$\vec{z}_1 = (e^{\beta(J+h)}, 0, 0, e^{\beta(J-h)})^T$. -/
theorem ringPartitionVec_one (β J h : ℝ) :
    ringPartitionVec 1 β J h = ![Real.exp (β * (J + h)), 0, 0, Real.exp (β * (J - h))] := by
  have heval : ∀ b₁ b₂ : Bool,
      ringBoundaryPartition 1 β J h b₁ b₂ =
        if b₁ = b₂ then Real.exp (β * (J + h * isingSpin b₁)) else 0 := by
    intro b₁ b₂
    unfold ringBoundaryPartition
    simp only [Nat.one_pos, ↓reduceDIte, Finset.sum_filter]
    let e : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    rw [Fintype.sum_equiv e _ (fun s ↦
      if s = b₁ ∧ s = b₂ then Real.exp (β * (J + h * isingSpin s)) else 0)]
    · rw [Fintype.sum_bool]; cases b₁ <;> cases b₂ <;> simp
    · intro σ
      have h0 : σ ⟨0, Nat.one_pos⟩ = e σ := rfl
      have hE : -β * chainClosedEnergy 1 J h σ = β * (J + h * isingSpin (e σ)) := by
        rw [chainClosedEnergy_def, Fin.sum_univ_one, Fin.sum_univ_one]
        have hn : finNext (0 : Fin 1) = 0 := Fin.ext rfl
        have hsq : isingSpin (σ 0) * isingSpin (σ 0) = 1 := by cases σ 0 <;> simp
        rw [hn, hsq]; change -β * (-J * 1 - h * isingSpin (e σ)) = _; ring
      simp only [Nat.sub_self, h0, hE]
  ext i
  fin_cases i
  · simp [ringPartitionVec, heval]
  · simp [ringPartitionVec, heval]
  · simp [ringPartitionVec, heval]
  · simp [ringPartitionVec, heval, sub_eq_add_neg]

/-- Upper-left $2 \times 2$ block $M_{11}$ of the Wang et al. recurrence matrix. -/
noncomputable def wangBlock₁₁ (β J h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.exp (β * (J + h))   | 0, 1 => Real.exp (β * (J + h))
    | 1, 0 => Real.exp (-β * (3 * J + h)) | 1, 1 => Real.exp (β * (J - h))

theorem wangBlock₁₁_apply (β J h : ℝ) (i j : Fin 2) :
    wangBlock₁₁ β J h i j = match i, j with
      | 0, 0 => Real.exp (β * (J + h))   | 0, 1 => Real.exp (β * (J + h))
      | 1, 0 => Real.exp (-β * (3 * J + h)) | 1, 1 => Real.exp (β * (J - h)) := by rfl

/-- Lower-right $2 \times 2$ block $M_{22}$ of the Wang et al. recurrence matrix. -/
noncomputable def wangBlock₂₂ (β J h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.exp (β * (J + h)) | 0, 1 => Real.exp (-β * (3 * J - h))
    | 1, 0 => Real.exp (β * (J - h)) | 1, 1 => Real.exp (β * (J - h))

theorem wangBlock₂₂_apply (β J h : ℝ) (i j : Fin 2) :
    wangBlock₂₂ β J h i j = match i, j with
      | 0, 0 => Real.exp (β * (J + h)) | 0, 1 => Real.exp (-β * (3 * J - h))
      | 1, 0 => Real.exp (β * (J - h)) | 1, 1 => Real.exp (β * (J - h)) := by rfl

/-- $4 \times 4$ block-diagonal matrix constructed from two $2 \times 2$ blocks `A` and `B`. -/
def blockDiag2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 2 then
      if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
    else
      if j.val < 2 then 0 else B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩

theorem blockDiag2_apply (A B : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 4) :
    blockDiag2 A B i j =
      if hi : i.val < 2 then
        if hj : j.val < 2 then A ⟨i.val, hi⟩ ⟨j.val, hj⟩ else 0
      else
        if j.val < 2 then 0 else B ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩ := by rfl

/-- The $4 \times 4$ block-diagonal Wang et al. inductive recurrence matrix
$M = \mathrm{diag}(M_{11}, M_{22})$. -/
noncomputable def wangRecurrenceMatrix (β J h : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  blockDiag2 (wangBlock₁₁ β J h) (wangBlock₂₂ β J h)

/-- Definitional block-diagonal formula for `wangRecurrenceMatrix`. -/
theorem wangRecurrenceMatrix_def (β J h : ℝ) :
    wangRecurrenceMatrix β J h = blockDiag2 (wangBlock₁₁ β J h) (wangBlock₂₂ β J h) := by rfl

private lemma chainClosedEnergy_snoc {N : ℕ} (hN : 1 ≤ N) (J h : ℝ)
    (σ : Fin N → Bool) (s : Bool) :
    chainClosedEnergy (N + 1) J h (Fin.snoc (α := fun _ ↦ Bool) σ s) =
      chainClosedEnergy N J h σ -
        J * (isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin s +
          isingSpin s * isingSpin (σ ⟨0, by omega⟩) -
          isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin (σ ⟨0, by omega⟩)) -
        h * isingSpin s := by
  let sn : Fin (N + 1) → Bool := Fin.snoc (α := fun _ ↦ Bool) σ s
  rw [chainClosedEnergy_def, chainClosedEnergy_def]
  have hfield :
      ∑ i : Fin (N + 1), isingSpin (sn i) = (∑ i : Fin N, isingSpin (σ i)) + isingSpin s := by
    rw [Fin.sum_univ_castSucc]; simp [sn, Fin.snoc_castSucc, Fin.snoc_last]
  have hbond :
      ∑ i : Fin (N + 1), isingSpin (sn i) * isingSpin (sn (finNext i)) =
        (∑ i : Fin N, isingSpin (σ i) * isingSpin (σ (finNext i))) +
          (isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin s +
            isingSpin s * isingSpin (σ ⟨0, by omega⟩) -
            isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin (σ ⟨0, by omega⟩)) := by
    rw [Fin.sum_univ_castSucc]
    have hlast_next : finNext (Fin.last N) = (⟨0, by omega⟩ : Fin N).castSucc :=
      Fin.ext (by simp [finNext_val, Fin.val_last])
    have hlast_term : isingSpin (sn (Fin.last N)) * isingSpin (sn (finNext (Fin.last N))) =
        isingSpin s * isingSpin (σ ⟨0, by omega⟩) := by
      rw [hlast_next]
      change isingSpin (Fin.snoc (α := fun _ ↦ Bool) σ s (Fin.last N)) *
        isingSpin (Fin.snoc (α := fun _ ↦ Bool) σ s (⟨0, by omega⟩ : Fin N).castSucc) = _
      rw [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hlast_term]
    let lastN : Fin N := ⟨N - 1, by omega⟩
    have hsplit1 := (Finset.add_sum_erase Finset.univ
      (fun i : Fin N ↦ isingSpin (sn i.castSucc) * isingSpin (sn (finNext i.castSucc)))
      (Finset.mem_univ lastN)).symm
    have hsplit2 := (Finset.add_sum_erase Finset.univ
      (fun i : Fin N ↦ isingSpin (σ i) * isingSpin (σ (finNext i)))
      (Finset.mem_univ lastN)).symm
    have hnext_last1 : finNext lastN.castSucc = Fin.last N := Fin.ext <| by
      simp only [finNext_val, Fin.val_castSucc, Fin.val_last, lastN]
      rw [show N - 1 + 1 = N by omega, Nat.mod_eq_of_lt (by omega)]
    have hnext_last2 : finNext lastN = ⟨0, by omega⟩ := Fin.ext <| by
      simp only [finNext_val, lastN]; rw [show N - 1 + 1 = N by omega, Nat.mod_self]
    have hrest :
        ∑ i ∈ Finset.univ.erase lastN,
          isingSpin (sn i.castSucc) * isingSpin (sn (finNext i.castSucc)) =
        ∑ i ∈ Finset.univ.erase lastN, isingSpin (σ i) * isingSpin (σ (finNext i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i.val ≠ N - 1 := fun hv ↦ Finset.ne_of_mem_erase hi (Fin.ext hv)
      have hlt : i.val + 1 < N := by have := i.isLt; omega
      have hni : finNext i.castSucc = (finNext i).castSucc := Fin.ext <| by
        simp only [finNext_val, Fin.val_castSucc]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt]
      rw [hni]; simp [sn, Fin.snoc_castSucc]
    rw [hsplit1, hsplit2, hrest, hnext_last1, hnext_last2]
    simp only [sn, Fin.snoc_castSucc, Fin.snoc_last]; ring
  change -J * (∑ i : Fin (N + 1), isingSpin (sn i) * isingSpin (sn (finNext i))) -
    h * (∑ i : Fin (N + 1), isingSpin (sn i)) = _
  rw [hfield, hbond]; ring

private lemma ringBoundaryPartition_succ {N : ℕ} (hN : 1 ≤ N) (β J h : ℝ) (b₁ bₙ : Bool) :
    ringBoundaryPartition (N + 1) β J h b₁ bₙ =
      Real.exp (β * (J * (isingSpin true * isingSpin bₙ + isingSpin bₙ * isingSpin b₁ -
        isingSpin true * isingSpin b₁) + h * isingSpin bₙ)) *
        ringBoundaryPartition N β J h b₁ true +
      Real.exp (β * (J * (isingSpin false * isingSpin bₙ + isingSpin bₙ * isingSpin b₁ -
        isingSpin false * isingSpin b₁) + h * isingSpin bₙ)) *
        ringBoundaryPartition N β J h b₁ false := by
  have hposN : 0 < N := by omega
  have hposN1 : 0 < N + 1 := by omega
  unfold ringBoundaryPartition
  simp only [hposN1, hposN, ↓reduceDIte, Finset.sum_filter]
  let e : Bool × (Fin N → Bool) ≃ (Fin (N + 1) → Bool) :=
    { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Bool) p.2 p.1
      invFun := fun σ ↦ (σ (Fin.last N), fun i ↦ σ i.castSucc)
      left_inv := fun ⟨s, σ⟩ ↦ by
        ext
        · exact Fin.snoc_last (α := fun _ ↦ Bool) s σ
        · exact Fin.snoc_castSucc (α := fun _ ↦ Bool) s σ _
      right_inv := fun σ ↦ by
        ext i
        refine Fin.lastCases (Fin.snoc_last (α := fun _ ↦ Bool) _ _)
          (fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Bool) _ _ j) i }
  rw [← Fintype.sum_equiv e (fun p ↦
    if e p ⟨0, hposN1⟩ = b₁ ∧ e p ⟨N, Nat.lt_succ_self N⟩ = bₙ then
      Real.exp (-β * chainClosedEnergy (N + 1) J h (e p))
    else 0)]
  · rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have h0 : ∀ s : Bool, e (s, σ) ⟨0, hposN1⟩ = σ ⟨0, hposN⟩ := fun s ↦ by
      change Fin.snoc (α := fun _ ↦ Bool) σ s (⟨0, hposN⟩ : Fin N).castSucc = σ ⟨0, hposN⟩
      exact Fin.snoc_castSucc (α := fun _ ↦ Bool) s σ ⟨0, hposN⟩
    have hlast : ∀ s : Bool, e (s, σ) ⟨N, Nat.lt_succ_self N⟩ = s :=
      fun s ↦ Fin.snoc_last (α := fun _ ↦ Bool) s σ
    simp_rw [h0, hlast]
    rw [Fintype.sum_bool]
    have hcollapse :
        (if σ ⟨0, hposN⟩ = b₁ ∧ true = bₙ then
            Real.exp (-β * chainClosedEnergy (N + 1) J h (e (true, σ))) else 0) +
        (if σ ⟨0, hposN⟩ = b₁ ∧ false = bₙ then
            Real.exp (-β * chainClosedEnergy (N + 1) J h (e (false, σ))) else 0) =
        if σ ⟨0, hposN⟩ = b₁ then
          Real.exp (-β * chainClosedEnergy (N + 1) J h (Fin.snoc (α := fun _ ↦ Bool) σ bₙ))
        else 0 := by cases bₙ <;> simp [e]
    rw [hcollapse, chainClosedEnergy_snoc hN]
    have hexp_eq :
        Real.exp (-β * (chainClosedEnergy N J h σ -
          J * (isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin bₙ +
            isingSpin bₙ * isingSpin (σ ⟨0, hposN⟩) -
            isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin (σ ⟨0, hposN⟩)) -
          h * isingSpin bₙ)) =
        Real.exp (β * (J * (isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin bₙ +
            isingSpin bₙ * isingSpin (σ ⟨0, hposN⟩) -
            isingSpin (σ ⟨N - 1, by omega⟩) * isingSpin (σ ⟨0, hposN⟩)) +
          h * isingSpin bₙ)) * Real.exp (-β * chainClosedEnergy N J h σ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_eq]
    by_cases hb1 : σ ⟨0, hposN⟩ = b₁
    · cases σ ⟨N - 1, Nat.sub_lt hposN Nat.one_pos⟩ <;> simp [hb1]
    · simp [hb1]
  · intro p; simp

private lemma exp_mul_add_exp_mul {a₁ a₂ b₁ b₂ x y : ℝ} (h₁ : a₁ = b₁) (h₂ : a₂ = b₂) :
    Real.exp a₁ * x + Real.exp a₂ * y = Real.exp b₁ * x + Real.exp b₂ * y := by
  rw [h₁, h₂]

/-- **Wang et al. inductive recurrence**: inserting one spin into the periodic 1D Ising ring of
length $N \ge 1$ advances the boundary-spin vector by $\vec{z}_{N+1} = M \vec{z}_N$. -/
theorem ringPartitionVec_succ {N : ℕ} (hN : 1 ≤ N) (β J h : ℝ) :
    ringPartitionVec (N + 1) β J h =
      wangRecurrenceMatrix β J h *ᵥ ringPartitionVec N β J h := by
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  ext i
  fin_cases i
  all_goals
    change ringBoundaryPartition (N + 1) β J h _ _ = _
    rw [ringBoundaryPartition_succ hN]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, ringPartitionVec,
      wangRecurrenceMatrix_def, blockDiag2_apply, wangBlock₁₁_apply, wangBlock₂₂_apply,
      Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, h3, Nat.reduceLT, ↓reduceDIte,
      ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, zero_add,
      isingSpin_true, isingSpin_false]
    exact exp_mul_add_exp_mul (by ring) (by ring)

/-- Iterated matrix power formula $\vec{z}_{N+1} = M^N \vec{z}_1$ for all $N \in \mathbb{N}$. -/
theorem ringPartitionVec_eq_pow (N : ℕ) (β J h : ℝ) :
    ringPartitionVec (N + 1) β J h =
      (wangRecurrenceMatrix β J h ^ N) *ᵥ ringPartitionVec 1 β J h := by
  induction N with
  | zero => simp
  | succ k ih => rw [ringPartitionVec_succ (by omega), ih, pow_succ', Matrix.mulVec_mulVec]

private lemma blockDiag2_pow (A B : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    blockDiag2 A B ^ k = blockDiag2 (A ^ k) (B ^ k) := by
  induction k with
  | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp [blockDiag2_apply]
  | succ m ih =>
      rw [pow_succ, ih, pow_succ A m, pow_succ B m]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, blockDiag2_apply]

/-- Vector-sum-to-trace identity: $\sum_i (A b)_i = \mathrm{Tr}(A [b, b])$ for any $2 \times 2$
matrix $A$ and column vector $b$. -/
theorem sum_mulVec_eq_trace_colPair (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) :
    ∑ i : Fin 2, (A *ᵥ b) i = (A * Matrix.of fun i _ ↦ b i).trace := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fin.sum_univ_two]

/-- Diagonal similarity matrix $\mathrm{diag}(e^{\beta(J+h/2)}, e^{-\beta(J+h/2)})$
symmetrizing `wangBlock₁₁` to `ringTransferMatrix`. -/
noncomputable def wangSymmDiag₁ (β J h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp (β * (J + h / 2)), Real.exp (-β * (J + h / 2))]

/-- Diagonal similarity matrix $\mathrm{diag}(e^{-\beta(J-h/2)}, e^{\beta(J-h/2)})$
symmetrizing `wangBlock₂₂` to `ringTransferMatrix`. -/
noncomputable def wangSymmDiag₂ (β J h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![Real.exp (-β * (J - h / 2)), Real.exp (β * (J - h / 2))]

private lemma wangSymmDiag₁_inv (β J h : ℝ) :
    (wangSymmDiag₁ β J h)⁻¹ =
      Matrix.diagonal ![Real.exp (-β * (J + h / 2)), Real.exp (β * (J + h / 2))] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wangSymmDiag₁, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]

private lemma wangSymmDiag₂_inv (β J h : ℝ) :
    (wangSymmDiag₂ β J h)⁻¹ =
      Matrix.diagonal ![Real.exp (β * (J - h / 2)), Real.exp (-β * (J - h / 2))] := by
  apply Matrix.inv_eq_right_inv
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wangSymmDiag₂, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]

/-- Diagonal symmetrization of the upper block $M_{11} = D_1 T D_1^{-1}$. -/
theorem wangBlock₁₁_eq_conj (β J h : ℝ) :
    wangBlock₁₁ β J h =
      wangSymmDiag₁ β J h * ringTransferMatrix β J h * (wangSymmDiag₁ β J h)⁻¹ := by
  rw [wangSymmDiag₁_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wangBlock₁₁_apply, ringTransferMatrix_apply, wangSymmDiag₁, Matrix.mul_apply,
      Fin.sum_univ_two, ← Real.exp_add] <;> ring

/-- Diagonal symmetrization of the lower block $M_{22} = D_2 T D_2^{-1}$. -/
theorem wangBlock₂₂_eq_conj (β J h : ℝ) :
    wangBlock₂₂ β J h =
      wangSymmDiag₂ β J h * ringTransferMatrix β J h * (wangSymmDiag₂ β J h)⁻¹ := by
  rw [wangSymmDiag₂_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [wangBlock₂₂_apply, ringTransferMatrix_apply, wangSymmDiag₂, Matrix.mul_apply,
      Fin.sum_univ_two, ← Real.exp_add] <;> ring

private lemma conj_pow {A D : Matrix (Fin 2) (Fin 2) ℝ} (hD : D⁻¹ * D = 1) (k : ℕ) :
    (D * A * D⁻¹) ^ k = D * A ^ k * D⁻¹ := by
  induction k with
  | zero => simp only [pow_zero, Matrix.mul_one]; exact (mul_eq_one_comm.mp hD).symm
  | succ m ih =>
      calc (D * A * D⁻¹) ^ (m + 1) = (D * A ^ m * D⁻¹) * (D * A * D⁻¹) := by rw [pow_succ, ih]
        _ = D * A ^ m * (D⁻¹ * D) * A * D⁻¹ := by simp only [Matrix.mul_assoc]
        _ = D * A ^ (m + 1) * D⁻¹ := by
              rw [hD, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]

/-- **Main Theorem of Appendix 2**: for every periodic 1D Ising ring of length $N \ge 1$,
$Z_N = \mathrm{Tr}(T^N)$ via Wang et al.'s inductive block-diagonalization proof. -/
theorem chainClosedPartition_eq_trace_transferMatrix_pow {N : ℕ} (hN : 1 ≤ N) (β J h : ℝ) :
    chainClosedPartition N β J h = ((ringTransferMatrix β J h) ^ N).trace := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
  rw [chainClosedPartition_eq_sum_ringPartitionVec hN, ringPartitionVec_eq_pow,
    ringPartitionVec_one, wangRecurrenceMatrix_def, blockDiag2_pow]
  let b₁ : Fin 2 → ℝ := ![Real.exp (β * (J + h)), 0]
  let b₂ : Fin 2 → ℝ := ![0, Real.exp (β * (J - h))]
  have hsum_blocks :
      ∑ i : Fin 4,
        (blockDiag2 (wangBlock₁₁ β J h ^ k) (wangBlock₂₂ β J h ^ k) *ᵥ
          ![Real.exp (β * (J + h)), 0, 0, Real.exp (β * (J - h))]) i =
      (∑ i : Fin 2, (wangBlock₁₁ β J h ^ k *ᵥ b₁) i) +
      (∑ i : Fin 2, (wangBlock₂₂ β J h ^ k *ᵥ b₂) i) := by
    simp [Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mulVec, dotProduct, blockDiag2_apply, b₁, b₂]
    ring
  rw [hsum_blocks, sum_mulVec_eq_trace_colPair, sum_mulVec_eq_trace_colPair,
    wangBlock₁₁_eq_conj, wangBlock₂₂_eq_conj]
  have hD1 : (wangSymmDiag₁ β J h)⁻¹ * wangSymmDiag₁ β J h = 1 := by
    rw [wangSymmDiag₁_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wangSymmDiag₁, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  have hD2 : (wangSymmDiag₂ β J h)⁻¹ * wangSymmDiag₂ β J h = 1 := by
    rw [wangSymmDiag₂_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wangSymmDiag₂, Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add]
  rw [conj_pow hD1, conj_pow hD2]
  let T := ringTransferMatrix β J h
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ b₁ i
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i _ ↦ b₂ i
  have hcyc1 :
      (wangSymmDiag₁ β J h * T ^ k * (wangSymmDiag₁ β J h)⁻¹ * B₁).trace =
        (T ^ k * ((wangSymmDiag₁ β J h)⁻¹ * B₁ * wangSymmDiag₁ β J h)).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (wangSymmDiag₁ β J h) (T ^ k * (wangSymmDiag₁ β J h)⁻¹ * B₁)
  have hcyc2 :
      (wangSymmDiag₂ β J h * T ^ k * (wangSymmDiag₂ β J h)⁻¹ * B₂).trace =
        (T ^ k * ((wangSymmDiag₂ β J h)⁻¹ * B₂ * wangSymmDiag₂ β J h)).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (wangSymmDiag₂ β J h) (T ^ k * (wangSymmDiag₂ β J h)⁻¹ * B₂)
  have hsumT :
      (wangSymmDiag₁ β J h)⁻¹ * B₁ * wangSymmDiag₁ β J h +
        (wangSymmDiag₂ β J h)⁻¹ * B₂ * wangSymmDiag₂ β J h = T := by
    rw [wangSymmDiag₁_inv, wangSymmDiag₂_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [T, ringTransferMatrix_apply, B₁, B₂, b₁, b₂, wangSymmDiag₁, wangSymmDiag₂,
        Matrix.mul_apply, Fin.sum_univ_two, ← Real.exp_add] <;> ring
  rw [hcyc1, hcyc2, ← Matrix.trace_add, ← Matrix.mul_add, hsumT, ← pow_succ]

/-- Eigenvalue power-sum formula $Z_N = \lambda_+^N + \lambda_-^N$ for all $N \ge 1$. -/
theorem chainClosedPartition_eq_eig_pow_sum {N : ℕ} (hN : 1 ≤ N) (β J h : ℝ) :
    chainClosedPartition N β J h = ringEigPos β J h ^ N + ringEigNeg β J h ^ N := by
  rw [chainClosedPartition_eq_trace_transferMatrix_pow hN, trace_ringTransferMatrix_pow]

/-- Bridge to `ProbabilityTheory.isingPartition`: for $N \ge 3$, the periodic 1D ring partition
function equals $\mathrm{Tr}(T^N)$. -/
theorem isingPartition_chainClosedCoupling_eq_trace {N : ℕ} (hN : 3 ≤ N) (β J h : ℝ) :
    isingPartition β (chainClosedCoupling N J) (fun _ ↦ h) =
      ((ringTransferMatrix β J h) ^ N).trace := by
  rw [← chainClosedPartition_eq_isingPartition hN,
    chainClosedPartition_eq_trace_transferMatrix_pow (by omega)]

/-- Bridge to `ProbabilityTheory.isingPartition`: for $N \ge 3$, the periodic 1D ring partition
function equals $\lambda_+^N + \lambda_-^N$. -/
theorem isingPartition_chainClosedCoupling_eq_eig_pow_sum {N : ℕ} (hN : 3 ≤ N) (β J h : ℝ) :
    isingPartition β (chainClosedCoupling N J) (fun _ ↦ h) =
      ringEigPos β J h ^ N + ringEigNeg β J h ^ N := by
  rw [isingPartition_chainClosedCoupling_eq_trace hN, trace_ringTransferMatrix_pow]

/-- Thermodynamic limit of the periodic 1D Ising ring:
$\lim_{N \to \infty} Z_N^{1/N} = \lambda_+ = e^{\beta J}(\cosh \beta h +
\sqrt{\sinh^2 \beta h + e^{-4\beta J}})$. -/
theorem tendsto_chainClosedPartition_rpow_inv (β J h : ℝ) :
    Tendsto (fun N : ℕ ↦ (chainClosedPartition N β J h) ^ (1 / (N : ℝ)))
      atTop (𝓝 (ringEigPos β J h)) := by
  let lam₁ := ringEigPos β J h
  let lam₂ := ringEigNeg β J h
  have hpos₁ : 0 < lam₁ := ringEigPos_pos β J h
  have hratio : |lam₂ / lam₁| < 1 := by
    rw [abs_div, abs_of_pos hpos₁, div_lt_one hpos₁]
    exact ringEigPos_gt_abs_ringEigNeg β J h
  have hone_add : Tendsto (fun N : ℕ ↦ 1 + (lam₂ / lam₁) ^ N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hratio)
  have hlog : Tendsto (fun N : ℕ ↦ Real.log (1 + (lam₂ / lam₁) ^ N)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hone_add
    simpa only [Function.comp_def, Real.log_one] using h
  have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    simpa only [Function.comp_def, ← one_div] using h
  have hexp :
      Tendsto (fun N : ℕ ↦ lam₁ * Real.exp (Real.log (1 + (lam₂ / lam₁) ^ N) * (1 / (N : ℝ))))
        atTop (𝓝 lam₁) := by
    have h0 :
        Tendsto (fun N : ℕ ↦ Real.log (1 + (lam₂ / lam₁) ^ N) * (1 / (N : ℝ))) atTop (𝓝 0) := by
      simpa using hlog.mul hinv
    have he : Tendsto (fun N : ℕ ↦ Real.exp (Real.log (1 + (lam₂ / lam₁) ^ N) * (1 / (N : ℝ))))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
    simpa using (tendsto_const_nhds (x := lam₁)).mul he
  refine hexp.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hfac_pos : 0 < 1 + (lam₂ / lam₁) ^ N := by
    have hlt : |(lam₂ / lam₁) ^ N| < 1 := by
      rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hratio (by omega)
    linarith [(abs_lt.mp hlt).1]
  have hZ : chainClosedPartition N β J h = lam₁ ^ N * (1 + (lam₂ / lam₁) ^ N) := by
    rw [chainClosedPartition_eq_eig_pow_sum hN, div_pow]
    have hne : ringEigPos β J h ≠ 0 := hpos₁.ne'
    dsimp only [lam₁, lam₂]
    field_simp [hne]
  rw [hZ, Real.mul_rpow (pow_nonneg hpos₁.le N) hfac_pos.le, ← Real.rpow_natCast lam₁ N,
    ← Real.rpow_mul hpos₁.le, mul_one_div_cancel hNne, Real.rpow_one,
    Real.rpow_def_of_pos hfac_pos]

end Papers.arxiv_2504_09661
