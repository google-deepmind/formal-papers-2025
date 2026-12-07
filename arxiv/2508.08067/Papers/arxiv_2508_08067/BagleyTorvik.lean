module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Dell'Accio, Filomena Di Tommaso,
   Ilde Ferrara, "The univariate multinode Shepard method for the Caputo fractional derivatives:
   from Approximation to the solution of Bagley-Torvik equation", arXiv:2508.08067,
   https://arxiv.org/abs/2508.08067v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2508_08067.AnalyticalSolutions
public import Papers.arxiv_2508_08067.CaputoApproximation
public import Papers.arxiv_2508_08067.NodeCoverings

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Multinode Shepard Collocation for Bagley–Torvik BVP and IVP Equations

This module builds on `CaputoApproximation`, `AnalyticalSolutions`, and `NodeCoverings` to
formalize the multinode Shepard Gauss–Jacobi collocation method for the constant-coefficient
Bagley–Torvik Boundary Value Problem (BVP) and Initial Value Problem (IVP) in Lean with standard
axioms:

1. **Collocation operator and BVP system (`shepardBTCollocOp`, `bvpCollocMatrix`, `bvpCollocRHS`,
   `bvpCollocApprox`, `BagleyTorvikBVP.AdmissibleCollocation`, `bvp_poly_exactness`)**: defines
   the discrete collocation coefficients $A_i(x_j)$, the $(n - 2) \times (n - 2)$ BVP collocation
   matrix $\mathcal{A}_{ji} = A_{i+1}(x_{j+1})$ and right-hand side vector $\mathbf{b}$, and the
   reconstructed Shepard approximant $\tilde{y}(x) = \sum_{i=0}^{n-1} g_i(x) y_i$, proving exact
   polynomial reproduction $\tilde{y} = \phi$ for degree-$r \le d$ polynomial solutions when
   $\mathcal{A}$ is nonsingular.
2. **IVP least-squares collocation (`ivpCollocMatrix`, `ivpCollocRHS`, `ivpCollocApprox`,
   `BagleyTorvikIVP.AdmissibleCollocation`, `ivp_poly_exactness`)**: defines the $n \times (n - 1)$
   overdetermined IVP collocation matrix $\mathcal{A}$ (combining differential rows $j = 0, \dots,
   n - 2$ and derivative initial row $g'_{i+1}(0)$) and proves uniqueness of the zero-residual
   least-squares solution and exact polynomial reproduction $\tilde{y} = \phi$ when $\mathcal{A}$
   has full column rank `n - 1`.
3. **Discrepancy witnesses and concrete benchmark instantiations (`bvpCollocRHSLiteral`,
   `bvpCollocApproxLiteral`, `bvpCollocRHSLiteral_ne_bvpCollocRHS`,
   `bvpExample1_threeNode_literal_approx_ne`, `bvpExample1_threeNode_literal_display_ne`,
   `bvpExample1_threeNode_exact`, `ivpUnitLinear_threeNode_exact`, `bvpExample1_mixedEC_colloc`,
   `bvpExample2_equispaced_colloc`, `bvpExample5_standardMixedEMC_colloc`)**: witnesses the BVP
   boundary-index discrepancy ($A_2$ vs $A_n$ in $\mathbf{b}$ and $g_2$ vs $g_n$ in the proof
   display), proves strict nonsingularity / full column rank and exact affine reproduction on
   `unitThreeNodeCovering`, and verifies exact collocation residuals on all three Section 5
   covering families (`mixedECCovering`, `equispacedCovering`, and `standardMixedEMCCovering`).

## Main declarations

* `Papers.arxiv_2508_08067.MultinodeCovering.shepardBTCollocOp`,
  `Papers.arxiv_2508_08067.MultinodeCovering.bvpCollocMatrix`,
  `Papers.arxiv_2508_08067.MultinodeCovering.bvpCollocRHS`,
  `Papers.arxiv_2508_08067.MultinodeCovering.bvpCollocApprox`.
* `Papers.arxiv_2508_08067.BagleyTorvikBVP.AdmissibleCollocation`,
  `Papers.arxiv_2508_08067.bvp_poly_exactness`, and
  `Papers.arxiv_2508_08067.bvp_poly_solution_unique_of_isUnit`: exact polynomial reproduction and
  polynomial uniqueness for the Bagley–Torvik BVP collocation method.
* `Papers.arxiv_2508_08067.MultinodeCovering.ivpCollocMatrix`,
  `Papers.arxiv_2508_08067.MultinodeCovering.ivpCollocRHS`,
  `Papers.arxiv_2508_08067.MultinodeCovering.ivpCollocApprox`.
* `Papers.arxiv_2508_08067.BagleyTorvikIVP.AdmissibleCollocation` and
  `Papers.arxiv_2508_08067.ivp_poly_exactness`: least-squares zero-residual uniqueness and
  exact polynomial reproduction for the Bagley–Torvik IVP collocation method.
* `Papers.arxiv_2508_08067.bvpCollocRHSLiteral_ne_bvpCollocRHS`,
  `Papers.arxiv_2508_08067.bvpExample1_threeNode_literal_approx_ne`,
  `Papers.arxiv_2508_08067.bvpExample1_threeNode_literal_display_ne`,
  `Papers.arxiv_2508_08067.bvpExample1_threeNode_exact`,
  `Papers.arxiv_2508_08067.ivpUnitLinear_threeNode_exact`,
  `Papers.arxiv_2508_08067.bvpExample1_mixedEC_colloc`,
  `Papers.arxiv_2508_08067.bvpExample2_equispaced_colloc`, and
  `Papers.arxiv_2508_08067.bvpExample5_standardMixedEMC_colloc`.

## Source correspondence

`paper.tex`, Section 4:
* Section 4.1 — Bagley–Torvik BVP collocation:
  `MultinodeCovering.shepardBTCollocOp`, `MultinodeCovering.shepardBTCollocVec`,
  `MultinodeCovering.bvpCollocMatrix`, `MultinodeCovering.bvpCollocRHS`,
  `MultinodeCovering.bvpCollocApprox`, `BagleyTorvikBVP.AdmissibleCollocation`,
  `bvp_poly_exactness`, `bvp_poly_solution_unique_of_isUnit`.
* Section 4.2 — Bagley–Torvik IVP collocation:
  `MultinodeCovering.ivpCollocMatrix`, `MultinodeCovering.ivpCollocRHS`,
  `MultinodeCovering.ivpCollocApprox`, `BagleyTorvikIVP.AdmissibleCollocation`,
  `ivp_poly_exactness`.

## Formalization Notes

* Section 4.1 (Eq. (34) and Eq. (36)): writes
  $h(x_j) - A_1(x_j)\gamma_1 - A_2(x_j)\gamma_2$ instead of $h(x_j) - A_1(x_j)\gamma_1 -
  A_n(x_j)\gamma_2$ (1-based indexing for the right boundary node $x_n = T$); see
  `MultinodeCovering.bvpCollocRHSLiteral`, `MultinodeCovering.bvpCollocApproxLiteral`,
  `bvpCollocRHSLiteral_ne_bvpCollocRHS`, and `bvpExample1_threeNode_literal_approx_ne` on
  `unitThreeNodeCovering`.
* Section 4.1 (Theorem 4.1 proof display): writes $g_1(x)\gamma_1 + g_2(x)\gamma_2$ instead of
  $g_1(x)\gamma_1 + g_n(x)\gamma_2$ (`bvpExample1_threeNode_literal_display_ne`), and leaves
  implicit that the covering stencil size satisfies $d + 1 \le p$ and the smoothness exponent
  satisfies $2 < \mu$ (ensuring $g_i''$ and $D^\alpha \mathcal{M}_\mu[\phi]$ commute with finite
  summation); formalized explicitly in `BagleyTorvikBVP.AdmissibleCollocation` and
  `BagleyTorvikIVP.AdmissibleCollocation`.
-/

public section

open Matrix Set
open scoped Polynomial Topology

namespace Papers.arxiv_2508_08067

private lemma natCast_lt_of_two_lt {m : ℕ} (hm : m = 1 ∨ m = 2) {μ : ℝ} (hμ : 2 < μ) :
    (m : ℝ) < μ := by
  rcases hm with rfl | rfl <;> norm_num <;> linarith

/-! ### 1. Discrete Collocation Operator and BVP / IVP Matrix Constructions -/

namespace MultinodeCovering

section CollocationDefs

variable {n s p : ℕ} (C : MultinodeCovering n s p)

/-- Discrete multinode Shepard Bagley–Torvik collocation coefficient $A_i(x)$ associated with
global node `i : Fin n`:
$$A_i(x) = \rho g_i''(x) + \lambda \widetilde{D}^\alpha g_i(x) + \sigma g_i(x),$$
where $\widetilde{D}^\alpha g_i(x)$ is the Gauss–Jacobi quadrature `caputoCardinalQuad` of order
$N = \lceil (n - m) / 2 \rceil$. -/
@[expose] noncomputable def shepardBTCollocOp (P : BagleyTorvikBVP) (μ : ℝ) (i : Fin n)
    (x : ℝ) : ℝ :=
  P.ρ * iteratedDeriv 2 (C.cardinalBasis μ i) x +
    P.lam * C.caputoCardinalQuad μ P.m P.α i x +
    P.σ * C.cardinalBasis μ i x

theorem shepardBTCollocOp_def (P : BagleyTorvikBVP) (μ : ℝ) (i : Fin n) (x : ℝ) :
    C.shepardBTCollocOp P μ i x =
      P.ρ * iteratedDeriv 2 (C.cardinalBasis μ i) x +
        P.lam * C.caputoCardinalQuad μ P.m P.α i x +
        P.σ * C.cardinalBasis μ i x := rfl

/-- Discrete Bagley–Torvik collocation operator applied to a nodal vector `y : Fin n → ℝ`:
$\sum_{i=0}^{n-1} A_i(x)\, y_i$. -/
@[expose] noncomputable def shepardBTCollocVec (ρ lam σ : ℝ) (m : ℕ) (α μ : ℝ)
    (y : Fin n → ℝ) (x : ℝ) : ℝ :=
  ρ * iteratedDeriv 2 (C.multinodeShepardVec μ y) x +
    lam * C.caputoShepardVecQuad μ m α y x +
    σ * C.multinodeShepardVec μ y x

theorem shepardBTCollocVec_def (ρ lam σ : ℝ) (m : ℕ) (α μ : ℝ) (y : Fin n → ℝ) (x : ℝ) :
    C.shepardBTCollocVec ρ lam σ m α μ y x =
      ρ * iteratedDeriv 2 (C.multinodeShepardVec μ y) x +
        lam * C.caputoShepardVecQuad μ m α y x +
        σ * C.multinodeShepardVec μ y x := rfl

/-- Expansion of `shepardBTCollocVec` as a linear combination $\sum_{i=0}^{n-1} A_i(x) y_i$
whenever `2 < μ`. -/
theorem shepardBTCollocVec_eq_sum (P : BagleyTorvikBVP) {μ : ℝ} (hμ : 2 < μ)
    (y : Fin n → ℝ) (x : ℝ) :
    C.shepardBTCollocVec P.ρ P.lam P.σ P.m P.α μ y x =
      ∑ i : Fin n, C.shepardBTCollocOp P μ i x * y i := by
  rw [shepardBTCollocVec_def, C.iteratedDeriv_multinodeShepardVec_of_lt hμ y x,
    C.caputoShepardVecQuad_def, C.multinodeShepardVec_def,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shepardBTCollocOp_def]
  ring

/-- Polynomial exactness of `shepardBTCollocVec` on `0 ≤ x` for `P` of degree `< p`,
`1 ≤ n`, `2 < μ`, `P.m = 1 ∨ P.m = 2`, and `P.α < P.m`. -/
theorem shepardBTCollocVec_eval_poly (hn : 1 ≤ n) (ρ lam σ : ℝ) {m : ℕ}
    (hm : m = 1 ∨ m = 2) {α μ : ℝ} (hα : α < (m : ℝ)) (hμ : 2 < μ) {Q : ℝ[X]}
    (hQ : Q.degree < p) {x : ℝ} (hx : 0 ≤ x) :
    C.shepardBTCollocVec ρ lam σ m α μ (fun i ↦ Q.eval (C.nodes i)) x =
      bagleyTorvikOp ρ lam σ m α (fun t ↦ Q.eval t) x := by
  have hmμ : (m : ℝ) < μ := natCast_lt_of_two_lt hm hμ
  rw [shepardBTCollocVec_def, bagleyTorvikOp_def,
    C.multinodeShepardVec_eval_poly_eq hn (by linarith) hQ,
    C.caputoShepardVecQuad_eval_poly hn hmμ hα hQ hx]

/-- Interior BVP collocation matrix $\mathcal{A} \in \mathbb{R}^{(n-2)\times(n-2)}$ with entries
$\mathcal{A}_{j, i} = A_{i+1}(x_{j+1})$ for `j i : Fin (n - 2)`. -/
@[expose] noncomputable def bvpCollocMatrix (P : BagleyTorvikBVP) (μ : ℝ) :
    Matrix (Fin (n - 2)) (Fin (n - 2)) ℝ :=
  Matrix.of fun j i ↦
    C.shepardBTCollocOp P μ ⟨i.1 + 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩)

@[simp]
theorem bvpCollocMatrix_apply (P : BagleyTorvikBVP) (μ : ℝ) (j i : Fin (n - 2)) :
    C.bvpCollocMatrix P μ j i =
      C.shepardBTCollocOp P μ ⟨i.1 + 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) := rfl

/-- Repaired right-hand side vector $\mathbf{b} \in \mathbb{R}^{n-2}$ for the BVP collocation
system, subtracting the left boundary term $A_0(x_{j+1}) \gamma_1$ and the right boundary term
$A_{n-1}(x_{j+1}) \gamma_2$ (indexed at the last node $x_{n-1} = T$). -/
@[expose] noncomputable def bvpCollocRHS (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n) :
    Fin (n - 2) → ℝ := fun j ↦
  P.h (C.nodes ⟨j.1 + 1, by omega⟩) -
    C.shepardBTCollocOp P μ ⟨0, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₁ -
    C.shepardBTCollocOp P μ ⟨n - 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₂

theorem bvpCollocRHS_def (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n) (j : Fin (n - 2)) :
    C.bvpCollocRHS P μ hn j =
      P.h (C.nodes ⟨j.1 + 1, by omega⟩) -
        C.shepardBTCollocOp P μ ⟨0, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₁ -
        C.shepardBTCollocOp P μ ⟨n - 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₂ := rfl

/-- Literal printed BVP right-hand side from `eq_semplificata` / `eq:termine_noto_BVP`, which
writes $A_2(x_{j+1}) \gamma_2$ (1-based index `2`, i.e. 0-based `⟨1, _⟩`) instead of
$A_n(x_{j+1}) \gamma_2$ (0-based `⟨n - 1, _⟩`). -/
@[expose] noncomputable def bvpCollocRHSLiteral (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n) :
    Fin (n - 2) → ℝ := fun j ↦
  P.h (C.nodes ⟨j.1 + 1, by omega⟩) -
    C.shepardBTCollocOp P μ ⟨0, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₁ -
    C.shepardBTCollocOp P μ ⟨1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₂

/-- Definitional unfolding of `bvpCollocRHSLiteral`. -/
theorem bvpCollocRHSLiteral_def (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n) (j : Fin (n - 2)) :
    C.bvpCollocRHSLiteral P μ hn j = P.h (C.nodes ⟨j.1 + 1, by omega⟩) -
      C.shepardBTCollocOp P μ ⟨0, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₁ -
      C.shepardBTCollocOp P μ ⟨1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₂ := rfl

/-- Assembled global nodal vector from boundary values $\gamma_1, \gamma_2$ and interior vector
`y_int : Fin (n - 2) → ℝ`. -/
@[expose] def bvpExtendVec (hn : 2 ≤ n) (γ₁ γ₂ : ℝ) (y_int : Fin (n - 2) → ℝ) : Fin n → ℝ :=
  fun i ↦
    if h0 : i.1 = 0 then γ₁
    else if hl : i.1 = n - 1 then γ₂
    else y_int ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `bvpExtendVec`. -/
theorem bvpExtendVec_def (hn : 2 ≤ n) (γ₁ γ₂ : ℝ) (y_int : Fin (n - 2) → ℝ) (i : Fin n) :
    bvpExtendVec hn γ₁ γ₂ y_int i =
      if h0 : i.1 = 0 then γ₁ else if hl : i.1 = n - 1 then γ₂
      else y_int ⟨i.1 - 1, by omega⟩ := rfl

/-- `bvpExtendVec` evaluates to $\gamma_1$ at index `0`. -/
@[simp] theorem bvpExtendVec_zero (hn : 2 ≤ n) (γ₁ γ₂ : ℝ) (y_int : Fin (n - 2) → ℝ) :
    bvpExtendVec hn γ₁ γ₂ y_int ⟨0, by omega⟩ = γ₁ := by
  simp [bvpExtendVec]

/-- `bvpExtendVec` evaluates to $\gamma_2$ at the final index `n - 1` (`3 ≤ n`). -/
@[simp] theorem bvpExtendVec_last (hn : 3 ≤ n) (γ₁ γ₂ : ℝ) (y_int : Fin (n - 2) → ℝ) :
    bvpExtendVec (by omega) γ₁ γ₂ y_int ⟨n - 1, by omega⟩ = γ₂ := by
  simp [bvpExtendVec, show n - 1 ≠ 0 by omega]

/-- `bvpExtendVec` recovers `y_int i` at interior index `i + 1`. -/
@[simp] theorem bvpExtendVec_interior (hn : 2 ≤ n) (γ₁ γ₂ : ℝ) (y_int : Fin (n - 2) → ℝ)
    (i : Fin (n - 2)) :
    bvpExtendVec hn γ₁ γ₂ y_int ⟨i.1 + 1, by omega⟩ = y_int i := by
  have h1 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ 0 := by dsimp; omega
  have h2 : (⟨i.1 + 1, by omega⟩ : Fin n).1 ≠ n - 1 := by dsimp; have := i.2; omega
  rw [bvpExtendVec, dite_eq_right_of_eq_false (eq_false h1),
    dite_eq_right_of_eq_false (eq_false h2)]
  rfl

private lemma sum_fin_split_boundary {n : ℕ} (hn : 3 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i =
      f ⟨0, by omega⟩ +
        (∑ i : Fin (n - 2), f ⟨i.1 + 1, by omega⟩) +
        f ⟨n - 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (0 : Fin (m + 3)) = ⟨0, by omega⟩ := rfl
  have hl : (Fin.last (m + 1)).succ = ⟨m + 3 - 1, by omega⟩ := by ext; simp
  have hsum : (∑ i : Fin (m + 1), f i.castSucc.succ) =
      ∑ i : Fin (m + 3 - 2), f ⟨i.1 + 1, by omega⟩ := by
    let e : Fin (m + 1) ≃ Fin (m + 3 - 2) := finCongr (by omega)
    exact Fintype.sum_equiv e _ _ fun i ↦ rfl
  rw [h0, hl, hsum]
  ring

/-- Reconstructed multinode Shepard BVP collocation approximant $\tilde{y}(x) =
\sum_{i=0}^{n-1} g_i(x) \tilde{y}_i$ using the unique solution $\mathbf{y} = \mathcal{A}^{-1}
\mathbf{b}$ when $\mathcal{A}$ is invertible (and `0` outside). -/
@[expose] noncomputable def bvpCollocApprox (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n)
    (x : ℝ) : ℝ :=
  C.multinodeShepardVec μ
    (bvpExtendVec hn P.γ₁ P.γ₂ ((C.bvpCollocMatrix P μ)⁻¹ *ᵥ C.bvpCollocRHS P μ hn)) x

theorem bvpCollocApprox_def (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n) (x : ℝ) :
    C.bvpCollocApprox P μ hn x =
      C.multinodeShepardVec μ
        (bvpExtendVec hn P.γ₁ P.γ₂ ((C.bvpCollocMatrix P μ)⁻¹ *ᵥ C.bvpCollocRHS P μ hn)) x := rfl

/-- Reconstructed multinode Shepard BVP collocation approximant built from the literal printed
right-hand side `bvpCollocRHSLiteral`. -/
@[expose] noncomputable def bvpCollocApproxLiteral (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n)
    (x : ℝ) : ℝ :=
  C.multinodeShepardVec μ
    (bvpExtendVec hn P.γ₁ P.γ₂ ((C.bvpCollocMatrix P μ)⁻¹ *ᵥ C.bvpCollocRHSLiteral P μ hn)) x

theorem bvpCollocApproxLiteral_def (P : BagleyTorvikBVP) (μ : ℝ) (hn : 2 ≤ n) (x : ℝ) :
    C.bvpCollocApproxLiteral P μ hn x =
      C.multinodeShepardVec μ
        (bvpExtendVec hn P.γ₁ P.γ₂
          ((C.bvpCollocMatrix P μ)⁻¹ *ᵥ C.bvpCollocRHSLiteral P μ hn)) x := rfl

/-- When `y : ℝ → ℝ` agrees with `γ₁` at `x_0` and `γ₂` at `x_{n-1}` (`3 ≤ n`), `bvpExtendVec`
applied to its interior nodal values recovers `i ↦ y (C.nodes i)`. -/
lemma bvpExtendVec_eval_eq (hn : 3 ≤ n) (γ₁ γ₂ : ℝ) {y : ℝ → ℝ}
    (hy0 : y (C.nodes ⟨0, by omega⟩) = γ₁)
    (hyT : y (C.nodes ⟨n - 1, by omega⟩) = γ₂) :
    bvpExtendVec (by omega) γ₁ γ₂ (fun i : Fin (n - 2) ↦ y (C.nodes ⟨i.1 + 1, by omega⟩)) =
      fun i : Fin n ↦ y (C.nodes i) := by
  ext i
  simp only [bvpExtendVec]
  split_ifs with h0 hl
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hy0]
  · rw [show i = ⟨n - 1, by omega⟩ from Fin.ext hl, hyT]
  · congr 2; ext; dsimp; omega

/-- Discrete IVP collocation operator for `BagleyTorvikIVP`, identical in formula to the
constant-coefficient differential operator evaluated on cardinal basis functions. -/
@[expose] noncomputable def ivpBTCollocOp (P : BagleyTorvikIVP) (μ : ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  P.ρ * iteratedDeriv 2 (C.cardinalBasis μ i) x +
    P.lam * C.caputoCardinalQuad μ P.m P.α i x +
    P.σ * C.cardinalBasis μ i x

theorem ivpBTCollocOp_def (P : BagleyTorvikIVP) (μ : ℝ) (i : Fin n) (x : ℝ) :
    C.ivpBTCollocOp P μ i x =
      P.ρ * iteratedDeriv 2 (C.cardinalBasis μ i) x +
        P.lam * C.caputoCardinalQuad μ P.m P.α i x +
        P.σ * C.cardinalBasis μ i x := rfl

/-- Overdetermined IVP collocation matrix $\mathcal{A} \in \mathbb{R}^{n \times (n - 1)}$:
* rows `0, ..., n - 2` (`j.1 < n - 1`): $\mathcal{A}_{j, i} = A_{i+1}(x_{j+1})$;
* last row `n - 1` (`j.1 = n - 1`): $\mathcal{A}_{n-1, i} = g'_{i+1}(0)$. -/
@[expose] noncomputable def ivpCollocMatrix (P : BagleyTorvikIVP) (μ : ℝ) :
    Matrix (Fin n) (Fin (n - 1)) ℝ :=
  Matrix.of fun j i ↦
    if hj : j.1 < n - 1 then
      C.ivpBTCollocOp P μ ⟨i.1 + 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩)
    else
      deriv (C.cardinalBasis μ ⟨i.1 + 1, by omega⟩) 0

@[simp]
theorem ivpCollocMatrix_apply_diff (P : BagleyTorvikIVP) (μ : ℝ) {j : Fin n}
    (hj : j.1 < n - 1) (i : Fin (n - 1)) :
    C.ivpCollocMatrix P μ j i =
      C.ivpBTCollocOp P μ ⟨i.1 + 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) := by
  simp [ivpCollocMatrix, hj]

@[simp]
theorem ivpCollocMatrix_apply_init (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n)
    (i : Fin (n - 1)) :
    C.ivpCollocMatrix P μ ⟨n - 1, by omega⟩ i =
      deriv (C.cardinalBasis μ ⟨i.1 + 1, by omega⟩) 0 := by
  simp [ivpCollocMatrix]

/-- IVP collocation right-hand side vector $\mathbf{b} \in \mathbb{R}^n$:
* rows `0, ..., n - 2`: $h(x_{j+1}) - A_0(x_{j+1}) \gamma_1$;
* last row `n - 1`: $\gamma_2 - g'_0(0) \gamma_1$. -/
@[expose] noncomputable def ivpCollocRHS (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n) :
    Fin n → ℝ :=
  fun j ↦
    if hj : j.1 < n - 1 then
      P.h (C.nodes ⟨j.1 + 1, by omega⟩) -
        C.ivpBTCollocOp P μ ⟨0, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₁
    else
      P.γ₂ - deriv (C.cardinalBasis μ ⟨0, by omega⟩) 0 * P.γ₁

@[simp]
theorem ivpCollocRHS_apply_diff (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n) {j : Fin n}
    (hj : j.1 < n - 1) :
    C.ivpCollocRHS P μ hn j =
      P.h (C.nodes ⟨j.1 + 1, by omega⟩) -
        C.ivpBTCollocOp P μ ⟨0, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) * P.γ₁ := by
  simp [ivpCollocRHS, hj]

@[simp]
theorem ivpCollocRHS_apply_init (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n) :
    C.ivpCollocRHS P μ hn ⟨n - 1, by omega⟩ =
      P.γ₂ - deriv (C.cardinalBasis μ ⟨0, by omega⟩) 0 * P.γ₁ := by
  simp [ivpCollocRHS]

/-- Least-squares normal-equation vector `(Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)` for the IVP collocation
system $\mathcal{A} \mathbf{y} = \mathbf{b}$. -/
@[expose] noncomputable def ivpLeastSquaresVec (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n) :
    Fin (n - 1) → ℝ :=
  let A := C.ivpCollocMatrix P μ
  (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ C.ivpCollocRHS P μ hn)

theorem ivpLeastSquaresVec_def (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n) :
    C.ivpLeastSquaresVec P μ hn =
      ((C.ivpCollocMatrix P μ)ᵀ * C.ivpCollocMatrix P μ)⁻¹ *ᵥ
        ((C.ivpCollocMatrix P μ)ᵀ *ᵥ C.ivpCollocRHS P μ hn) := rfl

/-- Assembled global nodal vector from initial value $\gamma_1$ at $x_0 = 0$ and remaining nodal
values `y_rest : Fin (n - 1) → ℝ` at $x_1, \dots, x_{n-1}$. -/
@[expose] def ivpExtendVec (hn : 1 ≤ n) (γ₁ : ℝ) (y_rest : Fin (n - 1) → ℝ) : Fin n → ℝ :=
  fun i ↦
    if hi : i.1 = 0 then γ₁ else y_rest ⟨i.1 - 1, by omega⟩

/-- Definitional unfolding of `ivpExtendVec`. -/
theorem ivpExtendVec_def (hn : 1 ≤ n) (γ₁ : ℝ) (y_rest : Fin (n - 1) → ℝ) (i : Fin n) :
    ivpExtendVec hn γ₁ y_rest i =
      if hi : i.1 = 0 then γ₁ else y_rest ⟨i.1 - 1, by omega⟩ := rfl

/-- `ivpExtendVec` evaluates to $\gamma_1$ at index `0`. -/
@[simp] theorem ivpExtendVec_zero (hn : 1 ≤ n) (γ₁ : ℝ) (y_rest : Fin (n - 1) → ℝ) :
    ivpExtendVec hn γ₁ y_rest ⟨0, by omega⟩ = γ₁ := by
  simp [ivpExtendVec]

/-- `ivpExtendVec` recovers `y_rest i` at positive index `i + 1`. -/
@[simp] theorem ivpExtendVec_succ (hn : 1 ≤ n) (γ₁ : ℝ) (y_rest : Fin (n - 1) → ℝ)
    (i : Fin (n - 1)) :
    ivpExtendVec hn γ₁ y_rest ⟨i.1 + 1, by omega⟩ = y_rest i := by
  simp [ivpExtendVec]

/-- When `y 0 = γ₁` (at `x_0 = 0`) and `1 ≤ n`, `ivpExtendVec` applied to `y (x_{i+1})` recovers
`i ↦ y (C.nodes i)`. -/
lemma ivpExtendVec_eval_eq (hn : 1 ≤ n) (γ₁ : ℝ) {y : ℝ → ℝ}
    (hy0 : y (C.nodes ⟨0, by omega⟩) = γ₁) :
    ivpExtendVec hn γ₁ (fun i : Fin (n - 1) ↦ y (C.nodes ⟨i.1 + 1, by omega⟩)) =
      fun i : Fin n ↦ y (C.nodes i) := by
  ext i
  simp only [ivpExtendVec]
  split_ifs with h0
  · rw [show i = ⟨0, by omega⟩ from Fin.ext h0, hy0]
  · congr 2; ext; dsimp; omega

private lemma sum_fin_split_initial {n : ℕ} (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + ∑ i : Fin (n - 1), f ⟨i.1 + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Fin.sum_univ_succ]
  congr 1

/-- Reconstructed multinode Shepard IVP collocation approximant $\tilde{y}(x) =
\sum_{i=0}^{n-1} g_i(x) \tilde{y}_i$ from the least-squares solution vector
`ivpLeastSquaresVec`. -/
@[expose] noncomputable def ivpCollocApprox (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n)
    (x : ℝ) : ℝ :=
  C.multinodeShepardVec μ (ivpExtendVec hn P.γ₁ (C.ivpLeastSquaresVec P μ hn)) x

theorem ivpCollocApprox_def (P : BagleyTorvikIVP) (μ : ℝ) (hn : 1 ≤ n) (x : ℝ) :
    C.ivpCollocApprox P μ hn x =
      C.multinodeShepardVec μ (ivpExtendVec hn P.γ₁ (C.ivpLeastSquaresVec P μ hn)) x := rfl

end CollocationDefs

end MultinodeCovering

/-! ### 2. Linear-Algebra Helpers for Full Column Rank Least-Squares Systems -/

private lemma transpose_mul_self_isUnit_of_rank_eq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (hrank : A.rank = k) : IsUnit (Aᵀ * A) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  have hrk : (Aᵀ * A).rank = Fintype.card (Fin k) := by
    rw [Matrix.rank_transpose_mul_self, hrank, Fintype.card_fin]
  have hsurj := Matrix.mulVec_surjective_iff_rank_eq_card.mpr hrk
  exact Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.mulVec_surjective_iff_isUnit.mp hsurj)

private lemma mulVec_eq_of_rank_eq {m k : ℕ} {A : Matrix (Fin m) (Fin k) ℝ}
    (hrank : A.rank = k) {y : Fin k → ℝ} {b : Fin m → ℝ} (hy : A *ᵥ y = b) :
    (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b) = y := by
  have hu : IsUnit (Aᵀ * A) := transpose_mul_self_isUnit_of_rank_eq A hrank
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [← hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc ((Aᵀ * A)⁻¹) (Aᵀ) A,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

private lemma leastSquares_norm_sq_eq {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (hrank : A.rank = k) {y : Fin k → ℝ} {b : Fin m → ℝ} :
    let y_ls := (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)
    (b - A *ᵥ y) ⬝ᵥ (b - A *ᵥ y) =
      (b - A *ᵥ y_ls) ⬝ᵥ (b - A *ᵥ y_ls) + (A *ᵥ (y_ls - y)) ⬝ᵥ (A *ᵥ (y_ls - y)) := by
  intro y_ls
  have hu : IsUnit (Aᵀ * A) := transpose_mul_self_isUnit_of_rank_eq A hrank
  have hdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  have hnorm : Aᵀ *ᵥ (b - A *ᵥ y_ls) = 0 := by
    rw [Matrix.mulVec_sub]
    dsimp only [y_ls]
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, sub_self]
  have horth : (b - A *ᵥ y_ls) ⬝ᵥ (A *ᵥ (y_ls - y)) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hvec : (b - A *ᵥ y_ls) ᵥ* A = Aᵀ *ᵥ (b - A *ᵥ y_ls) := by
      ext i
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
    rw [hvec, hnorm, zero_dotProduct]
  have hsplit : b - A *ᵥ y = (b - A *ᵥ y_ls) + A *ᵥ (y_ls - y) := by
    rw [Matrix.mulVec_sub]; abel
  rw [hsplit, dotProduct_add, add_dotProduct, add_dotProduct, horth,
    dotProduct_comm (A *ᵥ (y_ls - y)) (b - A *ᵥ y_ls), horth, add_zero, zero_add]

/-! ### 3. Exactness Theorems for BVP and IVP Collocation -/

/-- Admissibility conditions for multinode Shepard Gauss–Jacobi collocation of a Bagley–Torvik
BVP on a covering `C : MultinodeCovering n s p`:
* `3 ≤ n` (both endpoints `x_0 = 0`, `x_{n-1} = T` plus at least one interior node),
* `0 < P.T` and endpoint alignment `C.nodes 0 = 0` and `C.nodes (n - 1) = P.T`,
* fractional order regime `P.m = 1 ∨ P.m = 2` and `(P.m : ℝ) - 1 < P.α` and `P.α < (P.m : ℝ)`,
* basis smoothness `2 < μ` (ensuring `g_i''` and `g_i^(m)` are continuous and linear),
* polynomial reproduction threshold `d + 1 ≤ p`. -/
structure BagleyTorvikBVP.AdmissibleCollocation (P : BagleyTorvikBVP)
    {n s p : ℕ} (C : MultinodeCovering n s p) (μ : ℝ) (d : ℕ) : Prop where
  /-- At least three global nodes (`x_0`, at least one interior node, and `x_{n-1}`). -/
  three_le_n : 3 ≤ n
  /-- Positive interval length $T > 0$. -/
  T_pos : 0 < P.T
  /-- Left endpoint alignment $x_0 = 0$. -/
  nodes_zero : C.nodes ⟨0, by omega⟩ = 0
  /-- Right endpoint alignment $x_{n-1} = T$. -/
  nodes_last : C.nodes ⟨n - 1, by omega⟩ = P.T
  /-- Integer Caputo order $m \in \{1, 2\}$. -/
  m_eq : P.m = 1 ∨ P.m = 2
  /-- Fractional order lower bound $m - 1 < \alpha$. -/
  alpha_gt : (P.m : ℝ) - 1 < P.α
  /-- Fractional order upper bound $\alpha < m$. -/
  alpha_lt : P.α < (P.m : ℝ)
  /-- Shepard exponent bound $\mu > 2$ ensuring $C^2$ basis regularity. -/
  two_lt_mu : 2 < μ
  /-- Local stencil size bound $d + 1 \le p$ for degree-$\le d$ polynomial reproduction. -/
  deg_le_stencil : d + 1 ≤ p

/-- Every global node of an admissible BVP collocation covering lies in `[0, P.T]`. -/
theorem BagleyTorvikBVP.AdmissibleCollocation.nodes_mem_Icc {P : BagleyTorvikBVP}
    {n s p : ℕ} {C : MultinodeCovering n s p} {μ : ℝ} {d : ℕ}
    (hC : P.AdmissibleCollocation C μ d) (i : Fin n) :
    C.nodes i ∈ Icc 0 P.T := by
  have hn := hC.three_le_n
  have h1 : C.nodes ⟨0, by omega⟩ ≤ C.nodes i :=
    C.strictMono_nodes.monotone (by change 0 ≤ i.1; omega)
  have h2 : C.nodes i ≤ C.nodes ⟨n - 1, by omega⟩ :=
    C.strictMono_nodes.monotone (by change i.1 ≤ n - 1; have := i.2; omega)
  exact ⟨hC.nodes_zero ▸ h1, hC.nodes_last ▸ h2⟩

/-- Every interior node `⟨j + 1, _⟩` of an admissible BVP collocation covering lies strictly in
`(0, P.T)`. -/
theorem BagleyTorvikBVP.AdmissibleCollocation.interior_node_mem_Ioo {P : BagleyTorvikBVP}
    {n s p : ℕ} {C : MultinodeCovering n s p} {μ : ℝ} {d : ℕ}
    (hC : P.AdmissibleCollocation C μ d) (j : Fin (n - 2)) :
    C.nodes ⟨j.1 + 1, by have := hC.three_le_n; omega⟩ ∈ Ioo 0 P.T := by
  have h1 : C.nodes ⟨0, by have := hC.three_le_n; omega⟩ <
      C.nodes ⟨j.1 + 1, by have := hC.three_le_n; omega⟩ :=
    C.strictMono_nodes (by change 0 < j.1 + 1; omega)
  have h2 : C.nodes ⟨j.1 + 1, by have := hC.three_le_n; omega⟩ <
      C.nodes ⟨n - 1, by have := hC.three_le_n; omega⟩ :=
    C.strictMono_nodes (by change j.1 + 1 < n - 1; omega)
  exact ⟨hC.nodes_zero ▸ h1, hC.nodes_last ▸ h2⟩

/-- Admissibility conditions for multinode Shepard Gauss–Jacobi collocation of a Bagley–Torvik
IVP on a covering `C : MultinodeCovering n s p`:
* `2 ≤ n` (initial point `x_0 = 0` plus at least one collocation point in `(0, P.T]`),
* `0 < P.T` and endpoint alignment `C.nodes 0 = 0` and `C.nodes (n - 1) = P.T`,
* fractional order regime `P.m = 1 ∨ P.m = 2` and `(P.m : ℝ) - 1 < P.α` and `P.α < (P.m : ℝ)`,
* basis smoothness `2 < μ`,
* polynomial reproduction threshold `d + 1 ≤ p`. -/
structure BagleyTorvikIVP.AdmissibleCollocation (P : BagleyTorvikIVP)
    {n s p : ℕ} (C : MultinodeCovering n s p) (μ : ℝ) (d : ℕ) : Prop where
  /-- At least two global nodes (`x_0 = 0` and at least one positive collocation node). -/
  two_le_n : 2 ≤ n
  /-- Positive interval length $T > 0$. -/
  T_pos : 0 < P.T
  /-- Initial point alignment $x_0 = 0$. -/
  nodes_zero : C.nodes ⟨0, by omega⟩ = 0
  /-- Right endpoint alignment $x_{n-1} = T$. -/
  nodes_last : C.nodes ⟨n - 1, by omega⟩ = P.T
  /-- Integer Caputo order $m \in \{1, 2\}$. -/
  m_eq : P.m = 1 ∨ P.m = 2
  /-- Fractional order lower bound $m - 1 < \alpha$. -/
  alpha_gt : (P.m : ℝ) - 1 < P.α
  /-- Fractional order upper bound $\alpha < m$. -/
  alpha_lt : P.α < (P.m : ℝ)
  /-- Shepard exponent bound $\mu > 2$ ensuring $C^2$ basis regularity. -/
  two_lt_mu : 2 < μ
  /-- Local stencil size bound $d + 1 \le p$ for degree-$\le d$ polynomial reproduction. -/
  deg_le_stencil : d + 1 ≤ p

/-- Every global node of an admissible IVP collocation covering lies in `[0, P.T]`. -/
theorem BagleyTorvikIVP.AdmissibleCollocation.nodes_mem_Icc {P : BagleyTorvikIVP}
    {n s p : ℕ} {C : MultinodeCovering n s p} {μ : ℝ} {d : ℕ}
    (hC : P.AdmissibleCollocation C μ d) (i : Fin n) :
    C.nodes i ∈ Icc 0 P.T := by
  have hn := hC.two_le_n
  have h1 : C.nodes ⟨0, by omega⟩ ≤ C.nodes i :=
    C.strictMono_nodes.monotone (by change 0 ≤ i.1; omega)
  have h2 : C.nodes i ≤ C.nodes ⟨n - 1, by omega⟩ :=
    C.strictMono_nodes.monotone (by change i.1 ≤ n - 1; have := i.2; omega)
  exact ⟨hC.nodes_zero ▸ h1, hC.nodes_last ▸ h2⟩

/-- Every positive node `⟨j + 1, _⟩` of an admissible IVP collocation covering lies in
`(0, P.T]`. -/
theorem BagleyTorvikIVP.AdmissibleCollocation.succ_node_mem_Ioc {P : BagleyTorvikIVP}
    {n s p : ℕ} {C : MultinodeCovering n s p} {μ : ℝ} {d : ℕ}
    (hC : P.AdmissibleCollocation C μ d) (j : Fin (n - 1)) :
    C.nodes ⟨j.1 + 1, by have := hC.two_le_n; omega⟩ ∈ Ioc 0 P.T := by
  have h1 : C.nodes ⟨0, by have := hC.two_le_n; omega⟩ <
      C.nodes ⟨j.1 + 1, by have := hC.two_le_n; omega⟩ :=
    C.strictMono_nodes (by change 0 < j.1 + 1; omega)
  have h2 : C.nodes ⟨j.1 + 1, by have := hC.two_le_n; omega⟩ ≤
      C.nodes ⟨n - 1, by have := hC.two_le_n; omega⟩ :=
    C.strictMono_nodes.monotone (by change j.1 + 1 ≤ n - 1; omega)
  exact ⟨hC.nodes_zero ▸ h1, hC.nodes_last ▸ h2⟩

/-- Any polynomial solution `φ : ℝ[X]` of degree `≤ d` solves the BVP collocation linear system
$\mathcal{A} \mathbf{y}_\phi = \mathbf{b}$ with zero residual. -/
theorem bvp_poly_colloc_system_eq {P : BagleyTorvikBVP} {n s p : ℕ} {C : MultinodeCovering n s p}
    {μ : ℝ} {d : ℕ} (hC : P.AdmissibleCollocation C μ d) {φ : ℝ[X]} (hdeg : φ.natDegree ≤ d)
    (hsol : P.IsSolution (fun x ↦ φ.eval x)) :
    C.bvpCollocMatrix P μ *ᵥ (fun i : Fin (n - 2) ↦ φ.eval (C.nodes ⟨i.1 + 1, by
      have := hC.three_le_n; omega⟩)) = C.bvpCollocRHS P μ (by have := hC.three_le_n; omega) := by
  have hn3 := hC.three_le_n
  have hn1 : 1 ≤ n := by omega
  have hφ_deg : φ.degree < p := by
    rcases eq_or_ne φ 0 with rfl | hφ0
    · simp
    · rw [Polynomial.degree_eq_natDegree hφ0, Nat.cast_lt]
      exact Nat.lt_of_le_of_lt hdeg hC.deg_le_stencil
  have hφ0 : φ.eval (C.nodes ⟨0, by omega⟩) = P.γ₁ := by
    rw [hC.nodes_zero]; exact hsol.2.1
  have hφT : φ.eval (C.nodes ⟨n - 1, by omega⟩) = P.γ₂ := by
    rw [hC.nodes_last]; exact hsol.2.2
  ext j
  rw [Matrix.mulVec, dotProduct]
  have hmem := hC.interior_node_mem_Ioo j
  have hcol : ∑ i : Fin n, C.shepardBTCollocOp P μ i (C.nodes ⟨j.1 + 1, by omega⟩) *
      φ.eval (C.nodes i) = P.h (C.nodes ⟨j.1 + 1, by omega⟩) := by
    rw [← C.shepardBTCollocVec_eq_sum P hC.two_lt_mu (fun i ↦ φ.eval (C.nodes i))
        (C.nodes ⟨j.1 + 1, by omega⟩),
      C.shepardBTCollocVec_eval_poly hn1 P.ρ P.lam P.σ hC.m_eq hC.alpha_lt hC.two_lt_mu hφ_deg
        hmem.1.le]
    exact hsol.1 _ hmem
  rw [MultinodeCovering.sum_fin_split_boundary hn3, hφ0, hφT] at hcol
  simp only [MultinodeCovering.bvpCollocMatrix_apply, MultinodeCovering.bvpCollocRHS_def]
  linarith

/-- **Polynomial exactness of the Bagley–Torvik BVP collocation method**: assume `P` admits a
polynomial solution `φ : ℝ[X]` of degree `≤ d` and the $(n - 2) \times (n - 2)$ collocation matrix
$\mathcal{A}$ (`C.bvpCollocMatrix P μ`) is nonsingular (`IsUnit`). Then the reconstructed multinode
Shepard approximant $\tilde{y}(x)$ coincides identically with $\phi(x)$ for all $x \in [0, T]$
(without needing to assume polynomial solution uniqueness in advance). -/
theorem bvp_poly_exactness {P : BagleyTorvikBVP} {n s p : ℕ} {C : MultinodeCovering n s p}
    {μ : ℝ} {d : ℕ} (hC : P.AdmissibleCollocation C μ d) {φ : ℝ[X]} (hdeg : φ.natDegree ≤ d)
    (hsol : P.IsSolution (fun x ↦ φ.eval x))
    (hreg : IsUnit (C.bvpCollocMatrix P μ)) :
    ∀ x ∈ Icc 0 P.T, C.bvpCollocApprox P μ (by have := hC.three_le_n; omega) x = φ.eval x := by
  have hn3 := hC.three_le_n
  have hn1 : 1 ≤ n := by omega
  have hμ0 : 0 < μ := by linarith [hC.two_lt_mu]
  have hφ_deg : φ.degree < p := by
    rcases eq_or_ne φ 0 with rfl | hφ0
    · simp
    · rw [Polynomial.degree_eq_natDegree hφ0, Nat.cast_lt]
      exact Nat.lt_of_le_of_lt hdeg hC.deg_le_stencil
  have hdet : IsUnit (C.bvpCollocMatrix P μ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hreg
  have hsys := bvp_poly_colloc_system_eq hC hdeg hsol
  have hy_eq : (C.bvpCollocMatrix P μ)⁻¹ *ᵥ C.bvpCollocRHS P μ (by omega) =
      fun i : Fin (n - 2) ↦ φ.eval (C.nodes ⟨i.1 + 1, by omega⟩) := by
    rw [← hsys, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hφ0 : φ.eval (C.nodes ⟨0, by omega⟩) = P.γ₁ := by
    rw [hC.nodes_zero]; exact hsol.2.1
  have hφT : φ.eval (C.nodes ⟨n - 1, by omega⟩) = P.γ₂ := by
    rw [hC.nodes_last]; exact hsol.2.2
  have hext : MultinodeCovering.bvpExtendVec (by omega) P.γ₁ P.γ₂
      (fun i : Fin (n - 2) ↦ φ.eval (C.nodes ⟨i.1 + 1, by omega⟩)) =
      fun i : Fin n ↦ φ.eval (C.nodes i) :=
    MultinodeCovering.bvpExtendVec_eval_eq (C := C) hn3 P.γ₁ P.γ₂ (y := fun t ↦ φ.eval t) hφ0 hφT
  intro x _
  rw [MultinodeCovering.bvpCollocApprox_def, hy_eq, hext]
  exact C.multinodeShepardVec_eval_poly hn1 hμ0 hφ_deg x

/-- Nonsingularity of `C.bvpCollocMatrix P μ` under `P.AdmissibleCollocation C μ d` implies at most
one polynomial solution of `P` of degree `≤ d`. -/
theorem bvp_poly_solution_unique_of_isUnit {P : BagleyTorvikBVP} {n s p : ℕ}
    {C : MultinodeCovering n s p} {μ : ℝ} {d : ℕ} (hC : P.AdmissibleCollocation C μ d)
    (hreg : IsUnit (C.bvpCollocMatrix P μ)) {φ₁ φ₂ : ℝ[X]}
    (hd₁ : φ₁.natDegree ≤ d) (hd₂ : φ₂.natDegree ≤ d)
    (hs₁ : P.IsSolution (fun x ↦ φ₁.eval x)) (hs₂ : P.IsSolution (fun x ↦ φ₂.eval x)) :
    φ₁ = φ₂ := by
  have heq : ∀ x ∈ Ioo 0 P.T, φ₁.eval x = φ₂.eval x := fun x hx ↦ by
    have hx' : x ∈ Icc 0 P.T := ⟨hx.1.le, hx.2.le⟩
    rw [← bvp_poly_exactness hC hd₁ hs₁ hreg x hx', bvp_poly_exactness hC hd₂ hs₂ hreg x hx']
  exact Polynomial.eq_of_infinite_eval_eq φ₁ φ₂
    ((Set.Ioo_infinite hC.T_pos).mono fun x hx ↦ heq x hx)

/-- Any polynomial solution `φ : ℝ[X]` of degree `≤ d` gives zero residual $\mathbf{b} -
\mathcal{A} \mathbf{y}_\phi = 0$ for the IVP collocation system. -/
theorem ivp_poly_colloc_system_eq {P : BagleyTorvikIVP} {n s p : ℕ} {C : MultinodeCovering n s p}
    {μ : ℝ} {d : ℕ} (hC : P.AdmissibleCollocation C μ d) {φ : ℝ[X]} (hdeg : φ.natDegree ≤ d)
    (hsol : P.IsSolution (fun x ↦ φ.eval x)) :
    C.ivpCollocMatrix P μ *ᵥ
        (fun i : Fin (n - 1) ↦ φ.eval (C.nodes ⟨i.1 + 1, by have := hC.two_le_n; omega⟩)) =
      C.ivpCollocRHS P μ (by have := hC.two_le_n; omega) := by
  have hn2 := hC.two_le_n
  have hn1 : 1 ≤ n := by omega
  have hφ_deg : φ.degree < p := by
    rcases eq_or_ne φ 0 with rfl | hφ0
    · simp
    · rw [Polynomial.degree_eq_natDegree hφ0, Nat.cast_lt]
      exact Nat.lt_of_le_of_lt hdeg hC.deg_le_stencil
  have hφ0 : φ.eval (C.nodes ⟨0, by omega⟩) = P.γ₁ := by
    rw [hC.nodes_zero]; exact hsol.2.1
  ext j
  rw [Matrix.mulVec, dotProduct]
  by_cases hj : j.1 < n - 1
  · have hmem := hC.succ_node_mem_Ioc ⟨j.1, hj⟩
    have hcol : ∑ i : Fin n, C.ivpBTCollocOp P μ i (C.nodes ⟨j.1 + 1, by omega⟩) *
        φ.eval (C.nodes i) = P.h (C.nodes ⟨j.1 + 1, by omega⟩) := by
      have hvec : C.shepardBTCollocVec P.ρ P.lam P.σ P.m P.α μ (fun i ↦ φ.eval (C.nodes i))
          (C.nodes ⟨j.1 + 1, by omega⟩) =
          ∑ i : Fin n, C.ivpBTCollocOp P μ i (C.nodes ⟨j.1 + 1, by omega⟩) *
            φ.eval (C.nodes i) := by
        rw [MultinodeCovering.shepardBTCollocVec_def,
          C.iteratedDeriv_multinodeShepardVec_of_lt hC.two_lt_mu _ _,
          C.caputoShepardVecQuad_def, C.multinodeShepardVec_def,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [MultinodeCovering.ivpBTCollocOp_def]
        ring
      rw [← hvec, C.shepardBTCollocVec_eval_poly hn1 P.ρ P.lam P.σ hC.m_eq hC.alpha_lt
          hC.two_lt_mu hφ_deg hmem.1.le]
      exact hsol.1 _ hmem
    rw [MultinodeCovering.sum_fin_split_initial hn1, hφ0] at hcol
    rw [C.ivpCollocRHS_apply_diff P μ hn1 hj]
    have hm : ∀ i : Fin (n - 1), C.ivpCollocMatrix P μ j i =
        C.ivpBTCollocOp P μ ⟨i.1 + 1, by omega⟩ (C.nodes ⟨j.1 + 1, by omega⟩) :=
      fun i ↦ C.ivpCollocMatrix_apply_diff P μ hj i
    simp_rw [hm]; linarith
  · have hj_eq : j = ⟨n - 1, by omega⟩ :=
      Fin.ext (Nat.le_antisymm (Nat.le_sub_one_of_lt j.isLt) (not_lt.mp hj))
    rw [hj_eq]
    have hder : ∑ i : Fin n, deriv (C.cardinalBasis μ i) 0 * φ.eval (C.nodes i) = P.γ₂ := by
      have hm1 : (1 : ℝ) < μ := by linarith [hC.two_lt_mu]
      have hsum := C.sum_iteratedDeriv_cardinalBasis_mul_eval_poly (m := 1) hn1
        (by exact_mod_cast hm1) hφ_deg 0
      simp only [iteratedDeriv_one] at hsum
      rw [hsum]
      exact hsol.2.2
    rw [MultinodeCovering.sum_fin_split_initial hn1, hφ0] at hder
    rw [C.ivpCollocRHS_apply_init P μ hn1]
    have hm : ∀ i : Fin (n - 1), C.ivpCollocMatrix P μ ⟨n - 1, by omega⟩ i =
        deriv (C.cardinalBasis μ ⟨i.1 + 1, by omega⟩) 0 :=
      fun i ↦ C.ivpCollocMatrix_apply_init P μ hn1 i
    simp_rw [hm]
    linarith

/-- Uniqueness of the zero-residual solution of the IVP collocation system in the least-squares
sense when `C.ivpCollocMatrix P μ` has full column rank `n - 1`. -/
theorem ivp_leastSquares_unique_of_zero_residual {P : BagleyTorvikIVP} {n s p : ℕ}
    {C : MultinodeCovering n s p} {μ : ℝ} (hn : 1 ≤ n)
    (hrank : (C.ivpCollocMatrix P μ).rank = n - 1) {y : Fin (n - 1) → ℝ}
    (hres : C.ivpCollocRHS P μ hn - C.ivpCollocMatrix P μ *ᵥ y = 0) :
    y = C.ivpLeastSquaresVec P μ hn ∧
      ∀ z : Fin (n - 1) → ℝ,
        (C.ivpCollocRHS P μ hn - C.ivpCollocMatrix P μ *ᵥ y) ⬝ᵥ
            (C.ivpCollocRHS P μ hn - C.ivpCollocMatrix P μ *ᵥ y) ≤
          (C.ivpCollocRHS P μ hn - C.ivpCollocMatrix P μ *ᵥ z) ⬝ᵥ
            (C.ivpCollocRHS P μ hn - C.ivpCollocMatrix P μ *ᵥ z) := by
  have hy_eq : C.ivpCollocMatrix P μ *ᵥ y = C.ivpCollocRHS P μ hn := (sub_eq_zero.mp hres).symm
  have hls : C.ivpLeastSquaresVec P μ hn = y := by
    rw [MultinodeCovering.ivpLeastSquaresVec_def]
    exact mulVec_eq_of_rank_eq hrank hy_eq
  refine ⟨hls.symm, fun z ↦ ?_⟩
  rw [hres, zero_dotProduct]
  have hls_eq := leastSquares_norm_sq_eq (C.ivpCollocMatrix P μ) hrank
    (y := z) (b := C.ivpCollocRHS P μ hn)
  dsimp only at hls_eq
  rw [← MultinodeCovering.ivpLeastSquaresVec_def, hls, hres, zero_dotProduct, zero_add] at hls_eq
  rw [hls_eq]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

/-- **Polynomial exactness of the Bagley–Torvik IVP collocation method**: assume the IVP `P`
admits a polynomial solution `φ : ℝ[X]` of degree `≤ d` and the $n \times (n - 1)$ collocation
matrix $\mathcal{A}$ (`C.ivpCollocMatrix P μ`) has full column rank `n - 1`. Then the vector
$\tilde{\mathbf{y}} = [\phi(x_1), \dots, \phi(x_{n-1})]$ is the unique zero-residual least-squares
solution of $\mathcal{A} \mathbf{y} = \mathbf{b}$ and the reconstructed multinode Shepard
approximant $\tilde{y}(x)$ coincides identically with $\phi(x)$ for all $x \in [0, T]$. -/
theorem ivp_poly_exactness {P : BagleyTorvikIVP} {n s p : ℕ} {C : MultinodeCovering n s p}
    {μ : ℝ} {d : ℕ} (hC : P.AdmissibleCollocation C μ d) {φ : ℝ[X]} (hdeg : φ.natDegree ≤ d)
    (hsol : P.IsSolution (fun x ↦ φ.eval x))
    (hrank : (C.ivpCollocMatrix P μ).rank = n - 1) :
    ∀ x ∈ Icc 0 P.T, C.ivpCollocApprox P μ (by have := hC.two_le_n; omega) x = φ.eval x := by
  have hn2 := hC.two_le_n
  have hn1 : 1 ≤ n := by omega
  have hμ0 : 0 < μ := by linarith [hC.two_lt_mu]
  have hφ_deg : φ.degree < p := by
    rcases eq_or_ne φ 0 with rfl | hφ0
    · simp
    · rw [Polynomial.degree_eq_natDegree hφ0, Nat.cast_lt]
      exact Nat.lt_of_le_of_lt hdeg hC.deg_le_stencil
  have hsys := ivp_poly_colloc_system_eq hC hdeg hsol
  have hy_eq : C.ivpLeastSquaresVec P μ hn1 =
      fun i : Fin (n - 1) ↦ φ.eval (C.nodes ⟨i.1 + 1, by omega⟩) := by
    rw [MultinodeCovering.ivpLeastSquaresVec_def]
    exact mulVec_eq_of_rank_eq hrank hsys
  have hφ0 : φ.eval (C.nodes ⟨0, by omega⟩) = P.γ₁ := by
    rw [hC.nodes_zero]; exact hsol.2.1
  have hext : MultinodeCovering.ivpExtendVec hn1 P.γ₁
      (fun i : Fin (n - 1) ↦ φ.eval (C.nodes ⟨i.1 + 1, by omega⟩)) =
      fun i : Fin n ↦ φ.eval (C.nodes i) :=
    MultinodeCovering.ivpExtendVec_eval_eq (C := C) hn1 P.γ₁ (y := fun t ↦ φ.eval t) hφ0
  intro x _
  rw [MultinodeCovering.ivpCollocApprox_def, hy_eq, hext]
  exact C.multinodeShepardVec_eval_poly hn1 hμ0 hφ_deg x

/-! ### 4. Concrete Three-Node Benchmark Instantiations, Errata Witness, and Covering Bridges -/

private lemma unitThreeNodeCovering_cardinalBasis_zero (x : ℝ) :
    unitThreeNodeCovering.cardinalBasis 4 0 x =
      (1 - x) ^ 4 / ((1 - x) ^ 4 + x ^ 4) * (1 - 2 * x) := by
  have hact0 : unitThreeNodeCovering.activeStencils 0 = {0} := by
    ext k; fin_cases k <;> decide
  have hdiff0 : Finset.univ \ unitThreeNodeCovering.stencilSet 0 = {2} := by
    ext j; fin_cases j <;> decide
  have hdiff1 : Finset.univ \ unitThreeNodeCovering.stencilSet 1 = {0} := by
    ext j; fin_cases j <;> decide
  have hb0 : unitThreeNodeCovering.multinodeBasis 4 0 x = (1 - x) ^ 4 / ((1 - x) ^ 4 + x ^ 4) := by
    have h4 : (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) := by norm_num
    rw [h4, unitThreeNodeCovering.multinodeBasis_even_eq_polyClearedFactor_div (by omega) 0 x,
      Fin.sum_univ_two, MultinodeCovering.polyClearedFactor_def,
      MultinodeCovering.polyClearedFactor_def, hdiff0, hdiff1]
    simp only [Finset.prod_singleton, unitThreeNodeCovering_nodes, Fin.val_zero, Fin.val_two,
      Nat.cast_zero, zero_div, sub_zero, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num,
      show (2 * 2 : ℕ) = 4 by rfl]
    rw [show (x - 1) ^ 4 = (1 - x) ^ 4 by ring]
  have hl0 : unitThreeNodeCovering.stencilLagrange 0 0 x = 1 - 2 * x := by
    have h00 : (0 : Fin 3) = unitThreeNodeCovering.stencil 0 0 := rfl
    rw [h00, unitThreeNodeCovering.stencilLagrange_stencil,
      unitThreeNodeCovering.eval_localLagrangePoly]
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her, Finset.prod_singleton]
    simp [unitThreeNodeCovering_nodes]; ring
  rw [MultinodeCovering.cardinalBasis_def, hact0, Finset.sum_singleton, hb0, hl0]

private lemma unitThreeNode_den_pos (x : ℝ) : 0 < (1 - x) ^ 4 + x ^ 4 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · norm_num
  · have hp : 0 < (x ^ 2) ^ 2 := pow_pos (sq_pos_of_ne_zero hx0) 2
    rw [← pow_mul] at hp
    exact add_pos_of_nonneg_of_pos (by positivity) hp

private lemma unitThreeNodeCovering_cardinalBasis_one (x : ℝ) :
    unitThreeNodeCovering.cardinalBasis 4 1 x =
      2 * (x * (1 - x) ^ 4 + (1 - x) * x ^ 4) / ((1 - x) ^ 4 + x ^ 4) := by
  have hact1 : unitThreeNodeCovering.activeStencils 1 = {0, 1} := by
    ext k; fin_cases k <;> decide
  have hdiff0 : Finset.univ \ unitThreeNodeCovering.stencilSet 0 = {2} := by
    ext j; fin_cases j <;> decide
  have hdiff1 : Finset.univ \ unitThreeNodeCovering.stencilSet 1 = {0} := by
    ext j; fin_cases j <;> decide
  have hb0 : unitThreeNodeCovering.multinodeBasis 4 0 x = (1 - x) ^ 4 / ((1 - x) ^ 4 + x ^ 4) := by
    have h4 : (4 : ℝ) = ((2 * 2 : ℕ) : ℝ) := by norm_num
    rw [h4, unitThreeNodeCovering.multinodeBasis_even_eq_polyClearedFactor_div (by omega) 0 x,
      Fin.sum_univ_two, MultinodeCovering.polyClearedFactor_def,
      MultinodeCovering.polyClearedFactor_def, hdiff0, hdiff1]
    simp only [Finset.prod_singleton, unitThreeNodeCovering_nodes, Fin.val_zero, Fin.val_two,
      Nat.cast_zero, zero_div, sub_zero, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num,
      show (2 * 2 : ℕ) = 4 by rfl]
    rw [show (x - 1) ^ 4 = (1 - x) ^ 4 by ring]
  have hb1 : unitThreeNodeCovering.multinodeBasis 4 1 x = x ^ 4 / ((1 - x) ^ 4 + x ^ 4) := by
    have hsum := unitThreeNodeCovering.sum_multinodeBasis_eq_one (by omega)
      (by norm_num : (0 : ℝ) < 4) x
    rw [Fin.sum_univ_two, hb0] at hsum
    have hden : (1 - x) ^ 4 + x ^ 4 ≠ 0 := (unitThreeNode_den_pos x).ne'
    field_simp [hden] at hsum ⊢
    linarith
  have hl01 : unitThreeNodeCovering.stencilLagrange 0 1 x = 2 * x := by
    have h01 : (1 : Fin 3) = unitThreeNodeCovering.stencil 0 1 := rfl
    rw [h01, unitThreeNodeCovering.stencilLagrange_stencil,
      unitThreeNodeCovering.eval_localLagrangePoly]
    have her : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    rw [her, Finset.prod_singleton]
    simp [unitThreeNodeCovering_nodes]; ring
  have hl11 : unitThreeNodeCovering.stencilLagrange 1 1 x = 2 - 2 * x := by
    have h11 : (1 : Fin 3) = unitThreeNodeCovering.stencil 1 0 := rfl
    rw [h11, unitThreeNodeCovering.stencilLagrange_stencil,
      unitThreeNodeCovering.eval_localLagrangePoly]
    have her : Finset.univ.erase (0 : Fin 2) = {1} := by decide
    rw [her, Finset.prod_singleton]
    simp [unitThreeNodeCovering_nodes]
    ring
  rw [MultinodeCovering.cardinalBasis_def, hact1,
    Finset.sum_insert (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))),
    Finset.sum_singleton, hb0, hb1, hl01, hl11]
  have hden : (1 - x) ^ 4 + x ^ 4 ≠ 0 := (unitThreeNode_den_pos x).ne'
  field_simp [hden]

private lemma unitThreeNodeCovering_cardinalBasis_two (x : ℝ) :
    unitThreeNodeCovering.cardinalBasis 4 2 x =
      x ^ 4 / ((1 - x) ^ 4 + x ^ 4) * (2 * x - 1) := by
  have hsum := unitThreeNodeCovering.sum_cardinalBasis_mul_eval_poly (by omega)
    (by norm_num : (0 : ℝ) < 4) (P := Polynomial.X) (by simp) x
  rw [Fin.sum_univ_three] at hsum
  simp only [Polynomial.eval_X, unitThreeNodeCovering_nodes, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, zero_div, mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat,
    show (2 : ℝ) / 2 = 1 by norm_num, mul_one] at hsum
  have h1 : unitThreeNodeCovering.cardinalBasis 4 1 x * (1 / 2) +
      unitThreeNodeCovering.cardinalBasis 4 2 x = x := hsum
  rw [unitThreeNodeCovering_cardinalBasis_one] at h1
  have hden : (1 - x) ^ 4 + x ^ 4 ≠ 0 := (unitThreeNode_den_pos x).ne'
  have h2 : unitThreeNodeCovering.cardinalBasis 4 2 x =
      x - 2 * (x * (1 - x) ^ 4 + (1 - x) * x ^ 4) / ((1 - x) ^ 4 + x ^ 4) * (1 / 2) := by
    linarith
  rw [h2]
  field_simp [hden]
  ring

private lemma unitThreeNode_pow4_sub_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 4) (-4 * (1 - x) ^ 3) x := by
  have h := (hasDerivAt_pow 4 (1 - x)).comp x ((hasDerivAt_id' x).const_sub 1)
  exact h.congr_deriv (by ring)

private lemma unitThreeNode_pow3_sub_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 3) (-3 * (1 - x) ^ 2) x := by
  have h := (hasDerivAt_pow 3 (1 - x)).comp x ((hasDerivAt_id' x).const_sub 1)
  exact h.congr_deriv (by ring)

private lemma unitThreeNode_num_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 2 * (t * (1 - t) ^ 4 + (1 - t) * t ^ 4))
      (2 * ((1 - x) ^ 4 - 4 * x * (1 - x) ^ 3 - x ^ 4 + 4 * (1 - x) * x ^ 3)) x := by
  have ha := (hasDerivAt_id' x).mul (unitThreeNode_pow4_sub_hasDerivAt x)
  have hb := ((hasDerivAt_id' x).const_sub 1).mul (hasDerivAt_pow 4 x)
  exact ((ha.add hb).const_mul 2).congr_deriv (by ring)

private lemma unitThreeNode_den_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 4 + t ^ 4) (-4 * (1 - x) ^ 3 + 4 * x ^ 3) x :=
  ((unitThreeNode_pow4_sub_hasDerivAt x).add (hasDerivAt_pow 4 x)).congr_deriv (by ring)

private lemma deriv_unitThreeNodeCovering_cardinalBasis_one_at_zero :
    deriv (unitThreeNodeCovering.cardinalBasis 4 1) 0 = 2 := by
  have hd_num : HasDerivAt (fun t : ℝ ↦ 2 * (t * (1 - t) ^ 4 + (1 - t) * t ^ 4)) 2 0 :=
    (unitThreeNode_num_hasDerivAt 0).congr_deriv (by norm_num)
  have hd_den : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 4 + t ^ 4) (-4) 0 :=
    (unitThreeNode_den_hasDerivAt 0).congr_deriv (by norm_num)
  have hq : HasDerivAt
      (fun x : ℝ ↦ 2 * (x * (1 - x) ^ 4 + (1 - x) * x ^ 4) / ((1 - x) ^ 4 + x ^ 4)) 2 0 :=
    (hd_num.div hd_den (by norm_num)).congr_deriv (by norm_num)
  have heq : unitThreeNodeCovering.cardinalBasis 4 1 =
      fun x ↦ 2 * (x * (1 - x) ^ 4 + (1 - x) * x ^ 4) / ((1 - x) ^ 4 + x ^ 4) :=
    funext unitThreeNodeCovering_cardinalBasis_one
  rw [heq]
  exact hq.deriv

private lemma deriv_unitThreeNodeCovering_cardinalBasis_two_at_zero :
    deriv (unitThreeNodeCovering.cardinalBasis 4 2) 0 = 0 := by
  have hd_x4 : HasDerivAt (fun x : ℝ ↦ x ^ 4) 0 0 := by simpa using hasDerivAt_pow 4 (0 : ℝ)
  have hd_den : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 4 + x ^ 4) (-4) 0 :=
    (unitThreeNode_den_hasDerivAt 0).congr_deriv (by norm_num)
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).sub_const 1).congr_deriv (by norm_num)
  have hq : HasDerivAt (fun x : ℝ ↦ x ^ 4 / ((1 - x) ^ 4 + x ^ 4) * (2 * x - 1)) 0 0 :=
    ((hd_x4.div hd_den (by norm_num)).mul hd_lin).congr_deriv (by norm_num)
  have heq : unitThreeNodeCovering.cardinalBasis 4 2 =
      fun x ↦ x ^ 4 / ((1 - x) ^ 4 + x ^ 4) * (2 * x - 1) :=
    funext unitThreeNodeCovering_cardinalBasis_two
  rw [heq]
  exact hq.deriv

private lemma unitThreeNode_dnum_hasDerivAt (x : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ 2 * ((1 - t) ^ 4 - 4 * t * (1 - t) ^ 3 - t ^ 4 + 4 * (1 - t) * t ^ 3))
      (2 * (-8 * (1 - x) ^ 3 + 12 * x * (1 - x) ^ 2 - 8 * x ^ 3 + 12 * (1 - x) * x ^ 2)) x := by
  have h1 := unitThreeNode_pow4_sub_hasDerivAt x
  have h2 := ((hasDerivAt_id' x).const_mul 4).mul (unitThreeNode_pow3_sub_hasDerivAt x)
  have h3 := hasDerivAt_pow 4 x
  have h4 := (((hasDerivAt_id' x).const_sub 1).const_mul 4).mul (hasDerivAt_pow 3 x)
  exact (((h1.sub h2).sub h3).add h4).const_mul 2 |>.congr_deriv (by ring)

private lemma unitThreeNode_dden_hasDerivAt (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -4 * (1 - t) ^ 3 + 4 * t ^ 3)
      (12 * (1 - x) ^ 2 + 12 * x ^ 2) x := by
  have ha := (unitThreeNode_pow3_sub_hasDerivAt x).const_mul (-4)
  have hb := (hasDerivAt_pow 3 x).const_mul 4
  exact (ha.add hb).congr_deriv (by ring)

private lemma iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at (x : ℝ)
    (v : ℝ)
    (hv : (2 * (-8 * (1 - x) ^ 3 + 12 * x * (1 - x) ^ 2 - 8 * x ^ 3 + 12 * (1 - x) * x ^ 2) *
          ((1 - x) ^ 4 + x ^ 4) -
        2 * (x * (1 - x) ^ 4 + (1 - x) * x ^ 4) * (12 * (1 - x) ^ 2 + 12 * x ^ 2)) *
          ((1 - x) ^ 4 + x ^ 4) ^ 2 -
        (2 * ((1 - x) ^ 4 - 4 * x * (1 - x) ^ 3 - x ^ 4 + 4 * (1 - x) * x ^ 3) *
            ((1 - x) ^ 4 + x ^ 4) -
          2 * (x * (1 - x) ^ 4 + (1 - x) * x ^ 4) * (-4 * (1 - x) ^ 3 + 4 * x ^ 3)) *
          (2 * ((1 - x) ^ 4 + x ^ 4) * (-4 * (1 - x) ^ 3 + 4 * x ^ 3)) =
      v * (((1 - x) ^ 4 + x ^ 4) ^ 2) ^ 2) :
    iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 1) x = v := by
  let num : ℝ → ℝ := fun t ↦ 2 * (t * (1 - t) ^ 4 + (1 - t) * t ^ 4)
  let den : ℝ → ℝ := fun t ↦ (1 - t) ^ 4 + t ^ 4
  let dnum : ℝ → ℝ := fun t ↦
    2 * ((1 - t) ^ 4 - 4 * t * (1 - t) ^ 3 - t ^ 4 + 4 * (1 - t) * t ^ 3)
  let dden : ℝ → ℝ := fun t ↦ -4 * (1 - t) ^ 3 + 4 * t ^ 3
  let q1 : ℝ → ℝ := fun t ↦ (dnum t * den t - num t * dden t) / den t ^ 2
  have hq1 : ∀ t : ℝ, HasDerivAt (unitThreeNodeCovering.cardinalBasis 4 1) (q1 t) t := fun t ↦ by
    have hdiv : HasDerivAt (fun s ↦ num s / den s) (q1 t) t :=
      (unitThreeNode_num_hasDerivAt t).div (unitThreeNode_den_hasDerivAt t)
        (unitThreeNode_den_pos t).ne'
    have hfun : unitThreeNodeCovering.cardinalBasis 4 1 = fun s ↦ num s / den s :=
      funext unitThreeNodeCovering_cardinalBasis_one
    exact hdiv.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq hfun)
  have htop := ((unitThreeNode_dnum_hasDerivAt x).mul (unitThreeNode_den_hasDerivAt x)).sub
    ((unitThreeNode_num_hasDerivAt x).mul (unitThreeNode_dden_hasDerivAt x))
  have hbot : HasDerivAt (fun t : ℝ ↦ den t ^ 2) (2 * den x * dden x) x := by
    have h := (hasDerivAt_pow 2 (den x)).comp x (unitThreeNode_den_hasDerivAt x)
    exact h.congr_deriv (by dsimp [dden]; ring)
  have hden2 : den x ^ 2 ≠ 0 := pow_ne_zero 2 (unitThreeNode_den_pos x).ne'
  have hq1_at : HasDerivAt q1 v x := by
    refine (htop.div hbot hden2).congr_deriv ?_
    rw [div_eq_iff (pow_ne_zero 2 hden2)]
    dsimp [num, den, dnum, dden]
    linarith
  have hder_eq : deriv (unitThreeNodeCovering.cardinalBasis 4 1) = q1 :=
    funext fun t ↦ (hq1 t).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hder_eq]
  exact hq1_at.deriv

private lemma iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at_half :
    iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 1) (1 / 2) = -32 :=
  iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at (1 / 2) (-32) (by norm_num)

private lemma unitThreeNodeCovering_cardinalBasis_zero_at_half :
    unitThreeNodeCovering.cardinalBasis 4 0 (1 / 2) = 0 := by
  rw [unitThreeNodeCovering_cardinalBasis_zero]; norm_num

private lemma unitThreeNodeCovering_cardinalBasis_one_at_half :
    unitThreeNodeCovering.cardinalBasis 4 1 (1 / 2) = 1 := by
  rw [unitThreeNodeCovering_cardinalBasis_one]; norm_num

private lemma unitThreeNodeCovering_cardinalBasis_two_at_half :
    unitThreeNodeCovering.cardinalBasis 4 2 (1 / 2) = 0 := by
  rw [unitThreeNodeCovering_cardinalBasis_two]; norm_num

private lemma jacobiZero_neg_half_zero_one :
    Polynomial.jacobiZero (-(1 / 2 : ℝ)) 0 1 ⟨0, Nat.zero_lt_one⟩ = 1 / 3 := by
  have hsm := Polynomial.jacobiSmallestZero_one (α := -(1 / 2 : ℝ)) (β := 0)
    (by norm_num) (by norm_num)
  rw [Polynomial.jacobiSmallestZero_def] at hsm
  simp only [Nat.zero_lt_one, ↓reduceDIte] at hsm
  rw [hsm]; norm_num

private lemma gaussJacobiWeight_neg_half_zero_one :
    Polynomial.gaussJacobiWeight (-(1 / 2 : ℝ)) 0 1 ⟨0, Nat.zero_lt_one⟩ = 2 * Real.sqrt 2 := by
  have hsum := Polynomial.sum_gaussJacobiWeight (α := -(1 / 2 : ℝ)) (β := 0)
    (by norm_num) (by norm_num) Nat.zero_lt_one
  rw [Fin.sum_univ_one, Polynomial.jacobiNormSq_zero_eq (by norm_num) (by norm_num),
    ProbabilityTheory.beta] at hsum
  have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
  rw [h0, hsum]
  have hΓ : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.Gamma (1 / 2) :=
    Real.Gamma_add_one (by norm_num)
  rw [show -(1 / 2 : ℝ) + 0 + 1 = 1 / 2 by norm_num,
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, show (0 : ℝ) + 1 = 1 by norm_num,
    Real.Gamma_one, mul_one, hΓ,
    show (2 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 2 by rw [Real.sqrt_eq_rpow]]
  have hΓhalf : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  field_simp [hΓhalf]

private lemma caputoQuadNode_three_two_one :
    caputoQuadNode (1 / 2) (quadOrder 3 2) 2 (3 / 2) ⟨0, by simp [quadOrder_eq_div]⟩ = 1 / 3 := by
  have hq : quadOrder 3 2 = 1 := by simp [quadOrder_eq_div]
  have hj : Polynomial.jacobiZero (-(1 / 2 : ℝ)) 0 (quadOrder 3 2)
      ⟨0, by simp [quadOrder_eq_div]⟩ = 1 / 3 := by
    have : ∀ (m : ℕ) (hm : m = 1) (k : Fin m) (hk : k.1 = 0),
        Polynomial.jacobiZero (-(1 / 2 : ℝ)) 0 m k = 1 / 3 := by
      intro m hm k hk; subst hm
      have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hk
      subst hk0; exact jacobiZero_neg_half_zero_one
    exact this (quadOrder 3 2) hq _ rfl
  rw [caputoQuadNode_def, show ((2 : ℕ) : ℝ) - 3 / 2 - 1 = -(1 / 2 : ℝ) by norm_num, hj]
  norm_num

private lemma iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at_third :
    iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 1) (1 / 3) = 7776 / 4913 :=
  iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at (1 / 3) (7776 / 4913) (by norm_num)

private lemma caputoCardinalQuad_unitThreeNode_one_at_half :
    unitThreeNodeCovering.caputoCardinalQuad 4 2 (3 / 2) 1 (1 / 2) =
      7776 * Real.sqrt 2 / (4913 * Real.sqrt Real.pi) := by
  rw [MultinodeCovering.caputoCardinalQuad_def]
  have hq : quadOrder 3 2 = 1 := by simp [quadOrder_eq_div]
  have hsum : (∑ k : Fin (quadOrder 3 2),
        Polynomial.gaussJacobiWeight ((2 : ℝ) - (3 / 2 : ℝ) - 1) 0 (quadOrder 3 2) k *
          iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 1)
            (caputoQuadNode (1 / 2) (quadOrder 3 2) 2 (3 / 2) k)) =
      2 * Real.sqrt 2 * (7776 / 4913) := by
    have hs : ∀ (f : Fin (quadOrder 3 2) → ℝ),
        (∑ k : Fin (quadOrder 3 2), f k) = f ⟨0, by simp [hq]⟩ := by
      intro f
      have : (Finset.univ : Finset (Fin (quadOrder 3 2))) = {⟨0, by simp [hq]⟩} := by
        ext k
        refine ⟨fun _ ↦ Finset.mem_singleton.mpr (Fin.ext ?_), fun _ ↦ Finset.mem_univ _⟩
        have := k.2
        omega
      rw [this, Finset.sum_singleton]
    rw [hs]
    have hw : Polynomial.gaussJacobiWeight (-(1 / 2 : ℝ)) 0 (quadOrder 3 2) ⟨0, by simp [hq]⟩ =
        2 * Real.sqrt 2 := by
      have : ∀ (m : ℕ) (hm : m = 1) (k : Fin m) (hk : k.1 = 0),
          Polynomial.gaussJacobiWeight (-(1 / 2 : ℝ)) 0 m k = 2 * Real.sqrt 2 := by
        intro m hm k hk; subst hm
        have hk0 : k = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hk
        subst hk0; exact gaussJacobiWeight_neg_half_zero_one
      exact this (quadOrder 3 2) hq _ rfl
    have heq : (2 : ℝ) - (3 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [heq, hw, caputoQuadNode_three_two_one,
      iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at_third]
  simp only [Nat.cast_ofNat]
  rw [show (2 : ℝ) - 3 / 2 = 1 / 2 by norm_num,
    show (1 / 2 : ℝ) - 1 = (2 : ℝ) - 3 / 2 - 1 by norm_num, hsum, Real.Gamma_one_half_eq]
  have hpow : ((1 / 2 : ℝ) / 2) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, ← Real.sqrt_eq_rpow,
      Real.sqrt_sq (by norm_num)]
  rw [hpow]
  field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']

private lemma iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_zero_at_half :
    iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 0) (1 / 2) = 16 := by
  have hsum := unitThreeNodeCovering.sum_iteratedDeriv_cardinalBasis_mul_eval_poly (by omega)
    (by norm_num : (2 : ℝ) < 4) (P := (1 : ℝ[X])) (by simp) (1 / 2)
  have hsumX := unitThreeNodeCovering.sum_iteratedDeriv_cardinalBasis_mul_eval_poly (by omega)
    (by norm_num : (2 : ℝ) < 4) (P := Polynomial.X) (by simp) (1 / 2)
  rw [Fin.sum_univ_three] at hsum hsumX
  simp only [Polynomial.eval_one, mul_one, Polynomial.eval_X, unitThreeNodeCovering_nodes,
    Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_div, mul_zero, zero_add,
    Nat.cast_one, Nat.cast_ofNat, show (2 : ℝ) / 2 = 1 by norm_num] at hsum hsumX
  have h1z : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) = 0 := by
    rw [iteratedDeriv_const]; rfl
  have hXz : iteratedDeriv 2 (fun y : ℝ ↦ y) (1 / 2) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  rw [h1z] at hsum
  rw [hXz] at hsumX
  rw [iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at_half] at hsum hsumX
  linarith

private lemma iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_two_at_half :
    iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 2) (1 / 2) = 16 := by
  have hsum := unitThreeNodeCovering.sum_iteratedDeriv_cardinalBasis_mul_eval_poly (by omega)
    (by norm_num : (2 : ℝ) < 4) (P := (1 : ℝ[X])) (by simp) (1 / 2)
  rw [Fin.sum_univ_three] at hsum
  simp only [Polynomial.eval_one, mul_one] at hsum
  have h1z : iteratedDeriv 2 (fun _ : ℝ ↦ (1 : ℝ)) (1 / 2) = 0 := by
    rw [iteratedDeriv_const]; rfl
  rw [h1z, iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_zero_at_half,
    iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at_half] at hsum
  linarith

private lemma caputoCardinalQuad_unitThreeNode_two_at_half :
    unitThreeNodeCovering.caputoCardinalQuad 4 2 (3 / 2) 2 (1 / 2) =
      -(1 / 2 : ℝ) * unitThreeNodeCovering.caputoCardinalQuad 4 2 (3 / 2) 1 (1 / 2) := by
  rw [MultinodeCovering.caputoCardinalQuad_def, MultinodeCovering.caputoCardinalQuad_def,
    mul_assoc, mul_left_comm (-(1 / 2 : ℝ)), ← mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hN : quadOrder 3 2 = 1 := by simp [quadOrder_eq_div]
  have hk0 : k = ⟨0, by simp [hN]⟩ := Fin.ext (by
    have := k.2
    omega)
  subst hk0
  have hnode : caputoQuadNode (1 / 2) (quadOrder 3 2) 2 (3 / 2) ⟨0, by simp [hN]⟩ = 1 / 3 :=
    caputoQuadNode_three_two_one
  rw [hnode]
  have hsumX := unitThreeNodeCovering.sum_iteratedDeriv_cardinalBasis_mul_eval_poly (by omega)
    (by norm_num : (2 : ℝ) < 4) (P := Polynomial.X) (by simp) (1 / 3)
  rw [Fin.sum_univ_three] at hsumX
  simp only [Polynomial.eval_X, unitThreeNodeCovering_nodes, Fin.val_zero, Fin.val_one,
    Fin.val_two, Nat.cast_zero, zero_div, mul_zero, zero_add, Nat.cast_one, Nat.cast_ofNat,
    show (2 : ℝ) / 2 = 1 by norm_num, mul_one] at hsumX
  have hXz : iteratedDeriv 2 (fun y : ℝ ↦ y) (1 / 3) = 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; simp
  rw [hXz] at hsumX
  have h2 : iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 2) (1 / 3) =
      -(1 / 2 : ℝ) * iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 1) (1 / 3) := by
    linarith
  rw [h2]; ring

/-- On `unitThreeNodeCovering` (`n = 3, p = 2, μ = 4`), `bvpExample1` satisfies
`AdmissibleCollocation` for affine degree `d = 1`. -/
theorem bvpExample1_unitThreeNode_admissible :
    bvpExample1.AdmissibleCollocation unitThreeNodeCovering 4 1 where
  three_le_n := le_rfl
  T_pos := zero_lt_one
  nodes_zero := by simp [unitThreeNodeCovering_nodes]
  nodes_last := by
    change unitThreeNodeCovering.nodes ⟨3 - 1, by omega⟩ = (1 : ℝ)
    simp [unitThreeNodeCovering_nodes]
  m_eq := Or.inr rfl
  alpha_gt := by change (2 : ℝ) - 1 < 3 / 2; norm_num
  alpha_lt := by change (3 / 2 : ℝ) < (2 : ℝ); norm_num
  two_lt_mu := by norm_num
  deg_le_stencil := le_rfl

/-- On `unitThreeNodeCovering`, `ivpUnitLinear` satisfies `AdmissibleCollocation` for affine
degree `d = 1`. -/
theorem ivpUnitLinear_unitThreeNode_admissible :
    ivpUnitLinear.AdmissibleCollocation unitThreeNodeCovering 4 1 where
  two_le_n := by omega
  T_pos := zero_lt_one
  nodes_zero := by simp [unitThreeNodeCovering_nodes]
  nodes_last := by
    change unitThreeNodeCovering.nodes ⟨3 - 1, by omega⟩ = (1 : ℝ)
    simp [unitThreeNodeCovering_nodes]
  m_eq := Or.inr rfl
  alpha_gt := by change (2 : ℝ) - 1 < 3 / 2; norm_num
  alpha_lt := by change (3 / 2 : ℝ) < (2 : ℝ); norm_num
  two_lt_mu := by norm_num
  deg_le_stencil := le_rfl

private lemma caputoCardinalQuad_unitThreeNode_one_at_half_lt_four :
    7776 * Real.sqrt 2 / (4913 * Real.sqrt Real.pi) < 4 := by
  have hsqrt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsqrtpi : (1 : ℝ) < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_d2]
  rw [div_lt_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))]
  nlinarith

private lemma shepardBTCollocOp_bvpExample1_two_at_half_pos :
    0 < unitThreeNodeCovering.shepardBTCollocOp bvpExample1 4 2 (1 / 2) := by
  rw [MultinodeCovering.shepardBTCollocOp_def]
  change (1 : ℝ) * iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 2) (1 / 2) +
      (1 : ℝ) * unitThreeNodeCovering.caputoCardinalQuad 4 2 (3 / 2) 2 (1 / 2) +
      (1 : ℝ) * unitThreeNodeCovering.cardinalBasis 4 2 (1 / 2) > 0
  rw [iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_two_at_half,
    unitThreeNodeCovering_cardinalBasis_two_at_half,
    caputoCardinalQuad_unitThreeNode_two_at_half,
    caputoCardinalQuad_unitThreeNode_one_at_half]
  linarith [caputoCardinalQuad_unitThreeNode_one_at_half_lt_four]

private lemma unitThreeNode_bvp_entry_pos :
    0 < -(unitThreeNodeCovering.shepardBTCollocOp bvpExample1 4 1 (1 / 2)) := by
  rw [MultinodeCovering.shepardBTCollocOp_def]
  change 0 < -((1 : ℝ) * iteratedDeriv 2 (unitThreeNodeCovering.cardinalBasis 4 1) (1 / 2) +
      (1 : ℝ) * unitThreeNodeCovering.caputoCardinalQuad 4 2 (3 / 2) 1 (1 / 2) +
      (1 : ℝ) * unitThreeNodeCovering.cardinalBasis 4 1 (1 / 2))
  rw [iteratedDeriv_two_unitThreeNodeCovering_cardinalBasis_one_at_half,
    unitThreeNodeCovering_cardinalBasis_one_at_half,
    caputoCardinalQuad_unitThreeNode_one_at_half]
  linarith [caputoCardinalQuad_unitThreeNode_one_at_half_lt_four]

/-- Strict nonsingularity (`IsUnit`) of the `1 × 1` BVP collocation matrix for `bvpExample1` on
`unitThreeNodeCovering` at `μ = 4`. -/
theorem bvpExample1_unitThreeNode_isUnit :
    IsUnit (unitThreeNodeCovering.bvpCollocMatrix bvpExample1 4) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one,
    MultinodeCovering.bvpCollocMatrix_apply]
  have hnode : unitThreeNodeCovering.nodes ⟨(0 : Fin 1).1 + 1, by omega⟩ = 1 / 2 := by
    simp [unitThreeNodeCovering_nodes]
  have hi : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 3) = 1 := rfl
  rw [hnode, hi]
  exact isUnit_iff_ne_zero.mpr fun h0 ↦ unitThreeNode_bvp_entry_pos.ne' (by linarith)

/-- Concrete three-node exact affine reproduction witness for `bvpExample1` via
`bvp_poly_exactness`. -/
theorem bvpExample1_threeNode_exact :
    ∀ x ∈ Icc (0 : ℝ) 1,
      unitThreeNodeCovering.bvpCollocApprox bvpExample1 4 (by omega) x = 1 + x := by
  intro x hx
  have h := bvp_poly_exactness bvpExample1_unitThreeNode_admissible
    (φ := 1 + Polynomial.X) (by simp) bvpExample1_isSolution
    bvpExample1_unitThreeNode_isUnit x hx
  simpa using h

/-- **Errata witness for `eq_semplificata` / `eq:termine_noto_BVP`**: on `unitThreeNodeCovering`
(`n = 3, μ = 4`) and `bvpExample1` ($\gamma_2 = 2$), the literal printed right-hand side
`bvpCollocRHSLiteral` (subtracting $A_2 \gamma_2$, 0-based index `1`) differs strictly from the
repaired right-hand side `bvpCollocRHS` (subtracting $A_n \gamma_2 = A_3 \gamma_2$, 0-based index
`2`). -/
theorem bvpCollocRHSLiteral_ne_bvpCollocRHS :
    unitThreeNodeCovering.bvpCollocRHSLiteral bvpExample1 4 (by omega) ≠
      unitThreeNodeCovering.bvpCollocRHS bvpExample1 4 (by omega) := by
  intro heq
  have h0 := congrFun heq ⟨0, by omega⟩
  simp only [MultinodeCovering.bvpCollocRHSLiteral, MultinodeCovering.bvpCollocRHS] at h0
  have hnode : unitThreeNodeCovering.nodes ⟨(0 : ℕ) + 1, by omega⟩ = 1 / 2 := by
    simp [unitThreeNodeCovering_nodes]
  rw [hnode] at h0
  have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
  have h2 : (⟨3 - 1, by omega⟩ : Fin 3) = 2 := rfl
  rw [h1, h2] at h0
  have hA1_neg : unitThreeNodeCovering.shepardBTCollocOp bvpExample1 4 1 (1 / 2) < 0 := by
    linarith [unitThreeNode_bvp_entry_pos]
  have hA2_pos : 0 < unitThreeNodeCovering.shepardBTCollocOp bvpExample1 4 2 (1 / 2) :=
    shepardBTCollocOp_bvpExample1_two_at_half_pos
  have hγ : bvpExample1.γ₂ = 2 := rfl
  rw [hγ] at h0
  linarith

/-- **Errata counterexample to exactness under the literal BVP right-hand side**: on
`unitThreeNodeCovering` (`n = 3, s = 2, p = 2, d = 1, μ = 4`) and `bvpExample1` (which satisfies
`AdmissibleCollocation`, admits the unique polynomial solution $\phi(x) = 1 + x$ of degree $1 \le
d$, and has nonsingular collocation matrix `bvpExample1_unitThreeNode_isUnit`), the approximant
`bvpCollocApproxLiteral` built from the printed $A_2 \gamma_2$ right-hand side fails to reproduce
$\phi(x) = 1 + x$ at $x = 1/2 \in [0, 1]$. -/
theorem bvpExample1_threeNode_literal_approx_ne :
    (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 ∧
      unitThreeNodeCovering.bvpCollocApproxLiteral bvpExample1 4 (by omega) (1 / 2) ≠
        1 + (1 / 2 : ℝ) := by
  refine ⟨⟨by norm_num, by norm_num⟩, fun heq ↦ bvpCollocRHSLiteral_ne_bvpCollocRHS ?_⟩
  have htrue := bvpExample1_threeNode_exact (1 / 2) ⟨by norm_num, by norm_num⟩
  have hnode1 : (1 / 2 : ℝ) = unitThreeNodeCovering.nodes ⟨(0 : Fin 1).1 + 1, by omega⟩ := by
    simp [unitThreeNodeCovering_nodes]
  rw [ ← htrue] at heq
  rw [MultinodeCovering.bvpCollocApproxLiteral_def, MultinodeCovering.bvpCollocApprox_def, hnode1,
    unitThreeNodeCovering.multinodeShepardVec_node (by norm_num : (0 : ℝ) < 4),
    unitThreeNodeCovering.multinodeShepardVec_node (by norm_num : (0 : ℝ) < 4),
    MultinodeCovering.bvpExtendVec_interior, MultinodeCovering.bvpExtendVec_interior] at heq
  have hvec : (unitThreeNodeCovering.bvpCollocMatrix bvpExample1 4)⁻¹ *ᵥ
        unitThreeNodeCovering.bvpCollocRHSLiteral bvpExample1 4 (by omega) =
      (unitThreeNodeCovering.bvpCollocMatrix bvpExample1 4)⁻¹ *ᵥ
        unitThreeNodeCovering.bvpCollocRHS bvpExample1 4 (by omega) := by
    ext i
    have hi0 : i = 0 := Fin.ext (by have := i.2; omega)
    subst hi0
    exact heq
  have hdet : IsUnit (unitThreeNodeCovering.bvpCollocMatrix bvpExample1 4).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp bvpExample1_unitThreeNode_isUnit
  have hmul := congrArg (unitThreeNodeCovering.bvpCollocMatrix bvpExample1 4 *ᵥ ·) hvec
  simpa only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] using hmul

/-- **Errata witness for the literal BVP proof display (`g_2` vs `g_n`)**: on
`unitThreeNodeCovering` (`n = 3, μ = 4`) and `bvpExample1` ($\phi(x) = 1 + x, \gamma_1 = 1,
\gamma_2 = 2$), evaluating $\sum_{i=2}^{n-1} g_i(x)\phi(x_i) + g_1(x)\gamma_1 + g_2(x)\gamma_2$
at $x = 1 \in [0, 1]$ yields $0 \ne 2 = \phi(1)$. -/
theorem bvpExample1_threeNode_literal_display_ne :
    (∑ i : Fin 1,
        unitThreeNodeCovering.cardinalBasis 4 ⟨i.1 + 1, by omega⟩ 1 *
          (1 + Polynomial.X : ℝ[X]).eval (unitThreeNodeCovering.nodes ⟨i.1 + 1, by omega⟩)) +
      unitThreeNodeCovering.cardinalBasis 4 0 1 * bvpExample1.γ₁ +
      unitThreeNodeCovering.cardinalBasis 4 1 1 * bvpExample1.γ₂ = 0 ∧
    (1 + Polynomial.X : ℝ[X]).eval (1 : ℝ) = 2 := by
  have hn2 : (1 : ℝ) = unitThreeNodeCovering.nodes 2 := by simp [unitThreeNodeCovering_nodes]
  rw [Fin.sum_univ_one]
  have hi1 : (⟨(0 : Fin 1).1 + 1, by omega⟩ : Fin 3) = 1 := rfl
  rw [hi1, hn2,
    unitThreeNodeCovering.cardinalBasis_node (by norm_num : (0 : ℝ) < 4) 1 2,
    unitThreeNodeCovering.cardinalBasis_node (by norm_num : (0 : ℝ) < 4) 0 2]
  norm_num

/-- Full column rank (`rank = 2`) of the `3 × 2` IVP collocation matrix for `ivpUnitLinear` on
`unitThreeNodeCovering` at `μ = 4`, verified via the nonzero `2 × 2` minor formed by row `0`
(differential equation at $x_1 = 1/2$) and row `2` (initial derivative row $g'_i(0)$). -/
theorem ivpUnitLinear_unitThreeNode_fullRank :
    (unitThreeNodeCovering.ivpCollocMatrix ivpUnitLinear 4).rank = 2 := by
  let A := unitThreeNodeCovering.ivpCollocMatrix ivpUnitLinear 4
  have hle : A.rank ≤ 2 := A.rank_le_width
  let rowIdx : Fin 2 → Fin 3 := fun r ↦ if r = 0 then 0 else 2
  let sub : Matrix (Fin 2) (Fin 2) ℝ := A.submatrix rowIdx id
  have hsub_le : sub.rank ≤ A.rank := Matrix.rank_submatrix_le A rowIdx id
  have h01_pos : 0 < sub 0 1 := by
    have heq : sub 0 1 = unitThreeNodeCovering.shepardBTCollocOp bvpExample1 4 2 (1 / 2) := by
      have h0 : rowIdx 0 = 0 := rfl
      have hnode : unitThreeNodeCovering.nodes ⟨(0 : Fin 3).1 + 1, by omega⟩ = 1 / 2 := by
        simp [unitThreeNodeCovering_nodes]
      simp only [sub, Matrix.submatrix_apply, id_eq, h0, A]
      rw [MultinodeCovering.ivpCollocMatrix_apply_diff _ _ _ (by omega),
        MultinodeCovering.ivpBTCollocOp_def, MultinodeCovering.shepardBTCollocOp_def, hnode]
      rfl
    rw [heq]
    exact shepardBTCollocOp_bvpExample1_two_at_half_pos
  have h10 : sub 1 0 = 2 := by
    have h2 : (rowIdx 1) = ⟨3 - 1, by omega⟩ := rfl
    simp only [sub, Matrix.submatrix_apply, id_eq, h2, A]
    exact deriv_unitThreeNodeCovering_cardinalBasis_one_at_zero
  have h11 : sub 1 1 = 0 := by
    have h2 : (rowIdx 1) = ⟨3 - 1, by omega⟩ := rfl
    simp only [sub, Matrix.submatrix_apply, id_eq, h2, A]
    exact deriv_unitThreeNodeCovering_cardinalBasis_two_at_zero
  have hdet_ne : sub.det ≠ 0 := by
    rw [Matrix.det_fin_two, h10, h11, mul_zero, zero_sub, neg_ne_zero]
    exact (mul_pos h01_pos two_pos).ne'
  have hsub_rank : sub.rank = 2 := by
    simpa using Matrix.rank_of_det_ne_zero hdet_ne
  change A.rank = 2
  omega

/-- Concrete three-node exact affine reproduction witness for `ivpUnitLinear` via
`ivp_poly_exactness`. -/
theorem ivpUnitLinear_threeNode_exact :
    ∀ x ∈ Icc (0 : ℝ) 1,
      unitThreeNodeCovering.ivpCollocApprox ivpUnitLinear 4 (by omega) x = 1 + x := by
  intro x hx
  have h := ivp_poly_exactness ivpUnitLinear_unitThreeNode_admissible
    (φ := 1 + Polynomial.X) (by simp) ivpUnitLinear_isSolution
    ivpUnitLinear_unitThreeNode_fullRank x hx
  simpa using h

private lemma admissibleCollocation_unit_three_halves {P : BagleyTorvikBVP} {n s d : ℕ}
    {C : MultinodeCovering n s (d + 1)} {μ : ℝ} (hn3 : 3 ≤ n) (hT : P.T = 1) (hm : P.m = 2)
    (hα : P.α = 3 / 2) (h0 : C.nodes ⟨0, by omega⟩ = 0) (hl : C.nodes ⟨n - 1, by omega⟩ = 1)
    (hμ : 2 < μ) : P.AdmissibleCollocation C μ d where
  three_le_n := hn3
  T_pos := hT ▸ zero_lt_one
  nodes_zero := h0
  nodes_last := hT.symm ▸ hl
  m_eq := Or.inr hm
  alpha_gt := by rw [hm, hα]; norm_num
  alpha_lt := by rw [hm, hα]; norm_num
  two_lt_mu := hμ
  deg_le_stencil := le_rfl

/-- Concrete admissibility and exact affine collocation system satisfaction for `bvpExample1` on
any mixed Equispaced–Chebyshev covering `mixedECCovering n_e d` with `2 ≤ n_e`, `1 ≤ d`,
`3 ≤ d * (n_e - 1) + 1`, and `2 < μ`. -/
theorem bvpExample1_mixedEC_colloc (n_e d : ℕ) (hne : 2 ≤ n_e) (hd : 1 ≤ d)
    (hn3 : 3 ≤ d * (n_e - 1) + 1) {μ : ℝ} (hμ : 2 < μ) :
    let C := mixedECCovering n_e d hne hd
    bvpExample1.AdmissibleCollocation C μ d ∧
      C.bvpCollocMatrix bvpExample1 μ *ᵥ
          (fun i : Fin (d * (n_e - 1) + 1 - 2) ↦
            (1 + Polynomial.X : ℝ[X]).eval (C.nodes ⟨i.1 + 1, by omega⟩)) =
        C.bvpCollocRHS bvpExample1 μ (by omega) := by
  have hC := admissibleCollocation_unit_three_halves (P := bvpExample1)
    (C := mixedECCovering n_e d hne hd) hn3 rfl rfl rfl (mixedECCovering_nodes_zero n_e d hne hd)
    (mixedECCovering_nodes_last n_e d hne hd) hμ
  exact ⟨hC, bvp_poly_colloc_system_eq hC (φ := 1 + Polynomial.X) (by simp [hd])
    bvpExample1_isSolution⟩

/-- Concrete admissibility and exact degree-5 collocation system satisfaction for `bvpExample2` on
equispaced coverings `equispacedCovering n d q` with `5 ≤ d`, `q < d`, `d + 1 ≤ n`, and `2 < μ`
(e.g. `n = 8, d = 6, q = 2` or `n = 40, d = 7, q = 0` / `q = 1`). -/
theorem bvpExample2_equispaced_colloc (n d q : ℕ) (hd5 : 5 ≤ d) (hq : q < d)
    (hn : d + 1 ≤ n) {μ : ℝ} (hμ : 2 < μ) :
    let C := equispacedCovering n d q (by omega) hq hn
    bvpExample2.AdmissibleCollocation C μ d ∧
      C.bvpCollocMatrix bvpExample2 μ *ᵥ
          (fun i : Fin (n - 2) ↦
            bvpExample2Poly.eval (C.nodes ⟨i.1 + 1, by omega⟩)) =
        C.bvpCollocRHS bvpExample2 μ (by omega) := by
  have hC := admissibleCollocation_unit_three_halves (P := bvpExample2)
    (C := equispacedCovering n d q (by omega) hq hn) (by omega) rfl rfl rfl
    (by simp only [equispacedCovering_nodes]; exact equispacedNode_zero (by omega))
    (by simp only [equispacedCovering_nodes]; exact equispacedNode_last (by omega)) hμ
  have hdeg2 : bvpExample2Poly.natDegree ≤ d := by
    have hle : bvpExample2Poly.natDegree ≤ 5 := by
      rw [show bvpExample2Poly =
        Polynomial.C (27 / 125) * Polynomial.X - Polynomial.C (339 / 250) * Polynomial.X ^ 2 +
          Polynomial.C (76 / 25) * Polynomial.X ^ 3 - Polynomial.C (29 / 10) * Polynomial.X ^ 4 +
          Polynomial.X ^ 5 from rfl]
      compute_degree!
    omega
  exact ⟨hC, bvp_poly_colloc_system_eq hC hdeg2 bvpExample2_isSolution⟩

/-- Concrete admissibility and exact degree-5 collocation system satisfaction for `bvpExample5` on
standard Mixed Equispaced-Mock-Chebyshev coverings `standardMixedEMCCovering n_e d` with
`2 ≤ n_e`, `5 ≤ d`, and `2 < μ` (e.g. `n_e = 3, d = 6, μ = 4`). -/
theorem bvpExample5_standardMixedEMC_colloc (n_e d : ℕ) (hne : 2 ≤ n_e) (hd5 : 5 ≤ d)
    {μ : ℝ} (hμ : 2 < μ) :
    let C := standardMixedEMCCovering n_e d hne (by omega)
    bvpExample5.AdmissibleCollocation C μ d ∧
      C.bvpCollocMatrix bvpExample5 μ *ᵥ
          (fun i : Fin (d * (n_e - 1) + 1 - 2) ↦
            bvpExample5Poly.eval (C.nodes ⟨i.1 + 1, by
              have := Nat.mul_le_mul_left d (show 1 ≤ n_e - 1 by omega); omega⟩)) =
        C.bvpCollocRHS bvpExample5 μ (by
          have := Nat.mul_le_mul_left d (show 1 ≤ n_e - 1 by omega); omega) := by
  have hn3 : 3 ≤ d * (n_e - 1) + 1 := by
    have := Nat.mul_le_mul_left d (show 1 ≤ n_e - 1 by omega)
    omega
  have hC := admissibleCollocation_unit_three_halves (P := bvpExample5)
    (C := standardMixedEMCCovering n_e d hne (by omega)) hn3 rfl rfl rfl
    (standardMixedEMCCovering_nodes_zero n_e d hne (by omega))
    (standardMixedEMCCovering_nodes_last n_e d hne (by omega)) hμ
  have hdeg5 : bvpExample5Poly.natDegree ≤ d := by
    have hle : bvpExample5Poly.natDegree ≤ 5 := by
      rw [show bvpExample5Poly =
        (Polynomial.X ^ 3 - Polynomial.C (37 / 20) * Polynomial.X + Polynomial.C (33 / 40)) *
          Polynomial.X ^ 2 from rfl]
      compute_degree!
    omega
  exact ⟨hC, bvp_poly_colloc_system_eq hC hdeg5 bvpExample5_isSolution⟩

end Papers.arxiv_2508_08067
