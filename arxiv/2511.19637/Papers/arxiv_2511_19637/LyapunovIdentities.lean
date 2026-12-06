module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Nilsson, Anton Åkerman, Pontus Giselsson,
   "Extending Douglas-Rachford Splitting for Convex Optimization", arXiv:2511.19637 (v2),
   https://arxiv.org/abs/2511.19637. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_19637.Foundations
public import PaperLib.Optimization.MonotoneOperator.Perturbation

import Mathlib.Tactic.Abel

/-!
# Lyapunov Functionals, Matrix Identities, and One-Step Equality

Formalization under standard Lean axioms of the auxiliary subgradient sequences, Lyapunov and
residual functionals, Appendix A $5 \times 5$ matrix identities, monotonicity-pairing
nonnegativity, and Proposition 4.1 (one-step Lyapunov equality on $S^{(1)}$ and $S^{(2)}$) from
Section 4 and Appendix A of Max Nilsson, Anton Åkerman, and Pontus Giselsson,
"Extending Douglas-Rachford Splitting for Convex Optimization" (`arXiv:2511.19637v2`).

## Main declarations

- **Auxiliary subgradient sequences**: `edrUStar`, `edrU1Seq`, `edrU2Seq`,
  `edrUStar_mem_subdifferential`, `neg_edrUStar_mem_of_mem_extendedDRFix`,
  `edrU1Seq_mem_subdifferential`, `edrU2Seq_mem`, `edrU1Seq_add_edrU2Seq`.
- **Lyapunov, residual, and monotonicity functionals**: `lyapunovQ1`, `lyapunovV1`, `lyapunovR1`,
  `lyapunovQ2`, `lyapunovV2`, `lyapunovR2`, `lyapunovI`, `lyapunovMatrixQV1`,
  `lyapunovMatrixQV2`, `appendixQV1`, `appendixQV2`, `appendixQR1`, `appendixQR2`, `appendixM`,
  `appendixQ1`, `appendixQ2`, `appendixQI`.
- **Lyapunov identities and Proposition 4.1**: `lyapunovV1_eq_lyapunovV2`,
  `lyapunovR1_eq_lyapunovR2`, `lyapunovQ1_eq_kroneckerQuadForm`,
  `lyapunovQ2_eq_kroneckerQuadForm`, `appendix_matrix_lyapunov_identity_one`,
  `appendix_matrix_lyapunov_identity_two`, `lyapunovI_nonneg`, `lyapunov_equality_S1`,
  `lyapunov_equality_S2`.

## Source correspondence

Anchored to `sections/`:
- `4_Lyapunov_Analysis.tex`:
  - Definition 4.1 and Remark 4.1: `edrUStar`, `edrU1Seq`, `edrU2Seq` and membership lemmas.
  - Definition 4.2 and Remarks 4.1–4.4: `lyapunovQ1`, `lyapunovV1`, `lyapunovR1`,
    `lyapunovQ2`, `lyapunovV2`, `lyapunovR2`, `lyapunovMatrixQV1`, `lyapunovMatrixQV2`,
    `lyapunovV1_eq_lyapunovV2`, `lyapunovR1_eq_lyapunovR2`, `lyapunovQ1_eq_kroneckerQuadForm`,
    `lyapunovQ2_eq_kroneckerQuadForm`.
  - Definition 4.3 and Lemma 4.2: `lyapunovI`, `lyapunovI_nonneg`.
  - Proposition 4.1: `lyapunov_equality_S1`, `lyapunov_equality_S2`.
- `appendix.tex`:
  - Appendix A 5×5 matrices and `(LE)`: `appendixQV1`, `appendixQV2`, `appendixQR1`, `appendixQR2`,
    `appendixM`, `appendixQ1`, `appendixQ2`, `appendixQI`,
    `appendix_matrix_lyapunov_identity_one`, `appendix_matrix_lyapunov_identity_two`.

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_19637

/-! ### Auxiliary Subgradient Sequences -/

section AuxiliarySubgradients

variable {H : Type*}

/-- Auxiliary fixed-point subgradient $u^\star := \alpha^{-1}(z^\star - x^\star)$. -/
@[expose] noncomputable def edrUStar [Sub H] [SMul ℝ H] (α : ℝ) (xStar zStar : H) : H :=
  α⁻¹ • (zStar - xStar)

/-- Definitional unfolding of `edrUStar`. -/
theorem edrUStar_def [Sub H] [SMul ℝ H] (α : ℝ) (xStar zStar : H) :
    edrUStar α xStar zStar = α⁻¹ • (zStar - xStar) := rfl

/-- First auxiliary operator-inclusion sequence $u_1^k := \alpha^{-1}(z^k - x_1^k)$. -/
@[expose] noncomputable def edrU1Seq [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : H :=
  α⁻¹ • (edrZSeq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)

/-- Definitional unfolding of `edrU1Seq`. -/
theorem edrU1Seq_def [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrU1Seq A B z₀ α β θ k = α⁻¹ • (edrZSeq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) := rfl

/-- Second auxiliary operator-inclusion sequence
$u_2^k := \beta^{-1}\bigl((1 + \beta/\alpha)x_1^k - (\beta/\alpha)z^k - x_2^k\bigr)$. -/
@[expose] noncomputable def edrU2Seq [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) : H :=
  β⁻¹ • ((1 + β / α) • edrX1Seq A B z₀ α β θ k - (β / α) • edrZSeq A B z₀ α β θ k -
    edrX2Seq A B z₀ α β θ k)

/-- Definitional unfolding of `edrU2Seq`. -/
theorem edrU2Seq_def [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    edrU2Seq A B z₀ α β θ k =
      β⁻¹ • ((1 + β / α) • edrX1Seq A B z₀ α β θ k - (β / α) • edrZSeq A B z₀ α β θ k -
        edrX2Seq A B z₀ α β θ k) := rfl

/-- Algebraic sum identity $u_1^k + u_2^k = \beta^{-1}(x_1^k - x_2^k)$ for $\beta \ne 0$. -/
theorem edrU1Seq_add_edrU2Seq [AddCommGroup H] [Module ℝ H]
    (A B : H → Set H) (z₀ : H) (α : ℝ) {β : ℝ} (hβ : β ≠ 0) (θ : ℝ) (k : ℕ) :
    edrU1Seq A B z₀ α β θ k + edrU2Seq A B z₀ α β θ k =
      β⁻¹ • (edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k) := by
  rw [edrU1Seq_def, edrU2Seq_def]
  set x₁ := edrX1Seq A B z₀ α β θ k
  set x₂ := edrX2Seq A B z₀ α β θ k
  set z := edrZSeq A B z₀ α β θ k
  have h1 : α⁻¹ • (z - x₁) = β⁻¹ • ((β / α) • (z - x₁)) := by
    rw [smul_smul, div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
  rw [h1, ← smul_add]
  congr 1
  module

section HilbertMembership

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For maximally monotone operators $A, B$ and $\alpha, \beta > 0$, any fixed point
$(x^\star, x^\star, z^\star) \in \mathrm{Fix}(A, B, \alpha, \beta)$ satisfies
$u^\star \in A(x^\star)$ and $-u^\star \in B(x^\star)$. -/
theorem edrUStar_mem_of_mem_extendedDRFix {A B : H → Set H}
    (hA : MonotoneOperator.IsMaximalMonotone A) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix A B α β) :
    edrUStar α xStar zStar ∈ A xStar ∧ -edrUStar α xStar zStar ∈ B xStar := by
  obtain ⟨hu, hv⟩ := (mem_extendedDRFix_iff_mem_sub hA hB hα hβ).mp hfix
  refine ⟨hu, ?_⟩
  have hneg : -edrUStar α xStar zStar = α⁻¹ • (xStar - zStar) := by
    rw [edrUStar_def, ← smul_neg, neg_sub]
  rwa [hneg]

/-- For closed proper convex $f$, maximally monotone $B$, $\alpha, \beta > 0$, and
$(x^\star, x^\star, z^\star) \in \mathrm{Fix}(\partial f, B, \alpha, \beta)$, we have
$u^\star \in \partial f(x^\star)$. -/
theorem edrUStar_mem_subdifferential {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    edrUStar α xStar zStar ∈ TauCeti.subdifferential (innerₗ H) f xStar :=
  (edrUStar_mem_of_mem_extendedDRFix
    (isMaximalMonotone_subdifferential_of_inGamma0 hf) hB hα hβ hfix).1

/-- For closed proper convex $f$, maximally monotone $B$, $\alpha, \beta > 0$, and
$(x^\star, x^\star, z^\star) \in \mathrm{Fix}(\partial f, B, \alpha, \beta)$, we have
$-u^\star \in B(x^\star)$. -/
theorem neg_edrUStar_mem_of_mem_extendedDRFix {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β) :
    -edrUStar α xStar zStar ∈ B xStar :=
  (edrUStar_mem_of_mem_extendedDRFix
    (isMaximalMonotone_subdifferential_of_inGamma0 hf) hB hα hβ hfix).2

/-- For maximally monotone $A$ and $\alpha > 0$, $u_1^k \in A(x_1^k)$ for every $k \in \mathbb{N}$.
-/
theorem edrU1Seq_mem {A : H → Set H} (hA : MonotoneOperator.IsMaximalMonotone A)
    (B : H → Set H) (z₀ : H) {α : ℝ} (hα : 0 < α) (β θ : ℝ) (k : ℕ) :
    edrU1Seq A B z₀ α β θ k ∈ A (edrX1Seq A B z₀ α β θ k) := by
  rw [edrU1Seq_def, edrX1Seq_apply]
  exact hA.sub_resolvent_mem hα (edrZSeq A B z₀ α β θ k)

/-- For closed proper convex $f$ and $\alpha > 0$, $u_1^k \in \partial f(x_1^k)$ for every
$k \in \mathbb{N}$. -/
theorem edrU1Seq_mem_subdifferential {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f)
    (B : H → Set H) (z₀ : H) {α : ℝ} (hα : 0 < α) (β θ : ℝ) (k : ℕ) :
    edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k ∈
      TauCeti.subdifferential (innerₗ H) f
        (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k) :=
  edrU1Seq_mem (isMaximalMonotone_subdifferential_of_inGamma0 hf) B z₀ hα β θ k

/-- For maximally monotone $B$ and $\beta > 0$, $u_2^k \in B(x_2^k)$ for every $k \in \mathbb{N}$.
-/
theorem edrU2Seq_mem (A : H → Set H) {B : H → Set H}
    (hB : MonotoneOperator.IsMaximalMonotone B) (z₀ : H) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (θ : ℝ) (k : ℕ) :
    edrU2Seq A B z₀ α β θ k ∈ B (edrX2Seq A B z₀ α β θ k) := by
  rw [edrU2Seq_def, edrX2Seq_apply]
  exact hB.sub_resolvent_mem hβ _

end HilbertMembership

end AuxiliarySubgradients

/-! ### Lyapunov, Residual, and Monotonicity Functions and Appendix A Matrices -/

section LyapunovDefinitions

section Functions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Quadratic part $Q_k^{(1)}$ of the first Lyapunov representation. -/
@[expose] noncomputable def lyapunovQ1 (A B : H → Set H) (z₀ xStar zStar : H) (α β θ : ℝ)
    (k : ℕ) : ℝ :=
  let τ := α / β
  let x₁ := edrX1Seq A B z₀ α β θ k
  let x₂ := edrX2Seq A B z₀ α β θ k
  let z := edrZSeq A B z₀ α β θ k
  ‖z - zStar + (θ / 2) • (x₂ - x₁) + (τ - 1) • (x₁ - xStar)‖ ^ 2 +
    (θ * (4 * τ - θ) / 4) * ‖x₂ - x₁‖ ^ 2 + τ * (1 - τ) * ‖x₁ - xStar‖ ^ 2

/-- Definitional unfolding of `lyapunovQ1`. -/
theorem lyapunovQ1_def (A B : H → Set H) (z₀ xStar zStar : H) (α β θ : ℝ) (k : ℕ) :
    lyapunovQ1 A B z₀ xStar zStar α β θ k =
      ‖edrZSeq A B z₀ α β θ k - zStar +
          (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
          (α / β - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ^ 2 +
        (θ * (4 * (α / β) - θ) / 4) *
          ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k‖ ^ 2 +
        (α / β) * (1 - α / β) * ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 := rfl

/-- First Lyapunov function $V_k^{(1)} := Q_k^{(1)} + 2\alpha(1 - \tau) D_f(x_1^k, x^\star,
u^\star)$. -/
@[expose] noncomputable def lyapunovV1 (f : H → EReal) (B : H → Set H) (z₀ xStar zStar : H)
    (α β θ : ℝ) (k : ℕ) : ℝ :=
  let A := TauCeti.subdifferential (innerₗ H) f
  lyapunovQ1 A B z₀ xStar zStar α β θ k +
    2 * α * (1 - α / β) * subgradientBregman f (edrX1Seq A B z₀ α β θ k) xStar
      (edrUStar α xStar zStar)

/-- Definitional unfolding of `lyapunovV1`. -/
theorem lyapunovV1_def (f : H → EReal) (B : H → Set H) (z₀ xStar zStar : H)
    (α β θ : ℝ) (k : ℕ) :
    lyapunovV1 f B z₀ xStar zStar α β θ k =
      lyapunovQ1 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k +
        2 * α * (1 - α / β) * subgradientBregman f
          (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k) xStar
          (edrUStar α xStar zStar) := rfl

/-- First residual function $R_k^{(1)}$. -/
@[expose] noncomputable def lyapunovR1 (f : H → EReal) (B : H → Set H) (z₀ : H) (α β θ : ℝ)
    (k : ℕ) : ℝ :=
  let A := TauCeti.subdifferential (innerₗ H) f
  let τ := α / β
  let x₁ := edrX1Seq A B z₀ α β θ k
  let x₁' := edrX1Seq A B z₀ α β θ (k + 1)
  let x₂ := edrX2Seq A B z₀ α β θ k
  let u₁' := edrU1Seq A B z₀ α β θ (k + 1)
  θ * (2 * τ - θ) * ‖x₁ - x₂‖ ^ 2 + (1 - τ) * ‖x₁' - x₁‖ ^ 2 +
    2 * α * (1 - τ) * subgradientBregman f x₁ x₁' u₁'

/-- Definitional unfolding of `lyapunovR1`. -/
theorem lyapunovR1_def (f : H → EReal) (B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    lyapunovR1 f B z₀ α β θ k =
      θ * (2 * (α / β) - θ) *
          ‖edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k -
            edrX2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k‖ ^ 2 +
        (1 - α / β) *
          ‖edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (k + 1) -
            edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k‖ ^ 2 +
        2 * α * (1 - α / β) * subgradientBregman f
          (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)
          (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (k + 1))
          (edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (k + 1)) := rfl

/-- Quadratic part $Q_k^{(2)}$ of the second Lyapunov representation. -/
@[expose] noncomputable def lyapunovQ2 (A B : H → Set H) (z₀ xStar zStar : H) (α β θ : ℝ)
    (k : ℕ) : ℝ :=
  let τ := α / β
  let x₁ := edrX1Seq A B z₀ α β θ k
  let x₂ := edrX2Seq A B z₀ α β θ k
  let z := edrZSeq A B z₀ α β θ k
  ‖z - zStar + (θ / 2) • (x₂ - x₁)‖ ^ 2 +
    (θ * (4 * τ - θ) / 4) * ‖x₂ - x₁ + (2 * (τ - 1) / (4 * τ - θ)) • (x₁ - xStar)‖ ^ 2 +
    (τ * (τ - 1) * (4 - θ) / (4 * τ - θ)) * ‖x₁ - xStar‖ ^ 2

/-- Definitional unfolding of `lyapunovQ2`. -/
theorem lyapunovQ2_def (A B : H → Set H) (z₀ xStar zStar : H) (α β θ : ℝ) (k : ℕ) :
    lyapunovQ2 A B z₀ xStar zStar α β θ k =
      ‖edrZSeq A B z₀ α β θ k - zStar +
          (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)‖ ^ 2 +
        (θ * (4 * (α / β) - θ) / 4) *
          ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k +
            (2 * (α / β - 1) / (4 * (α / β) - θ)) • (edrX1Seq A B z₀ α β θ k - xStar)‖ ^ 2 +
        ((α / β) * (α / β - 1) * (4 - θ) / (4 * (α / β) - θ)) *
          ‖edrX1Seq A B z₀ α β θ k - xStar‖ ^ 2 := rfl

/-- Second Lyapunov function $V_k^{(2)} := Q_k^{(2)} + 2\alpha(\tau - 1) D_f(x^\star, x_1^k,
u_1^k)$. -/
@[expose] noncomputable def lyapunovV2 (f : H → EReal) (B : H → Set H) (z₀ xStar zStar : H)
    (α β θ : ℝ) (k : ℕ) : ℝ :=
  let A := TauCeti.subdifferential (innerₗ H) f
  lyapunovQ2 A B z₀ xStar zStar α β θ k +
    2 * α * (α / β - 1) * subgradientBregman f xStar (edrX1Seq A B z₀ α β θ k)
      (edrU1Seq A B z₀ α β θ k)

/-- Definitional unfolding of `lyapunovV2`. -/
theorem lyapunovV2_def (f : H → EReal) (B : H → Set H) (z₀ xStar zStar : H)
    (α β θ : ℝ) (k : ℕ) :
    lyapunovV2 f B z₀ xStar zStar α β θ k =
      lyapunovQ2 (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k +
        2 * α * (α / β - 1) * subgradientBregman f xStar
          (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)
          (edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k) := rfl

/-- Second residual function $R_k^{(2)}$. -/
@[expose] noncomputable def lyapunovR2 (f : H → EReal) (B : H → Set H) (z₀ : H) (α β θ : ℝ)
    (k : ℕ) : ℝ :=
  let A := TauCeti.subdifferential (innerₗ H) f
  let τ := α / β
  let x₁ := edrX1Seq A B z₀ α β θ k
  let x₁' := edrX1Seq A B z₀ α β θ (k + 1)
  let x₂ := edrX2Seq A B z₀ α β θ k
  let u₁ := edrU1Seq A B z₀ α β θ k
  (τ - 1) * ‖x₁' - x₁ + θ • (x₁ - x₂)‖ ^ 2 + τ * θ * (2 - θ) * ‖x₁ - x₂‖ ^ 2 +
    2 * α * (τ - 1) * subgradientBregman f x₁' x₁ u₁

/-- Definitional unfolding of `lyapunovR2`. -/
theorem lyapunovR2_def (f : H → EReal) (B : H → Set H) (z₀ : H) (α β θ : ℝ) (k : ℕ) :
    lyapunovR2 f B z₀ α β θ k =
      (α / β - 1) *
          ‖edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (k + 1) -
            edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k +
            θ • (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k -
              edrX2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)‖ ^ 2 +
        (α / β) * θ * (2 - θ) *
          ‖edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k -
            edrX2Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k‖ ^ 2 +
        2 * α * (α / β - 1) * subgradientBregman f
          (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ (k + 1))
          (edrX1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k)
          (edrU1Seq (TauCeti.subdifferential (innerₗ H) f) B z₀ α β θ k) := rfl

/-- Monotonicity-pairing quantity $I_k$ appearing in the Lyapunov equality. -/
@[expose]
noncomputable def lyapunovI (A B : H → Set H) (z₀ xStar zStar : H) (α β θ : ℝ) (k : ℕ) : ℝ :=
  ⟪edrU1Seq A B z₀ α β θ k - edrUStar α xStar zStar, edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ +
    ⟪edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar, edrX2Seq A B z₀ α β θ k - xStar⟫_ℝ +
    ⟪edrU1Seq A B z₀ α β θ (k + 1) - edrUStar α xStar zStar,
      edrX1Seq A B z₀ α β θ (k + 1) - xStar⟫_ℝ +
    ⟪edrU2Seq A B z₀ α β θ (k + 1) + edrUStar α xStar zStar,
      edrX2Seq A B z₀ α β θ (k + 1) - xStar⟫_ℝ

/-- Definitional unfolding of `lyapunovI`. -/
theorem lyapunovI_def (A B : H → Set H) (z₀ xStar zStar : H) (α β θ : ℝ) (k : ℕ) :
    lyapunovI A B z₀ xStar zStar α β θ k =
      ⟪edrU1Seq A B z₀ α β θ k - edrUStar α xStar zStar, edrX1Seq A B z₀ α β θ k - xStar⟫_ℝ +
        ⟪edrU2Seq A B z₀ α β θ k + edrUStar α xStar zStar, edrX2Seq A B z₀ α β θ k - xStar⟫_ℝ +
        ⟪edrU1Seq A B z₀ α β θ (k + 1) - edrUStar α xStar zStar,
          edrX1Seq A B z₀ α β θ (k + 1) - xStar⟫_ℝ +
        ⟪edrU2Seq A B z₀ α β θ (k + 1) + edrUStar α xStar zStar,
          edrX2Seq A B z₀ α β θ (k + 1) - xStar⟫_ℝ := rfl

end Functions

section Matrices

/-- Symmetric $3 \times 3$ quadratic-form matrix representing $Q_k^{(1)}$ in
$(x_1^k - x^\star, x_2^k - x^\star, z^k - z^\star)$. -/
@[expose] noncomputable def lyapunovMatrixQV1 (τ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![θ - τ + 1, -(θ * (1 + τ) / 2), τ - 1 - θ / 2],
    ![-(θ * (1 + τ) / 2), θ * τ, θ / 2],
    ![τ - 1 - θ / 2, θ / 2, 1]
  ]

/-- Definitional unfolding of `lyapunovMatrixQV1`. -/
theorem lyapunovMatrixQV1_def (τ θ : ℝ) :
    lyapunovMatrixQV1 τ θ =
      Matrix.of ![
        ![θ - τ + 1, -(θ * (1 + τ) / 2), τ - 1 - θ / 2],
        ![-(θ * (1 + τ) / 2), θ * τ, θ / 2],
        ![τ - 1 - θ / 2, θ / 2, 1]
      ] := rfl

/-- Symmetric $3 \times 3$ quadratic-form matrix representing $Q_k^{(2)}$ in
$(x_1^k - x^\star, x_2^k - x^\star, z^k - z^\star)$. -/
@[expose] noncomputable def lyapunovMatrixQV2 (τ θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![θ + τ - 1, -(θ * (1 + τ) / 2), -(θ / 2)],
    ![-(θ * (1 + τ) / 2), θ * τ, θ / 2],
    ![-(θ / 2), θ / 2, 1]
  ]

/-- Definitional unfolding of `lyapunovMatrixQV2`. -/
theorem lyapunovMatrixQV2_def (τ θ : ℝ) :
    lyapunovMatrixQV2 τ θ =
      Matrix.of ![
        ![θ + τ - 1, -(θ * (1 + τ) / 2), -(θ / 2)],
        ![-(θ * (1 + τ) / 2), θ * τ, θ / 2],
        ![-(θ / 2), θ / 2, 1]
      ] := rfl

/-- Symmetry of `lyapunovMatrixQV1`. -/
theorem lyapunovMatrixQV1_transpose (τ θ : ℝ) :
    (lyapunovMatrixQV1 τ θ)ᵀ = lyapunovMatrixQV1 τ θ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Symmetry of `lyapunovMatrixQV2`. -/
theorem lyapunovMatrixQV2_transpose (τ θ : ℝ) :
    (lyapunovMatrixQV2 τ θ)ᵀ = lyapunovMatrixQV2 τ θ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Lifted $5 \times 5$ matrix $Q_V^{(1)}$ in the state vector
$(x_1^k - x^\star, x_2^k - x^\star, x_1^{k+1} - x^\star, x_2^{k+1} - x^\star, z^k - z^\star)$. -/
@[expose] noncomputable def appendixQV1 (τ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![θ - τ + 1, -(θ * (1 + τ) / 2), 0, 0, τ - 1 - θ / 2],
    ![-(θ * (1 + τ) / 2), θ * τ, 0, 0, θ / 2],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![τ - 1 - θ / 2, θ / 2, 0, 0, 1]
  ]

/-- Lifted $5 \times 5$ matrix $Q_V^{(2)}$. -/
@[expose] noncomputable def appendixQV2 (τ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![θ + τ - 1, -(θ * (1 + τ) / 2), 0, 0, -(θ / 2)],
    ![-(θ * (1 + τ) / 2), θ * τ, 0, 0, θ / 2],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![-(θ / 2), θ / 2, 0, 0, 1]
  ]

/-- Lifted $5 \times 5$ matrix $Q_R^{(1)}$ representing the quadratic part of $R_k^{(1)}$. -/
@[expose] noncomputable def appendixQR1 (τ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![θ * (2 * τ - θ) - τ + 1, -(θ * (2 * τ - θ)), -(1 - τ), 0, 0],
    ![-(θ * (2 * τ - θ)), θ * (2 * τ - θ), 0, 0, 0],
    ![-(1 - τ), 0, 1 - τ, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]
  ]

/-- Lifted $5 \times 5$ matrix $Q_R^{(2)}$ representing the quadratic part of $R_k^{(2)}$. -/
@[expose] noncomputable def appendixQR2 (τ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![θ * (2 - θ) + τ - 1, θ * (θ - 1 - τ), (θ - 1) * (τ - 1), 0, 0],
    ![θ * (θ - 1 - τ), θ * (2 * τ - θ), -(θ * (τ - 1)), 0, 0],
    ![(θ - 1) * (τ - 1), -(θ * (τ - 1)), τ - 1, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]
  ]

/-- One-step shift matrix $M$ mapping $(x_1^k, x_2^k, x_1^{k+1}, x_2^{k+1}, z^k)$ to
$(x_1^{k+1}, x_2^{k+1}, 0, 0, z^{k+1})$ (relative to fixed points). -/
@[expose] noncomputable def appendixM (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0],
    ![-θ, θ, 0, 0, 1]
  ]

/-- Lifted $5 \times 5$ matrix $Q^{(1)}$ for the Bregman three-point difference in $V_k^{(1)}$. -/
@[expose] noncomputable def appendixQ1 (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![-θ, θ / 2, (θ - 1) / 2, 0, 1 / 2],
    ![θ / 2, 0, -(θ / 2), 0, 0],
    ![(θ - 1) / 2, -(θ / 2), 1, 0, -(1 / 2)],
    ![0, 0, 0, 0, 0],
    ![1 / 2, 0, -(1 / 2), 0, 0]
  ]

/-- Lifted $5 \times 5$ matrix $Q^{(2)}$ for the Bregman three-point difference in $V_k^{(2)}$. -/
@[expose] noncomputable def appendixQ2 (θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![0, 0, (1 - θ) / 2, 0, 0],
    ![0, 0, θ / 2, 0, 0],
    ![(1 - θ) / 2, θ / 2, -1, 0, 0],
    ![0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0]
  ]

/-- Lifted $5 \times 5$ matrix $Q_I$ representing $\alpha I_k$. -/
@[expose] noncomputable def appendixQI (τ θ : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![
    ![-1, (1 + τ) / 2, -(θ / 2), θ / 2, 1 / 2],
    ![(1 + τ) / 2, -τ, θ / 2, -(θ / 2), -(1 / 2)],
    ![-(θ / 2), θ / 2, -1, (1 + τ) / 2, 1 / 2],
    ![θ / 2, -(θ / 2), (1 + τ) / 2, -τ, -(1 / 2)],
    ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2), 0]
  ]

/-- Matrix identity for the first Lyapunov representation. -/
theorem appendix_matrix_lyapunov_identity_one (τ θ : ℝ) :
    appendixQV1 τ θ - (appendixM θ)ᵀ * appendixQV1 τ θ * appendixM θ - appendixQR1 τ θ +
      (2 * (1 - τ)) • appendixQ1 θ = θ • appendixQI τ θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appendixQV1, appendixQR1, appendixM, appendixQ1, appendixQI,
      Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

/-- Matrix identity for the second Lyapunov representation. -/
theorem appendix_matrix_lyapunov_identity_two (τ θ : ℝ) :
    appendixQV2 τ θ - (appendixM θ)ᵀ * appendixQV2 τ θ * appendixM θ - appendixQR2 τ θ +
      (2 * (1 - τ)) • appendixQ2 θ = θ • appendixQI τ θ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [appendixQV2, appendixQR2, appendixM, appendixQ2, appendixQI,
      Matrix.mul_apply, Fin.sum_univ_five] <;>
    ring

end Matrices

end LyapunovDefinitions

/-! ### Quadratic-Form, Representation-Equivalence, and Lyapunov-Equality Lemmas -/

section LyapunovIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma inner_expand_fin3 {M : Matrix (Fin 3) (Fin 3) ℝ} (v : Fin 3 → H) :
    MonotoneOperator.kroneckerQuadForm M v =
      M 0 0 * ‖v 0‖ ^ 2 + M 1 1 * ‖v 1‖ ^ 2 + M 2 2 * ‖v 2‖ ^ 2 +
        (M 0 1 + M 1 0) * ⟪v 0, v 1⟫_ℝ + (M 0 2 + M 2 0) * ⟪v 0, v 2⟫_ℝ +
        (M 1 2 + M 2 1) * ⟪v 1, v 2⟫_ℝ := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.isValue, real_inner_self_eq_norm_sq,
    real_inner_comm (v 1) (v 0), real_inner_comm (v 2) (v 0), real_inner_comm (v 2) (v 1)]
  ring

private lemma inner_expand_fin5 {M : Matrix (Fin 5) (Fin 5) ℝ} (hM : Mᵀ = M) (v : Fin 5 → H) :
    MonotoneOperator.kroneckerQuadForm M v =
      M 0 0 * ‖v 0‖ ^ 2 + M 1 1 * ‖v 1‖ ^ 2 + M 2 2 * ‖v 2‖ ^ 2 +
        M 3 3 * ‖v 3‖ ^ 2 + M 4 4 * ‖v 4‖ ^ 2 +
        2 * (M 0 1 * ⟪v 0, v 1⟫_ℝ + M 0 2 * ⟪v 0, v 2⟫_ℝ + M 0 3 * ⟪v 0, v 3⟫_ℝ +
          M 0 4 * ⟪v 0, v 4⟫_ℝ + M 1 2 * ⟪v 1, v 2⟫_ℝ + M 1 3 * ⟪v 1, v 3⟫_ℝ +
          M 1 4 * ⟪v 1, v 4⟫_ℝ + M 2 3 * ⟪v 2, v 3⟫_ℝ + M 2 4 * ⟪v 2, v 4⟫_ℝ +
          M 3 4 * ⟪v 3, v 4⟫_ℝ) := by
  have hs : ∀ i j : Fin 5, M j i = M i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hM i) j
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, Fin.sum_univ_five]
  simp only [Fin.sum_univ_five, Fin.isValue, real_inner_self_eq_norm_sq,
    hs 0 1, hs 0 2, hs 0 3, hs 0 4, hs 1 2, hs 1 3, hs 1 4, hs 2 3, hs 2 4, hs 3 4,
    real_inner_comm (v 1) (v 0), real_inner_comm (v 2) (v 0), real_inner_comm (v 3) (v 0),
    real_inner_comm (v 4) (v 0), real_inner_comm (v 2) (v 1), real_inner_comm (v 3) (v 1),
    real_inner_comm (v 4) (v 1), real_inner_comm (v 3) (v 2), real_inner_comm (v 4) (v 2),
    real_inner_comm (v 4) (v 3)]
  ring

private lemma quad_vec_three_norm_sq (a b c : ℝ) (x y z : H) :
    ‖a • x + b • y + c • z‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 +
        2 * a * b * ⟪x, y⟫_ℝ + 2 * a * c * ⟪x, z⟫_ℝ + 2 * b * c * ⟪y, z⟫_ℝ := by
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, norm_smul, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, mul_pow,
    sq_abs, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right]
  ring

private lemma quad_vec_two_norm_sq (a b : ℝ) (x y : H) :
    ‖a • x + b • y‖ ^ 2 =
      a ^ 2 * ‖x‖ ^ 2 + b ^ 2 * ‖y‖ ^ 2 + 2 * a * b * ⟪x, y⟫_ℝ := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Quadratic-form representation of $Q_k^{(1)}$ in $(x_1^k - x^\star, x_2^k - x^\star,
z^k - z^\star)$. -/
theorem lyapunovQ1_eq_kroneckerQuadForm (A B : H → Set H) (z₀ xStar zStar : H)
    (α β θ : ℝ) (k : ℕ) :
    lyapunovQ1 A B z₀ xStar zStar α β θ k =
      MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV1 (α / β) θ)
        ![edrX1Seq A B z₀ α β θ k - xStar, edrX2Seq A B z₀ α β θ k - xStar,
          edrZSeq A B z₀ α β θ k - zStar] := by
  set τ := α / β; set d₁ := edrX1Seq A B z₀ α β θ k - xStar
  set d₂ := edrX2Seq A B z₀ α β θ k - xStar; set dz := edrZSeq A B z₀ α β θ k - zStar
  have hx21 : edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k = d₂ - d₁ := by
    dsimp only [d₁, d₂]; abel
  have hlin : dz + (θ / 2) • (d₂ - d₁) + (τ - 1) • d₁ =
      (τ - 1 - θ / 2) • d₁ + (θ / 2) • d₂ + (1 : ℝ) • dz := by module
  have h2 : ‖d₂ - d₁‖ ^ 2 = ‖d₁‖ ^ 2 - 2 * ⟪d₁, d₂⟫_ℝ + ‖d₂‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm d₂ d₁]; ring
  rw [lyapunovQ1_def]
  change ‖dz + (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
      (τ - 1) • d₁‖ ^ 2 +
      (θ * (4 * τ - θ) / 4) * ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k‖ ^ 2 +
      τ * (1 - τ) * ‖d₁‖ ^ 2 =
    MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV1 τ θ) ![d₁, d₂, dz]
  rw [hx21, hlin, quad_vec_three_norm_sq, h2, inner_expand_fin3]
  simp [lyapunovMatrixQV1]; ring

/-- Quadratic-form representation of $Q_k^{(2)}$ in $(x_1^k - x^\star, x_2^k - x^\star,
z^k - z^\star)$ whenever $4\alpha/\beta \ne \theta$. -/
theorem lyapunovQ2_eq_kroneckerQuadForm (A B : H → Set H) (z₀ xStar zStar : H)
    {α β θ : ℝ} (hneq : θ ≠ 4 * (α / β)) (k : ℕ) :
    lyapunovQ2 A B z₀ xStar zStar α β θ k =
      MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV2 (α / β) θ)
        ![edrX1Seq A B z₀ α β θ k - xStar, edrX2Seq A B z₀ α β θ k - xStar,
          edrZSeq A B z₀ α β θ k - zStar] := by
  set τ := α / β; have hden : 4 * τ - θ ≠ 0 := sub_ne_zero.mpr hneq.symm
  set d₁ := edrX1Seq A B z₀ α β θ k - xStar
  set d₂ := edrX2Seq A B z₀ α β θ k - xStar; set dz := edrZSeq A B z₀ α β θ k - zStar
  have hx21 : edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k = d₂ - d₁ := by
    dsimp only [d₁, d₂]; abel
  have hlin1 : dz + (θ / 2) • (d₂ - d₁) =
      (-(θ / 2)) • d₁ + (θ / 2) • d₂ + (1 : ℝ) • dz := by module
  have hlin2 : d₂ - d₁ + (2 * (τ - 1) / (4 * τ - θ)) • d₁ =
      (2 * (τ - 1) / (4 * τ - θ) - 1) • d₁ + (1 : ℝ) • d₂ := by module
  rw [lyapunovQ2_def]
  change ‖dz + (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k)‖ ^ 2 +
      (θ * (4 * τ - θ) / 4) *
        ‖edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k +
          (2 * (τ - 1) / (4 * τ - θ)) • d₁‖ ^ 2 +
      (τ * (τ - 1) * (4 - θ) / (4 * τ - θ)) * ‖d₁‖ ^ 2 =
    MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV2 τ θ) ![d₁, d₂, dz]
  rw [hx21, hlin1, hlin2, quad_vec_three_norm_sq, quad_vec_two_norm_sq, inner_expand_fin3]
  simp [lyapunovMatrixQV2]; field_simp [hden]; ring

/-- Equivalence between the two Lyapunov functions $V_k^{(1)} = V_k^{(2)}$ whenever
$\theta \ne 4\alpha/\beta$ and $\alpha \ne 0$. -/
theorem lyapunovV1_eq_lyapunovV2 (f : H → EReal) (B : H → Set H) (z₀ xStar zStar : H)
    {α β θ : ℝ} (hα : α ≠ 0) (hneq : θ ≠ 4 * (α / β)) (k : ℕ) :
    lyapunovV1 f B z₀ xStar zStar α β θ k = lyapunovV2 f B z₀ xStar zStar α β θ k := by
  set A := TauCeti.subdifferential (innerₗ H) f
  set τ := α / β
  set x₁ := edrX1Seq A B z₀ α β θ k
  set z := edrZSeq A B z₀ α β θ k
  set u₁ := edrU1Seq A B z₀ α β θ k
  set uStar := edrUStar α xStar zStar
  dsimp only [lyapunovV1, lyapunovV2]
  rw [lyapunovQ1_eq_kroneckerQuadForm A B z₀ xStar zStar α β θ k,
    lyapunovQ2_eq_kroneckerQuadForm A B z₀ xStar zStar hneq k]
  have hQdiff :
      MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV1 τ θ)
          ![x₁ - xStar, edrX2Seq A B z₀ α β θ k - xStar, z - zStar] -
        MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV2 τ θ)
          ![x₁ - xStar, edrX2Seq A B z₀ α β θ k - xStar, z - zStar] =
        2 * (1 - τ) * ⟪x₁ - xStar, (x₁ - xStar) - (z - zStar)⟫_ℝ := by
    rw [inner_expand_fin3, inner_expand_fin3]
    simp [lyapunovMatrixQV1, lyapunovMatrixQV2, inner_sub_right]
    ring
  have hbreg : subgradientBregman f x₁ xStar uStar + subgradientBregman f xStar x₁ u₁ =
      α⁻¹ * ⟪x₁ - xStar, (z - zStar) - (x₁ - xStar)⟫_ℝ := by
    rw [subgradientBregman_two_point_eq f x₁ xStar u₁ uStar]
    have hu : u₁ - uStar = α⁻¹ • ((z - zStar) - (x₁ - xStar)) := by
      dsimp only [u₁, uStar, edrU1Seq, edrUStar]; rw [← smul_sub]
      congr 1; dsimp only [x₁, z]; abel
    rw [hu, real_inner_smul_left, real_inner_comm]
  have hmul : 2 * α * (1 - τ) * (subgradientBregman f x₁ xStar uStar +
      subgradientBregman f xStar x₁ u₁) =
      2 * (1 - τ) * ⟪x₁ - xStar, (z - zStar) - (x₁ - xStar)⟫_ℝ := by
    rw [hbreg]; field_simp [hα]
  have hinner_opp : ⟪x₁ - xStar, (x₁ - xStar) - (z - zStar)⟫_ℝ =
      -⟪x₁ - xStar, (z - zStar) - (x₁ - xStar)⟫_ℝ := by
    rw [← neg_sub (z - zStar), inner_neg_right]
  dsimp only [A, τ, x₁, z, u₁, uStar] at hQdiff hmul hinner_opp ⊢
  rw [hinner_opp, mul_neg] at hQdiff
  rw [mul_add] at hmul
  rw [show α / β - 1 = -(1 - α / β) by ring, mul_neg, neg_mul]
  linarith

/-- Equivalence between the two residual functions $R_k^{(1)} = R_k^{(2)}$. -/
theorem lyapunovR1_eq_lyapunovR2 (f : H → EReal) (B : H → Set H) (z₀ : H)
    {α β : ℝ} (hα : α ≠ 0) (θ : ℝ) (k : ℕ) :
    lyapunovR1 f B z₀ α β θ k = lyapunovR2 f B z₀ α β θ k := by
  set A := TauCeti.subdifferential (innerₗ H) f
  set τ := α / β
  set x₁ := edrX1Seq A B z₀ α β θ k
  set x₁' := edrX1Seq A B z₀ α β θ (k + 1)
  set x₂ := edrX2Seq A B z₀ α β θ k
  set z := edrZSeq A B z₀ α β θ k
  set z' := edrZSeq A B z₀ α β θ (k + 1)
  set u₁ := edrU1Seq A B z₀ α β θ k
  set u₁' := edrU1Seq A B z₀ α β θ (k + 1)
  have hu : u₁ - u₁' = α⁻¹ • (θ • (x₁ - x₂) + (x₁' - x₁)) := by
    dsimp only [u₁, u₁', edrU1Seq]; rw [← smul_sub]
    congr 1
    change (z - x₁) - (edrZSeq A B z₀ α β θ (k + 1) - x₁') = θ • (x₁ - x₂) + (x₁' - x₁)
    rw [edrZSeq_succ_eq A B z₀ α β θ k]; module
  have hbreg : subgradientBregman f x₁ x₁' u₁' + subgradientBregman f x₁' x₁ u₁ =
      α⁻¹ * (θ * ⟪x₁ - x₁', x₁ - x₂⟫_ℝ - ‖x₁' - x₁‖ ^ 2) := by
    rw [subgradientBregman_two_point_eq f x₁ x₁' u₁ u₁', hu, real_inner_smul_left,
      inner_add_left, real_inner_smul_left,
      show x₁ - x₁' = -(x₁' - x₁) by abel, inner_neg_right, inner_neg_right,
      real_inner_self_eq_norm_sq, real_inner_comm (x₁ - x₂), inner_neg_right]
    ring
  have hnorm1 : ‖x₁' - x₁ + θ • (x₁ - x₂)‖ ^ 2 =
      ‖x₁' - x₁‖ ^ 2 - 2 * θ * ⟪x₁ - x₁', x₁ - x₂⟫_ℝ + θ ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
      show x₁' - x₁ = -(x₁ - x₁') by abel, inner_neg_left]
    ring
  dsimp only [lyapunovR1, lyapunovR2]
  have hmul : 2 * α * (1 - τ) * (subgradientBregman f x₁ x₁' u₁' +
      subgradientBregman f x₁' x₁ u₁) =
      2 * (1 - τ) * (θ * ⟪x₁ - x₁', x₁ - x₂⟫_ℝ - ‖x₁' - x₁‖ ^ 2) := by
    rw [hbreg]; field_simp [hα]
  rw [hnorm1] at *; linarith

section LyapunovProofs

private lemma appendixQR1_transpose (τ θ : ℝ) : (appendixQR1 τ θ)ᵀ = appendixQR1 τ θ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma appendixQ1_transpose (θ : ℝ) : (appendixQ1 θ)ᵀ = appendixQ1 θ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma appendixQI_transpose (τ θ : ℝ) : (appendixQI τ θ)ᵀ = appendixQI τ θ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma quadForm_lift_five_three {M3 : Matrix (Fin 3) (Fin 3) ℝ}
    {M5 : Matrix (Fin 5) (Fin 5) ℝ}
    (h00 : M5 0 0 = M3 0 0) (h01 : M5 0 1 = M3 0 1) (h04 : M5 0 4 = M3 0 2)
    (h10 : M5 1 0 = M3 1 0) (h11 : M5 1 1 = M3 1 1) (h14 : M5 1 4 = M3 1 2)
    (h40 : M5 4 0 = M3 2 0) (h41 : M5 4 1 = M3 2 1) (h44 : M5 4 4 = M3 2 2)
    (hz : ∀ i j : Fin 5, i = 2 ∨ i = 3 ∨ j = 2 ∨ j = 3 → M5 i j = 0)
    (a b c d e : H) :
    MonotoneOperator.kroneckerQuadForm M5 ![a, b, c, d, e] =
      MonotoneOperator.kroneckerQuadForm M3 ![a, b, e] := by
  rw [MonotoneOperator.kroneckerQuadForm_eq_sum_sum, MonotoneOperator.kroneckerQuadForm_eq_sum_sum,
    Fin.sum_univ_five, Fin.sum_univ_three]
  simp only [Fin.sum_univ_five, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, hz _ _ (Or.inl rfl), hz _ _ (Or.inr (Or.inl rfl)),
    hz _ _ (Or.inr (Or.inr (Or.inl rfl))), hz _ _ (Or.inr (Or.inr (Or.inr rfl))),
    h00, h01, h04, h10, h11, h14, h40, h41, h44, zero_mul, add_zero]
  rfl

private lemma quadForm_appendixQV1_succ (A B : H → Set H) (z₀ xStar zStar : H)
    (α β θ : ℝ) (k : ℕ) :
    let v : Fin 5 → H := ![edrX1Seq A B z₀ α β θ k - xStar, edrX2Seq A B z₀ α β θ k - xStar,
      edrX1Seq A B z₀ α β θ (k + 1) - xStar, edrX2Seq A B z₀ α β θ (k + 1) - xStar,
      edrZSeq A B z₀ α β θ k - zStar]
    lyapunovQ1 A B z₀ xStar zStar α β θ (k + 1) =
      MonotoneOperator.kroneckerQuadForm
        ((appendixM θ)ᵀ * appendixQV1 (α / β) θ * appendixM θ) v := by
  intro v
  set τ := α / β
  rw [lyapunovQ1_eq_kroneckerQuadForm]
  have h5 : MonotoneOperator.kroneckerQuadForm (appendixQV1 τ θ)
      ![edrX1Seq A B z₀ α β θ (k + 1) - xStar, edrX2Seq A B z₀ α β θ (k + 1) - xStar,
        0, 0, edrZSeq A B z₀ α β θ (k + 1) - zStar] =
      MonotoneOperator.kroneckerQuadForm (lyapunovMatrixQV1 τ θ)
        ![edrX1Seq A B z₀ α β θ (k + 1) - xStar, edrX2Seq A B z₀ α β θ (k + 1) - xStar,
          edrZSeq A B z₀ α β θ (k + 1) - zStar] := by
    refine quadForm_lift_five_three rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ _ _ _ _ _
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> rfl
  rw [← h5, MonotoneOperator.kroneckerQuadForm_transpose_mul_mul]
  congr 1; ext i
  have hz' : edrStep A B α β θ (edrZSeq A B z₀ α β θ k) - zStar =
      (-θ) • (edrX1Seq A B z₀ α β θ k - xStar) + θ • (edrX2Seq A B z₀ α β θ k - xStar) +
        (edrZSeq A B z₀ α β θ k - zStar) := by
    rw [edrStep_def]
    change edrZSeq A B z₀ α β θ k + θ • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) -
      zStar = _
    module
  fin_cases i <;>
    simp [MonotoneOperator.kroneckerAct_apply, appendixM, Fin.sum_univ_five, v, hz', neg_smul]

private lemma quadForm_appendixQI (A B : H → Set H) (z₀ xStar zStar : H)
    {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (θ : ℝ) (k : ℕ) :
    let v : Fin 5 → H := ![edrX1Seq A B z₀ α β θ k - xStar, edrX2Seq A B z₀ α β θ k - xStar,
      edrX1Seq A B z₀ α β θ (k + 1) - xStar, edrX2Seq A B z₀ α β θ (k + 1) - xStar,
      edrZSeq A B z₀ α β θ k - zStar]
    α * lyapunovI A B z₀ xStar zStar α β θ k =
      MonotoneOperator.kroneckerQuadForm (appendixQI (α / β) θ) v := by
  intro v; set τ := α / β
  set d₁ := edrX1Seq A B z₀ α β θ k - xStar; set d₂ := edrX2Seq A B z₀ α β θ k - xStar
  set d₁' := edrX1Seq A B z₀ α β θ (k + 1) - xStar; set d₂' := edrX2Seq A B z₀ α β θ (k + 1) - xStar
  set dz := edrZSeq A B z₀ α β θ k - zStar
  have hu1k : α • (edrU1Seq A B z₀ α β θ k - edrUStar α xStar zStar) = dz - d₁ := by
    rw [edrU1Seq_def, edrUStar_def, ← smul_sub, smul_inv_smul₀ hα]; dsimp only [d₁, dz]; abel
  have hu1k' : α • (edrU1Seq A B z₀ α β θ (k + 1) - edrUStar α xStar zStar) =
      dz + θ • (d₂ - d₁) - d₁' := by
    rw [edrU1Seq_def, edrUStar_def, ← smul_sub, smul_inv_smul₀ hα, edrZSeq_succ_eq]
    dsimp only [d₁, d₂, d₁', dz]; module
  have hu2 : ∀ m, α • (edrU2Seq A B z₀ α β θ m + edrUStar α xStar zStar) =
      (1 + τ) • (edrX1Seq A B z₀ α β θ m - xStar) - τ • (edrX2Seq A B z₀ α β θ m - xStar) -
        (edrZSeq A B z₀ α β θ m - zStar) := fun m ↦ by
    rw [edrU2Seq_def, edrUStar_def, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hα, one_smul]
    have hmul1 : (α * β⁻¹) • ((1 + β / α) • edrX1Seq A B z₀ α β θ m) =
        (τ + 1) • edrX1Seq A B z₀ α β θ m := by
      rw [smul_smul]; congr 1; dsimp only [τ]; field_simp [hα, hβ]
    have hmul2 : (α * β⁻¹) • ((β / α) • edrZSeq A B z₀ α β θ m) = edrZSeq A B z₀ α β θ m := by
      rw [smul_smul, show α * β⁻¹ * (β / α) = 1 by field_simp [hα, hβ], one_smul]
    rw [smul_sub, smul_sub, hmul1, hmul2]; module
  have hu2k' := hu2 (k + 1)
  rw [edrZSeq_succ_eq, show edrZSeq A B z₀ α β θ k +
      θ • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) - zStar =
      dz + θ • (d₂ - d₁) by dsimp only [d₁, d₂, dz]; module] at hu2k'
  have hexp : α * lyapunovI A B z₀ xStar zStar α β θ k =
      ⟪dz - d₁, d₁⟫_ℝ + ⟪(1 + τ) • d₁ - τ • d₂ - dz, d₂⟫_ℝ +
        ⟪dz + θ • (d₂ - d₁) - d₁', d₁'⟫_ℝ +
        ⟪(1 + τ) • d₁' - τ • d₂' - (dz + θ • (d₂ - d₁)), d₂'⟫_ℝ := by
    rw [lyapunovI_def, mul_add, mul_add, mul_add, ← real_inner_smul_left,
      ← real_inner_smul_left, ← real_inner_smul_left, ← real_inner_smul_left,
      hu1k, hu2 k, hu1k', hu2k']
  rw [hexp, inner_expand_fin5 (appendixQI_transpose τ θ),
    show v 0 = d₁ from rfl, show v 1 = d₂ from rfl, show v 2 = d₁' from rfl,
    show v 3 = d₂' from rfl, show v 4 = dz from rfl]
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    real_inner_comm d₁ dz, real_inner_comm d₂ d₁, real_inner_comm d₂ dz,
    real_inner_comm d₁' d₁, real_inner_comm d₁' d₂, real_inner_comm d₁' dz,
    real_inner_comm d₂' d₁, real_inner_comm d₂' d₂, real_inner_comm d₂' d₁',
    real_inner_comm d₂' dz]
  simp [appendixQI]; ring

variable [CompleteSpace H]

/-- Nonnegativity of the monotonicity pairing $I_k$ for closed proper convex $f$ and maximally
monotone $B$. -/
theorem lyapunovI_nonneg {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (k : ℕ) :
    0 ≤ lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k := by
  set A := TauCeti.subdifferential (innerₗ H) f
  have hA_mono := MonotoneOperator.isSetMonotone_subdifferential f
  have huStar := edrUStar_mem_subdifferential hf hB hα hβ hfix
  have hneg := neg_edrUStar_mem_of_mem_extendedDRFix hf hB hα hβ hfix
  have h1 : ∀ m, 0 ≤ ⟪edrU1Seq A B z₀ α β θ m - edrUStar α xStar zStar,
      edrX1Seq A B z₀ α β θ m - xStar⟫_ℝ := fun m ↦ by
    rw [real_inner_comm]; exact hA_mono (edrU1Seq_mem_subdifferential hf B z₀ hα β θ m) huStar
  have h2 : ∀ m, 0 ≤ ⟪edrU2Seq A B z₀ α β θ m + edrUStar α xStar zStar,
      edrX2Seq A B z₀ α β θ m - xStar⟫_ℝ := fun m ↦ by
    rw [real_inner_comm, show edrU2Seq A B z₀ α β θ m + edrUStar α xStar zStar =
      edrU2Seq A B z₀ α β θ m - (-edrUStar α xStar zStar) by abel]
    exact hB.isSetMonotone (edrU2Seq_mem A hB z₀ α hβ θ m) hneg
  rw [lyapunovI_def]; linarith [h1 k, h2 k, h1 (k + 1), h2 (k + 1)]

private lemma lyapunovV1_equality_step {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (θ : ℝ) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (k : ℕ) :
    lyapunovV1 f B z₀ xStar zStar α β θ (k + 1) =
      lyapunovV1 f B z₀ xStar zStar α β θ k - lyapunovR1 f B z₀ α β θ k -
        θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k := by
  set τ := α / β; set A := TauCeti.subdifferential (innerₗ H) f
  have hxStar_dom : f xStar ≠ ⊤ :=
    (mem_effectiveDomain_of_mem_subdifferential (edrUStar_mem_subdifferential hf hB hα hβ hfix)).1
  have hx1_dom : ∀ m : ℕ, f (edrX1Seq A B z₀ α β θ m) ≠ ⊤ := fun m ↦
    (mem_effectiveDomain_of_mem_subdifferential (edrU1Seq_mem_subdifferential hf B z₀ hα β θ m)).1
  set d₁ := edrX1Seq A B z₀ α β θ k - xStar; set d₂ := edrX2Seq A B z₀ α β θ k - xStar
  set d₁' := edrX1Seq A B z₀ α β θ (k + 1) - xStar; set d₂' := edrX2Seq A B z₀ α β θ (k + 1) - xStar
  set dz := edrZSeq A B z₀ α β θ k - zStar; let v : Fin 5 → H := ![d₁, d₂, d₁', d₂', dz]
  have hQk : lyapunovQ1 A B z₀ xStar zStar α β θ k =
      MonotoneOperator.kroneckerQuadForm (appendixQV1 τ θ) v := by
    rw [lyapunovQ1_eq_kroneckerQuadForm]; symm
    refine quadForm_lift_five_three rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ _ _ _ _ _
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all <;> rfl
  have hQk' := quadForm_appendixQV1_succ A B z₀ xStar zStar α β θ k
  have hRk_quad : θ * (2 * τ - θ) * ‖edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k‖ ^ 2 +
      (1 - τ) * ‖edrX1Seq A B z₀ α β θ (k + 1) - edrX1Seq A B z₀ α β θ k‖ ^ 2 =
      MonotoneOperator.kroneckerQuadForm (appendixQR1 τ θ) v := by
    have hcomm : ⟪d₁', d₁⟫_ℝ = ⟪d₁, d₁'⟫_ℝ := real_inner_comm d₁ d₁'
    rw [show edrX1Seq A B z₀ α β θ k - edrX2Seq A B z₀ α β θ k = d₁ - d₂ by dsimp [d₁, d₂]; abel,
      show edrX1Seq A B z₀ α β θ (k + 1) - edrX1Seq A B z₀ α β θ k = d₁' - d₁ by
        dsimp [d₁, d₁']; abel,
      norm_sub_sq_real d₁ d₂, norm_sub_sq_real d₁' d₁, hcomm,
      inner_expand_fin5 (appendixQR1_transpose τ θ),
      show v 0 = d₁ from rfl, show v 1 = d₂ from rfl, show v 2 = d₁' from rfl,
      show v 3 = d₂' from rfl, show v 4 = dz from rfl]
    simp [appendixQR1]; ring
  have hbreg_diff :
      2 * α * (1 - τ) * (subgradientBregman f (edrX1Seq A B z₀ α β θ k) xStar
          (edrUStar α xStar zStar) -
        subgradientBregman f (edrX1Seq A B z₀ α β θ (k + 1)) xStar (edrUStar α xStar zStar) -
        subgradientBregman f (edrX1Seq A B z₀ α β θ k) (edrX1Seq A B z₀ α β θ (k + 1))
          (edrU1Seq A B z₀ α β θ (k + 1))) =
      2 * (1 - τ) * MonotoneOperator.kroneckerQuadForm (appendixQ1 θ) v := by
    have h3pt := subgradientBregman_three_point hf.ne_bot (hx1_dom (k + 1)) hxStar_dom (hx1_dom k)
      (edrU1Seq A B z₀ α β θ (k + 1)) (edrUStar α xStar zStar)
    have hu : edrU1Seq A B z₀ α β θ (k + 1) - edrUStar α xStar zStar =
        α⁻¹ • (dz + θ • (d₂ - d₁) - d₁') := by
      rw [edrU1Seq_def, edrUStar_def, ← smul_sub, edrZSeq_succ_eq]
      congr 1; dsimp only [d₁, d₂, d₁', dz]; module
    have hinner : α * ⟪edrU1Seq A B z₀ α β θ (k + 1) - edrUStar α xStar zStar,
        edrX1Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ (k + 1)⟫_ℝ =
        MonotoneOperator.kroneckerQuadForm (appendixQ1 θ) v := by
      rw [← real_inner_smul_left, hu, smul_inv_smul₀ hα.ne',
        show edrX1Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ (k + 1) = d₁ - d₁' by
          dsimp [d₁, d₁']; abel,
        inner_expand_fin5 (appendixQ1_transpose θ),
        show v 0 = d₁ from rfl, show v 1 = d₂ from rfl, show v 2 = d₁' from rfl,
        show v 3 = d₂' from rfl, show v 4 = dz from rfl]
      simp only [inner_sub_left, inner_sub_right, inner_add_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, real_inner_comm d₁ dz,
        real_inner_comm d₁' d₁, real_inner_comm d₁' d₂, real_inner_comm d₁' dz]
      simp [appendixQ1, real_inner_comm d₁ d₂]; ring
    rw [← hinner, h3pt]; ring
  have hid := congrArg (fun M ↦ MonotoneOperator.kroneckerQuadForm M v)
    (appendix_matrix_lyapunov_identity_one τ θ)
  rw [MonotoneOperator.kroneckerQuadForm_add_matrix, MonotoneOperator.kroneckerQuadForm_sub_matrix,
    MonotoneOperator.kroneckerQuadForm_sub_matrix, MonotoneOperator.kroneckerQuadForm_smul_matrix,
    MonotoneOperator.kroneckerQuadForm_smul_matrix, ← hQk, ← hQk', ← hRk_quad,
    ← quadForm_appendixQI A B z₀ xStar zStar hα.ne' hβ.ne' θ k] at hid
  dsimp only [lyapunovV1, lyapunovR1]
  linarith

/-- **Lyapunov equality on $S^{(1)}$**: for $(\alpha, \beta, \theta) \in S^{(1)}$
and closed proper convex $f$, maximally monotone $B$, we have $V_k^{(1)} \ge 0$, $R_k^{(1)} \ge 0$,
and $V_{k+1}^{(1)} = V_k^{(1)} - R_k^{(1)} - \theta \alpha I_k$ for all $k \in \mathbb{N}$. -/
theorem lyapunov_equality_S1 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS1 : (α, β, θ) ∈ paramRegionS1) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (k : ℕ) :
    0 ≤ lyapunovV1 f B z₀ xStar zStar α β θ k ∧
      0 ≤ lyapunovR1 f B z₀ α β θ k ∧
      lyapunovV1 f B z₀ xStar zStar α β θ (k + 1) =
        lyapunovV1 f B z₀ xStar zStar α β θ k - lyapunovR1 f B z₀ α β θ k -
          θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k := by
  rcases hS1 with ⟨hα, hβ, hθ, hτ_le, hθ_lt⟩
  set τ := α / β; set A := TauCeti.subdifferential (innerₗ H) f
  have h1mτ : 0 ≤ 1 - τ := sub_nonneg.mpr hτ_le
  have h4τθ : 0 ≤ 4 * τ - θ := by linarith [div_pos hα hβ]
  have h2τθ : 0 ≤ 2 * τ - θ := by linarith
  have hτ_pos : 0 ≤ τ := (div_pos hα hβ).le
  have hx1_dom : f (edrX1Seq A B z₀ α β θ k) ≠ ⊤ :=
    (mem_effectiveDomain_of_mem_subdifferential (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)).1
  refine ⟨?_, ?_, lyapunovV1_equality_step hf hB z₀ hα hβ θ hfix k⟩
  · dsimp only [lyapunovV1, lyapunovQ1]
    have hb := subgradientBregman_nonneg hf.ne_bot hx1_dom
      (edrUStar_mem_subdifferential hf hB hα hβ hfix)
    have _ := sq_nonneg (‖edrZSeq A B z₀ α β θ k - zStar +
      (θ / 2) • (edrX2Seq A B z₀ α β θ k - edrX1Seq A B z₀ α β θ k) +
      (τ - 1) • (edrX1Seq A B z₀ α β θ k - xStar)‖)
    positivity
  · dsimp only [lyapunovR1]
    have hb := subgradientBregman_nonneg hf.ne_bot hx1_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ (k + 1))
    positivity

/-- **Lyapunov equality on $S^{(2)}$**: for $(\alpha, \beta, \theta) \in S^{(2)}$
and closed proper convex $f$, maximally monotone $B$, we have $V_k^{(2)} \ge 0$, $R_k^{(2)} \ge 0$,
and $V_{k+1}^{(2)} = V_k^{(2)} - R_k^{(2)} - \theta \alpha I_k$ for all $k \in \mathbb{N}$. -/
theorem lyapunov_equality_S2 {f : H → EReal} {B : H → Set H}
    (hf : VariationalAnalysis.InGamma0 f) (hB : MonotoneOperator.IsMaximalMonotone B)
    (z₀ : H) {α β θ : ℝ} (hS2 : (α, β, θ) ∈ paramRegionS2) {xStar zStar : H}
    (hfix : (xStar, xStar, zStar) ∈ extendedDRFix (TauCeti.subdifferential (innerₗ H) f) B α β)
    (k : ℕ) :
    0 ≤ lyapunovV2 f B z₀ xStar zStar α β θ k ∧
      0 ≤ lyapunovR2 f B z₀ α β θ k ∧
      lyapunovV2 f B z₀ xStar zStar α β θ (k + 1) =
        lyapunovV2 f B z₀ xStar zStar α β θ k - lyapunovR2 f B z₀ α β θ k -
          θ * α * lyapunovI (TauCeti.subdifferential (innerₗ H) f) B z₀ xStar zStar α β θ k := by
  have hneq : θ ≠ 4 * (α / β) := ne_four_mul_div_of_mem_union (Or.inr hS2)
  rcases hS2 with ⟨hα, hβ, hθ, hτ_ge, hθ_lt⟩
  set τ := α / β; set A := TauCeti.subdifferential (innerₗ H) f
  have hτm1 : 0 ≤ τ - 1 := sub_nonneg.mpr hτ_ge
  have h4τθ : 0 < 4 * τ - θ := by linarith
  have h4θ : 0 ≤ 4 - θ := by linarith
  have h2θ : 0 ≤ 2 - θ := by linarith
  have hτ_pos : 0 ≤ τ := (div_pos hα hβ).le
  have hxStar_dom : f xStar ≠ ⊤ :=
    (mem_effectiveDomain_of_mem_subdifferential (edrUStar_mem_subdifferential hf hB hα hβ hfix)).1
  have hx1_dom : f (edrX1Seq A B z₀ α β θ (k + 1)) ≠ ⊤ :=
    (mem_effectiveDomain_of_mem_subdifferential
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ (k + 1))).1
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [lyapunovV2, lyapunovQ2]
    have hb := subgradientBregman_nonneg hf.ne_bot hxStar_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)
    positivity
  · dsimp only [lyapunovR2]
    have hb := subgradientBregman_nonneg hf.ne_bot hx1_dom
      (edrU1Seq_mem_subdifferential hf B z₀ hα β θ k)
    positivity
  · rw [← lyapunovV1_eq_lyapunovV2 f B z₀ xStar zStar hα.ne' hneq (k + 1),
      ← lyapunovV1_eq_lyapunovV2 f B z₀ xStar zStar hα.ne' hneq k,
      ← lyapunovR1_eq_lyapunovR2 f B z₀ hα.ne' θ k]
    exact lyapunovV1_equality_step hf hB z₀ hα hβ θ hfix k

end LyapunovProofs

end LyapunovIdentities

end Papers.arxiv_2511_19637

end
