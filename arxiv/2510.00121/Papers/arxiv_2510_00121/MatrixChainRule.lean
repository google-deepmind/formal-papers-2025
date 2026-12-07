module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curt Healey, "On a comprehensive review of
   a proof of Löwner's theorem", arXiv:2510.00121, https://arxiv.org/abs/2510.00121v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Curt Healey,
"On a comprehensive review of a proof of Löwner's theorem",
arXiv:2510.00121 (v2), https://arxiv.org/abs/2510.00121v2.
Original paper copyright (c) 2025 Curt Healey, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Papers.arxiv_2510_00121.Defs

import PaperLib.Analysis.Matrix.HadamardProduct
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass
import Papers.arxiv_2510_00121.DividedDifferences
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous

/-!
# The Daleckii–Krein First and Second Matrix Chain Rules

Formalization of Theorem `\label{chain-rule-for-matrices}` (parts I and II) in Section 3.2 of
Curt Healey's review of Löwner's theorem (`arXiv:2510.00121v2`), proving `C¹` and `C²` smoothness
and explicit divided-difference Schur-product derivative formulas for `t ↦ cfc f (γ t)` along
`C¹` and `C²` Hermitian matrix curves `γ`.

## Main declarations

* `OperatorMonotone.contDiffOn_one_cfc_comp`, `OperatorMonotone.deriv_cfc_comp`,
  `OperatorMonotone.contDiffOn_one_cfc_comp_Ioo`, `OperatorMonotone.deriv_cfc_comp_Ioo`:
  first matrix chain rule (`C¹` regularity and derivative formula for `t ↦ cfc f (γ t)`).
* `OperatorMonotone.contDiffOn_two_cfc_comp`, `OperatorMonotone.deriv_deriv_cfc_comp`,
  `OperatorMonotone.contDiffOn_two_cfc_comp_Ioo`, `OperatorMonotone.deriv_deriv_cfc_comp_Ioo`:
  second matrix chain rule (`C²` regularity and second-derivative formula for `t ↦ cfc f (γ t)`).

## Source correspondence

Read against Section 3.2 (`loewner_theorem_review.tex`, lines 642–657, `arXiv:2510.00121v2`):
* `\label{chain-rule-for-matrices}` (I): `OperatorMonotone.contDiffOn_one_cfc_comp`,
  `OperatorMonotone.deriv_cfc_comp`, `OperatorMonotone.contDiffOn_one_cfc_comp_Ioo`,
  `OperatorMonotone.deriv_cfc_comp_Ioo`.
* `\label{chain-rule-for-matrices}` (II): `OperatorMonotone.contDiffOn_two_cfc_comp`,
  `OperatorMonotone.deriv_deriv_cfc_comp`, `OperatorMonotone.contDiffOn_two_cfc_comp_Ioo`,
  `OperatorMonotone.deriv_deriv_cfc_comp_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_00121

namespace OperatorMonotone

open Set Filter Matrix Polynomial
open scoped Topology MatrixOrder Matrix.Norms.L2Operator ComplexOrder

/-! ### The Daleckii–Krein First and Second Matrix Chain Rules -/

section MatrixChainRule

private noncomputable def chainRuleRHS1 {n : ℕ} (f : ℝ → ℝ)
    (U₀ γ' : Matrix (Fin n) (Fin n) ℂ) (lam₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  U₀ * ((firstDividedDiffMatrix f lam₀).map Complex.ofReal ⊙ (U₀ᴴ * γ' * U₀)) * U₀ᴴ

private noncomputable def chainRuleRHS2 {n : ℕ} (f : ℝ → ℝ)
    (U₀ γ' γ'' : Matrix (Fin n) (Fin n) ℂ) (lam₀ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  let H := U₀ᴴ * γ' * U₀
  U₀ * ((2 : ℂ) • ∑ k : Fin n,
      (Matrix.of fun i j ↦ (secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ k) : ℂ)) ⊙
        (Matrix.of fun i j ↦ H i k * star (H j k)) +
    (firstDividedDiffMatrix f lam₀).map Complex.ofReal ⊙ (U₀ᴴ * γ'' * U₀)) * U₀ᴴ

private lemma firstDividedDiff_add {f g : ℝ → ℝ} {t₁ t₂ : ℝ}
    (hf : DifferentiableAt ℝ f t₁) (hg : DifferentiableAt ℝ g t₁) :
    firstDividedDiff (fun x ↦ f x + g x) t₁ t₂ =
      firstDividedDiff f t₁ t₂ + firstDividedDiff g t₁ t₂ := by
  by_cases h : t₁ = t₂
  · subst h; rw [firstDividedDiff_self, firstDividedDiff_self, firstDividedDiff_self]
    exact deriv_add hf hg
  · rw [firstDividedDiff_of_ne _ h, firstDividedDiff_of_ne _ h, firstDividedDiff_of_ne _ h]; ring

private lemma firstDividedDiff_const_mul (r : ℝ) (f : ℝ → ℝ) (t₁ t₂ : ℝ) :
    firstDividedDiff (fun x ↦ r * f x) t₁ t₂ = r * firstDividedDiff f t₁ t₂ := by
  by_cases h : t₁ = t₂
  · subst h; simp [firstDividedDiff_self, deriv_const_mul_field]
  · rw [firstDividedDiff_of_ne _ h, firstDividedDiff_of_ne _ h]; ring

private lemma secondDividedDiff_add {f g : ℝ → ℝ} {t₁ t₂ t₃ : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    secondDividedDiff (fun x ↦ f x + g x) t₁ t₂ t₃ =
      secondDividedDiff f t₁ t₂ t₃ + secondDividedDiff g t₁ t₂ t₃ := by
  have hd_add : deriv (fun x ↦ f x + g x) = fun x ↦ deriv f x + deriv g x := funext fun _ ↦
    deriv_add (hf.differentiable (by norm_num)).differentiableAt
      (hg.differentiable (by norm_num)).differentiableAt
  by_cases h23 : t₂ = t₃
  · subst h23
    by_cases h12 : t₁ = t₂
    · subst h12
      rw [secondDividedDiff_self, secondDividedDiff_self, secondDividedDiff_self, hd_add]
      have hd2 : deriv (fun x ↦ deriv f x + deriv g x) t₁ =
          deriv (deriv f) t₁ + deriv (deriv g) t₁ :=
        deriv_add ((hf.deriv' (n := 1)).differentiable one_ne_zero).differentiableAt
          ((hg.deriv' (n := 1)).differentiable one_ne_zero).differentiableAt
      rw [hd2]; ring
    · rw [secondDividedDiff_eq_right_of_ne _ h12, secondDividedDiff_eq_right_of_ne _ h12,
        secondDividedDiff_eq_right_of_ne _ h12, hd_add,
        firstDividedDiff_add (hf.differentiable (by norm_num)).differentiableAt
          (hg.differentiable (by norm_num)).differentiableAt]; ring
  · rw [secondDividedDiff_of_ne _ t₁ h23, secondDividedDiff_of_ne _ t₁ h23,
      secondDividedDiff_of_ne _ t₁ h23,
      firstDividedDiff_add (hf.differentiable (by norm_num)).differentiableAt
        (hg.differentiable (by norm_num)).differentiableAt,
      firstDividedDiff_add (hf.differentiable (by norm_num)).differentiableAt
        (hg.differentiable (by norm_num)).differentiableAt]; ring

private lemma secondDividedDiff_const_mul (r : ℝ) (f : ℝ → ℝ) (t₁ t₂ t₃ : ℝ) :
    secondDividedDiff (fun x ↦ r * f x) t₁ t₂ t₃ = r * secondDividedDiff f t₁ t₂ t₃ := by
  have hd_smul : deriv (fun x ↦ r * f x) = fun x ↦ r * deriv f x :=
    funext fun _ ↦ deriv_const_mul_field r
  by_cases h23 : t₂ = t₃
  · subst h23
    by_cases h12 : t₁ = t₂
    · subst h12
      rw [secondDividedDiff_self, secondDividedDiff_self, hd_smul, deriv_const_mul_field]; ring
    · rw [secondDividedDiff_eq_right_of_ne _ h12, secondDividedDiff_eq_right_of_ne _ h12,
        hd_smul, firstDividedDiff_const_mul]; ring
  · rw [secondDividedDiff_of_ne _ t₁ h23, secondDividedDiff_of_ne _ t₁ h23,
      firstDividedDiff_const_mul, firstDividedDiff_const_mul]; ring

private lemma contDiff_eval (p : ℝ[X]) (k : WithTop ℕ∞) : ContDiff ℝ k (fun x ↦ p.eval x) := by
  simpa using p.contDiff_aeval (𝕜 := ℝ) k

private lemma deriv_cfc_polynomial {n : ℕ} {c d : ℝ} {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo c d)) (hγ_herm : ∀ s ∈ Ioo c d, (γ s).IsHermitian)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ s ∈ Ioo c d, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ s ∈ Ioo c d, γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ)
    (p : ℝ[X]) {t : ℝ} (ht : t ∈ Ioo c d) :
    HasDerivAt (fun s ↦ cfc p.eval (γ s))
      (chainRuleRHS1 p.eval (Umat t) (deriv γ t) (lam t)) t := by
  have hγ_at : DifferentiableAt ℝ γ t :=
    (hγ.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp_eq : (p + q).eval = fun x : ℝ ↦ p.eval x + q.eval x := by ext x; simp
    have hadd_eq : (fun s ↦ cfc (p + q).eval (γ s)) =ᶠ[𝓝 t]
        fun s ↦ cfc p.eval (γ s) + cfc q.eval (γ s) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [hp_eq, cfc_add (a := γ s) p.eval q.eval p.continuous.continuousOn
        q.continuous.continuousOn]
    refine (hp.add hq).congr_of_eventuallyEq hadd_eq |>.congr_deriv ?_
    simp only [chainRuleRHS1]
    have hmat_add : (firstDividedDiffMatrix (p + q).eval (lam t)).map Complex.ofReal =
        (firstDividedDiffMatrix p.eval (lam t)).map Complex.ofReal +
          (firstDividedDiffMatrix q.eval (lam t)).map Complex.ofReal := by
      ext i j
      rw [Matrix.add_apply, map_apply, map_apply, map_apply, firstDividedDiffMatrix_apply,
        firstDividedDiffMatrix_apply, firstDividedDiffMatrix_apply, hp_eq,
        firstDividedDiff_add p.differentiableAt q.differentiableAt, Complex.ofReal_add]
    rw [hmat_add, add_hadamard, Matrix.mul_add, Matrix.add_mul]
  | monomial m r =>
    have hmon_eq : (fun s ↦ cfc (monomial m r).eval (γ s)) =ᶠ[𝓝 t]
        fun s ↦ (r : ℂ) • (γ s ^ m) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [cfc_polynomial (monomial m r) (γ s) (hγ_herm s hs).isSelfAdjoint,
        aeval_monomial, Algebra.smul_def]
      ext i j; simp [Algebra.algebraMap_eq_smul_one]
    refine (((hasDerivAt_matrix_pow hγ_at.hasDerivAt m).const_smul (r : ℂ)).congr_of_eventuallyEq
      hmon_eq).congr_deriv ?_
    let U₀ := Umat t
    let D₀ : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (lam t i : ℂ))
    have hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := hUmat t ht
    have hγt : γ t = U₀ * D₀ * U₀ᴴ := hdiag t ht
    have hsum_eq : (∑ a ∈ Finset.range m, γ t ^ a * deriv γ t * γ t ^ (m - 1 - a)) =
        U₀ * (∑ a ∈ Finset.range m, D₀ ^ a * (U₀ᴴ * deriv γ t * U₀) * D₀ ^ (m - 1 - a)) * U₀ᴴ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hγt, unitary_conj_pow hU₀ D₀ a, unitary_conj_pow hU₀ D₀ (m - 1 - a)]
      simp only [Matrix.mul_assoc]
    rw [hsum_eq]
    have hsmul_conj : (r : ℂ) • (U₀ * (∑ a ∈ Finset.range m,
          D₀ ^ a * (U₀ᴴ * deriv γ t * U₀) * D₀ ^ (m - 1 - a)) * U₀ᴴ) =
        U₀ * ((r : ℂ) • ∑ a ∈ Finset.range m,
          D₀ ^ a * (U₀ᴴ * deriv γ t * U₀) * D₀ ^ (m - 1 - a)) * U₀ᴴ := by
      simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [hsmul_conj]
    simp only [chainRuleRHS1, U₀]
    congr 2; ext i j
    have hmon_eval : (monomial m r).eval = fun x : ℝ ↦ r * x ^ m := by ext x; simp [eval_monomial]
    rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.map_apply,
      firstDividedDiffMatrix_apply, hmon_eval, firstDividedDiff_const_mul,
      firstDividedDiff_pow_eq_sum, Complex.ofReal_mul, Complex.ofReal_sum, smul_eq_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [D₀, diagonal_pow, Pi.pow_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring

private lemma chainRuleRHS2_monomial_eq {n : ℕ} {U₀ γ₀ γ' γ'' : Matrix (Fin n) (Fin n) ℂ}
    (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ)) {lam₀ : Fin n → ℝ}
    (hγ₀ : γ₀ = U₀ * diagonal (fun i ↦ (lam₀ i : ℂ)) * U₀ᴴ) (hγ'_herm : γ'.IsHermitian)
    (m : ℕ) (r : ℝ) :
    (r : ℂ) • ((2 : ℂ) • (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
        γ₀ ^ b * γ' * γ₀ ^ (a - 1 - b) * γ' * γ₀ ^ (m - 1 - a)) +
      ∑ a ∈ Finset.range m, γ₀ ^ a * γ'' * γ₀ ^ (m - 1 - a)) =
      chainRuleRHS2 (monomial m r).eval U₀ γ' γ'' lam₀ := by
  let D₀ : Matrix (Fin n) (Fin n) ℂ := diagonal (fun i ↦ (lam₀ i : ℂ))
  let H : Matrix (Fin n) (Fin n) ℂ := U₀ᴴ * γ' * U₀
  let H₂ : Matrix (Fin n) (Fin n) ℂ := U₀ᴴ * γ'' * U₀
  have hH_herm : H.IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hγ'_herm.eq]
    simp only [H, Matrix.mul_assoc]
  have hterm1 : (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
        γ₀ ^ b * γ' * γ₀ ^ (a - 1 - b) * γ' * γ₀ ^ (m - 1 - a)) =
      U₀ * (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
        D₀ ^ b * H * D₀ ^ (a - 1 - b) * H * D₀ ^ (m - 1 - a)) * U₀ᴴ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hγ₀, unitary_conj_pow hU₀ D₀ b, unitary_conj_pow hU₀ D₀ (a - 1 - b),
      unitary_conj_pow hU₀ D₀ (m - 1 - a)]
    simp only [H, Matrix.mul_assoc]
  have hterm2 : (∑ a ∈ Finset.range m, γ₀ ^ a * γ'' * γ₀ ^ (m - 1 - a)) =
      U₀ * (∑ a ∈ Finset.range m, D₀ ^ a * H₂ * D₀ ^ (m - 1 - a)) * U₀ᴴ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hγ₀, unitary_conj_pow hU₀ D₀ a, unitary_conj_pow hU₀ D₀ (m - 1 - a)]
    simp only [H₂, Matrix.mul_assoc]
  rw [hterm1, hterm2]
  have hmon_eval : (monomial m r).eval = fun x : ℝ ↦ r * x ^ m := by ext x; simp [eval_monomial]
  have hinner1 : (r : ℂ) • (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
        D₀ ^ b * H * D₀ ^ (a - 1 - b) * H * D₀ ^ (m - 1 - a)) =
      ∑ k : Fin n,
        (Matrix.of fun i j ↦ (secondDividedDiff (monomial m r).eval (lam₀ i) (lam₀ j)
          (lam₀ k) : ℂ)) ⊙ (Matrix.of fun i j ↦ H i k * star (H j k)) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.sum_apply]
    simp_rw [Matrix.sum_apply]
    have hH_star : ∀ k : Fin n, star (H j k) = H k j := fun k ↦ hH_herm.apply k j
    have hRHS : ∑ k : Fin n,
          (((Matrix.of fun i j ↦ (secondDividedDiff (monomial m r).eval (lam₀ i) (lam₀ j)
            (lam₀ k) : ℂ)) ⊙ (Matrix.of fun i j ↦ H i k * star (H j k)))) i j =
        ∑ k : Fin n, ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
          (r : ℂ) * ((lam₀ i : ℂ) ^ b * (lam₀ k : ℂ) ^ (a - 1 - b) *
            (lam₀ j : ℂ) ^ (m - 1 - a)) * (H i k * H k j) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.hadamard_apply, of_apply, of_apply, hH_star, hmon_eval,
        secondDividedDiff_const_mul, secondDividedDiff_pow_eq_sum]
      simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow,
        Finset.mul_sum, Finset.sum_mul]
    rw [hRHS, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    have hLHS : ∀ a ∈ Finset.range m,
        ∑ b ∈ Finset.range a, (r : ℂ) *
          (D₀ ^ b * H * D₀ ^ (a - 1 - b) * H * D₀ ^ (m - 1 - a)) i j =
        ∑ b ∈ Finset.range a, ∑ k : Fin n,
          (r : ℂ) * ((lam₀ i : ℂ) ^ b * (lam₀ k : ℂ) ^ (a - 1 - b) *
            (lam₀ j : ℂ) ^ (m - 1 - a)) * (H i k * H k j) := by
      intro a _
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hdiag_entry : (D₀ ^ b * H * D₀ ^ (a - 1 - b) * H * D₀ ^ (m - 1 - a)) i j =
          ∑ k : Fin n, ((lam₀ i : ℂ) ^ b * H i k * (lam₀ k : ℂ) ^ (a - 1 - b)) *
            H k j * (lam₀ j : ℂ) ^ (m - 1 - a) := by
        have hm1 : (D₀ ^ b * H * D₀ ^ (a - 1 - b) * H * D₀ ^ (m - 1 - a)) i j =
            (D₀ ^ b * H * D₀ ^ (a - 1 - b) * H) i j * (lam₀ j : ℂ) ^ (m - 1 - a) := by
          simp only [D₀, diagonal_pow, Pi.pow_apply, Matrix.mul_diagonal]
        rw [hm1, Matrix.mul_apply, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [D₀, diagonal_pow, Pi.pow_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
      rw [hdiag_entry, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [Finset.sum_congr rfl hLHS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
  have hinner2 : (r : ℂ) • (∑ a ∈ Finset.range m, D₀ ^ a * H₂ * D₀ ^ (m - 1 - a)) =
      (firstDividedDiffMatrix (monomial m r).eval lam₀).map Complex.ofReal ⊙ H₂ := by
    ext i j
    rw [Matrix.smul_apply, Matrix.sum_apply, Matrix.hadamard_apply, Matrix.map_apply,
      firstDividedDiffMatrix_apply, hmon_eval, firstDividedDiff_const_mul,
      firstDividedDiff_pow_eq_sum, Complex.ofReal_mul, Complex.ofReal_sum, smul_eq_mul,
      Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [D₀, diagonal_pow, Pi.pow_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Complex.ofReal_mul, Complex.ofReal_pow]
    ring
  have hpull : ∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℂ,
      (r : ℂ) • ((2 : ℂ) • (U₀ * M₁ * U₀ᴴ) + U₀ * M₂ * U₀ᴴ) =
        U₀ * ((2 : ℂ) • ((r : ℂ) • M₁) + (r : ℂ) • M₂) * U₀ᴴ := by
    intro M₁ M₂
    rw [smul_add, smul_comm (r : ℂ) (2 : ℂ), Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
  rw [hpull, hinner1, hinner2]
  rfl

private lemma deriv_deriv_cfc_monomial {n : ℕ} {c d : ℝ} {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo c d)) (hγ_herm : ∀ s ∈ Ioo c d, (γ s).IsHermitian)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ s ∈ Ioo c d, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ s ∈ Ioo c d, γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ)
    (m : ℕ) (r : ℝ) {t : ℝ} (ht : t ∈ Ioo c d) :
    HasDerivAt (deriv (fun s ↦ cfc (monomial m r).eval (γ s)))
      (chainRuleRHS2 (monomial m r).eval (Umat t) (deriv γ t) (deriv (deriv γ) t) (lam t)) t := by
  have hγ1 : ContDiffOn ℝ 1 γ (Ioo c d) := hγ.of_le (by norm_num)
  have hγ'_cd : ContDiffOn ℝ 1 (deriv γ) (Ioo c d) := hγ.deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hγ_at : DifferentiableAt ℝ γ t :=
    (hγ1.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hγ'_at : DifferentiableAt ℝ (deriv γ) t :=
    (hγ'_cd.differentiableOn one_ne_zero t ht).differentiableAt (isOpen_Ioo.mem_nhds ht)
  have hγ'_herm : (deriv γ t).IsHermitian :=
    isHermitian_deriv_of_Ioo (hγ1.differentiableOn one_ne_zero) hγ_herm ht
  have hderiv_mon : deriv (fun s ↦ cfc (monomial m r).eval (γ s)) =ᶠ[𝓝 t]
      fun s ↦ (r : ℂ) • ∑ a ∈ Finset.range m, γ s ^ a * deriv γ s * γ s ^ (m - 1 - a) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hγ_s : DifferentiableAt ℝ γ s :=
      (hγ1.differentiableOn one_ne_zero s hs).differentiableAt (isOpen_Ioo.mem_nhds hs)
    have hmon_s : (fun u ↦ cfc (monomial m r).eval (γ u)) =ᶠ[𝓝 s]
        fun u ↦ (r : ℂ) • (γ u ^ m) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      rw [cfc_polynomial (monomial m r) (γ u) (hγ_herm u hu).isSelfAdjoint,
        aeval_monomial, Algebra.smul_def]
      ext i j; simp [Algebra.algebraMap_eq_smul_one]
    have hd_s := (hasDerivAt_matrix_pow hγ_s.hasDerivAt m).const_smul (r : ℂ)
    rw [hmon_s.deriv_eq]
    exact hd_s.deriv
  have hd_sum : HasDerivAt
      (fun s ↦ ∑ a ∈ Finset.range m, γ s ^ a * deriv γ s * γ s ^ (m - 1 - a))
      (∑ a ∈ Finset.range m,
        (((∑ b ∈ Finset.range a, γ t ^ b * deriv γ t * γ t ^ (a - 1 - b)) * deriv γ t +
            γ t ^ a * deriv (deriv γ) t) * γ t ^ (m - 1 - a) +
          (γ t ^ a * deriv γ t) *
            (∑ c ∈ Finset.range (m - 1 - a),
              γ t ^ c * deriv γ t * γ t ^ (m - 1 - a - 1 - c)))) t :=
    (HasDerivAt.sum fun a _ ↦
      hasDerivAt_matrix_mul
        (hasDerivAt_matrix_mul (hasDerivAt_matrix_pow hγ_at.hasDerivAt a) hγ'_at.hasDerivAt)
        (hasDerivAt_matrix_pow hγ_at.hasDerivAt (m - 1 - a))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp)
  refine ((hd_sum.const_smul (r : ℂ)).congr_of_eventuallyEq hderiv_mon).congr_deriv ?_
  have hsplit_sum :
      (∑ a ∈ Finset.range m,
        (((∑ b ∈ Finset.range a, γ t ^ b * deriv γ t * γ t ^ (a - 1 - b)) * deriv γ t +
            γ t ^ a * deriv (deriv γ) t) * γ t ^ (m - 1 - a) +
          (γ t ^ a * deriv γ t) *
            (∑ c ∈ Finset.range (m - 1 - a),
              γ t ^ c * deriv γ t * γ t ^ (m - 1 - a - 1 - c)))) =
      (2 : ℂ) • (∑ a ∈ Finset.range m, ∑ b ∈ Finset.range a,
        γ t ^ b * deriv γ t * γ t ^ (a - 1 - b) * deriv γ t * γ t ^ (m - 1 - a)) +
      ∑ a ∈ Finset.range m, γ t ^ a * deriv (deriv γ) t * γ t ^ (m - 1 - a) := by
    have hexp_c : ∀ a c : ℕ, m - 1 - a - 1 - c = m - 2 - a - c := fun _ _ ↦ by omega
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum, hexp_c]
    have hassoc : (∑ a ∈ Finset.range m, ∑ c ∈ Finset.range (m - 1 - a),
          (γ t ^ a * deriv γ t) * (γ t ^ c * deriv γ t * γ t ^ (m - 2 - a - c))) =
        ∑ a ∈ Finset.range m, ∑ c ∈ Finset.range (m - 1 - a),
          γ t ^ a * deriv γ t * γ t ^ c * deriv γ t * γ t ^ (m - 2 - a - c) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
        simp only [Matrix.mul_assoc]
    rw [hassoc, sum_double_matrix_reindex, two_smul]; abel
  rw [hsplit_sum]
  exact chainRuleRHS2_monomial_eq (hUmat t ht) (hdiag t ht) hγ'_herm m r

private lemma deriv_deriv_cfc_polynomial {n : ℕ} {c d : ℝ} {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo c d)) (hγ_herm : ∀ s ∈ Ioo c d, (γ s).IsHermitian)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ s ∈ Ioo c d, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ s ∈ Ioo c d, γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ)
    (p : ℝ[X]) {t : ℝ} (ht : t ∈ Ioo c d) :
    HasDerivAt (deriv (fun s ↦ cfc p.eval (γ s)))
      (chainRuleRHS2 p.eval (Umat t) (deriv γ t) (deriv (deriv γ) t) (lam t)) t := by
  have hγ1 : ContDiffOn ℝ 1 γ (Ioo c d) := hγ.of_le (by norm_num)
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hp_eq : (p + q).eval = fun x : ℝ ↦ p.eval x + q.eval x := by ext x; simp
    have hderiv_eq : deriv (fun s ↦ cfc (p + q).eval (γ s)) =ᶠ[𝓝 t]
        fun s ↦ deriv (fun u ↦ cfc p.eval (γ u)) s + deriv (fun u ↦ cfc q.eval (γ u)) s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      have hp_s := (deriv_cfc_polynomial hγ1 hγ_herm hUmat hdiag p hs).differentiableAt
      have hq_s := (deriv_cfc_polynomial hγ1 hγ_herm hUmat hdiag q hs).differentiableAt
      have heq_s : (fun u ↦ cfc (p + q).eval (γ u)) =ᶠ[𝓝 s]
          fun u ↦ cfc p.eval (γ u) + cfc q.eval (γ u) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with u _
        rw [hp_eq, cfc_add (a := γ u) p.eval q.eval p.continuous.continuousOn
          q.continuous.continuousOn]
      rw [heq_s.deriv_eq]
      exact deriv_add hp_s hq_s
    refine ((hp.add hq).congr_of_eventuallyEq hderiv_eq).congr_deriv ?_
    simp only [chainRuleRHS2]
    have hmat1 : (firstDividedDiffMatrix (p + q).eval (lam t)).map Complex.ofReal =
        (firstDividedDiffMatrix p.eval (lam t)).map Complex.ofReal +
          (firstDividedDiffMatrix q.eval (lam t)).map Complex.ofReal := by
      ext i j
      rw [Matrix.add_apply, map_apply, map_apply, map_apply, firstDividedDiffMatrix_apply,
        firstDividedDiffMatrix_apply, firstDividedDiffMatrix_apply, hp_eq,
        firstDividedDiff_add p.differentiableAt q.differentiableAt, Complex.ofReal_add]
    have hmat2 : ∀ k : Fin n,
        (Matrix.of fun i j ↦ (secondDividedDiff (p + q).eval (lam t i) (lam t j) (lam t k) : ℂ)) =
          (Matrix.of fun i j ↦ (secondDividedDiff p.eval (lam t i) (lam t j) (lam t k) : ℂ)) +
          (Matrix.of fun i j ↦ (secondDividedDiff q.eval (lam t i) (lam t j) (lam t k) : ℂ)) :=
      fun k ↦ by
        ext i j
        rw [Matrix.add_apply, of_apply, of_apply, of_apply, hp_eq,
          secondDividedDiff_add (f := p.eval) (g := q.eval)
            (contDiff_eval p 2) (contDiff_eval q 2), Complex.ofReal_add]
    simp_rw [hmat1, hmat2, add_hadamard]
    rw [Finset.sum_add_distrib, smul_add]
    ext i j
    simp only [Matrix.mul_apply, Matrix.add_apply, Finset.sum_add_distrib, add_mul, mul_add]
    abel
  | monomial m r =>
    exact deriv_deriv_cfc_monomial hγ hγ_herm hUmat hdiag m r ht

private noncomputable def antiderivPoly (q : ℝ[X]) : ℝ[X] :=
  q.sum fun m r ↦ monomial (m + 1) (r / (m + 1 : ℝ))

private lemma derivative_antiderivPoly (q : ℝ[X]) : (antiderivPoly q).derivative = q := by
  rw [antiderivPoly, Polynomial.sum_def, derivative_sum]
  have hsum : (∑ m ∈ q.support, (monomial (m + 1) (q.coeff m / (m + 1 : ℝ))).derivative) =
      ∑ m ∈ q.support, monomial m (q.coeff m) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [derivative_monomial]
    simp only [Nat.add_sub_cancel]
    have hne : (m + 1 : ℝ) ≠ 0 := by positivity
    congr 1
    exact_mod_cast div_mul_cancel₀ (q.coeff m) hne
  rw [hsum, ← q.as_sum_support]

private lemma antideriv_eval_sub_lt {a₀ b₀ : ℝ} {U : Set ℝ} (hU_open : IsOpen U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) (hsub : Icc a₀ b₀ ⊆ U)
    {q : ℝ[X]} {η ε : ℝ} (hη : 0 < η) (hη_lt : η * (b₀ - a₀) < ε)
    (hq : ∀ x ∈ Icc a₀ b₀, |q.eval x - deriv f x| < η) :
    ∀ x ∈ Icc a₀ b₀,
      |(C (f a₀ - (antiderivPoly q).eval a₀) + antiderivPoly q).eval x - f x| < ε := by
  let p : ℝ[X] := C (f a₀ - (antiderivPoly q).eval a₀) + antiderivPoly q
  have hp_deriv : p.derivative = q := by simp [p, derivative_antiderivPoly]
  have hp_a₀ : p.eval a₀ = f a₀ := by simp [p]
  have hf' : ContinuousOn (deriv f) (Icc a₀ b₀) :=
    (hf.continuousOn_deriv_of_isOpen hU_open le_rfl).mono hsub
  intro x hx
  have hderiv_diff : ∀ u ∈ uIcc a₀ x,
      HasDerivAt (fun s ↦ p.eval s - f s) (q.eval u - deriv f u) u := by
    intro u hu
    rw [uIcc_of_le hx.1] at hu
    have huU : u ∈ U := hsub ⟨hu.1, hu.2.trans hx.2⟩
    have hdf := (hf.differentiableOn one_ne_zero u huU).differentiableAt (hU_open.mem_nhds huU)
    have hp_u : HasDerivAt p.eval (q.eval u) u := hp_deriv ▸ p.hasDerivAt u
    exact hp_u.sub hdf.hasDerivAt
  have hint_diff : IntervalIntegrable (fun u ↦ q.eval u - deriv f u) MeasureTheory.volume a₀ x :=
    ((q.continuous.continuousOn.mono (Icc_subset_Icc_right hx.2)).sub
      (hf'.mono (Icc_subset_Icc_right hx.2))).intervalIntegrable_of_Icc hx.1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_diff hint_diff
  rw [hp_a₀, sub_self, sub_zero] at hftc
  change |p.eval x - f x| < ε
  rw [← hftc, ← Real.norm_eq_abs]
  have hle : ‖∫ u in a₀..x, (q.eval u - deriv f u)‖ ≤ η * |x - a₀| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun u hu ↦ by
      rw [uIoc_of_le hx.1] at hu
      simpa [Real.norm_eq_abs] using (hq u ⟨hu.1.le, hu.2.trans hx.2⟩).le
  have hx_le : |x - a₀| ≤ b₀ - a₀ := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
  exact lt_of_le_of_lt (hle.trans (mul_le_mul_of_nonneg_left hx_le hη.le)) hη_lt

private lemma exists_poly_approx_contDiffOn_one {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {U : Set ℝ} (hU_open : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hsub : Icc a₀ b₀ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], (∀ x ∈ Icc a₀ b₀, |p.eval x - f x| < ε) ∧
      ∀ x ∈ Icc a₀ b₀, |deriv p.eval x - deriv f x| < ε := by
  let η : ℝ := ε / (b₀ - a₀ + 2)
  have hden : 0 < b₀ - a₀ + 2 := by linarith
  have hη : 0 < η := div_pos hε hden
  have hη_lt : η * (b₀ - a₀) < ε := by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
  have hη_le : η < ε := by dsimp only [η]; rw [div_lt_iff₀ hden]; nlinarith
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a₀ b₀ (deriv f)
    ((hf.continuousOn_deriv_of_isOpen hU_open le_rfl).mono hsub) η hη
  refine ⟨C (f a₀ - (antiderivPoly q).eval a₀) + antiderivPoly q,
    antideriv_eval_sub_lt hU_open hf hsub hη hη_lt hq, fun x hx ↦ ?_⟩
  rw [Polynomial.deriv]
  simp only [derivative_add, derivative_C, zero_add, derivative_antiderivPoly]
  exact (hq x hx).trans hη_le

private lemma exists_poly_approx_contDiffOn_two {a₀ b₀ : ℝ} (hab : a₀ ≤ b₀)
    {U : Set ℝ} (hU_open : IsOpen U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hsub : Icc a₀ b₀ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], (∀ x ∈ Icc a₀ b₀, |p.eval x - f x| < ε) ∧
      (∀ x ∈ Icc a₀ b₀, |deriv p.eval x - deriv f x| < ε) ∧
      ∀ x ∈ Icc a₀ b₀, |deriv (deriv p.eval) x - deriv (deriv f) x| < ε := by
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU_open (by norm_num)
  let η : ℝ := ε / (b₀ - a₀ + 2)
  have hden : 0 < b₀ - a₀ + 2 := by linarith
  have hη : 0 < η := div_pos hε hden
  have hη_lt : η * (b₀ - a₀) < ε := by
    dsimp only [η]; rw [div_mul_eq_mul_div, div_lt_iff₀ hden]; nlinarith
  have hη_le : η < ε := by dsimp only [η]; rw [div_lt_iff₀ hden]; nlinarith
  obtain ⟨q, hq0, hq1⟩ := exists_poly_approx_contDiffOn_one hab hU_open hf1 hsub hη
  let p : ℝ[X] := C (f a₀ - (antiderivPoly q).eval a₀) + antiderivPoly q
  have hp_d1 : deriv p.eval = q.eval := by
    ext x; rw [Polynomial.deriv]; simp [p, derivative_antiderivPoly]
  exact ⟨p, antideriv_eval_sub_lt hU_open (hf.of_le (by norm_num)) hsub hη hη_lt hq0,
    fun x hx ↦ hp_d1 ▸ (hq0 x hx).trans hη_le,
    fun x hx ↦ hp_d1 ▸ (hq1 x hx).trans hη_le⟩

private lemma abs_firstDividedDiff_sub_le {a₀ b₀ : ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hI_U : Icc a₀ b₀ ⊆ U) {p : ℝ[X]} {ε : ℝ}
    (hp1 : ∀ x ∈ Icc a₀ b₀, |deriv p.eval x - deriv f x| ≤ ε)
    {x y : ℝ} (hx : x ∈ Icc a₀ b₀) (hy : y ∈ Icc a₀ b₀) :
    |firstDividedDiff f x y - firstDividedDiff p.eval x y| ≤ ε := by
  have hdiff_cd : ContDiffOn ℝ 1 (fun r ↦ f r - p.eval r) U :=
    hf.sub (contDiff_eval p 1).contDiffOn
  have hsub_eq : firstDividedDiff f x y - firstDividedDiff p.eval x y =
      firstDividedDiff (fun r ↦ f r - p.eval r) x y := by
    by_cases hxy : x = y
    · subst hxy
      rw [firstDividedDiff_self, firstDividedDiff_self, firstDividedDiff_self]
      have hdf := (hf.differentiableOn one_ne_zero x (hI_U hx)).differentiableAt
        (hU_open.mem_nhds (hI_U hx))
      exact (deriv_sub hdf p.differentiableAt).symm
    · rw [firstDividedDiff_of_ne _ hxy, firstDividedDiff_of_ne _ hxy, firstDividedDiff_of_ne _ hxy]
      ring
  rw [hsub_eq, firstDividedDiff_eq_integral hU_open hU_conv hdiff_cd (hI_U hx) (hI_U hy),
    ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
    (f := fun u ↦ deriv (fun r ↦ f r - p.eval r) ((1 - u) * x + u * y))
    (a := 0) (b := 1) (fun u hu ↦ ?_) |>.trans (by norm_num)
  rw [uIoc_of_le zero_le_one] at hu
  have hwI : (1 - u) * x + u * y ∈ Icc a₀ b₀ :=
    (convex_Icc a₀ b₀) hx hy (sub_nonneg.mpr hu.2) hu.1.le (sub_add_cancel 1 u)
  have hdf := (hf.differentiableOn one_ne_zero _ (hI_U hwI)).differentiableAt
    (hU_open.mem_nhds (hI_U hwI))
  have hdsub : deriv (fun r ↦ f r - p.eval r) ((1 - u) * x + u * y) =
      deriv f ((1 - u) * x + u * y) - deriv p.eval ((1 - u) * x + u * y) :=
    deriv_sub hdf p.differentiableAt
  rw [hdsub, Real.norm_eq_abs, abs_sub_comm]
  exact hp1 _ hwI

private lemma abs_secondDividedDiff_sub_le {a₀ b₀ : ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hI_U : Icc a₀ b₀ ⊆ U) {p : ℝ[X]} {ε : ℝ} (hε : 0 ≤ ε)
    (hp2 : ∀ x ∈ Icc a₀ b₀, |deriv (deriv p.eval) x - deriv (deriv f) x| ≤ ε)
    {x y z : ℝ} (hx : x ∈ Icc a₀ b₀) (hy : y ∈ Icc a₀ b₀) (hz : z ∈ Icc a₀ b₀) :
    |secondDividedDiff f x y z - secondDividedDiff p.eval x y z| ≤ ε := by
  let g : ℝ → ℝ := fun r ↦ f r - p.eval r
  have hg_cd : ContDiffOn ℝ 2 g U := hf.sub (contDiff_eval p 2).contDiffOn
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU_open (by norm_num)
  have hd1_eq : ∀ w ∈ U, deriv g w = deriv f w - deriv p.eval w := fun w hw ↦
    deriv_sub (((hf.of_le (by norm_num)).differentiableOn one_ne_zero w hw).differentiableAt
      (hU_open.mem_nhds hw)) p.differentiableAt
  have hd2_eq : ∀ w ∈ U, deriv (deriv g) w = deriv (deriv f) w - deriv (deriv p.eval) w := by
    intro w hw
    have hev : deriv g =ᶠ[𝓝 w] fun r ↦ deriv f r - deriv p.eval r := by
      filter_upwards [hU_open.mem_nhds hw] with r hr using hd1_eq r hr
    have hdf1 := (hf1.differentiableOn one_ne_zero w hw).differentiableAt (hU_open.mem_nhds hw)
    have hdp1 : DifferentiableAt ℝ (deriv p.eval) w := by
      rw [show deriv p.eval = p.derivative.eval from funext fun _ ↦ p.deriv]
      exact p.derivative.differentiableAt
    rw [hev.deriv_eq]
    exact deriv_sub hdf1 hdp1
  have hsub_fd : ∀ u ∈ U, ∀ v ∈ U, firstDividedDiff g u v =
      firstDividedDiff f u v - firstDividedDiff p.eval u v := by
    intro u hu v hv
    by_cases huv : u = v
    · subst huv
      rw [firstDividedDiff_self, firstDividedDiff_self, firstDividedDiff_self, hd1_eq u hu]
    · rw [firstDividedDiff_of_ne _ huv, firstDividedDiff_of_ne _ huv, firstDividedDiff_of_ne _ huv]
      dsimp only [g]; ring
  have hsub_eq : secondDividedDiff f x y z - secondDividedDiff p.eval x y z =
      secondDividedDiff g x y z := by
    by_cases hyz : y = z
    · subst hyz
      by_cases hxy : x = y
      · subst hxy
        rw [secondDividedDiff_self, secondDividedDiff_self, secondDividedDiff_self,
          hd2_eq x (hI_U hx)]; ring
      · rw [secondDividedDiff_eq_right_of_ne _ hxy, secondDividedDiff_eq_right_of_ne _ hxy,
          secondDividedDiff_eq_right_of_ne _ hxy, hd1_eq y (hI_U hy),
          hsub_fd x (hI_U hx) y (hI_U hy)]; ring
    · rw [secondDividedDiff_of_ne _ x hyz, secondDividedDiff_of_ne _ x hyz,
        secondDividedDiff_of_ne _ x hyz, hsub_fd z (hI_U hz) x (hI_U hx),
        hsub_fd y (hI_U hy) x (hI_U hx)]; ring
  rw [hsub_eq, secondDividedDiff_eq_double_integral hU_open hU_conv hg_cd
    (hI_U hx) (hI_U hy) (hI_U hz), ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
    (f := fun u ↦ ∫ v in (0 : ℝ)..u, deriv (deriv g) ((1 - u) * x + (u - v) * y + v * z))
    (a := 0) (b := 1) (fun u hu ↦ ?_) |>.trans (by norm_num)
  rw [uIoc_of_le zero_le_one] at hu
  have hin := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε)
    (f := fun v ↦ deriv (deriv g) ((1 - u) * x + (u - v) * y + v * z))
    (a := 0) (b := u) fun v hv ↦ by
      rw [uIoc_of_le hu.1.le] at hv
      have hwI : (1 - u) * x + (u - v) * y + v * z ∈ Icc a₀ b₀ :=
        simplex_uv_mem (convex_Icc a₀ b₀) hx hy hz hu.1.le hu.2 hv.1.le hv.2
      rw [hd2_eq _ (hI_U hwI), Real.norm_eq_abs, abs_sub_comm]
      exact hp2 _ hwI
  have hu_abs : |u - 0| ≤ 1 := by rw [sub_zero, abs_of_nonneg hu.1.le]; exact hu.2
  exact hin.trans (by nlinarith)

private lemma norm_chainRuleRHS1_sub_le {n : ℕ} {a₀ b₀ : ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U)
    (hI_U : Icc a₀ b₀ ⊆ U) {p : ℝ[X]} {ε : ℝ} (hε : 0 ≤ ε)
    (hp1 : ∀ x ∈ Icc a₀ b₀, |deriv p.eval x - deriv f x| ≤ ε)
    {U₀ γ' : Matrix (Fin n) (Fin n) ℂ} (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam₀ : Fin n → ℝ} (hlam : ∀ i, lam₀ i ∈ Icc a₀ b₀) :
    ‖chainRuleRHS1 f U₀ γ' lam₀ - chainRuleRHS1 p.eval U₀ γ' lam₀‖ ≤
      (n : ℝ) * ε * ‖γ'‖ := by
  have hdiff : chainRuleRHS1 f U₀ γ' lam₀ - chainRuleRHS1 p.eval U₀ γ' lam₀ =
      U₀ * ((((firstDividedDiffMatrix f lam₀).map Complex.ofReal -
        (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal)) ⊙ (U₀ᴴ * γ' * U₀)) * U₀ᴴ := by
    simp only [chainRuleRHS1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    rw [Matrix.sub_apply, Matrix.hadamard_apply, Matrix.hadamard_apply, Matrix.hadamard_apply,
      Matrix.sub_apply, sub_mul]
  rw [hdiff]
  have hdd : ‖(firstDividedDiffMatrix f lam₀).map Complex.ofReal -
      (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal‖ ≤ (n : ℝ) * ε := by
    refine l2_opNorm_le_card_mul_of_entry_le hε fun i j ↦ ?_
    rw [Matrix.sub_apply, map_apply, map_apply, firstDividedDiffMatrix_apply,
      firstDividedDiffMatrix_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_firstDividedDiff_sub_le hU_open hU_conv hf hI_U hp1 (hlam i) (hlam j)
  calc
    _ ≤ ‖(((firstDividedDiffMatrix f lam₀).map Complex.ofReal -
          (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal)) ⊙ (U₀ᴴ * γ' * U₀)‖ :=
      (norm_unitary_conj_le hU₀ _).1
    _ ≤ ‖(firstDividedDiffMatrix f lam₀).map Complex.ofReal -
          (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal‖ * ‖U₀ᴴ * γ' * U₀‖ :=
      Matrix.l2_opNorm_hadamard_le _ _
    _ ≤ ((n : ℝ) * ε) * ‖γ'‖ :=
      mul_le_mul hdd (norm_unitary_conj_le hU₀ γ').2 (norm_nonneg _) (by positivity)
    _ = (n : ℝ) * ε * ‖γ'‖ := by ring

private lemma norm_chainRuleRHS2_sub_le {n : ℕ} {a₀ b₀ : ℝ} {U : Set ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U)
    (hI_U : Icc a₀ b₀ ⊆ U) {p : ℝ[X]} {ε : ℝ} (hε : 0 ≤ ε)
    (hp1 : ∀ x ∈ Icc a₀ b₀, |deriv p.eval x - deriv f x| ≤ ε)
    (hp2 : ∀ x ∈ Icc a₀ b₀, |deriv (deriv p.eval) x - deriv (deriv f) x| ≤ ε)
    {U₀ γ' γ'' : Matrix (Fin n) (Fin n) ℂ} (hU₀ : U₀ ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam₀ : Fin n → ℝ} (hlam : ∀ i, lam₀ i ∈ Icc a₀ b₀) :
    ‖chainRuleRHS2 f U₀ γ' γ'' lam₀ - chainRuleRHS2 p.eval U₀ γ' γ'' lam₀‖ ≤
      (2 * (n : ℝ) ^ 3 * ‖γ'‖ ^ 2 + (n : ℝ) * ‖γ''‖) * ε := by
  let H := U₀ᴴ * γ' * U₀
  let H₂ := U₀ᴴ * γ'' * U₀
  have hH_le : ‖H‖ ≤ ‖γ'‖ := (norm_unitary_conj_le hU₀ γ').2
  have hH₂_le : ‖H₂‖ ≤ ‖γ''‖ := (norm_unitary_conj_le hU₀ γ'').2
  have hH_entry : ∀ i r : Fin n, ‖H i r‖ ≤ ‖γ'‖ := by
    intro i r
    let er : EuclideanSpace ℂ (Fin n) := PiLp.single 2 r (1 : ℂ)
    have h1 : ‖H i r‖ ≤ ‖H.toEuclideanLin er‖ := by
      have heq_ir : H i r = (H.toEuclideanLin er).ofLp i := by
        simp [er, Matrix.toLpLin_apply, Matrix.mulVec_single]
      rw [heq_ir]
      exact PiLp.norm_apply_le (H.toEuclideanLin er) i
    have h2 : ‖H.toEuclideanLin er‖ ≤ ‖H‖ * ‖er‖ := H.l2_opNorm_mulVec er
    have her : ‖er‖ = 1 := by simp [er]
    rw [her, mul_one] at h2
    exact h1.trans (h2.trans hH_le)
  have hcol_le : ∀ r : Fin n,
      ‖Matrix.of fun i j : Fin n ↦ H i r * star (H j r)‖ ≤ (n : ℝ) * ‖γ'‖ ^ 2 := fun r ↦ by
    refine l2_opNorm_le_card_mul_of_entry_le (by positivity) fun i j ↦ ?_
    simp only [of_apply, norm_mul, norm_star, sq]
    exact mul_le_mul (hH_entry i r) (hH_entry j r) (norm_nonneg _) (norm_nonneg _)
  have hdd2_le : ∀ r : Fin n,
      ‖Matrix.of fun i j : Fin n ↦
        ((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ r) -
          secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ r) : ℝ) : ℂ)‖ ≤ (n : ℝ) * ε :=
    fun r ↦ l2_opNorm_le_card_mul_of_entry_le hε fun i j ↦ by
      simp only [of_apply, Complex.norm_real, Real.norm_eq_abs]
      exact abs_secondDividedDiff_sub_le hU_open hU_conv hf hI_U hε hp2 (hlam i) (hlam j) (hlam r)
  have hdd1_le : ‖(firstDividedDiffMatrix f lam₀).map Complex.ofReal -
      (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal‖ ≤ (n : ℝ) * ε := by
    refine l2_opNorm_le_card_mul_of_entry_le hε fun i j ↦ ?_
    rw [Matrix.sub_apply, map_apply, map_apply, firstDividedDiffMatrix_apply,
      firstDividedDiffMatrix_apply, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_firstDividedDiff_sub_le hU_open hU_conv (hf.of_le (by norm_num)) hI_U hp1
      (hlam i) (hlam j)
  have hdiff : chainRuleRHS2 f U₀ γ' γ'' lam₀ - chainRuleRHS2 p.eval U₀ γ' γ'' lam₀ =
      U₀ * ((2 : ℂ) • ∑ r : Fin n,
          (Matrix.of fun i j ↦
            ((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ r) -
              secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ r) : ℝ) : ℂ)) ⊙
            (Matrix.of fun i j ↦ H i r * star (H j r)) +
        (((firstDividedDiffMatrix f lam₀).map Complex.ofReal -
          (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal) ⊙ H₂)) * U₀ᴴ := by
    simp only [chainRuleRHS2]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.sum_apply, Matrix.sum_apply,
      Matrix.hadamard_apply, Matrix.hadamard_apply, Matrix.hadamard_apply, Matrix.sub_apply,
      map_apply, map_apply]
    simp only [Matrix.hadamard_apply, of_apply, Complex.ofReal_sub, smul_eq_mul,
      Finset.mul_sum, H, H₂]
    have hsum_eq : (∑ x : Fin n,
          2 * ((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ x) : ℂ) * (H i x * star (H j x)))) -
          ∑ x : Fin n,
            2 * ((secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ x) : ℂ) *
              (H i x * star (H j x))) =
        ∑ x : Fin n, 2 * (((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ x) : ℂ) -
          (secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ x) : ℂ)) *
          (H i x * star (H j x))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    calc
      _ = ((∑ x : Fin n,
            2 * ((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ x) : ℂ) * (H i x * star (H j x)))) -
            ∑ x : Fin n,
              2 * ((secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ x) : ℂ) *
                (H i x * star (H j x)))) +
          ((firstDividedDiffMatrix f lam₀ i j : ℂ) * H₂ i j -
            (firstDividedDiffMatrix p.eval lam₀ i j : ℂ) * H₂ i j) := by ring
      _ = _ := by rw [hsum_eq]; ring
  rw [hdiff]
  refine (norm_unitary_conj_le hU₀ _).1.trans ?_
  refine (norm_add_le _ _).trans ?_
  have hpart1 : ‖(2 : ℂ) • ∑ r : Fin n,
      (Matrix.of fun i j ↦
        ((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ r) -
          secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ r) : ℝ) : ℂ)) ⊙
        (Matrix.of fun i j ↦ H i r * star (H j r))‖ ≤ 2 * (n : ℝ) ^ 3 * ‖γ'‖ ^ 2 * ε := by
    rw [norm_smul, Complex.norm_ofNat]
    have hsum_le : ‖∑ r : Fin n,
        (Matrix.of fun i j ↦
          ((secondDividedDiff f (lam₀ i) (lam₀ j) (lam₀ r) -
            secondDividedDiff p.eval (lam₀ i) (lam₀ j) (lam₀ r) : ℝ) : ℂ)) ⊙
          (Matrix.of fun i j ↦ H i r * star (H j r))‖ ≤
        ∑ _r : Fin n, ((n : ℝ) * ε) * ((n : ℝ) * ‖γ'‖ ^ 2) :=
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun r _ ↦
        (Matrix.l2_opNorm_hadamard_le _ _).trans
          (mul_le_mul (hdd2_le r) (hcol_le r) (norm_nonneg _) (by positivity))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    linarith [mul_le_mul_of_nonneg_left hsum_le (by norm_num : (0 : ℝ) ≤ 2)]
  have hpart2 : ‖((firstDividedDiffMatrix f lam₀).map Complex.ofReal -
      (firstDividedDiffMatrix p.eval lam₀).map Complex.ofReal) ⊙ H₂‖ ≤
      (n : ℝ) * ‖γ''‖ * ε := by
    calc
      _ ≤ ((n : ℝ) * ε) * ‖γ''‖ :=
        (Matrix.l2_opNorm_hadamard_le _ _).trans
          (mul_le_mul hdd1_le hH₂_le (norm_nonneg _) (by positivity))
      _ = (n : ℝ) * ‖γ''‖ * ε := by ring
  linarith

private lemma exists_compact_interval_spectrum_subset {n : ℕ} [NeZero n]
    {U : Set ℝ} (hU_conv : Convex ℝ U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ_cont : ContinuousOn γ (Ioo c d))
    (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ U)
    {t₀ δ : ℝ} (hδ : 0 < δ) (hK : Icc (t₀ - δ) (t₀ + δ) ⊆ Ioo c d) :
    ∃ a₀ b₀ : ℝ, a₀ ≤ b₀ ∧ Icc a₀ b₀ ⊆ U ∧
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), spectrum ℝ (γ t) ⊆ Icc a₀ b₀ := by
  let K : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
  have ht₀K : t₀ ∈ K := ⟨by linarith, by linarith⟩
  let γH : K → {A : Matrix (Fin n) (Fin n) ℂ // A.IsHermitian} :=
    fun t ↦ ⟨γ t.1, hγ_herm t.1 (hK t.2)⟩
  have hγH_cont : Continuous γH :=
    Continuous.subtype_mk (continuousOn_iff_continuous_domRestrict.mp (hγ_cont.mono hK)) _
  let eigMap : K → Fin n → ℝ := fun t ↦ (γH t).2.eigenvalues
  have heig_cont : Continuous eigMap := Matrix.continuous_eigenvalues.comp hγH_cont
  have : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let S : Set ℝ := ⋃ i : Fin n, Set.range fun t : K ↦ eigMap t i
  have hS_comp : IsCompact S :=
    isCompact_iUnion fun i ↦ isCompact_range ((continuous_apply i).comp heig_cont)
  have hS_ne : S.Nonempty := ⟨eigMap ⟨t₀, ht₀K⟩ 0, Set.mem_iUnion.mpr ⟨0, ⟨⟨t₀, ht₀K⟩, rfl⟩⟩⟩
  have hS_sub : S ⊆ U := by
    rintro x hx
    obtain ⟨i, ⟨t, rfl⟩⟩ := Set.mem_iUnion.mp hx
    exact hγ_spec t.1 (hK t.2) ((γH t).2.eigenvalues_mem_spectrum_real i)
  let a₀ := sInf S
  let b₀ := sSup S
  have ha₀_mem : a₀ ∈ U := hS_sub (hS_comp.sInf_mem hS_ne)
  have hb₀_mem : b₀ ∈ U := hS_sub (hS_comp.sSup_mem hS_ne)
  obtain ⟨y, hy⟩ := hS_ne
  refine ⟨a₀, b₀, (csInf_le hS_comp.bddBelow hy).trans (le_csSup hS_comp.bddAbove hy),
    hU_conv.ordConnected.out ha₀_mem hb₀_mem, ?_⟩
  intro t ht x hx
  rw [(hγ_herm t (hK ht)).spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  have hxS : (γH ⟨t, ht⟩).2.eigenvalues i ∈ S := Set.mem_iUnion.mpr ⟨i, ⟨⟨t, ht⟩, rfl⟩⟩
  exact ⟨csInf_le hS_comp.bddBelow hxS, le_csSup hS_comp.bddAbove hxS⟩

private lemma hasDerivAt_and_continuousAt_cfc_comp_one {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ : ContDiffOn ℝ 1 γ (Ioo c d))
    (hγ_herm : ∀ s ∈ Ioo c d, (γ s).IsHermitian)
    (hγ_spec : ∀ s ∈ Ioo c d, spectrum ℝ (γ s) ⊆ U)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ s ∈ Ioo c d, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ s ∈ Ioo c d, γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) :
    HasDerivAt (fun s ↦ cfc f (γ s)) (chainRuleRHS1 f (Umat t₀) (deriv γ t₀) (lam t₀)) t₀ ∧
      ContinuousAt (fun s ↦ chainRuleRHS1 f (Umat s) (deriv γ s) (lam s)) t₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, ?_⟩
    · rw [show (fun s : ℝ ↦ cfc f (γ s)) = fun _ ↦ 0 by ext _ i; exact Fin.elim0 i,
        Subsingleton.elim (chainRuleRHS1 f (Umat t₀) (deriv γ t₀) (lam t₀)) 0]
      exact hasDerivAt_const t₀ 0
    · rw [show (fun s : ℝ ↦ chainRuleRHS1 f (Umat s) (deriv γ s) (lam s)) = fun _ ↦ 0 by
        ext _ i; exact Fin.elim0 i]
      exact continuousAt_const
  · have : NeZero n := ⟨hn.ne'⟩
    let δ : ℝ := min (t₀ - c) (d - t₀) / 2
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    let K : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
    let J : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
    have ht₀J : t₀ ∈ J := ⟨by linarith, by linarith⟩
    have hK_sub : K ⊆ Ioo c d := by
      intro s hs
      have h1 : δ ≤ (t₀ - c) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : δ ≤ (d - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨a₀, b₀, hab, hI_U, hspec_I⟩ :=
      exists_compact_interval_spectrum_subset hU_conv hγ.continuousOn hγ_herm hγ_spec
        hδ hK_sub
    have hlam_mem : ∀ s ∈ K, ∀ i : Fin n, lam s i ∈ Icc a₀ b₀ := fun s hs i ↦
      hspec_I s hs ((hdiag s (hK_sub hs) ▸ spectrum_unitary_diagonal (hUmat s (hK_sub hs))
        (lam s)) ▸ ⟨i, rfl⟩)
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
      ((hγ.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hK_sub).norm).bddAbove
    choose p hp0 hp1 using fun k : ℕ ↦
      exists_poly_approx_contDiffOn_one hab hU_open hf hI_U (ε := 1 / (k + 1 : ℝ)) (by positivity)
    have hunif0 : TendstoUniformlyOn (fun k s ↦ cfc (p k).eval (γ s))
        (fun s ↦ cfc f (γ s)) atTop J := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      filter_upwards [eventually_ge_atTop N] with k hk s hs
      have hsK : s ∈ K := Ioo_subset_Icc_self hs
      have hsI : s ∈ Ioo c d := hK_sub hsK
      rw [dist_eq_norm, hdiag s hsI, cfc_unitary_diagonal (hUmat s hsI) (lam s) f,
        cfc_unitary_diagonal (hUmat s hsI) (lam s) (p k).eval,
        ← Matrix.sub_mul, ← Matrix.mul_sub]
      have hdiag_sub : (diagonal fun i ↦ (f (lam s i) : ℂ)) -
            diagonal (fun i ↦ (((p k).eval (lam s i) : ℝ) : ℂ)) =
          diagonal fun i ↦ ((f (lam s i) - (p k).eval (lam s i) : ℝ) : ℂ) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag_sub]
      have hle : ‖Umat s * diagonal (fun i ↦
            ((f (lam s i) - (p k).eval (lam s i) : ℝ) : ℂ)) * (Umat s)ᴴ‖ ≤ 1 / (k + 1 : ℝ) := by
        refine (norm_unitary_conj_le (hUmat s hsI) _).1.trans ?_
        rw [l2_opNorm_diagonal]
        refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
        rw [Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
        exact (hp0 k _ (hlam_mem s hsK i)).le
      refine lt_of_le_of_lt hle ?_
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [(div_lt_iff₀ hε).mp hN, (Nat.cast_le.mpr hk : (N : ℝ) ≤ k)]
    have hunif1 : TendstoUniformlyOn
        (fun k s ↦ chainRuleRHS1 (p k).eval (Umat s) (deriv γ s) (lam s))
        (fun s ↦ chainRuleRHS1 f (Umat s) (deriv γ s) (lam s)) atTop J := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let C₁ : ℝ := (n : ℝ) * max M₁ 1 + 1
      obtain ⟨N, hN⟩ := exists_nat_gt (C₁ / ε)
      filter_upwards [eventually_ge_atTop N] with k hk s hs
      have hsK : s ∈ K := Ioo_subset_Icc_self hs
      rw [dist_eq_norm]
      have hle := (norm_chainRuleRHS1_sub_le hU_open hU_conv hf hI_U (by positivity)
        (fun x hx ↦ (hp1 k x hx).le) (hUmat s (hK_sub hsK)) (hlam_mem s hsK)).trans
        (mul_le_mul_of_nonneg_left ((hM₁ ⟨s, hsK, rfl⟩).trans (le_max_left _ 1)) (by positivity))
      have hk_lt : C₁ * (1 / (k + 1 : ℝ)) < ε := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hε).mp hN, (Nat.cast_le.mpr hk : (N : ℝ) ≤ k)]
      refine lt_of_le_of_lt (hle.trans ?_) hk_lt
      dsimp only [C₁]
      nlinarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
    have hd_main := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif1
      (Eventually.of_forall fun k s hs ↦
        deriv_cfc_polynomial hγ hγ_herm hUmat hdiag (p k) (hK_sub (Ioo_subset_Icc_self hs)))
      (fun s hs ↦ hunif0.tendsto_at hs) ht₀J
    have hcont_J : ContinuousOn (fun s ↦ chainRuleRHS1 f (Umat s) (deriv γ s) (lam s)) J := by
      refine hunif1.continuousOn ((Eventually.of_forall fun k ↦ ?_).frequently)
      refine ((contDiffOn_aeval_matrix hγ (p k)).continuousOn_deriv_of_isOpen isOpen_Ioo
        le_rfl |>.mono (Ioo_subset_Icc_self.trans hK_sub)).congr fun s hs ↦ ?_
      have hsI : s ∈ Ioo c d := hK_sub (Ioo_subset_Icc_self hs)
      have heq_s : (fun u ↦ cfc (p k).eval (γ u)) =ᶠ[𝓝 s] fun u ↦ aeval (γ u) (p k) := by
        filter_upwards [isOpen_Ioo.mem_nhds hsI] with u hu using
          cfc_polynomial (p k) (γ u) (hγ_herm u hu).isSelfAdjoint
      rw [← heq_s.deriv_eq, (deriv_cfc_polynomial hγ hγ_herm hUmat hdiag (p k) hsI).deriv]
    exact ⟨hd_main, (hcont_J t₀ ht₀J).continuousAt (isOpen_Ioo.mem_nhds ht₀J)⟩

/-- **First matrix chain rule (`ContDiffOn` part)**: if `f` is `C¹` on an open convex set `U ⊆ ℝ`
and `γ : ℝ → Matrix (Fin n) (Fin n) ℂ` is a `C¹` Hermitian path on `(c, d)` whose spectrum stays in
`U`, then `t ↦ cfc f (γ t)` is `C¹` on `(c, d)`. -/
theorem contDiffOn_one_cfc_comp {n : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ : ContDiffOn ℝ 1 γ (Ioo c d))
    (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ U) :
    ContDiffOn ℝ 1 (fun t ↦ cfc f (γ t)) (Ioo c d) := by
  classical
  let Umat : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦
    if ht : t ∈ Ioo c d then (hγ_herm t ht).eigenvectorUnitary else 1
  let lam : ℝ → Fin n → ℝ := fun t ↦
    if ht : t ∈ Ioo c d then (hγ_herm t ht).eigenvalues else 0
  have hUmat : ∀ t ∈ Ioo c d, Umat t ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := fun t ht ↦ by
    simp only [Umat, ht, ↓reduceDIte]; exact (hγ_herm t ht).eigenvectorUnitary.2
  have hdiag : ∀ t ∈ Ioo c d, γ t = Umat t * diagonal (fun i ↦ (lam t i : ℂ)) * (Umat t)ᴴ :=
    fun t ht ↦ by simp only [Umat, lam, ht, ↓reduceDIte]; exact (hγ_herm t ht).spectral_theorem
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hasDerivAt_and_continuousAt_cfc_comp_one hU_open hU_conv hf hγ hγ_herm
    hγ_spec hUmat hdiag ht).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact ContinuousOn.congr (f := fun t ↦ chainRuleRHS1 f (Umat t) (deriv γ t) (lam t))
    (fun t ht ↦ (hasDerivAt_and_continuousAt_cfc_comp_one hU_open hU_conv hf hγ hγ_herm
      hγ_spec hUmat hdiag ht).2.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_and_continuousAt_cfc_comp_one hU_open hU_conv hf hγ hγ_herm
      hγ_spec hUmat hdiag ht).1.deriv)

/-- **First matrix chain rule (Daleckii–Krein derivative formula)**: for a `C¹` function `f` on an
open convex set `U ⊆ ℝ` and a `C¹` Hermitian path `γ(t) = U(t) diag(λ(t)) U(t)ᴴ` on `(c, d)` with
`spectrum ℝ (γ t) ⊆ U`, the derivative of `s ↦ cfc f (γ s)` at `t ∈ (c, d)` is
`U(t) ([Δf(λ_i(t), λ_j(t))] ⊙ (U(t)ᴴ γ'(t) U(t))) U(t)ᴴ`. -/
theorem deriv_cfc_comp {n : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ : ContDiffOn ℝ 1 γ (Ioo c d))
    (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ U)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ t ∈ Ioo c d, Umat t ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ t ∈ Ioo c d, γ t = Umat t * diagonal (fun i ↦ (lam t i : ℂ)) * (Umat t)ᴴ)
    {t : ℝ} (ht : t ∈ Ioo c d) :
    deriv (fun s ↦ cfc f (γ s)) t =
      Umat t * ((firstDividedDiffMatrix f (lam t)).map Complex.ofReal ⊙
        ((Umat t)ᴴ * deriv γ t * Umat t)) * (Umat t)ᴴ :=
  (hasDerivAt_and_continuousAt_cfc_comp_one hU_open hU_conv hf hγ hγ_herm hγ_spec
    hUmat hdiag ht).1.deriv

/-- Open-interval `(a, b)` specialization of `contDiffOn_one_cfc_comp`. -/
theorem contDiffOn_one_cfc_comp_Ioo {n : ℕ} {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo a b)) {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo c d)) (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ Ioo a b) :
    ContDiffOn ℝ 1 (fun t ↦ cfc f (γ t)) (Ioo c d) :=
  contDiffOn_one_cfc_comp isOpen_Ioo (convex_Ioo a b) hf hγ hγ_herm hγ_spec

/-- Open-interval `(a, b)` specialization of `deriv_cfc_comp`. -/
theorem deriv_cfc_comp_Ioo {n : ℕ} {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Ioo a b)) {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 1 γ (Ioo c d)) (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ Ioo a b)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ t ∈ Ioo c d, Umat t ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ t ∈ Ioo c d, γ t = Umat t * diagonal (fun i ↦ (lam t i : ℂ)) * (Umat t)ᴴ)
    {t : ℝ} (ht : t ∈ Ioo c d) :
    deriv (fun s ↦ cfc f (γ s)) t =
      Umat t * ((firstDividedDiffMatrix f (lam t)).map Complex.ofReal ⊙
        ((Umat t)ᴴ * deriv γ t * Umat t)) * (Umat t)ᴴ :=
  deriv_cfc_comp isOpen_Ioo (convex_Ioo a b) hf hγ hγ_herm hγ_spec hUmat hdiag ht

private lemma hasDerivAt_and_continuousAt_cfc_comp_two {n : ℕ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ : ContDiffOn ℝ 2 γ (Ioo c d))
    (hγ_herm : ∀ s ∈ Ioo c d, (γ s).IsHermitian)
    (hγ_spec : ∀ s ∈ Ioo c d, spectrum ℝ (γ s) ⊆ U)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ s ∈ Ioo c d, Umat s ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ s ∈ Ioo c d, γ s = Umat s * diagonal (fun i ↦ (lam s i : ℂ)) * (Umat s)ᴴ)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo c d) :
    HasDerivAt (deriv (fun s ↦ cfc f (γ s)))
        (chainRuleRHS2 f (Umat t₀) (deriv γ t₀) (deriv (deriv γ) t₀) (lam t₀)) t₀ ∧
      ContinuousAt
        (fun s ↦ chainRuleRHS2 f (Umat s) (deriv γ s) (deriv (deriv γ) s) (lam s)) t₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨?_, ?_⟩
    · rw [show deriv (fun s : ℝ ↦ cfc f (γ s)) = fun _ ↦ 0 by ext _ i; exact Fin.elim0 i,
        Subsingleton.elim (chainRuleRHS2 f (Umat t₀) (deriv γ t₀) (deriv (deriv γ) t₀) (lam t₀)) 0]
      exact hasDerivAt_const t₀ 0
    · rw [show (fun s : ℝ ↦ chainRuleRHS2 f (Umat s) (deriv γ s) (deriv (deriv γ) s) (lam s)) =
        fun _ ↦ 0 by ext _ i; exact Fin.elim0 i]
      exact continuousAt_const
  · have : NeZero n := ⟨hn.ne'⟩
    have hf1 : ContDiffOn ℝ 1 f U := hf.of_le (by norm_num)
    have hγ1 : ContDiffOn ℝ 1 γ (Ioo c d) := hγ.of_le (by norm_num)
    let δ : ℝ := min (t₀ - c) (d - t₀) / 2
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.mpr ht₀.1) (sub_pos.mpr ht₀.2))
    let K : Set ℝ := Icc (t₀ - δ) (t₀ + δ)
    let J : Set ℝ := Ioo (t₀ - δ) (t₀ + δ)
    have ht₀J : t₀ ∈ J := ⟨by linarith, by linarith⟩
    have hK_sub : K ⊆ Ioo c d := by
      intro s hs
      have h1 : δ ≤ (t₀ - c) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      have h2 : δ ≤ (d - t₀) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨a₀, b₀, hab, hI_U, hspec_I⟩ :=
      exists_compact_interval_spectrum_subset hU_conv hγ1.continuousOn hγ_herm hγ_spec
        hδ hK_sub
    have hlam_mem : ∀ s ∈ K, ∀ i : Fin n, lam s i ∈ Icc a₀ b₀ := fun s hs i ↦
      hspec_I s hs ((hdiag s (hK_sub hs) ▸ spectrum_unitary_diagonal (hUmat s (hK_sub hs))
        (lam s)) ▸ ⟨i, rfl⟩)
    have hγ'_cd : ContDiffOn ℝ 1 (deriv γ) (Ioo c d) :=
      hγ.deriv_of_isOpen isOpen_Ioo (by norm_num)
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn
      (hγ'_cd.continuousOn.mono hK_sub).norm).bddAbove
    obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn
      ((hγ'_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hK_sub).norm).bddAbove
    let B₁ : ℝ := max M₁ 1
    let B₂ : ℝ := max M₂ 1
    choose p hp0 hp1 hp2 using fun k : ℕ ↦
      exists_poly_approx_contDiffOn_two hab hU_open hf hI_U (ε := 1 / (k + 1 : ℝ)) (by positivity)
    have hpt1 : ∀ s ∈ J,
        Tendsto (fun k ↦ deriv (fun u ↦ cfc (p k).eval (γ u)) s) atTop
          (𝓝 (deriv (fun u ↦ cfc f (γ u)) s)) := by
      intro s hs
      have hsK : s ∈ K := Ioo_subset_Icc_self hs
      have hsI : s ∈ Ioo c d := hK_sub hsK
      rw [deriv_cfc_comp hU_open hU_conv hf1 hγ1 hγ_herm hγ_spec hUmat hdiag hsI]
      simp_rw [show ∀ k : ℕ, deriv (fun u ↦ cfc (p k).eval (γ u)) s =
        chainRuleRHS1 (p k).eval (Umat s) (deriv γ s) (lam s) from fun k ↦
          (deriv_cfc_polynomial hγ1 hγ_herm hUmat hdiag (p k) hsI).deriv]
      rw [Metric.tendsto_atTop]
      intro ε hε
      let C₁ : ℝ := (n : ℝ) * B₁ + 1
      obtain ⟨N, hN⟩ := exists_nat_gt (C₁ / ε)
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_comm, dist_eq_norm]
      have hle := (norm_chainRuleRHS1_sub_le hU_open hU_conv hf1 hI_U (by positivity)
        (fun x hx ↦ (hp1 k x hx).le) (hUmat s hsI) (hlam_mem s hsK)).trans
        (mul_le_mul_of_nonneg_left ((hM₁ ⟨s, hsK, rfl⟩).trans (le_max_left _ 1)) (by positivity))
      have hk_lt : C₁ * (1 / (k + 1 : ℝ)) < ε := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hε).mp hN, (Nat.cast_le.mpr hk : (N : ℝ) ≤ k)]
      refine lt_of_le_of_lt (hle.trans ?_) hk_lt
      dsimp only [C₁, B₁]
      nlinarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
    have hunif2 : TendstoUniformlyOn
        (fun k s ↦ chainRuleRHS2 (p k).eval (Umat s) (deriv γ s) (deriv (deriv γ) s) (lam s))
        (fun s ↦ chainRuleRHS2 f (Umat s) (deriv γ s) (deriv (deriv γ) s) (lam s)) atTop J := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      let C₂ : ℝ := 2 * (n : ℝ) ^ 3 * B₁ ^ 2 + (n : ℝ) * B₂ + 1
      obtain ⟨N, hN⟩ := exists_nat_gt (C₂ / ε)
      filter_upwards [eventually_ge_atTop N] with k hk s hs
      have hsK : s ∈ K := Ioo_subset_Icc_self hs
      have hsI : s ∈ Ioo c d := hK_sub hsK
      rw [dist_eq_norm]
      have hle := norm_chainRuleRHS2_sub_le (γ' := deriv γ s) (γ'' := deriv (deriv γ) s)
        hU_open hU_conv hf hI_U (by positivity)
        (fun x hx ↦ (hp1 k x hx).le) (fun x hx ↦ (hp2 k x hx).le)
        (hUmat s hsI) (hlam_mem s hsK)
      have hγ's : ‖deriv γ s‖ ^ 2 ≤ B₁ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((hM₁ ⟨s, hsK, rfl⟩).trans (le_max_left _ 1)) 2
      have hγ''s : ‖deriv (deriv γ) s‖ ≤ B₂ := (hM₂ ⟨s, hsK, rfl⟩).trans (le_max_left _ 1)
      have hcoef : 2 * (n : ℝ) ^ 3 * ‖deriv γ s‖ ^ 2 + (n : ℝ) * ‖deriv (deriv γ) s‖ ≤ C₂ := by
        dsimp only [C₂]; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n),
          (pow_nonneg (Nat.cast_nonneg n) 3 : (0 : ℝ) ≤ (n : ℝ) ^ 3)]
      have hk_lt : C₂ * (1 / (k + 1 : ℝ)) < ε := by
        rw [mul_one_div, div_lt_iff₀ (by positivity)]
        nlinarith [(div_lt_iff₀ hε).mp hN, (Nat.cast_le.mpr hk : (N : ℝ) ≤ k)]
      exact lt_of_le_of_lt (hle.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))) hk_lt
    have hd_main := hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo hunif2
      (Eventually.of_forall fun k s hs ↦
        deriv_deriv_cfc_polynomial hγ hγ_herm hUmat hdiag (p k) (hK_sub (Ioo_subset_Icc_self hs)))
      hpt1 ht₀J
    have hcont_J : ContinuousOn
        (fun s ↦ chainRuleRHS2 f (Umat s) (deriv γ s) (deriv (deriv γ) s) (lam s)) J := by
      refine hunif2.continuousOn ((Eventually.of_forall fun k ↦ ?_).frequently)
      have haev_cd2 : ContDiffOn ℝ 2 (fun s ↦ aeval (γ s) (p k)) (Ioo c d) :=
        contDiffOn_aeval_matrix hγ (p k)
      have haev_d2_cont : ContinuousOn (deriv (deriv (fun s ↦ aeval (γ s) (p k)))) J :=
        ((haev_cd2.deriv_of_isOpen isOpen_Ioo (by norm_num)).continuousOn_deriv_of_isOpen
          isOpen_Ioo le_rfl).mono (Ioo_subset_Icc_self.trans hK_sub)
      refine haev_d2_cont.congr fun s hs ↦ ?_
      have hsI : s ∈ Ioo c d := hK_sub (Ioo_subset_Icc_self hs)
      have heq_d1 : deriv (fun u ↦ cfc (p k).eval (γ u)) =ᶠ[𝓝 s]
          deriv (fun u ↦ aeval (γ u) (p k)) := by
        filter_upwards [isOpen_Ioo.mem_nhds hsI] with w hw
        have heq_w : (fun u ↦ cfc (p k).eval (γ u)) =ᶠ[𝓝 w] fun u ↦ aeval (γ u) (p k) := by
          filter_upwards [isOpen_Ioo.mem_nhds hw] with u hu using
            cfc_polynomial (p k) (γ u) (hγ_herm u hu).isSelfAdjoint
        exact heq_w.deriv_eq
      rw [← heq_d1.deriv_eq,
        (deriv_deriv_cfc_polynomial hγ hγ_herm hUmat hdiag (p k) hsI).deriv]
    exact ⟨hd_main, (hcont_J t₀ ht₀J).continuousAt (isOpen_Ioo.mem_nhds ht₀J)⟩

/-- **Second matrix chain rule (`ContDiffOn` part)**: if `f` is `C²` on an open convex set `U ⊆ ℝ`
and `γ : ℝ → Matrix (Fin n) (Fin n) ℂ` is a `C²` Hermitian path on `(c, d)` whose spectrum stays in
`U`, then `t ↦ cfc f (γ t)` is `C²` on `(c, d)`. -/
theorem contDiffOn_two_cfc_comp {n : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ : ContDiffOn ℝ 2 γ (Ioo c d))
    (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ U) :
    ContDiffOn ℝ 2 (fun t ↦ cfc f (γ t)) (Ioo c d) := by
  classical
  let Umat : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t ↦
    if ht : t ∈ Ioo c d then (hγ_herm t ht).eigenvectorUnitary else 1
  let lam : ℝ → Fin n → ℝ := fun t ↦
    if ht : t ∈ Ioo c d then (hγ_herm t ht).eigenvalues else 0
  have hUmat : ∀ t ∈ Ioo c d, Umat t ∈ unitary (Matrix (Fin n) (Fin n) ℂ) := fun t ht ↦ by
    simp only [Umat, ht, ↓reduceDIte]; exact (hγ_herm t ht).eigenvectorUnitary.2
  have hdiag : ∀ t ∈ Ioo c d, γ t = Umat t * diagonal (fun i ↦ (lam t i : ℂ)) * (Umat t)ᴴ :=
    fun t ht ↦ by simp only [Umat, lam, ht, ↓reduceDIte]; exact (hγ_herm t ht).spectral_theorem
  have hcd1 := contDiffOn_one_cfc_comp hU_open hU_conv (hf.of_le (by norm_num))
    (hγ.of_le (by norm_num)) hγ_herm hγ_spec
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨hcd1.differentiableOn one_ne_zero, by simp, ?_⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  refine ⟨fun t ht ↦ (hasDerivAt_and_continuousAt_cfc_comp_two hU_open hU_conv hf hγ hγ_herm
    hγ_spec hUmat hdiag ht).1.differentiableAt.differentiableWithinAt, by simp, ?_⟩
  rw [contDiffOn_zero]
  exact ContinuousOn.congr
    (f := fun t ↦ chainRuleRHS2 f (Umat t) (deriv γ t) (deriv (deriv γ) t) (lam t))
    (fun t ht ↦ (hasDerivAt_and_continuousAt_cfc_comp_two hU_open hU_conv hf hγ hγ_herm
      hγ_spec hUmat hdiag ht).2.continuousWithinAt)
    (fun t ht ↦ (hasDerivAt_and_continuousAt_cfc_comp_two hU_open hU_conv hf hγ hγ_herm
      hγ_spec hUmat hdiag ht).1.deriv)

/-- **Second matrix chain rule (second-derivative formula)**: for a `C²` function `f` on an open
convex set `U ⊆ ℝ` and a `C²` Hermitian path `γ(t) = U(t) diag(λ(t)) U(t)ᴴ` on `(c, d)` with
`spectrum ℝ (γ t) ⊆ U`, the second derivative of `s ↦ cfc f (γ s)` at `t ∈ (c, d)` is expressed in
terms of second divided differences weighted by the columns `c_k(t)` of `U(t)ᴴ γ'(t) U(t)` and
first divided differences weighted by `U(t)ᴴ γ''(t) U(t)`. -/
theorem deriv_deriv_cfc_comp {n : ℕ} {U : Set ℝ} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f U) {c d : ℝ}
    {γ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hγ : ContDiffOn ℝ 2 γ (Ioo c d))
    (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ U)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ t ∈ Ioo c d, Umat t ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ t ∈ Ioo c d, γ t = Umat t * diagonal (fun i ↦ (lam t i : ℂ)) * (Umat t)ᴴ)
    {t : ℝ} (ht : t ∈ Ioo c d) :
    let cCol : Fin n → Fin n → ℂ := fun k i ↦ ((Umat t)ᴴ * deriv γ t * Umat t) i k
    deriv (deriv (fun s ↦ cfc f (γ s))) t =
      Umat t * ((2 : ℂ) • ∑ k : Fin n,
          (Matrix.of fun i j ↦ (secondDividedDiff f (lam t i) (lam t j) (lam t k) : ℂ)) ⊙
            (Matrix.of fun i j ↦ cCol k i * star (cCol k j)) +
        (firstDividedDiffMatrix f (lam t)).map Complex.ofReal ⊙
          ((Umat t)ᴴ * deriv (deriv γ) t * Umat t)) * (Umat t)ᴴ :=
  (hasDerivAt_and_continuousAt_cfc_comp_two hU_open hU_conv hf hγ hγ_herm hγ_spec
    hUmat hdiag ht).1.deriv

/-- Open-interval `(a, b)` specialization of `contDiffOn_two_cfc_comp`. -/
theorem contDiffOn_two_cfc_comp_Ioo {n : ℕ} {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo c d)) (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ Ioo a b) :
    ContDiffOn ℝ 2 (fun t ↦ cfc f (γ t)) (Ioo c d) :=
  contDiffOn_two_cfc_comp isOpen_Ioo (convex_Ioo a b) hf hγ hγ_herm hγ_spec

/-- Open-interval `(a, b)` specialization of `deriv_deriv_cfc_comp`. -/
theorem deriv_deriv_cfc_comp_Ioo {n : ℕ} {a b c d : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Ioo a b)) {γ : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hγ : ContDiffOn ℝ 2 γ (Ioo c d)) (hγ_herm : ∀ t ∈ Ioo c d, (γ t).IsHermitian)
    (hγ_spec : ∀ t ∈ Ioo c d, spectrum ℝ (γ t) ⊆ Ioo a b)
    {Umat : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hUmat : ∀ t ∈ Ioo c d, Umat t ∈ unitary (Matrix (Fin n) (Fin n) ℂ))
    {lam : ℝ → Fin n → ℝ}
    (hdiag : ∀ t ∈ Ioo c d, γ t = Umat t * diagonal (fun i ↦ (lam t i : ℂ)) * (Umat t)ᴴ)
    {t : ℝ} (ht : t ∈ Ioo c d) :
    let cCol : Fin n → Fin n → ℂ := fun k i ↦ ((Umat t)ᴴ * deriv γ t * Umat t) i k
    deriv (deriv (fun s ↦ cfc f (γ s))) t =
      Umat t * ((2 : ℂ) • ∑ k : Fin n,
          (Matrix.of fun i j ↦ (secondDividedDiff f (lam t i) (lam t j) (lam t k) : ℂ)) ⊙
            (Matrix.of fun i j ↦ cCol k i * star (cCol k j)) +
        (firstDividedDiffMatrix f (lam t)).map Complex.ofReal ⊙
          ((Umat t)ᴴ * deriv (deriv γ) t * Umat t)) * (Umat t)ᴴ :=
  deriv_deriv_cfc_comp isOpen_Ioo (convex_Ioo a b) hf hγ hγ_herm hγ_spec hUmat hdiag ht

end MatrixChainRule

end OperatorMonotone

end Papers.arxiv_2510_00121
