module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sho Sonoda, Kazumi Kasaura, Yuma Mizuno,
   Kei Tsukamoto, Naoto Onda, "Lean Formalization of Generalization Error Bound by Rademacher
   Complexity and Dudley's Entropy Integral", arXiv:2503.19605 (v5),
   https://arxiv.org/abs/2503.19605. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_19605.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Empirical $L^2$ Seminorm, Pseudometric, and Sample-Restricted Function Space

Defines the sample-dependent empirical $L^2(S)$ seminorm `empiricalNorm`, the induced empirical
pseudometric `empiricalDist`, the isometric sample evaluation embedding `empiricalEvalVec` into
`EuclideanSpace ℝ (Fin n)`, the sample-restricted function space `EmpiricalFunctionSpace F S`, and
the Cauchy–Schwarz Rademacher average bound `abs_rademacher_avg_le_empiricalNorm`.

## Main declarations

- `Papers.«arxiv-2503.19605».empiricalNorm`: empirical $L^2(S)$ seminorm
  $\|g\|_S = \sqrt{n^{-1}\sum_{k=1}^n g(S_k)^2}$.
- `Papers.«arxiv-2503.19605».empiricalDist`: empirical $L^2(S)$ pseudometric $\|g_1 - g_2\|_S$.
- `Papers.«arxiv-2503.19605».empiricalEvalVec`: normalized evaluation map
  $g \mapsto (n^{-1/2} g(S_k))_{k=1}^n \in \mathbb{R}^n$.
- `Papers.«arxiv-2503.19605».EmpiricalFunctionSpace`: subtype of `EuclideanSpace ℝ (Fin n)`
  formed by sample evaluations $\{F_i : i \in \iota\}$.
- `Papers.«arxiv-2503.19605».abs_rademacher_avg_le_empiricalNorm`: Cauchy–Schwarz bound
  $|n^{-1} \sum_{k=1}^n \sigma_k g(S_k)| \le \|g\|_S$.

## Source correspondence

Corresponds to `main-itp2026camera.tex` (Section 6, "Empirical pseudo-metric
and covering numbers").
-/

public section

noncomputable section

open scoped BigOperators

namespace Papers.arxiv_2503_19605

/-- Empirical $L^2(S)$ seminorm $\sqrt{n^{-1} \sum_{k=1}^n g(S_k)^2}$. -/
@[expose] def empiricalNorm {α : Type*} {n : ℕ} (S : Fin n → α) (g : α → ℝ) : ℝ :=
  √((n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2)

/-- Definitional expansion of `empiricalNorm`. -/
lemma empiricalNorm_def {α : Type*} {n : ℕ} (S : Fin n → α) (g : α → ℝ) :
    empiricalNorm S g = √((n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2) := rfl

/-- Nonnegativity of `empiricalNorm`. -/
theorem empiricalNorm_nonneg {α : Type*} {n : ℕ} (S : Fin n → α) (g : α → ℝ) :
    0 ≤ empiricalNorm S g :=
  Real.sqrt_nonneg _

/-- Empirical $L^2(S)$ pseudometric $\sqrt{n^{-1} \sum_{k=1}^n (g_1(S_k) - g_2(S_k))^2}$. -/
@[expose] def empiricalDist {α : Type*} {n : ℕ} (S : Fin n → α) (g₁ g₂ : α → ℝ) : ℝ :=
  empiricalNorm S (g₁ - g₂)

/-- Definitional expansion of `empiricalDist`. -/
lemma empiricalDist_def {α : Type*} {n : ℕ} (S : Fin n → α) (g₁ g₂ : α → ℝ) :
    empiricalDist S g₁ g₂ = empiricalNorm S (g₁ - g₂) := rfl

/-- Normalized sample evaluation embedding of `g : α → ℝ` into `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def empiricalEvalVec {α : Type*} {n : ℕ} (S : Fin n → α) (g : α → ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k : Fin n ↦ (√(n : ℝ))⁻¹ * g (S k))

/-- Norm of `empiricalEvalVec S g` equals `empiricalNorm S g`. -/
theorem norm_empiricalEvalVec {α : Type*} {n : ℕ} (S : Fin n → α) (g : α → ℝ) :
    ‖empiricalEvalVec S g‖ = empiricalNorm S g := by
  rw [EuclideanSpace.norm_eq, empiricalNorm_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  change ((√(n : ℝ))⁻¹ * g (S k)) ^ 2 = (n : ℝ)⁻¹ * (g (S k)) ^ 2
  rw [mul_pow, inv_pow, Real.sq_sqrt hnR.le]

/-- Distance between `empiricalEvalVec S g₁` and `empiricalEvalVec S g₂` equals
`empiricalDist S g₁ g₂`. -/
theorem dist_empiricalEvalVec {α : Type*} {n : ℕ} (S : Fin n → α) (g₁ g₂ : α → ℝ) :
    dist (empiricalEvalVec S g₁) (empiricalEvalVec S g₂) = empiricalDist S g₁ g₂ := by
  have hsub : empiricalEvalVec S g₁ - empiricalEvalVec S g₂ = empiricalEvalVec S (g₁ - g₂) := by
    ext k
    change (√(n : ℝ))⁻¹ * g₁ (S k) - (√(n : ℝ))⁻¹ * g₂ (S k) =
      (√(n : ℝ))⁻¹ * (g₁ (S k) - g₂ (S k))
    ring
  rw [dist_eq_norm, hsub, norm_empiricalEvalVec, empiricalDist_def]

/-- Sample-restricted function space $\{F_i : i \in \iota\}$ realized inside
`EuclideanSpace ℝ (Fin n)`. -/
abbrev EmpiricalFunctionSpace {ι α : Type*} {n : ℕ}
    (F : ι → α → ℝ) (S : Fin n → α) : Type _ :=
  Set.range (fun i : ι ↦ empiricalEvalVec S (F i))

/-- Canonical projection from `ι` into `EmpiricalFunctionSpace F S`. -/
@[expose] def toEmpiricalFunctionSpace {ι α : Type*} {n : ℕ}
    (F : ι → α → ℝ) (S : Fin n → α) (i : ι) :
    EmpiricalFunctionSpace F S :=
  ⟨empiricalEvalVec S (F i), ⟨i, rfl⟩⟩

/-- Recover a function `α → ℝ` from an element of `EmpiricalFunctionSpace F S`. -/
@[expose] def empiricalSpaceFunc {ι α : Type*} {n : ℕ} {F : ι → α → ℝ} {S : Fin n → α}
    (v : EmpiricalFunctionSpace F S) : α → ℝ :=
  F v.2.choose

/-- `empiricalEvalVec S (empiricalSpaceFunc v)` equals `v.1`. -/
@[simp] theorem empiricalEvalVec_empiricalSpaceFunc {ι α : Type*} {n : ℕ}
    {F : ι → α → ℝ} {S : Fin n → α} (v : EmpiricalFunctionSpace F S) :
    empiricalEvalVec S (empiricalSpaceFunc v) = v.1 :=
  v.2.choose_spec

/-- Distance in `EmpiricalFunctionSpace F S` between `v` and `w` equals
`empiricalDist S (empiricalSpaceFunc v) (empiricalSpaceFunc w)`. -/
theorem dist_eq_empiricalDist_empiricalSpaceFunc {ι α : Type*} {n : ℕ}
    {F : ι → α → ℝ} {S : Fin n → α} (v w : EmpiricalFunctionSpace F S) :
    dist v w = empiricalDist S (empiricalSpaceFunc v) (empiricalSpaceFunc w) := by
  change dist v.1 w.1 = _
  rw [← empiricalEvalVec_empiricalSpaceFunc v, ← empiricalEvalVec_empiricalSpaceFunc w,
    dist_empiricalEvalVec]

/-- Cauchy–Schwarz bound for a Rademacher-weighted empirical average in terms of `empiricalNorm`. -/
theorem abs_rademacher_avg_le_empiricalNorm {α : Type*} {n : ℕ} (S : Fin n → α) (g : α → ℝ)
    (σ : Signs n) :
    |(n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)| ≤ empiricalNorm S g := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [empiricalNorm_def]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcs :
      (∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)) ^ 2 ≤
        (∑ k : Fin n, ((σ k : ℤ) : ℝ) ^ 2) * ∑ k : Fin n, (g (S k)) ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun k ↦ ((σ k : ℤ) : ℝ)) (fun k ↦ g (S k))
  simp_rw [sign_val_sq] at hcs
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
  have hsq :
      ((n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)) ^ 2 ≤
        (n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2 := by
    calc
      ((n : ℝ)⁻¹ * ∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)) ^ 2
        = ((n : ℝ)⁻¹) ^ 2 * (∑ k : Fin n, ((σ k : ℤ) : ℝ) * g (S k)) ^ 2 := by ring
      _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((n : ℝ) * ∑ k : Fin n, (g (S k)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * ∑ k : Fin n, (g (S k)) ^ 2 := by
          field_simp [hnR.ne']
  rw [empiricalNorm_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

end Papers.arxiv_2503_19605
