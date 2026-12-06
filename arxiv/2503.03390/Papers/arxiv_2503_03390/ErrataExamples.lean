module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sonia Pérez-Díaz, Li-Yong Shen, Xin-Yu Wang,
   R. Magdalena-Benedicto, "Infinity Branches and Asymptotic Analysis of Algebraic Space Curves:
   New Techniques and Applications", arXiv:2503.03390v1, https://arxiv.org/abs/2503.03390v1.
   Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2503_03390.Defs
public import Papers.arxiv_2503_03390.Examples
public import Papers.arxiv_2503_03390.TriangularCore

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Compiling Counterexamples to Lemma, Corollary, and Example Discrepancies

This module provides compiling, genuine-carrier counterexamples under standard Lean axioms to
source discrepancies in Lemma 1, Corollary 2, and Examples 1, 4, 5
recorded in `README.md#formalization-notes` for `arXiv:2503.03390`.
-/

public section

namespace Papers.arxiv_2503_03390

private lemma mem_spaceCurveLocus_pair {f g : MvPolynomial (Fin 3) ℂ} {x : Fin 3 → ℂ} :
    x ∈ spaceCurveLocus (Ideal.span {f, g}) ↔
      MvPolynomial.eval x f = 0 ∧ MvPolynomial.eval x g = 0 := by
  rw [mem_spaceCurveLocus]
  constructor
  · intro h; exact ⟨h f (Ideal.subset_span (by simp)), h g (Ideal.subset_span (by simp))⟩
  · rintro ⟨hf, hg⟩ p hp
    rcases Ideal.mem_span_pair.mp hp with ⟨a, b, rfl⟩
    simp [hf, hg]

/-! ### Part 2: Counterexamples to Lemma 1 -/

/-- When `H₂ = 1` (`d₂ = 0`, `H₁ = x₁`), `H₂.totalDegree = 0` (so `(k + j₀) / deg(H₂) - k` divides
by zero), and the paper's formula `(n + k) * d₂ - j₀ = 0` strictly underestimates the true
degree `1 = (n + k) * (d₂ + 1) - j₀` of `triangularPoly`. -/
theorem errata_L_final_deg_H2_zero :
    (let H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
    let H₂ : MvPolynomial (Fin 3) ℂ := 1
    let b : ℕ → ℂ := fun j ↦ if j = 0 then 2 else 0
    H₂.totalDegree = 0 ∧
      (0 + 1) * H₂.totalDegree - 0 = 0 ∧
      (triangularPoly H₁ H₂ 1 0 0 (fun _ ↦ 0) b).natDegree = 1 ∧
      (triangularPoly H₁ H₂ 1 0 0 (fun _ ↦ 0) b).coeff 1 = 1) := by
  dsimp only
  have hpoly : triangularPoly (MvPolynomial.X 0) 1 1 0 0 (fun _ ↦ 0)
      (fun j ↦ if j = 0 then 2 else 0) = Polynomial.X := by
    rw [triangularPoly_eq, truncPolyX3_def]
    simp only [Nat.sub_zero, pow_zero, one_mul, map_one, mul_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, zero_add, pow_one, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, ↓reduceIte, Nat.one_ne_zero, map_zero, map_ofNat, zero_mul, add_zero]
    ring
  rw [hpoly]
  exact ⟨MvPolynomial.totalDegree_one, by simp, Polynomial.natDegree_X, Polynomial.coeff_X_one⟩

/-- Even when `deg(H₂) > 0` (`H₂ = x₄`, `H₁ = x₁ x₄`, `d₂ = 1`, `k = 1`, `n = 1`, `j₀ = 1`), the
paper's claimed degree `μ_paper = (n + k) * deg(H₂) - j₀ = 1` disagrees with the actual degree
`3 = (n + k) * (d₂ + 1) - j₀` of `triangularPoly`. -/
theorem errata_L_final_mu_formula_pos_deg :
    (let H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2
    let H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 2
    let b : ℕ → ℂ := fun j ↦ if j = 0 then 2 else 0
    H₂.totalDegree = 1 ∧
      rhoLead H₂ 1 1 (fun _ ↦ 0) = 1 ∧
      (1 + 1) * H₂.totalDegree - 1 = 1 ∧
      (triangularPoly H₁ H₂ 1 1 0 (fun _ ↦ 0) b).natDegree = 3 ∧
      (triangularPoly H₁ H₂ 1 1 0 (fun _ ↦ 0) b).coeff 3 = 1) := by
  dsimp only
  have hpoly : triangularPoly (MvPolynomial.X 0 * MvPolynomial.X 2) (MvPolynomial.X 2) 1 1 0
      (fun _ ↦ 0) (fun j ↦ if j = 0 then 2 else 0) = Polynomial.X ^ 3 := by
    rw [triangularPoly_eq, truncPolyX3_def]
    simp only [Nat.sub_zero, pow_one, map_mul, MvPolynomial.aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Finset.sum_range_succ,
      Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte, Nat.one_ne_zero, map_zero,
      map_ofNat, zero_mul, add_zero]
    ring
  rw [hpoly, MvPolynomial.totalDegree_X]
  exact ⟨rfl, by simp [rhoLead_def, h2Series_def], by norm_num,
    Polynomial.natDegree_X_pow 3, by simp⟩

/-- In Lemma 1, `ρ_j` (and hence `Λ_j` at fixed `b_j = 0` and fixed `a`) genuinely
depends on `b₀, ..., b_{j-1}`, contradicting the statement's omission of `b`-arguments in
`ρ_j(a₀, ..., a_{r+j})`. -/
theorem errata_L_final_rho_depends_on_b :
    (let H₁ : MvPolynomial (Fin 3) ℂ := (MvPolynomial.X 1) ^ 2
    let H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
    let a : ℕ → ℂ := fun s ↦ if s ≤ 1 then 1 else 0
    let b₁ : ℕ → ℂ := fun _ ↦ 0
    let b₂ : ℕ → ℂ := fun i ↦ if i = 0 then 1 else 0
    b₁ 1 = b₂ 1 ∧
      rhoRhs H₁ H₂ 1 0 a b₁ 1 = 2 ∧ rhoRhs H₁ H₂ 1 0 a b₂ 1 = 1 ∧
      lambdaCoeff H₁ H₂ 1 1 1 0 0 a b₁ 1 = -2 ∧ lambdaCoeff H₁ H₂ 1 1 1 0 0 a b₂ 1 = -1) := by
  dsimp only
  set H₁ : MvPolynomial (Fin 3) ℂ := (MvPolynomial.X 1) ^ 2
  set H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1
  set a : ℕ → ℂ := fun s ↦ if s ≤ 1 then 1 else 0
  set b₁ : ℕ → ℂ := fun _ ↦ 0
  set b₂ : ℕ → ℂ := fun i ↦ if i = 0 then 1 else 0
  have hH₁ : H₁.IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 3)).pow 2
  have hH₂ : H₂.IsHomogeneous 1 := MvPolynomial.isHomogeneous_X ℂ 1
  have hh2_1 : PowerSeries.coeff 1 (h2Series H₂ 1 a) = 1 := by simp [h2Series_def, H₂, a]
  have hh1_1 : PowerSeries.coeff 1 (h1Series H₁ 1 a) = 2 := by
    rw [h1Series_def, map_pow, MvPolynomial.aeval_X]
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, sq, PowerSeries.coeff_mul]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk a) * PowerSeries.coeff j (PowerSeries.mk a)) 1]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, PowerSeries.coeff_mk, a]
    norm_num
  have hrho1 : rhoRhs H₁ H₂ 1 0 a b₁ 1 = 2 := by simp [rhoRhs_def, hh1_1, b₁]
  have hrho2 : rhoRhs H₁ H₂ 1 0 a b₂ 1 = 1 := by
    simp only [rhoRhs_def, zero_add, hh1_1, Finset.sum_range_one, Nat.sub_zero, hh2_1, b₂,
      ↓reduceIte, one_mul]; norm_num
  have hl1 := (lemma_L_final (d₂ := 1) (k := 1) (n := 1) (j₀ := 0) hH₁ hH₂ a b₁
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    (Nat.zero_le 1)).2.2.2.1 1 le_rfl
  have hl2 := (lemma_L_final (d₂ := 1) (k := 1) (n := 1) (j₀ := 0) hH₁ hH₂ a b₂
    (fun _ h ↦ absurd h (Nat.not_lt_zero _)) (fun _ h ↦ absurd h (Nat.not_lt_zero _))
    (Nat.zero_le 1)).2.2.2.1 1 le_rfl
  rw [hrho1] at hl1; rw [hrho2] at hl2
  exact ⟨by simp, hrho1, hrho2, by simpa [b₁] using hl1, by simpa [b₂] using hl2⟩

/-- Sharpness of `j₀ ≤ n` in Lemma 1: for `d₂ = 2`, `H₂ = x₁ x₄`, `H₁ = x₂ x₁²`,
`k = 2`, `j₀ = 2`, and `n = 1 < j₀`, even though `(n + k) * d₂ - j₀ = 4 ≥ k`, truncating `a` at
`n + k = 3` drops `a₄ = 1` and breaks the `j = 2` triangular equation. -/
theorem errata_L_final_n_lt_j0_truncation :
    (let H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 * (MvPolynomial.X 0) ^ 2
    let H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2
    let a : ℕ → ℂ := fun s ↦ if s = 4 then 1 else 0
    let b : ℕ → ℂ := fun _ ↦ 0
    (1 + 2) * 2 - 2 ≥ 2 ∧ rhoLead H₂ 2 2 a = 1 ∧
      lambdaCoeff H₁ H₂ 2 2 1 0 2 a b 2 = 0 ∧
      b 2 * rhoLead H₂ 2 2 a - rhoRhs H₁ H₂ 2 2 a b 2 = -1) := by
  dsimp only
  set H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 1 * (MvPolynomial.X 0) ^ 2
  set H₂ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0 * MvPolynomial.X 2
  set a : ℕ → ℂ := fun s ↦ if s = 4 then 1 else 0
  set b : ℕ → ℂ := fun _ ↦ 0
  have hX := MvPolynomial.isHomogeneous_X ℂ (σ := Fin 3)
  have hH₁ : H₁.IsHomogeneous 3 := by simpa using (hX 1).mul ((hX 0).pow 2)
  have hH₂ : H₂.IsHomogeneous 2 := (hX 0).mul (hX 2)
  have hlam : lambdaCoeff H₁ H₂ 2 2 1 0 2 a b 2 = 0 := by
    rw [lambdaCoeff_def, Nat.sub_sub,
      coeff_triangularPoly_eq_powerSeries (d₂ := 2) (k := 2) (n := 1) (m := 0) hH₁ hH₂
        (Nat.zero_le 1) a b (by norm_num)]
    have hbm : PowerSeries.mk (fun i ↦ if i ≤ 2 + 0 then b i else 0) = 0 := by ext s; simp [b]
    have ham : PowerSeries.mk (fun j ↦ if j ≤ 1 + 2 then a j else 0) = 0 := by
      ext s; simp only [PowerSeries.coeff_mk, map_zero, a]; split_ifs <;> first | rfl | omega
    rw [hbm, zero_mul, zero_sub, map_neg, h1Series_def]; simp [H₁, ham]
  have hrhs : rhoRhs H₁ H₂ 2 2 a b 2 = 1 := by simp [rhoRhs_def, h1Series_def, H₁, a, b]
  exact ⟨by norm_num, by simp [rhoLead_def, h2Series_def, H₂], hlam, by rw [hrhs]; simp⟩

/-! ### Part 3: Counterexamples to Corollary 2 Indexing Typos -/

/-- Witness for the Corollary 2 indexing typo (L932): for `k = 1, m = 1`, the
coefficient of `t^{μ - m - k}` is `Λ_{m+k} = Λ₂ = 2`, distinct from `Λ_k = Λ₁ = 1`. -/
theorem errata_C_final_lambda_index :
    (let H₁ : MvPolynomial (Fin 3) ℂ := MvPolynomial.X 0
    let H₂ : MvPolynomial (Fin 3) ℂ := 1
    let b : ℕ → ℂ := fun i ↦ if i = 1 then 1 else if i = 2 then 2 else 0
    lambdaCoeff H₁ H₂ 0 1 1 1 0 (fun _ ↦ 0) b 1 = 1 ∧
      lambdaCoeff H₁ H₂ 0 1 1 1 0 (fun _ ↦ 0) b (1 + 1) = 2 ∧
      (triangularPoly H₁ H₂ 1 1 1 (fun _ ↦ 0) b).coeff ((1 + 1) * 1 - 0 - 1 - 1) = 2) := by
  dsimp only
  have hpoly : triangularPoly (MvPolynomial.X 0) 1 1 1 1 (fun _ ↦ 0)
      (fun i ↦ if i = 1 then 1 else if i = 2 then 2 else 0) =
      -Polynomial.X ^ 2 + Polynomial.X + 2 := by
    rw [triangularPoly_eq, truncPolyX3_def]
    simp only [Nat.sub_self, pow_zero, one_mul, map_one, mul_one, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num [Polynomial.C_ofNat]; ring
  simp only [lambdaCoeff_def, hpoly]; norm_num [Polynomial.coeff_X]

/-- Witness for the Corollary 2 missing ellipsis (L931): for `k = 1, m = 3`, the
literal printed polynomial `b₀ t⁴ + b₁ t³ + b₂ t² + b₄` omits `b₃ t` and disagrees with
`truncPolyX3 1 3 b` at `b = ![0, 0, 0, 1, 0]`. -/
theorem errata_C_final_missing_term :
    (let b : ℕ → ℂ := fun i ↦ if i = 3 then 1 else 0
    let printed : Polynomial ℂ :=
      Polynomial.C (b 0) * Polynomial.X ^ 4 + Polynomial.C (b 1) * Polynomial.X ^ 3 +
        Polynomial.C (b 2) * Polynomial.X ^ 2 + Polynomial.C (b 4)
    printed.coeff 1 = 0 ∧ (truncPolyX3 1 3 b).coeff 1 = 1 ∧ printed ≠ truncPolyX3 1 3 b) := by
  dsimp only
  have htr : (truncPolyX3 1 3 (fun i ↦ if i = 3 then (1 : ℂ) else 0)).coeff 1 = 1 := by
    rw [truncPolyX3_def]; simp [Polynomial.coeff_X]
  refine ⟨by simp, htr, fun heq ↦ ?_⟩
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) heq
  simp only [htr] at hc; norm_num at hc

/-! ### Part 4: Example 1 Truncation Discrepancy at `z⁻⁴` -/

/-- Adding a `w⁶` (`z⁻⁵`) term `c₆ w⁶` to `φ₂` shifts the `w⁶` coefficient of `φ₂ - φ₂²` (which
is the `z⁻⁴` coefficient of `r₃ = z r₂ - r₂²`) by `(1 - 2 φ₂(0)) * c₆`. -/
theorem errata_ex1_lift_shift (φ₂ : PowerSeries ℂ) (c₆ : ℂ) :
    let φ₂Ext := φ₂ + PowerSeries.C c₆ * PowerSeries.X ^ 6
    PowerSeries.coeff 6 (φ₂Ext - φ₂Ext ^ 2) - PowerSeries.coeff 6 (φ₂ - φ₂ ^ 2) =
      (1 - 2 * PowerSeries.coeff 0 φ₂) * c₆ := by
  dsimp only
  have hdiff :
      (φ₂ + PowerSeries.C c₆ * PowerSeries.X ^ 6) -
          (φ₂ + PowerSeries.C c₆ * PowerSeries.X ^ 6) ^ 2 - (φ₂ - φ₂ ^ 2) =
        PowerSeries.X ^ 6 * (PowerSeries.C c₆ * (1 - 2 * φ₂)) -
          PowerSeries.X ^ 12 * PowerSeries.C (c₆ ^ 2) := by
    rw [map_pow]; ring
  rw [← map_sub, hdiff, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
  simp only [le_refl, ↓reduceIte, Nat.sub_self, show ¬ (12 ≤ 6) by omega, sub_zero,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_ofNat,
    PowerSeries.constantCoeff_C]
  ring

/-- Formal power-series version of `ex1HomogAtInf`, matching `ex1HomogAtInf_def` on polynomials. -/
@[nolint defsWithUnderscore]
noncomputable def ex1HomogAtInfPS (φ : PowerSeries ℂ) : PowerSeries ℂ :=
  -(φ - φ ^ 2) ^ 2 + PowerSeries.X * (φ - φ ^ 2) +
    (2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * φ + 2 * PowerSeries.X ^ 4

theorem ex1HomogAtInfPS_def (φ : PowerSeries ℂ) :
    ex1HomogAtInfPS φ = -(φ - φ ^ 2) ^ 2 + PowerSeries.X * (φ - φ ^ 2) +
      (2 * PowerSeries.X ^ 2 - PowerSeries.X ^ 3) * φ + 2 * PowerSeries.X ^ 4 := by
  rw [ex1HomogAtInfPS]

theorem ex1HomogAtInfPS_coe (p : Polynomial ℂ) :
    ex1HomogAtInfPS (p : PowerSeries ℂ) = (ex1HomogAtInf p : PowerSeries ℂ) := by
  rw [ex1HomogAtInfPS_def, ex1HomogAtInf_def]
  have h2 : ((2 : Polynomial ℂ) : PowerSeries ℂ) = 2 := by
    simpa using map_ofNat (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) 2
  simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_neg, Polynomial.coe_mul,
    Polynomial.coe_pow, Polynomial.coe_X, h2]; ring

private lemma coeff_sq_ps (p : PowerSeries ℂ) (m : ℕ) :
    PowerSeries.coeff m (p ^ 2) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff k p * PowerSeries.coeff (m - k) p := by
  rw [sq, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i p * PowerSeries.coeff j p) m]

private lemma coeff_sub_sq_ps_six (φ : PowerSeries ℂ) :
    PowerSeries.coeff 6 (φ - φ ^ 2) =
      (1 - 2 * PowerSeries.coeff 0 φ) * PowerSeries.coeff 6 φ -
        (2 * PowerSeries.coeff 1 φ * PowerSeries.coeff 5 φ +
          2 * PowerSeries.coeff 2 φ * PowerSeries.coeff 4 φ + (PowerSeries.coeff 3 φ) ^ 2) := by
  rw [map_sub, coeff_sq_ps]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring

private lemma coeff_ex1HomogAtInfPS_seven (φ : PowerSeries ℂ)
    (hm : PowerSeries.coeff 0 φ - (PowerSeries.coeff 0 φ) ^ 2 = 0) :
    PowerSeries.coeff 7 (ex1HomogAtInfPS φ) =
      (1 - 2 * PowerSeries.coeff 0 φ) *
          (1 - 2 * (PowerSeries.coeff 1 φ - 2 * PowerSeries.coeff 0 φ * PowerSeries.coeff 1 φ)) *
          PowerSeries.coeff 6 φ +
        (2 * PowerSeries.coeff 5 φ - PowerSeries.coeff 4 φ -
          (2 * PowerSeries.coeff 1 φ * PowerSeries.coeff 5 φ +
            2 * PowerSeries.coeff 2 φ * PowerSeries.coeff 4 φ + (PowerSeries.coeff 3 φ) ^ 2) -
          (2 * PowerSeries.coeff 1 (φ - φ ^ 2) *
              (-(2 * PowerSeries.coeff 1 φ * PowerSeries.coeff 5 φ +
                2 * PowerSeries.coeff 2 φ * PowerSeries.coeff 4 φ +
                (PowerSeries.coeff 3 φ) ^ 2)) +
            2 * PowerSeries.coeff 2 (φ - φ ^ 2) * PowerSeries.coeff 5 (φ - φ ^ 2) +
            2 * PowerSeries.coeff 3 (φ - φ ^ 2) * PowerSeries.coeff 4 (φ - φ ^ 2))) := by
  set u : PowerSeries ℂ := φ - φ ^ 2
  have hu0 : PowerSeries.coeff 0 u = 0 := by
    dsimp only [u]; rw [map_sub, coeff_sq_ps]; simpa [sq] using hm
  have hu1 : PowerSeries.coeff 1 u =
      PowerSeries.coeff 1 φ - 2 * PowerSeries.coeff 0 φ * PowerSeries.coeff 1 φ := by
    dsimp only [u]; rw [map_sub, coeff_sq_ps]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]; ring
  have hrewrite : ex1HomogAtInfPS φ =
      -(u ^ 2) + PowerSeries.X ^ 1 * u + 2 * (PowerSeries.X ^ 2 * φ) - PowerSeries.X ^ 3 * φ +
        2 * (PowerSeries.X ^ 4 * (1 : PowerSeries ℂ)) := by
    rw [ex1HomogAtInfPS_def]; dsimp only [u]; ring
  have h1 : PowerSeries.coeff 7 (PowerSeries.X ^ 1 * u) = PowerSeries.coeff 6 u := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  have h2 : PowerSeries.coeff 7 (PowerSeries.X ^ 2 * φ) = PowerSeries.coeff 5 φ := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  have h3 : PowerSeries.coeff 7 (PowerSeries.X ^ 3 * φ) = PowerSeries.coeff 4 φ := by
    rw [PowerSeries.coeff_X_pow_mul']; simp
  have h4 : PowerSeries.coeff 7 (PowerSeries.X ^ 4 * (1 : PowerSeries ℂ)) = 0 := by
    rw [PowerSeries.coeff_X_pow_mul']; simp [PowerSeries.coeff_one]
  have h2mul : ∀ p : PowerSeries ℂ,
      PowerSeries.coeff 7 (2 * p) = 2 * PowerSeries.coeff 7 p := fun p ↦ by
    rw [show (2 : PowerSeries ℂ) * p = (2 : ℂ) • p by
      rw [Algebra.smul_def, map_ofNat], map_smul, smul_eq_mul]
  rw [hrewrite, map_add, map_sub, map_add, map_add, map_neg, h2mul, h2mul,
    h1, h2, h3, h4, coeff_sq_ps u 7]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.sub_zero, hu0,
    show 7 - 1 = 6 by rfl, show 7 - 2 = 5 by rfl, show 7 - 3 = 4 by rfl, show 7 - 4 = 3 by rfl,
    show 7 - 5 = 2 by rfl, show 7 - 6 = 1 by rfl, show 7 - 7 = 0 by rfl]
  rw [show PowerSeries.coeff 6 u = PowerSeries.coeff 6 (φ - φ ^ 2) from rfl,
    coeff_sub_sq_ps_six φ, hu1]
  ring

/-- Example 1, Branch `B₁`: any formal branch `φ` of `ex1Fp` agreeing with the paper's `r_{1,2}`
through `z⁻⁴` has uniquely forced `w⁶` coefficient `-13107413/19683`, so its exact `z⁻⁴` lift
coefficient in `r_{1,3}` is `-2297014/19683`, differing from the paper's `-1711603/2187`. -/
theorem errata_ex1_branch1_discrepancy (φ : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 φ = 1) (h1 : PowerSeries.coeff 1 φ = -2)
    (h2 : PowerSeries.coeff 2 φ = -7 / 3) (h3 : PowerSeries.coeff 3 φ = -221 / 27)
    (h4 : PowerSeries.coeff 4 φ = -7832 / 243) (h5 : PowerSeries.coeff 5 φ = -309034 / 2187)
    (h7 : PowerSeries.coeff 7 (ex1HomogAtInfPS φ) = 0) :
    PowerSeries.coeff 6 φ = -13107413 / 19683 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) = -2297014 / 19683 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) ≠ -1711603 / 2187 := by
  have hE := coeff_ex1HomogAtInfPS_seven φ (by rw [h0]; norm_num)
  rw [h7] at hE
  simp only [map_sub, coeff_sq_ps, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    h0, h1, h2, h3, h4, h5] at hE
  have h6 : PowerSeries.coeff 6 φ = -13107413 / 19683 := by linear_combination -hE / 3
  have hlift : PowerSeries.coeff 6 (φ - φ ^ 2) = -2297014 / 19683 := by
    rw [coeff_sub_sq_ps_six, h0, h1, h2, h3, h4, h5, h6]; norm_num
  exact ⟨h6, hlift, by rw [hlift]; norm_num⟩

/-- Example 1, Branch `B₂`: uniquely forced `w⁶` coefficient `-139246/19683` and exact `z⁻⁴` lift
coefficient `-64946/19683 ≠ -22688/2187`. -/
theorem errata_ex1_branch2_discrepancy (φ : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 φ = 1) (h1 : PowerSeries.coeff 1 φ = 1)
    (h2 : PowerSeries.coeff 2 φ = -2 / 3) (h3 : PowerSeries.coeff 3 φ = 32 / 27)
    (h4 : PowerSeries.coeff 4 φ = -430 / 243) (h5 : PowerSeries.coeff 5 φ = 7228 / 2187)
    (h7 : PowerSeries.coeff 7 (ex1HomogAtInfPS φ) = 0) :
    PowerSeries.coeff 6 φ = -139246 / 19683 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) = -64946 / 19683 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) ≠ -22688 / 2187 := by
  have hE := coeff_ex1HomogAtInfPS_seven φ (by rw [h0]; norm_num)
  rw [h7] at hE
  simp only [map_sub, coeff_sq_ps, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    h0, h1, h2, h3, h4, h5] at hE
  have h6 : PowerSeries.coeff 6 φ = -139246 / 19683 := by linear_combination hE / 3
  have hlift : PowerSeries.coeff 6 (φ - φ ^ 2) = -64946 / 19683 := by
    rw [coeff_sub_sq_ps_six, h0, h1, h2, h3, h4, h5, h6]; norm_num
  exact ⟨h6, hlift, by rw [hlift]; norm_num⟩

/-- Example 1, Branch `B₃`: uniquely forced `w⁶` coefficient `4` and exact `z⁻⁴` lift coefficient
`0 ≠ -4`. -/
theorem errata_ex1_branch3_discrepancy (φ : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 φ = 0) (h1 : PowerSeries.coeff 1 φ = 0)
    (h2 : PowerSeries.coeff 2 φ = 0) (h3 : PowerSeries.coeff 3 φ = -2)
    (h4 : PowerSeries.coeff 4 φ = 4) (h5 : PowerSeries.coeff 5 φ = -6)
    (h7 : PowerSeries.coeff 7 (ex1HomogAtInfPS φ) = 0) :
    PowerSeries.coeff 6 φ = 4 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) = 0 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) ≠ -4 := by
  have hE := coeff_ex1HomogAtInfPS_seven φ (by rw [h0]; norm_num)
  rw [h7] at hE
  simp only [map_sub, coeff_sq_ps, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    h0, h1, h2, h3, h4, h5] at hE
  have h6 : PowerSeries.coeff 6 φ = 4 := by linear_combination -hE
  have hlift : PowerSeries.coeff 6 (φ - φ ^ 2) = 0 := by
    rw [coeff_sub_sq_ps_six, h0, h1, h2, h3, h4, h5, h6]; norm_num
  exact ⟨h6, hlift, by rw [hlift]; norm_num⟩

/-- Example 1, Branch `B₄`: uniquely forced `w⁶` coefficient `669` and exact `z⁻⁴` lift
coefficient `120 ≠ -549`. -/
theorem errata_ex1_branch4_discrepancy (φ : PowerSeries ℂ)
    (h0 : PowerSeries.coeff 0 φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (h2 : PowerSeries.coeff 2 φ = 3) (h3 : PowerSeries.coeff 3 φ = 9)
    (h4 : PowerSeries.coeff 4 φ = 30) (h5 : PowerSeries.coeff 5 φ = 144)
    (h7 : PowerSeries.coeff 7 (ex1HomogAtInfPS φ) = 0) :
    PowerSeries.coeff 6 φ = 669 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) = 120 ∧
      PowerSeries.coeff 6 (φ - φ ^ 2) ≠ -549 := by
  have hE := coeff_ex1HomogAtInfPS_seven φ (by rw [h0]; norm_num)
  rw [h7] at hE
  simp only [map_sub, coeff_sq_ps, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    h0, h1, h2, h3, h4, h5] at hE
  have h6 : PowerSeries.coeff 6 φ = 669 := by linear_combination hE
  have hlift : PowerSeries.coeff 6 (φ - φ ^ 2) = 120 := by
    rw [coeff_sub_sq_ps_six, h0, h1, h2, h3, h4, h5, h6]; norm_num
  exact ⟨h6, hlift, by rw [hlift]; norm_num⟩

/-! ### Part 5: Example 4 Discrepancies -/

/-- Example 4, Branch 1: the paper's `(b₀, b₁) = (0, 0)` does not annihilate `Λ₀ = b₀ + 1`,
`Λ₁ = b₁ + 1` (both equal `1 ≠ 0`), while the unique solution is `(-1, -1)`. -/
theorem errata_ex4_branch1_discrepancy :
    (ex4Branch1Poly 0 0).coeff 3 = 1 ∧ (ex4Branch1Poly 0 0).coeff 2 = 1 ∧
      ¬ ((ex4Branch1Poly 0 0).coeff 3 = 0 ∧ (ex4Branch1Poly 0 0).coeff 2 = 0) ∧
      ((ex4Branch1Poly (-1) (-1)).coeff 3 = 0 ∧ (ex4Branch1Poly (-1) (-1)).coeff 2 = 0) := by
  have hc := ex4_branch1_coeffs 0 0
  exact ⟨by simpa using hc.1, by simpa using hc.2, ex4_branch1_zero_ne,
    (ex4_branch1_unique (-1) (-1)).mpr ⟨rfl, rfl⟩⟩

/-- Example 4, Branch 2: the paper's printed `Λ₃ = -8 b₁ + 8 b₂` evaluates to `-2 ≠ 0` at the
true solution `(-1/2, 0, -1/4, 0, 0)` (where actual `coeff 13 = 0`), and the printed
`Λ₄ = -8 b₂ + 8 b₄ + 4 b₀` disagrees with actual `coeff 12 = 8 b₄ - 8 b₂ + 8 b₁ + 5 b₀ + 1/2`
(e.g. `0 ≠ 1/2` at the origin). -/
theorem errata_ex4_branch2_discrepancy :
    let printedL3 : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := fun _ b₁ b₂ _ _ ↦ -8 * b₁ + 8 * b₂
    let printedL4 : ℂ → ℂ → ℂ → ℂ → ℂ → ℂ := fun b₀ _ b₂ _ b₄ ↦ -8 * b₂ + 8 * b₄ + 4 * b₀
    printedL3 (-(1 / 2)) 0 (-(1 / 4)) 0 0 = -2 ∧
      (ex4Branch2Poly (-(1 / 2)) 0 (-(1 / 4)) 0 0).coeff 13 = 0 ∧
      printedL3 (-(1 / 2)) 0 (-(1 / 4)) 0 0 ≠
        (ex4Branch2Poly (-(1 / 2)) 0 (-(1 / 4)) 0 0).coeff 13 ∧
      printedL4 0 0 0 0 0 = 0 ∧ (ex4Branch2Poly 0 0 0 0 0).coeff 12 = 1 / 2 ∧
      printedL4 0 0 0 0 0 ≠ (ex4Branch2Poly 0 0 0 0 0).coeff 12 := by
  dsimp only
  have hc_sol := ex4_branch2_coeffs (-(1 / 2)) 0 (-(1 / 4)) 0 0
  have hc_zero := ex4_branch2_coeffs 0 0 0 0 0
  refine ⟨by norm_num, by rw [hc_sol.2.2.2.1]; norm_num, by rw [hc_sol.2.2.2.1]; norm_num,
    by norm_num, by rw [hc_zero.2.2.2.2]; norm_num, by rw [hc_zero.2.2.2.2]; norm_num⟩

/-! ### Part 6: Example 5 `4 x_31` Typo Analysis -/

/-- Intended `f₁` of Example 5 (`4 x₃`). -/
@[nolint defsWithUnderscore]
noncomputable def ce5F1WithX3 : MvPolynomial (Fin 3) ℂ :=
  2 * (MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 * (MvPolynomial.X 2) ^ 2 +
    (MvPolynomial.X 2) ^ 3 + 4 * MvPolynomial.X 2

/-- Alternative reading `4 x₁` of the typo `4 x_31` in Example 5. -/
@[nolint defsWithUnderscore]
noncomputable def ce5F1WithX1 : MvPolynomial (Fin 3) ℂ :=
  2 * (MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 * (MvPolynomial.X 2) ^ 2 +
    (MvPolynomial.X 2) ^ 3 + 4 * MvPolynomial.X 0

/-- Alternative reading `4 x₃ x₁` of the typo `4 x_31` in Example 5. -/
@[nolint defsWithUnderscore]
noncomputable def ce5F1WithX3X1 : MvPolynomial (Fin 3) ℂ :=
  2 * (MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 * (MvPolynomial.X 2) ^ 2 +
    (MvPolynomial.X 2) ^ 3 + 4 * MvPolynomial.X 2 * MvPolynomial.X 0

/-- Second defining polynomial `-x₁² - x₃² + x₂` of Example 5. -/
@[nolint defsWithUnderscore]
noncomputable def ce5F2 : MvPolynomial (Fin 3) ℂ :=
  -(MvPolynomial.X 0) ^ 2 - (MvPolynomial.X 2) ^ 2 + MvPolynomial.X 1

/-- Projected plane polynomial `f^p` of Example 5. -/
@[nolint defsWithUnderscore]
noncomputable def ce5Fp : MvPolynomial (Fin 2) ℂ :=
  -2 * (MvPolynomial.X 0) ^ 6 + (MvPolynomial.X 0) ^ 4 * MvPolynomial.X 1 +
    8 * (MvPolynomial.X 0) ^ 4 - 4 * (MvPolynomial.X 0) ^ 2 * (MvPolynomial.X 1) ^ 2 -
    16 * (MvPolynomial.X 0) ^ 2 * MvPolynomial.X 1 + (MvPolynomial.X 1) ^ 3 -
    16 * (MvPolynomial.X 0) ^ 2 + 8 * (MvPolynomial.X 1) ^ 2 + 16 * MvPolynomial.X 1

/-- Lift numerator `h₁ = -(x₁³ + x₁ x₂)` of Example 5. -/
@[nolint defsWithUnderscore]
noncomputable def ce5H1 : MvPolynomial (Fin 2) ℂ :=
  -((MvPolynomial.X 0) ^ 3 + MvPolynomial.X 0 * MvPolynomial.X 1)

/-- Lift denominator `h₂ = -x₁² + x₂ + 4` of Example 5. -/
@[nolint defsWithUnderscore]
noncomputable def ce5H2 : MvPolynomial (Fin 2) ℂ :=
  -(MvPolynomial.X 0) ^ 2 + MvPolynomial.X 1 + 4

/-- With the intended term `4 x₃`, `(ce5Fp, ce5H1, ce5H2)` is a valid `x₃`-projection (agreeing
with `ex5_isValidX3Projection`). -/
theorem errata_ex5_intended_valid :
    IsValidX3Projection (Ideal.span {ce5F1WithX3, ce5F2}) ce5Fp ce5H1 ce5H2 := by
  rw [isValidX3Projection_iff]
  have hlin : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval ![x 0, x 1] ce5H2 * x 2 - MvPolynomial.eval ![x 0, x 1] ce5H1 =
        MvPolynomial.eval x ce5F1WithX3 + (x 0 + x 2) * MvPolynomial.eval x ce5F2 := fun x ↦ by
    simp only [ce5F1WithX3, ce5F2, ce5H1, ce5H2, map_add, map_sub, map_neg, map_mul, map_pow,
      map_ofNat, MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hfp_id : ∀ x : Fin 3 → ℂ,
      MvPolynomial.eval ![x 0, x 1] ce5Fp =
        (MvPolynomial.eval ![x 0, x 1] ce5H2) ^ 2 * (x 1 - x 0 ^ 2) -
          (MvPolynomial.eval ![x 0, x 1] ce5H1) ^ 2 := fun x ↦ by
    simp only [ce5Fp, ce5H1, ce5H2, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hf2_eq : ∀ x : Fin 3 → ℂ, MvPolynomial.eval x ce5F2 = (x 1 - x 0 ^ 2) - x 2 ^ 2 := fun x ↦ by
    simp only [ce5F2, map_add, map_sub, map_neg, map_pow, MvPolynomial.eval_X]; ring
  constructor
  · intro x hx
    rw [mem_spaceCurveLocus_pair] at hx; rw [mem_planeCurveLocus]
    have hlft : MvPolynomial.eval ![x 0, x 1] ce5H2 * x 2 -
        MvPolynomial.eval ![x 0, x 1] ce5H1 = 0 := by
      rw [hlin x, hx.1, hx.2, mul_zero, add_zero]
    refine ⟨?_, hlft⟩
    have hx2 : x 1 - x 0 ^ 2 = x 2 ^ 2 := sub_eq_zero.mp (by rw [← hf2_eq x, hx.2])
    have hh : MvPolynomial.eval ![x 0, x 1] ce5H1 = MvPolynomial.eval ![x 0, x 1] ce5H2 * x 2 :=
      (sub_eq_zero.mp hlft).symm
    rw [hfp_id x, hx2, hh]; ring
  · intro x hfp hh2 hlft
    rw [mem_planeCurveLocus] at hfp; rw [mem_spaceCurveLocus_pair]
    have hh : MvPolynomial.eval ![x 0, x 1] ce5H1 = MvPolynomial.eval ![x 0, x 1] ce5H2 * x 2 :=
      (sub_eq_zero.mp hlft).symm
    have hmul : (MvPolynomial.eval ![x 0, x 1] ce5H2) ^ 2 * MvPolynomial.eval x ce5F2 = 0 := by
      have h1 := hfp_id x; rw [hfp, hh] at h1; rw [hf2_eq x]; linear_combination -h1
    have hx2 : MvPolynomial.eval x ce5F2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hh2)
    have h1 := hlin x; rw [hlft, hx2, mul_zero, add_zero] at h1
    exact ⟨h1.symm, hx2⟩

private lemma ce5_witness_point :
    let x : Fin 3 → ℂ := ![2 * Complex.I, -20, -4 * Complex.I]
    ![x 0, x 1] ∈ planeCurveLocus ce5Fp ∧ MvPolynomial.eval ![x 0, x 1] ce5H2 ≠ 0 ∧
      MvPolynomial.eval ![x 0, x 1] ce5H2 * x 2 - MvPolynomial.eval ![x 0, x 1] ce5H1 = 0 := by
  dsimp only
  set x : Fin 3 → ℂ := ![2 * Complex.I, -20, -4 * Complex.I]
  have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  have hmem : x ∈ spaceCurveLocus (Ideal.span {ce5F1WithX3, ce5F2}) := by
    rw [mem_spaceCurveLocus_pair]
    simp only [x, ce5F1WithX3, ce5F2, map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat,
      MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    exact ⟨by linear_combination (-16 * Complex.I) * hI2, by linear_combination (-20) * hI2⟩
  have hproj := ((isValidX3Projection_iff _ _ _ _).mp errata_ex5_intended_valid).1 x hmem
  refine ⟨hproj.1, ?_, hproj.2⟩
  simp only [x, ce5H2, map_add, map_neg, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show -((2 * Complex.I) ^ 2) + -20 + 4 = (-12 : ℂ) by linear_combination -4 * hI2]; norm_num

/-- Replacing `4 x_31` in Example 5 by `4 x₁` violates `IsValidX3Projection` for `(f^p, h₁, h₂)`,
witnessed at `(2 i, -20, -4 i)`. -/
theorem errata_ex5_typo_x1_invalid :
    ¬ IsValidX3Projection (Ideal.span {ce5F1WithX1, ce5F2}) ce5Fp ce5H1 ce5H2 := by
  intro h
  rcases ce5_witness_point with ⟨hfp, hh2, hlft⟩
  have h1 := (mem_spaceCurveLocus_pair.mp (((isValidX3Projection_iff _ _ _ _).mp h).2
    ![2 * Complex.I, -20, -4 * Complex.I] hfp hh2 hlft)).1
  simp only [ce5F1WithX1, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
  have h24 : 24 * Complex.I = (0 : ℂ) := by linear_combination h1 + (16 * Complex.I) * Complex.I_sq
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h24

/-- Replacing `4 x_31` in Example 5 by `4 x₃ x₁` violates `IsValidX3Projection` for `(f^p, h₁, h₂)`,
witnessed at `(2 i, -20, -4 i)`. -/
theorem errata_ex5_typo_x3x1_invalid :
    ¬ IsValidX3Projection (Ideal.span {ce5F1WithX3X1, ce5F2}) ce5Fp ce5H1 ce5H2 := by
  intro h
  rcases ce5_witness_point with ⟨hfp, hh2, hlft⟩
  have h1 := (mem_spaceCurveLocus_pair.mp (((isValidX3Projection_iff _ _ _ _).mp h).2
    ![2 * Complex.I, -20, -4 * Complex.I] hfp hh2 hlft)).1
  simp only [ce5F1WithX3X1, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1
  have h32 : (32 : ℂ) + 16 * Complex.I = 0 := by
    linear_combination h1 + (16 * Complex.I + 32) * Complex.I_sq
  have hre := congrArg Complex.re h32
  simp at hre

end Papers.arxiv_2503_03390
