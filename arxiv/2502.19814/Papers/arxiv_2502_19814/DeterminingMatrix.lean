module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazim I. Mahmudov, "Explicit solution of
   second-order delayed discrete equations", arXiv:2502.19814, https://arxiv.org/abs/2502.19814.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Determining Matrix, Delayed IVP, and Binomial Formula (`arXiv:2502.19814v1`)

This module formalizes the foundational objects from Sections 1–2 of Nazim I. Mahmudov,
*Explicit solution of second-order delayed discrete equations* (`arXiv:2502.19814v1`,
`main.tex`):

1. **Forward difference operators & IVP**: `fwdDiff`, `fwdDiffSq`, and the second-order delayed
   discrete initial value problem `IsDelayedDiscreteSol` on `EuclideanSpace ℝ (Fin d)` with
   `Matrix (Fin d) (Fin d) ℝ` coefficients acting via `Matrix.toEuclideanCLM`, together with
   constructive existence and uniqueness (`exists_isDelayedDiscreteSol`,
   `eq_of_isDelayedDiscreteSol`, `existsUnique_isDelayedDiscreteSol`).
2. **Signed binomial coefficients & unit step**: `intChoose` (extending `\binom{a}{b}` by `0` for
   `a < 0`, satisfying Pascal's identity on all `a : ℤ`, `b : ℕ`) and `delayedStep`.
3. **Determining matrix `Q(t; s)`**: `determiningMatrix`, vanishing bounds, edge evaluations,
   scalar-homogeneity in the second matrix argument, explicit low-order table
   (`determiningMatrix_two_zero` through `determiningMatrix_four_three`), commutative binomial
   reduction (`determiningMatrix_comm`), zero-matrix reduction (`determiningMatrix_zero_left`)
   with a compiling counterexample to the paper's `t + 1 = j` index shift
   (`not_determiningMatrix_zero_left_paper`), and the noncommutative binomial formula
   (`add_pow_eq_sum_determiningMatrix`, `add_smul_pow_eq_sum_determiningMatrix`).

## Main declarations

- `Papers.arxiv_2502_19814.matActionCLM`, `Papers.arxiv_2502_19814.matActionCLM_apply`,
  `Papers.arxiv_2502_19814.norm_matActionCLM_le`.
- `Papers.arxiv_2502_19814.fwdDiff`, `Papers.arxiv_2502_19814.fwdDiff_def`,
  `Papers.arxiv_2502_19814.fwdDiffSq`, `Papers.arxiv_2502_19814.fwdDiffSq_def`,
  `Papers.arxiv_2502_19814.fwdDiffSq_eq_sub_two_smul_add`.
- `Papers.arxiv_2502_19814.IsDelayedDiscreteSol`,
  `Papers.arxiv_2502_19814.isDelayedDiscreteSol_iff`,
  `Papers.arxiv_2502_19814.eq_of_isDelayedDiscreteSol`,
  `Papers.arxiv_2502_19814.exists_isDelayedDiscreteSol`,
  `Papers.arxiv_2502_19814.existsUnique_isDelayedDiscreteSol`.
- `Papers.arxiv_2502_19814.intChoose`, `Papers.arxiv_2502_19814.intChoose_def`,
  `Papers.arxiv_2502_19814.intChoose_add_one_succ`, `Papers.arxiv_2502_19814.delayedStep`,
  `Papers.arxiv_2502_19814.delayedStep_def`.
- `Papers.arxiv_2502_19814.determiningMatrix`, `Papers.arxiv_2502_19814.determiningMatrix_def`,
  `Papers.arxiv_2502_19814.determiningMatrix_eq_zero_of_neg`,
  `Papers.arxiv_2502_19814.determiningMatrix_eq_zero_of_le`,
  `Papers.arxiv_2502_19814.determiningMatrix_succ_zero`,
  `Papers.arxiv_2502_19814.determiningMatrix_succ_self`,
  `Papers.arxiv_2502_19814.determiningMatrix_smul_right`,
  `Papers.arxiv_2502_19814.determiningMatrix_comm`,
  `Papers.arxiv_2502_19814.determiningMatrix_comm_step`,
  `Papers.arxiv_2502_19814.determiningMatrix_zero_left`,
  `Papers.arxiv_2502_19814.not_determiningMatrix_zero_left_paper`.
- `Papers.arxiv_2502_19814.add_pow_eq_sum_determiningMatrix`,
  `Papers.arxiv_2502_19814.add_smul_pow_eq_sum_determiningMatrix`.

## Source correspondence

Anchored to compiled `main.tex`:
- Section 1 notations & IVP (Eq. (1.1), Eq. (1.2), lines 69–154):
  `fwdDiff`, `fwdDiffSq`, `IsDelayedDiscreteSol`, `eq_of_isDelayedDiscreteSol`,
  `exists_isDelayedDiscreteSol`, `existsUnique_isDelayedDiscreteSol`.
- Section 2 unit step & integer binomial convention (lines 228–235, 345–347):
  `delayedStep`, `intChoose`.
- Section 2 determining matrix equation & Remark 1 (Eq. (2.1), lines 257–325):
  `determiningMatrix` and Remark 1 lemmas.
- Section 2 Lemma 3 (Eq. (2.2), lines 416–448):
  `add_pow_eq_sum_determiningMatrix`, `add_smul_pow_eq_sum_determiningMatrix`.

## Formalization Notes

- Section 2, Remark 1(3) (lines 313–322): for `A = 0`, the source states `Q(t + 1; j) = B ^ j`
  when `t + 1 = j` and `0` otherwise; the true condition is `t = j` (see
  `determiningMatrix_zero_left` and `not_determiningMatrix_zero_left_paper`).
-/

public section

namespace Papers.arxiv_2502_19814

open scoped BigOperators Matrix.Norms.L2Operator

open Finset

section MatrixAction

/-- Continuous bilinear pairing sending `(A, v)` to `(Matrix.toEuclideanCLM A) v` on
`EuclideanSpace ℝ (Fin d)`. -/
@[expose] noncomputable def matActionCLM {d : ℕ} :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A
      map_add' := fun A B ↦ map_add (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) A B
      map_smul' := fun c A ↦ map_smul (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)) c A }
    1
    fun A ↦ by
      rw [one_mul]
      exact (Matrix.l2_opNorm_toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le

/-- Application lemma for `matActionCLM`. -/
@[simp, grind =] theorem matActionCLM_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    matActionCLM A v = (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) v :=
  rfl

/-- Operator norm bound for `matActionCLM`. -/
theorem norm_matActionCLM_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    ‖matActionCLM A v‖ ≤ ‖A‖ * ‖v‖ := by
  rw [matActionCLM_apply, ← Matrix.l2_opNorm_toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A]
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A).le_opNorm v

end MatrixAction

section ForwardDifferences

variable {E : Type*}

/-- First-order forward difference `\Delta x(t) = x(t + 1) - x(t)` on `ℤ → E`. -/
@[expose] def fwdDiff [Sub E] (x : ℤ → E) (t : ℤ) : E :=
  x (t + 1) - x t

/-- Definitional unfolding of `fwdDiff`. -/
theorem fwdDiff_def [Sub E] (x : ℤ → E) (t : ℤ) :
    fwdDiff x t = x (t + 1) - x t :=
  rfl

/-- Second-order forward difference `\Delta^2 x(t) = \Delta (\Delta x)(t)` on `ℤ → E`. -/
@[expose] def fwdDiffSq [AddCommGroup E] (x : ℤ → E) (t : ℤ) : E :=
  fwdDiff (fwdDiff x) t

/-- Definitional unfolding of `fwdDiffSq`. -/
theorem fwdDiffSq_def [AddCommGroup E] (x : ℤ → E) (t : ℤ) :
    fwdDiffSq x t = fwdDiff (fwdDiff x) t :=
  rfl

/-- Expanded formula `\Delta^2 x(t) = x(t + 2) - 2 \cdot x(t + 1) + x(t)`. -/
theorem fwdDiffSq_eq_sub_two_smul_add [AddCommGroup E] (x : ℤ → E) (t : ℤ) :
    fwdDiffSq x t = x (t + 2) - (2 : ℕ) • x (t + 1) + x t := by
  simp only [fwdDiffSq_def, fwdDiff_def, add_assoc]
  norm_num only
  rw [two_nsmul]
  abel

/-- Additivity of `fwdDiff`. -/
@[simp] theorem fwdDiff_add [AddCommGroup E] (x y : ℤ → E) (t : ℤ) :
    fwdDiff (fun s ↦ x s + y s) t = fwdDiff x t + fwdDiff y t := by
  simp only [fwdDiff_def]
  abel

/-- Subtraction rule for `fwdDiff`. -/
@[simp] theorem fwdDiff_sub [AddCommGroup E] (x y : ℤ → E) (t : ℤ) :
    fwdDiff (fun s ↦ x s - y s) t = fwdDiff x t - fwdDiff y t := by
  simp only [fwdDiff_def]
  abel

/-- Negation rule for `fwdDiff`. -/
@[simp] theorem fwdDiff_neg [AddCommGroup E] (x : ℤ → E) (t : ℤ) :
    fwdDiff (fun s ↦ -x s) t = -fwdDiff x t := by
  simp only [fwdDiff_def]
  abel

/-- Scalar homogeneity of `fwdDiff`. -/
@[simp] theorem fwdDiff_smul {𝕜 : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (c : 𝕜) (x : ℤ → E) (t : ℤ) :
    fwdDiff (fun s ↦ c • x s) t = c • fwdDiff x t := by
  simp only [fwdDiff_def, smul_sub]

/-- Linear-map commutation with `fwdDiff`. -/
theorem fwdDiff_map_addHom {F : Type*} [AddCommGroup E] [AddCommGroup F] (T : E →+ F)
    (x : ℤ → E) (t : ℤ) :
    fwdDiff (fun s ↦ T (x s)) t = T (fwdDiff x t) := by
  simp only [fwdDiff_def, map_sub]

/-- Left multiplication commutes with `fwdDiff` in a ring. -/
theorem fwdDiff_mul_left {R : Type*} [Ring R] (A : R) (x : ℤ → R) (t : ℤ) :
    fwdDiff (fun s ↦ A * x s) t = A * fwdDiff x t := by
  simp only [fwdDiff_def, mul_sub]

/-- Additivity of `fwdDiffSq`. -/
@[simp] theorem fwdDiffSq_add [AddCommGroup E] (x y : ℤ → E) (t : ℤ) :
    fwdDiffSq (fun s ↦ x s + y s) t = fwdDiffSq x t + fwdDiffSq y t := by
  have h : fwdDiff (fun s ↦ x s + y s) = fun s ↦ fwdDiff x s + fwdDiff y s :=
    funext (fwdDiff_add x y)
  rw [fwdDiffSq_def, h, fwdDiff_add]
  rfl

/-- Subtraction rule for `fwdDiffSq`. -/
@[simp] theorem fwdDiffSq_sub [AddCommGroup E] (x y : ℤ → E) (t : ℤ) :
    fwdDiffSq (fun s ↦ x s - y s) t = fwdDiffSq x t - fwdDiffSq y t := by
  have h : fwdDiff (fun s ↦ x s - y s) = fun s ↦ fwdDiff x s - fwdDiff y s :=
    funext (fwdDiff_sub x y)
  rw [fwdDiffSq_def, h, fwdDiff_sub]
  rfl

/-- Negation rule for `fwdDiffSq`. -/
@[simp] theorem fwdDiffSq_neg [AddCommGroup E] (x : ℤ → E) (t : ℤ) :
    fwdDiffSq (fun s ↦ -x s) t = -fwdDiffSq x t := by
  have h : fwdDiff (fun s ↦ -x s) = fun s ↦ -fwdDiff x s := funext (fwdDiff_neg x)
  rw [fwdDiffSq_def, h, fwdDiff_neg]
  rfl

/-- Scalar homogeneity of `fwdDiffSq`. -/
@[simp] theorem fwdDiffSq_smul {𝕜 : Type*} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (c : 𝕜) (x : ℤ → E) (t : ℤ) :
    fwdDiffSq (fun s ↦ c • x s) t = c • fwdDiffSq x t := by
  have h : fwdDiff (fun s ↦ c • x s) = fun s ↦ c • fwdDiff x s := funext (fwdDiff_smul c x)
  rw [fwdDiffSq_def, h, fwdDiff_smul]
  rfl

/-- Linear-map commutation with `fwdDiffSq`. -/
theorem fwdDiffSq_map_addHom {F : Type*} [AddCommGroup E] [AddCommGroup F] (T : E →+ F)
    (x : ℤ → E) (t : ℤ) :
    fwdDiffSq (fun s ↦ T (x s)) t = T (fwdDiffSq x t) := by
  have h : fwdDiff (fun s ↦ T (x s)) = fun s ↦ T (fwdDiff x s) :=
    funext (fwdDiff_map_addHom T x)
  rw [fwdDiffSq_def, h, fwdDiff_map_addHom]
  rfl

/-- Left multiplication commutes with `fwdDiffSq` in a ring. -/
theorem fwdDiffSq_mul_left {R : Type*} [Ring R] (A : R) (x : ℤ → R) (t : ℤ) :
    fwdDiffSq (fun s ↦ A * x s) t = A * fwdDiffSq x t := by
  have h : fwdDiff (fun s ↦ A * x s) = fun s ↦ A * fwdDiff x s :=
    funext (fwdDiff_mul_left A x)
  rw [fwdDiffSq_def, h, fwdDiff_mul_left]
  rfl

end ForwardDifferences

section IVP

variable {d : ℕ}

/-- A two-sided sequence `y : ℤ → EuclideanSpace ℝ (Fin d)` solves the second-order delayed
discrete initial value problem `\Delta^2 y(t) + A y(t) + B y(t - m) = f(t)` for `t : ℕ`
with initial history `y(t) = φ(t)` for `-m ≤ t ≤ 1`. -/
@[expose]
def IsDelayedDiscreteSol (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d))
    (y : ℤ → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ t : ℕ, fwdDiffSq y t + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t) +
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m)) = f t) ∧
    (∀ t : ℤ, -(m : ℤ) ≤ t → t ≤ 1 → y t = φ t)

/-- Characterization of `IsDelayedDiscreteSol`. -/
theorem isDelayedDiscreteSol_iff (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d))
    (y : ℤ → EuclideanSpace ℝ (Fin d)) :
    IsDelayedDiscreteSol A B m φ f y ↔
      (∀ t : ℕ, fwdDiffSq y t + (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t) +
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m)) = f t) ∧
        (∀ t : ℤ, -(m : ℤ) ≤ t → t ≤ 1 → y t = φ t) :=
  Iff.rfl

private lemma isDelayedDiscreteSol_step {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y : ℤ → EuclideanSpace ℝ (Fin d)} (hy : IsDelayedDiscreteSol A B m φ f y) (t : ℕ) :
    y ((t : ℤ) + 2) =
      (2 : ℕ) • y ((t : ℤ) + 1) - y t -
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (y t) -
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B) (y ((t : ℤ) - m)) + f t := by
  have heq := hy.1 t
  rw [fwdDiffSq_eq_sub_two_smul_add] at heq
  rw [← heq]
  abel

/-- Any two solutions of the same delayed discrete IVP agree on `ℤ_{-m}^∞`. -/
theorem eq_of_isDelayedDiscreteSol {A B : Matrix (Fin d) (Fin d) ℝ} {m : ℕ}
    {φ : ℤ → EuclideanSpace ℝ (Fin d)} {f : ℕ → EuclideanSpace ℝ (Fin d)}
    {y₁ y₂ : ℤ → EuclideanSpace ℝ (Fin d)}
    (hy₁ : IsDelayedDiscreteSol A B m φ f y₁) (hy₂ : IsDelayedDiscreteSol A B m φ f y₂)
    {t : ℤ} (ht : -(m : ℤ) ≤ t) :
    y₁ t = y₂ t := by
  have hnat : ∀ n : ℕ, y₁ n = y₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases n with _ | _ | k
      · exact (hy₁.2 0 (by omega) (by omega)).trans (hy₂.2 0 (by omega) (by omega)).symm
      · exact (hy₁.2 1 (by omega) (by omega)).trans (hy₂.2 1 (by omega) (by omega)).symm
      · have h1 : y₁ ((k : ℤ) + 1) = y₂ ((k : ℤ) + 1) := by
          simpa using ih (k + 1) (by omega)
        have h0 : y₁ k = y₂ k := ih k (by omega)
        have hdel : y₁ ((k : ℤ) - m) = y₂ ((k : ℤ) - m) := by
          by_cases hk : m ≤ k
          · have heq : ((k : ℤ) - m) = ((k - m : ℕ) : ℤ) := by omega
            rw [heq]
            exact ih (k - m) (by omega)
          · have hlt : (k : ℤ) - m ≤ 1 := by omega
            have hge : -(m : ℤ) ≤ (k : ℤ) - m := by omega
            exact (hy₁.2 _ hge hlt).trans (hy₂.2 _ hge hlt).symm
        have hstep1 := isDelayedDiscreteSol_step hy₁ k
        have hstep2 := isDelayedDiscreteSol_step hy₂ k
        have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by omega
        rw [hcast, hstep1, hstep2, h1, h0, hdel]
  by_cases hneg : t ≤ 1
  · exact (hy₁.2 t ht hneg).trans (hy₂.2 t ht hneg).symm
  · have hpos : 0 ≤ t := by omega
    lift t to ℕ using hpos
    exact hnat t

private noncomputable def delayedDiscreteNat (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => φ 0
  | 1 => φ 1
  | t + 2 =>
    (2 : ℕ) • delayedDiscreteNat A B m φ f (t + 1) -
      delayedDiscreteNat A B m φ f t -
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (delayedDiscreteNat A B m φ f t) -
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
        (if _hmt : m ≤ t then delayedDiscreteNat A B m φ f (t - m) else φ ((t : ℤ) - m)) +
      f t
termination_by n => n
decreasing_by all_goals omega

private noncomputable def delayedDiscreteExt (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d))
    (t : ℤ) : EuclideanSpace ℝ (Fin d) :=
  if 0 ≤ t then delayedDiscreteNat A B m φ f t.toNat
  else if -(m : ℤ) ≤ t then φ t
  else 0

/-- Existence of a solution to the second-order delayed discrete IVP, extended by `0` below `-m`. -/
theorem exists_isDelayedDiscreteSol (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃ y : ℤ → EuclideanSpace ℝ (Fin d),
      IsDelayedDiscreteSol A B m φ f y ∧ ∀ t < -(m : ℤ), y t = 0 := by
  refine ⟨delayedDiscreteExt A B m φ f, ⟨?_, ?_⟩, ?_⟩
  · intro t
    have ht0 : 0 ≤ (t : ℤ) := Int.natCast_nonneg t
    have ht1 : 0 ≤ (t : ℤ) + 1 := by omega
    have ht2 : 0 ≤ (t : ℤ) + 2 := by omega
    have hto1 : ((t : ℤ) + 1).toNat = t + 1 := by omega
    have hto2 : ((t : ℤ) + 2).toNat = t + 2 := by omega
    have hdel : delayedDiscreteExt A B m φ f ((t : ℤ) - m) =
        if m ≤ t then delayedDiscreteNat A B m φ f (t - m) else φ ((t : ℤ) - m) := by
      simp only [delayedDiscreteExt]
      by_cases hmt : m ≤ t
      · have hto : ((t : ℤ) - m).toNat = t - m := by omega
        split_ifs with h0 hge
        · simp [hto]
        · omega
        · omega
      · split_ifs with h0 hge
        · omega
        · simp
        · omega
    rw [fwdDiffSq_eq_sub_two_smul_add, hdel]
    simp only [delayedDiscreteExt, ht0, ht1, ht2, ↓reduceIte, Int.toNat_natCast, hto1, hto2]
    have hrec : delayedDiscreteNat A B m φ f (t + 2) =
        (2 : ℕ) • delayedDiscreteNat A B m φ f (t + 1) -
          delayedDiscreteNat A B m φ f t -
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A) (delayedDiscreteNat A B m φ f t) -
          (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) B)
            (if m ≤ t then delayedDiscreteNat A B m φ f (t - m) else φ ((t : ℤ) - m)) +
          f t := by
      simp [delayedDiscreteNat]
    rw [hrec]
    abel
  · intro t htm ht1
    unfold delayedDiscreteExt
    split_ifs with h0
    · have hle : t.toNat ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0' | h1'
      · have htz : t = 0 := by omega
        simp [htz, delayedDiscreteNat]
      · have hto : t = 1 := by omega
        simp [hto, delayedDiscreteNat]
    · rfl
  · intro t ht
    have h0 : ¬ 0 ≤ t := by omega
    have hge : ¬ -(m : ℤ) ≤ t := by omega
    simp [delayedDiscreteExt, h0, hge]

/-- Existence and uniqueness of the solution to the second-order delayed discrete IVP
(normalized to `0` below `-m`). -/
theorem existsUnique_isDelayedDiscreteSol (A B : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (φ : ℤ → EuclideanSpace ℝ (Fin d)) (f : ℕ → EuclideanSpace ℝ (Fin d)) :
    ∃! y : ℤ → EuclideanSpace ℝ (Fin d),
      IsDelayedDiscreteSol A B m φ f y ∧ ∀ t < -(m : ℤ), y t = 0 := by
  rcases exists_isDelayedDiscreteSol A B m φ f with ⟨y, hy, hy0⟩
  refine ⟨y, ⟨hy, hy0⟩, fun z ⟨hz, hz0⟩ ↦ ?_⟩
  funext t
  by_cases htm : -(m : ℤ) ≤ t
  · exact eq_of_isDelayedDiscreteSol hz hy htm
  · have hlt : t < -(m : ℤ) := not_le.mp htm
    exact (hz0 t hlt).trans (hy0 t hlt).symm

end IVP

section IntBinomialAndStep

/-- Signed integer binomial coefficient `\binom{a}{b}` returning `0` whenever `a < 0` or
`a < b`. -/
@[expose] def intChoose (a : ℤ) (b : ℕ) : ℕ :=
  if 0 ≤ a then a.toNat.choose b else 0

/-- Definitional unfolding of `intChoose`. -/
theorem intChoose_def (a : ℤ) (b : ℕ) :
    intChoose a b = if 0 ≤ a then a.toNat.choose b else 0 :=
  rfl

/-- `intChoose` vanishes for negative `a`. -/
@[simp, grind =] theorem intChoose_of_neg {a : ℤ} (ha : a < 0) (b : ℕ) :
    intChoose a b = 0 := by
  simp [intChoose_def, not_le.mpr ha]

/-- `intChoose` agrees with `Nat.choose` on nonnegative integers. -/
@[simp, grind =] theorem intChoose_natCast (n b : ℕ) :
    intChoose (n : ℤ) b = n.choose b := by
  simp [intChoose_def]

/-- `intChoose a 0` is `1` for `0 ≤ a` and `0` for `a < 0`. -/
@[simp, grind =] theorem intChoose_zero_right (a : ℤ) :
    intChoose a 0 = if 0 ≤ a then 1 else 0 := by
  simp [intChoose_def]

/-- `intChoose a b` vanishes whenever `a < (b : ℤ)`. -/
theorem intChoose_eq_zero_of_lt {a : ℤ} {b : ℕ} (hab : a < (b : ℤ)) :
    intChoose a b = 0 := by
  by_cases ha : 0 ≤ a
  · have hlt : a.toNat < b := by omega
    simp [intChoose_def, ha, Nat.choose_eq_zero_of_lt hlt]
  · exact intChoose_of_neg (not_le.mp ha) b

/-- Pascal's identity holds unconditionally for `intChoose a (b + 1)` on all `a : ℤ`
and `b : ℕ`. -/
theorem intChoose_add_one_succ (a : ℤ) (b : ℕ) :
    intChoose (a + 1) (b + 1) = intChoose a (b + 1) + intChoose a b := by
  by_cases ha : 0 ≤ a
  · have ha1 : 0 ≤ a + 1 := by omega
    have hto : (a + 1).toNat = a.toNat + 1 := by omega
    simp only [intChoose_def, ha, ha1, ↓reduceIte, hto]
    linarith [Nat.choose_succ_succ a.toNat b]
  · by_cases ha1 : a + 1 = 0
    · have haneg : a < 0 := by omega
      simp [intChoose_def, ha1, haneg]
    · have ha1_neg : a + 1 < 0 := by omega
      have ha_neg : a < 0 := by omega
      simp [ha1_neg, ha_neg]

/-- Monotonicity of `intChoose` in its top argument. -/
theorem intChoose_le_of_le {a₁ a₂ : ℤ} (h : a₁ ≤ a₂) (b : ℕ) :
    intChoose a₁ b ≤ intChoose a₂ b := by
  by_cases ha1 : 0 ≤ a₁
  · have ha2 : 0 ≤ a₂ := le_trans ha1 h
    simp only [intChoose_def, ha1, ha2, ↓reduceIte]
    exact Nat.choose_le_choose b (by omega)
  · simp [intChoose_of_neg (not_le.mp ha1) b]

/-- Heaviside unit step function `\sigma(t)` on `ℤ`: `1` for `t ≥ 0` and `0` for `t < 0`. -/
@[expose] def delayedStep (t : ℤ) : ℝ :=
  if 0 ≤ t then 1 else 0

/-- Definitional unfolding of `delayedStep`. -/
theorem delayedStep_def (t : ℤ) :
    delayedStep t = if 0 ≤ t then 1 else 0 :=
  rfl

/-- Evaluation of `delayedStep` for `0 ≤ t`. -/
@[simp, grind =] theorem delayedStep_of_nonneg {t : ℤ} (ht : 0 ≤ t) :
    delayedStep t = 1 := by
  simp [delayedStep_def, ht]

/-- Evaluation of `delayedStep` for `t < 0`. -/
@[simp, grind =] theorem delayedStep_of_neg {t : ℤ} (ht : t < 0) :
    delayedStep t = 0 := by
  simp [delayedStep_def, not_le.mpr ht]

end IntBinomialAndStep

section DeterminingMatrix

variable {R : Type*} [Ring R]

/-- Determining matrix `Q(t; s)` associated with `(A, B)` in a ring `R`:
`Q(0; s) = 0`, `Q(1; 0) = 1` (`Q(1; s) = 0` for `s ≠ 0`), and
`Q(t + 1; s) = A * Q(t; s) + B * Q(t; s - 1)` for `t ≥ 1`. -/
@[expose] def determiningMatrix (A B : R) : ℕ → ℤ → R
  | 0, _ => 0
  | 1, s => if s = 0 then 1 else 0
  | t + 2, s => A * determiningMatrix A B (t + 1) s + B * determiningMatrix A B (t + 1) (s - 1)

/-- Definitional evaluation of `determiningMatrix` at `t = 0`. -/
@[simp, grind =] theorem determiningMatrix_zero (A B : R) (s : ℤ) :
    determiningMatrix A B 0 s = 0 :=
  rfl

/-- Definitional evaluation of `determiningMatrix` at `t = 1`. -/
@[simp, grind =] theorem determiningMatrix_one (A B : R) (s : ℤ) :
    determiningMatrix A B 1 s = if s = 0 then 1 else 0 :=
  rfl

/-- Definitional recurrence of `determiningMatrix` at `t + 2`. -/
@[simp, grind =] theorem determiningMatrix_succ_succ (A B : R) (t : ℕ) (s : ℤ) :
    determiningMatrix A B (t + 2) s =
      A * determiningMatrix A B (t + 1) s + B * determiningMatrix A B (t + 1) (s - 1) :=
  rfl

/-- Recurrence `Q(t + 1; s) = A * Q(t; s) + B * Q(t; s - 1)` for all `1 ≤ t`. -/
theorem determiningMatrix_succ_of_pos (A B : R) {t : ℕ} (ht : 1 ≤ t) (s : ℤ) :
    determiningMatrix A B (t + 1) s =
      A * determiningMatrix A B t s + B * determiningMatrix A B t (s - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  exact determiningMatrix_succ_succ A B k s

/-- `determiningMatrix` vanishes for `s < 0`. -/
@[simp, grind =] theorem determiningMatrix_eq_zero_of_neg (A B : R) (t : ℕ) {s : ℤ} (hs : s < 0) :
    determiningMatrix A B t s = 0 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rcases t with _ | t
    · simp [hs.ne]
    · rw [determiningMatrix_succ_succ, ih hs, ih (by omega), mul_zero, mul_zero, add_zero]

/-- `determiningMatrix A B t s` vanishes whenever `(t : ℤ) ≤ s`. -/
theorem determiningMatrix_eq_zero_of_le (A B : R) (t : ℕ) {s : ℤ} (hs : (t : ℤ) ≤ s) :
    determiningMatrix A B t s = 0 := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rcases t with _ | t
    · have hs0 : s ≠ 0 := by omega
      simp [hs0]
    · have hs1 : ((t + 1 : ℕ) : ℤ) ≤ s := by omega
      have hs2 : ((t + 1 : ℕ) : ℤ) ≤ s - 1 := by omega
      rw [determiningMatrix_succ_succ, ih hs1, ih hs2, mul_zero, mul_zero, add_zero]

/-- `Q(t + 1; 0) = A ^ t` for all `t : ℕ`. -/
@[simp, grind =] theorem determiningMatrix_succ_zero (A B : R) (t : ℕ) :
    determiningMatrix A B (t + 1) 0 = A ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [determiningMatrix_succ_succ, ih, determiningMatrix_eq_zero_of_neg A B (t + 1) (by omega),
      mul_zero, add_zero, pow_succ']

/-- `Q(t + 1; t) = B ^ t` for all `t : ℕ`. -/
@[simp, grind =] theorem determiningMatrix_succ_self (A B : R) (t : ℕ) :
    determiningMatrix A B (t + 1) t = B ^ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hgt : ((t + 1 : ℕ) : ℤ) ≤ ((t + 1 : ℕ) : ℤ) := le_rfl
    have hsub : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
    rw [determiningMatrix_succ_succ, determiningMatrix_eq_zero_of_le A B (t + 1) hgt,
      hsub, ih, mul_zero, zero_add, pow_succ']

/-- Scaling the second matrix argument `B ↦ c • B` pulls out `c ^ i` on index `i : ℕ`. -/
theorem determiningMatrix_smul_right {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R] (c : 𝕜)
    (A B : R) (t i : ℕ) :
    determiningMatrix A (c • B) t (i : ℤ) = c ^ i • determiningMatrix A B t (i : ℤ) := by
  induction t generalizing i with
  | zero => simp
  | succ t ih =>
    rcases t with _ | t
    · rcases i with _ | i
      · simp
      · have hne : (i : ℤ) + 1 ≠ 0 := by omega
        simp [hne]
    · rw [determiningMatrix_succ_succ, determiningMatrix_succ_succ, ih i]
      rcases i with _ | i
      · simp
      · have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
        rw [hsub, ih i, mul_smul_comm, smul_mul_smul_comm, ← pow_succ', smul_add]

section Remark1

/-- Explicit table value (Remark 1(1)) for `Q(2; 0)`. -/
theorem determiningMatrix_two_zero (A B : R) : determiningMatrix A B 2 0 = A := by
  simp

/-- Explicit table value (Remark 1(1)) for `Q(2; 1)`. -/
theorem determiningMatrix_two_one (A B : R) : determiningMatrix A B 2 1 = B := by
  simp

/-- Explicit table value (Remark 1(1)) for `Q(3; 0)`. -/
theorem determiningMatrix_three_zero (A B : R) : determiningMatrix A B 3 0 = A ^ 2 :=
  determiningMatrix_succ_zero A B 2

/-- Explicit table value (Remark 1(1)) for `Q(3; 1)`. -/
theorem determiningMatrix_three_one (A B : R) : determiningMatrix A B 3 1 = A * B + B * A := by
  rw [determiningMatrix_succ_succ, determiningMatrix_two_one]
  have hsub : (1 : ℤ) - 1 = 0 := rfl
  rw [hsub, determiningMatrix_two_zero]

/-- Explicit table value (Remark 1(1)) for `Q(3; 2)`. -/
theorem determiningMatrix_three_two (A B : R) : determiningMatrix A B 3 2 = B ^ 2 := by
  have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
  rw [h2, determiningMatrix_succ_self A B 2]

/-- Explicit table value (Remark 1(1)) for `Q(4; 0)`. -/
theorem determiningMatrix_four_zero (A B : R) : determiningMatrix A B 4 0 = A ^ 3 :=
  determiningMatrix_succ_zero A B 3

/-- Explicit table value (Remark 1(1)) for `Q(4; 1)`. -/
theorem determiningMatrix_four_one (A B : R) :
    determiningMatrix A B 4 1 = A * (A * B + B * A) + B * A ^ 2 := by
  rw [determiningMatrix_succ_succ, determiningMatrix_three_one]
  have hsub : (1 : ℤ) - 1 = 0 := rfl
  rw [hsub, determiningMatrix_three_zero]

/-- Explicit table value (Remark 1(1)) for `Q(4; 2)`. -/
theorem determiningMatrix_four_two (A B : R) :
    determiningMatrix A B 4 2 = A * B ^ 2 + B * (A * B + B * A) := by
  rw [determiningMatrix_succ_succ, determiningMatrix_three_two]
  have hsub : (2 : ℤ) - 1 = 1 := rfl
  rw [hsub, determiningMatrix_three_one]

/-- Explicit table value (Remark 1(1)) for `Q(4; 3)`. -/
theorem determiningMatrix_four_three (A B : R) : determiningMatrix A B 4 3 = B ^ 3 := by
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
  rw [h3, determiningMatrix_succ_self A B 3]

/-- Commutative case (Remark 1(2)): when `A * B = B * A`, `Q(t + 1; i)` reduces to the usual
commutative binomial term `\binom{t}{i} A^{t - i} B^i`. -/
theorem determiningMatrix_comm {A B : R} (hAB : Commute A B) (t i : ℕ) :
    determiningMatrix A B (t + 1) (i : ℤ) = (t.choose i : R) * A ^ (t - i) * B ^ i := by
  induction t generalizing i with
  | zero =>
    rcases i with _ | i
    · simp
    · have hne : (i : ℤ) + 1 ≠ 0 := by omega
      simp [hne]
  | succ t ih =>
    rcases i with _ | i
    · simp [pow_succ']
    · have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
      rw [determiningMatrix_succ_succ, ih (i + 1), hsub, ih i]
      by_cases hle : i + 1 ≤ t + 1
      · have hchoose_nat : (t + 1).choose (i + 1) = t.choose (i + 1) + t.choose i := by
          rw [Nat.choose_succ_succ, add_comm]
        have hchoose : ((t + 1).choose (i + 1) : R) =
            (t.choose (i + 1) : R) + (t.choose i : R) := by
          rw [← Nat.cast_add, hchoose_nat]
        have hexp1 : t + 1 - (i + 1) = t - i := by omega
        have hB : B * ((t.choose i : R) * A ^ (t - i) * B ^ i) =
            (t.choose i : R) * A ^ (t - i) * B ^ (i + 1) := by
          calc
            B * ((t.choose i : R) * A ^ (t - i) * B ^ i)
                = (t.choose i : R) * (B * A ^ (t - i)) * B ^ i := by
                  rw [← mul_assoc, ← mul_assoc, (Nat.cast_commute (t.choose i) B).symm.eq,
                    mul_assoc (t.choose i : R)]
            _ = (t.choose i : R) * (A ^ (t - i) * B) * B ^ i := by
                  rw [(hAB.symm.pow_right (t - i)).eq]
            _ = (t.choose i : R) * A ^ (t - i) * B ^ (i + 1) := by
                  rw [← mul_assoc (t.choose i : R) (A ^ (t - i)) B,
                    mul_assoc ((t.choose i : R) * A ^ (t - i)) B (B ^ i), ← pow_succ']
        rw [hchoose, hexp1, add_mul, add_mul, hB]
        congr 1
        by_cases hle' : i + 1 ≤ t
        · have hpow : A * A ^ (t - (i + 1)) = A ^ (t - i) := by
            rw [← pow_succ']
            congr 1
            omega
          calc
            A * ((t.choose (i + 1) : R) * A ^ (t - (i + 1)) * B ^ (i + 1))
                = (t.choose (i + 1) : R) * (A * A ^ (t - (i + 1))) * B ^ (i + 1) := by
                  rw [← mul_assoc, ← mul_assoc, (Nat.cast_commute (t.choose (i + 1)) A).symm.eq,
                    mul_assoc (t.choose (i + 1) : R)]
            _ = (t.choose (i + 1) : R) * A ^ (t - i) * B ^ (i + 1) := by rw [hpow]
        · have hti : t = i := by omega
          subst hti
          simp
      · have hgt1 : t + 1 < i + 1 := not_le.mp hle
        have hgt0 : t < i := by omega
        have hgt2 : t < i + 1 := by omega
        simp [Nat.choose_eq_zero_of_lt hgt1, Nat.choose_eq_zero_of_lt hgt0,
          Nat.choose_eq_zero_of_lt hgt2]

/-- Commutative step-weighted identity matching Remark 1(2):
`Q(t + 1; i) = \sigma(t - i) \cdot \binom{t}{i} A^{t - i} B^i` for `i : ℕ`. -/
theorem determiningMatrix_comm_step [Module ℝ R] {A B : R} (hAB : Commute A B) (t i : ℕ) :
    determiningMatrix A B (t + 1) (i : ℤ) =
      delayedStep ((t : ℤ) - i) • ((t.choose i : R) * A ^ (t - i) * B ^ i) := by
  rw [determiningMatrix_comm hAB t i]
  by_cases hit : i ≤ t
  · have hnn : 0 ≤ (t : ℤ) - i := by omega
    rw [delayedStep_of_nonneg hnn, one_smul]
  · have hlt : t < i := not_le.mp hit
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Repaired Remark 1(3): when `A = 0`, `Q(t + 1; j) = B ^ t` if `j = t` and `0` otherwise. -/
theorem determiningMatrix_zero_left (B : R) (t : ℕ) (j : ℤ) :
    determiningMatrix (0 : R) B (t + 1) j = if j = (t : ℤ) then B ^ t else 0 := by
  induction t generalizing j with
  | zero => simp
  | succ t ih =>
    rw [determiningMatrix_succ_succ, zero_mul, zero_add, ih (j - 1)]
    split_ifs with h1 h2
    · exact (pow_succ' B t).symm
    · omega
    · omega
    · exact mul_zero B

/-- Counterexample to the source Remark 1(3) condition `t + 1 = j` vs `t + 1 ≠ j` (lines 313–322):
with `d = 1`, `B = 1`, `t = 0`, `Q(1; 0) = 1 ≠ 0` and `Q(1; 1) = 0 ≠ B ^ 1`. -/
theorem not_determiningMatrix_zero_left_paper :
    ∃ (B : Matrix (Fin 1) (Fin 1) ℝ) (t j : ℕ),
      determiningMatrix (0 : Matrix (Fin 1) (Fin 1) ℝ) B (t + 1) (j : ℤ) ≠
        if t + 1 = j then B ^ j else 0 := by
  refine ⟨1, 0, 0, ?_⟩
  simp

end Remark1

section NoncommutativeBinomial

/-- **Lemma 3**: noncommutative binomial expansion
`(A + B) ^ t = ∑ i ∈ Finset.range (t + 1), Q(t + 1; i)`. -/
theorem add_pow_eq_sum_determiningMatrix (A B : R) (t : ℕ) :
    (A + B) ^ t = ∑ i ∈ Finset.range (t + 1), determiningMatrix A B (t + 1) i := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    have hA : (∑ i ∈ Finset.range (t + 1), A * determiningMatrix A B (t + 1) (i : ℤ)) =
        ∑ i ∈ Finset.range (t + 2), A * determiningMatrix A B (t + 1) (i : ℤ) := by
      conv_rhs => rw [Finset.sum_range_succ]
      rw [determiningMatrix_eq_zero_of_le A B (t + 1) (le_refl ((t + 1 : ℕ) : ℤ)), mul_zero,
        add_zero]
    have hB : (∑ i ∈ Finset.range (t + 1), B * determiningMatrix A B (t + 1) (i : ℤ)) =
        ∑ i ∈ Finset.range (t + 2), B * determiningMatrix A B (t + 1) ((i : ℤ) - 1) := by
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Nat.cast_zero, zero_sub, determiningMatrix_eq_zero_of_neg A B (t + 1) (by omega),
        mul_zero, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : ((i + 1 : ℕ) : ℤ) - 1 = (i : ℤ) := by omega
      rw [hsub]
    rw [hA, hB, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (determiningMatrix_succ_succ A B t i).symm

/-- Scalar-weighted noncommutative binomial expansion:
`(A + c • B) ^ t = ∑ i ∈ Finset.range (t + 1), c ^ i • Q(t + 1; i)`. -/
theorem add_smul_pow_eq_sum_determiningMatrix {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R]
    (c : 𝕜) (A B : R) (t : ℕ) :
    (A + c • B) ^ t =
      ∑ i ∈ Finset.range (t + 1), c ^ i • determiningMatrix A B (t + 1) i := by
  rw [add_pow_eq_sum_determiningMatrix A (c • B) t]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact determiningMatrix_smul_right c A B (t + 1) i

end NoncommutativeBinomial

end DeterminingMatrix

end Papers.arxiv_2502_19814
