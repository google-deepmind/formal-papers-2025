module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo L. Dattori da Silva, André Pedroso
   Kowacs, "Directional Poincaré inequality on compact Lie groups", arXiv:2510.05409v1,
   https://arxiv.org/abs/2510.05409. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2510_05409.DirectionalPoincare

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# $\mathfrak{sl}_2$ Matrix Exponential Conjugation and Tridiagonal Families

This module formalizes Lemma 3.13 (`main.tex:675`) of Dattori da Silva and
Pedroso Kowacs (`arXiv:2510.05409`):

1. **Matrix exponential conjugation for $\mathfrak{sl}_2$ triples (`exp_conj_of_sl2_triple`)**:
   If $X, Y, Z \in \mathbb{C}^{n \times n}$ satisfy $[Z, X] = Y$ and $[Z, Y] = -X$, then
   $\exp(\theta Z) X \exp(-\theta Z) = \cos(\theta) X + \sin(\theta) Y$ for all
   $\theta \in \mathbb{R}$.
2. **Parameter independence of eigenvalues for tridiagonal matrix families
   (Lemma 3.13)**:
   `tridiagHalfIntMatrix` ($C_1(\ell, \theta)$) and `tridiagIntMatrix` ($C_2(\ell, \theta)$) satisfy
   the $\mathfrak{sl}_2$ commutation relations $[X, Y] = Z$, $[Y, Z] = X$, $[X, Z] = -Y$ for
   $X = i C_k(\ell, 0)$ and $Y = i C_k(\ell, \pi/2)$. Consequently $i C_k(\ell, \theta)$ is
   conjugate to the diagonal matrix $Y$, so the eigenvalues of $C_1(\ell, \theta)$ and
   $C_2(\ell, \theta)$ are independent of $\theta \in \mathbb{R}$ and equal
   $\{\pm 1/2, \dots, \pm (2\ell+1)/2\}$ and $\{0, \pm 1, \dots, \pm \ell\}$, respectively.

## Main declarations

* `Papers.arxiv_2510_05409.exp_conj_of_sl2_triple`
* `Papers.arxiv_2510_05409.tridiagHalfIntMatrix`,
  `Papers.arxiv_2510_05409.tridiagIntMatrix`
* `Papers.arxiv_2510_05409.tridiagHalfIntMatrix_isConj_diag`,
  `Papers.arxiv_2510_05409.tridiagIntMatrix_isConj_diag`

## Source correspondence

* `main.tex`:
  * Lemma 3.13: `tridiagHalfIntMatrix_isConj_diag`,
    `tridiagIntMatrix_isConj_diag`.
-/

public section

open Matrix Complex Real Filter
open scoped BigOperators

namespace Papers.arxiv_2510_05409

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedRing
  Matrix.linftyOpNormedAlgebra

/-! ### 1. Matrix exponential conjugation for $\mathfrak{sl}_2$ triples -/

section Sl2Exponential

private def adIter {n : ℕ} (Z X : Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => X
  | m + 1 => Z * adIter Z X m - adIter Z X m * Z

private theorem adIter_eq_binomial {n : ℕ} (Z X : Matrix (Fin n) (Fin n) ℂ) (m : ℕ) :
    adIter Z X m = ∑ j ∈ Finset.range (m + 1),
      ((-1 : ℂ) ^ (m - j) * (Nat.choose m j : ℂ)) • (Z ^ j * X * Z ^ (m - j)) := by
  induction m with
  | zero => simp [adIter]
  | succ m ih =>
      rw [adIter, ih, Finset.mul_sum, Finset.sum_mul]
      have hleft :
          (∑ j ∈ Finset.range (m + 1),
            Z * (((-1 : ℂ) ^ (m - j) * (Nat.choose m j : ℂ)) • (Z ^ j * X * Z ^ (m - j)))) =
          ∑ j ∈ Finset.range (m + 1),
            ((-1 : ℂ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℂ)) •
              (Z ^ (j + 1) * X * Z ^ (m + 1 - (j + 1))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Algebra.mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ',
          Nat.add_sub_add_right]
      have hright :
          (∑ j ∈ Finset.range (m + 1),
            (((-1 : ℂ) ^ (m - j) * (Nat.choose m j : ℂ)) • (Z ^ j * X * Z ^ (m - j))) * Z) =
          -(∑ j ∈ Finset.range (m + 1),
            ((-1 : ℂ) ^ (m + 1 - j) * (Nat.choose m j : ℂ)) • (Z ^ j * X * Z ^ (m + 1 - j))) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [Algebra.smul_mul_assoc, mul_assoc, Nat.succ_sub hjm, pow_succ Z (m - j),
          ← neg_smul, pow_succ (-1 : ℂ) (m - j)]
        congr 1
        ring
      rw [hleft, hright, sub_neg_eq_add]
      let g : ℕ → Matrix (Fin n) (Fin n) ℂ := fun j =>
        ((-1 : ℂ) ^ (m + 1 - j) * (Nat.choose m j : ℂ)) • (Z ^ j * X * Z ^ (m + 1 - j))
      have hsplit_left :
          (∑ j ∈ Finset.range (m + 1),
            ((-1 : ℂ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℂ)) •
              (Z ^ (j + 1) * X * Z ^ (m + 1 - (j + 1)))) =
          (∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℂ)) •
              (Z ^ (j + 1) * X * Z ^ (m + 1 - (j + 1)))) +
          (1 : ℂ) • (Z ^ (m + 1) * X * 1) := by
        rw [Finset.sum_range_succ]; simp
      have hsplit_right :
          (∑ j ∈ Finset.range (m + 1), g j) =
          (∑ j ∈ Finset.range m, g (j + 1)) + g 0 := Finset.sum_range_succ' g m
      have hsplit_rhs :
          (∑ j ∈ Finset.range (m + 2),
            ((-1 : ℂ) ^ (m + 1 - j) * (Nat.choose (m + 1) j : ℂ)) •
              (Z ^ j * X * Z ^ (m + 1 - j))) =
          ((∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℂ)) •
              (Z ^ (j + 1) * X * Z ^ (m + 1 - (j + 1)))) +
            (1 : ℂ) • (Z ^ (m + 1) * X * 1)) +
          ((-1 : ℂ) ^ (m + 1) * (1 : ℂ)) • (1 * X * Z ^ (m + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ']
        simp only [Nat.sub_zero, Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.choose_self,
          Nat.cast_one, mul_one, one_mul, pow_succ']
        ac_rfl
      rw [hsplit_left, hsplit_right, hsplit_rhs]
      have hmid :
          (∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ (m + 1 - (j + 1)) * (Nat.choose m j : ℂ)) •
              (Z ^ (j + 1) * X * Z ^ (m + 1 - (j + 1)))) +
          (∑ j ∈ Finset.range m, g (j + 1)) =
          ∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ (m + 1 - (j + 1)) * (Nat.choose (m + 1) (j + 1) : ℂ)) •
              (Z ^ (j + 1) * X * Z ^ (m + 1 - (j + 1))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [g]
        rw [← add_smul]
        congr 1
        have hch : (Nat.choose (m + 1) (j + 1) : ℂ) =
            (Nat.choose m j : ℂ) + (Nat.choose m (j + 1) : ℂ) := by
          exact_mod_cast Nat.choose_succ_succ m j
        rw [hch]
        ring
      have hg0 : g 0 = ((-1 : ℂ) ^ (m + 1) * (1 : ℂ)) • (1 * X * Z ^ (m + 1)) := by
        simp [g]
      rw [add_assoc, add_left_comm ((1 : ℂ) • (Z ^ (m + 1) * X * 1)), ← add_assoc, hmid, hg0,
        ← add_assoc]

/-- If `X, Y, Z` are complex `n × n` matrices satisfying `[Z, X] = Y` and `[Z, Y] = -X`, then
`exp(\theta Z) X exp(-\theta Z) = \cos(\theta) X + \sin(\theta) Y`
for every `\theta \in \mathbb{R}`. -/
theorem exp_conj_of_sl2_triple {n : ℕ} (X Y Z : Matrix (Fin n) (Fin n) ℂ)
    (hZX : Z * X - X * Z = Y) (hZY : Z * Y - Y * Z = -X) (θ : ℝ) :
    NormedSpace.exp ((θ : ℂ) • Z) * X * NormedSpace.exp (-(θ : ℂ) • Z) =
      (Real.cos θ : ℂ) • X + (Real.sin θ : ℂ) • Y := by
  have had_even_odd : ∀ k : ℕ,
      adIter Z X (2 * k) = ((-1 : ℂ) ^ k) • X ∧ adIter Z X (2 * k + 1) = ((-1 : ℂ) ^ k) • Y := by
    intro k
    induction k with
    | zero =>
        simp [adIter, hZX]
    | succ k ih =>
        obtain ⟨heven, hodd⟩ := ih
        have h1 : adIter Z X (2 * (k + 1)) = ((-1 : ℂ) ^ (k + 1)) • X := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring, adIter, hodd,
            Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, hZY, pow_succ]
          module
        have h2 : adIter Z X (2 * (k + 1) + 1) = ((-1 : ℂ) ^ (k + 1)) • Y := by
          rw [adIter, h1, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub, hZX]
        exact ⟨h1, h2⟩
  let u : ℕ → Matrix (Fin n) (Fin n) ℂ := fun j =>
    ((j.factorial : ℂ)⁻¹) • (((θ : ℂ) • Z) ^ j) * X
  let v : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k =>
    ((k.factorial : ℂ)⁻¹) • ((-(θ : ℂ) • Z) ^ k)
  have hu_sum : Summable (fun j => ‖u j‖) := by
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℂ) ((θ : ℂ) • Z)).norm.mul_right ‖X‖
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun j => ?_
    exact (norm_mul_le _ X).trans_eq (by rw [NormedSpace.expSeries_apply_eq])
  have hv_sum : Summable (fun k => ‖v k‖) := by
    have hs := (NormedSpace.expSeries_summable (𝕂 := ℂ) (-(θ : ℂ) • Z)).norm
    exact hs.congr fun k => by rw [NormedSpace.expSeries_apply_eq]
  have hprod :
      NormedSpace.exp ((θ : ℂ) • Z) * X * NormedSpace.exp (-(θ : ℂ) • Z) =
        ∑' m : ℕ, ∑ pq ∈ Finset.antidiagonal m, u pq.1 * v pq.2 := by
    have hexp1 : NormedSpace.exp ((θ : ℂ) • Z) * X = ∑' j, u j := by
      rw [NormedSpace.exp_eq_tsum ℂ]
      have hs := (NormedSpace.expSeries_summable (𝕂 := ℂ) ((θ : ℂ) • Z)).congr
        fun j => NormedSpace.expSeries_apply_eq ((θ : ℂ) • Z) j
      exact (hs.tsum_mul_right X).symm
    have hexp2 : NormedSpace.exp (-(θ : ℂ) • Z) = ∑' k, v k := by
      dsimp only [v]
      rw [NormedSpace.exp_eq_tsum ℂ]
    rw [hexp1, hexp2]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hu_sum hv_sum
  let f : ℕ → Matrix (Fin n) (Fin n) ℂ := fun m =>
    (((m.factorial : ℂ)⁻¹) * (θ : ℂ) ^ m) • adIter Z X m
  have hanti : ∀ m : ℕ, ∑ pq ∈ Finset.antidiagonal m, u pq.1 * v pq.2 = f m := by
    intro m
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => u j * v k)]
    simp only [f, adIter_eq_binomial, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hch_mul :
        ((j.factorial : ℂ)⁻¹) * (((m - j).factorial : ℂ)⁻¹) =
          ((m.factorial : ℂ)⁻¹) * (Nat.choose m j : ℂ) := by
      have hchoose : (Nat.choose m j : ℂ) * (j.factorial : ℂ) * ((m - j).factorial : ℂ) =
          (m.factorial : ℂ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjm
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j),
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j)), hfac]
      linear_combination -hchoose
    have hv_term :
        v (m - j) =
          (((m - j).factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ (m - j) * (θ : ℂ) ^ (m - j))) •
            Z ^ (m - j) := by
      dsimp only [v]
      rw [neg_smul, ← neg_one_smul ℂ ((θ : ℂ) • Z), smul_smul, smul_pow, mul_pow, smul_smul]
    rw [hv_term]
    simp only [u, smul_pow, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc, smul_smul]
    congr 1
    calc ((m - j).factorial : ℂ)⁻¹ *
            ((-1 : ℂ) ^ (m - j) * ((θ : ℂ) ^ (m - j) * (((j.factorial : ℂ)⁻¹) * (θ : ℂ) ^ j)))
        = (((j.factorial : ℂ)⁻¹) * (((m - j).factorial : ℂ)⁻¹)) *
            ((-1 : ℂ) ^ (m - j) * ((θ : ℂ) ^ j * (θ : ℂ) ^ (m - j))) := by ring
      _ = (((m.factorial : ℂ)⁻¹) * (Nat.choose m j : ℂ)) *
            ((-1 : ℂ) ^ (m - j) * (θ : ℂ) ^ (j + (m - j))) := by
            rw [hch_mul, ← pow_add]
      _ = ((m.factorial : ℂ)⁻¹) * ((θ : ℂ) ^ m *
            ((-1 : ℂ) ^ (m - j) * (Nat.choose m j : ℂ))) := by
            rw [Nat.add_sub_of_le hjm]; ring
  have hcos_sum : HasSum (fun k : ℕ => f (2 * k)) ((Real.cos θ : ℂ) • X) := by
    have hc := Complex.hasSum_cos (θ : ℂ)
    rw [← Complex.ofReal_cos] at hc
    have hsmul := hc.smul_const X
    refine hsmul.congr_fun fun k => ?_
    simp only [f, (had_even_odd k).1, smul_smul]
    rw [← Complex.ofReal_pow]
    congr 1
    ring
  have hsin_sum : HasSum (fun k : ℕ => f (2 * k + 1)) ((Real.sin θ : ℂ) • Y) := by
    have hs := Complex.hasSum_sin (θ : ℂ)
    rw [← Complex.ofReal_sin] at hs
    have hsmul := hs.smul_const Y
    refine hsmul.congr_fun fun k => ?_
    simp only [f, (had_even_odd k).2, smul_smul]
    rw [← Complex.ofReal_pow]
    congr 1
    ring
  have htot := hcos_sum.even_add_odd hsin_sum
  rw [hprod]
  simp_rw [hanti]
  exact htot.tsum_eq

end Sl2Exponential

/-! ### 2. Tridiagonal matrix families $C_1(\ell, \theta)$ and $C_2(\ell, \theta)$
(Lemma 3.13) -/

section TridiagonalEigenvalues

/-- The `(2\ell + 2) × (2\ell + 2)` tridiagonal matrix `C_1(\ell, \theta)` from Lemma 3.13
(`main.tex:675`). -/
noncomputable def tridiagHalfIntMatrix (ℓ : ℕ) (θ : ℝ) :
    Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ :=
  Matrix.of fun j k =>
    if (j : ℕ) = (k : ℕ) then
      (Real.sin θ : ℂ) * ((2 * (ℓ : ℂ) + 1 - 2 * (j : ℂ)) / 2)
    else if (k : ℕ) = (j : ℕ) + 1 then
      (Real.cos θ : ℂ) * (((j : ℂ) + 1) / 2)
    else if (j : ℕ) = (k : ℕ) + 1 then
      (Real.cos θ : ℂ) * ((2 * (ℓ : ℂ) + 1 - (k : ℂ)) / 2)
    else 0

/-- Definitional unfolding of `tridiagHalfIntMatrix`. -/
theorem tridiagHalfIntMatrix_def (ℓ : ℕ) (θ : ℝ) :
    tridiagHalfIntMatrix ℓ θ =
      Matrix.of fun j k : Fin (2 * ℓ + 2) =>
        if (j : ℕ) = (k : ℕ) then
          (Real.sin θ : ℂ) * ((2 * (ℓ : ℂ) + 1 - 2 * (j : ℂ)) / 2)
        else if (k : ℕ) = (j : ℕ) + 1 then
          (Real.cos θ : ℂ) * (((j : ℂ) + 1) / 2)
        else if (j : ℕ) = (k : ℕ) + 1 then
          (Real.cos θ : ℂ) * ((2 * (ℓ : ℂ) + 1 - (k : ℂ)) / 2)
        else 0 := (rfl)

/-- The `(2\ell + 1) × (2\ell + 1)` tridiagonal matrix `C_2(\ell, \theta)` from Lemma 3.13
(`main.tex:675`). -/
noncomputable def tridiagIntMatrix (ℓ : ℕ) (θ : ℝ) :
    Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ :=
  Matrix.of fun j k =>
    if (j : ℕ) = (k : ℕ) then
      (Real.sin θ : ℂ) * ((ℓ : ℂ) - (j : ℂ))
    else if (k : ℕ) = (j : ℕ) + 1 then
      (Real.cos θ : ℂ) * (((j : ℂ) + 1) / 2)
    else if (j : ℕ) = (k : ℕ) + 1 then
      (Real.cos θ : ℂ) * ((2 * (ℓ : ℂ) - (k : ℂ)) / 2)
    else 0

/-- Definitional unfolding of `tridiagIntMatrix`. -/
theorem tridiagIntMatrix_def (ℓ : ℕ) (θ : ℝ) :
    tridiagIntMatrix ℓ θ =
      Matrix.of fun j k : Fin (2 * ℓ + 1) =>
        if (j : ℕ) = (k : ℕ) then
          (Real.sin θ : ℂ) * ((ℓ : ℂ) - (j : ℂ))
        else if (k : ℕ) = (j : ℕ) + 1 then
          (Real.cos θ : ℂ) * (((j : ℂ) + 1) / 2)
        else if (j : ℕ) = (k : ℕ) + 1 then
          (Real.cos θ : ℂ) * ((2 * (ℓ : ℂ) - (k : ℂ)) / 2)
        else 0 := (rfl)

/-- **Lemma 3.13, half-integer family**:
For every `\ell \in \mathbb{N}` and `\theta \in \mathbb{R}`, `i C_1(\ell, \theta)` is conjugate
to the diagonal matrix `\mathrm{diag}\big(i\frac{2\ell+1}{2}, i\frac{2\ell-1}{2}, \dots,
-i\frac{2\ell+1}{2}\big)`, so its eigenvalues are independent of `\theta` and equal
`\{\pm 1/2, \pm 3/2, \dots, \pm (2\ell+1)/2\}`. -/
theorem tridiagHalfIntMatrix_isConj_diag (ℓ : ℕ) (θ : ℝ) :
    ∃ U : (Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ)ˣ,
      U.1 * (Complex.I • tridiagHalfIntMatrix ℓ θ) * U⁻¹.1 =
        Matrix.diagonal fun j : Fin (2 * ℓ + 2) =>
          Complex.I * ((2 * (ℓ : ℂ) + 1 - 2 * (j : ℂ)) / 2) := by
  let X := Complex.I • tridiagHalfIntMatrix ℓ 0
  let Y := Complex.I • tridiagHalfIntMatrix ℓ (Real.pi / 2)
  let Z := X * Y - Y * X
  have hY_diag : Y = Matrix.diagonal fun j : Fin (2 * ℓ + 2) =>
      Complex.I * ((2 * (ℓ : ℂ) + 1 - 2 * (j : ℂ)) / 2) := by
    ext j k
    simp only [Y, tridiagHalfIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_pi_div_two,
      Complex.ofReal_one, one_mul, Real.cos_pi_div_two, Complex.ofReal_zero, zero_mul,
      Matrix.diagonal_apply, Fin.ext_iff]
    split_ifs <;> simp
  have hdecomp : Complex.I • tridiagHalfIntMatrix ℓ θ =
      (Real.cos θ : ℂ) • X + (Real.sin θ : ℂ) • Y := by
    ext j k
    simp only [X, Y, tridiagHalfIntMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
      Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul]
    split_ifs <;> ring
  have hZ_entry : ∀ j k : Fin (2 * ℓ + 2),
      Z j k =
        if (k : ℕ) = (j : ℕ) + 1 then (((j : ℂ) + 1) / 2)
        else if (j : ℕ) = (k : ℕ) + 1 then -((2 * (ℓ : ℂ) + 1 - (k : ℂ)) / 2)
        else 0 := by
    intro j k
    have hY_mul : (X * Y) j k = X j k * Y k k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · intro r _ hr
        have hY0 : Y r k = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr]
        rw [hY0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hmul_Y : (Y * X) j k = Y j j * X j k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro r _ hr
        have hY0 : Y j r = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr.symm]
        rw [hY0, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [Z, Matrix.sub_apply, hY_mul, hmul_Y]
    rw [hY_diag]
    simp only [X, tridiagHalfIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_zero,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    by_cases h1 : (k : ℕ) = (j : ℕ) + 1
    · have hne1 : (j : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp only [h1, hne1, ↓reduceIte]
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (((j : ℂ) + 1) / 2) * (Complex.I * ((2 * ↑ℓ + 1 - 2 * ((j : ℂ) + 1)) / 2)) -
              Complex.I * ((2 * ↑ℓ + 1 - 2 * (j : ℂ)) / 2) * (Complex.I * (((j : ℂ) + 1) / 2))
          = (Complex.I * Complex.I) * ((((j : ℂ) + 1) / 2) *
              ((2 * ↑ℓ + 1 - 2 * ((j : ℂ) + 1)) / 2 - (2 * ↑ℓ + 1 - 2 * (j : ℂ)) / 2)) := by ring
        _ = (-1) * ((((j : ℂ) + 1) / 2) * (-1)) := by rw [hI]; congr 2; ring
        _ = ((j : ℂ) + 1) / 2 := by ring
    · by_cases h2 : (j : ℕ) = (k : ℕ) + 1
      · have hne1' : (k : ℕ) + 1 ≠ (k : ℕ) := by omega
        have hne2 : (k : ℕ) ≠ (k : ℕ) + 1 + 1 := by omega
        simp only [h2, hne1', hne2, ↓reduceIte]
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc Complex.I * ((2 * ↑ℓ + 1 - (k : ℂ)) / 2) *
                (Complex.I * ((2 * ↑ℓ + 1 - 2 * (k : ℂ)) / 2)) -
              Complex.I * ((2 * ↑ℓ + 1 - 2 * ((k : ℂ) + 1)) / 2) *
                (Complex.I * ((2 * ↑ℓ + 1 - (k : ℂ)) / 2))
            = (Complex.I * Complex.I) * (((2 * ↑ℓ + 1 - (k : ℂ)) / 2) *
                ((2 * ↑ℓ + 1 - 2 * (k : ℂ)) / 2 - (2 * ↑ℓ + 1 - 2 * ((k : ℂ) + 1)) / 2)) := by ring
          _ = (-1) * (((2 * ↑ℓ + 1 - (k : ℂ)) / 2) * 1) := by rw [hI]; congr 2; ring
          _ = -((2 * ↑ℓ + 1 - (k : ℂ)) / 2) := by ring
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> simp
  have hYZ : Y * Z - Z * Y = X := by
    ext j k
    have hmul_Z : (Y * Z) j k = Y j j * Z j k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro r _ hr
        have hY0 : Y j r = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr.symm]
        rw [hY0, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hZ_mul : (Z * Y) j k = Z j k * Y k k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · intro r _ hr
        have hY0 : Y r k = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr]
        rw [hY0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp only [Matrix.sub_apply, hmul_Z, hZ_mul, hZ_entry]
    rw [hY_diag]
    simp only [X, tridiagHalfIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_zero,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    split_ifs with h1 h2 h3 h4
    · omega
    · have hk : (k : ℂ) = (j : ℂ) + 1 := by exact_mod_cast h1
      rw [hk]; ring
    · omega
    · have hj : (j : ℂ) = (k : ℂ) + 1 := by exact_mod_cast h3
      rw [hj]; ring
    · simp
    · simp
  have hXZ : X * Z - Z * X = -Y := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, hZ_entry]
    rw [hY_diag]
    simp only [X, tridiagHalfIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_zero,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      have hX_diag0 : ∀ a b : Fin (2 * ℓ + 2),
          (if (a : ℕ) = (b : ℕ) then (0 : ℂ)
           else if (b : ℕ) = (a : ℕ) + 1 then (((a : ℂ) + 1) / 2)
           else if (a : ℕ) = (b : ℕ) + 1 then ((2 * (ℓ : ℂ) + 1 - (b : ℂ)) / 2)
           else 0) =
          (if (b : ℕ) = (a : ℕ) + 1 then (((a : ℂ) + 1) / 2)
           else if (a : ℕ) = (b : ℕ) + 1 then ((2 * (ℓ : ℂ) + 1 - (b : ℂ)) / 2)
           else 0) := by
        intro a b; split_ifs with h1 h2 h3 <;> (try omega) <;> rfl
      simp only [↓reduceIte, hX_diag0]
      have hterm_eq : ∀ r : Fin (2 * ℓ + 2),
          ((Complex.I *
              (if (r : ℕ) = (j : ℕ) + 1 then (((j : ℂ) + 1) / 2)
               else if (j : ℕ) = (r : ℕ) + 1 then ((2 * (ℓ : ℂ) + 1 - (r : ℂ)) / 2)
               else 0)) *
            (if (j : ℕ) = (r : ℕ) + 1 then (((r : ℂ) + 1) / 2)
             else if (r : ℕ) = (j : ℕ) + 1 then -((2 * (ℓ : ℂ) + 1 - (j : ℂ)) / 2)
             else 0) -
           (if (r : ℕ) = (j : ℕ) + 1 then (((j : ℂ) + 1) / 2)
            else if (j : ℕ) = (r : ℕ) + 1 then -((2 * (ℓ : ℂ) + 1 - (r : ℂ)) / 2)
            else 0) *
            (Complex.I *
              (if (j : ℕ) = (r : ℕ) + 1 then (((r : ℂ) + 1) / 2)
               else if (r : ℕ) = (j : ℕ) + 1 then ((2 * (ℓ : ℂ) + 1 - (j : ℂ)) / 2)
               else 0))) =
          (if (r : ℕ) = (j : ℕ) + 1 then
              -Complex.I * (((j : ℂ) + 1) * (2 * (ℓ : ℂ) + 1 - (j : ℂ)) / 2)
            else 0) +
          (if (j : ℕ) = (r : ℕ) + 1 then
              Complex.I * (((r : ℂ) + 1) * (2 * (ℓ : ℂ) + 1 - (r : ℂ)) / 2)
            else 0) := by
        intro r
        split_ifs with h1 h2 <;> (try omega) <;> ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ => hterm_eq r,
        Finset.sum_add_distrib]
      have hsucc_sum : (∑ r : Fin (2 * ℓ + 2),
          if (r : ℕ) = (j : ℕ) + 1 then
            -Complex.I * (((j : ℂ) + 1) * (2 * (ℓ : ℂ) + 1 - (j : ℂ)) / 2)
          else 0) =
          if hj : (j : ℕ) + 1 < 2 * ℓ + 2 then
            -Complex.I * (((j : ℂ) + 1) * (2 * (ℓ : ℂ) + 1 - (j : ℂ)) / 2)
          else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
          · simp
          · intro r _ hr
            have : (r : ℕ) ≠ (j : ℕ) + 1 := fun h => hr (Fin.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · refine Finset.sum_eq_zero fun r _ => ?_
          have : (r : ℕ) ≠ (j : ℕ) + 1 := fun h => hj (h ▸ r.isLt)
          simp [this]
      have hpred_sum : (∑ r : Fin (2 * ℓ + 2),
          if (j : ℕ) = (r : ℕ) + 1 then
            Complex.I * (((r : ℂ) + 1) * (2 * (ℓ : ℂ) + 1 - (r : ℂ)) / 2)
          else 0) =
          if hj : 0 < (j : ℕ) then
            Complex.I * ((j : ℂ) * (2 * (ℓ : ℂ) + 2 - (j : ℂ)) / 2)
          else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
          · have hsub : (j : ℕ) = (j : ℕ) - 1 + 1 := by omega
            have hcast : (((j : ℕ) - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ (j : ℕ)), Nat.cast_one]
            rw [ite_eq_left_iff.mpr fun h => absurd hsub h, hcast]
            congr 1; ring
          · intro r _ hr
            have : (j : ℕ) ≠ (r : ℕ) + 1 := fun h => hr (Fin.ext (by dsimp only; omega))
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · refine Finset.sum_eq_zero fun r _ => ?_
          have : (j : ℕ) ≠ (r : ℕ) + 1 := by omega
          simp [this]
      rw [hsucc_sum, hpred_sum]
      by_cases hj0 : (j : ℕ) = 0
      · simp [hj0]
      · by_cases hjtop : (j : ℕ) = 2 * ℓ + 1
        · have hjpos : 0 < (j : ℕ) := by omega
          have hjnot : ¬ ((j : ℕ) + 1 < 2 * ℓ + 2) := by omega
          rw [dite_eq_right_iff.mpr fun h => absurd h hjnot,
            dite_eq_left_iff.mpr fun h => absurd hjpos h, zero_add, hjtop]
          push_cast; ring
        · have hjpos : 0 < (j : ℕ) := by omega
          have hjlt : (j : ℕ) + 1 < 2 * ℓ + 2 := by omega
          rw [dite_eq_left_iff.mpr fun h => absurd hjlt h,
            dite_eq_left_iff.mpr fun h => absurd hjpos h]
          ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hjk]
      simp only [neg_zero]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      split_ifs with h1 h2 h3 h4 h5 h6 <;> (try omega) <;> ring
  have hZX : Z * X - X * Z = Y := by
    have hneg := congrArg Neg.neg hXZ
    simpa [neg_sub] using hneg
  have hZY : Z * Y - Y * Z = -X := by
    have hneg := congrArg Neg.neg hYZ
    simpa [neg_sub] using hneg
  have hexp_θ := exp_conj_of_sl2_triple X Y Z hZX hZY θ
  have hexp_pi := exp_conj_of_sl2_triple X Y Z hZX hZY (Real.pi / 2)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_smul, one_smul, zero_add] at hexp_pi
  have hexp_cancel_l : ∀ c : ℂ, NormedSpace.exp ((-c) • Z) * NormedSpace.exp (c • Z) = 1 := by
    intro c
    have hcomm : Commute ((-c) • Z) (c • Z) := by
      rw [neg_smul]; exact (Commute.refl (c • Z)).neg_left
    exact (NormedSpace.exp_add_of_commute hcomm).symm.trans
      (by rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero])
  have hexp_cancel_r : ∀ c : ℂ, NormedSpace.exp (c • Z) * NormedSpace.exp ((-c) • Z) = 1 := by
    intro c
    simpa using hexp_cancel_l (-c)
  let cpi : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
  let cth : ℂ := (θ : ℂ)
  let U : (Matrix (Fin (2 * ℓ + 2)) (Fin (2 * ℓ + 2)) ℂ)ˣ :=
    { val := NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z)
      inv := NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z)
      val_inv := by
        calc NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z) *
              (NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z))
            = NormedSpace.exp (cpi • Z) *
                (NormedSpace.exp ((-cth) • Z) * NormedSpace.exp (cth • Z)) *
                NormedSpace.exp ((-cpi) • Z) := by simp only [mul_assoc]
          _ = 1 := by rw [hexp_cancel_l, mul_one, hexp_cancel_r]
      inv_val := by
        calc NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z) *
              (NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z))
            = NormedSpace.exp (cth • Z) *
                (NormedSpace.exp ((-cpi) • Z) * NormedSpace.exp (cpi • Z)) *
                NormedSpace.exp ((-cth) • Z) := by simp only [mul_assoc]
          _ = 1 := by rw [hexp_cancel_l, mul_one, hexp_cancel_r] }
  refine ⟨U, ?_⟩
  rw [hdecomp, ← hexp_θ, ← hY_diag, ← hexp_pi]
  change (NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z)) *
      (NormedSpace.exp (cth • Z) * X * NormedSpace.exp (-cth • Z)) *
      (NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z)) =
    NormedSpace.exp (cpi • Z) * X * NormedSpace.exp (-cpi • Z)
  calc NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z) *
        (NormedSpace.exp (cth • Z) * X * NormedSpace.exp (-cth • Z)) *
        (NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z))
      = NormedSpace.exp (cpi • Z) *
          ((NormedSpace.exp ((-cth) • Z) * NormedSpace.exp (cth • Z)) * X *
            (NormedSpace.exp ((-cth) • Z) * NormedSpace.exp (cth • Z))) *
          NormedSpace.exp ((-cpi) • Z) := by simp only [mul_assoc]
    _ = NormedSpace.exp (cpi • Z) * X * NormedSpace.exp (-cpi • Z) := by
        rw [hexp_cancel_l, one_mul, mul_one]

/-- **Lemma 3.13, integer family**:
For every `\ell \in \mathbb{N}` and `\theta \in \mathbb{R}`, `i C_2(\ell, \theta)` is conjugate
to the diagonal matrix `\mathrm{diag}(i\ell, i(\ell-1), \dots, -i\ell)`, so its eigenvalues are
independent of `\theta` and equal `\{0, \pm 1, \dots, \pm \ell\}`. -/
theorem tridiagIntMatrix_isConj_diag (ℓ : ℕ) (θ : ℝ) :
    ∃ U : (Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ)ˣ,
      U.1 * (Complex.I • tridiagIntMatrix ℓ θ) * U⁻¹.1 =
        Matrix.diagonal fun j : Fin (2 * ℓ + 1) =>
          Complex.I * ((ℓ : ℂ) - (j : ℂ)) := by
  let X := Complex.I • tridiagIntMatrix ℓ 0
  let Y := Complex.I • tridiagIntMatrix ℓ (Real.pi / 2)
  let Z := X * Y - Y * X
  have hY_diag : Y = Matrix.diagonal fun j : Fin (2 * ℓ + 1) =>
      Complex.I * ((ℓ : ℂ) - (j : ℂ)) := by
    ext j k
    simp only [Y, tridiagIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_pi_div_two,
      Complex.ofReal_one, one_mul, Real.cos_pi_div_two, Complex.ofReal_zero, zero_mul,
      Matrix.diagonal_apply, Fin.ext_iff]
    split_ifs <;> simp
  have hdecomp : Complex.I • tridiagIntMatrix ℓ θ =
      (Real.cos θ : ℂ) • X + (Real.sin θ : ℂ) • Y := by
    ext j k
    simp only [X, Y, tridiagIntMatrix, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply,
      Real.sin_zero, Real.cos_zero, Real.sin_pi_div_two, Real.cos_pi_div_two,
      Complex.ofReal_zero, Complex.ofReal_one, smul_eq_mul]
    split_ifs <;> ring
  have hZ_entry : ∀ j k : Fin (2 * ℓ + 1),
      Z j k =
        if (k : ℕ) = (j : ℕ) + 1 then (((j : ℂ) + 1) / 2)
        else if (j : ℕ) = (k : ℕ) + 1 then -((2 * (ℓ : ℂ) - (k : ℂ)) / 2)
        else 0 := by
    intro j k
    have hY_mul : (X * Y) j k = X j k * Y k k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · intro r _ hr
        have hY0 : Y r k = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr]
        rw [hY0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hmul_Y : (Y * X) j k = Y j j * X j k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro r _ hr
        have hY0 : Y j r = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr.symm]
        rw [hY0, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    simp only [Z, Matrix.sub_apply, hY_mul, hmul_Y]
    rw [hY_diag]
    simp only [X, tridiagIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_zero,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    by_cases h1 : (k : ℕ) = (j : ℕ) + 1
    · have hne1 : (j : ℕ) ≠ (j : ℕ) + 1 := by omega
      simp only [h1, hne1, ↓reduceIte]
      push_cast
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (((j : ℂ) + 1) / 2) * (Complex.I * ((ℓ : ℂ) - ((j : ℂ) + 1))) -
              Complex.I * ((ℓ : ℂ) - (j : ℂ)) * (Complex.I * (((j : ℂ) + 1) / 2))
          = (Complex.I * Complex.I) * ((((j : ℂ) + 1) / 2) *
              (((ℓ : ℂ) - ((j : ℂ) + 1)) - ((ℓ : ℂ) - (j : ℂ)))) := by ring
        _ = (-1) * ((((j : ℂ) + 1) / 2) * (-1)) := by rw [hI]; congr 2; ring
        _ = ((j : ℂ) + 1) / 2 := by ring
    · by_cases h2 : (j : ℕ) = (k : ℕ) + 1
      · have hne1' : (k : ℕ) + 1 ≠ (k : ℕ) := by omega
        have hne2 : (k : ℕ) ≠ (k : ℕ) + 1 + 1 := by omega
        simp only [h2, hne1', hne2, ↓reduceIte]
        push_cast
        have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
        calc Complex.I * ((2 * (ℓ : ℂ) - (k : ℂ)) / 2) * (Complex.I * ((ℓ : ℂ) - (k : ℂ))) -
                Complex.I * ((ℓ : ℂ) - ((k : ℂ) + 1)) *
                  (Complex.I * ((2 * (ℓ : ℂ) - (k : ℂ)) / 2))
            = (Complex.I * Complex.I) * (((2 * (ℓ : ℂ) - (k : ℂ)) / 2) *
                (((ℓ : ℂ) - (k : ℂ)) - ((ℓ : ℂ) - ((k : ℂ) + 1)))) := by ring
          _ = (-1) * (((2 * (ℓ : ℂ) - (k : ℂ)) / 2) * 1) := by rw [hI]; congr 2; ring
          _ = -((2 * (ℓ : ℂ) - (k : ℂ)) / 2) := by ring
      · simp only [h1, h2, ↓reduceIte]
        split_ifs <;> simp
  have hYZ : Y * Z - Z * Y = X := by
    ext j k
    have hmul_Z : (Y * Z) j k = Y j j * Z j k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · intro r _ hr
        have hY0 : Y j r = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr.symm]
        rw [hY0, zero_mul]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hZ_mul : (Z * Y) j k = Z j k * Y k k := by
      rw [Matrix.mul_apply, Finset.sum_eq_single k]
      · intro r _ hr
        have hY0 : Y r k = 0 := by rw [hY_diag, Matrix.diagonal_apply_ne _ hr]
        rw [hY0, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    simp only [Matrix.sub_apply, hmul_Z, hZ_mul, hZ_entry]
    rw [hY_diag]
    simp only [X, tridiagIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_zero,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    split_ifs with h1 h2 h3 h4
    · omega
    · have hk : (k : ℂ) = (j : ℂ) + 1 := by exact_mod_cast h1
      rw [hk]; ring
    · omega
    · have hj : (j : ℂ) = (k : ℂ) + 1 := by exact_mod_cast h3
      rw [hj]; ring
    · simp
    · simp
  have hXZ : X * Z - Z * X = -Y := by
    ext j k
    simp only [Matrix.sub_apply, Matrix.neg_apply, Matrix.mul_apply, hZ_entry]
    rw [hY_diag]
    simp only [X, tridiagIntMatrix, Matrix.smul_apply, Matrix.of_apply, Real.sin_zero,
      Real.cos_zero, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul,
      Matrix.diagonal_apply, smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      have hX_diag0 : ∀ a b : Fin (2 * ℓ + 1),
          (if (a : ℕ) = (b : ℕ) then (0 : ℂ)
           else if (b : ℕ) = (a : ℕ) + 1 then (((a : ℂ) + 1) / 2)
           else if (a : ℕ) = (b : ℕ) + 1 then ((2 * (ℓ : ℂ) - (b : ℂ)) / 2)
           else 0) =
          (if (b : ℕ) = (a : ℕ) + 1 then (((a : ℂ) + 1) / 2)
           else if (a : ℕ) = (b : ℕ) + 1 then ((2 * (ℓ : ℂ) - (b : ℂ)) / 2)
           else 0) := by
        intro a b; split_ifs with h1 h2 h3 <;> (try omega) <;> rfl
      simp only [↓reduceIte, hX_diag0]
      have hterm_eq : ∀ r : Fin (2 * ℓ + 1),
          ((Complex.I *
              (if (r : ℕ) = (j : ℕ) + 1 then (((j : ℂ) + 1) / 2)
               else if (j : ℕ) = (r : ℕ) + 1 then ((2 * (ℓ : ℂ) - (r : ℂ)) / 2)
               else 0)) *
            (if (j : ℕ) = (r : ℕ) + 1 then (((r : ℂ) + 1) / 2)
             else if (r : ℕ) = (j : ℕ) + 1 then -((2 * (ℓ : ℂ) - (j : ℂ)) / 2)
             else 0) -
           (if (r : ℕ) = (j : ℕ) + 1 then (((j : ℂ) + 1) / 2)
            else if (j : ℕ) = (r : ℕ) + 1 then -((2 * (ℓ : ℂ) - (r : ℂ)) / 2)
            else 0) *
            (Complex.I *
              (if (j : ℕ) = (r : ℕ) + 1 then (((r : ℂ) + 1) / 2)
               else if (r : ℕ) = (j : ℕ) + 1 then ((2 * (ℓ : ℂ) - (j : ℂ)) / 2)
               else 0))) =
          (if (r : ℕ) = (j : ℕ) + 1 then
              -Complex.I * (((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) / 2)
            else 0) +
          (if (j : ℕ) = (r : ℕ) + 1 then
              Complex.I * (((r : ℂ) + 1) * (2 * (ℓ : ℂ) - (r : ℂ)) / 2)
            else 0) := by
        intro r
        split_ifs with h1 h2 <;> (try omega) <;> ring
      rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun r _ => hterm_eq r,
        Finset.sum_add_distrib]
      have hsucc_sum : (∑ r : Fin (2 * ℓ + 1),
          if (r : ℕ) = (j : ℕ) + 1 then
            -Complex.I * (((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) / 2)
          else 0) =
          if hj : (j : ℕ) + 1 < 2 * ℓ + 1 then
            -Complex.I * (((j : ℂ) + 1) * (2 * (ℓ : ℂ) - (j : ℂ)) / 2)
          else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
          · simp
          · intro r _ hr
            have : (r : ℕ) ≠ (j : ℕ) + 1 := fun h => hr (Fin.ext h)
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · refine Finset.sum_eq_zero fun r _ => ?_
          have : (r : ℕ) ≠ (j : ℕ) + 1 := fun h => hj (h ▸ r.isLt)
          simp [this]
      have hpred_sum : (∑ r : Fin (2 * ℓ + 1),
          if (j : ℕ) = (r : ℕ) + 1 then
            Complex.I * (((r : ℂ) + 1) * (2 * (ℓ : ℂ) - (r : ℂ)) / 2)
          else 0) =
          if hj : 0 < (j : ℕ) then
            Complex.I * ((j : ℂ) * (2 * (ℓ : ℂ) + 1 - (j : ℂ)) / 2)
          else 0 := by
        split_ifs with hj
        · rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
          · have hsub : (j : ℕ) = (j : ℕ) - 1 + 1 := by omega
            have hcast : (((j : ℕ) - 1 : ℕ) : ℂ) = (j : ℂ) - 1 := by
              rw [Nat.cast_sub (by omega : 1 ≤ (j : ℕ)), Nat.cast_one]
            rw [ite_eq_left_iff.mpr fun h => absurd hsub h, hcast]
            congr 1; ring
          · intro r _ hr
            have : (j : ℕ) ≠ (r : ℕ) + 1 := fun h => hr (Fin.ext (by dsimp only; omega))
            simp [this]
          · intro hnot; exact absurd (Finset.mem_univ _) hnot
        · refine Finset.sum_eq_zero fun r _ => ?_
          have : (j : ℕ) ≠ (r : ℕ) + 1 := by omega
          simp [this]
      rw [hsucc_sum, hpred_sum]
      by_cases hj0 : (j : ℕ) = 0
      · simp [hj0]
      · by_cases hjtop : (j : ℕ) = 2 * ℓ
        · have hjpos : 0 < (j : ℕ) := by omega
          have hjnot : ¬ ((j : ℕ) + 1 < 2 * ℓ + 1) := by omega
          rw [dite_eq_right_iff.mpr fun h => absurd h hjnot,
            dite_eq_left_iff.mpr fun h => absurd hjpos h, zero_add, hjtop]
          push_cast; ring
        · have hjpos : 0 < (j : ℕ) := by omega
          have hjlt : (j : ℕ) + 1 < 2 * ℓ + 1 := by omega
          rw [dite_eq_left_iff.mpr fun h => absurd hjlt h,
            dite_eq_left_iff.mpr fun h => absurd hjpos h]
          ring
    · rw [ite_eq_right_iff.mpr fun h => absurd h hjk]
      simp only [neg_zero]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : (j : ℕ) ≠ (k : ℕ) := Fin.val_ne_of_ne hjk
      split_ifs with h1 h2 h3 h4 h5 h6 <;> (try omega) <;> ring
  have hZX : Z * X - X * Z = Y := by
    have hneg := congrArg Neg.neg hXZ
    simpa [neg_sub] using hneg
  have hZY : Z * Y - Y * Z = -X := by
    have hneg := congrArg Neg.neg hYZ
    simpa [neg_sub] using hneg
  have hexp_θ := exp_conj_of_sl2_triple X Y Z hZX hZY θ
  have hexp_pi := exp_conj_of_sl2_triple X Y Z hZX hZY (Real.pi / 2)
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one,
    zero_smul, one_smul, zero_add] at hexp_pi
  have hexp_cancel_l : ∀ c : ℂ, NormedSpace.exp ((-c) • Z) * NormedSpace.exp (c • Z) = 1 := by
    intro c
    have hcomm : Commute ((-c) • Z) (c • Z) := by
      rw [neg_smul]; exact (Commute.refl (c • Z)).neg_left
    exact (NormedSpace.exp_add_of_commute hcomm).symm.trans
      (by rw [← add_smul, neg_add_cancel, zero_smul, NormedSpace.exp_zero])
  have hexp_cancel_r : ∀ c : ℂ, NormedSpace.exp (c • Z) * NormedSpace.exp ((-c) • Z) = 1 := by
    intro c
    simpa using hexp_cancel_l (-c)
  let cpi : ℂ := ((Real.pi / 2 : ℝ) : ℂ)
  let cth : ℂ := (θ : ℂ)
  let U : (Matrix (Fin (2 * ℓ + 1)) (Fin (2 * ℓ + 1)) ℂ)ˣ :=
    { val := NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z)
      inv := NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z)
      val_inv := by
        calc NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z) *
              (NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z))
            = NormedSpace.exp (cpi • Z) *
                (NormedSpace.exp ((-cth) • Z) * NormedSpace.exp (cth • Z)) *
                NormedSpace.exp ((-cpi) • Z) := by simp only [mul_assoc]
          _ = 1 := by rw [hexp_cancel_l, mul_one, hexp_cancel_r]
      inv_val := by
        calc NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z) *
              (NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z))
            = NormedSpace.exp (cth • Z) *
                (NormedSpace.exp ((-cpi) • Z) * NormedSpace.exp (cpi • Z)) *
                NormedSpace.exp ((-cth) • Z) := by simp only [mul_assoc]
          _ = 1 := by rw [hexp_cancel_l, mul_one, hexp_cancel_r] }
  refine ⟨U, ?_⟩
  rw [hdecomp, ← hexp_θ, ← hY_diag, ← hexp_pi]
  change (NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z)) *
      (NormedSpace.exp (cth • Z) * X * NormedSpace.exp (-cth • Z)) *
      (NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z)) =
    NormedSpace.exp (cpi • Z) * X * NormedSpace.exp (-cpi • Z)
  calc NormedSpace.exp (cpi • Z) * NormedSpace.exp ((-cth) • Z) *
        (NormedSpace.exp (cth • Z) * X * NormedSpace.exp (-cth • Z)) *
        (NormedSpace.exp (cth • Z) * NormedSpace.exp ((-cpi) • Z))
      = NormedSpace.exp (cpi • Z) *
          ((NormedSpace.exp ((-cth) • Z) * NormedSpace.exp (cth • Z)) * X *
            (NormedSpace.exp ((-cth) • Z) * NormedSpace.exp (cth • Z))) *
          NormedSpace.exp ((-cpi) • Z) := by simp only [mul_assoc]
    _ = NormedSpace.exp (cpi • Z) * X * NormedSpace.exp (-cpi • Z) := by
        rw [hexp_cancel_l, one_mul, mul_one]

end TridiagonalEigenvalues

end Papers.arxiv_2510_05409
