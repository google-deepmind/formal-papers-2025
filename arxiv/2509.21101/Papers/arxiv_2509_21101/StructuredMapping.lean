
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ritwik Prabin Kalita, Anshul Prajapati,
   Punit Sharma, "On structured condition number of rational matrix functions",
   arXiv:2509.21101, https://arxiv.org/abs/2509.21101. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_21101.Basic

/-!
# Structured Vector Mapping Problems and Bilinear Images on the Spectral Unit Ball

This module proves the structured matrix mapping lemmas and bilinear range characterizations
from Section 2 of Kalita, Prajapati, and Sharma (*On structured condition number of rational
matrix functions*, `arXiv:2509.21101`):

1. **Vector conjugation and rank-1/rank-2 spectral norm bounds**: `conjVec`, transpose/adjoint
   identities on `EuclideanSpace ℂ (Fin n)`, and spectral norm bounds for rank-2 scaled-unitary
   operators (`l2OpNorm_rankTwo_le_one`).
2. **Lemma 2.4** (`[MacMT08]`): necessary and sufficient conditions for the existence of a
   matrix $\Delta \in S$ satisfying $\Delta v = u$ ($v \neq 0$) for
   $S \in \{\mathbb{C}^{n \times n}, \mathrm{Sym}(n), \mathrm{Ssym}(n), \mathrm{Herm}(n),
   \mathrm{SHerm}(n)\}$, together with spectral unit-norm attainment (`\|\Delta\|_2 \le 1` when
   `\|v\|_2 = \|u\|_2 = 1`).
3. **Lemma 2.5** (`[MehMS17]`): necessary and sufficient conditions for simultaneous mapping
   $\Delta v = u, \Delta^* v = w$ and $\Delta v = u, \Delta^T v = w$ ($v \neq 0$), together with
   unit-norm attainment for palindromic pairs.
4. **Theorem 3.2** (`[Kar10]`): exact geometric description of the structured bilinear image
   $\mathcal{M}_S(x, y) = \{y^* A x : A \in S,\, \|A\|_2 \le 1\}$ for unit vectors $x, y$ across
   all five symmetry classes.

## Main declarations

- `conjVec`, `inner_conjVec_left`, `inner_toEuclideanLin_conjTranspose`,
  `inner_toEuclideanLin_transpose`, `l2OpNorm_rankTwo_le_one`.
- `exists_symm_mulVec_eq`, `exists_skewSymm_mulVec_eq_iff`, `exists_hermitian_mulVec_eq_iff`,
  `exists_skewHermitian_mulVec_eq_iff` (Lemma 2.4).
- `exists_l2OpNorm_le_one_symm_mulVec_eq`, `exists_l2OpNorm_le_one_skewSymm_mulVec_eq`,
  `exists_l2OpNorm_le_one_hermitian_mulVec_eq`, `exists_l2OpNorm_le_one_skewHermitian_mulVec_eq`.
- `exists_mulVec_and_conjTranspose_mulVec_eq_iff`, `exists_mulVec_and_transpose_mulVec_eq_iff`
  (Lemma 2.5), plus `exists_l2OpNorm_le_one_palindromic_star` and
  `exists_l2OpNorm_le_one_palindromic_transpose`.
- `structuredBilinearImage`, `mem_structuredBilinearImage_univ_iff`,
  `mem_structuredBilinearImage_symm_iff`, `mem_structuredBilinearImage_skewSymm_iff`,
  `mem_structuredBilinearImage_hermitian_iff`, `mem_structuredBilinearImage_skewHermitian_iff`
  (Theorem 3.2).

## Source correspondence

- Lemma 2.4: `exists_symm_mulVec_eq`, `exists_skewSymm_mulVec_eq_iff`,
  `exists_hermitian_mulVec_eq_iff`, `exists_skewHermitian_mulVec_eq_iff`.
- Lemma 2.5: `exists_mulVec_and_conjTranspose_mulVec_eq_iff`,
  `exists_mulVec_and_transpose_mulVec_eq_iff`.
- Theorem 3.2: `structuredBilinearImage` and its five characterizations.
-/

public section

namespace Papers.arxiv_2509_21101

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace
open Complex

section VectorConjugation

variable {n : ℕ}

/-- Entrywise complex conjugate $\overline{x}$ of a vector $x \in \mathbb{C}^n$. -/
@[expose] def conjVec (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ star (x.ofLp i))

@[simp]
theorem conjVec_ofLp (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (conjVec x).ofLp i = star (x.ofLp i) := rfl

@[simp]
theorem conjVec_conjVec (x : EuclideanSpace ℂ (Fin n)) : conjVec (conjVec x) = x := by
  apply WithLp.ofLp_injective 2
  ext i
  simp

@[simp]
theorem norm_conjVec (x : EuclideanSpace ℂ (Fin n)) : ‖conjVec x‖ = ‖x‖ := by
  have hsq : ‖conjVec x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, conjVec_ofLp, norm_star]
  nlinarith [norm_nonneg (conjVec x), norm_nonneg x]

@[simp]
theorem inner_conjVec_conjVec (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪conjVec x, conjVec y⟫_ℂ = star ⟪x, y⟫_ℂ := by
  simp only [PiLp.inner_apply, conjVec_ofLp, RCLike.inner_apply, ← RCLike.star_def,
    star_star, star_sum, star_mul', mul_comm]

theorem inner_conjVec_left (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪conjVec x, y⟫_ℂ = x.ofLp ⬝ᵥ y.ofLp := by
  simp only [PiLp.inner_apply, conjVec_ofLp, RCLike.inner_apply, ← RCLike.star_def,
    star_star, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem inner_conjVec_symm (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪conjVec x, y⟫_ℂ = ⟪conjVec y, x⟫_ℂ := by
  rw [inner_conjVec_left, inner_conjVec_left, dotProduct_comm]

theorem inner_conjVec_right (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪x, conjVec y⟫_ℂ = star ⟪conjVec x, y⟫_ℂ := by
  have h := inner_conjVec_conjVec (conjVec x) y
  rwa [conjVec_conjVec] at h

theorem inner_toEuclideanLin_conjTranspose (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪y, Aᴴ.toEuclideanLin x⟫_ℂ = star ⟪x, A.toEuclideanLin y⟫_ℂ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, RCLike.inner_apply, ← RCLike.star_def, star_sum, star_mul',
    star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem inner_toEuclideanLin_transpose (A : Matrix (Fin n) (Fin n) ℂ)
    (x y : EuclideanSpace ℂ (Fin n)) :
    ⟪y, Aᵀ.toEuclideanLin x⟫_ℂ = ⟪conjVec x, A.toEuclideanLin (conjVec y)⟫_ℂ := by
  simp only [PiLp.inner_apply, conjVec_ofLp, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, RCLike.inner_apply, ← RCLike.star_def, star_star, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem outerMatrix_apply (y x v : EuclideanSpace ℂ (Fin n)) :
    (outerMatrix y x).toEuclideanLin v = ⟪x, v⟫_ℂ • y := by
  apply WithLp.ofLp_injective 2
  ext i
  simp only [Matrix.toLpLin_apply, outerMatrix_def, Matrix.mulVec, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply,
    RCLike.inner_apply, ← RCLike.star_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

theorem star_mul_self_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  rw [Complex.star_def, RCLike.conj_mul, hz]
  norm_num

end VectorConjugation

/-! ### Bessel Inequality and Rank-2 Spectral Norm Bounds -/

section RankTwoNorm

variable {n : ℕ}

/-- Two-vector Bessel inequality: if $e_1 \perp e_2$ with $\|e_1\|_2 \le 1$ and $\|e_2\|_2 \le 1$,
then $|\langle e_1, v \rangle|^2 + |\langle e_2, v \rangle|^2 \le \|v\|_2^2$ for all $v$. -/
theorem norm_sq_inner_add_norm_sq_inner_le {e₁ e₂ : EuclideanSpace ℂ (Fin n)}
    (he₁ : ‖e₁‖ ≤ 1) (he₂ : ‖e₂‖ ≤ 1) (horth : ⟪e₁, e₂⟫_ℂ = 0)
    (v : EuclideanSpace ℂ (Fin n)) :
    ‖⟪e₁, v⟫_ℂ‖ ^ 2 + ‖⟪e₂, v⟫_ℂ‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  let r : EuclideanSpace ℂ (Fin n) := v - ⟪e₁, v⟫_ℂ • e₁ - ⟪e₂, v⟫_ℂ • e₂
  have horth21 : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, horth, map_zero]
  have hre_self (u : EuclideanSpace ℂ (Fin n)) : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  have hr_nonneg : 0 ≤ (⟪r, r⟫_ℂ).re := by rw [hre_self]; exact sq_nonneg _
  have h11 : (⟪e₁, e₁⟫_ℂ).re ≤ 1 := by rw [hre_self]; nlinarith [norm_nonneg e₁]
  have h22 : (⟪e₂, e₂⟫_ℂ).re ≤ 1 := by rw [hre_self]; nlinarith [norm_nonneg e₂]
  have hself (z : ℂ) (w : EuclideanSpace ℂ (Fin n)) :
      (⟪z • w, z • w⟫_ℂ).re = ‖z‖ ^ 2 * (⟪w, w⟫_ℂ).re := by
    rw [inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul]
    simp [Complex.mul_re, sq]
  have hcross (w : EuclideanSpace ℂ (Fin n)) :
      (⟪v, ⟪w, v⟫_ℂ • w⟫_ℂ + ⟪⟪w, v⟫_ℂ • w, v⟫_ℂ).re = 2 * ‖⟪w, v⟫_ℂ‖ ^ 2 := by
    rw [inner_smul_right, inner_smul_left, ← inner_conj_symm w v, ← map_mul]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  have hexpand : ⟪r, r⟫_ℂ =
      ⟪v, v⟫_ℂ - (⟪v, ⟪e₁, v⟫_ℂ • e₁⟫_ℂ + ⟪⟪e₁, v⟫_ℂ • e₁, v⟫_ℂ) -
        (⟪v, ⟪e₂, v⟫_ℂ • e₂⟫_ℂ + ⟪⟪e₂, v⟫_ℂ • e₂, v⟫_ℂ) +
        ⟪⟪e₁, v⟫_ℂ • e₁, ⟪e₁, v⟫_ℂ • e₁⟫_ℂ +
        ⟪⟪e₂, v⟫_ℂ • e₂, ⟪e₂, v⟫_ℂ • e₂⟫_ℂ := by
    simp only [r, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      horth, horth21, mul_zero, sub_zero]
    ring
  have hre : (⟪r, r⟫_ℂ).re =
      (⟪v, v⟫_ℂ).re - (⟪v, ⟪e₁, v⟫_ℂ • e₁⟫_ℂ + ⟪⟪e₁, v⟫_ℂ • e₁, v⟫_ℂ).re -
        (⟪v, ⟪e₂, v⟫_ℂ • e₂⟫_ℂ + ⟪⟪e₂, v⟫_ℂ • e₂, v⟫_ℂ).re +
        (⟪⟪e₁, v⟫_ℂ • e₁, ⟪e₁, v⟫_ℂ • e₁⟫_ℂ).re +
        (⟪⟪e₂, v⟫_ℂ • e₂, ⟪e₂, v⟫_ℂ • e₂⟫_ℂ).re := by
    rw [hexpand]
    simp only [Complex.add_re, Complex.sub_re]
  rw [hre_self v, hcross e₁, hcross e₂, hself, hself] at hre
  nlinarith [sq_nonneg ‖⟪e₁, v⟫_ℂ‖, sq_nonneg ‖⟪e₂, v⟫_ℂ‖]

/-- Spectral norm bound for rank-$\le 2$ operators $A = \sum_{a,b \in \{1,2\}} m_{ab} f_a e_b^*$
where $\{e_1, e_2\}$ and $\{f_1, f_2\}$ are sub-orthonormal pairs and the $2 \times 2$ coefficient
matrix $M = (m_{ab})$ satisfies $M^* M = \rho I_2$ with $\rho \le 1$. -/
theorem l2OpNorm_rankTwo_le_one {e₁ e₂ f₁ f₂ : EuclideanSpace ℂ (Fin n)}
    (he₁ : ‖e₁‖ ≤ 1) (he₂ : ‖e₂‖ ≤ 1) (he_orth : ⟪e₁, e₂⟫_ℂ = 0)
    (hf₁ : ‖f₁‖ ≤ 1) (hf₂ : ‖f₂‖ ≤ 1) (hf_orth : ⟪f₁, f₂⟫_ℂ = 0)
    {m₁₁ m₁₂ m₂₁ m₂₂ : ℂ} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hcol1 : ‖m₁₁‖ ^ 2 + ‖m₂₁‖ ^ 2 = ρ)
    (hcol2 : ‖m₁₂‖ ^ 2 + ‖m₂₂‖ ^ 2 = ρ)
    (hcross : star m₁₁ * m₁₂ + star m₂₁ * m₂₂ = 0) :
    ‖m₁₁ • outerMatrix f₁ e₁ + m₁₂ • outerMatrix f₁ e₂ +
      m₂₁ • outerMatrix f₂ e₁ + m₂₂ • outerMatrix f₂ e₂‖ ≤ 1 := by
  let A := m₁₁ • outerMatrix f₁ e₁ + m₁₂ • outerMatrix f₁ e₂ +
    m₂₁ • outerMatrix f₂ e₁ + m₂₂ • outerMatrix f₂ e₂
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have hAv : A.toEuclideanLin v =
      (m₁₁ * ⟪e₁, v⟫_ℂ + m₁₂ * ⟪e₂, v⟫_ℂ) • f₁ +
      (m₂₁ * ⟪e₁, v⟫_ℂ + m₂₂ * ⟪e₂, v⟫_ℂ) • f₂ := by
    simp only [A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      outerMatrix_apply, smul_smul, add_smul, add_assoc]
  let w₁ : ℂ := m₁₁ * ⟪e₁, v⟫_ℂ + m₁₂ * ⟪e₂, v⟫_ℂ
  let w₂ : ℂ := m₂₁ * ⟪e₁, v⟫_ℂ + m₂₂ * ⟪e₂, v⟫_ℂ
  have horth_f : ⟪w₁ • f₁, w₂ • f₂⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_smul_right, hf_orth, mul_zero, mul_zero]
  have hpyth : ‖A.toEuclideanLin v‖ ^ 2 ≤ ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 := by
    rw [hAv]
    change ‖w₁ • f₁ + w₂ • f₂‖ ^ 2 ≤ ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2
    have hnorm_sq := norm_add_sq (𝕜 := ℂ) (w₁ • f₁) (w₂ • f₂)
    rw [horth_f] at hnorm_sq
    change ‖w₁ • f₁ + w₂ • f₂‖ ^ 2 = ‖w₁ • f₁‖ ^ 2 + 2 * (0 : ℂ).re + ‖w₂ • f₂‖ ^ 2 at hnorm_sq
    rw [Complex.zero_re, mul_zero, add_zero,
      norm_smul, norm_smul, mul_pow, mul_pow] at hnorm_sq
    have hf1_sq : ‖f₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f₁]
    have hf2_sq : ‖f₂‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg f₂]
    have h1 : ‖w₁‖ ^ 2 * ‖f₁‖ ^ 2 ≤ ‖w₁‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hf1_sq (sq_nonneg _) |>.trans_eq (mul_one _)
    have h2 : ‖w₂‖ ^ 2 * ‖f₂‖ ^ 2 ≤ ‖w₂‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hf2_sq (sq_nonneg _) |>.trans_eq (mul_one _)
    linarith
  have h2x2 : ‖w₁‖ ^ 2 + ‖w₂‖ ^ 2 = ρ * (‖⟪e₁, v⟫_ℂ‖ ^ 2 + ‖⟪e₂, v⟫_ℂ‖ ^ 2) := by
    have hnorm_eq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, Complex.star_def]
    apply Complex.ofReal_injective
    rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_add,
      hnorm_eq w₁, hnorm_eq w₂, hnorm_eq ⟪e₁, v⟫_ℂ, hnorm_eq ⟪e₂, v⟫_ℂ,
      ← hcol1, Complex.ofReal_add, hnorm_eq m₁₁, hnorm_eq m₂₁]
    have hcross' : m₁₁ * star m₁₂ + m₂₁ * star m₂₂ = 0 := by
      have hc := congrArg star hcross
      simpa [star_add, star_mul', star_star, mul_comm] using hc
    have heq_ρ : star m₁₂ * m₁₂ + star m₂₂ * m₂₂ = star m₁₁ * m₁₁ + star m₂₁ * m₂₁ := by
      have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) (hcol2.trans hcol1.symm)
      rw [Complex.ofReal_add, Complex.ofReal_add, hnorm_eq, hnorm_eq, hnorm_eq, hnorm_eq] at hc
      exact hc
    simp only [w₁, w₂, star_add, star_mul']
    calc (star m₁₁ * star ⟪e₁, v⟫_ℂ + star m₁₂ * star ⟪e₂, v⟫_ℂ) *
            (m₁₁ * ⟪e₁, v⟫_ℂ + m₁₂ * ⟪e₂, v⟫_ℂ) +
          (star m₂₁ * star ⟪e₁, v⟫_ℂ + star m₂₂ * star ⟪e₂, v⟫_ℂ) *
            (m₂₁ * ⟪e₁, v⟫_ℂ + m₂₂ * ⟪e₂, v⟫_ℂ)
        = (star m₁₁ * m₁₁ + star m₂₁ * m₂₁) * (star ⟪e₁, v⟫_ℂ * ⟪e₁, v⟫_ℂ) +
          (star m₁₂ * m₁₂ + star m₂₂ * m₂₂) * (star ⟪e₂, v⟫_ℂ * ⟪e₂, v⟫_ℂ) +
          (star m₁₁ * m₁₂ + star m₂₁ * m₂₂) * (star ⟪e₁, v⟫_ℂ * ⟪e₂, v⟫_ℂ) +
          (m₁₁ * star m₁₂ + m₂₁ * star m₂₂) * (star ⟪e₂, v⟫_ℂ * ⟪e₁, v⟫_ℂ) := by ring
      _ = (star m₁₁ * m₁₁ + star m₂₁ * m₂₁) * (star ⟪e₁, v⟫_ℂ * ⟪e₁, v⟫_ℂ) +
          (star m₁₂ * m₁₂ + star m₂₂ * m₂₂) * (star ⟪e₂, v⟫_ℂ * ⟪e₂, v⟫_ℂ) := by
          rw [hcross, hcross']; ring
      _ = (star m₁₁ * m₁₁ + star m₂₁ * m₂₁) *
            (star ⟪e₁, v⟫_ℂ * ⟪e₁, v⟫_ℂ + star ⟪e₂, v⟫_ℂ * ⟪e₂, v⟫_ℂ) := by
          rw [heq_ρ]; ring
  have hbessel := norm_sq_inner_add_norm_sq_inner_le he₁ he₂ he_orth v
  change ‖A.toEuclideanLin v‖ ≤ 1 * ‖v‖
  have hbound : ‖A.toEuclideanLin v‖ ^ 2 ≤ (1 * ‖v‖) ^ 2 := by
    rw [one_mul]
    have hnonneg : 0 ≤ ‖⟪e₁, v⟫_ℂ‖ ^ 2 + ‖⟪e₂, v⟫_ℂ‖ ^ 2 := by positivity
    nlinarith
  nlinarith [norm_nonneg (A.toEuclideanLin v), norm_nonneg v]

/-- Orthogonal projection remainder `u - ⟪e, u⟫_ℂ • e` for a unit vector `e`. -/
noncomputable def orthPart (e u : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  u - ⟪e, u⟫_ℂ • e

theorem inner_orthPart {e u : EuclideanSpace ℂ (Fin n)} (he : ‖e‖ = 1) :
    ⟪e, orthPart e u⟫_ℂ = 0 := by
  have he1 : ⟪e, e⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, he]; norm_num
  rw [orthPart, inner_sub_right, inner_smul_right, he1, mul_one, sub_self]

theorem norm_sq_orthPart {e u : EuclideanSpace ℂ (Fin n)} (he : ‖e‖ = 1) :
    ‖⟪e, u⟫_ℂ‖ ^ 2 + ‖orthPart e u‖ ^ 2 = ‖u‖ ^ 2 := by
  have horth : ⟪⟪e, u⟫_ℂ • e, orthPart e u⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_orthPart he, mul_zero]
  have hsum : ⟪e, u⟫_ℂ • e + orthPart e u = u := add_sub_cancel _ _
  have hpyth := norm_add_sq (𝕜 := ℂ) (⟪e, u⟫_ℂ • e) (orthPart e u)
  rw [hsum, horth] at hpyth
  change ‖u‖ ^ 2 = ‖⟪e, u⟫_ℂ • e‖ ^ 2 + 2 * (0 : ℂ).re + ‖orthPart e u‖ ^ 2 at hpyth
  rw [Complex.zero_re, mul_zero, add_zero, norm_smul, he, mul_one] at hpyth
  exact hpyth.symm

/-- Normalized orthogonal direction `w` with `‖w‖ ≤ 1`, `⟪e, w⟫_ℂ = 0`, and
`u = ⟪e, u⟫_ℂ • e + (‖orthPart e u‖ : ℂ) • w`. -/
noncomputable def orthUnit (e u : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  let r := orthPart e u
  if r = 0 then 0 else (‖r‖ : ℂ)⁻¹ • r

theorem norm_orthUnit_le_one (e u : EuclideanSpace ℂ (Fin n)) : ‖orthUnit e u‖ ≤ 1 := by
  dsimp only [orthUnit]
  split_ifs with hr
  · simp
  · have hpos : 0 < ‖orthPart e u‖ := norm_pos_iff.mpr hr
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_cancel₀ hpos.ne']

theorem inner_orthUnit {e u : EuclideanSpace ℂ (Fin n)} (he : ‖e‖ = 1) :
    ⟪e, orthUnit e u⟫_ℂ = 0 := by
  dsimp only [orthUnit]
  split_ifs with hr
  · simp
  · rw [inner_smul_right, inner_orthPart he, mul_zero]

theorem decomp_orthUnit {e u : EuclideanSpace ℂ (Fin n)} :
    u = ⟪e, u⟫_ℂ • e + (‖orthPart e u‖ : ℂ) • orthUnit e u := by
  dsimp only [orthUnit]
  split_ifs with hr
  · rw [hr, norm_zero, Complex.ofReal_zero, zero_smul, add_zero]
    exact sub_eq_zero.mp hr
  · have hpos : (‖orthPart e u‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hr)
    rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
    exact (add_sub_cancel _ _).symm

end RankTwoNorm

/-! ### Unit-Norm Structured Mapping Constructors -/

section StructuredUnitMapping

variable {n : ℕ}

/-- Unit-norm symmetric mapping: for unit vectors $x, u \in \mathbb{C}^n$, there exists
$A \in \mathrm{Sym}(n)$ with $\|A\|_2 \le 1$ and $A x = u$. -/
theorem exists_l2OpNorm_le_one_symm_mulVec_eq {x u : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsSymm ∧ ‖A‖ ≤ 1 ∧ A.toEuclideanLin x = u := by
  let e₁ := x
  let f₁ := conjVec x
  have hf₁ : ‖f₁‖ = 1 := by simp [f₁, hx]
  let α : ℂ := ⟪f₁, u⟫_ℂ
  let β : ℝ := ‖orthPart f₁ u‖
  let f₂ := orthUnit f₁ u
  let e₂ := conjVec f₂
  have he₂ : ‖e₂‖ ≤ 1 := by simpa [e₂] using norm_orthUnit_le_one f₁ u
  have he_orth : ⟪e₁, e₂⟫_ℂ = 0 := by
    have h1 := inner_orthUnit (u := u) hf₁
    have h2 : ⟪e₁, e₂⟫_ℂ = star ⟪f₁, f₂⟫_ℂ := inner_conjVec_right x f₂
    rw [h2, h1, star_zero]
  have hf_orth : ⟪f₁, f₂⟫_ℂ = 0 := inner_orthUnit hf₁
  have hpyth : ‖α‖ ^ 2 + β ^ 2 = 1 := by
    have hp := norm_sq_orthPart (u := u) hf₁
    rw [hu] at hp
    simpa [α, β] using hp
  let A : Matrix (Fin n) (Fin n) ℂ :=
    α • outerMatrix f₁ e₁ + (β : ℂ) • outerMatrix f₁ e₂ +
      (β : ℂ) • outerMatrix f₂ e₁ + (-star α) • outerMatrix f₂ e₂
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    simp [A, outerMatrix_def, Matrix.transpose_apply, Matrix.vecMulVec_apply, e₁, e₂, f₁, f₂,
      conjVec]
    ring
  · refine l2OpNorm_rankTwo_le_one (by simp [e₁, hx]) he₂ he_orth
      (by simp [f₁, hf₁]) (norm_orthUnit_le_one f₁ u) hf_orth (le_refl 1) ?_ ?_ ?_
    · simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), β]
      linarith
    · simp only [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _), norm_neg, norm_star, β]
      linarith
    · simp only [Complex.star_def, Complex.conj_ofReal]
      ring
  · have he₁x : ⟪e₁, x⟫_ℂ = 1 := by simp [e₁, inner_self_eq_norm_sq_to_K, hx]
    have he₂x : ⟪e₂, x⟫_ℂ = 0 := by rw [← inner_conj_symm, he_orth, map_zero]
    simp only [A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      outerMatrix_apply, he₁x, he₂x, one_smul, zero_smul, smul_zero, add_zero]
    exact (decomp_orthUnit (e := f₁) (u := u)).symm

/-- Unit-norm skew-symmetric mapping: for unit vectors $x, u \in \mathbb{C}^n$ with $x^T u = 0$,
there exists $A \in \mathrm{Ssym}(n)$ with $\|A\|_2 \le 1$ and $A x = u$. -/
theorem exists_l2OpNorm_le_one_skewSymm_mulVec_eq {x u : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (horth : ⟪conjVec x, u⟫_ℂ = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, IsSkewSymm A ∧ ‖A‖ ≤ 1 ∧ A.toEuclideanLin x = u := by
  let A : Matrix (Fin n) (Fin n) ℂ :=
    (1 : ℂ) • outerMatrix u x + (0 : ℂ) • outerMatrix u (conjVec u) +
      (0 : ℂ) • outerMatrix (conjVec x) x + (-1 : ℂ) • outerMatrix (conjVec x) (conjVec u)
  have horth_ux : ⟪u, conjVec x⟫_ℂ = 0 := by rw [← inner_conj_symm, horth]; simp
  have horth_x_cu : ⟪x, conjVec u⟫_ℂ = 0 := by
    rw [inner_conjVec_right, horth, star_zero]
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    simp [A, outerMatrix_def, Matrix.transpose_apply, Matrix.neg_apply, Matrix.vecMulVec_apply,
      conjVec]
    ring
  · refine l2OpNorm_rankTwo_le_one (by simp [hx]) (by simp [hu]) horth_x_cu
      (by simp [hu]) (by simp [hx]) horth_ux (le_refl 1) ?_ ?_ ?_
    · norm_num
    · norm_num
    · norm_num
  · have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    have hcu_x : ⟪conjVec u, x⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth_x_cu]; simp
    simp only [A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      outerMatrix_apply, hxx, hcu_x, one_smul, zero_smul, smul_zero,
      add_zero]

/-- Unit-norm Hermitian mapping: for unit vectors $x, u \in \mathbb{C}^n$ with
$x^* u \in \mathbb{R}$, there exists $A \in \mathrm{Herm}(n)$ with $\|A\|_2 \le 1$ and $A x = u$. -/
theorem exists_l2OpNorm_le_one_hermitian_mulVec_eq {x u : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (him : (⟪x, u⟫_ℂ).im = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ A.toEuclideanLin x = u := by
  let α : ℝ := (⟪x, u⟫_ℂ).re
  let β : ℝ := ‖orthPart x u‖
  let w := orthUnit x u
  have hx_inner : ⟪x, u⟫_ℂ = (α : ℂ) := Complex.ext rfl (by simp [him])
  have hpyth : α ^ 2 + β ^ 2 = 1 := by
    have hp := norm_sq_orthPart (u := u) hx
    rw [hu, hx_inner, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    simpa [α, β] using hp
  let A : Matrix (Fin n) (Fin n) ℂ :=
    (α : ℂ) • outerMatrix x x + (β : ℂ) • outerMatrix x w +
      (β : ℂ) • outerMatrix w x + (-α : ℂ) • outerMatrix w w
  refine ⟨A, ?_, ?_, ?_⟩
  · ext i j
    simp [A, outerMatrix_def, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
    ring
  · refine l2OpNorm_rankTwo_le_one (by simp [hx]) (norm_orthUnit_le_one x u) (inner_orthUnit hx)
      (by simp [hx]) (norm_orthUnit_le_one x u) (inner_orthUnit hx) (le_refl 1) ?_ ?_ ?_
    · simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      linarith
    · simp only [Complex.norm_real, norm_neg, Real.norm_eq_abs, sq_abs]
      linarith
    · simp only [Complex.star_def, Complex.conj_ofReal]; ring
  · have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    have hwx : ⟪w, x⟫_ℂ = 0 := by rw [← inner_conj_symm, inner_orthUnit hx, map_zero]
    simp only [A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      outerMatrix_apply, hxx, hwx, one_smul, zero_smul, smul_zero, add_zero]
    have hdec := decomp_orthUnit (e := x) (u := u)
    rw [hx_inner] at hdec
    exact hdec.symm

/-- Unit-norm skew-Hermitian mapping: for unit vectors $x, u \in \mathbb{C}^n$ with
$x^* u \in i\mathbb{R}$, there exists $A \in \mathrm{SHerm}(n)$ with $\|A\|_2 \le 1$ and
$A x = u$. -/
theorem exists_l2OpNorm_le_one_skewHermitian_mulVec_eq {x u : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hre : (⟪x, u⟫_ℂ).re = 0) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, IsSkewHermitian A ∧ ‖A‖ ≤ 1 ∧ A.toEuclideanLin x = u := by
  have him : (⟪x, (-Complex.I) • u⟫_ℂ).im = 0 := by simp [inner_smul_right, hre]
  have hiu : ‖(-Complex.I) • u‖ = 1 := by rw [norm_smul, norm_neg, Complex.norm_I, one_mul, hu]
  obtain ⟨H, hH, hHnorm, hHx⟩ := exists_l2OpNorm_le_one_hermitian_mulVec_eq hx hiu him
  refine ⟨Complex.I • H, ?_, ?_, ?_⟩
  · rw [isSkewHermitian_iff_isHermitian_I_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
    exact hH.neg
  · rw [norm_smul, Complex.norm_I, one_mul]; exact hHnorm
  · simp only [map_smul, LinearMap.smul_apply, hHx, smul_smul]
    have h1 : Complex.I * (-Complex.I) = 1 := by
      calc Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = -(-1) := by rw [Complex.I_mul_I]
        _ = 1 := by ring
    rw [h1, one_smul]

end StructuredUnitMapping

/-! ### Lemma 2.4 (`[MacMT08]`): Structured Mapping Problems -/

section StructuredMappingLemmas

variable {n : ℕ}

/-- **Lemma 2.4(1)**: For $v \neq 0$, there always exists
$\Delta \in \mathbb{C}^{n \times n}$ with $\Delta v = u$. -/
theorem exists_mulVec_eq {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u : EuclideanSpace ℂ (Fin n)) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.toEuclideanLin v = u := by
  have hv2 : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
  refine ⟨(⟪v, v⟫_ℂ)⁻¹ • outerMatrix u v, ?_⟩
  simp only [map_smul, LinearMap.smul_apply, outerMatrix_apply, smul_smul,
    inv_mul_cancel₀ hv2, one_smul]

/-- **Lemma 2.4(2)**: For $v \neq 0$, there always exists a complex
symmetric matrix $\Delta \in \mathrm{Sym}(n)$ with $\Delta v = u$. -/
theorem exists_symm_mulVec_eq {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u : EuclideanSpace ℂ (Fin n)) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsSymm ∧ A.toEuclideanLin v = u := by
  by_cases hu : u = 0
  · subst hu; exact ⟨0, Matrix.isSymm_zero, by simp⟩
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let x := ((‖v‖ : ℂ)⁻¹) • v
    let u₀ := ((‖u‖ : ℂ)⁻¹) • u
    have hx : ‖x‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hu₀ : ‖u₀‖ = 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
        inv_mul_cancel₀ hu_pos.ne']
    obtain ⟨A₀, hA₀_symm, _, hA₀x⟩ := exists_l2OpNorm_le_one_symm_mulVec_eq hx hu₀
    let c : ℂ := (‖u‖ : ℂ) / (‖v‖ : ℂ)
    refine ⟨c • A₀, hA₀_symm.smul c, ?_⟩
    have hv_eq : v = (‖v‖ : ℂ) • x := by
      dsimp only [x]
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
    simp only [map_smul, LinearMap.smul_apply]
    conv_lhs => rhs; rw [hv_eq]
    rw [map_smul, hA₀x, smul_smul]
    dsimp only [c, u₀]
    rw [smul_smul]
    have hc : (‖u‖ : ℂ) / (‖v‖ : ℂ) * (‖v‖ : ℂ) * ((‖u‖ : ℂ))⁻¹ = 1 := by
      have hv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      have hu_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      field_simp [hv_ne, hu_ne]
    rw [hc, one_smul]

/-- **Lemma 2.4(3)**: For $v \neq 0$, there exists a complex skew-symmetric
matrix $\Delta \in \mathrm{Ssym}(n)$ with $\Delta v = u$ if and only if $v^T u = 0$. -/
theorem exists_skewSymm_mulVec_eq_iff {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u : EuclideanSpace ℂ (Fin n)) :
    (∃ A : Matrix (Fin n) (Fin n) ℂ, IsSkewSymm A ∧ A.toEuclideanLin v = u) ↔
      ⟪conjVec v, u⟫_ℂ = 0 := by
  constructor
  · rintro ⟨A, hA, hAv⟩
    have h1 : ⟪conjVec v, u⟫_ℂ = ⟪conjVec v, A.toEuclideanLin v⟫_ℂ := by rw [hAv]
    have h2 : ⟪conjVec v, A.toEuclideanLin v⟫_ℂ = ⟪conjVec v, Aᵀ.toEuclideanLin v⟫_ℂ := by
      rw [inner_toEuclideanLin_transpose, conjVec_conjVec]
    rw [hA, map_neg, LinearMap.neg_apply, inner_neg_right] at h2
    have hzero : ⟪conjVec v, A.toEuclideanLin v⟫_ℂ = 0 := by
      calc ⟪conjVec v, A.toEuclideanLin v⟫_ℂ
          = (2 : ℂ)⁻¹ * (⟪conjVec v, A.toEuclideanLin v⟫_ℂ +
              ⟪conjVec v, A.toEuclideanLin v⟫_ℂ) := by ring
        _ = (2 : ℂ)⁻¹ * (⟪conjVec v, A.toEuclideanLin v⟫_ℂ +
              -⟪conjVec v, A.toEuclideanLin v⟫_ℂ) := by
              conv_lhs => arg 2; arg 2; rw [h2]
        _ = 0 := by ring
    exact h1.trans hzero
  · intro horth
    by_cases hu : u = 0
    · subst hu; exact ⟨0, isSkewSymm_zero, by simp⟩
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let x := ((‖v‖ : ℂ)⁻¹) • v
      let u₀ := ((‖u‖ : ℂ)⁻¹) • u
      have hx : ‖x‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
          inv_mul_cancel₀ hv_pos.ne']
      have hu₀ : ‖u₀‖ = 1 := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hu_pos.le,
          inv_mul_cancel₀ hu_pos.ne']
      have horth₀ : ⟪conjVec x, u₀⟫_ℂ = 0 := by
        have hcx : conjVec x = star ((‖v‖ : ℂ)⁻¹) • conjVec v := by
          apply WithLp.ofLp_injective 2; ext i; simp [x, conjVec]
        rw [hcx, inner_smul_left, inner_smul_right, horth, mul_zero, mul_zero]
      obtain ⟨A₀, hA₀_symm, _, hA₀x⟩ := exists_l2OpNorm_le_one_skewSymm_mulVec_eq hx hu₀ horth₀
      let c : ℂ := (‖u‖ : ℂ) / (‖v‖ : ℂ)
      refine ⟨c • A₀, hA₀_symm.smul, ?_⟩
      have hv_eq : v = (‖v‖ : ℂ) • x := by
        dsimp only [x]
        rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hv_pos.ne'), one_smul]
      simp only [map_smul, LinearMap.smul_apply]
      conv_lhs => rhs; rw [hv_eq]
      rw [map_smul, hA₀x, smul_smul]
      dsimp only [c, u₀]
      rw [smul_smul]
      have hc : (‖u‖ : ℂ) / (‖v‖ : ℂ) * (‖v‖ : ℂ) * ((‖u‖ : ℂ))⁻¹ = 1 := by
        have hv_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
        have hu_ne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        field_simp [hv_ne, hu_ne]
      rw [hc, one_smul]

/-- **Lemma 2.4(4)**: For $v \neq 0$, there exists a Hermitian matrix
$\Delta \in \mathrm{Herm}(n)$ with $\Delta v = u$ if and only if $v^* u \in \mathbb{R}$. -/
theorem exists_hermitian_mulVec_eq_iff {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u : EuclideanSpace ℂ (Fin n)) :
    (∃ A : Matrix (Fin n) (Fin n) ℂ, A.IsHermitian ∧ A.toEuclideanLin v = u) ↔
      (⟪v, u⟫_ℂ).im = 0 := by
  constructor
  · rintro ⟨A, hA, hAv⟩
    have hstar : star ⟪v, u⟫_ℂ = ⟪v, u⟫_ℂ := by
      calc star ⟪v, u⟫_ℂ
          = star ⟪v, A.toEuclideanLin v⟫_ℂ := by rw [hAv]
        _ = ⟪v, Aᴴ.toEuclideanLin v⟫_ℂ := (inner_toEuclideanLin_conjTranspose A v v).symm
        _ = ⟪v, A.toEuclideanLin v⟫_ℂ := by rw [hA.eq]
        _ = ⟪v, u⟫_ℂ := by rw [hAv]
    have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  · intro him
    have hv2 : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    have hv2_im : (⟪v, v⟫_ℂ).im = 0 := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    let α : ℂ := ⟪v, v⟫_ℂ
    let β : ℂ := ⟪v, u⟫_ℂ
    have hβ_star : star β = β :=
      Complex.ext rfl (by change -(⟪v, u⟫_ℂ).im = (⟪v, u⟫_ℂ).im; linarith)
    have hα_star : star α = α :=
      Complex.ext rfl (by change -(⟪v, v⟫_ℂ).im = (⟪v, v⟫_ℂ).im; linarith)
    let A : Matrix (Fin n) (Fin n) ℂ :=
      α⁻¹ • (outerMatrix u v + outerMatrix v u) - (β / α ^ 2) • outerMatrix v v
    refine ⟨A, ?_, ?_⟩
    · ext i j
      simp [A, outerMatrix_def, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        hα_star, hβ_star]
      ring
    · have huv : ⟪u, v⟫_ℂ = β := (inner_conj_symm u v).symm.trans hβ_star
      simp only [A, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, outerMatrix_apply, huv, smul_add, smul_smul]
      change (α⁻¹ * α) • u + (α⁻¹ * β) • v - (β / α ^ 2 * α) • v = u
      have hc1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hv2
      have hc2 : β / α ^ 2 * α = α⁻¹ * β := by field_simp [hv2]
      rw [hc1, one_smul, hc2, add_sub_cancel_right]

/-- **Lemma 2.4(5)**: For $v \neq 0$, there exists a skew-Hermitian matrix
$\Delta \in \mathrm{SHerm}(n)$ with $\Delta v = u$ if and only if $v^* u \in i\mathbb{R}$. -/
theorem exists_skewHermitian_mulVec_eq_iff {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u : EuclideanSpace ℂ (Fin n)) :
    (∃ A : Matrix (Fin n) (Fin n) ℂ, IsSkewHermitian A ∧ A.toEuclideanLin v = u) ↔
      (⟪v, u⟫_ℂ).re = 0 := by
  have hiff : (∃ A : Matrix (Fin n) (Fin n) ℂ, IsSkewHermitian A ∧ A.toEuclideanLin v = u) ↔
      (∃ H : Matrix (Fin n) (Fin n) ℂ, H.IsHermitian ∧ H.toEuclideanLin v = (-Complex.I) • u) := by
    constructor
    · rintro ⟨A, hA, hAv⟩
      refine ⟨(-Complex.I) • A, ?_, ?_⟩
      · have hIA := isSkewHermitian_iff_isHermitian_I_smul.mp hA
        ext i j
        have hij := congrFun (congrFun hIA.eq i) j
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, neg_mul] at hij ⊢
        rw [star_neg, hij]
      · simp only [map_smul, LinearMap.smul_apply, hAv]
    · rintro ⟨H, hH, hHv⟩
      refine ⟨Complex.I • H, ?_, ?_⟩
      · rw [isSkewHermitian_iff_isHermitian_I_smul, smul_smul, Complex.I_mul_I, neg_one_smul]
        exact hH.neg
      · simp only [map_smul, LinearMap.smul_apply, hHv, smul_smul]
        have h1 : Complex.I * (-Complex.I) = 1 := by
          calc Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
            _ = -(-1) := by rw [Complex.I_mul_I]
            _ = 1 := by ring
        rw [h1, one_smul]
  rw [hiff, exists_hermitian_mulVec_eq_iff hv]
  simp [inner_smul_right]

/-! ### Lemma 2.5 (`[MehMS17]`): Palindromic Mapping Problems and Unit-Norm Attainment -/

/-- **Lemma 2.5(1)**: For $v \neq 0$, there exists
$\Delta \in \mathbb{C}^{n \times n}$ with $\Delta v = u$ and $\Delta^* v = w$ if and only if
$v^* u = w^* v$. -/
theorem exists_mulVec_and_conjTranspose_mulVec_eq_iff {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u w : EuclideanSpace ℂ (Fin n)) :
    (∃ A : Matrix (Fin n) (Fin n) ℂ, A.toEuclideanLin v = u ∧ Aᴴ.toEuclideanLin v = w) ↔
      ⟪v, u⟫_ℂ = ⟪w, v⟫_ℂ := by
  constructor
  · rintro ⟨A, hAu, hAw⟩
    calc ⟪v, u⟫_ℂ = ⟪v, A.toEuclideanLin v⟫_ℂ := by rw [hAu]
      _ = star ⟪v, Aᴴ.toEuclideanLin v⟫_ℂ := by
          rw [inner_toEuclideanLin_conjTranspose, star_star]
      _ = star ⟪v, w⟫_ℂ := by rw [hAw]
      _ = ⟪w, v⟫_ℂ := inner_conj_symm w v
  · intro heq
    have hv2 : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    let α := ⟪v, v⟫_ℂ
    let β := ⟪v, u⟫_ℂ
    let A : Matrix (Fin n) (Fin n) ℂ :=
      α⁻¹ • (outerMatrix u v + outerMatrix v w) - (β / α ^ 2) • outerMatrix v v
    refine ⟨A, ?_, ?_⟩
    · simp only [A, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, outerMatrix_apply, ← heq, smul_add, smul_smul]
      change (α⁻¹ * α) • u + (α⁻¹ * β) • v - (β / α ^ 2 * α) • v = u
      have hc1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hv2
      have hc2 : β / α ^ 2 * α = α⁻¹ * β := by field_simp [hv2]
      rw [hc1, one_smul, hc2, add_sub_cancel_right]
    · have hα_star : star α = α := by simp [α, inner_self_eq_norm_sq_to_K]
      have hA_conj : Aᴴ =
          α⁻¹ • (outerMatrix v u + outerMatrix w v) - (star β / α ^ 2) • outerMatrix v v := by
        ext r c
        simp [A, outerMatrix_def, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, hα_star]
        ring
      have huv : ⟪u, v⟫_ℂ = star β := (inner_conj_symm u v).symm
      rw [hA_conj]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, outerMatrix_apply, huv, smul_add, smul_smul]
      change (α⁻¹ * star β) • v + (α⁻¹ * α) • w - (star β / α ^ 2 * α) • v = w
      have hc1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hv2
      have hc2 : star β / α ^ 2 * α = α⁻¹ * star β := by field_simp [hv2]
      rw [hc1, one_smul, hc2, add_sub_cancel_left]

/-- **Lemma 2.5(2)**: For $v \neq 0$, there exists
$\Delta \in \mathbb{C}^{n \times n}$ with $\Delta v = u$ and $\Delta^T v = w$ if and only if
$v^T u = w^T v$. -/
theorem exists_mulVec_and_transpose_mulVec_eq_iff {v : EuclideanSpace ℂ (Fin n)} (hv : v ≠ 0)
    (u w : EuclideanSpace ℂ (Fin n)) :
    (∃ A : Matrix (Fin n) (Fin n) ℂ, A.toEuclideanLin v = u ∧ Aᵀ.toEuclideanLin v = w) ↔
      ⟪conjVec v, u⟫_ℂ = ⟪conjVec w, v⟫_ℂ := by
  constructor
  · rintro ⟨A, hAu, hAw⟩
    calc ⟪conjVec v, u⟫_ℂ = ⟪conjVec v, A.toEuclideanLin v⟫_ℂ := by rw [hAu]
      _ = ⟪conjVec v, Aᵀ.toEuclideanLin v⟫_ℂ := by
          rw [inner_toEuclideanLin_transpose, conjVec_conjVec]
      _ = ⟪conjVec v, w⟫_ℂ := by rw [hAw]
      _ = ⟪conjVec w, v⟫_ℂ := inner_conjVec_symm v w
  · intro heq
    have hv2 : ⟪v, v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hv
    let α := ⟪v, v⟫_ℂ
    let β := ⟪conjVec w, v⟫_ℂ
    let z := conjVec v
    let A : Matrix (Fin n) (Fin n) ℂ :=
      α⁻¹ • (outerMatrix u v + outerMatrix z (conjVec w)) - (β / α ^ 2) • outerMatrix z v
    refine ⟨A, ?_, ?_⟩
    · simp only [A, map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, outerMatrix_apply, smul_add, smul_smul]
      change (α⁻¹ * α) • u + (α⁻¹ * β) • z - (β / α ^ 2 * α) • z = u
      have hc1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hv2
      have hc2 : β / α ^ 2 * α = α⁻¹ * β := by field_simp [hv2]
      rw [hc1, one_smul, hc2, add_sub_cancel_right]
    · have hAT : Aᵀ =
          α⁻¹ • (outerMatrix z (conjVec u) + outerMatrix w v) - (β / α ^ 2) • outerMatrix z v := by
        ext r c
        simp [A, outerMatrix_def, Matrix.transpose_apply, Matrix.vecMulVec_apply, z, conjVec]
        ring
      have hcu : ⟪conjVec u, v⟫_ℂ = β := (inner_conjVec_symm u v).trans heq
      rw [hAT]
      simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, outerMatrix_apply, hcu, smul_add, smul_smul]
      change (α⁻¹ * β) • z + (α⁻¹ * α) • w - (β / α ^ 2 * α) • z = w
      have hc1 : α⁻¹ * α = 1 := inv_mul_cancel₀ hv2
      have hc2 : β / α ^ 2 * α = α⁻¹ * β := by field_simp [hv2]
      rw [hc1, one_smul, hc2, add_sub_cancel_left]

/-- Unit-norm $T$-palindromic mapping for $u_1 = \phi y$, $u_2 = \psi y$ ($|\phi| = |\psi| = 1$,
$\|x\|_2 = \|y\|_2 = 1$) when $x^T u_1 = u_2^T x$. -/
theorem exists_l2OpNorm_le_one_palindromic_transpose {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {φ ψ : ℂ} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hcond : φ * ⟪conjVec x, y⟫_ℂ = ψ * ⟪conjVec y, x⟫_ℂ) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ,
      ‖A‖ ≤ 1 ∧ A.toEuclideanLin x = φ • y ∧ Aᵀ.toEuclideanLin x = ψ • y := by
  by_cases hxy : ⟪conjVec x, y⟫_ℂ = 0
  · let u₁ := φ • y
    let u₂ := ψ • y
    have horth1 : ⟪u₁, conjVec x⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_smul_right, hxy, mul_zero, map_zero]
    have horth2 : ⟪x, conjVec u₂⟫_ℂ = 0 := by
      rw [inner_conjVec_right, inner_smul_right, hxy, mul_zero, star_zero]
    have hcu2_x : ⟪conjVec u₂, x⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth2, map_zero]
    let A : Matrix (Fin n) (Fin n) ℂ :=
      (1 : ℂ) • outerMatrix u₁ x + (0 : ℂ) • outerMatrix u₁ (conjVec u₂) +
        (0 : ℂ) • outerMatrix (conjVec x) x + (1 : ℂ) • outerMatrix (conjVec x) (conjVec u₂)
    have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    refine ⟨A, ?_, ?_, ?_⟩
    · refine l2OpNorm_rankTwo_le_one (by simp [hx]) (by simp [u₂, norm_smul, hψ, hy]) horth2
        (by simp [u₁, norm_smul, hφ, hy]) (by simp [hx]) horth1 (le_refl 1) ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
    · simp only [A, map_add, LinearMap.add_apply, outerMatrix_apply, hxx, hcu2_x,
        one_smul, zero_smul, add_zero]
      dsimp only [u₁]
    · have hAT : Aᵀ = outerMatrix (conjVec x) (conjVec u₁) + outerMatrix u₂ x := by
        ext r c
        simp [A, outerMatrix_def, Matrix.transpose_apply, Matrix.vecMulVec_apply, conjVec]
        ring
      have hcu1 : ⟪conjVec u₁, x⟫_ℂ = 0 := by
        rw [inner_conjVec_symm, inner_smul_right, hxy, mul_zero]
      rw [hAT]
      simp only [map_add, LinearMap.add_apply, outerMatrix_apply, hcu1, hxx, zero_smul,
        one_smul, zero_add]
      dsimp only [u₂]
  · rw [inner_conjVec_symm y x] at hcond
    have hφψ : φ = ψ := mul_right_cancel₀ hxy hcond
    subst hφψ
    have hφy : ‖φ • y‖ = 1 := by simp [norm_smul, hφ, hy]
    obtain ⟨A, hAsymm, hAnorm, hAx⟩ := exists_l2OpNorm_le_one_symm_mulVec_eq hx hφy
    exact ⟨A, hAsymm.eq ▸ hAnorm, hAx, by rw [hAsymm.eq]; exact hAx⟩

/-- Unit-norm $*$-palindromic mapping for $u_1 = \phi y$, $u_2 = \psi y$ ($|\phi| = |\psi| = 1$,
$\|x\|_2 = \|y\|_2 = 1$) when $x^* u_1 = u_2^* x$. -/
theorem exists_l2OpNorm_le_one_palindromic_star {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) {φ ψ : ℂ} (hφ : ‖φ‖ = 1) (hψ : ‖ψ‖ = 1)
    (hcond : φ * ⟪x, y⟫_ℂ = star ψ * ⟪y, x⟫_ℂ) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ,
      ‖A‖ ≤ 1 ∧ A.toEuclideanLin x = φ • y ∧ Aᴴ.toEuclideanLin x = ψ • y := by
  by_cases hxy : ⟪x, y⟫_ℂ = 0
  · let u₁ := φ • y
    let u₂ := ψ • y
    have horth1 : ⟪u₁, x⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_smul_right, hxy, mul_zero, map_zero]
    have horth2 : ⟪x, u₂⟫_ℂ = 0 := by rw [inner_smul_right, hxy, mul_zero]
    have hu2_x : ⟪u₂, x⟫_ℂ = 0 := by
      rw [← inner_conj_symm, horth2, map_zero]
    let A : Matrix (Fin n) (Fin n) ℂ :=
      (1 : ℂ) • outerMatrix u₁ x + (0 : ℂ) • outerMatrix u₁ u₂ +
        (0 : ℂ) • outerMatrix x x + (1 : ℂ) • outerMatrix x u₂
    have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
    refine ⟨A, ?_, ?_, ?_⟩
    · refine l2OpNorm_rankTwo_le_one (by simp [hx]) (by simp [u₂, norm_smul, hψ, hy]) horth2
        (by simp [u₁, norm_smul, hφ, hy]) (by simp [hx]) horth1 (le_refl 1) ?_ ?_ ?_
      · norm_num
      · norm_num
      · norm_num
    · simp only [A, map_add, LinearMap.add_apply, outerMatrix_apply, hxx, hu2_x,
        one_smul, zero_smul, add_zero]
      dsimp only [u₁]
    · have hAH : Aᴴ = outerMatrix x u₁ + outerMatrix u₂ x := by
        ext r c
        simp [A, outerMatrix_def, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply]
        ring
      rw [hAH]
      simp only [map_add, LinearMap.add_apply, outerMatrix_apply, horth1, hxx, zero_smul,
        one_smul, zero_add]
      dsimp only [u₂]
  · have hprod_norm : ‖φ * star ψ‖ = 1 := by rw [norm_mul, norm_star, hφ, hψ, mul_one]
    let θ : ℝ := Complex.arg (φ * star ψ) / 2
    let η : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have hη_norm : ‖η‖ = 1 := by
      dsimp only [η]
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hη_sq : η ^ 2 = φ * star ψ := by
      rw [sq, ← Complex.exp_add]
      have h2θ : Complex.I * (θ : ℂ) + Complex.I * (θ : ℂ) =
          (Complex.arg (φ * star ψ) : ℂ) * Complex.I := by
        simp only [θ, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      rw [h2θ]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (φ * star ψ)
      rw [hprod_norm, Complex.ofReal_one, one_mul] at hpolar
      exact hpolar
    have hη_star : star η * η = 1 := star_mul_self_of_norm_one hη_norm
    have hφ_star : star φ * φ = 1 := star_mul_self_of_norm_one hφ
    have hψ_star : star ψ * ψ = 1 := star_mul_self_of_norm_one hψ
    have him : (⟪x, (star η * φ) • y⟫_ℂ).im = 0 := by
      have hrel : star η * φ = η * ψ := by
        calc star η * φ = (star η * φ) * (star ψ * ψ) := by rw [hψ_star, mul_one]
          _ = star η * (φ * star ψ) * ψ := by ring
          _ = star η * (η ^ 2) * ψ := by rw [hη_sq]
          _ = (star η * η) * η * ψ := by rw [sq]; ring
          _ = η * ψ := by rw [hη_star, one_mul]
      have hstar_eq : star (star η * φ * ⟪x, y⟫_ℂ) = star η * φ * ⟪x, y⟫_ℂ := by
        have h1 : star (star η * φ * ⟪x, y⟫_ℂ) = η * (star φ * ⟪y, x⟫_ℂ) := by
          have hxy_star : star ⟪x, y⟫_ℂ = ⟪y, x⟫_ℂ := inner_conj_symm y x
          rw [star_mul', star_mul', star_star, hxy_star]
          ring
        have h2 : star φ * ⟪y, x⟫_ℂ = ψ * ⟪x, y⟫_ℂ := by
          have hc := congrArg star hcond
          simp only [star_mul', star_star] at hc
          simpa only [Complex.star_def, inner_conj_symm y x, inner_conj_symm x y] using hc
        rw [h1, h2, ← mul_assoc, ← hrel]
      rw [inner_smul_right]
      have him0 := congrArg Complex.im hstar_eq
      change -((star η * φ * ⟪x, y⟫_ℂ).im) = (star η * φ * ⟪x, y⟫_ℂ).im at him0
      linarith
    have hu_norm : ‖(star η * φ) • y‖ = 1 := by
      rw [norm_smul, norm_mul, norm_star, hη_norm, hφ, hy]; norm_num
    obtain ⟨H, hH, hHnorm, hHx⟩ := exists_l2OpNorm_le_one_hermitian_mulVec_eq hx hu_norm him
    refine ⟨η • H, ?_, ?_, ?_⟩
    · rw [norm_smul, hη_norm, one_mul]; exact hHnorm
    · simp only [map_smul, LinearMap.smul_apply, hHx, smul_smul]
      have h1 : η * (star η * φ) = φ := by
        calc η * (star η * φ) = (star η * η) * φ := by ring
          _ = φ := by rw [hη_star, one_mul]
      rw [h1]
    · have hconj : (η • H)ᴴ = star η • H := by
        rw [Matrix.conjTranspose_smul, hH.eq]
      have hrel2 : star η * (star η * φ) = ψ := by
        calc star η * (star η * φ) = star (η ^ 2) * φ := by rw [sq, star_mul']; ring
          _ = star (φ * star ψ) * φ := by rw [hη_sq]
          _ = ψ * (star φ * φ) := by rw [star_mul', star_star]; ring
          _ = ψ := by rw [hφ_star, mul_one]
      rw [hconj]
      simp only [map_smul, LinearMap.smul_apply, hHx, smul_smul, hrel2]

end StructuredMappingLemmas

/-! ### Theorem 3.2 (`[Kar10]`): Structured Bilinear Image on the Spectral Unit Ball -/

section StructuredBilinearRange

variable {n : ℕ}

/-- Structured bilinear image $\mathcal{M}_S(x, y) = \{y^* A x : A \in S,\, \|A\|_2 \le 1\}$
(Theorem 3.2). -/
@[expose] def structuredBilinearImage (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (x y : EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {z : ℂ | ∃ A ∈ S, ‖A‖ ≤ 1 ∧ ⟪y, A.toEuclideanLin x⟫_ℂ = z}

/-- Definitional expansion of `structuredBilinearImage`. -/
theorem structuredBilinearImage_def (S : Set (Matrix (Fin n) (Fin n) ℂ))
    (x y : EuclideanSpace ℂ (Fin n)) :
    structuredBilinearImage S x y =
      {z : ℂ | ∃ A ∈ S, ‖A‖ ≤ 1 ∧ ⟪y, A.toEuclideanLin x⟫_ℂ = z} := rfl

/-- Unstructured bilinear range (Theorem 3.2): For $S = \mathbb{C}^{n \times n}$ and unit
vectors $x, y \in \mathbb{C}^n$, $\mathcal{M}_{\mathbb{C}^{n \times n}}(x, y) =
\{z \in \mathbb{C} : |z| \le 1\}$. -/
theorem mem_structuredBilinearImage_univ_iff {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    z ∈ structuredBilinearImage Set.univ x y ↔ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨A, _, hAnorm, rfl⟩
    have hcs := norm_inner_le_norm (𝕜 := ℂ) y (A.toEuclideanLin x)
    have hop := Matrix.l2_opNorm_mulVec A x
    change ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ at hop
    rw [hy, one_mul] at hcs
    rw [hx, mul_one] at hop
    exact hcs.trans (hop.trans hAnorm)
  · intro hz
    refine ⟨z • outerMatrix y x, Set.mem_univ _, ?_, ?_⟩
    · rw [norm_smul]
      have hm := l2OpNorm_outerMatrix hx hy
      nlinarith [norm_nonneg z]
    · simp only [map_smul, LinearMap.smul_apply, inner_smul_right,
        inner_outerMatrix_self hx hy, mul_one]

/-- Symmetric bilinear range (Theorem 3.2): For $S = \mathrm{Sym}(n)$ and unit vectors
$x, y \in \mathbb{C}^n$, $\mathcal{M}_{\mathrm{Sym}(n)}(x, y) = \{z \in \mathbb{C} :
|z| \le 1\}$. -/
theorem mem_structuredBilinearImage_symm_iff {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    z ∈ structuredBilinearImage {A | A.IsSymm} x y ↔ ‖z‖ ≤ 1 := by
  constructor
  · rintro ⟨A, _, hAnorm, rfl⟩
    have hcs := norm_inner_le_norm (𝕜 := ℂ) y (A.toEuclideanLin x)
    have hop := Matrix.l2_opNorm_mulVec A x
    change ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ at hop
    rw [hy, one_mul] at hcs
    rw [hx, mul_one] at hop
    exact hcs.trans (hop.trans hAnorm)
  · intro hz
    obtain ⟨A₀, hA₀_symm, hA₀_norm, hA₀x⟩ := exists_l2OpNorm_le_one_symm_mulVec_eq hx hy
    refine ⟨z • A₀, hA₀_symm.smul z, ?_, ?_⟩
    · rw [norm_smul]
      nlinarith [norm_nonneg z]
    · have hynorm : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
      simp only [map_smul, LinearMap.smul_apply, inner_smul_right, hA₀x, hynorm, mul_one]

/-- Skew-symmetric bilinear range (Theorem 3.2): For $S = \mathrm{Ssym}(n)$ and unit vectors
$x, y \in \mathbb{C}^n$, $\mathcal{M}_{\mathrm{Ssym}(n)}(x, y) = \{z \in \mathbb{C} :
|z| \le \sqrt{1 - |y^T x|^2}\}$. -/
theorem mem_structuredBilinearImage_skewSymm_iff {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    z ∈ structuredBilinearImage {A | IsSkewSymm A} x y ↔
      ‖z‖ ≤ Real.sqrt (1 - ‖⟪conjVec y, x⟫_ℂ‖ ^ 2) := by
  let cy := conjVec y
  have hcy : ‖cy‖ = 1 := by simp [cy, hy]
  let γ : ℂ := ⟪cy, x⟫_ℂ
  let c : ℝ := ‖orthPart cy x‖
  let w := orthUnit cy x
  have hc_eq : c = Real.sqrt (1 - ‖γ‖ ^ 2) := by
    have hp := norm_sq_orthPart (u := x) hcy
    rw [hx] at hp
    have hc2 : c ^ 2 = 1 - ‖γ‖ ^ 2 := by linarith
    rw [← hc2, Real.sqrt_sq (norm_nonneg _)]
  rw [← hc_eq]
  constructor
  · rintro ⟨A, hA, hAnorm, rfl⟩
    have hdiag : ⟪y, A.toEuclideanLin cy⟫_ℂ = 0 := by
      have h1 : ⟪y, A.toEuclideanLin cy⟫_ℂ = ⟪y, Aᵀ.toEuclideanLin cy⟫_ℂ := by
        rw [inner_toEuclideanLin_transpose]; simp [cy]
      rw [hA, map_neg, LinearMap.neg_apply, inner_neg_right] at h1
      calc ⟪y, A.toEuclideanLin cy⟫_ℂ
          = (2 : ℂ)⁻¹ * (⟪y, A.toEuclideanLin cy⟫_ℂ + ⟪y, A.toEuclideanLin cy⟫_ℂ) := by ring
        _ = (2 : ℂ)⁻¹ * (⟪y, A.toEuclideanLin cy⟫_ℂ + -⟪y, A.toEuclideanLin cy⟫_ℂ) := by
            conv_lhs => arg 2; arg 2; rw [h1]
        _ = 0 := by ring
    have hdec : x = γ • cy + (c : ℂ) • w := decomp_orthUnit
    rw [hdec, map_add, map_smul, map_smul, inner_add_right, inner_smul_right, inner_smul_right,
      hdiag, mul_zero, zero_add, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) y (A.toEuclideanLin w)
    have hop := Matrix.l2_opNorm_mulVec A w
    change ‖A.toEuclideanLin w‖ ≤ ‖A‖ * ‖w‖ at hop
    rw [hy, one_mul] at hcs
    have hw1 : ‖w‖ ≤ 1 := norm_orthUnit_le_one cy x
    have hAw : ‖⟪y, A.toEuclideanLin w⟫_ℂ‖ ≤ 1 := by
      nlinarith [norm_nonneg A, norm_nonneg w]
    nlinarith [norm_nonneg (orthPart cy x)]
  · intro hz
    by_cases hc0 : c = 0
    · rw [hc0] at hz
      have hz0 : z = 0 := norm_le_zero_iff.mp hz
      subst hz0
      exact ⟨0, isSkewSymm_zero, by simp, by simp⟩
    · have hc_pos : 0 < c := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hc0)
      have hne : orthPart cy x ≠ 0 := norm_ne_zero_iff.mp hc0
      have hw1 : ‖w‖ = 1 := by
        dsimp only [w, orthUnit]
        rw [ite_eq_right hne, norm_smul, norm_inv, Complex.norm_real,
          Real.norm_of_nonneg hc_pos.le, inv_mul_cancel₀ hc0]
      have horth_wy : ⟪conjVec w, y⟫_ℂ = 0 := by
        rw [inner_conjVec_symm]
        exact inner_orthUnit hcy
      obtain ⟨A₀, hA₀_symm, hA₀_norm, hA₀w⟩ :=
        exists_l2OpNorm_le_one_skewSymm_mulVec_eq hw1 hy horth_wy
      have hdiag : ⟪y, A₀.toEuclideanLin cy⟫_ℂ = 0 := by
        have h1 : ⟪y, A₀.toEuclideanLin cy⟫_ℂ = ⟪y, A₀ᵀ.toEuclideanLin cy⟫_ℂ := by
          rw [inner_toEuclideanLin_transpose]; simp [cy]
        rw [hA₀_symm, map_neg, LinearMap.neg_apply, inner_neg_right] at h1
        calc ⟪y, A₀.toEuclideanLin cy⟫_ℂ
            = (2 : ℂ)⁻¹ * (⟪y, A₀.toEuclideanLin cy⟫_ℂ + ⟪y, A₀.toEuclideanLin cy⟫_ℂ) := by ring
          _ = (2 : ℂ)⁻¹ * (⟪y, A₀.toEuclideanLin cy⟫_ℂ + -⟪y, A₀.toEuclideanLin cy⟫_ℂ) := by
              conv_lhs => arg 2; arg 2; rw [h1]
          _ = 0 := by ring
      refine ⟨(z / (c : ℂ)) • A₀, hA₀_symm.smul, ?_, ?_⟩
      · rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
        have hdiv : ‖z‖ / c ≤ 1 := (div_le_one hc_pos).mpr hz
        nlinarith [norm_nonneg A₀]
      · have hynorm : ⟪y, y⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hy]; norm_num
        have hdec : x = γ • cy + (c : ℂ) • w := decomp_orthUnit
        simp only [map_smul, LinearMap.smul_apply, inner_smul_right]
        have hact : ⟪y, A₀.toEuclideanLin x⟫_ℂ = (c : ℂ) := by
          rw [hdec, map_add, map_smul, map_smul, inner_add_right, inner_smul_right,
            inner_smul_right, hdiag, mul_zero, zero_add, hA₀w, hynorm, mul_one]
        rw [hact]
        have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc0
        exact div_mul_cancel₀ z hc_ne

/-- Hermitian bilinear range (Theorem 3.2): For $S = \mathrm{Herm}(n)$ and unit vectors
$x, y \in \mathbb{C}^n$,
$$\mathcal{M}_{\mathrm{Herm}(n)}(x, y) = \left\{ e^{i\phi}(\alpha + i b \beta) :
\alpha, \beta \in \mathbb{R},\, \alpha^2 + \beta^2 \le 1 \right\},$$
where $e^{i\phi} = \mathrm{csign}(x^* y)$ and $b = \sqrt{1 - |y^* x|^2}$. -/
theorem mem_structuredBilinearImage_hermitian_iff {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    z ∈ structuredBilinearImage {A | A.IsHermitian} x y ↔
      ∃ α β : ℝ, α ^ 2 + β ^ 2 ≤ 1 ∧
        z = csign ⟪x, y⟫_ℂ *
          ((α : ℂ) + Complex.I * ((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) * β : ℝ) : ℂ)) := by
  let φ : ℂ := csign ⟪x, y⟫_ℂ
  have hφ : ‖φ‖ = 1 := norm_csign _
  have hφ_star : star φ * φ = 1 := star_mul_self_of_norm_one hφ
  let u₁ : EuclideanSpace ℂ (Fin n) := φ • y
  have hu₁ : ‖u₁‖ = 1 := by rw [norm_smul, hφ, hy, mul_one]
  let r : ℝ := ‖⟪y, x⟫_ℂ‖
  have hu₁x : ⟪u₁, x⟫_ℂ = (r : ℂ) := by
    have hxy_conj : (starRingEnd ℂ) ⟪y, x⟫_ℂ = ⟪x, y⟫_ℂ := inner_conj_symm x y
    dsimp only [u₁, φ]
    rw [inner_smul_left, ← hxy_conj, ← Complex.star_def, csign_conj, star_star]
    exact csign_mul_self _
  let b : ℝ := ‖orthPart u₁ x‖
  have hb_eq : b = Real.sqrt (1 - r ^ 2) := by
    have hp := norm_sq_orthPart (u := x) hu₁
    rw [hx, hu₁x, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    have hb2 : b ^ 2 = 1 - r ^ 2 := by linarith
    rw [← hb2, Real.sqrt_sq (norm_nonneg _)]
  have hrb : r ^ 2 + b ^ 2 = 1 := by
    have hp := norm_sq_orthPart (u := x) hu₁
    rw [hx, hu₁x, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    simpa [b] using hp
  rw [← hb_eq]
  constructor
  · rintro ⟨A, hA, hAnorm, rfl⟩
    let w := orthUnit u₁ x
    have hdec : x = (r : ℂ) • u₁ + (b : ℂ) • w := by
      simpa [hu₁x, b, w] using decomp_orthUnit (e := u₁) (u := x)
    have hrot : star φ * ⟪y, A.toEuclideanLin x⟫_ℂ = ⟪u₁, A.toEuclideanLin x⟫_ℂ := by
      change (starRingEnd ℂ) φ * ⟪y, A.toEuclideanLin x⟫_ℂ = ⟪u₁, A.toEuclideanLin x⟫_ℂ
      rw [inner_smul_left]
    let α₀ : ℝ := (⟪u₁, A.toEuclideanLin u₁⟫_ℂ).re
    have hα₀_real : ⟪u₁, A.toEuclideanLin u₁⟫_ℂ = (α₀ : ℂ) := by
      have hs : star ⟪u₁, A.toEuclideanLin u₁⟫_ℂ = ⟪u₁, A.toEuclideanLin u₁⟫_ℂ := by
        calc star ⟪u₁, A.toEuclideanLin u₁⟫_ℂ
            = ⟪u₁, Aᴴ.toEuclideanLin u₁⟫_ℂ := (inner_toEuclideanLin_conjTranspose A u₁ u₁).symm
          _ = ⟪u₁, A.toEuclideanLin u₁⟫_ℂ := by rw [hA.eq]
      have him := congrArg Complex.im hs
      change -(⟪u₁, A.toEuclideanLin u₁⟫_ℂ).im = (⟪u₁, A.toEuclideanLin u₁⟫_ℂ).im at him
      exact Complex.ext rfl (by simp [α₀]; linarith)
    let ζ : ℂ := ⟪u₁, A.toEuclideanLin w⟫_ℂ
    let α : ℝ := r * α₀ + b * ζ.re
    let β : ℝ := ζ.im
    refine ⟨α, β, ?_, ?_⟩
    · have hw1 : ‖w‖ ≤ 1 := norm_orthUnit_le_one u₁ x
      have horth_u₁w : ⟪u₁, w⟫_ℂ = 0 := inner_orthUnit hu₁
      have hbessel := norm_sq_inner_add_norm_sq_inner_le (le_of_eq hu₁) hw1 horth_u₁w
        (A.toEuclideanLin u₁)
      have hAu₁ : ‖A.toEuclideanLin u₁‖ ≤ 1 := by
        have hop := Matrix.l2_opNorm_mulVec A u₁
        change ‖A.toEuclideanLin u₁‖ ≤ ‖A‖ * ‖u₁‖ at hop
        rw [hu₁, mul_one] at hop
        exact hop.trans hAnorm
      have hwu₁ : ⟪w, A.toEuclideanLin u₁⟫_ℂ = star ζ := by
        calc ⟪w, A.toEuclideanLin u₁⟫_ℂ
            = star (star ⟪w, A.toEuclideanLin u₁⟫_ℂ) := (star_star _).symm
          _ = star ⟪u₁, Aᴴ.toEuclideanLin w⟫_ℂ :=
              congrArg star (inner_toEuclideanLin_conjTranspose A w u₁).symm
          _ = star ζ := by rw [hA.eq]
      rw [hα₀_real, hwu₁, norm_star, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hbessel
      have hζ_sq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hcs_real : (r * α₀ + b * ζ.re) ^ 2 ≤ (r ^ 2 + b ^ 2) * (α₀ ^ 2 + ζ.re ^ 2) := by
        nlinarith [sq_nonneg (r * ζ.re - b * α₀)]
      have hsum_le : α₀ ^ 2 + (ζ.re ^ 2 + ζ.im ^ 2) ≤ 1 := by
        have h1 : α₀ ^ 2 + ‖ζ‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (A.toEuclideanLin u₁)]
        linarith
      have hα_le : α ^ 2 ≤ α₀ ^ 2 + ζ.re ^ 2 := by
        dsimp only [α]; rw [hrb, one_mul] at hcs_real; exact hcs_real
      dsimp only [β]
      linarith
    · have hexp : star φ * ⟪y, A.toEuclideanLin x⟫_ℂ =
          (α : ℂ) + Complex.I * ((b * β : ℝ) : ℂ) := by
        have hact : ⟪u₁, A.toEuclideanLin x⟫_ℂ =
            (r : ℂ) * ⟪u₁, A.toEuclideanLin u₁⟫_ℂ + (b : ℂ) * ⟪u₁, A.toEuclideanLin w⟫_ℂ := by
          have h1 : ⟪u₁, A.toEuclideanLin x⟫_ℂ =
              ⟪u₁, A.toEuclideanLin ((r : ℂ) • u₁ + (b : ℂ) • w)⟫_ℂ := by
            congr 2
          have hlin : A.toEuclideanLin ((r : ℂ) • u₁ + (b : ℂ) • w) =
              (r : ℂ) • A.toEuclideanLin u₁ + (b : ℂ) • A.toEuclideanLin w := by
            simp only [map_add, map_smul]
          rw [h1, hlin, inner_add_right, inner_smul_right, inner_smul_right]
        rw [hrot, hact, hα₀_real]
        apply Complex.ext <;> simp [α, β, ζ]
      calc ⟪y, A.toEuclideanLin x⟫_ℂ
          = (φ * star φ) * ⟪y, A.toEuclideanLin x⟫_ℂ := by rw [mul_comm φ, hφ_star, one_mul]
        _ = φ * (star φ * ⟪y, A.toEuclideanLin x⟫_ℂ) := by ring
        _ = φ * ((α : ℂ) + Complex.I * ((b * β : ℝ) : ℂ)) := by rw [hexp]
  · rintro ⟨α, β, hab, rfl⟩
    let w' := orthUnit x u₁
    have hxu₁ : ⟪x, u₁⟫_ℂ = (r : ℂ) := by
      rw [← inner_conj_symm, hu₁x]; simp
    have hb'_eq : ‖orthPart x u₁‖ = b := by
      have hp := norm_sq_orthPart (u := u₁) hx
      rw [hu₁, hxu₁, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
      nlinarith [norm_nonneg (orthPart x u₁), norm_nonneg (orthPart u₁ x)]
    have hdec' : u₁ = (r : ℂ) • x + (b : ℂ) • w' := by
      simpa [hxu₁, hb'_eq, w'] using decomp_orthUnit (e := x) (u := u₁)
    let m₁₁ : ℂ := ((r * α : ℝ) : ℂ)
    let m₁₂ : ℂ := ((b * α : ℝ) : ℂ) - Complex.I * (β : ℂ)
    let m₂₁ : ℂ := ((b * α : ℝ) : ℂ) + Complex.I * (β : ℂ)
    let m₂₂ : ℂ := ((-r * α : ℝ) : ℂ)
    let A : Matrix (Fin n) (Fin n) ℂ :=
      m₁₁ • outerMatrix x x + m₁₂ • outerMatrix x w' +
        m₂₁ • outerMatrix w' x + m₂₂ • outerMatrix w' w'
    refine ⟨A, ?_, ?_, ?_⟩
    · ext i j
      simp [A, m₁₁, m₁₂, m₂₁, m₂₂, outerMatrix_def, Matrix.conjTranspose_apply,
        Matrix.vecMulVec_apply]
      ring
    · refine l2OpNorm_rankTwo_le_one (by simp [hx]) (norm_orthUnit_le_one x u₁) (inner_orthUnit hx)
        (by simp [hx]) (norm_orthUnit_le_one x u₁) (inner_orthUnit hx) hab ?_ ?_ ?_
      · simp only [m₁₁, m₂₁, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; nlinarith
      · simp only [m₁₂, m₂₂, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp; nlinarith
      · simp only [m₁₁, m₁₂, m₂₁, m₂₂, Complex.star_def, map_add, map_mul,
          Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_mul, Complex.ofReal_neg]
        ring
    · have hxx : ⟪x, x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx]; norm_num
      have hxw' : ⟪x, w'⟫_ℂ = 0 := inner_orthUnit hx
      have hw'x : ⟪w', x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxw', map_zero]
      have hAx : A.toEuclideanLin x = m₁₁ • x + m₂₁ • w' := by
        simp only [A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
          outerMatrix_apply, hxx, hw'x, one_smul, zero_smul, smul_zero, add_zero]
      have hw'_norm : ⟪w', w'⟫_ℂ = 1 ∨ b = 0 := by
        by_cases hb0 : b = 0
        · exact Or.inr hb0
        · left
          have hne : orthPart x u₁ ≠ 0 := fun h0 ↦ hb0 (by rw [← hb'_eq, h0, norm_zero])
          have hw'1 : ‖w'‖ = 1 := by
            dsimp only [w', orthUnit]
            rw [ite_eq_right hne, norm_smul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg (norm_pos_iff.mpr hne).le,
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
          rw [inner_self_eq_norm_sq_to_K, hw'1]; norm_num
      have hu₁Ax : ⟪u₁, A.toEuclideanLin x⟫_ℂ = (α : ℂ) + Complex.I * ((b * β : ℝ) : ℂ) := by
        rw [hdec', hAx, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hxx, hxw', hw'x]
        rcases hw'_norm with hw'1 | hb0
        · rw [hw'1]
          have hlin : r * (r * α) + b * (b * α) = α := by
            calc r * (r * α) + b * (b * α) = (r ^ 2 + b ^ 2) * α := by ring
              _ = 1 * α := by rw [hrb]
              _ = α := one_mul α
          apply Complex.ext <;> simp [m₁₁, m₂₁, hlin]
        · have hlin : r * (r * α) = α := by
            calc r * (r * α) = (r ^ 2 + b ^ 2) * α := by rw [hb0]; ring
              _ = 1 * α := by rw [hrb]
              _ = α := one_mul α
          apply Complex.ext <;> simp [m₁₁, m₂₁, hb0, hlin]
      have hrot_back : φ * ⟪u₁, A.toEuclideanLin x⟫_ℂ = ⟪y, A.toEuclideanLin x⟫_ℂ := by
        rw [inner_smul_left, ← mul_assoc]
        have h1 : φ * (starRingEnd ℂ) φ = 1 := by
          rw [mul_comm]; exact hφ_star
        rw [h1, one_mul]
      rw [← hrot_back, hu₁Ax]

/-- Skew-Hermitian bilinear range (Theorem 3.2): For $S = \mathrm{SHerm}(n)$ and unit vectors
$x, y \in \mathbb{C}^n$,
$$\mathcal{M}_{\mathrm{SHerm}(n)}(x, y) = \left\{ e^{i\phi}(a \alpha + i \beta) :
\alpha, \beta \in \mathbb{R},\, \alpha^2 + \beta^2 \le 1 \right\},$$
where $e^{i\phi} = \mathrm{csign}(x^* y)$ and $a = \sqrt{1 - |y^* x|^2}$. -/
theorem mem_structuredBilinearImage_skewHermitian_iff {x y : EuclideanSpace ℂ (Fin n)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (z : ℂ) :
    z ∈ structuredBilinearImage {A | IsSkewHermitian A} x y ↔
      ∃ α β : ℝ, α ^ 2 + β ^ 2 ≤ 1 ∧
        z = csign ⟪x, y⟫_ℂ *
          (((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) * α : ℝ) : ℂ) + Complex.I * (β : ℂ)) := by
  have hiff : z ∈ structuredBilinearImage {A | IsSkewHermitian A} x y ↔
      (Complex.I * z) ∈ structuredBilinearImage {A | A.IsHermitian} x y := by
    constructor
    · rintro ⟨A, hA, hAnorm, rfl⟩
      refine ⟨Complex.I • A, isSkewHermitian_iff_isHermitian_I_smul.mp hA, ?_, ?_⟩
      · rw [norm_smul, Complex.norm_I, one_mul]; exact hAnorm
      · simp only [map_smul, LinearMap.smul_apply]
        rw [inner_smul_right]
    · rintro ⟨H, hH, hHnorm, hHz⟩
      refine ⟨(-Complex.I) • H, ?_, ?_, ?_⟩
      · have hsh : IsSkewHermitian ((-Complex.I) • H) := by
          rw [isSkewHermitian_iff_isHermitian_I_smul, smul_smul]
          have h1 : Complex.I * (-Complex.I) = 1 := by
            calc Complex.I * (-Complex.I) = -(Complex.I * Complex.I) := by ring
              _ = -(-1) := by rw [Complex.I_mul_I]
              _ = 1 := by ring
          rw [h1, one_smul]; exact hH
        exact hsh
      · rw [norm_smul, norm_neg, Complex.norm_I, one_mul]; exact hHnorm
      · simp only [map_smul, LinearMap.smul_apply]
        rw [inner_smul_right, hHz]
        calc (-Complex.I) * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
          _ = z := by rw [Complex.I_mul_I]; ring
  rw [hiff, mem_structuredBilinearImage_hermitian_iff hx hy]
  constructor
  · rintro ⟨α', β', hab, hIz⟩
    refine ⟨β', -α', by nlinarith, ?_⟩
    have hmul := congrArg (fun w : ℂ ↦ (-Complex.I) * w) hIz
    have h1 : (-Complex.I) * (Complex.I * z) = z := by
      calc (-Complex.I) * (Complex.I * z) = -(Complex.I * Complex.I) * z := by ring
        _ = z := by rw [Complex.I_mul_I]; ring
    rw [h1] at hmul
    rw [hmul]
    have hneg : ((-α' : ℝ) : ℂ) = -(α' : ℂ) := Complex.ofReal_neg α'
    simp only [Complex.ofReal_mul, hneg]
    calc (-Complex.I) * (csign ⟪x, y⟫_ℂ *
            ((α' : ℂ) + Complex.I * ((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) : ℂ) * (β' : ℂ))))
        = csign ⟪x, y⟫_ℂ * ((-Complex.I) * (α' : ℂ) +
            (-(Complex.I * Complex.I)) * ((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) : ℂ) * (β' : ℂ))) := by
            ring
      _ = csign ⟪x, y⟫_ℂ *
            ((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) : ℂ) * (β' : ℂ) + Complex.I * -(α' : ℂ)) := by
            rw [Complex.I_mul_I]; ring
  · rintro ⟨α, β, hab, rfl⟩
    refine ⟨-β, α, by nlinarith, ?_⟩
    have hneg : ((-β : ℝ) : ℂ) = -(β : ℂ) := Complex.ofReal_neg β
    simp only [Complex.ofReal_mul, hneg]
    calc Complex.I * (csign ⟪x, y⟫_ℂ *
            (((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) : ℂ) * (α : ℂ)) + Complex.I * (β : ℂ)))
        = csign ⟪x, y⟫_ℂ * ((Complex.I * Complex.I) * (β : ℂ) +
            Complex.I * ((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) : ℂ) * (α : ℂ))) := by ring
      _ = csign ⟪x, y⟫_ℂ *
            (-(β : ℂ) + Complex.I * ((Real.sqrt (1 - ‖⟪y, x⟫_ℂ‖ ^ 2) : ℂ) * (α : ℂ))) := by
            rw [Complex.I_mul_I]; ring

end StructuredBilinearRange

end Papers.arxiv_2509_21101
