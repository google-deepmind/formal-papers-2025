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

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2504_09661.LatticeIsing
public import Papers.arxiv_2504_09661.OnsagerIdentities
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

import PaperLib.Probability.ParabolicSPDE.RatioEstimator
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Kasteleyn Pfaffian Evaluation, Fisher Cluster Reduction, and the 2D Ising Onsager Limit

Formalization of Sections 3.3 (`L1212–1530`) and 3.5 (`L1805–2093`) of "Ising 100: review of
solutions" (`arXiv:2504.09661v1`), covering Kronecker product identities (`kronecker_one_one`,
`kronecker_mul`, `kronecker_transpose`, `kronecker_inv`, `det_kronecker_eq`), Kasteleyn's free-BC
dimer determinant (`pfaffian_sq_kasteleynFreeMatrix`) and free-energy limit, the Fisher 6-site
cluster bijection and Schur-complement
$6 \to 4$ determinant reduction, and the toroidal $4MN \times 4MN$ Ising determinant evaluation
and Onsager free-energy limit.

## Formalization notes
- In Section 3.5 (L1979), the antiperiodic eigenvalues of $H_N^-$ are printed as
  $e^{2\pi i (n+1)/N}$ instead of $e^{i\pi (2n-1)/N}$ (used at L2047 and proved in
  `kasteleynDFT_diag_shift`); see `Papers/arxiv-2504.09661/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2504_09661

open Real Complex Filter MeasureTheory
open scoped Matrix Kronecker Topology

/-! ### 1. Kronecker Product Algebra & Free-BC Dimer Determinant (Section 3.3) -/

/-- Kronecker product of identity matrices is the identity matrix (Section 3.3, L1272). -/
theorem kronecker_one_one {m n R : Type*} [MulZeroOneClass R] [DecidableEq m] [DecidableEq n] :
    (1 : Matrix m m R) ⊗ₖ (1 : Matrix n n R) = 1 := Matrix.one_kronecker_one
/-- Mixed-product property of the Kronecker product (Section 3.3, L1273). -/
theorem kronecker_mul {l m n l' m' n' R : Type*} [Fintype m] [Fintype m'] [CommSemiring R]
    (A : Matrix l m R) (B : Matrix l' m' R) (C : Matrix m n R) (D : Matrix m' n' R) :
    (A ⊗ₖ B) * (C ⊗ₖ D) = (A * C) ⊗ₖ (B * D) := (Matrix.mul_kronecker_mul A C B D).symm
/-- Transpose distributes over the Kronecker product (Section 3.3, L1275). -/
theorem kronecker_transpose {l m n p R : Type*} [Mul R] (A : Matrix l m R) (B : Matrix n p R) :
    (A ⊗ₖ B)ᵀ = Aᵀ ⊗ₖ Bᵀ := (Matrix.kroneckerMap_transpose (· * ·) A B).symm
/-- Inverse distributes over the Kronecker product of invertible matrices (Section 3.3, L1274). -/
theorem kronecker_inv {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] {A : Matrix m m R} {B : Matrix n n R} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    (A ⊗ₖ B)⁻¹ = A⁻¹ ⊗ₖ B⁻¹ := Matrix.inv_eq_right_inv <| by
  rw [kronecker_mul, Matrix.mul_nonsing_inv A hA, Matrix.mul_nonsing_inv B hB, kronecker_one_one]
/-- Determinant formula for a Kronecker product (Section 3.3). -/
theorem det_kronecker_eq {m n R : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    [CommRing R] (A : Matrix m m R) (B : Matrix n n R) :
    (A ⊗ₖ B).det = A.det ^ Fintype.card n * B.det ^ Fintype.card m := Matrix.det_kronecker A B

private lemma det_conj_of_mul_eq_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    {Uinv U M : Matrix n n R} (hU : Uinv * U = 1) : (Uinv * M * U).det = M.det := by
  have hdet : Uinv.det * U.det = 1 := by rw [← Matrix.det_mul, hU, Matrix.det_one]
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet, one_mul]

/-- The $k \times k$ tridiagonal skew-symmetric matrix $Q_k$ (Section 3.3, L1281). -/
def kasteleynQ (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0
/-- Entry formula for `kasteleynQ`. -/
@[grind =] theorem kasteleynQ_apply (k : ℕ) (i j : Fin k) :
    kasteleynQ k i j =
      if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0 := by rfl
/-- `kasteleynQ k` is alternating (skew-symmetric, zero diagonal). -/
theorem kasteleynQ_isAlternating (k : ℕ) : (kasteleynQ k).IsAlternating := by
  rw [Matrix.isAlternating_iff]; refine ⟨?_, fun i ↦ by simp [kasteleynQ_apply]⟩
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, kasteleynQ_apply]
  by_cases h1 : i.val + 1 = j.val
  · simp [h1, show j.val + 1 ≠ i.val by omega]
  · by_cases h2 : j.val + 1 = i.val <;> simp [h1, h2]

/-- The $k \times k$ alternating diagonal sign matrix $F_k = \mathrm{diag}((-1)^1,\dots,(-1)^k)$. -/
def kasteleynF (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i : Fin k ↦ (-1 : ℂ) ^ (i.val + 1)
/-- Entry formula for `kasteleynF`. -/
@[grind =] theorem kasteleynF_apply (k : ℕ) (i j : Fin k) :
    kasteleynF k i j = if i = j then (-1 : ℂ) ^ (i.val + 1) else 0 := by
  simp [kasteleynF, Matrix.diagonal]
/-- `kasteleynF k` is symmetric. -/
theorem kasteleynF_transpose (k : ℕ) : (kasteleynF k)ᵀ = kasteleynF k := Matrix.diagonal_transpose _

/-- Kasteleyn's free-BC dimer matrix $D = z_1(I_N \otimes Q_M) + z_2(Q_N \otimes F_M)$ (1304). -/
def kasteleynFreeMatrix (M N : ℕ) (z₁ z₂ : ℂ) : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ :=
  z₁ • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ kasteleynQ M) + z₂ • (kasteleynQ N ⊗ₖ kasteleynF M)
/-- Definitional Kronecker formula for `kasteleynFreeMatrix`. -/
theorem kasteleynFreeMatrix_def (M N : ℕ) (z₁ z₂ : ℂ) : kasteleynFreeMatrix M N z₁ z₂ =
    z₁ • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ kasteleynQ M) +
      z₂ • (kasteleynQ N ⊗ₖ kasteleynF M) := by rfl

/-- Explicit entry formula for `kasteleynFreeMatrix`, matching Section 3.3 eqs. 1218–1220. -/
theorem kasteleynFreeMatrix_apply (M N : ℕ) (z₁ z₂ : ℂ) (j j' : Fin N) (i i' : Fin M) :
    kasteleynFreeMatrix M N z₁ z₂ (j, i) (j', i') =
      (if j = j' then
        (if i.val + 1 = i'.val then z₁ else if i'.val + 1 = i.val then -z₁ else 0) else 0) +
      (if i = i' then (if j.val + 1 = j'.val then (-1 : ℂ) ^ (i.val + 1) * z₂
        else if j'.val + 1 = j.val then -((-1 : ℂ) ^ (i.val + 1) * z₂) else 0) else 0) := by
  simp only [kasteleynFreeMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    Matrix.one_apply, kasteleynQ_apply, kasteleynF_apply, smul_eq_mul]; congr 1
  · by_cases hj : j = j' <;> [subst hj; simp [hj]]; split_ifs <;> ring
  · by_cases hi : i = i' <;> [subst hi; simp [hi]]; split_ifs <;> ring

/-- `kasteleynFreeMatrix M N z₁ z₂` is alternating (skew-symmetric with zero diagonal). -/
theorem kasteleynFreeMatrix_isAlternating (M N : ℕ) (z₁ z₂ : ℂ) :
    (kasteleynFreeMatrix M N z₁ z₂).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun ⟨j, i⟩ ↦ by rw [kasteleynFreeMatrix_apply]; simp⟩
  rw [kasteleynFreeMatrix_def, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
    kronecker_transpose, kronecker_transpose, Matrix.transpose_one,
    (kasteleynQ_isAlternating M).transpose_eq_neg, (kasteleynQ_isAlternating N).transpose_eq_neg,
    kasteleynF_transpose]
  ext ⟨j, i⟩ ⟨j', i'⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, Matrix.kronecker_apply,
    smul_eq_mul]; ring

/-- Sine-transform matrix $U_k(l, l') = i^{l+1} \sin\frac{\pi (l+1)(l'+1)}{k+1}$ (eq. 1342). -/
noncomputable def kasteleynSineMat (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun l l' ↦ Complex.I ^ (l.val + 1) *
    ((Real.sin (Real.pi * ((l.val : ℝ) + 1) * ((l'.val : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ)
/-- Entry formula for `kasteleynSineMat`. -/
@[grind =] theorem kasteleynSineMat_apply (k : ℕ) (l l' : Fin k) :
    kasteleynSineMat k l l' = Complex.I ^ (l.val + 1) *
      ((Real.sin (Real.pi * ((l.val : ℝ) + 1) * ((l'.val : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ) :=
  by rfl
/-- Explicit inverse $\frac{2}{k+1} U_k^\dagger$ of `kasteleynSineMat k`. -/
noncomputable def kasteleynSineMatInv (k : ℕ) : Matrix (Fin k) (Fin k) ℂ :=
  (2 / ((k : ℂ) + 1)) • (kasteleynSineMat k)ᴴ
/-- Definitional formula for `kasteleynSineMatInv`. -/
theorem kasteleynSineMatInv_def (k : ℕ) :
    kasteleynSineMatInv k = (2 / ((k : ℂ) + 1)) • (kasteleynSineMat k)ᴴ := by rfl
/-- Eigenvalue $\lambda_k(l) = 2 i \cos\frac{\pi (l+1)}{k+1}$ of `kasteleynQ k` (eq. 1342). -/
noncomputable def kasteleynQEig (k : ℕ) (l : Fin k) : ℂ :=
  2 * Complex.I * ((Real.cos (Real.pi * ((l.val : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ)
/-- Definitional formula for `kasteleynQEig`. -/
theorem kasteleynQEig_def (k : ℕ) (l : Fin k) : kasteleynQEig k l =
    2 * Complex.I * ((Real.cos (Real.pi * ((l.val : ℝ) + 1) / ((k : ℝ) + 1)) : ℝ) : ℂ) := by rfl

/-- Symmetry $\lambda_M(M - 1 - k) = -\lambda_M(k)$ under index reversal (L1475). -/
theorem kasteleynQEig_rev (M : ℕ) (k : Fin M) :
    kasteleynQEig M (Fin.rev k) = -kasteleynQEig M k := by
  rw [kasteleynQEig_def, kasteleynQEig_def]
  have hcast : (((Fin.rev k).val : ℝ) + 1) = (M : ℝ) + 1 - ((k.val : ℝ) + 1) := by
    simp only [Fin.val_rev]; linarith [show ((M - (k.val + 1) : ℕ) : ℝ) + ((k.val : ℝ) + 1) = M by
      exact_mod_cast Nat.sub_add_cancel k.isLt]
  rw [show Real.pi * (((Fin.rev k).val : ℝ) + 1) / ((M : ℝ) + 1) =
    Real.pi - Real.pi * ((k.val : ℝ) + 1) / ((M : ℝ) + 1) by
    rw [hcast]; field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)],
    Real.cos_pi_sub, Complex.ofReal_neg]; ring

/-- Exact eigenvector equation $Q_k U_k = U_k \mathrm{diag}(\lambda_k)$ (eq. 1342). -/
theorem kasteleynQ_mul_sineMat (k : ℕ) :
    kasteleynQ k * kasteleynSineMat k = kasteleynSineMat k * Matrix.diagonal (kasteleynQEig k) := by
  ext l l'; rw [Matrix.mul_diagonal, Matrix.mul_apply]
  set θ : ℝ := Real.pi * ((l'.val : ℝ) + 1) / ((k : ℝ) + 1)
  have hterm : ∀ j : Fin k, kasteleynQ k l j * kasteleynSineMat k j l' =
      (if l.val + 1 = j.val then kasteleynSineMat k j l' else 0) -
      (if j.val + 1 = l.val then kasteleynSineMat k j l' else 0) := fun j ↦ by
    simp only [kasteleynQ_apply]; by_cases h1 : l.val + 1 = j.val
    · simp [h1, show j.val + 1 ≠ l.val by omega]
    · by_cases h2 : j.val + 1 = l.val <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 : (∑ j : Fin k, if l.val + 1 = j.val then kasteleynSineMat k j l' else 0) =
      Complex.I ^ (l.val + 2) * ((Real.sin (((l.val : ℝ) + 2) * θ) : ℝ) : ℂ) := by
    by_cases hlt : l.val + 1 < k
    · let r : Fin k := ⟨l.val + 1, hlt⟩
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun j _ hj ↦
          ite_eq_right fun h ↦ hj (Fin.ext h.symm)]
      simp only [r, ↓reduceIte, kasteleynSineMat_apply, Nat.cast_add, Nat.cast_one]
      congr 2; dsimp [θ]; ring
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega),
        show ((l.val : ℝ) + 2) * θ = ((l'.val + 1 : ℕ) : ℝ) * Real.pi by
          have hl : (l.val : ℝ) + 2 = (k : ℝ) + 1 := by exact_mod_cast (by omega : l.val + 2 = _)
          dsimp [θ]; rw [hl]; push_cast; field_simp [(by positivity : (k : ℝ) + 1 ≠ 0)],
        Real.sin_nat_mul_pi, Complex.ofReal_zero, mul_zero]
  have hsum2 : (∑ j : Fin k, if j.val + 1 = l.val then kasteleynSineMat k j l' else 0) =
      Complex.I ^ l.val * ((Real.sin ((l.val : ℝ) * θ) : ℝ) : ℂ) := by
    by_cases hpos : 0 < l.val
    · let r : Fin k := ⟨l.val - 1, by omega⟩
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun j _ hj ↦
          ite_eq_right fun h ↦ hj (Fin.ext (show j.val = l.val - 1 by omega))]
      have hsub : l.val - 1 + 1 = l.val := by omega
      have hsubR : ((l.val - 1 : ℕ) : ℝ) + 1 = (l.val : ℝ) := by exact_mod_cast hsub
      simp only [r, hsub, ↓reduceIte, kasteleynSineMat_apply, hsubR]; congr 2; dsimp [θ]; ring
    · rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right (by omega), show l.val = 0 by omega]; simp
  rw [hsum1, hsum2, kasteleynSineMat_apply, kasteleynQEig_def,
    show Real.pi * ((l.val : ℝ) + 1) * ((l'.val : ℝ) + 1) / ((k : ℝ) + 1) =
      ((l.val : ℝ) + 1) * θ by dsimp [θ]; ring, pow_add, Complex.I_sq, pow_succ]
  have htrigC : ((Real.sin (((l.val : ℝ) + 2) * θ) : ℝ) : ℂ) +
      ((Real.sin ((l.val : ℝ) * θ) : ℝ) : ℂ) =
      2 * ((Real.sin (((l.val : ℝ) + 1) * θ) : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) := by
    exact_mod_cast (show Real.sin (((l.val : ℝ) + 2) * θ) + Real.sin ((l.val : ℝ) * θ) =
      2 * Real.sin (((l.val : ℝ) + 1) * θ) * Real.cos θ by
      rw [show ((l.val : ℝ) + 2) * θ = ((l.val : ℝ) + 1) * θ + θ by ring,
        show (l.val : ℝ) * θ = ((l.val : ℝ) + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring)
  linear_combination -(Complex.I ^ l.val) * htrigC - (2 * Complex.I ^ l.val *
    ((Real.sin (((l.val : ℝ) + 1) * θ) : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) * Complex.I_mul_I

/-- Discrete sine orthogonality $U_k^\dagger U_k = \frac{k+1}{2} I_k$. -/
theorem kasteleynSineMat_conjTranspose_mul_self (k : ℕ) :
    (kasteleynSineMat k)ᴴ * kasteleynSineMat k =
      (((k : ℂ) + 1) / 2) • (1 : Matrix (Fin k) (Fin k) ℂ) := by
  have hQh : (kasteleynQ k)ᴴ = -kasteleynQ k := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, kasteleynQ_apply]
    by_cases h1 : j.val + 1 = i.val
    · simp [h1, show i.val + 1 ≠ j.val by omega]
    · by_cases h2 : i.val + 1 = j.val <;> simp [h1, h2]
  have hcomm : Matrix.diagonal (kasteleynQEig k) * ((kasteleynSineMat k)ᴴ * kasteleynSineMat k) =
      ((kasteleynSineMat k)ᴴ * kasteleynSineMat k) * Matrix.diagonal (kasteleynQEig k) := by
    have hct := congrArg Matrix.conjTranspose (kasteleynQ_mul_sineMat k)
    have hD : Matrix.diagonal (star (kasteleynQEig k)) = -Matrix.diagonal (kasteleynQEig k) := by
      ext i j; by_cases h : i = j
      · simp only [Matrix.diagonal_apply, Matrix.neg_apply, Pi.star_apply, h, ↓reduceIte,
          kasteleynQEig_def, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
          map_ofNat]; ring
      · simp [h]
    simp only [Matrix.conjTranspose_mul, hQh, Matrix.diagonal_conjTranspose, Matrix.mul_neg, hD,
      Matrix.neg_mul, neg_inj] at hct
    rw [← Matrix.mul_assoc, ← hct, Matrix.mul_assoc, kasteleynQ_mul_sineMat, Matrix.mul_assoc]
  ext a b; by_cases hab : a = b
  · subst hab
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kasteleynSineMat_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    set n : ℕ := k + 1; set p : ℕ := a.val + 1
    let α : ℕ → ℝ := fun m ↦ Real.pi * (m : ℝ) * (p : ℝ) / (n : ℝ)
    trans ((∑ l ∈ Finset.range k, Real.sin (α (l + 1)) ^ 2 : ℝ) : ℂ)
    · rw [Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [show Real.pi * ((l.val : ℝ) + 1) * ((a.val : ℝ) + 1) / ((k : ℝ) + 1) = α (l.val + 1) by
          dsimp [α, n, p]; push_cast; rfl,
        star_mul, star_pow, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
        Complex.ofReal_pow]
      have hI : (-Complex.I) ^ (l.val + 1) * Complex.I ^ (l.val + 1) = 1 := by
        rw [← mul_pow, neg_mul, Complex.I_mul_I, neg_neg, one_pow]
      linear_combination (((Real.sin (α (l.val + 1)) : ℝ) : ℂ) ^ 2) * hI
    · have hprim := Complex.isPrimitiveRoot_exp n (Nat.succ_ne_zero k)
      set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)) ^ p
      have hcos_sum : ∑ m ∈ Finset.range (k + 1), Real.cos (2 * α m) = 0 := by
        have hgeom : ∑ m ∈ Finset.range n, ζ ^ m = 0 :=
          (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, show ζ ^ n = 1 by
              dsimp [ζ]; rw [← pow_mul, mul_comm p n, pow_mul, hprim.pow_eq_one, one_pow],
            sub_self])).resolve_left (sub_ne_zero.mpr fun h1 ↦ by
            have := hprim.injOn_pow (Finset.mem_range.mpr (show p < n by omega))
              (Finset.mem_range.mpr (Nat.succ_pos k)) (by simpa [ζ] using h1); omega)
        refine (Finset.sum_congr rfl fun m _ ↦ ?_).trans
          (by rw [← Complex.re_sum, hgeom, Complex.zero_re])
        rw [show ζ ^ m = Complex.exp (((2 * α m : ℝ) : ℂ) * Complex.I) by
            simp only [ζ, α, ← Complex.exp_nat_mul]; congr 1; push_cast; ring,
          Complex.exp_ofReal_mul_I_re]
      rw [Finset.sum_range_succ'] at hcos_sum
      simp only [α, Nat.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero] at hcos_sum
      have h2 : 2 * ∑ l ∈ Finset.range k, Real.sin (α (l + 1)) ^ 2 = (k : ℝ) + 1 := by
        rw [Finset.mul_sum, Finset.sum_congr rfl fun l _ ↦
            show 2 * Real.sin (α (l + 1)) ^ 2 = 1 - Real.cos (2 * α (l + 1)) by
              linarith [Real.cos_two_mul (α (l + 1)), Real.sin_sq_add_cos_sq (α (l + 1))],
          Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        linarith
      rw [show ∑ l ∈ Finset.range k, Real.sin (α (l + 1)) ^ 2 = ((k : ℝ) + 1) / 2 by linarith]
      push_cast; rfl
  · simp only [Matrix.smul_apply, Matrix.one_apply_ne hab, smul_zero]
    have hEntry := congrFun (congrFun hcomm a) b
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hEntry
    have hne : kasteleynQEig k a ≠ kasteleynQEig k b := fun heq ↦ hab <| by
      have hmem : ∀ c : Fin k, Real.pi * ((c.val : ℝ) + 1) / ((k : ℝ) + 1) ∈
          Set.Icc (0 : ℝ) Real.pi := fun c ↦ ⟨by positivity, (div_le_iff₀ (by positivity)).mpr <| by
        have : (c.val : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : c.val + 1 ≤ k + 1)
        nlinarith [Real.pi_pos]⟩
      have hval : (a.val : ℝ) + 1 = (b.val : ℝ) + 1 := mul_left_cancel₀ Real.pi_ne_zero <|
        (div_left_inj₀ (by positivity)).mp (Real.strictAntiOn_cos.injOn (hmem a) (hmem b) <|
          Complex.ofReal_injective <| mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero)
            (by simpa [kasteleynQEig_def] using heq))
      exact Fin.ext (by exact_mod_cast (show (a.val : ℝ) = (b.val : ℝ) by linarith))
    exact (mul_eq_zero.mp (by linear_combination hEntry :
      (kasteleynQEig k a - kasteleynQEig k b) *
        ((kasteleynSineMat k)ᴴ * kasteleynSineMat k) a b = 0)).resolve_left (sub_ne_zero.mpr hne)

/-- Left inverse identity $U_k^{-1} U_k = I_k$ for `kasteleynSineMat k`. -/
theorem kasteleynSineMatInv_mul_self (k : ℕ) : kasteleynSineMatInv k * kasteleynSineMat k = 1 := by
  have hkC : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  rw [kasteleynSineMatInv_def, Matrix.smul_mul, kasteleynSineMat_conjTranspose_mul_self, smul_smul,
    show (2 / ((k : ℂ) + 1)) * (((k : ℂ) + 1) / 2) = 1 by field_simp [hkC], one_smul]
/-- Invertibility of `kasteleynSineMat k` for every $k \in \mathbb{N}$. -/
theorem isUnit_det_kasteleynSineMat (k : ℕ) : IsUnit (kasteleynSineMat k).det :=
  isUnit_iff_exists_inv'.mpr ⟨(kasteleynSineMatInv k).det, by
    rw [← Matrix.det_mul, kasteleynSineMatInv_mul_self, Matrix.det_one]⟩

/-- The $M \times M$ negated anti-diagonal permutation matrix $V_M$ (Section 3.3, eq. 1411). -/
def kasteleynV (M : ℕ) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun i j ↦ if i.val + j.val + 1 = M then -1 else 0
/-- Entry formula for `kasteleynV`. -/
@[grind =] theorem kasteleynV_apply (M : ℕ) (i j : Fin M) :
    kasteleynV M i j = if i.val + j.val + 1 = M then -1 else 0 := by rfl

/-- Exact reversal identity $F_M U_M = U_M V_M$ (Section 3.3, eqs. 1398–1417). -/
theorem kasteleynF_mul_sineMat (M : ℕ) :
    kasteleynF M * kasteleynSineMat M = kasteleynSineMat M * kasteleynV M := by
  ext l j
  rw [kasteleynF, Matrix.diagonal_mul, Matrix.mul_apply,
    Finset.sum_eq_single_of_mem (Fin.rev j) (Finset.mem_univ _) fun r _ hr ↦ by
      simp [kasteleynV_apply,
        show r.val + j.val + 1 ≠ M from fun h ↦ hr (Fin.ext (by simp [Fin.val_rev]; omega))]]
  simp only [kasteleynSineMat_apply, kasteleynV_apply]
  rw [ite_eq_left (show (Fin.rev j).val + j.val + 1 = M by simp only [Fin.val_rev]; omega)]
  have hcast : (((Fin.rev j).val : ℝ) + 1) = (M : ℝ) + 1 - ((j.val : ℝ) + 1) := by
    linarith [show (((Fin.rev j).val : ℝ) + 1) + ((j.val : ℝ) + 1) = (M : ℝ) + 1 by
      exact_mod_cast (by simp [Fin.val_rev]; omega : (Fin.rev j).val + 1 + (j.val + 1) = M + 1)]
  rw [show Real.pi * ((l.val : ℝ) + 1) * (((Fin.rev j).val : ℝ) + 1) / ((M : ℝ) + 1) =
      ((l.val + 1 : ℕ) : ℝ) * Real.pi -
        Real.pi * ((l.val : ℝ) + 1) * ((j.val : ℝ) + 1) / ((M : ℝ) + 1) by
      rw [hcast]; push_cast; field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)],
    Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, Real.cos_nat_mul_pi,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one]; ring

/-- Similarity reduction of $D$ under $U_N \otimes U_M$ (Section 3.3, eq. 1424). -/
theorem kasteleynFreeMatrix_sim (M N : ℕ) (z₁ z₂ : ℂ) :
    (kasteleynSineMatInv N ⊗ₖ kasteleynSineMatInv M) *
        kasteleynFreeMatrix M N z₁ z₂ * (kasteleynSineMat N ⊗ₖ kasteleynSineMat M) =
      z₁ • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ Matrix.diagonal (kasteleynQEig M)) +
        z₂ • (Matrix.diagonal (kasteleynQEig N) ⊗ₖ kasteleynV M) := by
  have hQ : ∀ k, kasteleynSineMatInv k * kasteleynQ k * kasteleynSineMat k =
      Matrix.diagonal (kasteleynQEig k) := fun k ↦ by
    rw [Matrix.mul_assoc, kasteleynQ_mul_sineMat, ← Matrix.mul_assoc,
      kasteleynSineMatInv_mul_self, Matrix.one_mul]
  have hF : kasteleynSineMatInv M * kasteleynF M * kasteleynSineMat M = kasteleynV M := by
    rw [Matrix.mul_assoc, kasteleynF_mul_sineMat, ← Matrix.mul_assoc,
      kasteleynSineMatInv_mul_self, Matrix.one_mul]
  rw [kasteleynFreeMatrix_def, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
  simp only [kronecker_mul, Matrix.mul_one, kasteleynSineMatInv_mul_self, hQ, hF]

private def pairRevIdx (m : ℕ) (a : Fin 2) (k : Fin m) : Fin (2 * m) :=
  if a = 0 then ⟨k.val, by omega⟩ else Fin.rev ⟨k.val, by omega⟩

private def pairRevBlockEquiv (m N : ℕ) : Fin 2 × (Fin N × Fin m) ≃ Fin N × Fin (2 * m) where
  toFun p := (p.2.1, pairRevIdx m p.1 p.2.2)
  invFun q := if h : q.2.val < m then (0, (q.1, ⟨q.2.val, h⟩))
    else (1, (q.1, ⟨2 * m - (q.2.val + 1), by omega⟩))
  left_inv := by
    rintro ⟨a, ⟨j, k⟩⟩; fin_cases a
    · simp [pairRevIdx, k.isLt]
    · simp only [Fin.mk_one, pairRevIdx, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, Fin.val_rev,
        show ¬(2 * m - (k.val + 1) < m) by omega, ↓reduceDIte]
      exact Prod.ext rfl (Prod.ext rfl (Fin.ext (by dsimp; omega)))
  right_inv := by
    rintro ⟨j, r⟩; by_cases hr : r.val < m
    · simp [pairRevIdx, hr]
    · simp only [hr, ↓reduceDIte, pairRevIdx, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
      exact Prod.ext rfl (Fin.ext (by simp [Fin.val_rev]; omega))

/-- **Kasteleyn's exact free-lattice dimer determinant** for even width $M = 2m$ (eq. 1497). -/
theorem det_kasteleynFreeMatrix (m N : ℕ) (z₁ z₂ : ℝ) :
    (kasteleynFreeMatrix (2 * m) N (z₁ : ℂ) (z₂ : ℂ)).det =
      (4 : ℂ) ^ (m * N) * ∏ k : Fin m, ∏ j : Fin N,
        ((z₁ ^ 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / (2 * (m : ℝ) + 1)) ^ 2 +
          z₂ ^ 2 * Real.cos (Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by
  have hUinvU : (kasteleynSineMatInv N ⊗ₖ kasteleynSineMatInv (2 * m)) *
      (kasteleynSineMat N ⊗ₖ kasteleynSineMat (2 * m)) = 1 := by
    simp only [kronecker_mul, kasteleynSineMatInv_mul_self, kronecker_one_one]
  rw [← det_conj_of_mul_eq_one hUinvU, kasteleynFreeMatrix_sim]
  set Dtilde :=
    (z₁ : ℂ) • ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ Matrix.diagonal (kasteleynQEig (2 * m))) +
      (z₂ : ℂ) • (Matrix.diagonal (kasteleynQEig N) ⊗ₖ kasteleynV (2 * m))
  let B : Fin N × Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun p ↦
    let k0 : Fin (2 * m) := ⟨p.2.val, by omega⟩
    !![(z₁ : ℂ) * kasteleynQEig (2 * m) k0, -(z₂ : ℂ) * kasteleynQEig N p.1;
       -(z₂ : ℂ) * kasteleynQEig N p.1, -(z₁ : ℂ) * kasteleynQEig (2 * m) k0]
  have hsub : Dtilde.submatrix (pairRevBlockEquiv m N) (pairRevBlockEquiv m N) =
      Matrix.blockDiagonal B := by
    have hr_eq : ∀ a b k₁ k₂, pairRevIdx m a k₁ = pairRevIdx m b k₂ ↔ a = b ∧ k₁ = k₂ := by
      intro a b k₁ k₂; fin_cases a <;> fin_cases b <;>
        simp [pairRevIdx, Fin.ext_iff, Fin.val_rev] <;> omega
    have hr_rev : ∀ a b k₁ k₂,
        (pairRevIdx m a k₁).val + (pairRevIdx m b k₂).val + 1 = 2 * m ↔ a ≠ b ∧ k₁ = k₂ := by
      intro a b k₁ k₂; fin_cases a <;> fin_cases b <;>
        simp [pairRevIdx, Fin.ext_iff, Fin.val_rev] <;> omega
    ext ⟨a, ⟨j₁, k₁⟩⟩ ⟨b, ⟨j₂, k₂⟩⟩
    simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, Dtilde, Matrix.add_apply,
      Matrix.smul_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply,
      kasteleynV_apply, smul_eq_mul, pairRevBlockEquiv, Equiv.coe_fn_mk, hr_eq, hr_rev]
    by_cases hp : (j₁, k₁) = (j₂, k₂)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      fin_cases a <;> fin_cases b <;> simp [pairRevIdx, B, kasteleynQEig_rev]
    · have hne : j₁ = j₂ → k₁ ≠ k₂ := fun hj hk ↦ hp (Prod.ext hj hk)
      by_cases hj : j₁ = j₂ <;> [simp [hj, hne hj]; simp [hj]]
  rw [← Matrix.det_submatrix_equiv_self (pairRevBlockEquiv m N), hsub, Matrix.det_blockDiagonal,
    Fintype.prod_prod_type, Finset.prod_comm]
  have hBdet : ∀ (k : Fin m) (j : Fin N), (B (j, k)).det =
      (4 : ℂ) * ((z₁ ^ 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / (2 * (m : ℝ) + 1)) ^ 2 +
        z₂ ^ 2 * Real.cos (Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by
    intro k j; simp only [B, Matrix.det_fin_two_of, kasteleynQEig_def, Nat.cast_mul, Nat.cast_ofNat,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
    linear_combination -(4 * (z₁ : ℂ) ^ 2 *
        ((Real.cos (Real.pi * ((k.val : ℝ) + 1) / (2 * (m : ℝ) + 1)) : ℝ) : ℂ) ^ 2 +
      4 * (z₂ : ℂ) ^ 2 *
        ((Real.cos (Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1)) : ℝ) : ℂ) ^ 2) * Complex.I_sq
  simp_rw [hBdet, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← pow_mul]; rw [mul_comm N m]

/-- Cayley–Pfaffian link for the free-BC dimer matrix. -/
theorem pfaffian_sq_kasteleynFreeMatrix (m N : ℕ) (z₁ z₂ : ℝ)
    (e : Fin N × Fin (2 * m) ≃ Fin (2 * (m * N))) :
    ((kasteleynFreeMatrix_isAlternating (2 * m) N (z₁ : ℂ) (z₂ : ℂ)).reindex e).pfaffian ^ 2 =
      (4 : ℂ) ^ (m * N) * ∏ k : Fin m, ∏ j : Fin N,
        ((z₁ ^ 2 * Real.cos (Real.pi * ((k.val : ℝ) + 1) / (2 * (m : ℝ) + 1)) ^ 2 +
          z₂ ^ 2 * Real.cos (Real.pi * ((j.val : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.IsAlternating.pfaffian_sq_eq_det, Matrix.det_reindex_self, det_kasteleynFreeMatrix]

/-- Free-lattice dimer integrand $2(z_1^2 + z_2^2 + z_1^2 \cos w_1 + z_2^2 \cos w_2)$ (eq. 1528). -/
noncomputable def freeDimerIntegrand (z₁ z₂ w₁ w₂ : ℝ) : ℝ :=
  2 * (z₁ ^ 2 + z₂ ^ 2 + z₁ ^ 2 * Real.cos w₁ + z₂ ^ 2 * Real.cos w₂)
/-- Definitional formula for `freeDimerIntegrand`. -/
theorem freeDimerIntegrand_def (z₁ z₂ w₁ w₂ : ℝ) : freeDimerIntegrand z₁ z₂ w₁ w₂ =
    2 * (z₁ ^ 2 + z₂ ^ 2 + z₁ ^ 2 * Real.cos w₁ + z₂ ^ 2 * Real.cos w₂) := by rfl
/-- Double-angle identity expressing `freeDimerIntegrand` as a sum of squared cosines. -/
theorem freeDimerIntegrand_eq_cos_sq (z₁ z₂ θ₁ θ₂ : ℝ) :
    freeDimerIntegrand z₁ z₂ (2 * θ₁) (2 * θ₂) =
      4 * (z₁ ^ 2 * Real.cos θ₁ ^ 2 + z₂ ^ 2 * Real.cos θ₂ ^ 2) := by
  rw [freeDimerIntegrand_def, Real.cos_two_mul, Real.cos_two_mul]; ring

private noncomputable def freeDimerW1 (m k : ℕ) : ℝ := 2 * Real.pi * ((k : ℝ) + 1) / (2 * m + 1)
private noncomputable def freeDimerW2 (N j : ℕ) : ℝ := 2 * Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 1)
private noncomputable def freeDimerSum (z₁ z₂ δ : ℝ) (m N : ℕ) : ℝ :=
  (1 / (4 * (m : ℝ) * (N : ℝ))) * ∑ k ∈ Finset.range m, ∑ j ∈ Finset.range N,
    Real.log (freeDimerIntegrand z₁ z₂ (freeDimerW1 m k) (freeDimerW2 N j) + δ)
private noncomputable def freeDimerInt (z₁ z₂ δ : ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2)) * ∫ w₁ in (0 : ℝ)..Real.pi, ∫ w₂ in (0 : ℝ)..Real.pi,
    Real.log (freeDimerIntegrand z₁ z₂ w₁ w₂ + δ)
private lemma freeDimerIntegrand_continuous (z₁ z₂ : ℝ) :
    Continuous fun q : ℝ × ℝ ↦ freeDimerIntegrand z₁ z₂ q.1 q.2 := by
  simp_rw [freeDimerIntegrand_def]; fun_prop
private lemma freeDimerIntegrand_nonneg (z₁ z₂ w₁ w₂ : ℝ) :
    0 ≤ freeDimerIntegrand z₁ z₂ w₁ w₂ := by
  have h := freeDimerIntegrand_eq_cos_sq z₁ z₂ (w₁ / 2) (w₂ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero] at h; rw [h]; positivity
private lemma continuous_log_freeDimerIntegrand_add {z₁ z₂ t : ℝ} (ht : 0 < t) :
    Continuous fun q : ℝ × ℝ ↦ Real.log (freeDimerIntegrand z₁ z₂ q.1 q.2 + t) :=
  Continuous.log ((freeDimerIntegrand_continuous z₁ z₂).add continuous_const) fun q ↦
    (lt_of_lt_of_le ht (by linarith [freeDimerIntegrand_nonneg z₁ z₂ q.1 q.2])).ne'

private lemma freeDimerIntegrand_lower_bound (z₁ z₂ : ℝ)
    {w₁ : ℝ} (hw₁ : w₁ ∈ Set.Icc (0 : ℝ) Real.pi) (w₂ : ℝ) :
    (4 * z₁ ^ 2 / Real.pi ^ 2) * (Real.pi - w₁) ^ 2 ≤ freeDimerIntegrand z₁ z₂ w₁ w₂ := by
  have h := freeDimerIntegrand_eq_cos_sq z₁ z₂ (w₁ / 2) (w₂ / 2)
  rw [mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero] at h; rw [h]
  have hsin : (Real.pi - w₁) / Real.pi ≤ Real.cos (w₁ / 2) := by
    rw [show Real.cos (w₁ / 2) = Real.sin ((Real.pi - w₁) / 2) by
      rw [show (Real.pi - w₁) / 2 = Real.pi / 2 - w₁ / 2 by ring, Real.sin_pi_div_two_sub]]
    simpa [show 2 / Real.pi * ((Real.pi - w₁) / 2) = (Real.pi - w₁) / Real.pi by
      field_simp [Real.pi_ne_zero]] using
      Real.mul_le_sin (x := (Real.pi - w₁) / 2) (by linarith [hw₁.2]) (by linarith [hw₁.1])
  have hnn : 0 ≤ (Real.pi - w₁) / Real.pi := div_nonneg (by linarith [hw₁.2]) Real.pi_pos.le
  rw [show (4 * z₁ ^ 2 / Real.pi ^ 2) * (Real.pi - w₁) ^ 2 =
    4 * (z₁ ^ 2 * ((Real.pi - w₁) / Real.pi) ^ 2) by ring]
  nlinarith [sq_nonneg z₁, sq_nonneg z₂, sq_nonneg (Real.cos (w₂ / 2)),
    show ((Real.pi - w₁) / Real.pi) ^ 2 ≤ Real.cos (w₁ / 2) ^ 2 by nlinarith]

private lemma log_add_sub_log_le_fourth_root {h δ c x : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hx : 0 < x) (hlb : c * x ^ 2 ≤ h) :
    0 ≤ Real.log (h + δ) - Real.log h ∧ Real.log (h + δ) - Real.log h ≤
      (4 * Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c)) * (1 / Real.sqrt x) := by
  have hh : 0 < h := lt_of_lt_of_le (by positivity) hlb
  refine ⟨sub_nonneg.mpr (Real.log_le_log hh (by linarith)), ?_⟩
  set t : ℝ := δ / h; set u : ℝ := Real.sqrt (Real.sqrt (1 + t))
  have ht : 0 ≤ t := by positivity
  have hu : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hu4 : u ^ 4 = 1 + t := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (by linarith)]
  have h1 : Real.sqrt (1 + t) ≤ 1 + Real.sqrt t :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg t]⟩
  have hu_le : u ≤ 1 + Real.sqrt (Real.sqrt t) := Real.sqrt_le_iff.mpr ⟨by positivity, by
    nlinarith [Real.sq_sqrt (Real.sqrt_nonneg t), Real.sqrt_nonneg (Real.sqrt t)]⟩
  calc Real.log (h + δ) - Real.log h ≤ 4 * Real.sqrt (Real.sqrt t) := by
        rw [← Real.log_div (by linarith) hh.ne', add_div, div_self hh.ne', ← hu4, Real.log_pow]
        push_cast; linarith [Real.log_le_sub_one_of_pos hu]
    _ ≤ 4 * Real.sqrt (Real.sqrt (δ / (c * x ^ 2))) := by
        gcongr; exact div_le_div_of_nonneg_left hδ.le (by positivity) hlb
    _ = _ := by
        rw [Real.sqrt_div hδ.le, Real.sqrt_mul hc.le, Real.sqrt_sq hx.le, ← div_div,
          Real.sqrt_div (by positivity), Real.sqrt_div (Real.sqrt_nonneg δ)]; ring

private lemma sum_inv_sqrt_succ_le (m : ℕ) :
    ∑ p ∈ Finset.range m, (1 / Real.sqrt ((p : ℝ) + 1)) ≤ 2 * Real.sqrt (m : ℝ) := by
  refine (Finset.sum_le_sum (g := fun p ↦ 2 * (Real.sqrt ((p + 1 : ℕ) : ℝ) - Real.sqrt (p : ℝ)))
    fun p _ ↦ ?_).trans <| by
    rw [← Finset.mul_sum, Finset.sum_range_sub (fun p : ℕ ↦ Real.sqrt (p : ℝ)) m]; simp
  have hsq : (Real.sqrt ((p : ℝ) + 1) - Real.sqrt p) *
      (Real.sqrt ((p : ℝ) + 1) + Real.sqrt p) = 1 := by
    nlinarith [Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (p : ℝ) + 1),
      Real.mul_self_sqrt (Nat.cast_nonneg p)]
  rw [Nat.cast_add, Nat.cast_one, div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  nlinarith [Real.sqrt_le_sqrt (show (p : ℝ) ≤ (p : ℝ) + 1 by linarith)]

private lemma div_shift_sub_div_lt {c x n a : ℝ} (hc : 0 < c) (hx0 : 0 < x) (hxn : x ≤ n)
    (hn : 0 < n) (ha0 : 0 < a) (ha1 : a ≤ 1) :
    |c * x / (n + a) - x * (c / n)| < c / n := by
  rw [show c * x / (n + a) - x * (c / n) = -(a * c * x / (n * (n + a))) by
    field_simp [hn.ne', (by linarith : n + a ≠ 0)]; ring, abs_neg, abs_of_pos (by positivity)]
  calc a * c * x / (n * (n + a)) ≤ 1 * c * n / (n * (n + a)) := by gcongr
    _ = c / (n + a) := by field_simp [hn.ne', (by linarith : n + a ≠ 0)]
    _ < c / n := div_lt_div_of_pos_left hc hn (by linarith)

private lemma tendsto_freeDimer_reg {z₁ z₂ δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun p : ℕ × ℕ ↦ freeDimerSum z₁ z₂ δ p.1 p.2) (atTop ×ˢ atTop)
      (𝓝 (freeDimerInt z₁ z₂ δ)) := by
  let φ : ℝ × ℝ → ℝ := fun q ↦ Real.log (freeDimerIntegrand z₁ z₂ q.2 q.1 + δ)
  have hcont : Continuous φ :=
    (continuous_log_freeDimerIntegrand_add hδ).comp (continuous_snd.prodMk continuous_fst)
  have hsymm : (1 / (8 * Real.pi ^ 2)) *
      (∫ w₁ in (0 : ℝ)..Real.pi, ∫ w₂ in (0 : ℝ)..(2 * Real.pi), φ (w₂, w₁)) =
      freeDimerInt z₁ z₂ δ := by
    have hinner : ∀ w₁ : ℝ, (∫ w₂ in (0 : ℝ)..(2 * Real.pi), φ (w₂, w₁)) =
        2 * ∫ w₂ in (0 : ℝ)..Real.pi, Real.log (freeDimerIntegrand z₁ z₂ w₁ w₂ + δ) := fun w₁ ↦ by
      have hcw : Continuous fun w₂ ↦ φ (w₂, w₁) :=
        hcont.comp (continuous_id.prodMk continuous_const)
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcw.intervalIntegrable 0 Real.pi) (hcw.intervalIntegrable Real.pi (2 * Real.pi))]
      have hc := intervalIntegral.integral_comp_sub_left (fun w₂ ↦ φ (w₂, w₁)) (2 * Real.pi)
        (a := (0 : ℝ)) (b := Real.pi)
      simp only [sub_zero, show 2 * Real.pi - Real.pi = Real.pi by ring] at hc
      rw [show (∫ w₂ in Real.pi..(2 * Real.pi), φ (w₂, w₁)) = ∫ w₂ in (0 : ℝ)..Real.pi, φ (w₂, w₁)
        from hc.symm.trans <| intervalIntegral.integral_congr fun w₂ _ ↦ by
          simp [φ, freeDimerIntegrand_def, Real.cos_two_pi_sub]]; simp [φ, two_mul]
    simp_rw [hinner, intervalIntegral.integral_const_mul, freeDimerInt]
    field_simp [Real.pi_ne_zero]; ring
  rw [← hsymm]
  let R : ℕ × ℕ → ℝ := fun p ↦ (1 / (8 * Real.pi ^ 2)) *
    (((2 * Real.pi - 0) / p.2) * ((Real.pi - 0) / p.1) * ∑ k ∈ Finset.range p.1,
      ∑ j ∈ Finset.range p.2, φ (0 + ((j : ℝ) + 1) * ((2 * Real.pi - 0) / p.2),
        0 + ((k : ℝ) + 1) * ((Real.pi - 0) / p.1)))
  have hR : Tendsto R (atTop ×ˢ atTop) (𝓝 ((1 / (8 * Real.pi ^ 2)) *
      ∫ w₁ in (0 : ℝ)..Real.pi, ∫ w₂ in (0 : ℝ)..(2 * Real.pi), φ (w₂, w₁))) :=
    ((ProbabilityTheory.tendsto_riemannSum_rect_of_shift (a := (0 : ℝ)) (b := 2 * Real.pi)
      (c := (0 : ℝ)) (d := Real.pi) (θ₁ := 1) (θ₂ := 1) (g := φ) (by positivity) Real.pi_pos.le
      ⟨zero_le_one, le_rfl⟩ ⟨zero_le_one, le_rfl⟩ hcont.continuousOn).comp
      (Filter.tendsto_snd.prodMk Filter.tendsto_fst)).const_mul (1 / (8 * Real.pi ^ 2))
  have hdiff : Tendsto (fun p : ℕ × ℕ ↦ freeDimerSum z₁ z₂ δ p.1 p.2 - R p)
      (atTop ×ˢ atTop) (𝓝 0) := by
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
      (s := Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi) hcont.continuousOn
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc (2 * ε) (by positivity)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * Real.pi / η)
    have hKbd : ∀ {n : ℕ}, max K 1 ≤ n → 2 * Real.pi / (n : ℝ) < η := fun {n} hn ↦
      (div_lt_iff₀ (Nat.cast_pos.mpr (by omega))).mpr <| by
        have hKn : (K : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_left K 1) hn)
        linarith [(div_lt_iff₀ hη).mp (hK.trans_le hKn)]
    filter_upwards [(eventually_ge_atTop (max K 1)).prod_mk (eventually_ge_atTop (max K 1))]
      with p ⟨hm, hn⟩
    have hm_pos : (0 : ℝ) < p.1 := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < p.2 := Nat.cast_pos.mpr (by omega)
    rw [Real.dist_eq, sub_zero]; change |freeDimerSum z₁ z₂ δ p.1 p.2 - R p| < ε
    rw [freeDimerSum, show R p = (1 / (4 * (p.1 : ℝ) * (p.2 : ℝ))) * ∑ k ∈ Finset.range p.1,
      ∑ j ∈ Finset.range p.2, φ (((j : ℝ) + 1) * (2 * Real.pi / p.2),
        ((k : ℝ) + 1) * (Real.pi / p.1)) by
        dsimp [R]; simp only [zero_add, sub_zero]; rw [← mul_assoc]; congr 1
        field_simp [Real.pi_ne_zero, hm_pos.ne', hn_pos.ne']; ring,
      ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (p.1 : ℝ) * (p.2 : ℝ)))]
    have hrow : ∀ k ∈ Finset.range p.1,
        |(∑ j ∈ Finset.range p.2, φ (freeDimerW2 p.2 j, freeDimerW1 p.1 k)) -
          (∑ j ∈ Finset.range p.2, φ (((j : ℝ) + 1) * (2 * Real.pi / p.2),
            ((k : ℝ) + 1) * (Real.pi / p.1)))| ≤ (p.2 : ℝ) * (2 * ε) := by
      intro k hk; rw [← Finset.sum_sub_distrib]
      have hk1 : (k : ℝ) + 1 ≤ p.1 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      refine (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun j hj ↦ ?_).trans (by simp : ∑ _j ∈ Finset.range p.2, (2 * ε) ≤ _)
      have hj1 : (j : ℝ) + 1 ≤ p.2 := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have h1 : (freeDimerW2 p.2 j, freeDimerW1 p.1 k) ∈
          Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi := Set.mk_mem_prod
        ⟨by unfold freeDimerW2; positivity,
          (div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos])⟩
        ⟨by unfold freeDimerW1; positivity,
          (div_le_iff₀ (by positivity)).mpr (by nlinarith [pi_pos])⟩
      have h2 : (((j : ℝ) + 1) * (2 * Real.pi / p.2), ((k : ℝ) + 1) * (Real.pi / p.1)) ∈
          Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 Real.pi := Set.mk_mem_prod
        ⟨by positivity, by rw [mul_div_assoc', div_le_iff₀ hn_pos]; nlinarith [Real.pi_pos]⟩
        ⟨by positivity, by rw [mul_div_assoc', div_le_iff₀ hm_pos]; nlinarith [Real.pi_pos]⟩
      have hd : dist (freeDimerW2 p.2 j, freeDimerW1 p.1 k)
          (((j : ℝ) + 1) * (2 * Real.pi / p.2), ((k : ℝ) + 1) * (Real.pi / p.1)) < η := by
        rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
        refine ⟨(div_shift_sub_div_lt (by positivity) (by positivity) hj1 hn_pos
          zero_lt_one le_rfl).trans (hKbd hn), ?_⟩
        rw [show freeDimerW1 p.1 k = Real.pi * ((k : ℝ) + 1) / ((p.1 : ℝ) + 1 / 2) by
          unfold freeDimerW1; field_simp [(by positivity : 2 * (p.1 : ℝ) + 1 ≠ 0)]]
        exact (div_shift_sub_div_lt Real.pi_pos (by positivity) hk1 hm_pos (by norm_num)
          (by norm_num)).trans (lt_trans (div_lt_div_of_pos_right (by linarith [Real.pi_pos])
          hm_pos) (hKbd hm))
      simpa [Real.dist_eq] using (hη_spec _ h1 _ h2 hd).le
    have hsum_le := mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrow))
      (by positivity : (0 : ℝ) ≤ 1 / (4 * (p.1 : ℝ) * (p.2 : ℝ)))
    refine hsum_le.trans_lt ((show _ = ε / 2 by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      field_simp [hm_pos.ne', hn_pos.ne']; ring).trans_lt (half_lt_self hε))
  simpa only [sub_add_cancel, zero_add] using hdiff.add hR

private lemma freeDimerInt_sub_le {z₁ z₂ c₀ δ : ℝ} (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 4 * z₁ ^ 2 / Real.pi ^ 2) (hδ : 0 < δ) :
    |freeDimerInt z₁ z₂ δ - freeDimerInt z₁ z₂ 0| ≤
      (2 / Real.sqrt Real.pi) * (Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c₀)) := by
  let F := freeDimerIntegrand z₁ z₂
  let G : ℝ → ℝ := fun w₁ ↦ ∫ w₂ in (0 : ℝ)..Real.pi, Real.log (F w₁ w₂)
  let Gδ : ℝ → ℝ → ℝ := fun t w₁ ↦ ∫ w₂ in (0 : ℝ)..Real.pi, Real.log (F w₁ w₂ + t)
  have hlb : ∀ {w₁}, w₁ ∈ Set.Icc (0 : ℝ) Real.pi → ∀ w₂, c₀ * (Real.pi - w₁) ^ 2 ≤ F w₁ w₂ :=
    fun hw₁ w₂ ↦ (mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)).trans
      (freeDimerIntegrand_lower_bound z₁ z₂ hw₁ w₂)
  have hGδ_cont : ∀ {t : ℝ}, 0 < t → Continuous (Gδ t) := fun ht ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_log_freeDimerIntegrand_add ht) _ _
  have hG_pt : ∀ {t w₁ : ℝ}, 0 < t → w₁ ∈ Set.Ico (0 : ℝ) Real.pi →
      0 ≤ Gδ t w₁ - G w₁ ∧ Gδ t w₁ - G w₁ ≤
        Real.pi * (4 * Real.sqrt (Real.sqrt t) / Real.sqrt (Real.sqrt c₀)) *
          (Real.pi - w₁) ^ (-(1 / 2 : ℝ)) := by
    intro t w₁ ht hw₁; have hxw : 0 < Real.pi - w₁ := sub_pos.mpr hw₁.2
    have hcontG : Continuous fun w₂ ↦ Real.log (F w₁ w₂) := Continuous.log
      ((freeDimerIntegrand_continuous z₁ z₂).comp (continuous_const.prodMk continuous_id)) fun w₂ ↦
        (lt_of_lt_of_le (by positivity) (hlb ⟨hw₁.1, hw₁.2.le⟩ w₂)).ne'
    have hcontGδ : Continuous fun w₂ ↦ Real.log (F w₁ w₂ + t) :=
      (continuous_log_freeDimerIntegrand_add ht).comp (continuous_const.prodMk continuous_id)
    rw [show Gδ t w₁ - G w₁ =
      ∫ w₂ in (0 : ℝ)..Real.pi, (Real.log (F w₁ w₂ + t) - Real.log (F w₁ w₂)) from
      (intervalIntegral.integral_sub (hcontGδ.intervalIntegrable _ _)
        (hcontG.intervalIntegrable _ _)).symm]
    refine ⟨intervalIntegral.integral_nonneg Real.pi_pos.le fun w₂ _ ↦
        (log_add_sub_log_le_fourth_root ht hc₀ hxw (hlb ⟨hw₁.1, hw₁.2.le⟩ w₂)).1, ?_⟩
    have hle := intervalIntegral.integral_mono_on Real.pi_pos.le
      ((hcontGδ.intervalIntegrable (μ := volume) 0 Real.pi).sub
        (hcontG.intervalIntegrable (μ := volume) 0 Real.pi))
      (intervalIntegrable_const (c := (4 * Real.sqrt (Real.sqrt t) / Real.sqrt (Real.sqrt c₀)) *
        (Real.pi - w₁) ^ (-(1 / 2 : ℝ)))) fun w₂ _ ↦ by
      rw [Real.rpow_neg hxw.le, ← Real.sqrt_eq_rpow, ← one_div]
      exact (log_add_sub_log_le_fourth_root ht hc₀ hxw (hlb ⟨hw₁.1, hw₁.2.le⟩ w₂)).2
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, ← mul_assoc] at hle
  have hrpow_int : IntervalIntegrable (fun w₁ ↦ (Real.pi - w₁) ^ (-(1 / 2 : ℝ)))
      volume 0 Real.pi := by
    simpa only [sub_zero, sub_self] using ((intervalIntegral.intervalIntegrable_rpow'
      (r := -(1 / 2 : ℝ)) (a := 0) (b := Real.pi) (by norm_num)).comp_sub_left Real.pi).symm
  have hae : ∀ᵐ w₁ ∂(volume.restrict (Set.Ioc 0 Real.pi)), w₁ ∈ Set.Ico (0 : ℝ) Real.pi := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [show ∀ᵐ w₁ ∂volume, w₁ ≠ Real.pi by rw [ae_iff]; simp] with w₁ hne hw₁
    exact ⟨hw₁.1.le, lt_of_le_of_ne hw₁.2 hne⟩
  have hG_int : IntervalIntegrable G volume 0 Real.pi := by
    have hmeas : AEStronglyMeasurable G (volume.restrict (Set.Ioc 0 Real.pi)) := by
      let δn : ℕ → ℝ := fun n ↦ (1 / ((n : ℝ) + 1)) ^ 4
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n : ℕ ↦
        (hGδ_cont (by positivity : 0 < δn n)).aestronglyMeasurable) ?_
      filter_upwards [hae] with w₁ hw₁
      have hss : ∀ n : ℕ, Real.sqrt (Real.sqrt (δn n)) = 1 / ((n : ℝ) + 1) := fun n ↦ by
        rw [show δn n = ((1 / ((n : ℝ) + 1)) ^ 2) ^ 2 by dsimp [δn]; ring,
          Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
      have h0 : Tendsto (fun n : ℕ ↦ (Real.pi * (4 / Real.sqrt (Real.sqrt c₀)) *
          (Real.pi - w₁) ^ (-(1 / 2 : ℝ))) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul _
      simpa using (squeeze_zero (fun n ↦ (hG_pt (by positivity) hw₁).1) (fun n ↦ by
        have := (hG_pt (by positivity : 0 < δn n) hw₁).2; rw [hss n] at this
        convert this using 1; ring) h0).add_const (G w₁)
    have hio : ∀ f : ℝ → ℝ, IntervalIntegrable f volume 0 Real.pi ↔
        IntegrableOn f (Set.Ioc 0 Real.pi) volume := fun _ ↦
      intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le
    rw [hio]
    refine ((hio _ |>.mp ((hGδ_cont zero_lt_one).intervalIntegrable 0 Real.pi)).norm.add
      ((hio _ |>.mp hrpow_int).const_mul
        (Real.pi * (4 * Real.sqrt (Real.sqrt 1) / Real.sqrt (Real.sqrt c₀))))).mono' hmeas ?_
    filter_upwards [hae] with w₁ hw₁; have hpt := hG_pt zero_lt_one hw₁
    have hsub : |G w₁| ≤ |Gδ 1 w₁| + (Gδ 1 w₁ - G w₁) := by
      rw [← abs_of_nonneg hpt.1]; simpa [sub_sub_cancel] using abs_sub (Gδ 1 w₁) (Gδ 1 w₁ - G w₁)
    dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hpt.2]
  have hD_int := ((hGδ_cont hδ).intervalIntegrable 0 Real.pi).sub hG_int
  have hnn : 0 ≤ ∫ w₁ in (0 : ℝ)..Real.pi, (Gδ δ w₁ - G w₁) := by
    simpa using intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le
      (intervalIntegrable_const (c := (0 : ℝ))) hD_int fun w₁ hw₁ ↦ (hG_pt hδ ⟨hw₁.1.le, hw₁.2⟩).1
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hD_int
    (hrpow_int.const_mul (Real.pi * (4 * Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c₀))))
    fun w₁ hw₁ ↦ (hG_pt hδ ⟨hw₁.1.le, hw₁.2⟩).2
  have hrpow_val : ∫ w₁ in (0 : ℝ)..Real.pi, (Real.pi - w₁) ^ (-(1 / 2 : ℝ)) =
      2 * Real.sqrt Real.pi := by
    have hc := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (-(1 / 2 : ℝ))) Real.pi
      (a := (0 : ℝ)) (b := Real.pi)
    simp only [sub_self, sub_zero] at hc
    rw [hc, integral_rpow (Or.inl (by norm_num))]; norm_num [Real.sqrt_eq_rpow]; ring
  rw [intervalIntegral.integral_const_mul, hrpow_val] at hle; simp only [freeDimerInt, add_zero]
  rw [← mul_sub, ← intervalIntegral.integral_sub ((hGδ_cont hδ).intervalIntegrable _ _) hG_int,
    abs_mul, abs_of_pos (by positivity), abs_of_nonneg hnn]
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq <| by
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']
    exact Real.sq_sqrt Real.pi_pos.le

private lemma freeDimerSum_sub_le {z₁ z₂ c₀ δ : ℝ} {m N : ℕ} (hc₀ : 0 < c₀)
    (hc₂ : c₀ ≤ 4 * z₁ ^ 2 / 9) (hm : 1 ≤ m) (hN : 1 ≤ N) (hδ : 0 < δ) :
    |freeDimerSum z₁ z₂ δ m N - freeDimerSum z₁ z₂ 0 m N| ≤
      2 * (Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c₀)) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  simp only [freeDimerSum, add_zero, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (4 * (m : ℝ) * (N : ℝ)))]
  let f : ℕ → ℕ → ℝ := fun p j ↦
    freeDimerIntegrand z₁ z₂ (freeDimerW1 m (m - 1 - p)) (freeDimerW2 N j)
  have hlb_p : ∀ p ∈ Finset.range m, ∀ j : ℕ, c₀ * (((p : ℝ) + 1) / (m : ℝ)) ^ 2 ≤ f p j := by
    intro p hp j
    have hp_le : (p : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hp)
    have hcast : ((m - 1 - p : ℕ) : ℝ) + 1 = (m : ℝ) - (p : ℝ) := by
      linarith [show ((m - 1 - p : ℕ) : ℝ) + 1 + (p : ℝ) = (m : ℝ) by
        exact_mod_cast (show m - 1 - p + 1 + p = m by have := Finset.mem_range.mp hp; omega)]
    have hgap : Real.pi * (((p : ℝ) + 1) / (3 * (m : ℝ))) ≤
        Real.pi - freeDimerW1 m (m - 1 - p) := by
      rw [freeDimerW1, hcast, show Real.pi - 2 * Real.pi * ((m : ℝ) - (p : ℝ)) / (2 * m + 1) =
          Real.pi * (2 * (p : ℝ) + 1) / (2 * m + 1) by
          field_simp [(by positivity : 2 * (m : ℝ) + 1 ≠ 0)]; ring,
        show Real.pi * (((p : ℝ) + 1) / (3 * (m : ℝ))) = Real.pi * ((p : ℝ) + 1) / (3 * m) by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [Real.pi_pos, show ((p : ℝ) + 1) * (2 * (m : ℝ) + 1) ≤
        (2 * (p : ℝ) + 1) * (3 * (m : ℝ)) by nlinarith]
    calc c₀ * (((p : ℝ) + 1) / (m : ℝ)) ^ 2
        ≤ (4 * z₁ ^ 2 / 9) * (((p : ℝ) + 1) / (m : ℝ)) ^ 2 := by gcongr
      _ = (4 * z₁ ^ 2 / Real.pi ^ 2) * (Real.pi * (((p : ℝ) + 1) / (3 * (m : ℝ)))) ^ 2 := by
          field_simp [Real.pi_ne_zero]; ring
      _ ≤ (4 * z₁ ^ 2 / Real.pi ^ 2) * (Real.pi - freeDimerW1 m (m - 1 - p)) ^ 2 := by gcongr
      _ ≤ f p j := freeDimerIntegrand_lower_bound z₁ z₂
          ⟨by unfold freeDimerW1; positivity, by linarith [(by positivity :
            0 ≤ Real.pi * (((p : ℝ) + 1) / (3 * (m : ℝ))))]⟩ _
  rw [← Finset.sum_range_reflect (f := fun k ↦ ∑ j ∈ Finset.range N, _) m,
    abs_of_nonneg (Finset.sum_nonneg fun p hp ↦ Finset.sum_nonneg fun j _ ↦
      (log_add_sub_log_le_fourth_root hδ hc₀ (by positivity) (hlb_p p hp j)).1)]
  set Kδ : ℝ := 4 * Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c₀)
  calc (1 / (4 * (m : ℝ) * (N : ℝ))) *
        ∑ p ∈ Finset.range m, ∑ j ∈ Finset.range N, (Real.log (f p j + δ) - Real.log (f p j))
      ≤ (1 / (4 * (m : ℝ) * (N : ℝ))) * ∑ p ∈ Finset.range m,
          ((N : ℝ) * (Kδ * Real.sqrt (m : ℝ) * (1 / Real.sqrt ((p : ℝ) + 1)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦
          (Finset.sum_le_sum (g := fun _ ↦ Kδ * Real.sqrt (m : ℝ) * (1 / Real.sqrt ((p : ℝ) + 1)))
            fun j _ ↦ by
            have hbd := (log_add_sub_log_le_fourth_root hδ hc₀ (by positivity) (hlb_p p hp j)).2
            rw [Real.sqrt_div (by positivity), one_div_div] at hbd
            linarith [show Kδ * (Real.sqrt (m : ℝ) / Real.sqrt ((p : ℝ) + 1)) =
              Kδ * Real.sqrt (m : ℝ) * (1 / Real.sqrt ((p : ℝ) + 1)) by ring]).trans
            (by simp)) (by positivity)
    _ = (Kδ * Real.sqrt (m : ℝ) / (4 * (m : ℝ))) *
          ∑ p ∈ Finset.range m, (1 / Real.sqrt ((p : ℝ) + 1)) := by
        simp_rw [← Finset.mul_sum]; field_simp [hm_pos.ne', hN_pos.ne']
    _ ≤ (Kδ * Real.sqrt (m : ℝ) / (4 * (m : ℝ))) * (2 * Real.sqrt (m : ℝ)) := by
        gcongr; exact sum_inv_sqrt_succ_le m
    _ = _ := by dsimp [Kδ]; field_simp [hm_pos.ne']; exact Real.sq_sqrt hm_pos.le

/-- **Free-lattice dimer thermodynamic limit** (Section 3.3, eq. 1528). -/
theorem tendsto_freeDimerFreeEnergy {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) :
    Tendsto (fun p : ℕ × ℕ ↦ (1 / (4 * (p.1 : ℝ) * (p.2 : ℝ))) *
        Real.log ((kasteleynFreeMatrix (2 * p.1) p.2 (z₁ : ℂ) (z₂ : ℂ)).det.re))
      (atTop ×ˢ atTop) (𝓝 ((1 / (4 * Real.pi ^ 2)) * ∫ w₁ in (0 : ℝ)..Real.pi,
        ∫ w₂ in (0 : ℝ)..Real.pi, Real.log (freeDimerIntegrand z₁ z₂ w₁ w₂))) := by
  set c₀ : ℝ := min (4 * z₁ ^ 2 / Real.pi ^ 2) (4 * z₁ ^ 2 / 9)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  have hdet_eq : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      (1 / (4 * (p.1 : ℝ) * (p.2 : ℝ))) *
          Real.log ((kasteleynFreeMatrix (2 * p.1) p.2 (z₁ : ℂ) (z₂ : ℂ)).det.re) =
        freeDimerSum z₁ z₂ 0 p.1 p.2 := by
    intro ⟨m, N⟩ _ _
    have hre : (kasteleynFreeMatrix (2 * m) N (z₁ : ℂ) (z₂ : ℂ)).det.re =
        ∏ k ∈ Finset.range m, ∏ j ∈ Finset.range N,
          freeDimerIntegrand z₁ z₂ (freeDimerW1 m k) (freeDimerW2 N j) := by
      let g : ℕ → ℕ → ℝ := fun k j ↦
        4 * (z₁ ^ 2 * Real.cos (Real.pi * ((k : ℝ) + 1) / (2 * m + 1)) ^ 2 +
          z₂ ^ 2 * Real.cos (Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 1)) ^ 2)
      rw [det_kasteleynFreeMatrix,
        show (4 : ℂ) ^ (m * N) = ∏ _k : Fin m, ∏ _j : Fin N, ((4 : ℝ) : ℂ) by
          simp [← pow_mul, mul_comm], ← Finset.prod_mul_distrib]
      simp_rw [← Finset.prod_mul_distrib, ← Complex.ofReal_mul, ← Complex.ofReal_prod,
        Complex.ofReal_re]
      rw [Fin.prod_univ_eq_prod_range (fun k ↦ ∏ j : Fin N, g k j.val) m]
      refine Finset.prod_congr rfl fun k _ ↦ (Fin.prod_univ_eq_prod_range (g k) N).trans <|
        Finset.prod_congr rfl fun j _ ↦ ?_
      simpa [g, freeDimerW1, freeDimerW2, show 2 * (Real.pi * ((k : ℝ) + 1) / (2 * m + 1)) =
          2 * Real.pi * ((k : ℝ) + 1) / (2 * m + 1) by ring,
        show 2 * (Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 1)) =
          2 * Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 1) by ring] using
        (freeDimerIntegrand_eq_cos_sq z₁ z₂ (Real.pi * ((k : ℝ) + 1) / (2 * m + 1))
          (Real.pi * ((j : ℝ) + 1) / ((N : ℝ) + 1))).symm
    have hpos : ∀ k ∈ Finset.range m, ∀ j : ℕ,
        0 < freeDimerIntegrand z₁ z₂ (freeDimerW1 m k) (freeDimerW2 N j) := fun k hk j ↦ by
      have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hk)
      have hlt : freeDimerW1 m k < Real.pi :=
        (div_lt_iff₀ (by positivity)).mpr (by nlinarith [pi_pos])
      exact lt_of_lt_of_le (mul_pos (by positivity) (sq_pos_of_pos (sub_pos.mpr hlt)))
        (freeDimerIntegrand_lower_bound z₁ z₂ ⟨by unfold freeDimerW1; positivity, hlt.le⟩ _)
    rw [hre, freeDimerSum, Real.log_prod fun k hk ↦
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hpos k hk j).ne']
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Real.log_prod fun j _ ↦ (hpos k hk j).ne']; simp_rw [add_zero]
  rw [show (1 / (4 * Real.pi ^ 2)) * ∫ w₁ in (0 : ℝ)..Real.pi, ∫ w₂ in (0 : ℝ)..Real.pi,
      Real.log (freeDimerIntegrand z₁ z₂ w₁ w₂) = freeDimerInt z₁ z₂ 0 by simp [freeDimerInt],
    Metric.tendsto_nhds]; intro ε hε
  set B := (2 + 2 / Real.sqrt Real.pi) / Real.sqrt (Real.sqrt c₀); have hB : 0 < B := by positivity
  let δ : ℝ := (ε / (3 * B)) ^ 4; have hδ : 0 < δ := by positivity
  have hδ_root : Real.sqrt (Real.sqrt δ) = ε / (3 * B) := by
    rw [show δ = ((ε / (3 * B)) ^ 2) ^ 2 by dsimp [δ]; ring,
      Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_freeDimer_reg (z₁ := z₁) (z₂ := z₂) hδ)
      (ε / 3) (by positivity),
    (eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p hp ⟨hm, hN⟩
  rw [hdet_eq p hm hN, Real.dist_eq]; rw [Real.dist_eq] at hp
  have hsum_bd : |freeDimerSum z₁ z₂ δ p.1 p.2 - freeDimerSum z₁ z₂ 0 p.1 p.2| +
      |freeDimerInt z₁ z₂ δ - freeDimerInt z₁ z₂ 0| ≤ ε / 3 :=
    (add_le_add (freeDimerSum_sub_le hc₀ (min_le_right _ _) hm hN hδ)
      (freeDimerInt_sub_le hc₀ (min_le_left _ _) hδ)).trans_eq <| by
      rw [show 2 * (Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c₀)) +
        (2 / Real.sqrt Real.pi) * (Real.sqrt (Real.sqrt δ) / Real.sqrt (Real.sqrt c₀)) =
        B * Real.sqrt (Real.sqrt δ) by dsimp [B]; ring, hδ_root]; field_simp [hB.ne']
  rw [abs_sub_comm (freeDimerSum z₁ z₂ δ p.1 p.2)] at hsum_bd
  linarith [abs_sub_le (freeDimerSum z₁ z₂ 0 p.1 p.2) (freeDimerSum z₁ z₂ δ p.1 p.2)
    (freeDimerInt z₁ z₂ 0), abs_sub_le (freeDimerSum z₁ z₂ δ p.1 p.2)
    (freeDimerInt z₁ z₂ δ) (freeDimerInt z₁ z₂ 0)]
/-- Square-root form $\frac{1}{2mN} \ln \sqrt{\mathrm{Re}\det D_{2m,N}} \to \ln Z^{QL}$. -/
theorem tendsto_freeDimerFreeEnergy_sqrt {z₁ z₂ : ℝ} (hz₁ : z₁ ≠ 0) :
    Tendsto (fun p : ℕ × ℕ ↦ (1 / (2 * (p.1 : ℝ) * (p.2 : ℝ))) *
        Real.log (Real.sqrt ((kasteleynFreeMatrix (2 * p.1) p.2 (z₁ : ℂ) (z₂ : ℂ)).det.re)))
      (atTop ×ˢ atTop) (𝓝 ((1 / (4 * Real.pi ^ 2)) * ∫ w₁ in (0 : ℝ)..Real.pi,
        ∫ w₂ in (0 : ℝ)..Real.pi, Real.log (freeDimerIntegrand z₁ z₂ w₁ w₂))) := by
  refine (tendsto_freeDimerFreeEnergy hz₁).congr fun p ↦ ?_
  have hnn : 0 ≤ (kasteleynFreeMatrix (2 * p.1) p.2 (z₁ : ℂ) (z₂ : ℂ)).det.re := by
    rw [det_kasteleynFreeMatrix,
      show (4 : ℂ) ^ (p.1 * p.2) = (((4 : ℝ) ^ (p.1 * p.2) : ℝ) : ℂ) by push_cast; rfl]
    simp_rw [← Complex.ofReal_prod, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
  rw [Real.log_sqrt hnn]; ring

/-! ### 2. Fisher 6-Site Cluster & Exact 6 → 4 Reduction (Section 3.5) -/

/-- The $6 \times 6$ internal adjacency matrix of the Fisher 6-site cluster (eq. 1885). -/
def fisherCluster6 : Matrix (Fin 6) (Fin 6) ℝ :=
  !![ 0, 0, -1, 0, 0, 1; 0, 0, 0, -1, 1, 0; 1, 0, 0, 0, 0, -1;
      0, 1, 0, 0, -1, 0; 0, -1, 0, 1, 0, 1; -1, 0, 1, 0, -1, 0]
/-- Definitional formula for `fisherCluster6`. -/
theorem fisherCluster6_def :
    fisherCluster6 = !![ 0, 0, -1, 0, 0, 1; 0, 0, 0, -1, 1, 0; 1, 0, 0, 0, 0, -1;
      0, 1, 0, 0, -1, 0; 0, -1, 0, 1, 0, 1; -1, 0, 1, 0, -1, 0] := by rfl
/-- `fisherCluster6` is alternating. -/
theorem fisherCluster6_isAlternating : fisherCluster6.IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [fisherCluster6],
    fun i ↦ by fin_cases i <;> simp [fisherCluster6]⟩

/-- The $4 \times 4$ reduced internal cluster matrix ordered as $(R, L, U, D)$ (eq. 1931). -/
def fisherCluster4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, -1, -1; -1, 0, 1, -1; 1, -1, 0, 1; 1, 1, -1, 0]
/-- Definitional formula for `fisherCluster4`. -/
theorem fisherCluster4_def :
    fisherCluster4 = !![0, 1, -1, -1; -1, 0, 1, -1; 1, -1, 0, 1; 1, 1, -1, 0] := by rfl
/-- `fisherCluster4` is alternating. -/
theorem fisherCluster4_isAlternating : fisherCluster4.IsAlternating :=
  Matrix.isAlternating_iff.mpr ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [fisherCluster4],
    fun i ↦ by fin_cases i <;> simp [fisherCluster4]⟩

/-- Unoccupied internal vertices of the 6-site Fisher cluster after removing occupied legs `S`. -/
abbrev FisherClusterRem (S : Finset (Fin 4)) : Type := {v : Fin 6 // ∀ x ∈ S, v ≠ x.castAdd 2}

/-- Decidable adjacency on the 6-site Fisher cluster graph. -/
def fisherEdge (u v : Fin 6) : Bool :=
  (u == 0 && (v == 2 || v == 5)) || (u == 1 && (v == 3 || v == 4)) ||
  (u == 2 && (v == 0 || v == 5)) || (u == 3 && (v == 1 || v == 4)) ||
  (u == 4 && (v == 1 || v == 3 || v == 5)) || (u == 5 && (v == 0 || v == 2 || v == 4))
/-- Equivalence between `fisherEdge u v = true` and `fisherCluster6 u v ≠ 0`. -/
@[simp] theorem fisherEdge_eq_true_iff (u v : Fin 6) :
    fisherEdge u v = true ↔ fisherCluster6 u v ≠ 0 := by
  fin_cases u <;> fin_cases v <;> simp [fisherEdge, fisherCluster6]

/-- Finset of internal dimer coverings of `FisherClusterRem S` using edges of `fisherCluster6`. -/
noncomputable def fisherInternalMatchings (S : Finset (Fin 4)) :
    Finset (TauCeti.PerfectMatching (FisherClusterRem S)) := by
  classical
  exact Finset.univ.filter fun M ↦ ∀ v : FisherClusterRem S, fisherCluster6 v.val (M.val v).val ≠ 0
/-- Membership characterization for `fisherInternalMatchings`. -/
theorem mem_fisherInternalMatchings {S : Finset (Fin 4)}
    {M : TauCeti.PerfectMatching (FisherClusterRem S)} :
    M ∈ fisherInternalMatchings S ↔
      ∀ v : FisherClusterRem S, fisherCluster6 v.val (M.val v).val ≠ 0 := by
  classical simp [fisherInternalMatchings]

private def fisherActive (b0 b1 b2 b3 : Bool) (v : Fin 6) : Bool :=
  if v.val = 0 then !b0 else if v.val = 1 then !b1
  else if v.val = 2 then !b2 else if v.val = 3 then !b3 else true
private def fisherPartnerB (b0 b1 b2 b3 : Bool) (v : Fin 6) : Fin 6 :=
  if v.val = 0 then (if !b2 then 2 else 5)
  else if v.val = 1 then (if !b3 then 3 else 4)
  else if v.val = 2 then (if !b0 then 0 else 5)
  else if v.val = 3 then (if !b1 then 1 else 4)
  else if v.val = 4 then (if !b1 && b3 then 1 else if b1 && !b3 then 3 else 5)
  else (if !b0 && b2 then 0 else if b0 && !b2 then 2 else 4)
private lemma fisherPartnerB_valid :
    ∀ b0 b1 b2 b3 : Bool, (b0 ^^ b1 ^^ b2 ^^ b3) = false → ∀ v : Fin 6,
      fisherActive b0 b1 b2 b3 v = true →
        fisherActive b0 b1 b2 b3 (fisherPartnerB b0 b1 b2 b3 v) = true ∧
        fisherPartnerB b0 b1 b2 b3 (fisherPartnerB b0 b1 b2 b3 v) = v ∧
        fisherPartnerB b0 b1 b2 b3 v ≠ v ∧
        fisherEdge v (fisherPartnerB b0 b1 b2 b3 v) = true := by decide

private lemma fisherTriangle_unique {a b c d : Fin 6} {act : Fin 6 → Bool} {g : Fin 6 → Fin 6}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hc : act c = true)
    (hact : ∀ u, act u = true → act (g u) = true) (hinv : ∀ u, act u = true → g (g u) = u)
    (hna : act a = true → g a = b ∨ g a = c) (hnb : act b = true → g b = a ∨ g b = c)
    (hnc : g c = a ∨ g c = b ∨ g c = d) :
    (act a = true → g a = if act b then b else c) ∧
    (act b = true → g b = if act a then a else c) ∧
    (g c = if act a && !act b then a else if !act a && act b then b else d) := by
  have hne : ∀ {x y}, act x = true → act y = false → g x ≠ y := fun hx hy h ↦ by
    have := h ▸ hact _ hx; simp [hy] at this
  cases ha : act a <;> cases hb : act b <;> simp only [Bool.false_eq_true, Bool.not_false,
    Bool.not_true, Bool.and_true, Bool.and_false, ↓reduceIte, IsEmpty.forall_iff, forall_const,
    true_and]
  · exact (hnc.resolve_left (hne hc ha)).resolve_left (hne hc hb)
  · have hgb : g b = c := (hnb hb).resolve_left (hne hb ha); exact ⟨hgb, by rw [← hgb, hinv b hb]⟩
  · have hga : g a = c := (hna ha).resolve_left (hne ha hb); exact ⟨hga, by rw [← hga, hinv a ha]⟩
  · have hga : g a = b := (hna ha).resolve_right fun h ↦ by
      have hgc : g c = a := by rw [← h, hinv a ha]
      rcases hnb hb with h1 | h1 <;> have h2 := hinv b hb
      · rw [h1, h] at h2; exact hbc h2.symm
      · rw [h1, hgc] at h2; exact hab h2
    have hgb : g b = a := by rw [← hga, hinv a ha]
    refine ⟨hga, hgb, (hnc.resolve_left fun h ↦ ?_).resolve_left fun h ↦ ?_⟩
    · have := hinv c hc; rw [h, hga] at this; exact hbc this
    · have := hinv c hc; rw [h, hgb] at this; exact hac this

/-- **Local Fisher 6-site dimer bijection** (Section 3.5, L1863–1882). -/
theorem card_fisherInternalMatchings (S : Finset (Fin 4)) :
    (fisherInternalMatchings S).card = if Even S.card then 1 else 0 := by
  classical
  set b0 : Bool := decide ((0 : Fin 4) ∈ S); set b1 : Bool := decide ((1 : Fin 4) ∈ S)
  set b2 : Bool := decide ((2 : Fin 4) ∈ S); set b3 : Bool := decide ((3 : Fin 4) ∈ S)
  have hcast : ∀ a : Fin 4, (∀ x ∈ S, a.castAdd 2 ≠ x.castAdd 2) ↔ a ∉ S := fun a ↦
    ⟨fun h ha ↦ h a ha rfl, fun h x hx heq ↦ h ((Fin.castAdd_injective 4 2 heq) ▸ hx)⟩
  have hact_iff : ∀ v : Fin 6,
      fisherActive b0 b1 b2 b3 v = true ↔ ∀ x ∈ S, v ≠ x.castAdd 2 := fun v ↦ by
    fin_cases v <;> [simpa [fisherActive, b0] using (hcast 0).symm;
      simpa [fisherActive, b1] using (hcast 1).symm; simpa [fisherActive, b2] using (hcast 2).symm;
      simpa [fisherActive, b3] using (hcast 3).symm;
      exact ⟨fun _ x _ ↦ by fin_cases x <;> decide, fun _ ↦ rfl⟩;
      exact ⟨fun _ x _ ↦ by fin_cases x <;> decide, fun _ ↦ rfl⟩]
  by_cases heven : Even S.card
  · rw [ite_eq_left heven]
    have hcard : S.card = (if b0 then 1 else 0) + (if b1 then 1 else 0) +
        (if b2 then 1 else 0) + (if b3 then 1 else 0) := by
      have h := Finset.card_filter (fun x : Fin 4 ↦ x ∈ S) Finset.univ
      rw [show Finset.univ.filter (fun x : Fin 4 ↦ x ∈ S) = S by ext x; simp,
        Fin.sum_univ_four] at h; simpa [b0, b1, b2, b3] using h
    have hxor : (b0 ^^ b1 ^^ b2 ^^ b3) = false := by
      obtain ⟨t, ht⟩ := heven
      cases hb0 : b0 <;> cases hb1 : b1 <;> cases hb2 : b2 <;> cases hb3 : b3 <;>
        simp [hb0, hb1, hb2, hb3] at hcard ⊢ <;> omega
    have hv := fun v : FisherClusterRem S ↦
      fisherPartnerB_valid b0 b1 b2 b3 hxor v.val ((hact_iff v.val).mpr v.prop)
    let f₀ : FisherClusterRem S → FisherClusterRem S :=
      fun v ↦ ⟨fisherPartnerB b0 b1 b2 b3 v.val, (hact_iff _).mp (hv v).1⟩
    let M₀ := TauCeti.PerfectMatching.ofInvolutive (f := f₀)
      (fun v ↦ Subtype.ext (hv v).2.1) (fun v h ↦ (hv v).2.2.1 (congrArg Subtype.val h))
    have hM₀_val : ∀ v : FisherClusterRem S, (M₀.val v).val = fisherPartnerB b0 b1 b2 b3 v.val :=
      fun v ↦ congrArg Subtype.val (TauCeti.PerfectMatching.ofInvolutive_apply _ _ v)
    have hM₀_mem : M₀ ∈ fisherInternalMatchings S := mem_fisherInternalMatchings.mpr fun v ↦
      (fisherEdge_eq_true_iff _ _).mp <| (hM₀_val v).symm ▸ (hv v).2.2.2
    have huniq : ∀ M ∈ fisherInternalMatchings S, M = M₀ := by
      intro M hM; rw [mem_fisherInternalMatchings] at hM
      let g : Fin 6 → Fin 6 := fun u ↦
        if hu : ∀ x ∈ S, u ≠ x.castAdd 2 then (M.val ⟨u, hu⟩).val else u
      have hg_eq : ∀ {u} (hu : ∀ x ∈ S, u ≠ x.castAdd 2), g u = (M.val ⟨u, hu⟩).val :=
        fun hu ↦ dite_eq_left hu
      have hga : ∀ u, fisherActive b0 b1 b2 b3 u = true →
          fisherActive b0 b1 b2 b3 (g u) = true := fun u hu ↦ by
        have hu' := (hact_iff u).mp hu; rw [hg_eq hu']; exact (hact_iff _).mpr (M.val ⟨u, hu'⟩).prop
      have hgi : ∀ u, fisherActive b0 b1 b2 b3 u = true → g (g u) = u := fun u hu ↦ by
        have hu' := (hact_iff u).mp hu; rw [hg_eq hu', hg_eq (M.val ⟨u, hu'⟩).prop]
        exact congrArg Subtype.val (M.apply_apply ⟨u, hu'⟩)
      have hnb : ∀ u : Fin 6, fisherActive b0 b1 b2 b3 u = true →
          (u = 0 → g u = 2 ∨ g u = 5) ∧ (u = 1 → g u = 3 ∨ g u = 4) ∧
          (u = 2 → g u = 0 ∨ g u = 5) ∧ (u = 3 → g u = 1 ∨ g u = 4) ∧
          (u = 4 → g u = 1 ∨ g u = 3 ∨ g u = 5) ∧ (u = 5 → g u = 0 ∨ g u = 2 ∨ g u = 4) := by
        intro u hu; have hu' := (hact_iff u).mp hu
        have he : fisherEdge u (g u) = true :=
          hg_eq hu' ▸ (fisherEdge_eq_true_iff _ _).mpr (hM ⟨u, hu'⟩)
        generalize hw : g u = w at he; fin_cases u <;> fin_cases w <;> simp [fisherEdge] at he ⊢
      have hL := fisherTriangle_unique (a := 0) (b := 2) (c := 5) (d := 4)
        (by decide) (by decide) (by decide) rfl hga hgi
        (fun h ↦ (hnb 0 h).1 rfl) (fun h ↦ (hnb 2 h).2.2.1 rfl) ((hnb 5 rfl).2.2.2.2.2 rfl)
      have hR := fisherTriangle_unique (a := 1) (b := 3) (c := 4) (d := 5)
        (by decide) (by decide) (by decide) rfl hga hgi
        (fun h ↦ (hnb 1 h).2.1 rfl) (fun h ↦ (hnb 3 h).2.2.2.1 rfl) ((hnb 4 rfl).2.2.2.2.1 rfl)
      refine Subtype.ext (Equiv.ext fun ⟨u, hu⟩ ↦ Subtype.ext ?_)
      have hv_act := (hact_iff u).mpr hu
      rw [hM₀_val ⟨u, hu⟩, show (M.val ⟨u, hu⟩).val = g u by dsimp only [g]; rw [dite_eq_left hu]]
      fin_cases u <;> [simpa [fisherActive, fisherPartnerB] using hL.1 hv_act;
        simpa [fisherActive, fisherPartnerB] using hR.1 hv_act;
        simpa [fisherActive, fisherPartnerB] using hL.2.1 hv_act;
        simpa [fisherActive, fisherPartnerB] using hR.2.1 hv_act;
        simpa [fisherActive, fisherPartnerB] using hR.2.2;
        simpa [fisherActive, fisherPartnerB] using hL.2.2]
    rw [show fisherInternalMatchings S = {M₀} by
      ext M; simp only [Finset.mem_singleton]; exact ⟨huniq M, fun h ↦ h ▸ hM₀_mem⟩,
      Finset.card_singleton]
  · rw [ite_eq_right heven]
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun M _ ↦ ?_)
    obtain ⟨t, ht⟩ := TauCeti.even_card_of_nonempty_perfectMatching (FisherClusterRem S) ⟨M⟩
    rw [Fintype.card_subtype, show Finset.univ.filter (fun v : Fin 6 ↦ ∀ x ∈ S, v ≠ x.castAdd 2) =
        Finset.univ \ S.map ⟨Fin.castAdd 2, Fin.castAdd_injective 4 2⟩ by
        ext v; simp [Finset.mem_sdiff, Finset.mem_map, eq_comm],
      Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, Finset.card_map]
      at ht
    have hle : S.card ≤ 6 := (Finset.card_le_univ S).trans (by simp); exact heven ⟨3 - t, by omega⟩

/-- External Fisher-cluster legs $\{R, L, U, D\}$ incident to vertex `v` in `E`. -/
noncomputable def torusVertexExternalLegs {m n : ℕ} (E : Finset (TorusEdge m n))
    (v : Fin m × Fin n) : Finset (Fin 4) := by
  classical
  exact Finset.univ.filter fun d : Fin 4 ↦
    (d = 0 ∧ Sum.inl v ∈ E) ∨ (d = 1 ∧ ∃ c : Fin n, finNext c = v.2 ∧ Sum.inl (v.1, c) ∈ E) ∨
    (d = 2 ∧ Sum.inr v ∈ E) ∨ (d = 3 ∧ ∃ r : Fin m, finNext r = v.1 ∧ Sum.inr (r, v.2) ∈ E)
/-- Membership characterization for `torusVertexExternalLegs`. -/
theorem mem_torusVertexExternalLegs {m n : ℕ} (E : Finset (TorusEdge m n)) (v : Fin m × Fin n)
    (d : Fin 4) : d ∈ torusVertexExternalLegs E v ↔ (d = 0 ∧ Sum.inl v ∈ E) ∨
      (d = 1 ∧ ∃ c : Fin n, finNext c = v.2 ∧ Sum.inl (v.1, c) ∈ E) ∨
      (d = 2 ∧ Sum.inr v ∈ E) ∨
      (d = 3 ∧ ∃ r : Fin m, finNext r = v.1 ∧ Sum.inr (r, v.2) ∈ E) := by
  classical
  rw [torusVertexExternalLegs, Finset.mem_filter]; exact and_iff_right (Finset.mem_univ d)
/-- Bridge from `LatticeIsing.IsClosedPolygon` to the Fisher 6-site cluster bijection. -/
theorem card_fisherInternalMatchings_of_isClosedPolygon {m n : ℕ}
    {E : Finset (TorusEdge m n)} (hE : IsClosedPolygon E) (v : Fin m × Fin n) :
    (fisherInternalMatchings (torusVertexExternalLegs E v)).card = 1 := by
  classical
  have hdeg : (torusVertexExternalLegs E v).card = torusVertexDeg E v := by
    rw [torusVertexExternalLegs, Finset.card_filter, Fin.sum_univ_four]
    simp only [Fin.reduceEq, false_and, true_and, false_or, or_false]; rfl
  rw [card_fisherInternalMatchings, hdeg, ite_eq_left (hE v)]

/-- Top-left $4 \times 4$ external-leg block $C$ of `fisherCluster6`. -/
def fisherBlockC : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]
/-- Top-right $4 \times 2$ coupling block $B$ of `fisherCluster6`. -/
def fisherBlockB : Matrix (Fin 4) (Fin 2) ℝ := !![0, 1; 1, 0; 0, -1; -1, 0]
/-- Bottom-right $2 \times 2$ internal-pair block $J$ of `fisherCluster6`. -/
def fisherBlockJ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
/-- Explicit inverse $J^{-1}$ of `fisherBlockJ`. -/
def fisherBlockJInv : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
/-- Exact Schur-complement identity $C - B J^{-1} (-B^T) = A_{\mathrm{int}}$ (eqs. 1925–1931). -/
theorem fisherCluster6_schur_eq_fisherCluster4 :
    fisherBlockC - fisherBlockB * fisherBlockJInv * (-fisherBlockBᵀ) = fisherCluster4 := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply,
    fisherBlockC, fisherBlockB, fisherBlockJInv, fisherCluster4, Fin.sum_univ_two,
    Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.cons_val] <;> norm_num

/-- Extension of an arbitrary external-leg matrix `X` on `α × Fin 4` to the 6-site matrix `Ā`. -/
def fisher6Extend {α R : Type*} [DecidableEq α] [CommRing R] [Algebra ℝ R]
    (X : Matrix (α × Fin 4) (α × Fin 4) R) : Matrix (α × Fin 6) (α × Fin 6) R :=
  ((1 : Matrix α α R) ⊗ₖ fisherCluster6.map (algebraMap ℝ R)) + Matrix.of fun p q ↦
    if hp : p.2.val < 4 then
      if hq : q.2.val < 4 then X (p.1, ⟨p.2.val, hp⟩) (q.1, ⟨q.2.val, hq⟩) else 0 else 0
/-- Definitional formula for `fisher6Extend`. -/
theorem fisher6Extend_def {α R : Type*} [DecidableEq α] [CommRing R] [Algebra ℝ R]
    (X : Matrix (α × Fin 4) (α × Fin 4) R) : fisher6Extend X =
    ((1 : Matrix α α R) ⊗ₖ fisherCluster6.map (algebraMap ℝ R)) + Matrix.of fun p q ↦
      if hp : p.2.val < 4 then
        if hq : q.2.val < 4 then X (p.1, ⟨p.2.val, hp⟩) (q.1, ⟨q.2.val, hq⟩) else 0 else 0 := by
  rfl

private def fisherBlockEquiv (α : Type*) : (α × Fin 4) ⊕ (α × Fin 2) ≃ α × Fin 6 where
  toFun | Sum.inl (a, i) => (a, i.castAdd 2) | Sum.inr (a, i) => (a, i.natAdd 4)
  invFun p := if h : p.2.val < 4 then Sum.inl (p.1, ⟨p.2.val, h⟩)
    else Sum.inr (p.1, ⟨p.2.val - 4, by omega⟩)
  left_inv := by rintro (⟨a, i⟩ | ⟨a, i⟩) <;> [simp [i.isLt]; simp [show ¬(4 + i.val < 4) by omega]]
  right_inv := by
    rintro ⟨a, i⟩; by_cases h : i.val < 4
    · simp [h]
    · simp only [h, ↓reduceDIte]; exact Prod.ext rfl (Fin.ext (by simp; omega))

/-- **Exact Schur-complement $6 \to 4$ determinant reduction** $\det \bar{A} = \det A$ (1925). -/
theorem det_fisher6_eq_det_fisher4 {α R : Type*} [Fintype α] [DecidableEq α]
    [CommRing R] [Algebra ℝ R] (X : Matrix (α × Fin 4) (α × Fin 4) R) :
    (fisher6Extend X).det =
      (X + (1 : Matrix α α R) ⊗ₖ fisherCluster4.map (algebraMap ℝ R)).det := by
  let Iα : Matrix α α R := 1
  let C := fisherBlockC.map (algebraMap ℝ R); let B := fisherBlockB.map (algebraMap ℝ R)
  let J := fisherBlockJ.map (algebraMap ℝ R); let Jinv := fisherBlockJInv.map (algebraMap ℝ R)
  have hJ : J * Jinv = 1 ∧ Jinv * J = 1 := by
    constructor <;> (ext i j; fin_cases i <;> fin_cases j <;>
      simp [J, Jinv, fisherBlockJ, fisherBlockJInv, Matrix.mul_apply, Fin.sum_univ_two])
  let D := Iα ⊗ₖ J; let Dinv := Iα ⊗ₖ Jinv
  let _ : Invertible D := ⟨Dinv,
    by simp only [Dinv, D, Iα, kronecker_mul, Matrix.mul_one, hJ.2, kronecker_one_one],
    by simp only [Dinv, D, Iα, kronecker_mul, Matrix.mul_one, hJ.1, kronecker_one_one]⟩
  have hdetD : D.det = 1 := by
    simp [D, Iα, det_kronecker_eq, Matrix.det_one,
      show J.det = 1 by simp [J, fisherBlockJ, Matrix.det_fin_two]]
  have hblocks : (fisher6Extend X).submatrix (fisherBlockEquiv α) (fisherBlockEquiv α) =
      Matrix.fromBlocks (X + Iα ⊗ₖ C) (Iα ⊗ₖ B) (Iα ⊗ₖ (-Bᵀ)) D := by
    ext (⟨a, i⟩ | ⟨a, i⟩) (⟨b, j⟩ | ⟨b, j⟩) <;>
      simp only [Matrix.submatrix_apply, fisher6Extend_def, Matrix.add_apply,
        Matrix.kronecker_apply, Matrix.map_apply, Matrix.of_apply, fisherBlockEquiv,
        Equiv.coe_fn_mk, Iα, D]
    · simp only [Matrix.fromBlocks_apply₁₁, Fin.val_castAdd, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
      rw [show fisherCluster6 (i.castAdd 2) (j.castAdd 2) = fisherBlockC i j by
        fin_cases i <;> fin_cases j <;> simp [fisherCluster6, fisherBlockC], add_comm]; rfl
    · simp only [Matrix.fromBlocks_apply₁₂, Fin.val_castAdd, Fin.val_natAdd, i.isLt,
        show ¬(4 + j.val < 4) by omega, ↓reduceDIte, add_zero]
      rw [show fisherCluster6 (i.castAdd 2) (j.natAdd 4) = fisherBlockB i j by
        fin_cases i <;> fin_cases j <;> simp [fisherCluster6, fisherBlockB]]; rfl
    · simp only [Matrix.fromBlocks_apply₂₁, Fin.val_natAdd, show ¬(4 + i.val < 4) by omega,
        ↓reduceDIte, add_zero]
      rw [show fisherCluster6 (i.natAdd 4) (j.castAdd 2) = -fisherBlockB j i by
        fin_cases i <;> fin_cases j <;> simp [fisherCluster6, fisherBlockB], map_neg]; rfl
    · simp only [Matrix.fromBlocks_apply₂₂, Fin.val_natAdd, show ¬(4 + i.val < 4) by omega,
        ↓reduceDIte, add_zero]
      rw [show fisherCluster6 (i.natAdd 4) (j.natAdd 4) = fisherBlockJ i j by
        fin_cases i <;> fin_cases j <;> simp [fisherCluster6, fisherBlockJ]]; rfl
  have hschur : (X + Iα ⊗ₖ C) - (Iα ⊗ₖ B) * (⅟D) * (Iα ⊗ₖ (-Bᵀ)) =
      X + Iα ⊗ₖ fisherCluster4.map (algebraMap ℝ R) := by
    change (X + Iα ⊗ₖ C) - (Iα ⊗ₖ B) * Dinv * (Iα ⊗ₖ (-Bᵀ)) = _
    simp only [Dinv, Iα, kronecker_mul, Matrix.mul_one]
    have h4 : C - B * Jinv * (-Bᵀ) = fisherCluster4.map (algebraMap ℝ R) := by
      rw [← fisherCluster6_schur_eq_fisherCluster4]; ext i j
      simp only [C, B, Jinv, Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply,
        Matrix.transpose_apply, Matrix.map_apply, map_sub, map_sum, map_mul, map_neg]
    rw [add_sub_assoc]; congr 1
    ext ⟨a, i⟩ ⟨b, j⟩; simp only [Matrix.sub_apply, Matrix.kronecker_apply, ← h4]; ring
  rw [← Matrix.det_submatrix_equiv_self (fisherBlockEquiv α), hblocks, Matrix.det_fromBlocks₂₂,
    hdetD, one_mul, hschur]

/-! ### 3. Shift Matrices, Toroidal $4MN \times 4MN$ Matrices, and Onsager Limit (Section 3.5) -/

/-- Periodic ($s = 1$) or antiperiodic ($s = -1$) shift matrix $H_N^\pm$ (eq. 1968). -/
def kasteleynShift (N : ℕ) (s : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then 1 else if i.val + 1 = N ∧ j.val = 0 then s else 0
/-- Entry formula for `kasteleynShift`. -/
@[grind =] theorem kasteleynShift_apply (N : ℕ) (s : ℂ) (i j : Fin N) :
    kasteleynShift N s i j =
      if i.val + 1 = j.val then 1 else if i.val + 1 = N ∧ j.val = 0 then s else 0 := by rfl

/-- Orthogonality $H_N^\pm (H_N^\pm)^T = I_N$ for $s \in \{1, -1\}$ (eq. 1982). -/
theorem kasteleynShift_mul_transpose (N : ℕ) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    kasteleynShift N s * (kasteleynShift N s)ᵀ = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kasteleynShift_apply, Matrix.one_apply]
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  by_cases hlt : i.val + 1 < N
  · let r : Fin N := ⟨i.val + 1, hlt⟩
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun k _ hk ↦ by
      simp [show i.val + 1 ≠ k.val from fun h ↦ hk (Fin.ext h.symm), show i.val + 1 ≠ N by omega]]
    by_cases hij : i = j <;> [subst hij; skip]
    · simp [r]
    · simp [r, hij, show j.val ≠ i.val from fun h ↦ hij (Fin.ext h.symm)]
  · have hi : i.val + 1 = N := by omega
    let z0 : Fin N := ⟨0, by omega⟩
    rw [Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _) fun k _ hk ↦ by
      simp [show i.val + 1 ≠ k.val by omega, show k.val ≠ 0 from fun h ↦ hk (Fin.ext h)]]
    by_cases hij : i = j <;> [subst hij; skip]
    · simp [z0, hi, hs2, show N ≠ 0 by omega]
    · simp [z0, hij, hi, show j.val + 1 ≠ N from fun h ↦ hij (Fin.ext (by omega))]
/-- Orthogonality $(H_N^\pm)^T H_N^\pm = I_N$ for $s \in \{1, -1\}$. -/
theorem kasteleynShift_transpose_mul (N : ℕ) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    (kasteleynShift N s)ᵀ * kasteleynShift N s = 1 :=
  mul_eq_one_comm.mp (kasteleynShift_mul_transpose N hs)

/-- Fourier momentum angle $\theta_k^\pm$ for boundary sector $s \in \{1, -1\}$ (L2047). -/
noncomputable def kasteleynSectorAngle (N : ℕ) (s : ℂ) (k : ℕ) : ℝ :=
  if s = 1 then 2 * Real.pi * k / N else Real.pi * (2 * k + 1) / N
/-- Definitional formula for `kasteleynSectorAngle`. -/
theorem kasteleynSectorAngle_def (N : ℕ) (s : ℂ) (k : ℕ) : kasteleynSectorAngle N s k =
    if s = 1 then 2 * Real.pi * k / N else Real.pi * (2 * k + 1) / N := by rfl
/-- Eigenvalue $e^{i \theta_k^\pm}$ of `kasteleynShift N s`. -/
noncomputable def kasteleynSectorEig (N : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  Complex.exp ((kasteleynSectorAngle N s k : ℂ) * Complex.I)
/-- Definitional formula for `kasteleynSectorEig`. -/
theorem kasteleynSectorEig_def (N : ℕ) (s : ℂ) (k : ℕ) :
    kasteleynSectorEig N s k = Complex.exp ((kasteleynSectorAngle N s k : ℂ) * Complex.I) := by rfl

/-- Each eigenvalue of `kasteleynShift N s` satisfies $\lambda^N = s$. -/
theorem kasteleynSectorEig_pow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s = 1 ∨ s = -1) (k : ℕ) :
    kasteleynSectorEig N s k ^ N = s := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [kasteleynSectorEig_def, ← Complex.exp_nat_mul, kasteleynSectorAngle_def]
  rcases hs with rfl | rfl
  · rw [ite_eq_left rfl, show (N : ℂ) * (((2 * Real.pi * (k : ℝ) / N : ℝ) : ℂ) * Complex.I) =
      (k : ℕ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hNC],
      Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]
  · rw [ite_eq_right (by norm_num : (-1 : ℂ) ≠ 1),
      show (N : ℂ) * (((Real.pi * (2 * (k : ℝ) + 1) / N : ℝ) : ℂ) * Complex.I) =
      (k : ℕ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; field_simp [hNC],
      Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul,
      Complex.exp_pi_mul_I]

/-- The $N \times N$ DFT diagonalizing matrix $U_N(i, k) = (e^{i \theta_k^\pm})^i$ (L2035). -/
noncomputable def kasteleynDFT (N : ℕ) (s : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i k ↦ kasteleynSectorEig N s k.val ^ i.val
/-- Entry formula for `kasteleynDFT`. -/
@[grind =] theorem kasteleynDFT_apply (N : ℕ) (s : ℂ) (i k : Fin N) :
    kasteleynDFT N s i k = kasteleynSectorEig N s k.val ^ i.val := by rfl

private lemma star_kasteleynSectorEig (N : ℕ) (s : ℂ) (k : ℕ) :
    star (kasteleynSectorEig N s k) = (kasteleynSectorEig N s k)⁻¹ := by
  rw [kasteleynSectorEig_def, ← Complex.exp_neg, Complex.star_def, ← Complex.exp_conj]
  congr 1; simp [Complex.conj_ofReal]

/-- Unitarity / left inverse $\frac{1}{N} U_N^\dagger U_N = I_N$ for `kasteleynDFT`. -/
theorem kasteleynDFT_inv_mul_self {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((N : ℂ)⁻¹ • (kasteleynDFT N s)ᴴ) * kasteleynDFT N s = 1 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hne : ∀ r : ℕ, kasteleynSectorEig N s r ≠ 0 := fun _ ↦ Complex.exp_ne_zero _
  have hmul : (kasteleynDFT N s)ᴴ * kasteleynDFT N s = (N : ℂ) • 1 := by
    ext k₁ k₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kasteleynDFT_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    simp_rw [star_pow, star_kasteleynSectorEig, ← mul_pow, Fin.sum_univ_eq_sum_range]
    by_cases heq : k₁ = k₂
    · subst heq; rw [inv_mul_cancel₀ (hne k₁.val)]; simp
    · rw [ite_eq_right heq]
      set z : ℂ := (kasteleynSectorEig N s k₁.val)⁻¹ * kasteleynSectorEig N s k₂.val
      have hzN : z ^ N = 1 := by
        rw [mul_pow, inv_pow, kasteleynSectorEig_pow hN hs, kasteleynSectorEig_pow hN hs]
        rcases hs with rfl | rfl <;> norm_num
      have hz1 : z ≠ 1 := fun h1 ↦ by
        have hroot : kasteleynSectorEig N s k₁.val = kasteleynSectorEig N s k₂.val := by
          simpa [z, mul_inv_cancel_left₀ (hne k₁.val)] using
            (congrArg (kasteleynSectorEig N s k₁.val * ·) h1).symm
        have hsplit : ∀ r : ℕ, kasteleynSectorEig N s r =
            (if s = 1 then 1 else Complex.exp (Real.pi * Complex.I / N)) *
              Complex.exp (2 * Real.pi * Complex.I / N) ^ r := fun r ↦ by
          rw [kasteleynSectorEig_def, kasteleynSectorAngle_def, ← Complex.exp_nat_mul]; split_ifs
          · rw [one_mul]; congr 1; push_cast; ring
          · rw [← Complex.exp_add]; congr 1; push_cast; field_simp [hNC]; ring
        rw [hsplit k₁.val, hsplit k₂.val] at hroot
        exact heq (Fin.ext ((Complex.isPrimitiveRoot_exp N (by omega)).injOn_pow
          (Finset.mem_range.mpr k₁.isLt) (Finset.mem_range.mpr k₂.isLt)
          (mul_left_cancel₀ (by split_ifs <;> [exact one_ne_zero; exact Complex.exp_ne_zero _])
            hroot)))
      exact (mul_eq_zero.mp (by rw [mul_comm, geom_sum_mul, hzN, sub_self])).resolve_left
        (sub_ne_zero.mpr hz1)
  rw [Matrix.smul_mul, hmul, smul_smul, inv_mul_cancel₀ hNC, one_smul]

/-- Exact DFT diagonalization of `kasteleynShift N s` (Section 3.5, L1979/L2047). -/
theorem kasteleynDFT_diag_shift {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((N : ℂ)⁻¹ • (kasteleynDFT N s)ᴴ) * kasteleynShift N s * kasteleynDFT N s =
      Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N s k.val) := by
  have hmul : kasteleynShift N s * kasteleynDFT N s =
      kasteleynDFT N s * Matrix.diagonal (fun k : Fin N ↦ kasteleynSectorEig N s k.val) := by
    ext i k; rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [kasteleynDFT_apply, kasteleynShift_apply]
    by_cases hlt : i.val + 1 < N
    · let r : Fin N := ⟨i.val + 1, hlt⟩
      rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _) fun j _ hj ↦ by
        simp [show i.val + 1 ≠ j.val from fun h ↦ hj (Fin.ext h.symm), show i.val + 1 ≠ N by omega]]
      simp [r, pow_succ]
    · have hi : i.val + 1 = N := by omega
      let z0 : Fin N := ⟨0, by omega⟩
      rw [Finset.sum_eq_single_of_mem z0 (Finset.mem_univ _) fun j _ hj ↦ by
        simp [show i.val + 1 ≠ j.val by omega, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]]
      simp only [z0, hi, pow_zero, mul_one, show N ≠ 0 by omega, ↓reduceIte, and_self]
      rw [← pow_succ, hi, kasteleynSectorEig_pow hN hs]
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, kasteleynDFT_inv_mul_self hN hs, Matrix.one_mul]

/-- Exact DFT diagonalization of `(kasteleynShift N s)ᵀ`. -/
theorem kasteleynDFT_diag_shift_transpose {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s = 1 ∨ s = -1) :
    ((N : ℂ)⁻¹ • (kasteleynDFT N s)ᴴ) * (kasteleynShift N s)ᵀ * kasteleynDFT N s =
      Matrix.diagonal (fun k : Fin N ↦ (kasteleynSectorEig N s k.val)⁻¹) := by
  have hsh : (kasteleynShift N s)ᴴ = (kasteleynShift N s)ᵀ := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, kasteleynShift_apply]
    rcases hs with rfl | rfl <;> split_ifs <;> simp
  have hct := congrArg Matrix.conjTranspose (kasteleynDFT_diag_shift hN hs)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hsh, star_inv₀,
    Complex.star_def, Complex.conj_natCast, Matrix.smul_mul, Matrix.mul_assoc] at hct
  rw [← Matrix.smul_mul, ← Matrix.mul_assoc] at hct
  rw [hct]; congr 1; ext k; exact star_kasteleynSectorEig N s k.val

/-- Horizontal-forward $4 \times 4$ inter-cluster matrix with `z₁` at $(R, L)$ (eq. 2001). -/
def kasteleynHorizFwd (z₁ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, z₁, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
/-- Horizontal-backward $4 \times 4$ inter-cluster matrix with `-z₁` at $(L, R)$ (eq. 2009). -/
def kasteleynHorizBwd (z₁ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; -z₁, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]
/-- Vertical-forward $4 \times 4$ inter-cluster matrix with `z₂` at $(U, D)$ (eq. 2018). -/
def kasteleynVertFwd (z₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, z₂; 0, 0, 0, 0]
/-- Vertical-backward $4 \times 4$ inter-cluster matrix with `-z₂` at $(D, U)$ (eq. 2026). -/
def kasteleynVertBwd (z₂ : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, -z₂, 0]
/-- Inter-cluster external-leg coupling matrix on `(Fin N × Fin M) × Fin 4` (eqs. 2000–2032). -/
def kasteleynIsingInter (M N : ℕ) (z₁ z₂ s₁ s₂ : ℂ) :
    Matrix ((Fin N × Fin M) × Fin 4) ((Fin N × Fin M) × Fin 4) ℂ :=
  (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ kasteleynShift M s₁) ⊗ₖ kasteleynHorizFwd z₁) +
  (((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ (kasteleynShift M s₁)ᵀ) ⊗ₖ kasteleynHorizBwd z₁) +
  ((kasteleynShift N s₂ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) ⊗ₖ kasteleynVertFwd z₂) +
  (((kasteleynShift N s₂)ᵀ ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℂ)) ⊗ₖ kasteleynVertBwd z₂)
/-- Full $4MN \times 4MN$ reduced toroidal Kasteleyn–Fisher Ising matrix $A_{\pm\pm'}$ (2033). -/
noncomputable def kasteleynIsingMat (M N : ℕ) (z₁ z₂ s₁ s₂ : ℂ) :
    Matrix ((Fin N × Fin M) × Fin 4) ((Fin N × Fin M) × Fin 4) ℂ :=
  ((1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) ⊗ₖ fisherCluster4.map (algebraMap ℝ ℂ)) +
    kasteleynIsingInter M N z₁ z₂ s₁ s₂
/-- Definitional formula for `kasteleynIsingMat`. -/
theorem kasteleynIsingMat_def (M N : ℕ) (z₁ z₂ s₁ s₂ : ℂ) : kasteleynIsingMat M N z₁ z₂ s₁ s₂ =
    ((1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) ⊗ₖ fisherCluster4.map (algebraMap ℝ ℂ)) +
      kasteleynIsingInter M N z₁ z₂ s₁ s₂ := by rfl
/-- Full $6MN \times 6MN$ unreduced toroidal Fisher-cluster matrix $\bar{A}_{\pm \pm'}$. -/
noncomputable def kasteleynIsingMat6 (M N : ℕ) (z₁ z₂ s₁ s₂ : ℂ) :
    Matrix ((Fin N × Fin M) × Fin 6) ((Fin N × Fin M) × Fin 6) ℂ :=
  fisher6Extend (kasteleynIsingInter M N z₁ z₂ s₁ s₂)
/-- Exact equality $\det \bar{A}_{\pm \pm'} = \det A_{\pm \pm'}$ (Section 3.5, eq. 1925). -/
theorem det_kasteleynIsingMat6_eq_det_kasteleynIsingMat (M N : ℕ) (z₁ z₂ s₁ s₂ : ℂ) :
    (kasteleynIsingMat6 M N z₁ z₂ s₁ s₂).det = (kasteleynIsingMat M N z₁ z₂ s₁ s₂).det := by
  rw [kasteleynIsingMat6, det_fisher6_eq_det_fisher4, kasteleynIsingMat_def, add_comm]

/-- `kasteleynIsingMat M N z₁ z₂ s₁ s₂` is alternating (skew-symmetric with zero diagonal). -/
theorem kasteleynIsingMat_isAlternating (M N : ℕ) (z₁ z₂ s₁ s₂ : ℂ) :
    (kasteleynIsingMat M N z₁ z₂ s₁ s₂).IsAlternating := by
  rw [Matrix.isAlternating_iff]
  refine ⟨?_, fun ⟨⟨j, k⟩, a⟩ ↦ by
    simp only [kasteleynIsingMat_def, kasteleynIsingInter, Matrix.add_apply, Matrix.kronecker_apply]
    fin_cases a <;> simp [fisherCluster4, kasteleynHorizFwd, kasteleynHorizBwd,
      kasteleynVertFwd, kasteleynVertBwd]⟩
  have hH : (kasteleynHorizFwd z₁)ᵀ = -kasteleynHorizBwd z₁ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [kasteleynHorizFwd, kasteleynHorizBwd]
  have hV : (kasteleynVertFwd z₂)ᵀ = -kasteleynVertBwd z₂ := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [kasteleynVertFwd, kasteleynVertBwd]
  rw [kasteleynIsingMat_def, kasteleynIsingInter]
  simp only [Matrix.transpose_add, kronecker_transpose, Matrix.transpose_one,
    Matrix.transpose_transpose,
    show (fisherCluster4.map (algebraMap ℝ ℂ))ᵀ = -(fisherCluster4.map (algebraMap ℝ ℂ)) by
      ext a b; fin_cases a <;> fin_cases b <;> simp [fisherCluster4],
    hH, hV, show (kasteleynHorizBwd z₁)ᵀ = -kasteleynHorizFwd z₁ by
      rw [show kasteleynHorizBwd z₁ = -(kasteleynHorizFwd z₁)ᵀ by rw [hH, neg_neg],
        Matrix.transpose_neg, Matrix.transpose_transpose],
    show (kasteleynVertBwd z₂)ᵀ = -kasteleynVertFwd z₂ by
      rw [show kasteleynVertBwd z₂ = -(kasteleynVertFwd z₂)ᵀ by rw [hV, neg_neg],
        Matrix.transpose_neg, Matrix.transpose_transpose]]
  ext ⟨⟨j₁, k₁⟩, a⟩ ⟨⟨j₂, k₂⟩, b⟩
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.kronecker_apply]; ring

/-- The $4 \times 4$ Fourier-space Kasteleyn–Fisher block $A(\theta_1, \theta_2)$ (eq. 2038). -/
noncomputable def kasteleynIsingBlock (z₁ z₂ : ℂ) (θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![ 0, 1 + z₁ * Complex.exp ((θ₁ : ℂ) * Complex.I), -1, -1;
     -1 - z₁ * Complex.exp (-((θ₁ : ℂ) * Complex.I)), 0, 1, -1;
      1, -1, 0, 1 + z₂ * Complex.exp ((θ₂ : ℂ) * Complex.I);
      1, 1, -1 - z₂ * Complex.exp (-((θ₂ : ℂ) * Complex.I)), 0]
/-- Definitional formula for `kasteleynIsingBlock`. -/
theorem kasteleynIsingBlock_def (z₁ z₂ : ℂ) (θ₁ θ₂ : ℝ) : kasteleynIsingBlock z₁ z₂ θ₁ θ₂ =
    !![ 0, 1 + z₁ * Complex.exp ((θ₁ : ℂ) * Complex.I), -1, -1;
       -1 - z₁ * Complex.exp (-((θ₁ : ℂ) * Complex.I)), 0, 1, -1;
        1, -1, 0, 1 + z₂ * Complex.exp ((θ₂ : ℂ) * Complex.I);
        1, 1, -1 - z₂ * Complex.exp (-((θ₂ : ℂ) * Complex.I)), 0] := by rfl

/-- Exact evaluation of the $4 \times 4$ Fourier block determinant as `onsagerIntegrandTanh`. -/
theorem det_kasteleynIsingBlock (z₁ z₂ θ₁ θ₂ : ℝ) :
    (kasteleynIsingBlock (z₁ : ℂ) (z₂ : ℂ) θ₁ θ₂).det =
      (onsagerIntegrandTanh z₁ z₂ θ₁ θ₂ : ℂ) := by
  set e₁ := Complex.exp ((θ₁ : ℂ) * Complex.I); set e₁' := Complex.exp (-((θ₁ : ℂ) * Complex.I))
  set e₂ := Complex.exp ((θ₂ : ℂ) * Complex.I); set e₂' := Complex.exp (-((θ₂ : ℂ) * Complex.I))
  have h1 : e₁ * e₁' = 1 := by simp [e₁, e₁', ← Complex.exp_add]
  have h2 : e₂ * e₂' = 1 := by simp [e₂, e₂', ← Complex.exp_add]
  have hc1 : e₁ + e₁' = 2 * (Real.cos θ₁ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; simp only [e₁, e₁', neg_mul]; ring
  have hc2 : e₂ + e₂' = 2 * (Real.cos θ₂ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]; simp only [e₂, e₂', neg_mul]; ring
  have hdet : (kasteleynIsingBlock (z₁ : ℂ) (z₂ : ℂ) θ₁ θ₂).det =
      (1 + (z₁ : ℂ) * e₁) * (1 + (z₁ : ℂ) * e₁') * ((1 + (z₂ : ℂ) * e₂) * (1 + (z₂ : ℂ) * e₂')) -
        ((1 + (z₁ : ℂ) * e₁) + (1 + (z₁ : ℂ) * e₁')) *
          ((1 + (z₂ : ℂ) * e₂) + (1 + (z₂ : ℂ) * e₂')) + 4 := by
    rw [kasteleynIsingBlock_def, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Matrix.submatrix_apply, Fin.succAbove, Matrix.det_fin_three, e₁, e₁', e₂, e₂']; norm_num; ring
  rw [hdet, onsagerIntegrandTanh_def]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  linear_combination (z₁ : ℂ) ^ 2 * (1 + (z₂ : ℂ) * e₂) * (1 + (z₂ : ℂ) * e₂') * h1 +
    (z₂ : ℂ) ^ 2 * (1 + (z₁ : ℂ) ^ 2 + (z₁ : ℂ) * (e₁ + e₁')) * h2 +
    ((z₁ : ℂ) * (1 + (z₂ : ℂ) ^ 2) - 2 * (z₁ : ℂ)) * hc1 +
    ((z₂ : ℂ) * (1 + (z₁ : ℂ) ^ 2) - 2 * (z₂ : ℂ)) * hc2

/-- **Exact $4MN \times 4MN$ toroidal Kasteleyn–Fisher determinant evaluation** (eq. 2054). -/
theorem det_kasteleynIsingMat {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) (z₁ z₂ : ℝ) :
    (kasteleynIsingMat M N (z₁ : ℂ) (z₂ : ℂ) s₁ s₂).det =
      ∏ k ∈ Finset.range M, ∏ j ∈ Finset.range N, (onsagerIntegrandTanh z₁ z₂
        (kasteleynSectorAngle M s₁ k) (kasteleynSectorAngle N s₂ j) : ℂ) := by
  set U := (kasteleynDFT N s₂ ⊗ₖ kasteleynDFT M s₁) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)
  set Uinv := (((N : ℂ)⁻¹ • (kasteleynDFT N s₂)ᴴ) ⊗ₖ ((M : ℂ)⁻¹ • (kasteleynDFT M s₁)ᴴ)) ⊗ₖ
    (1 : Matrix (Fin 4) (Fin 4) ℂ)
  have hUinvU : Uinv * U = 1 := by
    simp only [Uinv, U, kronecker_mul, kasteleynDFT_inv_mul_self hN hs₂,
      kasteleynDFT_inv_mul_self hM hs₁, Matrix.one_mul, kronecker_one_one]
  have hconj : Uinv * kasteleynIsingMat M N (z₁ : ℂ) (z₂ : ℂ) s₁ s₂ * U =
      Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
        (Matrix.blockDiagonal fun p : Fin N × Fin M ↦ kasteleynIsingBlock (z₁ : ℂ) (z₂ : ℂ)
          (kasteleynSectorAngle M s₁ p.2.val) (kasteleynSectorAngle N s₂ p.1.val)) := by
    rw [kasteleynIsingMat_def, kasteleynIsingInter,
      show (1 : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) =
        (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ 1 from kronecker_one_one.symm]
    simp only [Matrix.mul_add, Matrix.add_mul, Uinv, U, kronecker_mul, Matrix.mul_one,
      Matrix.one_mul, kasteleynDFT_inv_mul_self hN hs₂, kasteleynDFT_inv_mul_self hM hs₁,
      kasteleynDFT_diag_shift hM hs₁, kasteleynDFT_diag_shift_transpose hM hs₁,
      kasteleynDFT_diag_shift hN hs₂, kasteleynDFT_diag_shift_transpose hN hs₂]
    ext ⟨⟨j₁, k₁⟩, a⟩ ⟨⟨j₂, k₂⟩, b⟩
    simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.one_apply, Matrix.diagonal_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    by_cases hp : (j₁, k₁) = (j₂, k₂)
    · rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
      simp only [↓reduceIte, one_mul, mul_one]
      fin_cases a <;> fin_cases b <;>
        simp [fisherCluster4, kasteleynHorizFwd, kasteleynHorizBwd, kasteleynVertFwd,
          kasteleynVertBwd, kasteleynIsingBlock_def, kasteleynSectorEig_def,
          ← Complex.exp_neg] <;> ring
    · rw [ite_eq_right hp]
      by_cases hj : j₁ = j₂
      · subst hj; simp [show k₁ ≠ k₂ from fun h ↦ hp (Prod.ext rfl h)]
      · simp [hj]
  rw [← det_conj_of_mul_eq_one hUinvU, hconj, Matrix.det_reindex_self, Matrix.det_blockDiagonal,
    Fintype.prod_prod_type, Finset.prod_comm]
  simp_rw [det_kasteleynIsingBlock]
  rw [Fin.prod_univ_eq_prod_range (fun k ↦ ∏ j : Fin N, (onsagerIntegrandTanh z₁ z₂
    (kasteleynSectorAngle M s₁ k) (kasteleynSectorAngle N s₂ j.val) : ℂ)) M]
  exact Finset.prod_congr rfl fun k _ ↦ Fin.prod_univ_eq_prod_range (fun j ↦
    (onsagerIntegrandTanh z₁ z₂ (kasteleynSectorAngle M s₁ k) (kasteleynSectorAngle N s₂ j) : ℂ)) N

/-- **Exact thermodynamic Onsager free-energy limit** for any sector $s_1, s_2 \in \{1, -1\}$. -/
theorem tendsto_kasteleynOnsagerFreeEnergy_sector {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1)
    {s₁ s₂ : ℂ} (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    Tendsto (fun p : ℕ × ℕ ↦ Real.log (2 * Real.cosh K₁ * Real.cosh K₂) +
      (1 / (2 * ((p.1 * p.2 : ℕ) : ℝ))) * Real.log ((kasteleynIsingMat p.1 p.2
        (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) s₁ s₂).det.re))
      (atTop ×ˢ atTop) (𝓝 (onsagerFreeEnergy K₁ K₂)) := by
  have hposT (w₁ w₂ : ℝ) : 0 < onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂ :=
    pos_of_mul_pos_right (onsagerIntegrandHyp_eq_tanh K₁ K₂ w₁ w₂ ▸
      onsagerIntegrandHyp_pos_of_ne_critical hcrit w₁ w₂) (sq_nonneg _)
  let θ₁ : ℝ := if s₁ = 1 then 0 else 1 / 2; let θ₂ : ℝ := if s₂ = 1 then 0 else 1 / 2
  have hθ : ∀ s : ℂ, (if s = 1 then (0 : ℝ) else 1 / 2) ∈ Set.Icc (0 : ℝ) 1 := fun s ↦ by
    split_ifs <;> constructor <;> norm_num
  have hcontT : Continuous fun q : ℝ × ℝ ↦
      onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) q.2 q.1 := by
    simp_rw [onsagerIntegrandTanh_def]; fun_prop
  have hg : ContinuousOn (fun q : ℝ × ℝ ↦
      Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) q.2 q.1))
      (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (Continuous.log hcontT fun q ↦ (hposT q.2 q.1).ne').continuousOn
  have hscaled := (((ProbabilityTheory.tendsto_riemannSum_rect_of_shift (a := (0 : ℝ))
    (b := 2 * Real.pi) (c := (0 : ℝ)) (d := 2 * Real.pi) (θ₁ := θ₂) (θ₂ := θ₁) (by positivity)
    (by positivity) (hθ s₂) (hθ s₁) hg).comp (tendsto_snd.prodMk tendsto_fst)).const_mul
    (1 / (8 * Real.pi ^ 2))).const_add (Real.log (2 * Real.cosh K₁ * Real.cosh K₂))
  rw [← onsagerFreeEnergy_eq_tanh hcrit] at hscaled; refine hscaled.congr' ?_
  filter_upwards [(eventually_ge_atTop 1).prod_mk (eventually_ge_atTop 1)] with p ⟨hM, hN⟩
  dsimp only [Function.comp_apply]; congr 1; rw [det_kasteleynIsingMat hM hN hs₁ hs₂]
  simp_rw [← Complex.ofReal_prod, Complex.ofReal_re]
  rw [Real.log_prod fun k _ ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hposT _ _).ne',
    Finset.sum_congr rfl fun k _ ↦ Real.log_prod fun j _ ↦ (hposT _ _).ne', ← mul_assoc,
    show (1 / (8 * Real.pi ^ 2)) * (((2 * Real.pi - 0) / p.2) * ((2 * Real.pi - 0) / p.1)) =
      1 / (2 * ((p.1 * p.2 : ℕ) : ℝ)) by
      push_cast; field_simp [Nat.cast_ne_zero.mpr (by omega : p.1 ≠ 0),
        Nat.cast_ne_zero.mpr (by omega : p.2 ≠ 0), Real.pi_ne_zero]; ring]
  refine congr_arg _ (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
  congr 2 <;> (dsimp only [θ₁, θ₂]; rw [kasteleynSectorAngle_def]; split_ifs <;> ring)
/-- **Thermodynamic convergence to Onsager's 2D Ising free energy** (hyperbolic form, eq. 2086). -/
theorem tendsto_kasteleynOnsagerFreeEnergy {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    Tendsto (fun p : ℕ × ℕ ↦ Real.log (2 * Real.cosh K₁ * Real.cosh K₂) +
      (1 / (2 * ((p.1 * p.2 : ℕ) : ℝ))) * Real.log ((kasteleynIsingMat p.1 p.2
        (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) (-1) (-1)).det.re))
      (atTop ×ˢ atTop) (𝓝 (onsagerFreeEnergy K₁ K₂)) :=
  tendsto_kasteleynOnsagerFreeEnergy_sector hcrit (Or.inr rfl) (Or.inr rfl)
/-- **Thermodynamic convergence to the $\tanh$ form of Onsager's free energy** (eq. 2077). -/
theorem tendsto_kasteleynOnsagerFreeEnergy_tanh {K₁ K₂ : ℝ}
    (hcrit : |Real.sinh (2 * K₁)| * |Real.sinh (2 * K₂)| ≠ 1) :
    Tendsto (fun p : ℕ × ℕ ↦ Real.log (2 * Real.cosh K₁ * Real.cosh K₂) +
      (1 / (2 * ((p.1 * p.2 : ℕ) : ℝ))) * Real.log ((kasteleynIsingMat p.1 p.2
        (Real.tanh K₁ : ℂ) (Real.tanh K₂ : ℂ) (-1) (-1)).det.re))
      (atTop ×ˢ atTop) (𝓝 (Real.log (2 * Real.cosh K₁ * Real.cosh K₂) + (1 / (8 * Real.pi ^ 2)) *
        ∫ w₁ in (0 : ℝ)..(2 * Real.pi), ∫ w₂ in (0 : ℝ)..(2 * Real.pi),
          Real.log (onsagerIntegrandTanh (Real.tanh K₁) (Real.tanh K₂) w₁ w₂))) := by
  rw [← onsagerFreeEnergy_eq_tanh hcrit]; exact tendsto_kasteleynOnsagerFreeEnergy hcrit

end Papers.arxiv_2504_09661
