module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Finite-Dimensional General Spectral Action Matrices and Real Zeros

Formalization of the general finite-dimensional spectral-action theory (Section 5.1) and its
circle-Dirac specialization (`λ_j = j`, Section 5 up to Theorem 5.6 (i)) from Alain Connes
and Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action*
(`arXiv:2511.23257v1`, `Araki-final-oct25.tex`,
lines 1148–1286 and 1317–1362).

Section 5.1 is formalized first for a general antisymmetric simple spectrum `lam : IccInt N → ℝ`,
and the algebraic core of Section 5 is then obtained by specializing `lam j = (j : ℝ)` with zero
duplication. The analytic Shannon sampling proposition, indicator Fourier transform
(Theorem 5.6 (ii)), and concrete `N = 1` positive and sharpness witnesses live in `FiniteEven.lean`.

## Main declarations

- **Index set & finite-dimensional setup**: `IccInt`,
  `zeroIccInt`, `negIccInt`,
  `specActionMatrix`, `gradingMap`,
  `diagOp`, `betaVec`, `etaVec`,
  `rankOneMat`, `perturbedDirac`,
  `lagrangeKernelPoly`, `lagrangeKernelPolynomial`,
  `diracSpec`.
- **General `D` theory (Section 5.1)**: `basicsGeneral_grading_sq`,
  `basicsGeneral_comm_grading`,
  `basicsGeneral_diag_grading`,
  `basicsGeneral_commutator`,
  `basicsGeneral_grading_beta_eta`,
  `basicsGeneral`, `keyGeneral_mulVec_diag`,
  `keyGeneral_isSelfAdjoint`, `keyGeneral_inner_eq`,
  `keyGeneral`, `det_perturbedDirac_sub_smul`,
  `mainOdd_i`, `mainOdd_ii_zero`,
  `mainOdd_ii_nz`, `propFinmain`.
- **Circle `D` specialization (Section 5)**: `basics_i`,
  `basics_ii`, `key_i`, `key_ii`,
  `lemMain_det`, `lemMain_i`,
  `lemMain_ii`, `finmain_i`.

## Source correspondence

Corresponds to `Araki-final-oct25.tex`:
- Section 5.1 (lines 1317–1362): Eq. (13), Lemma 5.7, Lemma 5.8,
  Lemma 5.9, Proposition 5.10.
- Section 5 (lines 1148–1286): Eq. (11), Lemma 5.1, Lemma 5.2,
  Lemma 5.3, Eq. (18), Theorem 5.6(i).

## Formalization notes

Two minor omissions in `Araki-final-oct25.tex` are made explicit:
1. Lemma 5.7 (line 1325) states `Q γ = γ Q` under `λ (-i) = -λ i` and
   `b (-i) = -b i`, omitting the evenness hypothesis `a (-i) = a i` from Section 5 (line 1156);
   without it `Q γ = γ Q` fails on `(i, -i)` entries (witnessed in `FiniteEven.lean`).
2. Theorem 5.6 (line 1273) and Proposition 5.10 (line 1356) omit `ξ ≠ 0`,
   without which `P ≡ 0` vanishes identically on `ℂ` (witnessed in `FiniteEven.lean`).
-/

public section

open Finset Function Matrix

namespace Papers.arxiv_2511_23257

/-! ### 1. Symmetric integer index set `IccInt N` -/

/-- The finite symmetric integer index set `{-N, ..., N}`. -/
abbrev IccInt (N : ℕ) : Type := {k : ℤ // k ∈ Finset.Icc (-(N : ℤ)) N}

/-- Zero index in `IccInt N`. -/
@[expose]
def zeroIccInt (N : ℕ) : IccInt N := ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩

theorem zeroIccInt_def (N : ℕ) :
    zeroIccInt N = ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩ := rfl

@[simp, grind =]
theorem zeroIccInt_val (N : ℕ) : ((zeroIccInt N : IccInt N) : ℤ) = 0 := rfl

/-- Sign-reversal involution `k ↦ -k` on `IccInt N`. -/
@[expose]
def negIccInt {N : ℕ} (k : IccInt N) : IccInt N :=
  ⟨-(k : ℤ), Finset.mem_Icc.mpr
    ⟨by linarith [(Finset.mem_Icc.mp k.2).2], by linarith [(Finset.mem_Icc.mp k.2).1]⟩⟩

theorem negIccInt_def {N : ℕ} (k : IccInt N) : (negIccInt k : ℤ) = -(k : ℤ) := rfl

@[simp, grind =]
theorem negIccInt_val {N : ℕ} (k : IccInt N) : ((negIccInt k : IccInt N) : ℤ) = -(k : ℤ) := rfl

@[simp, grind =]
theorem negIccInt_negIccInt {N : ℕ} (k : IccInt N) : negIccInt (negIccInt k) = k := by ext; simp

theorem negIccInt_injective (N : ℕ) : Function.Injective (negIccInt (N := N)) := fun _ _ h ↦ by
  simpa using congrArg negIccInt h

@[simp, grind =]
theorem negIccInt_zeroIccInt (N : ℕ) : negIccInt (zeroIccInt N) = zeroIccInt N := by ext; simp

theorem eq_negIccInt_iff {N : ℕ} (i j : IccInt N) : i = negIccInt j ↔ j = negIccInt i :=
  ⟨by rintro rfl; simp, by rintro rfl; simp⟩

theorem negIccInt_eq_self_iff {N : ℕ} (k : IccInt N) : negIccInt k = k ↔ k = zeroIccInt N := by
  refine ⟨fun h ↦ Subtype.ext ?_, fun h ↦ by rw [h]; simp⟩
  have := congrArg Subtype.val h
  simp only [negIccInt_val] at this; rw [zeroIccInt_val]; omega

/-! ### 2. General finite-dimensional setup (Section 5.1) -/

/-- Spectral-action divided-difference matrix `Q` attached to spectrum `lam` and parameters
`a, b`. -/
@[expose]
noncomputable def specActionMatrix {N : ℕ} (lam a b : IccInt N → ℝ) :
    Matrix (IccInt N) (IccInt N) ℝ :=
  Matrix.of fun i j ↦ if i = j then a i else (b i - b j) / (lam i - lam j)

theorem specActionMatrix_def {N : ℕ} (lam a b : IccInt N → ℝ) :
    specActionMatrix lam a b =
      Matrix.of fun i j ↦ if i = j then a i else (b i - b j) / (lam i - lam j) := rfl

@[simp, grind =]
theorem specActionMatrix_apply {N : ℕ} (lam a b : IccInt N → ℝ) (i j : IccInt N) :
    specActionMatrix lam a b i j = if i = j then a i else (b i - b j) / (lam i - lam j) := rfl

/-- `specActionMatrix lam a b` is always symmetric. -/
theorem specActionMatrix_transpose {N : ℕ} (lam a b : IccInt N → ℝ) :
    (specActionMatrix lam a b)ᵀ = specActionMatrix lam a b := by
  ext i j; rw [Matrix.transpose_apply, specActionMatrix_apply, specActionMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · simp only [hij, Ne.symm hij, ↓reduceIte]
    rw [← neg_sub (b i) (b j), ← neg_sub (lam i) (lam j), neg_div_neg_eq]

theorem isHermitian_specActionMatrix {N : ℕ} (lam a b : IccInt N → ℝ) :
    (specActionMatrix lam a b).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (specActionMatrix_transpose lam a b)

/-- The `ℤ/2ℤ`-grading operator `γ` sending basis vector `e_j` to `e_{-j}`. -/
@[expose]
def gradingMap (N : ℕ) : Matrix (IccInt N) (IccInt N) ℝ :=
  Matrix.of fun i j ↦ if i = negIccInt j then 1 else 0

theorem gradingMap_def (N : ℕ) :
    gradingMap N = Matrix.of fun i j ↦ if i = negIccInt j then 1 else 0 := rfl

@[simp, grind =]
theorem gradingMap_apply (N : ℕ) (i j : IccInt N) :
    gradingMap N i j = if i = negIccInt j then 1 else 0 := rfl

theorem gradingMap_transpose (N : ℕ) : (gradingMap N)ᵀ = gradingMap N := by
  ext i j; rw [Matrix.transpose_apply, gradingMap_apply, gradingMap_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exact absurd ((eq_negIccInt_iff j i).mp h1) h2
  · exact absurd ((eq_negIccInt_iff i j).mp h3) h1
  · rfl

@[simp, grind =]
theorem gradingMap_mulVec_apply {N : ℕ} (v : IccInt N → ℝ) (i : IccInt N) :
    (gradingMap N *ᵥ v) i = v (negIccInt i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (negIccInt i)]
  · simp only [gradingMap_apply, negIccInt_negIccInt, ↓reduceIte, one_mul]
  · intro j _ hj; simp only [gradingMap_apply,
      show i ≠ negIccInt j from fun h ↦ hj ((eq_negIccInt_iff i j).mp h), ↓reduceIte, zero_mul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The diagonal operator `D` with eigenvalues `lam j`. -/
@[expose]
def diagOp {N : ℕ} (lam : IccInt N → ℝ) : Matrix (IccInt N) (IccInt N) ℝ := Matrix.diagonal lam

theorem diagOp_def {N : ℕ} (lam : IccInt N → ℝ) : diagOp lam = Matrix.diagonal lam := rfl

@[simp, grind =]
theorem diagOp_apply {N : ℕ} (lam : IccInt N → ℝ) (i j : IccInt N) :
    diagOp lam i j = if i = j then lam i else 0 := by simp [diagOp, Matrix.diagonal_apply]

theorem diagOp_transpose {N : ℕ} (lam : IccInt N → ℝ) : (diagOp lam)ᵀ = diagOp lam := by
  simp [diagOp]

/-- The vector `β = ∑ b_j e_j`. -/
@[expose]
def betaVec {N : ℕ} (b : IccInt N → ℝ) : IccInt N → ℝ := b

theorem betaVec_def {N : ℕ} (b : IccInt N → ℝ) : betaVec b = b := rfl

@[simp, grind =]
theorem betaVec_apply {N : ℕ} (b : IccInt N → ℝ) (i : IccInt N) : betaVec b i = b i := rfl

/-- The all-ones vector `η = ∑ e_j`. -/
@[expose]
def etaVec (N : ℕ) : IccInt N → ℝ := fun _ ↦ 1

theorem etaVec_def (N : ℕ) : etaVec N = fun _ ↦ 1 := rfl

@[simp, grind =]
theorem etaVec_apply (N : ℕ) (i : IccInt N) : etaVec N i = 1 := rfl

/-- The rank-one operator `|u⟩⟨v| = Matrix.vecMulVec u v`. -/
@[expose]
def rankOneMat {α R : Type*} [Mul R] (u v : α → R) : Matrix α α R := Matrix.vecMulVec u v

theorem rankOneMat_def {α R : Type*} [Mul R] (u v : α → R) :
    rankOneMat u v = Matrix.vecMulVec u v := rfl

@[simp, grind =]
theorem rankOneMat_apply {α R : Type*} [Mul R] (u v : α → R) (i j : α) :
    rankOneMat u v i j = u i * v j := rfl

/-- The rank-one perturbed operator `D' := D - |D ξ⟩⟨η|`. -/
@[expose]
def perturbedDirac {N : ℕ} (lam ξ : IccInt N → ℝ) : Matrix (IccInt N) (IccInt N) ℝ :=
  diagOp lam - rankOneMat (diagOp lam *ᵥ ξ) (etaVec N)

theorem perturbedDirac_def {N : ℕ} (lam ξ : IccInt N → ℝ) :
    perturbedDirac lam ξ = diagOp lam - rankOneMat (diagOp lam *ᵥ ξ) (etaVec N) := rfl

@[simp, grind =]
theorem perturbedDirac_apply {N : ℕ} (lam ξ : IccInt N → ℝ) (i j : IccInt N) :
    perturbedDirac lam ξ i j = (if i = j then lam i else 0) - lam i * ξ i := by
  simp [perturbedDirac, diagOp, rankOneMat, Matrix.vecMulVec_apply, Matrix.mulVec_diagonal,
    Matrix.diagonal_apply]

/-! #### Lemma 5.7 -/

/-- `γ ^ 2 = 1` for the grading involution `γ = gradingMap N`. -/
theorem basicsGeneral_grading_sq (N : ℕ) : gradingMap N ^ 2 = 1 := by
  rw [sq]; ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (negIccInt i)]
  · by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show negIccInt i ≠ negIccInt j from fun h ↦ hij ((negIccInt_injective N) h)]
  · intro k _ hk; simp [show i ≠ negIccInt k from fun h ↦ hk ((eq_negIccInt_iff i k).mp h)]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- If `lam` and `b` are odd and `a` is even under `negIccInt`, then `Q` commutes with `γ`. -/
theorem basicsGeneral_comm_grading {N : ℕ} {lam a b : IccInt N → ℝ}
    (hlam : ∀ i, lam (negIccInt i) = -lam i) (ha : ∀ i, a (negIccInt i) = a i)
    (hb : ∀ i, b (negIccInt i) = -b i) :
    specActionMatrix lam a b * gradingMap N = gradingMap N * specActionMatrix lam a b := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
  have hL : ∑ k, specActionMatrix lam a b i k * gradingMap N k j =
      specActionMatrix lam a b i (negIccInt j) := by
    rw [Finset.sum_eq_single (negIccInt j)] <;> simp_all
  have hR : ∑ k, gradingMap N i k * specActionMatrix lam a b k j =
      specActionMatrix lam a b (negIccInt i) j := by
    rw [Finset.sum_eq_single (negIccInt i)]
    · simp
    · intro k _ hk; simp [show i ≠ negIccInt k from fun h ↦ hk ((eq_negIccInt_iff i k).mp h)]
    · exact fun h ↦ absurd (Finset.mem_univ _) h
  rw [hL, hR, specActionMatrix_apply, specActionMatrix_apply]
  split_ifs with h1 h2 h3
  · rw [ha i]
  · exact absurd ((eq_negIccInt_iff i j).mp h1).symm h2
  · exact absurd ((eq_negIccInt_iff i j).mpr h3.symm) h1
  · rw [hb, hlam, hb, hlam, show -b i - b j = -(b i - -b j) by ring,
      show -lam i - lam j = -(lam i - -lam j) by ring, neg_div_neg_eq]

/-- If `lam` is antisymmetric, then `D * γ = -(γ * D)`. -/
theorem basicsGeneral_diag_grading {N : ℕ} {lam : IccInt N → ℝ}
    (hlam : ∀ i, lam (negIccInt i) = -lam i) :
    diagOp lam * gradingMap N = -(gradingMap N * diagOp lam) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.neg_apply]
  have hL : ∑ k, diagOp lam i k * gradingMap N k j = if i = negIccInt j then lam i else 0 := by
    rw [Finset.sum_eq_single i] <;> simp_all [Ne.symm]
  have hR : ∑ k, gradingMap N i k * diagOp lam k j = if i = negIccInt j then lam j else 0 := by
    rw [Finset.sum_eq_single j] <;> simp_all
  rw [hL, hR]; split_ifs with hij
  · rw [hij, hlam j]
  · simp

/-- Commutator identity `D Q - Q D = |β⟩⟨η| - |η⟩⟨β|` for injective `lam`. -/
theorem basicsGeneral_commutator {N : ℕ} {lam a b : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) :
    diagOp lam * specActionMatrix lam a b - specActionMatrix lam a b * diagOp lam =
      rankOneMat (betaVec b) (etaVec N) - rankOneMat (etaVec N) (betaVec b) := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, rankOneMat_apply, betaVec_apply, etaVec_apply,
    mul_one, one_mul]
  have hL : ∑ k, diagOp lam i k * specActionMatrix lam a b k j =
      lam i * specActionMatrix lam a b i j := by
    rw [Finset.sum_eq_single i] <;> simp_all [Ne.symm]
  have hR : ∑ k, specActionMatrix lam a b i k * diagOp lam k j =
      specActionMatrix lam a b i j * lam j := by
    rw [Finset.sum_eq_single j] <;> simp_all
  rw [hL, hR, specActionMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp; ring
  · have hne : lam i - lam j ≠ 0 := sub_ne_zero.mpr (hlam_inj.ne hij)
    simp only [hij, ↓reduceIte]
    calc lam i * ((b i - b j) / (lam i - lam j)) - (b i - b j) / (lam i - lam j) * lam j
        = (lam i - lam j) * ((b i - b j) / (lam i - lam j)) := by ring
      _ = b i - b j := mul_div_cancel₀ _ hne

/-- `β` is odd and `η` is even under `γ = gradingMap N`. -/
theorem basicsGeneral_grading_beta_eta {N : ℕ} {b : IccInt N → ℝ}
    (hb : ∀ i, b (negIccInt i) = -b i) :
    gradingMap N *ᵥ betaVec b = -betaVec b ∧ gradingMap N *ᵥ etaVec N = etaVec N := by
  constructor <;> ext i <;> simp [hb i]

/-- Combined Lemma 5.7 (Section 5.1). -/
theorem basicsGeneral {N : ℕ} {lam a b : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_neg : ∀ i, lam (negIccInt i) = -lam i)
    (ha : ∀ i, a (negIccInt i) = a i) (hb : ∀ i, b (negIccInt i) = -b i) :
    (gradingMap N ^ 2 = 1 ∧
      specActionMatrix lam a b * gradingMap N = gradingMap N * specActionMatrix lam a b) ∧
    (diagOp lam * gradingMap N = -(gradingMap N * diagOp lam) ∧
      diagOp lam * specActionMatrix lam a b - specActionMatrix lam a b * diagOp lam =
        rankOneMat (betaVec b) (etaVec N) - rankOneMat (etaVec N) (betaVec b)) :=
  ⟨⟨basicsGeneral_grading_sq N, basicsGeneral_comm_grading hlam_neg ha hb⟩,
    ⟨basicsGeneral_diag_grading hlam_neg, basicsGeneral_commutator hlam_inj⟩⟩

/-! #### Lemma 5.8 -/

private lemma dotProduct_betaVec_even_eq_zero {N : ℕ} {b ξ : IccInt N → ℝ}
    (hb : ∀ i, b (negIccInt i) = -b i) (hξ_even : gradingMap N *ᵥ ξ = ξ) :
    dotProduct (betaVec b) ξ = 0 := by
  have hsym :
      dotProduct (betaVec b) ξ = dotProduct (gradingMap N *ᵥ betaVec b) (gradingMap N *ᵥ ξ) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, gradingMap_transpose,
      Matrix.mulVec_mulVec, ← sq, basicsGeneral_grading_sq, Matrix.one_mulVec]
  rw [(basicsGeneral_grading_beta_eta hb).1, hξ_even, neg_dotProduct] at hsym; linarith

/-- Lemma 5.8 (i): `Q (D ξ) = -β`. -/
theorem keyGeneral_mulVec_diag {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hb : ∀ i, b (negIccInt i) = -b i)
    (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1) :
    specActionMatrix lam a b *ᵥ (diagOp lam *ᵥ ξ) = -betaVec b := by
  have hcomm := congrArg (fun M ↦ M *ᵥ ξ) (basicsGeneral_commutator (a := a) (b := b) hlam_inj)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hξ_ker, Matrix.mulVec_zero, zero_sub,
    rankOneMat, Matrix.vecMulVec_mulVec, op_smul_eq_smul] at hcomm
  rw [dotProduct_betaVec_even_eq_zero hb hξ_even, show dotProduct (etaVec N) ξ = 1 by
    rw [dotProduct_comm, hξη], one_smul, zero_smul, sub_zero] at hcomm
  exact neg_eq_iff_eq_neg.mp hcomm

/-- Lemma 5.8 (ii), matrix form: `Q * D' = (D')ᵀ * Q`. -/
theorem keyGeneral_isSelfAdjoint {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hb : ∀ i, b (negIccInt i) = -b i)
    (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1) :
    specActionMatrix lam a b * perturbedDirac lam ξ =
      (perturbedDirac lam ξ)ᵀ * specActionMatrix lam a b := by
  set Q := specActionMatrix lam a b
  set D := diagOp lam
  have hQξ := keyGeneral_mulVec_diag hlam_inj hb hξ_ker hξ_even hξη
  have hcomm := basicsGeneral_commutator (a := a) (b := b) hlam_inj
  have hL : Q * perturbedDirac lam ξ = Q * D + rankOneMat (betaVec b) (etaVec N) := by
    change Q * (D - Matrix.vecMulVec (D *ᵥ ξ) (etaVec N)) = _
    rw [Matrix.mul_sub, Matrix.mul_vecMulVec, hQξ, Matrix.neg_vecMulVec, sub_neg_eq_add]; rfl
  have hR : (perturbedDirac lam ξ)ᵀ * Q = D * Q + rankOneMat (etaVec N) (betaVec b) := by
    change (D - Matrix.vecMulVec (D *ᵥ ξ) (etaVec N))ᵀ * Q = _
    rw [Matrix.transpose_sub, diagOp_transpose, Matrix.transpose_vecMulVec, Matrix.sub_mul,
      Matrix.vecMulVec_mul, ← Matrix.mulVec_transpose, specActionMatrix_transpose, hQξ,
      Matrix.vecMulVec_neg, sub_neg_eq_add]; rfl
  rw [hL, hR]
  have hadd : D * Q - Q * D + (Q * D + rankOneMat (etaVec N) (betaVec b)) =
      rankOneMat (betaVec b) (etaVec N) - rankOneMat (etaVec N) (betaVec b) +
        (Q * D + rankOneMat (etaVec N) (betaVec b)) := by rw [hcomm]
  abel_nf at hadd ⊢; exact hadd.symm

/-- Lemma 5.8 (ii), inner-product form: `⟨Q (D' f), g⟩ = ⟨Q f, D' g⟩`. -/
theorem keyGeneral_inner_eq {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hb : ∀ i, b (negIccInt i) = -b i)
    (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1) (f g : IccInt N → ℝ) :
    dotProduct (specActionMatrix lam a b *ᵥ (perturbedDirac lam ξ *ᵥ f)) g =
      dotProduct (specActionMatrix lam a b *ᵥ f) (perturbedDirac lam ξ *ᵥ g) := by
  have hsa := keyGeneral_isSelfAdjoint hlam_inj hb hξ_ker hξ_even hξη
  calc dotProduct (specActionMatrix lam a b *ᵥ (perturbedDirac lam ξ *ᵥ f)) g
      = dotProduct (((perturbedDirac lam ξ)ᵀ * specActionMatrix lam a b) *ᵥ f) g := by
        rw [Matrix.mulVec_mulVec, hsa]
    _ = dotProduct (specActionMatrix lam a b *ᵥ f) (perturbedDirac lam ξ *ᵥ g) := by
        rw [← Matrix.mulVec_mulVec, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec]

/-- Combined Lemma 5.8 (Section 5.1). -/
theorem keyGeneral {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hb : ∀ i, b (negIccInt i) = -b i)
    (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1) :
    specActionMatrix lam a b *ᵥ (diagOp lam *ᵥ ξ) = -betaVec b ∧
      specActionMatrix lam a b * perturbedDirac lam ξ =
        (perturbedDirac lam ξ)ᵀ * specActionMatrix lam a b :=
  ⟨keyGeneral_mulVec_diag hlam_inj hb hξ_ker hξ_even hξη,
    keyGeneral_isSelfAdjoint hlam_inj hb hξ_ker hξ_even hξη⟩

/-! #### Lemma 5.9 -/

/-- The Lagrange-kernel polynomial `P(s) = ∑ k, ξ_k ∏_{j ≠ k} (lam j - s)` over `ℂ`. -/
@[expose]
def lagrangeKernelPoly {N : ℕ} (lam ξ : IccInt N → ℝ) (s : ℂ) : ℂ :=
  ∑ k : IccInt N, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s)

theorem lagrangeKernelPoly_def {N : ℕ} (lam ξ : IccInt N → ℝ) (s : ℂ) :
    lagrangeKernelPoly lam ξ s =
      ∑ k : IccInt N, (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s) := rfl

/-- Bundled `Polynomial ℂ` corresponding to `lagrangeKernelPoly`. -/
@[expose]
noncomputable def lagrangeKernelPolynomial {N : ℕ} (lam ξ : IccInt N → ℝ) : Polynomial ℂ :=
  ∑ k : IccInt N,
    Polynomial.C (ξ k : ℂ) * ∏ j ∈ Finset.univ.erase k, (Polynomial.C (lam j : ℂ) - Polynomial.X)

theorem lagrangeKernelPolynomial_def {N : ℕ} (lam ξ : IccInt N → ℝ) :
    lagrangeKernelPolynomial lam ξ =
      ∑ k : IccInt N,
        Polynomial.C (ξ k : ℂ) *
          ∏ j ∈ Finset.univ.erase k, (Polynomial.C (lam j : ℂ) - Polynomial.X) := rfl

@[simp]
theorem eval_lagrangeKernelPolynomial {N : ℕ} (lam ξ : IccInt N → ℝ) (s : ℂ) :
    (lagrangeKernelPolynomial lam ξ).eval s = lagrangeKernelPoly lam ξ s := by
  change (Polynomial.evalRingHom s) (lagrangeKernelPolynomial lam ξ) = _
  simp only [lagrangeKernelPolynomial, lagrangeKernelPoly, map_sum, map_prod, map_mul, map_sub,
    Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]

private lemma det_diagonal_add_vecMulVec {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (d u v : ι → R) :
    (Matrix.diagonal d + Matrix.vecMulVec u v).det =
      (∏ i : ι, d i) + ∑ i : ι, u i * v i * ∏ j ∈ Finset.univ.erase i, d j := by
  let D : (ι → R) [⋀^ι]→ₗ[R] R := Matrix.detRowAlternating
  have hexp : (Matrix.diagonal d + Matrix.vecMulVec u v).det =
      ∑ s : Finset ι, D (s.piecewise (fun i ↦ u i • v) (Matrix.diagonal d)) := by
    change D (Matrix.diagonal d + Matrix.vecMulVec u v) = _
    rw [show (Matrix.diagonal d + Matrix.vecMulVec u v) = fun i ↦ u i • v + Matrix.diagonal d i by
      ext i j; simp [Matrix.vecMulVec_apply, add_comm]]
    exact D.map_add_univ _ _
  rw [hexp]
  have hterm (s : Finset ι) :
      D (s.piecewise (fun i ↦ u i • v) (Matrix.diagonal d)) =
        (if s = ∅ then ∏ i : ι, d i else 0) +
          ∑ i : ι, if s = {i} then u i * v i * ∏ j ∈ Finset.univ.erase i, d j else 0 := by
    obtain rfl | hs := s.eq_empty_or_nonempty
    · simp only [↓reduceIte, Finset.empty_ne_singleton, Finset.sum_const_zero, add_zero]
      exact Matrix.det_diagonal
    obtain ⟨k, rfl⟩ | ⟨i, hi, j, hj, hij⟩ := hs.exists_eq_singleton_or_nontrivial
    · simp only [Finset.singleton_ne_empty, ↓reduceIte, zero_add,
        show ∀ i, (({k} : Finset ι) = {i} ↔ i = k) from fun i ↦ by simp [Finset.singleton_inj,
          eq_comm], Finset.sum_ite_eq', Finset.mem_univ]
      have hupd : ({k} : Finset ι).piecewise (fun i ↦ u i • v) (Matrix.diagonal d) =
          (Matrix.diagonal d).updateRow k (u k • v) := by
        ext a b; by_cases ha : a = k <;> simp [Finset.piecewise, ha, Matrix.updateRow_apply]
      change Matrix.det (({k} : Finset ι).piecewise (fun i ↦ u i • v) (Matrix.diagonal d)) = _
      rw [hupd, Matrix.det_updateRow_smul, ← Matrix.det_transpose, ← Matrix.updateCol_transpose,
        Matrix.diagonal_transpose, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec,
        Matrix.adjugate_diagonal, Matrix.mulVec_diagonal]; ring
    · have hnes (a : ι) : s ≠ {a} := fun heq ↦ hij <| by
        rw [heq] at hi hj
        exact (Finset.mem_singleton.mp hi).trans (Finset.mem_singleton.mp hj).symm
      simp only [hs.ne_empty, hnes, ↓reduceIte, Finset.sum_const_zero, add_zero]
      set M : Matrix ι ι R := s.piecewise (fun r ↦ u r • v) (Matrix.diagonal d)
      have hMi : M i = u i • v := Finset.piecewise_eq_of_mem s _ _ hi
      have hMj : M j = u j • v := Finset.piecewise_eq_of_mem s _ _ hj
      change M.det = 0
      rw [show M = M.updateRow i (u i • v) by
        ext a b; by_cases ha : a = i <;> simp [ha, Matrix.updateRow_apply, hMi],
        Matrix.det_updateRow_smul]
      set M₁ := M.updateRow i v
      have hM₁j : M₁ j = u j • v := by ext b; simp [M₁, Matrix.updateRow_apply, hij.symm, hMj]
      rw [show M₁ = M₁.updateRow j (u j • v) by
        ext a b; by_cases ha : a = j <;> simp [ha, Matrix.updateRow_apply, hM₁j],
        Matrix.det_updateRow_smul,
        Matrix.det_zero_of_row_eq hij (by ext b; simp [M₁, Matrix.updateRow_apply, hij])]
      simp
  rw [Finset.sum_congr rfl fun s _ ↦ hterm s, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- Exact determinant identity Eq. (18) for all `s : ℂ` when `⟨ξ, η⟩ = 1`. -/
theorem det_perturbedDirac_sub_smul {N : ℕ} (lam ξ : IccInt N → ℝ)
    (hξη : dotProduct ξ (etaVec N) = 1) (s : ℂ) :
    ((perturbedDirac lam ξ).map Complex.ofReal - s • 1).det =
      (-s) * lagrangeKernelPoly lam ξ s := by
  have hmat : (perturbedDirac lam ξ).map Complex.ofReal - s • (1 : Matrix _ _ ℂ) =
      Matrix.diagonal (fun j ↦ (lam j : ℂ) - s) +
        Matrix.vecMulVec (fun k ↦ -((lam k : ℂ) * (ξ k : ℂ))) (fun _ ↦ (1 : ℂ)) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.map_apply, perturbedDirac_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.add_apply, Matrix.diagonal_apply,
      Matrix.vecMulVec_apply, mul_one]
    split_ifs with hij <;> [subst hij; skip] <;> push_cast <;> ring
  rw [hmat, det_diagonal_add_vecMulVec]
  have hsum_ξ : (∑ k : IccInt N, (ξ k : ℂ)) = 1 :=
    by exact_mod_cast (by simpa [dotProduct, etaVec] using hξη : (∑ k : IccInt N, ξ k) = 1)
  have hprod : (∏ j : IccInt N, ((lam j : ℂ) - s)) =
      ∑ k : IccInt N, (ξ k : ℂ) * ((lam k : ℂ) - s) *
        ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s) := by
    calc (∏ j : IccInt N, ((lam j : ℂ) - s))
        = (∑ k : IccInt N, (ξ k : ℂ)) * ∏ j : IccInt N, ((lam j : ℂ) - s) := by
          rw [hsum_ξ, one_mul]
      _ = ∑ k : IccInt N, (ξ k : ℂ) * ((lam k : ℂ) - s) *
            ∏ j ∈ Finset.univ.erase k, ((lam j : ℂ) - s) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ (lam j : ℂ) - s) (Finset.mem_univ k),
            mul_assoc]
  rw [hprod, ← Finset.sum_add_distrib, lagrangeKernelPoly, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma lam_zero_eq_zero {N : ℕ} {lam : IccInt N → ℝ}
    (hlam_neg : ∀ i, lam (negIccInt i) = -lam i) : lam (zeroIccInt N) = 0 := by
  have h := hlam_neg (zeroIccInt N); rw [negIccInt_zeroIccInt] at h; linarith

/-- Lemma 5.9 (i): for `s ∉ range lam` (which implies `s ≠ 0`),
`det(D' - s I) = 0 ↔ ∑ j, ξ_j / (s - lam j) = 0`. -/
theorem mainOdd_i {N : ℕ} {lam ξ : IccInt N → ℝ}
    (hlam_neg : ∀ i, lam (negIccInt i) = -lam i) (hξη : dotProduct ξ (etaVec N) = 1)
    {s : ℂ} (hs : s ∉ Set.range (fun j : IccInt N ↦ (lam j : ℂ))) :
    ((perturbedDirac lam ξ).map Complex.ofReal - s • 1).det = 0 ↔
      ∑ j : IccInt N, (ξ j : ℂ) / (s - (lam j : ℂ)) = 0 := by
  have hs0 : s ≠ 0 := fun h0 ↦ hs ⟨zeroIccInt N, by simp [lam_zero_eq_zero hlam_neg, h0]⟩
  have hprod_ne : (∏ j : IccInt N, ((lam j : ℂ) - s)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ h ↦ hs ⟨j, sub_eq_zero.mp h⟩
  have hlag : lagrangeKernelPoly lam ξ s =
      -(∏ j : IccInt N, ((lam j : ℂ) - s)) * ∑ k : IccInt N, (ξ k : ℂ) / (s - (lam k : ℂ)) := by
    rw [lagrangeKernelPoly, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hfac := Finset.mul_prod_erase Finset.univ (fun j ↦ (lam j : ℂ) - s) (Finset.mem_univ k)
    have hsk : s - (lam k : ℂ) ≠ 0 := fun h ↦ hs ⟨k, (sub_eq_zero.mp h).symm⟩
    rw [← hfac]; field_simp; ring
  rw [det_perturbedDirac_sub_smul lam ξ hξη s, hlag, ← mul_assoc, mul_eq_zero,
    or_iff_right (mul_ne_zero (neg_ne_zero.mpr hs0) (neg_ne_zero.mpr hprod_ne))]

/-- Lemma 5.9 (ii), part 1: `det D' = 0`. -/
theorem mainOdd_ii_zero {N : ℕ} (lam ξ : IccInt N → ℝ)
    (hξη : dotProduct ξ (etaVec N) = 1) : (perturbedDirac lam ξ).det = 0 := by
  have hℂ := det_perturbedDirac_sub_smul lam ξ hξη 0
  simp only [zero_smul, sub_zero, neg_zero, zero_mul] at hℂ
  have heq : (perturbedDirac lam ξ).map Complex.ofReal =
      Complex.ofRealHom.mapMatrix (perturbedDirac lam ξ) := rfl
  rw [heq, ← Complex.ofRealHom.map_det] at hℂ
  exact Complex.ofReal_eq_zero.mp (by simpa using hℂ)

/-- Lemma 5.9 (ii), part 2: for `lam j ≠ 0`, `det (D' - lam j • 1) = 0 ↔ ξ j = 0`. -/
theorem mainOdd_ii_nz {N : ℕ} {lam ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hξη : dotProduct ξ (etaVec N) = 1)
    {j : IccInt N} (hlamj : lam j ≠ 0) :
    ((perturbedDirac lam ξ).map Complex.ofReal - (lam j : ℂ) • 1).det = 0 ↔ ξ j = 0 := by
  rw [det_perturbedDirac_sub_smul lam ξ hξη (lam j : ℂ)]
  have hlag : lagrangeKernelPoly lam ξ (lam j : ℂ) =
      (ξ j : ℂ) * ∏ i ∈ Finset.univ.erase j, ((lam i : ℂ) - (lam j : ℂ)) := by
    rw [lagrangeKernelPoly, Finset.sum_eq_single j]
    · intro k _ hkj
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩) (by simp),
        mul_zero]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  have hprod_ne : (∏ i ∈ Finset.univ.erase j, ((lam i : ℂ) - (lam j : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi ↦
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hlam_inj.ne (Finset.mem_erase.mp hi).1))
  rw [hlag, mul_eq_zero, or_iff_right (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hlamj)),
    mul_eq_zero, or_iff_left hprod_ne, Complex.ofReal_eq_zero]

/-! #### Proposition 5.10 -/

private lemma matrix_map_ofReal_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

private lemma matrix_map_ofReal_one {ι : Type*} [DecidableEq ι] :
    (1 : Matrix ι ι ℝ).map Complex.ofReal = (1 : Matrix ι ι ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma unitary_diag_mul_diag {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (hU : Uᵀ * U = 1)
    (f g : Fin m → ℝ) :
    (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ) =
      U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
  calc (U * Matrix.diagonal f * Uᵀ) * (U * Matrix.diagonal g * Uᵀ)
      = U * (Matrix.diagonal f * (Uᵀ * U) * Matrix.diagonal g) * Uᵀ := by simp only [mul_assoc]
    _ = U * Matrix.diagonal (fun i ↦ f i * g i) * Uᵀ := by
        rw [hU, mul_one, Matrix.diagonal_mul_diagonal]

private lemma propFinmain_kernel_eq_span {N : ℕ} {Q : Matrix (IccInt N) (IccInt N) ℝ}
    (hker_dim : Module.finrank ℝ (LinearMap.ker Q.mulVecLin) = 1)
    {v : IccInt N → ℝ} (hv_ne : v ≠ 0) (hv_ker : Q *ᵥ v = 0) :
    Submodule.span ℝ {v} = LinearMap.ker Q.mulVecLin :=
  Submodule.eq_of_le_of_finrank_eq
    ((Submodule.span_singleton_le_iff_mem v _).mpr (LinearMap.mem_ker.mpr hv_ker))
    (by rw [finrank_span_singleton hv_ne, hker_dim])

private lemma propFinmain_real_roots_of_posDef_symm {m : ℕ}
    (A G : Matrix (Fin m) (Fin m) ℝ) (hG : G.PosDef) (hGA : G * A = Aᵀ * G) (s : ℂ) :
    ∃ μ : Fin m → ℝ, (A.map Complex.ofReal - s • 1).det = ∏ r : Fin m, ((μ r : ℂ) - s) := by
  let U_G : Matrix (Fin m) (Fin m) ℝ := hG.isHermitian.eigenvectorUnitary
  let d : Fin m → ℝ := hG.isHermitian.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hG.eigenvalues_pos
  have hU_mul : U_G * U_Gᵀ = 1 := by
    simpa [U_G, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have hU_mul' : U_Gᵀ * U_G = 1 := by
    simpa [U_G, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hG_spec : G = U_G * Matrix.diagonal d * U_Gᵀ := by
    simpa [U_G, d, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hG.isHermitian.spectral_theorem
  let H := U_G * Matrix.diagonal (fun i ↦ Real.sqrt (d i)) * U_Gᵀ
  let H_inv := U_G * Matrix.diagonal (fun i ↦ (Real.sqrt (d i))⁻¹) * U_Gᵀ
  have hHH : H * H = G := by
    rw [unitary_diag_mul_diag U_G hU_mul', hG_spec]; congr 2; ext i j
    by_cases hij : i = j <;> simp [hij, Real.mul_self_sqrt (hd_pos _).le]
  have hHHinv : H * H_inv = 1 := by
    rw [unitary_diag_mul_diag U_G hU_mul', show Matrix.diagonal (fun i ↦
      Real.sqrt (d i) * (Real.sqrt (d i))⁻¹) = 1 by
        rw [← Matrix.diagonal_one]; congr 1; ext i
        exact mul_inv_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne', mul_one, hU_mul]
  have hHinvH : H_inv * H = 1 := by
    rw [unitary_diag_mul_diag U_G hU_mul', show Matrix.diagonal (fun i ↦
      (Real.sqrt (d i))⁻¹ * Real.sqrt (d i)) = 1 by
        rw [← Matrix.diagonal_one]; congr 1; ext i
        exact inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos i)).ne', mul_one, hU_mul]
  let S := H * A * H_inv
  have hS_herm : S.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    have hH_symm : Hᵀ = H := by simp [H, Matrix.transpose_mul, mul_assoc]
    have hHinv_symm : H_invᵀ = H_inv := by simp [H_inv, Matrix.transpose_mul, mul_assoc]
    calc Sᵀ = H_inv * Aᵀ * H := by
          simp only [S, Matrix.transpose_mul, hHinv_symm, hH_symm, mul_assoc]
      _ = H_inv * (Aᵀ * G) * H_inv := by
          rw [show H = G * H_inv by rw [← hHH, mul_assoc, hHHinv, mul_one]]; simp only [mul_assoc]
      _ = (H_inv * G) * A * H_inv := by rw [← hGA]; simp only [mul_assoc]
      _ = S := by rw [show H_inv * G = H by rw [← hHH, ← mul_assoc, hHinvH, one_mul]]
  let μ := hS_herm.eigenvalues
  let U_S : Matrix (Fin m) (Fin m) ℝ := hS_herm.eigenvectorUnitary
  have hS_spec : S = U_S * Matrix.diagonal μ * U_Sᵀ := by
    simpa [U_S, μ, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] using hS_herm.spectral_theorem
  have hUS_mul : U_S * U_Sᵀ = 1 := by
    simpa [U_S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hS_herm.eigenvectorUnitary
  have hA_eq : A = (H_inv * U_S) * Matrix.diagonal μ * (U_Sᵀ * H) := by
    calc A = (H_inv * H) * A * (H_inv * H) := by rw [hHinvH, one_mul, mul_one]
      _ = H_inv * S * H := by simp only [S, mul_assoc]
      _ = (H_inv * U_S) * Matrix.diagonal μ * (U_Sᵀ * H) := by rw [hS_spec]; simp only [mul_assoc]
  let Lℂ := (H_inv * U_S).map Complex.ofReal
  let Rℂ := (U_Sᵀ * H).map Complex.ofReal
  have hLR : Lℂ * Rℂ = 1 := by
    rw [← matrix_map_ofReal_mul, show (H_inv * U_S) * (U_Sᵀ * H) = 1 by
      simp only [mul_assoc]; rw [← mul_assoc U_S, hUS_mul, one_mul, hHinvH], matrix_map_ofReal_one]
  have hAℂ : A.map Complex.ofReal - s • (1 : Matrix (Fin m) (Fin m) ℂ) =
      Lℂ * Matrix.diagonal (fun r ↦ (μ r : ℂ) - s) * Rℂ := by
    have hA' : A.map Complex.ofReal = Lℂ * Matrix.diagonal (fun r ↦ (μ r : ℂ)) * Rℂ := by
      rw [hA_eq, matrix_map_ofReal_mul, matrix_map_ofReal_mul]
      congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
    have h1' : s • (1 : Matrix (Fin m) (Fin m) ℂ) = Lℂ * (s • 1) * Rℂ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hLR]
    rw [hA', h1', ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
  exact ⟨μ, by rw [hAℂ, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hLR,
    Matrix.det_one, one_mul, Matrix.det_diagonal]⟩

private lemma propFinmain_det_toMatrix_option {N m : ℕ} (D' : Matrix (IccInt N) (IccInt N) ℝ)
    (B : Module.Basis (Option (Fin m)) ℝ (IccInt N → ℝ))
    (hcard : Fintype.card (Option (Fin m)) = Module.finrank ℝ (IccInt N → ℝ)) (s : ℂ) :
    (D'.map Complex.ofReal - s • 1).det =
      ((LinearMap.toMatrix B B D'.mulVecLin).map Complex.ofReal - s • 1).det := by
  let M_B := LinearMap.toMatrix B B D'.mulVecLin
  let e : Option (Fin m) ≃ IccInt N :=
    Fintype.equivOfCardEq (hcard.trans (Module.finrank_fintype_fun_eq_card ℝ))
  let B' := B.reindex e
  let b₀ := Pi.basisFun ℝ (IccInt N)
  let P := b₀.toMatrix B'
  let P_inv := B'.toMatrix b₀
  have hP1 : P_inv * P = 1 := B'.toMatrix_mul_toMatrix_flip b₀
  have hsubm : M_B.submatrix e.symm e.symm = LinearMap.toMatrix B' B' D'.mulVecLin := by
    ext a b; simp [B', M_B, LinearMap.toMatrix_apply]
  have hconj : M_B.submatrix e.symm e.symm = P_inv * D' * P := by
    have h1 := basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix
      (b := B') (b' := b₀) (c := B') (c' := b₀) (f := D'.mulVecLin)
    have hb0 : LinearMap.toMatrix b₀ b₀ D'.mulVecLin = D' := by ext a b; simp [b₀]
    rw [hb0] at h1; exact hsubm.trans h1.symm
  let Pℂ := P.map Complex.ofReal
  let P_invℂ := P_inv.map Complex.ofReal
  have hP1ℂ : P_invℂ * Pℂ = 1 := by rw [← matrix_map_ofReal_mul, hP1, matrix_map_ofReal_one]
  have hdet1 : ((M_B.submatrix e.symm e.symm).map Complex.ofReal - s • 1).det =
      (D'.map Complex.ofReal - s • 1).det := by
    have hM : (M_B.submatrix e.symm e.symm).map Complex.ofReal =
        P_invℂ * D'.map Complex.ofReal * Pℂ := by
      rw [hconj, matrix_map_ofReal_mul, matrix_map_ofReal_mul]
    have hs1 : s • (1 : Matrix (IccInt N) (IccInt N) ℂ) = P_invℂ * (s • 1) * Pℂ := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hP1ℂ]
    calc ((M_B.submatrix e.symm e.symm).map Complex.ofReal - s • 1).det
        = (P_invℂ * (D'.map Complex.ofReal - s • 1) * Pℂ).det := by
          congr 1; rw [hM]; nth_rw 1 [hs1]; rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      _ = (D'.map Complex.ofReal - s • 1).det := by
          rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hP1ℂ,
            Matrix.det_one, one_mul]
  rw [← hdet1]
  have hreind : ((M_B.submatrix e.symm e.symm).map Complex.ofReal - s • 1) =
      (M_B.map Complex.ofReal - s • 1).submatrix e.symm e.symm := by
    ext a b; simp [Matrix.submatrix_apply, Matrix.one_apply]
  rw [hreind, Matrix.det_submatrix_equiv_self]

private lemma propFinmain_eta_dot_ne_zero {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_neg : ∀ i, lam (negIccInt i) = -lam i)
    (hb : ∀ i, b (negIccInt i) = -b i)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (specActionMatrix lam a b).mulVecLin) = 1)
    (hξ_ne : ξ ≠ 0) (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ)
    (he0 : specActionMatrix lam a b *ᵥ Pi.single (zeroIccInt N) 1 ≠ 0) :
    dotProduct ξ (etaVec N) ≠ 0 := by
  set Q := specActionMatrix lam a b
  set D := diagOp lam
  have hDξ_ne : D *ᵥ ξ ≠ 0 := by
    intro hDξ
    have hξ_supp : ∀ k : IccInt N, k ≠ zeroIccInt N → ξ k = 0 := fun k hk ↦ by
      have hlamk : lam k ≠ 0 := lam_zero_eq_zero hlam_neg ▸ hlam_inj.ne hk
      have hentry : lam k * ξ k = 0 := by
        simpa [D, diagOp, Matrix.mulVec_diagonal] using congrFun hDξ k
      exact (mul_eq_zero.mp hentry).resolve_left hlamk
    set c₀ := ξ (zeroIccInt N)
    have hξ_eq : ξ = c₀ • Pi.single (zeroIccInt N) 1 := by
      ext k; by_cases hk : k = zeroIccInt N <;> simp [hk, c₀, hξ_supp k]
    have hc0 : c₀ ≠ 0 := fun hc ↦ hξ_ne (by rw [hξ_eq, hc, zero_smul])
    have h1 : Q *ᵥ ξ = c₀ • (Q *ᵥ Pi.single (zeroIccInt N) 1) := by rw [hξ_eq, Matrix.mulVec_smul]
    rw [hξ_ker] at h1
    exact he0 ((smul_eq_zero.mp h1.symm).resolve_left hc0)
  have hQDξ_ne : Q *ᵥ (D *ᵥ ξ) ≠ 0 := by
    intro hQDξ
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp
      ((propFinmain_kernel_eq_span hker_dim hξ_ne hξ_ker).symm ▸ LinearMap.mem_ker.mpr hQDξ)
    have hγD : gradingMap N * D = -(D * gradingMap N) := by
      rw [basicsGeneral_diag_grading hlam_neg, neg_neg]
    have hγDξ : gradingMap N *ᵥ (D *ᵥ ξ) = -(D *ᵥ ξ) := by
      rw [Matrix.mulVec_mulVec, hγD, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, hξ_even]
    have hγt : gradingMap N *ᵥ (D *ᵥ ξ) = D *ᵥ ξ := by rw [← ht, Matrix.mulVec_smul, hξ_even]
    exact hDξ_ne (funext fun k ↦ eq_zero_of_neg_eq (congrFun (hγt.symm.trans hγDξ) k).symm)
  intro hξη0
  have hcomm := congrArg (fun M ↦ M *ᵥ ξ) (basicsGeneral_commutator (a := a) (b := b) hlam_inj)
  simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, rankOneMat, Matrix.vecMulVec_mulVec,
    op_smul_eq_smul] at hcomm
  rw [hξ_ker, Matrix.mulVec_zero, zero_sub, dotProduct_betaVec_even_eq_zero hb hξ_even,
    show dotProduct (etaVec N) ξ = 0 by rw [dotProduct_comm, hξη0]] at hcomm
  simp only [zero_smul, sub_zero] at hcomm
  exact hQDξ_ne (neg_eq_zero.mp hcomm)

private lemma propFinmain_block_det {N : ℕ} {lam a b ξ₀ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hb : ∀ i, b (negIccInt i) = -b i)
    (hQ_psd : (specActionMatrix lam a b).PosSemidef)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (specActionMatrix lam a b).mulVecLin) = 1)
    (hξ₀_ne : ξ₀ ≠ 0) (hξ₀_ker : specActionMatrix lam a b *ᵥ ξ₀ = 0)
    (hξ₀_even : gradingMap N *ᵥ ξ₀ = ξ₀) (hξ₀η : dotProduct ξ₀ (etaVec N) = 1) (s : ℂ) :
    ∃ m : ℕ, ∃ μ : Fin m → ℝ,
      ((perturbedDirac lam ξ₀).map Complex.ofReal - s • 1).det =
        (-s) * ∏ r : Fin m, ((μ r : ℂ) - s) := by
  set Q := specActionMatrix lam a b
  set D' := perturbedDirac lam ξ₀
  have hQ_symm : Qᵀ = Q := specActionMatrix_transpose lam a b
  let φ : (IccInt N → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ dotProduct (etaVec N) x
      map_add' := fun _ _ ↦ dotProduct_add _ _ _
      map_smul' := fun _ _ ↦ by simp [dotProduct_smul] }
  have hφξ₀ : φ ξ₀ = 1 := by change dotProduct (etaVec N) ξ₀ = 1; rw [dotProduct_comm, hξ₀η]
  let V := LinearMap.ker φ
  let m := Module.finrank ℝ V
  let bV := Module.finBasis ℝ V
  have hcard : Fintype.card (Option (Fin m)) = Module.finrank ℝ (IccInt N → ℝ) := by
    have hrange : LinearMap.range φ = ⊤ :=
      Submodule.eq_top_iff'.mpr fun r ↦ ⟨r • ξ₀, by simp [map_smul, hφξ₀]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker φ
    rw [hrange, finrank_top, Module.finrank_self] at hrk
    rw [Fintype.card_option, Fintype.card_fin, add_comm, hrk, Module.finrank_fintype_fun_eq_card]
  let v : Option (Fin m) → (IccInt N → ℝ) :=
    fun o ↦ match o with | none => ξ₀ | some r => (bV r : IccInt N → ℝ)
  have hv_indep : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]; intro g hg; rw [Fintype.sum_option] at hg
    have hφsum : φ (∑ r : Fin m, g (some r) • v (some r)) = 0 := by
      rw [map_sum]; exact Finset.sum_eq_zero fun r _ ↦ by
        rw [map_smul, LinearMap.mem_ker.mp (bV r).2, smul_zero]
    have hφ0 := congrArg φ hg
    rw [map_add, map_smul, hφsum, add_zero, map_zero] at hφ0
    have hg_none : g none = 0 := by simpa [v, hφξ₀] using hφ0
    have hsumV : (∑ r : Fin m, g (some r) • bV r) = 0 := by
      apply V.injective_subtype
      rw [map_zero, map_sum]; simp only [Submodule.coe_smul, V.coe_subtype]
      simpa [v, hg_none] using hg
    intro o; cases o with
    | none => exact hg_none
    | some r => exact Fintype.linearIndependent_iff.mp bV.linearIndependent _ hsumV r
  let B := basisOfLinearIndependentOfCardEqFinrank hv_indep hcard
  have hB_apply (o : Option (Fin m)) : B o = v o :=
    coe_basisOfLinearIndependentOfCardEqFinrank hv_indep hcard ▸ rfl
  let proj : (IccInt N → ℝ) →ₗ[ℝ] V :=
    { toFun := fun x ↦ ⟨x - φ x • ξ₀, by
        rw [LinearMap.mem_ker, map_sub, map_smul, hφξ₀, smul_eq_mul, mul_one, sub_self]⟩
      map_add' := fun x y ↦ Subtype.ext (by ext i; simp [map_add]; ring)
      map_smul' := fun r x ↦ Subtype.ext (by ext i; simp [map_smul]; ring) }
  let T_V := proj.comp (D'.mulVecLin.comp V.subtype)
  let A := LinearMap.toMatrix bV bV T_V
  let G : Matrix (Fin m) (Fin m) ℝ :=
    Matrix.of fun i j ↦ dotProduct (bV i : IccInt N → ℝ) (Q *ᵥ (bV j : IccInt N → ℝ))
  have hG_pos : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy ↦ ?_
    · rw [Matrix.isHermitian_iff_isSymm]; ext i j
      simp only [Matrix.transpose_apply, G, Matrix.of_apply]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ_symm, dotProduct_comm]
    · set w : IccInt N → ℝ := ∑ j : Fin m, y j • (bV j : IccInt N → ℝ)
      have hwV : w ∈ V := V.sum_mem fun j _ ↦ V.smul_mem _ (bV j).2
      have hw_ne : w ≠ 0 := fun hw0 ↦ hy (funext fun j ↦
        Fintype.linearIndependent_iff.mp bV.linearIndependent y
          (V.injective_subtype (by simpa [w, map_sum] using hw0)) j)
      have hdot : star y ⬝ᵥ (G *ᵥ y) = dotProduct w (Q *ᵥ w) := by
        have h1 : dotProduct w (Q *ᵥ w) = ∑ i : Fin m, ∑ j : Fin m, y i * G i j * y j := by
          calc dotProduct w (Q *ᵥ w)
              = ∑ i : Fin m, (y i • (bV i : IccInt N → ℝ)) ⬝ᵥ
                  (Q *ᵥ ∑ j : Fin m, y j • (bV j : IccInt N → ℝ)) := by
                  rw [show w = ∑ i : Fin m, y i • (bV i : IccInt N → ℝ) from rfl, sum_dotProduct]
            _ = ∑ i : Fin m, ∑ j : Fin m, y i * G i j * y j := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [smul_dotProduct, smul_eq_mul, Matrix.mulVec_sum, dotProduct_sum,
                    Finset.mul_sum]
                  refine Finset.sum_congr rfl fun j _ ↦ ?_
                  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
                  change y i * (y j * G i j) = y i * G i j * y j; ring
        rw [h1]; simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdot]
      refine lt_of_le_of_ne' (by simpa using hQ_psd.dotProduct_mulVec_nonneg w) fun hwQ ↦ ?_
      have hQw0 : Q *ᵥ w = 0 := hQ_psd.dotProduct_mulVec_zero_iff.mp (by simpa using hwQ)
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
        ((propFinmain_kernel_eq_span hker_dim hξ₀_ne hξ₀_ker).symm ▸ LinearMap.mem_ker.mpr hQw0)
      have hr0 : r = 0 := by
        have := congrArg φ hr
        rwa [LinearMap.mem_ker.mp hwV, map_smul, hφξ₀, smul_eq_mul, mul_one] at this
      exact hw_ne (by rw [← hr, hr0, zero_smul])
  have hTV_coe (u : V) : (T_V u : IccInt N → ℝ) =
      D' *ᵥ (u : IccInt N → ℝ) - φ (D' *ᵥ (u : IccInt N → ℝ)) • ξ₀ := rfl
  have hA_coe (j : Fin m) : (∑ k : Fin m, A k j • (bV k : IccInt N → ℝ)) =
      (T_V (bV j) : IccInt N → ℝ) := by
    have hrep : (∑ k : Fin m, A k j • bV k) = T_V (bV j) := by
      simpa only [A, LinearMap.toMatrix_apply] using bV.sum_repr (T_V (bV j))
    simpa only [map_sum, Submodule.coe_smul, Submodule.coe_subtype] using congrArg V.subtype hrep
  have hGA : G * A = Aᵀ * G := by
    ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    have hL : ∑ k : Fin m, G i k * A k j =
        dotProduct (bV i : IccInt N → ℝ) (Q *ᵥ (D' *ᵥ (bV j : IccInt N → ℝ))) := by
      calc ∑ k : Fin m, G i k * A k j
          = ∑ k : Fin m, dotProduct (bV i : IccInt N → ℝ)
              (A k j • (Q *ᵥ (bV k : IccInt N → ℝ))) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [dotProduct_smul, smul_eq_mul, mul_comm]; rfl
        _ = dotProduct (bV i : IccInt N → ℝ) (Q *ᵥ (T_V (bV j) : IccInt N → ℝ)) := by
            rw [← dotProduct_sum, ← hA_coe j, Matrix.mulVec_sum]
            exact congrArg (dotProduct _) (Finset.sum_congr rfl fun k _ ↦
              (Matrix.mulVec_smul _ _ _).symm)
        _ = dotProduct (bV i : IccInt N → ℝ) (Q *ᵥ (D' *ᵥ (bV j : IccInt N → ℝ))) := by
            rw [hTV_coe, Matrix.mulVec_sub, Matrix.mulVec_smul, hξ₀_ker, smul_zero, sub_zero]
    have hR : ∑ k : Fin m, Aᵀ i k * G k j =
        dotProduct (D' *ᵥ (bV i : IccInt N → ℝ)) (Q *ᵥ (bV j : IccInt N → ℝ)) := by
      calc ∑ k : Fin m, Aᵀ i k * G k j
          = ∑ k : Fin m, dotProduct (A k i • (bV k : IccInt N → ℝ))
              (Q *ᵥ (bV j : IccInt N → ℝ)) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Matrix.transpose_apply, smul_dotProduct, smul_eq_mul]; rfl
        _ = dotProduct (T_V (bV i) : IccInt N → ℝ) (Q *ᵥ (bV j : IccInt N → ℝ)) := by
            rw [← sum_dotProduct, hA_coe i]
        _ = dotProduct (D' *ᵥ (bV i : IccInt N → ℝ)) (Q *ᵥ (bV j : IccInt N → ℝ)) := by
            rw [hTV_coe, sub_dotProduct, smul_dotProduct, dotProduct_comm ξ₀, ← hQ_symm,
              Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, hξ₀_ker, dotProduct_zero,
              smul_zero, sub_zero]
    rw [hL, hR, dotProduct_comm (bV i : IccInt N → ℝ),
      keyGeneral_inner_eq hlam_inj hb hξ₀_ker hξ₀_even hξ₀η,
      dotProduct_comm (Q *ᵥ (bV j : IccInt N → ℝ))]
  obtain ⟨μ, hA_det⟩ := propFinmain_real_roots_of_posDef_symm A G hG_pos hGA s
  let M_B := LinearMap.toMatrix B B D'.mulVecLin
  have hM_B_none (o : Option (Fin m)) : M_B o none = 0 := by
    have hD'ξ₀ : D' *ᵥ ξ₀ = 0 := by
      simp [D', perturbedDirac, rankOneMat, Matrix.sub_mulVec, Matrix.vecMulVec_mulVec,
        dotProduct_comm (etaVec N) ξ₀, hξ₀η]
    simp [M_B, LinearMap.toMatrix_apply, hB_apply, v, hD'ξ₀]
  have hM_B_some (i j : Fin m) : M_B (some i) (some j) = A i j := by
    have hdec : D' *ᵥ (bV j : IccInt N → ℝ) =
        φ (D' *ᵥ (bV j : IccInt N → ℝ)) • B none + ∑ k : Fin m, A k j • B (some k) := by
      rw [hB_apply none]; simp_rw [hB_apply (some _)]
      change D' *ᵥ (bV j : IccInt N → ℝ) =
        φ (D' *ᵥ (bV j : IccInt N → ℝ)) • ξ₀ + ∑ k : Fin m, A k j • (bV k : IccInt N → ℝ)
      rw [hA_coe j, hTV_coe]; abel
    have hrepr : B.repr (D' *ᵥ (bV j : IccInt N → ℝ)) =
        φ (D' *ᵥ (bV j : IccInt N → ℝ)) • Finsupp.single none 1 +
          ∑ k : Fin m, A k j • Finsupp.single (some k) 1 := by
      conv_lhs => rw [hdec]
      rw [map_add, map_smul, map_sum]; simp_rw [map_smul, Module.Basis.repr_self]
    dsimp only [M_B]; rw [LinearMap.toMatrix_apply, show D'.mulVecLin (B (some j)) =
      D' *ᵥ (bV j : IccInt N → ℝ) by simp [hB_apply, v]]
    simpa [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      Option.some.injEq] using congrArg (fun f : Option (Fin m) →₀ ℝ ↦ f (some i)) hrepr
  have hM_B_det : (M_B.map Complex.ofReal - s • 1).det =
      (-s) * (A.map Complex.ofReal - s • 1).det := by
    let e₀ : Unit ⊕ Fin m ≃ Option (Fin m) :=
      { toFun := Sum.elim (fun _ ↦ none) some
        invFun := fun o ↦ match o with | none => Sum.inl () | some r => Sum.inr r
        left_inv := fun x ↦ by cases x <;> rfl
        right_inv := fun o ↦ by cases o <;> rfl }
    let M₁₁ : Matrix Unit Unit ℂ := Matrix.of fun _ _ ↦ -s
    let M₁₂ : Matrix Unit (Fin m) ℂ := Matrix.of fun _ j ↦ (M_B none (some j) : ℂ)
    let M₂₂ : Matrix (Fin m) (Fin m) ℂ := A.map Complex.ofReal - s • 1
    have hsub : (M_B.map Complex.ofReal - s • (1 : Matrix _ _ ℂ)).submatrix e₀ e₀ =
        Matrix.fromBlocks M₁₁ M₁₂ 0 M₂₂ := by
      ext x y; rcases x with u | i <;> rcases y with u' | j
      · simp [e₀, M₁₁, hM_B_none none]
      · simp [e₀, M₁₂]
      · simp [e₀, hM_B_none (some i)]
      · simp [e₀, M₂₂, hM_B_some i j, Matrix.one_apply]
    rw [← Matrix.det_submatrix_equiv_self e₀, hsub, Matrix.det_fromBlocks_zero₂₁]
    simp only [M₁₁, M₂₂, Matrix.det_unique, Matrix.of_apply]
  exact ⟨m, μ, by rw [propFinmain_det_toMatrix_option D' B hcard s, hM_B_det, hA_det]⟩

/-- **Proposition 5.10** (Section 5.1): for injective antisymmetric `lam`,
antisymmetric `b`, PSD `Q = specActionMatrix lam a b` with 1-dimensional kernel spanned by a
nonzero even vector `ξ`, every complex root of `lagrangeKernelPoly lam ξ s = 0` is real. -/
theorem propFinmain {N : ℕ} {lam a b ξ : IccInt N → ℝ}
    (hlam_inj : Function.Injective lam) (hlam_neg : ∀ i, lam (negIccInt i) = -lam i)
    (hb : ∀ i, b (negIccInt i) = -b i)
    (hQ_psd : (specActionMatrix lam a b).PosSemidef)
    (hker_dim : Module.finrank ℝ (LinearMap.ker (specActionMatrix lam a b).mulVecLin) = 1)
    (hξ_ne : ξ ≠ 0) (hξ_ker : specActionMatrix lam a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) :
    ∀ s : ℂ, lagrangeKernelPoly lam ξ s = 0 → s.im = 0 := by
  set Q := specActionMatrix lam a b
  set e0 : IccInt N → ℝ := Pi.single (zeroIccInt N) 1
  have he0_ne : e0 ≠ 0 := fun h ↦ by simpa [e0] using congrFun h (zeroIccInt N)
  by_cases he0 : Q *ᵥ e0 = 0
  · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
      ((propFinmain_kernel_eq_span hker_dim he0_ne he0).symm ▸ LinearMap.mem_ker.mpr hξ_ker)
    have hc_ne : c ≠ 0 := by rintro rfl; exact hξ_ne (by simpa using hc.symm)
    intro s hs
    have hlag : lagrangeKernelPoly lam ξ s =
        (c : ℂ) * ∏ j ∈ Finset.univ.erase (zeroIccInt N), ((lam j : ℂ) - s) := by
      rw [lagrangeKernelPoly, Finset.sum_eq_single (zeroIccInt N)]
      · rw [show ξ (zeroIccInt N) = c by rw [← hc]; simp [e0]]
      · intro k _ hk; simp [show ξ k = 0 from by rw [← hc]; simp [e0, hk]]
      · exact fun h ↦ absurd (Finset.mem_univ _) h
    rw [hlag, mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr hc_ne),
      Finset.prod_eq_zero_iff] at hs
    obtain ⟨j, _, hj⟩ := hs
    rw [← sub_eq_zero.mp hj]; simp
  · have hξη_ne := propFinmain_eta_dot_ne_zero hlam_inj hlam_neg hb hker_dim hξ_ne hξ_ker
      hξ_even he0
    set c : ℝ := dotProduct ξ (etaVec N)
    set ξ₀ : IccInt N → ℝ := c⁻¹ • ξ
    have hξ₀_ne : ξ₀ ≠ 0 := smul_ne_zero (inv_ne_zero hξη_ne) hξ_ne
    have hξ₀_ker : Q *ᵥ ξ₀ = 0 := by simp [ξ₀, Matrix.mulVec_smul, hξ_ker]
    have hξ₀_even : gradingMap N *ᵥ ξ₀ = ξ₀ := by simp [ξ₀, Matrix.mulVec_smul, hξ_even]
    have hξ₀η : dotProduct ξ₀ (etaVec N) = 1 := by
      simp only [ξ₀, smul_dotProduct, smul_eq_mul]; exact inv_mul_cancel₀ hξη_ne
    intro s hs
    have hs₀ : lagrangeKernelPoly lam ξ₀ s = 0 := by
      have hpoly : lagrangeKernelPoly lam ξ s = (c : ℂ) * lagrangeKernelPoly lam ξ₀ s := by
        simp only [lagrangeKernelPoly, ξ₀, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; push_cast; field_simp [hξη_ne]
      rw [hpoly, mul_eq_zero] at hs
      exact hs.resolve_left (Complex.ofReal_ne_zero.mpr hξη_ne)
    by_cases hs_zero : s = 0
    · rw [hs_zero]; simp
    obtain ⟨m, μ, hdet⟩ := propFinmain_block_det hlam_inj hb hQ_psd hker_dim hξ₀_ne hξ₀_ker
      hξ₀_even hξ₀η s
    have hboth : (-s) * ∏ r : Fin m, ((μ r : ℂ) - s) = 0 := by
      rw [← hdet, det_perturbedDirac_sub_smul lam ξ₀ hξ₀η s, hs₀, mul_zero]
    rw [mul_eq_zero, or_iff_right (neg_ne_zero.mpr hs_zero), Finset.prod_eq_zero_iff] at hboth
    obtain ⟨r, _, hr⟩ := hboth
    rw [← sub_eq_zero.mp hr]; simp

/-! ### 3. Circle `D` specialization (`λ_j = j`, Section 5) -/

/-- The circle Dirac spectrum `lam j = (j : ℝ)` on `IccInt N`. -/
@[expose]
def diracSpec (N : ℕ) : IccInt N → ℝ := fun j ↦ (j : ℝ)

theorem diracSpec_def (N : ℕ) : diracSpec N = fun j : IccInt N ↦ (j : ℝ) := rfl

@[simp, grind =]
theorem diracSpec_apply (N : ℕ) (j : IccInt N) : diracSpec N j = ((j : ℤ) : ℝ) := rfl

theorem diracSpec_neg (N : ℕ) (i : IccInt N) : diracSpec N (negIccInt i) = -diracSpec N i := by
  simp [diracSpec]

theorem diracSpec_injective (N : ℕ) : Function.Injective (diracSpec N) := fun _ _ h ↦
  Subtype.ext (Int.cast_injective (α := ℝ) h)

/-- Lemma 5.1 (i) (Section 5): `γ ^ 2 = 1` and `Q * γ = γ * Q` for `lam j = j`. -/
theorem basics_i {N : ℕ} {a b : IccInt N → ℝ}
    (ha : ∀ i, a (negIccInt i) = a i) (hb : ∀ i, b (negIccInt i) = -b i) :
    gradingMap N ^ 2 = 1 ∧
      specActionMatrix (diracSpec N) a b * gradingMap N =
        gradingMap N * specActionMatrix (diracSpec N) a b :=
  (basicsGeneral (diracSpec_injective N) (diracSpec_neg N) ha hb).1

/-- Lemma 5.1 (ii) (Section 5): `D * γ = -(γ * D)` and `D Q - Q D = |β⟩⟨η| - |η⟩⟨β|`. -/
theorem basics_ii {N : ℕ} {a b : IccInt N → ℝ} :
    diagOp (diracSpec N) * gradingMap N = -(gradingMap N * diagOp (diracSpec N)) ∧
      diagOp (diracSpec N) * specActionMatrix (diracSpec N) a b -
          specActionMatrix (diracSpec N) a b * diagOp (diracSpec N) =
        rankOneMat (betaVec b) (etaVec N) - rankOneMat (etaVec N) (betaVec b) :=
  ⟨basicsGeneral_diag_grading (diracSpec_neg N),
    basicsGeneral_commutator (diracSpec_injective N)⟩

/-- Lemma 5.2 (i) (Section 5): `Q (D ξ) = -β`. -/
theorem key_i {N : ℕ} {a b ξ : IccInt N → ℝ} (hb : ∀ i, b (negIccInt i) = -b i)
    (hξ_ker : specActionMatrix (diracSpec N) a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1) :
    specActionMatrix (diracSpec N) a b *ᵥ (diagOp (diracSpec N) *ᵥ ξ) = -betaVec b :=
  keyGeneral_mulVec_diag (diracSpec_injective N) hb hξ_ker hξ_even hξη

/-- Lemma 5.2 (ii) (Section 5): `D'` is self-adjoint with respect to `Q`. -/
theorem key_ii {N : ℕ} {a b ξ : IccInt N → ℝ} (hb : ∀ i, b (negIccInt i) = -b i)
    (hξ_ker : specActionMatrix (diracSpec N) a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) (hξη : dotProduct ξ (etaVec N) = 1) :
    specActionMatrix (diracSpec N) a b * perturbedDirac (diracSpec N) ξ =
      (perturbedDirac (diracSpec N) ξ)ᵀ * specActionMatrix (diracSpec N) a b :=
  keyGeneral_isSelfAdjoint (diracSpec_injective N) hb hξ_ker hξ_even hξη

/-- Exact determinant formula Eq. (18) for `lam j = j`. -/
theorem lemMain_det {N : ℕ} (ξ : IccInt N → ℝ) (hξη : dotProduct ξ (etaVec N) = 1) (s : ℂ) :
    ((perturbedDirac (diracSpec N) ξ).map Complex.ofReal - s • 1).det =
      (-s) * lagrangeKernelPoly (diracSpec N) ξ s :=
  det_perturbedDirac_sub_smul (diracSpec N) ξ hξη s

/-- Lemma 5.3 (i) (Section 5). -/
theorem lemMain_i {N : ℕ} {ξ : IccInt N → ℝ} (hξη : dotProduct ξ (etaVec N) = 1)
    {s : ℂ} (hs : s ∉ Set.range (fun j : IccInt N ↦ ((j : ℤ) : ℂ))) :
    ((perturbedDirac (diracSpec N) ξ).map Complex.ofReal - s • 1).det = 0 ↔
      ∑ j : IccInt N, (ξ j : ℂ) / (s - ((j : ℤ) : ℂ)) = 0 := by
  simpa [diracSpec] using mainOdd_i (diracSpec_neg N) hξη (s := s) (by simpa [diracSpec] using hs)

/-- Lemma 5.3 (ii) (Section 5). -/
theorem lemMain_ii {N : ℕ} {ξ : IccInt N → ℝ} (hξη : dotProduct ξ (etaVec N) = 1) :
    (perturbedDirac (diracSpec N) ξ).det = 0 ∧
      ∀ {j : IccInt N}, (j : ℤ) ≠ 0 →
        (((perturbedDirac (diracSpec N) ξ).map Complex.ofReal - ((j : ℤ) : ℂ) • 1).det = 0 ↔
          ξ j = 0) :=
  ⟨mainOdd_ii_zero (diracSpec N) ξ hξη, fun {j} hj ↦ by
    simpa [diracSpec] using
      mainOdd_ii_nz (diracSpec_injective N) hξη (by simpa [diracSpec] using hj)⟩

/-- Theorem 5.6 (i) (Section 5): all complex roots of `lagrangeKernelPoly (diracSpec N) ξ`
are real. -/
theorem finmain_i {N : ℕ} {a b ξ : IccInt N → ℝ} (hb : ∀ i, b (negIccInt i) = -b i)
    (hQ_psd : (specActionMatrix (diracSpec N) a b).PosSemidef)
    (hker_dim :
      Module.finrank ℝ (LinearMap.ker (specActionMatrix (diracSpec N) a b).mulVecLin) = 1)
    (hξ_ne : ξ ≠ 0) (hξ_ker : specActionMatrix (diracSpec N) a b *ᵥ ξ = 0)
    (hξ_even : gradingMap N *ᵥ ξ = ξ) :
    ∀ s : ℂ, lagrangeKernelPoly (diracSpec N) ξ s = 0 → s.im = 0 :=
  propFinmain (diracSpec_injective N) (diracSpec_neg N) hb hQ_psd hker_dim hξ_ne hξ_ker hξ_even

end Papers.arxiv_2511_23257
