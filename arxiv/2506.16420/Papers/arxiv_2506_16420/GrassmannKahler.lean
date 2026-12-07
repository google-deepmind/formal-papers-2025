module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2506_16420.GrassmannBlockDiag
public import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Kähler Structure, Orthogonal Projector, and Exponential Map on Grassmannians (Section 3.1b)

Formalization under standard Lean axioms of the Hermitian inner product, Riemannian metric,
symplectic form, complex structure `J_γ Q = -i [Q, γ]`, Frobenius orthogonal projector `P_γ`,
commutator identities, and exponential map `\mathrm{Exp}_γ(Q) = e^{[γ, Q]} γ e^{-[γ, Q]}`
on complex Grassmann manifolds (`arXiv:2506.16420v2`, Section 3.1, lines 435–496).

## Main declarations

* `commutator`, `grassmannHermitian`, `grassmannMetric`, `grassmannSymplectic`, `grassmannJ`.
* `grassmannProj`, `triple_commutator_eq`, `grassmannExp`, `hasDerivAt_grassmannExp`.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 3.1
  (`\label{subsec:geo_Grassmann}`, lines 435–496).

## Formalization Notes

None.
-/
@[expose] public section
namespace Papers.arxiv_2506_16420
open Complex Matrix
open scoped Matrix.Norms.Frobenius
private theorem trace_mul4 {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) :
    (A * B * C * D).trace = (B * (C * D * A)).trace := by
  rw [Matrix.trace_mul_comm (A * B * C) D, Matrix.mul_assoc A B C,
    ← Matrix.mul_assoc D A (B * C), Matrix.trace_mul_comm (D * A) (B * C),
    Matrix.mul_assoc B C (D * A), ← Matrix.mul_assoc C D A]

private theorem unitary_conj_mul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    (U.1 * A * star U.1) * (U.1 * B * star U.1) = U.1 * (A * B) * star U.1 := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star U.1) U.1, Matrix.mem_unitaryGroup_iff'.1 U.2, Matrix.one_mul]
private theorem unitary_conj_add {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : U.1 * A * star U.1 + U.1 * B * star U.1 =
      U.1 * (A + B) * star U.1 := by rw [← Matrix.add_mul, ← Matrix.mul_add]
private theorem unitary_conj_sub {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : U.1 * A * star U.1 - U.1 * B * star U.1 =
      U.1 * (A - B) * star U.1 := by rw [← Matrix.sub_mul, ← Matrix.mul_sub]
private theorem unitary_conj_smul {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) (c : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    c • (U.1 * A * star U.1) = U.1 * (c • A) * star U.1 := by simp

private theorem diagonal_eq_blockMatrix {r m n : ℕ} (h : r + m = n) (f : Fin n → ℂ) :
    Matrix.diagonal f = blockMatrix h (Matrix.diagonal fun i ↦ f (blockSumEquiv h (Sum.inl i)))
      0 0 (Matrix.diagonal fun j ↦ f (blockSumEquiv h (Sum.inr j))) := by
  ext a b; obtain ⟨sa, rfl⟩ := (blockSumEquiv h).surjective a
  obtain ⟨sb, rfl⟩ := (blockSumEquiv h).surjective b
  simp only [blockMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rcases sa with i | j <;> rcases sb with i' | j'
  · by_cases hii : i = i'
    · subst hii; simp
    · simp [hii, (blockSumEquiv h).injective.ne (by simp [hii] : Sum.inl i ≠ Sum.inl i')]
  · simp [(blockSumEquiv h).injective.ne (by simp : Sum.inl i ≠ Sum.inr j')]
  · simp [(blockSumEquiv h).injective.ne (by simp : Sum.inr j ≠ Sum.inl i')]
  · by_cases hjj : j = j'
    · subst hjj; simp
    · simp [hjj, (blockSumEquiv h).injective.ne (by simp [hjj] : Sum.inr j ≠ Sum.inr j')]

section KahlerStructure

open grassmannTangentSpace

/-- Matrix commutator $[A, B] = A B - B A$. -/
def commutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ := A * B - B * A
theorem commutator_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutator A B = A * B - B * A := rfl
@[simp] theorem commutator_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : commutator A A = 0 :=
  sub_self _
@[simp] theorem commutator_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    commutator A 0 = 0 := by simp [commutator]
@[simp] theorem zero_commutator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    commutator 0 A = 0 := by simp [commutator]
theorem commutator_skew {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutator A B = -commutator B A := by simp [commutator]
@[simp] theorem commutator_add_left {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    commutator (A + B) C = commutator A C + commutator B C := by
  simp only [commutator, Matrix.add_mul, Matrix.mul_add]; abel
@[simp] theorem commutator_add_right {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℂ) :
    commutator A (B + C) = commutator A B + commutator A C := by
  simp only [commutator, Matrix.add_mul, Matrix.mul_add]; abel
@[simp] theorem commutator_neg_left {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutator (-A) B = -commutator A B := by
  simp only [commutator, Matrix.neg_mul, Matrix.mul_neg]; abel
@[simp] theorem commutator_neg_right {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutator A (-B) = -commutator A B := by
  simp only [commutator, Matrix.neg_mul, Matrix.mul_neg]; abel
@[simp] theorem commutator_smul_left {n : ℕ} (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutator (c • A) B = c • commutator A B := by
  simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
@[simp] theorem commutator_smul_right {n : ℕ} (c : ℂ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    commutator A (c • B) = c • commutator A B := by
  simp only [commutator, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
@[simp] theorem conjTranspose_commutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (commutator A B)ᴴ = commutator Bᴴ Aᴴ := by simp [commutator, Matrix.conjTranspose_mul]
@[simp] theorem trace_commutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (commutator A B).trace = 0 := by simp [commutator, Matrix.trace_mul_comm A B]

/-- Hermitian inner product $\langle Q_1, Q_2 \rangle_\gamma :=
2\,\mathrm{Tr}\big(Q_1 \gamma Q_2 (1 - \gamma)\big)$ (Eq. `eq:Grassmann_diag`). -/
def grassmannHermitian {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : ℂ := 2 * (Q₁.1 * γ.1 * Q₂.1 * (1 - γ.1)).trace

theorem grassmannHermitian_def {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannHermitian γ Q₁ Q₂ = 2 * (Q₁.1 * γ.1 * Q₂.1 * (1 - γ.1)).trace := rfl

theorem grassmannHermitian_eq_two_mul_trace {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannHermitian γ Q₁ Q₂ = 2 * (Q₁.1 * γ.1 * Q₂.1).trace := by
  rw [grassmannHermitian]; congr 2
  rw [Matrix.mul_assoc (Q₁.1 * γ.1) Q₂.1 (1 - γ.1), ← proj_mul_eq Q₂,
    ← Matrix.mul_assoc (Q₁.1 * γ.1) γ.1 Q₂.1, Matrix.mul_assoc Q₁.1 γ.1 γ.1, γ.mul_self]

theorem grassmannHermitian_eq_block {r m n : ℕ} {γ : GrassmannProjector r n} (h : r + m = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : γ.1 = U.1 * blockProj r m h * star U.1)
    (X₁ X₂ : Matrix (Fin r) (Fin m) ℂ) : grassmannHermitian γ (grassmannTangentBlockEquiv h U hU X₁)
      (grassmannTangentBlockEquiv h U hU X₂) = 2 * (X₁ᴴ * X₂).trace := by
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  rw [grassmannHermitian_eq_two_mul_trace]; simp only [coe_grassmannTangentBlockEquiv_apply, hU]
  rw [unitary_conj_mul, unitary_conj_mul, Matrix.trace_mul_cycle, Matrix.mul_assoc,
    ← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul]; simp [blockProj_def]

private theorem trace_tangent_mul_proj_mul_tangent {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    (Q₂.1 * γ.1 * Q₁.1).trace = (Q₁.1 * (1 - γ.1) * Q₂.1).trace := by
  rw [Matrix.trace_mul_comm (Q₂.1 * γ.1) Q₁.1, ← one_sub_mul_eq Q₂, ← Matrix.mul_assoc]

theorem conj_grassmannHermitian_symm {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    starRingEnd ℂ (grassmannHermitian γ Q₁ Q₂) = grassmannHermitian γ Q₂ Q₁ := by
  rw [grassmannHermitian_eq_two_mul_trace, grassmannHermitian_eq_two_mul_trace, map_mul]
  simp only [map_ofNat]; congr 1
  change star (Q₁.1 * γ.1 * Q₂.1).trace = (Q₂.1 * γ.1 * Q₁.1).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    conjTranspose_eq Q₂, γ.conjTranspose_eq, conjTranspose_eq Q₁, Matrix.mul_assoc]

@[simp] theorem grassmannHermitian_add_left {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ Q₃ : grassmannTangentSpace γ) : grassmannHermitian γ (Q₁ + Q₂) Q₃ =
      grassmannHermitian γ Q₁ Q₃ + grassmannHermitian γ Q₂ Q₃ := by
  simp [grassmannHermitian_eq_two_mul_trace, Matrix.add_mul, mul_add]
@[simp] theorem grassmannHermitian_add_right {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ Q₃ : grassmannTangentSpace γ) : grassmannHermitian γ Q₁ (Q₂ + Q₃) =
      grassmannHermitian γ Q₁ Q₂ + grassmannHermitian γ Q₁ Q₃ := by
  simp [grassmannHermitian_eq_two_mul_trace, mul_add]
@[simp] theorem grassmannHermitian_smul_left {r n : ℕ} (γ : GrassmannProjector r n) (c : ℝ)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannHermitian γ (c • Q₁) Q₂ = (c : ℂ) * grassmannHermitian γ Q₁ Q₂ := by
  rw [grassmannHermitian_eq_two_mul_trace, grassmannHermitian_eq_two_mul_trace, Submodule.coe_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c Q₁.1, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal]; ring
@[simp] theorem grassmannHermitian_smul_right {r n : ℕ} (γ : GrassmannProjector r n) (c : ℝ)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannHermitian γ Q₁ (c • Q₂) = (c : ℂ) * grassmannHermitian γ Q₁ Q₂ := by
  rw [grassmannHermitian_eq_two_mul_trace, grassmannHermitian_eq_two_mul_trace, Submodule.coe_smul,
    RCLike.real_smul_eq_coe_smul (K := ℂ) c Q₂.1, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, RCLike.ofReal_eq_complex_ofReal]; ring
@[simp] theorem grassmannHermitian_neg_right {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannHermitian γ Q₁ (-Q₂) = -grassmannHermitian γ Q₁ Q₂ := by
  rw [← neg_one_smul ℝ Q₂, grassmannHermitian_smul_right]; simp

/-- Riemannian metric $g_\gamma(Q_1, Q_2) := \mathrm{Re}(\langle Q_1, Q_2 \rangle_\gamma)$. -/
def grassmannMetric {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : ℝ := (grassmannHermitian γ Q₁ Q₂).re

theorem grassmannMetric_def {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannMetric γ Q₁ Q₂ = (grassmannHermitian γ Q₁ Q₂).re := rfl

theorem grassmannMetric_eq_trace {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannMetric γ Q₁ Q₂ = (Q₁.1 * Q₂.1).trace.re := by
  have hsum : grassmannHermitian γ Q₁ Q₂ + starRingEnd ℂ (grassmannHermitian γ Q₁ Q₂) =
      2 * (Q₁.1 * Q₂.1).trace := by
    rw [conj_grassmannHermitian_symm, grassmannHermitian_eq_two_mul_trace,
      grassmannHermitian_eq_two_mul_trace, trace_tangent_mul_proj_mul_tangent γ Q₁ Q₂,
      ← mul_add, ← Matrix.trace_add]
    congr 2; rw [← Matrix.add_mul, ← Matrix.mul_add, add_sub_cancel, Matrix.mul_one]
  have hcongr := congrArg Complex.re hsum
  rw [show (grassmannHermitian γ Q₁ Q₂ + starRingEnd ℂ (grassmannHermitian γ Q₁ Q₂)).re =
      2 * (grassmannHermitian γ Q₁ Q₂).re by simp only [Complex.add_re, Complex.conj_re]; ring,
    show (2 * (Q₁.1 * Q₂.1).trace).re = 2 * (Q₁.1 * Q₂.1).trace.re by simp] at hcongr
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hcongr

theorem grassmannMetric_eq_block {r m n : ℕ} {γ : GrassmannProjector r n} (h : r + m = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : γ.1 = U.1 * blockProj r m h * star U.1)
    (X₁ X₂ : Matrix (Fin r) (Fin m) ℂ) : grassmannMetric γ (grassmannTangentBlockEquiv h U hU X₁)
      (grassmannTangentBlockEquiv h U hU X₂) = ((X₁ᴴ * X₂).trace + (X₁ * X₂ᴴ).trace).re := by
  rw [grassmannMetric, grassmannHermitian_eq_block,
    show (X₁ * X₂ᴴ).trace = star (X₁ᴴ * X₂).trace by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]]
  simp; ring

theorem grassmannMetric_symm {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannMetric γ Q₁ Q₂ = grassmannMetric γ Q₂ Q₁ := by
  rw [grassmannMetric_eq_trace, grassmannMetric_eq_trace, Matrix.trace_mul_comm]
@[simp] theorem grassmannMetric_add_left {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ Q₃ : grassmannTangentSpace γ) : grassmannMetric γ (Q₁ + Q₂) Q₃ =
      grassmannMetric γ Q₁ Q₃ + grassmannMetric γ Q₂ Q₃ := by simp [grassmannMetric]
@[simp] theorem grassmannMetric_smul_left {r n : ℕ} (γ : GrassmannProjector r n) (c : ℝ)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannMetric γ (c • Q₁) Q₂ = c * grassmannMetric γ Q₁ Q₂ := by simp [grassmannMetric]
@[simp] theorem grassmannMetric_neg_left {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannMetric γ (-Q₁) Q₂ = -grassmannMetric γ Q₁ Q₂ := by
  rw [← neg_one_smul ℝ Q₁, grassmannMetric_smul_left]; simp
@[simp] theorem grassmannMetric_neg_right {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannMetric γ Q₁ (-Q₂) = -grassmannMetric γ Q₁ Q₂ := by
  rw [grassmannMetric_symm, grassmannMetric_neg_left, grassmannMetric_symm]

noncomputable instance instNormedAddCommGroupGrassmannTangentSpace {r n : ℕ}
    (γ : GrassmannProjector r n) : NormedAddCommGroup (grassmannTangentSpace γ) :=
  Submodule.normedAddCommGroup (grassmannTangentSpace γ)

noncomputable instance instInnerProductSpaceGrassmannTangentSpace {r n : ℕ}
    (γ : GrassmannProjector r n) : InnerProductSpace ℝ (grassmannTangentSpace γ) where
  inner := grassmannMetric γ
  norm_sq_eq_re_inner x := by
    change ‖x.1‖ ^ 2 = grassmannMetric γ x x
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) x.1, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq x, grassmannMetric_eq_trace]; rfl
  conj_inner_symm x y := by simp [grassmannMetric_symm]
  add_left x y z := grassmannMetric_add_left γ x y z
  smul_left x y c := grassmannMetric_smul_left γ c x y

@[simp] theorem inner_grassmannTangentSpace_eq {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    @inner ℝ (grassmannTangentSpace γ) _ Q₁ Q₂ = grassmannMetric γ Q₁ Q₂ := rfl
theorem grassmannMetric_self_nonneg {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : 0 ≤ grassmannMetric γ Q Q := by
  rw [← inner_grassmannTangentSpace_eq]; exact real_inner_self_nonneg
theorem grassmannMetric_self_eq_zero_iff {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : grassmannMetric γ Q Q = 0 ↔ Q = 0 := by
  rw [← inner_grassmannTangentSpace_eq]; exact inner_self_eq_zero

/-- Symplectic form $\omega_\gamma(Q_1, Q_2) := \mathrm{Im}(\langle Q_1, Q_2 \rangle_\gamma)$. -/
def grassmannSymplectic {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : ℝ := (grassmannHermitian γ Q₁ Q₂).im

theorem grassmannSymplectic_def {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannSymplectic γ Q₁ Q₂ = (grassmannHermitian γ Q₁ Q₂).im := rfl

theorem re_trace_mul_two_smul_sub_one_eq_zero {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    (Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace.re = 0 := by
  have hconj : star (Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace =
      -(Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      conjTranspose_eq Q₁, conjTranspose_eq Q₂, γ.conjTranspose_eq]
    simp only [star_ofNat, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    rw [← Matrix.mul_assoc Q₂.1 γ.1 Q₁.1, trace_tangent_mul_proj_mul_tangent,
      Matrix.trace_mul_comm Q₂.1 Q₁.1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.trace_sub]; ring
  have him := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at him; linarith

theorem grassmannSymplectic_eq_trace {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannSymplectic γ Q₁ Q₂ =
      (-Complex.I * (Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace).re := by
  have hdiff : grassmannHermitian γ Q₁ Q₂ - starRingEnd ℂ (grassmannHermitian γ Q₁ Q₂) =
      2 * (Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace := by
    rw [conj_grassmannHermitian_symm, grassmannHermitian_eq_two_mul_trace,
      grassmannHermitian_eq_two_mul_trace, trace_tangent_mul_proj_mul_tangent γ Q₁ Q₂,
      ← mul_sub, ← Matrix.trace_sub]
    congr 2; rw [← Matrix.sub_mul, ← Matrix.mul_sub, two_smul]; abel_nf
  have hcongr := congrArg (fun z : ℂ ↦ (-Complex.I * z).re) hdiff
  rw [show (-Complex.I * (grassmannHermitian γ Q₁ Q₂ -
      starRingEnd ℂ (grassmannHermitian γ Q₁ Q₂))).re = 2 * (grassmannHermitian γ Q₁ Q₂).im by
      simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
        Complex.neg_im, Complex.I_im, zero_sub, Complex.sub_im, Complex.conj_im]; ring,
    show (-Complex.I * (2 * (Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace)).re =
      2 * (-Complex.I * (Q₁.1 * ((2 : ℂ) • γ.1 - 1) * Q₂.1).trace).re by
      simp [Complex.mul_re, Complex.mul_im]] at hcongr
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hcongr

theorem grassmannSymplectic_antisymm {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannSymplectic γ Q₁ Q₂ = -grassmannSymplectic γ Q₂ Q₁ := by
  rw [grassmannSymplectic, grassmannSymplectic, ← conj_grassmannHermitian_symm γ Q₂ Q₁]; simp
@[simp] theorem grassmannSymplectic_self {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : grassmannSymplectic γ Q Q = 0 := by
  have h := grassmannSymplectic_antisymm γ Q Q; linarith

/-- Symplectic / complex structure operator $J_\gamma Q := -i [Q, \gamma]$ (Eq. `eq:J_Grassmann`).
-/
def grassmannJ {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : grassmannTangentSpace γ :=
  ⟨(-Complex.I) • commutator Q.1 γ.1, by
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_commutator,
        conjTranspose_eq Q, γ.conjTranspose_eq, commutator_skew Q.1 γ.1, smul_neg, neg_smul]
      simp only [RCLike.star_def, star_neg, Complex.conj_I, neg_neg]
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]; congr 1
      simp only [commutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc γ.1 γ.1 Q.1, γ.mul_self, ← Matrix.mul_assoc γ.1 Q.1 γ.1,
        proj_mul_proj Q]; abel⟩

@[simp] theorem coe_grassmannJ {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) :
    (grassmannJ γ Q : Matrix (Fin n) (Fin n) ℂ) = (-Complex.I) • commutator Q.1 γ.1 := rfl
@[simp] theorem grassmannJ_grassmannJ {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : grassmannJ γ (grassmannJ γ Q) = -Q := by
  ext1; simp only [coe_grassmannJ, Submodule.coe_neg, commutator_smul_left, smul_smul]
  have hI : (-Complex.I) * (-Complex.I) = -1 := by
    calc (-Complex.I) * (-Complex.I) = Complex.I * Complex.I := by ring
      _ = -1 := Complex.I_mul_I
  rw [hI, neg_one_smul]; congr 1
  simp only [commutator, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc γ.1 γ.1 Q.1, γ.mul_self, ← Matrix.mul_assoc γ.1 Q.1 γ.1,
    proj_mul_proj Q, sub_zero, zero_sub, sub_neg_eq_add, add_comm]
  exact proj_mul_add_mul_proj Q
theorem grassmannHermitian_J_right {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannHermitian γ Q₁ (grassmannJ γ Q₂) = Complex.I * grassmannHermitian γ Q₁ Q₂ := by
  rw [grassmannHermitian_eq_two_mul_trace, grassmannHermitian_eq_two_mul_trace]
  simp only [coe_grassmannJ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hprod : Q₁.1 * γ.1 * commutator Q₂.1 γ.1 = -(Q₁.1 * γ.1 * Q₂.1) := by
    simp only [commutator, Matrix.mul_sub, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc γ.1 Q₂.1 γ.1, proj_mul_proj Q₂, Matrix.mul_zero, zero_sub,
      ← Matrix.mul_assoc γ.1 γ.1 Q₂.1, γ.mul_self]
  rw [hprod, Matrix.trace_neg]; ring
theorem grassmannMetric_eq_grassmannSymplectic_J {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannMetric γ Q₁ Q₂ =
      grassmannSymplectic γ Q₁ (grassmannJ γ Q₂) := by
  rw [grassmannSymplectic, grassmannHermitian_J_right]; simp [grassmannMetric]
theorem grassmannSymplectic_eq_neg_grassmannMetric_J {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) : grassmannSymplectic γ Q₁ Q₂ =
      -grassmannMetric γ Q₁ (grassmannJ γ Q₂) := by
  rw [grassmannMetric_eq_grassmannSymplectic_J, grassmannJ_grassmannJ]; simp [grassmannSymplectic]
theorem grassmannMetric_J_J {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannMetric γ (grassmannJ γ Q₁) (grassmannJ γ Q₂) = grassmannMetric γ Q₁ Q₂ := by
  rw [grassmannMetric_eq_grassmannSymplectic_J, grassmannSymplectic_antisymm,
    grassmannSymplectic_eq_neg_grassmannMetric_J, grassmannJ_grassmannJ]
  simp [grassmannMetric_symm]
theorem grassmannSymplectic_J_J {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ Q₂ : grassmannTangentSpace γ) :
    grassmannSymplectic γ (grassmannJ γ Q₁) (grassmannJ γ Q₂) = grassmannSymplectic γ Q₁ Q₂ := by
  rw [grassmannSymplectic_eq_neg_grassmannMetric_J, grassmannMetric_J_J,
    ← grassmannSymplectic_eq_neg_grassmannMetric_J]
theorem grassmannSymplectic_nondegenerate {r n : ℕ} (γ : GrassmannProjector r n)
    (Q₁ : grassmannTangentSpace γ) (h : ∀ Q₂, grassmannSymplectic γ Q₁ Q₂ = 0) : Q₁ = 0 := by
  rw [← grassmannMetric_self_eq_zero_iff γ Q₁, grassmannMetric_eq_grassmannSymplectic_J]
  exact h (grassmannJ γ Q₁)
theorem grassmannJ_block {r m n : ℕ} {γ : GrassmannProjector r n} (h : r + m = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : γ.1 = U.1 * blockProj r m h * star U.1)
    (X : Matrix (Fin r) (Fin m) ℂ) : grassmannJ γ (grassmannTangentBlockEquiv h U hU X) =
      grassmannTangentBlockEquiv h U hU (Complex.I • X) := by
  ext1; have hconj : (Complex.I • X)ᴴ = (-Complex.I) • Xᴴ := by simp [Matrix.conjTranspose_smul]
  have hblk : (-Complex.I) • (blockMatrix h 0 X Xᴴ 0 * blockProj r m h -
      blockProj r m h * blockMatrix h 0 X Xᴴ 0) =
      blockMatrix h 0 (Complex.I • X) ((-Complex.I) • Xᴴ) 0 := by
    simp only [blockProj_def, blockMatrix_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, blockMatrix_sub, blockMatrix_smul]; simp
  rw [coe_grassmannJ, coe_grassmannTangentBlockEquiv_apply, coe_grassmannTangentBlockEquiv_apply,
    hU, commutator, hconj, unitary_conj_mul, unitary_conj_mul, unitary_conj_sub,
    unitary_conj_smul, hblk]

/-- Orthogonal projector $P_\gamma M := \gamma M (1 - \gamma) + (1 - \gamma) M \gamma$ onto
$T_\gamma \mathcal{M}$ (Eq. `eq:projector_Grassmann`). -/
def grassmannProj {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  γ.1 * M * (1 - γ.1) + (1 - γ.1) * M * γ.1

theorem grassmannProj_def {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    grassmannProj γ M = γ.1 * M * (1 - γ.1) + (1 - γ.1) * M * γ.1 := rfl

theorem grassmannProj_eq_commutator {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    grassmannProj γ M = commutator γ.1 (commutator γ.1 M) := by
  simp only [grassmannProj, commutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_assoc]; rw [← Matrix.mul_assoc γ.1 γ.1 M, γ.mul_self]; abel
theorem grassmannProj_isHermitian {r n : ℕ} (γ : GrassmannProjector r n)
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.IsHermitian) : (grassmannProj γ M).IsHermitian := by
  rw [Matrix.IsHermitian, grassmannProj, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    γ.conjTranspose_eq, γ.one_sub_isHermitian, hM, add_comm]; simp only [Matrix.mul_assoc]
theorem grassmannProj_mem {r n : ℕ} (γ : GrassmannProjector r n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : grassmannProj γ M ∈ grassmannTangentSpace γ := by
  refine ⟨grassmannProj_isHermitian γ hM, ?_⟩
  simp only [grassmannProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc γ.1 γ.1, γ.mul_self, ← Matrix.mul_assoc γ.1 (1 - γ.1), γ.mul_one_sub,
    γ.one_sub_mul]; simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
@[simp] theorem grassmannProj_idempotent {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    grassmannProj γ (grassmannProj γ M) = grassmannProj γ M := by
  simp only [grassmannProj, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc γ.1 γ.1, γ.mul_self, ← Matrix.mul_assoc (1 - γ.1) (1 - γ.1),
    γ.one_sub_mul_self, ← Matrix.mul_assoc γ.1 (1 - γ.1), γ.mul_one_sub,
    ← Matrix.mul_assoc (1 - γ.1) γ.1, γ.one_sub_mul]; simp
@[simp] theorem grassmannProj_eq_self_of_mem {r n : ℕ} (γ : GrassmannProjector r n)
    {Q : Matrix (Fin n) (Fin n) ℂ} (hQ : Q ∈ grassmannTangentSpace γ) : grassmannProj γ Q = Q := by
  let Q' : grassmannTangentSpace γ := ⟨Q, hQ⟩
  change γ.1 * Q'.1 * (1 - γ.1) + (1 - γ.1) * Q'.1 * γ.1 = Q'.1
  rw [proj_mul_eq Q', one_sub_mul_eq Q', Matrix.mul_assoc, γ.one_sub_mul_self,
    Matrix.mul_assoc, γ.mul_self, ← Matrix.mul_add, sub_add_cancel, Matrix.mul_one]
theorem trace_sub_grassmannProj_mul {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) (Q : grassmannTangentSpace γ) :
    ((M - grassmannProj γ M) * Q.1).trace = 0 := by
  rw [show M - grassmannProj γ M = γ.1 * M * γ.1 + (1 - γ.1) * M * (1 - γ.1) by
    simp only [grassmannProj, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_assoc]; abel, Matrix.add_mul, Matrix.trace_add,
    trace_mul4, proj_mul_proj Q, Matrix.mul_zero, Matrix.trace_zero,
    trace_mul4, one_sub_mul_one_sub Q, Matrix.mul_zero, Matrix.trace_zero, add_zero]
theorem grassmannProj_orthogonal {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) (Q : grassmannTangentSpace γ) :
    ((M - grassmannProj γ M) * Q.1).trace.re = 0 := by
  rw [trace_sub_grassmannProj_mul, Complex.zero_re]
theorem grassmannProj_block {r m n : ℕ} {γ : GrassmannProjector r n} (h : r + m = n)
    (U : Matrix.unitaryGroup (Fin n) ℂ) (hU : γ.1 = U.1 * blockProj r m h * star U.1)
    (A : Matrix (Fin r) (Fin r) ℂ) (B : Matrix (Fin r) (Fin m) ℂ) (C : Matrix (Fin m) (Fin m) ℂ) :
    grassmannProj γ (U.1 * blockMatrix h A B Bᴴ C * star U.1) =
      U.1 * blockMatrix h 0 B Bᴴ 0 * star U.1 := by
  have hone : (1 : Matrix (Fin n) (Fin n) ℂ) = blockMatrix h 1 0 0 1 := by
    rw [← Matrix.diagonal_one, diagonal_eq_blockMatrix h]; simp [blockMatrix_def]
  have honeSub : 1 - γ.1 = U.1 * blockMatrix h 0 0 0 1 * star U.1 := by
    calc 1 - γ.1 = U.1 * 1 * star U.1 - U.1 * blockProj r m h * star U.1 := by
          rw [Matrix.mul_one, Matrix.mem_unitaryGroup_iff.1 U.2, hU]
      _ = U.1 * (1 - blockProj r m h) * star U.1 := unitary_conj_sub U 1 (blockProj r m h)
      _ = U.1 * blockMatrix h 0 0 0 1 * star U.1 := by
            rw [hone, blockProj_def, blockMatrix_sub]; simp
  rw [grassmannProj, honeSub, hU, unitary_conj_mul, unitary_conj_mul, unitary_conj_mul,
    unitary_conj_mul, unitary_conj_add]; simp [blockProj_def]

theorem I_smul_commutator_mem {r n : ℕ} (γ : GrassmannProjector r n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) : Complex.I • commutator γ.1 M ∈ grassmannTangentSpace γ := by
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, conjTranspose_commutator,
      γ.conjTranspose_eq, hM, commutator_skew γ.1 M, smul_neg, Complex.star_def, Complex.conj_I,
      neg_smul]
  · rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_add]; congr 1
    simp only [commutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc γ.1 γ.1 M, γ.mul_self]; abel
@[simp] theorem triple_commutator_eq {r n : ℕ} (γ : GrassmannProjector r n)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    commutator γ.1 (commutator γ.1 (commutator γ.1 M)) = commutator γ.1 M := by
  have hL : ∀ A : Matrix (Fin n) (Fin n) ℂ, γ.1 * (γ.1 * A) = γ.1 * A := fun A ↦ by
    rw [← Matrix.mul_assoc, γ.mul_self]
  have hR : ∀ A : Matrix (Fin n) (Fin n) ℂ, A * (γ.1 * γ.1) = A * γ.1 := fun A ↦ by
    rw [γ.mul_self]
  simp only [commutator, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hL, hR]; abel
@[simp] theorem commutator_commutator_self {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : commutator (commutator γ.1 Q.1) γ.1 = -Q.1 := by
  rw [commutator_skew (commutator γ.1 Q.1) γ.1, ← grassmannProj_eq_commutator,
    grassmannProj_eq_self_of_mem γ Q.2]
theorem commutator_skewHermitian {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : (commutator γ.1 Q.1)ᴴ = -commutator γ.1 Q.1 := by
  rw [conjTranspose_commutator, γ.conjTranspose_eq, conjTranspose_eq Q, commutator_skew]
theorem exp_mem_unitaryGroup_of_skewHermitian {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : Xᴴ = -X) : NormedSpace.exp X ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hX,
    ← Matrix.exp_add_of_commute X (-X) (Commute.neg_right (Commute.refl X)), add_neg_cancel,
    NormedSpace.exp_zero]

/-- Grassmann exponential map $\mathrm{Exp}_\gamma(Q) = e^{[\gamma, Q]} \gamma e^{-[\gamma, Q]}$
(line 493). -/
noncomputable def grassmannExp {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : GrassmannProjector r n :=
  ⟨NormedSpace.exp (commutator γ.1 Q.1) * γ.1 * NormedSpace.exp (-commutator γ.1 Q.1), by
    set X := commutator γ.1 Q.1; set U := NormedSpace.exp X; set Uinv := NormedSpace.exp (-X)
    have hUinv_mul : Uinv * U = 1 := by
      rw [← Matrix.exp_add_of_commute (-X) X (Commute.neg_left (Commute.refl X)), neg_add_cancel,
        NormedSpace.exp_zero]
    have hU_star : Uᴴ = Uinv := by rw [← Matrix.exp_conjTranspose, commutator_skewHermitian γ Q]
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hU_star,
        show Uinvᴴ = U from by rw [← hU_star, Matrix.conjTranspose_conjTranspose],
        γ.conjTranspose_eq, Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uinv U, hUinv_mul, Matrix.one_mul, ← Matrix.mul_assoc γ.1 γ.1,
        γ.mul_self]
    · rw [Matrix.trace_mul_comm (U * γ.1) Uinv, ← Matrix.mul_assoc Uinv U, hUinv_mul,
        Matrix.one_mul, γ.trace]⟩

@[simp] theorem coe_grassmannExp {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) : (grassmannExp γ Q : Matrix (Fin n) (Fin n) ℂ) =
      NormedSpace.exp (commutator γ.1 Q.1) * γ.1 * NormedSpace.exp (-commutator γ.1 Q.1) := rfl
@[simp] theorem grassmannExp_zero {r n : ℕ} (γ : GrassmannProjector r n) :
    grassmannExp γ 0 = γ := by ext1; simp
theorem hasDerivAt_grassmannExp {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) :
    HasDerivAt (fun t : ℝ ↦ (grassmannExp γ (t • Q)).1) (-Q.1) 0 := by
  rw [show (fun t : ℝ ↦ (grassmannExp γ (t • Q)).1) =
      fun t : ℝ ↦ NormedSpace.exp (t • commutator γ.1 Q.1) * γ.1 *
        NormedSpace.exp (t • (-commutator γ.1 Q.1)) from by
    ext1 t; rw [coe_grassmannExp, Submodule.coe_smul, RCLike.real_smul_eq_coe_smul (K := ℂ),
      commutator_smul_right, ← RCLike.real_smul_eq_coe_smul (K := ℂ) t (commutator γ.1 Q.1),
      smul_neg]]
  exact (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg (commutator γ.1 Q.1) γ.1).congr_deriv
    (commutator_commutator_self γ Q)
theorem hasDerivAt_grassmannExp_neg {r n : ℕ} (γ : GrassmannProjector r n)
    (Q : grassmannTangentSpace γ) :
    HasDerivAt (fun t : ℝ ↦ (grassmannExp γ (-(t • Q))).1) Q.1 0 := by
  simpa only [smul_neg, Submodule.coe_neg, neg_neg] using hasDerivAt_grassmannExp γ (-Q)

end KahlerStructure
end Papers.arxiv_2506_16420
