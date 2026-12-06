module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned,
"Derivation of resonance-based schemes via normal forms", arXiv:2511.07838,
https://arxiv.org/abs/2511.07838. Original paper copyright (c) 2026 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finsupp.Basic
import Mathlib.Tactic.NormNum

/-!
# Symbolic Frequency Phase Polynomials and Individual-Frequency Degree

This module formalizes symbolic Fourier frequency combinations, multivariate phase polynomials on
$\mathbb{Z}^d$, general dispersive polynomial symbols, individual-frequency polynomial degrees,
and the top-degree homogeneous slice for resonance normal-form schemes.

## Main declarations

- `SymFreq`, `symVar`, `evalSymFreq`, `evalSymFreqHom`: formal $\mathbb{Z}$-linear combinations of
  symbolic frequencies and evaluation at concrete Fourier mode assignments in $\mathbb{Z}^d$.
- `freqVecPow`, `freqVecDot`: coordinatewise pure-power sum $k^\sigma = \sum_{r=1}^d k_r^\sigma$
  and dot product $k m = \sum_{r=1}^d k_r m_r$ on $\mathbb{Z}^d$.
- `FreqPoly`, `symFreqCoord`, `symFreqPow`, `symFreqDot`, `evalFreqPoly`: multivariate real phase
  polynomials in symbolic frequency coordinates $(i, r) \in \iota \times \{0, \dots, d - 1\}$ and
  specialization along concrete integer frequencies.
- `DispersionSymbol`, `nlsDispersion`: general polynomial dispersion symbols
  $\mathcal{L}(\nabla)(k) = k^\sigma + \sum_{|\gamma| < \sigma} a_\gamma k^\gamma$ and the
  quadratic nonlinear Schrödinger symbol $\mathcal{L}(\nabla)(k) = k^2$.
- `monomDegAt`, `monomFreqDeg`, `freqDeg`, `topFreqSlice`: individual-frequency degree
  $\deg(P) = \max_\mu \max_i \sum_r \mu(i, r)$ and top-degree homogeneous slice.

## Source correspondence

- General dispersive symbol `\eqref{Lldef}` (`arXiv:2511.07838`, Section 1):
  `DispersionSymbol`, `freqVecPow`, `freqVecDot`, `nlsDispersion`.
- Individual-frequency degree and top-degree slice (`arXiv:2511.07838`, Section 5,
  `\label{proj_dom}` and preceding `\label{adaptative_splitting}`):
  `monomDegAt`, `monomFreqDeg`, `freqDeg`, `topFreqSlice`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07838

/-! ### 1. Symbolic frequencies, concrete Fourier vectors, and frequency polynomials -/

/-- Formal $\mathbb{Z}$-linear combinations of symbolic frequencies indexed by `ι`. -/
abbrev SymFreq (ι : Type*) := ι →₀ ℤ

/-- Single symbolic frequency generator $k_i$ indexed by `i : ι`. -/
noncomputable def symVar {ι : Type*} (i : ι) : SymFreq ι := Finsupp.single i 1

theorem symVar_def {ι : Type*} (i : ι) : symVar i = Finsupp.single i 1 := by rfl

@[simp]
theorem symVar_apply_self {ι : Type*} (i : ι) : symVar i i = 1 := by
  classical exact Finsupp.single_eq_same

/-- Evaluating a symbolic frequency generator at a distinct index yields zero. -/
theorem symVar_apply_of_ne {ι : Type*} {i j : ι} (h : i ≠ j) : symVar i j = 0 := by
  classical exact Finsupp.single_eq_of_ne h.symm

@[simp]
theorem symVar_ne_zero {ι : Type*} (i : ι) : symVar i ≠ 0 := fun h ↦ by
  have h1 := congrArg (· i) h; simp at h1

/-- Assignment of concrete integer Fourier vectors in $\mathbb{Z}^d$ extends $\mathbb{Z}$-linearly
to symbolic frequency combinations. -/
def evalSymFreq {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ : SymFreq ι) : Fin d → ℤ :=
  fun r ↦ ℓ.sum fun i c ↦ c * κ i r

theorem evalSymFreq_def {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ : SymFreq ι) :
    evalSymFreq κ ℓ = fun r ↦ ℓ.sum fun i c ↦ c * κ i r := by rfl

@[simp, grind =]
theorem evalSymFreq_apply {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ : SymFreq ι) (r : Fin d) :
    evalSymFreq κ ℓ r = ℓ.sum fun i c ↦ c * κ i r := by rfl

@[simp]
theorem evalSymFreq_zero {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) :
    evalSymFreq κ (0 : SymFreq ι) = 0 := by ext r; simp

@[simp]
theorem evalSymFreq_add {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ₁ ℓ₂ : SymFreq ι) :
    evalSymFreq κ (ℓ₁ + ℓ₂) = evalSymFreq κ ℓ₁ + evalSymFreq κ ℓ₂ := by
  ext r; exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)

/-- Additive group homomorphism evaluating symbolic frequencies along `κ : ι → Fin d → ℤ`. -/
def evalSymFreqHom {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) : SymFreq ι →+ (Fin d → ℤ) where
  toFun := evalSymFreq κ
  map_zero' := evalSymFreq_zero κ
  map_add' := evalSymFreq_add κ

theorem evalSymFreqHom_def {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) :
    evalSymFreqHom κ = ⟨⟨evalSymFreq κ, evalSymFreq_zero κ⟩, evalSymFreq_add κ⟩ := by rfl

@[simp, grind =]
theorem evalSymFreqHom_apply {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ : SymFreq ι) :
    evalSymFreqHom κ ℓ = evalSymFreq κ ℓ := by rfl

@[simp]
theorem evalSymFreq_neg {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ : SymFreq ι) :
    evalSymFreq κ (-ℓ) = -evalSymFreq κ ℓ := map_neg (evalSymFreqHom κ) ℓ

@[simp]
theorem evalSymFreq_sub {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (ℓ₁ ℓ₂ : SymFreq ι) :
    evalSymFreq κ (ℓ₁ - ℓ₂) = evalSymFreq κ ℓ₁ - evalSymFreq κ ℓ₂ :=
  map_sub (evalSymFreqHom κ) ℓ₁ ℓ₂

@[simp]
theorem evalSymFreq_zsmul {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (c : ℤ) (ℓ : SymFreq ι) :
    evalSymFreq κ (c • ℓ) = c • evalSymFreq κ ℓ := map_zsmul (evalSymFreqHom κ) c ℓ

@[simp]
theorem evalSymFreq_symVar {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (i : ι) :
    evalSymFreq κ (symVar i) = κ i := by ext r; simp [symVar_def]

/-- Coordinatewise pure power sum $k^\sigma = \sum_{r=0}^{d-1} k_r^\sigma$ of an integer
Fourier frequency vector $k \in \mathbb{Z}^d$. -/
def freqVecPow {d : ℕ} (σ : ℕ) (k : Fin d → ℤ) : ℝ := ∑ r : Fin d, (k r : ℝ) ^ σ

theorem freqVecPow_def {d : ℕ} (σ : ℕ) (k : Fin d → ℤ) :
    freqVecPow σ k = ∑ r : Fin d, (k r : ℝ) ^ σ := by rfl

/-- Coordinatewise dot product $k \cdot m = \sum_{r=0}^{d-1} k_r m_r$ of integer Fourier
frequency vectors $k, m \in \mathbb{Z}^d$. -/
def freqVecDot {d : ℕ} (k m : Fin d → ℤ) : ℝ := ∑ r : Fin d, (k r : ℝ) * (m r : ℝ)

theorem freqVecDot_def {d : ℕ} (k m : Fin d → ℤ) :
    freqVecDot k m = ∑ r : Fin d, (k r : ℝ) * (m r : ℝ) := by rfl

/-- Multivariate real polynomial ring in the coordinates $(k_i)_r$ of symbolic frequencies
indexed by `ι × Fin d`. -/
abbrev FreqPoly (ι : Type*) (d : ℕ) := MvPolynomial (ι × Fin d) ℝ

/-- The $r$-th spatial coordinate polynomial of a symbolic frequency combination `ℓ : SymFreq ι`. -/
noncomputable def symFreqCoord {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) (r : Fin d) : FreqPoly ι d :=
  ℓ.sum fun i c ↦ MvPolynomial.C (c : ℝ) * MvPolynomial.X (i, r)

theorem symFreqCoord_def {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) (r : Fin d) :
    symFreqCoord d ℓ r = ℓ.sum fun i c ↦ MvPolynomial.C (c : ℝ) * MvPolynomial.X (i, r) := by rfl

@[simp]
theorem symFreqCoord_zero {ι : Type*} (d : ℕ) (r : Fin d) :
    symFreqCoord d (0 : SymFreq ι) r = 0 := by simp [symFreqCoord_def]

@[simp]
theorem symFreqCoord_add {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) (r : Fin d) :
    symFreqCoord d (ℓ₁ + ℓ₂) r = symFreqCoord d ℓ₁ r + symFreqCoord d ℓ₂ r := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ c₁ c₂ ↦ ?_)
  push_cast; rw [map_add, add_mul]

private noncomputable def symFreqCoordAddHom {ι : Type*} (d : ℕ) (r : Fin d) :
    SymFreq ι →+ FreqPoly ι d where
  toFun ℓ := symFreqCoord d ℓ r
  map_zero' := symFreqCoord_zero d r
  map_add' ℓ₁ ℓ₂ := symFreqCoord_add d ℓ₁ ℓ₂ r

@[simp]
theorem symFreqCoord_neg {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) (r : Fin d) :
    symFreqCoord d (-ℓ) r = -symFreqCoord d ℓ r := map_neg (symFreqCoordAddHom d r) ℓ

@[simp]
theorem symFreqCoord_sub {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) (r : Fin d) :
    symFreqCoord d (ℓ₁ - ℓ₂) r = symFreqCoord d ℓ₁ r - symFreqCoord d ℓ₂ r :=
  map_sub (symFreqCoordAddHom d r) ℓ₁ ℓ₂

@[simp] theorem symFreqCoord_zsmul {ι : Type*} (d : ℕ) (c : ℤ) (ℓ : SymFreq ι) (r : Fin d) :
    symFreqCoord d (c • ℓ) r = MvPolynomial.C (c : ℝ) * symFreqCoord d ℓ r := by
  change symFreqCoordAddHom d r (c • ℓ) = _
  have hc : (c : FreqPoly ι d) = MvPolynomial.C (c : ℝ) :=
    (map_intCast (MvPolynomial.C : ℝ →+* FreqPoly ι d) c).symm
  rw [map_zsmul, zsmul_eq_mul, hc]; rfl

/-- Coordinate embedding distributes over finite sums of symbolic frequencies. -/
theorem symFreqCoord_sum {ι α : Type*} (d : ℕ) (s : Finset α) (f : α → SymFreq ι) (r : Fin d) :
    symFreqCoord d (∑ a ∈ s, f a) r = ∑ a ∈ s, symFreqCoord d (f a) r :=
  map_sum (symFreqCoordAddHom d r) f s

@[simp]
theorem symFreqCoord_symVar {ι : Type*} (d : ℕ) (i : ι) (r : Fin d) :
    symFreqCoord d (symVar i) r = MvPolynomial.X (i, r) := by simp [symFreqCoord_def, symVar_def]

/-- Symbolic coordinatewise pure power polynomial $\ell^\sigma = \sum_{r=0}^{d-1} \ell_r^\sigma$. -/
noncomputable def symFreqPow {ι : Type*} (d σ : ℕ) (ℓ : SymFreq ι) : FreqPoly ι d :=
  ∑ r : Fin d, (symFreqCoord d ℓ r) ^ σ

theorem symFreqPow_def {ι : Type*} (d σ : ℕ) (ℓ : SymFreq ι) :
    symFreqPow d σ ℓ = ∑ r : Fin d, (symFreqCoord d ℓ r) ^ σ := by rfl

/-- Pure power polynomial of a single symbolic variable $k_i$. -/
theorem symFreqPow_symVar {ι : Type*} (d σ : ℕ) (i : ι) :
    symFreqPow d σ (symVar i) = ∑ r : Fin d, (MvPolynomial.X (i, r) : FreqPoly ι d) ^ σ := by
  simp [symFreqPow_def]

@[simp]
theorem symFreqPow_zero_dim {ι : Type*} (σ : ℕ) (ℓ : SymFreq ι) :
    symFreqPow 0 σ ℓ = 0 := by simp [symFreqPow_def]

@[simp]
theorem symFreqPow_zero_of_ne_zero {ι : Type*} {d σ : ℕ} (hσ : σ ≠ 0) :
    symFreqPow d σ (0 : SymFreq ι) = 0 := by simp [symFreqPow_def, zero_pow hσ]

/-- Integer scalar homogeneity $(c \ell)^\sigma = c^\sigma \ell^\sigma$ of `symFreqPow`. -/
theorem symFreqPow_zsmul {ι : Type*} (d σ : ℕ) (c : ℤ) (ℓ : SymFreq ι) :
    symFreqPow d σ (c • ℓ) = MvPolynomial.C ((c : ℝ) ^ σ) * symFreqPow d σ ℓ := by
  rw [symFreqPow_def, symFreqPow_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [symFreqCoord_zsmul, mul_pow, map_pow]

@[simp]
theorem symFreqPow_neg_two {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) :
    symFreqPow d 2 (-ℓ) = symFreqPow d 2 ℓ := by simp [symFreqPow_def]

/-- Symbolic coordinatewise dot product
$\ell_1 \cdot \ell_2 = \sum_{r=0}^{d-1} (\ell_1)_r (\ell_2)_r$. -/
noncomputable def symFreqDot {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) : FreqPoly ι d :=
  ∑ r : Fin d, symFreqCoord d ℓ₁ r * symFreqCoord d ℓ₂ r

theorem symFreqDot_def {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) :
    symFreqDot d ℓ₁ ℓ₂ = ∑ r : Fin d, symFreqCoord d ℓ₁ r * symFreqCoord d ℓ₂ r := by rfl

/-- Commutativity of the symbolic frequency dot product. -/
theorem symFreqDot_comm {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ : SymFreq ι) :
    symFreqDot d ℓ₁ ℓ₂ = symFreqDot d ℓ₂ ℓ₁ := by simp only [symFreqDot_def, mul_comm]

/-- Right additivity of the symbolic frequency dot product. -/
theorem symFreqDot_add_right {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ ℓ₃ : SymFreq ι) :
    symFreqDot d ℓ₁ (ℓ₂ + ℓ₃) = symFreqDot d ℓ₁ ℓ₂ + symFreqDot d ℓ₁ ℓ₃ := by
  simp only [symFreqDot_def, symFreqCoord_add, mul_add, Finset.sum_add_distrib]

/-- Left additivity of the symbolic frequency dot product. -/
theorem symFreqDot_add_left {ι : Type*} (d : ℕ) (ℓ₁ ℓ₂ ℓ₃ : SymFreq ι) :
    symFreqDot d (ℓ₁ + ℓ₂) ℓ₃ = symFreqDot d ℓ₁ ℓ₃ + symFreqDot d ℓ₂ ℓ₃ := by
  simp only [symFreqDot_def, symFreqCoord_add, add_mul, Finset.sum_add_distrib]

/-- Evaluation $\mathbb{R}$-algebra homomorphism specializing `FreqPoly ι d` at a concrete
Fourier mode assignment `κ : ι → Fin d → ℤ`. -/
noncomputable def evalFreqPoly {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) : FreqPoly ι d →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval (fun p : ι × Fin d ↦ (κ p.1 p.2 : ℝ))

theorem evalFreqPoly_def {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) :
    evalFreqPoly κ = MvPolynomial.aeval (fun p : ι × Fin d ↦ (κ p.1 p.2 : ℝ)) := by rfl

@[simp]
theorem evalFreqPoly_X {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (p : ι × Fin d) :
    evalFreqPoly κ (MvPolynomial.X p) = (κ p.1 p.2 : ℝ) := by simp [evalFreqPoly_def]

theorem evalFreqPoly_C {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ) (a : ℝ) :
    evalFreqPoly κ (MvPolynomial.C a) = a := by simp [evalFreqPoly_def]

@[simp, grind =]
theorem evalFreqPoly_symFreqCoord {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (ℓ : SymFreq ι) (r : Fin d) :
    evalFreqPoly κ (symFreqCoord d ℓ r) = (evalSymFreq κ ℓ r : ℝ) := by
  let lhsHom : SymFreq ι →+ ℝ := (evalFreqPoly κ).toAddMonoidHom.comp (symFreqCoordAddHom d r)
  let rhsHom : SymFreq ι →+ ℝ :=
    (Int.castAddHom ℝ).comp ((Pi.evalAddMonoidHom (fun _ : Fin d ↦ ℤ) r).comp (evalSymFreqHom κ))
  have heq : lhsHom = rhsHom := by
    ext i : 2; simp [lhsHom, rhsHom, symFreqCoordAddHom, symFreqCoord_def]
  exact DFunLike.congr_fun heq ℓ

@[simp, grind =]
theorem evalFreqPoly_symFreqPow {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (σ : ℕ) (ℓ : SymFreq ι) :
    evalFreqPoly κ (symFreqPow d σ ℓ) = freqVecPow σ (evalSymFreq κ ℓ) := by
  simp [symFreqPow_def, freqVecPow_def]

@[simp, grind =]
theorem evalFreqPoly_symFreqDot {ι : Type*} {d : ℕ} (κ : ι → Fin d → ℤ)
    (ℓ₁ ℓ₂ : SymFreq ι) :
    evalFreqPoly κ (symFreqDot d ℓ₁ ℓ₂) = freqVecDot (evalSymFreq κ ℓ₁) (evalSymFreq κ ℓ₂) := by
  simp [symFreqDot_def, freqVecDot_def]

/-- Polynomial Fourier dispersion symbol of principal order `σ` in spatial dimension `d`,
of the form $\mathcal{L}(\nabla)(k) = \sum_{r=0}^{d-1} k_r^\sigma +
\sum_{|\gamma| < \sigma} a_\gamma k^\gamma$. -/
@[ext]
structure DispersionSymbol (d σ : ℕ) where
  /-- Lower-order polynomial part $\sum_{|\gamma| < \sigma} a_\gamma k^\gamma$. -/
  lowerPart : MvPolynomial (Fin d) ℝ
  /-- Every monomial in `lowerPart` has total degree strictly below `σ`. -/
  lowerDeg_lt : ∀ μ ∈ lowerPart.support, (∑ r : Fin d, μ r) < σ

/-- Underlying $d$-variate polynomial $\sum_{r=0}^{d-1} X_r^\sigma + \mathrm{lowerPart}$ of a
dispersion symbol. -/
noncomputable def DispersionSymbol.toMvPoly {d σ : ℕ}
    (L : DispersionSymbol d σ) : MvPolynomial (Fin d) ℝ :=
  (∑ r : Fin d, MvPolynomial.X r ^ σ) + L.lowerPart

theorem DispersionSymbol.toMvPoly_def {d σ : ℕ} (L : DispersionSymbol d σ) :
    L.toMvPoly = (∑ r : Fin d, MvPolynomial.X r ^ σ) + L.lowerPart := by rfl

/-- Evaluation of a dispersion symbol on a concrete integer Fourier vector $k \in \mathbb{Z}^d$. -/
noncomputable def DispersionSymbol.evalVec {d σ : ℕ}
    (L : DispersionSymbol d σ) (k : Fin d → ℤ) : ℝ :=
  MvPolynomial.aeval (fun r : Fin d ↦ (k r : ℝ)) L.toMvPoly

theorem DispersionSymbol.evalVec_def {d σ : ℕ} (L : DispersionSymbol d σ) (k : Fin d → ℤ) :
    L.evalVec k = MvPolynomial.aeval (fun r : Fin d ↦ (k r : ℝ)) L.toMvPoly := by rfl

/-- Decomposition of `DispersionSymbol.evalVec` into principal pure power and lower-order part. -/
theorem DispersionSymbol.evalVec_eq {d σ : ℕ} (L : DispersionSymbol d σ) (k : Fin d → ℤ) :
    L.evalVec k = freqVecPow σ k + MvPolynomial.aeval (fun r : Fin d ↦ (k r : ℝ)) L.lowerPart := by
  simp [DispersionSymbol.evalVec_def, DispersionSymbol.toMvPoly_def, freqVecPow_def]

/-- Symbolic evaluation of a dispersion symbol on a formal frequency combination `ℓ : SymFreq ι`. -/
noncomputable def DispersionSymbol.evalSym {d σ : ℕ} {ι : Type*}
    (L : DispersionSymbol d σ) (ℓ : SymFreq ι) : FreqPoly ι d :=
  MvPolynomial.aeval (symFreqCoord d ℓ) L.toMvPoly

theorem DispersionSymbol.evalSym_def {d σ : ℕ} {ι : Type*}
    (L : DispersionSymbol d σ) (ℓ : SymFreq ι) :
    L.evalSym ℓ = MvPolynomial.aeval (symFreqCoord d ℓ) L.toMvPoly := by rfl

/-- Decomposition of `DispersionSymbol.evalSym` into `symFreqPow` plus the evaluated lower part. -/
theorem DispersionSymbol.evalSym_eq {d σ : ℕ} {ι : Type*}
    (L : DispersionSymbol d σ) (ℓ : SymFreq ι) :
    L.evalSym ℓ = symFreqPow d σ ℓ + MvPolynomial.aeval (symFreqCoord d ℓ) L.lowerPart := by
  simp [DispersionSymbol.evalSym_def, DispersionSymbol.toMvPoly_def, symFreqPow_def]

@[simp, grind =]
theorem evalFreqPoly_evalSym {ι : Type*} {d σ : ℕ} (κ : ι → Fin d → ℤ)
    (L : DispersionSymbol d σ) (ℓ : SymFreq ι) :
    evalFreqPoly κ (L.evalSym ℓ) = L.evalVec (evalSymFreq κ ℓ) := by
  rw [DispersionSymbol.evalSym_def, DispersionSymbol.evalVec_def]
  have hcomp :
      (evalFreqPoly κ).comp (MvPolynomial.aeval (symFreqCoord d ℓ)) =
        MvPolynomial.aeval (fun r : Fin d ↦ (evalSymFreq κ ℓ r : ℝ)) := by ext r; simp
  exact AlgHom.congr_fun hcomp L.toMvPoly

/-- Quadratic dispersion symbol $\mathcal{L}(\nabla)(k) = \sum_{r=0}^{d-1} k_r^2$ of the
nonlinear Schrödinger equation. -/
noncomputable def nlsDispersion (d : ℕ) : DispersionSymbol d 2 := ⟨0, by simp⟩

theorem nlsDispersion_def (d : ℕ) : nlsDispersion d = ⟨0, by simp⟩ := by rfl

@[simp]
theorem nlsDispersion_lowerPart (d : ℕ) : (nlsDispersion d).lowerPart = 0 := by rfl

@[simp]
theorem nlsDispersion_evalVec (d : ℕ) (k : Fin d → ℤ) :
    (nlsDispersion d).evalVec k = freqVecPow 2 k := by simp [DispersionSymbol.evalVec_eq]

@[simp]
theorem nlsDispersion_evalSym {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) :
    (nlsDispersion d).evalSym ℓ = symFreqPow d 2 ℓ := by simp [DispersionSymbol.evalSym_eq]

/-! ### 2. Individual-frequency degree and dominant/lower projections -/

/-- Total exponent $\sum_{r=0}^{d-1} \mu(i, r)$ of symbolic variable $k_i$ in a monomial `μ`. -/
def monomDegAt {ι : Type*} {d : ℕ} (μ : (ι × Fin d) →₀ ℕ) (i : ι) : ℕ := ∑ r : Fin d, μ (i, r)

theorem monomDegAt_def {ι : Type*} {d : ℕ} (μ : (ι × Fin d) →₀ ℕ) (i : ι) :
    monomDegAt μ i = ∑ r : Fin d, μ (i, r) := by rfl

@[simp]
theorem monomDegAt_zero {ι : Type*} {d : ℕ} (i : ι) :
    monomDegAt (0 : (ι × Fin d) →₀ ℕ) i = 0 := by simp [monomDegAt_def]

@[simp]
theorem monomDegAt_add {ι : Type*} {d : ℕ} (μ₁ μ₂ : (ι × Fin d) →₀ ℕ) (i : ι) :
    monomDegAt (μ₁ + μ₂) i = monomDegAt μ₁ i + monomDegAt μ₂ i := by
  simp [monomDegAt_def, Finset.sum_add_distrib]

@[simp]
theorem monomDegAt_single_self {ι : Type*} {d : ℕ} (i : ι) (r : Fin d) (n : ℕ) :
    monomDegAt (Finsupp.single (i, r) n) i = n := by
  classical
  rw [monomDegAt_def, Finset.sum_eq_single r]
  · simp
  · exact fun r' _ hr' ↦ Finsupp.single_eq_of_ne (fun h ↦ hr' (Prod.mk.inj h).2)
  · exact fun hr ↦ absurd (Finset.mem_univ r) hr

/-- A single-coordinate monomial in variable `i` has zero degree in any distinct variable `j`. -/
theorem monomDegAt_single_of_ne {ι : Type*} {d : ℕ} {i j : ι} (h : i ≠ j)
    (r : Fin d) (n : ℕ) :
    monomDegAt (Finsupp.single (i, r) n) j = 0 := by
  classical
  exact Finset.sum_eq_zero fun _ _ ↦
    Finsupp.single_eq_of_ne (fun heq ↦ h (Prod.mk.inj heq).1.symm)

/-- Maximum exponent $\max_i \sum_r \mu(i, r)$ among all individual symbolic frequencies in a
monomial `μ`. -/
noncomputable def monomFreqDeg {ι : Type*} {d : ℕ} (μ : (ι × Fin d) →₀ ℕ) : ℕ := by
  classical exact (μ.support.image Prod.fst).sup (monomDegAt μ)

/-- Every individual variable degree is bounded by `monomFreqDeg`. -/
theorem le_monomFreqDeg {ι : Type*} {d : ℕ} (μ : (ι × Fin d) →₀ ℕ) (i : ι) :
    monomDegAt μ i ≤ monomFreqDeg μ := by
  classical
  change monomDegAt μ i ≤ (μ.support.image Prod.fst).sup (monomDegAt μ)
  by_cases hi : i ∈ μ.support.image Prod.fst
  · exact Finset.le_sup hi
  · have hzero : monomDegAt μ i = 0 := Finset.sum_eq_zero fun r _ ↦ by
      by_contra hne
      exact hi (Finset.mem_image.mpr ⟨(i, r), Finsupp.mem_support_iff.mpr hne, rfl⟩)
    simp [hzero]

/-- Universal property of `monomFreqDeg` as the least upper bound of all `monomDegAt μ i`. -/
theorem monomFreqDeg_le_iff {ι : Type*} {d : ℕ} {μ : (ι × Fin d) →₀ ℕ} {n : ℕ} :
    monomFreqDeg μ ≤ n ↔ ∀ i : ι, monomDegAt μ i ≤ n := by
  classical
  change (μ.support.image Prod.fst).sup (monomDegAt μ) ≤ n ↔ ∀ i : ι, monomDegAt μ i ≤ n
  exact ⟨fun h i ↦ (le_monomFreqDeg μ i).trans h, fun h ↦ Finset.sup_le fun i _ ↦ h i⟩

@[simp]
theorem monomFreqDeg_zero {ι : Type*} {d : ℕ} :
    monomFreqDeg (0 : (ι × Fin d) →₀ ℕ) = 0 := by
  rw [← Nat.le_zero, monomFreqDeg_le_iff]; simp

/-- Subadditivity of `monomFreqDeg` under monomial multiplication. -/
theorem monomFreqDeg_add_le {ι : Type*} {d : ℕ} (μ₁ μ₂ : (ι × Fin d) →₀ ℕ) :
    monomFreqDeg (μ₁ + μ₂) ≤ monomFreqDeg μ₁ + monomFreqDeg μ₂ := by
  rw [monomFreqDeg_le_iff]
  exact fun i ↦ (monomDegAt_add μ₁ μ₂ i).le.trans
    (Nat.add_le_add (le_monomFreqDeg μ₁ i) (le_monomFreqDeg μ₂ i))

/-- The individual-frequency degree of a monomial is bounded by its total degree. -/
theorem monomFreqDeg_le_sum {ι : Type*} {d : ℕ} (μ : (ι × Fin d) →₀ ℕ) :
    monomFreqDeg μ ≤ μ.sum fun _ e ↦ e := by
  classical
  rw [monomFreqDeg_le_iff]
  intro i
  rw [monomDegAt_def, Finsupp.sum]
  let emb : Fin d ↪ ι × Fin d := ⟨fun r ↦ (i, r), fun _ _ h ↦ (Prod.mk.inj h).2⟩
  calc
    ∑ r : Fin d, μ (i, r)
      = ∑ p ∈ Finset.univ.map emb, μ p := (Finset.sum_map Finset.univ emb μ).symm
    _ = ∑ p ∈ (Finset.univ.map emb).filter (· ∈ μ.support), μ p :=
        (Finset.sum_filter_of_ne fun _ _ hp ↦ Finsupp.mem_support_iff.mpr hp).symm
    _ ≤ ∑ p ∈ μ.support, μ p :=
        Finset.sum_le_sum_of_subset fun _ hp ↦ (Finset.mem_filter.mp hp).2

@[simp]
theorem monomFreqDeg_single {ι : Type*} {d : ℕ} (i : ι) (r : Fin d) (n : ℕ) :
    monomFreqDeg (Finsupp.single (i, r) n) = n := by
  classical
  refine le_antisymm (monomFreqDeg_le_iff.mpr fun j ↦ ?_) ?_
  · rcases eq_or_ne i j with rfl | hij <;> simp [monomDegAt_single_of_ne, *]
  · simpa using le_monomFreqDeg (Finsupp.single (i, r) n) i

/-- Individual-frequency degree of a product of powers of two distinct symbolic variables. -/
theorem monomFreqDeg_single_add_single_of_ne {ι : Type*} {d : ℕ} {i₁ i₂ : ι} (hne : i₁ ≠ i₂)
    (r₁ r₂ : Fin d) (n₁ n₂ : ℕ) :
    monomFreqDeg (Finsupp.single (i₁, r₁) n₁ + Finsupp.single (i₂, r₂) n₂) = max n₁ n₂ := by
  classical
  refine le_antisymm (monomFreqDeg_le_iff.mpr fun j ↦ ?_) (max_le ?_ ?_)
  · rw [monomDegAt_add]
    rcases eq_or_ne i₁ j with rfl | h₁
    · simp [monomDegAt_single_of_ne hne.symm]
    · rcases eq_or_ne i₂ j with rfl | h₂
      · simp [monomDegAt_single_of_ne hne]
      · simp [monomDegAt_single_of_ne h₁, monomDegAt_single_of_ne h₂]
  · simpa [monomDegAt_single_of_ne hne.symm] using
      le_monomFreqDeg (Finsupp.single (i₁, r₁) n₁ + Finsupp.single (i₂, r₂) n₂) i₁
  · simpa [monomDegAt_single_of_ne hne] using
      le_monomFreqDeg (Finsupp.single (i₁, r₁) n₁ + Finsupp.single (i₂, r₂) n₂) i₂

/-- Individual-frequency degree
$\deg(P) = \max_{\mu \in \mathrm{supp}(P)} \mathrm{monomFreqDeg}(\mu)$ of a phase polynomial $P$. -/
noncomputable def freqDeg {ι : Type*} {d : ℕ} (P : FreqPoly ι d) : ℕ := P.support.sup monomFreqDeg

theorem freqDeg_def {ι : Type*} {d : ℕ} (P : FreqPoly ι d) :
    freqDeg P = P.support.sup monomFreqDeg := by rfl

/-- Upper-bound characterization of `freqDeg`. -/
theorem freqDeg_le_iff {ι : Type*} {d : ℕ} {P : FreqPoly ι d} {n : ℕ} :
    freqDeg P ≤ n ↔ ∀ μ ∈ P.support, monomFreqDeg μ ≤ n := Finset.sup_le_iff

/-- Every monomial in the support of `P` has `monomFreqDeg` at most `freqDeg P`. -/
theorem le_freqDeg_of_mem_support {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    {μ : (ι × Fin d) →₀ ℕ} (hμ : μ ∈ P.support) : monomFreqDeg μ ≤ freqDeg P := Finset.le_sup hμ

@[simp]
theorem freqDeg_zero {ι : Type*} {d : ℕ} : freqDeg (0 : FreqPoly ι d) = 0 := by simp [freqDeg_def]

@[simp]
theorem freqDeg_one {ι : Type*} {d : ℕ} : freqDeg (1 : FreqPoly ι d) = 0 := by
  classical simp [freqDeg_def]

@[simp]
theorem freqDeg_C {ι : Type*} {d : ℕ} (a : ℝ) :
    freqDeg (MvPolynomial.C a : FreqPoly ι d) = 0 := by
  classical
  refine Nat.eq_zero_of_le_zero (freqDeg_le_iff.mpr fun μ hμ ↦ ?_)
  rw [MvPolynomial.C_apply] at hμ
  obtain rfl : μ = 0 := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
  simp

/-- Degree of a nonzero monomial equals `monomFreqDeg` of its exponent. -/
theorem freqDeg_monomial {ι : Type*} {d : ℕ} (μ : (ι × Fin d) →₀ ℕ) {a : ℝ} (ha : a ≠ 0) :
    freqDeg (MvPolynomial.monomial μ a) = monomFreqDeg μ := by
  classical rw [freqDeg_def, MvPolynomial.support_monomial, ite_eq_right ha, Finset.sup_singleton]

/-- Ultrametric subadditivity of `freqDeg` under polynomial addition. -/
theorem freqDeg_add_le {ι : Type*} {d : ℕ} (P Q : FreqPoly ι d) :
    freqDeg (P + Q) ≤ max (freqDeg P) (freqDeg Q) := by
  classical
  rw [freqDeg_le_iff]
  intro μ hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hP | hQ
  · exact (le_freqDeg_of_mem_support hP).trans (le_max_left _ _)
  · exact (le_freqDeg_of_mem_support hQ).trans (le_max_right _ _)

@[simp]
theorem freqDeg_neg {ι : Type*} {d : ℕ} (P : FreqPoly ι d) :
    freqDeg (-P) = freqDeg P := by simp [freqDeg_def]

/-- Ultrametric bound of `freqDeg` under polynomial subtraction. -/
theorem freqDeg_sub_le {ι : Type*} {d : ℕ} (P Q : FreqPoly ι d) :
    freqDeg (P - Q) ≤ max (freqDeg P) (freqDeg Q) := by
  simpa [sub_eq_add_neg] using freqDeg_add_le P (-Q)

/-- Ultrametric bound of `freqDeg` over a finite sum of polynomials. -/
theorem freqDeg_sum_le {ι α : Type*} {d : ℕ} (s : Finset α) (f : α → FreqPoly ι d) :
    freqDeg (∑ a ∈ s, f a) ≤ s.sup fun a ↦ freqDeg (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (freqDeg_add_le _ _).trans (max_le_max le_rfl ih)

/-- Subadditivity of `freqDeg` under polynomial multiplication. -/
theorem freqDeg_mul_le {ι : Type*} {d : ℕ} (P Q : FreqPoly ι d) :
    freqDeg (P * Q) ≤ freqDeg P + freqDeg Q := by
  classical
  rw [freqDeg_le_iff]
  intro μ hμ
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hμ) with ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩
  exact (monomFreqDeg_add_le μ₁ μ₂).trans
    (Nat.add_le_add (le_freqDeg_of_mem_support hμ₁) (le_freqDeg_of_mem_support hμ₂))

/-- Subadditivity of `freqDeg` over a finite product of polynomials. -/
theorem freqDeg_prod_le {ι α : Type*} {d : ℕ} (s : Finset α) (f : α → FreqPoly ι d) :
    freqDeg (∏ a ∈ s, f a) ≤ ∑ a ∈ s, freqDeg (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (freqDeg_mul_le _ _).trans (Nat.add_le_add_left ih _)

/-- Degree bound for powers of a phase polynomial. -/
theorem freqDeg_pow_le {ι : Type*} {d : ℕ} (P : FreqPoly ι d) (k : ℕ) :
    freqDeg (P ^ k) ≤ k * freqDeg P := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Nat.succ_mul, add_comm (k * freqDeg P)]
    exact (freqDeg_mul_le P (P ^ k)).trans (Nat.add_le_add_left ih _)

/-- Multiplication by a scalar constant does not increase `freqDeg`. -/
theorem freqDeg_C_mul_le {ι : Type*} {d : ℕ} (a : ℝ) (P : FreqPoly ι d) :
    freqDeg (MvPolynomial.C a * P) ≤ freqDeg P := by
  simpa using freqDeg_mul_le (MvPolynomial.C a) P

/-- Multiplication by a nonzero scalar constant preserves `freqDeg`. -/
theorem freqDeg_C_mul {ι : Type*} {d : ℕ} {a : ℝ} (ha : a ≠ 0) (P : FreqPoly ι d) :
    freqDeg (MvPolynomial.C a * P) = freqDeg P := by
  refine le_antisymm (freqDeg_C_mul_le a P) ?_
  have hinv : MvPolynomial.C a⁻¹ * (MvPolynomial.C a * P) = P := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
  have hle := freqDeg_C_mul_le a⁻¹ (MvPolynomial.C a * P)
  rwa [hinv] at hle

/-- Total degree bounds individual-frequency degree. -/
theorem freqDeg_le_totalDegree {ι : Type*} {d : ℕ} (P : FreqPoly ι d) :
    freqDeg P ≤ P.totalDegree := by
  rw [freqDeg_def, MvPolynomial.totalDegree]
  exact Finset.sup_mono_fun fun μ _ ↦ monomFreqDeg_le_sum μ

/-- Adding a strictly lower-degree polynomial preserves `freqDeg`. -/
theorem freqDeg_add_eq_left_of_lt {ι : Type*} {d : ℕ} {P R : FreqPoly ι d}
    (hR : freqDeg R < freqDeg P) :
    freqDeg (P + R) = freqDeg P := by
  refine le_antisymm ((freqDeg_add_le P R).trans (max_eq_left hR.le).le) ?_
  have hpos : 0 < freqDeg P := (Nat.zero_le _).trans_lt hR
  have hne : P.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [freqDeg_def, hempty] at hpos
  obtain ⟨μ, hμP, hμdeg⟩ := Finset.exists_mem_eq_sup P.support hne monomFreqDeg
  rw [← freqDeg_def] at hμdeg
  have hμR : μ ∉ R.support := fun hm ↦ by have := le_freqDeg_of_mem_support hm; omega
  have hμPR : μ ∈ (P + R).support := by
    simp [MvPolynomial.notMem_support_iff.mp hμR, MvPolynomial.mem_support_iff.mp hμP]
  exact hμdeg ▸ le_freqDeg_of_mem_support hμPR

/-- Each coordinate polynomial `symFreqCoord d ℓ r` has `freqDeg` at most `1`. -/
theorem freqDeg_symFreqCoord_le {ι : Type*} (d : ℕ) (ℓ : SymFreq ι) (r : Fin d) :
    freqDeg (symFreqCoord d ℓ r) ≤ 1 := by
  rw [symFreqCoord_def, Finsupp.sum]
  refine (freqDeg_sum_le _ _).trans (Finset.sup_le fun i _ ↦ (freqDeg_C_mul_le _ _).trans ?_)
  rw [MvPolynomial.X, freqDeg_monomial _ one_ne_zero, monomFreqDeg_single]

/-- Every symbolic pure power `symFreqPow d σ ℓ` has `freqDeg` at most `σ`. -/
theorem freqDeg_symFreqPow_le {ι : Type*} (d σ : ℕ) (ℓ : SymFreq ι) :
    freqDeg (symFreqPow d σ ℓ) ≤ σ := by
  rw [symFreqPow_def]
  refine (freqDeg_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  exact (freqDeg_pow_le _ σ).trans
    ((Nat.mul_le_mul_left σ (freqDeg_symFreqCoord_le d ℓ r)).trans (by simp))

/-- Evaluating the lower-order part of a dispersion symbol of order `σ > 0` on any symbolic
frequency combination produces a polynomial of individual-frequency degree strictly below `σ`. -/
theorem freqDeg_lowerPart_evalSym_lt {ι : Type*} {d σ : ℕ} (hσ : 0 < σ)
    (L : DispersionSymbol d σ) (ℓ : SymFreq ι) :
    freqDeg (MvPolynomial.aeval (symFreqCoord d ℓ) L.lowerPart) < σ := by
  rw [L.lowerPart.as_sum, map_sum]
  refine (freqDeg_sum_le _ _).trans_lt ((Finset.sup_lt_iff hσ).mpr fun μ hμ ↦ ?_)
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  refine (freqDeg_C_mul_le _ _).trans_lt ((freqDeg_prod_le _ _).trans_lt ?_)
  refine (Finset.sum_le_sum fun r _ ↦ ?_).trans_lt (L.lowerDeg_lt μ hμ)
  exact (freqDeg_pow_le _ (μ r)).trans
    ((Nat.mul_le_mul_left (μ r) (freqDeg_symFreqCoord_le d ℓ r)).trans (by simp))

/-- Upper bound `freqDeg (symFreqDot d (symVar i₁) (symVar i₂)) ≤ 1` for distinct variables. -/
theorem freqDeg_symFreqDot_symVar_le_of_ne {ι : Type*} (d : ℕ) {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    freqDeg (symFreqDot d (symVar i₁) (symVar i₂)) ≤ 1 := by
  rw [symFreqDot_def]
  refine (freqDeg_sum_le _ _).trans (Finset.sup_le fun r _ ↦ ?_)
  rw [symFreqCoord_symVar, symFreqCoord_symVar, MvPolynomial.X, MvPolynomial.X,
    MvPolynomial.monomial_mul_monomial, one_mul, freqDeg_monomial _ one_ne_zero,
    monomFreqDeg_single_add_single_of_ne hne, max_self]

/-- In positive spatial dimension `d > 0`, the dot product $k_{i_1} \cdot k_{i_2}$ of two
distinct symbolic frequencies has individual-frequency degree `1`. -/
theorem freqDeg_symFreqDot_symVar_of_ne {ι : Type*} {d : ℕ} (hd : 0 < d)
    {i₁ i₂ : ι} (hne : i₁ ≠ i₂) :
    freqDeg (symFreqDot d (symVar i₁) (symVar i₂)) = 1 := by
  classical
  refine le_antisymm (freqDeg_symFreqDot_symVar_le_of_ne d hne) ?_
  let r₀ : Fin d := ⟨0, hd⟩
  let μ₀ : (ι × Fin d) →₀ ℕ := Finsupp.single (i₁, r₀) 1 + Finsupp.single (i₂, r₀) 1
  have hcoeff : (symFreqDot d (symVar i₁) (symVar i₂)).coeff μ₀ = 1 := by
    rw [symFreqDot_def, MvPolynomial.coeff_sum, Finset.sum_eq_single r₀]
    · rw [symFreqCoord_symVar, symFreqCoord_symVar, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro r _ hr
      rw [symFreqCoord_symVar, symFreqCoord_symVar, MvPolynomial.X, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, one_mul, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hval := congrArg (· (i₁, r₀)) heq
      simp only [μ₀, Finsupp.add_apply, Finsupp.single_eq_same] at hval
      rw [Finsupp.single_eq_of_ne (fun h ↦ hr (Prod.mk.inj h).2.symm),
        Finsupp.single_eq_of_ne (fun h ↦ hne (Prod.mk.inj h).1),
        Finsupp.single_eq_of_ne (fun h ↦ hne (Prod.mk.inj h).1)] at hval
      norm_num at hval
    · exact fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀
  have hmem : μ₀ ∈ (symFreqDot d (symVar i₁) (symVar i₂)).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]; exact one_ne_zero
  have hdeg : monomFreqDeg μ₀ = 1 := by simp [μ₀, monomFreqDeg_single_add_single_of_ne hne]
  exact hdeg ▸ le_freqDeg_of_mem_support hmem

/-- Coefficient of a pure coordinate power `(j, r₀)^p` in `symFreqPow d p (symVar i)`. -/
theorem coeff_symFreqPow_symVar_single {ι : Type*} {d p : ℕ} (hp : p ≠ 0)
    (i j : ι) (r₀ : Fin d) :
    (symFreqPow d p (symVar i)).coeff (Finsupp.single (j, r₀) p) =
      by classical exact if i = j then 1 else 0 := by
  classical
  rw [symFreqPow_symVar, MvPolynomial.coeff_sum]
  rcases eq_or_ne i j with rfl | hij
  · rw [ite_eq_left rfl, Finset.sum_eq_single r₀]
    · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro r _ hr
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
      intro heq
      have hv := congrArg (· (i, r₀)) heq
      simp only [Finsupp.single_eq_same] at hv
      rw [Finsupp.single_eq_of_ne (fun h ↦ hr (Prod.mk.inj h).2.symm)] at hv
      exact hp hv.symm
    · exact fun hr₀ ↦ absurd (Finset.mem_univ r₀) hr₀
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
    intro heq
    have hv := congrArg (· (j, r₀)) heq
    simp only [Finsupp.single_eq_same] at hv
    rw [Finsupp.single_eq_of_ne (fun h ↦ hij (Prod.mk.inj h).1.symm)] at hv
    exact hp hv.symm

/-- In positive spatial dimension `d > 0`, the pure power $k_i^\sigma$ of a symbolic frequency
generator has individual-frequency degree `σ`. -/
theorem freqDeg_symFreqPow_symVar {ι : Type*} {d : ℕ} (hd : 0 < d) (σ : ℕ) (i : ι) :
    freqDeg (symFreqPow d σ (symVar i)) = σ := by
  classical
  rcases eq_or_ne σ 0 with rfl | hσ
  · exact Nat.eq_zero_of_le_zero (freqDeg_symFreqPow_le d 0 (symVar i))
  · refine le_antisymm (freqDeg_symFreqPow_le d σ (symVar i)) ?_
    let r₀ : Fin d := ⟨0, hd⟩
    have hmem : Finsupp.single (i, r₀) σ ∈ (symFreqPow d σ (symVar i)).support := by
      rw [MvPolynomial.mem_support_iff, coeff_symFreqPow_symVar_single hσ i i r₀]
      simp
    simpa using le_freqDeg_of_mem_support hmem

/-- Top-degree homogeneous slice keeping those monomials `μ ∈ P.support` with
`monomFreqDeg μ = freqDeg P`. -/
noncomputable def topFreqSlice {ι : Type*} {d : ℕ} (P : FreqPoly ι d) : FreqPoly ι d :=
  ∑ μ ∈ P.support with monomFreqDeg μ = freqDeg P, MvPolynomial.monomial μ (P.coeff μ)

theorem topFreqSlice_def {ι : Type*} {d : ℕ} (P : FreqPoly ι d) :
    topFreqSlice P =
      ∑ μ ∈ P.support with monomFreqDeg μ = freqDeg P, MvPolynomial.monomial μ (P.coeff μ) := by rfl

@[simp, grind =]
theorem coeff_topFreqSlice {ι : Type*} {d : ℕ} (P : FreqPoly ι d) (ν : (ι × Fin d) →₀ ℕ) :
    (topFreqSlice P).coeff ν = if monomFreqDeg ν = freqDeg P then P.coeff ν else 0 := by
  classical
  rw [topFreqSlice_def, MvPolynomial.coeff_sum]
  by_cases hν : ν ∈ P.support ∧ monomFreqDeg ν = freqDeg P
  · rw [Finset.sum_eq_single ν]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl, ite_eq_left hν.2]
    · exact fun μ _ hμν ↦ by rw [MvPolynomial.coeff_monomial, ite_eq_right hμν]
    · exact fun hnot ↦ absurd (Finset.mem_filter.mpr hν) hnot
  · rw [Finset.sum_eq_zero]
    · split_ifs with hdeg
      · exact (MvPolynomial.notMem_support_iff.mp fun hm ↦ hν ⟨hm, hdeg⟩).symm
      · rfl
    · intro μ hμ
      rw [MvPolynomial.coeff_monomial, ite_eq_right]
      rintro rfl; exact hν (Finset.mem_filter.mp hμ)

@[simp]
theorem topFreqSlice_zero {ι : Type*} {d : ℕ} : topFreqSlice (0 : FreqPoly ι d) = 0 := by
  ext ν; simp

/-- When `1 ≤ freqDeg P`, the top-degree slice `topFreqSlice P` is nonzero. -/
theorem topFreqSlice_ne_zero_of_one_le_freqDeg {ι : Type*} {d : ℕ} {P : FreqPoly ι d}
    (h : 1 ≤ freqDeg P) : topFreqSlice P ≠ 0 := by
  have hne : P.support.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    simp [freqDeg_def, hempty] at h
  obtain ⟨μ, hμ, hdeg⟩ := Finset.exists_mem_eq_sup P.support hne monomFreqDeg
  rw [← freqDeg_def] at hdeg
  intro hzero
  have hc := congrArg (fun Q : FreqPoly ι d ↦ Q.coeff μ) hzero
  simp [hdeg, MvPolynomial.mem_support_iff.mp hμ] at hc

/-- Adding a polynomial of strictly smaller `freqDeg` leaves `topFreqSlice` unchanged. -/
theorem topFreqSlice_add_of_freqDeg_lt {ι : Type*} {d : ℕ} {P R : FreqPoly ι d}
    (hR : freqDeg R < freqDeg P) :
    topFreqSlice (P + R) = topFreqSlice P := by
  have hdeg : freqDeg (P + R) = freqDeg P := freqDeg_add_eq_left_of_lt hR
  ext ν
  rw [coeff_topFreqSlice, coeff_topFreqSlice, hdeg]
  split_ifs with hν
  · have hνR : R.coeff ν = 0 := MvPolynomial.notMem_support_iff.mp fun hm ↦ by
      have := le_freqDeg_of_mem_support hm; omega
    simp [hνR]
  · rfl


end Papers.arxiv_2511_07838
