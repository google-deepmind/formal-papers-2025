module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Hilbert-Space Operators for One-Dimensional Discrete-Time Quantum Walks

This file formalizes the Hilbert-space carrier `ℓ²(ℤ × ℤˣ, ℂ)` for one-dimensional discrete-time
quantum walks with chirality alphabet `ℤˣ ≃ {±1}`, the Pauli-X matrix `σ₁`, the homogeneous
rotation coin `exp(i θ σ₁)` and general `2 × 2` unitary coins `exp(i φ) Z_β exp(i θ σ₁) Z_α`,
unitary site-dependent and time-inhomogeneous walk operators `W = S ∘ C`, and the explicit two-step
amplitudes for the balanced coin `θ = π / 4`.

## Main declarations

* `Papers.«arxiv-2510.12038».unitsInt_cases`, `Papers.«arxiv-2510.12038».sum_unitsInt`:
  dichotomy `z = 1 ∨ z = -1` and two-point summation on `ℤˣ`.
* `Papers.«arxiv-2510.12038».StateSpace`: the complex Hilbert space `ℓ²(ℤ × ℤˣ, ℂ)`.
* `Papers.«arxiv-2510.12038».basisVec`: standard unit basis vectors `e_{x, z}` in `StateSpace`.
* `Papers.«arxiv-2510.12038».pauliX`, `Papers.«arxiv-2510.12038».rotationCoin`: Pauli-X matrix
  `σ₁` and rotation coin `exp(i θ σ₁)`.
* `Papers.«arxiv-2510.12038».phaseDiagCoin`, `Papers.«arxiv-2510.12038».generalCoin`: diagonal
  phase matrix `Z_ω` and general unitary coin `exp(i φ) Z_β exp(i θ σ₁) Z_α`.
* `Papers.«arxiv-2510.12038».coinOp`, `Papers.«arxiv-2510.12038».shiftOp`,
  `Papers.«arxiv-2510.12038».walkOp`, `Papers.«arxiv-2510.12038».rotWalkOp`: unitary coin, shift,
  site-dependent walk, and homogeneous rotation walk operators on `StateSpace`.
* `Papers.«arxiv-2510.12038».quantumWalk`, `Papers.«arxiv-2510.12038».rotQuantumWalk`,
  `Papers.«arxiv-2510.12038».timeInhomQuantumWalk`: discrete-time quantum walk iterates.
* `Papers.«arxiv-2510.12038».exampleInitState`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_exampleInitState_one`,
  `Papers.«arxiv-2510.12038».rotQuantumWalk_exampleInitState_two`: concrete normalized initial
  state and first two step amplitudes at `θ = π / 4`.

## Source correspondence

Formalizes Section 2.1–2.2 and coin carriers from Section 5.1 / 5.3 of `arXiv:2510.12038v2`:
* Section 2.1 (`Section2.tex`, lines 8–33): `StateSpace`, `basisVec`, `pauliX`, `rotationCoin`,
  `rotationCoin_eq_exp`.
* Section 2.2, Definition (`\label{eq: def2.1}`, lines 38–44): `coinOp`, `shiftOp`, `walkOp`,
  `quantumWalk`, `coinOp_unitary`, `shiftOp_unitary`, `walkOp_unitary`.
* Section 2.2, Example (`\label{ex: QWex2}` and `\label{fig: quantum_walk_exmple}`, lines 128–228):
  `exampleInitState`, `norm_exampleInitState`, `rotQuantumWalk_exampleInitState_one`,
  `rotQuantumWalk_exampleInitState_two`.
* Section 2.3, Remark (`Section2.tex`, lines 261–263): `rotationCoin_periodic`.
* Section 5.1 (`\label{eqns: general_coin_defn}`, lines 8–29) and Section 5.3 (lines 210–215):
  `phaseDiagCoin`, `generalCoin`, `generalCoin_mem_unitaryGroup`, `timeInhomQuantumWalk`.

-/

public section

open scoped NNReal ENNReal Nat ComplexConjugate Matrix

namespace Papers.arxiv_2510_12038

/-! ### Chirality alphabet `ℤˣ` and Hilbert space `ℓ²(ℤ × ℤˣ)` -/

/-- Every integer unit is `1` or `-1`. -/
theorem unitsInt_cases (z : ℤˣ) : z = 1 ∨ z = -1 :=
  Int.units_eq_one_or z

/-- The integer coercion of every unit in `ℤˣ` has square `1`. -/
@[simp]
theorem unitsInt_coe_sq (z : ℤˣ) : (z : ℤ) ^ 2 = 1 := by
  rcases unitsInt_cases z with rfl | rfl <;> norm_num

/-- Coercing `(-1 : ℤˣ) ^ k` to `ℤ` yields `(-1 : ℤ) ^ k`. -/
@[simp]
theorem neg_one_pow_unitsInt (k : ℕ) : (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [pow_succ, ih]

/-- Summation over the chirality alphabet `ℤˣ` expands into the values at `1` and `-1`. -/
theorem sum_unitsInt {M : Type*} [AddCommMonoid M] (f : ℤˣ → M) :
    ∑ z : ℤˣ, f z = f 1 + f (-1) := by
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by
    ext z; simp [unitsInt_cases z]
  rw [huniv, Finset.sum_pair (by decide)]

/-- The state space `ℓ²(ℤ × ℤˣ, ℂ)` of a one-dimensional discrete-time quantum walk. -/
abbrev StateSpace : Type := lp (fun _ : ℤ × ℤˣ ↦ ℂ) 2

/-- The standard basis vector `e_{x, z}` in `StateSpace` supported at `(x, z)` with value `1`. -/
noncomputable def basisVec (x : ℤ) (z : ℤˣ) : StateSpace := lp.single 2 (x, z) (1 : ℂ)

theorem basisVec_def (x : ℤ) (z : ℤˣ) : basisVec x z = lp.single 2 (x, z) (1 : ℂ) := by rfl

@[simp]
theorem basisVec_apply_self (x : ℤ) (z : ℤˣ) : basisVec x z (x, z) = 1 := by simp [basisVec]

@[simp]
theorem basisVec_apply_of_ne {x y : ℤ} {z w : ℤˣ} (h : (y, w) ≠ (x, z)) :
    basisVec x z (y, w) = 0 := by simp [basisVec, Pi.single_eq_of_ne h]

/-- Evaluation of `basisVec x z` at an arbitrary lattice-chirality pair `(y, w)`. -/
theorem basisVec_apply (x y : ℤ) (z w : ℤˣ) :
    basisVec x z (y, w) = if (y, w) = (x, z) then 1 else 0 := by
  split_ifs with h
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact basisVec_apply_self y w
  · exact basisVec_apply_of_ne h

/-- Every standard basis vector `basisVec x z` has unit `ℓ²` norm. -/
@[simp]
theorem norm_basisVec (x : ℤ) (z : ℤˣ) : ‖basisVec x z‖ = 1 := by simp [basisVec, lp.norm_single]

/-- Squared norms of coordinates of any state in `StateSpace` are summable over `ℤ × ℤˣ`. -/
theorem summable_norm_sq_state (ψ : StateSpace) : Summable fun p : ℤ × ℤˣ ↦ ‖ψ p‖ ^ 2 := by
  simpa using (lp.memℓp ψ).summable (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)

/-- Squared `ℓ²` norm of `ψ : StateSpace` equals the sum of squared coordinate norms. -/
theorem norm_sq_eq_tsum_state (ψ : StateSpace) : ‖ψ‖ ^ 2 = ∑' p : ℤ × ℤˣ, ‖ψ p‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ψ

/-- Every coordinate amplitude of `ψ : StateSpace` has norm bounded by `‖ψ‖`. -/
theorem norm_apply_le_norm_state (ψ : StateSpace) (p : ℤ × ℤˣ) : ‖ψ p‖ ≤ ‖ψ‖ :=
  lp.norm_apply_le_norm (by norm_num) ψ p

/-! ### Pauli-X matrix, rotation coin, and general `2 × 2` unitary coins -/

/-- The Pauli-X matrix `σ₁` indexed by the chirality alphabet `ℤˣ`. -/
def pauliX : Matrix ℤˣ ℤˣ ℂ := Matrix.of fun z w ↦ if z = -w then 1 else 0

theorem pauliX_def : pauliX = Matrix.of fun z w ↦ if z = -w then 1 else 0 := by rfl

@[simp]
theorem pauliX_apply (z w : ℤˣ) : pauliX z w = if z = -w then 1 else 0 := by rfl

/-- The Pauli-X matrix is an involution: `σ₁ * σ₁ = 1`. -/
@[simp]
theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext z w
  rw [Matrix.mul_apply, sum_unitsInt, Matrix.one_apply]
  rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases w with rfl | rfl <;>
    simp [pauliX]

private lemma pauliX_pow_even (k : ℕ) : pauliX ^ (2 * k) = 1 := by
  rw [pow_mul, sq, pauliX_sq, one_pow]

private lemma pauliX_pow_odd (k : ℕ) : pauliX ^ (2 * k + 1) = pauliX := by
  rw [pow_succ, pauliX_pow_even, one_mul]

/-- The homogeneous `2 × 2` rotation coin matrix `exp(i θ σ₁)` indexed by `ℤˣ`. -/
noncomputable def rotationCoin (θ : ℝ) : Matrix ℤˣ ℤˣ ℂ :=
  Matrix.of fun z w ↦ if z = w then (Real.cos θ : ℂ) else Complex.I * Real.sin θ

theorem rotationCoin_def (θ : ℝ) :
    rotationCoin θ =
      Matrix.of fun z w ↦ if z = w then (Real.cos θ : ℂ) else Complex.I * Real.sin θ := by rfl

theorem rotationCoin_apply (θ : ℝ) (z w : ℤˣ) :
    rotationCoin θ z w = if z = w then (Real.cos θ : ℂ) else Complex.I * Real.sin θ := by
  rfl

@[simp]
theorem rotationCoin_apply_self (θ : ℝ) (z : ℤˣ) :
    rotationCoin θ z z = (Real.cos θ : ℂ) := by
  simp [rotationCoin]

@[simp]
theorem rotationCoin_apply_neg (θ : ℝ) (z : ℤˣ) :
    rotationCoin θ z (-z) = Complex.I * Real.sin θ := by
  have hne : z ≠ -z := by rcases unitsInt_cases z with rfl | rfl <;> decide
  simp [rotationCoin, hne]

/-- The rotation coin equals the matrix exponential `exp((i θ) • σ₁)`. -/
theorem rotationCoin_eq_exp (θ : ℝ) :
    rotationCoin θ = NormedSpace.exp ((Complex.I * θ : ℂ) • pauliX) := by
  rw [NormedSpace.exp_eq_tsum ℂ]
  dsimp only
  have hterm :
      (fun n : ℕ ↦ ((n ! : ℂ)⁻¹) • (((Complex.I * θ : ℂ) • pauliX) ^ n)) =
      fun n : ℕ ↦ (((Complex.I * θ : ℂ) ^ n / (n ! : ℂ)) • (pauliX ^ n)) := by
    ext n z w; simp [smul_pow, div_eq_inv_mul, mul_assoc]
  rw [hterm]
  have hsum_even :
      HasSum (fun k : ℕ ↦ ((Complex.I * θ : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)))
        (Real.cos θ : ℂ) := by
    rw [Complex.ofReal_cos]
    convert Complex.hasSum_cos (θ : ℂ) using 1
    ext k; rw [mul_pow, pow_mul, Complex.I_sq]
  have hsum_odd :
      HasSum (fun k : ℕ ↦ ((Complex.I * θ : ℂ) ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)))
        (Complex.I * Real.sin θ) := by
    rw [Complex.ofReal_sin]
    convert (Complex.hasSum_sin (θ : ℂ)).mul_left Complex.I using 1
    ext k; rw [pow_succ, mul_pow, pow_mul, Complex.I_sq]; ring
  have h_even_mat :
      HasSum (fun k : ℕ ↦
          ((Complex.I * θ : ℂ) ^ (2 * k) / ((2 * k)! : ℂ)) • (pauliX ^ (2 * k)))
        ((Real.cos θ : ℂ) • (1 : Matrix ℤˣ ℤˣ ℂ)) := by
    simp_rw [pauliX_pow_even]; exact hsum_even.smul_const _
  have h_odd_mat :
      HasSum (fun k : ℕ ↦
          ((Complex.I * θ : ℂ) ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) • (pauliX ^ (2 * k + 1)))
        ((Complex.I * Real.sin θ : ℂ) • pauliX) := by
    simp_rw [pauliX_pow_odd]; exact hsum_odd.smul_const pauliX
  rw [(HasSum.even_add_odd h_even_mat h_odd_mat).tsum_eq]
  ext z w
  rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases w with rfl | rfl <;>
    simp [rotationCoin, pauliX]

/-- Every rotation coin matrix belongs to `Matrix.unitaryGroup ℤˣ ℂ`. -/
theorem rotationCoin_mem_unitaryGroup (θ : ℝ) :
    rotationCoin θ ∈ Matrix.unitaryGroup ℤˣ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext z w
  rw [Matrix.mul_apply, sum_unitsInt, Matrix.one_apply]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases w with rfl | rfl <;>
    simp only [rotationCoin, Matrix.of_apply, Matrix.star_apply, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, ↓reduceIte,
      show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide]
  · linear_combination hcs - ((Real.sin θ : ℂ) ^ 2) * hI2
  · ring
  · ring
  · linear_combination hcs - ((Real.sin θ : ℂ) ^ 2) * hI2

/-- The rotation coin bundled as an element of `Matrix.unitaryGroup ℤˣ ℂ`. -/
noncomputable def rotationCoinUnitary (θ : ℝ) : Matrix.unitaryGroup ℤˣ ℂ :=
  ⟨rotationCoin θ, rotationCoin_mem_unitaryGroup θ⟩

@[simp]
theorem rotationCoinUnitary_coe (θ : ℝ) :
    ((rotationCoinUnitary θ : Matrix.unitaryGroup ℤˣ ℂ) : Matrix ℤˣ ℤˣ ℂ) = rotationCoin θ := by
  rfl

/-- The rotation coin is `2π`-periodic in `θ`. -/
theorem rotationCoin_periodic (θ : ℝ) :
    rotationCoin (θ + 2 * Real.pi) = rotationCoin θ := by
  ext z w
  simp [rotationCoin, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Diagonal chirality phase matrix `Z_ω = diag(ω, ω⁻¹)` indexed by `ℤˣ`. -/
noncomputable def phaseDiagCoin (ω : ℂ) : Matrix ℤˣ ℤˣ ℂ :=
  Matrix.of fun z w : ℤˣ ↦ if z = w then ω ^ (z : ℤ) else 0

theorem phaseDiagCoin_def (ω : ℂ) :
    phaseDiagCoin ω = Matrix.of fun z w : ℤˣ ↦ if z = w then ω ^ (z : ℤ) else 0 := by rfl

@[simp]
theorem phaseDiagCoin_apply (ω : ℂ) (z w : ℤˣ) :
    phaseDiagCoin ω z w = if z = w then ω ^ (z : ℤ) else 0 := by rfl

/-- When `‖ω‖ = 1`, the diagonal matrix `phaseDiagCoin ω` is unitary. -/
theorem phaseDiagCoin_mem_unitaryGroup {ω : ℂ} (hω : ‖ω‖ = 1) :
    phaseDiagCoin ω ∈ Matrix.unitaryGroup ℤˣ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext z w
  rw [Matrix.mul_apply, sum_unitsInt, Matrix.one_apply]
  have hmul : ω * conj ω = 1 := by
    rw [Complex.mul_conj', hω]; norm_num
  have hne : ω ≠ 0 := by intro h0; simp [h0] at hω
  have hconj_ne : conj ω ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hmul; exact zero_ne_one hmul
  rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases w with rfl | rfl <;>
    simp only [phaseDiagCoin_apply, Matrix.star_apply, Complex.star_def,
      ↓reduceIte, show (1 : ℤˣ) ≠ -1 by decide, show (-1 : ℤˣ) ≠ 1 by decide,
      Units.val_one, Units.val_neg, zpow_one, zpow_neg_one, map_inv₀, map_zero, mul_zero,
      zero_mul, add_zero, zero_add]
  · exact hmul
  · field_simp [hne, hconj_ne]; exact hmul.symm

/-- General `2 × 2` unitary coin `exp(i ϕ) Z_β exp(i θ σ₁) Z_α` indexed by `ℤˣ`. -/
noncomputable def generalCoin (ϕ : ℝ) (β α : ℂ) (θ : ℝ) : Matrix ℤˣ ℤˣ ℂ :=
  Complex.exp (Complex.I * (ϕ : ℂ)) • (phaseDiagCoin β * rotationCoin θ * phaseDiagCoin α)

theorem generalCoin_def (ϕ : ℝ) (β α : ℂ) (θ : ℝ) :
    generalCoin ϕ β α θ =
      Complex.exp (Complex.I * (ϕ : ℂ)) • (phaseDiagCoin β * rotationCoin θ * phaseDiagCoin α) := by
  rfl

/-- Explicit matrix entries of `generalCoin ϕ β α θ`. -/
@[simp]
theorem generalCoin_apply (ϕ : ℝ) (β α : ℂ) (θ : ℝ) (z w : ℤˣ) :
    generalCoin ϕ β α θ z w =
      Complex.exp (Complex.I * (ϕ : ℂ)) * β ^ (z : ℤ) * rotationCoin θ z w * α ^ (w : ℤ) := by
  rw [generalCoin_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, sum_unitsInt]
  rcases unitsInt_cases w with rfl | rfl
  · simp only [phaseDiagCoin_apply, ↓reduceIte, show (-1 : ℤˣ) ≠ 1 by decide, mul_zero, add_zero,
      Matrix.mul_apply, sum_unitsInt]
    rcases unitsInt_cases z with rfl | rfl <;> simp [mul_assoc]
  · simp only [phaseDiagCoin_apply, ↓reduceIte, show (1 : ℤˣ) ≠ -1 by decide, mul_zero, zero_add,
      Matrix.mul_apply, sum_unitsInt]
    rcases unitsInt_cases z with rfl | rfl <;> simp [mul_assoc]

/-- Specializing `(ϕ, β, α) = (0, 1, 1)` recovers `rotationCoin θ`. -/
@[simp]
theorem generalCoin_zero_one_one (θ : ℝ) : generalCoin 0 1 1 θ = rotationCoin θ := by
  ext z w; simp

/-- When `‖β‖ = 1` and `‖α‖ = 1`, `generalCoin ϕ β α θ` is unitary. -/
theorem generalCoin_mem_unitaryGroup (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) :
    generalCoin ϕ β α θ ∈ Matrix.unitaryGroup ℤˣ ℂ := by
  have hprod : phaseDiagCoin β * rotationCoin θ * phaseDiagCoin α ∈ Matrix.unitaryGroup ℤˣ ℂ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (phaseDiagCoin_mem_unitaryGroup hβ) (rotationCoin_mem_unitaryGroup θ))
      (phaseDiagCoin_mem_unitaryGroup hα)
  rw [Matrix.mem_unitaryGroup_iff] at hprod ⊢
  rw [generalCoin_def, star_smul, smul_mul_smul_comm, hprod]
  have hexp : Complex.exp (Complex.I * (ϕ : ℂ)) * star (Complex.exp (Complex.I * (ϕ : ℂ))) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
    simp [add_neg_cancel]
  rw [hexp, one_smul]

/-- Bundled general unitary coin in `Matrix.unitaryGroup ℤˣ ℂ`. -/
noncomputable def generalCoinUnitary (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) :
    Matrix.unitaryGroup ℤˣ ℂ :=
  ⟨generalCoin ϕ β α θ, generalCoin_mem_unitaryGroup ϕ hβ hα θ⟩

@[simp]
theorem generalCoinUnitary_coe (ϕ : ℝ) {β α : ℂ} (hβ : ‖β‖ = 1) (hα : ‖α‖ = 1) (θ : ℝ) :
    ((generalCoinUnitary ϕ hβ hα θ : Matrix.unitaryGroup ℤˣ ℂ) : Matrix ℤˣ ℤˣ ℂ) =
      generalCoin ϕ β α θ := by
  rfl

/-! ### Coin, shift, and walk operators -/

private lemma unitary_col_norm_sq_eq (U : Matrix.unitaryGroup ℤˣ ℂ) (v : ℤˣ → ℂ) :
    ∑ z : ℤˣ, ‖∑ w : ℤˣ, U.1 z w * v w‖ ^ 2 = ∑ w : ℤˣ, ‖v w‖ ^ 2 := by
  have hcast :
      ((∑ z : ℤˣ, ‖∑ w : ℤˣ, U.1 z w * v w‖ ^ 2 : ℝ) : ℂ) =
      ((∑ w : ℤˣ, ‖v w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    simp_rw [← Complex.mul_conj', map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ z : ℤˣ, ∑ w₁ : ℤˣ, ∑ w₂ : ℤˣ,
          U.1 z w₁ * v w₁ * (conj (U.1 z w₂) * conj (v w₂))
        = ∑ w₁ : ℤˣ, ∑ w₂ : ℤˣ,
            (∑ z : ℤˣ, (star U.1) w₂ z * U.1 z w₁) * (v w₁ * conj (v w₂)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w₂ _ ↦ ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun z _ ↦ by
              simp only [Matrix.star_apply, Complex.star_def]; ring
      _ = ∑ w₁ : ℤˣ, ∑ w₂ : ℤˣ,
            (1 : Matrix ℤˣ ℤˣ ℂ) w₂ w₁ * (v w₁ * conj (v w₂)) :=
            Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ by
              have hU := congr_arg (fun M : Matrix ℤˣ ℤˣ ℂ ↦ M w₂ w₁) U.2.1
              simpa [Matrix.mul_apply] using congr_arg (· * (v w₁ * conj (v w₂))) hU
      _ = ∑ w : ℤˣ, v w * conj (v w) :=
            Finset.sum_congr rfl fun w₁ _ ↦ by
              simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
                Finset.mem_univ, ↓reduceIte]
  exact_mod_cast hcast

private noncomputable def coinFun (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) :
    ℤ × ℤˣ → ℂ :=
  fun p ↦ ∑ w : ℤˣ, (C p.1).1 p.2 w * ψ (p.1, w)

private lemma memℓp_coinFun (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) :
    Memℓp (coinFun C ψ) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  have hfiber : Summable fun x : ℤ ↦ ∑ z : ℤˣ, ‖ψ (x, z)‖ ^ 2 :=
    ((summable_prod_of_nonneg (f := fun p : ℤ × ℤˣ ↦ ‖ψ p‖ ^ 2)
      (fun _ ↦ sq_nonneg _)).mp (summable_norm_sq_state ψ)).2.congr fun x ↦ tsum_fintype _
  have hfiber' : Summable fun x : ℤ ↦ ∑' z : ℤˣ, ‖coinFun C ψ (x, z)‖ ^ 2 :=
    hfiber.congr fun x ↦ by rw [tsum_fintype]; exact (unitary_col_norm_sq_eq (C x) _).symm
  exact (summable_prod_of_nonneg (f := fun p : ℤ × ℤˣ ↦ ‖coinFun C ψ p‖ ^ 2)
    (fun _ ↦ sq_nonneg _)).mpr ⟨fun _ ↦ (hasSum_fintype _).summable, hfiber'⟩

private lemma norm_coinFun (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) :
    ‖(⟨coinFun C ψ, memℓp_coinFun C ψ⟩ : StateSpace)‖ = ‖ψ‖ := by
  have hsq : ‖(⟨coinFun C ψ, memℓp_coinFun C ψ⟩ : StateSpace)‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum_state, norm_sq_eq_tsum_state,
      (summable_norm_sq_state ⟨coinFun C ψ, memℓp_coinFun C ψ⟩).tsum_prod'
        (fun _ ↦ (hasSum_fintype _).summable),
      (summable_norm_sq_state ψ).tsum_prod' (fun _ ↦ (hasSum_fintype _).summable)]
    exact tsum_congr fun x ↦ by
      rw [tsum_fintype, tsum_fintype]
      exact unitary_col_norm_sq_eq (C x) (fun w ↦ ψ (x, w))
  have hnn1 : 0 ≤ ‖(⟨coinFun C ψ, memℓp_coinFun C ψ⟩ : StateSpace)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

private lemma coinFun_cancel {A B : Matrix ℤˣ ℤˣ ℂ} (hAB : A * B = 1) (v : ℤˣ → ℂ) (z : ℤˣ) :
    ∑ w : ℤˣ, A z w * (∑ u : ℤˣ, B w u * v u) = v z := by
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have hmul : ∀ u : ℤˣ, ∑ w : ℤˣ, A z w * B w u = (1 : Matrix ℤˣ ℤˣ ℂ) z u := fun u ↦ by
    simpa [Matrix.mul_apply] using congr_arg (fun M : Matrix ℤˣ ℤˣ ℂ ↦ M z u) hAB
  simp_rw [← Finset.sum_mul, hmul, Matrix.one_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- The site-dependent coin operator bundled as a linear isometric equivalence on `StateSpace`. -/
noncomputable def coinEquiv (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) :
    StateSpace ≃ₗᵢ[ℂ] StateSpace where
  toFun ψ := ⟨coinFun C ψ, memℓp_coinFun C ψ⟩
  invFun ψ := ⟨coinFun (fun x ↦ star (C x)) ψ, memℓp_coinFun (fun x ↦ star (C x)) ψ⟩
  map_add' := fun ψ₁ ψ₂ ↦ by
    ext ⟨x, z⟩
    simp only [lp.coeFn_add, Pi.add_apply, coinFun, mul_add, Finset.sum_add_distrib]
  map_smul' := fun c ψ ↦ by
    ext ⟨x, z⟩
    simp only [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      coinFun, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  left_inv := fun ψ ↦ by
    ext ⟨x, z⟩
    exact coinFun_cancel (C x).2.1 (fun u ↦ ψ (x, u)) z
  right_inv := fun ψ ↦ by
    ext ⟨x, z⟩
    exact coinFun_cancel (C x).2.2 (fun u ↦ ψ (x, u)) z
  norm_map' := norm_coinFun C

/-- The site-dependent unitary coin operator `C = ∑_x e_x e_x^* ⊗ C_x` on `StateSpace`. -/
noncomputable def coinOp (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) : StateSpace →L[ℂ] StateSpace :=
  (coinEquiv C : StateSpace →L[ℂ] StateSpace)

theorem coinOp_def (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) :
    coinOp C = (coinEquiv C : StateSpace →L[ℂ] StateSpace) := by rfl

@[simp]
theorem coinOp_apply (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    coinOp C ψ (x, z) = ∑ w : ℤˣ, (C x).1 z w * ψ (x, w) := by
  rfl

/-- The coin operator is norm-preserving. -/
@[simp]
theorem norm_coinOp (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) :
    ‖coinOp C ψ‖ = ‖ψ‖ :=
  (coinEquiv C).norm_map ψ

/-- Action of the coin operator on a standard basis vector. -/
theorem coinOp_basisVec (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (x : ℤ) (z : ℤˣ) :
    coinOp C (basisVec x z) = ∑ w : ℤˣ, (C x).1 w z • basisVec x w := by
  ext ⟨y, u⟩
  rw [coinOp_apply, sum_unitsInt, sum_unitsInt]
  simp only [lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    basisVec_apply]
  by_cases hy : y = x
  · subst hy
    rcases unitsInt_cases z with rfl | rfl <;> rcases unitsInt_cases u with rfl | rfl <;> simp
  · simp [hy]

/-- The coin operator is unitary in `StateSpace →L[ℂ] StateSpace`. -/
theorem coinOp_unitary (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) :
    coinOp C ∈ unitary (StateSpace →L[ℂ] StateSpace) :=
  (Unitary.linearIsometryEquiv.symm (coinEquiv C)).2

/-- `coinOp C` composed with its adjoint is the identity. -/
theorem coinOp_comp_star (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) :
    coinOp C ∘L star (coinOp C) = ContinuousLinearMap.id ℂ StateSpace :=
  (coinOp_unitary C).2

/-- The adjoint of `coinOp C` composed with `coinOp C` is the identity. -/
theorem star_comp_coinOp (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) :
    star (coinOp C) ∘L coinOp C = ContinuousLinearMap.id ℂ StateSpace :=
  (coinOp_unitary C).1

private def shiftIndexEquiv : ℤ × ℤˣ ≃ ℤ × ℤˣ where
  toFun p := (p.1 - (p.2 : ℤ), p.2)
  invFun p := (p.1 + (p.2 : ℤ), p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp

private lemma memℓp_comp_equiv (e : ℤ × ℤˣ ≃ ℤ × ℤˣ) (ψ : StateSpace) :
    Memℓp (fun p : ℤ × ℤˣ ↦ ψ (e p)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact (summable_norm_sq_state ψ).comp_injective e.injective

private lemma norm_shiftFun (ψ : StateSpace) :
    ‖(⟨fun p ↦ ψ (shiftIndexEquiv p), memℓp_comp_equiv shiftIndexEquiv ψ⟩ : StateSpace)‖ = ‖ψ‖ := by
  have hsq :
      ‖(⟨fun p ↦ ψ (shiftIndexEquiv p), memℓp_comp_equiv shiftIndexEquiv ψ⟩ : StateSpace)‖ ^ 2 =
      ‖ψ‖ ^ 2 := by
    rw [norm_sq_eq_tsum_state, norm_sq_eq_tsum_state]
    exact shiftIndexEquiv.tsum_eq fun p ↦ ‖ψ p‖ ^ 2
  have hnn1 : 0 ≤ ‖(⟨fun p ↦ ψ (shiftIndexEquiv p),
    memℓp_comp_equiv shiftIndexEquiv ψ⟩ : StateSpace)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖ψ‖ := norm_nonneg _
  nlinarith

/-- The conditional shift operator bundled as a linear isometric equivalence on `StateSpace`. -/
noncomputable def shiftEquiv : StateSpace ≃ₗᵢ[ℂ] StateSpace where
  toFun ψ := ⟨fun p ↦ ψ (shiftIndexEquiv p), memℓp_comp_equiv shiftIndexEquiv ψ⟩
  invFun ψ := ⟨fun p ↦ ψ (shiftIndexEquiv.symm p), memℓp_comp_equiv shiftIndexEquiv.symm ψ⟩
  map_add' := fun _ _ ↦ by ext p; rfl
  map_smul' := fun _ _ ↦ by ext p; rfl
  left_inv := fun ψ ↦ by ext p; simp [shiftIndexEquiv]
  right_inv := fun ψ ↦ by ext p; simp [shiftIndexEquiv]
  norm_map' := norm_shiftFun

/-- The conditional shift operator `S` on `StateSpace`, acting by `S e_{x, z} = e_{x + z, z}`. -/
noncomputable def shiftOp : StateSpace →L[ℂ] StateSpace :=
  (shiftEquiv : StateSpace →L[ℂ] StateSpace)

theorem shiftOp_def : shiftOp = (shiftEquiv : StateSpace →L[ℂ] StateSpace) := by rfl

@[simp]
theorem shiftOp_apply (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    shiftOp ψ (x, z) = ψ (x - (z : ℤ), z) := by
  rfl

/-- Action of the shift operator on a standard basis vector: `S e_{x, z} = e_{x + z, z}`. -/
@[simp]
theorem shiftOp_basisVec (x : ℤ) (z : ℤˣ) :
    shiftOp (basisVec x z) = basisVec (x + (z : ℤ)) z := by
  ext ⟨y, w⟩
  rw [shiftOp_apply, basisVec_apply, basisVec_apply]
  have hiff : (y - (w : ℤ), w) = (x, z) ↔ (y, w) = (x + (z : ℤ), z) := by
    constructor <;> (intro h; rcases Prod.mk.inj h with ⟨h1, rfl⟩; exact Prod.ext (by omega) rfl)
  simp [hiff]

/-- The shift operator is norm-preserving. -/
@[simp]
theorem norm_shiftOp (ψ : StateSpace) : ‖shiftOp ψ‖ = ‖ψ‖ :=
  shiftEquiv.norm_map ψ

/-- The shift operator is unitary in `StateSpace →L[ℂ] StateSpace`. -/
theorem shiftOp_unitary : shiftOp ∈ unitary (StateSpace →L[ℂ] StateSpace) :=
  (Unitary.linearIsometryEquiv.symm shiftEquiv).2

/-- `shiftOp` composed with its adjoint is the identity. -/
theorem shiftOp_comp_star : shiftOp ∘L star shiftOp = ContinuousLinearMap.id ℂ StateSpace :=
  shiftOp_unitary.2

/-- The adjoint of `shiftOp` composed with `shiftOp` is the identity. -/
theorem star_comp_shiftOp : star shiftOp ∘L shiftOp = ContinuousLinearMap.id ℂ StateSpace :=
  shiftOp_unitary.1

/-- The one-step discrete-time quantum walk operator `W = S ∘ C` for site-dependent coins `C`. -/
noncomputable def walkOp (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) : StateSpace →L[ℂ] StateSpace :=
  shiftOp.comp (coinOp C)

theorem walkOp_def (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) : walkOp C = shiftOp.comp (coinOp C) := by
  rfl

@[simp]
theorem walkOp_apply (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    walkOp C ψ (x, z) = ∑ w : ℤˣ, (C (x - (z : ℤ))).1 z w * ψ (x - (z : ℤ), w) := by
  rw [walkOp_def, ContinuousLinearMap.comp_apply, shiftOp_apply, coinOp_apply]

/-- The walk operator is norm-preserving. -/
@[simp]
theorem norm_walkOp (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) :
    ‖walkOp C ψ‖ = ‖ψ‖ := by
  rw [walkOp_def, ContinuousLinearMap.comp_apply, norm_shiftOp, norm_coinOp]

/-- The walk operator `W = S ∘ C` is unitary. -/
theorem walkOp_unitary (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) :
    walkOp C ∈ unitary (StateSpace →L[ℂ] StateSpace) :=
  Submonoid.mul_mem _ shiftOp_unitary (coinOp_unitary C)

/-- The homogeneous walk operator with constant unitary coin `U`. -/
noncomputable def homWalkOp (U : Matrix.unitaryGroup ℤˣ ℂ) : StateSpace →L[ℂ] StateSpace :=
  walkOp (fun _ ↦ U)

theorem homWalkOp_def (U : Matrix.unitaryGroup ℤˣ ℂ) : homWalkOp U = walkOp (fun _ ↦ U) := by rfl

@[simp]
theorem homWalkOp_apply (U : Matrix.unitaryGroup ℤˣ ℂ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    homWalkOp U ψ (x, z) = ∑ w : ℤˣ, U.1 z w * ψ (x - (z : ℤ), w) := by
  rw [homWalkOp_def, walkOp_apply]

/-- The homogeneous rotation quantum walk operator with coin `exp(i θ σ₁)`. -/
noncomputable def rotWalkOp (θ : ℝ) : StateSpace →L[ℂ] StateSpace :=
  homWalkOp (rotationCoinUnitary θ)

theorem rotWalkOp_def (θ : ℝ) : rotWalkOp θ = homWalkOp (rotationCoinUnitary θ) := by rfl

@[simp]
theorem rotWalkOp_apply (θ : ℝ) (ψ : StateSpace) (x : ℤ) (z : ℤˣ) :
    rotWalkOp θ ψ (x, z) =
      (Real.cos θ : ℂ) * ψ (x - (z : ℤ), z) +
      Complex.I * (Real.sin θ : ℂ) * ψ (x - (z : ℤ), -z) := by
  rw [rotWalkOp_def, homWalkOp_apply, rotationCoinUnitary_coe, sum_unitsInt]
  rcases unitsInt_cases z with rfl | rfl
  · simp [rotationCoin]
  · simp [rotationCoin]; ring

/-- The `n`-th state `ψ_n = W^n ψ₀` of a discrete-time quantum walk with site-dependent coins. -/
noncomputable def quantumWalk (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) (n : ℕ) :
    StateSpace :=
  (walkOp C)^[n] ψ₀

theorem quantumWalk_def (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) (n : ℕ) :
    quantumWalk C ψ₀ n = (walkOp C)^[n] ψ₀ := by rfl

@[simp]
theorem quantumWalk_zero (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) :
    quantumWalk C ψ₀ 0 = ψ₀ := by rfl

@[simp]
theorem quantumWalk_succ (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) (n : ℕ) :
    quantumWalk C ψ₀ (n + 1) = walkOp C (quantumWalk C ψ₀ n) :=
  Function.iterate_succ_apply' (walkOp C) n ψ₀

/-- The `n`-th state of the homogeneous rotation quantum walk with angle `θ`. -/
noncomputable def rotQuantumWalk (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) : StateSpace :=
  (rotWalkOp θ)^[n] ψ₀

theorem rotQuantumWalk_def (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    rotQuantumWalk θ ψ₀ n = (rotWalkOp θ)^[n] ψ₀ := by rfl

@[simp]
theorem rotQuantumWalk_zero (θ : ℝ) (ψ₀ : StateSpace) : rotQuantumWalk θ ψ₀ 0 = ψ₀ := by rfl

@[simp]
theorem rotQuantumWalk_succ (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    rotQuantumWalk θ ψ₀ (n + 1) = rotWalkOp θ (rotQuantumWalk θ ψ₀ n) :=
  Function.iterate_succ_apply' (rotWalkOp θ) n ψ₀

/-- `rotQuantumWalk` coincides with `quantumWalk` for constant coin `rotationCoinUnitary θ`. -/
theorem rotQuantumWalk_eq_quantumWalk (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    rotQuantumWalk θ ψ₀ n = quantumWalk (fun _ ↦ rotationCoinUnitary θ) ψ₀ n := by rfl

/-- Unitarity preserves the `ℓ²` norm of `quantumWalk` at every step. -/
@[simp]
theorem norm_quantumWalk (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖quantumWalk C ψ₀ n‖ = ‖ψ₀‖ := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- Unitarity preserves the `ℓ²` norm of `rotQuantumWalk` at every step. -/
@[simp]
theorem norm_rotQuantumWalk (θ : ℝ) (ψ₀ : StateSpace) (n : ℕ) :
    ‖rotQuantumWalk θ ψ₀ n‖ = ‖ψ₀‖ :=
  norm_quantumWalk (fun _ ↦ rotationCoinUnitary θ) ψ₀ n

/-- At every step `n`, the squared moduli of `quantumWalk C ψ₀ n` are summable. -/
theorem summable_norm_sq_quantumWalk (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ)
    (ψ₀ : StateSpace) (n : ℕ) :
    Summable fun p : ℤ × ℤˣ ↦ ‖quantumWalk C ψ₀ n p‖ ^ 2 :=
  summable_norm_sq_state (quantumWalk C ψ₀ n)

/-- Time-inhomogeneous discrete-time quantum walk with step-dependent coins `C : ℕ → ℤ → U(ℤˣ)`,
evolving via `ψ_0 = ψ₀` and `ψ_{n + 1} = walkOp (C n) ψ_n`. -/
noncomputable def timeInhomQuantumWalk (C : ℕ → ℤ → Matrix.unitaryGroup ℤˣ ℂ)
    (ψ₀ : StateSpace) : ℕ → StateSpace
  | 0 => ψ₀
  | n + 1 => walkOp (C n) (timeInhomQuantumWalk C ψ₀ n)

@[simp]
theorem timeInhomQuantumWalk_zero (C : ℕ → ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) :
    timeInhomQuantumWalk C ψ₀ 0 = ψ₀ := by rfl

@[simp]
theorem timeInhomQuantumWalk_succ (C : ℕ → ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace)
    (n : ℕ) :
    timeInhomQuantumWalk C ψ₀ (n + 1) = walkOp (C n) (timeInhomQuantumWalk C ψ₀ n) := by rfl

/-- Time-inhomogeneous quantum walks preserve the `ℓ²` norm at every step. -/
@[simp]
theorem norm_timeInhomQuantumWalk (C : ℕ → ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace)
    (n : ℕ) :
    ‖timeInhomQuantumWalk C ψ₀ n‖ = ‖ψ₀‖ := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-- Time-independent coin families reduce `timeInhomQuantumWalk` to `quantumWalk`. -/
theorem timeInhomQuantumWalk_const (C : ℤ → Matrix.unitaryGroup ℤˣ ℂ) (ψ₀ : StateSpace) (n : ℕ) :
    timeInhomQuantumWalk (fun _ ↦ C) ψ₀ n = quantumWalk C ψ₀ n := by
  induction n with | zero => simp | succ n ih => simp [ih]

/-! ### Balanced-coin concrete two-step example (`θ = π / 4`) -/

/-- The normalized initial state supported at `x = 0` with equal amplitudes `1 / √2` on `z = ±1`. -/
noncomputable def exampleInitState : StateSpace :=
  ((1 / Real.sqrt 2 : ℝ) : ℂ) • basisVec 0 1 + ((1 / Real.sqrt 2 : ℝ) : ℂ) • basisVec 0 (-1)

theorem exampleInitState_def :
    exampleInitState =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • basisVec 0 1 +
        ((1 / Real.sqrt 2 : ℝ) : ℂ) • basisVec 0 (-1) := by rfl

/-- Coordinate values of `exampleInitState`. -/
theorem exampleInitState_apply (x : ℤ) (z : ℤˣ) :
    exampleInitState (x, z) = if x = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  simp only [exampleInitState, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, basisVec_apply]
  by_cases hx : x = 0
  · subst hx; rcases unitsInt_cases z with rfl | rfl <;> simp
  · simp [hx]

/-- The initial state `exampleInitState` has unit norm in `StateSpace`. -/
theorem norm_exampleInitState : ‖exampleInitState‖ = 1 := by
  have hsq : ‖exampleInitState‖ ^ 2 = 1 := by
    rw [norm_sq_eq_tsum_state]
    have hsupp : ∀ p : ℤ × ℤˣ, p ∉ ({(0, (1 : ℤˣ)), (0, (-1 : ℤˣ))} : Finset (ℤ × ℤˣ)) →
        ‖exampleInitState p‖ ^ 2 = 0 := by
      rintro ⟨x, z⟩ hp
      have hx : x ≠ 0 := by
        rintro rfl; rcases unitsInt_cases z with rfl | rfl <;> simp at hp
      simp [exampleInitState_apply, hx]
    rw [tsum_eq_sum hsupp, Finset.sum_pair (by decide)]
    simp only [exampleInitState_apply, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, one_div, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hnn : 0 ≤ ‖exampleInitState‖ := norm_nonneg _
  nlinarith

/-- Step-1 amplitudes of the rotation quantum walk with `θ = π / 4` from `exampleInitState`. -/
theorem rotQuantumWalk_exampleInitState_one (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk (Real.pi / 4) exampleInitState 1 (x, z) =
      if (x, z) = (1, 1) ∨ (x, z) = (-1, -1) then (1 + Complex.I) / 2 else 0 := by
  rw [rotQuantumWalk_succ, rotQuantumWalk_zero, rotWalkOp_apply, Real.cos_pi_div_four,
    Real.sin_pi_div_four, exampleInitState_apply, exampleInitState_apply]
  have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  rcases unitsInt_cases z with rfl | rfl
  · by_cases hx : x = 1
    · subst hx
      simp only [Units.val_one, sub_self, ↓reduceIte, true_or, Prod.mk.injEq]
      push_cast; field_simp [hne0]
    · have hsub : x - 1 ≠ 0 := by omega
      simp [hx, hsub]
  · by_cases hx : x = -1
    · subst hx
      simp only [Units.val_neg, Units.val_one, sub_self, ↓reduceIte, or_true, Prod.mk.injEq]
      push_cast; field_simp [hne0]
    · have hsub : x + 1 ≠ 0 := by omega
      simp [hx, hsub]

private lemma example_step2_outer :
    ((Real.sqrt 2 : ℂ) / 2) * ((1 + Complex.I) / 2) =
      (1 + Complex.I) / (2 * (Real.sqrt 2 : ℂ)) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  field_simp [hne0]; linear_combination (1 + Complex.I) * hsq2

private lemma example_step2_inner :
    Complex.I * ((Real.sqrt 2 : ℂ) / 2) * ((1 + Complex.I) / 2) =
      (-1 + Complex.I) / (2 * (Real.sqrt 2 : ℂ)) := by
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hne0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  field_simp [hne0]; rw [hsq2]; linear_combination 2 * Complex.I_sq

/-- Step-2 amplitudes of the rotation quantum walk with `θ = π / 4` from `exampleInitState`. -/
theorem rotQuantumWalk_exampleInitState_two (x : ℤ) (z : ℤˣ) :
    rotQuantumWalk (Real.pi / 4) exampleInitState 2 (x, z) =
      if (x, z) = (2, 1) ∨ (x, z) = (-2, -1) then (1 + Complex.I) / (2 * Real.sqrt 2)
      else if (x, z) = (0, 1) ∨ (x, z) = (0, -1) then (-1 + Complex.I) / (2 * Real.sqrt 2)
      else 0 := by
  rw [rotQuantumWalk_succ, rotWalkOp_apply, Real.cos_pi_div_four, Real.sin_pi_div_four,
    rotQuantumWalk_exampleInitState_one, rotQuantumWalk_exampleInitState_one]
  rcases unitsInt_cases z with rfl | rfl
  · by_cases hx2 : x = 2
    · subst hx2
      simp only [Units.val_one, Prod.mk.injEq, and_true, true_or]
      norm_num; exact example_step2_outer
    · by_cases hx0 : x = 0
      · subst hx0
        simp only [Units.val_one, zero_sub, Prod.mk.injEq, and_true, true_and]
        norm_num; exact example_step2_inner
      · have h1 : x - 1 ≠ 1 := by omega
        have h2 : x - 1 ≠ -1 := by omega
        simp [hx2, hx0, h1, h2]
  · by_cases hxm2 : x = -2
    · subst hxm2
      simp only [Units.val_neg, Units.val_one, neg_neg, Prod.mk.injEq, and_true, or_true]
      norm_num; exact example_step2_outer
    · by_cases hx0 : x = 0
      · subst hx0
        simp only [Units.val_neg, Units.val_one, sub_neg_eq_add, zero_add, neg_neg,
          Prod.mk.injEq, and_true, true_and]
        norm_num; exact example_step2_inner
      · have h1 : x + 1 ≠ 1 := by omega
        have h2 : x + 1 ≠ -1 := by omega
        simp [hxm2, hx0, h1, h2]

end Papers.arxiv_2510_12038
