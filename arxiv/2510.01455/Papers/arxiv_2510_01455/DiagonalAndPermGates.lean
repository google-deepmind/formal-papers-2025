module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Bleiler, Shanyan Chen, Emma O'Neil,
   J. Eliot Reich, Julia Rezvani, Elijah Whitham-Powell, Ali Al-Bayaty, Jerzy Jegier, Sonia
   Yang, Marek Perkowski, "Visualizing the state space and transformations of higher order
   quantum logics via toric geometry", arXiv:2510.01455 (v3), https://arxiv.org/abs/2510.01455v3.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.SetTheory.Cardinal.Finite
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
public import TauCeti.Topology.Circle.MatrixAction
public import TauCeti.Topology.ComplexProjectiveSpace.Homogeneous
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Diagonal and Permutative Qudit Gates and Toric Actions

Formalizes the diagonal and permutative unitary gate theory from Section 1.3.1 (including
Remark 1.10 and Figures 11–12) and the cube-root diagonal Cayley subgraph from Section 2.1
(Figure 18) of Bleiler et al. (`arXiv:2510.01455v3`), under standard Lean axioms.

## Main declarations

* `omegaC`, `omegaCircle`, `sixthRootCircle`, `sixthRootCircleEquiv`: primitive cube root
  `ω = exp(2πi / 3)` and the 6-element sixth-root group
  `sixthRootCircle ≃* Multiplicative (ZMod 6)`.
* `diagUnitaryHom`, `diagUnitary`, `scalarUnitary`, `normDiagUnitaryHom`, `normDiagUnitary`,
  `z3Unitary`, `normalizedSixthDiagSubgroup`, `normalizedSixthDiagEquiv`: diagonal unitaries,
  scalar phase unitaries, `Z₃ = Diag(1, ω, ω²)`, and the 36-element normalized sixth-root
  diagonal qutrit group.
* `d1Unitary`, `d2Unitary`, `d3Unitary`, `d12Unitary`, `d13Unitary`, `d23Unitary`,
  `cubeRootDiagReps`, `natCard_cubeRootDiagReps`, `existsUnique_scalar_cubeRootDiagReps`:
  principal cube-root diagonal qutrit gates, their 9-element projective representative set,
  and unique projective factorization of cube-root diagonal unitaries.
* `d1Unitary_mul_self_ne_omega_smul_d23`, `d1Unitary_mul_self_eq_omega_sq_smul_d23`,
  `omega_smul_d1Unitary_mul_self_eq_d23`: counterexample and repaired global-phase identity
  `D₁ · D₁ = ω² D₂₃`.
* `permUnitaryHom`, `permUnitary`, `shiftPlus1Perm`, `shiftMinus1Perm`,
  `shiftMinusTorusMatrix`, `exists_diag_mul_perm_of_mem_closure`, `permTorusGL`,
  `mem_closure_diag_perm_torusHomeomorph`: basis permutation unitaries, `SHIFT+1` and `SHIFT-1`,
  the `GL(2, ℤ)` torus action `![![-1, 1], ![-1, 0]]`, and semidirect factorization of the
  diagonal-permutation subgroup.

## Source correspondence

* Section 1.3.1 (`manuscript.tex`, lines 341–370), Figure 11,
  Figure 12, and the unnumbered remark on line 369: `z3Unitary`,
  `normalizedSixthDiagSubgroup`, `natCard_normalizedSixthDiagSubgroup`, `shiftPlus1Perm`,
  `shiftMinus1Perm`, `shiftMinusTorusMatrix`, `permUnitary_shiftMinus1_mulVec_normalized`,
  `shiftMinus1_smul_normalized`, `exists_diag_mul_perm_of_mem_closure`, `permTorusGL`, and
  `mem_closure_diag_perm_torusHomeomorph`.
* Section 2.1 (`manuscript.tex`, lines 626–635), Figure 18, and
  Figure 20: `d1Unitary`, `d2Unitary`, `d3Unitary`, `d12Unitary`,
  `d13Unitary`, `d23Unitary`, `cubeRootDiagReps`, `natCard_cubeRootDiagReps`,
  `existsUnique_scalar_cubeRootDiagReps`, `d1Unitary_mul_self_ne_omega_smul_d23`, and
  `d1Unitary_mul_self_eq_omega_sq_smul_d23`.

## Formalization Notes

* In Section 2.1 (`manuscript.tex`, line 628, `arXiv:2510.01455v3`), the global-phase example
  accompanying Figure 18 is printed as `D₁ · D₁ = ω D₂₃`.
  Evaluating the `(0, 0)` entry of `D₁ = Diag(ω, 1, 1)` and `D₂₃ = Diag(1, ω, ω)` gives
  `(D₁ · D₁)₀₀ = ω² ≠ ω = (ω D₂₃)₀₀` (`d1Unitary_mul_self_ne_omega_smul_d23`). Multiplying
  `D₂₃` by `ω²` yields `Diag(ω², 1, 1) = D₁ · D₁`, so the repaired matrix identity is
  `D₁ · D₁ = ω² D₂₃` (`d1Unitary_mul_self_eq_omega_sq_smul_d23`), equivalently
  `ω (D₁ · D₁) = D₂₃` (`omega_smul_d1Unitary_mul_self_eq_d23`), inducing `[D₁]² = [D₂₃]` in the
  projective diagonal group.
-/

public section

noncomputable section

open Complex Matrix Metric TauCeti
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_01455

/-! ### Cube root of unity and sixth roots of unity -/

/-- The primitive cube root of unity `ω = exp(2πi / 3)` in `ℂ`. -/
def omegaC : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

theorem omegaC_def : omegaC = Complex.exp (2 * Real.pi * Complex.I / 3) := by rfl

/-- `ω ^ 3 = 1`. -/
@[simp] theorem omegaC_cube : omegaC ^ 3 = 1 := by
  rw [omegaC, ← Complex.exp_nat_mul]
  have h : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_two_pi_mul_I]

/-- `ω ^ 4 = ω`. -/
theorem omegaC_pow_four : omegaC ^ 4 = omegaC := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, pow_add, pow_one, omegaC_cube, one_mul]

/-- `ω` is nonzero. -/
theorem omegaC_ne_zero : omegaC ≠ 0 := Complex.exp_ne_zero _

/-- `‖ω‖ = 1`. -/
@[simp] theorem norm_omegaC : ‖omegaC‖ = 1 := by
  rw [omegaC, show (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- `ω ≠ 1`. -/
theorem omegaC_ne_one : omegaC ≠ 1 := by
  intro h; rw [omegaC, Complex.exp_eq_one_iff] at h; obtain ⟨n, hn⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul : (2 * Real.pi * Complex.I) * (1 / 3 : ℂ) = (2 * Real.pi * Complex.I) * n := by
    calc (2 * Real.pi * Complex.I) * (1 / 3 : ℂ) = 2 * Real.pi * Complex.I / 3 := by ring
      _ = n * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Real.pi * Complex.I) * n := by ring
  have hre := congrArg Complex.re (mul_left_cancel₀ hpi hmul)
  simp only [Complex.div_ofNat_re, Complex.one_re, Complex.intCast_re] at hre
  have h3 : (3 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (3 : ℝ) * (n : ℝ) = 1)
  omega

/-- Cyclotomic relation `1 + ω + ω ^ 2 = 0`. -/
theorem one_add_omegaC_add_omegaC_sq : 1 + omegaC + omegaC ^ 2 = 0 := by
  have hmul : (omegaC - 1) * (1 + omegaC + omegaC ^ 2) = 0 := by
    calc (omegaC - 1) * (1 + omegaC + omegaC ^ 2) = omegaC ^ 3 - 1 := by ring
      _ = 0 := by rw [omegaC_cube, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr omegaC_ne_one)

/-- `ω ^ 2 = -1 - ω`. -/
theorem omegaC_sq_eq : omegaC ^ 2 = -1 - omegaC := by
  linear_combination one_add_omegaC_add_omegaC_sq

/-- `star ω = ω ^ 2`. -/
@[simp] theorem star_omegaC : star omegaC = omegaC ^ 2 := by
  have hmul : star omegaC * omegaC = 1 := by
    rw [RCLike.star_def, Complex.conj_mul', norm_omegaC]; simp
  exact mul_right_cancel₀ omegaC_ne_zero (by
    calc star omegaC * omegaC = 1 := hmul
      _ = omegaC ^ 3 := omegaC_cube.symm
      _ = omegaC ^ 2 * omegaC := by ring)

/-- `star (ω ^ 2) = ω`. -/
theorem star_omegaC_sq : star (omegaC ^ 2) = omegaC := by
  rw [star_pow, star_omegaC, ← pow_mul]; exact omegaC_pow_four

/-- `ω ^ 2 ≠ 1`. -/
theorem omegaC_sq_ne_one : omegaC ^ 2 ≠ 1 := fun h ↦ omegaC_ne_one (by
  calc omegaC = omegaC ^ 3 * omegaC := by rw [omegaC_cube, one_mul]
    _ = (omegaC ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h, one_pow])

/-- `ω ≠ ω ^ 2`. -/
theorem omegaC_ne_omegaC_sq : omegaC ≠ omegaC ^ 2 :=
  fun h ↦ omegaC_ne_one (mul_left_cancel₀ omegaC_ne_zero (by simpa [sq] using h.symm))

@[simp] theorem omegaC_inv : omegaC⁻¹ = omegaC ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', omegaC_cube])

@[simp] theorem omegaC_sq_inv : (omegaC ^ 2)⁻¹ = omegaC :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ, omegaC_cube])

/-- `ω ^ k` depends only on `k % 3`. -/
theorem omegaC_pow_mod (k : ℕ) : omegaC ^ k = omegaC ^ (k % 3) := by
  conv_lhs => rw [← Nat.div_add_mod k 3]
  rw [pow_add, pow_mul, omegaC_cube, one_pow, one_mul]

/-- `ω ^ k = 1` iff `3 ∣ k`. -/
theorem omegaC_pow_eq_one_iff (k : ℕ) : omegaC ^ k = 1 ↔ k % 3 = 0 := by
  rw [omegaC_pow_mod]
  have hk : k % 3 < 3 := Nat.mod_lt k (by decide)
  interval_cases h : k % 3
  · simp
  · exact iff_of_false (by simpa using omegaC_ne_one) (by decide)
  · exact iff_of_false omegaC_sq_ne_one (by decide)

/-- Powers of `ω` agree iff their exponents are congruent modulo `3`. -/
theorem omegaC_pow_inj_mod (a b : ℕ) : omegaC ^ a = omegaC ^ b ↔ a % 3 = b % 3 := by
  rw [omegaC_pow_mod a, omegaC_pow_mod b]
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  interval_cases ha' : a % 3 <;> interval_cases hb' : b % 3
  · simp
  · exact iff_of_false (by simpa using omegaC_ne_one.symm) (by decide)
  · exact iff_of_false (by simpa using omegaC_sq_ne_one.symm) (by decide)
  · exact iff_of_false (by simpa using omegaC_ne_one) (by decide)
  · simp
  · exact iff_of_false (by simpa using omegaC_ne_omegaC_sq) (by decide)
  · exact iff_of_false omegaC_sq_ne_one (by decide)
  · exact iff_of_false (by simpa using omegaC_ne_omegaC_sq.symm) (by decide)
  · simp

private theorem omegaC_re_eq : omegaC.re = -(1 / 2) := by
  rw [omegaC, show (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_re,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]

private theorem omegaC_im_eq : omegaC.im = Real.sqrt 3 / 2 := by
  rw [omegaC, show (2 * Real.pi * Complex.I / 3 : ℂ) = ↑(2 * Real.pi / 3) * Complex.I by
    push_cast; ring, Complex.exp_ofReal_mul_I_im,
    show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring,
    Real.sin_pi_sub, Real.sin_pi_div_three]

/-- `1 + 2 * ω = i * √3`. -/
theorem one_add_two_mul_omegaC : 1 + 2 * omegaC = Complex.I * Real.sqrt 3 := by
  apply Complex.ext
  · simp [omegaC_re_eq]
  · simp [omegaC_im_eq]; ring

/-- The primitive cube root of unity `ω` as an element of `Circle`. -/
def omegaCircle : Circle := ⟨omegaC, by simp [Submonoid.unitSphere]⟩

@[simp] theorem coe_omegaCircle : (omegaCircle : ℂ) = omegaC := by rfl
@[simp] theorem omegaCircle_cube : omegaCircle ^ 3 = 1 := Circle.ext (by simp)

@[simp] theorem omegaCircle_inv : omegaCircle⁻¹ = omegaCircle ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', omegaCircle_cube])

@[simp] theorem omegaCircle_sq_inv : (omegaCircle ^ 2)⁻¹ = omegaCircle :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ, omegaCircle_cube])

private theorem omegaCircle_sq_mul_omegaCircle : omegaCircle ^ 2 * omegaCircle = 1 := by
  rw [← pow_succ, omegaCircle_cube]

private theorem omegaCircle_sq_cube : (omegaCircle ^ 2) ^ 3 = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, omegaCircle_cube, one_pow]

/-- `omegaCircle ≠ 1`. -/
theorem omegaCircle_ne_one : omegaCircle ≠ 1 := fun h ↦ omegaC_ne_one (congrArg Subtype.val h)

/-- `omegaCircle ^ 2 ≠ 1`. -/
theorem omegaCircle_sq_ne_one : omegaCircle ^ 2 ≠ 1 :=
  fun h ↦ omegaC_sq_ne_one (by simpa using congrArg Subtype.val h)

/-- `omegaCircle ≠ omegaCircle ^ 2`. -/
theorem omegaCircle_ne_omegaCircle_sq : omegaCircle ≠ omegaCircle ^ 2 :=
  fun h ↦ omegaC_ne_omegaC_sq (by simpa using congrArg Subtype.val h)

/-- Characterization of cube roots of unity in `Circle`: `z ^ 3 = 1` iff `z ∈ {1, ω, ω²}`. -/
theorem circle_cube_eq_one_iff {z : Circle} :
    z ^ 3 = 1 ↔ z = 1 ∨ z = omegaCircle ∨ z = omegaCircle ^ 2 := by
  constructor
  · intro hz
    have hzC : (z : ℂ) ^ 3 - 1 = 0 := by
      have hval := congrArg Subtype.val hz
      simp only [Circle.coe_pow, Circle.coe_one] at hval; rw [hval, sub_self]
    have hfac : ((z : ℂ) - 1) * ((z : ℂ) - omegaC) * ((z : ℂ) - omegaC ^ 2) = 0 := by
      calc _ = (z : ℂ) ^ 3 - (1 + omegaC + omegaC ^ 2) * (z : ℂ) ^ 2 +
              (1 + omegaC + omegaC ^ 2) * omegaC * (z : ℂ) - omegaC ^ 3 := by ring
        _ = (z : ℂ) ^ 3 - 1 := by rw [one_add_omegaC_add_omegaC_sq, omegaC_cube]; ring
        _ = 0 := hzC
    simp only [mul_eq_zero, sub_eq_zero] at hfac
    rcases hfac with (h | h) | h
    · exact Or.inl (Circle.ext h)
    · exact Or.inr (Or.inl (Circle.ext h))
    · exact Or.inr (Or.inr (Circle.ext (by simpa using h)))
  · rintro (rfl | rfl | rfl)
    · exact one_pow 3
    · exact omegaCircle_cube
    · exact omegaCircle_sq_cube

/-- The order of `omegaCircle` in `Circle` is `3`. -/
theorem orderOf_omegaCircle : orderOf omegaCircle = 3 :=
  orderOf_eq_prime omegaCircle_cube omegaCircle_ne_one

/-- The 6-element subgroup of sixth roots of unity `{1, -1, ω, -ω, ω², -ω²}` in `Circle`. -/
def sixthRootCircle : Subgroup Circle where
  carrier := {z : Circle | z ^ 6 = 1}
  one_mem' := one_pow 6
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢; rw [mul_pow, ha, hb, mul_one]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢; rw [inv_pow, ha, inv_one]

@[simp] theorem mem_sixthRootCircle_iff {z : Circle} : z ∈ sixthRootCircle ↔ z ^ 6 = 1 := Iff.rfl

/-- Explicit 6-element characterization of `sixthRootCircle`: `{1, -1, ω, -ω, ω², -ω²}`. -/
theorem mem_sixthRootCircle_iff_cases {z : Circle} :
    z ∈ sixthRootCircle ↔
      z = 1 ∨ z = -1 ∨ z = omegaCircle ∨ z = -omegaCircle ∨
        z = omegaCircle ^ 2 ∨ z = -omegaCircle ^ 2 := by
  rw [mem_sixthRootCircle_iff]
  constructor
  · intro hz
    have hzC : (z : ℂ) ^ 6 - 1 = 0 := by
      have hval := congrArg Subtype.val hz
      simp only [Circle.coe_pow, Circle.coe_one] at hval; rw [hval, sub_self]
    have hfac :
        ((z : ℂ) - 1) * ((z : ℂ) - omegaC) * ((z : ℂ) - omegaC ^ 2) *
          ((z : ℂ) + 1) * ((z : ℂ) + omegaC) * ((z : ℂ) + omegaC ^ 2) = 0 := by
      have h1 :
          ((z : ℂ) - 1) * ((z : ℂ) - omegaC) * ((z : ℂ) - omegaC ^ 2) = (z : ℂ) ^ 3 - 1 := by
        calc _ = (z : ℂ) ^ 3 - (1 + omegaC + omegaC ^ 2) * (z : ℂ) ^ 2 +
                (1 + omegaC + omegaC ^ 2) * omegaC * (z : ℂ) - omegaC ^ 3 := by ring
          _ = (z : ℂ) ^ 3 - 1 := by rw [one_add_omegaC_add_omegaC_sq, omegaC_cube]; ring
      have h2 :
          ((z : ℂ) + 1) * ((z : ℂ) + omegaC) * ((z : ℂ) + omegaC ^ 2) = (z : ℂ) ^ 3 + 1 := by
        calc _ = (z : ℂ) ^ 3 + (1 + omegaC + omegaC ^ 2) * (z : ℂ) ^ 2 +
                (1 + omegaC + omegaC ^ 2) * omegaC * (z : ℂ) + omegaC ^ 3 := by ring
          _ = (z : ℂ) ^ 3 + 1 := by rw [one_add_omegaC_add_omegaC_sq, omegaC_cube]; ring
      calc _ = (((z : ℂ) - 1) * ((z : ℂ) - omegaC) * ((z : ℂ) - omegaC ^ 2)) *
              (((z : ℂ) + 1) * ((z : ℂ) + omegaC) * ((z : ℂ) + omegaC ^ 2)) := by ring
        _ = (z : ℂ) ^ 6 - 1 := by rw [h1, h2]; ring
        _ = 0 := hzC
    simp only [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg] at hfac
    rcases hfac with (((((h | h) | h) | h) | h) | h)
    · exact Or.inl (Circle.ext h)
    · exact Or.inr (Or.inr (Or.inl (Circle.ext (by simpa using h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Circle.ext (by simpa using h))))))
    · exact Or.inr (Or.inl (Circle.ext (by simpa using h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Circle.ext (by simpa using h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Circle.ext (by simpa using h))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> apply Circle.ext <;>
      simp only [Circle.coe_pow, Circle.coe_one, Circle.coe_neg, coe_omegaCircle]
    · ring
    · ring
    · rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, omegaC_cube, one_pow]
    · calc (-omegaC) ^ 6 = (omegaC ^ 3) ^ 2 := by ring
        _ = 1 := by rw [omegaC_cube, one_pow]
    · rw [← pow_mul, show 2 * 6 = 3 * 4 by rfl, pow_mul, omegaC_cube, one_pow]
    · calc (-omegaC ^ 2) ^ 6 = (omegaC ^ 3) ^ 4 := by ring
        _ = 1 := by rw [omegaC_cube, one_pow]

/-- Primitive sixth root of unity `ζ₆ = -ω² = exp(iπ / 3)` in `Circle`. -/
def zeta6Circle : Circle := -omegaCircle ^ 2

@[simp] theorem coe_zeta6Circle : (zeta6Circle : ℂ) = -omegaC ^ 2 := by rfl

private theorem zeta6Circle_mem : zeta6Circle ∈ sixthRootCircle := by
  rw [mem_sixthRootCircle_iff]; apply Circle.ext
  simp only [Circle.coe_pow, Circle.coe_one, coe_zeta6Circle]
  calc (-omegaC ^ 2) ^ 6 = (omegaC ^ 3) ^ 4 := by ring
    _ = 1 := by rw [omegaC_cube, one_pow]

private theorem orderOf_zeta6Circle : orderOf zeta6Circle = 6 := by
  refine orderOf_eq_of_pow_and_pow_div_prime zeta6Circle_mem fun p hp hdvd ↦ ?_
  have hle : p ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  interval_cases p <;> try exact absurd hp (by decide)
  · intro h; have hval := congrArg Subtype.val h
    simp only [Circle.coe_pow, Circle.coe_one, coe_zeta6Circle] at hval
    have hcube : (-omegaC ^ 2) ^ (6 / 2) = -1 := by
      calc (-omegaC ^ 2) ^ 3 = -(omegaC ^ 3) ^ 2 := by ring
        _ = -1 := by rw [omegaC_cube, one_pow]
    rw [hcube] at hval; norm_num at hval
  · intro h; have hval := congrArg Subtype.val h
    simp only [Circle.coe_pow, Circle.coe_one, coe_zeta6Circle] at hval
    have hsq : (-omegaC ^ 2) ^ (6 / 3) = omegaC := by
      calc (-omegaC ^ 2) ^ 2 = omegaC ^ 3 * omegaC := by ring
        _ = omegaC := by rw [omegaC_cube, one_mul]
    rw [hsq] at hval; exact omegaC_ne_one hval
  · exact absurd hdvd (by decide)

private theorem zeta6Circle_pow_inj_mod (a b : ℕ) :
    zeta6Circle ^ a = zeta6Circle ^ b ↔ a % 6 = b % 6 := by
  rw [pow_eq_pow_iff_modEq, orderOf_zeta6Circle, Nat.ModEq]

/-- Group homomorphism mapping `Multiplicative (ZMod 6)` onto `sixthRootCircle` via `k ↦ ζ₆ ^ k`.
-/
def sixthRootOfZMod : Multiplicative (ZMod 6) →* sixthRootCircle where
  toFun x := ⟨zeta6Circle ^ (Multiplicative.toAdd x).val, pow_mem zeta6Circle_mem _⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext <| by
    change zeta6Circle ^ (Multiplicative.toAdd x + Multiplicative.toAdd y).val =
      zeta6Circle ^ (Multiplicative.toAdd x).val * zeta6Circle ^ (Multiplicative.toAdd y).val
    rw [ZMod.val_add, ← pow_add]
    exact (zeta6Circle_pow_inj_mod _ _).mpr (Nat.mod_mod _ 6)

private theorem exists_zmod6_zeta6Circle {z : Circle} (hz : z ∈ sixthRootCircle) :
    ∃ k : ZMod 6, zeta6Circle ^ k.val = z := by
  rcases mem_sixthRootCircle_iff_cases.mp hz with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · refine ⟨3, Circle.ext ?_⟩; change (-omegaC ^ 2) ^ 3 = -1
    calc (-omegaC ^ 2) ^ 3 = -(omegaC ^ 3) ^ 2 := by ring
      _ = -1 := by rw [omegaC_cube, one_pow]
  · refine ⟨2, Circle.ext ?_⟩; change (-omegaC ^ 2) ^ 2 = omegaC
    calc (-omegaC ^ 2) ^ 2 = omegaC ^ 3 * omegaC := by ring
      _ = omegaC := by rw [omegaC_cube, one_mul]
  · refine ⟨5, Circle.ext ?_⟩; change (-omegaC ^ 2) ^ 5 = -omegaC
    calc (-omegaC ^ 2) ^ 5 = -(omegaC ^ 3) ^ 3 * omegaC := by ring
      _ = -omegaC := by rw [omegaC_cube]; ring
  · refine ⟨4, Circle.ext ?_⟩; change (-omegaC ^ 2) ^ 4 = omegaC ^ 2
    calc (-omegaC ^ 2) ^ 4 = (omegaC ^ 3) ^ 2 * omegaC ^ 2 := by ring
      _ = omegaC ^ 2 := by rw [omegaC_cube]; ring
  · exact ⟨1, by change zeta6Circle ^ 1 = -omegaCircle ^ 2; rw [pow_one, zeta6Circle]⟩

/-- Group isomorphism between `sixthRootCircle` and `Multiplicative (ZMod 6)`. -/
def sixthRootCircleEquiv : sixthRootCircle ≃* Multiplicative (ZMod 6) :=
  (MulEquiv.ofBijective sixthRootOfZMod
    ⟨fun x y hxy ↦ by
      have hpow : zeta6Circle ^ (Multiplicative.toAdd x).val =
          zeta6Circle ^ (Multiplicative.toAdd y).val := congrArg Subtype.val hxy
      have hmod := (zeta6Circle_pow_inj_mod _ _).mp hpow
      rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hmod
      exact Multiplicative.toAdd.injective (ZMod.val_injective 6 hmod),
    fun ⟨z, hz⟩ ↦ by
      obtain ⟨k, hk⟩ := exists_zmod6_zeta6Circle hz
      exact ⟨Multiplicative.ofAdd k, Subtype.ext (by simpa [sixthRootOfZMod] using hk)⟩⟩).symm

/-! ### Diagonal unitaries and the 36-element sixth-root diagonal group -/

/-- Coercion of any `Circle` element into `ℂ` lies in `unitary ℂ`. -/
private theorem coe_circle_mem_unitary (z : Circle) : (z : ℂ) ∈ unitary ℂ := by
  rw [Unitary.mem_iff, RCLike.star_def, Complex.mul_conj', Complex.conj_mul',
    Circle.norm_coe, Complex.ofReal_one, one_pow, and_self]

/-- Group homomorphism embedding `(Fin (n + 1) → Circle)` into
`Matrix.unitaryGroup (Fin (n + 1)) ℂ`. -/
def diagUnitaryHom (n : ℕ) : (Fin (n + 1) → Circle) →* Matrix.unitaryGroup (Fin (n + 1)) ℂ where
  toFun d := ⟨Matrix.diagonal (fun i ↦ (d i : ℂ)),
    Matrix.diagonal_mem_unitary.mpr (Pi.mem_unitary_iff.mpr fun i ↦ coe_circle_mem_unitary (d i))⟩
  map_one' := Subtype.ext (by ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply])
  map_mul' d₁ d₂ := Subtype.ext (by ext i j; simp [Matrix.diagonal_mul_diagonal])

@[simp] theorem coe_diagUnitaryHom (n : ℕ) (d : Fin (n + 1) → Circle) :
    (diagUnitaryHom n d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) := by rfl

/-- The diagonal unitary matrix associated to `d : Fin (n + 1) → Circle`. -/
def diagUnitary {n : ℕ} (d : Fin (n + 1) → Circle) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  diagUnitaryHom n d

theorem diagUnitary_def {n : ℕ} (d : Fin (n + 1) → Circle) :
    diagUnitary d = diagUnitaryHom n d := by rfl

@[simp] theorem coe_diagUnitary {n : ℕ} (d : Fin (n + 1) → Circle) :
    (diagUnitary d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      Matrix.diagonal (fun i ↦ (d i : ℂ)) := by rfl

theorem diagUnitary_apply {n : ℕ} (d : Fin (n + 1) → Circle) (i j : Fin (n + 1)) :
    (diagUnitary d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
      if i = j then (d i : ℂ) else 0 :=
  Matrix.diagonal_apply (fun k ↦ (d k : ℂ)) i j

@[simp] theorem diagUnitary_one {n : ℕ} : diagUnitary (1 : Fin (n + 1) → Circle) = 1 :=
  map_one (diagUnitaryHom n)

@[simp] theorem diagUnitary_mul {n : ℕ} (d₁ d₂ : Fin (n + 1) → Circle) :
    diagUnitary d₁ * diagUnitary d₂ = diagUnitary (d₁ * d₂) :=
  (map_mul (diagUnitaryHom n) d₁ d₂).symm

@[simp] theorem diagUnitary_inv {n : ℕ} (d : Fin (n + 1) → Circle) :
    (diagUnitary d)⁻¹ = diagUnitary d⁻¹ := (map_inv (diagUnitaryHom n) d).symm

@[simp] theorem diagUnitary_pow {n : ℕ} (d : Fin (n + 1) → Circle) (k : ℕ) :
    diagUnitary d ^ k = diagUnitary (d ^ k) := (map_pow (diagUnitaryHom n) d k).symm

@[simp] theorem star_diagUnitary {n : ℕ} (d : Fin (n + 1) → Circle) :
    star (diagUnitary d) = diagUnitary d⁻¹ := by rw [Unitary.star_eq_inv, diagUnitary_inv]

/-- The diagonal embedding `diagUnitary` is injective. -/
theorem diagUnitary_injective {n : ℕ} : Function.Injective (diagUnitary (n := n)) := by
  intro d₁ d₂ h; ext i
  have hi := congrArg (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i i) h
  simpa [Circle.coe_inj] using hi

/-- The scalar phase unitary `c · I` in `Matrix.unitaryGroup (Fin (n + 1)) ℂ` for `c : Circle`. -/
def scalarUnitary (n : ℕ) (c : Circle) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  diagUnitary (fun _ ↦ c)

theorem scalarUnitary_def (n : ℕ) (c : Circle) :
    scalarUnitary n c = diagUnitary (fun _ ↦ c) := by rfl

@[simp] theorem coe_scalarUnitary (n : ℕ) (c : Circle) :
    (scalarUnitary n c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      Matrix.diagonal (fun _ ↦ (c : ℂ)) := by rfl

theorem coe_scalarUnitary_eq_smul_one (n : ℕ) (c : Circle) :
    (scalarUnitary n c : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = (c : ℂ) • 1 := by
  ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]

@[simp] theorem scalarUnitary_one (n : ℕ) : scalarUnitary n 1 = 1 := diagUnitary_one
@[simp] theorem scalarUnitary_mul (n : ℕ) (c₁ c₂ : Circle) :
    scalarUnitary n c₁ * scalarUnitary n c₂ = scalarUnitary n (c₁ * c₂) := diagUnitary_mul _ _
@[simp] theorem scalarUnitary_inv (n : ℕ) (c : Circle) :
    (scalarUnitary n c)⁻¹ = scalarUnitary n c⁻¹ := diagUnitary_inv _
@[simp] theorem scalarUnitary_pow (n : ℕ) (c : Circle) (k : ℕ) :
    scalarUnitary n c ^ k = scalarUnitary n (c ^ k) := diagUnitary_pow _ k

/-- Scalar phase unitaries commute with every element of `Matrix.unitaryGroup (Fin (n + 1)) ℂ`. -/
theorem scalarUnitary_mul_comm (n : ℕ) (c : Circle) (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
    scalarUnitary n c * U = U * scalarUnitary n c := by
  apply Subtype.ext
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, coe_scalarUnitary_eq_smul_one]
  simp

/-- The scalar unitary embedding `scalarUnitary n` is injective. -/
theorem scalarUnitary_injective (n : ℕ) : Function.Injective (scalarUnitary n) :=
  fun _ _ h ↦ congrFun (diagUnitary_injective h) 0

/-- Embedding `(Fin n → Circle)` into `(Fin (n + 1) → Circle)` by inserting `1` at index `0`. -/
def normDiagCircleHom (n : ℕ) : (Fin n → Circle) →* (Fin (n + 1) → Circle) where
  toFun t := Fin.cases 1 t
  map_one' := funext (Fin.cases rfl fun _ ↦ rfl)
  map_mul' _ _ := funext (Fin.cases (one_mul 1).symm fun _ ↦ rfl)

@[simp] private theorem normDiagCircleHom_apply_zero {n : ℕ} (t : Fin n → Circle) :
    normDiagCircleHom n t 0 = 1 := rfl
@[simp] private theorem normDiagCircleHom_apply_succ {n : ℕ} (t : Fin n → Circle) (j : Fin n) :
    normDiagCircleHom n t j.succ = t j := rfl
private theorem normDiagCircleHom_two_eq (a b : Circle) :
    normDiagCircleHom 2 ![a, b] = ![1, a, b] := by ext i; fin_cases i <;> rfl

/-- Group homomorphism embedding `(Fin n → Circle)` into `Matrix.unitaryGroup (Fin (n + 1)) ℂ`
with `(0, 0)` entry normalized to `1`. -/
def normDiagUnitaryHom (n : ℕ) : (Fin n → Circle) →* Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  (diagUnitaryHom n).comp (normDiagCircleHom n)

/-- The first-entry-normalized diagonal unitary matrix `Diag(1, t₀, …, t_{n-1})`. -/
def normDiagUnitary {n : ℕ} (t : Fin n → Circle) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  normDiagUnitaryHom n t

theorem normDiagUnitary_def {n : ℕ} (t : Fin n → Circle) :
    normDiagUnitary t = normDiagUnitaryHom n t := by rfl
theorem normDiagUnitary_eq_diagUnitary {n : ℕ} (t : Fin n → Circle) :
    normDiagUnitary t = diagUnitary (normDiagCircleHom n t) := by rfl
@[simp] theorem coe_normDiagUnitary {n : ℕ} (t : Fin n → Circle) :
    (normDiagUnitary t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      Matrix.diagonal (fun i ↦ (normDiagCircleHom n t i : ℂ)) := by rfl

theorem normDiagUnitary_apply_zero {n : ℕ} (t : Fin n → Circle) :
    (normDiagUnitary t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) 0 0 = 1 := by simp
theorem normDiagUnitary_apply_succ {n : ℕ} (t : Fin n → Circle) (j : Fin n) :
    (normDiagUnitary t : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j.succ j.succ = (t j : ℂ) := by simp

/-- The first-entry-normalized diagonal embedding `normDiagUnitary` is injective. -/
theorem normDiagUnitary_injective {n : ℕ} : Function.Injective (normDiagUnitary (n := n)) := by
  intro t₁ t₂ h; ext j
  have hj := congrArg (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) j.succ j.succ) h
  simpa [Circle.coe_inj] using hj

/-- Factoring out the `(0, 0)` phase decomposes any diagonal unitary into a global scalar unitary
times a first-entry-normalized diagonal unitary. -/
theorem diagUnitary_eq_scalarUnitary_mul_normDiagUnitary {n : ℕ} (d : Fin (n + 1) → Circle) :
    diagUnitary d = scalarUnitary n (d 0) * normDiagUnitary (fun j ↦ (d 0)⁻¹ * d j.succ) := by
  rw [scalarUnitary_def, normDiagUnitary_eq_diagUnitary, diagUnitary_mul]
  congr 1; ext i; exact Fin.cases (by simp) (fun _ ↦ by simp) i

/-- Factoring out the `(0, 0)` phase decomposes any diagonal unitary matrix into a global scalar
times a first-entry-normalized diagonal unitary matrix. -/
theorem diagUnitary_eq_scalar_mul_normDiagUnitary {n : ℕ} (d : Fin (n + 1) → Circle) :
    (diagUnitary d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      (d 0 : ℂ) • (normDiagUnitary (fun j ↦ (d 0)⁻¹ * d j.succ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  conv_lhs => rw [diagUnitary_eq_scalarUnitary_mul_normDiagUnitary d]
  rw [Matrix.UnitaryGroup.mul_val, coe_scalarUnitary_eq_smul_one, Matrix.smul_mul, Matrix.one_mul]

/-- Diagonal unitaries preserve computational-basis measurement probabilities `‖v i‖ ^ 2`. -/
theorem diagUnitary_preserves_bornSq {n : ℕ} (d : Fin (n + 1) → Circle)
    (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ‖((diagUnitary d : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) i‖ ^ 2 = ‖v i‖ ^ 2 := by
  simp [Matrix.mulVec_diagonal]

/-- The ternary phase gate `Z₃ = Diag(1, ω, ω²)`. -/
def z3Unitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  normDiagUnitary ![omegaCircle, omegaCircle ^ 2]

theorem z3Unitary_def : z3Unitary = normDiagUnitary ![omegaCircle, omegaCircle ^ 2] := by rfl
theorem z3Unitary_eq_diagUnitary :
    z3Unitary = diagUnitary ![1, omegaCircle, omegaCircle ^ 2] := by
  rw [z3Unitary_def, normDiagUnitary_eq_diagUnitary, normDiagCircleHom_two_eq]

@[simp] theorem coe_z3Unitary :
    (z3Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![1, omegaC, omegaC ^ 2] := by
  rw [z3Unitary_eq_diagUnitary, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp

theorem z3Unitary_inv_eq_diagUnitary :
    z3Unitary⁻¹ = diagUnitary ![1, omegaCircle ^ 2, omegaCircle] := by
  rw [z3Unitary_eq_diagUnitary, diagUnitary_inv]; congr 1; ext i; fin_cases i <;> simp

/-- Diagonal matrix form of `Z₃⁻¹`. -/
theorem coe_z3Unitary_inv :
    ((z3Unitary⁻¹ : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, omegaC ^ 2, omegaC] := by
  rw [z3Unitary_inv_eq_diagUnitary, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp

@[simp] theorem z3Unitary_cube : z3Unitary ^ 3 = 1 := by
  rw [z3Unitary_eq_diagUnitary, diagUnitary_pow, ← diagUnitary_one]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp [omegaCircle_sq_cube]

/-- `Z₃ ^ 2 = Z₃⁻¹`. -/
theorem z3Unitary_sq_eq_inv : z3Unitary ^ 2 = z3Unitary⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← pow_succ, z3Unitary_cube]

/-- The order of `Z₃` in `U(3)` is `3`. -/
theorem orderOf_z3Unitary : orderOf z3Unitary = 3 := by
  refine orderOf_eq_prime z3Unitary_cube fun h ↦ omegaC_ne_one ?_
  simpa using congrArg (fun U : Matrix.unitaryGroup (Fin 3) ℂ ↦
    (U : Matrix (Fin 3) (Fin 3) ℂ) 1 1) h

/-- Action of `Z₃` on normalized uniform superpositions over the barycenter. -/
theorem z3Unitary_barycenter_action (q : Circle × Circle) :
    (z3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        (((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, (q.1 : ℂ), (q.2 : ℂ)]) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        ![1, ((omegaCircle * q.1 : Circle) : ℂ), ((omegaCircle ^ 2 * q.2 : Circle) : ℂ)] := by
  ext i; fin_cases i <;> simp [Matrix.mulVec_diagonal] <;> ring

/-- Group homomorphism embedding `sixthRootCircle × sixthRootCircle` into `U(3)`. -/
def sixthDiagHom : sixthRootCircle × sixthRootCircle →* Matrix.unitaryGroup (Fin 3) ℂ where
  toFun ab := normDiagUnitary ![ab.1.1, ab.2.1]
  map_one' := by
    rw [← map_one (normDiagUnitaryHom 2)]
    exact congrArg normDiagUnitary (by ext i; fin_cases i <;> rfl)
  map_mul' a b := by
    rw [normDiagUnitary, normDiagUnitary, normDiagUnitary, ← map_mul]
    congr 1; ext i; fin_cases i <;> rfl

@[simp] theorem coe_sixthDiagHom (ab : sixthRootCircle × sixthRootCircle) :
    (sixthDiagHom ab : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, (ab.1.1 : ℂ), (ab.2.1 : ℂ)] := by
  change (normDiagUnitary ![ab.1.1, ab.2.1] : Matrix (Fin 3) (Fin 3) ℂ) = _
  rw [normDiagUnitary_eq_diagUnitary, normDiagCircleHom_two_eq, coe_diagUnitary]
  congr 1; ext i; fin_cases i <;> simp

private theorem sixthDiagHom_injective : Function.Injective sixthDiagHom := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; have h' := normDiagUnitary_injective h
  exact Prod.ext (Subtype.ext (congrFun h' 0)) (Subtype.ext (congrFun h' 1))

/-- The 36-element subgroup of first-entry-normalized sixth-root diagonal unitaries in `U(3)`. -/
def normalizedSixthDiagSubgroup : Subgroup (Matrix.unitaryGroup (Fin 3) ℂ) := sixthDiagHom.range

/-- Characterization of `normalizedSixthDiagSubgroup` by diagonal matrix entries. -/
theorem mem_normalizedSixthDiagSubgroup_iff {U : Matrix.unitaryGroup (Fin 3) ℂ} :
    U ∈ normalizedSixthDiagSubgroup ↔
      Matrix.IsDiag (U : Matrix (Fin 3) (Fin 3) ℂ) ∧
        U 0 0 = 1 ∧ U 1 1 ^ 6 = 1 ∧ U 2 2 ^ 6 = 1 := by
  constructor
  · rintro ⟨⟨a, b⟩, rfl⟩
    refine ⟨by rw [coe_sixthDiagHom]; exact Matrix.isDiag_diagonal _, by simp, ?_, ?_⟩
    · simpa [← Circle.coe_pow] using congrArg Subtype.val a.2
    · simpa [← Circle.coe_pow] using congrArg Subtype.val b.2
  · rintro ⟨hdiag, h0, h1, h2⟩
    have hunit : ∀ i : Fin 3, ‖U i i‖ = 1 := fun i ↦ by
      have hmul := congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) i) i
      rw [Matrix.mul_apply, Fintype.sum_eq_single i (fun k hk ↦ by
        rw [Matrix.star_apply, hdiag hk, star_zero, zero_mul])] at hmul
      simp only [Matrix.star_apply, Matrix.one_apply_eq, RCLike.star_def,
        Complex.conj_mul'] at hmul
      have hsq : ‖U i i‖ ^ 2 = 1 := by exact_mod_cast hmul
      nlinarith [norm_nonneg (U i i)]
    let c₁ : Circle := ⟨U 1 1, by simp [Submonoid.unitSphere, hunit 1]⟩
    let c₂ : Circle := ⟨U 2 2, by simp [Submonoid.unitSphere, hunit 2]⟩
    have hc₁ : c₁ ∈ sixthRootCircle := Circle.ext (by change U 1 1 ^ 6 = 1; exact h1)
    have hc₂ : c₂ ∈ sixthRootCircle := Circle.ext (by change U 2 2 ^ 6 = 1; exact h2)
    refine ⟨(⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩), Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
    by_cases hij : i = j
    · subst hij; fin_cases i <;> simp [h0, c₁, c₂]
    · rw [coe_sixthDiagHom, Matrix.diagonal_apply_ne _ hij, hdiag hij]

/-- Group isomorphism between `normalizedSixthDiagSubgroup` and
`Multiplicative (ZMod 6) × Multiplicative (ZMod 6)`. -/
def normalizedSixthDiagEquiv :
    normalizedSixthDiagSubgroup ≃* Multiplicative (ZMod 6) × Multiplicative (ZMod 6) :=
  (MonoidHom.ofInjective sixthDiagHom_injective).symm.trans
    (sixthRootCircleEquiv.prodCongr sixthRootCircleEquiv)

/-- Additive isomorphism `Additive normalizedSixthDiagSubgroup ≃+ ZMod 6 × ZMod 6`. -/
def normalizedSixthDiagAddEquiv :
    Additive normalizedSixthDiagSubgroup ≃+ ZMod 6 × ZMod 6 :=
  (MulEquiv.toAdditive normalizedSixthDiagEquiv).trans
    { toFun := fun p ↦ (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
      invFun := fun p ↦ (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }

/-- The normalized sixth-root diagonal qutrit group has order `36`. -/
theorem natCard_normalizedSixthDiagSubgroup : Nat.card normalizedSixthDiagSubgroup = 36 := by
  rw [Nat.card_congr normalizedSixthDiagEquiv.toEquiv, Nat.card_prod, Nat.card_congr
    (Multiplicative.ofAdd : ZMod 6 ≃ Multiplicative (ZMod 6)).symm, Nat.card_zmod]

/-! ### Principal cube-root diagonal gates and projective representatives -/

/-- The cube-root diagonal qutrit gate `D₁ = Diag(ω, 1, 1)`. -/
def d1Unitary : Matrix.unitaryGroup (Fin 3) ℂ := diagUnitary ![omegaCircle, 1, 1]
/-- The cube-root diagonal qutrit gate `D₂ = Diag(1, ω, 1)`. -/
def d2Unitary : Matrix.unitaryGroup (Fin 3) ℂ := diagUnitary ![1, omegaCircle, 1]
/-- The cube-root diagonal qutrit gate `D₃ = Diag(1, 1, ω)`. -/
def d3Unitary : Matrix.unitaryGroup (Fin 3) ℂ := diagUnitary ![1, 1, omegaCircle]
/-- The cube-root diagonal qutrit gate `D₁₂ = Diag(ω, ω, 1)`. -/
def d12Unitary : Matrix.unitaryGroup (Fin 3) ℂ := diagUnitary ![omegaCircle, omegaCircle, 1]
/-- The cube-root diagonal qutrit gate `D₁₃ = Diag(ω, 1, ω)`. -/
def d13Unitary : Matrix.unitaryGroup (Fin 3) ℂ := diagUnitary ![omegaCircle, 1, omegaCircle]
/-- The cube-root diagonal qutrit gate `D₂₃ = Diag(1, ω, ω)`. -/
def d23Unitary : Matrix.unitaryGroup (Fin 3) ℂ := diagUnitary ![1, omegaCircle, omegaCircle]

theorem d1Unitary_def : d1Unitary = diagUnitary ![omegaCircle, 1, 1] := by rfl
theorem d2Unitary_def : d2Unitary = diagUnitary ![1, omegaCircle, 1] := by rfl
theorem d3Unitary_def : d3Unitary = diagUnitary ![1, 1, omegaCircle] := by rfl
theorem d12Unitary_def : d12Unitary = diagUnitary ![omegaCircle, omegaCircle, 1] := by rfl
theorem d13Unitary_def : d13Unitary = diagUnitary ![omegaCircle, 1, omegaCircle] := by rfl
theorem d23Unitary_def : d23Unitary = diagUnitary ![1, omegaCircle, omegaCircle] := by rfl

@[simp] theorem coe_d1Unitary :
    (d1Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![omegaC, 1, 1] := by
  rw [d1Unitary_def, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp
@[simp] theorem coe_d2Unitary :
    (d2Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![1, omegaC, 1] := by
  rw [d2Unitary_def, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp
@[simp] theorem coe_d3Unitary :
    (d3Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![1, 1, omegaC] := by
  rw [d3Unitary_def, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp
@[simp] theorem coe_d12Unitary :
    (d12Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![omegaC, omegaC, 1] := by
  rw [d12Unitary_def, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp
@[simp] theorem coe_d13Unitary :
    (d13Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![omegaC, 1, omegaC] := by
  rw [d13Unitary_def, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp
@[simp] theorem coe_d23Unitary :
    (d23Unitary : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![1, omegaC, omegaC] := by
  rw [d23Unitary_def, coe_diagUnitary]; congr 1; ext i; fin_cases i <;> simp

@[simp] theorem d1Unitary_cube : d1Unitary ^ 3 = 1 := by
  rw [d1Unitary_def, diagUnitary_pow, ← diagUnitary_one]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp
@[simp] theorem d2Unitary_cube : d2Unitary ^ 3 = 1 := by
  rw [d2Unitary_def, diagUnitary_pow, ← diagUnitary_one]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp
@[simp] theorem d3Unitary_cube : d3Unitary ^ 3 = 1 := by
  rw [d3Unitary_def, diagUnitary_pow, ← diagUnitary_one]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp

/-- Product identity `D₁ · D₂ = D₁₂`. -/
theorem d1Unitary_mul_d2Unitary : d1Unitary * d2Unitary = d12Unitary := by
  rw [d1Unitary_def, d2Unitary_def, d12Unitary_def, diagUnitary_mul]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp

/-- Product identity `D₁ · D₃ = D₁₃`. -/
theorem d1Unitary_mul_d3Unitary : d1Unitary * d3Unitary = d13Unitary := by
  rw [d1Unitary_def, d3Unitary_def, d13Unitary_def, diagUnitary_mul]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp

/-- Product identity `D₂ · D₃ = D₂₃`. -/
theorem d2Unitary_mul_d3Unitary : d2Unitary * d3Unitary = d23Unitary := by
  rw [d2Unitary_def, d3Unitary_def, d23Unitary_def, diagUnitary_mul]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp

/-- Product identity `D₁ · D₂ · D₃ = ω I`. -/
theorem d1Unitary_mul_d2Unitary_mul_d3Unitary :
    d1Unitary * d2Unitary * d3Unitary = scalarUnitary 2 omegaCircle := by
  rw [d1Unitary_mul_d2Unitary, d12Unitary_def, d3Unitary_def, scalarUnitary_def, diagUnitary_mul]
  apply congrArg diagUnitary; ext i; fin_cases i <;> simp

/-- Counterexample to the printed global-phase relation `D₁ · D₁ = ω D₂₃`: at the `(0, 0)` entry,
`(D₁ · D₁)₀₀ = ω²` whereas `(ω D₂₃)₀₀ = ω`. -/
theorem d1Unitary_mul_self_ne_omega_smul_d23 :
    d1Unitary * d1Unitary ≠ scalarUnitary 2 omegaCircle * d23Unitary := by
  intro h
  have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 3) ℂ ↦
    (U : Matrix (Fin 3) (Fin 3) ℂ) 0 0) h
  simp only [Matrix.UnitaryGroup.mul_val, coe_d1Unitary, coe_scalarUnitary, coe_d23Unitary,
    Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
    coe_omegaCircle, mul_one] at h00
  exact omegaC_ne_omegaC_sq (by simpa [sq] using h00.symm)

/-- Repaired global-phase identity `D₁ · D₁ = ω² D₂₃`. -/
theorem d1Unitary_mul_self_eq_omega_sq_smul_d23 :
    d1Unitary * d1Unitary = scalarUnitary 2 (omegaCircle ^ 2) * d23Unitary := by
  rw [d1Unitary_def, scalarUnitary_def, d23Unitary_def, diagUnitary_mul, diagUnitary_mul]
  apply congrArg diagUnitary; funext i; fin_cases i <;> simp [← sq, omegaCircle_sq_mul_omegaCircle]

/-- Equivalent form `ω (D₁ · D₁) = D₂₃` of the repaired global-phase identity, showing that
`[D₁]² = [D₂₃]` modulo scalar phase. -/
theorem omega_smul_d1Unitary_mul_self_eq_d23 :
    scalarUnitary 2 omegaCircle * (d1Unitary * d1Unitary) = d23Unitary := by
  rw [d1Unitary_mul_self_eq_omega_sq_smul_d23, ← mul_assoc, scalarUnitary_mul,
    ← pow_succ', omegaCircle_cube, scalarUnitary_one, one_mul]

/-- Symmetric generator-square identity `D₂ · D₂ = ω² D₁₃`. -/
theorem d2Unitary_mul_self_eq_omega_sq_smul_d13 :
    d2Unitary * d2Unitary = scalarUnitary 2 (omegaCircle ^ 2) * d13Unitary := by
  rw [d2Unitary_def, scalarUnitary_def, d13Unitary_def, diagUnitary_mul, diagUnitary_mul]
  apply congrArg diagUnitary; funext i; fin_cases i <;> simp [← sq, omegaCircle_sq_mul_omegaCircle]

/-- Symmetric generator-square identity `D₃ · D₃ = ω² D₁₂`. -/
theorem d3Unitary_mul_self_eq_omega_sq_smul_d12 :
    d3Unitary * d3Unitary = scalarUnitary 2 (omegaCircle ^ 2) * d12Unitary := by
  rw [d3Unitary_def, scalarUnitary_def, d12Unitary_def, diagUnitary_mul, diagUnitary_mul]
  apply congrArg diagUnitary; funext i; fin_cases i <;> simp [← sq, omegaCircle_sq_mul_omegaCircle]

/-- The 9-element set `{I, D₁, D₂, D₃, D₁₂, D₁₃, D₂₃, Z₃, Z₃⁻¹}` of projective cube-root
diagonal representatives. -/
def cubeRootDiagReps : Set (Matrix.unitaryGroup (Fin 3) ℂ) :=
  {1, d1Unitary, d2Unitary, d3Unitary, d12Unitary, d13Unitary, d23Unitary, z3Unitary, z3Unitary⁻¹}

private def cubeRootDiagRepVec : Fin 3 × Fin 3 → Fin 3 → Circle
  | (0, 0) => ![1, 1, 1]
  | (0, 1) => ![1, 1, omegaCircle]
  | (0, 2) => ![omegaCircle, omegaCircle, 1]
  | (1, 0) => ![1, omegaCircle, 1]
  | (1, 1) => ![1, omegaCircle, omegaCircle]
  | (1, 2) => ![1, omegaCircle, omegaCircle ^ 2]
  | (2, 0) => ![omegaCircle, 1, omegaCircle]
  | (2, 1) => ![1, omegaCircle ^ 2, omegaCircle]
  | (2, 2) => ![omegaCircle, 1, 1]

private theorem cubeRootDiagRepVec_ratio (ij : Fin 3 × Fin 3) :
    ((cubeRootDiagRepVec ij 0)⁻¹ * cubeRootDiagRepVec ij 1,
     (cubeRootDiagRepVec ij 0)⁻¹ * cubeRootDiagRepVec ij 2) =
      (omegaCircle ^ ij.1.val, omegaCircle ^ ij.2.val) := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> simp [cubeRootDiagRepVec, omegaCircle_sq_mul_omegaCircle]

private theorem cubeRootDiagRepVec_cube (ij : Fin 3 × Fin 3) (k : Fin 3) :
    cubeRootDiagRepVec ij k ^ 3 = 1 := by
  rcases ij with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [cubeRootDiagRepVec, omegaCircle_sq_cube]

private theorem range_diagUnitary_cubeRootDiagRepVec :
    Set.range (fun ij : Fin 3 × Fin 3 ↦ diagUnitary (cubeRootDiagRepVec ij)) =
      cubeRootDiagReps := by
  ext U; simp only [Set.mem_range, Prod.exists, cubeRootDiagReps, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have h00 : diagUnitary ![1, 1, 1] = 1 := by
    rw [← diagUnitary_one]; apply congrArg diagUnitary; ext k; fin_cases k <;> rfl
  constructor
  · rintro ⟨i, j, rfl⟩
    fin_cases i <;> fin_cases j <;> simp [h00, ← z3Unitary_eq_diagUnitary,
      ← z3Unitary_inv_eq_diagUnitary, d1Unitary_def, d2Unitary_def, d3Unitary_def, d12Unitary_def,
      d13Unitary_def, d23Unitary_def, cubeRootDiagRepVec]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, 0, h00⟩
    · exact ⟨2, 2, rfl⟩
    · exact ⟨1, 0, rfl⟩
    · exact ⟨0, 1, rfl⟩
    · exact ⟨0, 2, rfl⟩
    · exact ⟨2, 0, rfl⟩
    · exact ⟨1, 1, rfl⟩
    · exact ⟨1, 2, z3Unitary_eq_diagUnitary.symm⟩
    · exact ⟨2, 1, z3Unitary_inv_eq_diagUnitary.symm⟩

private theorem scalar_mul_cubeRootDiagRepVec_injective :
    Function.Injective (fun p : (Fin 3 × Fin 3) × Circle ↦
      scalarUnitary 2 p.2 * diagUnitary (cubeRootDiagRepVec p.1)) := by
  rintro ⟨ij₁, c₁⟩ ⟨ij₂, c₂⟩ h; dsimp only at h
  rw [scalarUnitary_def, scalarUnitary_def, diagUnitary_mul, diagUnitary_mul] at h
  have hd : ∀ k, c₁ * cubeRootDiagRepVec ij₁ k = c₂ * cubeRootDiagRepVec ij₂ k :=
    congrFun (diagUnitary_injective h)
  have hrat : ∀ k : Fin 3, (cubeRootDiagRepVec ij₁ 0)⁻¹ * cubeRootDiagRepVec ij₁ k =
      (cubeRootDiagRepVec ij₂ 0)⁻¹ * cubeRootDiagRepVec ij₂ k := fun k ↦ by
    calc (cubeRootDiagRepVec ij₁ 0)⁻¹ * cubeRootDiagRepVec ij₁ k
        = (c₁ * cubeRootDiagRepVec ij₁ 0)⁻¹ * (c₁ * cubeRootDiagRepVec ij₁ k) := by group
      _ = (c₂ * cubeRootDiagRepVec ij₂ 0)⁻¹ * (c₂ * cubeRootDiagRepVec ij₂ k) := by
          rw [hd 0, hd k]
      _ = (cubeRootDiagRepVec ij₂ 0)⁻¹ * cubeRootDiagRepVec ij₂ k := by group
  have hpair :
      ((cubeRootDiagRepVec ij₁ 0)⁻¹ * cubeRootDiagRepVec ij₁ 1,
       (cubeRootDiagRepVec ij₁ 0)⁻¹ * cubeRootDiagRepVec ij₁ 2) =
      ((cubeRootDiagRepVec ij₂ 0)⁻¹ * cubeRootDiagRepVec ij₂ 1,
       (cubeRootDiagRepVec ij₂ 0)⁻¹ * cubeRootDiagRepVec ij₂ 2) :=
    Prod.mk.injEq _ _ _ _ |>.mpr ⟨hrat 1, hrat 2⟩
  rw [cubeRootDiagRepVec_ratio, cubeRootDiagRepVec_ratio, Prod.mk.injEq] at hpair
  have hi_mod := (omegaC_pow_inj_mod ij₁.1.val ij₂.1.val).mp (by
    simpa [Circle.coe_pow] using congrArg Subtype.val hpair.1)
  have hj_mod := (omegaC_pow_inj_mod ij₁.2.val ij₂.2.val).mp (by
    simpa [Circle.coe_pow] using congrArg Subtype.val hpair.2)
  rw [Nat.mod_eq_of_lt ij₁.1.isLt, Nat.mod_eq_of_lt ij₂.1.isLt] at hi_mod
  rw [Nat.mod_eq_of_lt ij₁.2.isLt, Nat.mod_eq_of_lt ij₂.2.isLt] at hj_mod
  have hij : ij₁ = ij₂ := Prod.ext (Fin.ext hi_mod) (Fin.ext hj_mod)
  subst hij; exact Prod.ext rfl (mul_right_cancel (hd 0))

private theorem diagUnitary_cubeRootDiagRepVec_injective :
    Function.Injective (fun ij : Fin 3 × Fin 3 ↦ diagUnitary (cubeRootDiagRepVec ij)) := by
  intro ij₁ ij₂ h; dsimp only at h
  have h' : scalarUnitary 2 1 * diagUnitary (cubeRootDiagRepVec ij₁) =
      scalarUnitary 2 1 * diagUnitary (cubeRootDiagRepVec ij₂) := by rw [h]
  exact congrArg Prod.fst (@scalar_mul_cubeRootDiagRepVec_injective (ij₁, 1) (ij₂, 1) h')

/-- The projective representative set `cubeRootDiagReps` has cardinality `9`. -/
theorem natCard_cubeRootDiagReps : Nat.card cubeRootDiagReps = 9 := by
  rw [← range_diagUnitary_cubeRootDiagRepVec,
    Nat.card_range_of_injective diagUnitary_cubeRootDiagRepVec_injective,
    Nat.card_prod, Nat.card_fin]

/-- Every cube-root diagonal unitary `diagUnitary d` (with `∀ i, d i ^ 3 = 1`) factors uniquely
as `scalarUnitary 2 c * R` with `R ∈ cubeRootDiagReps` and `c ^ 3 = 1`. -/
theorem existsUnique_scalar_cubeRootDiagReps {d : Fin 3 → Circle}
    (hd : ∀ i : Fin 3, d i ^ 3 = 1) :
    ∃! p : cubeRootDiagReps × {c : Circle // c ^ 3 = 1},
      diagUnitary d = scalarUnitary 2 p.2.1 * p.1.1 := by
  have hexp : ∀ z : Circle, z ^ 3 = 1 → ∃ k : Fin 3, z = omegaCircle ^ k.val := fun z hz ↦ by
    rcases circle_cube_eq_one_iff.mp hz with rfl | rfl | rfl
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨2, rfl⟩
  obtain ⟨k₁, hk₁⟩ := hexp ((d 0)⁻¹ * d 1) (by rw [mul_pow, inv_pow, hd 0, hd 1, inv_one, one_mul])
  obtain ⟨k₂, hk₂⟩ := hexp ((d 0)⁻¹ * d 2) (by rw [mul_pow, inv_pow, hd 0, hd 2, inv_one, one_mul])
  let ij : Fin 3 × Fin 3 := (k₁, k₂)
  let r := cubeRootDiagRepVec ij
  let c : Circle := d 0 * (r 0)⁻¹
  have hc3 : c ^ 3 = 1 := by
    rw [mul_pow, inv_pow, hd 0, cubeRootDiagRepVec_cube ij 0, inv_one, one_mul]
  have hmem : diagUnitary r ∈ cubeRootDiagReps := by
    rw [← range_diagUnitary_cubeRootDiagRepVec]; exact ⟨ij, rfl⟩
  have hfac : diagUnitary d = scalarUnitary 2 c * diagUnitary r := by
    rw [scalarUnitary_def, diagUnitary_mul]; apply congrArg diagUnitary; funext m
    have hrat := Prod.mk.injEq _ _ _ _ |>.mp (cubeRootDiagRepVec_ratio ij)
    fin_cases m
    · simp [c]
    · change d 1 = c * r 1
      calc d 1 = d 0 * ((d 0)⁻¹ * d 1) := by group
        _ = d 0 * ((r 0)⁻¹ * r 1) := by rw [hrat.1.trans hk₁.symm]
        _ = c * r 1 := by simp [c, mul_assoc]
    · change d 2 = c * r 2
      calc d 2 = d 0 * ((d 0)⁻¹ * d 2) := by group
        _ = d 0 * ((r 0)⁻¹ * r 2) := by rw [hrat.2.trans hk₂.symm]
        _ = c * r 2 := by simp [c, mul_assoc]
  refine ⟨(⟨diagUnitary r, hmem⟩, ⟨c, hc3⟩), hfac, ?_⟩
  rintro ⟨⟨R', hR'⟩, ⟨c', hc'3⟩⟩ hfac'
  rw [← range_diagUnitary_cubeRootDiagRepVec] at hR'; obtain ⟨ij', rfl⟩ := hR'
  have heq := @scalar_mul_cubeRootDiagRepVec_injective (ij', c') (ij, c) (hfac'.symm.trans hfac)
  rcases Prod.mk.injEq _ _ _ _ |>.mp heq with ⟨rfl, rfl⟩; rfl

/-! ### Permutation unitaries, `SHIFT+1` / `SHIFT-1`, and semidirect structure -/

/-- The `j`-th computational basis vector `|j⟩` in `Fin n → ℂ`. -/
def basisVec {n : ℕ} (j : Fin n) : Fin n → ℂ := Pi.single j 1

theorem basisVec_def {n : ℕ} (j : Fin n) : basisVec j = Pi.single j 1 := by rfl
@[simp] theorem basisVec_apply {n : ℕ} (j i : Fin n) :
    basisVec j i = if i = j then 1 else 0 := Pi.single_apply j (1 : ℂ) i

/-- Group homomorphism embedding `Equiv.Perm (Fin (n + 1))` into
`Matrix.unitaryGroup (Fin (n + 1)) ℂ`. -/
def permUnitaryHom (n : ℕ) :
    Equiv.Perm (Fin (n + 1)) →* Matrix.unitaryGroup (Fin (n + 1)) ℂ := Matrix.permutationUnitary

/-- The permutation unitary matrix `P_σ` mapping `|j⟩` to `|σ j⟩`. -/
def permUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) : Matrix.unitaryGroup (Fin (n + 1)) ℂ :=
  permUnitaryHom n σ

theorem permUnitary_def {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    permUnitary σ = permUnitaryHom n σ := by rfl

/-- Underlying permutation matrix of `permUnitary σ`. -/
theorem coe_permUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (permUnitary σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) = σ⁻¹.permMatrix ℂ :=
  Matrix.coe_permutationUnitary σ

theorem permUnitary_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (i j : Fin (n + 1)) :
    (permUnitary σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
      if σ⁻¹ i = j then 1 else 0 := by
  rw [coe_permUnitary, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]; simp

@[simp] theorem permUnitary_one {n : ℕ} :
    permUnitary (1 : Equiv.Perm (Fin (n + 1))) = 1 := map_one (permUnitaryHom n)
@[simp] theorem permUnitary_mul {n : ℕ} (σ τ : Equiv.Perm (Fin (n + 1))) :
    permUnitary σ * permUnitary τ = permUnitary (σ * τ) := (map_mul (permUnitaryHom n) σ τ).symm
@[simp] theorem permUnitary_inv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    (permUnitary σ)⁻¹ = permUnitary σ⁻¹ := (map_inv (permUnitaryHom n) σ).symm
@[simp] theorem star_permUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    star (permUnitary σ) = permUnitary σ⁻¹ := by rw [Unitary.star_eq_inv, permUnitary_inv]

/-- The permutation unitary embedding `permUnitary` is injective. -/
theorem permUnitary_injective {n : ℕ} : Function.Injective (permUnitary (n := n)) := by
  intro σ τ h; ext j
  have hj := congrArg (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
    (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ j) j) h
  rw [permUnitary_apply, permUnitary_apply] at hj
  have hL : σ⁻¹ (σ j) = j := σ.symm_apply_apply j
  rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hL hn)] at hj
  split_ifs at hj with hR
  · exact congrArg Fin.val ((Equiv.symm_apply_eq τ).mp hR)
  · exact absurd hj one_ne_zero

@[simp] theorem permUnitary_mulVec_apply {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ((permUnitary σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) i = v (σ⁻¹ i) := by
  simp [coe_permUnitary, Matrix.mulVec, dotProduct]

@[simp] theorem permUnitary_mul_vec {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (j : Fin (n + 1)) :
    (permUnitary σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ basisVec j = basisVec (σ j) := by
  ext i; rw [permUnitary_mulVec_apply, basisVec_apply, basisVec_apply]
  congr 1; exact propext (Equiv.symm_apply_eq σ)

/-- Permutation unitaries permute computational-basis measurement probabilities. -/
theorem permUnitary_permutes_bornSq {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (v : Fin (n + 1) → ℂ) (i : Fin (n + 1)) :
    ‖((permUnitary σ : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ v) i‖ ^ 2 =
      ‖v (σ⁻¹ i)‖ ^ 2 := by rw [permUnitary_mulVec_apply]

/-- The ternary cyclic shift `SHIFT+1 = (012)` sending `0 ↦ 1 ↦ 2 ↦ 0`. -/
def shiftPlus1Perm : Equiv.Perm (Fin 3) := Equiv.swap 1 2 * Equiv.swap 0 2
/-- The ternary cyclic shift `SHIFT-1 = SHIFT+2 = (021)` sending `0 ↦ 2 ↦ 1 ↦ 0`. -/
def shiftMinus1Perm : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * Equiv.swap 1 2

theorem shiftPlus1Perm_def : shiftPlus1Perm = Equiv.swap 1 2 * Equiv.swap 0 2 := by rfl
theorem shiftMinus1Perm_def : shiftMinus1Perm = Equiv.swap 0 2 * Equiv.swap 1 2 := by rfl

@[simp] theorem shiftPlus1Perm_inv : shiftPlus1Perm⁻¹ = shiftMinus1Perm := by decide
@[simp] theorem shiftMinus1Perm_inv : shiftMinus1Perm⁻¹ = shiftPlus1Perm := by decide
@[simp] theorem shiftPlus1Perm_cube : shiftPlus1Perm ^ 3 = 1 := by decide
@[simp] theorem shiftMinus1Perm_cube : shiftMinus1Perm ^ 3 = 1 := by decide
@[simp] theorem shiftPlus1Perm_zero : shiftPlus1Perm 0 = 1 := by decide
@[simp] theorem shiftPlus1Perm_one : shiftPlus1Perm 1 = 2 := by decide
@[simp] theorem shiftPlus1Perm_two : shiftPlus1Perm 2 = 0 := by decide
@[simp] theorem shiftMinus1Perm_zero : shiftMinus1Perm 0 = 2 := by decide
@[simp] theorem shiftMinus1Perm_one : shiftMinus1Perm 1 = 0 := by decide
@[simp] theorem shiftMinus1Perm_two : shiftMinus1Perm 2 = 1 := by decide

theorem swap_zero_one_mul_swap_one_two :
    Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 = shiftPlus1Perm := by decide
theorem swap_zero_two_mul_swap_one_two :
    Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 = shiftMinus1Perm := by decide
theorem shiftPlus1Perm_conj_swap_one_two :
    shiftPlus1Perm * Equiv.swap (1 : Fin 3) 2 * shiftPlus1Perm⁻¹ = Equiv.swap 0 2 := by decide
theorem shiftMinus1Perm_conj_swap_one_two :
    shiftMinus1Perm * Equiv.swap (1 : Fin 3) 2 * shiftMinus1Perm⁻¹ = Equiv.swap 0 1 := by decide
theorem shiftPlus1Perm_conj_swap_zero_two :
    shiftPlus1Perm * Equiv.swap (0 : Fin 3) 2 * shiftPlus1Perm⁻¹ = Equiv.swap 0 1 := by decide
theorem shiftMinus1Perm_conj_swap_zero_two :
    shiftMinus1Perm * Equiv.swap (0 : Fin 3) 2 * shiftMinus1Perm⁻¹ = Equiv.swap 1 2 := by decide

/-- The `GL(2, ℤ)` matrix `![![-1, 1], ![-1, 0]]` inducing the torus action of `SHIFT-1`. -/
def shiftMinusTorusMatrix : GL (Fin 2) ℤ :=
  Matrix.SpecialLinearGroup.toGL
    ⟨Matrix.of ![![-1, 1], ![-1, 0]], by rw [Matrix.det_fin_two_of]; norm_num⟩

@[simp] theorem coe_shiftMinusTorusMatrix :
    (shiftMinusTorusMatrix : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, 1], ![-1, 0]] := by rfl

/-- The torus action matrix of `SHIFT-1` has determinant `1`. -/
theorem det_shiftMinusTorusMatrix :
    Matrix.GeneralLinearGroup.det shiftMinusTorusMatrix = 1 :=
  Units.ext (by simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two_of])

/-- Explicit torus action `(q₁, q₂) ↦ (q₁⁻¹ q₂, q₁⁻¹)` of `shiftMinusTorusMatrix`. -/
theorem shiftMinusTorusMatrix_torusHomeomorph_apply (q : Circle × Circle) :
    shiftMinusTorusMatrix.torusHomeomorph q = (q.1⁻¹ * q.2, q.1⁻¹) := by
  ext <;> simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply, _root_.zpow_neg]

/-- `SHIFT-1` acts on phase-normalized qutrit vectors via `shiftMinusTorusMatrix.torusHomeomorph`.
-/
theorem permUnitary_shiftMinus1_mulVec_normalized (x₀ x₁ x₂ : ℝ) (q : Circle × Circle) :
    (permUnitary shiftMinus1Perm : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂] =
      (q.1 : ℂ) • ![(x₁ : ℂ),
        ((shiftMinusTorusMatrix.torusHomeomorph q).1 : ℂ) * x₂,
        ((shiftMinusTorusMatrix.torusHomeomorph q).2 : ℂ) * x₀] := by
  ext i
  rw [permUnitary_mulVec_apply, shiftMinus1Perm_inv, shiftMinusTorusMatrix_torusHomeomorph_apply]
  have hq1 : (q.1 : ℂ) ≠ 0 := Circle.coe_ne_zero q.1
  fin_cases i
  · simp
  · change ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂] (shiftPlus1Perm 1) =
      (q.1 : ℂ) * (((q.1⁻¹ * q.2 : Circle) : ℂ) * x₂)
    rw [shiftPlus1Perm_one]
    simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Circle.coe_mul,
      Circle.coe_inv]; field_simp
  · change ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂] (shiftPlus1Perm 2) =
      (q.1 : ℂ) * (((q.1⁻¹ : Circle) : ℂ) * x₀)
    rw [shiftPlus1Perm_two]; simp only [Matrix.cons_val_zero, Circle.coe_inv]; field_simp

/-- Projective `ℂP²` action of `SHIFT-1` on a normalized unit vector `![x₀, λ₁ x₁, λ₂ x₂]`. -/
theorem shiftMinus1_smul_normalized (x₀ x₁ x₂ : ℝ) (q : Circle × Circle)
    (hv : WithLp.toLp 2 ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂] ∈
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1)
    (hw : WithLp.toLp 2 ![(x₁ : ℂ),
      ((shiftMinusTorusMatrix.torusHomeomorph q).1 : ℂ) * x₂,
      ((shiftMinusTorusMatrix.torusHomeomorph q).2 : ℂ) * x₀] ∈
      Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) :
    permUnitary shiftMinus1Perm •
        ComplexProjectiveSpace.mk 2
          ⟨WithLp.toLp 2 ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂], hv⟩ =
      ComplexProjectiveSpace.mk 2
        ⟨WithLp.toLp 2 ![(x₁ : ℂ),
          ((shiftMinusTorusMatrix.torusHomeomorph q).1 : ℂ) * x₂,
          ((shiftMinusTorusMatrix.torusHomeomorph q).2 : ℂ) * x₀], hw⟩ := by
  rw [ComplexProjectiveSpace.smul_mk]
  let c : Metric.sphere (0 : ℂ) 1 := ⟨(q.1 : ℂ), by simp⟩
  have hvec :
      Matrix.UnitaryGroup.toLinearIsometryEquiv (permUnitary shiftMinus1Perm) •
          (⟨WithLp.toLp 2 ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂], hv⟩ :
            Metric.sphere (0 : EuclideanSpace ℂ (Fin 3)) 1) =
        c • ⟨WithLp.toLp 2 ![(x₁ : ℂ),
          ((shiftMinusTorusMatrix.torusHomeomorph q).1 : ℂ) * x₂,
          ((shiftMinusTorusMatrix.torusHomeomorph q).2 : ℂ) * x₀], hw⟩ := by
    apply Subtype.ext
    rw [Sphere.coe_sphere_smul, LinearIsometryEquiv.coe_smul_unitSphere,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change WithLp.toLp 2 ((permUnitary shiftMinus1Perm : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
        ![(x₀ : ℂ), (q.1 : ℂ) * x₁, (q.2 : ℂ) * x₂]) =
      (q.1 : ℂ) • WithLp.toLp 2 ![(x₁ : ℂ),
        ((shiftMinusTorusMatrix.torusHomeomorph q).1 : ℂ) * x₂,
        ((shiftMinusTorusMatrix.torusHomeomorph q).2 : ℂ) * x₀]
    rw [permUnitary_shiftMinus1_mulVec_normalized]; rfl
  rw [hvec, ComplexProjectiveSpace.mk_smul]

/-- Semidirect commutation law: `P_σ * diagUnitary d = diagUnitary (d ∘ σ.symm) * P_σ`. -/
theorem permUnitary_mul_diagUnitary {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (d : Fin (n + 1) → Circle) :
    permUnitary σ * diagUnitary d = diagUnitary (d ∘ σ.symm) * permUnitary σ := by
  apply Subtype.ext; ext i j
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, coe_diagUnitary, coe_diagUnitary,
    Matrix.mul_diagonal, Matrix.diagonal_mul, permUnitary_apply, Function.comp_apply]
  split_ifs with h
  · subst h; rw [one_mul, mul_one]; rfl
  · simp

/-- Semidirect conjugation law: `P_σ * diagUnitary d * P_σ⁻¹ = diagUnitary (d ∘ σ.symm)`. -/
theorem permUnitary_mul_diagUnitary_mul_inv {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (d : Fin (n + 1) → Circle) :
    permUnitary σ * diagUnitary d * (permUnitary σ)⁻¹ = diagUnitary (d ∘ σ.symm) := by
  rw [permUnitary_mul_diagUnitary, mul_inv_cancel_right]

/-- Right semidirect commutation law: `diagUnitary d * P_σ = P_σ * diagUnitary (d ∘ σ)`. -/
theorem diagUnitary_mul_permUnitary {n : ℕ} (d : Fin (n + 1) → Circle)
    (σ : Equiv.Perm (Fin (n + 1))) :
    diagUnitary d * permUnitary σ = permUnitary σ * diagUnitary (d ∘ σ) := by
  have h := permUnitary_mul_diagUnitary σ (d ∘ σ)
  have hcomp : (d ∘ σ) ∘ σ.symm = d := funext fun i ↦ congrArg d (σ.apply_symm_apply i)
  rw [hcomp] at h; exact h.symm

/-- Multiplication `(d, σ) ↦ diagUnitary d * permUnitary σ` is injective. -/
theorem diagUnitary_mul_permUnitary_injective {n : ℕ} :
    Function.Injective (fun p : (Fin (n + 1) → Circle) × Equiv.Perm (Fin (n + 1)) ↦
      diagUnitary p.1 * permUnitary p.2) := by
  rintro ⟨d₁, σ₁⟩ ⟨d₂, σ₂⟩ h; dsimp only at h
  have hentry : ∀ (d : Fin (n + 1) → Circle) (σ : Equiv.Perm (Fin (n + 1))) i j,
      ((diagUnitary d * permUnitary σ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
        if σ⁻¹ i = j then (d i : ℂ) else 0 := fun d σ i j ↦ by
    rw [Matrix.UnitaryGroup.mul_val, coe_diagUnitary, Matrix.diagonal_mul, permUnitary_apply,
      mul_ite, mul_one, mul_zero]
  have hσ : σ₁ = σ₂ := by
    ext i
    have hi := congrArg (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (σ₁ i) i) h
    rw [hentry, hentry] at hi
    have hL : σ₁⁻¹ (σ₁ i) = i := σ₁.symm_apply_apply i
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hL hn)] at hi
    split_ifs at hi with h2
    · exact congrArg Fin.val ((Equiv.symm_apply_eq σ₂).mp h2)
    · exact absurd hi (Circle.coe_ne_zero (d₁ (σ₁ i)))
  subst hσ
  have hd : d₁ = d₂ := by
    ext i
    have hi := congrArg (fun U : Matrix.unitaryGroup (Fin (n + 1)) ℂ ↦
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i (σ₁⁻¹ i)) h
    rw [hentry, hentry] at hi; simpa [Circle.coe_inj] using hi
  exact Prod.ext hd rfl

/-- Unique `diagUnitary d * permUnitary σ` factorization in the diagonal-permutation subgroup. -/
theorem exists_diag_mul_perm_of_mem_closure {n : ℕ}
    {U : Matrix.unitaryGroup (Fin (n + 1)) ℂ}
    (hU : U ∈ Subgroup.closure
      (Set.range (diagUnitary (n := n)) ∪ Set.range (permUnitary (n := n)))) :
    ∃! p : (Fin (n + 1) → Circle) × Equiv.Perm (Fin (n + 1)),
      U = diagUnitary p.1 * permUnitary p.2 := by
  refine existsUnique_of_exists_of_unique ?_ fun p₁ p₂ h₁ h₂ ↦
    diagUnitary_mul_permUnitary_injective (h₁.symm.trans h₂)
  induction hU using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨d, rfl⟩ | ⟨σ, rfl⟩
    · exact ⟨(d, 1), by simp⟩
    · exact ⟨(1, σ), by simp⟩
  | one => exact ⟨(1, 1), by simp⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨⟨d₁, σ₁⟩, rfl⟩ := ihx; obtain ⟨⟨d₂, σ₂⟩, rfl⟩ := ihy
    refine ⟨(d₁ * (d₂ ∘ σ₁.symm), σ₁ * σ₂), ?_⟩
    rw [mul_assoc, ← mul_assoc (permUnitary σ₁), permUnitary_mul_diagUnitary, ← mul_assoc,
      ← mul_assoc, diagUnitary_mul, mul_assoc, permUnitary_mul]
  | inv x _ ihx =>
    obtain ⟨⟨d, σ⟩, rfl⟩ := ihx; refine ⟨(d⁻¹ ∘ σ, σ⁻¹), ?_⟩
    rw [_root_.mul_inv_rev, permUnitary_inv, diagUnitary_inv, permUnitary_mul_diagUnitary]; rfl

/-- Normalized `(n + 1)`-state vector with real magnitudes `x` and torus phases
`q : Fin n → Circle`. -/
def normalizedVec {n : ℕ} (x : Fin (n + 1) → ℝ) (q : Fin n → Circle) : Fin (n + 1) → ℂ :=
  Fin.cases (x 0 : ℂ) (fun j ↦ (q j : ℂ) * x j.succ)

@[simp] theorem normalizedVec_zero {n : ℕ} (x : Fin (n + 1) → ℝ) (q : Fin n → Circle) :
    normalizedVec x q 0 = (x 0 : ℂ) := by rfl
@[simp] theorem normalizedVec_succ {n : ℕ} (x : Fin (n + 1) → ℝ) (q : Fin n → Circle) (j : Fin n) :
    normalizedVec x q j.succ = (q j : ℂ) * x j.succ := by rfl

/-- Integer matrix describing the torus exponent action of a permutation `σ ∈ S_{n+1}`. -/
def permTorusIntMatrix (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun j k ↦
    (if σ⁻¹ j.succ = k.succ then 1 else 0) - (if σ⁻¹ 0 = k.succ then 1 else 0)

@[simp] theorem permTorusIntMatrix_apply (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (j k : Fin n) :
    permTorusIntMatrix n σ j k =
      (if σ⁻¹ j.succ = k.succ then 1 else 0) - (if σ⁻¹ 0 = k.succ then 1 else 0) := by rfl

private theorem permTorusIntMatrix_one (n : ℕ) : permTorusIntMatrix n 1 = 1 := by
  ext j k; simp [Matrix.one_apply, (Fin.succ_ne_zero k).symm]

private theorem permTorusIntMatrix_mul (n : ℕ) (σ τ : Equiv.Perm (Fin (n + 1))) :
    permTorusIntMatrix n (σ * τ) = permTorusIntMatrix n σ * permTorusIntMatrix n τ := by
  ext j k; rw [Matrix.mul_apply]
  let f : Fin (n + 1) → ℤ := fun x ↦ if τ⁻¹ x = k.succ then 1 else 0
  have hsum : ∀ i : Fin (n + 1),
      (∑ l : Fin n, (if i = l.succ then (1 : ℤ) else 0) * (f l.succ - f 0)) = f i - f 0 :=
    Fin.cases (by simp [(Fin.succ_ne_zero _).symm]) fun m ↦ by
      rw [Finset.sum_eq_single m (fun l _ hl ↦ by simp [Fin.succ_inj.ne.mpr hl.symm]) (by simp)]
      simp
  simp only [permTorusIntMatrix_apply, sub_mul, Finset.sum_sub_distrib]
  change (if (σ * τ)⁻¹ j.succ = k.succ then (1 : ℤ) else 0) -
      (if (σ * τ)⁻¹ 0 = k.succ then (1 : ℤ) else 0) =
    (∑ x : Fin n, (if σ⁻¹ j.succ = x.succ then (1 : ℤ) else 0) * (f x.succ - f 0)) -
      (∑ x : Fin n, (if σ⁻¹ 0 = x.succ then (1 : ℤ) else 0) * (f x.succ - f 0))
  rw [hsum (σ⁻¹ j.succ), hsum (σ⁻¹ 0)]
  simp only [f, _root_.mul_inv_rev, Equiv.Perm.mul_apply]; ring

/-- Group homomorphism mapping a basis permutation `σ ∈ S_{n+1}` to `GL(n, ℤ)`. -/
def permTorusGL (n : ℕ) : Equiv.Perm (Fin (n + 1)) →* GL (Fin n) ℤ where
  toFun σ :=
    { val := permTorusIntMatrix n σ
      inv := permTorusIntMatrix n σ⁻¹
      val_inv := by rw [← permTorusIntMatrix_mul, mul_inv_cancel, permTorusIntMatrix_one]
      inv_val := by rw [← permTorusIntMatrix_mul, inv_mul_cancel, permTorusIntMatrix_one] }
  map_one' := Units.ext (permTorusIntMatrix_one n)
  map_mul' σ τ := Units.ext (permTorusIntMatrix_mul n σ τ)

@[simp] theorem coe_permTorusGL (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    (permTorusGL n σ : Matrix (Fin n) (Fin n) ℤ) = permTorusIntMatrix n σ := by rfl

@[simp] theorem permTorusGL_shiftMinus1 :
    permTorusGL 2 shiftMinus1Perm = shiftMinusTorusMatrix := by
  apply Units.ext; ext j k; fin_cases j <;> fin_cases k <;> simp

/-- Action of `diagUnitary d * permUnitary σ` on normalized vectors `normalizedVec x q`. -/
theorem diagUnitary_mul_permUnitary_normalizedVec {n : ℕ}
    (d : Fin (n + 1) → Circle) (σ : Equiv.Perm (Fin (n + 1)))
    (x : Fin (n + 1) → ℝ) (q : Fin n → Circle) :
    ∃ c : Circle,
      ((diagUnitary d * permUnitary σ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *ᵥ normalizedVec x q =
        (c : ℂ) • normalizedVec (x ∘ σ.symm)
          (fun j ↦ ((d 0)⁻¹ * d j.succ) *
            ∏ k : Fin n, q k ^ ((permTorusGL n σ : Matrix (Fin n) (Fin n) ℤ) j k)) := by
  let emb : (Fin n → Circle) →* (Fin (n + 1) → Circle) := normDiagCircleHom n
  have hemb : ∀ i : Fin (n + 1), normalizedVec x q i = (emb q i : ℂ) * x i :=
    Fin.cases (by simp [emb]) (fun j ↦ by simp [emb])
  have hprod : ∀ j : Fin n,
      (∏ k : Fin n, q k ^ ((permTorusGL n σ : Matrix (Fin n) (Fin n) ℤ) j k)) =
        (emb q (σ⁻¹ 0))⁻¹ * emb q (σ⁻¹ j.succ) := fun j ↦ by
    simp only [coe_permTorusGL, permTorusIntMatrix_apply, _root_.zpow_sub,
      Finset.prod_mul_distrib, Finset.prod_inv_distrib]
    have hterm : ∀ i : Fin (n + 1),
        (∏ k : Fin n, q k ^ (if i = k.succ then (1 : ℤ) else 0)) = emb q i :=
      Fin.cases (by simp [emb, (Fin.succ_ne_zero _).symm]) fun l ↦ by
        rw [Finset.prod_eq_single l (fun k _ hk ↦ by simp [Fin.succ_inj.ne.mpr hk.symm])
          (by simp)]; simp [emb]
    rw [hterm (σ⁻¹ j.succ), hterm (σ⁻¹ 0), mul_comm]
  refine ⟨d 0 * emb q (σ⁻¹ 0), ?_⟩; ext i
  rw [Matrix.UnitaryGroup.mul_val, ← Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul,
    coe_diagUnitary, Matrix.mulVec_diagonal, permUnitary_mulVec_apply, hemb (σ⁻¹ i)]
  induction i using Fin.cases with
  | zero =>
    simp only [normalizedVec_zero, Function.comp_apply, Circle.coe_mul]
    change (d 0 : ℂ) * ((emb q (σ⁻¹ 0) : ℂ) * x (σ⁻¹ 0)) =
      (d 0 : ℂ) * (emb q (σ⁻¹ 0) : ℂ) * x (σ⁻¹ 0); ring
  | succ j =>
    simp only [normalizedVec_succ, Function.comp_apply, hprod j, Circle.coe_mul, Circle.coe_inv]
    have hd0 : (d 0 : ℂ) ≠ 0 := Circle.coe_ne_zero (d 0)
    have he0 : (emb q (σ⁻¹ 0) : ℂ) ≠ 0 := Circle.coe_ne_zero _
    change (d j.succ : ℂ) * ((emb q (σ⁻¹ j.succ) : ℂ) * x (σ⁻¹ j.succ)) =
      (d 0 : ℂ) * (emb q (σ⁻¹ 0) : ℂ) *
        (((d 0 : ℂ)⁻¹ * (d j.succ : ℂ) *
          ((emb q (σ⁻¹ 0) : ℂ)⁻¹ * (emb q (σ⁻¹ j.succ) : ℂ))) * x (σ⁻¹ j.succ))
    field_simp

/-- Toric `GL(2, ℤ)` + translation action for the diagonal-permutation qutrit subgroup. -/
theorem mem_closure_diag_perm_torusHomeomorph
    {U : Matrix.unitaryGroup (Fin 3) ℂ}
    (hU : U ∈ Subgroup.closure
      (Set.range (diagUnitary (n := 2)) ∪ Set.range (permUnitary (n := 2)))) :
    ∃ (t : Circle × Circle) (A : GL (Fin 2) ℤ) (σ : Equiv.Perm (Fin 3)),
      ∀ (x : Fin 3 → ℝ) (q : Circle × Circle), ∃ c : Circle,
        let q' : Circle × Circle :=
          (t.1 * (A.torusHomeomorph q).1, t.2 * (A.torusHomeomorph q).2)
        (U : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ
            ![(x 0 : ℂ), (q.1 : ℂ) * x 1, (q.2 : ℂ) * x 2] =
          (c : ℂ) • ![(x (σ⁻¹ 0) : ℂ), (q'.1 : ℂ) * x (σ⁻¹ 1), (q'.2 : ℂ) * x (σ⁻¹ 2)] := by
  obtain ⟨⟨d, σ⟩, rfl, -⟩ := exists_diag_mul_perm_of_mem_closure hU
  refine ⟨((d 0)⁻¹ * d 1, (d 0)⁻¹ * d 2), permTorusGL 2 σ, σ, fun x q ↦ ?_⟩
  let qFun : Fin 2 → Circle := ![q.1, q.2]
  obtain ⟨c, hc⟩ := diagUnitary_mul_permUnitary_normalizedVec d σ x qFun
  have hnorm : normalizedVec x qFun = ![(x 0 : ℂ), (q.1 : ℂ) * x 1, (q.2 : ℂ) * x 2] := by
    ext i; fin_cases i <;> rfl
  rw [hnorm] at hc
  refine ⟨c, ?_⟩
  rw [hc]; congr 1; ext i; fin_cases i
  · rfl
  · change normalizedVec (x ∘ σ.symm) _ (Fin.succ 0) = _
    simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply, Fin.prod_univ_two, qFun]; rfl
  · change normalizedVec (x ∘ σ.symm) _ (Fin.succ 1) = _
    simp [Matrix.GeneralLinearGroup.torusHomeomorph_apply, Fin.prod_univ_two, qFun]; rfl

end Papers.arxiv_2510_01455
