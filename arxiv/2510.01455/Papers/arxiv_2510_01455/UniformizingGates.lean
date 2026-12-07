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

public import Papers.arxiv_2510_01455.DiagonalAndPermGates
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniformizing Qubit and Qutrit Gates, Permutative Variants, and Barycenter Torus Images

Formalizes the radix-2 Hadamard and radix-3 uniformizing gate theory from Section 1.3.1
(Figures 13–17 and Tables 1–2) and the Chrestenson–`S₃` Cayley coset relations from Section 2.1
(Figure 19) of Bleiler et al. (`arXiv:2510.01455v3`), under standard Lean axioms.

## Main declarations

* `permUnitary_mul_mul_inv_apply`: entrywise formula for permutative gate variants
  `P_{πD} · U · P_{πR}⁻¹`.
* `hadamardUnitary`, `hadamardVariant`, `orderOf_hadamardUnitary`, `card_image_hadamardVariant`:
  the order-2 radix-2 Hadamard gate and its `4` distinct permutative variants.
* `chMat`, `chUnitary`, `ch2Unitary`, `ch3Unitary`, `qft3Variant`, `chUnitary_sq`,
  `ch2Unitary_sq`, `ch3Unitary_sq`, `orderOf_chUnitary`, `card_image_qft3Variant`:
  the order-4 radix-3 Chrestenson gates `CH, CH₂, CH₃`, their transposition squares
  `(12), (02), (01)`, uniformization of computational basis states, and the `18` distinct
  permutative variants of `QFT(3)`.
* `chUnitary_eq_conj_swap12`, `ch2Unitary_eq_conj_swap01`, `ch3Unitary_eq_conj_swap02`,
  `ch2Unitary_eq_shiftPlus1_mul_ch_mul_shiftMinus1`,
  `ch3Unitary_eq_shiftMinus1_mul_ch_mul_shiftPlus1`: Chrestenson–`S₃` conjugation and coset
  identities.
* `barycenterVecA`, `barycenterVecB`, `barycenterVecC`, `chrestenson_barycenter_vectors`:
  the uniform barycenter states `A, B, C` and their cyclic images under `CH, CH₂, CH₃`.
* `sbMat`, `sbDaggerMat`, `sbUnitary`, `sbDaggerUnitary`, `sbUnitary_cube`,
  `sbUnitary_pow_six`, `orderOf_sbUnitary`, `sbVariant`, `sbDaggerVariant`,
  `card_image_sb_and_sbDagger`, `sbVariant_conj_permUnitary`, `sbUnitary_conj_permUnitary`:
  the order-12 non-QFT uniformizing qutrit gate `SB` (`SB³ = i P_{(02)}`, `SB⁶ = -I`), its
  adjoint `SB†`, their `6 + 6 = 12` distinct permutative variants, and permutation conjugation.
* `barycenterPhaseD`, `barycenterPhaseE`, `barycenterPhaseF`, `barycenterPhaseG`,
  `barycenterPhaseH`, `barycenterPhaseI`, `barycenterVecD`, `barycenterVecE`, `barycenterVecF`,
  `barycenterVecG`, `barycenterVecH`, `barycenterVecI`, `sbUnitary_barycenter_vectors`,
  `sbDaggerUnitary_barycenter_vectors`, `torusPhaseRatio`, `sbUnitary_basisVec_phaseRatio`,
  `sbDaggerUnitary_basisVec_phaseRatio`: normalized barycenter torus phase coordinates of the
  computational basis images under `SB` (`D = (ω², ω²), E = (ω, 1), F = (1, ω)`) and `SB†`
  (`G = (ω, ω), H = (ω², 1), I = (1, ω²)`).

## Source correspondence

* Section 1.3.1 (`manuscript.tex`, lines 373–598), Figure 13,
  Table 1, Figure 14,
  Figure 15, Figure 16,
  Figure 17, and Table 2:
  `hadamardUnitary`, `card_image_hadamardVariant`, `chUnitary`, `ch2Unitary`, `ch3Unitary`,
  `chUnitary_sq`, `ch2Unitary_sq`, `ch3Unitary_sq`, `orderOf_chUnitary`, `qft3Variant`,
  `card_image_qft3Variant`, `chrestenson_barycenter_vectors`, `sbUnitary`, `sbDaggerUnitary`,
  `sbUnitary_cube`, `orderOf_sbUnitary`, `card_image_sb_and_sbDagger`,
  `sbUnitary_barycenter_vectors`, `sbDaggerUnitary_barycenter_vectors`,
  `sbUnitary_basisVec_phaseRatio`, and `sbDaggerUnitary_basisVec_phaseRatio`.
* Section 2.1 (`manuscript.tex`, lines 637–644), Figure 19:
  `ch2Unitary_eq_conj_swap01`, `ch3Unitary_eq_conj_swap02`,
  `ch2Unitary_eq_shiftPlus1_mul_ch_mul_shiftMinus1`, and
  `ch3Unitary_eq_shiftMinus1_mul_ch_mul_shiftPlus1`.

## Formalization Notes

None in this module. (In Figure 16, the torus vertices
`D = (ω², ω²), E = (ω, 1), F = (1, ω)` are the phase-normalized images of `|2⟩, |1⟩, |0⟩`
respectively under `SB`, and of `|0⟩, |1⟩, |2⟩` under the `(02)`-permuted form `SB · P_{(02)}`;
both exact correspondences are recorded in `sbUnitary_barycenter_vectors` and
`sbUnitary_basisVec_phaseRatio`.)
-/

public section

noncomputable section

open Complex Matrix Metric TauCeti
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2510_01455

/-! ### Permutative variant matrix-entry formula and scalar helpers -/

/-- Entrywise formula for a two-sided basis-permuted unitary `P_{πD} * U * P_{πR}⁻¹`. -/
theorem permUnitary_mul_mul_inv_apply {n : ℕ} (πD πR : Equiv.Perm (Fin (n + 1)))
    (U : Matrix.unitaryGroup (Fin (n + 1)) ℂ) (i j : Fin (n + 1)) :
    ((permUnitary πD * U * (permUnitary πR)⁻¹ : Matrix.unitaryGroup (Fin (n + 1)) ℂ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) i j =
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (πD⁻¹ i) (πR⁻¹ j) := by
  rw [permUnitary_inv, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val]
  simp only [Matrix.mul_apply, permUnitary_apply, inv_inv]
  have hinner : ∀ x : Fin (n + 1),
      (∑ y : Fin (n + 1), (if πD⁻¹ i = y then (1 : ℂ) else 0) *
        (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) y x) =
      (U : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (πD⁻¹ i) x := fun x ↦ by
    rw [Finset.sum_eq_single (πD⁻¹ i) (fun k _ hk ↦ by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]) (by simp)]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  simp_rw [hinner]
  rw [Finset.sum_eq_single (πR⁻¹ j) (fun k _ hk ↦ by
    have hne : πR k ≠ j := fun h ↦ hk (h ▸ πR.symm_apply_apply k).symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]) (by simp)]
  have h1 : πR (πR⁻¹ j) = j := πR.apply_symm_apply j
  simp only [h1, ↓reduceIte, mul_one]

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem inv_sqrt_three_mul_self :
    ((Real.sqrt 3 : ℂ)⁻¹) * ((Real.sqrt 3 : ℂ)⁻¹) = (3 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private theorem inv_sqrt_three_sq_C :
    ((Real.sqrt 3 : ℂ)⁻¹) ^ 2 = (3 : ℂ)⁻¹ := by
  rw [sq]; exact inv_sqrt_three_mul_self

private theorem norm_sq_inv_sqrt_three_mul_omegaC_pow (k : ℕ) :
    ‖((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC ^ k‖ ^ 2 = 1 / 3 := by
  rw [norm_mul, norm_pow, norm_omegaC, one_pow, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), one_div, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

/-! ### Radix-2 Hadamard gate and 4 permutative variants -/

private theorem hadamardMat_mem_unitary :
    (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, -1]]) ∈
      Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, -1]]) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, -1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hstar]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, one_div, inv_sqrt_two_mul_self] <;>
    norm_num

/-- The radix-2 Hadamard gate `H = (1 / √2) [[1, 1], [1, -1]]` in `U(2)`. -/
def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, -1]], hadamardMat_mem_unitary⟩

@[simp]
theorem coe_hadamardUnitary :
    (hadamardUnitary : Matrix (Fin 2) (Fin 2) ℂ) =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) • Matrix.of ![![(1 : ℂ), 1], ![1, -1]] := by rfl

@[simp]
theorem hadamardUnitary_sq : hadamardUnitary ^ 2 = 1 := by
  apply Subtype.ext; rw [sq, Matrix.UnitaryGroup.mul_val, coe_hadamardUnitary]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, one_div, inv_sqrt_two_mul_self] <;>
    norm_num

/-- `H⁻¹ = H` in `U(2)`. -/
@[simp]
theorem hadamardUnitary_inv : hadamardUnitary⁻¹ = hadamardUnitary :=
  inv_eq_of_mul_eq_one_right (by rw [← sq, hadamardUnitary_sq])

/-- The order of the Hadamard gate `H` in `U(2)` is `2`. -/
theorem orderOf_hadamardUnitary : orderOf hadamardUnitary = 2 := by
  refine orderOf_eq_prime hadamardUnitary_sq fun h ↦ ?_
  have h11 := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
    (U : Matrix (Fin 2) (Fin 2) ℂ) 1 1) h
  simp only [coe_hadamardUnitary, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, mul_neg, mul_one, Matrix.UnitaryGroup.one_apply,
    Matrix.one_apply_eq] at h11
  have hre := congrArg Complex.re h11
  simp only [Complex.neg_re, Complex.ofReal_re, Complex.one_re] at hre
  linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]

/-- Permutative variants `P_{πD} * H * P_{πR}⁻¹` of the radix-2 Hadamard gate. -/
def hadamardVariant (πD πR : Equiv.Perm (Fin 2)) : Matrix.unitaryGroup (Fin 2) ℂ :=
  permUnitary πD * hadamardUnitary * (permUnitary πR)⁻¹

theorem hadamardVariant_def (πD πR : Equiv.Perm (Fin 2)) :
    hadamardVariant πD πR = permUnitary πD * hadamardUnitary * (permUnitary πR)⁻¹ := by rfl

@[simp]
theorem hadamardVariant_apply (πD πR : Equiv.Perm (Fin 2)) (i j : Fin 2) :
    (hadamardVariant πD πR : Matrix (Fin 2) (Fin 2) ℂ) i j =
      ((1 / Real.sqrt 2 : ℝ) : ℂ) * if πD⁻¹ i = 1 ∧ πR⁻¹ j = 1 then -1 else 1 := by
  rw [hadamardVariant_def, permUnitary_mul_mul_inv_apply, coe_hadamardUnitary]
  obtain ⟨a, ha⟩ : ∃ a : Fin 2, πD⁻¹ i = a := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin 2, πR⁻¹ j = b := ⟨_, rfl⟩
  rw [ha, hb]; fin_cases a <;> fin_cases b <;> simp

/-- The permutative Hadamard parameterization `(πD, πR) ↦ hadamardVariant πD πR` is injective. -/
theorem hadamardVariant_injective :
    Function.Injective (fun p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
      hadamardVariant p.1 p.2) := by
  rintro ⟨πD₁, πR₁⟩ ⟨πD₂, πR₂⟩ h; dsimp only at h
  have h' := congrArg (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦
    (U : Matrix (Fin 2) (Fin 2) ℂ) (πD₁ 1) (πR₁ 1)) h
  have hL : πD₁⁻¹ (πD₁ 1) = 1 ∧ πR₁⁻¹ (πR₁ 1) = 1 :=
    ⟨πD₁.symm_apply_apply 1, πR₁.symm_apply_apply 1⟩
  rw [hadamardVariant_apply, hadamardVariant_apply,
    ite_eq_left_iff.mpr (fun hn ↦ absurd hL hn), mul_neg, mul_one] at h'
  have hcond : πD₂⁻¹ (πD₁ 1) = 1 ∧ πR₂⁻¹ (πR₁ 1) = 1 := by
    by_contra hc
    rw [ite_eq_right_iff.mpr (fun hp ↦ absurd hp hc), mul_one] at h'
    have hre := congrArg Complex.re h'
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
  have perm_eq_of_one : ∀ σ τ : Equiv.Perm (Fin 2), σ 1 = τ 1 → σ = τ := by decide
  exact Prod.ext
    (perm_eq_of_one πD₁ πD₂ ((Equiv.symm_apply_eq πD₂).mp hcond.1))
    (perm_eq_of_one πR₁ πR₂ ((Equiv.symm_apply_eq πR₂).mp hcond.2))

/-- There are `4` distinct permutative variants of the radix-2 Hadamard gate. -/
theorem card_image_hadamardVariant :
    (Finset.univ.image (fun p : Equiv.Perm (Fin 2) × Equiv.Perm (Fin 2) ↦
      hadamardVariant p.1 p.2)).card = 4 := by
  rw [Finset.card_image_of_injective Finset.univ hadamardVariant_injective, Finset.card_univ,
    Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  decide

/-! ### Radix-3 Chrestenson gates, Figure 19 coset relations, and 18 QFT(3) forms -/

/-- Underlying matrix of the standard radix-3 Chrestenson gate `CH = QFT(3)`. -/
def chMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC ^ (i.val * j.val)

@[simp]
theorem chMat_apply (i j : Fin 3) :
    chMat i j = ((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC ^ (i.val * j.val) := by rfl

private theorem chMat_mem_unitary : chMat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, one_div, omegaC_pow_four] <;>
    ring_nf <;>
    (rw [inv_sqrt_three_sq_C];
     (repeat (first
       | rw [omegaC_cube]
       | rw [omegaC_pow_four]
       | rw [show omegaC ^ 5 = omegaC ^ 2 from (omegaC_pow_inj_mod 5 2).mpr rfl]
       | rw [show omegaC ^ 6 = 1 by rw [(omegaC_pow_inj_mod 6 0).mpr rfl, pow_zero]]
       | rw [show omegaC ^ 8 = omegaC ^ 2 from (omegaC_pow_inj_mod 8 2).mpr rfl]
       | rw [show omegaC ^ 9 = 1 by rw [(omegaC_pow_inj_mod 9 0).mpr rfl, pow_zero]]
       | rw [show omegaC ^ 10 = omegaC by rw [(omegaC_pow_inj_mod 10 1).mpr rfl, pow_one]]
       | rw [omegaC_sq_eq]));
     ring1)

/-- The standard radix-3 Chrestenson gate `CH = QFT(3)` in `U(3)`. -/
def chUnitary : Matrix.unitaryGroup (Fin 3) ℂ := ⟨chMat, chMat_mem_unitary⟩

/-- Entrywise formula for `chUnitary`. -/
theorem chUnitary_apply (i j : Fin 3) :
    (chUnitary : Matrix (Fin 3) (Fin 3) ℂ) i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC ^ (i.val * j.val) := by rfl

@[simp]
theorem coe_chUnitary :
    (chUnitary : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![1, 1, 1], ![1, omegaC, omegaC ^ 2], ![1, omegaC ^ 2, omegaC]] := by
  ext i j; rw [chUnitary_apply]
  fin_cases i <;> fin_cases j <;> simp [omegaC_pow_four]

/-- The second Chrestenson gate `CH₂`, obtained by conjugating `CH` by `SHIFT+1 = (012)`. -/
def ch2Unitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  permUnitary shiftPlus1Perm * chUnitary * (permUnitary shiftPlus1Perm)⁻¹

theorem ch2Unitary_def :
    ch2Unitary = permUnitary shiftPlus1Perm * chUnitary * (permUnitary shiftPlus1Perm)⁻¹ := by rfl

@[simp]
theorem coe_ch2Unitary :
    (ch2Unitary : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![omegaC, 1, omegaC ^ 2], ![1, 1, 1], ![omegaC ^ 2, 1, omegaC]] := by
  ext i j
  rw [ch2Unitary_def, permUnitary_mul_mul_inv_apply, shiftPlus1Perm_inv, chUnitary_apply]
  fin_cases i <;> fin_cases j <;> simp [omegaC_pow_four]

/-- The third Chrestenson gate `CH₃`, obtained by conjugating `CH` by `SHIFT-1 = (021)`. -/
def ch3Unitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  permUnitary shiftMinus1Perm * chUnitary * (permUnitary shiftMinus1Perm)⁻¹

theorem ch3Unitary_def :
    ch3Unitary = permUnitary shiftMinus1Perm * chUnitary * (permUnitary shiftMinus1Perm)⁻¹ := by
  rfl

@[simp]
theorem coe_ch3Unitary :
    (ch3Unitary : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![omegaC, omegaC ^ 2, 1], ![omegaC ^ 2, omegaC, 1], ![1, 1, 1]] := by
  ext i j
  rw [ch3Unitary_def, permUnitary_mul_mul_inv_apply, shiftMinus1Perm_inv, chUnitary_apply]
  fin_cases i <;> fin_cases j <;> simp [omegaC_pow_four]

/-- `CH ^ 2 = P_{(12)}`. -/
@[simp]
theorem chUnitary_sq : chUnitary ^ 2 = permUnitary (Equiv.swap 1 2) := by
  apply Subtype.ext; rw [sq, Matrix.UnitaryGroup.mul_val]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three, chUnitary_apply, chUnitary_apply, chUnitary_apply,
    chUnitary_apply, chUnitary_apply, chUnitary_apply, permUnitary_apply]
  have h12 : (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2 := by decide
  rw [h12]
  fin_cases i <;> fin_cases j <;>
    simp [Equiv.swap_apply_def, one_div, omegaC_pow_four] <;>
    ring_nf <;>
    (rw [inv_sqrt_three_sq_C];
     (try rw [omegaC_cube]);
     (try rw [omegaC_pow_four]);
     (try rw [omegaC_sq_eq]);
     ring1)

/-- `CH₂ ^ 2 = P_{(02)}`. -/
@[simp]
theorem ch2Unitary_sq : ch2Unitary ^ 2 = permUnitary (Equiv.swap 0 2) := by
  calc ch2Unitary ^ 2
      = (permUnitary shiftPlus1Perm * chUnitary * (permUnitary shiftPlus1Perm)⁻¹) *
          (permUnitary shiftPlus1Perm * chUnitary * (permUnitary shiftPlus1Perm)⁻¹) := by
          rw [sq, ch2Unitary_def]
    _ = permUnitary shiftPlus1Perm * chUnitary ^ 2 *
          (permUnitary shiftPlus1Perm)⁻¹ := by simp only [sq, mul_assoc, inv_mul_cancel_left]
    _ = permUnitary (shiftPlus1Perm * Equiv.swap 1 2 * shiftPlus1Perm⁻¹) := by
          rw [chUnitary_sq, permUnitary_inv, permUnitary_mul, permUnitary_mul]
    _ = permUnitary (Equiv.swap 0 2) := by rw [shiftPlus1Perm_conj_swap_one_two]

/-- `CH₃ ^ 2 = P_{(01)}`. -/
@[simp]
theorem ch3Unitary_sq : ch3Unitary ^ 2 = permUnitary (Equiv.swap 0 1) := by
  calc ch3Unitary ^ 2
      = (permUnitary shiftMinus1Perm * chUnitary * (permUnitary shiftMinus1Perm)⁻¹) *
          (permUnitary shiftMinus1Perm * chUnitary * (permUnitary shiftMinus1Perm)⁻¹) := by
          rw [sq, ch3Unitary_def]
    _ = permUnitary shiftMinus1Perm * chUnitary ^ 2 *
          (permUnitary shiftMinus1Perm)⁻¹ := by simp only [sq, mul_assoc, inv_mul_cancel_left]
    _ = permUnitary (shiftMinus1Perm * Equiv.swap 1 2 * shiftMinus1Perm⁻¹) := by
          rw [chUnitary_sq, permUnitary_inv, permUnitary_mul, permUnitary_mul]
    _ = permUnitary (Equiv.swap 0 1) := by rw [shiftMinus1Perm_conj_swap_one_two]

/-- `CH ^ 4 = 1`. -/
@[simp]
theorem chUnitary_pow_four : chUnitary ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, chUnitary_sq, sq, permUnitary_mul,
    Equiv.swap_mul_self, permUnitary_one]

/-- `CH₂ ^ 4 = 1`. -/
@[simp]
theorem ch2Unitary_pow_four : ch2Unitary ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ch2Unitary_sq, sq, permUnitary_mul,
    Equiv.swap_mul_self, permUnitary_one]

/-- `CH₃ ^ 4 = 1`. -/
@[simp]
theorem ch3Unitary_pow_four : ch3Unitary ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, ch3Unitary_sq, sq, permUnitary_mul,
    Equiv.swap_mul_self, permUnitary_one]

/-- `CH⁻¹ = CH ^ 3`. -/
theorem chUnitary_inv_eq_cube : chUnitary⁻¹ = chUnitary ^ 3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', chUnitary_pow_four])

/-- `CH₂⁻¹ = CH₂ ^ 3`. -/
theorem ch2Unitary_inv_eq_cube : ch2Unitary⁻¹ = ch2Unitary ^ 3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ch2Unitary_pow_four])

/-- `CH₃⁻¹ = CH₃ ^ 3`. -/
theorem ch3Unitary_inv_eq_cube : ch3Unitary⁻¹ = ch3Unitary ^ 3 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ', ch3Unitary_pow_four])

private theorem orderOf_eq_four_of_sq {U : Matrix.unitaryGroup (Fin 3) ℂ}
    {σ : Equiv.Perm (Fin 3)} (hσ : σ ≠ 1) (hsq : U ^ 2 = permUnitary σ) (hσ2 : σ * σ = 1) :
    orderOf U = 4 := by
  have h4 : U ^ (2 ^ 2) = 1 := by
    rw [show (2 ^ 2 : ℕ) = 2 * 2 by rfl, pow_mul, hsq, sq, permUnitary_mul, hσ2, permUnitary_one]
  refine orderOf_eq_prime_pow (n := 1) ?_ h4
  rw [pow_one, hsq]
  intro h; exact absurd (permUnitary_injective (h.trans permUnitary_one.symm)) hσ

/-- The order of `CH` in `U(3)` is `4`. -/
theorem orderOf_chUnitary : orderOf chUnitary = 4 :=
  orderOf_eq_four_of_sq (by decide) chUnitary_sq (Equiv.swap_mul_self 1 2)

/-- The order of `CH₂` in `U(3)` is `4`. -/
theorem orderOf_ch2Unitary : orderOf ch2Unitary = 4 :=
  orderOf_eq_four_of_sq (by decide) ch2Unitary_sq (Equiv.swap_mul_self 0 2)

/-- The order of `CH₃` in `U(3)` is `4`. -/
theorem orderOf_ch3Unitary : orderOf ch3Unitary = 4 :=
  orderOf_eq_four_of_sq (by decide) ch3Unitary_sq (Equiv.swap_mul_self 0 1)

/-- The transposition `P_{(12)}` commutes with `CH` (`P_{(12)} = CH²`). -/
theorem swap_one_two_comm_chUnitary :
    permUnitary (Equiv.swap 1 2) * chUnitary = chUnitary * permUnitary (Equiv.swap 1 2) := by
  rw [← chUnitary_sq, sq, mul_assoc]

/-- Conjugating `CH` by `P_{(12)}` leaves `CH` fixed. -/
theorem chUnitary_eq_conj_swap12 :
    chUnitary =
      permUnitary (Equiv.swap 1 2) * chUnitary * (permUnitary (Equiv.swap 1 2))⁻¹ := by
  rw [swap_one_two_comm_chUnitary, mul_inv_cancel_right]

/-- Conjugating `CH` by `P_{(01)}` produces `CH₂` (`(012) = (01)(12)` and `P_{(12)}` commutes with
`CH`). -/
theorem ch2Unitary_eq_conj_swap01 :
    ch2Unitary =
      permUnitary (Equiv.swap 0 1) * chUnitary * (permUnitary (Equiv.swap 0 1))⁻¹ := by
  rw [ch2Unitary_def, ← swap_zero_one_mul_swap_one_two, ← permUnitary_mul, _root_.mul_inv_rev,
    mul_assoc (permUnitary (Equiv.swap 0 1)), swap_one_two_comm_chUnitary]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Conjugating `CH` by `P_{(02)}` produces `CH₃` (`(021) = (02)(12)` and `P_{(12)}` commutes with
`CH`). -/
theorem ch3Unitary_eq_conj_swap02 :
    ch3Unitary =
      permUnitary (Equiv.swap 0 2) * chUnitary * (permUnitary (Equiv.swap 0 2))⁻¹ := by
  rw [ch3Unitary_def, ← swap_zero_two_mul_swap_one_two, ← permUnitary_mul, _root_.mul_inv_rev,
    mul_assoc (permUnitary (Equiv.swap 0 2)), swap_one_two_comm_chUnitary]
  simp only [mul_assoc, mul_inv_cancel_left]

/-- Coset identity `CH₂ = P_{(012)} · CH · P_{(021)}`. -/
theorem ch2Unitary_eq_shiftPlus1_mul_ch_mul_shiftMinus1 :
    ch2Unitary = permUnitary shiftPlus1Perm * chUnitary * permUnitary shiftMinus1Perm := by
  rw [ch2Unitary_def, permUnitary_inv, shiftPlus1Perm_inv]

/-- Coset identity `CH₃ = P_{(021)} · CH · P_{(012)}`. -/
theorem ch3Unitary_eq_shiftMinus1_mul_ch_mul_shiftPlus1 :
    ch3Unitary = permUnitary shiftMinus1Perm * chUnitary * permUnitary shiftPlus1Perm := by
  rw [ch3Unitary_def, permUnitary_inv, shiftMinus1Perm_inv]

/-- Permutative variants `P_{πD} * CH * P_{πR}⁻¹` of `QFT(3)`. -/
def qft3Variant (πD πR : Equiv.Perm (Fin 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  permUnitary πD * chUnitary * (permUnitary πR)⁻¹

theorem qft3Variant_def (πD πR : Equiv.Perm (Fin 3)) :
    qft3Variant πD πR = permUnitary πD * chUnitary * (permUnitary πR)⁻¹ := by rfl

@[simp]
theorem qft3Variant_apply (πD πR : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (qft3Variant πD πR : Matrix (Fin 3) (Fin 3) ℂ) i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC ^ ((πD⁻¹ i).val * (πR⁻¹ j).val) := by
  rw [qft3Variant_def, permUnitary_mul_mul_inv_apply, chUnitary_apply]

/-- Transposing `qft3Variant πD πR` swaps `(πD, πR) ↦ (πR, πD)`. -/
theorem qft3Variant_transpose (πD πR : Equiv.Perm (Fin 3)) :
    (qft3Variant πD πR : Matrix (Fin 3) (Fin 3) ℂ)ᵀ =
      (qft3Variant πR πD : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j; rw [Matrix.transpose_apply, qft3Variant_apply, qft3Variant_apply, mul_comm (πD⁻¹ j).val]

/-- Every `QFT(3)` variant maps each computational basis state to a uniform superposition. -/
theorem qft3Variant_uniformizes_basis (πD πR : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    ‖((qft3Variant πD πR : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec j) i‖ ^ 2 = 1 / 3 := by
  rw [basisVec_def, Matrix.mulVec_single_one, Matrix.col_apply, qft3Variant_apply]
  exact norm_sq_inv_sqrt_three_mul_omegaC_pow _

/-- `CH` maps every computational basis state to a uniform superposition. -/
theorem chUnitary_uniformizes_basis (i j : Fin 3) :
    ‖((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec j) i‖ ^ 2 = 1 / 3 := by
  have h1 : chUnitary = qft3Variant 1 1 := by simp [qft3Variant_def]
  rw [h1]; exact qft3Variant_uniformizes_basis 1 1 i j

/-- `CH₂` maps every computational basis state to a uniform superposition. -/
theorem ch2Unitary_uniformizes_basis (i j : Fin 3) :
    ‖((ch2Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec j) i‖ ^ 2 = 1 / 3 := by
  rw [ch2Unitary_def, ← qft3Variant_def]
  exact qft3Variant_uniformizes_basis shiftPlus1Perm shiftPlus1Perm i j

/-- `CH₃` maps every computational basis state to a uniform superposition. -/
theorem ch3Unitary_uniformizes_basis (i j : Fin 3) :
    ‖((ch3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec j) i‖ ^ 2 = 1 / 3 := by
  rw [ch3Unitary_def, ← qft3Variant_def]
  exact qft3Variant_uniformizes_basis shiftMinus1Perm shiftMinus1Perm i j

/-- Barycenter uniform state `A = (|0⟩ + |1⟩ + |2⟩) / √3`. -/
def barycenterVecA : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, 1]

/-- Barycenter uniform state `B = (|0⟩ + ω|1⟩ + ω²|2⟩) / √3`. -/
def barycenterVecB : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC, omegaC ^ 2]

/-- Barycenter uniform state `C = (|0⟩ + ω²|1⟩ + ω|2⟩) / √3`. -/
def barycenterVecC : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC ^ 2, omegaC]

theorem barycenterVecA_def : barycenterVecA = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, 1] := by rfl
theorem barycenterVecB_def :
    barycenterVecB = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC, omegaC ^ 2] := by rfl
theorem barycenterVecC_def :
    barycenterVecC = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC ^ 2, omegaC] := by rfl

/-- Cyclic `(A, B, C) → (C, A, B) → (B, C, A)` action of `CH`, `CH₂`, `CH₃` on `|0⟩, |1⟩, |2⟩`. -/
theorem chrestenson_barycenter_vectors :
    ((chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0 = barycenterVecA ∧
     (chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1 = barycenterVecB ∧
     (chUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2 = barycenterVecC) ∧
    ((ch2Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0 = omegaC • barycenterVecC ∧
     (ch2Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1 = barycenterVecA ∧
     (ch2Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2 = omegaC ^ 2 • barycenterVecB) ∧
    ((ch3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0 = omegaC • barycenterVecB ∧
     (ch3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1 = omegaC ^ 2 • barycenterVecC ∧
     (ch3Unitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2 = barycenterVecA) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;> simp [barycenterVecA_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;> simp [barycenterVecB_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;> simp [barycenterVecC_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;>
      simp [barycenterVecC_def] <;> ring_nf
    rw [omegaC_cube, mul_one]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;> simp [barycenterVecA_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;>
      simp [barycenterVecB_def] <;> ring_nf <;>
      first | rw [omegaC_cube, mul_one] | rw [omegaC_pow_four]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;>
      simp [barycenterVecB_def] <;> ring_nf
    rw [omegaC_cube, mul_one]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;>
      simp [barycenterVecC_def] <;> ring_nf <;>
      first | rw [omegaC_cube, mul_one] | rw [omegaC_pow_four]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]; fin_cases i <;> simp [barycenterVecA_def]

/-- There are `18` distinct permutative variants of `QFT(3)` among the `36` pairs in `S₃ × S₃`. -/
theorem card_image_qft3Variant :
    (Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
      qft3Variant p.1 p.2)).card = 18 := by
  let T : Finset (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1, Equiv.swap 0 2}
  have hT_card : T.card = 3 := by decide
  have hcoset : ∀ π : Equiv.Perm (Fin 3),
      π ∈ T ∨ ∃ π' ∈ T, π = π' * Equiv.swap 1 2 := by
    have hall : ∀ π : Equiv.Perm (Fin 3),
        π = 1 ∨ π = Equiv.swap 0 1 ∨ π = Equiv.swap 0 2 ∨
        π = Equiv.swap 1 2 ∨ π = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
        π = Equiv.swap 0 2 * Equiv.swap 1 2 := by decide
    intro π; rcases hall π with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [T]
  have himage :
      Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
        qft3Variant p.1 p.2) =
      (T ×ˢ Finset.univ).image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
        qft3Variant p.1 p.2) := by
    refine Finset.Subset.antisymm ?_ (Finset.image_subset_image (Finset.subset_univ _))
    rintro U hU; rw [Finset.mem_image] at hU; obtain ⟨⟨πD, πR⟩, -, rfl⟩ := hU
    rw [Finset.mem_image]
    rcases hcoset πD with hmem | ⟨πD', hmem, rfl⟩
    · exact ⟨(πD, πR), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, rfl⟩
    · refine ⟨(πD', πR * Equiv.swap 1 2),
        Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, ?_⟩
      dsimp only [qft3Variant]
      rw [← permUnitary_mul πR (Equiv.swap 1 2), _root_.mul_inv_rev,
        permUnitary_inv (Equiv.swap 1 2), Equiv.swap_inv,
        ← permUnitary_mul πD' (Equiv.swap 1 2)]
      calc permUnitary πD' * chUnitary * (permUnitary (Equiv.swap 1 2) * (permUnitary πR)⁻¹)
          = permUnitary πD' * (chUnitary * permUnitary (Equiv.swap 1 2)) *
              (permUnitary πR)⁻¹ := by simp only [mul_assoc]
        _ = permUnitary πD' * permUnitary (Equiv.swap 1 2) * chUnitary *
              (permUnitary πR)⁻¹ := by
              rw [← swap_one_two_comm_chUnitary]; simp only [mul_assoc]
  have hinj : Set.InjOn (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
      qft3Variant p.1 p.2)
      (T ×ˢ Finset.univ : Finset (Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3))) := by
    rintro ⟨πD₁, πR₁⟩ hp₁ ⟨πD₂, πR₂⟩ hp₂ heq
    dsimp only at heq; rw [Finset.coe_product, Set.mem_prod] at hp₁ hp₂
    have hrow0 : ∀ (πD πR : Equiv.Perm (Fin 3)) (i : Fin 3),
        (qft3Variant πD πR : Matrix (Fin 3) (Fin 3) ℂ) i 0 =
          (qft3Variant πD πR : Matrix (Fin 3) (Fin 3) ℂ) i 1 ↔ i = πD 0 := by
      intro πD πR i; rw [qft3Variant_apply, qft3Variant_apply]
      have hne : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
      rw [mul_right_inj' hne, omegaC_pow_inj_mod]
      have h01 : πR⁻¹ 0 ≠ πR⁻¹ 1 := fun h ↦ absurd (πR⁻¹.injective h) (by decide)
      constructor
      · intro hmod; by_contra hi
        have hi0 : πD⁻¹ i ≠ 0 := fun h ↦ hi ((Equiv.symm_apply_eq πD).mp h)
        obtain ⟨di, hdi⟩ : ∃ di : Fin 3, πD⁻¹ i = di := ⟨πD⁻¹ i, rfl⟩
        obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 3, πR⁻¹ 0 = r0 := ⟨πR⁻¹ 0, rfl⟩
        obtain ⟨r1, hr1⟩ : ∃ r1 : Fin 3, πR⁻¹ 1 = r1 := ⟨πR⁻¹ 1, rfl⟩
        fin_cases di <;> fin_cases r0 <;> fin_cases r1 <;> simp_all
      · rintro rfl; simp [πD.symm_apply_apply 0]
    have h0eq : πD₁ 0 = πD₂ 0 := by
      have h1 := (hrow0 πD₁ πR₁ (πD₁ 0)).mpr rfl; rw [heq, hrow0] at h1; exact h1
    have hπD : πD₁ = πD₂ := by
      have hm₁ : πD₁ ∈ T := hp₁.1; have hm₂ : πD₂ ∈ T := hp₂.1
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
      rcases hm₁ with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl | rfl <;>
        first | rfl | exact absurd h0eq (by decide)
    subst hπD; rw [qft3Variant_def, qft3Variant_def] at heq
    exact Prod.ext rfl (permUnitary_injective (inv_injective (mul_left_cancel heq)))
  rw [himage, Finset.card_image_of_injOn hinj, Finset.card_product, hT_card, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-! ### Non-QFT uniformizing gates `SB` and `SB†`, 12 variants, and Figures 16–17 torus images -/

/-- Underlying matrix of the non-QFT uniformizing qutrit gate `SB`. -/
def sbMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ ((1 / Real.sqrt 3 : ℝ) : ℂ) * if j = Equiv.swap 0 2 i then omegaC else 1

/-- Underlying matrix of `SB†`. -/
def sbDaggerMat : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    ((1 / Real.sqrt 3 : ℝ) : ℂ) * if j = Equiv.swap 0 2 i then omegaC ^ 2 else 1

@[simp]
theorem sbMat_apply (i j : Fin 3) :
    sbMat i j = ((1 / Real.sqrt 3 : ℝ) : ℂ) * if j = Equiv.swap 0 2 i then omegaC else 1 := by rfl

@[simp]
theorem sbDaggerMat_apply (i j : Fin 3) :
    sbDaggerMat i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * if j = Equiv.swap 0 2 i then omegaC ^ 2 else 1 := by rfl

@[simp]
private theorem conj_omegaC : (starRingEnd ℂ) omegaC = omegaC ^ 2 := star_omegaC

private theorem sbMat_mem_unitary : sbMat ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.star_apply, Equiv.swap_apply_def,
      one_div] <;>
    ring_nf <;>
    ((try rw [omegaC_cube]);
     (try rw [omegaC_sq_eq]);
     rw [inv_sqrt_three_sq_C];
     ring1)

private theorem sbDaggerMat_eq_star_sbMat : sbDaggerMat = star sbMat := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, Equiv.swap_apply_def]

/-- The non-QFT uniformizing qutrit gate `SB` in `U(3)`. -/
def sbUnitary : Matrix.unitaryGroup (Fin 3) ℂ := ⟨sbMat, sbMat_mem_unitary⟩

/-- The adjoint `SB†` of `SB` in `U(3)`. -/
def sbDaggerUnitary : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨sbDaggerMat, sbDaggerMat_eq_star_sbMat ▸ Unitary.star_mem sbMat_mem_unitary⟩

/-- Entrywise formula for `sbUnitary`. -/
theorem sbUnitary_apply (i j : Fin 3) :
    (sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * if j = Equiv.swap 0 2 i then omegaC else 1 := by rfl

/-- Entrywise formula for `sbDaggerUnitary`. -/
theorem sbDaggerUnitary_apply (i j : Fin 3) :
    (sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) * if j = Equiv.swap 0 2 i then omegaC ^ 2 else 1 := by rfl

/-- `SB† = star SB`. -/
theorem sbDaggerUnitary_eq_star : sbDaggerUnitary = star sbUnitary :=
  Subtype.ext sbDaggerMat_eq_star_sbMat

@[simp]
theorem sbDaggerUnitary_eq_inv : sbDaggerUnitary = sbUnitary⁻¹ := by
  rw [sbDaggerUnitary_eq_star, Unitary.star_eq_inv]

@[simp]
theorem coe_sbUnitary :
    (sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![1, 1, omegaC], ![1, omegaC, 1], ![omegaC, 1, 1]] := by
  ext i j; rw [sbUnitary_apply]; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Matrix entries of `SB†`. -/
theorem coe_sbDaggerUnitary :
    (sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![1, 1, omegaC ^ 2], ![1, omegaC ^ 2, 1], ![omegaC ^ 2, 1, 1]] := by
  ext i j; rw [sbDaggerUnitary_apply]; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- `SB ^ 3 = i • P_{(02)}` as `3 × 3` matrices. -/
theorem sbUnitary_cube :
    ((sbUnitary ^ 3 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Complex.I • (permUnitary (Equiv.swap (0 : Fin 3) 2) : Matrix (Fin 3) (Fin 3) ℂ) := by
  have hinv_sqrt_cube :
      ((Real.sqrt 3 : ℂ)⁻¹) ^ 3 * (3 * Real.sqrt 3) = 1 := by
    have hR : (Real.sqrt 3)⁻¹ ^ 3 * (3 * Real.sqrt 3) = 1 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp; nlinarith
    exact_mod_cast hR
  have hdiag : ((Real.sqrt 3 : ℂ)⁻¹) ^ 3 * (3 + 6 * omegaC) = Complex.I := by
    have h12 : (3 + 6 * omegaC : ℂ) = (3 * Real.sqrt 3) * Complex.I := by
      calc (3 + 6 * omegaC : ℂ) = 3 * (1 + 2 * omegaC) := by ring
        _ = (3 * Real.sqrt 3) * Complex.I := by rw [one_add_two_mul_omegaC]; ring
    calc ((Real.sqrt 3 : ℂ)⁻¹) ^ 3 * (3 + 6 * omegaC)
        = (((Real.sqrt 3 : ℂ)⁻¹) ^ 3 * (3 * Real.sqrt 3)) * Complex.I := by rw [h12]; ring
      _ = Complex.I := by rw [hinv_sqrt_cube, one_mul]
  have hcube : sbUnitary ^ 3 = sbUnitary * (sbUnitary * sbUnitary) := by
    simp [pow_succ, mul_assoc]
  rw [hcube, Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val, coe_sbUnitary]
  have h02 : (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 := by decide
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, permUnitary_apply, h02]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Equiv.swap_apply_def, one_div] <;>
    ring_nf <;>
    first
    | (rw [omegaC_cube]; linear_combination hdiag)
    | (rw [omegaC_sq_eq]; ring1)

/-- `SB ^ 6 = -1` in `U(3)`. -/
@[simp]
theorem sbUnitary_pow_six : sbUnitary ^ 6 = -1 := by
  apply Subtype.ext
  have h6 : ((sbUnitary ^ 6 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      ((sbUnitary ^ 3 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) *
        ((sbUnitary ^ 3 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) := by
    rw [show (6 : ℕ) = 3 + 3 by rfl, pow_add, Matrix.UnitaryGroup.mul_val]
  rw [h6, sbUnitary_cube, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.I_mul_I,
    ← Matrix.UnitaryGroup.mul_val, permUnitary_mul, Equiv.swap_mul_self, permUnitary_one,
    Matrix.UnitaryGroup.one_val, neg_one_smul]
  rfl

/-- `SB ^ 12 = 1` in `U(3)`. -/
@[simp]
theorem sbUnitary_pow_twelve : sbUnitary ^ 12 = 1 := by
  calc sbUnitary ^ 12 = (sbUnitary ^ 6) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [sbUnitary_pow_six, neg_one_sq]

/-- The order of `SB` in `U(3)` is `12`. -/
theorem orderOf_sbUnitary : orderOf sbUnitary = 12 := by
  refine orderOf_eq_of_pow_and_pow_div_prime sbUnitary_pow_twelve fun p hp hdvd ↦ ?_
  have hle : p ≤ 12 := Nat.le_of_dvd (by decide) hdvd
  interval_cases p <;> try exact absurd hp (by decide)
  all_goals try exact absurd hdvd (by decide)
  · intro h
    change sbUnitary ^ 6 = 1 at h
    rw [sbUnitary_pow_six] at h
    have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 3) ℂ ↦
      (U : Matrix (Fin 3) (Fin 3) ℂ) 0 0) h
    have hneg : ((-1 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) 0 0 = -1 := rfl
    rw [hneg, Matrix.UnitaryGroup.one_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  · intro h
    change sbUnitary ^ 4 = 1 at h
    have h4 : ((sbUnitary ^ 4 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
        (sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *
          ((sbUnitary ^ 3 : Matrix.unitaryGroup (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) := by
      rw [show (4 : ℕ) = 1 + 3 by rfl, pow_add, pow_one, Matrix.UnitaryGroup.mul_val]
    have h00 := congrArg (fun U : Matrix.unitaryGroup (Fin 3) ℂ ↦
      (U : Matrix (Fin 3) (Fin 3) ℂ) 0 0) h
    have h02 : (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 := by decide
    rw [h4, sbUnitary_cube, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.UnitaryGroup.one_apply,
      Matrix.one_apply_eq] at h00
    simp only [permUnitary_apply, h02, Equiv.swap_apply_def, Fin.reduceEq, ↓reduceIte,
      mul_zero, mul_one, zero_add, sbUnitary_apply] at h00
    have hnorm := congrArg (fun z : ℂ ↦ ‖z‖ ^ 2) h00
    have h13 : ‖((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC‖ ^ 2 = 1 / 3 := by
      have h1 := norm_sq_inv_sqrt_three_mul_omegaC_pow 1
      rwa [pow_one] at h1
    rw [norm_mul, Complex.norm_I, one_mul, h13, norm_one] at hnorm
    norm_num at hnorm

/-- The order of `SB†` in `U(3)` is `12`. -/
theorem orderOf_sbDaggerUnitary : orderOf sbDaggerUnitary = 12 := by
  rw [sbDaggerUnitary_eq_inv, orderOf_inv, orderOf_sbUnitary]

/-- Permutative variants `P_{πD} * SB * P_{πR}⁻¹` of the non-QFT gate `SB`. -/
def sbVariant (πD πR : Equiv.Perm (Fin 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  permUnitary πD * sbUnitary * (permUnitary πR)⁻¹

/-- Permutative variants `P_{πD} * SB† * P_{πR}⁻¹` of `SB†`. -/
def sbDaggerVariant (πD πR : Equiv.Perm (Fin 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  permUnitary πD * sbDaggerUnitary * (permUnitary πR)⁻¹

theorem sbVariant_def (πD πR : Equiv.Perm (Fin 3)) :
    sbVariant πD πR = permUnitary πD * sbUnitary * (permUnitary πR)⁻¹ := by rfl

theorem sbDaggerVariant_def (πD πR : Equiv.Perm (Fin 3)) :
    sbDaggerVariant πD πR = permUnitary πD * sbDaggerUnitary * (permUnitary πR)⁻¹ := by rfl

@[simp]
theorem sbVariant_apply (πD πR : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (sbVariant πD πR : Matrix (Fin 3) (Fin 3) ℂ) i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) *
        if j = (πR * Equiv.swap 0 2 * πD⁻¹ : Equiv.Perm (Fin 3)) i then omegaC else 1 := by
  rw [sbVariant_def, permUnitary_mul_mul_inv_apply, sbUnitary_apply]
  have hcond : (πR⁻¹ j = Equiv.swap 0 2 (πD⁻¹ i)) ↔
      (j = (πR * Equiv.swap 0 2 * πD⁻¹ : Equiv.Perm (Fin 3)) i) := by
    simp only [Equiv.Perm.mul_apply]
    exact eq_comm.trans ((Equiv.eq_symm_apply πR).trans eq_comm)
  simp only [hcond]

@[simp]
theorem sbDaggerVariant_apply (πD πR : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (sbDaggerVariant πD πR : Matrix (Fin 3) (Fin 3) ℂ) i j =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) *
        if j = (πR * Equiv.swap 0 2 * πD⁻¹ : Equiv.Perm (Fin 3)) i then omegaC ^ 2 else 1 := by
  rw [sbDaggerVariant_def, permUnitary_mul_mul_inv_apply, sbDaggerUnitary_apply]
  have hcond : (πR⁻¹ j = Equiv.swap 0 2 (πD⁻¹ i)) ↔
      (j = (πR * Equiv.swap 0 2 * πD⁻¹ : Equiv.Perm (Fin 3)) i) := by
    simp only [Equiv.Perm.mul_apply]
    exact eq_comm.trans ((Equiv.eq_symm_apply πR).trans eq_comm)
  simp only [hcond]

/-- Matrix form of the `(012)`-conjugated variant of `SB`. -/
theorem sbVariant_shiftPlus1 :
    (sbVariant shiftPlus1Perm shiftPlus1Perm : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![1, omegaC, 1], ![omegaC, 1, 1], ![1, 1, omegaC]] := by
  ext i j; rw [sbVariant_apply, shiftPlus1Perm_conj_swap_zero_two]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Matrix form of the `(021)`-conjugated variant of `SB`. -/
theorem sbVariant_shiftMinus1 :
    (sbVariant shiftMinus1Perm shiftMinus1Perm : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![omegaC, 1, 1], ![1, 1, omegaC], ![1, omegaC, 1]] := by
  ext i j; rw [sbVariant_apply, shiftMinus1Perm_conj_swap_zero_two]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Matrix form of the `(012)`-conjugated variant of `SB†`. -/
theorem sbDaggerVariant_shiftPlus1 :
    (sbDaggerVariant shiftPlus1Perm shiftPlus1Perm : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![1, omegaC ^ 2, 1], ![omegaC ^ 2, 1, 1], ![1, 1, omegaC ^ 2]] := by
  ext i j; rw [sbDaggerVariant_apply, shiftPlus1Perm_conj_swap_zero_two]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Matrix form of the `(021)`-conjugated variant of `SB†`. -/
theorem sbDaggerVariant_shiftMinus1 :
    (sbDaggerVariant shiftMinus1Perm shiftMinus1Perm : Matrix (Fin 3) (Fin 3) ℂ) =
      ((1 / Real.sqrt 3 : ℝ) : ℂ) •
        Matrix.of ![![omegaC ^ 2, 1, 1], ![1, 1, omegaC ^ 2], ![1, omegaC ^ 2, 1]] := by
  ext i j; rw [sbDaggerVariant_apply, shiftMinus1Perm_conj_swap_zero_two]
  fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- `SB` maps every computational basis state to a uniform superposition. -/
theorem sbUnitary_uniformizes_basis (i j : Fin 3) :
    ‖((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec j) i‖ ^ 2 = 1 / 3 := by
  rw [basisVec_def, Matrix.mulVec_single_one, Matrix.col_apply, sbUnitary_apply]
  split_ifs <;> simp

/-- `SB†` maps every computational basis state to a uniform superposition. -/
theorem sbDaggerUnitary_uniformizes_basis (i j : Fin 3) :
    ‖((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec j) i‖ ^ 2 = 1 / 3 := by
  rw [basisVec_def, Matrix.mulVec_single_one, Matrix.col_apply, sbDaggerUnitary_apply]
  split_ifs
  · exact norm_sq_inv_sqrt_three_mul_omegaC_pow 2
  · simp

/-- Barycenter torus phase `D = (ω², ω²)` in `Circle × Circle`. -/
def barycenterPhaseD : Circle × Circle := (omegaCircle ^ 2, omegaCircle ^ 2)
/-- Barycenter torus phase `E = (ω, 1)` in `Circle × Circle`. -/
def barycenterPhaseE : Circle × Circle := (omegaCircle, 1)
/-- Barycenter torus phase `F = (1, ω)` in `Circle × Circle`. -/
def barycenterPhaseF : Circle × Circle := (1, omegaCircle)

/-- Barycenter torus phase `G = (ω, ω)` in `Circle × Circle`. -/
def barycenterPhaseG : Circle × Circle := (omegaCircle, omegaCircle)
/-- Barycenter torus phase `H = (ω², 1)` in `Circle × Circle`. -/
def barycenterPhaseH : Circle × Circle := (omegaCircle ^ 2, 1)
/-- Barycenter torus phase `I = (1, ω²)` in `Circle × Circle`. -/
def barycenterPhaseI : Circle × Circle := (1, omegaCircle ^ 2)

@[simp] theorem barycenterPhaseD_fst : barycenterPhaseD.1 = omegaCircle ^ 2 := by rfl
@[simp] theorem barycenterPhaseD_snd : barycenterPhaseD.2 = omegaCircle ^ 2 := by rfl
@[simp] theorem barycenterPhaseE_fst : barycenterPhaseE.1 = omegaCircle := by rfl
@[simp] theorem barycenterPhaseE_snd : barycenterPhaseE.2 = 1 := by rfl
@[simp] theorem barycenterPhaseF_fst : barycenterPhaseF.1 = 1 := by rfl
@[simp] theorem barycenterPhaseF_snd : barycenterPhaseF.2 = omegaCircle := by rfl
@[simp] theorem barycenterPhaseG_fst : barycenterPhaseG.1 = omegaCircle := by rfl
@[simp] theorem barycenterPhaseG_snd : barycenterPhaseG.2 = omegaCircle := by rfl
@[simp] theorem barycenterPhaseH_fst : barycenterPhaseH.1 = omegaCircle ^ 2 := by rfl
@[simp] theorem barycenterPhaseH_snd : barycenterPhaseH.2 = 1 := by rfl
@[simp] theorem barycenterPhaseI_fst : barycenterPhaseI.1 = 1 := by rfl
@[simp] theorem barycenterPhaseI_snd : barycenterPhaseI.2 = omegaCircle ^ 2 := by rfl

/-- Normalized uniform barycenter state `D = (|0⟩ + ω²|1⟩ + ω²|2⟩) / √3`. -/
def barycenterVecD : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC ^ 2, omegaC ^ 2]
/-- Normalized uniform barycenter state `E = (|0⟩ + ω|1⟩ + |2⟩) / √3`. -/
def barycenterVecE : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC, 1]
/-- Normalized uniform barycenter state `F = (|0⟩ + |1⟩ + ω|2⟩) / √3`. -/
def barycenterVecF : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, omegaC]

/-- Normalized uniform barycenter state `G = (|0⟩ + ω|1⟩ + ω|2⟩) / √3`. -/
def barycenterVecG : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC, omegaC]
/-- Normalized uniform barycenter state `H = (|0⟩ + ω²|1⟩ + |2⟩) / √3`. -/
def barycenterVecH : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC ^ 2, 1]
/-- Normalized uniform barycenter state `I = (|0⟩ + |1⟩ + ω²|2⟩) / √3`. -/
def barycenterVecI : Fin 3 → ℂ := ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, omegaC ^ 2]

theorem barycenterVecD_def :
    barycenterVecD = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC ^ 2, omegaC ^ 2] := by rfl
theorem barycenterVecE_def :
    barycenterVecE = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC, 1] := by rfl
theorem barycenterVecF_def :
    barycenterVecF = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, omegaC] := by rfl
theorem barycenterVecG_def :
    barycenterVecG = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC, omegaC] := by rfl
theorem barycenterVecH_def :
    barycenterVecH = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, omegaC ^ 2, 1] := by rfl
theorem barycenterVecI_def :
    barycenterVecI = ((1 / Real.sqrt 3 : ℝ) : ℂ) • ![1, 1, omegaC ^ 2] := by rfl

/-- Images of `|0⟩, |1⟩, |2⟩` under `SB` in terms of the normalized barycenter vectors
`D, E, F`: `SB |0⟩ = F`, `SB |1⟩ = E`, and `SB |2⟩ = ω • D`. -/
theorem sbUnitary_barycenter_vectors :
    (sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0 = barycenterVecF ∧
    (sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1 = barycenterVecE ∧
    (sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2 = omegaC • barycenterVecD := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]
    fin_cases i <;> simp [barycenterVecF_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]
    fin_cases i <;> simp [barycenterVecE_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]
    fin_cases i <;> simp [barycenterVecD_def] <;>
      ring_nf <;> (rw [omegaC_cube]; ring1)

/-- Images of `|0⟩, |1⟩, |2⟩` under `SB†` in terms of the normalized barycenter vectors
`G, H, I`: `SB† |0⟩ = I`, `SB† |1⟩ = H`, and `SB† |2⟩ = ω² • G`. -/
theorem sbDaggerUnitary_barycenter_vectors :
    (sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0 = barycenterVecI ∧
    (sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1 = barycenterVecH ∧
    (sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2 = omegaC ^ 2 • barycenterVecG := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]
    fin_cases i <;> simp [barycenterVecI_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]
    fin_cases i <;> simp [barycenterVecH_def]
  · ext i; rw [basisVec_def, Matrix.mulVec_single_one]
    fin_cases i <;> simp [barycenterVecG_def] <;>
      ring_nf <;> (rw [omegaC_cube]; ring1)

/-- First-coordinate-normalized phase ratios `((z 0)⁻¹ * z 1, (z 0)⁻¹ * z 2)` of a qutrit state
vector `z : Fin 3 → ℂ` on the open locus `z 0 ≠ 0`. -/
def torusPhaseRatio (z : Fin 3 → ℂ) : ℂ × ℂ :=
  ((z 0)⁻¹ * z 1, (z 0)⁻¹ * z 2)

@[simp]
theorem torusPhaseRatio_apply (z : Fin 3 → ℂ) :
    torusPhaseRatio z = ((z 0)⁻¹ * z 1, (z 0)⁻¹ * z 2) := by rfl

/-- First-coordinate nonvanishing and normalized barycenter torus phase coordinates
`(z₀⁻¹ z₁, z₀⁻¹ z₂)` for columns `0, 1, 2` of `SB`: column `0` gives `F = (1, ω)`, column `1`
gives `E = (ω, 1)`, and column `2` gives `D = (ω², ω²)`. -/
theorem sbUnitary_basisVec_phaseRatio :
    (((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0) 0 ≠ 0 ∧
      torusPhaseRatio ((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0) =
        ((barycenterPhaseF.1 : ℂ), (barycenterPhaseF.2 : ℂ))) ∧
    (((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1) 0 ≠ 0 ∧
      torusPhaseRatio ((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1) =
        ((barycenterPhaseE.1 : ℂ), (barycenterPhaseE.2 : ℂ))) ∧
    (((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2) 0 ≠ 0 ∧
      torusPhaseRatio ((sbUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2) =
        ((barycenterPhaseD.1 : ℂ), (barycenterPhaseD.2 : ℂ))) := by
  obtain ⟨h0, h1, h2⟩ := sbUnitary_barycenter_vectors
  have hw : omegaC ≠ 0 := omegaC_ne_zero
  rw [h0, h1, h2]
  refine ⟨⟨by simp [barycenterVecF_def], by ext <;> simp [barycenterVecF_def]⟩,
    ⟨by simp [barycenterVecE_def], by ext <;> simp [barycenterVecE_def]⟩,
    ⟨by simp [barycenterVecD_def, hw], by
      rw [torusPhaseRatio_apply, barycenterVecD_def, barycenterPhaseD_fst, barycenterPhaseD_snd,
        Circle.coe_pow, coe_omegaCircle]
      ext <;>
        (change (omegaC * (((1 / Real.sqrt 3 : ℝ) : ℂ) * 1))⁻¹ *
            (omegaC * (((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC ^ 2)) = omegaC ^ 2;
         field_simp)⟩⟩

/-- First-coordinate nonvanishing and normalized barycenter torus phase coordinates
`(z₀⁻¹ z₁, z₀⁻¹ z₂)` for columns `0, 1, 2` of `SB†`: column `0` gives `I = (1, ω²)`, column `1`
gives `H = (ω², 1)`, and column `2` gives `G = (ω, ω)`. -/
theorem sbDaggerUnitary_basisVec_phaseRatio :
    (((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0) 0 ≠ 0 ∧
      torusPhaseRatio ((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 0) =
        ((barycenterPhaseI.1 : ℂ), (barycenterPhaseI.2 : ℂ))) ∧
    (((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1) 0 ≠ 0 ∧
      torusPhaseRatio ((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 1) =
        ((barycenterPhaseH.1 : ℂ), (barycenterPhaseH.2 : ℂ))) ∧
    (((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2) 0 ≠ 0 ∧
      torusPhaseRatio ((sbDaggerUnitary : Matrix (Fin 3) (Fin 3) ℂ) *ᵥ basisVec 2) =
        ((barycenterPhaseG.1 : ℂ), (barycenterPhaseG.2 : ℂ))) := by
  obtain ⟨h0, h1, h2⟩ := sbDaggerUnitary_barycenter_vectors
  have hw2 : omegaC ^ 2 ≠ 0 := pow_ne_zero 2 omegaC_ne_zero
  rw [h0, h1, h2]
  refine ⟨⟨by simp [barycenterVecI_def], by ext <;> simp [barycenterVecI_def]⟩,
    ⟨by simp [barycenterVecH_def], by ext <;> simp [barycenterVecH_def]⟩,
    ⟨by simp [barycenterVecG_def, hw2], by
      rw [torusPhaseRatio_apply, barycenterVecG_def, barycenterPhaseG_fst, barycenterPhaseG_snd,
        coe_omegaCircle]
      ext <;>
        (change (omegaC ^ 2 * (((1 / Real.sqrt 3 : ℝ) : ℂ) * 1))⁻¹ *
            (omegaC ^ 2 * (((1 / Real.sqrt 3 : ℝ) : ℂ) * omegaC)) = omegaC;
         field_simp)⟩⟩

private def sbFromPerm (σ : Equiv.Perm (Fin 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  sbVariant 1 (σ * Equiv.swap 0 2)

private def sbDaggerFromPerm (σ : Equiv.Perm (Fin 3)) : Matrix.unitaryGroup (Fin 3) ℂ :=
  sbDaggerVariant 1 (σ * Equiv.swap 0 2)

private theorem sbFromPerm_injective : Function.Injective sbFromPerm := by
  intro σ τ h; ext i
  have hi := congrArg (fun U : Matrix.unitaryGroup (Fin 3) ℂ ↦
    (U : Matrix (Fin 3) (Fin 3) ℂ) i (σ i)) h
  rw [sbFromPerm, sbFromPerm, sbVariant_apply, sbVariant_apply] at hi
  simp only [inv_one, mul_one, mul_assoc, Equiv.swap_mul_self, ↓reduceIte] at hi
  have hne : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_right_inj' hne] at hi
  split_ifs at hi with hτ
  · exact congrArg Fin.val hτ
  · exact absurd hi omegaC_ne_one

private theorem sbDaggerFromPerm_injective : Function.Injective sbDaggerFromPerm := by
  intro σ τ h; ext i
  have hi := congrArg (fun U : Matrix.unitaryGroup (Fin 3) ℂ ↦
    (U : Matrix (Fin 3) (Fin 3) ℂ) i (σ i)) h
  rw [sbDaggerFromPerm, sbDaggerFromPerm, sbDaggerVariant_apply, sbDaggerVariant_apply] at hi
  simp only [inv_one, mul_one, mul_assoc, Equiv.swap_mul_self, ↓reduceIte] at hi
  have hne : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_right_inj' hne] at hi
  split_ifs at hi with hτ
  · exact congrArg Fin.val hτ
  · exact absurd hi omegaC_sq_ne_one

/-- There are `6` distinct permutative variants of `SB` among the `36` pairs in `S₃ × S₃`. -/
theorem card_image_sbVariant :
    (Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
      sbVariant p.1 p.2)).card = 6 := by
  have himage :
      Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦ sbVariant p.1 p.2) =
        Finset.univ.image sbFromPerm := by
    ext U; simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]; constructor
    · rintro ⟨πD, πR, rfl⟩
      refine ⟨πR * Equiv.swap 0 2 * πD⁻¹, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
      rw [sbFromPerm, sbVariant_apply, sbVariant_apply]; simp [mul_assoc]
    · rintro ⟨σ, rfl⟩; exact ⟨1, σ * Equiv.swap 0 2, rfl⟩
  rw [himage, Finset.card_image_of_injective Finset.univ sbFromPerm_injective, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin]
  decide

/-- There are `6` distinct permutative variants of `SB†` among the `36` pairs in `S₃ × S₃`. -/
theorem card_image_sbDaggerVariant :
    (Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
      sbDaggerVariant p.1 p.2)).card = 6 := by
  have himage :
      Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
        sbDaggerVariant p.1 p.2) =
        Finset.univ.image sbDaggerFromPerm := by
    ext U; simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]; constructor
    · rintro ⟨πD, πR, rfl⟩
      refine ⟨πR * Equiv.swap 0 2 * πD⁻¹, Subtype.ext (Matrix.ext fun i j ↦ ?_)⟩
      rw [sbDaggerFromPerm, sbDaggerVariant_apply, sbDaggerVariant_apply]; simp [mul_assoc]
    · rintro ⟨σ, rfl⟩; exact ⟨1, σ * Equiv.swap 0 2, rfl⟩
  rw [himage, Finset.card_image_of_injective Finset.univ sbDaggerFromPerm_injective,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  decide

/-- The 6 permutative variants of `SB` and the 6 permutative variants of `SB†` are disjoint. -/
theorem disjoint_image_sbVariant_sbDaggerVariant :
    Disjoint
      (Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦ sbVariant p.1 p.2))
      (Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
        sbDaggerVariant p.1 p.2)) := by
  rw [Finset.disjoint_left]
  intro U h1 h2; rw [Finset.mem_image] at h1 h2
  obtain ⟨⟨πD₁, πR₁⟩, -, rfl⟩ := h1; obtain ⟨⟨πD₂, πR₂⟩, -, heq⟩ := h2
  let j₀ : Fin 3 := (πR₂ * Equiv.swap 0 2 * πD₂⁻¹ : Equiv.Perm (Fin 3)) 0
  have h0 := congrArg (fun V : Matrix.unitaryGroup (Fin 3) ℂ ↦
    (V : Matrix (Fin 3) (Fin 3) ℂ) 0 j₀) heq
  rw [sbVariant_apply, sbDaggerVariant_apply] at h0
  simp only [j₀, ↓reduceIte] at h0
  have hne : ((1 / Real.sqrt 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [mul_right_inj' hne] at h0
  split_ifs at h0
  · exact omegaC_ne_omegaC_sq h0.symm
  · exact omegaC_sq_ne_one h0

/-- Together, `SB` and `SB†` produce `12` distinct permutative variants. -/
theorem card_image_sb_and_sbDagger :
    ((Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦ sbVariant p.1 p.2)) ∪
     (Finset.univ.image (fun p : Equiv.Perm (Fin 3) × Equiv.Perm (Fin 3) ↦
       sbDaggerVariant p.1 p.2))).card = 12 := by
  rw [Finset.card_union_of_disjoint disjoint_image_sbVariant_sbDaggerVariant,
    card_image_sbVariant, card_image_sbDaggerVariant]

/-- Conjugation of `P_τ` by `SB` is `P_{(02) * τ * (02)}`: `SB * P_τ * SB† = P_{(02)τ(02)}`. -/
theorem sbUnitary_conj_permUnitary (τ : Equiv.Perm (Fin 3)) :
    sbUnitary * permUnitary τ * sbDaggerUnitary =
      permUnitary (Equiv.swap 0 2 * τ * Equiv.swap 0 2) := by
  rw [sbDaggerUnitary_eq_inv, mul_inv_eq_iff_eq_mul]
  let τ' : Equiv.Perm (Fin 3) := Equiv.swap 0 2 * τ * Equiv.swap 0 2
  change sbUnitary * permUnitary τ = permUnitary τ' * sbUnitary
  apply Subtype.ext; ext i j
  rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.mul_val]
  simp only [Matrix.mul_apply, sbUnitary_apply, permUnitary_apply]
  rw [Finset.sum_eq_single (τ j) (fun k _ hk ↦ by
    have hne : τ⁻¹ k ≠ j := fun h ↦ hk ((Equiv.symm_apply_eq τ).mp h)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_zero]) (by simp)]
  have hτ : τ⁻¹ (τ j) = j := τ.symm_apply_apply j
  simp only [hτ, ↓reduceIte, mul_one]
  rw [Finset.sum_eq_single (τ'⁻¹ i) (fun k _ hk ↦ by
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hk), zero_mul]) (by simp)]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  congr 1
  have hτ'inv : τ'⁻¹ = Equiv.swap 0 2 * τ⁻¹ * Equiv.swap 0 2 := by simp [τ', mul_assoc]
  have hcond : (τ j = Equiv.swap 0 2 i) ↔ (j = Equiv.swap 0 2 (τ'⁻¹ i)) := by
    rw [hτ'inv]; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_self]
    exact (Equiv.eq_symm_apply τ).symm
  simp only [hcond]

/-- Conjugation of `P_τ` by `sbVariant πD πR` conjugates `τ` by `πD * (02) * πR⁻¹`. -/
theorem sbVariant_conj_permUnitary (πD πR τ : Equiv.Perm (Fin 3)) :
    sbVariant πD πR * permUnitary τ * (sbVariant πD πR)⁻¹ =
      permUnitary ((πD * Equiv.swap 0 2 * πR⁻¹) * τ * (πD * Equiv.swap 0 2 * πR⁻¹)⁻¹) := by
  have hconj := sbUnitary_conj_permUnitary (πR⁻¹ * τ * πR)
  rw [sbDaggerUnitary_eq_inv] at hconj
  calc sbVariant πD πR * permUnitary τ * (sbVariant πD πR)⁻¹
      = permUnitary πD * (sbUnitary * (permUnitary πR⁻¹ * permUnitary τ * permUnitary πR) *
          sbUnitary⁻¹) * permUnitary πD⁻¹ := by
          rw [sbVariant_def]
          simp only [_root_.mul_inv_rev, inv_inv, permUnitary_inv, mul_assoc]
    _ = permUnitary πD *
          permUnitary (Equiv.swap 0 2 * (πR⁻¹ * τ * πR) * Equiv.swap 0 2) *
          permUnitary πD⁻¹ := by
          rw [permUnitary_mul, permUnitary_mul, hconj]
    _ = permUnitary ((πD * Equiv.swap 0 2 * πR⁻¹) * τ * (πD * Equiv.swap 0 2 * πR⁻¹)⁻¹) := by
          simp only [permUnitary_mul, _root_.mul_inv_rev, inv_inv, Equiv.swap_inv, mul_assoc]

end Papers.arxiv_2510_01455
