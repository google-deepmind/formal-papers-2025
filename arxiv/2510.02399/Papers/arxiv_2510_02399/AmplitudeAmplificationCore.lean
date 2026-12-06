module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruhan Habib, "Simple Quantum Algorithm for
   Approximate $k$-Mismatch Problem", arXiv:2510.02399 (v1), https://arxiv.org/abs/2510.02399.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Oracle.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.UnknownSearch
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2510_02399.ReversibleGadgets
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification Core Operators and Single Trial Circuit

This module formalizes the core amplitude amplification operators (`reflectZeroOp`,
`phaseIndicatorOp`, `amplitudeAmpOp`), their exact 2D invariant-subspace rotation formulas, the
sub-event scaling bound, the binary-power controlled iteration engine `binaryPowCircuit`, and the
single random-iteration trial circuit `qsearchTrialCircuit` for `arXiv:2510.02399`.

## Main definitions

- `Papers.arxiv_2510_02399.reflectZeroOp`, `phaseIndicatorOp`, `amplitudeAmpOp`: exact
  operators $\mathbf{S}_0$, $\mathbf{S}_\chi$, and
  $\mathbf{Q}(\mathcal{A}, \chi) = -\mathcal{A}\mathbf{S}_0\mathcal{A}^{-1}\mathbf{S}_\chi$
  (`main.tex:481-485`).
- `Papers.arxiv_2510_02399.binaryPowCircuit`: binary-power controlled iteration engine
  applying $U^{\mathrm{equivFin}(k)}$ in $2^p - 1$ controlled steps.
- `Papers.arxiv_2510_02399.qsearchTrialCircuit`: single uniform-iteration amplitude
  amplification trial circuit.

## Main results

- `Papers.arxiv_2510_02399.measureProb_iter_amplitudeAmpOp`: exact success probability
  $\sin^2((2j + 1)\theta)$ after $j$ iterations of $\mathbf{Q}(\mathcal{A}, \chi)$.
- `Papers.arxiv_2510_02399.measureProb_iter_amplitudeAmpOp_subset_le`: sub-event scaling
  bound $\Pr_j[E] \le (2j + 1)^2 \Pr_0[E]$ for any $E \subseteq \chi^{-1}(1)$.
- `Papers.arxiv_2510_02399.seven_sixteenths_le_measureProb_qsearchTrialCircuit`: single trial
  succeeds with probability $\ge 7/16$ whenever $1/T \le a < 3/4$ and $2^p \ge 4\sqrt{T}$.
-/

public section

namespace Papers.arxiv_2510_02399

open Cslib Cslib.Quantum Finset Real

/-! ### Exact operators `S_0`, `S_χ`, and `Q(A, χ)` (`main.tex:479-485`) -/

/-- The all-zero bitstring `0^m : Fin m → Bool`. -/
@[expose] def zeroBits (m : ℕ) : Fin m → Bool := fun _ ↦ false

/-- Every coordinate of `zeroBits m` is `false`. -/
@[simp] theorem zeroBits_apply (m : ℕ) (i : Fin m) : zeroBits m i = false := rfl

/-- The good outcome set `χ⁻¹(1)` on `Fin m → Bool`. -/
@[expose] def goodSet {m : ℕ} (χ : (Fin m → Bool) → Bool) : Finset (Fin m → Bool) :=
  univ.filter fun x ↦ χ x = true

/-- Membership in `goodSet χ`. -/
theorem mem_goodSet {m : ℕ} {χ : (Fin m → Bool) → Bool} {x : Fin m → Bool} :
    x ∈ goodSet χ ↔ χ x = true := by
  simp [goodSet]

/-- Orthogonal projection onto the good subspace `{x | χ x = true}`. -/
noncomputable def goodProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) : Qubits m :=
  WithLp.toLp 2 fun x ↦ if χ x then ψ.ofLp x else 0

/-- Orthogonal projection onto the bad subspace `{x | χ x = false}`. -/
noncomputable def badProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) : Qubits m :=
  WithLp.toLp 2 fun x ↦ if χ x then 0 else ψ.ofLp x

/-- `goodProj χ ψ + badProj χ ψ = ψ`. -/
theorem goodProj_add_badProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) :
    goodProj χ ψ + badProj χ ψ = ψ := by
  ext x
  simp only [PiLp.add_apply, goodProj, badProj]
  cases χ x <;> simp

/-- Squared norm of `goodProj χ ψ` equals `measureProb ψ (goodSet χ)`. -/
theorem norm_sq_goodProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) :
    ‖goodProj χ ψ‖ ^ 2 = measureProb ψ (goodSet χ) := by
  rw [EuclideanSpace.norm_sq_eq, measureProb, goodSet, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [goodProj, PiLp.toLp_apply]
  cases χ x <;> simp

/-- Squared norm of `badProj χ ψ` equals `‖ψ‖^2 - measureProb ψ (goodSet χ)`. -/
theorem norm_sq_badProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) :
    ‖badProj χ ψ‖ ^ 2 = ‖ψ‖ ^ 2 - measureProb ψ (goodSet χ) := by
  have hcompl := measureProb_compl ψ (goodSet χ)
  rw [← hcompl, EuclideanSpace.norm_sq_eq, measureProb]
  have hfilt : (goodSet χ)ᶜ = univ.filter fun x ↦ χ x = false := by
    ext x; simp [goodSet]
  rw [hfilt, sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [badProj, PiLp.toLp_apply]
  cases χ x <;> simp

/-- `goodProj χ ψ` and `badProj χ ψ` are orthogonal. -/
theorem inner_goodProj_badProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) :
    inner ℂ (goodProj χ ψ) (badProj χ ψ) = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  refine sum_eq_zero fun x _ ↦ ?_
  simp only [Pi.star_apply, goodProj, badProj, PiLp.toLp_apply]
  cases χ x <;> simp

/-- Unitary reflection `S_0`: maps `|0^m⟩ ↦ -|0^m⟩` and fixes all other basis states
(`main.tex:481-483`). -/
noncomputable def reflectZeroOp (m : ℕ) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv
    ⟨Matrix.diagonal fun x : Fin m → Bool ↦ if x = zeroBits m then (-1 : ℂ) else 1, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext x
      by_cases hx : x = zeroBits m <;> simp [hx]⟩

/-- Coordinate formula for `reflectZeroOp m`. -/
@[simp] theorem reflectZeroOp_apply {m : ℕ} (ψ : Qubits m) (x : Fin m → Bool) :
    (reflectZeroOp m ψ).ofLp x = (if x = zeroBits m then (-1 : ℂ) else 1) * ψ.ofLp x := by
  simp [reflectZeroOp, Matrix.mulVec_diagonal]

/-- `-S_0` equals the reflection `2 |0^m⟩⟨0^m| - I`. -/
theorem neg_reflectZeroOp_apply {m : ℕ} (ψ : Qubits m) :
    -(reflectZeroOp m ψ) = (2 * inner ℂ (ket (zeroBits m)) ψ) • ket (zeroBits m) - ψ := by
  ext x
  rw [PiLp.neg_apply, reflectZeroOp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  have hinn : inner ℂ (ket (zeroBits m)) ψ = ψ.ofLp (zeroBits m) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    rw [sum_eq_single (zeroBits m)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (mem_univ _) h
  rw [hinn]
  by_cases hx : x = zeroBits m
  · subst hx; simp; ring
  · simp [hx]

/-- Unitary phase oracle `S_χ`: maps `|x⟩ ↦ (-1)^{χ(x)} |x⟩` (`main.tex:484`). -/
noncomputable def phaseIndicatorOp {m : ℕ} (χ : (Fin m → Bool) → Bool) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  unitaryEquiv
    ⟨Matrix.diagonal fun x : Fin m → Bool ↦ if χ x then (-1 : ℂ) else 1, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; ext x
      by_cases h : χ x = true <;> simp [h]⟩

/-- Coordinate formula for `phaseIndicatorOp χ`. -/
@[simp] theorem phaseIndicatorOp_apply {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m)
    (x : Fin m → Bool) :
    (phaseIndicatorOp χ ψ).ofLp x = (if χ x then (-1 : ℂ) else 1) * ψ.ofLp x := by
  simp [phaseIndicatorOp, Matrix.mulVec_diagonal]

/-- `S_χ` negates `goodProj χ ψ` and fixes `badProj χ ψ`. -/
theorem phaseIndicatorOp_goodProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) :
    phaseIndicatorOp χ (goodProj χ ψ) = -goodProj χ ψ := by
  ext x; simp only [phaseIndicatorOp_apply, PiLp.neg_apply, goodProj]
  cases χ x <;> simp

/-- `S_χ` fixes `badProj χ ψ`. -/
theorem phaseIndicatorOp_badProj {m : ℕ} (χ : (Fin m → Bool) → Bool) (ψ : Qubits m) :
    phaseIndicatorOp χ (badProj χ ψ) = badProj χ ψ := by
  ext x; simp only [phaseIndicatorOp_apply, badProj, PiLp.toLp_apply]
  cases χ x <;> simp

/-- The amplitude amplification iterate `Q(A, χ) = -A S_0 A⁻¹ S_χ` (`main.tex:485`). -/
noncomputable def amplitudeAmpOp {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool) : Qubits m ≃ₗᵢ[ℂ] Qubits m :=
  ((phaseIndicatorOp χ).trans (A.symm.trans ((reflectZeroOp m).trans A))).trans
    (LinearIsometryEquiv.neg ℂ)

/-- Explicit action `Q(A, χ) φ = (2 ⟨A |0⟩, S_χ φ⟩) A |0⟩ - S_χ φ`. -/
theorem amplitudeAmpOp_apply {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool) (φ : Qubits m) :
    amplitudeAmpOp A χ φ =
      (2 * inner ℂ (A (ket (zeroBits m))) (phaseIndicatorOp χ φ)) • A (ket (zeroBits m)) -
        phaseIndicatorOp χ φ := by
  change -(A (reflectZeroOp m (A.symm (phaseIndicatorOp χ φ)))) = _
  rw [← map_neg, neg_reflectZeroOp_apply, map_sub, map_smul,
    LinearIsometryEquiv.apply_symm_apply]
  congr 2
  have h := A.inner_map_map (ket (zeroBits m)) (A.symm (phaseIndicatorOp χ φ))
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact congrArg (2 * ·) h.symm

/-- Amplification angle `θ = arcsin(√a) ∈ [0, π/2]` where `a = measureProb (A |0⟩) (goodSet χ)`. -/
@[expose] noncomputable def ampAngle {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool) : ℝ :=
  Real.arcsin (Real.sqrt (measureProb (A (ket (zeroBits m))) (goodSet χ)))

/-- Explicit `arcsin` formula for `ampAngle`. -/
theorem ampAngle_eq_arcsin {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m) (χ : (Fin m → Bool) → Bool) :
    ampAngle A χ = Real.arcsin (Real.sqrt (measureProb (A (ket (zeroBits m))) (goodSet χ))) := rfl

/-- Success probability `a = measureProb (A |0⟩) (goodSet χ)` lies in `[0, 1]`. -/
theorem successProb_mem_Icc {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool) :
    0 ≤ measureProb (A (ket (zeroBits m))) (goodSet χ) ∧
      measureProb (A (ket (zeroBits m))) (goodSet χ) ≤ 1 := by
  refine ⟨measureProb_nonneg _ _, ?_⟩
  calc measureProb (A (ket (zeroBits m))) (goodSet χ)
      ≤ measureProb (A (ket (zeroBits m))) univ := measureProb_le_measureProb_univ _ _
    _ = ‖A (ket (zeroBits m))‖ ^ 2 := measureProb_univ _
    _ = 1 := by rw [A.norm_map, norm_ket, one_pow]

/-- `sin (ampAngle A χ) = √a`. -/
theorem sin_ampAngle {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m) (χ : (Fin m → Bool) → Bool) :
    Real.sin (ampAngle A χ) = Real.sqrt (measureProb (A (ket (zeroBits m))) (goodSet χ)) :=
  Real.sin_arcsin (by linarith [Real.sqrt_nonneg (measureProb (A (ket (zeroBits m))) (goodSet χ))])
    (Real.sqrt_le_one.mpr (successProb_mem_Icc A χ).2)

/-- `cos (ampAngle A χ) = √(1 - a)`. -/
theorem cos_ampAngle {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m) (χ : (Fin m → Bool) → Bool) :
    Real.cos (ampAngle A χ) = Real.sqrt (1 - measureProb (A (ket (zeroBits m))) (goodSet χ)) := by
  rw [ampAngle, Real.cos_arcsin, Real.sq_sqrt (successProb_mem_Icc A χ).1]

/-- Exact 2D rotation formula for `Q(A, χ)^j (A |0⟩)` when `0 < a < 1`. -/
theorem iter_amplitudeAmpOp_of_pos_lt_one {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool)
    (ha0 : 0 < measureProb (A (ket (zeroBits m))) (goodSet χ))
    (ha1 : measureProb (A (ket (zeroBits m))) (goodSet χ) < 1) (j : ℕ) :
    ((amplitudeAmpOp A χ) ^ j) (A (ket (zeroBits m))) =
      ((Real.sin ((2 * j + 1) * ampAngle A χ) /
          Real.sqrt (measureProb (A (ket (zeroBits m))) (goodSet χ)) : ℝ) : ℂ) •
        goodProj χ (A (ket (zeroBits m))) +
      ((Real.cos ((2 * j + 1) * ampAngle A χ) /
          Real.sqrt (1 - measureProb (A (ket (zeroBits m))) (goodSet χ)) : ℝ) : ℂ) •
        badProj χ (A (ket (zeroBits m))) := by
  set ψ := A (ket (zeroBits m))
  set a := measureProb ψ (goodSet χ)
  set θ := ampAngle A χ
  set ψ₁ := goodProj χ ψ
  set ψ₀ := badProj χ ψ
  have hψnorm : ‖ψ‖ = 1 := by rw [A.norm_map, norm_ket]
  have hψ1_sq : ‖ψ₁‖ ^ 2 = a := norm_sq_goodProj χ ψ
  have hψ0_sq : ‖ψ₀‖ ^ 2 = 1 - a := by rw [norm_sq_badProj, hψnorm, one_pow]
  have hsqa : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr ha0).ne'
  have hsqb : Real.sqrt (1 - a) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsin : Real.sin θ = Real.sqrt a := sin_ampAngle A χ
  have hcos : Real.cos θ = Real.sqrt (1 - a) := cos_ampAngle A χ
  have hdecomp : ψ = ψ₁ + ψ₀ := (goodProj_add_badProj χ ψ).symm
  have hinner1 : inner ℂ ψ ψ₁ = (a : ℂ) := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_left,
      show inner ℂ ψ₀ ψ₁ = 0 by rw [← inner_conj_symm, inner_goodProj_badProj, map_zero],
      add_zero, inner_self_eq_norm_sq_to_K]
    rw [← hψ1_sq]; simp
  have hinner0 : inner ℂ ψ ψ₀ = ((1 - a : ℝ) : ℂ) := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_left, inner_goodProj_badProj, zero_add, inner_self_eq_norm_sq_to_K]
    rw [← hψ0_sq]; simp
  induction j with
  | zero =>
    simp only [pow_zero, LinearIsometryEquiv.coe_one, id_eq, Nat.cast_zero, mul_zero, zero_add,
      one_mul, hsin, hcos, div_self hsqa, div_self hsqb, Complex.ofReal_one, one_smul]
    exact hdecomp
  | succ j ih =>
    have hpow : ((amplitudeAmpOp A χ) ^ (j + 1)) ψ =
        amplitudeAmpOp A χ (((amplitudeAmpOp A χ) ^ j) ψ) := by
      rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    rw [hpow, ih, amplitudeAmpOp_apply, map_add, map_smul, map_smul,
      phaseIndicatorOp_goodProj, phaseIndicatorOp_badProj, inner_add_right,
      inner_smul_right, inner_smul_right, inner_neg_right, hinner1, hinner0]
    change _ • ψ - (((_ : ℂ) • (-ψ₁) + (_ : ℂ) • ψ₀)) = _
    rw [hdecomp, smul_add]
    have harg : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * j + 1) * θ + 2 * θ := by push_cast; ring
    have ha_sq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha0.le
    have hb_sq : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
    set S := Real.sin ((2 * j + 1) * θ)
    set C := Real.cos ((2 * j + 1) * θ)
    have hcoeff1 :
        2 * (-(S / Real.sqrt a * a) + C / Real.sqrt (1 - a) * (1 - a)) + S / Real.sqrt a =
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) / Real.sqrt a := by
      rw [harg, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul, hsin, hcos]
      change _ = (S * (2 * Real.sqrt (1 - a) ^ 2 - 1) +
        C * (2 * Real.sqrt a * Real.sqrt (1 - a))) / Real.sqrt a
      rw [hb_sq]
      field_simp
      have hre : Real.sqrt (1 - a) * (S * (2 * (1 - a) - 1) +
          2 * Real.sqrt a * C * Real.sqrt (1 - a)) =
          S * Real.sqrt (1 - a) * (1 - 2 * a) + 2 * Real.sqrt a * C * (Real.sqrt (1 - a) ^ 2) := by
        ring
      rw [hre, hb_sq]; ring
    have hcoeff0 :
        2 * (-(S / Real.sqrt a * a) + C / Real.sqrt (1 - a) * (1 - a)) - C / Real.sqrt (1 - a) =
          Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) / Real.sqrt (1 - a) := by
      rw [harg, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul, hsin, hcos]
      change _ = (C * (2 * Real.sqrt (1 - a) ^ 2 - 1) -
        S * (2 * Real.sqrt a * Real.sqrt (1 - a))) / Real.sqrt (1 - a)
      rw [hb_sq]
      field_simp
      have hre : Real.sqrt a * (C * (2 * (1 - a) - 1) -
          2 * S * Real.sqrt a * Real.sqrt (1 - a)) =
          C * Real.sqrt a * (1 - 2 * a) - 2 * S * (Real.sqrt a ^ 2) * Real.sqrt (1 - a) := by
        ring
      rw [hre, ha_sq]; ring
    have h1 :
        (2 * ((((S / Real.sqrt a : ℝ) : ℂ) * -(a : ℂ)) +
            (((C / Real.sqrt (1 - a) : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ))) +
            ((S / Real.sqrt a : ℝ) : ℂ)) =
          ((Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) / Real.sqrt a : ℝ) : ℂ) := by
      rw [← hcoeff1]; push_cast; ring
    have h0 :
        (2 * ((((S / Real.sqrt a : ℝ) : ℂ) * -(a : ℂ)) +
            (((C / Real.sqrt (1 - a) : ℝ) : ℂ) * ((1 - a : ℝ) : ℂ))) -
            ((C / Real.sqrt (1 - a) : ℝ) : ℂ)) =
          ((Real.cos ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) / Real.sqrt (1 - a) : ℝ) : ℂ) := by
      rw [← hcoeff0]; push_cast; ring
    rw [show ((2 * (↑(j + 1) : ℝ) + 1) * θ) = (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ from rfl]
    rw [← h1, ← h0]
    module

/-- When `a = 0`, `Q(A, χ)^j (A |0⟩) = A |0⟩`. -/
theorem iter_amplitudeAmpOp_of_zero {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool)
    (ha0 : measureProb (A (ket (zeroBits m))) (goodSet χ) = 0) (j : ℕ) :
    ((amplitudeAmpOp A χ) ^ j) (A (ket (zeroBits m))) = A (ket (zeroBits m)) := by
  have hSchi : phaseIndicatorOp χ (A (ket (zeroBits m))) = A (ket (zeroBits m)) := by
    ext x
    rw [phaseIndicatorOp_apply]
    cases hx : χ x
    · simp
    · have h0 := ofLp_eq_zero_of_measureProb_eq_zero ha0 (mem_filter.mpr ⟨mem_univ x, hx⟩)
      simp [h0]
  have hstep : amplitudeAmpOp A χ (A (ket (zeroBits m))) = A (ket (zeroBits m)) := by
    rw [amplitudeAmpOp_apply, hSchi, inner_self_eq_norm_sq_to_K, A.norm_map, norm_ket]
    norm_num
    module
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, hstep]

/-- When `a = 1`, `Q(A, χ)^j (A |0⟩) = (-1)^j • A |0⟩`. -/
theorem iter_amplitudeAmpOp_of_one {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool)
    (ha1 : measureProb (A (ket (zeroBits m))) (goodSet χ) = 1) (j : ℕ) :
    ((amplitudeAmpOp A χ) ^ j) (A (ket (zeroBits m))) =
      ((-1 : ℂ) ^ j) • A (ket (zeroBits m)) := by
  have hnorm : ‖A (ket (zeroBits m))‖ = 1 := by rw [A.norm_map, norm_ket]
  have hSchi : phaseIndicatorOp χ (A (ket (zeroBits m))) = -A (ket (zeroBits m)) := by
    ext x
    rw [phaseIndicatorOp_apply, PiLp.neg_apply]
    cases hx : χ x
    · have h0 := ofLp_eq_zero_of_measureProb_eq_one hnorm ha1
        (show x ∉ goodSet χ by simp [goodSet, hx])
      simp [h0]
    · simp
  have hstep : amplitudeAmpOp A χ (A (ket (zeroBits m))) = -A (ket (zeroBits m)) := by
    rw [amplitudeAmpOp_apply, hSchi, inner_neg_right, inner_self_eq_norm_sq_to_K, hnorm]
    norm_num
    module
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply, ih, map_smul, hstep,
      pow_succ, smul_neg, ← neg_smul, mul_neg, mul_one]

/-- Exact success probability after `j` amplitude amplification iterations:
`measureProb (Q^j (A |0⟩)) (goodSet χ) = sin²((2j + 1) θ)`. -/
theorem measureProb_iter_amplitudeAmpOp {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool) (j : ℕ) :
    measureProb (((amplitudeAmpOp A χ) ^ j) (A (ket (zeroBits m)))) (goodSet χ) =
      Real.sin ((2 * j + 1) * ampAngle A χ) ^ 2 := by
  obtain ⟨ha0, ha1⟩ := successProb_mem_Icc A χ
  rcases ha0.eq_or_lt with h0 | h0
  · rw [iter_amplitudeAmpOp_of_zero A χ h0.symm, ← h0, ampAngle, ← h0]
    simp
  · rcases ha1.eq_or_lt with h1 | h1
    · rw [iter_amplitudeAmpOp_of_one A χ h1, measureProb_smul, norm_pow, norm_neg, norm_one,
        one_pow, one_pow, one_mul, h1, ampAngle, h1, Real.sqrt_one, Real.arcsin_one, Real.sin_sq,
        show (2 * (j : ℝ) + 1) * (π / 2) = j * π + π / 2 by ring, Real.cos_add_pi_div_two,
        Real.sin_nat_mul_pi]
      ring
    · rw [iter_amplitudeAmpOp_of_pos_lt_one A χ h0 h1 j, measureProb]
      have hterm : ∀ x ∈ goodSet χ,
          ‖(((Real.sin ((2 * j + 1) * ampAngle A χ) /
              Real.sqrt (measureProb (A (ket (zeroBits m))) (goodSet χ)) : ℝ) : ℂ) •
            goodProj χ (A (ket (zeroBits m))) +
            ((Real.cos ((2 * j + 1) * ampAngle A χ) /
              Real.sqrt (1 - measureProb (A (ket (zeroBits m))) (goodSet χ)) : ℝ) : ℂ) •
            badProj χ (A (ket (zeroBits m)))).ofLp x‖ ^ 2 =
          (Real.sin ((2 * j + 1) * ampAngle A χ) ^ 2 /
              measureProb (A (ket (zeroBits m))) (goodSet χ)) *
            ‖(A (ket (zeroBits m))).ofLp x‖ ^ 2 := by
        intro x hx
        have hχ : χ x = true := (mem_filter.mp hx).2
        simp only [PiLp.add_apply, PiLp.smul_apply, goodProj, badProj, hχ,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt h0.le]
      rw [sum_congr rfl hterm, ← mul_sum, ← measureProb]
      field_simp [h0.ne']

/-- Elementary bound `|sin (k * θ)| ≤ k * sin θ` for `k : ℕ` and `0 ≤ θ ≤ π`. -/
theorem abs_sin_nat_mul_le (k : ℕ) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθpi : θ ≤ π) :
    |Real.sin (k * θ)| ≤ k * Real.sin θ := by
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add]
    calc |Real.sin (k * θ) * Real.cos θ + Real.cos (k * θ) * Real.sin θ|
        ≤ |Real.sin (k * θ) * Real.cos θ| + |Real.cos (k * θ) * Real.sin θ| := abs_add_le _ _
      _ = |Real.sin (k * θ)| * |Real.cos θ| + |Real.cos (k * θ)| * |Real.sin θ| := by
          rw [abs_mul, abs_mul]
      _ ≤ |Real.sin (k * θ)| * 1 + 1 * Real.sin θ := by
          rw [abs_of_nonneg hsin_nn]
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_cos_le_one _
      _ ≤ k * Real.sin θ + Real.sin θ := by linarith
      _ = ((k : ℝ) + 1) * Real.sin θ := by ring

/-- Sub-event scaling bound for amplitude amplification: for any `E ⊆ goodSet χ` and `j : ℕ`,
`measureProb (Q^j (A |0⟩)) E ≤ (2 * j + 1)^2 * measureProb (A |0⟩) E`. -/
theorem measureProb_iter_amplitudeAmpOp_subset_le {m : ℕ} (A : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (χ : (Fin m → Bool) → Bool) {E : Finset (Fin m → Bool)} (hE : E ⊆ goodSet χ) (j : ℕ) :
    measureProb (((amplitudeAmpOp A χ) ^ j) (A (ket (zeroBits m)))) E ≤
      ((2 * j + 1 : ℝ) ^ 2) * measureProb (A (ket (zeroBits m))) E := by
  obtain ⟨ha0, ha1⟩ := successProb_mem_Icc A χ
  rcases ha0.eq_or_lt with h0 | h0
  · rw [iter_amplitudeAmpOp_of_zero A χ h0.symm]
    have hE0 : measureProb (A (ket (zeroBits m))) E = 0 :=
      le_antisymm ((measureProb_mono _ hE).trans h0.symm.le) (measureProb_nonneg _ _)
    simp [hE0]
  · rcases ha1.eq_or_lt with h1 | h1
    · rw [iter_amplitudeAmpOp_of_one A χ h1, measureProb_smul, norm_pow, norm_neg, norm_one,
        one_pow, one_pow, one_mul]
      have hge1 : (1 : ℝ) ≤ (2 * (j : ℝ) + 1) ^ 2 := by
        have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        nlinarith
      nlinarith [measureProb_nonneg (A (ket (zeroBits m))) E]
    · rw [iter_amplitudeAmpOp_of_pos_lt_one A χ h0 h1 j, measureProb]
      have hterm : ∀ x ∈ E,
          ‖(((Real.sin ((2 * j + 1) * ampAngle A χ) /
              Real.sqrt (measureProb (A (ket (zeroBits m))) (goodSet χ)) : ℝ) : ℂ) •
            goodProj χ (A (ket (zeroBits m))) +
            ((Real.cos ((2 * j + 1) * ampAngle A χ) /
              Real.sqrt (1 - measureProb (A (ket (zeroBits m))) (goodSet χ)) : ℝ) : ℂ) •
            badProj χ (A (ket (zeroBits m)))).ofLp x‖ ^ 2 =
          (Real.sin ((2 * j + 1) * ampAngle A χ) ^ 2 /
              measureProb (A (ket (zeroBits m))) (goodSet χ)) *
            ‖(A (ket (zeroBits m))).ofLp x‖ ^ 2 := by
        intro x hx
        have hχ : χ x = true := (mem_filter.mp (hE hx)).2
        simp only [PiLp.add_apply, PiLp.smul_apply, goodProj, badProj, hχ,
          ↓reduceIte, smul_eq_mul, mul_zero, add_zero, norm_mul, mul_pow, Complex.norm_real,
          Real.norm_eq_abs, sq_abs, div_pow, Real.sq_sqrt h0.le]
      rw [sum_congr rfl hterm, ← mul_sum, ← measureProb]
      have hθ0 : 0 ≤ ampAngle A χ := Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
      have hθpi : ampAngle A χ ≤ π :=
        (Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])
      have habs : |Real.sin (((2 * j + 1 : ℕ) : ℝ) * ampAngle A χ)| ≤
          ((2 * j + 1 : ℕ) : ℝ) * Real.sin (ampAngle A χ) :=
        abs_sin_nat_mul_le (2 * j + 1) hθ0 hθpi
      have hsq : Real.sin ((2 * (j : ℝ) + 1) * ampAngle A χ) ^ 2 ≤
          (2 * (j : ℝ) + 1) ^ 2 * measureProb (A (ket (zeroBits m))) (goodSet χ) := by
        have h1' : |Real.sin ((2 * (j : ℝ) + 1) * ampAngle A χ)| ^ 2 ≤
            ((2 * (j : ℝ) + 1) * Real.sin (ampAngle A χ)) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (by simpa using habs) 2
        rw [sq_abs, mul_pow, sin_ampAngle, Real.sq_sqrt h0.le] at h1'
        exact h1'
      have hdiv : Real.sin ((2 * (j : ℝ) + 1) * ampAngle A χ) ^ 2 /
          measureProb (A (ket (zeroBits m))) (goodSet χ) ≤ (2 * (j : ℝ) + 1) ^ 2 :=
        (div_le_iff₀ h0).mpr hsq
      exact mul_le_mul_of_nonneg_right hdiv (measureProb_nonneg _ _)

/-! ### Binary-power controlled iteration engine (shared with Quantum Counting) -/

/-- Repeat a circuit `C` `k` times sequentially. -/
def repeatCircuit {w : ℕ} (k : ℕ) (C : Circuit w) : Circuit w :=
  (List.replicate k C).flatten

theorem repeatCircuit_eq {w : ℕ} (k : ℕ) (C : Circuit w) :
    repeatCircuit k C = (List.replicate k C).flatten := by
  unfold repeatCircuit; rfl

/-- Length of `repeatCircuit k C` is `k * C.length`. -/
@[simp] theorem length_repeatCircuit {w : ℕ} (k : ℕ) (C : Circuit w) :
    (repeatCircuit k C).length = k * C.length := by
  simp [repeatCircuit]

/-- `IsOver` is preserved by `repeatCircuit`. -/
theorem isOver_repeatCircuit {w : ℕ} {B : Set (Σ k, Gate k)} {C : Circuit w} (hC : C.IsOver B)
    (k : ℕ) : (repeatCircuit k C).IsOver B := by
  intro g hg
  simp only [repeatCircuit, List.mem_flatten, List.mem_replicate] at hg
  obtain ⟨_, ⟨_, rfl⟩, hg⟩ := hg
  exact hC g hg

/-- Evaluating `repeatCircuit k C` applies `(Circuit.eval C)^k`. -/
theorem eval_repeatCircuit {w : ℕ} (k : ℕ) (C : Circuit w) (ψ : Qubits w) :
    Circuit.eval (repeatCircuit k C) ψ = ((Circuit.eval C) ^ k) ψ := by
  induction k with
  | zero => simp [repeatCircuit]
  | succ k ih =>
    have hsplit : repeatCircuit (k + 1) C = repeatCircuit k C ++ C := by
      simp [repeatCircuit, List.replicate_succ']
    rw [hsplit, Circuit.eval_append, ih, pow_succ', LinearIsometryEquiv.coe_mul,
      Function.comp_apply]

/-- Binary-power controlled circuit: for each control bit `r : Fin p`, applies `step (regK r)`
`2^r` times. Total number of calls to `step` is `2^p - 1`. -/
def binaryPowCircuit {p w : ℕ} (regK : Fin p ↪ Fin w) (step : Fin w → Circuit w) : Circuit w :=
  (List.finRange p).flatMap fun r ↦ repeatCircuit (2 ^ r.val) (step (regK r))

/-- Length of `binaryPowCircuit`: if every `step c` has length `s`, total length is
`(2^p - 1) * s`. -/
theorem length_binaryPowCircuit {p w : ℕ} (regK : Fin p ↪ Fin w) (step : Fin w → Circuit w)
    {s : ℕ} (hs : ∀ r : Fin p, (step (regK r)).length = s) :
    (binaryPowCircuit regK step).length = (2 ^ p - 1) * s := by
  induction p with
  | zero => simp [binaryPowCircuit]
  | succ p ih =>
    let regK0 : Fin p ↪ Fin w := (Fin.castSuccEmb).trans regK
    have hsplit : binaryPowCircuit regK step =
        binaryPowCircuit regK0 step ++ repeatCircuit (2 ^ p) (step (regK (Fin.last p))) := by
      simp only [binaryPowCircuit, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_singleton, Fin.val_last]
      rfl
    rw [hsplit, List.length_append, ih regK0 (fun r ↦ hs r.castSucc), length_repeatCircuit,
      hs (Fin.last p)]
    have hpos : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hpow : 2 ^ (p + 1) - 1 = (2 ^ p - 1) + 2 ^ p := by rw [pow_succ]; omega
    rw [hpow, add_mul]

/-- `IsOver` is preserved by `binaryPowCircuit`. -/
theorem isOver_binaryPowCircuit {p w : ℕ} {B : Set (Σ k, Gate k)} (regK : Fin p ↪ Fin w)
    (step : Fin w → Circuit w) (hstep : ∀ r : Fin p, (step (regK r)).IsOver B) :
    (binaryPowCircuit regK step).IsOver B := by
  intro g hg
  simp only [binaryPowCircuit, List.mem_flatMap] at hg
  obtain ⟨r, _, hgr⟩ := hg
  exact isOver_repeatCircuit (hstep r) (2 ^ r.val) g hgr

/-- Exact action of `binaryPowCircuit`: if `step (regK r)` applies `U` on sub-register `regS`
when control bit `r` is `true` and the identity when `false`, then `binaryPowCircuit` applies
`U^(equivFin p k)` on the slice where `regK` holds `k`. -/
theorem eval_binaryPowCircuit {p m w : ℕ} (regK : Fin p ↪ Fin w) (regS : Fin m ↪ Fin w)
    (step : Fin w → Circuit w) (U : Qubits m ≃ₗᵢ[ℂ] Qubits m) (x₀ : Fin w → Bool)
    (hstep : ∀ (r : Fin p) (k : Fin p → Bool) (ψ : Qubits m),
      Circuit.eval (step (regK r)) (embedKet regS (glue regK k x₀) ψ) =
        embedKet regS (glue regK k x₀) (if k r then U ψ else ψ))
    (k : Fin p → Bool) (ψ : Qubits m) :
    Circuit.eval (binaryPowCircuit regK step) (embedKet regS (glue regK k x₀) ψ) =
      embedKet regS (glue regK k x₀) ((U ^ (BitString.equivFin p k : ℕ)) ψ) := by
  induction p generalizing x₀ with
  | zero =>
    simp [binaryPowCircuit]
  | succ p ih =>
    have hrep (r : Fin (p + 1)) (t : ℕ) (φ : Qubits m) :
        Circuit.eval (repeatCircuit t (step (regK r))) (embedKet regS (glue regK k x₀) φ) =
          embedKet regS (glue regK k x₀) ((U ^ ((k r).toNat * t)) φ) := by
      induction t generalizing φ with
      | zero => simp [repeatCircuit]
      | succ t ih_t =>
        have hsp : repeatCircuit (t + 1) (step (regK r)) =
            repeatCircuit t (step (regK r)) ++ step (regK r) := by
          simp [repeatCircuit, List.replicate_succ']
        rw [hsp, Circuit.eval_append, ih_t, hstep r k]
        cases hkr : k r
        · simp
        · simp only [Bool.toNat_true, one_mul, ↓reduceIte]
          rw [pow_succ', LinearIsometryEquiv.coe_mul, Function.comp_apply]
    let regK0 : Fin p ↪ Fin w := (Fin.castSuccEmb).trans regK
    let x₁ := Function.update x₀ (regK (Fin.last p)) (k (Fin.last p))
    have hglue_eq : glue regK k x₀ = glue regK0 (Fin.init k) x₁ := by
      ext j
      by_cases hjl : j = regK (Fin.last p)
      · subst hjl
        rw [glue_apply_emb regK, glue_of_not regK0 _ x₁ (fun i h ↦ Fin.castSucc_ne_last i
          (regK.injective h))]
        simp [x₁]
      · by_cases hj0 : ∃ i : Fin p, regK0 i = j
        · obtain ⟨i, rfl⟩ := hj0
          change glue regK k x₀ (regK i.castSucc) = glue regK0 (Fin.init k) x₁ (regK0 i)
          rw [glue_apply_emb regK, glue_apply_emb regK0]
          rfl
        · rw [glue_of_not regK0 _ x₁ (forall_not_of_not_exists hj0)]
          simp only [x₁, Function.update_of_ne hjl]
          refine glue_of_not regK _ x₀ fun i hi ↦ ?_
          revert hi
          refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i
    have hstep0 : ∀ (r : Fin p) (k0 : Fin p → Bool) (φ : Qubits m),
        Circuit.eval (step (regK0 r)) (embedKet regS (glue regK0 k0 x₁) φ) =
          embedKet regS (glue regK0 k0 x₁) (if k0 r then U φ else φ) := by
      intro r k0 φ
      let kFull : Fin (p + 1) → Bool := Fin.snoc k0 (k (Fin.last p))
      have hg : glue regK kFull x₀ = glue regK0 k0 x₁ := by
        ext j
        by_cases hjl : j = regK (Fin.last p)
        · subst hjl
          rw [glue_apply_emb regK, glue_of_not regK0 _ x₁ (fun i h ↦ Fin.castSucc_ne_last i
            (regK.injective h))]
          simp [kFull, x₁]
        · by_cases hj0 : ∃ i : Fin p, regK0 i = j
          · obtain ⟨i, rfl⟩ := hj0
            change glue regK kFull x₀ (regK i.castSucc) = glue regK0 k0 x₁ (regK0 i)
            rw [glue_apply_emb regK, glue_apply_emb regK0]
            simp [kFull]
          · rw [glue_of_not regK0 _ x₁ (forall_not_of_not_exists hj0)]
            simp only [x₁, Function.update_of_ne hjl]
            refine glue_of_not regK _ x₀ fun i hi ↦ ?_
            revert hi
            refine Fin.lastCases (fun hi ↦ hjl hi.symm) (fun i' hi ↦ hj0 ⟨i', hi⟩) i
      rw [← hg]
      simpa [regK0, kFull] using hstep r.castSucc kFull φ
    have hsplit : binaryPowCircuit regK step =
        binaryPowCircuit regK0 step ++ repeatCircuit (2 ^ p) (step (regK (Fin.last p))) := by
      simp only [binaryPowCircuit, List.finRange_succ_last, List.flatMap_append, List.flatMap_map,
        List.flatMap_singleton, Fin.val_last]
      rfl
    rw [hsplit, Circuit.eval_append, hglue_eq,
      ih (regK := regK0) (x₀ := x₁) (hstep := hstep0) (k := Fin.init k), ← hglue_eq,
      hrep (Fin.last p) (2 ^ p)]
    congr 1
    rw [BitString.val_equivFin_succ, Nat.add_comm (BitString.equivFin p (Fin.init k) : ℕ), pow_add,
      LinearIsometryEquiv.coe_mul, Function.comp_apply]

/-! ### Controlled `S_χ` from an XOR oracle and controlled Grover step `ctrlGroverStep` -/

/-- Controlled phase oracle `ctrl-S_χ` built from 2 calls to `xorQuery χ` and 1 `CZ` gate,
acting on `(ctrl, regA, ancBit)`. -/
noncomputable def ctrlSchiOfXor {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) : Circuit w :=
  let eQ : Fin (m + 1) ↪ Fin w :=
    appendEmb regA (wire1 ancBit) (fun i _ h ↦ hra i h)
  let H : (Fin m → Bool) → Fin 1 → Bool := fun x _ ↦ χ x
  [xorQuery H eQ, placeCtrlZ hac.symm, xorQuery H eQ]

/-- Length of `ctrlSchiOfXor` is `3` (2 XOR oracle calls + 1 elementary `CZ` gate). -/
@[simp] theorem length_ctrlSchiOfXor {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) :
    (ctrlSchiOfXor χ ctrl regA ancBit hac hra).length = 3 := by
  unfold ctrlSchiOfXor; rfl

/-- Exact ket action of `ctrlSchiOfXor` when `ancBit` starts at `false`. -/
theorem eval_ctrlSchiOfXor_ket {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit)
    {x : Fin w → Bool} (hanc : x ancBit = false) :
    Circuit.eval (ctrlSchiOfXor χ ctrl regA ancBit hac hra) (ket x) =
      (if x ctrl && χ (x ∘ regA) then (-1 : ℂ) else 1) • ket x := by
  unfold ctrlSchiOfXor
  set eQ : Fin (m + 1) ↪ Fin w := appendEmb regA (wire1 ancBit) (fun i _ h ↦ hra i h)
  set H : (Fin m → Bool) → Fin 1 → Bool := fun z _ ↦ χ z
  have hxor (z : Fin w → Bool) :
      (xorQuery H eQ).eval (ket z) = ket (Function.update z ancBit (z ancBit ^^ χ (z ∘ regA))) := by
    have hq := xorQuery_eval_ket H eQ (queryRegisters eQ z).1 (queryRegisters eQ z).2.1
      (queryRegisters eQ z).2.2
    rw [Equiv.symm_apply_apply] at hq
    rw [hq]
    congr 1; ext j
    by_cases hja : j = ancBit
    · subst hja
      have heq : j = eQ (Fin.natAdd m 0) := by
        rw [show eQ (Fin.natAdd m 0) = wire1 j 0 from appendEmb_natAdd .., wire1_apply]
      rw [Function.update_self]
      conv_lhs => rw [heq]
      rw [queryRegisters_symm_response]
      simp only [queryRegisters_apply, H, Pi.add_apply]
      have h1 : eQ (Fin.natAdd m 0) = j := heq.symm
      have h2 : (fun i ↦ z (eQ (Fin.castAdd 1 i))) = z ∘ regA := by
        ext i; simp only [Function.comp_apply, show eQ (Fin.castAdd 1 i) = regA i from
          appendEmb_castAdd ..]
      rw [h1, h2]
      rfl
    · rw [Function.update_of_ne hja]
      by_cases hjr : ∃ i : Fin m, regA i = j
      · obtain ⟨i, rfl⟩ := hjr
        have heq : regA i = eQ (Fin.castAdd 1 i) := (appendEmb_castAdd ..).symm
        conv_lhs => rw [heq]
        rw [queryRegisters_symm_query]
        simp only [queryRegisters_apply, ← heq]
      · have hnot : ¬∃ k : Fin (m + 1), eQ k = j := by
          rintro ⟨k, hk⟩
          revert hk
          refine Fin.addCases
            (fun i hk ↦ hjr ⟨i, by rw [show eQ (Fin.castAdd 1 i) = regA i from
              appendEmb_castAdd ..] at hk; exact hk⟩)
            (fun i hk ↦ hja (by rw [show eQ (Fin.natAdd m i) = ancBit from by
              rw [appendEmb_natAdd, wire1_apply]] at hk; exact hk.symm)) k
        rw [queryRegisters_symm_workspace _ _ _ _ j hnot]
        simp [queryRegisters_apply]
  have hcomp_upd : Function.update x ancBit (x ancBit ^^ χ (x ∘ regA)) ∘ regA = x ∘ regA := by
    ext i; simp [Function.update_of_ne (hra i)]
  rw [Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_cons, Circuit.eval_nil, hxor x,
    eval_placeCtrlZ_ket, map_smul, hxor, hcomp_upd, Function.update_of_ne hac.symm,
    Function.update_self, hanc, Bool.false_xor, Bool.xor_self, Function.update_idem,
    Function.update_eq_self_iff.mpr hanc.symm]

/-- Controlled Grover amplification step `ctrl-Q(A, χ)` on `(ctrl, regA, regAnc0, ...)`
using 1 call to `A`, 1 call to `circuitInv A`, 1 call to `ctrlReflectZero`, and 1 call to
`ctrlSchi`. -/
noncomputable def ctrlGroverStep {m w : ℕ} (A : Circuit m) (ctrl : Fin w)
    (regA regAnc0 : Fin m ↪ Fin w) (ctrlSchi : Circuit w)
    (hrc : ∀ i, regA i ≠ ctrl) (hac : ∀ i, regAnc0 i ≠ ctrl)
    (hra : ∀ i j, regA i ≠ regAnc0 j) : Circuit w :=
  ctrlSchi ++
    (circuitInv A).mapWires regA ++
    ctrlReflectZero ctrl regA regAnc0 hrc hac hra ++
    A.mapWires regA

theorem ctrlGroverStep_eq {m w : ℕ} (A : Circuit m) (ctrl : Fin w)
    (regA regAnc0 : Fin m ↪ Fin w) (ctrlSchi : Circuit w)
    (hrc : ∀ i, regA i ≠ ctrl) (hac : ∀ i, regAnc0 i ≠ ctrl)
    (hra : ∀ i j, regA i ≠ regAnc0 j) :
    ctrlGroverStep A ctrl regA regAnc0 ctrlSchi hrc hac hra =
      ctrlSchi ++ (circuitInv A).mapWires regA ++
        ctrlReflectZero ctrl regA regAnc0 hrc hac hra ++ A.mapWires regA := by
  unfold ctrlGroverStep; rfl

/-- Length of `ctrlGroverStep` is `ctrlSchi.length + 2 * A.length + 4 * m + 2`. -/
theorem length_ctrlGroverStep {m w : ℕ} (A : Circuit m) (ctrl : Fin w)
    (regA regAnc0 : Fin m ↪ Fin w) (ctrlSchi : Circuit w)
    (hrc : ∀ i, regA i ≠ ctrl) (hac : ∀ i, regAnc0 i ≠ ctrl)
    (hra : ∀ i j, regA i ≠ regAnc0 j) :
    (ctrlGroverStep A ctrl regA regAnc0 ctrlSchi hrc hac hra).length =
      ctrlSchi.length + 2 * A.length + 4 * m + 2 := by
  simp only [ctrlGroverStep, List.length_append, length_mapWires, length_circuitInv,
    length_ctrlReflectZero]
  omega

/-- Exact action of `ctrlGroverStep` on `embedKet regA x₀ ψ`: applies `Q(A.eval, χ)` when
`x₀ ctrl = true` and the identity when `x₀ ctrl = false`. -/
theorem eval_ctrlGroverStep {m w : ℕ} (A : Circuit m) (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA regAnc0 : Fin m ↪ Fin w) (ctrlSchi : Circuit w)
    (hrc : ∀ i, regA i ≠ ctrl) (hac : ∀ i, regAnc0 i ≠ ctrl)
    (hra : ∀ i j, regA i ≠ regAnc0 j)
    {x₀ : Fin w → Bool} (hanc0 : ∀ i, x₀ (regAnc0 i) = false)
    (hSchi : ∀ z : Fin m → Bool,
      Circuit.eval ctrlSchi (ket (glue regA z x₀)) =
        (if x₀ ctrl && χ z then (-1 : ℂ) else 1) • ket (glue regA z x₀))
    (ψ : Qubits m) :
    Circuit.eval (ctrlGroverStep A ctrl regA regAnc0 ctrlSchi hrc hac hra)
        (embedKet regA x₀ ψ) =
      embedKet regA x₀ (if x₀ ctrl then amplitudeAmpOp (Circuit.eval A) χ ψ else ψ) := by
  have hSchi_embed (φ : Qubits m) :
      Circuit.eval ctrlSchi (embedKet regA x₀ φ) =
        embedKet regA x₀ (if x₀ ctrl then phaseIndicatorOp χ φ else φ) := by
    simp only [embedKet_eq_sum, map_sum, map_smul, hSchi]
    refine sum_congr rfl fun z _ ↦ ?_
    cases hc : x₀ ctrl
    · simp
    · simp only [Bool.true_and, ↓reduceIte, phaseIndicatorOp_apply, smul_smul, mul_comm]
  have hRefl_embed (φ : Qubits m) :
      Circuit.eval (ctrlReflectZero ctrl regA regAnc0 hrc hac hra) (embedKet regA x₀ φ) =
        embedKet regA x₀ (if x₀ ctrl then -(reflectZeroOp m φ) else φ) := by
    simp only [embedKet_eq_sum, map_sum, map_smul]
    refine sum_congr rfl fun z _ ↦ ?_
    have hancz : ∀ i, glue regA z x₀ (regAnc0 i) = false := fun i ↦ by
      rw [glue_of_not regA z x₀ (fun j ↦ hra j i), hanc0 i]
    rw [eval_ctrlReflectZero_ket ctrl regA regAnc0 hrc hac hra hancz,
      glue_of_not regA z x₀ hrc]
    cases hc : x₀ ctrl
    · simp
    · simp only [true_and, ↓reduceIte, PiLp.neg_apply, reflectZeroOp_apply, smul_smul]
      have hz0 : (∀ i, glue regA z x₀ (regA i) = false) ↔ z = zeroBits m := by
        simp [glue_apply_emb, funext_iff, zeroBits]
      rw [if_congr (not_congr hz0) rfl rfl]
      by_cases h : z = zeroBits m <;> simp [h]
  rw [ctrlGroverStep, Circuit.eval_append, Circuit.eval_append, Circuit.eval_append,
    hSchi_embed, eval_mapWires_embedKet, eval_circuitInv, hRefl_embed, eval_mapWires_embedKet]
  cases hc : x₀ ctrl
  · simp
  · simp only [↓reduceIte, map_neg]
    rfl

/-! ### Single random-iteration trial (`qsearchTrialCircuit`) -/

/-- Wire layout of a single random-iteration QSearch trial with `p` iteration-count qubits,
`m` state qubits, `m` zero-reflection ancillas, and `ancChi` oracle ancillas:
total width `p + m + m + ancChi`. -/
@[expose] def trialWidth (p m ancChi : ℕ) : ℕ := p + m + m + ancChi

/-- Arithmetic expansion of `trialWidth`. -/
theorem trialWidth_eq_add (p m ancChi : ℕ) : trialWidth p m ancChi = p + m + m + ancChi := rfl

/-- Embedding of the `p` iteration-count qubits inside `trialWidth p m ancChi`. -/
@[expose] def trialRegK (p m ancChi : ℕ) : Fin p ↪ Fin (trialWidth p m ancChi) :=
  blockEmb 0 (by unfold trialWidth; omega)

/-- Wire index of `trialRegK`. -/
@[simp] theorem trialRegK_apply_val (p m ancChi : ℕ) (i : Fin p) :
    (trialRegK p m ancChi i).val = i.val := by
  simp [trialRegK]

/-- Embedding of the `m` state qubits inside `trialWidth p m ancChi`. -/
@[expose] def trialRegA (p m ancChi : ℕ) : Fin m ↪ Fin (trialWidth p m ancChi) :=
  blockEmb p (by unfold trialWidth; omega)

/-- Wire index of `trialRegA`. -/
@[simp] theorem trialRegA_apply_val (p m ancChi : ℕ) (i : Fin m) :
    (trialRegA p m ancChi i).val = i.val + p := by
  simp [trialRegA]

/-- Embedding of the `m` zero-reflection ancilla qubits inside `trialWidth p m ancChi`. -/
@[expose] def trialRegAnc0 (p m ancChi : ℕ) : Fin m ↪ Fin (trialWidth p m ancChi) :=
  blockEmb (p + m) (by unfold trialWidth; omega)

/-- Wire index of `trialRegAnc0`. -/
@[simp] theorem trialRegAnc0_apply_val (p m ancChi : ℕ) (i : Fin m) :
    (trialRegAnc0 p m ancChi i).val = i.val + (p + m) := by
  simp [trialRegAnc0]

/-- Embedding of the `ancChi` oracle-ancilla qubits inside `trialWidth p m ancChi`. -/
@[expose] def trialRegAncChi (p m ancChi : ℕ) : Fin ancChi ↪ Fin (trialWidth p m ancChi) :=
  blockEmb (p + m + m) (by unfold trialWidth; omega)

/-- Wire index of `trialRegAncChi`. -/
@[simp] theorem trialRegAncChi_apply_val (p m ancChi : ℕ) (i : Fin ancChi) :
    (trialRegAncChi p m ancChi i).val = i.val + (p + m + m) := by
  simp [trialRegAncChi]

/-- Single random-iteration QSearch trial circuit: prepares uniform `k < 2^p`, applies `A`
once, then executes `binaryPowCircuit` of `ctrlGroverStep` (making `2^p - 1` controlled
steps, i.e., `2 * 2^p - 1` calls to `A`/`A⁻¹`). -/
noncomputable def qsearchTrialCircuit {p m ancChi : ℕ} (A : Circuit m)
    (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi)) :
    Circuit (trialWidth p m ancChi) :=
  let regK := trialRegK p m ancChi
  let regA := trialRegA p m ancChi
  let regAnc0 := trialRegAnc0 p m ancChi
  have hrc (r : Fin p) (i : Fin m) : regA i ≠ regK r := by
    intro h; have := congrArg Fin.val h; simp [regA, regK, trialRegA, trialRegK] at this; omega
  have hac (r : Fin p) (i : Fin m) : regAnc0 i ≠ regK r := by
    intro h; have := congrArg Fin.val h
    simp [regAnc0, regK, trialRegAnc0, trialRegK] at this; omega
  have hra (i j : Fin m) : regA i ≠ regAnc0 j := by
    intro h; have := congrArg Fin.val h
    simp [regA, regAnc0, trialRegA, trialRegAnc0] at this; omega
  hadamardLayer regK ++
    A.mapWires regA ++
    (List.finRange p).flatMap fun r ↦
      repeatCircuit (2 ^ r.val)
        (ctrlGroverStep A (regK r) regA regAnc0 (ctrlSchiAt r) (hrc r) (hac r) hra)

/-- Length of `qsearchTrialCircuit` when each `ctrlSchiAt r` has length `sChi`. -/
theorem length_qsearchTrialCircuit {p m ancChi sChi : ℕ} (A : Circuit m)
    (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (hsChi : ∀ r, (ctrlSchiAt r).length = sChi) :
    (qsearchTrialCircuit A ctrlSchiAt).length =
      p + A.length + (2 ^ p - 1) * (sChi + 2 * A.length + 4 * m + 2) := by
  unfold qsearchTrialCircuit
  simp only [List.length_append, length_hadamardLayer, length_mapWires]
  congr 1
  let regK := trialRegK p m ancChi
  let regA := trialRegA p m ancChi
  let regAnc0 := trialRegAnc0 p m ancChi
  have hrc (r : Fin p) (i : Fin m) : regA i ≠ regK r := by
    intro h; have := congrArg Fin.val h; simp [regA, regK, trialRegA, trialRegK] at this; omega
  have hac (r : Fin p) (i : Fin m) : regAnc0 i ≠ regK r := by
    intro h; have := congrArg Fin.val h
    simp [regAnc0, regK, trialRegAnc0, trialRegK] at this; omega
  have hra (i j : Fin m) : regA i ≠ regAnc0 j := by
    intro h; have := congrArg Fin.val h
    simp [regA, regAnc0, trialRegA, trialRegAnc0] at this; omega
  have hlen :
      ((List.finRange p).flatMap fun r ↦
        repeatCircuit (2 ^ r.val)
          (ctrlGroverStep A (regK r) regA regAnc0 (ctrlSchiAt r) (hrc r) (hac r) hra)).length =
      (2 ^ p - 1) * (sChi + 2 * A.length + 4 * m + 2) := by
    rw [List.length_flatMap]
    have hmap :
        ((List.finRange p).map fun r ↦
          (repeatCircuit (2 ^ r.val)
            (ctrlGroverStep A (regK r) regA regAnc0 (ctrlSchiAt r)
              (hrc r) (hac r) hra)).length) =
        (List.finRange p).map fun r ↦ 2 ^ r.val * (sChi + 2 * A.length + 4 * m + 2) := by
      refine List.map_congr_left fun r _ ↦ ?_
      rw [length_repeatCircuit, length_ctrlGroverStep, hsChi r]
    rw [hmap, ← List.ofFn_eq_map, List.sum_ofFn, ← sum_mul]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i)]
    have hgeom : ∀ n : ℕ, (∑ i ∈ range n, 2 ^ i) + 1 = 2 ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [sum_range_succ, pow_succ]; linarith
    rw [← hgeom p, Nat.add_sub_cancel]
  exact hlen

/-- Exact final state of `qsearchTrialCircuit` started on `|0⟩`: uniform superposition over
`k : Fin p → Bool` of `Q(A.eval, χ)^(equivFin p k) (A.eval |0^m⟩)` on `trialRegA`. -/
theorem eval_qsearchTrialCircuit_zero {p m ancChi : ℕ} (A : Circuit m)
    (χ : (Fin m → Bool) → Bool) (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (hSchi : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin m → Bool),
      Circuit.eval (ctrlSchiAt r)
        (ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi))))) =
      (if k r && χ z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi))))) :
    Circuit.eval (qsearchTrialCircuit A ctrlSchiAt) (ket (zeroBits (trialWidth p m ancChi))) =
      (((Real.sqrt (2 ^ p))⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin p → Bool,
          embedKet (trialRegA p m ancChi)
            (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi)))
            (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p k : ℕ))
              (Circuit.eval A (ket (zeroBits m)))) := by
  let w := trialWidth p m ancChi
  let regK := trialRegK p m ancChi
  let regA := trialRegA p m ancChi
  let regAnc0 := trialRegAnc0 p m ancChi
  have hrc (r : Fin p) (i : Fin m) : regA i ≠ regK r := by
    intro h; have := congrArg Fin.val h; simp [regA, regK, trialRegA, trialRegK] at this; omega
  have hac (r : Fin p) (i : Fin m) : regAnc0 i ≠ regK r := by
    intro h; have := congrArg Fin.val h
    simp [regAnc0, regK, trialRegAnc0, trialRegK] at this; omega
  have hra (i j : Fin m) : regA i ≠ regAnc0 j := by
    intro h; have := congrArg Fin.val h
    simp [regA, regAnc0, trialRegA, trialRegAnc0] at this; omega
  unfold qsearchTrialCircuit
  rw [Circuit.eval_append, Circuit.eval_append,
    eval_hadamardLayer_ket_zero regK (fun _ ↦ rfl), map_smul, map_sum, map_smul, map_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  have hcompA : glue regK k (zeroBits w) ∘ regA = zeroBits m := by
    ext i
    exact glue_of_not regK k (zeroBits w) fun r h ↦ hrc r i h.symm
  rw [eval_mapWires_ket, hcompA]
  -- Define the uniform step function indexed by control wire `c : Fin w`
  let step : Fin w → Circuit w := fun c ↦
    if h : ∃ r : Fin p, regK r = c then
      ctrlGroverStep A (regK h.choose) regA regAnc0 (ctrlSchiAt h.choose)
        (hrc h.choose) (hac h.choose) hra
    else []
  have hstep_eq (r : Fin p) :
      step (regK r) = ctrlGroverStep A (regK r) regA regAnc0 (ctrlSchiAt r)
        (hrc r) (hac r) hra := by
    have hex : ∃ r' : Fin p, regK r' = regK r := ⟨r, rfl⟩
    simp only [step, hex, ↓reduceDIte]
    have hch : hex.choose = r := regK.injective hex.choose_spec
    have hgen (r₁ r₂ : Fin p) (heq : r₁ = r₂) :
        ctrlGroverStep A (regK r₁) regA regAnc0 (ctrlSchiAt r₁) (hrc r₁) (hac r₁) hra =
        ctrlGroverStep A (regK r₂) regA regAnc0 (ctrlSchiAt r₂) (hrc r₂) (hac r₂) hra := by
      subst heq; rfl
    exact hgen _ r hch
  have hbp :
      ((List.finRange p).flatMap fun r ↦
        repeatCircuit (2 ^ r.val)
          (ctrlGroverStep A (regK r) regA regAnc0 (ctrlSchiAt r) (hrc r) (hac r) hra)) =
      binaryPowCircuit regK step := by
    unfold binaryPowCircuit
    refine List.flatMap_congr fun r _ ↦ ?_
    rw [hstep_eq r]
  rw [hbp]
  refine eval_binaryPowCircuit regK regA step (amplitudeAmpOp (Circuit.eval A) χ)
    (zeroBits w) (fun r k' φ ↦ ?_) k (Circuit.eval A (ket (zeroBits m)))
  rw [hstep_eq r]
  have hanc0 : ∀ i, glue regK k' (zeroBits w) (regAnc0 i) = false := fun i ↦
    glue_of_not regK k' (zeroBits w) fun s h ↦ hac s i h.symm
  have hkr : glue regK k' (zeroBits w) (regK r) = k' r := glue_apply_emb regK k' (zeroBits w) r
  have hSchi' : ∀ z : Fin m → Bool,
      Circuit.eval (ctrlSchiAt r) (ket (glue regA z (glue regK k' (zeroBits w)))) =
        (if glue regK k' (zeroBits w) (regK r) && χ z then (-1 : ℂ) else 1) •
          ket (glue regA z (glue regK k' (zeroBits w))) := fun z ↦ by
    rw [hkr]; exact hSchi r k' z
  simpa only [hkr] using
    eval_ctrlGroverStep A χ (regK r) regA regAnc0 (ctrlSchiAt r) (hrc r) (hac r) hra hanc0 hSchi' φ

/-- Measurement probability of any event `E ⊆ Fin m → Bool` on the state register `trialRegA`
of `qsearchTrialCircuit` equals the average over `k < 2^p` of `measureProb (Q^k (A |0⟩)) E`. -/
theorem measureProb_qsearchTrialCircuit {p m ancChi : ℕ} (A : Circuit m)
    (χ : (Fin m → Bool) → Bool) (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (hSchi : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin m → Bool),
      Circuit.eval (ctrlSchiAt r)
        (ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi))))) =
      (if k r && χ z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi)))))
    (E : Finset (Fin m → Bool)) :
    measureProb (Circuit.run (qsearchTrialCircuit A ctrlSchiAt) (zeroBits (trialWidth p m ancChi)))
        (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E) =
      (∑ k ∈ range (2 ^ p),
        measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ k)
          (Circuit.eval A (ket (zeroBits m)))) E) / (2 ^ p : ℝ) := by
  let w := trialWidth p m ancChi
  let regK := trialRegK p m ancChi
  let regA := trialRegA p m ancChi
  have hKA (r : Fin p) (i : Fin m) : regK r ≠ regA i := by
    intro h; have := congrArg Fin.val h; simp [regK, regA, trialRegK, trialRegA] at this; omega
  rw [Circuit.run, eval_qsearchTrialCircuit_zero A χ ctrlSchiAt hSchi, measureProb_smul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (by positivity),
    inv_mul_eq_div]
  congr 1
  -- Expand the sum over all basis states `y` with `y ∘ regA ∈ E`
  have hcoord (y : Fin w → Bool) :
      (∑ k : Fin p → Bool,
        embedKet regA (glue regK k (zeroBits w))
          (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p k : ℕ))
            (Circuit.eval A (ket (zeroBits m))))).ofLp y =
      if ∀ j, (∀ r, regK r ≠ j) → (∀ i, regA i ≠ j) → y j = false then
        (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p (y ∘ regK) : ℕ))
          (Circuit.eval A (ket (zeroBits m)))).ofLp (y ∘ regA)
      else 0 := by
    simp only [WithLp.ofLp_sum, Finset.sum_apply, embedKet_apply]
    by_cases hoff : ∀ j, (∀ r, regK r ≠ j) → (∀ i, regA i ≠ j) → y j = false
    · simp only [eq_true hoff, ↓reduceIte]
      rw [sum_eq_single (y ∘ regK)]
      · have hAg : AgreeOff regA y (glue regK (y ∘ regK) (zeroBits w)) := by
          intro j hjA
          by_cases hjK : ∃ r, regK r = j
          · obtain ⟨r, rfl⟩ := hjK
            simp [glue_apply_emb]
          · rw [glue_of_not regK _ _ (forall_not_of_not_exists hjK)]
            exact hoff j (forall_not_of_not_exists hjK) hjA
        simp only [eq_true hAg, ↓reduceIte]
      · intro k _ hk
        have hnot : ¬AgreeOff regA y (glue regK k (zeroBits w)) := fun hAg ↦
          hk (funext fun r ↦ by
            have := hAg (regK r) (fun i h ↦ hKA r i h.symm)
            simpa [glue_apply_emb] using this.symm)
        simp only [eq_false hnot, ↓reduceIte]
      · intro h; exact absurd (mem_univ _) h
    · simp only [eq_false hoff, ↓reduceIte]
      refine sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬AgreeOff regA y (glue regK k (zeroBits w)) := fun hAg ↦
        hoff fun j hjK hjA ↦ by
          have := hAg j hjA
          rwa [glue_of_not regK k (zeroBits w) hjK] at this
      simp only [eq_false hnot, ↓reduceIte]
  rw [measureProb]
  change (∑ y ∈ univ.filter (fun y : Fin w → Bool ↦ y ∘ regA ∈ E),
      ‖(∑ k : Fin p → Bool,
        embedKet regA (glue regK k (zeroBits w))
          (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p k : ℕ))
            (Circuit.eval A (ket (zeroBits m))))).ofLp y‖ ^ 2) = _
  simp_rw [hcoord]
  -- Partition `y` by `k = y ∘ regK` and `z = y ∘ regA` (off-wire bits must be `false`)
  let offZero : (Fin w → Bool) → Prop :=
    fun y ↦ ∀ j, (∀ r, regK r ≠ j) → (∀ i, regA i ≠ j) → y j = false
  have hsum_eq :
      (∑ y ∈ univ.filter (fun y : Fin w → Bool ↦ y ∘ regA ∈ E),
        ‖if offZero y then
          (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p (y ∘ regK) : ℕ))
            (Circuit.eval A (ket (zeroBits m)))).ofLp (y ∘ regA)
        else 0‖ ^ 2) =
      ∑ k : Fin p → Bool, ∑ z ∈ E,
        ‖(((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p k : ℕ))
          (Circuit.eval A (ket (zeroBits m)))).ofLp z‖ ^ 2 := by
    classical
    have hfilt :
        (∑ y ∈ univ.filter (fun y : Fin w → Bool ↦ y ∘ regA ∈ E),
          ‖if offZero y then
            (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p (y ∘ regK) : ℕ))
              (Circuit.eval A (ket (zeroBits m)))).ofLp (y ∘ regA)
          else 0‖ ^ 2) =
        ∑ y ∈ (univ.filter fun y : Fin w → Bool ↦ y ∘ regA ∈ E).filter offZero,
          ‖(((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p (y ∘ regK) : ℕ))
            (Circuit.eval A (ket (zeroBits m)))).ofLp (y ∘ regA)‖ ^ 2 := by
      conv_rhs => rw [sum_filter]
      refine sum_congr rfl fun y _ ↦ ?_
      by_cases hy : offZero y
      · simp only [eq_true hy, ↓reduceIte]
        dsimp only [offZero] at hy
        simp only [eq_true hy, ↓reduceIte]
      · simp only [eq_false hy, ↓reduceIte, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        dsimp only [offZero] at hy
        simp only [eq_false hy, ↓reduceIte]
    rw [hfilt, ← sum_product']
    let pack : (Fin p → Bool) × (Fin m → Bool) → (Fin w → Bool) :=
      fun p' ↦ glue regA p'.2 (glue regK p'.1 (zeroBits w))
    symm
    refine sum_nbij' (fun p' ↦ pack p') (fun y ↦ (y ∘ regK, y ∘ regA)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨k, z⟩ hp
      simp only [mem_product, mem_univ, true_and] at hp
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by simp [pack, hp]⟩, ?_⟩
      intro j hjK hjA
      dsimp only [pack]
      rw [glue_of_not regA _ _ hjA, glue_of_not regK _ _ hjK]
      rfl
    · intro y hy
      have hyE : y ∘ regA ∈ E := (mem_filter.mp (mem_filter.mp hy).1).2
      simp [hyE]
    · rintro ⟨k, z⟩ _
      simp only [pack, Prod.mk.injEq, glue_comp, and_true]
      ext r
      change glue regA z (glue regK k (zeroBits w)) (regK r) = k r
      rw [glue_of_not regA _ _ (fun i h ↦ hKA r i h.symm), glue_apply_emb]
    · intro y hy
      have hy0 : offZero y := (mem_filter.mp hy).2
      ext j
      dsimp only [pack]
      by_cases hjA : ∃ i, regA i = j
      · obtain ⟨i, rfl⟩ := hjA
        simp [glue_apply_emb]
      · rw [glue_of_not regA _ _ (forall_not_of_not_exists hjA)]
        by_cases hjK : ∃ r, regK r = j
        · obtain ⟨r, rfl⟩ := hjK
          simp [glue_apply_emb]
        · rw [glue_of_not regK _ _ (forall_not_of_not_exists hjK)]
          exact (hy0 j (forall_not_of_not_exists hjK) (forall_not_of_not_exists hjA)).symm
    · rintro ⟨k, z⟩ _
      have hK : pack (k, z) ∘ regK = k := by
        ext r
        change glue regA z (glue regK k (zeroBits w)) (regK r) = k r
        rw [glue_of_not regA _ _ (fun i h ↦ hKA r i h.symm), glue_apply_emb]
      have hA : pack (k, z) ∘ regA = z := glue_comp regA z _
      rw [hK, hA]
  change (∑ y ∈ univ.filter (fun y : Fin w → Bool ↦ y ∘ regA ∈ E),
      ‖if offZero y then
        (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p (y ∘ regK) : ℕ))
          (Circuit.eval A (ket (zeroBits m)))).ofLp (y ∘ regA)
      else 0‖ ^ 2) = _
  rw [hsum_eq]
  have heqv := Fintype.sum_equiv (BitString.equivFin p)
    (fun k : Fin p → Bool ↦
      measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p k : ℕ))
        (Circuit.eval A (ket (zeroBits m)))) E)
    (fun k : Fin (2 ^ p) ↦
      measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ (k : ℕ))
        (Circuit.eval A (ket (zeroBits m)))) E)
    (fun _ ↦ rfl)
  change (∑ k : Fin p → Bool,
      measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ (BitString.equivFin p k : ℕ))
        (Circuit.eval A (ket (zeroBits m)))) E) = _
  rw [heqv, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ k)
      (Circuit.eval A (ket (zeroBits m)))) E)]

/-- Success probability lower bound for `qsearchTrialCircuit` when `0 < a < 3/4`,
`1 / T ≤ a`, and `4 * √T ≤ 2^p`: exceeds `7/16`. -/
theorem seven_sixteenths_le_measureProb_qsearchTrialCircuit {p m ancChi : ℕ} {T : ℝ}
    (hT : 0 < T) (hp : 4 * Real.sqrt T ≤ (2 ^ p : ℝ)) (A : Circuit m)
    (χ : (Fin m → Bool) → Bool) (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (hSchi : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin m → Bool),
      Circuit.eval (ctrlSchiAt r)
        (ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi))))) =
      (if k r && χ z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi)))))
    (ha_low : T⁻¹ ≤ measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ))
    (ha_high : measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ) < 3 / 4) :
    7 / 16 ≤
      measureProb (Circuit.run (qsearchTrialCircuit A ctrlSchiAt)
          (zeroBits (trialWidth p m ancChi)))
        (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ goodSet χ) := by
  rw [measureProb_qsearchTrialCircuit A χ ctrlSchiAt hSchi (goodSet χ)]
  simp only [measureProb_iter_amplitudeAmpOp]
  set a := measureProb (Circuit.eval A (ket (zeroBits m))) (goodSet χ)
  set θ := ampAngle (Circuit.eval A) χ
  have ha0 : 0 < a := lt_of_lt_of_le (inv_pos.mpr hT) ha_low
  have h1ma : 1 / 4 < 1 - a := by linarith
  have hsin2 : Real.sqrt a < Real.sin (2 * θ) := by
    rw [Real.sin_two_mul, sin_ampAngle, cos_ampAngle]
    have hsq : (1 / 2 : ℝ) < Real.sqrt (1 - a) := by
      have : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← this]
      exact Real.sqrt_lt_sqrt (by norm_num) h1ma
    have hsqa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha0
    nlinarith
  have hTsqrt : (Real.sqrt T)⁻¹ ≤ Real.sqrt a := by
    rw [← Real.sqrt_inv]
    exact Real.sqrt_le_sqrt ha_low
  have hmsin : (4 : ℝ) < (2 ^ p : ℝ) * Real.sin (2 * θ) := by
    have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
    have hprod : 4 ≤ (2 ^ p : ℝ) * (Real.sqrt T)⁻¹ := by
      rw [le_mul_inv_iff₀ (Real.sqrt_pos.mpr hT)]
      linarith
    have hlt : (Real.sqrt T)⁻¹ < Real.sin (2 * θ) := lt_of_le_of_lt hTsqrt hsin2
    calc (4 : ℝ) ≤ (2 ^ p : ℝ) * (Real.sqrt T)⁻¹ := hprod
      _ < (2 ^ p : ℝ) * Real.sin (2 * θ) := mul_lt_mul_of_pos_left hlt h2p_pos
  have hsin2_pos : 0 < Real.sin (2 * θ) :=
    lt_trans (Real.sqrt_pos.mpr ha0) hsin2
  have hle := le_sum_sin_sq θ (2 ^ p) hsin2_pos
  have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  rw [le_div_iff₀ h2p_pos]
  have h4 : 1 / (4 * Real.sin (2 * θ)) < (2 ^ p : ℝ) / 16 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcast : ((2 ^ p : ℕ) : ℝ) = (2 ^ p : ℝ) := by push_cast; rfl
  rw [hcast] at hle
  linarith

/-- Sub-event false-positive bound for `qsearchTrialCircuit`: for any `E ⊆ goodSet χ`,
`measureProb` of `E` on `trialRegA` is at most `(2 * 2^p)^2 * measureProb (A |0⟩) E`. -/
theorem measureProb_qsearchTrialCircuit_subset_le {p m ancChi : ℕ} (A : Circuit m)
    (χ : (Fin m → Bool) → Bool) (ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi))
    (hSchi : ∀ (r : Fin p) (k : Fin p → Bool) (z : Fin m → Bool),
      Circuit.eval (ctrlSchiAt r)
        (ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi))))) =
      (if k r && χ z then (-1 : ℂ) else 1) •
        ket (glue (trialRegA p m ancChi) z
          (glue (trialRegK p m ancChi) k (zeroBits (trialWidth p m ancChi)))))
    {E : Finset (Fin m → Bool)} (hE : E ⊆ goodSet χ) :
    measureProb (Circuit.run (qsearchTrialCircuit A ctrlSchiAt)
        (zeroBits (trialWidth p m ancChi)))
        (univ.filter fun y ↦ y ∘ trialRegA p m ancChi ∈ E) ≤
      ((2 * (2 ^ p : ℝ)) ^ 2) * measureProb (Circuit.eval A (ket (zeroBits m))) E := by
  rw [measureProb_qsearchTrialCircuit A χ ctrlSchiAt hSchi E]
  have h2p_pos : (0 : ℝ) < (2 ^ p : ℝ) := by positivity
  rw [div_le_iff₀ h2p_pos]
  calc ∑ k ∈ range (2 ^ p),
        measureProb (((amplitudeAmpOp (Circuit.eval A) χ) ^ k)
          (Circuit.eval A (ket (zeroBits m)))) E
      ≤ ∑ k ∈ range (2 ^ p),
          ((2 * (k : ℝ) + 1) ^ 2) * measureProb (Circuit.eval A (ket (zeroBits m))) E :=
        sum_le_sum fun k _ ↦ measureProb_iter_amplitudeAmpOp_subset_le (Circuit.eval A) χ hE k
    _ ≤ ∑ _k ∈ range (2 ^ p),
          ((2 * (2 ^ p : ℝ)) ^ 2) * measureProb (Circuit.eval A (ket (zeroBits m))) E := by
        refine sum_le_sum fun k hk ↦ ?_
        have hklt : (k : ℝ) + 1 ≤ (2 ^ p : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt (mem_range.mp hk)
        have hsq : (2 * (k : ℝ) + 1) ^ 2 ≤ (2 * (2 ^ p : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 2
        exact mul_le_mul_of_nonneg_right hsq (measureProb_nonneg _ _)
    _ = ((2 * (2 ^ p : ℝ)) ^ 2) * measureProb (Circuit.eval A (ket (zeroBits m))) E *
          (2 ^ p : ℝ) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        push_cast; ring

/-! ### Query-accounting helpers for `xorQuery`, `ctrlSchiOfXor`, and `qsearchTrialCircuit` -/

private theorem place_injective {k n : ℕ} (A : Fin k ↪ Fin n) : Function.Injective (place A) := by
  intro U V h
  apply Subtype.ext; apply Matrix.ext; intro b c
  let r : {j // ¬∃ i, A i = j} → Bool := fun _ ↦ false
  let y := (splitEquiv A).symm (b, r); let x := (splitEquiv A).symm (c, r)
  have hxy : ∀ j, (¬∃ i, A i = j) → y j = x j := fun j hj ↦ by
    simp only [y, x, splitEquiv_symm_apply_of_not A _ r j hj]
  have hy : y ∘ A = b := funext fun i ↦ splitEquiv_symm_apply_wire A b r i
  have hx : x ∘ A = c := funext fun i ↦ splitEquiv_symm_apply_wire A c r i
  have hU : (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) b c := by
    rw [place_apply]; split_ifs; rw [hy, hx]
  have hV : (place A V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
      (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) b c := by
    rw [place_apply]; split_ifs; rw [hy, hx]
  rw [h] at hU; exact hU.symm.trans hV

/-- `xorQuery H e` is self-inverse as a `PlacedGate`. -/
theorem placedGateInv_xorQuery {a b w : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (e : Fin (a + b) ↪ Fin w) :
    placedGateInv (xorQuery H e) = xorQuery H e := by
  let g := xorQuery H e
  have hg_mat_sq : g.matrix * g.matrix = 1 := by
    apply Subtype.ext
    apply Matrix.ext
    intro y x
    have htw := xorQuery_eval_twice H e (ket x)
    have hL : (unitaryEquiv (g.matrix * g.matrix) (ket x)).ofLp y =
        ((g.matrix * g.matrix : Matrix.unitaryGroup (Fin w → Bool) ℂ) :
          Matrix (Fin w → Bool) (Fin w → Bool) ℂ) y x := by
      simp only [unitaryEquiv_apply, Matrix.mulVec, dotProduct, ket_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', mem_univ, ↓reduceIte]
    have hL2 : (unitaryEquiv (g.matrix * g.matrix) (ket x)).ofLp y = (ket x).ofLp y := by
      rw [unitaryEquiv_mul]
      exact congrArg (fun ψ : Qubits w ↦ ψ.ofLp y) htw
    have hR : (ket x).ofLp y = (1 : Matrix (Fin w → Bool) (Fin w → Bool) ℂ) y x := by
      by_cases h : y = x
      · subst h; simp [ket_apply]
      · simp [ket_apply, h]
    exact hL.symm.trans (hL2.trans hR)
  have hsq : g.gate * g.gate = 1 := by
    refine place_injective g.wires ?_
    rw [map_mul, map_one]
    exact hg_mat_sq
  have hinv : g.gate⁻¹ = g.gate := inv_eq_of_mul_eq_one_left hsq
  exact congrArg (fun gt ↦ PlacedGate.mk g.arity gt g.wires) hinv

/-- Inverting a singleton `[xorQuery H e]` circuit returns itself. -/
theorem circuitInv_singleton_xorQuery {a b w : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (e : Fin (a + b) ↪ Fin w) :
    circuitInv [xorQuery H e] = [xorQuery H e] := by
  rw [circuitInv_cons, circuitInv_nil, List.nil_append, placedGateInv_xorQuery]

/-- `sub : Circuit W` is a single coherent XOR-oracle call to `H : (Fin a → Bool) → Fin b → Bool`
(possibly wire-lifted through an embedding `Fin w' ↪ Fin W`). -/
@[expose] def IsXorQueryCall {a b W : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (sub : Circuit W) : Prop :=
  ∃ (w' : ℕ) (e : Fin (a + b) ↪ Fin w') (f : Fin w' ↪ Fin W),
    sub = Circuit.mapWires f [xorQuery H e]

theorem isXorQueryCall_singleton {a b W : ℕ} (H : (Fin a → Bool) → Fin b → Bool)
    (e : Fin (a + b) ↪ Fin W) : IsXorQueryCall H [xorQuery H e] :=
  ⟨W, e, (Equiv.refl (Fin W)).toEmbedding, by
    simp only [Circuit.mapWires, List.map_cons, List.map_nil, PlacedGate.mapWires]
    rfl⟩

theorem isXorQueryCall_mapWires {a b W W' : ℕ} {H : (Fin a → Bool) → Fin b → Bool}
    {sub : Circuit W} (f' : Fin W ↪ Fin W') (h : IsXorQueryCall H sub) :
    IsXorQueryCall H (Circuit.mapWires f' sub) := by
  obtain ⟨w', e, f, rfl⟩ := h
  exact ⟨w', e, f.trans f', mapWires_mapWires f f' _⟩

theorem isXorQueryCall_circuitInv {a b W : ℕ} {H : (Fin a → Bool) → Fin b → Bool}
    {sub : Circuit W} (h : IsXorQueryCall H sub) :
    IsXorQueryCall H (circuitInv sub) := by
  obtain ⟨w', e, f, rfl⟩ := h
  refine ⟨w', e, f, ?_⟩
  rw [circuitInv_mapWires, circuitInv_cons, circuitInv_nil, List.nil_append,
    placedGateInv_xorQuery]

/-- Operation tags for Amplitude Amplification (`QSearch`): calls to `A`, `A⁻¹`, and `xorQuery χ`.
-/
inductive QSearchOp where
  | callA
  | callAInv
  | queryChi
  deriving DecidableEq

/-- `QueryOp` inversion map for `QSearchOp` (swapping `callA` and `callAInv`). -/
@[expose] def QSearchOp.inv : QSearchOp → QSearchOp
  | .callA => .callAInv
  | .callAInv => .callA
  | .queryChi => .queryChi

@[simp] theorem QSearchOp.inv_callA : QSearchOp.inv .callA = .callAInv := rfl
@[simp] theorem QSearchOp.inv_callAInv : QSearchOp.inv .callAInv = .callA := rfl
@[simp] theorem QSearchOp.inv_queryChi : QSearchOp.inv .queryChi = .queryChi := rfl

/-- Structured `QueryOp` representation of `ctrlSchiOfXor` with `2` `xorQuery` calls and `1`
elementary `CZ` gate. -/
noncomputable def ctrlSchiOfXorOps {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) :
    List (QueryOp w QSearchOp) :=
  let eQ : Fin (m + 1) ↪ Fin w := appendEmb regA (wire1 ancBit) (fun i _ h ↦ hra i h)
  let H : (Fin m → Bool) → Fin 1 → Bool := fun x _ ↦ χ x
  [.call .queryChi [xorQuery H eQ],
   .elem (placeCtrlZ hac.symm),
   .call .queryChi [xorQuery H eQ]]

theorem toCircuit_ctrlSchiOfXorOps {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) :
    QueryOp.toCircuit (ctrlSchiOfXorOps χ ctrl regA ancBit hac hra) =
      ctrlSchiOfXor χ ctrl regA ancBit hac hra := by
  simp [ctrlSchiOfXorOps, ctrlSchiOfXor]

theorem allElemOver_ctrlSchiOfXorOps {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) :
    QueryOp.AllElemOver ElementaryGateSet (ctrlSchiOfXorOps χ ctrl regA ancBit hac hra) := by
  refine ⟨IsElementaryGate.ctrlZ, trivial⟩

theorem allCallsSat_ctrlSchiOfXorOps {m w : ℕ} (χ : (Fin m → Bool) → Bool)
    (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) :
    QueryOp.AllCallsSat (fun tag sub ↦
      tag = .queryChi ∧ IsXorQueryCall (fun (x : Fin m → Bool) (_ : Fin 1) ↦ χ x) sub)
      (ctrlSchiOfXorOps χ ctrl regA ancBit hac hra) := by
  simp only [ctrlSchiOfXorOps, QueryOp.allCallsSat_cons_call, QueryOp.allCallsSat_cons_elem,
    QueryOp.allCallsSat_nil]
  exact ⟨⟨trivial, isXorQueryCall_singleton _ _⟩, ⟨trivial, isXorQueryCall_singleton _ _⟩, trivial⟩

theorem callCountPred_ctrlSchiOfXorOps {m w : ℕ} (pred : QSearchOp → Bool)
    (χ : (Fin m → Bool) → Bool) (ctrl : Fin w) (regA : Fin m ↪ Fin w) (ancBit : Fin w)
    (hac : ancBit ≠ ctrl) (hra : ∀ i, regA i ≠ ancBit) :
    QueryOp.callCountPred pred (ctrlSchiOfXorOps χ ctrl regA ancBit hac hra) =
      if pred .queryChi then 2 else 0 := by
  simp only [ctrlSchiOfXorOps, QueryOp.callCountPred_cons_call, QueryOp.callCountPred_cons_elem,
    QueryOp.callCountPred_nil]
  cases pred .queryChi <;> simp

/-- Structured `QueryOp` representation of `qsearchTrialCircuit` parameterized by tags for `A`,
`A⁻¹`, and `ctrlSchiOps`. -/
noncomputable def qsearchTrialOps {p m ancChi : ℕ} {Tag : Type*}
    (Aops : List (QueryOp m Tag)) (invTag : Tag → Tag)
    (ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)) :
    List (QueryOp (trialWidth p m ancChi) Tag) :=
  let regK := trialRegK p m ancChi
  let regA := trialRegA p m ancChi
  let regAnc0 := trialRegAnc0 p m ancChi
  have hrc (r : Fin p) (i : Fin m) : regA i ≠ regK r := by
    intro h; have := congrArg Fin.val h; simp [regA, regK, trialRegA, trialRegK] at this; omega
  have hac (r : Fin p) (i : Fin m) : regAnc0 i ≠ regK r := by
    intro h; have := congrArg Fin.val h
    simp [regAnc0, regK, trialRegAnc0, trialRegK] at this; omega
  have hra (i j : Fin m) : regA i ≠ regAnc0 j := by
    intro h; have := congrArg Fin.val h
    simp [regA, regAnc0, trialRegA, trialRegAnc0] at this; omega
  QueryOp.ofElemCircuit (hadamardLayer regK) ++
    QueryOp.mapWires regA Aops ++
    (List.finRange p).flatMap fun r ↦
      QueryOp.repeatOp (2 ^ r.val)
        (ctrlSchiOps r ++
          QueryOp.mapWires regA (QueryOp.invOp invTag Aops) ++
          QueryOp.ofElemCircuit (ctrlReflectZero (regK r) regA regAnc0 (hrc r) (hac r) hra) ++
          QueryOp.mapWires regA Aops)

theorem toCircuit_qsearchTrialOps {p m ancChi : ℕ} {Tag : Type*}
    {A : Circuit m} {Aops : List (QueryOp m Tag)} (hA : QueryOp.toCircuit Aops = A)
    (invTag : Tag → Tag)
    {ctrlSchiAt : Fin p → Circuit (trialWidth p m ancChi)}
    {ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)}
    (hSchi : ∀ r, QueryOp.toCircuit (ctrlSchiOps r) = ctrlSchiAt r) :
    QueryOp.toCircuit (qsearchTrialOps Aops invTag ctrlSchiOps) =
      qsearchTrialCircuit A ctrlSchiAt := by
  unfold qsearchTrialOps qsearchTrialCircuit
  simp only [QueryOp.toCircuit_append, QueryOp.toCircuit_ofElemCircuit,
    QueryOp.toCircuit_mapWires, hA, QueryOp.toCircuit_flatMap, QueryOp.toCircuit_repeatOp,
    QueryOp.toCircuit_invOp, hSchi]
  rfl

theorem allElemOver_qsearchTrialOps {p m ancChi : ℕ} {Tag : Type*}
    {Aops : List (QueryOp m Tag)} (hA : QueryOp.AllElemOver ElementaryGateSet Aops)
    (invTag : Tag → Tag)
    {ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)}
    (hSchi : ∀ r, QueryOp.AllElemOver ElementaryGateSet (ctrlSchiOps r)) :
    QueryOp.AllElemOver ElementaryGateSet (qsearchTrialOps Aops invTag ctrlSchiOps) := by
  unfold qsearchTrialOps
  simp only [QueryOp.allElemOver_append, QueryOp.allElemOver_flatMap]
  refine ⟨⟨QueryOp.allElemOver_ofElemCircuit (isOver_hadamardLayer _),
    QueryOp.allElemOver_mapWires _ hA⟩, fun r _ ↦ QueryOp.allElemOver_repeatOp _ ?_⟩
  simp only [QueryOp.allElemOver_append]
  exact ⟨⟨⟨hSchi r, QueryOp.allElemOver_mapWires _
    (QueryOp.allElemOver_invOp mem_elementaryGateSet_inv invTag hA)⟩,
    QueryOp.allElemOver_ofElemCircuit (isOver_ctrlReflectZero _ _ _ _ _ _)⟩,
    QueryOp.allElemOver_mapWires _ hA⟩

theorem allCallsSat_qsearchTrialOps {p m ancChi : ℕ} {Tag : Type*}
    {Aops : List (QueryOp m Tag)}
    {P : Tag → Circuit (trialWidth p m ancChi) → Prop}
    {P_A : Tag → Circuit m → Prop} (invTag : Tag → Tag)
    (hPA : ∀ t C, P_A t C → P t (C.mapWires (trialRegA p m ancChi)))
    (hPAInv : ∀ t C, P_A t C → P (invTag t) ((circuitInv C).mapWires (trialRegA p m ancChi)))
    (hA : QueryOp.AllCallsSat P_A Aops)
    {ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag)}
    (hSchi : ∀ r, QueryOp.AllCallsSat P (ctrlSchiOps r)) :
    QueryOp.AllCallsSat P (qsearchTrialOps Aops invTag ctrlSchiOps) := by
  unfold qsearchTrialOps
  simp only [QueryOp.allCallsSat_append, QueryOp.allCallsSat_flatMap]
  refine ⟨⟨QueryOp.allCallsSat_ofElemCircuit _ _, QueryOp.allCallsSat_mapWires _ hPA hA⟩,
    fun r _ ↦ QueryOp.allCallsSat_repeatOp _ ?_⟩
  simp only [QueryOp.allCallsSat_append]
  have hInv : QueryOp.AllCallsSat (fun t C ↦ P t (C.mapWires (trialRegA p m ancChi)))
      (QueryOp.invOp invTag Aops) :=
    QueryOp.allCallsSat_invOp' hPAInv hA
  exact ⟨⟨⟨hSchi r, QueryOp.allCallsSat_mapWires (trialRegA p m ancChi) (fun _ _ h ↦ h) hInv⟩,
    QueryOp.allCallsSat_ofElemCircuit _ _⟩,
    QueryOp.allCallsSat_mapWires _ hPA hA⟩

theorem callCountPred_qsearchTrialOps {p m ancChi : ℕ} {Tag : Type*}
    (pred : Tag → Bool) (Aops : List (QueryOp m Tag)) (invTag : Tag → Tag)
    (ctrlSchiOps : Fin p → List (QueryOp (trialWidth p m ancChi) Tag))
    {sChi : ℕ} (hsChi : ∀ r, QueryOp.callCountPred pred (ctrlSchiOps r) = sChi) :
    QueryOp.callCountPred pred (qsearchTrialOps Aops invTag ctrlSchiOps) =
      QueryOp.callCountPred pred Aops +
        (2 ^ p - 1) * (sChi + QueryOp.callCountPred (fun t ↦ pred (invTag t)) Aops +
          QueryOp.callCountPred pred Aops) := by
  unfold qsearchTrialOps
  simp only [QueryOp.callCountPred_append, QueryOp.callCountPred_ofElemCircuit, zero_add,
    QueryOp.callCountPred_mapWires, QueryOp.callCountPred_flatMap]
  congr 1
  have hmap :
      ((List.finRange p).map fun r ↦
        QueryOp.callCountPred pred
          (QueryOp.repeatOp (2 ^ r.val)
            (ctrlSchiOps r ++
              QueryOp.mapWires (trialRegA p m ancChi) (QueryOp.invOp invTag Aops) ++
              QueryOp.ofElemCircuit (ctrlReflectZero (trialRegK p m ancChi r)
                (trialRegA p m ancChi) (trialRegAnc0 p m ancChi)
                (fun i h ↦ by
                  have := congrArg Fin.val h; simp [trialRegA, trialRegK] at this; omega)
                (fun i h ↦ by
                  have := congrArg Fin.val h; simp [trialRegAnc0, trialRegK] at this; omega)
                (fun i j h ↦ by
                  have := congrArg Fin.val h; simp [trialRegA, trialRegAnc0] at this; omega)) ++
              QueryOp.mapWires (trialRegA p m ancChi) Aops))) =
      (List.finRange p).map fun r ↦
        2 ^ r.val * (sChi + QueryOp.callCountPred (fun t ↦ pred (invTag t)) Aops +
          QueryOp.callCountPred pred Aops) := by
    refine List.map_congr_left fun r _ ↦ ?_
    simp [QueryOp.callCountPred_repeatOp, QueryOp.callCountPred_append, hsChi r,
      QueryOp.callCountPred_invOp]
    ring
  rw [hmap, ← List.ofFn_eq_map, List.sum_ofFn, ← sum_mul]
  congr 1; rw [Fin.sum_univ_eq_sum_range (fun i ↦ 2 ^ i)]
  have hgeom : ∀ n : ℕ, (∑ i ∈ range n, 2 ^ i) + 1 = 2 ^ n := fun n ↦ by
    induction n with | zero => simp | succ n ih => rw [sum_range_succ, pow_succ]; linarith
  rw [← hgeom p, Nat.add_sub_cancel]

end Papers.arxiv_2510_02399
