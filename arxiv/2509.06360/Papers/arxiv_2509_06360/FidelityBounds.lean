module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2509_06360.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fidelity Lower Bounds and Semidefinite Relaxation Soundness

This module formalizes the fidelity lower-bound results of Sections 2 and 3 of `arXiv:2509.06360`:

* `buresAngle_triangle`: the triangle inequality for the Fubini–Study / Bures angle
  `Θ(ψ, φ) = arccos |⟨ψ, φ⟩|`.
* `prop_lb_m` and `prop_lb_m_matrix`: **Proposition 1** (`prop:lb_m`, Eq. (5)), giving the
  multi-step fidelity lower bound from single-step training fidelities.
* `fidelity_eq_one_of_perfect_training` and `sdp_exact_at_perfect_training`: exactness of
  subspace reproduction and of the SDP relaxation when `F_α = F_β⁺ = 1` (Section 3).
* `sdpPrimalOpt_le_stateFidelity` and `sdpPrimalOpt_objMatrixLiteral_le_stateFidelity`:
  soundness of the QCQP and SDP relaxation (Eq. (7)–(11) and Eq. (13)–(14)), together with
  `objMatrixLiteral_qcqp_counterexample` documenting the conjugation convention of Eq. (7)
  (`main.tex:160`).
-/

public section

namespace Papers.arxiv_2509_06360

open scoped ComplexOrder Matrix

/-! ### Triangle inequality for the Bures angle and Proposition 1 -/

/-- The Fubini–Study / Bures angle `Θ(ψ, φ) = arccos |⟨ψ, φ⟩|` satisfies the triangle inequality
on unit vectors in any complex Hilbert space. -/
theorem buresAngle_triangle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ φ χ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (hχ : ‖χ‖ = 1) :
    buresAngle ψ χ ≤ buresAngle ψ φ + buresAngle φ χ := by
  by_cases hsum : Real.pi / 2 ≤ buresAngle ψ φ + buresAngle φ χ
  · exact le_trans (buresAngle_le_pi_div_two ψ χ) hsum
  push Not at hsum
  -- Orthogonal decomposition of `ψ` and `χ` along the unit vector `φ`.
  let ψperp : H := ψ - inner ℂ φ ψ • φ
  let χperp : H := χ - inner ℂ φ χ • φ
  have hφ_ψperp : inner ℂ φ ψperp = 0 := by
    simp [ψperp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
  have hφ_χperp : inner ℂ φ χperp = 0 := by
    simp [χperp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
  have hψ_eq : ψ = inner ℂ φ ψ • φ + ψperp := by simp [ψperp]
  have hχ_eq : χ = inner ℂ φ χ • φ + χperp := by simp [χperp]
  have hnorm_ψperp : ‖ψperp‖ ^ 2 = 1 - ‖inner ℂ ψ φ‖ ^ 2 := by
    have hpyth : ‖inner ℂ φ ψ • φ + ψperp‖ ^ 2 = ‖inner ℂ φ ψ • φ‖ ^ 2 + ‖ψperp‖ ^ 2 := by
      have horth : inner ℂ (inner ℂ φ ψ • φ) ψperp = 0 := by
        rw [inner_smul_left, hφ_ψperp, mul_zero]
      rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    rw [← hψ_eq, hψ, one_pow, norm_smul, hφ, mul_one, norm_inner_symm] at hpyth
    linarith
  have hnorm_χperp : ‖χperp‖ ^ 2 = 1 - ‖inner ℂ φ χ‖ ^ 2 := by
    have hpyth : ‖inner ℂ φ χ • φ + χperp‖ ^ 2 = ‖inner ℂ φ χ • φ‖ ^ 2 + ‖χperp‖ ^ 2 := by
      have horth : inner ℂ (inner ℂ φ χ • φ) χperp = 0 := by
        rw [inner_smul_left, hφ_χperp, mul_zero]
      rw [@norm_add_sq ℂ, horth, map_zero, mul_zero, add_zero]
    rw [← hχ_eq, hχ, one_pow, norm_smul, hφ, mul_one] at hpyth
    linarith
  have hinner_decomp :
      inner ℂ ψ χ = inner ℂ ψ φ * inner ℂ φ χ + inner ℂ ψperp χperp := by
    conv_lhs => rw [hψ_eq, hχ_eq]
    have h1 : inner ℂ ψperp φ = 0 := by rw [← inner_conj_symm, hφ_ψperp, map_zero]
    have hφφ : inner ℂ φ φ = (1 : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K, hφ]
      simp
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      hφ_χperp, h1, hφφ, mul_zero, add_zero, zero_add, mul_one, inner_conj_symm]
    ring
  have hcs : ‖inner ℂ ψperp χperp‖ ≤
      Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) * Real.sqrt (1 - ‖inner ℂ φ χ‖ ^ 2) := by
    calc ‖inner ℂ ψperp χperp‖
        ≤ ‖ψperp‖ * ‖χperp‖ := norm_inner_le_norm ψperp χperp
      _ = Real.sqrt (‖ψperp‖ ^ 2) * Real.sqrt (‖χperp‖ ^ 2) := by
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) * Real.sqrt (1 - ‖inner ℂ φ χ‖ ^ 2) := by
            rw [hnorm_ψperp, hnorm_χperp]
  have hcos_le :
      Real.cos (buresAngle ψ φ + buresAngle φ χ) ≤ ‖inner ℂ ψ χ‖ := by
    rw [Real.cos_add, cos_buresAngle hψ hφ, cos_buresAngle hφ hχ, sin_buresAngle, sin_buresAngle]
    have hrev : ‖inner ℂ ψ φ * inner ℂ φ χ‖ - ‖inner ℂ ψperp χperp‖ ≤ ‖inner ℂ ψ χ‖ := by
      have htri := norm_sub_norm_le (inner ℂ ψ φ * inner ℂ φ χ) (-inner ℂ ψperp χperp)
      rw [sub_neg_eq_add, norm_neg, ← hinner_decomp] at htri
      exact htri
    rw [norm_mul] at hrev
    linarith
  have hsum_nonneg : 0 ≤ buresAngle ψ φ + buresAngle φ χ :=
    add_nonneg (buresAngle_nonneg _ _) (buresAngle_nonneg _ _)
  have hsum_le_pi : buresAngle ψ φ + buresAngle φ χ ≤ Real.pi := by linarith [Real.pi_pos]
  calc buresAngle ψ χ
      = Real.arccos ‖inner ℂ ψ χ‖ := buresAngle_eq_arccos_norm_inner ψ χ
    _ ≤ Real.arccos (Real.cos (buresAngle ψ φ + buresAngle φ χ)) := Real.arccos_le_arccos hcos_le
    _ = buresAngle ψ φ + buresAngle φ χ := Real.arccos_cos hsum_nonneg hsum_le_pi

/-- **Proposition 1 (`prop:lb_m`, Eq. (5))**: The fidelity between the `m`-th step parameterized
state `|Ψᵢ(φ̄_m)⟩ = U_m |Ψᵢ⟩` and the ideally evolved state `T^m |Ψᵢ⟩` is lower bounded by
`cos²(min(∑_{j=1}^m arccos(√f_j), π/2))`, where `f_j = |⟨Ψᵢ(φ̄_j) | T | Ψᵢ(φ̄_{j-1})⟩|²`. -/
theorem prop_lb_m {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →ₗᵢ[ℂ] H) (U : ℕ → H →ₗᵢ[ℂ] H) (hU0 : U 0 = LinearIsometry.id)
    {ψ : H} (hψ : ‖ψ‖ = 1) (m : ℕ) :
    iterFidelityLB (fun j ↦ stateFidelity (U j ψ) (T (U (j - 1) ψ))) m ≤
      stateFidelity (U m ψ) (T^[m] ψ) := by
  have hnorm_iter : ∀ k : ℕ, ‖T^[k] ψ‖ = 1 := by
    intro k
    induction k with
    | zero => simpa using hψ
    | succ k ih => rw [Function.iterate_succ_apply', T.norm_map, ih]
  have hnorm_U : ∀ k : ℕ, ‖U k ψ‖ = 1 := fun k ↦ by rw [(U k).norm_map, hψ]
  have hstep_angle :
      buresAngle (U m ψ) (T^[m] ψ) ≤
        ∑ j ∈ Finset.Icc 1 m,
          Real.arccos (Real.sqrt (stateFidelity (U j ψ) (T (U (j - 1) ψ)))) := by
    induction m with
    | zero =>
      simp only [hU0, LinearIsometry.id_apply, Function.iterate_zero, id_eq, buresAngle_self hψ,
        Finset.Icc_eq_empty (by norm_num : ¬(1 ≤ 0)), Finset.sum_empty, le_refl]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have htri : buresAngle (U (k + 1) ψ) (T^[k + 1] ψ) ≤
          buresAngle (U (k + 1) ψ) (T (U k ψ)) + buresAngle (T (U k ψ)) (T^[k + 1] ψ) :=
        buresAngle_triangle (hnorm_U (k + 1)) (by rw [T.norm_map, hnorm_U k]) (hnorm_iter (k + 1))
      have hshift : buresAngle (T (U k ψ)) (T^[k + 1] ψ) = buresAngle (U k ψ) (T^[k] ψ) := by
        rw [Function.iterate_succ_apply', buresAngle_map_isometry]
      have hsqrt :
          Real.arccos (Real.sqrt (stateFidelity (U (k + 1) ψ) (T (U (k + 1 - 1) ψ)))) =
            buresAngle (U (k + 1) ψ) (T (U k ψ)) := by
        rw [Nat.add_sub_cancel, arccos_sqrt_stateFidelity]
      linarith
  exact iterFidelityLB_le_stateFidelity_of_buresAngle_le (hnorm_U m) (hnorm_iter m) hstep_angle

/-- Converts a unitary matrix `U ∈ Matrix.unitaryGroup ι ℂ` into a linear isometry on
`EuclideanSpace ℂ ι`. -/
noncomputable def unitaryToLinearIsometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U).toLinearMap
  norm_map' v := (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM U).mp hU v

theorem unitaryToLinearIsometry_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : EuclideanSpace ℂ ι) :
    unitaryToLinearIsometry U hU v = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) U v := by
  rfl

/-- Matrix-form specialization of **Proposition 1 (`prop:lb_m`, Eq. (5))** for unitary matrices
`T, U_j ∈ Matrix.unitaryGroup ι ℂ` acting on `EuclideanSpace ℂ ι`. -/
theorem prop_lb_m_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℂ) (hT : T ∈ Matrix.unitaryGroup ι ℂ)
    (U : ℕ → Matrix ι ι ℂ) (hU : ∀ j, U j ∈ Matrix.unitaryGroup ι ℂ) (hU0 : U 0 = 1)
    {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) (m : ℕ) :
    iterFidelityLB
        (fun j ↦ stateFidelity (Matrix.toEuclideanCLM (𝕜 := ℂ) (U j) ψ)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * U (j - 1)) ψ)) m ≤
      stateFidelity (Matrix.toEuclideanCLM (𝕜 := ℂ) (U m) ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (T ^ m) ψ) := by
  let Tli := unitaryToLinearIsometry T hT
  let Uli : ℕ → EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    fun j ↦ unitaryToLinearIsometry (U j) (hU j)
  have hUli0 : Uli 0 = LinearIsometry.id := by
    ext v
    simp [Uli, unitaryToLinearIsometry_apply, hU0]
  have hbase := prop_lb_m Tli Uli hUli0 hψ m
  have hpow : ∀ k : ℕ, Tli^[k] ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (T ^ k) ψ := by
    intro k
    induction k with
    | zero => simp [Tli]
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', unitaryToLinearIsometry_apply, map_mul]
      rfl
  have hstep : ∀ j : ℕ,
      Tli (Uli (j - 1) ψ) = Matrix.toEuclideanCLM (𝕜 := ℂ) (T * U (j - 1)) ψ := by
    intro j
    rw [unitaryToLinearIsometry_apply, unitaryToLinearIsometry_apply, map_mul]
    rfl
  have hUapply : ∀ j : ℕ, Uli j ψ = Matrix.toEuclideanCLM (𝕜 := ℂ) (U j) ψ := fun j ↦
    unitaryToLinearIsometry_apply (U j) (hU j) ψ
  have hfun : (fun j ↦ stateFidelity (Uli j ψ) (Tli (Uli (j - 1) ψ))) =
      fun j ↦ stateFidelity (Matrix.toEuclideanCLM (𝕜 := ℂ) (U j) ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (T * U (j - 1)) ψ) := by
    funext j; rw [hstep j, hUapply j]
  rw [hfun, hpow m, hUapply m] at hbase
  exact hbase

/-! ### QCQP representation, SDP relaxation soundness, and perfect-training exactness -/

/-- Exact quadratic-form identity for the rank-1 matrix `F = f f†` and the objective matrix
`objMatrix c`: `Tr[(f f†) C] = |⟨Φ | Ψ⟩|²`. -/
theorem hermInner_rankOne_objMatrix_eq_stateFidelity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (Φ Ψ : Fin d → H) (c : Fin d → ℂ) :
    hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ))) (objMatrix c) =
      stateFidelity (∑ i : Fin d, c i • Φ i) (∑ j : Fin d, c j • Ψ j) := by
  let f := overlapVec Φ Ψ
  let w := objCoeffVec c
  have hinner :
      inner ℂ (∑ i : Fin d, c i • Φ i) (∑ j : Fin d, c j • Ψ j) =
        ∑ p : Fin d × Fin d, star (w p) * f p := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [w, objCoeffVec_apply, f, overlapVec_apply, star_mul', Complex.star_def,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have htr :
      (Matrix.vecMulVec f (star f) * objMatrix c).trace =
        (∑ p : Fin d × Fin d, star (w p) * f p) * star (∑ p : Fin d × Fin d, star (w p) * f p) := by
    rw [Matrix.trace, objMatrix_eq_vecMulVec]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  rw [hermInner_eq_trace_re, htr, ← hinner, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re, stateFidelity_eq_norm_inner_sq]

/-- Exact trace identity for the diagonal constraint matrix `C_α`:
`Tr[(f f†) C_α] = |⟨Φ_α | Ψ_α⟩|²`. -/
theorem hermInner_rankOne_diagConstraint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (Φ Ψ : Fin d → H) (α : Fin d) :
    hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)))
        (diagConstraintMatrix α) =
      stateFidelity (Φ α) (Ψ α) := by
  rw [hermInner_diagConstraintMatrix, Matrix.vecMulVec_apply, Pi.star_apply, overlapVec_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    stateFidelity_eq_norm_inner_sq]

/-- Exact trace identity for the superposition constraint matrix `C_β⁺` (`β ≠ 0`):
`Tr[(f f†) C_β⁺] = |⟨Φ_β⁺ | Ψ_β⁺⟩|²`. -/
theorem hermInner_rankOne_superposConstraint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (hd : 0 < d) (Φ Ψ : Fin d → H)
    {β : Fin d} (hβ : β.val ≠ 0) :
    hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)))
        (superposConstraintMatrix hd β) =
      stateFidelity (superposState (Φ ⟨0, hd⟩) (Φ β)) (superposState (Ψ ⟨0, hd⟩) (Ψ β)) := by
  have hne : (⟨0, hd⟩ : Fin d) ≠ β := by
    intro h; exact hβ (by simpa [Fin.ext_iff] using h.symm)
  let cβ : Fin d → ℂ :=
    generalSuperposCoeff hd β ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hsumΦ : ∑ i : Fin d, cβ i • Φ i = superposState (Φ ⟨0, hd⟩) (Φ β) := by
    rw [Finset.sum_eq_add (⟨0, hd⟩ : Fin d) β hne]
    · simp only [cβ, generalSuperposCoeff_apply, ite_true, hne.symm, ite_false,
        superposState_eq_smul_add, smul_add]
    · intro x _ ⟨hx0, hxβ⟩
      simp only [cβ, generalSuperposCoeff_apply, hx0, hxβ, ite_false, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumΨ : ∑ j : Fin d, cβ j • Ψ j = superposState (Ψ ⟨0, hd⟩) (Ψ β) := by
    rw [Finset.sum_eq_add (⟨0, hd⟩ : Fin d) β hne]
    · simp only [cβ, generalSuperposCoeff_apply, ite_true, hne.symm, ite_false,
        superposState_eq_smul_add, smul_add]
    · intro x _ ⟨hx0, hxβ⟩
      simp only [cβ, generalSuperposCoeff_apply, hx0, hxβ, ite_false, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [superposConstraintMatrix_eq_objMatrix hd β, hermInner_rankOne_objMatrix_eq_stateFidelity,
    hsumΦ, hsumΨ]

/-- Exact trace identity for an additional two-state superposition constraint `C_α^{a}`
(Eq. (13)–(14)): `Tr[(f f†) C_α^{a}] = |⟨a₀ Φ₀ + a₁ Φ_α | a₀ Ψ₀ + a₁ Ψ_α⟩|²`. -/
theorem hermInner_rankOne_generalSuperposConstraint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (hd : 0 < d) (Φ Ψ : Fin d → H)
    {α : Fin d} (hα : α.val ≠ 0) (a₀ a₁ : ℂ) :
    hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)))
        (generalSuperposConstraintMatrix hd α a₀ a₁) =
      stateFidelity (a₀ • Φ ⟨0, hd⟩ + a₁ • Φ α) (a₀ • Ψ ⟨0, hd⟩ + a₁ • Ψ α) := by
  have hne : (⟨0, hd⟩ : Fin d) ≠ α := by
    intro h; exact hα (by simpa [Fin.ext_iff] using h.symm)
  have hsumΦ : ∑ i : Fin d, generalSuperposCoeff hd α a₀ a₁ i • Φ i =
      a₀ • Φ ⟨0, hd⟩ + a₁ • Φ α := by
    rw [Finset.sum_eq_add (⟨0, hd⟩ : Fin d) α hne]
    · simp only [generalSuperposCoeff_apply, ite_true, hne.symm, ite_false]
    · intro x _ ⟨hx0, hxα⟩
      simp only [generalSuperposCoeff_apply, hx0, hxα, ite_false, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsumΨ : ∑ j : Fin d, generalSuperposCoeff hd α a₀ a₁ j • Ψ j =
      a₀ • Ψ ⟨0, hd⟩ + a₁ • Ψ α := by
    rw [Finset.sum_eq_add (⟨0, hd⟩ : Fin d) α hne]
    · simp only [generalSuperposCoeff_apply, ite_true, hne.symm, ite_false]
    · intro x _ ⟨hx0, hxα⟩
      simp only [generalSuperposCoeff_apply, hx0, hxα, ite_false, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [generalSuperposConstraintMatrix_eq_objMatrix, hermInner_rankOne_objMatrix_eq_stateFidelity,
    hsumΦ, hsumΨ]

/-- Bessel's inequality for the normalization constraint `C_γ^{Nor}` (Eq. (10)):
`Tr[(f f†) C_γ^{Nor}] = ∑_i |⟨Φ_i | Ψ_γ⟩|² ≤ 1` whenever `{Φ_i}` is orthonormal and `‖Ψ_γ‖ = 1`. -/
theorem hermInner_rankOne_normConstraint_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} {Φ Ψ : Fin d → H}
    (hΦ : Orthonormal ℂ Φ) {γ : Fin d} (hΨγ : ‖Ψ γ‖ = 1) :
    hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)))
      (normConstraintMatrix γ) ≤ 1 := by
  rw [hermInner_normConstraintMatrix]
  have hterm : ∀ i : Fin d,
      ((Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ))) (i, γ) (i, γ)).re =
        ‖inner ℂ (Φ i) (Ψ γ)‖ ^ 2 := by
    intro i
    rw [Matrix.vecMulVec_apply, Pi.star_apply, overlapVec_apply, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp_rw [hterm]
  calc ∑ i : Fin d, ‖inner ℂ (Φ i) (Ψ γ)‖ ^ 2
      ≤ ‖Ψ γ‖ ^ 2 := hΦ.sum_inner_products_le (Ψ γ)
    _ = 1 := by rw [hΨγ, one_pow]

/-- The rank-1 matrix `F = f f†` constructed from orthonormal target states `{Φ_i}` and
approximated states `{Ψ_i}` satisfying the fidelity bounds is feasible for the SDP Eq. (11). -/
theorem rankOne_isSdpFeasible {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 0 < d) {Φ Ψ : Fin d → H}
    (hΦ : Orthonormal ℂ Φ) (hΨ : Orthonormal ℂ Ψ)
    {Fdiag Fsup : Fin d → ℝ}
    (hdiag : ∀ α : Fin d, Fdiag α ≤ stateFidelity (Φ α) (Ψ α))
    (hsup : ∀ β : Fin d, β.val ≠ 0 →
      Fsup β ≤ stateFidelity (superposState (Φ ⟨0, hd⟩) (Φ β))
        (superposState (Ψ ⟨0, hd⟩) (Ψ β))) :
    IsSdpFeasible hd Fdiag Fsup
      (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ))) where
  posSemidef := Matrix.posSemidef_vecMulVec_self_star _
  diag_lower α := by rw [hermInner_rankOne_diagConstraint]; exact hdiag α
  diag_upper α := by
    rw [hermInner_rankOne_diagConstraint]
    exact stateFidelity_le_one (hΦ.1 α) (hΨ.1 α)
  sup_lower β hβ := by
    rw [hermInner_rankOne_superposConstraint hd Φ Ψ hβ]
    exact hsup β hβ
  sup_upper β hβ := by
    rw [hermInner_rankOne_superposConstraint hd Φ Ψ hβ]
    have hne : (⟨0, hd⟩ : Fin d) ≠ β := by
      intro h; exact hβ (by simpa [Fin.ext_iff] using h.symm)
    exact stateFidelity_le_one
      (norm_superposState (hΦ.1 ⟨0, hd⟩) (hΦ.1 β) (hΦ.2 hne))
      (norm_superposState (hΨ.1 ⟨0, hd⟩) (hΨ.1 β) (hΨ.2 hne))
  norm_upper γ := hermInner_rankOne_normConstraint_le_one hΦ (hΨ.1 γ)

/-- **SDP Relaxation Lower Bound (Section 3, Eq. (11))**: The optimal value of the SDP relaxation
Eq. (11) lower-bounds the fidelity `|⟨Φ | Ψ⟩|²` for every superposition state
`|Φ⟩ = ∑ c_i |Φ_i⟩`, `|Ψ⟩ = ∑ c_i |Ψ_i⟩` in the subspace. -/
theorem sdpPrimalOpt_le_stateFidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 0 < d) {Φ Ψ : Fin d → H}
    (hΦ : Orthonormal ℂ Φ) (hΨ : Orthonormal ℂ Ψ)
    {Fdiag Fsup : Fin d → ℝ}
    (hdiag : ∀ α : Fin d, Fdiag α ≤ stateFidelity (Φ α) (Ψ α))
    (hsup : ∀ β : Fin d, β.val ≠ 0 →
      Fsup β ≤ stateFidelity (superposState (Φ ⟨0, hd⟩) (Φ β))
        (superposState (Ψ ⟨0, hd⟩) (Ψ β)))
    (c : Fin d → ℂ) :
    sdpPrimalOpt hd Fdiag Fsup (objMatrix c) ≤
      stateFidelity (∑ i : Fin d, c i • Φ i) (∑ j : Fin d, c j • Ψ j) := by
  have hfeas := rankOne_isSdpFeasible hd hΦ hΨ hdiag hsup
  have hbdd :
      BddBelow { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F (objMatrix c) } := by
    refine ⟨0, ?_⟩
    rintro v ⟨F, hF, rfl⟩
    exact hermInner_nonneg_of_posSemidef hF.posSemidef (objMatrix_posSemidef c)
  rw [← hermInner_rankOne_objMatrix_eq_stateFidelity Φ Ψ c]
  exact sdpPrimalOpt_le_of_feasible hbdd hfeas

/-- Transpose invariance of `Matrix.PosSemidef` over `ℂ`. -/
private theorem posSemidef_transpose {n : Type*} [Finite n] {F : Matrix n n ℂ}
    (hF : F.PosSemidef) : Fᵀ.PosSemidef := by
  let _ : Fintype n := Fintype.ofFinite n
  have hconj : F.map star = Fᵀ := by
    ext i j
    have hH := congrFun (congrFun hF.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hH
  rw [← hconj, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    have hH := congrFun (congrFun hF.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using congrArg star hH
  · have h0 := hF.dotProduct_mulVec_nonneg (star x)
    have heq : star x ⬝ᵥ (F.map star *ᵥ x) = star (star (star x) ⬝ᵥ (F *ᵥ star x)) := by
      simp [dotProduct, Matrix.mulVec, star_sum, star_mul', mul_comm]
    rw [heq, Complex.le_def]
    have hre : (0 : ℝ) ≤ (star (star x) ⬝ᵥ (F *ᵥ star x)).re := (Complex.le_def.mp h0).1
    have him : (star (star x) ⬝ᵥ (F *ᵥ star x)).im = 0 := (Complex.le_def.mp h0).2.symm
    exact ⟨by simpa [Complex.star_def] using hre, by simpa [Complex.star_def] using him⟩

/-- Because all minimal constraint matrices `C_α`, `C_β⁺`, `C_γ^{Nor}` are real symmetric,
`F ↦ Fᵀ` preserves feasibility in Eq. (11). -/
theorem isSdpFeasible_transpose_iff {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    IsSdpFeasible hd Fdiag Fsup Fᵀ ↔ IsSdpFeasible hd Fdiag Fsup F := by
  have htr : ∀ A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      Aᵀ = A → hermInner Fᵀ A = hermInner F A := by
    intro A hA
    rw [hermInner_transpose_left, hA]
  constructor <;> intro h
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [Matrix.transpose_transpose] using posSemidef_transpose h.posSemidef
    · intro α; rw [← htr _ (diagConstraintMatrix_transpose α)]; exact h.diag_lower α
    · intro α; rw [← htr _ (diagConstraintMatrix_transpose α)]; exact h.diag_upper α
    · intro β hβ; rw [← htr _ (superposConstraintMatrix_transpose hd β)]; exact h.sup_lower β hβ
    · intro β hβ; rw [← htr _ (superposConstraintMatrix_transpose hd β)]; exact h.sup_upper β hβ
    · intro γ; rw [← htr _ (normConstraintMatrix_transpose γ)]; exact h.norm_upper γ
  · refine ⟨posSemidef_transpose h.posSemidef, ?_, ?_, ?_, ?_, ?_⟩
    · intro α; rw [htr _ (diagConstraintMatrix_transpose α)]; exact h.diag_lower α
    · intro α; rw [htr _ (diagConstraintMatrix_transpose α)]; exact h.diag_upper α
    · intro β hβ; rw [htr _ (superposConstraintMatrix_transpose hd β)]; exact h.sup_lower β hβ
    · intro β hβ; rw [htr _ (superposConstraintMatrix_transpose hd β)]; exact h.sup_upper β hβ
    · intro γ; rw [htr _ (normConstraintMatrix_transpose γ)]; exact h.norm_upper γ

/-- Under the minimal SDP constraints of Eq. (11), the literal source objective matrix
`objMatrixLiteral c = (objMatrix c)ᵀ` yields the exact same optimal value as `objMatrix c`. -/
theorem sdpPrimalOpt_objMatrixLiteral_eq {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (c : Fin d → ℂ) :
    sdpPrimalOpt hd Fdiag Fsup (objMatrixLiteral c) =
      sdpPrimalOpt hd Fdiag Fsup (objMatrix c) := by
  rw [sdpPrimalOpt_eq_sInf, sdpPrimalOpt_eq_sInf]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq]
  have hpair : ∀ F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
      hermInner F (objMatrixLiteral c) = hermInner Fᵀ (objMatrix c) := fun F ↦ by
    rw [objMatrixLiteral_eq_transpose, hermInner_transpose_left]
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨Fᵀ, (isSdpFeasible_transpose_iff hd Fdiag Fsup F).mpr hF, hpair F⟩
  · rintro ⟨F, hF, rfl⟩
    refine ⟨Fᵀ, (isSdpFeasible_transpose_iff hd Fdiag Fsup F).mpr hF, ?_⟩
    rw [hpair, Matrix.transpose_transpose]

/-- Corollary: the literal SDP relaxation Eq. (11) with `objMatrixLiteral c` also lower-bounds
`stateFidelity` for every subspace state. -/
theorem sdpPrimalOpt_objMatrixLiteral_le_stateFidelity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (hd : 0 < d) {Φ Ψ : Fin d → H}
    (hΦ : Orthonormal ℂ Φ) (hΨ : Orthonormal ℂ Ψ)
    {Fdiag Fsup : Fin d → ℝ}
    (hdiag : ∀ α : Fin d, Fdiag α ≤ stateFidelity (Φ α) (Ψ α))
    (hsup : ∀ β : Fin d, β.val ≠ 0 →
      Fsup β ≤ stateFidelity (superposState (Φ ⟨0, hd⟩) (Φ β))
        (superposState (Ψ ⟨0, hd⟩) (Ψ β)))
    (c : Fin d → ℂ) :
    sdpPrimalOpt hd Fdiag Fsup (objMatrixLiteral c) ≤
      stateFidelity (∑ i : Fin d, c i • Φ i) (∑ j : Fin d, c j • Ψ j) := by
  rw [sdpPrimalOpt_objMatrixLiteral_eq]
  exact sdpPrimalOpt_le_stateFidelity hd hΦ hΨ hdiag hsup c

/-- Counterexample witnessing that for a fixed complex non-symmetric overlap vector `f`,
the literal entry formula `[C]_{ij, kq} = c_i* c_j c_k c_q*` (`main.tex:160`, `objMatrixLiteral`)
gives `Tr[(f f†) C^{lit}] = 0` while the true fidelity `|⟨Φ | Ψ⟩|² = 1`. -/
theorem objMatrixLiteral_qcqp_counterexample :
    ∃ (Φ Ψ : Fin 2 → EuclideanSpace ℂ (Fin 2)) (c : Fin 2 → ℂ),
      Orthonormal ℂ Φ ∧ Orthonormal ℂ Ψ ∧ (∑ i : Fin 2, ‖c i‖ ^ 2 = 1) ∧
      stateFidelity (∑ i : Fin 2, c i • Φ i) (∑ j : Fin 2, c j • Ψ j) = 1 ∧
      hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)))
        (objMatrixLiteral c) = 0 := by
  let e0 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  let Φ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![e0, e1]
  let Ψ : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![Complex.I • e1, e0]
  let r : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  let ω : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (1 + Complex.I)
  let c : Fin 2 → ℂ := ![r, r * ω]
  have hsqrt2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hr_norm : ‖r‖ = (Real.sqrt 2)⁻¹ := by
    simp only [r, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt2_pos.le]
  have hω_norm : ‖ω‖ = 1 := by
    have h1I : ‖(1 : ℂ) + Complex.I‖ = Real.sqrt 2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [show ω = r * (1 + Complex.I) from rfl, norm_mul, hr_norm, h1I,
      inv_mul_cancel₀ hsqrt2_pos.ne']
  have hΦ : Orthonormal ℂ Φ := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Φ, e0, e1, EuclideanSpace.inner_single_left]
  have hΨ : Orthonormal ℂ Ψ := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Ψ, e0, e1, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
        Complex.conj_I, norm_smul]
  have hc_norm : ∑ i : Fin 2, ‖c i‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul, hr_norm, hω_norm, mul_one,
      inv_pow, hsqrt2]
    norm_num
  have hfid : stateFidelity (∑ i : Fin 2, c i • Φ i) (∑ j : Fin 2, c j • Ψ j) = 1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    have hinner :
        inner ℂ (c 0 • Φ 0 + c 1 • Φ 1) (c 0 • Ψ 0 + c 1 • Ψ 1) = ω := by
      have h00 : inner ℂ (Φ 0) (Ψ 0) = 0 := by
        simp [Φ, Ψ, e0, e1, inner_smul_right, EuclideanSpace.inner_single_left]
      have h01 : inner ℂ (Φ 0) (Ψ 1) = 1 := by
        simp [Φ, Ψ, e0]
      have h10 : inner ℂ (Φ 1) (Ψ 0) = Complex.I := by
        simp [Φ, Ψ, e1, inner_smul_right]
      have h11 : inner ℂ (Φ 1) (Ψ 1) = 0 := by
        simp [Φ, Ψ, e0, e1, EuclideanSpace.inner_single_left]
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, h00, h01, h10, h11]
      have hr_conj : starRingEnd ℂ r = r := by simp [r]
      have hω_sq : starRingEnd ℂ ω * Complex.I = ω := by
        simp only [ω, map_mul, map_inv₀, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
        ring_nf
        simp [Complex.I_sq]
        ring
      have hr2 : r * r = (1 / 2 : ℂ) := by
        have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast hsqrt2_pos.ne'
        have hsqC : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt2
        simp only [r]
        field_simp [hne2]
        rw [hsqC]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, hr_conj, mul_zero,
        add_zero, zero_add, mul_one]
      calc r * (r * ω) + r * starRingEnd ℂ ω * (r * Complex.I)
          = (r * r) * (ω + starRingEnd ℂ ω * Complex.I) := by ring
        _ = (1 / 2 : ℂ) * (ω + ω) := by rw [hr2, hω_sq]
        _ = ω := by ring
    rw [stateFidelity_eq_norm_inner_sq, hinner, hω_norm, one_pow]
  have hlit :
      hermInner (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)))
        (objMatrixLiteral c) = 0 := by
    have htr :
        (Matrix.vecMulVec (overlapVec Φ Ψ) (star (overlapVec Φ Ψ)) * objMatrixLiteral c).trace =
          (∑ p : Fin 2 × Fin 2, objCoeffVec c p * overlapVec Φ Ψ p) *
            star (∑ p : Fin 2 × Fin 2, objCoeffVec c p * overlapVec Φ Ψ p) := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
        objMatrixLiteral_apply, objCoeffVec_apply, Pi.star_apply, star_sum, star_mul', star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hsum0 : ∑ p : Fin 2 × Fin 2, objCoeffVec c p * overlapVec Φ Ψ p = 0 := by
      have h00 : overlapVec Φ Ψ (0, 0) = 0 := by
        simp [overlapVec_apply, Φ, Ψ, e0, e1, inner_smul_right, EuclideanSpace.inner_single_left]
      have h01 : overlapVec Φ Ψ (0, 1) = 1 := by
        simp [overlapVec_apply, Φ, Ψ, e0]
      have h10 : overlapVec Φ Ψ (1, 0) = Complex.I := by
        simp [overlapVec_apply, Φ, Ψ, e1, inner_smul_right]
      have h11 : overlapVec Φ Ψ (1, 1) = 0 := by
        simp [overlapVec_apply, Φ, Ψ, e0, e1, EuclideanSpace.inner_single_left]
      have hr_star : star r = r := by simp [r]
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      rw [h00, h01, h10, h11]
      simp only [objCoeffVec_apply, c, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul',
        hr_star, mul_zero, add_zero, zero_add, mul_one, Complex.star_def]
      have hω_cancel : starRingEnd ℂ ω + ω * Complex.I = 0 := by
        simp only [ω, map_mul, map_inv₀, Complex.conj_ofReal, map_add, map_one, Complex.conj_I]
        ring_nf
        simp [Complex.I_sq]
      calc r * (r * starRingEnd ℂ ω) + r * ω * r * Complex.I
          = (r * r) * (starRingEnd ℂ ω + ω * Complex.I) := by ring
        _ = 0 := by rw [hω_cancel, mul_zero]
    rw [hermInner_eq_trace_re, htr, hsum0, zero_mul, Complex.zero_re]
  exact ⟨Φ, Ψ, c, hΦ, hΨ, hc_norm, hfid, hlit⟩

/-! ### Exactness under perfect training (`F_α = F_β⁺ = 1`, Section 3 lines 206–207) -/

/-- If two unit vectors have fidelity `1`, they agree up to a single complex phase factor. -/
private theorem exists_phase_of_stateFidelity_eq_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {x y : H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hfid : stateFidelity x y = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ y = u • x := by
  let u : ℂ := inner ℂ x y
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by simpa only [stateFidelity_eq_norm_inner_sq] using hfid
    nlinarith [norm_nonneg u]
  refine ⟨u, hu, ?_⟩
  have hdiff : ‖y - u • x‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ, hy, norm_smul, hu, hx, mul_one, one_pow, inner_smul_right]
    have hre : RCLike.re (u * inner ℂ y x) = 1 := by
      have hconj : inner ℂ y x = starRingEnd ℂ u := by simp [u]
      rw [hconj, RCLike.re_to_complex, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, hu, one_pow]
    linarith
  have h0 : ‖y - u • x‖ = 0 := sq_eq_zero_iff.mp hdiff
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **Perfect training exactness (Section 3, lines 206–207)**: When `|⟨Φ_α | Ψ_α⟩|² = 1` for all
`α` and `|⟨Φ_β⁺ | Ψ_β⁺⟩|² = 1` for all `β ≥ 1`, all basis states acquire the same global phase
`u` (`Ψ_i = u • Φ_i`) and every normalized state in the subspace achieves fidelity `1`. -/
theorem fidelity_eq_one_of_perfect_training {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {d : ℕ} (hd : 0 < d) {Φ Ψ : Fin d → H}
    (hΦ : Orthonormal ℂ Φ) (hΨ : Orthonormal ℂ Ψ)
    (hdiag : ∀ α : Fin d, stateFidelity (Φ α) (Ψ α) = 1)
    (hsup : ∀ β : Fin d, β.val ≠ 0 →
      stateFidelity (superposState (Φ ⟨0, hd⟩) (Φ β))
        (superposState (Ψ ⟨0, hd⟩) (Ψ β)) = 1) :
    (∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i : Fin d, Ψ i = u • Φ i) ∧
    ∀ c : Fin d → ℂ, (∑ i : Fin d, ‖c i‖ ^ 2 = 1) →
      stateFidelity (∑ i : Fin d, c i • Φ i) (∑ j : Fin d, c j • Ψ j) = 1 := by
  have hphase : ∀ i : Fin d, ∃ u : ℂ, ‖u‖ = 1 ∧ Ψ i = u • Φ i := fun i ↦
    exists_phase_of_stateFidelity_eq_one (hΦ.1 i) (hΨ.1 i) (hdiag i)
  choose u hu_norm hu_eq using hphase
  have hu_same : ∀ i : Fin d, u i = u ⟨0, hd⟩ := by
    intro i
    by_cases hi : i.val = 0
    · have : i = ⟨0, hd⟩ := Fin.ext hi
      rw [this]
    · have hne : (⟨0, hd⟩ : Fin d) ≠ i := by
        intro h; exact hi (by simpa [Fin.ext_iff] using h.symm)
      have hsf := hsup i hi
      have hinner :
          inner ℂ (superposState (Φ ⟨0, hd⟩) (Φ i)) (superposState (Ψ ⟨0, hd⟩) (Ψ i)) =
            (u ⟨0, hd⟩ + u i) / 2 := by
        have h00 : inner ℂ (Φ ⟨0, hd⟩) (Φ ⟨0, hd⟩) = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hΦ.1 ⟨0, hd⟩]; simp
        have hii : inner ℂ (Φ i) (Φ i) = (1 : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K, hΦ.1 i]; simp
        rw [superposState_eq_smul_add, superposState_eq_smul_add, hu_eq ⟨0, hd⟩, hu_eq i,
          inner_smul_left, inner_smul_right, inner_add_left, inner_add_right, inner_add_right,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
          hΦ.2 hne, hΦ.2 hne.symm, h00, hii]
        have hsqrt2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
          have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
            exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
          field_simp [hne2]
          norm_cast
          linarith
        have hr_conj : starRingEnd ℂ ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
          simp
        simp only [hr_conj, mul_zero, mul_one, add_zero, zero_add]
        calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (u ⟨0, hd⟩ + u i))
            = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) * (u ⟨0, hd⟩ + u i) := by
                ring
          _ = (1 / 2 : ℂ) * (u ⟨0, hd⟩ + u i) := by rw [hsq]
          _ = (u ⟨0, hd⟩ + u i) / 2 := by ring
      rw [stateFidelity_eq_norm_inner_sq, hinner, norm_div, Complex.norm_ofNat] at hsf
      have hsum_sq : ‖u ⟨0, hd⟩ + u i‖ ^ 2 = 4 := by
        rw [div_pow] at hsf
        linarith
      have hpar : ‖u ⟨0, hd⟩ + u i‖ ^ 2 + ‖u ⟨0, hd⟩ - u i‖ ^ 2 =
          2 * ‖u ⟨0, hd⟩‖ ^ 2 + 2 * ‖u i‖ ^ 2 := by
        have hp := parallelogram_law_with_norm ℂ (u ⟨0, hd⟩) (u i)
        linarith
      rw [hsum_sq, hu_norm ⟨0, hd⟩, hu_norm i] at hpar
      have hdiff0 : ‖u ⟨0, hd⟩ - u i‖ ^ 2 = 0 := by linarith
      have : u ⟨0, hd⟩ - u i = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0)
      exact (sub_eq_zero.mp this).symm
  refine ⟨⟨u ⟨0, hd⟩, hu_norm ⟨0, hd⟩, fun i ↦ by rw [hu_eq i, hu_same i]⟩, ?_⟩
  intro c hc
  have hΨsum : ∑ j : Fin d, c j • Ψ j = u ⟨0, hd⟩ • ∑ j : Fin d, c j • Φ j := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hu_eq j, hu_same j, smul_comm]
  have hinnerΦ : inner ℂ (∑ i : Fin d, c i • Φ i) (∑ i : Fin d, c i • Φ i) = (1 : ℂ) := by
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp hΦ, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hsum : ∑ i : Fin d, starRingEnd ℂ (c i) * c i = ((∑ i : Fin d, ‖c i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Complex.conj_mul']
    rw [hsum, hc, Complex.ofReal_one]
  rw [stateFidelity_eq_norm_inner_sq, hΨsum, inner_smul_right, hinnerΦ, mul_one,
    hu_norm ⟨0, hd⟩, one_pow]

/-- Quadratic form of a matrix on a two-point vector `a • e_p + b • e_q`. -/
private theorem quadForm_two_single {n : Type*} [Fintype n] [DecidableEq n]
    (F : Matrix n n ℂ) (p q : n) (a b : ℂ) :
    let v : n → ℂ := Pi.single p a + Pi.single q b
    star v ⬝ᵥ (F *ᵥ v) =
      star a * a * F p p + star a * b * F p q + star b * a * F q p + star b * b * F q q := by
  intro v
  have hmv : ∀ r : n, (F *ᵥ v) r = F r p * a + F r q * b := by
    intro r
    simp only [Matrix.mulVec, dotProduct, v, Pi.add_apply, mul_add, Finset.sum_add_distrib,
      Pi.single_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [dotProduct, hmv, v, Pi.add_apply, Pi.star_apply, star_add, add_mul,
    Finset.sum_add_distrib, Pi.single_apply, apply_ite star, star_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- Exactness of the SDP relaxation Eq. (11) at perfect training `F_α = F_β⁺ = 1`: the only
feasible matrix is `F_{(i,j),(k,q)} = δ_{ij} δ_{kq}`, and the objective equals `1` for every
normalized state vector `c`. -/
theorem sdp_exact_at_perfect_training {d : ℕ} (hd : 0 < d)
    {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hF : IsSdpFeasible hd (fun _ ↦ 1) (fun _ ↦ 1) F) :
    (∀ p q : Fin d × Fin d, F p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0) ∧
    ∀ c : Fin d → ℂ, (∑ i : Fin d, ‖c i‖ ^ 2 = 1) → hermInner F (objMatrix c) = 1 := by
  have hdiag_im : ∀ p : Fin d × Fin d, (F p p).im = 0 := fun p ↦ by
    have hH := congrFun (congrFun hF.posSemidef.isHermitian.eq p) p
    have : -(F p p).im = (F p p).im := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrArg Complex.im hH
    linarith
  have hdiag_nonneg : ∀ p : Fin d × Fin d, 0 ≤ (F p p).re := fun p ↦ by
    have h0 := hF.posSemidef.diag_nonneg (i := p)
    exact (Complex.le_def.mp h0).1
  have hdiag_one : ∀ α : Fin d, F (α, α) (α, α) = 1 := by
    intro α
    have hlo := hF.diag_lower α
    have hhi := hF.diag_upper α
    rw [hermInner_diagConstraintMatrix] at hlo hhi
    apply Complex.ext
    · simp only [Complex.one_re]; linarith
    · simp only [Complex.one_im, hdiag_im]
  have hoff_diag_zero : ∀ i γ : Fin d, i ≠ γ → F (i, γ) (i, γ) = 0 := by
    intro i γ hne
    have hnorm := hF.norm_upper γ
    rw [hermInner_normConstraintMatrix] at hnorm
    have hsplit :
        (∑ k : Fin d, (F (k, γ) (k, γ)).re) =
          (F (γ, γ) (γ, γ)).re + ∑ k ∈ Finset.univ.erase γ, (F (k, γ) (k, γ)).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ γ)]
    rw [hsplit, hdiag_one γ, Complex.one_re] at hnorm
    have hsum0 : ∑ k ∈ Finset.univ.erase γ, (F (k, γ) (k, γ)).re = 0 := by
      have hge : 0 ≤ ∑ k ∈ Finset.univ.erase γ, (F (k, γ) (k, γ)).re :=
        Finset.sum_nonneg fun k _ ↦ hdiag_nonneg (k, γ)
      linarith
    have hre0 : (F (i, γ) (i, γ)).re = 0 := by
      have hmem : i ∈ Finset.univ.erase γ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hdiag_nonneg (k, γ)).mp hsum0 i hmem
    apply Complex.ext
    · simp only [Complex.zero_re, hre0]
    · simp only [Complex.zero_im, hdiag_im]
  -- Zero diagonal entry of a PSD matrix kills the entire row and column.
  have hcol_zero : ∀ p : Fin d × Fin d, p.1 ≠ p.2 → ∀ q, F q p = 0 := by
    intro p hp q
    have hq0 : star (Pi.single p (1 : ℂ)) ⬝ᵥ (F *ᵥ Pi.single p (1 : ℂ)) = 0 := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply, hoff_diag_zero p.1 p.2 hp]
    have hmv0 : F *ᵥ Pi.single p (1 : ℂ) = 0 :=
      (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hF.posSemidef).mp hq0
    have := congrFun hmv0 q
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this
  have hrow_zero : ∀ p : Fin d × Fin d, p.1 ≠ p.2 → ∀ q, F p q = 0 := by
    intro p hp q
    have hH := congrFun (congrFun hF.posSemidef.isHermitian.eq p) q
    rw [Matrix.conjTranspose_apply] at hH
    rw [← hH, hcol_zero p hp q, star_zero]
  -- Off-diagonal diagonal-pair entries `F (0,0) (β,β) = 1`.
  have h0β : ∀ β : Fin d, F (⟨0, hd⟩, ⟨0, hd⟩) (β, β) = 1 := by
    intro β
    by_cases hβ : β.val = 0
    · have : β = ⟨0, hd⟩ := Fin.ext hβ
      rw [this, hdiag_one]
    · have hne : (⟨0, hd⟩ : Fin d) ≠ β := by
        intro h; exact hβ (by simpa [Fin.ext_iff] using h.symm)
      have hlo := hF.sup_lower β hβ
      have hhi := hF.sup_upper β hβ
      rw [hermInner_eq_trace_re, trace_mul_superposConstraintMatrix hd F β] at hlo hhi
      have hS :
          (∑ p ∈ ({(⟨0, hd⟩, ⟨0, hd⟩), (⟨0, hd⟩, β), (β, ⟨0, hd⟩), (β, β)} :
              Finset (Fin d × Fin d)),
            ∑ q ∈ ({(⟨0, hd⟩, ⟨0, hd⟩), (⟨0, hd⟩, β), (β, ⟨0, hd⟩), (β, β)} :
              Finset (Fin d × Fin d)), F p q) =
            2 + F (⟨0, hd⟩, ⟨0, hd⟩) (β, β) + F (β, β) (⟨0, hd⟩, ⟨0, hd⟩) := by
        let p0 : Fin d := ⟨0, hd⟩
        have hne' : p0 ≠ β := hne
        have h1 : (p0, p0) ≠ (p0, β) := fun h ↦ hne' (congrArg Prod.snd h)
        have h2 : (p0, p0) ≠ (β, p0) := fun h ↦ hne' (congrArg Prod.fst h)
        have h3 : (p0, p0) ≠ (β, β) := fun h ↦ hne' (congrArg Prod.fst h)
        have h4 : (p0, β) ≠ (β, p0) := fun h ↦ hne' (congrArg Prod.fst h)
        have h5 : (p0, β) ≠ (β, β) := fun h ↦ hne' (congrArg Prod.fst h)
        have h6 : (β, p0) ≠ (β, β) := fun h ↦ hne' (congrArg Prod.snd h)
        change (∑ p ∈ ({(p0, p0), (p0, β), (β, p0), (β, β)} : Finset (Fin d × Fin d)),
            ∑ q ∈ ({(p0, p0), (p0, β), (β, p0), (β, β)} : Finset (Fin d × Fin d)), F p q) =
            2 + F (p0, p0) (β, β) + F (β, β) (p0, p0)
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          h1, h2, h3, h4, h5, h6, or_self, not_false_eq_true, hdiag_one,
          hrow_zero (p0, β) hne', hrow_zero (β, p0) hne'.symm,
          hcol_zero (p0, β) hne', hcol_zero (β, p0) hne'.symm, add_zero, zero_add]
        ring
      rw [hS] at hlo hhi
      have hHβ : F (β, β) (⟨0, hd⟩, ⟨0, hd⟩) = star (F (⟨0, hd⟩, ⟨0, hd⟩) (β, β)) := by
        have := congrFun (congrFun hF.posSemidef.isHermitian.eq (β, β)) (⟨0, hd⟩, ⟨0, hd⟩)
        simpa [Matrix.conjTranspose_apply] using this.symm
      have hre1 : (F (⟨0, hd⟩, ⟨0, hd⟩) (β, β)).re = 1 := by
        rw [hHβ] at hlo hhi
        simp only [Complex.mul_re, Complex.add_re, Complex.star_def, Complex.conj_re,
          Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
          Complex.one_im, Complex.re_ofNat] at hlo hhi
        linarith
      -- Evaluate `v† F v ≥ 0` on `v = e_{00} - star z • e_{ββ}` to deduce `z.im = 0`.
      have him0 : (F (⟨0, hd⟩, ⟨0, hd⟩) (β, β)).im = 0 := by
        let z := F (⟨0, hd⟩, ⟨0, hd⟩) (β, β)
        let v : Fin d × Fin d → ℂ :=
          Pi.single (⟨0, hd⟩, ⟨0, hd⟩) (1 : ℂ) + Pi.single (β, β) (-star z)
        have hv : (0 : ℂ) ≤ star v ⬝ᵥ (F *ᵥ v) := hF.posSemidef.dotProduct_mulVec_nonneg v
        have heval := quadForm_two_single F (⟨0, hd⟩, ⟨0, hd⟩) (β, β) 1 (-star z)
        have hre_nonneg : 0 ≤ (star v ⬝ᵥ (F *ᵥ v)).re := (Complex.le_def.mp hv).1
        rw [heval, hdiag_one, hdiag_one, hHβ] at hre_nonneg
        have hnorm_eq :
            (star (1 : ℂ) * 1 * 1 + star 1 * (-star z) * z +
              star (-star z) * 1 * star z + star (-star z) * (-star z) * 1).re =
            1 - (z.re ^ 2 + z.im ^ 2) := by
          simp only [star_one, star_neg, one_mul, mul_one, mul_neg, neg_mul, neg_neg,
            Complex.add_re, Complex.neg_re, Complex.one_re, Complex.mul_re, Complex.star_def,
            Complex.conj_re, Complex.conj_im]
          ring
        rw [hnorm_eq, hre1] at hre_nonneg
        nlinarith
      apply Complex.ext
      · simp only [Complex.one_re, hre1]
      · simp only [Complex.one_im, him0]
  have hdiag_all : ∀ α β : Fin d, F (α, α) (β, β) = 1 := by
    intro α β
    let w : Fin d × Fin d → ℂ :=
      Pi.single (⟨0, hd⟩, ⟨0, hd⟩) (1 : ℂ) + Pi.single (β, β) (-1 : ℂ)
    have hw0 : star w ⬝ᵥ (F *ᵥ w) = 0 := by
      have hHβ : F (β, β) (⟨0, hd⟩, ⟨0, hd⟩) = 1 := by
        have := congrFun (congrFun hF.posSemidef.isHermitian.eq (β, β)) (⟨0, hd⟩, ⟨0, hd⟩)
        simpa [Matrix.conjTranspose_apply, h0β β] using this.symm
      by_cases hβ : (⟨0, hd⟩ : Fin d) = β
      · subst hβ
        have hwz : w = 0 := by
          ext p
          simp only [w, Pi.add_apply, Pi.single_apply, Pi.zero_apply]
          split_ifs <;> ring
        simp [hwz]
      · have heval := quadForm_two_single F (⟨0, hd⟩, ⟨0, hd⟩) (β, β) 1 (-1)
        rw [heval, hdiag_one, hdiag_one, h0β β, hHβ]
        simp
    have hmv0 : F *ᵥ w = 0 := (Matrix.PosSemidef.dotProduct_mulVec_zero_iff hF.posSemidef).mp hw0
    have hα0 : F (α, α) (⟨0, hd⟩, ⟨0, hd⟩) = 1 := by
      have := congrFun (congrFun hF.posSemidef.isHermitian.eq (α, α)) (⟨0, hd⟩, ⟨0, hd⟩)
      simpa [Matrix.conjTranspose_apply, h0β α] using this.symm
    have heq := congrFun hmv0 (α, α)
    simp only [w, Matrix.mulVec, dotProduct, Pi.add_apply, Pi.single_apply, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_one, mul_neg, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, Pi.zero_apply] at heq
    rw [hα0] at heq
    linear_combination -heq
  have hF_eq : ∀ p q : Fin d × Fin d, F p q = if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0 := by
    intro ⟨a, b⟩ ⟨k, q⟩
    by_cases hab : a = b
    · subst hab
      by_cases hkq : k = q
      · subst hkq; simp [hdiag_all]
      · simp [hkq, hcol_zero (k, q) hkq]
    · simp [hab, hrow_zero (a, b) hab]
  refine ⟨hF_eq, fun c hc ↦ ?_⟩
  have htr : (F * objMatrix c).trace = 1 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, hF_eq, objMatrix_apply]
    have hsum :
        ∑ p : Fin d × Fin d,
          ∑ q : Fin d × Fin d,
            (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0) *
              (c q.1 * star (c q.2) * star (c p.1) * c p.2) =
          (∑ α : Fin d, c α * star (c α)) * (∑ β : Fin d, c β * star (c β)) := by
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.sum_eq_single a]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.sum_eq_single k]
        · simp only [and_self, ite_true, one_mul]; ring
        · intro q _ hq; simp [hq.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro b _ hb
        apply Finset.sum_eq_zero; intro k _
        apply Finset.sum_eq_zero; intro q _
        simp [hb.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have h1 : ∑ α : Fin d, c α * star (c α) = 1 := by
      have : ∑ α : Fin d, c α * star (c α) = ((∑ α : Fin d, ‖c α‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rw [this, hc, Complex.ofReal_one]
    rw [h1, mul_one]
  rw [hermInner_eq_trace_re, htr, Complex.one_re]

end Papers.arxiv_2509_06360
