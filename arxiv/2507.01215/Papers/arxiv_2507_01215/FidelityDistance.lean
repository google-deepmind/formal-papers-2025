module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert L. Kosut, Daniel A. Lidar, Herschel
   Rabitz, "A Fundamental Bound for Robust Quantum Gate Control", arXiv:2507.01215 (v2),
   https://arxiv.org/abs/2507.01215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_01215.Defs

import TauCeti.Analysis.Matrix.Normal

/-!
# Interaction-Picture Dynamics and Fidelity-Distance Bounds

Interaction-picture Schrödinger differential equation, nominal gate fidelity global-phase
characterization, pure-state worst-case and Haar-averaged gate fidelity lower bounds, eigenphase
cosine formulas, and convex density-matrix optimization for worst-case gate fidelity, proved under
standard Lean axioms.

## Source correspondence

Corresponds to Sections 3.4–3.5 (`\label{eq:Rint}`–`\label{eq:ineq2}`) and Appendix A
(`\label{sec:Fpsimin}`: `\label{lem:1}`–`\label{eq:cvx rho}`) of `arXiv:2507.01215v2`.

## Formalization notes

In `\label{eq:Fid nomactR}`, when `U_S(T) = φ W_S` (`|φ| = 1`), `Ũ(T) = φ* (W_S ⊗ U_B(T))ᴴ U(T)`
(`interactionUnitary_eq_star_phase`; counterexample `exists_counterexample_fid_nomactR_unrepaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_01215

open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator
open TauCeti.Probability

/-- Real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraRealFD {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal

/-! ### 1. Interaction-picture Schrödinger differential equation -/

section InteractionODE

private theorem isBoundedBilinearMap_kronecker (m n : Type*) [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] :
    IsBoundedBilinearMap ℝ (fun p : Matrix m m ℂ × Matrix n n ℂ ↦ p.1 ⊗ₖ p.2) where
  add_left A₁ A₂ B := add_kronecker A₁ A₂ B
  smul_left r A B := by simpa [Complex.real_smul] using smul_kronecker (r : ℂ) A B
  add_right A B₁ B₂ := kronecker_add A B₁ B₂
  smul_right r A B := by simpa [Complex.real_smul] using kronecker_smul (r : ℂ) A B
  bound := ⟨1, zero_lt_one, fun A B ↦ by simpa using l2_opNorm_kronecker_le A B⟩

private theorem hasDerivWithinAt_kronecker {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m m ℂ} {B : ℝ → Matrix n n ℂ} {A' : Matrix m m ℂ} {B' : Matrix n n ℂ}
    {s : Set ℝ} {t : ℝ} (hA : HasDerivWithinAt A A' s t) (hB : HasDerivWithinAt B B' s t) :
    HasDerivWithinAt (fun τ ↦ A τ ⊗ₖ B τ) (A' ⊗ₖ B t + A t ⊗ₖ B') s t := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n; classical
  simpa [IsBoundedBilinearMap.deriv, Function.comp_def, add_comm] using
    (((isBoundedBilinearMap_kronecker m n).hasFDerivAt (A t, B t)).comp_hasFDerivWithinAt t
      (hA.hasFDerivWithinAt.prodMk hB.hasFDerivWithinAt)).hasDerivWithinAt

private theorem conj_conjTranspose_eq {m : Type*} [Fintype m] {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (V : Matrix m m ℂ) : (Vᴴ * H * V)ᴴ = Vᴴ * H * V := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]

/-- The interaction-picture uncertainty Hamiltonian `H̃(t)` is Hermitian whenever `H_S^coh(t)`,
`S_α`, and `B_α` are Hermitian. -/
theorem isHermitian_interactionUncertaintyHam {nS nB α : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nB] [Fintype α] (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (U_B : ℝ → Matrix nB nB ℂ) {S : α → Matrix nS nS ℂ} {B : α → Matrix nB nB ℂ} {t : ℝ}
    (hH : (H_Scoh t).IsHermitian) (hS : ∀ a, (S a).IsHermitian) (hB : ∀ a, (B a).IsHermitian) :
    (interactionUncertaintyHam U_S H_Scoh U_B S B t).IsHermitian := by
  rw [interactionUncertaintyHam_apply, interactionCoherentHam_apply, interactionCouplingHam_apply]
  refine IsHermitian.add
    (by rw [IsHermitian, conjTranspose_kronecker, conj_conjTranspose_eq hH _, conjTranspose_one]) ?_
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [conjTranspose_kronecker, interactionSysOp_apply, interactionBathOp_apply,
      conj_conjTranspose_eq (hS a) _, conj_conjTranspose_eq (hB a) _]

/-- The open bipartite Hamiltonian is Hermitian when its constituent operators are Hermitian. -/
theorem isHermitian_bipartiteHamiltonian {nS nB α : Type*} [Fintype α] [DecidableEq nS]
    [DecidableEq nB] {H_S H_Scoh : ℝ → Matrix nS nS ℂ} {H_B : Matrix nB nB ℂ}
    {S : α → Matrix nS nS ℂ} {B : α → Matrix nB nB ℂ} {t : ℝ}
    (hHS : (H_S t).IsHermitian) (hHcoh : (H_Scoh t).IsHermitian) (hHB : H_B.IsHermitian)
    (hS : ∀ a, (S a).IsHermitian) (hB : ∀ a, (B a).IsHermitian) :
    (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B) t).IsHermitian := by
  rw [bipartiteHamiltonian_apply, couplingHamiltonian_def]
  refine IsHermitian.add (IsHermitian.add
    (by rw [IsHermitian, conjTranspose_kronecker, (hHS.add hHcoh).eq, conjTranspose_one])
    (by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hHB.eq])) ?_
  rw [IsHermitian, conjTranspose_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [conjTranspose_kronecker, (hS a).eq, (hB a).eq]

/-- Pointwise unitarity of `interactionUnitary U_S U_B U t` when `U_S t`, `U_B t`, `U t` are
unitary. -/
theorem interactionUnitary_mem_unitaryGroup {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] {U_S : ℝ → Matrix nS nS ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    {U : ℝ → Matrix (nS × nB) (nS × nB) ℂ} {t : ℝ} (hUS : U_S t ∈ Matrix.unitaryGroup nS ℂ)
    (hUB : U_B t ∈ Matrix.unitaryGroup nB ℂ) (hU : U t ∈ Matrix.unitaryGroup (nS × nB) ℂ) :
    interactionUnitary U_S U_B U t ∈ Matrix.unitaryGroup (nS × nB) ℂ := by
  rw [interactionUnitary_apply]
  exact Submonoid.mul_mem _ (by
    simpa [star_eq_conjTranspose] using Unitary.star_mem (kronecker_mem_unitaryGroup hUS hUB)) hU

/-- The interaction-picture propagator `Ũ(t) = (U_S(t) ⊗ U_B(t))ᴴ U(t)` solves the Schrödinger
differential equation `Ũ'(t) = -i H̃(t) Ũ(t)` with `Ũ(0) = 1` on `[0, T]`. -/
theorem isSchrodingerPropagator_interactionUnitary {nS nB α : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Fintype α] {H_S H_Scoh U_S : ℝ → Matrix nS nS ℂ}
    {H_B : Matrix nB nB ℂ} {U_B : ℝ → Matrix nB nB ℂ} {S : α → Matrix nS nS ℂ}
    {B : α → Matrix nB nB ℂ} {U : ℝ → Matrix (nS × nB) (nS × nB) ℂ} {T : ℝ}
    (hUS : IsSchrodingerPropagator H_S U_S T) (hHS : ∀ t ∈ Icc 0 T, (H_S t).IsHermitian)
    (hUB : IsSchrodingerPropagator (fun _ ↦ H_B) U_B T) (hHB : H_B.IsHermitian)
    (hU : IsSchrodingerPropagator
      (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B)) U T) :
    IsSchrodingerPropagator (interactionUncertaintyHam U_S H_Scoh U_B S B)
      (interactionUnitary U_S U_B U) T := by
  have hUS_u := hUS.mem_unitaryGroup hHS; have hUB_u := hUB.mem_unitaryGroup (fun _ _ ↦ hHB)
  rw [isSchrodingerPropagator_iff] at hUS hUB hU ⊢
  rcases hUS with ⟨hUS_c, hUS0, hUS_d⟩; rcases hUB with ⟨hUB_c, hUB0, hUB_d⟩
  rcases hU with ⟨hU_c, hU0, hU_d⟩
  let V : ℝ → Matrix (nS × nB) (nS × nB) ℂ := fun t ↦ U_S t ⊗ₖ U_B t
  have hVc : ContinuousOn (fun t ↦ (V t)ᴴ) (Icc 0 T) := by
    simpa [Function.comp_def] using (conjTransposeCLM (nS × nB)).continuous.comp_continuousOn
      ((isBoundedBilinearMap_kronecker nS nB).continuous.comp_continuousOn (hUS_c.prodMk hUB_c))
  rw [show interactionUnitary U_S U_B U = fun t ↦ (V t)ᴴ * U t from
    funext fun t ↦ interactionUnitary_apply U_S U_B U t]
  refine ⟨hVc.mul hU_c, by simp [V, hUS0, hUB0, hU0], fun t ht ↦ ?_⟩
  let H0 := H_S t ⊗ₖ (1 : Matrix nB nB ℂ) + (1 : Matrix nS nS ℂ) ⊗ₖ H_B
  let Hrem := H_Scoh t ⊗ₖ (1 : Matrix nB nB ℂ) + couplingHamiltonian S B
  have hH0 : H0.IsHermitian := IsHermitian.add
    (by rw [IsHermitian, conjTranspose_kronecker, (hHS t ht).eq, conjTranspose_one])
    (by rw [IsHermitian, conjTranspose_kronecker, conjTranspose_one, hHB.eq])
  have hdV : HasDerivWithinAt V (-Complex.I • (H0 * V t)) (Icc 0 T) t := by
    have hraw := hasDerivWithinAt_kronecker (hUS_d t ht) (hUB_d t ht)
    have h1 : (H_S t * U_S t) ⊗ₖ U_B t = (H_S t ⊗ₖ (1 : Matrix nB nB ℂ)) * V t := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    have h2 : U_S t ⊗ₖ (H_B * U_B t) = ((1 : Matrix nS nS ℂ) ⊗ₖ H_B) * V t := by
      rw [← mul_kronecker_mul, Matrix.one_mul]
    rwa [smul_kronecker, kronecker_smul, h1, h2, ← smul_add, ← add_mul] at hraw
  have hdProd := ((show HasDerivWithinAt (fun τ ↦ (V τ)ᴴ) ((-Complex.I • (H0 * V t))ᴴ) (Icc 0 T) t
    from by simpa [Function.comp_def] using
      (conjTransposeCLM (nS × nB)).hasFDerivAt.comp_hasDerivWithinAt t hdV)).mul (hU_d t ht)
  have hUS_r : U_S t * (U_S t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hUS_u t ht)
  have hUB_l : (U_B t)ᴴ * U_B t = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp (hUB_u t ht)
  have hVV : V t * (V t)ᴴ = 1 := by
    have hUB_r : U_B t * (U_B t)ᴴ = 1 := by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (hUB_u t ht)
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hUS_r, hUB_r, one_kronecker_one]
  have hbip : bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B) t = H0 + Hrem := by
    simp only [bipartiteHamiltonian_apply, H0, Hrem, add_kronecker]; abel
  have hconj : (V t)ᴴ * Hrem * V t = interactionUncertaintyHam U_S H_Scoh U_B S B t := by
    simp only [Hrem, Matrix.mul_add, Matrix.add_mul, interactionUncertaintyHam_apply]
    exact congr_arg₂ (· + ·)
      (by simp only [V, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_one, hUB_l,
        interactionCoherentHam_apply])
      (by simp only [V, couplingHamiltonian_def, Matrix.mul_sum, Matrix.sum_mul,
        interactionCouplingHam_apply, conjTranspose_kronecker, ← mul_kronecker_mul,
        interactionSysOp_apply, interactionBathOp_apply])
  have hl1 : ((-Complex.I • (H0 * V t))ᴴ) * U t = Complex.I • ((V t)ᴴ * (H0 * U t)) := by
    rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      conjTranspose_mul, hH0.eq, Matrix.smul_mul, Matrix.mul_assoc]
  have hl2 : (V t)ᴴ * (-Complex.I • ((H0 + Hrem) * U t)) =
      -(Complex.I • ((V t)ᴴ * (H0 * U t))) + -Complex.I • ((V t)ᴴ * (Hrem * U t)) := by
    rw [Matrix.add_mul, Matrix.mul_smul, Matrix.mul_add, smul_add, neg_smul, neg_smul]
  have hins : (V t)ᴴ * (Hrem * U t) = ((V t)ᴴ * Hrem * V t) * ((V t)ᴴ * U t) := by
    calc (V t)ᴴ * (Hrem * U t) = (V t)ᴴ * Hrem * (V t * (V t)ᴴ) * U t := by
          rw [hVV, Matrix.mul_one, Matrix.mul_assoc]
      _ = ((V t)ᴴ * Hrem * V t) * ((V t)ᴴ * U t) := by simp only [Matrix.mul_assoc]
  rwa [hbip, hl1, hl2, add_neg_cancel_left, hins, hconj] at hdProd

end InteractionODE

/-! ### 2. Nominal fidelity characterization and interaction-picture reduction -/

section NominalFidelity

/-- Exact squared Frobenius distance `‖U - I‖_F^2 = 2 d - 2 Re Tr(U)` for any unitary `U`. -/
theorem frobeniusNorm_unitary_sub_one_sq {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    frobeniusNorm (U - 1) ^ 2 = 2 * (Fintype.card n : ℝ) - 2 * U.trace.re := by
  have hUU : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hexp : (U - 1)ᴴ * (U - 1) = (1 : Matrix n n ℂ) + 1 - Uᴴ - U := by
    rw [conjTranspose_sub, conjTranspose_one, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      hUU, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]; abel
  rw [frobeniusNorm_sq_eq_re_trace, hexp]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Matrix.trace_conjTranspose,
    Complex.sub_re, Complex.add_re, Complex.natCast_re, star_def, Complex.conj_re]; ring

private theorem smul_mem_unitaryGroup_of_norm_one {n : Type*} [Fintype n] [DecidableEq n]
    {ψ : ℂ} (hψ : ‖ψ‖ = 1) {M : Matrix n n ℂ} (hM : M ∈ Matrix.unitaryGroup n ℂ) :
    ψ • M ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, star_def, mul_comm _ ψ, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hψ, one_pow, Complex.ofReal_one, one_smul]
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hM

/-- For unitary matrices `W_S` and `U_ST`, `nominalFidelity W_S U_ST ≤ 1`. -/
theorem nominalFidelity_le_one {nS : Type*} [Fintype nS] [DecidableEq nS]
    {W_S U_ST : Matrix nS nS ℂ} (hW : W_S ∈ Matrix.unitaryGroup nS ℂ)
    (hU : U_ST ∈ Matrix.unitaryGroup nS ℂ) : nominalFidelity W_S U_ST ≤ 1 := by
  rcases isEmpty_or_nonempty nS with _ | _
  · simp [nominalFidelity_def, Fintype.card_eq_zero]
  · set M := W_Sᴴ * U_ST
    have hM := Submonoid.mul_mem _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hW) hU
    rw [nominalFidelity_def, norm_div, Complex.norm_natCast,
      div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
    by_cases hz : M.trace = 0
    · rw [hz, norm_zero]; exact Nat.cast_nonneg _
    · have hp : 0 < ‖M.trace‖ := norm_pos_iff.mpr hz
      let ψ : ℂ := star M.trace / (‖M.trace‖ : ℂ)
      have hmul : ψ * M.trace = (‖M.trace‖ : ℂ) := by
        dsimp only [ψ]; rw [div_mul_eq_mul_div, star_def, mul_comm _ M.trace, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, sq, Complex.ofReal_mul,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')]
      have hnn := sq_nonneg (frobeniusNorm (ψ • M - 1))
      rw [frobeniusNorm_unitary_sub_one_sq (smul_mem_unitaryGroup_of_norm_one
        (by simp [ψ, div_self hp.ne']) hM), Matrix.trace_smul, smul_eq_mul, hmul,
        Complex.ofReal_re] at hnn; linarith

/-- On a nonempty system space, two unitaries `W_S` and `U_ST` achieve unit nominal fidelity
if and only if they agree up to a unit-modulus global phase `φ`. -/
theorem nominalFidelity_eq_one_iff {nS : Type*} [Fintype nS] [DecidableEq nS] [Nonempty nS]
    {W_S U_ST : Matrix nS nS ℂ} (hW : W_S ∈ Matrix.unitaryGroup nS ℂ)
    (hU : U_ST ∈ Matrix.unitaryGroup nS ℂ) :
    nominalFidelity W_S U_ST = 1 ↔ ∃ φ : ℂ, ‖φ‖ = 1 ∧ U_ST = φ • W_S := by
  have hpos : (0 : ℝ) < Fintype.card nS := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Fintype.card nS : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro hnom
    set M := W_Sᴴ * U_ST
    have hM := Submonoid.mul_mem _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hW) hU
    rw [nominalFidelity_def, norm_div, Complex.norm_natCast, div_eq_one_iff_eq hpos.ne'] at hnom
    set φ : ℂ := M.trace / (Fintype.card nS : ℂ)
    have hφ : ‖φ‖ = 1 := by rw [norm_div, Complex.norm_natCast, hnom, div_self hpos.ne']
    have htr : (star φ • M).trace.re = Fintype.card nS := by
      rw [Matrix.trace_smul, smul_eq_mul, (mul_div_cancel₀ M.trace hne).symm, ← mul_assoc,
        mul_comm (star φ), mul_assoc, star_def, mul_comm _ φ, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hφ, one_pow, Complex.ofReal_one, mul_one, Complex.natCast_re]
    have hf0 : frobeniusNorm (star φ • M - 1) ^ 2 = 0 := by
      rw [frobeniusNorm_unitary_sub_one_sq
        (smul_mem_unitaryGroup_of_norm_one (by simpa using hφ) hM), htr]; ring
    have hN1 : star φ • M = 1 :=
      sub_eq_zero.mp (frobeniusNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hf0))
    have hMeq : M = φ • (1 : Matrix nS nS ℂ) := by
      rw [← hN1, smul_smul, star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hφ, one_pow,
        Complex.ofReal_one, one_smul]
    have hWW : W_S * W_Sᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hW
    exact ⟨φ, hφ, by calc U_ST = (W_S * W_Sᴴ) * U_ST := by rw [hWW, Matrix.one_mul]
      _ = W_S * M := by rw [Matrix.mul_assoc]
      _ = φ • W_S := by rw [hMeq, Matrix.mul_smul, Matrix.mul_one]⟩
  · rintro ⟨φ, hφ, rfl⟩
    have hWW : W_Sᴴ * W_S = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hW
    rw [nominalFidelity_def, Matrix.mul_smul, hWW, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, mul_div_cancel_right₀ φ hne, hφ]

/-- Multiplying a matrix by a unit-modulus complex phase leaves `gateStateFidelity` unchanged. -/
theorem gateStateFidelity_smul_of_norm_one {n : Type*} [Fintype n] [DecidableEq n] {φ : ℂ}
    (hφ : ‖φ‖ = 1) (A : Matrix n n ℂ) (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    gateStateFidelity (φ • A) ψ = gateStateFidelity A ψ := by
  rw [gateStateFidelity_apply, gateStateFidelity_apply, map_smul, LinearMap.smul_apply,
    inner_smul_right, norm_mul, hφ, one_mul]

/-- Expression for `bipartiteStateFidelity` in terms of `interactionUnitary` when `U_S(T)` is
unitary. -/
theorem bipartiteStateFidelity_eq_interaction {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] (W_S : Matrix nS nS ℂ) {U_S : ℝ → Matrix nS nS ℂ}
    (U_B : ℝ → Matrix nB nB ℂ) (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) (T : ℝ)
    (hUS : U_S T ∈ Matrix.unitaryGroup nS ℂ) (ψ_in : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) :
    bipartiteStateFidelity W_S (U_B T) (U T) ψ_in = gateStateFidelity
      (((W_Sᴴ * U_S T) ⊗ₖ (1 : Matrix nB nB ℂ)) * interactionUnitary U_S U_B U T) ψ_in := by
  have hUS_r : U_S T * (U_S T)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUS
  rw [bipartiteStateFidelity_def, interactionUnitary_apply, ← Matrix.mul_assoc,
    conjTranspose_kronecker, conjTranspose_kronecker, ← mul_kronecker_mul, Matrix.mul_assoc W_Sᴴ,
    hUS_r, Matrix.mul_one, Matrix.one_mul]

/-- When `U_S(T) = φ • W_S`, the final-time interaction unitary carries the conjugate global phase
`star φ` relative to `(W_S ⊗ U_B(T))ᴴ U(T)`. -/
theorem interactionUnitary_eq_star_phase {nS nB : Type*} [Fintype nS] [Fintype nB]
    {W_S : Matrix nS nS ℂ} {U_S : ℝ → Matrix nS nS ℂ} (U_B : ℝ → Matrix nB nB ℂ)
    (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) (T : ℝ) {φ : ℂ} (hUST : U_S T = φ • W_S) :
    interactionUnitary U_S U_B U T = star φ • ((W_S ⊗ₖ U_B T)ᴴ * U T) := by
  rw [interactionUnitary_apply, hUST, smul_kronecker, conjTranspose_smul, Matrix.smul_mul]

/-- At unit nominal fidelity `nominalFidelity W_S (U_S T) = 1`, the bipartite state, worst-case,
and Haar-averaged gate fidelities coincide with those of `interactionUnitary U_S U_B U T`. -/
theorem bipartiteStateFidelity_eq_of_nominalFidelity_eq_one {nS nB : Type*} [Fintype nS]
    [Fintype nB] [DecidableEq nS] [DecidableEq nB] [Nonempty nS] {W_S : Matrix nS nS ℂ}
    {U_S : ℝ → Matrix nS nS ℂ} (U_B : ℝ → Matrix nB nB ℂ)
    (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) (T : ℝ) (hW : W_S ∈ Matrix.unitaryGroup nS ℂ)
    (hUS : U_S T ∈ Matrix.unitaryGroup nS ℂ) (hnom : nominalFidelity W_S (U_S T) = 1) :
    (∀ ψ_in : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1,
      bipartiteStateFidelity W_S (U_B T) (U T) ψ_in =
        gateStateFidelity (interactionUnitary U_S U_B U T) ψ_in) ∧
    worstCaseFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) =
      worstCaseFidelity (interactionUnitary U_S U_B U T) ∧
    averageFidelity ((W_S ⊗ₖ U_B T)ᴴ * U T) =
      averageFidelity (interactionUnitary U_S U_B U T) := by
  obtain ⟨φ, hφ, hUST⟩ := (nominalFidelity_eq_one_iff hW hUS).mp hnom
  have hstar : ‖star φ‖ = 1 := by simpa using hφ
  have hphase := interactionUnitary_eq_star_phase U_B U T hUST
  have hfun := funext (gateStateFidelity_smul_of_norm_one hstar ((W_S ⊗ₖ U_B T)ᴴ * U T))
  exact ⟨fun ψ_in ↦ by rw [bipartiteStateFidelity_def, hphase,
      gateStateFidelity_smul_of_norm_one hstar],
    by rw [hphase, worstCaseFidelity_def, worstCaseFidelity_def, hfun],
    by rw [hphase, averageFidelity_def, averageFidelity_def, hfun]⟩

/-- Two-qubit Schrödinger-propagator counterexample (`nS = Fin 2`, `nB = Fin 2`, `T = 1`) with
Hermitian Hamiltonians and `nominalFidelity W_S (U_S T) = 1` (`U_S T = (-1) • W_S`) for which
`interactionUnitary U_S U_B U T ≠ (W_S ⊗ U_B T)ᴴ * U T`. -/
theorem exists_counterexample_fid_nomactR_unrepaired :
    ∃ (W_S : Matrix (Fin 2) (Fin 2) ℂ) (H_S H_Scoh U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (H_B : Matrix (Fin 2) (Fin 2) ℂ) (U_B : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (S B : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ)
      (U : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (T : ℝ),
      0 < T ∧ W_S ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ t ∈ Icc 0 T, (H_S t).IsHermitian) ∧ (∀ t ∈ Icc 0 T, (H_Scoh t).IsHermitian) ∧
      H_B.IsHermitian ∧ (∀ a, (S a).IsHermitian) ∧ (∀ a, (B a).IsHermitian) ∧
      IsSchrodingerPropagator H_S U_S T ∧ IsSchrodingerPropagator (fun _ ↦ H_B) U_B T ∧
      IsSchrodingerPropagator (bipartiteHamiltonian H_S H_Scoh H_B (couplingHamiltonian S B)) U T ∧
      nominalFidelity W_S (U_S T) = 1 ∧
      interactionUnitary U_S U_B U T ≠ (W_S ⊗ₖ U_B T)ᴴ * U T := by
  let φ : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (Real.pi : ℂ) * (t : ℂ))
  let H_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ (Real.pi : ℂ) • 1
  let U_S : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun t ↦ φ t • 1
  let U_B : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
  let U : ℝ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := fun t ↦ φ t • 1
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ t * (-Complex.I * (Real.pi : ℂ))) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (-Complex.I * (Real.pi : ℂ)) * (s : ℂ))
        (-Complex.I * (Real.pi : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (Real.pi : ℂ))
    simpa [φ, mul_assoc] using hlin.cexp
  have hUS_prop : IsSchrodingerPropagator H_S U_S 1 := by
    have hd : ∀ t : ℝ, HasDerivAt U_S (-Complex.I • (H_S t * U_S t)) t := fun t ↦ by
      have h1 := (hφ_deriv t).smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)
      have heq : (φ t * (-Complex.I * (Real.pi : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
          -Complex.I • (H_S t * U_S t) := by
        simp only [H_S, U_S, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; congr 1
        ring
      rwa [heq] at h1
    exact isSchrodingerPropagator_iff.mpr ⟨fun t _ ↦ (hd t).continuousAt.continuousWithinAt,
      by simp [U_S, φ], fun t _ ↦ (hd t).hasDerivWithinAt⟩
  have hUB_prop : IsSchrodingerPropagator (fun _ ↦ (0 : Matrix (Fin 2) (Fin 2) ℂ)) U_B 1 :=
    isSchrodingerPropagator_iff.mpr ⟨continuousOn_const, rfl,
      fun _ _ ↦ by simp [U_B, hasDerivWithinAt_const]⟩
  have hU_prop : IsSchrodingerPropagator (bipartiteHamiltonian H_S (fun _ ↦ 0) 0
      (couplingHamiltonian (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0))) U 1 := by
    have hd : ∀ t : ℝ, HasDerivAt U (-Complex.I • (bipartiteHamiltonian H_S (fun _ ↦ 0) 0
        (couplingHamiltonian (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)) t * U t)) t := fun t ↦ by
      have h1 := (hφ_deriv t).smul_const (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      have hb : bipartiteHamiltonian H_S (fun _ ↦ 0) 0
          (couplingHamiltonian (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)) t =
          (Real.pi : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
        simp [bipartiteHamiltonian_apply, couplingHamiltonian_def, H_S, smul_kronecker]
      have heq : (φ t * (-Complex.I * (Real.pi : ℂ))) •
          (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
          -Complex.I • (bipartiteHamiltonian H_S (fun _ ↦ 0) 0
            (couplingHamiltonian (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)) t * U t) := by
        rw [hb]; simp only [U, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; congr 1
        ring
      rwa [heq] at h1
    exact isSchrodingerPropagator_iff.mpr ⟨fun t _ ↦ (hd t).continuousAt.continuousWithinAt,
      by simp [U, φ], fun t _ ↦ (hd t).hasDerivWithinAt⟩
  have hφ1 : φ 1 = -1 := by
    have hexp : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
      rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    simpa [φ, mul_comm, mul_left_comm] using hexp
  have hHS_herm : ∀ t ∈ Icc (0 : ℝ) 1, (H_S t).IsHermitian := fun _ _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H_S]
  have hUS1 : U_S 1 = (-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by simp [U_S, hφ1]
  have hU1 : U 1 = (-1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by simp [U, hφ1]
  refine ⟨1, H_S, fun _ ↦ 0, U_S, 0, U_B, fun _ ↦ 0, fun _ ↦ 0, U, 1, zero_lt_one,
    Submonoid.one_mem _, hHS_herm, fun _ _ ↦ isHermitian_zero, isHermitian_zero,
    fun _ ↦ isHermitian_zero, fun _ ↦ isHermitian_zero, hUS_prop, hUB_prop, hU_prop,
    (nominalFidelity_eq_one_iff (Submonoid.one_mem _)
      (hUS_prop.mem_unitaryGroup hHS_herm 1 ⟨zero_le_one, le_rfl⟩)).mpr ⟨-1, by simp, hUS1⟩,
    fun heq ↦ ?_⟩
  have hrhs : ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ U_B 1)ᴴ * U 1 = -1 := by simp [U_B, hU1]
  have hlhs : interactionUnitary U_S U_B U 1 = 1 := by
    rw [interactionUnitary_eq_star_phase U_B U 1 hUS1, hrhs]; simp
  rw [hlhs, hrhs] at heq; have h00 := congr_fun₂ heq (0, 0) (0, 0); norm_num at h00

end NominalFidelity

/-! ### 3. Pure-state worst-case fidelity attainment and operator-norm lower bound -/

section WorstCaseBounds

private theorem nonempty_unitSphere (n : Type*) [Fintype n] [Nonempty n] :
    Nonempty (sphere (0 : EuclideanSpace ℂ n) 1) := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  exact ⟨⟨PiLp.single 2 i₀ (1 : ℂ), by rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem norm_toEuclideanLin_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (x : EuclideanSpace ℂ n) : ‖U.toEuclideanLin x‖ = ‖x‖ := by
  have hUU : Uᴴ * (1 : Matrix n n ℂ) * U = 1 := by
    rw [Matrix.mul_one]; simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  have hid : ∀ v : EuclideanSpace ℂ n, (1 : Matrix n n ℂ).toEuclideanLin v = v := fun v ↦ by simp
  have hinner := Matrix.inner_toEuclideanLin_toEuclideanLin U (1 : Matrix n n ℂ) x
  rw [hid, hUU, hid] at hinner; exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_eq_complex_re, hinner,
      ← RCLike.re_eq_complex_re, ← norm_sq_eq_re_inner (𝕜 := ℂ)])

/-- Continuity of `gateStateFidelity A` on the complex unit sphere. -/
theorem continuous_gateStateFidelity (A : Matrix n n ℂ) : Continuous (gateStateFidelity A) := by
  rw [show gateStateFidelity A = fun ψ : sphere (0 : EuclideanSpace ℂ n) 1 ↦
      ‖⟪(ψ : EuclideanSpace ℂ n), Matrix.toEuclideanCLM (𝕜 := ℂ) A (ψ : EuclideanSpace ℂ n)⟫_ℂ‖ by
    ext ψ; simp [Matrix.toEuclideanCLM_apply]]
  exact continuous_norm.comp (Continuous.inner (𝕜 := ℂ) continuous_subtype_val
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).continuous.comp continuous_subtype_val))

/-- For every normalized pure state `ψ`, `worstCaseFidelity A ≤ gateStateFidelity A ψ`. -/
theorem worstCaseFidelity_le_gateStateFidelity (A : Matrix n n ℂ)
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) : worstCaseFidelity A ≤ gateStateFidelity A ψ := by
  rw [worstCaseFidelity_def]
  exact csInf_le ⟨0, by rintro _ ⟨φ, _, rfl⟩; rw [gateStateFidelity_apply]; exact norm_nonneg _⟩
    ⟨ψ, mem_univ ψ, rfl⟩

/-- Compactness attainment: on a nonempty index set, there exists a unit pure state `ψ_min`
achieving `gateStateFidelity A ψ_min = worstCaseFidelity A`. -/
theorem exists_gateStateFidelity_eq_worstCaseFidelity [Nonempty n] (A : Matrix n n ℂ) :
    ∃ ψ_min : sphere (0 : EuclideanSpace ℂ n) 1,
      gateStateFidelity A ψ_min = worstCaseFidelity A := by
  have _ := nonempty_unitSphere n
  have _ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℂ n) 1)
  obtain ⟨ψ_min, _, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (continuous_gateStateFidelity A).continuousOn
  refine ⟨ψ_min, le_antisymm ?_ (worstCaseFidelity_le_gateStateFidelity A ψ_min)⟩
  rw [worstCaseFidelity_def]; exact le_csInf (univ_nonempty.image _)
    (by rintro _ ⟨ψ, _, rfl⟩; exact hmin (mem_univ ψ))

/-- Exact Euclidean-norm identity `‖(U - I) ψ‖^2 = 2 - 2 Re ⟨ψ, U ψ⟩` for a unitary matrix `U`
and a unit vector `ψ`. -/
theorem norm_sub_one_toEuclideanLin_sq {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    ‖(U - 1).toEuclideanLin (ψ : EuclideanSpace ℂ n)‖ ^ 2 =
      2 - 2 * (⟪(ψ : EuclideanSpace ℂ n), U.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ).re := by
  set x : EuclideanSpace ℂ n := (ψ : EuclideanSpace ℂ n)
  rw [show (U - 1).toEuclideanLin x = U.toEuclideanLin x - x by simp [map_sub],
    norm_sub_sq (𝕜 := ℂ), norm_toEuclideanLin_of_mem_unitaryGroup hU x,
    mem_sphere_zero_iff_norm.mp ψ.2, one_pow, inner_re_symm, RCLike.re_eq_complex_re]; ring

/-- Pointwise operator-norm lower bound `wcFidelityLowerBound U ≤ gateStateFidelity U ψ` for any
unitary `U` and normalized pure state `ψ`. -/
theorem wcFidelityLowerBound_le_gateStateFidelity {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    wcFidelityLowerBound U ≤ gateStateFidelity U ψ := by
  rw [wcFidelityLowerBound_def, gateStateFidelity_apply]; refine max_le ?_ (norm_nonneg _)
  have hmv : ‖(U - 1).toEuclideanLin (ψ : EuclideanSpace ℂ n)‖ ≤
      ‖U - 1‖ * ‖(ψ : EuclideanSpace ℂ n)‖ := (U - 1).l2_opNorm_mulVec (ψ : EuclideanSpace ℂ n)
  rw [mem_sphere_zero_iff_norm.mp ψ.2, mul_one] at hmv
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hmv 2
  rw [norm_sub_one_toEuclideanLin_sq hU ψ] at hsq
  exact (show 1 - ‖U - 1‖ ^ 2 / 2 ≤ _ by linarith).trans (Complex.re_le_norm _)

private theorem gateStateFidelity_le_one_of_mem_unitaryGroup {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    gateStateFidelity U ψ ≤ 1 := by
  rw [gateStateFidelity_apply]; exact (norm_inner_le_norm _ _).trans (by
    rw [norm_toEuclideanLin_of_mem_unitaryGroup hU, mem_sphere_zero_iff_norm.mp ψ.2, mul_one])

/-- For a unitary matrix `U` on a nonempty index set, `wcFidelityLowerBound U ≤ worstCaseFidelity U`
and both quantities lie in `[0, 1]`. -/
theorem wcFidelityLowerBound_le_worstCaseFidelity [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    wcFidelityLowerBound U ≤ worstCaseFidelity U ∧
      wcFidelityLowerBound U ∈ Icc 0 1 ∧ worstCaseFidelity U ∈ Icc 0 1 := by
  obtain ⟨ψ_min, hmin⟩ := exists_gateStateFidelity_eq_worstCaseFidelity U
  have hlb := hmin ▸ wcFidelityLowerBound_le_gateStateFidelity hU ψ_min
  have hmem : wcFidelityLowerBound U ∈ Icc 0 1 := by
    rw [wcFidelityLowerBound_def, mem_Icc]; exact ⟨le_max_right _ _,
      max_le (by linarith [div_nonneg (sq_nonneg ‖U - 1‖) zero_le_two]) zero_le_one⟩
  exact ⟨hlb, hmem, hmem.1.trans hlb, hmin ▸ gateStateFidelity_le_one_of_mem_unitaryGroup hU ψ_min⟩

end WorstCaseBounds

/-! ### 4. Haar sphere quadratic moment, Frobenius lower bound, and norm ordering -/

section AverageBounds

private theorem integrable_uniformSphere_of_continuous {n : Type*} [Fintype n]
    {F : Type*} [NormedAddCommGroup F] {f : sphere (0 : EuclideanSpace ℂ n) 1 → F}
    (hf : Continuous f) : Integrable f (uniformSphereMeasure (EuclideanSpace ℂ n)) := by
  have _ := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℂ n) 1)
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integral_const_uniformSphere {n : Type*} [Fintype n] [Nonempty n]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (c : F) :
    (∫ _ψ : sphere (0 : EuclideanSpace ℂ n) 1, c
      ∂uniformSphereMeasure (EuclideanSpace ℂ n)) = c := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty n›
  have _ : Nontrivial (EuclideanSpace ℂ n) := ⟨WithLp.toLp 2 (Pi.single i₀ (1 : ℂ)), 0,
    fun h ↦ by have hi := congr_fun (congr_arg WithLp.ofLp h) i₀; simp at hi⟩
  rw [integral_const, probReal_univ, one_smul]

variable {n : Type*} [Fintype n] [DecidableEq n]

private def spherePair (i j : n) (ψ : sphere (0 : EuclideanSpace ℂ n) 1) : ℂ :=
  star ((ψ : EuclideanSpace ℂ n).ofLp i) * (ψ : EuclideanSpace ℂ n).ofLp j
private def flipCoordLIE (j : n) : EuclideanSpace ℂ n ≃ₗᵢ[ℝ] EuclideanSpace ℂ n where
  toFun x := WithLp.toLp 2 (fun k ↦ if k = j then -x.ofLp k else x.ofLp k)
  invFun x := WithLp.toLp 2 (fun k ↦ if k = j then -x.ofLp k else x.ofLp k)
  map_add' x y := by ext k; by_cases hk : k = j <;> simp [hk, add_comm]
  map_smul' r x := by ext k; by_cases hk : k = j <;> simp [hk]
  left_inv x := by ext k; by_cases hk : k = j <;> simp [hk]
  right_inv x := by ext k; by_cases hk : k = j <;> simp [hk]
  norm_map' x := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    simp only [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = j <;> simp [hk])

/-- Haar first quadratic moment on the complex unit sphere: for any `M : Matrix n n ℂ` on a
nonempty index set `n`, `∫ ⟨ψ, M ψ⟩ dμ(ψ) = Tr(M) / card n`. -/
theorem integral_inner_toEuclideanLin_uniformSphereMeasure [Nonempty n] (M : Matrix n n ℂ) :
    (∫ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
      ⟪(ψ : EuclideanSpace ℂ n), M.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ
      ∂uniformSphereMeasure (EuclideanSpace ℂ n)) = M.trace / (Fintype.card n : ℂ) := by
  let μ := uniformSphereMeasure (EuclideanSpace ℂ n)
  have hcont : ∀ i j : n, Continuous (spherePair i j) := fun i j ↦
    show Continuous (fun ψ : sphere (0 : EuclideanSpace ℂ n) 1 ↦
        star ((ψ : EuclideanSpace ℂ n).ofLp i) * (ψ : EuclideanSpace ℂ n).ofLp j) from
      (continuous_star.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val)).mul
        ((PiLp.continuous_apply 2 _ j).comp continuous_subtype_val)
  have hint := fun i j ↦ integrable_uniformSphere_of_continuous (hcont i j)
  have hinv : ∀ (f : EuclideanSpace ℂ n ≃ₗᵢ[ℝ] EuclideanSpace ℂ n) (i j : n),
      (∫ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
        star ((f (ψ : EuclideanSpace ℂ n)).ofLp i) * (f (ψ : EuclideanSpace ℂ n)).ofLp j ∂μ) =
      ∫ ψ, spherePair i j ψ ∂μ := fun f i j ↦ by
    let g : sphere (0 : EuclideanSpace ℂ n) 1 → sphere (0 : EuclideanSpace ℂ n) 1 :=
      Subtype.map f (fun x hx ↦ by simpa using hx)
    have hg : Continuous g := (f.continuous.comp continuous_subtype_val).subtype_mk _
    symm; conv_lhs => rw [show μ = μ.map g from f.map_uniformSphereMeasure.symm]
    exact integral_map hg.measurable.aemeasurable (hcont i j).aestronglyMeasurable
  have hoff : ∀ i j : n, i ≠ j → (∫ ψ, spherePair i j ψ ∂μ) = 0 := fun i j hij ↦ by
    have h := hinv (flipCoordLIE j) i j
    have hneg : (fun ψ : sphere (0 : EuclideanSpace ℂ n) 1 ↦
        star ((flipCoordLIE j (ψ : EuclideanSpace ℂ n)).ofLp i) *
          (flipCoordLIE j (ψ : EuclideanSpace ℂ n)).ofLp j) = fun ψ ↦ -spherePair i j ψ := by
      ext ψ; simp [spherePair, flipCoordLIE, hij]
    rw [hneg, integral_neg] at h; linear_combination -h / 2
  have hdeq : ∀ i k : n, (∫ ψ, spherePair i i ψ ∂μ) = ∫ ψ, spherePair k k ψ ∂μ := fun i k ↦ by
    rw [← hinv (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℂ (Equiv.swap i k)) i i]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ψ ↦ by
      simp [spherePair, LinearIsometryEquiv.piLpCongrLeft_apply])
  have hdval : ∀ i : n, (∫ ψ, spherePair i i ψ ∂μ) = 1 / (Fintype.card n : ℂ) := fun i ↦ by
    have hsum1 : (∑ k : n, ∫ ψ, spherePair k k ψ ∂μ) = 1 := by
      rw [← integral_finsetSum _ (fun k _ ↦ hint k k)]
      have hpt : (fun ψ ↦ ∑ k : n, spherePair k k ψ) = fun _ ↦ (1 : ℂ) := by
        ext ψ; have hn : ∑ k : n, ‖(ψ : EuclideanSpace ℂ n).ofLp k‖ ^ 2 = 1 := by
          rw [← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp ψ.2, one_pow]
        have ht : ∀ k : n, spherePair k k ψ = ((‖(ψ : EuclideanSpace ℂ n).ofLp k‖ ^ 2 : ℝ) : ℂ) :=
          fun k ↦ by simp only [spherePair, star_def, mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq]
        simp_rw [ht, ← Complex.ofReal_sum, hn, Complex.ofReal_one]
      rw [hpt]; exact integral_const_uniformSphere 1
    rw [Finset.sum_congr rfl fun k _ ↦ (hdeq i k).symm, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul] at hsum1
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (by rw [mul_comm, hsum1])
  have hexp : (fun ψ : sphere (0 : EuclideanSpace ℂ n) 1 ↦
      ⟪(ψ : EuclideanSpace ℂ n), M.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ) =
      fun ψ ↦ ∑ p : n × n, M p.1 p.2 * spherePair p.1 p.2 ψ := by
    ext ψ; rw [← trace_mul_pureStateDensity M ψ, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureStateDensity_apply,
      spherePair]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  change (∫ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
    ⟪(ψ : EuclideanSpace ℂ n), M.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ ∂μ) = _
  rw [hexp, integral_finsetSum _ (fun p _ ↦ (hint p.1 p.2).const_mul (M p.1 p.2)),
    Fintype.sum_prod_type]
  have hrow : ∀ i : n, (∑ j : n, ∫ ψ, M i j * spherePair i j ψ ∂μ) =
      M i i * (1 / (Fintype.card n : ℂ)) := fun i ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), integral_const_mul, hdval i,
      Finset.sum_eq_zero (fun j hj ↦ by
        rw [integral_const_mul, hoff i j (Ne.symm (Finset.mem_erase.mp hj).1), mul_zero]),
      add_zero]
  simp_rw [hrow, ← Finset.sum_mul, mul_one_div]; rfl

/-- Jensen lower bound `‖Tr(M) / card n‖ ≤ averageFidelity M` and comparison
`worstCaseFidelity M ≤ averageFidelity M` on a nonempty index set. -/
theorem norm_trace_div_card_le_averageFidelity [Nonempty n] (M : Matrix n n ℂ) :
    ‖M.trace / (Fintype.card n : ℂ)‖ ≤ averageFidelity M ∧
      worstCaseFidelity M ≤ averageFidelity M :=
  ⟨by simp only [averageFidelity_def, gateStateFidelity_apply]
      rw [← integral_inner_toEuclideanLin_uniformSphereMeasure M]
      exact norm_integral_le_integral_norm _,
   by rw [← integral_const_uniformSphere (n := n) (worstCaseFidelity M), averageFidelity_def]
      exact integral_mono (integrable_const _)
        (integrable_uniformSphere_of_continuous (continuous_gateStateFidelity M))
        (worstCaseFidelity_le_gateStateFidelity M)⟩

/-- Frobenius-norm lower bound `avgFidelityLowerBound U ≤ ‖Tr(U) / card n‖ ≤ averageFidelity U`
and unit-interval bounds for a unitary matrix `U` on a nonempty index set. -/
theorem avgFidelityLowerBound_le_averageFidelity [Nonempty n] {U : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    avgFidelityLowerBound U ≤ ‖U.trace / (Fintype.card n : ℂ)‖ ∧
      avgFidelityLowerBound U ≤ averageFidelity U ∧
      avgFidelityLowerBound U ∈ Icc 0 1 ∧ averageFidelity U ∈ Icc 0 1 := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hlb1 : avgFidelityLowerBound U ≤ ‖U.trace / (Fintype.card n : ℂ)‖ := by
    rw [avgFidelityLowerBound_def, frobeniusNorm_unitary_sub_one_sq hU]
    refine max_le ?_ (norm_nonneg _)
    have hre : 1 - (2 * (Fintype.card n : ℝ) - 2 * U.trace.re) / (2 * (Fintype.card n : ℝ)) =
        (U.trace / (Fintype.card n : ℂ)).re := by
      rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]; field_simp [hcard.ne']; ring
    exact hre ▸ Complex.re_le_norm _
  have hlb2 := hlb1.trans (norm_trace_div_card_le_averageFidelity U).1
  have hmem : avgFidelityLowerBound U ∈ Icc 0 1 := by
    rw [avgFidelityLowerBound_def, mem_Icc]; refine ⟨le_max_right _ _, max_le ?_ zero_le_one⟩
    linarith [div_nonneg (sq_nonneg (frobeniusNorm (U - 1)))
      (mul_nonneg zero_le_two (Nat.cast_nonneg (Fintype.card n)))]
  refine ⟨hlb1, hlb2, hmem, hmem.1.trans hlb2, ?_⟩
  calc averageFidelity U = ∫ ψ, gateStateFidelity U ψ ∂uniformSphereMeasure _ :=
        averageFidelity_def U
    _ ≤ ∫ _ψ, (1 : ℝ) ∂uniformSphereMeasure (EuclideanSpace ℂ n) :=
      integral_mono (integrable_uniformSphere_of_continuous (continuous_gateStateFidelity U))
        (integrable_const _) (gateStateFidelity_le_one_of_mem_unitaryGroup hU)
    _ = 1 := integral_const_uniformSphere 1

/-- Ordering `wcFidelityLowerBound U ≤ avgFidelityLowerBound U` between the induced `2`-norm and
Frobenius-norm fidelity lower bounds for any matrix `U` on a nonempty index set. -/
theorem wcFidelityLowerBound_le_avgFidelityLowerBound [Nonempty n] (U : Matrix n n ℂ) :
    wcFidelityLowerBound U ≤ avgFidelityLowerBound U := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  have hle := pow_le_pow_left₀ (frobeniusNorm_nonneg (U - 1))
    (frobeniusNorm_le_sqrt_card_mul_opNorm (U - 1)) 2
  rw [mul_pow, Real.sq_sqrt hcard.le] at hle
  have hdiv : frobeniusNorm (U - 1) ^ 2 / (2 * (Fintype.card n : ℝ)) ≤ ‖U - 1‖ ^ 2 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  rw [wcFidelityLowerBound_def, avgFidelityLowerBound_def]; exact max_le_max_right 0 (by linarith)

end AverageBounds

/-! ### 5. Eigenvalue cosine formulas for worst-case and average fidelity lower bounds -/

section EigenvalueCosineFormulas

/-- Unit-circle chord identity `‖exp(i x) - 1‖^2 = 2 (1 - cos x)` for `x : ℝ`. -/
theorem norm_exp_I_mul_sub_one_sq (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ)) - 1‖ ^ 2 = 2 * (1 - Real.cos x) := by
  have hexp : Complex.exp (Complex.I * (x : ℂ)) - 1 =
      ((Real.cos x - 1 : ℝ) : ℂ) + ((Real.sin x : ℝ) : ℂ) * Complex.I := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_add_mul_I]
  linarith [Real.cos_sq_add_sin_sq x]

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem conj_diagonal_sub_one {V : Matrix n n ℂ} (hV : V ∈ Matrix.unitaryGroup n ℂ)
    (g : n → ℂ) : V * Matrix.diagonal g * Vᴴ - 1 = V * Matrix.diagonal (fun k ↦ g k - 1) * Vᴴ := by
  have hVV : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  calc V * Matrix.diagonal g * Vᴴ - 1 = V * Matrix.diagonal g * Vᴴ - V * Vᴴ := by rw [hVV]
    _ = V * (Matrix.diagonal g - 1) * Vᴴ := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    _ = V * Matrix.diagonal (fun k ↦ g k - 1) * Vᴴ := by
      rw [← Matrix.diagonal_one, ← Matrix.diagonal_sub]

/-- Closed-form worst-case lower bound `max(min_k cos(T ω_k), 0)` for a unitary with spectral
decomposition `U = V diag(exp(i T ω_k)) Vᴴ`. -/
theorem wcFidelityLowerBound_eq_max_inf_cos [Nonempty n] {U V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (T : ℝ) (ω : n → ℝ)
    (hU : U = V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * ((T * ω k : ℝ) : ℂ))) * Vᴴ) :
    wcFidelityLowerBound U =
      max (Finset.univ.inf' Finset.univ_nonempty fun k ↦ Real.cos (T * ω k)) 0 := by
  let d : n → ℂ := fun k ↦ Complex.exp (Complex.I * ((T * ω k : ℝ) : ℂ)) - 1
  have hnorm_eq : ‖U - 1‖ = ‖d‖ := by
    rw [hU, conj_diagonal_sub_one hV, Matrix.mul_assoc, l2_opNorm_unitary_mul hV,
      l2_opNorm_mul_unitary _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hV),
      Matrix.l2_opNorm_diagonal]
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty fun k ↦ Real.cos (T * ω k)
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty fun k ↦ Real.cos (T * ω k)
  have hc_le : c ≤ 1 := (Finset.inf'_le (fun k ↦ Real.cos (T * ω k))
    (Finset.mem_univ (Classical.arbitrary n))).trans (Real.cos_le_one _)
  have hd_sq : ‖d‖ ^ 2 = 2 * (1 - c) := by
    refine le_antisymm ?_ ?_
    · have hle : ‖d‖ ≤ Real.sqrt (2 * (1 - c)) :=
        (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k ↦ by
          have hck := Finset.inf'_le (fun j ↦ Real.cos (T * ω j)) (Finset.mem_univ k)
          rw [← Real.sqrt_sq (norm_nonneg (d k))]
          exact Real.sqrt_le_sqrt (by
            dsimp only [d]; rw [norm_exp_I_mul_sub_one_sq (T * ω k)]; linarith)
      have hsq := pow_le_pow_left₀ (norm_nonneg d) hle 2; rwa [Real.sq_sqrt (by linarith)] at hsq
    · have hk₀_le := pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm d k₀) 2
      dsimp only [d] at hk₀_le; rw [norm_exp_I_mul_sub_one_sq (T * ω k₀)] at hk₀_le
      linarith [show Real.cos (T * ω k₀) = c from hk₀.symm]
  rw [wcFidelityLowerBound_def, hnorm_eq, hd_sq]; congr 1; linarith

/-- Closed-form average lower bound `max((∑_k cos(T ω_k)) / d, 0)` for a unitary with spectral
decomposition `U = V diag(exp(i T ω_k)) Vᴴ`. -/
theorem avgFidelityLowerBound_eq_max_sum_cos [Nonempty n] {U V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (T : ℝ) (ω : n → ℝ)
    (hU : U = V * Matrix.diagonal (fun k ↦ Complex.exp (Complex.I * ((T * ω k : ℝ) : ℂ))) * Vᴴ) :
    avgFidelityLowerBound U =
      max ((∑ k : n, Real.cos (T * ω k)) / (Fintype.card n : ℝ)) 0 := by
  have hcard : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr Fintype.card_pos
  let d : n → ℂ := fun k ↦ Complex.exp (Complex.I * ((T * ω k : ℝ) : ℂ)) - 1
  have hfrob : frobeniusNorm (U - 1) ^ 2 =
      2 * (Fintype.card n : ℝ) - 2 * ∑ k : n, Real.cos (T * ω k) := by
    rw [hU, conj_diagonal_sub_one hV, Matrix.mul_assoc, frobeniusNorm_unitary_mul hV,
      frobeniusNorm_mul_unitary _ (by simpa [star_eq_conjTranspose] using Unitary.star_mem hV),
      frobeniusNorm_sq_eq_sum_sq]
    have hdsum : (∑ i : n, ∑ j : n, ‖Matrix.diagonal d i j‖ ^ 2) =
        ∑ k : n, 2 * (1 - Real.cos (T * ω k)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.sum_eq_single i
          (fun j _ hji ↦ by simp [Matrix.diagonal_apply_ne _ (Ne.symm hji)])
          (fun hi ↦ absurd (Finset.mem_univ i) hi), Matrix.diagonal_apply_eq]
        exact norm_exp_I_mul_sub_one_sq (T * ω i)
    rw [hdsum]; simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]; ring
  rw [avgFidelityLowerBound_def, hfrob]; congr 1; field_simp [hcard.ne']; ring

end EigenvalueCosineFormulas

/-! ### 6. Convex density-matrix optimization for worst-case gate fidelity -/

section ConvexDensityOptimization

/-- The objective `ρ ↦ ‖Tr(A ρ)‖` is convex over `ℝ` on the set of density matrices. -/
theorem convexOn_norm_trace_mul_density {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    ConvexOn ℝ {ρ : Matrix n n ℂ | ρ.IsDensityMatrix} (fun ρ ↦ ‖(A * ρ).trace‖) := by
  refine ⟨Matrix.convex_setOf_isDensityMatrix, fun ρ₁ _ ρ₂ _ a b ha hb _ ↦ ?_⟩
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  exact (norm_add_le _ _).trans_eq (by
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Pure-state inclusion: the infimum of `‖Tr(A ρ)‖` over all density matrices `ρ` is bounded
above by `worstCaseFidelity A`. -/
theorem sInf_norm_trace_isDensityMatrix_le_worstCaseFidelity [Nonempty n] (A : Matrix n n ℂ) :
    sInf ((fun ρ : Matrix n n ℂ ↦ ‖(A * ρ).trace‖) '' {ρ | ρ.IsDensityMatrix}) ≤
      worstCaseFidelity A := by
  have _ := nonempty_unitSphere n; rw [worstCaseFidelity_def]
  refine le_csInf (univ_nonempty.image _) ?_; rintro _ ⟨ψ, _, rfl⟩
  rw [gateStateFidelity_apply, ← trace_mul_pureStateDensity A ψ]
  exact csInf_le ⟨0, by rintro _ ⟨ρ, _, rfl⟩; exact norm_nonneg _⟩
    ⟨pureStateDensity ψ, isDensityMatrix_pureStateDensity ψ, rfl⟩

/-- Normal-matrix pure-state expectation realization: for any normal matrix `A` and any density
matrix `ρ`, there exists a normalized pure state `ψ` with `⟨ψ, A ψ⟩ = Tr(A ρ)`. -/
theorem exists_pureState_inner_eq_trace_mul_of_isStarNormal (A : Matrix n n ℂ) [IsStarNormal A]
    {ρ : Matrix n n ℂ} (hρ : ρ.IsDensityMatrix) :
    ∃ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
      ⟪(ψ : EuclideanSpace ℂ n), A.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ = (A * ρ).trace := by
  obtain ⟨V, hV, d, hdiag⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal A
  rw [star_eq_conjTranspose] at hdiag
  have hVV_r : V * Vᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hV
  set σ : Matrix n n ℂ := Vᴴ * ρ * V
  have hσ : σ.IsDensityMatrix := by
    simpa [σ] using hρ.conj_of_conjTranspose_mul_self (show (Vᴴ)ᴴ * Vᴴ = 1 by simpa using hVV_r)
  let p : n → ℝ := fun k ↦ (σ k k).re
  have hp : ∀ k : n, 0 ≤ p k ∧ σ k k = (p k : ℂ) := fun k ↦
    ⟨(Complex.nonneg_iff.mp hσ.posSemidef.diag_nonneg).1,
     Complex.ext rfl (Complex.nonneg_iff.mp hσ.posSemidef.diag_nonneg).2.symm⟩
  let u : EuclideanSpace ℂ n := WithLp.toLp 2 (fun k ↦ (Real.sqrt (p k) : ℂ))
  have hu_norm : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; change (∑ k : n, ‖(Real.sqrt (p k) : ℂ)‖ ^ 2) = 1
      simp_rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        fun k ↦ Real.sq_sqrt (hp k).1]
      simpa [p, Matrix.trace, Complex.re_sum] using hσ.re_trace
    exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg u])
  have hψ : ‖V.toEuclideanLin u‖ = 1 := by rw [norm_toEuclideanLin_of_mem_unitaryGroup hV, hu_norm]
  refine ⟨⟨V.toEuclideanLin u, mem_sphere_zero_iff_norm.mpr hψ⟩, ?_⟩
  change ⟪V.toEuclideanLin u, A.toEuclideanLin (V.toEuclideanLin u)⟫_ℂ = (A * ρ).trace
  rw [Matrix.inner_toEuclideanLin_toEuclideanLin V A u, hdiag]
  have hlin : ((Matrix.diagonal d).toEuclideanLin u).ofLp = Matrix.diagonal d *ᵥ u.ofLp := rfl
  have hlhs : ⟪u, (Matrix.diagonal d).toEuclideanLin u⟫_ℂ = (Matrix.diagonal d * σ).trace := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, hlin, mulVec_diagonal, u, Complex.conj_ofReal,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun j _ hjk ↦ by simp [Ne.symm hjk])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
    simp only [↓reduceIte, mul_assoc]; rw [← Complex.ofReal_mul, ← sq, Real.sq_sqrt (hp k).1,
      (hp k).2]
  rw [hlhs, ← hdiag]
  calc ((Vᴴ * A * V) * (Vᴴ * ρ * V)).trace = (Vᴴ * (A * ((V * Vᴴ) * ρ)) * V).trace := by
        simp only [Matrix.mul_assoc]
    _ = (Vᴴ * (A * ρ) * V).trace := by rw [hVV_r, Matrix.one_mul]
    _ = (A * ρ).trace := by rw [Matrix.trace_mul_cycle Vᴴ (A * ρ) V, hVV_r, Matrix.one_mul]

/-- Exact equivalence and attainment of the convex density-matrix optimization for worst-case
fidelity of a normal matrix `A`. -/
theorem worstCaseFidelity_eq_sInf_isDensityMatrix_of_isStarNormal [Nonempty n]
    (A : Matrix n n ℂ) [IsStarNormal A] :
    worstCaseFidelity A =
      sInf ((fun ρ : Matrix n n ℂ ↦ ‖(A * ρ).trace‖) '' {ρ | ρ.IsDensityMatrix}) ∧
      ∃ ρ_opt : Matrix n n ℂ, ρ_opt.IsDensityMatrix ∧
        ‖(A * ρ_opt).trace‖ = worstCaseFidelity A := by
  obtain ⟨ψ_min, hmin⟩ := exists_gateStateFidelity_eq_worstCaseFidelity A
  have hne : {ρ : Matrix n n ℂ | ρ.IsDensityMatrix}.Nonempty :=
    ⟨pureStateDensity ψ_min, isDensityMatrix_pureStateDensity ψ_min⟩
  refine ⟨le_antisymm (le_csInf (hne.image _) ?_)
    (sInf_norm_trace_isDensityMatrix_le_worstCaseFidelity A),
    pureStateDensity ψ_min, isDensityMatrix_pureStateDensity ψ_min,
    by rw [trace_mul_pureStateDensity, ← gateStateFidelity_apply, hmin]⟩
  rintro _ ⟨ρ, hρ, rfl⟩; obtain ⟨ψ, hψ⟩ := exists_pureState_inner_eq_trace_mul_of_isStarNormal A hρ
  dsimp only; rw [← hψ, ← gateStateFidelity_apply]; exact worstCaseFidelity_le_gateStateFidelity A ψ

/-- Exact equivalence and attainment of the convex density-matrix optimization
`worstCaseFidelity A = inf_{ρ ≥ 0, Tr ρ = 1} ‖Tr(A ρ)‖` for any unitary matrix `A`. -/
theorem worstCaseFidelity_eq_sInf_isDensityMatrix [Nonempty n] {A : Matrix n n ℂ}
    (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    worstCaseFidelity A =
      sInf ((fun ρ : Matrix n n ℂ ↦ ‖(A * ρ).trace‖) '' {ρ | ρ.IsDensityMatrix}) ∧
      ∃ ρ_opt : Matrix n n ℂ, ρ_opt.IsDensityMatrix ∧
        ‖(A * ρ_opt).trace‖ = worstCaseFidelity A := by
  have _ : IsStarNormal A := ⟨by
    change star A * A = A * star A; rw [mem_unitaryGroup_iff'.mp hA, mem_unitaryGroup_iff.mp hA]⟩
  exact worstCaseFidelity_eq_sInf_isDensityMatrix_of_isStarNormal A

end ConvexDensityOptimization

end Papers.arxiv_2507_01215
