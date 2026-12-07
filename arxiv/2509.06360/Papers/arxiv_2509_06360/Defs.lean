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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Subspace Variational Quantum Simulation

This module defines the fundamental mathematical objects for Sections 2 and 3 of
*Subspace Variational Quantum Simulation: Fidelity Lower Bounds as Measures of Training Success*
(`arXiv:2509.06360`):

* Pure-state fidelity `stateFidelity` and Fubini–Study / Bures angle `buresAngle`.
* Pairwise superposition states `superposState` (`|Ψᵢ⁺⟩ = (|Ψ₀⟩ + |Ψᵢ⟩) / √2`) and the iterative
  subspace cost function `subspaceCost` (Eq. (3), `eq:cost_m`).
* The multi-step fidelity lower bound formula `iterFidelityLB` (Eq. (5), `eq:lowerbound_m`).
* The QCQP overlap vector `overlapVec`, objective matrices `objMatrix` (repaired conjugation) and
  `objMatrixLiteral` (literal transpose), constraint matrices `diagConstraintMatrix` (`C_α`),
  `superposConstraintMatrix` (`C_β⁺`), `normConstraintMatrix` (`C_γ^{Nor}`), and additional
  superposition constraint `generalSuperposConstraintMatrix` (`C_α^{a}`), together with the
  primal and dual semidefinite relaxation (SDR) problems (Eq. (11), `eq:sdr`).
-/

public section

namespace Papers.arxiv_2509_06360

open scoped ComplexOrder Matrix

/-! ### Pure-state fidelity, Bures angle, and subspace cost function -/

/-- The pure-state fidelity `|⟨ψ, φ⟩|²` between two vectors in a complex Hilbert space. -/
noncomputable def stateFidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : ℝ :=
  ‖inner ℂ ψ φ‖ ^ 2

/-- The Fubini–Study / Bures angle `Θ(ψ, φ) = arccos |⟨ψ, φ⟩|` between two states. -/
noncomputable def buresAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : ℝ :=
  Real.arccos ‖inner ℂ ψ φ‖

/-- The equal pairwise superposition `|Ψᵢ⁺⟩ = (|Ψ₀⟩ + |Ψᵢ⟩) / √2` used to lock relative phases. -/
noncomputable def superposState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ₀ ψᵢ : H) : H :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (ψ₀ + ψᵢ)

/-- The `m`-th iteration subspace cost function `C_m(φ_m)` of Eq. (3) (`eq:cost_m`), averaged over
the `d` basis states `|Ψᵢ⟩` and the `d - 1` pairwise superpositions `|Ψᵢ⁺⟩` (`i ≥ 1`). -/
noncomputable def subspaceCost {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 0 < d) (ψ : Fin d → H) (U : P → H →ₗᵢ[ℂ] H) (T : H →ₗᵢ[ℂ] H)
    (φPrev φ : P) : ℝ :=
  1 - (1 / (2 * (d : ℝ) - 1)) *
    ((∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i)))) +
     (∑ i : Fin d with i.val ≠ 0,
       stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
         (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i))))))

/-- The multi-step fidelity lower bound `cos²(min(∑_{j=1}^m arccos(√f_j), π/2))` from
Proposition 1 (Eq. (5), `eq:lowerbound_m`). -/
noncomputable def iterFidelityLB (f : ℕ → ℝ) (m : ℕ) : ℝ :=
  (Real.cos (min (∑ j ∈ Finset.Icc 1 m, Real.arccos (Real.sqrt (f j))) (Real.pi / 2))) ^ 2

/-- Equation lemma for `iterFidelityLB` (Eq. (5)). -/
theorem iterFidelityLB_eq_cos_sq (f : ℕ → ℝ) (m : ℕ) :
    iterFidelityLB f m =
      (Real.cos (min (∑ j ∈ Finset.Icc 1 m, Real.arccos (Real.sqrt (f j))) (Real.pi / 2))) ^ 2 := by
  rfl

/-- Equation lemma for `subspaceCost` (Eq. (3)). -/
theorem subspaceCost_eq_one_sub {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 0 < d) (ψ : Fin d → H) (U : P → H →ₗᵢ[ℂ] H) (T : H →ₗᵢ[ℂ] H) (φPrev φ : P) :
    subspaceCost hd ψ U T φPrev φ =
      1 - (1 / (2 * (d : ℝ) - 1)) *
        ((∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i)))) +
         ∑ i : Fin d with i.val ≠ 0,
           stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
             (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i))))) := by
  rfl

theorem stateFidelity_eq_norm_inner_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : stateFidelity ψ φ = ‖inner ℂ ψ φ‖ ^ 2 := by
  rfl

theorem sqrt_stateFidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : Real.sqrt (stateFidelity ψ φ) = ‖inner ℂ ψ φ‖ := by
  exact Real.sqrt_sq (norm_nonneg _)

theorem arccos_sqrt_stateFidelity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : Real.arccos (Real.sqrt (stateFidelity ψ φ)) = buresAngle ψ φ := by
  rw [sqrt_stateFidelity, buresAngle]

theorem stateFidelity_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : 0 ≤ stateFidelity ψ φ :=
  sq_nonneg _

theorem stateFidelity_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : stateFidelity ψ φ = stateFidelity φ ψ := by
  simp only [stateFidelity, norm_inner_symm]

theorem stateFidelity_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) : stateFidelity ψ φ ≤ 1 := by
  have h1 : ‖inner ℂ ψ φ‖ ≤ 1 := by
    calc ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have h0 : 0 ≤ ‖inner ℂ ψ φ‖ := norm_nonneg _
  dsimp only [stateFidelity]
  nlinarith

theorem stateFidelity_map_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (ψ φ : H) : stateFidelity (U ψ) (U φ) = stateFidelity ψ φ := by
  simp only [stateFidelity, U.inner_map_map]

theorem buresAngle_eq_arccos_norm_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : buresAngle ψ φ = Real.arccos ‖inner ℂ ψ φ‖ := by
  rfl

theorem buresAngle_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : 0 ≤ buresAngle ψ φ :=
  Real.arccos_nonneg _

theorem buresAngle_le_pi_div_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : buresAngle ψ φ ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (norm_nonneg _)

theorem buresAngle_comm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : buresAngle ψ φ = buresAngle φ ψ := by
  simp only [buresAngle, norm_inner_symm]

theorem buresAngle_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ : H} (hψ : ‖ψ‖ = 1) : buresAngle ψ ψ = 0 := by
  rw [buresAngle, inner_self_eq_norm_sq_to_K, hψ]
  simp

theorem buresAngle_map_isometry {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : H →ₗᵢ[ℂ] H) (ψ φ : H) : buresAngle (U ψ) (U φ) = buresAngle ψ φ := by
  simp only [buresAngle, U.inner_map_map]

theorem cos_buresAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    Real.cos (buresAngle ψ φ) = ‖inner ℂ ψ φ‖ := by
  have hle : ‖inner ℂ ψ φ‖ ≤ 1 := by
    calc ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  rw [buresAngle, Real.cos_arccos (by linarith [norm_nonneg (inner ℂ ψ φ)]) hle]

theorem sin_buresAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ φ : H) : Real.sin (buresAngle ψ φ) = Real.sqrt (1 - ‖inner ℂ ψ φ‖ ^ 2) := by
  rw [buresAngle, Real.sin_arccos]

theorem cos_sq_buresAngle {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) :
    (Real.cos (buresAngle ψ φ)) ^ 2 = stateFidelity ψ φ := by
  rw [cos_buresAngle hψ hφ, stateFidelity]

/-- Monotonicity bridge for `iterFidelityLB`: if the Bures angle between unit vectors `ψ` and `φ`
is bounded by `∑_{j=1}^m arccos(√f_j)`, then `iterFidelityLB f m ≤ stateFidelity ψ φ`. -/
theorem iterFidelityLB_le_stateFidelity_of_buresAngle_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ψ φ : H} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {f : ℕ → ℝ} {m : ℕ}
    (hangle : buresAngle ψ φ ≤ ∑ j ∈ Finset.Icc 1 m, Real.arccos (Real.sqrt (f j))) :
    iterFidelityLB f m ≤ stateFidelity ψ φ := by
  have hmin :
      buresAngle ψ φ ≤ min (∑ j ∈ Finset.Icc 1 m, Real.arccos (Real.sqrt (f j))) (Real.pi / 2) :=
    le_min hangle (buresAngle_le_pi_div_two ψ φ)
  have hcos_nonneg :
      0 ≤ Real.cos (min (∑ j ∈ Finset.Icc 1 m, Real.arccos (Real.sqrt (f j))) (Real.pi / 2)) := by
    apply Real.cos_nonneg_of_mem_Icc
    refine ⟨?_, min_le_right _ _⟩
    linarith [buresAngle_nonneg ψ φ, Real.pi_pos]
  have hcos_le :
      Real.cos (min (∑ j ∈ Finset.Icc 1 m, Real.arccos (Real.sqrt (f j))) (Real.pi / 2)) ≤
        Real.cos (buresAngle ψ φ) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (buresAngle_nonneg ψ φ)
    · exact le_trans (min_le_right _ _) (by linarith [Real.pi_pos])
    · exact hmin
  rw [iterFidelityLB, ← cos_sq_buresAngle hψ hφ]
  exact pow_le_pow_left₀ hcos_nonneg hcos_le 2

theorem superposState_eq_smul_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ψ₀ ψᵢ : H) : superposState ψ₀ ψᵢ = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • (ψ₀ + ψᵢ) := by
  rfl

theorem norm_superposState {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ₀ ψᵢ : H} (h₀ : ‖ψ₀‖ = 1) (hᵢ : ‖ψᵢ‖ = 1) (horth : inner ℂ ψ₀ ψᵢ = 0) :
    ‖superposState ψ₀ ψᵢ‖ = 1 := by
  have hsq : ‖ψ₀ + ψᵢ‖ ^ 2 = 2 := by
    have hre : RCLike.re (inner ℂ ψ₀ ψᵢ) = 0 := by simp [horth]
    rw [@norm_add_sq ℂ, h₀, hᵢ, hre]
    norm_num
  have hnorm : ‖ψ₀ + ψᵢ‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (ψ₀ + ψᵢ)), hsq]
  rw [superposState, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), hnorm,
    inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num))]

/-- The subspace cost function `C_m(φ_m)` of Eq. (3) is nonnegative on orthonormal basis states. -/
theorem subspaceCost_nonneg {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 0 < d) {ψ : Fin d → H} (hψ : Orthonormal ℂ ψ)
    (U : P → H →ₗᵢ[ℂ] H) (T : H →ₗᵢ[ℂ] H) (φPrev φ : P) :
    0 ≤ subspaceCost hd ψ U T φPrev φ := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : ∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i))) ≤ (d : ℝ) := by
    calc ∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i)))
        ≤ ∑ _i : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            exact stateFidelity_le_one (by rw [(U φ).norm_map, hψ.1 i])
              (by rw [T.norm_map, (U φPrev).norm_map, hψ.1 i])
      _ = (d : ℝ) := by simp
  have h2 :
      ∑ i : Fin d with i.val ≠ 0,
          stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
            (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i)))) ≤ (d : ℝ) - 1 := by
    have hcard : (Finset.univ.filter (fun i : Fin d ↦ i.val ≠ 0)).card = d - 1 := by
      have hcompl :
          Finset.univ.filter (fun i : Fin d ↦ i.val ≠ 0) =
            Finset.univ.erase (⟨0, hd⟩ : Fin d) := by
        ext i
        simp [Fin.ext_iff]
      rw [hcompl, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    calc ∑ i : Fin d with i.val ≠ 0,
            stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
              (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i))))
        ≤ ∑ _i : Fin d with _i.val ≠ 0, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hne : (⟨0, hd⟩ : Fin d) ≠ i := by
              intro h; exact (Finset.mem_filter.mp hi).2 (by simpa [Fin.ext_iff] using h.symm)
            have hnorm := norm_superposState (hψ.1 ⟨0, hd⟩) (hψ.1 i) (hψ.2 hne)
            exact stateFidelity_le_one (by rw [(U φ).norm_map, hnorm])
              (by rw [T.norm_map, (U φPrev).norm_map, hnorm])
      _ = ((Finset.univ.filter (fun i : Fin d ↦ i.val ≠ 0)).card : ℝ) := by simp
      _ = (d : ℝ) - 1 := by rw [hcard, Nat.cast_sub hd, Nat.cast_one]
  rw [subspaceCost]
  have hsum :
      (∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i)))) +
      (∑ i : Fin d with i.val ≠ 0,
        stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
          (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i))))) ≤ 2 * (d : ℝ) - 1 := by linarith
  have hdiv :
      (1 / (2 * (d : ℝ) - 1)) *
        ((∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i)))) +
         (∑ i : Fin d with i.val ≠ 0,
           stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
             (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i)))))) ≤ 1 := by
    rw [one_div, inv_mul_le_iff₀ hd_pos, mul_one]
    exact hsum
  linarith

/-- The subspace cost function `C_m(φ_m)` of Eq. (3) is at most `1`. -/
theorem subspaceCost_le_one {H P : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (hd : 0 < d) (ψ : Fin d → H) (U : P → H →ₗᵢ[ℂ] H) (T : H →ₗᵢ[ℂ] H)
    (φPrev φ : P) :
    subspaceCost hd ψ U T φPrev φ ≤ 1 := by
  have hd_pos : (0 : ℝ) < 2 * (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have h1 : 0 ≤ ∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i))) :=
    Finset.sum_nonneg fun _ _ ↦ stateFidelity_nonneg _ _
  have h2 : 0 ≤ ∑ i : Fin d with i.val ≠ 0,
      stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
        (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i)))) :=
    Finset.sum_nonneg fun _ _ ↦ stateFidelity_nonneg _ _
  rw [subspaceCost]
  have hprod : 0 ≤ (1 / (2 * (d : ℝ) - 1)) *
      ((∑ i : Fin d, stateFidelity (U φ (ψ i)) (T (U φPrev (ψ i)))) +
       (∑ i : Fin d with i.val ≠ 0,
         stateFidelity (U φ (superposState (ψ ⟨0, hd⟩) (ψ i)))
           (T (U φPrev (superposState (ψ ⟨0, hd⟩) (ψ i)))))) := by
    positivity
  linarith

/-! ### QCQP and Semidefinite Relaxation (SDR) definitions (Section 3) -/

/-- The real Hilbert–Schmidt trace pairing `Re Tr(A B)` on complex matrices. For Hermitian
matrices `A` and `B`, `Tr(A B)` is real and equals `(hermInner A B : ℂ)`. -/
def hermInner {n : Type*} [Fintype n] (A B : Matrix n n ℂ) : ℝ :=
  (A * B).trace.re

/-- For Hermitian matrices `A` and `B`, `Tr(A B)` is real and equals `(hermInner A B : ℂ)`. -/
theorem trace_mul_eq_hermInner_of_isHermitian {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace = (hermInner A B : ℂ) := by
  apply Complex.ext
  · rfl
  · simp only [Complex.ofReal_im]
    have hstar : star (A * B).trace = (A * B).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq,
        Matrix.trace_mul_comm]
    have him : -((A * B).trace.im) = (A * B).trace.im := by
      simpa [Complex.star_def] using congrArg Complex.im hstar
    linarith

theorem hermInner_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hermInner A B = hermInner B A := by
  rw [hermInner, hermInner, Matrix.trace_mul_comm]

theorem hermInner_add_left {n : Type*} [Fintype n] (A₁ A₂ B : Matrix n n ℂ) :
    hermInner (A₁ + A₂) B = hermInner A₁ B + hermInner A₂ B := by
  simp only [hermInner, add_mul, Matrix.trace_add, Complex.add_re]

theorem hermInner_add_right {n : Type*} [Fintype n] (A B₁ B₂ : Matrix n n ℂ) :
    hermInner A (B₁ + B₂) = hermInner A B₁ + hermInner A B₂ := by
  simp only [hermInner, mul_add, Matrix.trace_add, Complex.add_re]

theorem hermInner_smul_real_left {n : Type*} [Fintype n] (r : ℝ) (A B : Matrix n n ℂ) :
    hermInner ((r : ℂ) • A) B = r * hermInner A B := by
  simp only [hermInner, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem hermInner_smul_real_right {n : Type*} [Fintype n] (r : ℝ) (A B : Matrix n n ℂ) :
    hermInner A ((r : ℂ) • B) = r * hermInner A B := by
  rw [hermInner_comm, hermInner_smul_real_left, hermInner_comm]

theorem hermInner_eq_trace_re {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hermInner A B = (A * B).trace.re := by
  rfl

theorem hermInner_zero_left {n : Type*} [Fintype n] (B : Matrix n n ℂ) :
    hermInner 0 B = 0 := by
  simp [hermInner]

theorem hermInner_zero_right {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    hermInner A 0 = 0 := by
  simp [hermInner]

theorem hermInner_sum_left {n ι : Type*} [Fintype n] (s : Finset ι)
    (A : ι → Matrix n n ℂ) (B : Matrix n n ℂ) :
    hermInner (∑ i ∈ s, A i) B = ∑ i ∈ s, hermInner (A i) B := by
  simp only [hermInner, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem hermInner_sum_right {n ι : Type*} [Fintype n] (s : Finset ι)
    (A : Matrix n n ℂ) (B : ι → Matrix n n ℂ) :
    hermInner A (∑ i ∈ s, B i) = ∑ i ∈ s, hermInner A (B i) := by
  simp only [hermInner, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem hermInner_neg_right {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hermInner A (-B) = -hermInner A B := by
  simp only [hermInner, mul_neg, Matrix.trace_neg, Complex.neg_re]

theorem hermInner_transpose_left {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    hermInner Aᵀ B = hermInner A Bᵀ := by
  rw [hermInner, hermInner]
  have h1 : (Aᵀ * B).trace = (A * Bᵀ).trace := by
    calc (Aᵀ * B).trace = ((Aᵀ * B)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Bᵀ * A).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = (A * Bᵀ).trace := Matrix.trace_mul_comm _ _
  rw [h1]

theorem hermInner_vecMulVec_self_star_right {n : Type*} [Fintype n]
    (v : n → ℂ) (M : Matrix n n ℂ) :
    hermInner (Matrix.vecMulVec v (star v)) M = (star v ⬝ᵥ (M *ᵥ v)).re := by
  rw [hermInner]
  congr 1
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem hermInner_nonneg_of_posSemidef {n : Type*} [Fintype n] {A B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ hermInner A B := by
  have h0 : (0 : ℂ) ≤ (A * B).trace := Matrix.PosSemidef.trace_mul_nonneg hA hB
  exact (Complex.le_def.mp h0).1

/-- The overlap vector `f ∈ ℂ^{d × d}` with entries `f_{ij} = ⟨Φᵢ | Ψⱼ⟩` (Section 3). -/
noncomputable def overlapVec {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (Φ Ψ : Fin d → H) : Fin d × Fin d → ℂ :=
  fun p ↦ inner ℂ (Φ p.1) (Ψ p.2)

theorem overlapVec_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {d : ℕ} (Φ Ψ : Fin d → H) (p : Fin d × Fin d) :
    overlapVec Φ Ψ p = inner ℂ (Φ p.1) (Ψ p.2) := by
  rfl

/-- The coefficient vector `w_{ij} = c_i c_j*` whose outer product gives the QCQP objective
matrix satisfying `f† C f = |⟨Φ | Ψ⟩|²`. -/
def objCoeffVec {d : ℕ} (c : Fin d → ℂ) : Fin d × Fin d → ℂ :=
  fun p ↦ c p.1 * star (c p.2)

theorem objCoeffVec_apply {d : ℕ} (c : Fin d → ℂ) (p : Fin d × Fin d) :
    objCoeffVec c p = c p.1 * star (c p.2) := by
  rfl

/-- The Hermitian positive-semidefinite objective matrix `C` with entries
`[C]_{ij, kq} = c_i c_j* c_k* c_q`, satisfying `f† C f = Tr[(f f†) C] = |⟨Φ | Ψ⟩|²` directly
for `f_{ij} = ⟨Φᵢ | Ψⱼ⟩`. Note that the source formula `[C]_{ij, kq} = c_i* c_j c_k c_q*`
(`objMatrixLiteral`) is the transpose of this matrix; under the minimal SDP constraints, both
yield the identical optimal value by transpose symmetry. -/
def objMatrix {d : ℕ} (c : Fin d → ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (objCoeffVec c) (star (objCoeffVec c))

/-- The literal source-paper formula `[C^{lit}]_{ij, kq} = c_i* c_j c_k c_q*` from Section 3
(`main.tex:160`), equal to `(objMatrix c)ᵀ`. -/
def objMatrixLiteral {d : ℕ} (c : Fin d → ℂ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ star (c p.1) * c p.2 * c q.1 * star (c q.2)

theorem objMatrix_apply {d : ℕ} (c : Fin d → ℂ) (p q : Fin d × Fin d) :
    objMatrix c p q = c p.1 * star (c p.2) * star (c q.1) * c q.2 := by
  simp only [objMatrix, Matrix.vecMulVec_apply, objCoeffVec, Pi.star_apply, star_mul', star_star]
  ring

theorem objMatrixLiteral_apply {d : ℕ} (c : Fin d → ℂ) (p q : Fin d × Fin d) :
    objMatrixLiteral c p q = star (c p.1) * c p.2 * c q.1 * star (c q.2) := by
  rfl

theorem objMatrix_eq_vecMulVec {d : ℕ} (c : Fin d → ℂ) :
    objMatrix c = Matrix.vecMulVec (objCoeffVec c) (star (objCoeffVec c)) := by
  rfl

theorem objMatrix_posSemidef {d : ℕ} (c : Fin d → ℂ) : (objMatrix c).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star (objCoeffVec c)

theorem objMatrixLiteral_eq_transpose {d : ℕ} (c : Fin d → ℂ) :
    objMatrixLiteral c = (objMatrix c)ᵀ := by
  ext p q
  simp only [objMatrixLiteral, Matrix.of_apply, Matrix.transpose_apply, objMatrix_apply]
  ring

theorem objMatrixLiteral_posSemidef {d : ℕ} (c : Fin d → ℂ) :
    (objMatrixLiteral c).PosSemidef := by
  have heq : objMatrixLiteral c =
      Matrix.vecMulVec (star (objCoeffVec c)) (star (star (objCoeffVec c))) := by
    ext p q
    simp only [objMatrixLiteral, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      objCoeffVec, star_mul', star_star]
    ring
  rw [heq]
  exact Matrix.posSemidef_vecMulVec_self_star (star (objCoeffVec c))

/-- Diagonal fidelity constraint matrix `C_α` (Eq. (8)): `1` at `(α,α),(α,α)` and `0` elsewhere. -/
def diagConstraintMatrix {d : ℕ} (α : Fin d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p = (α, α) ∧ q = (α, α) then 1 else 0

theorem diagConstraintMatrix_apply {d : ℕ} (α : Fin d) (p q : Fin d × Fin d) :
    diagConstraintMatrix α p q = if p = (α, α) ∧ q = (α, α) then 1 else 0 := by rfl

/-- Superposition fidelity constraint matrix `C_β⁺` (Eq. (9)): `1/4` on `{0, β}² × {0, β}²` and `0`
elsewhere. -/
noncomputable def superposConstraintMatrix {d : ℕ} (hd : 0 < d) (β : Fin d) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦
    if (p.1 = ⟨0, hd⟩ ∨ p.1 = β) ∧ (p.2 = ⟨0, hd⟩ ∨ p.2 = β) ∧
       (q.1 = ⟨0, hd⟩ ∨ q.1 = β) ∧ (q.2 = ⟨0, hd⟩ ∨ q.2 = β)
    then (1 / 4 : ℂ) else 0

theorem superposConstraintMatrix_apply {d : ℕ} (hd : 0 < d) (β : Fin d) (p q : Fin d × Fin d) :
    superposConstraintMatrix hd β p q =
      if (p.1 = ⟨0, hd⟩ ∨ p.1 = β) ∧ (p.2 = ⟨0, hd⟩ ∨ p.2 = β) ∧
         (q.1 = ⟨0, hd⟩ ∨ q.1 = β) ∧ (q.2 = ⟨0, hd⟩ ∨ q.2 = β)
      then (1 / 4 : ℂ) else 0 := by rfl

/-- Normalization constraint matrix `C_γ^{Nor}` (Eq. (10)): `δ_{ij, kq}` when `j = q = γ`, else
`0`. -/
def normConstraintMatrix {d : ℕ} (γ : Fin d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun p q ↦ if p = q ∧ p.2 = γ then 1 else 0

theorem normConstraintMatrix_apply {d : ℕ} (γ : Fin d) (p q : Fin d × Fin d) :
    normConstraintMatrix γ p q = if p = q ∧ p.2 = γ then 1 else 0 := by rfl

/-- Helper coefficient vector for an additional two-state superposition
`|Ψ_α^{a}⟩ = a₀ |Ψ₀⟩ + a₁ |Ψ_α⟩` (Eq. (13)–(14)). -/
def generalSuperposCoeff {d : ℕ} (hd : 0 < d) (α : Fin d) (a₀ a₁ : ℂ) (i : Fin d) : ℂ :=
  if i = ⟨0, hd⟩ then a₀ else if i = α then a₁ else 0

theorem generalSuperposCoeff_apply {d : ℕ} (hd : 0 < d) (α : Fin d) (a₀ a₁ : ℂ) (i : Fin d) :
    generalSuperposCoeff hd α a₀ a₁ i = if i = ⟨0, hd⟩ then a₀ else if i = α then a₁ else 0 := by
  rfl

/-- Additional superposition constraint matrix `C_α^{a}` (Eq. (14)) for
`|Ψ_α^{a}⟩ = a₀ |Ψ₀⟩ + a₁ |Ψ_α⟩`, with the repaired conjugation matching `f† C_α^{a} f =
|⟨Φ_α^{a} | Ψ_α^{a}⟩|²`. -/
def generalSuperposConstraintMatrix {d : ℕ} (hd : 0 < d) (α : Fin d) (a₀ a₁ : ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  objMatrix (generalSuperposCoeff hd α a₀ a₁)

theorem generalSuperposConstraintMatrix_eq_objMatrix {d : ℕ} (hd : 0 < d) (α : Fin d) (a₀ a₁ : ℂ) :
    generalSuperposConstraintMatrix hd α a₀ a₁ = objMatrix (generalSuperposCoeff hd α a₀ a₁) := by
  rfl

theorem superposConstraintMatrix_eq_objMatrix {d : ℕ} (hd : 0 < d) (β : Fin d) :
    superposConstraintMatrix hd β =
      objMatrix (generalSuperposCoeff hd β
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by
  ext p q
  simp only [superposConstraintMatrix, Matrix.of_apply, objMatrix_apply, generalSuperposCoeff]
  have hsqrt_sq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
    field_simp [hne2]
    norm_cast
    linarith
  have hstar : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by simp
  have hcond : ∀ x : Fin d,
      (if x = ⟨0, hd⟩ then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
       else if x = β then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0) =
      if x = ⟨0, hd⟩ ∨ x = β then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0 := by
    intro x
    by_cases h1 : x = ⟨0, hd⟩ <;> by_cases h2 : x = β <;> simp [h1, h2]
  simp_rw [hcond]
  by_cases hp1 : p.1 = ⟨0, hd⟩ ∨ p.1 = β <;>
  by_cases hp2 : p.2 = ⟨0, hd⟩ ∨ p.2 = β <;>
  by_cases hq1 : q.1 = ⟨0, hd⟩ ∨ q.1 = β <;>
  by_cases hq2 : q.2 = ⟨0, hd⟩ ∨ q.2 = β <;>
  simp only [hp1, hp2, hq1, hq2, and_self, ite_true, ite_false, and_false, false_and,
    hstar, mul_zero, zero_mul, star_zero]
  symm
  calc ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) *
          ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      = (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) *
          (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)) := by ring
    _ = (1 / 2 : ℂ) * (1 / 2 : ℂ) := by rw [hsqrt_sq]
    _ = (1 / 4 : ℂ) := by norm_num

theorem diagConstraintMatrix_isHermitian {d : ℕ} (α : Fin d) :
    (diagConstraintMatrix α).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, diagConstraintMatrix, Matrix.of_apply, apply_ite star,
    star_one, star_zero]
  exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem superposConstraintMatrix_isHermitian {d : ℕ} (hd : 0 < d) (β : Fin d) :
    (superposConstraintMatrix hd β).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, superposConstraintMatrix, Matrix.of_apply, apply_ite star,
    star_zero]
  exact ite_congr (propext ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩⟩) (fun _ ↦ by norm_num) (fun _ ↦ rfl)

theorem normConstraintMatrix_isHermitian {d : ℕ} (γ : Fin d) :
    (normConstraintMatrix γ).IsHermitian := by
  ext p q
  simp only [Matrix.conjTranspose_apply, normConstraintMatrix, Matrix.of_apply, apply_ite star,
    star_one, star_zero]
  exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem diagConstraintMatrix_transpose {d : ℕ} (α : Fin d) :
    (diagConstraintMatrix α)ᵀ = diagConstraintMatrix α := by
  ext p q
  simp only [Matrix.transpose_apply, diagConstraintMatrix, Matrix.of_apply]
  exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem superposConstraintMatrix_transpose {d : ℕ} (hd : 0 < d) (β : Fin d) :
    (superposConstraintMatrix hd β)ᵀ = superposConstraintMatrix hd β := by
  ext p q
  simp only [Matrix.transpose_apply, superposConstraintMatrix, Matrix.of_apply]
  exact ite_congr (propext ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h3, h4, h1, h2⟩⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem normConstraintMatrix_transpose {d : ℕ} (γ : Fin d) :
    (normConstraintMatrix γ)ᵀ = normConstraintMatrix γ := by
  ext p q
  simp only [Matrix.transpose_apply, normConstraintMatrix, Matrix.of_apply]
  exact ite_congr (propext ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h1 ▸ h2⟩⟩)
    (fun _ ↦ rfl) (fun _ ↦ rfl)

theorem trace_mul_diagConstraintMatrix {d : ℕ}
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (α : Fin d) :
    (F * diagConstraintMatrix α).trace = F (α, α) (α, α) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, diagConstraintMatrix, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (α, α)]
  · rw [Finset.sum_eq_single (α, α)]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem hermInner_diagConstraintMatrix {d : ℕ}
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (α : Fin d) :
    hermInner F (diagConstraintMatrix α) = (F (α, α) (α, α)).re := by
  rw [hermInner, trace_mul_diagConstraintMatrix]

theorem trace_mul_normConstraintMatrix {d : ℕ}
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (γ : Fin d) :
    (F * normConstraintMatrix γ).trace = ∑ i : Fin d, F (i, γ) (i, γ) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, normConstraintMatrix, Matrix.of_apply, mul_ite,
    mul_one, mul_zero]
  calc ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (if q = p ∧ q.2 = γ then F p q else 0)
      = ∑ p : Fin d × Fin d, (if p.2 = γ then F p p else 0) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.sum_eq_single p]
          · simp
          · intro q _ hq; simp [hq]
          · intro h; exact absurd (Finset.mem_univ _) h
    _ = ∑ i : Fin d, ∑ j : Fin d, (if j = γ then F (i, j) (i, j) else 0) :=
          Fintype.sum_prod_type _
    _ = ∑ i : Fin d, F (i, γ) (i, γ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp

theorem hermInner_normConstraintMatrix {d : ℕ}
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (γ : Fin d) :
    hermInner F (normConstraintMatrix γ) = ∑ i : Fin d, (F (i, γ) (i, γ)).re := by
  rw [hermInner, trace_mul_normConstraintMatrix, Complex.re_sum]

theorem trace_mul_superposConstraintMatrix {d : ℕ} (hd : 0 < d)
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (β : Fin d) :
    (F * superposConstraintMatrix hd β).trace =
      (1 / 4 : ℂ) *
        ∑ p ∈ ({(⟨0, hd⟩, ⟨0, hd⟩), (⟨0, hd⟩, β), (β, ⟨0, hd⟩), (β, β)} :
            Finset (Fin d × Fin d)),
          ∑ q ∈ ({(⟨0, hd⟩, ⟨0, hd⟩), (⟨0, hd⟩, β), (β, ⟨0, hd⟩), (β, β)} :
            Finset (Fin d × Fin d)), F p q := by
  let S : Finset (Fin d × Fin d) :=
    {(⟨0, hd⟩, ⟨0, hd⟩), (⟨0, hd⟩, β), (β, ⟨0, hd⟩), (β, β)}
  have hmem : ∀ p : Fin d × Fin d,
      p ∈ S ↔ (p.1 = ⟨0, hd⟩ ∨ p.1 = β) ∧ (p.2 = ⟨0, hd⟩ ∨ p.2 = β) := by
    intro ⟨a, b⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    tauto
  rw [Matrix.trace, Finset.mul_sum]
  simp only [Matrix.diag_apply]
  have hrew : ∀ p : Fin d × Fin d,
      (∑ q : Fin d × Fin d, F p q * superposConstraintMatrix hd β q p) =
        if p ∈ S then (1 / 4 : ℂ) * ∑ q ∈ S, F p q else 0 := by
    intro p
    by_cases hp : p ∈ S
    · simp only [hp, ite_true, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hp' := (hmem p).mp hp
        have hq' := (hmem q).mp hq
        simp only [superposConstraintMatrix, Matrix.of_apply, hp', hq', and_self, ite_true]
        ring
      · intro q _ hq
        have hq' : ¬((q.1 = ⟨0, hd⟩ ∨ q.1 = β) ∧ (q.2 = ⟨0, hd⟩ ∨ q.2 = β)) :=
          fun h ↦ hq ((hmem q).mpr h)
        have hcond : ¬((q.1 = ⟨0, hd⟩ ∨ q.1 = β) ∧ (q.2 = ⟨0, hd⟩ ∨ q.2 = β) ∧
            (p.1 = ⟨0, hd⟩ ∨ p.1 = β) ∧ (p.2 = ⟨0, hd⟩ ∨ p.2 = β)) :=
          fun h ↦ hq' ⟨h.1, h.2.1⟩
        simp only [superposConstraintMatrix, Matrix.of_apply, hcond, ite_false, mul_zero]
    · simp only [hp, ite_false]
      apply Finset.sum_eq_zero
      intro q _
      have hp' : ¬((p.1 = ⟨0, hd⟩ ∨ p.1 = β) ∧ (p.2 = ⟨0, hd⟩ ∨ p.2 = β)) :=
        fun h ↦ hp ((hmem p).mpr h)
      have hcond : ¬((q.1 = ⟨0, hd⟩ ∨ q.1 = β) ∧ (q.2 = ⟨0, hd⟩ ∨ q.2 = β) ∧
          (p.1 = ⟨0, hd⟩ ∨ p.1 = β) ∧ (p.2 = ⟨0, hd⟩ ∨ p.2 = β)) :=
        fun h ↦ hp' ⟨h.2.2.1, h.2.2.2⟩
      simp only [superposConstraintMatrix, Matrix.of_apply, hcond, ite_false, mul_zero]
  simp_rw [Matrix.mul_apply, hrew]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

/-- Primal feasibility for the semidefinite relaxation Eq. (11) (`eq:sdr`). -/
structure IsSdpFeasible {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop where
  /-- `F ⪰ 0` (positive semidefinite). -/
  posSemidef : F.PosSemidef
  /-- `F_α ≤ Tr[F C_α]` for `α = 0, ..., d - 1`. -/
  diag_lower : ∀ α : Fin d, Fdiag α ≤ hermInner F (diagConstraintMatrix α)
  /-- `Tr[F C_α] ≤ 1` for `α = 0, ..., d - 1`. -/
  diag_upper : ∀ α : Fin d, hermInner F (diagConstraintMatrix α) ≤ 1
  /-- `F_β⁺ ≤ Tr[F C_β⁺]` for `β = 1, ..., d - 1`. -/
  sup_lower : ∀ β : Fin d, β.val ≠ 0 → Fsup β ≤ hermInner F (superposConstraintMatrix hd β)
  /-- `Tr[F C_β⁺] ≤ 1` for `β = 1, ..., d - 1`. -/
  sup_upper : ∀ β : Fin d, β.val ≠ 0 → hermInner F (superposConstraintMatrix hd β) ≤ 1
  /-- `Tr[F C_γ^{Nor}] ≤ 1` for `γ = 0, ..., d - 1`. -/
  norm_upper : ∀ γ : Fin d, hermInner F (normConstraintMatrix γ) ≤ 1

/-- Strict (Slater) primal feasibility for the semidefinite relaxation Eq. (11) (`eq:sdr`):
`F ≻ 0` and every linear inequality holds strictly. -/
structure IsSdpStrictlyFeasible {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : Prop where
  /-- `F ≻ 0` (strictly positive definite). -/
  posDef : F.PosDef
  /-- `F_α < Tr[F C_α]` for `α = 0, ..., d - 1`. -/
  diag_lower : ∀ α : Fin d, Fdiag α < hermInner F (diagConstraintMatrix α)
  /-- `Tr[F C_α] < 1` for `α = 0, ..., d - 1`. -/
  diag_upper : ∀ α : Fin d, hermInner F (diagConstraintMatrix α) < 1
  /-- `F_β⁺ < Tr[F C_β⁺]` for `β = 1, ..., d - 1`. -/
  sup_lower : ∀ β : Fin d, β.val ≠ 0 → Fsup β < hermInner F (superposConstraintMatrix hd β)
  /-- `Tr[F C_β⁺] < 1` for `β = 1, ..., d - 1`. -/
  sup_upper : ∀ β : Fin d, β.val ≠ 0 → hermInner F (superposConstraintMatrix hd β) < 1
  /-- `Tr[F C_γ^{Nor}] < 1` for `γ = 0, ..., d - 1`. -/
  norm_upper : ∀ γ : Fin d, hermInner F (normConstraintMatrix γ) < 1

/-- Every strictly feasible matrix is primal feasible. -/
theorem IsSdpStrictlyFeasible.toIsSdpFeasible {d : ℕ} {hd : 0 < d} {Fdiag Fsup : Fin d → ℝ}
    {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (h : IsSdpStrictlyFeasible hd Fdiag Fsup F) : IsSdpFeasible hd Fdiag Fsup F where
  posSemidef := h.posDef.posSemidef
  diag_lower α := le_of_lt (h.diag_lower α)
  diag_upper α := le_of_lt (h.diag_upper α)
  sup_lower β hβ := le_of_lt (h.sup_lower β hβ)
  sup_upper β hβ := le_of_lt (h.sup_upper β hβ)
  norm_upper γ := le_of_lt (h.norm_upper γ)

/-- Dual Lagrange multipliers for the semidefinite relaxation Eq. (11) (`eq:sdr`). -/
@[ext]
structure SdpDualVars (d : ℕ) where
  /-- Multipliers `λ_α⁻ ≥ 0` for `F_α ≤ Tr[F C_α]`. -/
  lamLower : Fin d → ℝ
  /-- Multipliers `λ_α⁺ ≥ 0` for `Tr[F C_α] ≤ 1`. -/
  lamUpper : Fin d → ℝ
  /-- Multipliers `μ_β⁻ ≥ 0` for `F_β⁺ ≤ Tr[F C_β⁺]` (`β ≥ 1`). -/
  muLower : Fin d → ℝ
  /-- Multipliers `μ_β⁺ ≥ 0` for `Tr[F C_β⁺] ≤ 1` (`β ≥ 1`). -/
  muUpper : Fin d → ℝ
  /-- Multipliers `ν_γ ≥ 0` for `Tr[F C_γ^{Nor}] ≤ 1`. -/
  nu : Fin d → ℝ

/-- Dual slack matrix `S(y) = C + ∑ (λ_α⁺ - λ_α⁻) C_α + ∑ (μ_β⁺ - μ_β⁻) C_β⁺ + ∑ ν_γ C_γ^{Nor}`
associated to the Lagrangian dual of Eq. (11). -/
noncomputable def sdpDualSlack {d : ℕ} (hd : 0 < d) (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (y : SdpDualVars d) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  C +
    (∑ α : Fin d, ((y.lamUpper α - y.lamLower α : ℝ) : ℂ) • diagConstraintMatrix α) +
    (∑ β : Fin d with β.val ≠ 0,
      ((y.muUpper β - y.muLower β : ℝ) : ℂ) • superposConstraintMatrix hd β) +
    (∑ γ : Fin d, ((y.nu γ : ℝ) : ℂ) • normConstraintMatrix γ)

/-- Dual feasibility for the Lagrangian dual of the SDR Eq. (11) (`eq:sdr`). -/
structure IsSdpDualFeasible {d : ℕ} (hd : 0 < d)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (y : SdpDualVars d) : Prop where
  /-- `λ_α⁻ ≥ 0`. -/
  lamLower_nonneg : ∀ α : Fin d, 0 ≤ y.lamLower α
  /-- `λ_α⁺ ≥ 0`. -/
  lamUpper_nonneg : ∀ α : Fin d, 0 ≤ y.lamUpper α
  /-- `μ_β⁻ ≥ 0` for `β ≥ 1`. -/
  muLower_nonneg : ∀ β : Fin d, β.val ≠ 0 → 0 ≤ y.muLower β
  /-- `μ_β⁺ ≥ 0` for `β ≥ 1`. -/
  muUpper_nonneg : ∀ β : Fin d, β.val ≠ 0 → 0 ≤ y.muUpper β
  /-- `ν_γ ≥ 0`. -/
  nu_nonneg : ∀ γ : Fin d, 0 ≤ y.nu γ
  /-- Dual LMI `S(y) ⪰ 0`. -/
  slack_posSemidef : (sdpDualSlack hd C y).PosSemidef

/-- Dual objective value for the Lagrangian dual of Eq. (11) (`eq:sdr`). -/
def sdpDualObj {d : ℕ} (_hd : 0 < d) (Fdiag Fsup : Fin d → ℝ) (y : SdpDualVars d) : ℝ :=
  (∑ α : Fin d, (y.lamLower α * Fdiag α - y.lamUpper α)) +
    (∑ β : Fin d with β.val ≠ 0, (y.muLower β * Fsup β - y.muUpper β)) -
    (∑ γ : Fin d, y.nu γ)

/-- Optimal primal value `p* = inf { Re Tr[F C] | F feasible }` of Eq. (11) (`eq:sdr`). -/
noncomputable def sdpPrimalOpt {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  sInf { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C }

/-- Optimal dual value `d* = sup { sdpDualObj y | y dual feasible }` of Eq. (11) (`eq:sdr`). -/
noncomputable def sdpDualOpt {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) : ℝ :=
  sSup { v : ℝ | ∃ y, IsSdpDualFeasible hd C y ∧ v = sdpDualObj hd Fdiag Fsup y }

theorem sdpDualSlack_eq {d : ℕ} (hd : 0 < d) (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (y : SdpDualVars d) :
    sdpDualSlack hd C y =
      C +
        (∑ α : Fin d, ((y.lamUpper α - y.lamLower α : ℝ) : ℂ) • diagConstraintMatrix α) +
        (∑ β : Fin d with β.val ≠ 0,
          ((y.muUpper β - y.muLower β : ℝ) : ℂ) • superposConstraintMatrix hd β) +
        (∑ γ : Fin d, ((y.nu γ : ℝ) : ℂ) • normConstraintMatrix γ) := by rfl

theorem sdpDualObj_eq {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ) (y : SdpDualVars d) :
    sdpDualObj hd Fdiag Fsup y =
      (∑ α : Fin d, (y.lamLower α * Fdiag α - y.lamUpper α)) +
        (∑ β : Fin d with β.val ≠ 0, (y.muLower β * Fsup β - y.muUpper β)) -
        (∑ γ : Fin d, y.nu γ) := by rfl

theorem sdpPrimalOpt_eq_sInf {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    sdpPrimalOpt hd Fdiag Fsup C =
      sInf { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C } := by
  rfl

theorem sdpDualOpt_eq_sSup {d : ℕ} (hd : 0 < d) (Fdiag Fsup : Fin d → ℝ)
    (C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    sdpDualOpt hd Fdiag Fsup C =
      sSup { v : ℝ | ∃ y, IsSdpDualFeasible hd C y ∧ v = sdpDualObj hd Fdiag Fsup y } := by
  rfl

theorem sdpPrimalOpt_le_of_feasible {d : ℕ} {hd : 0 < d} {Fdiag Fsup : Fin d → ℝ}
    {C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hbdd : BddBelow { v : ℝ | ∃ F, IsSdpFeasible hd Fdiag Fsup F ∧ v = hermInner F C })
    {F : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ} (hF : IsSdpFeasible hd Fdiag Fsup F) :
    sdpPrimalOpt hd Fdiag Fsup C ≤ hermInner F C := by
  exact csInf_le hbdd ⟨F, hF, rfl⟩

theorem le_sdpDualOpt_of_feasible {d : ℕ} {hd : 0 < d} {Fdiag Fsup : Fin d → ℝ}
    {C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hbdd : BddAbove { v : ℝ | ∃ y, IsSdpDualFeasible hd C y ∧ v = sdpDualObj hd Fdiag Fsup y })
    {y : SdpDualVars d} (hy : IsSdpDualFeasible hd C y) :
    sdpDualObj hd Fdiag Fsup y ≤ sdpDualOpt hd Fdiag Fsup C := by
  exact le_csSup hbdd ⟨y, hy, rfl⟩

end Papers.arxiv_2509_06360
