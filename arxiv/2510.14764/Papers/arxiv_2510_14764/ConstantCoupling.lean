module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Quantum
   Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
   Time-dependent Interaction Strength", arXiv:2510.14764 (v1),
   https://arxiv.org/abs/2510.14764. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14764.ModelDefs
public import Papers.arxiv_2510_14764.NParticleAnsatz
public import PaperLib.Algebra.QuantumGroup.XXXQKZEquations

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Constant-Coupling Specialization and Algebraic Bethe Ansatz Reduction

Formalization of Section 2.5 (`arXiv:2510.14764v1`, lines 377-412, plus `eq:1conststrength` L201)
under standard Lean axioms: constant $S$-matrices (`eq:smatlrconst` L395, `eq:rel3Nc` L399),
plane-wave ansatz & time-independent Schrodinger equation (L382, `eq:senpti` L387, `eq:eigen`
L389), and transport operators & algebraic Bethe ansatz diagonalization (`eq:eigenconst` L404,
`eq:transportopconst` L407, L409, L411).

## Formalization notes

- L382 prints $e^{-i k_j z_j}$ for left movers instead of $e^{-i k_l \bar{z}_l}$
  (`eq:1conststrength` L201).
- `eq:eigen` L389 prints $E = \sum_{j > N_L} k_j - \sum_{l \le N_L} k_l$ instead of
  $\sum_{j=1}^N k_j$ (`constEnergy_literal_counterexample`).
- `eq:eigenconst` L404 prints $e^{+i k_j L}$ on right movers instead of $e^{-i k_j L}$
  (`constTransportOp_eigen_literal_counterexample`, `constTransportOp_eigen_of_diffEq`).
- `eq:transportopconst` L407 switches chirality ordering to $1\dots N_R$ right movers vs.
  $1\dots N_L$ left movers in L339/L369/L439; we preserve $1\dots N_L$ left movers throughout.
- `eq:senpti` L387 prints $+g$ instead of $+2g$ (`constPlaneWave_jumpResidual_two_iff`).
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators Topology

section ConstantSMatrices

/-- Constant-coupling parameter $f = \frac{1}{2g_0}(1 - \frac{3}{4}g_0^2)$ (`eq:smatlrconst`). -/
noncomputable def constCouplingParam (g₀ : ℂ) : ℂ := (1 - 3 * g₀ ^ 2 / 4) / (2 * g₀)

lemma constCouplingParam_def (g₀ : ℂ) :
    constCouplingParam g₀ = (1 - 3 * g₀ ^ 2 / 4) / (2 * g₀) := by rfl

/-- Specialization of `gnCouplingParam` to a constant coupling `fun _ ↦ g₀`. -/
@[simp] theorem gnCouplingParam_const (g₀ : ℂ) (x : ℝ) :
    gnCouplingParam (fun _ ↦ g₀) x = constCouplingParam g₀ := by
  rw [gnCouplingParam_def, constCouplingParam_def]

/-- Constant-coupling scalar phase factor $e^{i\phi}$ (`eq:smatlrconst`, L395). -/
noncomputable def constPhaseFactor (g₀ : ℂ) : ℂ :=
  (2 * Complex.I * g₀ - 1 + 3 * g₀ ^ 2 / 4) / (Complex.I * g₀ - (1 + 3 * g₀ ^ 2 / 4))

lemma constPhaseFactor_def (g₀ : ℂ) :
    constPhaseFactor g₀ =
      (2 * Complex.I * g₀ - 1 + 3 * g₀ ^ 2 / 4) / (Complex.I * g₀ - (1 + 3 * g₀ ^ 2 / 4)) := by
  rfl

/-- Specialization of `gnPhaseFactor` to a constant coupling `fun _ ↦ g₀`. -/
@[simp] theorem gnPhaseFactor_const (g₀ : ℂ) (x : ℝ) :
    gnPhaseFactor (fun _ ↦ g₀) x = constPhaseFactor g₀ := by
  rw [gnPhaseFactor_def, constPhaseFactor_def]

/-- Cayley rationalization of `constPhaseFactor g₀` away from poles. -/
theorem constPhaseFactor_eq_cayley {g₀ : ℂ} (h1 : 2 + Complex.I * g₀ ≠ 0)
    (h2 : 2 - 3 * Complex.I * g₀ ≠ 0) :
    constPhaseFactor g₀ = (2 - Complex.I * g₀) / (2 + Complex.I * g₀) := by
  rw [← gnPhaseFactor_const g₀ 0]
  exact gnPhaseFactor_eq_cayley (g := fun _ ↦ g₀) (x := 0) h1 h2

/-- Unit modulus of `constPhaseFactor` for every real coupling `g₀ : ℝ`. -/
theorem norm_constPhaseFactor_real (g₀ : ℝ) : ‖constPhaseFactor (g₀ : ℂ)‖ = 1 := by
  rw [← gnPhaseFactor_const (g₀ : ℂ) 0]
  exact norm_gnPhaseFactor_real (fun _ ↦ g₀) 0

/-- Constant-coupling opposite-chirality $S$-matrix $S^{jk}$ (`eq:smatlrconst`, L395). -/
noncomputable def constSMatrix {N : ℕ} (g₀ : ℂ) (j k : Fin N) : Module.End ℂ (QubitSpace N) :=
  constPhaseFactor g₀ • ((Complex.I * constCouplingParam g₀ + 1)⁻¹ •
    ((Complex.I * constCouplingParam g₀) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp j k))

lemma constSMatrix_def {N : ℕ} (g₀ : ℂ) (j k : Fin N) :
    constSMatrix g₀ j k = constPhaseFactor g₀ • ((Complex.I * constCouplingParam g₀ + 1)⁻¹ •
      ((Complex.I * constCouplingParam g₀) • (1 : Module.End ℂ (QubitSpace N)) +
        siteSwapOp j k)) := by rfl

/-- Specialization of `gnSMatrix` to a constant coupling `fun _ ↦ g₀`. -/
@[simp] theorem gnSMatrix_const {N : ℕ} (g₀ : ℂ) (zR zL : ℝ) (j k : Fin N) :
    gnSMatrix (fun _ ↦ g₀) zR zL j k = constSMatrix g₀ j k := by
  rw [gnSMatrix_def, constSMatrix_def, gnPhaseFactor_const, gnCouplingParam_const]

/-- Index symmetry of `constSMatrix`. -/
theorem constSMatrix_comm_indices {N : ℕ} (g₀ : ℂ) (j k : Fin N) :
    constSMatrix g₀ j k = constSMatrix g₀ k j := by
  simp only [constSMatrix_def, siteSwapOp_comm_indices]

/-- Cayley identification of `constSMatrix g₀ j k` for $j \ne k$ away from poles. -/
theorem constSMatrix_eq_cayleyExchangeOp {N : ℕ} {g₀ : ℂ} {j k : Fin N} (hjk : j ≠ k)
    (hg0 : g₀ ≠ 0) (hg1 : 2 + Complex.I * g₀ ≠ 0) (hg2 : 2 - 3 * Complex.I * g₀ ≠ 0)
    (hg3 : 2 - Complex.I * g₀ ≠ 0) : constSMatrix g₀ j k = cayleyExchangeOp g₀ j k := by
  rw [← gnSMatrix_const g₀ 0 0 j k]
  exact gnSMatrix_eq_cayleyExchangeOp (g := fun _ ↦ g₀) (zR := 0) (zL := 0) hjk hg0 hg1 hg2 hg3

/-- Inverse constant-coupling opposite-chirality $S$-matrix $(S^{kj})^{-1}$. -/
noncomputable def constSMatrixInv {N : ℕ} (g₀ : ℂ) (j k : Fin N) : Module.End ℂ (QubitSpace N) :=
  (constPhaseFactor g₀)⁻¹ • ((1 - Complex.I * constCouplingParam g₀)⁻¹ •
    ((-Complex.I * constCouplingParam g₀) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp j k))

lemma constSMatrixInv_def {N : ℕ} (g₀ : ℂ) (j k : Fin N) :
    constSMatrixInv g₀ j k = (constPhaseFactor g₀)⁻¹ • ((1 - Complex.I * constCouplingParam g₀)⁻¹ •
      ((-Complex.I * constCouplingParam g₀) • (1 : Module.End ℂ (QubitSpace N)) +
        siteSwapOp j k)) := by rfl

/-- Specialization of `gnSMatrixInv` to a constant coupling `fun _ ↦ g₀`. -/
@[simp] theorem gnSMatrixInv_const {N : ℕ} (g₀ : ℂ) (zL zR : ℝ) (j k : Fin N) :
    gnSMatrixInv (fun _ ↦ g₀) zL zR j k = constSMatrixInv g₀ j k := by
  rw [gnSMatrixInv_def, constSMatrixInv_def, gnPhaseFactor_const, gnCouplingParam_const]

/-- XXX $R$-matrix identification $S^{jk} = e^{i\phi} R_{jk}(f, i)$ (all $g_0 \in \mathbb{C}$). -/
theorem constSMatrix_eq_xxxRMatrix {N : ℕ} (g₀ : ℂ) (j k : Fin N) :
    constSMatrix g₀ j k =
      constPhaseFactor g₀ • xxxRMatrix (constCouplingParam g₀) Complex.I j k := by
  have hinv : (constCouplingParam g₀ - Complex.I)⁻¹ =
      (Complex.I * constCouplingParam g₀ + 1)⁻¹ * Complex.I := by
    calc (constCouplingParam g₀ - Complex.I)⁻¹
        = ((constCouplingParam g₀ - Complex.I)⁻¹ * Complex.I⁻¹) * Complex.I := by
            rw [mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
      _ = ((constCouplingParam g₀ - Complex.I) * Complex.I)⁻¹ * Complex.I := by rw [← mul_inv]
      _ = (Complex.I * constCouplingParam g₀ + 1)⁻¹ * Complex.I := by
            rw [show (constCouplingParam g₀ - Complex.I) * Complex.I =
              Complex.I * constCouplingParam g₀ + 1 by ring_nf; rw [Complex.I_sq]; ring]
  rw [constSMatrix_def, xxxRMatrix_def, xxxRPoly_def, hinv]; congr 1
  ext ψ x
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_eq_id,
    LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- XXX $R$-matrix identification $(S^{kj})^{-1} = e^{-i\phi} R_{jk}(-f, i)$ (all $g_0$). -/
theorem constSMatrixInv_eq_xxxRMatrix {N : ℕ} (g₀ : ℂ) (j k : Fin N) :
    constSMatrixInv g₀ j k =
      (constPhaseFactor g₀)⁻¹ • xxxRMatrix (-constCouplingParam g₀) Complex.I j k := by
  have hinv : (-constCouplingParam g₀ - Complex.I)⁻¹ =
      (1 - Complex.I * constCouplingParam g₀)⁻¹ * Complex.I := by
    calc (-constCouplingParam g₀ - Complex.I)⁻¹
        = ((-constCouplingParam g₀ - Complex.I)⁻¹ * Complex.I⁻¹) * Complex.I := by
            rw [mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
      _ = ((-constCouplingParam g₀ - Complex.I) * Complex.I)⁻¹ * Complex.I := by rw [← mul_inv]
      _ = (1 - Complex.I * constCouplingParam g₀)⁻¹ * Complex.I := by
            rw [show (-constCouplingParam g₀ - Complex.I) * Complex.I =
              1 - Complex.I * constCouplingParam g₀ by ring_nf; rw [Complex.I_sq]; ring]
  rw [constSMatrixInv_def, xxxRMatrix_def, xxxRPoly_def, hinv]; congr 1
  ext ψ x
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_eq_id,
    LinearMap.id_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- Two-sided inverse laws between `constSMatrix` and `constSMatrixInv` away from poles. -/
theorem constSMatrix_mul_constSMatrixInv {N : ℕ} {g₀ : ℂ} (j k : Fin N)
    (hω : constPhaseFactor g₀ ≠ 0) (h1 : Complex.I * constCouplingParam g₀ + 1 ≠ 0)
    (h2 : 1 - Complex.I * constCouplingParam g₀ ≠ 0) :
    constSMatrix g₀ j k * constSMatrixInv g₀ k j = 1 ∧
      constSMatrixInv g₀ k j * constSMatrix g₀ j k = 1 := by
  have hω' : gnPhaseFactor (fun _ ↦ g₀) (0 - 0) ≠ 0 := by rwa [gnPhaseFactor_const]
  have h1' : Complex.I * gnCouplingParam (fun _ ↦ g₀) (0 - 0) + 1 ≠ 0 := by
    rwa [gnCouplingParam_const]
  have h2' : 1 - Complex.I * gnCouplingParam (fun _ ↦ g₀) (0 - 0) ≠ 0 := by
    rwa [gnCouplingParam_const]
  simpa only [gnSMatrix_const, gnSMatrixInv_const] using
    gnSMatrix_mul_gnSMatrixInv (g := fun _ ↦ g₀) (zR := 0) (zL := 0) j k hω' h1' h2'

/-- Unified constant-coupling $N$-particle pairwise $S$-matrix (`eq:rel1Nc`, `eq:rel3Nc`). -/
noncomputable def constNSMatrix {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (j k : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  if N_L ≤ j.1 ∧ k.1 < N_L then constSMatrix g₀ j k
  else if j.1 < N_L ∧ N_L ≤ k.1 then constSMatrixInv g₀ j k else siteSwapOp j k

lemma constNSMatrix_def {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (j k : Fin N) :
    constNSMatrix g₀ N_L j k = if N_L ≤ j.1 ∧ k.1 < N_L then constSMatrix g₀ j k
      else if j.1 < N_L ∧ N_L ≤ k.1 then constSMatrixInv g₀ j k else siteSwapOp j k := by rfl

/-- Specialization of `nSMatrix` to constant coupling `fun _ ↦ g₀` and $\alpha = 0$. -/
@[simp] theorem nSMatrix_const {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (z : Fin N → ℝ) (j k : Fin N) :
    nSMatrix (fun _ ↦ g₀) 0 N_L z j k = constNSMatrix g₀ N_L j k := by
  simp only [nSMatrix_def, constNSMatrix_def, gnSMatrix_const, gnSMatrixInv_const,
    sameChiralitySMatrix_zero]

@[simp] theorem constNSMatrix_of_right_left {N : ℕ} (g₀ : ℂ) (N_L : ℕ) {j k : Fin N}
    (hj : N_L ≤ j.1) (hk : k.1 < N_L) :
    constNSMatrix g₀ N_L j k = constSMatrix g₀ j k := by simp [constNSMatrix_def, hj, hk]

@[simp] theorem constNSMatrix_of_left_right {N : ℕ} (g₀ : ℂ) (N_L : ℕ) {j k : Fin N}
    (hj : j.1 < N_L) (hk : N_L ≤ k.1) :
    constNSMatrix g₀ N_L j k = constSMatrixInv g₀ j k := by
  simp [constNSMatrix_def, Nat.not_le.mpr hj, hj, hk]

@[simp] theorem constNSMatrix_of_left_left {N : ℕ} (g₀ : ℂ) (N_L : ℕ) {j k : Fin N}
    (hj : j.1 < N_L) (hk : k.1 < N_L) :
    constNSMatrix g₀ N_L j k = siteSwapOp j k := by
  simp [constNSMatrix_def, Nat.not_le.mpr hj, Nat.not_le.mpr hk]

@[simp] theorem constNSMatrix_of_right_right {N : ℕ} (g₀ : ℂ) (N_L : ℕ) {j k : Fin N}
    (hj : N_L ≤ j.1) (hk : N_L ≤ k.1) :
    constNSMatrix g₀ N_L j k = siteSwapOp j k := by
  simp [constNSMatrix_def, Nat.not_lt.mpr hj, Nat.not_lt.mpr hk]

end ConstantSMatrices

section ConstantPlaneWave

/-- Constant-coupling exponential plane-wave chamber amplitude (L382 repaired to match
`eq:1conststrength` L201): $e^{-i k_l \bar{z}_l}$ for $l < N_L$ and $e^{i k_j z_j}$ for
$N_L \le j$. -/
noncomputable def constPlaneWave {N : ℕ} (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) (Q : Equiv.Perm (Fin N))
    (z : Fin N → ℝ) : QubitSpace N :=
  (∏ j : Fin N, Complex.exp
    (if j.1 < N_L then -Complex.I * k j * (z j : ℂ) else Complex.I * k j * (z j : ℂ))) • A Q

lemma constPlaneWave_def {N : ℕ} (k : Fin N → ℂ) (A : Equiv.Perm (Fin N) → QubitSpace N)
    (N_L : ℕ) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    constPlaneWave k A N_L Q z = (∏ j : Fin N, Complex.exp
      (if j.1 < N_L then -Complex.I * k j * (z j : ℂ) else Complex.I * k j * (z j : ℂ))) •
      A Q := by rfl

/-- Repaired total plane-wave energy $E = \sum_{j=0}^{N-1} k_j$ for `constPlaneWave` in
`eq:senpti` (L387). -/
def constEnergy {N : ℕ} (k : Fin N → ℂ) : ℂ := ∑ j : Fin N, k j

lemma constEnergy_def {N : ℕ} (k : Fin N → ℂ) : constEnergy k = ∑ j : Fin N, k j := by rfl

/-- Literal printed energy formula $E_{\mathrm{lit}} = \sum_{j \ge N_L} k_j - \sum_{l < N_L} k_l$
from `eq:eigen` (L389). -/
def constLiteralEnergy {N : ℕ} (N_L : ℕ) (k : Fin N → ℂ) : ℂ :=
  ∑ j : Fin N, if j.1 < N_L then -k j else k j

lemma constLiteralEnergy_def {N : ℕ} (N_L : ℕ) (k : Fin N → ℂ) :
    constLiteralEnergy N_L k = ∑ j : Fin N, if j.1 < N_L then -k j else k j := by rfl

/-- Free kinetic operator of the time-independent Schrodinger equation `eq:senpti` (L387). -/
noncomputable def constTimeIndepAction {N : ℕ} (E : ℂ) (N_L : ℕ)
    (F : (Fin N → ℝ) → QubitSpace N) (x : Fin N → ℝ) : QubitSpace N :=
  (-E) • F x + ∑ j : Fin N, (if j.1 < N_L then Complex.I else -Complex.I) •
    deriv (fun y ↦ F (Function.update x j y)) (x j)

lemma constTimeIndepAction_def {N : ℕ} (E : ℂ) (N_L : ℕ) (F : (Fin N → ℝ) → QubitSpace N)
    (x : Fin N → ℝ) :
    constTimeIndepAction E N_L F x = (-E) • F x + ∑ j : Fin N,
      (if j.1 < N_L then Complex.I else -Complex.I) •
        deriv (fun y ↦ F (Function.update x j y)) (x j) := by rfl

private lemma isOpen_chamber_const {N : ℕ} (L : ℝ) (Q : Equiv.Perm (Fin N)) :
    IsOpen {x : Fin N → ℝ | (∀ j : Fin N, 0 < x j ∧ x j < L) ∧
      ∀ j k : Fin N, j < k → x (Q j) < x (Q k)} := by
  have h1 : IsOpen {x : Fin N → ℝ | ∀ j : Fin N, 0 < x j ∧ x j < L} := by
    rw [show {x : Fin N → ℝ | ∀ j : Fin N, 0 < x j ∧ x j < L} =
        ⋂ j : Fin N, (fun x : Fin N → ℝ ↦ x j) ⁻¹' Set.Ioo 0 L by ext; simp]
    exact isOpen_iInter_of_finite fun j ↦ isOpen_Ioo.preimage (continuous_apply j)
  have h2 : IsOpen {x : Fin N → ℝ | ∀ j k : Fin N, j < k → x (Q j) < x (Q k)} := by
    rw [show {x : Fin N → ℝ | ∀ j k : Fin N, j < k → x (Q j) < x (Q k)} =
        ⋂ p : {p : Fin N × Fin N // p.1 < p.2}, {x | x (Q p.1.1) < x (Q p.1.2)} by ext; simp]
    exact isOpen_iInter_of_finite fun p ↦
      isOpen_lt (continuous_apply (Q p.1.1)) (continuous_apply (Q p.1.2))
  exact h1.inter h2

private lemma constPlaneWave_prod_ne_zero {N : ℕ} (k : Fin N → ℂ) (N_L : ℕ) (z : Fin N → ℝ) :
    (∏ j : Fin N, Complex.exp (if j.1 < N_L then -Complex.I * k j * (z j : ℂ)
      else Complex.I * k j * (z j : ℂ))) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Complex.exp_ne_zero _

/-- Inside $(0, L)^N$ away from collision hyperplanes, `nParticleAnsatz` with `constPlaneWave`
solves the free time-dependent kinetic equation (`eq:senp`, L331). -/
theorem gnKineticAction_constPlaneWave_eq_zero {N : ℕ} (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) {L : ℝ} {x : Fin N → ℝ} {t : ℝ}
    {Q : Equiv.Perm (Fin N)} (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L)
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) :
    gnKineticAction (chiralityOf N_L N) (nParticleAnsatz (constPlaneWave k A N_L) N_L L) x t =
      0 := by
  refine gnKineticAction_nParticleAnsatz_eq_zero (constPlaneWave k A N_L) N_L hIoo hx ?_
  let c : Fin N → ℂ := fun j ↦ if j.1 < N_L then -Complex.I * k j else Complex.I * k j
  have hfun : constPlaneWave k A N_L Q =
      fun z ↦ Complex.exp (∑ j : Fin N, c j * (z j : ℂ)) • A Q := by
    ext z i
    have harg : ∀ j : Fin N, (if j.1 < N_L then -Complex.I * k j * (z j : ℂ)
        else Complex.I * k j * (z j : ℂ)) = c j * (z j : ℂ) := fun j ↦ by
      dsimp [c]; split_ifs <;> rfl
    simp only [constPlaneWave_def, harg, ← Complex.exp_sum]
  rw [hfun]
  have hsum : DifferentiableAt ℝ (fun z : Fin N → ℝ ↦
      Complex.exp (∑ j : Fin N, c j * (z j : ℂ))) (lightConeVec N_L N x t) :=
    (Complex.differentiableAt_exp (𝕜 := ℝ)).comp (lightConeVec N_L N x t)
      (DifferentiableAt.fun_sum fun j _ ↦ (differentiableAt_const _).mul
        (Complex.ofRealCLM.differentiableAt.comp (lightConeVec N_L N x t)
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin N) (φ := fun _ ↦ ℝ) j).differentiableAt))
  exact hsum.smul (differentiableAt_const (A Q))

/-- Exact evaluation of `constTimeIndepAction E N_L` on the constant-coupling plane wave in any
ordered chamber inside $(0, L)^N$. -/
theorem constTimeIndepAction_constPlaneWave_eq {N : ℕ} (E : ℂ) (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) {L : ℝ} {x : Fin N → ℝ} (t : ℝ)
    {Q : Equiv.Perm (Fin N)} (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L)
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) :
    constTimeIndepAction E N_L (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L y t) x =
      (constEnergy k - E) • constPlaneWave k A N_L Q (lightConeVec N_L N x t) := by
  let c : Fin N → ℂ := fun j ↦ if j.1 < N_L then -Complex.I * k j else Complex.I * k j
  have hpt : nParticleAnsatz (constPlaneWave k A N_L) N_L L x t =
      constPlaneWave k A N_L Q (lightConeVec N_L N x t) :=
    nParticleAnsatz_eq_of_chamber (constPlaneWave k A N_L) N_L t hIoo hx
  have hderiv : ∀ j : Fin N,
      deriv (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L (Function.update x j y) t)
        (x j) = c j • constPlaneWave k A N_L Q (lightConeVec N_L N x t) := fun j ↦ by
    have hcont : ContinuousAt (fun y : ℝ ↦ Function.update x j y) (x j) :=
      continuousAt_pi.mpr fun i ↦ by
        by_cases hi : i = j
        · subst hi; simp only [Function.update_self]; exact continuousAt_id
        · simp only [Function.update_of_ne hi]; exact continuousAt_const
    have hev : (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L (Function.update x j y) t)
        =ᶠ[𝓝 (x j)] fun y ↦ constPlaneWave k A N_L Q
          (lightConeVec N_L N (Function.update x j y) t) := by
      filter_upwards [hcont ((isOpen_chamber_const L Q).mem_nhds (by
        dsimp only; rw [Function.update_eq_self]; exact ⟨hIoo, hx⟩))] with y hy
      exact nParticleAnsatz_eq_of_chamber (constPlaneWave k A N_L) N_L t hy.1 hy.2
    let fz (i : Fin N) (r : ℝ) : ℂ := Complex.exp (c i * (r : ℂ))
    let rest : ℂ := ∏ i ∈ Finset.univ.erase j, fz i (lightConeVec N_L N x t i)
    have heq_y : ∀ y : ℝ, constPlaneWave k A N_L Q
        (lightConeVec N_L N (Function.update x j y) t) =
        (fz j (if j.1 < N_L then y + t else y - t) * rest) • A Q := fun y ↦ by
      rw [constPlaneWave_def]
      have harg : ∀ i : Fin N, Complex.exp (if i.1 < N_L then
            -Complex.I * k i * (lightConeVec N_L N (Function.update x j y) t i : ℂ)
            else Complex.I * k i * (lightConeVec N_L N (Function.update x j y) t i : ℂ)) =
          fz i (lightConeVec N_L N (Function.update x j y) t i) := fun i ↦ by
        dsimp [fz, c]; split_ifs <;> rfl
      simp_rw [harg, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
      congr 1; congr 1
      · simp only [lightConeVec_apply, Function.update_self, lightConeL_apply, lightConeR_apply]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp only [lightConeVec_apply, Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    have hcoord : HasDerivAt (fun y : ℝ ↦ (if j.1 < N_L then y + t else y - t : ℝ)) 1 (x j) := by
      split_ifs
      · simpa using (hasDerivAt_id (x j)).add_const t
      · simpa using (hasDerivAt_id (x j)).sub_const t
    have hexp : HasDerivAt (fun y : ℝ ↦ fz j (if j.1 < N_L then y + t else y - t))
        (c j * fz j (lightConeVec N_L N x t j)) (x j) := by
      simpa [fz, lightConeVec_apply, lightConeL_apply, lightConeR_apply, mul_comm] using
        (hcoord.ofReal_comp.const_mul (c j)).cexp
    have hfull : HasDerivAt (fun y : ℝ ↦ constPlaneWave k A N_L Q
        (lightConeVec N_L N (Function.update x j y) t))
        (c j • constPlaneWave k A N_L Q (lightConeVec N_L N x t)) (x j) := by
      simp_rw [heq_y]
      have hsm := (hexp.mul_const rest).smul_const (A Q)
      have hval : (fz j (lightConeVec N_L N x t j) * rest) • A Q =
          constPlaneWave k A N_L Q (lightConeVec N_L N x t) := by
        simpa [Function.update_eq_self] using (heq_y (x j)).symm
      rwa [mul_assoc, ← smul_smul, hval] at hsm
    rw [hev.deriv_eq, hfull.deriv]
  rw [constTimeIndepAction_def, hpt]; simp_rw [hderiv, smul_smul]
  have hcoeff : ∀ j : Fin N, (if j.1 < N_L then Complex.I else -Complex.I) * c j = k j := fun j ↦ by
    dsimp [c]; split_ifs
    · rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    · rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  simp_rw [hcoeff, ← Finset.sum_smul, ← add_smul, ← constEnergy_def, add_comm (-E)]
  rw [sub_eq_add_neg]

/-- The repaired energy `constEnergy k` solves `eq:senpti` (L387) off collision hyperplanes. -/
theorem constTimeIndepAction_constPlaneWave_eq_zero {N : ℕ} (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) {L : ℝ} {x : Fin N → ℝ} (t : ℝ)
    {Q : Equiv.Perm (Fin N)} (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L)
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) :
    constTimeIndepAction (constEnergy k) N_L
      (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L y t) x = 0 := by
  rw [constTimeIndepAction_constPlaneWave_eq (constEnergy k) k A N_L t hIoo hx, sub_self,
    zero_smul]

/-- Sharp energy characterization (`eq:senpti` L387, `eq:eigen` L389 repaired) where `A Q ≠ 0`. -/
theorem constTimeIndepAction_constPlaneWave_iff {N : ℕ} (E : ℂ) (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) {L : ℝ} {x : Fin N → ℝ} (t : ℝ)
    {Q : Equiv.Perm (Fin N)} (hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L)
    (hx : ∀ j k : Fin N, j < k → x (Q j) < x (Q k)) (hAQ : A Q ≠ 0) :
    constTimeIndepAction E N_L (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L y t) x =
        0 ↔ E = constEnergy k := by
  rw [constTimeIndepAction_constPlaneWave_eq E k A N_L t hIoo hx, smul_eq_zero]
  have hw : constPlaneWave k A N_L Q (lightConeVec N_L N x t) ≠ 0 := by
    rw [constPlaneWave_def]
    exact smul_ne_zero (constPlaneWave_prod_ne_zero k N_L _) hAQ
  rw [or_iff_left hw, sub_eq_zero, eq_comm]

/-- **Literal `eq:eigen` counterexample (L389)**: for $0 < N_L \le N$, literal
`constLiteralEnergy N_L k` fails `eq:senpti` while `constEnergy k` succeeds. -/
theorem constEnergy_literal_counterexample {N N_L : ℕ} (hNL0 : 0 < N_L) (hNL : N_L ≤ N) :
    let k : Fin N → ℂ := fun _ ↦ 1
    let A : Equiv.Perm (Fin N) → QubitSpace N := fun _ ↦ refVacuum
    let L : ℝ := 1; let t : ℝ := 0
    let x : Fin N → ℝ := fun j ↦ (j.1 + 1 : ℝ) / ((N : ℝ) + 1)
    (∀ j : Fin N, 0 < x j ∧ x j < L) ∧
      gnKineticAction (chiralityOf N_L N) (nParticleAnsatz (constPlaneWave k A N_L) N_L L) x t =
        0 ∧
      constTimeIndepAction (constEnergy k) N_L
          (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L y t) x = 0 ∧
      constTimeIndepAction (constLiteralEnergy N_L k) N_L
          (fun y ↦ nParticleAnsatz (constPlaneWave k A N_L) N_L L y t) x ≠ 0 := by
  intro k A L t x
  have hIoo : ∀ j : Fin N, 0 < x j ∧ x j < L := fun j ↦ by
    have hj := j.isLt
    refine ⟨by dsimp [x]; positivity, ?_⟩
    dsimp [x, L]; rw [div_lt_one (by positivity)]; exact_mod_cast (by omega : j.1 + 1 < N + 1)
  have hx : ∀ j i : Fin N, j < i →
      x ((1 : Equiv.Perm (Fin N)) j) < x ((1 : Equiv.Perm (Fin N)) i) := fun j i hji ↦ by
    dsimp [x]; rw [div_lt_div_iff_of_pos_right (by positivity)]
    exact_mod_cast Nat.add_lt_add_right hji 1
  have hvac : (refVacuum : QubitSpace N) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : QubitSpace N ↦ φ.ofLp (fun _ ↦ false)) h0; simp at h1
  refine ⟨hIoo, gnKineticAction_constPlaneWave_eq_zero k A N_L hIoo hx,
    constTimeIndepAction_constPlaneWave_eq_zero k A N_L t hIoo hx, fun heq ↦ ?_⟩
  rw [constTimeIndepAction_constPlaneWave_iff (constLiteralEnergy N_L k) k A N_L t hIoo hx hvac]
    at heq
  have hlit : constLiteralEnergy N_L k = ((N : ℂ) - 2 * (N_L : ℂ)) := by
    rw [constLiteralEnergy_def]
    have hsplit : ∀ j : Fin N, (if j.1 < N_L then -(1 : ℂ) else 1) =
        (1 : ℂ) - if j.1 < N_L then 2 else 0 := fun j ↦ by split_ifs <;> ring
    simp_rw [k, hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const]
    have hcard : (Finset.univ.filter fun j : Fin N ↦ j.1 < N_L).card = N_L := by
      simpa only [← chiralityOf_eq_left_iff, ← leftCount_def] using leftCount_chiralityOf hNL
    rw [hcard, nsmul_eq_mul]; ring
  have he : constEnergy k = (N : ℂ) := by simp [constEnergy_def, k]
  rw [hlit, he] at heq
  have hN0 : (N_L : ℂ) = 0 :=
    (mul_eq_zero.mp (show (2 * (N_L : ℂ)) = 0 by linear_combination -heq)).resolve_left
      (by norm_num)
  exact hNL0.ne' (Nat.cast_eq_zero.mp hN0)

/-- Characterization of `NParticleRel` on `constPlaneWave` (`eq:rel1Nc`, `eq:rel3Nc`). -/
theorem constPlaneWave_nParticleRel_iff {N : ℕ} (g₀ : ℂ) (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) :
    NParticleRel (fun _ ↦ g₀) 0 N_L (constPlaneWave k A N_L) ↔
      ∀ (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N),
        A (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) =
          constNSMatrix g₀ N_L (Q s) (Q ⟨s.1 + 1, hs⟩) (A Q) := by
  simp only [nParticleRel_def, constPlaneWave_def, nSMatrix_const, map_smul]
  refine ⟨fun h Q s hs ↦ ?_, fun h Q s hs z ↦ by rw [h Q s hs]⟩
  exact (smul_right_inj (constPlaneWave_prod_ne_zero k N_L 0)).mp (h Q s hs 0)

/-- Equivalence between the $c = 2$ $\delta$-jump residual of `eq:senpti` (L387) on
`constPlaneWave` at an opposite-chirality adjacent pair and `constNSMatrix`. -/
theorem constPlaneWave_jumpResidual_two_iff {N : ℕ} {g₀ : ℂ} (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) (Q : Equiv.Perm (Fin N)) (s : Fin N)
    (hs : s.1 + 1 < N) (z : Fin N → ℝ) (hR : N_L ≤ (Q s).1) (hL : (Q ⟨s.1 + 1, hs⟩).1 < N_L)
    (hg0 : g₀ ≠ 0) (hg1 : 2 + Complex.I * g₀ ≠ 0) (hg2 : 2 - 3 * Complex.I * g₀ ≠ 0)
    (hg3 : 2 - Complex.I * g₀ ≠ 0) :
    nParticleJumpResidual 2 g₀ (Q s) (Q ⟨s.1 + 1, hs⟩) (constPlaneWave k A N_L Q z)
        (constPlaneWave k A N_L (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z) = 0 ↔
      A (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) =
        constNSMatrix g₀ N_L (Q s) (Q ⟨s.1 + 1, hs⟩) (A Q) := by
  have hne : Q s ≠ Q ⟨s.1 + 1, hs⟩ := fun h ↦ by
    have := congrArg Fin.val (Q.injective h); dsimp at this; omega
  have hjk := nParticleJumpResidual_two_iff_gnSMatrix (g := fun _ ↦ g₀) (zR := 0) (zL := 0) hne
    hg0 hg1 hg2 hg3 (constPlaneWave k A N_L Q z)
    (constPlaneWave k A N_L (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z)
  rw [hjk, gnSMatrix_const, ← constNSMatrix_of_right_left g₀ N_L hR hL, constPlaneWave_def,
    constPlaneWave_def, map_smul]
  exact smul_right_inj (constPlaneWave_prod_ne_zero k N_L z)

/-- Characterization of `NParticlePBC` on `constPlaneWave`. -/
theorem constPlaneWave_nParticlePBC_iff {N : ℕ} (k : Fin N → ℂ)
    (A : Equiv.Perm (Fin N) → QubitSpace N) (N_L : ℕ) (L : ℝ) :
    NParticlePBC (constPlaneWave k A N_L) L ↔
      ∀ (hN : 0 < N) (Q : Equiv.Perm (Fin N)), A Q = Complex.exp (if (Q ⟨0, hN⟩).1 < N_L
        then -Complex.I * k (Q ⟨0, hN⟩) * (L : ℂ)
        else Complex.I * k (Q ⟨0, hN⟩) * (L : ℂ)) • A (Q * finRotate N) := by
  have hshift : ∀ (hN : 0 < N) (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ),
      (∏ j : Fin N, Complex.exp (if j.1 < N_L
        then -Complex.I * k j * ((Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L) j : ℝ) : ℂ)
        else Complex.I * k j * ((Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L) j : ℝ) : ℂ))) =
      Complex.exp (if (Q ⟨0, hN⟩).1 < N_L then -Complex.I * k (Q ⟨0, hN⟩) * (L : ℂ)
        else Complex.I * k (Q ⟨0, hN⟩) * (L : ℂ)) *
        ∏ j : Fin N, Complex.exp (if j.1 < N_L then -Complex.I * k j * (z j : ℂ)
          else Complex.I * k j * (z j : ℂ)) := fun hN Q z ↦ by
    let j₀ := Q ⟨0, hN⟩
    have hfac : ∀ j : Fin N,
        Complex.exp (if j.1 < N_L
          then -Complex.I * k j * ((Function.update z j₀ (z j₀ + L) j : ℝ) : ℂ)
          else Complex.I * k j * ((Function.update z j₀ (z j₀ + L) j : ℝ) : ℂ)) =
        (if j = j₀ then Complex.exp (if j₀.1 < N_L then -Complex.I * k j₀ * (L : ℂ)
            else Complex.I * k j₀ * (L : ℂ)) else 1) *
          Complex.exp (if j.1 < N_L then -Complex.I * k j * (z j : ℂ)
            else Complex.I * k j * (z j : ℂ)) := fun j ↦ by
      by_cases hj : j = j₀
      · subst hj; simp only [Function.update_self, ↓reduceIte]; push_cast
        split_ifs <;> · rw [mul_add, Complex.exp_add, mul_comm (Complex.exp _)]
      · simp [hj]
    calc (∏ j : Fin N, Complex.exp (if j.1 < N_L
          then -Complex.I * k j * ((Function.update z j₀ (z j₀ + L) j : ℝ) : ℂ)
          else Complex.I * k j * ((Function.update z j₀ (z j₀ + L) j : ℝ) : ℂ)))
        = ∏ j : Fin N, ((if j = j₀ then Complex.exp (if j₀.1 < N_L
            then -Complex.I * k j₀ * (L : ℂ) else Complex.I * k j₀ * (L : ℂ)) else 1) *
            Complex.exp (if j.1 < N_L then -Complex.I * k j * (z j : ℂ)
              else Complex.I * k j * (z j : ℂ))) := Finset.prod_congr rfl fun j _ ↦ hfac j
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp [j₀]
  rw [nParticlePBC_def]
  refine ⟨fun h hN Q ↦ ?_, fun h hN Q z ↦ ?_⟩
  · have hz := h hN Q 0
    rw [constPlaneWave_def, constPlaneWave_def, hshift hN Q 0, mul_comm (Complex.exp _),
      ← smul_smul] at hz
    exact (smul_right_inj (constPlaneWave_prod_ne_zero k N_L 0)).mp hz
  · rw [constPlaneWave_def, constPlaneWave_def, hshift hN Q z, mul_comm (Complex.exp _),
      ← smul_smul, ← h hN Q]

end ConstantPlaneWave

section ConstantTransportAndBetheAnsatz

/-- Constant-coupling transport operator $Z_j$ (`eq:transportopconst`, L407 in the canonical
$1\dots N_L$ left-mover ordering). -/
noncomputable def constTransportOp {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (j : Fin N) :
    Module.End ℂ (QubitSpace N) :=
  nTransportOp (fun _ ↦ g₀) 0 N_L 1 0 j

lemma constTransportOp_def {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (j : Fin N) :
    constTransportOp g₀ N_L j = nTransportOp (fun _ ↦ g₀) 0 N_L 1 0 j := by rfl

/-- Coordinate and ring-length invariance of `nTransportOp` for constant couplings. -/
theorem nTransportOp_const_eq {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (L : ℝ) (z : Fin N → ℝ) (j : Fin N) :
    nTransportOp (fun _ ↦ g₀) 0 N_L L z j = constTransportOp g₀ N_L j := by
  simp [constTransportOp_def, nTransportOp_def, nSMatrix_const]

/-- Explicit `constNSMatrix` product expansion of `constTransportOp` (`eq:transportopconst`). -/
theorem constTransportOp_eq_foldl {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (j : Fin N) :
    constTransportOp g₀ N_L j =
      ((List.finRange N).drop (j.1 + 1)).foldl (fun T k ↦ T * constNSMatrix g₀ N_L j k) 1 *
        ((List.finRange N).take j.1).foldl (fun T k ↦ T * constNSMatrix g₀ N_L j k) 1 := by
  simp [constTransportOp_def, nTransportOp_def, nSMatrix_const]

private lemma foldl_mul_congr_const {α M : Type*} [Monoid M] (f₁ f₂ : α → M) (l : List α)
    (h : ∀ x ∈ l, f₁ x = f₂ x) (init : M) :
    l.foldl (fun T x ↦ T * f₁ x) init = l.foldl (fun T x ↦ T * f₂ x) init := by
  induction l generalizing init with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons]; rw [h a (by simp), ih fun x hx ↦ h x (by simp [hx])]

private lemma mem_drop_finRange_ge {N n : ℕ} {k : Fin N} (hk : k ∈ (List.finRange N).drop n) :
    n ≤ k.1 := by
  obtain ⟨i, _, rfl⟩ := List.getElem_of_mem hk; simp [List.getElem_drop, List.getElem_finRange]

private lemma mem_take_finRange_lt {N n : ℕ} {k : Fin N} (hk : k ∈ (List.finRange N).take n) :
    k.1 < n := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  simp only [List.length_take, List.length_finRange, lt_min_iff] at hi
  simp [List.getElem_take, List.getElem_finRange, hi.1]

/-- For a right mover ($N_L \le j$), `constTransportOp` multiplies `siteSwapOp` factors on the
right-mover tail and `constSMatrix` / `siteSwapOp` factors on the prefix (`eq:transportopconst`,
L407). -/
theorem constTransportOp_right_eq_prod {N : ℕ} (g₀ : ℂ) (N_L : ℕ) {j : Fin N} (hj : N_L ≤ j.1) :
    constTransportOp g₀ N_L j =
      ((List.finRange N).drop (j.1 + 1)).foldl (fun T k ↦ T * siteSwapOp j k) 1 *
        ((List.finRange N).take j.1).foldl (fun T k ↦ T *
          if k.1 < N_L then constSMatrix g₀ j k else siteSwapOp j k) 1 := by
  rw [constTransportOp_eq_foldl]; congr 1
  · exact foldl_mul_congr_const _ _ _ (fun k hk ↦
      constNSMatrix_of_right_right g₀ N_L hj (by have := mem_drop_finRange_ge hk; omega)) 1
  · exact foldl_mul_congr_const _ _ _ (fun k _ ↦ by
      by_cases hk : k.1 < N_L
      · simp [hk, hj]
      · simp [hk, constNSMatrix_of_right_right g₀ N_L hj (Nat.not_lt.mp hk)]) 1

/-- For a left mover ($j < N_L$), `constTransportOp` multiplies `constSMatrixInv` / `siteSwapOp`
factors on the tail and `siteSwapOp` factors on the left-mover prefix. -/
theorem constTransportOp_left_eq_prod {N : ℕ} (g₀ : ℂ) (N_L : ℕ) {j : Fin N} (hj : j.1 < N_L) :
    constTransportOp g₀ N_L j =
      ((List.finRange N).drop (j.1 + 1)).foldl (fun T k ↦ T *
          if N_L ≤ k.1 then constSMatrixInv g₀ j k else siteSwapOp j k) 1 *
        ((List.finRange N).take j.1).foldl (fun T k ↦ T * siteSwapOp j k) 1 := by
  rw [constTransportOp_eq_foldl]; congr 1
  · exact foldl_mul_congr_const _ _ _ (fun k _ ↦ by
      by_cases hk : N_L ≤ k.1
      · simp [hk, hj]
      · simp [hk, constNSMatrix_of_left_left g₀ N_L hj (Nat.not_le.mp hk)]) 1
  · exact foldl_mul_congr_const _ _ _ (fun k hk ↦
      constNSMatrix_of_left_left g₀ N_L hj (lt_trans (mem_take_finRange_lt hk) hj)) 1

/-- Repaired eigenvalue equations (`eq:eigenconst`, L404) deduced from `nParticle_diffEq`: right
movers ($N_L \le j$) pick up $e^{-i k_j L}$, and left movers ($j < N_L$) pick up $e^{i k_j L}$. -/
theorem constTransportOp_eigen_of_diffEq {N : ℕ} (hN : 0 < N) {g₀ : ℂ} {k : Fin N → ℂ}
    {A : Equiv.Perm (Fin N) → QubitSpace N} {N_L : ℕ} {L : ℝ}
    (hrel : NParticleRel (fun _ ↦ g₀) 0 N_L (constPlaneWave k A N_L))
    (hpbc : NParticlePBC (constPlaneWave k A N_L) L) (j : Fin N) :
    (N_L ≤ j.1 →
      Complex.exp (-Complex.I * k j * (L : ℂ)) • A Fin.revPerm =
        constTransportOp g₀ N_L j (A Fin.revPerm)) ∧
    (j.1 < N_L →
      Complex.exp (Complex.I * k j * (L : ℂ)) • A Fin.revPerm =
        constTransportOp g₀ N_L j (A Fin.revPerm)) := by
  have hd := nParticle_diffEq hN hrel hpbc (0 : Fin N → ℝ) j
  rw [nTransportOp_const_eq] at hd
  have h0 : constPlaneWave k A N_L Fin.revPerm (0 : Fin N → ℝ) = A Fin.revPerm := by
    simp [constPlaneWave_def]
  have hshift : constPlaneWave k A N_L Fin.revPerm (Function.update (0 : Fin N → ℝ) j (-L)) =
      Complex.exp (if j.1 < N_L then Complex.I * k j * (L : ℂ)
        else -Complex.I * k j * (L : ℂ)) • A Fin.revPerm := by
    rw [constPlaneWave_def]; congr 1
    have hfac : ∀ i : Fin N, Complex.exp (if i.1 < N_L
          then -Complex.I * k i * ((Function.update (0 : Fin N → ℝ) j (-L) i : ℝ) : ℂ)
          else Complex.I * k i * ((Function.update (0 : Fin N → ℝ) j (-L) i : ℝ) : ℂ)) =
        if i = j then Complex.exp (if j.1 < N_L then Complex.I * k j * (L : ℂ)
          else -Complex.I * k j * (L : ℂ)) else 1 := fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp only [Function.update_self, Complex.ofReal_neg, ↓reduceIte]
        split_ifs <;> · congr 1; ring
      · simp [hi]
    simp_rw [hfac, Finset.prod_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [h0, show (0 : Fin N → ℝ) j - L = -L from zero_sub L, hshift] at hd
  exact ⟨fun hj ↦ by simpa [Nat.not_lt.mpr hj] using hd, fun hj ↦ by simpa [hj] using hd⟩

private lemma const_g2_params :
    constCouplingParam 2 = (-1 / 2 : ℂ) ∧ constPhaseFactor 2 = -Complex.I := by
  refine ⟨by rw [constCouplingParam_def]; norm_num, ?_⟩
  rw [constPhaseFactor_eq_cayley (fun h ↦ by simpa using congrArg Complex.re h)
    (fun h ↦ by simpa using congrArg Complex.re h)]
  apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num

private lemma perm_fin_two (Q : Equiv.Perm (Fin 2)) : Q = 1 ∨ Q = Equiv.swap 0 1 := by
  have h : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  rcases h (Q 0) with h0 | h0 <;> rcases h (Q 1) with h1 | h1
  · exact absurd (Q.injective (h0.trans h1.symm)) (by decide)
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; ext i; fin_cases i <;> simp [h0, h1]
  · exact absurd (Q.injective (h0.trans h1.symm)) (by decide)

private lemma finRotate_two_eq : finRotate 2 = Equiv.swap 0 1 := by
  ext i; fin_cases i <;> simp [finRotate_apply]

private lemma constPlaneWave_fin2_kinetic (k : Fin 2 → ℂ)
    (A : Equiv.Perm (Fin 2) → QubitSpace 2) (x : Fin 2 → ℝ) (hIoo : ∀ j, 0 < x j ∧ x j < 1)
    (hxinj : Function.Injective x) :
    gnKineticAction (chiralityOf 1 2) (nParticleAnsatz (constPlaneWave k A 1) 1 1) x 0 = 0 ∧
      constTimeIndepAction (constEnergy k) 1
        (fun y ↦ nParticleAnsatz (constPlaneWave k A 1) 1 1 y 0) x = 0 := by
  rcases lt_or_gt_of_ne (hxinj.ne (by decide : (0 : Fin 2) ≠ 1)) with hlt | hgt
  · have hx : ∀ j i : Fin 2, j < i →
        x ((1 : Equiv.Perm (Fin 2)) j) < x ((1 : Equiv.Perm (Fin 2)) i) := fun j i hji ↦ by
      fin_cases j <;> fin_cases i <;> simp_all
    exact ⟨gnKineticAction_constPlaneWave_eq_zero k A 1 hIoo hx,
      constTimeIndepAction_constPlaneWave_eq_zero k A 1 0 hIoo hx⟩
  · have hx : ∀ j i : Fin 2, j < i →
        x (Equiv.swap (0 : Fin 2) 1 j) < x (Equiv.swap (0 : Fin 2) 1 i) := fun j i hji ↦ by
      fin_cases j <;> fin_cases i <;> simp_all
    exact ⟨gnKineticAction_constPlaneWave_eq_zero k A 1 hIoo hx,
      constTimeIndepAction_constPlaneWave_eq_zero k A 1 0 hIoo hx⟩

private lemma siteSwapOp_refVacuum_const {N : ℕ} (i j : Fin N) :
    siteSwapOp i j (refVacuum : QubitSpace N) = refVacuum := by
  ext x; simp only [siteSwapOp_apply, refVacuum_apply]
  have hiff : bitSwap i j x = (fun _ ↦ false) ↔ x = (fun _ ↦ false) :=
    ⟨fun h ↦ by ext m; simpa [bitSwap_apply] using congrFun h (Equiv.swap i j m),
     fun h ↦ by ext m; simp [bitSwap_apply, h]⟩
  simp [hiff]

/-- **Literal `eq:eigenconst` counterexample (L404)**: for $N = 2, N_L = 1, g_0 = 2,
L = 1$ and $k = (\pi/2, \pi/2)$, an explicit periodic plane-wave solution satisfies the free TDSE,
`NParticleRel`, `NParticlePBC`, and both repaired eigenvalue equations while literal `eq:eigenconst`
($e^{+i k_1 L}$ on the right mover $j = 1$) fails. -/
theorem constTransportOp_eigen_literal_counterexample :
    let g₀ : ℂ := 2; let k : Fin 2 → ℂ := fun _ ↦ (Real.pi / 2 : ℂ)
    let A : Equiv.Perm (Fin 2) → QubitSpace 2 := fun Q ↦
      (if (Q 0).1 = 0 then (1 : ℂ) else Complex.I) • refVacuum
    let L : ℝ := 1
    A Fin.revPerm ≠ 0 ∧ NParticleRel (fun _ ↦ g₀) 0 1 (constPlaneWave k A 1) ∧
      NParticlePBC (constPlaneWave k A 1) L ∧
      (∀ x : Fin 2 → ℝ, (∀ j, 0 < x j ∧ x j < L) → Function.Injective x →
        gnKineticAction (chiralityOf 1 2) (nParticleAnsatz (constPlaneWave k A 1) 1 L) x 0 = 0) ∧
      Complex.exp (-Complex.I * k 1 * (L : ℂ)) • A Fin.revPerm =
        constTransportOp g₀ 1 1 (A Fin.revPerm) ∧
      Complex.exp (Complex.I * k 0 * (L : ℂ)) • A Fin.revPerm =
        constTransportOp g₀ 1 0 (A Fin.revPerm) ∧
      Complex.exp (Complex.I * k 1 * (L : ℂ)) • A Fin.revPerm ≠
        constTransportOp g₀ 1 1 (A Fin.revPerm) := by
  intro g₀ k A L
  obtain ⟨hf2, hω2⟩ := const_g2_params
  have hS_vac : constSMatrix 2 (1 : Fin 2) 0 refVacuum = (-Complex.I) • refVacuum := by
    have hden : Complex.I * (-1 / 2 : ℂ) + 1 ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    rw [constSMatrix_def, hω2, hf2, LinearMap.smul_apply, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
      siteSwapOp_refVacuum_const,
      show (Complex.I * (-1 / 2 : ℂ)) • (refVacuum : QubitSpace 2) + refVacuum =
        (Complex.I * (-1 / 2 : ℂ) + 1) • refVacuum by module,
      smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ hden, mul_one]
  have hSinv_vac : constSMatrixInv 2 (0 : Fin 2) 1 refVacuum = Complex.I • refVacuum := by
    rw [constSMatrixInv_def, hω2, hf2, inv_neg, Complex.inv_I, LinearMap.smul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply, siteSwapOp_refVacuum_const,
      show (-Complex.I * (-1 / 2 : ℂ)) • (refVacuum : QubitSpace 2) + refVacuum =
        (1 - Complex.I * (-1 / 2 : ℂ)) • refVacuum by module,
      smul_smul, smul_smul]
    congr 1; apply Complex.ext <;> simp [Complex.normSq_apply] <;> norm_num
  have hrel : NParticleRel (fun _ ↦ g₀) 0 1 (constPlaneWave k A 1) := by
    rw [constPlaneWave_nParticleRel_iff]
    intro Q s hs; obtain rfl : s = 0 := Fin.ext (by omega)
    rcases perm_fin_two Q with rfl | rfl
    · simp only [one_mul, Equiv.Perm.coe_one, id_eq, Fin.val_zero, ↓reduceIte,
        Equiv.swap_apply_left, A, g₀, one_smul]
      exact hSinv_vac.symm
    · simp only [Fin.val_zero, Equiv.swap_apply_left, Fin.val_one, A, g₀, map_smul]
      rw [show (⟨0 + 1, hs⟩ : Fin 2) = 1 by rfl, Equiv.swap_apply_right, Equiv.swap_mul_self,
        constNSMatrix_of_right_left 2 1 (by decide) (by decide), hS_vac, smul_smul]
      simp
  have hexp_pos : Complex.exp (Complex.I * (Real.pi / 2 : ℂ)) = Complex.I := by
    rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I
  have hexp_neg : Complex.exp (-(Complex.I * (Real.pi / 2 : ℂ))) = -Complex.I := by
    rw [Complex.exp_neg, hexp_pos, Complex.inv_I]
  have hpbc : NParticlePBC (constPlaneWave k A 1) L := by
    rw [constPlaneWave_nParticlePBC_iff]
    intro hN Q
    rcases perm_fin_two Q with rfl | rfl
    · simp only [Equiv.Perm.coe_one, id_eq, Fin.val_zero, zero_lt_one, ↓reduceIte,
        finRotate_two_eq, one_mul, A, k, L]
      rw [show (Equiv.swap (0 : Fin 2) 1 0).1 = 1 by decide]
      simp [hexp_neg, smul_smul, Complex.I_mul_I]
    · simp only [Equiv.swap_apply_left, Fin.val_one, ↓reduceIte, finRotate_two_eq,
        Equiv.swap_mul_self, Equiv.Perm.coe_one, id_eq, Fin.val_zero, A, k, L]
      rw [show (⟨0, hN⟩ : Fin 2) = 0 from rfl, Equiv.swap_apply_left]
      simp [hexp_pos]
  have hrev : (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 := by
    ext i; fin_cases i <;> rfl
  have hvac_ne : (refVacuum : QubitSpace 2) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun φ : QubitSpace 2 ↦ φ.ofLp (fun _ ↦ false)) h0; simp at h1
  have hArev_ne : A Fin.revPerm ≠ 0 := by rw [hrev]; dsimp [A]; simp [Complex.I_ne_zero, hvac_ne]
  have heig := fun j : Fin 2 ↦ constTransportOp_eigen_of_diffEq (by decide : 0 < 2) hrel hpbc j
  refine ⟨hArev_ne, hrel, hpbc, fun x hx hi ↦ (constPlaneWave_fin2_kinetic k A x hx hi).1,
    (heig 1).1 (by decide), (heig 0).2 (by decide), fun hlit ↦ ?_⟩
  have htrue := (heig 1).1 (by decide : 1 ≤ (1 : Fin 2).1)
  have heq : (Complex.exp (Complex.I * k 1 * (L : ℂ)) -
      Complex.exp (-Complex.I * k 1 * (L : ℂ))) • A Fin.revPerm = 0 := by
    rw [sub_smul, hlit, htrue, sub_self]
  rcases smul_eq_zero.mp heq with hs | hv
  · simp only [k, L, Complex.ofReal_one, mul_one, neg_mul] at hs
    rw [hexp_pos, hexp_neg] at hs
    have : (2 : ℂ) * Complex.I = 0 := by linear_combination hs
    norm_num [Complex.ext_iff] at this
  · exact hArev_ne hv

/-- Constant-coupling inhomogeneity vector $w_k = f$ for $k < N_L$ and $w_k = 0$ for
$N_L \le k$. -/
noncomputable def constInhomParams (g₀ : ℂ) (N_L N : ℕ) (k : Fin N) : ℂ :=
  if k.1 < N_L then constCouplingParam g₀ else 0

lemma constInhomParams_def (g₀ : ℂ) (N_L N : ℕ) (k : Fin N) :
    constInhomParams g₀ N_L N k = if k.1 < N_L then constCouplingParam g₀ else 0 := by rfl

private lemma foldl_mul_smul_init {α : Type*} {N : ℕ}
    (f : α → Module.End ℂ (QubitSpace N)) (l : List α) (c : ℂ) (x : Module.End ℂ (QubitSpace N)) :
    l.foldl (fun T y ↦ T * f y) (c • x) = c • l.foldl (fun T y ↦ T * f y) x := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, smul_mul_assoc]; exact ih (x * f a)

private lemma foldl_smul_mul {α : Type*} {N : ℕ} (s : α → ℂ)
    (f : α → Module.End ℂ (QubitSpace N)) (l : List α) (x : Module.End ℂ (QubitSpace N)) :
    l.foldl (fun T y ↦ T * (s y • f y)) x = (l.map s).prod • l.foldl (fun T y ↦ T * f y) x := by
  induction l generalizing x with
  | nil => simp
  | cons a l ih =>
    have hm : x * (s a • f a) = s a • (x * f a) := by simp
    rw [List.foldl_cons, List.map_cons, List.prod_cons, hm, ih,
      foldl_mul_smul_init, smul_smul, mul_comm]; rfl

private lemma prod_drop_mul_take_of_self_one {N : ℕ} (s : Fin N → ℂ) (j : Fin N) (hj : s j = 1) :
    (((List.finRange N).drop (j.1 + 1)).map s).prod *
        (((List.finRange N).take j.1).map s).prod = ∏ k : Fin N, s k := by
  have hfr : List.finRange N =
      (List.finRange N).take j.1 ++ j :: (List.finRange N).drop (j.1 + 1) := by
    have ht := (List.take_append_drop j.1 (List.finRange N)).symm
    have hd : (List.finRange N).drop j.1 = j :: (List.finRange N).drop (j.1 + 1) := by
      simpa [List.getElem_finRange] using
        List.drop_eq_getElem_cons (i := j.1) (l := List.finRange N) (by simp)
    rwa [hd] at ht
  have hprod : ∏ k : Fin N, s k = ((List.finRange N).map s).prod := by
    rw [← List.prod_toFinset _ (List.nodup_finRange N), List.toFinset_finRange]
  rw [hprod]; conv_rhs => rw [hfr]
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hj, one_mul]
  exact mul_comm _ _

/-- Right-mover transfer-matrix identification (`L411`): for $N_L \le N$ and $N_L \le j$,
`constTransportOp g₀ N_L j` equals `(constPhaseFactor g₀) ^ N_L` times the inhomogeneous XXX
transfer matrix at spectral parameter `0`. -/
theorem constTransportOp_right_eq_transferOp {N N_L : ℕ} (hNL : N_L ≤ N) (g₀ : ℂ) {j : Fin N}
    (hj : N_L ≤ j.1) :
    constTransportOp g₀ N_L j =
      constPhaseFactor g₀ ^ N_L • transferOp (constInhomParams g₀ N_L N) 0 Complex.I := by
  let w := constInhomParams g₀ N_L N
  have hwj : w j = 0 := by simp [w, constInhomParams_def, Nat.not_lt.mpr hj]
  have htr := transferOp_eval_eq_prod_xxxRMatrix w Complex.I j Complex.I_ne_zero
  rw [hwj] at htr
  let s : Fin N → ℂ := fun k ↦ if k.1 < N_L then constPhaseFactor g₀ else 1
  have hfac : ∀ k : Fin N, constNSMatrix g₀ N_L j k =
      s k • xxxRMatrix (w k - 0) Complex.I j k := fun k ↦ by
    by_cases hk : k.1 < N_L
    · simp only [s, hk, ↓reduceIte, w, constInhomParams_def, sub_zero,
        constNSMatrix_of_right_left g₀ N_L hj hk, constSMatrix_eq_xxxRMatrix]
    · simp only [s, hk, ↓reduceIte, w, constInhomParams_def, sub_zero,
        constNSMatrix_of_right_right g₀ N_L hj (Nat.not_lt.mp hk),
          xxxRMatrix_zero Complex.I_ne_zero,
        one_smul]
  rw [constTransportOp_eq_foldl, foldl_mul_congr_const _ _ _ (fun k _ ↦ hfac k) 1,
    foldl_mul_congr_const _ _ _ (fun k _ ↦ hfac k) 1, foldl_smul_mul, foldl_smul_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← htr,
    prod_drop_mul_take_of_self_one s j (by simp [s, Nat.not_lt.mpr hj])]
  congr 1
  have hcard : (Finset.univ.filter fun k : Fin N ↦ k.1 < N_L).card = N_L := by
    simpa only [← chiralityOf_eq_left_iff, ← leftCount_def] using leftCount_chiralityOf hNL
  simp [s, Finset.prod_ite, hcard]

/-- Left-mover transfer-matrix identification (`L411`): for $N_L \le N$ and $j < N_L$,
`constTransportOp g₀ N_L j` equals `(constPhaseFactor g₀)⁻¹ ^ (N - N_L)` times the inhomogeneous
XXX transfer matrix at spectral parameter `constCouplingParam g₀`. -/
theorem constTransportOp_left_eq_transferOp {N N_L : ℕ} (hNL : N_L ≤ N) (g₀ : ℂ) {j : Fin N}
    (hj : j.1 < N_L) :
    constTransportOp g₀ N_L j = (constPhaseFactor g₀)⁻¹ ^ (N - N_L) •
      transferOp (constInhomParams g₀ N_L N) (constCouplingParam g₀) Complex.I := by
  let w := constInhomParams g₀ N_L N
  have hwj : w j = constCouplingParam g₀ := by simp [w, constInhomParams_def, hj]
  have htr := transferOp_eval_eq_prod_xxxRMatrix w Complex.I j Complex.I_ne_zero
  rw [hwj] at htr
  let s : Fin N → ℂ := fun k ↦ if N_L ≤ k.1 then (constPhaseFactor g₀)⁻¹ else 1
  have hfac : ∀ k : Fin N, constNSMatrix g₀ N_L j k =
      s k • xxxRMatrix (w k - constCouplingParam g₀) Complex.I j k := fun k ↦ by
    by_cases hk : N_L ≤ k.1
    · simp only [s, hk, ↓reduceIte, w, constInhomParams_def, Nat.not_lt.mpr hk, zero_sub,
        constNSMatrix_of_left_right g₀ N_L hj hk, constSMatrixInv_eq_xxxRMatrix]
    · have hk' : k.1 < N_L := Nat.lt_of_not_le hk
      simp only [s, hk, ↓reduceIte, w, constInhomParams_def, hk', sub_self,
        constNSMatrix_of_left_left g₀ N_L hj hk', xxxRMatrix_zero Complex.I_ne_zero, one_smul]
  rw [constTransportOp_eq_foldl, foldl_mul_congr_const _ _ _ (fun k _ ↦ hfac k) 1,
    foldl_mul_congr_const _ _ _ (fun k _ ↦ hfac k) 1, foldl_smul_mul, foldl_smul_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, ← htr,
    prod_drop_mul_take_of_self_one s j (by simp [s, Nat.not_le.mpr hj])]
  congr 1
  have hcard : (Finset.univ.filter fun k : Fin N ↦ N_L ≤ k.1).card = N - N_L := by
    simpa only [← chiralityOf_eq_right_iff, ← rightCount_def] using rightCount_chiralityOf hNL
  simp [s, Finset.prod_ite, hcard]

/-- Commutativity of constant-coupling transport operators $[Z_j, Z_k] = 0$ (`L409`). -/
theorem constTransportOp_comm {N : ℕ} (g₀ : ℂ) (N_L : ℕ) (j k : Fin N) :
    Commute (constTransportOp g₀ N_L j) (constTransportOp g₀ N_L k) := by
  have hmin : ∀ M : ℕ, N ≤ M → ∀ i : Fin N, constTransportOp g₀ M i = constTransportOp g₀ N i := by
    intro M hNM i
    have hsm : ∀ a b : Fin N, constNSMatrix g₀ M a b = constNSMatrix g₀ N a b := fun a b ↦ by
      simp only [constNSMatrix_def, show a.1 < M by omega, show b.1 < M by omega,
        show ¬ M ≤ a.1 by omega, show ¬ M ≤ b.1 by omega, a.isLt, b.isLt,
        show ¬ N ≤ a.1 by omega, show ¬ N ≤ b.1 by omega, ↓reduceIte, false_and, and_false]
    simp [constTransportOp_eq_foldl, foldl_mul_congr_const _ _ _ (fun m _ ↦ hsm i m) 1]
  suffices hle : ∀ {M : ℕ}, M ≤ N →
      Commute (constTransportOp g₀ M j) (constTransportOp g₀ M k) by
    rcases le_or_gt N_L N with h | h
    · exact hle h
    · rw [hmin N_L h.le j, hmin N_L h.le k]; exact hle le_rfl
  intro M hMN
  by_cases hj : M ≤ j.1 <;> by_cases hk : M ≤ k.1
  · rw [constTransportOp_right_eq_transferOp hMN g₀ hj,
      constTransportOp_right_eq_transferOp hMN g₀ hk]
  · rw [constTransportOp_right_eq_transferOp hMN g₀ hj,
      constTransportOp_left_eq_transferOp hMN g₀ (Nat.not_le.mp hk)]
    exact (Commute.smul_left (Commute.smul_right (transferOp_comm _ _ _ _) _) _)
  · rw [constTransportOp_left_eq_transferOp hMN g₀ (Nat.not_le.mp hj),
      constTransportOp_right_eq_transferOp hMN g₀ hk]
    exact (Commute.smul_left (Commute.smul_right (transferOp_comm _ _ _ _) _) _)
  · rw [constTransportOp_left_eq_transferOp hMN g₀ (Nat.not_le.mp hj),
      constTransportOp_left_eq_transferOp hMN g₀ (Nat.not_le.mp hk)]

private lemma constInhomParams_prod_eq {N N_L : ℕ} (hNL : N_L ≤ N) (g₀ z : ℂ) :
    (∏ k : Fin N, (constInhomParams g₀ N_L N k - z) /
        (constInhomParams g₀ N_L N k - z - Complex.I)) =
      ((constCouplingParam g₀ - z) / (constCouplingParam g₀ - z - Complex.I)) ^ N_L *
        ((-z) / (-z - Complex.I)) ^ (N - N_L) := by
  have hterm : ∀ k : Fin N, (constInhomParams g₀ N_L N k - z) /
        (constInhomParams g₀ N_L N k - z - Complex.I) =
      if k.1 < N_L then (constCouplingParam g₀ - z) / (constCouplingParam g₀ - z - Complex.I)
      else (-z) / (-z - Complex.I) := fun k ↦ by
    simp only [constInhomParams_def]; split_ifs <;> simp
  have hL : (Finset.univ.filter fun k : Fin N ↦ k.1 < N_L).card = N_L := by
    simpa only [← chiralityOf_eq_left_iff, ← leftCount_def] using leftCount_chiralityOf hNL
  have hR : (Finset.univ.filter fun k : Fin N ↦ ¬ k.1 < N_L).card = N - N_L := by
    have hnot : (Finset.univ.filter fun k : Fin N ↦ ¬ k.1 < N_L) =
        Finset.univ.filter fun k : Fin N ↦ N_L ≤ k.1 := by ext k; simp
    rw [hnot]
    simpa only [← chiralityOf_eq_right_iff, ← rightCount_def] using rightCount_chiralityOf hNL
  simp only [hterm, Finset.prod_ite, Finset.prod_const, hL, hR]

/-- Algebraic Bethe ansatz diagonalization of right-mover constant transport operators (`L411`).
-/
theorem constTransportOp_right_apply_betheVector_of_betheEq {N N_L M : ℕ} (hNL : N_L ≤ N)
    (g₀ : ℂ) (u : Fin M → ℂ) {j : Fin N} (hj : N_L ≤ j.1)
    (hu_inj : Function.Injective u) (hu0 : ∀ β : Fin M, u β ≠ 0)
    (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β - Complex.I ≠ 0)
    (hu_nI : ∀ β : Fin M, u β ≠ -Complex.I)
    (hfu : ∀ β : Fin M, constCouplingParam g₀ - u β ≠ Complex.I)
    (hfI : 0 < N_L → constCouplingParam g₀ ≠ Complex.I)
    (hbethe : ∀ β : Fin M,
      ((constCouplingParam g₀ - u β) / (constCouplingParam g₀ - u β - Complex.I)) ^ N_L *
          ((-u β) / (-u β - Complex.I)) ^ (N - N_L) =
        ∏ γ ∈ Finset.univ.erase β, (u γ - u β + Complex.I) / (u γ - u β - Complex.I)) :
    constTransportOp g₀ N_L j (abaBProd (constInhomParams g₀ N_L N) u Complex.I refVacuum) =
      (constPhaseFactor g₀ ^ N_L * ∏ β : Fin M, (u β + Complex.I) / u β) •
        abaBProd (constInhomParams g₀ N_L N) u Complex.I refVacuum := by
  let w := constInhomParams g₀ N_L N
  have hwu : ∀ (k : Fin N) (β : Fin M), w k - u β ≠ Complex.I := fun k β ↦ by
    dsimp [w]; rw [constInhomParams_def]; split_ifs
    · exact hfu β
    · intro h; exact hu_nI β (by linear_combination -h)
  have hw0 : ∀ k : Fin N, w k - 0 ≠ Complex.I := fun k ↦ by
    dsimp [w]; rw [constInhomParams_def]; split_ifs with hk
    · simpa using hfI (lt_of_le_of_lt (Nat.zero_le k.1) hk)
    · simp [Complex.I_ne_zero.symm]
  have htr := transferOp_apply_betheVector_of_betheEq w u 0 Complex.I hu_inj hu0 huc hwu hw0
    fun β ↦ by rw [← hbethe β]; exact constInhomParams_prod_eq hNL g₀ (u β)
  have hzero : (∏ k : Fin N, (w k - 0) / (w k - 0 - Complex.I)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w, constInhomParams_def, Nat.not_lt.mpr hj])
  rw [hzero, zero_mul, add_zero] at htr
  rw [constTransportOp_right_eq_transferOp hNL g₀ hj, LinearMap.smul_apply, htr, smul_smul]
  simp only [sub_zero]; rfl

/-- Algebraic Bethe ansatz diagonalization of left-mover constant transport operators (`L411`). -/
theorem constTransportOp_left_apply_betheVector_of_betheEq {N N_L M : ℕ} (hNL : N_L ≤ N)
    (g₀ : ℂ) (u : Fin M → ℂ) {j : Fin N} (hj : j.1 < N_L)
    (hu_inj : Function.Injective u) (huf : ∀ β : Fin M, u β ≠ constCouplingParam g₀)
    (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β - Complex.I ≠ 0)
    (hu_nI : ∀ β : Fin M, u β ≠ -Complex.I)
    (hfu : ∀ β : Fin M, constCouplingParam g₀ - u β ≠ Complex.I)
    (hfnI : N_L < N → constCouplingParam g₀ ≠ -Complex.I)
    (hbethe : ∀ β : Fin M,
      ((constCouplingParam g₀ - u β) / (constCouplingParam g₀ - u β - Complex.I)) ^ N_L *
          ((-u β) / (-u β - Complex.I)) ^ (N - N_L) =
        ∏ γ ∈ Finset.univ.erase β, (u γ - u β + Complex.I) / (u γ - u β - Complex.I)) :
    constTransportOp g₀ N_L j (abaBProd (constInhomParams g₀ N_L N) u Complex.I refVacuum) =
      ((constPhaseFactor g₀)⁻¹ ^ (N - N_L) *
          ∏ β : Fin M, (u β - constCouplingParam g₀ + Complex.I) /
            (u β - constCouplingParam g₀)) •
        abaBProd (constInhomParams g₀ N_L N) u Complex.I refVacuum := by
  let w := constInhomParams g₀ N_L N
  have hwu : ∀ (k : Fin N) (β : Fin M), w k - u β ≠ Complex.I := fun k β ↦ by
    dsimp [w]; rw [constInhomParams_def]; split_ifs
    · exact hfu β
    · intro h; exact hu_nI β (by linear_combination -h)
  have hwf : ∀ k : Fin N, w k - constCouplingParam g₀ ≠ Complex.I := fun k ↦ by
    dsimp [w]; rw [constInhomParams_def]; split_ifs with hk
    · simp [Complex.I_ne_zero.symm]
    · have hkN : N_L < N := lt_of_le_of_lt (Nat.not_lt.mp hk) k.isLt
      intro h; exact hfnI hkN (by linear_combination -h)
  have htr := transferOp_apply_betheVector_of_betheEq w u (constCouplingParam g₀) Complex.I
    hu_inj huf huc hwu hwf fun β ↦ by rw [← hbethe β]; exact constInhomParams_prod_eq hNL g₀ (u β)
  have hzero : (∏ k : Fin N, (w k - constCouplingParam g₀) /
      (w k - constCouplingParam g₀ - Complex.I)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [w, constInhomParams_def, hj])
  rw [hzero, zero_mul, add_zero] at htr
  rw [constTransportOp_left_eq_transferOp hNL g₀ hj, LinearMap.smul_apply, htr, smul_smul]

/-- Simultaneous diagonalization of all commuting constant transport operators (`L411`) and total
$S^z$ spin weight on an on-shell Bethe state. -/
theorem constTransportOp_apply_betheVector_of_betheEq {N N_L M : ℕ} (hNL : N_L ≤ N)
    (g₀ : ℂ) (u : Fin M → ℂ) (hu_inj : Function.Injective u)
    (hu0 : ∀ β : Fin M, u β ≠ 0) (huf : ∀ β : Fin M, u β ≠ constCouplingParam g₀)
    (huc : ∀ β γ : Fin M, β ≠ γ → u γ - u β - Complex.I ≠ 0)
    (hu_nI : ∀ β : Fin M, u β ≠ -Complex.I)
    (hfu : ∀ β : Fin M, constCouplingParam g₀ - u β ≠ Complex.I)
    (hfI : 0 < N_L → constCouplingParam g₀ ≠ Complex.I)
    (hfnI : N_L < N → constCouplingParam g₀ ≠ -Complex.I)
    (hbethe : ∀ β : Fin M,
      ((constCouplingParam g₀ - u β) / (constCouplingParam g₀ - u β - Complex.I)) ^ N_L *
          ((-u β) / (-u β - Complex.I)) ^ (N - N_L) =
        ∏ γ ∈ Finset.univ.erase β, (u γ - u β + Complex.I) / (u γ - u β - Complex.I)) :
    let ψ := abaBProd (constInhomParams g₀ N_L N) u Complex.I refVacuum
    (∀ j : Fin N, N_L ≤ j.1 → constTransportOp g₀ N_L j ψ =
      (constPhaseFactor g₀ ^ N_L * ∏ β : Fin M, (u β + Complex.I) / u β) • ψ) ∧
    (∀ j : Fin N, j.1 < N_L → constTransportOp g₀ N_L j ψ =
      ((constPhaseFactor g₀)⁻¹ ^ (N - N_L) * ∏ β : Fin M,
        (u β - constCouplingParam g₀ + Complex.I) / (u β - constCouplingParam g₀)) • ψ) ∧
    totalSpinZ N ψ = ((N : ℂ) / 2 - (M : ℂ)) • ψ :=
  ⟨fun _ hj ↦ constTransportOp_right_apply_betheVector_of_betheEq hNL g₀ u hj hu_inj hu0 huc
      hu_nI hfu hfI hbethe,
   fun _ hj ↦ constTransportOp_left_apply_betheVector_of_betheEq hNL g₀ u hj hu_inj huf huc
      hu_nI hfu hfnI hbethe,
   totalSpinZ_abaBProd _ _ _⟩

/-- Non-vacuity singlet witness for the interacting constant-coupling Gross-Neveu model ($N = 2$,
$N_L = 1$, $g_0 = 2$, $L = 1$): nonzero $S^z = 0$ Bethe eigenstate with transport eigenvalues
$-4/5 \pm \frac{3}{5} i$ and a full real-momentum plane-wave solution. -/
theorem constTransportOp_singlet_witness :
    let w : Fin 2 → ℂ := constInhomParams 2 1 2
    let u : Fin 1 → ℂ := fun _ ↦ -1 / 4 - Complex.I / 2
    let ψ : QubitSpace 2 := abaBProd w u Complex.I refVacuum
    let zL : ℂ := -4 / 5 - 3 / 5 * Complex.I; let zR : ℂ := -4 / 5 + 3 / 5 * Complex.I
    let k : Fin 2 → ℂ := ![((zL.arg : ℝ) : ℂ), ((-zR.arg : ℝ) : ℂ)]
    let A : Equiv.Perm (Fin 2) → QubitSpace 2 := fun Q ↦ if Q = 1 then constSMatrix 2 1 0 ψ else ψ
    ψ ≠ 0 ∧ totalSpinZ 2 ψ = 0 ∧ constTransportOp 2 1 1 ψ = zR • ψ ∧
      constTransportOp 2 1 0 ψ = zL • ψ ∧ NParticleRel (fun _ ↦ 2) 0 1 (constPlaneWave k A 1) ∧
      NParticlePBC (constPlaneWave k A 1) 1 ∧
      (∀ x : Fin 2 → ℝ, (∀ j : Fin 2, 0 < x j ∧ x j < 1) → Function.Injective x →
        gnKineticAction (chiralityOf 1 2) (nParticleAnsatz (constPlaneWave k A 1) 1 1) x 0 = 0 ∧
        constTimeIndepAction (constEnergy k) 1
          (fun y ↦ nParticleAnsatz (constPlaneWave k A 1) 1 1 y 0) x = 0) := by
  intro w u ψ zL zR k A
  obtain ⟨hf2, hω2⟩ := const_g2_params
  have hψ_ne : ψ ≠ 0 := by
    have hw : ∀ j : Fin 2, w j - (-1 / 4 - Complex.I / 2) ≠ Complex.I := fun j ↦ by
      fin_cases j <;> simp only [w, constInhomParams_def, hf2] <;>
        norm_num [Complex.ext_iff]
    have hB : ψ = abaB w (-1 / 4 - Complex.I / 2) Complex.I refVacuum := by
      simp [ψ, abaBProd_def, List.finRange_succ, List.finRange_zero, u]
    rw [hB, abaB_apply_refVacuum w hw]; intro h0
    let x₀ : Fin 2 → Bool := fun j ↦ decide (j = 1)
    have hpt := congrArg (fun φ : QubitSpace 2 ↦ φ.ofLp x₀) h0
    have h0_sp : (spinLoweringOp (0 : Fin 2) refVacuum).ofLp x₀ = 0 := by
      simp [spinLoweringOp_apply, x₀]
    have hx1 : bitFlip (1 : Fin 2) x₀ = fun _ ↦ false := by ext i; fin_cases i <;> rfl
    have h1_sp : (spinLoweringOp (1 : Fin 2) refVacuum).ofLp x₀ = 1 := by
      simp [spinLoweringOp_apply, x₀, hx1, refVacuum_apply]
    have hIoi1 : Finset.Ioi (1 : Fin 2) = ∅ := by ext i; fin_cases i <;> simp
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two] at hpt
    simp only [PiLp.smul_apply, smul_eq_mul, h0_sp, mul_zero, zero_add, h1_sp, mul_one, hIoi1,
      Finset.prod_empty, PiLp.zero_apply, w, constInhomParams_def] at hpt
    norm_num [Complex.ext_iff] at hpt
  have haba := constTransportOp_apply_betheVector_of_betheEq (N := 2) (N_L := 1) (M := 1)
    (by decide) 2 u (fun _ _ _ ↦ Subsingleton.elim _ _)
    (fun _ h ↦ by norm_num [u, Complex.ext_iff] at h)
    (fun _ h ↦ by rw [hf2] at h; norm_num [u, Complex.ext_iff] at h)
    (fun β γ hne ↦ (hne (Subsingleton.elim β γ)).elim)
    (fun _ h ↦ by norm_num [u, Complex.ext_iff] at h)
    (fun _ h ↦ by rw [hf2] at h; norm_num [u, Complex.ext_iff] at h)
    (fun _ h ↦ by rw [hf2] at h; norm_num [Complex.ext_iff] at h)
    (fun _ h ↦ by rw [hf2] at h; norm_num [Complex.ext_iff] at h)
    fun β ↦ by
      have he : Finset.univ.erase β = ∅ := Finset.eq_empty_of_forall_notMem fun γ hγ ↦
        (Finset.ne_of_mem_erase hγ) (Subsingleton.elim γ β)
      rw [he, Finset.prod_empty, hf2]; dsimp [u]
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num
  have hZ1 : constTransportOp 2 1 1 ψ = zR • ψ := by
    have h := haba.1 1 (by decide)
    have heig : constPhaseFactor 2 ^ 1 * ∏ β : Fin 1, (u β + Complex.I) / u β = zR := by
      rw [pow_one, Fin.prod_univ_one, hω2]; dsimp [u, zR]
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num
    rwa [heig] at h
  have hZ0 : constTransportOp 2 1 0 ψ = zL • ψ := by
    have h := haba.2.1 0 (by decide)
    have heig : (constPhaseFactor 2)⁻¹ ^ (2 - 1) * ∏ β : Fin 1,
        (u β - constCouplingParam 2 + Complex.I) / (u β - constCouplingParam 2) = zL := by
      rw [show 2 - 1 = 1 by decide, pow_one, Fin.prod_univ_one, hω2, hf2, inv_neg, Complex.inv_I]
      dsimp [u, zL]
      apply Complex.ext <;> simp [Complex.div_re, Complex.div_im, Complex.normSq_apply] <;> norm_num
    rwa [heig] at h
  have hSpin : totalSpinZ 2 ψ = 0 := by
    simpa [show ((2 : ℂ) / 2 - (1 : ℂ)) = 0 by norm_num] using haba.2.2
  have hS10_eq : constTransportOp (N := 2) 2 1 1 = constSMatrix (N := 2) 2 1 0 := by
    rw [constTransportOp_right_eq_prod 2 1 (j := (1 : Fin 2)) (by decide),
      show (List.finRange 2).drop ((1 : Fin 2).1 + 1) = [] by decide,
      show (List.finRange 2).take (1 : Fin 2).1 = [0] by decide]
    simp
  have hS01_eq : constTransportOp (N := 2) 2 1 0 = constSMatrixInv (N := 2) 2 0 1 := by
    rw [constTransportOp_left_eq_prod 2 1 (j := (0 : Fin 2)) (by decide),
      show (List.finRange 2).drop ((0 : Fin 2).1 + 1) = [1] by decide,
      show (List.finRange 2).take (0 : Fin 2).1 = [] by decide]
    simp
  have hinv_S := constSMatrix_mul_constSMatrixInv (g₀ := 2) (1 : Fin 2) 0
    (by rw [hω2]; exact neg_ne_zero.mpr Complex.I_ne_zero)
    (by rw [hf2]; intro h; have := congrArg Complex.re h; simp at this)
    (by rw [hf2]; intro h; have := congrArg Complex.re h; simp at this)
  have hsw_ne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := fun h ↦ by
    have := Equiv.Perm.ext_iff.mp h 0; simp at this
  have hrel : NParticleRel (fun _ ↦ 2) 0 1 (constPlaneWave k A 1) := by
    rw [constPlaneWave_nParticleRel_iff]
    intro Q s hs; obtain rfl : s = 0 := Fin.ext (by omega)
    rw [show (⟨(0 : Fin 2).1 + 1, hs⟩ : Fin 2) = 1 from rfl]
    rcases perm_fin_two Q with rfl | rfl
    · simp only [A, one_mul, Equiv.Perm.coe_one, id_eq, hsw_ne, ↓reduceIte,
        constNSMatrix_of_left_right 2 1 (by decide : (0 : Fin 2).1 < 1) (by decide : 1 ≤
          (1 : Fin 2).1)]
      exact (DFunLike.congr_fun hinv_S.2 ψ).symm
    · simp [A, hsw_ne, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hexp0 : Complex.exp (Complex.I * k 0 * (1 : ℂ)) = zL := by
    have harg := Complex.norm_mul_exp_arg_mul_I zL
    rw [show ‖zL‖ = 1 by rw [Complex.norm_def, Complex.normSq_apply]; dsimp [zL]; norm_num,
      Complex.ofReal_one, one_mul] at harg
    simpa [k, mul_comm] using harg
  have hexp1 : Complex.exp (-Complex.I * k 1 * (1 : ℂ)) = zR := by
    have harg := Complex.norm_mul_exp_arg_mul_I zR
    rw [show ‖zR‖ = 1 by rw [Complex.norm_def, Complex.normSq_apply]; dsimp [zR]; norm_num,
      Complex.ofReal_one, one_mul] at harg
    simpa [k, mul_comm] using harg
  have hpbc : NParticlePBC (constPlaneWave k A 1) 1 := by
    rw [constPlaneWave_nParticlePBC_iff]; intro hN Q
    rw [show (⟨0, hN⟩ : Fin 2) = 0 from rfl]
    rcases perm_fin_two Q with rfl | rfl
    · simp only [A, one_mul, finRotate_two_eq, hsw_ne, ↓reduceIte, Equiv.Perm.coe_one, id_eq,
        Fin.val_zero, zero_lt_one, Complex.ofReal_one]
      have h0' : constSMatrixInv 2 0 1 ψ = Complex.exp (Complex.I * k 0 * (1 : ℂ)) • ψ := by
        rw [← hS01_eq, hZ0, hexp0]
      have h1' := congrArg (constSMatrix 2 1 0) h0'
      rw [← mul_apply_eq_comp, hinv_S.1, Module.End.one_eq_id, LinearMap.id_apply, map_smul] at h1'
      have h2' := congrArg (Complex.exp (-Complex.I * k 0 * (1 : ℂ)) • ·) h1'
      rw [smul_smul, ← Complex.exp_add,
        show -Complex.I * k 0 * (1 : ℂ) + Complex.I * k 0 * (1 : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul] at h2'
      exact h2'.symm
    · simp only [A, finRotate_two_eq, Equiv.swap_mul_self, hsw_ne, ↓reduceIte,
        Equiv.swap_apply_left, Fin.val_one, Nat.not_lt_of_ge (by decide : 1 ≤
          1), Complex.ofReal_one]
      have h1' : constSMatrix 2 1 0 ψ = Complex.exp (-Complex.I * k 1 * (1 : ℂ)) • ψ := by
        rw [← hS10_eq, hZ1, hexp1]
      rw [h1', smul_smul, ← Complex.exp_add,
        show Complex.I * k 1 * (1 : ℂ) + -Complex.I * k 1 * (1 : ℂ) = 0 by ring,
        Complex.exp_zero, one_smul]
  exact ⟨hψ_ne, hSpin, hZ1, hZ0, hrel, hpbc, constPlaneWave_fin2_kinetic k A⟩

end ConstantTransportAndBetheAnsatz

attribute [nolint defsWithUnderscore]
  constCouplingParam constPhaseFactor constSMatrix constSMatrixInv constNSMatrix constPlaneWave
  constEnergy constLiteralEnergy constTimeIndepAction constTransportOp constInhomParams

end Papers.arxiv_2510_14764

end
