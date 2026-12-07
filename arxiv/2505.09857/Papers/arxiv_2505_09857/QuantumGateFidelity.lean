module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Lee, Daniel Appelö, "High-Order
   Hermite Optimization: Fast and Exact Gradient Computation in Open-Loop Quantum Optimal
   Control using a Discrete Adjoint Approach", arXiv:2505.09857,
   https://arxiv.org/abs/2505.09857, DOI: https://doi.org/10.1016/j.jcp.2026.114697. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumEntropy.Multipartite
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Closed-System Quantum Control Models, Dispersive Qudit Hamiltonians, and Gate Fidelity

Closed-system Schrödinger state and gate dynamics, multi-qudit dispersive transmon Hamiltonians,
trace fidelity, generalized infidelity, quadratic state-error scaling, and guard-subspace leakage
penalties for open-loop quantum optimal control.

## Main declarations
* `IsSchrodingerStateOn`, `IsSchrodingerState`, `IsSchrodingerGateOn`, `IsSchrodingerGate`,
  `hamiltonianWithControl`: closed-system Schrödinger ODEs and Hermitian Gram/norm conservation.
* `quditLoweringReal`, `quditLowering`, `subsystemLowering`, `dispersiveDriftHamiltonian`:
  single- and multi-qudit lowering operators, diagonal number/Kerr identities, and Hermiticity.
* `frobInner`, `frobNormSq`, `traceFidelity`, `traceInfidelity`, `generalizedInfidelity`,
  `guardPenalty`: Frobenius bridges, gate fidelity/infidelity, quadratic error bounds, and guard
  leakage penalty (`guardPenalty_eq_zero_iff`).

## Source correspondence
Corresponds to Section 2 of `arXiv:2505.09857` (`revised_manuscript.tex`):
* Eqs. (1)–(3): `IsSchrodingerStateOn`, `IsSchrodingerState`,
  `hamiltonianWithControl`, `hamiltonianWithControl_isHermitian`,
  `sum_normSq_eq_of_isSchrodingerStateOn_Icc`, `sum_normSq_eq_of_isSchrodingerState`.
* Eq. (4): `quditLoweringReal`, `quditLowering`,
  `subsystemLowering`, `card_quditBasis`, `dispersiveDriftHamiltonian`,
  `dispersiveDriftHamiltonian_eq_diagonal`, `dispersiveDriftHamiltonian_isHermitian`.
* Eq. (5): `IsSchrodingerGateOn`, `IsSchrodingerGate`,
  `isSchrodingerGateOn_iff_forall_col`, `isSchrodingerGateOn_col_unit_iff`,
  `isSchrodingerGate_col_unit_iff`,
  `hasDerivAt_conjTranspose_mul_self_of_isSchrodingerGateOn`,
  `conjTranspose_mul_self_eq_of_isSchrodingerGateOn_Icc`,
  `conjTranspose_mul_self_eq_of_isSchrodingerGate`.
* Eqs. (6)–(8):
  `frobInner`, `frobNormSq`, `traceFidelity`, `traceFidelity_nonneg`, `traceFidelity_le_one`,
  `traceFidelity_self_eq_one`, `traceFidelity_eq_one_iff`,
  `traceFidelity_eq_zero_of_orthogonal_cols`, `convexOn_traceFidelity`,
  `traceFidelity_phase_invariant`, `traceInfidelity`, `traceInfidelity_nonneg`,
  `concaveOn_traceInfidelity`, `tendsto_traceInfidelity_smul_atBot`, `generalizedInfidelity`,
  `generalizedInfidelity_eq_traceInfidelity_of_isometry`, `generalizedInfidelity_nonneg`,
  `convexOn_generalizedInfidelity`, `generalizedInfidelity_eq_zero_iff`,
  `l2_opNorm_le_sqrt_frobNormSq`, `l2_opNorm_sq_le_frobNormSq`.
* Section 2.4, Eq. (9):
  `generalizedInfidelity_smul_target_add`, `generalizedInfidelity_smul_target_add_le`,
  `traceInfidelity_le_frobNormSq_sub_phase_div`, `guardPenalty`,
  `im_frobInner_mul_eq_zero_of_isHermitian`, `re_frobInner_mul_nonneg`,
  `guardPenalty_diagonal_eq`, `guardPenalty_nonneg`, `guardPenalty_eq_zero_iff`.
-/

public section
noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2505_09857

/-! ### 1. Closed-system Schrödinger state and gate evolution -/
section SchrodingerControl
variable {ι P : Type*}
/-- Decomposition of a parameterized Hamiltonian into a drift Hamiltonian `H_d` and a control
Hamiltonian `H_c(t; θ)`. -/
def hamiltonianWithControl (H_d : Matrix ι ι ℂ) (H_c : ℝ → P → Matrix ι ι ℂ) (t : ℝ) (θ : P) :
    Matrix ι ι ℂ := H_d + H_c t θ
/-- Definitional expansion of `hamiltonianWithControl`. -/
theorem hamiltonianWithControl_def (H_d : Matrix ι ι ℂ) (H_c : ℝ → P → Matrix ι ι ℂ) (t : ℝ)
    (θ : P) : hamiltonianWithControl H_d H_c t θ = H_d + H_c t θ := by rfl
@[simp, grind =] theorem hamiltonianWithControl_apply (H_d : Matrix ι ι ℂ)
    (H_c : ℝ → P → Matrix ι ι ℂ) (t : ℝ) (θ : P) (i j : ι) :
    hamiltonianWithControl H_d H_c t θ i j = H_d i j + H_c t θ i j := by rfl
/-- If `H_d` and `H_c t θ` are Hermitian, then `hamiltonianWithControl H_d H_c t θ` is Hermitian. -/
theorem hamiltonianWithControl_isHermitian {H_d : Matrix ι ι ℂ} {H_c : ℝ → P → Matrix ι ι ℂ}
    {t : ℝ} {θ : P} (hd : H_d.IsHermitian) (hc : (H_c t θ).IsHermitian) :
    (hamiltonianWithControl H_d H_c t θ).IsHermitian := hd.add hc
end SchrodingerControl

section SchrodingerDefs
variable {ι κ : Type*} [Fintype ι]
/-- Closed-system Schrödinger state evolution `dψ/dt = -i H(t) ψ(t)` on `S ⊆ ℝ` (`ℏ = 1`). -/
def IsSchrodingerStateOn (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t
/-- Definitional expansion of `IsSchrodingerStateOn`. -/
theorem isSchrodingerStateOn_def (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) (S : Set ℝ) :
    IsSchrodingerStateOn H ψ S = ∀ t ∈ S, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t := by rfl
@[grind =] theorem isSchrodingerStateOn_iff (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ))
    (S : Set ℝ) :
    IsSchrodingerStateOn H ψ S ↔ ∀ t ∈ S, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t := by
  exact Iff.rfl
/-- Global closed-system Schrödinger state evolution `dψ/dt = -i H(t) ψ(t)` for all `t : ℝ`. -/
def IsSchrodingerState (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) : Prop :=
  ∀ t, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t
/-- Definitional expansion of `IsSchrodingerState`. -/
theorem isSchrodingerState_def (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) :
    IsSchrodingerState H ψ = ∀ t, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t := by rfl
@[grind =] theorem isSchrodingerState_iff (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) :
    IsSchrodingerState H ψ ↔ ∀ t, HasDerivAt ψ ((-Complex.I) • (H t *ᵥ ψ t)) t := by exact Iff.rfl
/-- Schrödinger state evolution on `Set.univ` coincides with global Schrödinger state evolution. -/
theorem isSchrodingerStateOn_univ_iff (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) :
    IsSchrodingerStateOn H ψ Set.univ ↔ IsSchrodingerState H ψ := by
  simp [isSchrodingerStateOn_iff, isSchrodingerState_iff]
/-- Global Schrödinger state evolution restricts to any time subset `S ⊆ ℝ`. -/
theorem IsSchrodingerState.isSchrodingerStateOn {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → (ι → ℂ)}
    (h : IsSchrodingerState H ψ) (S : Set ℝ) : IsSchrodingerStateOn H ψ S := fun t _ ↦ h t
/-- Closed-system Schrödinger gate evolution `dU/dt = -i H(t) U(t)` on `S ⊆ ℝ` for a matrix
trajectory `U : ℝ → Matrix ι κ ℂ` whose columns evolve simultaneously under `H`. -/
def IsSchrodingerGateOn (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ) (S : Set ℝ) : Prop :=
  ∀ t ∈ S, HasDerivAt U ((-Complex.I) • (H t * U t)) t
/-- Definitional expansion of `IsSchrodingerGateOn`. -/
theorem isSchrodingerGateOn_def (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ) (S : Set ℝ) :
    IsSchrodingerGateOn H U S = ∀ t ∈ S, HasDerivAt U ((-Complex.I) • (H t * U t)) t := by rfl
@[grind =] theorem isSchrodingerGateOn_iff (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ)
    (S : Set ℝ) :
    IsSchrodingerGateOn H U S ↔ ∀ t ∈ S, HasDerivAt U ((-Complex.I) • (H t * U t)) t := by
  exact Iff.rfl
/-- Global closed-system Schrödinger gate evolution `dU/dt = -i H(t) U(t)` for all `t : ℝ`. -/
def IsSchrodingerGate (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ) : Prop :=
  ∀ t, HasDerivAt U ((-Complex.I) • (H t * U t)) t
/-- Definitional expansion of `IsSchrodingerGate`. -/
theorem isSchrodingerGate_def (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ) :
    IsSchrodingerGate H U = ∀ t, HasDerivAt U ((-Complex.I) • (H t * U t)) t := by rfl
@[grind =] theorem isSchrodingerGate_iff (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ) :
    IsSchrodingerGate H U ↔ ∀ t, HasDerivAt U ((-Complex.I) • (H t * U t)) t := by exact Iff.rfl
/-- Schrödinger gate evolution on `Set.univ` coincides with global Schrödinger gate evolution. -/
theorem isSchrodingerGateOn_univ_iff (H : ℝ → Matrix ι ι ℂ) (U : ℝ → Matrix ι κ ℂ) :
    IsSchrodingerGateOn H U Set.univ ↔ IsSchrodingerGate H U := by
  simp [isSchrodingerGateOn_iff, isSchrodingerGate_iff]
/-- Global Schrödinger gate evolution restricts to any time subset `S ⊆ ℝ`. -/
theorem IsSchrodingerGate.isSchrodingerGateOn {H : ℝ → Matrix ι ι ℂ} {U : ℝ → Matrix ι κ ℂ}
    (h : IsSchrodingerGate H U) (S : Set ℝ) : IsSchrodingerGateOn H U S := fun t _ ↦ h t
end SchrodingerDefs

section SchrodingerConservation
private def matrixProjCLM (ι κ : Type*) (i : ι) (j : κ) : Matrix ι κ ℂ →L[ℝ] ℂ :=
  { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrix_elem i j }
private def matrixOfCLM (ι κ : Type*) : (ι → κ → ℂ) →L[ℝ] Matrix ι κ ℂ :=
  { toFun := Matrix.of, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    cont := continuous_id.matrixOf }
private lemma hasDerivAt_matrix_iff {ι κ : Type*} [Finite ι] [Finite κ] {U : ℝ → Matrix ι κ ℂ}
    {U' : Matrix ι κ ℂ} {t : ℝ} :
    HasDerivAt U U' t ↔ ∀ i j, HasDerivAt (fun s ↦ U s i j) (U' i j) t := by
  cases nonempty_fintype ι; cases nonempty_fintype κ
  open scoped Matrix.Norms.Frobenius in
  exact ⟨fun h i j ↦ (matrixProjCLM ι κ i j).hasFDerivAt.comp_hasDerivAt t h, fun h ↦
    (matrixOfCLM ι κ).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j)⟩
private lemma eq_of_hasDerivAt_zero_on_convex {f : ℝ → ℂ} {S : Set ℝ} (hS : Convex ℝ S)
    (hf : ∀ t ∈ S, HasDerivAt f 0 t) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) : f x = f y := by
  have hnorm : ‖f x - f y‖ ≤ 0 * ‖x - y‖ :=
    hS.norm_image_sub_le_of_norm_deriv_le (fun t ht ↦ (hf t ht).differentiableAt)
      (fun t ht ↦ by simp [(hf t ht).deriv]) hy hx
  rw [zero_mul] at hnorm; exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm)

variable {ι κ : Type*} [Fintype ι]
/-- Matrix gate evolution on `S` is equivalent to every column evolving according to the state
Schrödinger equation on `S`. -/
theorem isSchrodingerGateOn_iff_forall_col [Finite κ] (H : ℝ → Matrix ι ι ℂ)
    (U : ℝ → Matrix ι κ ℂ) (S : Set ℝ) :
    IsSchrodingerGateOn H U S ↔ ∀ j : κ, IsSchrodingerStateOn H (fun t i ↦ U t i j) S := by
  simp only [IsSchrodingerGateOn, IsSchrodingerStateOn, hasDerivAt_matrix_iff, hasDerivAt_pi,
    Matrix.smul_apply, Pi.smul_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact ⟨fun h j t ht i ↦ h t ht i j, fun h t ht i j ↦ h j t ht i⟩
/-- Global matrix gate evolution is equivalent to every column satisfying the global state
Schrödinger equation. -/
theorem isSchrodingerGate_iff_forall_col [Finite κ] (H : ℝ → Matrix ι ι ℂ)
    (U : ℝ → Matrix ι κ ℂ) :
    IsSchrodingerGate H U ↔ ∀ j : κ, IsSchrodingerState H (fun t i ↦ U t i j) := by
  rw [← isSchrodingerGateOn_univ_iff, isSchrodingerGateOn_iff_forall_col]
  simp only [isSchrodingerStateOn_univ_iff]
/-- State-to-state Schrödinger evolution on `S` is equivalent to single-column (`κ = Unit`, `E = 1`)
gate evolution. -/
theorem isSchrodingerGateOn_col_unit_iff (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ))
    (S : Set ℝ) :
    IsSchrodingerGateOn H (fun t ↦ Matrix.replicateCol Unit (ψ t)) S ↔
      IsSchrodingerStateOn H ψ S := by
  rw [isSchrodingerGateOn_iff_forall_col]; exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
/-- Global state-to-state Schrödinger evolution is equivalent to global single-column (`κ = Unit`,
`E = 1`) gate evolution. -/
theorem isSchrodingerGate_col_unit_iff (H : ℝ → Matrix ι ι ℂ) (ψ : ℝ → (ι → ℂ)) :
    IsSchrodingerGate H (fun t ↦ Matrix.replicateCol Unit (ψ t)) ↔ IsSchrodingerState H ψ := by
  rw [isSchrodingerGate_iff_forall_col]; exact ⟨fun h ↦ h (), fun h _ ↦ h⟩
/-- Along any solution `U` of the gate Schrödinger equation on `S` under a Hamiltonian Hermitian on
`S`, the Gram matrix `t ↦ (U t)ᴴ * U t` has zero time derivative at every `t ∈ S`. -/
theorem hasDerivAt_conjTranspose_mul_self_of_isSchrodingerGateOn [Finite κ]
    {H : ℝ → Matrix ι ι ℂ} {U : ℝ → Matrix ι κ ℂ} {S : Set ℝ} (hU : IsSchrodingerGateOn H U S)
    (hH : ∀ t ∈ S, (H t).IsHermitian) {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun s ↦ (U s)ᴴ * U s) 0 t := by
  rw [hasDerivAt_matrix_iff]; intro j₁ j₂
  have hentry := hasDerivAt_matrix_iff.mp (hU t ht)
  have hsum : HasDerivAt (fun s ↦ ∑ i : ι, star (U s i j₁) * U s i j₂)
      (∑ i : ι, (star ((-Complex.I • (H t * U t)) i j₁) * U t i j₂ +
        star (U t i j₁) * ((-Complex.I • (H t * U t)) i j₂))) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hentry i j₁).star.mul (hentry i j₂)
  have hzero : ∑ i : ι, (star ((-Complex.I • (H t * U t)) i j₁) * U t i j₂ +
      star (U t i j₁) * ((-Complex.I • (H t * U t)) i j₂)) = 0 := by
    have hcancel : (((H t * U t)ᴴ * U t) j₁ j₂ : ℂ) = ((U t)ᴴ * (H t * U t)) j₁ j₂ := by
      rw [Matrix.conjTranspose_mul, (hH t ht).eq, Matrix.mul_assoc]
    have hleft : ∑ i : ι, star ((-Complex.I • (H t * U t)) i j₁) * U t i j₂ =
        Complex.I * (((H t * U t)ᴴ * U t) j₁ j₂) := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, star_mul, star_neg, Complex.star_def,
        Complex.conj_I, neg_neg, Matrix.conjTranspose_apply]; ring
    have hright : ∑ i : ι, star (U t i j₁) * ((-Complex.I • (H t * U t)) i j₂) =
        -Complex.I * (((U t)ᴴ * (H t * U t)) j₁ j₂) := by
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.star_def, Matrix.conjTranspose_apply]; ring
    rw [Finset.sum_add_distrib, hleft, hright, hcancel]; ring
  rwa [hzero] at hsum
/-- Gram matrix conservation on `[0, T]` (`0 ≤ T`) under a Hermitian Hamiltonian:
`(U t)ᴴ * U t = (U 0)ᴴ * U 0` for all `t ∈ [0, T]`. -/
theorem conjTranspose_mul_self_eq_of_isSchrodingerGateOn_Icc [Finite κ]
    {H : ℝ → Matrix ι ι ℂ} {U : ℝ → Matrix ι κ ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hU : IsSchrodingerGateOn H U (Set.Icc 0 T)) (hH : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (U t)ᴴ * U t = (U 0)ᴴ * U 0 := by
  ext j₁ j₂
  refine eq_of_hasDerivAt_zero_on_convex (f := fun s ↦ ((U s)ᴴ * U s) j₁ j₂) (convex_Icc 0 T)
    (fun s hs ↦ (hasDerivAt_matrix_iff.mp
      (hasDerivAt_conjTranspose_mul_self_of_isSchrodingerGateOn hU hH hs)) j₁ j₂) ht ⟨le_rfl, hT⟩
/-- Isometric gate preservation on `[0, T]` (`0 ≤ T`): if `(U 0)ᴴ * U 0 = 1`, then
`(U t)ᴴ * U t = 1` for all `t ∈ [0, T]` under a Hermitian Hamiltonian. -/
theorem conjTranspose_mul_self_eq_one_of_isSchrodingerGateOn_Icc [Finite κ] [DecidableEq κ]
    {H : ℝ → Matrix ι ι ℂ} {U : ℝ → Matrix ι κ ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hU : IsSchrodingerGateOn H U (Set.Icc 0 T)) (hH : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian)
    (hU0 : (U 0)ᴴ * U 0 = 1) {t : ℝ} (ht : t ∈ Set.Icc 0 T) : (U t)ᴴ * U t = 1 := by
  rw [conjTranspose_mul_self_eq_of_isSchrodingerGateOn_Icc hT hU hH ht, hU0]
/-- Global Gram matrix conservation: `(U t)ᴴ * U t = (U 0)ᴴ * U 0` for all `t : ℝ` under a
Hermitian Hamiltonian. -/
theorem conjTranspose_mul_self_eq_of_isSchrodingerGate [Finite κ]
    {H : ℝ → Matrix ι ι ℂ} {U : ℝ → Matrix ι κ ℂ} (hU : IsSchrodingerGate H U)
    (hH : ∀ t, (H t).IsHermitian) (t : ℝ) : (U t)ᴴ * U t = (U 0)ᴴ * U 0 := by
  ext j₁ j₂
  refine eq_of_hasDerivAt_zero_on_convex (f := fun s ↦ ((U s)ᴴ * U s) j₁ j₂) convex_univ
    (fun s _ ↦ (hasDerivAt_matrix_iff.mp (hasDerivAt_conjTranspose_mul_self_of_isSchrodingerGateOn
      (hU.isSchrodingerGateOn Set.univ) (fun r _ ↦ hH r) (Set.mem_univ s))) j₁ j₂)
    (Set.mem_univ t) (Set.mem_univ 0)

private lemma replicateCol_unit_conjTranspose_mul_self_apply (v : ι → ℂ) :
    ((Matrix.replicateCol Unit v)ᴴ * Matrix.replicateCol Unit v) () () =
      ((∑ i : ι, Complex.normSq (v i) : ℝ) : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.replicateCol_apply,
    Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]
/-- Conservation of total state probability `∑ i, |ψ_i(t)|²` on `[0, T]` under a Hermitian
Hamiltonian. -/
theorem sum_normSq_eq_of_isSchrodingerStateOn_Icc {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → (ι → ℂ)}
    {T : ℝ} (hT : 0 ≤ T) (hψ : IsSchrodingerStateOn H ψ (Set.Icc 0 T))
    (hH : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∑ i, Complex.normSq (ψ t i) = ∑ i, Complex.normSq (ψ 0 i) := by
  have hgram := congr_arg (fun M ↦ M () ()) (conjTranspose_mul_self_eq_of_isSchrodingerGateOn_Icc
    hT ((isSchrodingerGateOn_col_unit_iff H ψ (Set.Icc 0 T)).mpr hψ) hH ht)
  rw [replicateCol_unit_conjTranspose_mul_self_apply,
    replicateCol_unit_conjTranspose_mul_self_apply] at hgram
  exact Complex.ofReal_injective hgram
/-- Unit-norm preservation on `[0, T]`: if `∑ i, |ψ_i(0)|² = 1`, then `∑ i, |ψ_i(t)|² = 1` for all
`t ∈ [0, T]` along a Schrödinger trajectory under a Hermitian Hamiltonian. -/
theorem sum_normSq_eq_one_of_isSchrodingerStateOn_Icc {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → (ι → ℂ)}
    {T : ℝ} (hT : 0 ≤ T) (hψ : IsSchrodingerStateOn H ψ (Set.Icc 0 T))
    (hH : ∀ t ∈ Set.Icc 0 T, (H t).IsHermitian) (hψ0 : ∑ i, Complex.normSq (ψ 0 i) = 1)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) : ∑ i, Complex.normSq (ψ t i) = 1 := by
  rw [sum_normSq_eq_of_isSchrodingerStateOn_Icc hT hψ hH ht, hψ0]
/-- Global conservation of total state probability `∑ i, |ψ_i(t)|²` for all `t : ℝ` under a
Hermitian Hamiltonian. -/
theorem sum_normSq_eq_of_isSchrodingerState {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → (ι → ℂ)}
    (hψ : IsSchrodingerState H ψ) (hH : ∀ t, (H t).IsHermitian) (t : ℝ) :
    ∑ i, Complex.normSq (ψ t i) = ∑ i, Complex.normSq (ψ 0 i) := by
  have hgram := congr_arg (fun M ↦ M () ()) (conjTranspose_mul_self_eq_of_isSchrodingerGate
    ((isSchrodingerGate_col_unit_iff H ψ).mpr hψ) hH t)
  rw [replicateCol_unit_conjTranspose_mul_self_apply,
    replicateCol_unit_conjTranspose_mul_self_apply] at hgram
  exact Complex.ofReal_injective hgram
/-- Global unit-norm preservation: if `∑ i, |ψ_i(0)|² = 1`, then `∑ i, |ψ_i(t)|² = 1` for all
`t : ℝ` along a global Schrödinger trajectory under a Hermitian Hamiltonian. -/
theorem sum_normSq_eq_one_of_isSchrodingerState {H : ℝ → Matrix ι ι ℂ} {ψ : ℝ → (ι → ℂ)}
    (hψ : IsSchrodingerState H ψ) (hH : ∀ t, (H t).IsHermitian)
    (hψ0 : ∑ i, Complex.normSq (ψ 0 i) = 1) (t : ℝ) : ∑ i, Complex.normSq (ψ t i) = 1 := by
  rw [sum_normSq_eq_of_isSchrodingerState hψ hH t, hψ0]
end SchrodingerConservation

/-! ### 2. Qudit raising/lowering operators and dispersive transmon drift Hamiltonian -/
section SingleQudit
/-- Real `n × n` lowering operator `a` for a single `n`-level qudit, with superdiagonal entries
`a_{i, i+1} = √(i + 1)` and zeros elsewhere. -/
def quditLoweringReal (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then Real.sqrt (i.val + 1) else 0
/-- Definitional expansion of `quditLoweringReal`. -/
theorem quditLoweringReal_def (n : ℕ) : quditLoweringReal n =
    Matrix.of fun i j ↦ if i.val + 1 = j.val then Real.sqrt (i.val + 1) else 0 := by rfl
@[simp, grind =] theorem quditLoweringReal_apply (n : ℕ) (i j : Fin n) :
    quditLoweringReal n i j = if i.val + 1 = j.val then Real.sqrt (i.val + 1) else 0 := by rfl
/-- Complex `n × n` lowering operator `a` for a single `n`-level qudit. -/
def quditLowering (n : ℕ) : Matrix (Fin n) (Fin n) ℂ := (quditLoweringReal n).map Complex.ofReal
/-- Definitional expansion of `quditLowering`. -/
theorem quditLowering_def (n : ℕ) :
    quditLowering n = (quditLoweringReal n).map Complex.ofReal := by rfl
@[simp, grind =] theorem quditLowering_apply (n : ℕ) (i j : Fin n) : quditLowering n i j =
    if i.val + 1 = j.val then ((Real.sqrt (i.val + 1) : ℝ) : ℂ) else 0 := by
  simp only [quditLowering_def, Matrix.map_apply, quditLoweringReal_apply]; split_ifs <;> simp
/-- Entrywise formula for the single-qudit raising operator `(quditLowering n)ᴴ`. -/
theorem quditLowering_conjTranspose_apply (n : ℕ) (i j : Fin n) : (quditLowering n)ᴴ i j =
    if j.val + 1 = i.val then ((Real.sqrt (j.val + 1) : ℝ) : ℂ) else 0 := by
  simp only [Matrix.conjTranspose_apply, quditLowering_apply, apply_ite star, star_zero,
    Complex.star_def, Complex.conj_ofReal]
/-- The single-qudit number operator `aᴴ * a` is the diagonal matrix `diag(0, 1, ..., n - 1)`. -/
@[simp] theorem quditLowering_conjTranspose_mul_self (n : ℕ) :
    (quditLowering n)ᴴ * quditLowering n = Matrix.diagonal fun k : Fin n ↦ (k.val : ℂ) := by
  ext i j
  simp only [Matrix.mul_apply, quditLowering_conjTranspose_apply, quditLowering_apply,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [hi0, Nat.cast_zero]; exact Finset.sum_eq_zero fun m _ ↦ by simp
    · let m₀ : Fin n := ⟨i.val - 1, by omega⟩
      have hm₀ : m₀.val + 1 = i.val := by dsimp [m₀]; omega
      rw [Finset.sum_eq_single m₀]
      · simp only [hm₀, ↓reduceIte, ← Complex.ofReal_mul,
          Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (m₀.val : ℝ) + 1)]
        exact_mod_cast hm₀
      · intro m _ hmne
        have hval : m.val + 1 ≠ i.val := fun h ↦ hmne (Fin.ext (by dsimp [m₀]; omega))
        simp [hval]
      · simp
  · simp only [hij, ↓reduceIte]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hmi : m.val + 1 = i.val
    · have hmj : m.val + 1 ≠ j.val := fun h ↦ hij (Fin.ext (hmi.symm.trans h))
      simp [hmj]
    · simp [hmi]
private lemma diagonal_mul_quditLowering (n : ℕ) :
    Matrix.diagonal (fun k : Fin n ↦ (k.val : ℂ)) * quditLowering n =
      quditLowering n * Matrix.diagonal fun k : Fin n ↦ ((k.val - 1 : ℕ) : ℂ) := by
  ext i j; simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, quditLowering_apply]
  split_ifs with h
  · have hj : j.val - 1 = i.val := by omega
    rw [hj, mul_comm]
  · simp
/-- The single-qudit self-Kerr operator `aᴴ * aᴴ * a * a` is the diagonal matrix with entries
`k * (k - 1)` for `k : Fin n`. -/
theorem quditLowering_selfKerr_eq_diagonal (n : ℕ) :
    (quditLowering n)ᴴ * (quditLowering n)ᴴ * quditLowering n * quditLowering n =
      Matrix.diagonal fun k : Fin n ↦ ((k.val * (k.val - 1) : ℕ) : ℂ) := by
  calc (quditLowering n)ᴴ * (quditLowering n)ᴴ * quditLowering n * quditLowering n
      = (quditLowering n)ᴴ * (((quditLowering n)ᴴ * quditLowering n) * quditLowering n) := by
          simp only [Matrix.mul_assoc]
    _ = (Matrix.diagonal fun k : Fin n ↦ (k.val : ℂ)) *
          Matrix.diagonal fun k : Fin n ↦ ((k.val - 1 : ℕ) : ℂ) := by
          rw [quditLowering_conjTranspose_mul_self, diagonal_mul_quditLowering, ← Matrix.mul_assoc,
            quditLowering_conjTranspose_mul_self]
    _ = Matrix.diagonal fun k : Fin n ↦ ((k.val * (k.val - 1) : ℕ) : ℂ) := by
          rw [Matrix.diagonal_mul_diagonal]; simp [Nat.cast_mul]
end SingleQudit

section MultiQudit
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Multi-qudit subsystem lowering operator `a_q` acting as `quditLowering (n q)` on subsystem `q`
and as the identity on all other subsystems `r ≠ q`. -/
def subsystemLowering (n : ι → ℕ) (q : ι) : Matrix (∀ r, Fin (n r)) (∀ r, Fin (n r)) ℂ :=
  Matrix.subsystemLift q (quditLowering (n q))
/-- Definitional expansion of `subsystemLowering`. -/
theorem subsystemLowering_def (n : ι → ℕ) (q : ι) :
    subsystemLowering n q = Matrix.subsystemLift q (quditLowering (n q)) := by rfl
@[simp, grind =] theorem subsystemLowering_apply (n : ι → ℕ) (q : ι) (σ τ : ∀ r, Fin (n r)) :
    subsystemLowering n q σ τ =
      if ∀ r, r ≠ q → σ r = τ r then quditLowering (n q) (σ q) (τ q) else 0 := by
  rw [subsystemLowering_def, Matrix.subsystemLift_apply]
/-- Total Hilbert-space dimension `∏ r, n r` of a composite qudit system. -/
theorem card_quditBasis (n : ι → ℕ) : Fintype.card (∀ r, Fin (n r)) = ∏ r, n r := by simp
/-- Lowering operators on distinct subsystems commute: `[a_p, a_q] = 0` for `p ≠ q`. -/
theorem commute_subsystemLowering_of_ne (n : ι → ℕ) {p q : ι} (hpq : p ≠ q) :
    Commute (subsystemLowering n p) (subsystemLowering n q) :=
  Matrix.commute_subsystemLift_of_ne hpq _ _
/-- A lowering operator on subsystem `p` commutes with the raising operator on any distinct
subsystem `q ≠ p`: `[a_p, a_qᴴ] = 0`. -/
theorem commute_subsystemLowering_conjTranspose_of_ne (n : ι → ℕ) {p q : ι} (hpq : p ≠ q) :
    Commute (subsystemLowering n p) (subsystemLowering n q)ᴴ := by
  rw [subsystemLowering_def, subsystemLowering_def, ← Matrix.subsystemLift_conjTranspose]
  exact Matrix.commute_subsystemLift_of_ne hpq _ _
private lemma subsystemLift_diagonal {R : Type*} {α : ι → Type*} [∀ r, DecidableEq (α r)]
    [MulZeroOneClass R] (q : ι) (d : α q → R) :
    Matrix.subsystemLift q (Matrix.diagonal d) = Matrix.diagonal fun σ ↦ d (σ q) := by
  ext σ τ; simp only [Matrix.subsystemLift_apply, Matrix.diagonal_apply]
  by_cases hst : σ = τ
  · subst hst; simp
  · simp only [hst, ↓reduceIte]
    by_cases hother : ∀ r, r ≠ q → σ r = τ r
    · have hq : σ q ≠ τ q := fun hqeq ↦ hst <| funext fun r ↦
        if hr : r = q then hr ▸ hqeq else hother r hr
      simp [hq]
    · simp [hother]
/-- The subsystem number operator `a_qᴴ * a_q` is diagonal with entries `(σ q).val`. -/
@[simp] theorem subsystemLowering_conjTranspose_mul_self (n : ι → ℕ) (q : ι) :
    (subsystemLowering n q)ᴴ * subsystemLowering n q =
      Matrix.diagonal fun σ : ∀ r, Fin (n r) ↦ ((σ q).val : ℂ) := by
  rw [subsystemLowering_def, ← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul,
    quditLowering_conjTranspose_mul_self, subsystemLift_diagonal]
/-- The subsystem self-Kerr operator `a_qᴴ * a_qᴴ * a_q * a_q` is diagonal with entries
`(σ q).val * ((σ q).val - 1)`. -/
theorem subsystemLowering_selfKerr_eq_diagonal (n : ι → ℕ) (q : ι) :
    (subsystemLowering n q)ᴴ * (subsystemLowering n q)ᴴ *
        subsystemLowering n q * subsystemLowering n q =
      Matrix.diagonal fun σ : ∀ r, Fin (n r) ↦ (((σ q).val * ((σ q).val - 1) : ℕ) : ℂ) := by
  rw [subsystemLowering_def, ← Matrix.subsystemLift_conjTranspose, ← Matrix.subsystemLift_mul,
    ← Matrix.subsystemLift_mul, ← Matrix.subsystemLift_mul, quditLowering_selfKerr_eq_diagonal,
    subsystemLift_diagonal]
end MultiQudit

section DispersiveHamiltonian
variable {N_Q : ℕ} (n : Fin N_Q → ℕ) (ω ξ : Fin N_Q → ℝ) (ξ_cross : Fin N_Q → Fin N_Q → ℝ)
/-- Dispersive transmon drift Hamiltonian for `N_Q` coupled qudits with transition frequencies `ω`,
self-Kerr anharmonicities `ξ`, and cross-Kerr couplings `ξ_cross`. -/
def dispersiveDriftHamiltonian : Matrix (∀ q, Fin (n q)) (∀ q, Fin (n q)) ℂ :=
  ∑ q : Fin N_Q, ((ω q : ℂ) • ((subsystemLowering n q)ᴴ * subsystemLowering n q) -
    ((ξ q / 2 : ℝ) : ℂ) • ((subsystemLowering n q)ᴴ * (subsystemLowering n q)ᴴ *
      subsystemLowering n q * subsystemLowering n q) -
    ∑ p ∈ Finset.univ.filter (fun p ↦ q < p), (ξ_cross p q : ℂ) •
      (((subsystemLowering n p)ᴴ * subsystemLowering n p) *
        ((subsystemLowering n q)ᴴ * subsystemLowering n q)))
/-- Definitional expansion of `dispersiveDriftHamiltonian`. -/
theorem dispersiveDriftHamiltonian_def : dispersiveDriftHamiltonian n ω ξ ξ_cross =
    ∑ q : Fin N_Q, ((ω q : ℂ) • ((subsystemLowering n q)ᴴ * subsystemLowering n q) -
      ((ξ q / 2 : ℝ) : ℂ) • ((subsystemLowering n q)ᴴ * (subsystemLowering n q)ᴴ *
        subsystemLowering n q * subsystemLowering n q) -
      ∑ p ∈ Finset.univ.filter (fun p ↦ q < p), (ξ_cross p q : ℂ) •
        (((subsystemLowering n p)ᴴ * subsystemLowering n p) *
          ((subsystemLowering n q)ᴴ * subsystemLowering n q))) := by rfl
/-- Exact diagonal eigenvalue representation of the dispersive transmon drift Hamiltonian. -/
theorem dispersiveDriftHamiltonian_eq_diagonal : dispersiveDriftHamiltonian n ω ξ ξ_cross =
    Matrix.diagonal fun σ : ∀ q, Fin (n q) ↦
      ((∑ q : Fin N_Q, (ω q * ((σ q).val : ℝ) -
        (ξ q / 2) * (((σ q).val * ((σ q).val - 1) : ℕ) : ℝ) -
        ∑ p ∈ Finset.univ.filter (fun p ↦ q < p),
          ξ_cross p q * ((σ p).val : ℝ) * ((σ q).val : ℝ)) : ℝ) : ℂ) := by
  rw [dispersiveDriftHamiltonian_def]
  simp_rw [subsystemLowering_selfKerr_eq_diagonal, subsystemLowering_conjTranspose_mul_self,
    Matrix.diagonal_mul_diagonal]
  ext σ τ; by_cases hst : σ = τ
  · subst hst; simp [Matrix.sum_apply, mul_assoc]
  · simp [Matrix.sum_apply, hst]
/-- The dispersive transmon drift Hamiltonian is Hermitian for all real frequency and Kerr
parameters. -/
theorem dispersiveDriftHamiltonian_isHermitian :
    (dispersiveDriftHamiltonian n ω ξ ξ_cross).IsHermitian := by
  rw [dispersiveDriftHamiltonian_eq_diagonal]; ext σ τ
  by_cases hst : σ = τ
  · subst hst; simp
  · simp [hst, Ne.symm hst]
end DispersiveHamiltonian

/-! ### 3. Frobenius pairing, trace fidelity, infidelity, and generalized infidelity -/
section Fidelity
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Frobenius (Hilbert–Schmidt) inner product `⟨A, B⟩_F = Tr(Aᴴ B)` on complex `m × n` matrices. -/
def frobInner (A B : Matrix m n ℂ) : ℂ := (Aᴴ * B).trace
/-- Definitional expansion of `frobInner`. -/
theorem frobInner_def (A B : Matrix m n ℂ) : frobInner A B = (Aᴴ * B).trace := by rfl
/-- Entrywise expansion `⟨A, B⟩_F = ∑ i, ∑ j, conj(A_{i,j}) * B_{i,j}`. -/
theorem frobInner_eq_sum (A B : Matrix m n ℂ) :
    frobInner A B = ∑ i, ∑ j, star (A i j) * B i j := by
  simp only [frobInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]; exact Finset.sum_comm
@[simp] theorem frobInner_zero_left (B : Matrix m n ℂ) : frobInner 0 B = 0 := by
  simp [frobInner_def]
@[simp] theorem frobInner_zero_right (A : Matrix m n ℂ) : frobInner A 0 = 0 := by
  simp [frobInner_def]
theorem frobInner_add_left (A₁ A₂ B : Matrix m n ℂ) :
    frobInner (A₁ + A₂) B = frobInner A₁ B + frobInner A₂ B := by
  simp only [frobInner_def, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
theorem frobInner_add_right (A B₁ B₂ : Matrix m n ℂ) :
    frobInner A (B₁ + B₂) = frobInner A B₁ + frobInner A B₂ := by
  simp only [frobInner_def, Matrix.mul_add, Matrix.trace_add]
theorem frobInner_sub_left (A₁ A₂ B : Matrix m n ℂ) :
    frobInner (A₁ - A₂) B = frobInner A₁ B - frobInner A₂ B := by
  simp only [frobInner_def, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
theorem frobInner_sub_right (A B₁ B₂ : Matrix m n ℂ) :
    frobInner A (B₁ - B₂) = frobInner A B₁ - frobInner A B₂ := by
  simp only [frobInner_def, Matrix.mul_sub, Matrix.trace_sub]
theorem frobInner_smul_left (c : ℂ) (A B : Matrix m n ℂ) :
    frobInner (c • A) B = star c * frobInner A B := by simp [frobInner_def]
theorem frobInner_smul_right (c : ℂ) (A B : Matrix m n ℂ) :
    frobInner A (c • B) = c * frobInner A B := by simp [frobInner_def]
@[simp] theorem star_frobInner (A B : Matrix m n ℂ) : star (frobInner A B) = frobInner B A := by
  rw [frobInner_def, frobInner_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
/-- Squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, |A_{i,j}|²` on complex `m × n` matrices. -/
def frobNormSq (A : Matrix m n ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (A i j)
/-- Definitional expansion of `frobNormSq`. -/
theorem frobNormSq_def (A : Matrix m n ℂ) :
    frobNormSq A = ∑ i, ∑ j, Complex.normSq (A i j) := by rfl
@[simp] theorem frobNormSq_zero : frobNormSq (0 : Matrix m n ℂ) = 0 := by simp [frobNormSq_def]
/-- The squared Frobenius norm is nonnegative. -/
theorem frobNormSq_nonneg (A : Matrix m n ℂ) : 0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
open scoped Matrix.Norms.Frobenius in
/-- `frobInner` agrees with the `ℂ`-inner product of `Matrix.frobeniusInnerProductSpace`. -/
theorem frobenius_inner_eq_frobInner (A B : Matrix m n ℂ) :
    ⟪A, B⟫_ℂ = frobInner A B := Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
open scoped Matrix.Norms.Frobenius in
/-- `frobNormSq` agrees with the squared norm of `Matrix.frobeniusNormedAddCommGroup`. -/
theorem frobenius_norm_sq_eq_frobNormSq (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = frobNormSq A := Matrix.frobenius_norm_sq_eq_sum_normSq A
@[simp] theorem frobNormSq_eq_zero_iff (A : Matrix m n ℂ) : frobNormSq A = 0 ↔ A = 0 := by
  open scoped Matrix.Norms.Frobenius in simp [← frobenius_norm_sq_eq_frobNormSq]
theorem frobNormSq_smul (c : ℂ) (A : Matrix m n ℂ) :
    frobNormSq (c • A) = Complex.normSq c * frobNormSq A := by
  simp only [frobNormSq_def, Matrix.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
/-- The trace of `Aᴴ * A` equals `frobNormSq A` cast to `ℂ`. -/
theorem trace_conjTranspose_mul_self_eq_frobNormSq (A : Matrix m n ℂ) :
    (Aᴴ * A).trace = (frobNormSq A : ℂ) := by
  rw [← frobInner_def, frobInner_eq_sum, frobNormSq_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.star_def, Complex.normSq_eq_conj_mul_self]
@[simp] theorem frobInner_self_eq_frobNormSq (A : Matrix m n ℂ) :
    frobInner A A = (frobNormSq A : ℂ) := trace_conjTranspose_mul_self_eq_frobNormSq A
/-- Frobenius Cauchy–Schwarz inequality: `|⟨A, B⟩_F|² ≤ ‖A‖_F² ‖B‖_F²`. -/
theorem normSq_frobInner_le_mul_frobNormSq (A B : Matrix m n ℂ) :
    Complex.normSq (frobInner A B) ≤ frobNormSq A * frobNormSq B := by
  open scoped Matrix.Norms.Frobenius in
  simpa only [frobenius_inner_eq_frobInner, Complex.normSq_eq_norm_sq, mul_pow,
    frobenius_norm_sq_eq_frobNormSq] using
    pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) A B) 2
/-- Trace gate fidelity `ℱ(U, U_target) = |⟨U, U_target⟩_F|² / E²`, where `E = Fintype.card n`. -/
def traceFidelity (U U_target : Matrix m n ℂ) : ℝ :=
  Complex.normSq (frobInner U U_target) / ((Fintype.card n : ℝ) ^ 2)
/-- Definitional expansion of `traceFidelity`. -/
theorem traceFidelity_def (U U_target : Matrix m n ℂ) : traceFidelity U U_target =
    Complex.normSq (frobInner U U_target) / ((Fintype.card n : ℝ) ^ 2) := by rfl
/-- Trace fidelity is nonnegative for all matrices `U` and `U_target`. -/
theorem traceFidelity_nonneg (U U_target : Matrix m n ℂ) :
    0 ≤ traceFidelity U U_target := div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
/-- If every column of `U` is orthogonal to the corresponding column of `U_target`, then
`traceFidelity U U_target = 0`. -/
theorem traceFidelity_eq_zero_of_orthogonal_cols {U U_target : Matrix m n ℂ}
    (horth : ∀ j : n, (Uᴴ * U_target) j j = 0) : traceFidelity U U_target = 0 := by
  simp [traceFidelity_def, frobInner_def, Matrix.trace, horth]
/-- In particular, if `Uᴴ * U_target = 0`, then `traceFidelity U U_target = 0`. -/
theorem traceFidelity_eq_zero_of_conjTranspose_mul_eq_zero {U U_target : Matrix m n ℂ}
    (horth : Uᴴ * U_target = 0) : traceFidelity U U_target = 0 :=
  traceFidelity_eq_zero_of_orthogonal_cols fun j ↦ by simp [horth]
/-- Trace fidelity is invariant under independent global phase rotations on `U` and `U_target`. -/
theorem traceFidelity_phase_invariant (U U_target : Matrix m n ℂ) (φ₁ φ₂ : ℝ) :
    traceFidelity (Complex.exp (Complex.I * φ₁) • U)
      (Complex.exp (Complex.I * φ₂) • U_target) = traceFidelity U U_target := by
  have hexp (φ : ℝ) : Complex.normSq (Complex.exp (Complex.I * φ)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, mul_comm, Complex.norm_exp_ofReal_mul_I, one_pow]
  simp [traceFidelity_def, frobInner_smul_left, frobInner_smul_right, hexp]
/-- Trace fidelity `U ↦ traceFidelity U U_target` is convex on `Matrix m n ℂ` over `ℝ`. -/
theorem convexOn_traceFidelity (U_target : Matrix m n ℂ) :
    ConvexOn ℝ Set.univ (fun U : Matrix m n ℂ ↦ traceFidelity U U_target) := by
  let L : Matrix m n ℂ →ₗ[ℝ] ℂ :=
    { toFun := fun U ↦ frobInner U_target U
      map_add' := fun A B ↦ frobInner_add_right U_target A B
      map_smul' := fun r A ↦ frobInner_smul_right (r : ℂ) U_target A }
  have hnorm_sq : ConvexOn ℝ Set.univ (fun z : ℂ ↦ ‖z‖ ^ 2) :=
    (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).congr fun _ _ ↦ rfl
  refine ((hnorm_sq.comp_linearMap L).smul
    (inv_nonneg.mpr (sq_nonneg (Fintype.card n : ℝ)))).congr fun U _ ↦ ?_
  simp only [L, Function.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul,
    traceFidelity_def, div_eq_inv_mul, ← Complex.normSq_eq_norm_sq]
  rw [← star_frobInner U U_target, Complex.star_def, Complex.normSq_conj]
/-- Trace gate infidelity `ℐ(U, U_target) = 1 - ℱ(U, U_target)`. -/
def traceInfidelity (U U_target : Matrix m n ℂ) : ℝ := 1 - traceFidelity U U_target
/-- Definitional expansion of `traceInfidelity`. -/
theorem traceInfidelity_def (U U_target : Matrix m n ℂ) :
    traceInfidelity U U_target = 1 - traceFidelity U U_target := by rfl
/-- Trace infidelity `U ↦ traceInfidelity U U_target` is concave on `Matrix m n ℂ` over `ℝ`. -/
theorem concaveOn_traceInfidelity (U_target : Matrix m n ℂ) :
    ConcaveOn ℝ Set.univ (fun U : Matrix m n ℂ ↦ traceInfidelity U U_target) :=
  ((concaveOn_const (1 : ℝ) convex_univ).add (convexOn_traceFidelity U_target).neg).congr
    fun _ _ ↦ by simp [traceInfidelity_def, sub_eq_add_neg]
/-- Non-unitary scaling divergence: when `n` is nonempty and `⟨U, U_target⟩_F ≠ 0`, scaling `U`
by `c → +∞` drives `traceInfidelity ((c : ℂ) • U) U_target` to `-∞`. -/
theorem tendsto_traceInfidelity_smul_atBot [Nonempty n] {U U_target : Matrix m n ℂ}
    (hinner : frobInner U U_target ≠ 0) :
    Filter.Tendsto (fun c : ℝ ↦ traceInfidelity ((c : ℂ) • U) U_target)
      Filter.atTop Filter.atBot := by
  have hpos : 0 < Complex.normSq (frobInner U U_target) / ((Fintype.card n : ℝ) ^ 2) :=
    div_pos (Complex.normSq_pos.mpr hinner) (by positivity)
  have hmul := Filter.Tendsto.const_mul_atTop hpos (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  refine (Filter.tendsto_atBot_add_const_left Filter.atTop (1 : ℝ)
    (Filter.tendsto_neg_atTop_atBot.comp hmul)).congr fun c ↦ ?_
  simp only [Function.comp_apply, traceInfidelity_def, traceFidelity_def, frobInner_smul_left,
    Complex.star_def, Complex.conj_ofReal, map_mul, Complex.normSq_ofReal]; ring
/-- Generalized gate infidelity `ℐ_G(U, U_target) = ‖U‖_F² / E - |⟨U, U_target⟩_F|² / E²`,
remaining nonnegative even when `U` deviates from unitarity. -/
def generalizedInfidelity (U U_target : Matrix m n ℂ) : ℝ :=
  frobNormSq U / (Fintype.card n : ℝ) - traceFidelity U U_target
/-- Definitional expansion of `generalizedInfidelity`. -/
theorem generalizedInfidelity_def (U U_target : Matrix m n ℂ) : generalizedInfidelity U U_target =
    frobNormSq U / (Fintype.card n : ℝ) - traceFidelity U U_target := by rfl
/-- Generalized infidelity is nonnegative for every `U` whenever
`frobNormSq U_target ≤ Fintype.card n`. -/
theorem generalizedInfidelity_nonneg_of_frobNormSq_le {U U_target : Matrix m n ℂ}
    (hUt : frobNormSq U_target ≤ (Fintype.card n : ℝ)) :
    0 ≤ generalizedInfidelity U U_target := by
  rw [generalizedInfidelity_def, traceFidelity_def]
  rcases eq_or_ne (Fintype.card n) 0 with h0 | hne
  · simp [h0]
  · have hcard : (0 : ℝ) < Fintype.card n := by positivity
    rw [sub_nonneg, div_le_div_iff₀ (pow_pos hcard 2) hcard]
    calc Complex.normSq (frobInner U U_target) * (Fintype.card n : ℝ)
        ≤ (frobNormSq U * frobNormSq U_target) * (Fintype.card n : ℝ) :=
          mul_le_mul_of_nonneg_right (normSq_frobInner_le_mul_frobNormSq U U_target) hcard.le
      _ ≤ (frobNormSq U * (Fintype.card n : ℝ)) * (Fintype.card n : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUt (frobNormSq_nonneg U)) hcard.le
      _ = frobNormSq U * (Fintype.card n : ℝ) ^ 2 := by ring

section DecidableCol
variable [DecidableEq n]
/-- An isometric `m × n` matrix (`Uᴴ * U = 1`) has squared Frobenius norm `Fintype.card n`. -/
theorem frobNormSq_of_isometry {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) :
    frobNormSq U = Fintype.card n := by
  have htr : (Uᴴ * U).trace = (Fintype.card n : ℂ) := by simp [hU]
  rw [trace_conjTranspose_mul_self_eq_frobNormSq] at htr
  exact Complex.ofReal_injective (by simpa using htr)
open scoped Matrix.Norms.L2Operator in
/-- Squared spectral-to-Frobenius bound: `‖A‖₂² ≤ frobNormSq A`. -/
theorem l2_opNorm_sq_le_frobNormSq (A : Matrix m n ℂ) : ‖A‖ ^ 2 ≤ frobNormSq A := by
  have hbound : ‖A‖ ≤ Real.sqrt (frobNormSq A) := by
    rw [Matrix.l2_opNorm_def]
    let T := (Matrix.toEuclideanLin (𝕜 := ℂ) (m := m) (n := n)).trans
      LinearMap.toContinuousLinearMap A
    refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) fun x ↦ ?_
    have hsq : ‖T x‖ ^ 2 ≤ (Real.sqrt (frobNormSq A) * ‖x‖) ^ 2 := by
      have hlhs : ‖T x‖ ^ 2 = ∑ i : m, ‖(A *ᵥ x.ofLp) i‖ ^ 2 := by
        simpa [T, Matrix.toLpLin_apply] using PiLp.norm_sq_eq_of_L2 (β := fun _ : m ↦ ℂ) (T x)
      rw [hlhs, mul_pow, Real.sq_sqrt (frobNormSq_nonneg A), frobNormSq_def, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      let rowVec : EuclideanSpace ℂ n := WithLp.toLp 2 fun j ↦ star (A i j)
      have hinner : (A *ᵥ x.ofLp) i = ⟪rowVec, x⟫_ℂ := by
        simp [Matrix.mulVec, dotProduct, rowVec, PiLp.inner_apply, mul_comm]
      have hrow : ‖rowVec‖ ^ 2 = ∑ j : n, Complex.normSq (A i j) := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [rowVec, Complex.normSq_eq_norm_sq]
      rw [hinner, ← hrow, ← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm rowVec x) 2
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans_eq (Real.sq_sqrt (frobNormSq_nonneg A))
open scoped Matrix.Norms.L2Operator in
/-- Spectral-to-Frobenius norm inequality `‖A‖₂ ≤ ‖A‖_F`. -/
theorem l2_opNorm_le_sqrt_frobNormSq (A : Matrix m n ℂ) : ‖A‖ ≤ Real.sqrt (frobNormSq A) :=
  Real.le_sqrt_of_sq_le (l2_opNorm_sq_le_frobNormSq A)
open scoped Matrix.Norms.L2Operator in
/-- Companion Frobenius-to-spectral bound `‖A‖_F² ≤ card(m) * card(n) * ‖A‖₂²`. -/
theorem frobNormSq_le_card_mul_l2_opNorm_sq (A : Matrix m n ℂ) :
    frobNormSq A ≤ (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by
  rw [frobNormSq_def]
  calc ∑ i : m, ∑ j : n, Complex.normSq (A i j) ≤ ∑ _i : m, ∑ _j : n, ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.norm_apply_le_l2_opNorm A i j) 2
    _ = (Fintype.card m : ℝ) * (Fintype.card n : ℝ) * ‖A‖ ^ 2 := by simp [mul_assoc]
/-- When `U` and `U_target` have orthonormal columns, `traceFidelity U U_target ≤ 1`. -/
theorem traceFidelity_le_one {U U_target : Matrix m n ℂ}
    (hU : Uᴴ * U = 1) (hUt : U_targetᴴ * U_target = 1) : traceFidelity U U_target ≤ 1 := by
  rw [traceFidelity_def]
  rcases eq_or_ne (Fintype.card n) 0 with h0 | hne
  · simp [h0]
  · have hpos : (0 : ℝ) < (Fintype.card n : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    calc Complex.normSq (frobInner U U_target)
        ≤ frobNormSq U * frobNormSq U_target := normSq_frobInner_le_mul_frobNormSq U U_target
      _ = (Fintype.card n : ℝ) ^ 2 := by
        rw [frobNormSq_of_isometry hU, frobNormSq_of_isometry hUt, sq]
/-- Trace infidelity is nonnegative whenever `U` and `U_target` have orthonormal columns. -/
theorem traceInfidelity_nonneg {U U_target : Matrix m n ℂ}
    (hU : Uᴴ * U = 1) (hUt : U_targetᴴ * U_target = 1) : 0 ≤ traceInfidelity U U_target :=
  sub_nonneg.mpr (traceFidelity_le_one hU hUt)
/-- Generalized infidelity is nonnegative for **all** matrices `U` whenever
`U_targetᴴ * U_target = 1`. -/
theorem generalizedInfidelity_nonneg {U_target : Matrix m n ℂ} (hUt : U_targetᴴ * U_target = 1)
    (U : Matrix m n ℂ) : 0 ≤ generalizedInfidelity U U_target :=
  generalizedInfidelity_nonneg_of_frobNormSq_le (frobNormSq_of_isometry hUt).le
/-- Exact orthogonal-projection identity for `generalizedInfidelity`: when `n` is nonempty and
`U_targetᴴ * U_target = 1`, `generalizedInfidelity U U_target` equals `1 / E` times the squared
Frobenius norm of the component of `U` Frobenius-orthogonal to `U_target`. -/
theorem generalizedInfidelity_eq_frobNormSq_sub_proj [Nonempty n] {U_target : Matrix m n ℂ}
    (hUt : U_targetᴴ * U_target = 1) (U : Matrix m n ℂ) :
    generalizedInfidelity U U_target =
      frobNormSq (U - (frobInner U_target U / (Fintype.card n : ℂ)) • U_target) /
        (Fintype.card n : ℝ) := by
  have hE : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEC : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let c : ℂ := frobInner U_target U / (Fintype.card n : ℂ)
  have hnorm : (frobNormSq (U - c • U_target) : ℂ) =
      (frobNormSq U : ℂ) - Complex.normSq (frobInner U U_target) / (Fintype.card n : ℂ) := by
    rw [← frobInner_self_eq_frobNormSq (U - c • U_target), frobInner_sub_left, frobInner_sub_right,
      frobInner_sub_right, frobInner_smul_left, frobInner_smul_right, frobInner_smul_left,
      frobInner_smul_right, frobInner_self_eq_frobNormSq, frobInner_self_eq_frobNormSq,
      frobNormSq_of_isometry hUt]
    have hUtU : frobInner U_target U = star (frobInner U U_target) :=
      (star_frobInner U U_target).symm
    dsimp only [c]
    rw [hUtU, star_div₀, star_star, star_natCast, Complex.star_def, Complex.normSq_eq_conj_mul_self]
    push_cast; field_simp [hEC]; ring
  have hre : frobNormSq (U - c • U_target) =
      frobNormSq U - Complex.normSq (frobInner U U_target) / (Fintype.card n : ℝ) :=
    Complex.ofReal_injective (by push_cast; exact hnorm)
  change generalizedInfidelity U U_target = frobNormSq (U - c • U_target) / (Fintype.card n : ℝ)
  rw [hre, generalizedInfidelity_def, traceFidelity_def]; field_simp [hE]
/-- Generalized infidelity `U ↦ generalizedInfidelity U U_target` is convex on `Matrix m n ℂ`
over `ℝ` whenever `U_targetᴴ * U_target = 1`. -/
theorem convexOn_generalizedInfidelity {U_target : Matrix m n ℂ} (hUt : U_targetᴴ * U_target = 1) :
    ConvexOn ℝ Set.univ (fun U : Matrix m n ℂ ↦ generalizedInfidelity U U_target) := by
  by_cases hn : Nonempty n
  · let P : Matrix m n ℂ →ₗ[ℝ] Matrix m n ℂ :=
      { toFun := fun U ↦ U - (frobInner U_target U / (Fintype.card n : ℂ)) • U_target
        map_add' := fun A B ↦ by rw [frobInner_add_right, add_div, add_smul]; abel
        map_smul' := fun r A ↦ by
          have hr : frobInner U_target (r • A) = (r : ℂ) * frobInner U_target A :=
            frobInner_smul_right (r : ℂ) U_target A
          simp only [RingHom.id_apply, smul_sub, hr, mul_div_assoc]
          congr 1; ext i j; simp [Complex.real_smul, mul_assoc] }
    have hfrob : ConvexOn ℝ Set.univ (frobNormSq : Matrix m n ℂ → ℝ) := by
      open scoped Matrix.Norms.Frobenius in
      exact (convexOn_univ_norm.pow (fun _ _ ↦ norm_nonneg _) 2).congr fun A _ ↦ by
        simp only [Pi.pow_apply, frobenius_norm_sq_eq_frobNormSq]
    refine ((hfrob.comp_linearMap P).smul
      (inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card n)))).congr fun U _ ↦ ?_
    rw [generalizedInfidelity_eq_frobNormSq_sub_proj hUt U, div_eq_inv_mul]; rfl
  · have hemp : Fintype.card n = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hn)
    have hzero : (fun U : Matrix m n ℂ ↦ generalizedInfidelity U U_target) = fun _ ↦ 0 := by
      ext U; simp [generalizedInfidelity_def, traceFidelity_def, hemp]
    rw [hzero]; exact convexOn_const 0 convex_univ

section NonemptyCol
variable [Nonempty n]
/-- An isometry `U` (`Uᴴ * U = 1`) on a nonempty subspace `n` achieves unit fidelity with itself. -/
@[simp] theorem traceFidelity_self_eq_one {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) :
    traceFidelity U U = 1 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [traceFidelity_def, frobInner_def, hU, Matrix.trace_one, Complex.normSq_natCast, ← sq,
    div_self (pow_ne_zero 2 hcard)]
/-- On a nonempty domain subspace, `generalizedInfidelity` coincides with `traceInfidelity`
whenever `U` has orthonormal columns (`Uᴴ * U = 1`). -/
theorem generalizedInfidelity_eq_traceInfidelity_of_isometry {U : Matrix m n ℂ} (hU : Uᴴ * U = 1)
    (U_target : Matrix m n ℂ) : generalizedInfidelity U U_target = traceInfidelity U U_target := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [generalizedInfidelity_def, frobNormSq_of_isometry hU, div_self hcard, traceInfidelity_def]
/-- On a nonempty domain subspace with `U_targetᴴ * U_target = 1`,
`generalizedInfidelity U U_target` vanishes iff `U` is a complex scalar multiple of `U_target`. -/
theorem generalizedInfidelity_eq_zero_iff {U U_target : Matrix m n ℂ}
    (hUt : U_targetᴴ * U_target = 1) :
    generalizedInfidelity U U_target = 0 ↔ ∃ c : ℂ, U = c • U_target := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [generalizedInfidelity_eq_frobNormSq_sub_proj hUt U, div_eq_zero_iff, or_iff_left hcard,
    frobNormSq_eq_zero_iff, sub_eq_zero]
  refine ⟨fun h ↦ ⟨frobInner U_target U / (Fintype.card n : ℂ), h⟩, ?_⟩
  rintro ⟨c, rfl⟩
  have hcardC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [frobInner_smul_right, frobInner_self_eq_frobNormSq, frobNormSq_of_isometry hUt]
  push_cast; rw [mul_div_cancel_right₀ c hcardC]
/-- On a nonempty domain subspace, two isometric matrices `U` and `U_target` achieve unit trace
fidelity if and only if they agree up to a global phase `e^{i φ}`. -/
theorem traceFidelity_eq_one_iff {U U_target : Matrix m n ℂ} (hU : Uᴴ * U = 1)
    (hUt : U_targetᴴ * U_target = 1) :
    traceFidelity U U_target = 1 ↔ ∃ φ : ℝ, U = Complex.exp (Complex.I * φ) • U_target := by
  have hgen : traceFidelity U U_target = 1 ↔ generalizedInfidelity U U_target = 0 := by
    rw [generalizedInfidelity_eq_traceInfidelity_of_isometry hU U_target, traceInfidelity_def,
      sub_eq_zero, eq_comm]
  rw [hgen, generalizedInfidelity_eq_zero_iff hUt]
  refine ⟨?_, fun ⟨φ, hφ⟩ ↦ ⟨Complex.exp (Complex.I * φ), hφ⟩⟩
  rintro ⟨c, rfl⟩
  have hcard : (Fintype.card n : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnormSq : Complex.normSq c = 1 := by
    have h1 := frobNormSq_of_isometry hU
    rw [frobNormSq_smul, frobNormSq_of_isometry hUt] at h1
    exact mul_right_cancel₀ hcard (h1.trans (one_mul _).symm)
  have hc_norm : ‖c‖ = 1 := by
    have hsq : ‖c‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg c]
  refine ⟨c.arg, ?_⟩
  have harg := Complex.norm_mul_exp_arg_mul_I c
  rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at harg; rw [harg]
/-- Perturbation invariance along `U_target`: adding any scalar multiple `c • U_target` leaves
`generalizedInfidelity` unchanged when `n` is nonempty and `U_targetᴴ * U_target = 1`. -/
theorem generalizedInfidelity_smul_target_add {U_target : Matrix m n ℂ}
    (hUt : U_targetᴴ * U_target = 1) (c : ℂ) (ΔU : Matrix m n ℂ) :
    generalizedInfidelity (c • U_target + ΔU) U_target = generalizedInfidelity ΔU U_target := by
  have hcardC : (Fintype.card n : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [generalizedInfidelity_eq_frobNormSq_sub_proj hUt (c • U_target + ΔU),
    generalizedInfidelity_eq_frobNormSq_sub_proj hUt ΔU]
  congr 2
  rw [frobInner_add_right, frobInner_smul_right, frobInner_self_eq_frobNormSq,
    frobNormSq_of_isometry hUt]
  push_cast; rw [add_div, mul_div_cancel_right₀ c hcardC, add_smul]; abel
/-- Quadratic state-error bound for generalized infidelity:
`generalizedInfidelity (c • U_target + ΔU) U_target ≤ ‖ΔU‖_F² / E`. -/
theorem generalizedInfidelity_smul_target_add_le {U_target : Matrix m n ℂ}
    (hUt : U_targetᴴ * U_target = 1) (c : ℂ) (ΔU : Matrix m n ℂ) :
    generalizedInfidelity (c • U_target + ΔU) U_target ≤ frobNormSq ΔU / (Fintype.card n : ℝ) := by
  rw [generalizedInfidelity_smul_target_add hUt c ΔU, generalizedInfidelity_def]
  exact sub_le_self _ (traceFidelity_nonneg ΔU U_target)
/-- Quadratic state-error bound for trace infidelity of isometric gates: for every phase `φ : ℝ`,
`traceInfidelity U U_target ≤ ‖U - e^{i φ} U_target‖_F² / E`. -/
theorem traceInfidelity_le_frobNormSq_sub_phase_div {U U_target : Matrix m n ℂ} (hU : Uᴴ * U = 1)
    (hUt : U_targetᴴ * U_target = 1) (φ : ℝ) :
    traceInfidelity U U_target ≤
      frobNormSq (U - Complex.exp (Complex.I * φ) • U_target) / (Fintype.card n : ℝ) := by
  rw [← generalizedInfidelity_eq_traceInfidelity_of_isometry hU U_target]
  have hdecomp : U = Complex.exp (Complex.I * φ) • U_target +
      (U - Complex.exp (Complex.I * φ) • U_target) := by abel
  conv_lhs => rw [hdecomp]
  exact generalizedInfidelity_smul_target_add_le hUt (Complex.exp (Complex.I * φ))
    (U - Complex.exp (Complex.I * φ) • U_target)
end NonemptyCol
end DecidableCol
end Fidelity

/-! ### 4. Guard-subspace leakage penalty -/
section GuardPenalty
variable {m n : Type*} [Fintype m] [Fintype n]
/-- Time-averaged guard-subspace leakage penalty
`𝒢(U) = T⁻¹ ∫₀ᵀ Re ⟨U(t), W U(t)⟩_F dt` over `[0, T]`. -/
def guardPenalty (T : ℝ) (W : Matrix m m ℂ) (U : ℝ → Matrix m n ℂ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, (frobInner (U t) (W * U t)).re
/-- Definitional expansion of `guardPenalty`. -/
theorem guardPenalty_def (T : ℝ) (W : Matrix m m ℂ) (U : ℝ → Matrix m n ℂ) :
    guardPenalty T W U = T⁻¹ * ∫ t in (0 : ℝ)..T, (frobInner (U t) (W * U t)).re := by rfl
/-- When the guard weight matrix `W` is Hermitian, `⟨A, W A⟩_F` has zero imaginary part. -/
theorem im_frobInner_mul_eq_zero_of_isHermitian {W : Matrix m m ℂ} (hW : W.IsHermitian)
    (A : Matrix m n ℂ) : (frobInner A (W * A)).im = 0 := by
  have hconj : star (frobInner A (W * A)) = frobInner A (W * A) := by
    rw [star_frobInner, frobInner_def, frobInner_def, Matrix.conjTranspose_mul, hW.eq,
      Matrix.mul_assoc]
  exact Complex.conj_eq_iff_im.mp hconj
/-- When `W` is Hermitian, `⟨A, W A⟩_F` equals its real part cast back to `ℂ`. -/
theorem ofReal_re_frobInner_mul_of_isHermitian {W : Matrix m m ℂ} (hW : W.IsHermitian)
    (A : Matrix m n ℂ) : ((frobInner A (W * A)).re : ℂ) = frobInner A (W * A) := by
  apply Complex.ext <;> simp [im_frobInner_mul_eq_zero_of_isHermitian hW A]
private lemma frobInner_mul_eq_sum_cols (W : Matrix m m ℂ) (A : Matrix m n ℂ) :
    frobInner A (W * A) = ∑ j : n, star (fun i ↦ A i j) ⬝ᵥ (W *ᵥ fun i ↦ A i j) := by
  simp only [frobInner_def, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, dotProduct, Pi.star_apply, Matrix.mulVec]
/-- When `W` is positive semidefinite, `Re ⟨A, W A⟩_F` is nonnegative. -/
theorem re_frobInner_mul_nonneg {W : Matrix m m ℂ} (hW : W.PosSemidef) (A : Matrix m n ℂ) :
    0 ≤ (frobInner A (W * A)).re := by
  rw [frobInner_mul_eq_sum_cols, Complex.re_sum]
  exact Finset.sum_nonneg fun j _ ↦ hW.re_dotProduct_nonneg (fun i ↦ A i j)
/-- For positive semidefinite `W`, `Re ⟨A, W A⟩_F = 0` if and only if `W * A = 0`. -/
theorem re_frobInner_mul_eq_zero_iff {W : Matrix m m ℂ} (hW : W.PosSemidef) (A : Matrix m n ℂ) :
    (frobInner A (W * A)).re = 0 ↔ W * A = 0 := by
  rw [frobInner_mul_eq_sum_cols, Complex.re_sum]
  refine (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun j : n ↦ (star (fun i ↦ A i j) ⬝ᵥ (W *ᵥ fun i ↦ A i j)).re)
    (fun j _ ↦ hW.re_dotProduct_nonneg (fun i ↦ A i j))).trans ?_
  have hcol : ∀ j : n, (star (fun i ↦ A i j) ⬝ᵥ (W *ᵥ fun i ↦ A i j)).re = 0 ↔
      W *ᵥ (fun i ↦ A i j) = 0 := fun j ↦
    Iff.trans ⟨fun hre ↦ Complex.ext hre
      (RCLike.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg (fun i ↦ A i j))).2,
      fun hz ↦ by simp [hz]⟩ hW.dotProduct_mulVec_zero_iff
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ congrFun ((hcol j).mp (h j (Finset.mem_univ j))) i,
    fun h j _ ↦ (hcol j).mpr (funext fun i ↦ ?_)⟩
  change (W * A) i j = 0; rw [h]; rfl
/-- Diagonal weight expansion of `Re ⟨A, W A⟩_F` when `W = Matrix.diagonal (fun i ↦ (w i : ℂ))`. -/
theorem re_frobInner_diagonal_mul_eq_sum [DecidableEq m] (w : m → ℝ) (A : Matrix m n ℂ) :
    (frobInner A (Matrix.diagonal (fun i ↦ (w i : ℂ)) * A)).re =
      ∑ i : m, w i * ∑ j : n, Complex.normSq (A i j) := by
  have hc : frobInner A (Matrix.diagonal (fun i ↦ (w i : ℂ)) * A) =
      ((∑ i : m, w i * ∑ j : n, Complex.normSq (A i j) : ℝ) : ℂ) := by
    rw [frobInner_eq_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.diagonal_mul, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Complex.star_def, ← mul_assoc, mul_comm _ (w i : ℂ), mul_assoc,
      Complex.normSq_eq_conj_mul_self]
  rw [hc, Complex.ofReal_re]
/-- Diagonal weight expansion of `guardPenalty` for `W = Matrix.diagonal (fun i ↦ (w i : ℂ))`. -/
theorem guardPenalty_diagonal_eq [DecidableEq m] (T : ℝ) (w : m → ℝ) (U : ℝ → Matrix m n ℂ) :
    guardPenalty T (Matrix.diagonal (fun i ↦ (w i : ℂ))) U =
      T⁻¹ * ∫ t in (0 : ℝ)..T, ∑ i : m, w i * ∑ j : n, Complex.normSq (U t i j) := by
  simp_rw [guardPenalty_def, re_frobInner_diagonal_mul_eq_sum]
/-- For `0 < T` and positive semidefinite `W`, `guardPenalty T W U` is nonnegative. -/
theorem guardPenalty_nonneg {T : ℝ} (hT : 0 < T) {W : Matrix m m ℂ} (hW : W.PosSemidef)
    (U : ℝ → Matrix m n ℂ) : 0 ≤ guardPenalty T W U :=
  mul_nonneg (inv_nonneg.mpr hT.le)
    (intervalIntegral.integral_nonneg_of_forall hT.le fun t ↦ re_frobInner_mul_nonneg hW (U t))
/-- Exact zero-leakage characterization: when `0 < T`, `W` is positive semidefinite, and `U` is
continuous on `[0, T]`, `guardPenalty T W U = 0` iff `W * U t = 0` for all `t ∈ [0, T]`. -/
theorem guardPenalty_eq_zero_iff {T : ℝ} (hT : 0 < T) {W : Matrix m m ℂ} (hW : W.PosSemidef)
    {U : ℝ → Matrix m n ℂ} (hU : ContinuousOn U (Set.Icc 0 T)) :
    guardPenalty T W U = 0 ↔ ∀ t ∈ Set.Icc 0 T, W * U t = 0 := by
  rw [guardPenalty_def, mul_eq_zero, inv_eq_zero, or_iff_right hT.ne']
  set g : ℝ → ℝ := fun t ↦ (frobInner (U t) (W * U t)).re
  have hgc : ContinuousOn g (Set.Icc 0 T) :=
    (Complex.continuous_re.comp
      (continuous_id.matrix_conjTranspose.matrix_mul
        (continuous_const.matrix_mul continuous_id)).matrix_trace).comp_continuousOn hU
  have hgnn : ∀ t, 0 ≤ g t := fun t ↦ re_frobInner_mul_nonneg hW (U t)
  refine ⟨fun hint t ht ↦ ?_, fun hzero ↦ ?_⟩
  · rw [← re_frobInner_mul_eq_zero_iff hW (U t)]
    by_contra hne
    have hlt : (∫ s in (0 : ℝ)..T, (0 : ℝ)) < ∫ s in (0 : ℝ)..T, g s :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
        continuousOn_const hgc (fun s _ ↦ hgnn s) ⟨t, ht, lt_of_le_of_ne (hgnn t) (Ne.symm hne)⟩
    simp [hint] at hlt
  · have hcongr : ∫ s in (0 : ℝ)..T, g s = ∫ s in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr ?_
      rw [Set.uIcc_of_le hT.le]
      exact fun s hs ↦ (re_frobInner_mul_eq_zero_iff hW (U s)).mpr (hzero s hs)
    simp [hcongr]
end GuardPenalty

end Papers.arxiv_2505_09857
