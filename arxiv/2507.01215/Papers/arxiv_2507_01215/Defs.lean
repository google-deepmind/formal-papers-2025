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

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2507_01215.MatrixFidelity
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Quantum Propagators, Bipartite Hamiltonians, Gate Fidelities, and Uncertainty Bounds

Core definitions and API for Schrödinger unitary propagators, open bipartite system-bath
Hamiltonians, state/worst-case/Haar-average/nominal gate fidelities, interaction-picture dynamics,
and time-bandwidth uncertainty bounds on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(re-exporting `Papers.arxiv_2507_01215.MatrixFidelity`).

## Main declarations

* `Papers.arxiv_2507_01215.IsSchrodingerPropagator`, `Papers.arxiv_2507_01215.constPropagator`,
  `Papers.arxiv_2507_01215.evolvedState`: linear Schrödinger propagator predicate
  `U'(t) = -i H(t) U(t), U(0) = 1` on `[0, T]`, unitarity preservation for Hermitian `H(t)`,
  Grönwall uniqueness, and constant-Hamiltonian exponential propagators.
* `Papers.arxiv_2507_01215.controlSystemHamiltonian`,
  `Papers.arxiv_2507_01215.couplingHamiltonian`,
  `Papers.arxiv_2507_01215.uncertaintyHamiltonian`,
  `Papers.arxiv_2507_01215.bipartiteHamiltonian`: open bipartite system-bath Hamiltonian
  decomposition.
* `Papers.arxiv_2507_01215.desiredState`, `Papers.arxiv_2507_01215.gateStateFidelity`,
  `Papers.arxiv_2507_01215.bipartiteStateFidelity`,
  `Papers.arxiv_2507_01215.worstCaseFidelity`, `Papers.arxiv_2507_01215.averageFidelity`,
  `Papers.arxiv_2507_01215.nominalFidelity`, `Papers.arxiv_2507_01215.nominalFidelitySq`,
  `Papers.arxiv_2507_01215.wcFidelityLowerBound`,
  `Papers.arxiv_2507_01215.avgFidelityLowerBound`: pure-state, worst-case, Haar-averaged, and
  nominal gate fidelities together with their operator-norm and Frobenius-norm lower bounds.
* `Papers.arxiv_2507_01215.interactionUnitary`,
  `Papers.arxiv_2507_01215.interactionCoherentHam`,
  `Papers.arxiv_2507_01215.interactionSysOp`, `Papers.arxiv_2507_01215.interactionBathOp`,
  `Papers.arxiv_2507_01215.interactionCouplingHam`,
  `Papers.arxiv_2507_01215.interactionUncertaintyHam`, `Papers.arxiv_2507_01215.timeAvg`,
  `Papers.arxiv_2507_01215.effectiveTimeBandwidth`,
  `Papers.arxiv_2507_01215.performanceLimitBound`,
  `Papers.arxiv_2507_01215.unclampedPerformanceBound`: interaction-picture operators, time
  averaging, effective time-bandwidth product `T Ω_bnd`, and universal fidelity lower bound `F_lb`.

## Source correspondence

Corresponds to `arXiv:2507.01215v2` (`final.tex`):
* Section 2: `\label{eq:Uevo}`, `\label{eq:Hsbalf}`.
* Section 3: `\label{eq:psiout}`, `\label{eq:low}`.
* Section 4: `\label{eq:avg mag}`, `\label{eq:Fbnd}`.

## Formalization notes

None in this module (see `Papers/arxiv_2507_01215/README.md` for downstream equation notes).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_01215

open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator
open TauCeti.Probability

/-- Real normed algebra structure on `Matrix n n ℂ` induced by the `ℓ²` operator norm. -/
local instance instL2OpNormedAlgebraReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### 1. Linear Schrödinger propagators and open bipartite Hamiltonians -/

section PropagatorsAndHamiltonians

/-- `IsSchrodingerPropagator H U T` means `U : ℝ → Matrix n n ℂ` is continuous on `[0, T]`, starts
at `U 0 = 1`, and satisfies the Schrödinger matrix differential equation
`U'(t) = -i H(t) U(t)` within `[0, T]` at every `t ∈ [0, T]`. -/
def IsSchrodingerPropagator {n : Type*} [Fintype n] [DecidableEq n]
    (H U : ℝ → Matrix n n ℂ) (T : ℝ) : Prop :=
  ContinuousOn U (Icc 0 T) ∧ U 0 = 1 ∧
    ∀ t ∈ Icc 0 T, HasDerivWithinAt U (-Complex.I • (H t * U t)) (Icc 0 T) t

theorem isSchrodingerPropagator_def {n : Type*} [Fintype n] [DecidableEq n]
    (H U : ℝ → Matrix n n ℂ) (T : ℝ) :
    IsSchrodingerPropagator H U T =
      (ContinuousOn U (Icc 0 T) ∧ U 0 = 1 ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt U (-Complex.I • (H t * U t)) (Icc 0 T) t) := by
  rfl

@[simp]
theorem isSchrodingerPropagator_iff {n : Type*} [Fintype n] [DecidableEq n]
    {H U : ℝ → Matrix n n ℂ} {T : ℝ} :
    IsSchrodingerPropagator H U T ↔
      ContinuousOn U (Icc 0 T) ∧ U 0 = 1 ∧
        ∀ t ∈ Icc 0 T, HasDerivWithinAt U (-Complex.I • (H t * U t)) (Icc 0 T) t :=
  Iff.rfl

/-- Helper converting `HasDerivWithinAt` on `Icc a b` to `Ici t` for `t ∈ Ico a b`. -/
theorem hasDerivWithinAt_Ici_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Ico a b)
    (hd : HasDerivWithinAt f f' (Icc a b) t) :
    HasDerivWithinAt f f' (Ici t) t :=
  hd.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)

/-- Conjugate transposition as a continuous `ℝ`-linear map on `Matrix n n ℂ`. -/
def conjTransposeCLM (n : Type*) [Fintype n] [DecidableEq n] :
    Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
  LinearMap.mkContinuous
    { toFun := conjTranspose
      map_add' := conjTranspose_add
      map_smul' := fun r M ↦ by simp }
    1 (fun M ↦ by simp [l2_opNorm_conjTranspose])

@[simp]
theorem conjTransposeCLM_apply {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ) :
    conjTransposeCLM n M = Mᴴ := by
  rfl

/-- Any Schrödinger propagator of a Hermitian Hamiltonian `H(t)` on `[0, T]` takes values in
`Matrix.unitaryGroup n ℂ` for every `t ∈ [0, T]`. -/
theorem IsSchrodingerPropagator.mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H U : ℝ → Matrix n n ℂ} {T : ℝ} (hU : IsSchrodingerPropagator H U T)
    (hH : ∀ t ∈ Icc 0 T, (H t).IsHermitian) :
    ∀ t ∈ Icc 0 T, U t ∈ Matrix.unitaryGroup n ℂ := by
  rcases hU with ⟨hU_cont, hU0, hU_deriv⟩
  set G : ℝ → Matrix n n ℂ := fun t ↦ (U t)ᴴ * U t - 1
  have hG_deriv : ∀ t ∈ Icc 0 T, HasDerivWithinAt G 0 (Icc 0 T) t := by
    intro t ht
    have hdU := hU_deriv t ht
    have hdUstar : HasDerivWithinAt (fun s ↦ (U s)ᴴ) ((-Complex.I • (H t * U t))ᴴ) (Icc 0 T) t :=
      (conjTransposeCLM n).hasFDerivAt.comp_hasDerivWithinAt t hdU
    have hmul : HasDerivWithinAt (fun s ↦ (U s)ᴴ * U s)
        (((-Complex.I • (H t * U t))ᴴ) * U t + (U t)ᴴ * (-Complex.I • (H t * U t))) (Icc 0 T) t :=
      hdUstar.mul hdU
    have hzero :
        ((-Complex.I • (H t * U t))ᴴ) * U t + (U t)ᴴ * (-Complex.I • (H t * U t)) = 0 := by
      rw [conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
        conjTranspose_mul, (hH t ht).eq]
      ext i j
      simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
    have hsub := hmul.sub_const (1 : Matrix n n ℂ)
    rw [hzero] at hsub
    exact hsub
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    have hstar_cont : ContinuousOn (fun s ↦ (U s)ᴴ) (Icc 0 T) :=
      (conjTransposeCLM n).continuous.comp_continuousOn hU_cont
    exact (hstar_cont.mul hU_cont).sub continuousOn_const
  have hG_eq : ∀ t ∈ Icc 0 T, G t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (f' := fun _ ↦ 0) (K := 0) hG_cont
      (fun t ht ↦ hasDerivWithinAt_Ici_of_Icc ht (hG_deriv t (Ico_subset_Icc_self ht)))
      (by simp [G, hU0]) (fun _ _ ↦ by simp)
  intro t ht
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose]
  exact sub_eq_zero.mp (hG_eq t ht)

/-- Uniqueness of solutions to the Schrödinger propagator equation for bounded `H` on `[0, T]`. -/
theorem IsSchrodingerPropagator.unique_of_bounded {n : Type*} [Fintype n] [DecidableEq n]
    {H U₁ U₂ : ℝ → Matrix n n ℂ} {T M : ℝ}
    (h₁ : IsSchrodingerPropagator H U₁ T) (h₂ : IsSchrodingerPropagator H U₂ T)
    (hbdd : ∀ t ∈ Ico 0 T, ‖H t‖ ≤ M) :
    EqOn U₁ U₂ (Icc 0 T) := by
  rcases h₁ with ⟨hc₁, h0₁, hd₁⟩
  rcases h₂ with ⟨hc₂, h0₂, hd₂⟩
  have hdiff_zero : ∀ t ∈ Icc 0 T, U₁ t - U₂ t = 0 :=
    eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      (f' := fun t ↦ -Complex.I • (H t * U₁ t) - -Complex.I • (H t * U₂ t)) (K := max M 0)
      (hc₁.sub hc₂)
      (fun t ht ↦ (hasDerivWithinAt_Ici_of_Icc ht (hd₁ t (Ico_subset_Icc_self ht))).sub
        (hasDerivWithinAt_Ici_of_Icc ht (hd₂ t (Ico_subset_Icc_self ht))))
      (by simp [h0₁, h0₂])
      (fun t ht ↦ by
        have hsub : -Complex.I • (H t * U₁ t) - -Complex.I • (H t * U₂ t) =
            -Complex.I • (H t * (U₁ t - U₂ t)) := by
          rw [← smul_sub, Matrix.mul_sub]
        rw [hsub, norm_smul, norm_neg, Complex.norm_I, one_mul]
        exact (l2_opNorm_mul (H t) (U₁ t - U₂ t)).trans
          (mul_le_mul_of_nonneg_right ((hbdd t ht).trans (le_max_left M 0)) (norm_nonneg _)))
  intro t ht
  exact sub_eq_zero.mp (hdiff_zero t ht)

/-- Constant-Hamiltonian propagator `t ↦ exp(-i t H₀)` on `Matrix n n ℂ`. -/
def constPropagator {n : Type*} [Fintype n] [DecidableEq n] (H₀ : Matrix n n ℂ) (t : ℝ) :
    Matrix n n ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀)

theorem constPropagator_def {n : Type*} [Fintype n] [DecidableEq n] (H₀ : Matrix n n ℂ) (t : ℝ) :
    constPropagator H₀ t = NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₀) := by
  rfl

@[simp]
theorem constPropagator_zero {n : Type*} [Fintype n] [DecidableEq n] (H₀ : Matrix n n ℂ) :
    constPropagator H₀ 0 = 1 := by
  simp [constPropagator_def]

/-- `constPropagator H₀` solves the Schrödinger propagator equation `U'(t) = -i H₀ U(t)` on
`[0, T]` for every `T : ℝ`. -/
theorem isSchrodingerPropagator_constPropagator {n : Type*} [Fintype n] [DecidableEq n]
    (H₀ : Matrix n n ℂ) (T : ℝ) :
    IsSchrodingerPropagator (fun _ ↦ H₀) (constPropagator H₀) T := by
  have hsmul : ∀ s : ℝ, (-Complex.I * (s : ℂ)) • H₀ = s • (-Complex.I • H₀) := fun s ↦ by
    ext a b
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hderiv : ∀ t : ℝ,
      HasDerivAt (constPropagator H₀) (-Complex.I • (H₀ * constPropagator H₀ t)) t := by
    intro t
    have hrewrite : constPropagator H₀ = fun s : ℝ ↦ NormedSpace.exp (s • (-Complex.I • H₀)) := by
      ext s i j
      rw [constPropagator_def, hsmul s]
    have ht : NormedSpace.exp (t • (-Complex.I • H₀)) = constPropagator H₀ t :=
      (congr_fun hrewrite t).symm
    have hd := hasDerivAt_exp_smul_const' (-Complex.I • H₀) t
    rw [← hrewrite, ht, Matrix.smul_mul] at hd
    exact hd
  refine ⟨fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt, constPropagator_zero H₀,
    fun t _ ↦ (hderiv t).hasDerivWithinAt⟩

/-- Final-time evolved state vector `U(T) |ψ_in⟩` on `EuclideanSpace ℂ n`. -/
def evolvedState {n : Type*} [Fintype n] [DecidableEq n] (U : ℝ → Matrix n n ℂ) (T : ℝ)
    (ψ_in : EuclideanSpace ℂ n) : EuclideanSpace ℂ n :=
  (U T).toEuclideanLin ψ_in

@[simp]
theorem evolvedState_apply {n : Type*} [Fintype n] [DecidableEq n] (U : ℝ → Matrix n n ℂ) (T : ℝ)
    (ψ_in : EuclideanSpace ℂ n) :
    evolvedState U T ψ_in = (U T).toEuclideanLin ψ_in := by
  rfl

/-- Control-linear nominal system Hamiltonian `H_S(t) = H_{S,0} + ∑ j, v_j(t) H_{S,j}`. -/
def controlSystemHamiltonian {nS ctrlIdx : Type*} [Fintype ctrlIdx]
    (H_S0 : Matrix nS nS ℂ) (H_Sj : ctrlIdx → Matrix nS nS ℂ)
    (v : ctrlIdx → ℝ → ℝ) (t : ℝ) : Matrix nS nS ℂ :=
  H_S0 + ∑ j, (v j t : ℂ) • H_Sj j

@[simp]
theorem controlSystemHamiltonian_apply {nS ctrlIdx : Type*} [Fintype ctrlIdx]
    (H_S0 : Matrix nS nS ℂ) (H_Sj : ctrlIdx → Matrix nS nS ℂ)
    (v : ctrlIdx → ℝ → ℝ) (t : ℝ) :
    controlSystemHamiltonian H_S0 H_Sj v t = H_S0 + ∑ j, (v j t : ℂ) • H_Sj j := by
  rfl

/-- System-bath coupling Hamiltonian `H_SB = ∑ α, S_α ⊗ B_α`. -/
def couplingHamiltonian {nS nB α : Type*} [Fintype α]
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) :
    Matrix (nS × nB) (nS × nB) ℂ :=
  ∑ a, S a ⊗ₖ B a

theorem couplingHamiltonian_def {nS nB α : Type*} [Fintype α]
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) :
    couplingHamiltonian S B = ∑ a, S a ⊗ₖ B a := by
  rfl

/-- Uncertainty component `H_unc(t) = H_S^coh(t) ⊗ I_B + I_S ⊗ H_B + H_SB` of the bipartite
Hamiltonian. -/
def uncertaintyHamiltonian {nS nB : Type*} [DecidableEq nS] [DecidableEq nB]
    (H_Scoh : ℝ → Matrix nS nS ℂ) (H_B : Matrix nB nB ℂ)
    (H_SB : Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) : Matrix (nS × nB) (nS × nB) ℂ :=
  H_Scoh t ⊗ₖ (1 : Matrix nB nB ℂ) + (1 : Matrix nS nS ℂ) ⊗ₖ H_B + H_SB

@[simp]
theorem uncertaintyHamiltonian_apply {nS nB : Type*} [DecidableEq nS] [DecidableEq nB]
    (H_Scoh : ℝ → Matrix nS nS ℂ) (H_B : Matrix nB nB ℂ)
    (H_SB : Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) :
    uncertaintyHamiltonian H_Scoh H_B H_SB t =
      H_Scoh t ⊗ₖ (1 : Matrix nB nB ℂ) + (1 : Matrix nS nS ℂ) ⊗ₖ H_B + H_SB := by
  rfl

/-- Total open bipartite system-bath Hamiltonian
`H(t) = (H_S(t) + H_S^coh(t)) ⊗ I_B + I_S ⊗ H_B + H_SB`. -/
def bipartiteHamiltonian {nS nB : Type*} [DecidableEq nS] [DecidableEq nB]
    (H_S H_Scoh : ℝ → Matrix nS nS ℂ) (H_B : Matrix nB nB ℂ)
    (H_SB : Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) : Matrix (nS × nB) (nS × nB) ℂ :=
  (H_S t + H_Scoh t) ⊗ₖ (1 : Matrix nB nB ℂ) + (1 : Matrix nS nS ℂ) ⊗ₖ H_B + H_SB

@[simp]
theorem bipartiteHamiltonian_apply {nS nB : Type*} [DecidableEq nS] [DecidableEq nB]
    (H_S H_Scoh : ℝ → Matrix nS nS ℂ) (H_B : Matrix nB nB ℂ)
    (H_SB : Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) :
    bipartiteHamiltonian H_S H_Scoh H_B H_SB t =
      (H_S t + H_Scoh t) ⊗ₖ (1 : Matrix nB nB ℂ) + (1 : Matrix nS nS ℂ) ⊗ₖ H_B + H_SB := by
  rfl

/-- Decomposition `H(t) = H_S(t) ⊗ I_B + H_unc(t)`. -/
theorem bipartiteHamiltonian_eq_nom_add_unc {nS nB : Type*} [DecidableEq nS] [DecidableEq nB]
    (H_S H_Scoh : ℝ → Matrix nS nS ℂ) (H_B : Matrix nB nB ℂ)
    (H_SB : Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) :
    bipartiteHamiltonian H_S H_Scoh H_B H_SB t =
      H_S t ⊗ₖ (1 : Matrix nB nB ℂ) + uncertaintyHamiltonian H_Scoh H_B H_SB t := by
  simp [Matrix.add_kronecker, add_assoc]

end PropagatorsAndHamiltonians

/-! ### 2. Gate fidelities, interaction picture, and performance-limit bounds -/

section FidelitiesAndInteractionPicture

/-- Desired factored output state `(W_S ⊗ W_B) |ψ_in⟩` on `EuclideanSpace ℂ (nS × nB)`. -/
def desiredState {nS nB : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS] [DecidableEq nB]
    (W_S : Matrix nS nS ℂ) (W_B : Matrix nB nB ℂ)
    (ψ_in : EuclideanSpace ℂ (nS × nB)) : EuclideanSpace ℂ (nS × nB) :=
  (W_S ⊗ₖ W_B).toEuclideanLin ψ_in

@[simp]
theorem desiredState_apply {nS nB : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS]
    [DecidableEq nB] (W_S : Matrix nS nS ℂ) (W_B : Matrix nB nB ℂ)
    (ψ_in : EuclideanSpace ℂ (nS × nB)) :
    desiredState W_S W_B ψ_in = (W_S ⊗ₖ W_B).toEuclideanLin ψ_in := by
  rfl

/-- Pure-state overlap gate fidelity `F(ψ) = |⟨ψ, A ψ⟩|` of a matrix `A` at a normalized pure state
`ψ` on the complex unit sphere. -/
def gateStateFidelity {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) : ℝ :=
  ‖⟪(ψ : EuclideanSpace ℂ n), A.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ‖

@[simp]
theorem gateStateFidelity_apply {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ)
    (ψ : sphere (0 : EuclideanSpace ℂ n) 1) :
    gateStateFidelity A ψ =
      ‖⟪(ψ : EuclideanSpace ℂ n), A.toEuclideanLin (ψ : EuclideanSpace ℂ n)⟫_ℂ‖ := by
  rfl

/-- Bipartite state fidelity `|⟨ψ_des, ψ(T)⟩| = |⟨ψ_in, (W_S ⊗ U_B(T))ᴴ U(T) ψ_in⟩|`. -/
def bipartiteStateFidelity {nS nB : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS]
    [DecidableEq nB] (W_S : Matrix nS nS ℂ) (U_BT : Matrix nB nB ℂ)
    (U_T : Matrix (nS × nB) (nS × nB) ℂ)
    (ψ_in : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) : ℝ :=
  gateStateFidelity ((W_S ⊗ₖ U_BT)ᴴ * U_T) ψ_in

theorem bipartiteStateFidelity_def {nS nB : Type*} [Fintype nS] [Fintype nB] [DecidableEq nS]
    [DecidableEq nB] (W_S : Matrix nS nS ℂ) (U_BT : Matrix nB nB ℂ)
    (U_T : Matrix (nS × nB) (nS × nB) ℂ)
    (ψ_in : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) :
    bipartiteStateFidelity W_S U_BT U_T ψ_in =
      gateStateFidelity ((W_S ⊗ₖ U_BT)ᴴ * U_T) ψ_in := by
  rfl

/-- `bipartiteStateFidelity` equals `|⟨desiredState W_S U_BT ψ_in, U_T ψ_in⟩|`. -/
theorem bipartiteStateFidelity_eq_inner_desired {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] (W_S : Matrix nS nS ℂ) (U_BT : Matrix nB nB ℂ)
    (U_T : Matrix (nS × nB) (nS × nB) ℂ)
    (ψ_in : sphere (0 : EuclideanSpace ℂ (nS × nB)) 1) :
    bipartiteStateFidelity W_S U_BT U_T ψ_in =
      ‖⟪desiredState W_S U_BT ψ_in, U_T.toEuclideanLin (ψ_in : EuclideanSpace ℂ (nS × nB))⟫_ℂ‖ := by
  rw [bipartiteStateFidelity_def, gateStateFidelity_apply, desiredState_apply,
    ← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    toEuclideanLin, toLpLin_mul_same, LinearMap.comp_apply]

/-- Worst-case gate fidelity `F_wc = inf_{‖ψ‖ = 1} |⟨ψ, A ψ⟩|` over all normalized pure states. -/
def worstCaseFidelity {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  sInf (gateStateFidelity A '' Set.univ)

theorem worstCaseFidelity_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    worstCaseFidelity A = sInf (gateStateFidelity A '' Set.univ) := by
  rfl

/-- Haar state-averaged gate fidelity `F_avg = ∫ |⟨ψ, A ψ⟩| dμ(ψ)` with respect to the canonical
rotation- and unitary-invariant probability measure `uniformSphereMeasure (EuclideanSpace ℂ n)`. -/
def averageFidelity {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) : ℝ :=
  ∫ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
    gateStateFidelity A ψ ∂uniformSphereMeasure (EuclideanSpace ℂ n)

theorem averageFidelity_def {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    averageFidelity A =
      ∫ ψ : sphere (0 : EuclideanSpace ℂ n) 1,
        gateStateFidelity A ψ ∂uniformSphereMeasure (EuclideanSpace ℂ n) := by
  rfl

/-- Nominal overlap fidelity `F_nom = |Tr(W_Sᴴ U_S(T)) / d_S|` between the uncertainty-free system
unitary `U_S(T)` and target unitary `W_S`. -/
def nominalFidelity {nS : Type*} [Fintype nS] (W_S U_ST : Matrix nS nS ℂ) : ℝ :=
  ‖(W_Sᴴ * U_ST).trace / (Fintype.card nS : ℂ)‖

theorem nominalFidelity_def {nS : Type*} [Fintype nS] (W_S U_ST : Matrix nS nS ℂ) :
    nominalFidelity W_S U_ST = ‖(W_Sᴴ * U_ST).trace / (Fintype.card nS : ℂ)‖ := by
  rfl

/-- Squared nominal overlap fidelity `|Tr(W_Sᴴ U_S(T)) / d_S|^2` used as a smooth optimization
objective in pulse synthesis. -/
def nominalFidelitySq {nS : Type*} [Fintype nS] (W_S U_ST : Matrix nS nS ℂ) : ℝ :=
  nominalFidelity W_S U_ST ^ 2

@[simp]
theorem nominalFidelitySq_eq_sq {nS : Type*} [Fintype nS] (W_S U_ST : Matrix nS nS ℂ) :
    nominalFidelitySq W_S U_ST = nominalFidelity W_S U_ST ^ 2 := by
  rfl

/-- Operator-norm worst-case fidelity lower bound `F_wc^low = max(1 - ‖U - I‖^2 / 2, 0)`. -/
def wcFidelityLowerBound {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : ℝ :=
  max (1 - ‖U - 1‖ ^ 2 / 2) 0

theorem wcFidelityLowerBound_def {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    wcFidelityLowerBound U = max (1 - ‖U - 1‖ ^ 2 / 2) 0 := by
  rfl

/-- Frobenius-norm average fidelity lower bound `F_avg^low = max(1 - ‖U - I‖_F^2 / (2 d), 0)`. -/
def avgFidelityLowerBound {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) : ℝ :=
  max (1 - frobeniusNorm (U - 1) ^ 2 / (2 * (Fintype.card n : ℝ))) 0

theorem avgFidelityLowerBound_def {n : Type*} [Fintype n] [DecidableEq n] (U : Matrix n n ℂ) :
    avgFidelityLowerBound U =
      max (1 - frobeniusNorm (U - 1) ^ 2 / (2 * (Fintype.card n : ℝ))) 0 := by
  rfl

/-- Interaction-picture propagator `Ũ(t) = (U_S(t) ⊗ U_B(t))ᴴ U(t)`. -/
def interactionUnitary {nS nB : Type*} [Fintype nS] [Fintype nB]
    (U_S : ℝ → Matrix nS nS ℂ) (U_B : ℝ → Matrix nB nB ℂ)
    (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) : Matrix (nS × nB) (nS × nB) ℂ :=
  (U_S t ⊗ₖ U_B t)ᴴ * U t

@[simp]
theorem interactionUnitary_apply {nS nB : Type*} [Fintype nS] [Fintype nB]
    (U_S : ℝ → Matrix nS nS ℂ) (U_B : ℝ → Matrix nB nB ℂ)
    (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) (t : ℝ) :
    interactionUnitary U_S U_B U t = (U_S t ⊗ₖ U_B t)ᴴ * U t := by
  rfl

/-- Interaction-picture coherent error Hamiltonian `H̃_S^coh(t) = U_S(t)ᴴ H_S^coh(t) U_S(t)`. -/
def interactionCoherentHam {nS : Type*} [Fintype nS]
    (U_S H_Scoh : ℝ → Matrix nS nS ℂ) (t : ℝ) : Matrix nS nS ℂ :=
  (U_S t)ᴴ * H_Scoh t * U_S t

@[simp]
theorem interactionCoherentHam_apply {nS : Type*} [Fintype nS]
    (U_S H_Scoh : ℝ → Matrix nS nS ℂ) (t : ℝ) :
    interactionCoherentHam U_S H_Scoh t = (U_S t)ᴴ * H_Scoh t * U_S t := by
  rfl

/-- Interaction-picture system coupling operator `S̃_α(t) = U_S(t)ᴴ S_α U_S(t)`. -/
def interactionSysOp {nS : Type*} [Fintype nS]
    (U_S : ℝ → Matrix nS nS ℂ) (S_a : Matrix nS nS ℂ) (t : ℝ) : Matrix nS nS ℂ :=
  (U_S t)ᴴ * S_a * U_S t

@[simp]
theorem interactionSysOp_apply {nS : Type*} [Fintype nS]
    (U_S : ℝ → Matrix nS nS ℂ) (S_a : Matrix nS nS ℂ) (t : ℝ) :
    interactionSysOp U_S S_a t = (U_S t)ᴴ * S_a * U_S t := by
  rfl

/-- Interaction-picture bath coupling operator `B̃_α(t) = U_B(t)ᴴ B_α U_B(t)`. -/
def interactionBathOp {nB : Type*} [Fintype nB]
    (U_B : ℝ → Matrix nB nB ℂ) (B_a : Matrix nB nB ℂ) (t : ℝ) : Matrix nB nB ℂ :=
  (U_B t)ᴴ * B_a * U_B t

@[simp]
theorem interactionBathOp_apply {nB : Type*} [Fintype nB]
    (U_B : ℝ → Matrix nB nB ℂ) (B_a : Matrix nB nB ℂ) (t : ℝ) :
    interactionBathOp U_B B_a t = (U_B t)ᴴ * B_a * U_B t := by
  rfl

/-- Interaction-picture system-bath coupling Hamiltonian `H̃_SB(t) = ∑ α, S̃_α(t) ⊗ B̃_α(t)`. -/
def interactionCouplingHam {nS nB α : Type*} [Fintype nS] [Fintype nB] [Fintype α]
    (U_S : ℝ → Matrix nS nS ℂ) (U_B : ℝ → Matrix nB nB ℂ)
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) (t : ℝ) :
    Matrix (nS × nB) (nS × nB) ℂ :=
  ∑ a, interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t

@[simp]
theorem interactionCouplingHam_apply {nS nB α : Type*} [Fintype nS] [Fintype nB] [Fintype α]
    (U_S : ℝ → Matrix nS nS ℂ) (U_B : ℝ → Matrix nB nB ℂ)
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) (t : ℝ) :
    interactionCouplingHam U_S U_B S B t =
      ∑ a, interactionSysOp U_S (S a) t ⊗ₖ interactionBathOp U_B (B a) t := by
  rfl

/-- Total interaction-picture uncertainty Hamiltonian `H̃(t) = H̃_S^coh(t) ⊗ I_B + H̃_SB(t)`. -/
def interactionUncertaintyHam {nS nB α : Type*} [Fintype nS] [Fintype nB] [DecidableEq nB]
    [Fintype α] (U_S H_Scoh : ℝ → Matrix nS nS ℂ) (U_B : ℝ → Matrix nB nB ℂ)
    (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) (t : ℝ) :
    Matrix (nS × nB) (nS × nB) ℂ :=
  interactionCoherentHam U_S H_Scoh t ⊗ₖ (1 : Matrix nB nB ℂ) +
    interactionCouplingHam U_S U_B S B t

@[simp]
theorem interactionUncertaintyHam_apply {nS nB α : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nB] [Fintype α] (U_S H_Scoh : ℝ → Matrix nS nS ℂ)
    (U_B : ℝ → Matrix nB nB ℂ) (S : α → Matrix nS nS ℂ) (B : α → Matrix nB nB ℂ) (t : ℝ) :
    interactionUncertaintyHam U_S H_Scoh U_B S B t =
      interactionCoherentHam U_S H_Scoh t ⊗ₖ (1 : Matrix nB nB ℂ) +
        interactionCouplingHam U_S U_B S B t := by
  rfl

/-- Finite-horizon time average `⟨A⟩ = (1 / T) ∫_0^T A(t) dt` of a Banach-space-valued function
(including square matrices `Matrix n n ℂ` via `instL2OpNormedAlgebraReal`). -/
def timeAvg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (A : ℝ → E) : E :=
  T⁻¹ • ∫ t in (0 : ℝ)..T, A t

theorem timeAvg_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (A : ℝ → E) :
    timeAvg T A = T⁻¹ • ∫ t in (0 : ℝ)..T, A t := by
  rfl

/-- Entrywise evaluation of `timeAvg T M` for a continuous curve of square matrices. -/
theorem timeAvg_matrix_apply {n : Type*} [Fintype n] [DecidableEq n] (T : ℝ)
    {M : ℝ → Matrix n n ℂ} (hM : ContinuousOn M (uIcc 0 T)) (i j : n) :
    timeAvg T M i j = (T⁻¹ : ℝ) • ∫ t in (0 : ℝ)..T, M t i j := by
  let evalCLM : Matrix n n ℂ →L[ℝ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun A : Matrix n n ℂ ↦ A i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      1 (fun A ↦ by
        change ‖A i j‖ ≤ 1 * ‖A‖
        rw [one_mul]
        exact Matrix.norm_apply_le_l2_opNorm A i j)
  rw [timeAvg_def]
  change evalCLM (T⁻¹ • ∫ t in (0 : ℝ)..T, M t) = T⁻¹ • ∫ t in (0 : ℝ)..T, evalCLM (M t)
  rw [map_smul, evalCLM.intervalIntegral_comp_comm hM.intervalIntegrable]

/-- Dimensionless effective time-bandwidth uncertainty product
`T Ω_bnd = √((T Ω_unc)(T Ω_avg^dev) + 4 T Ω_avg)`. -/
def effectiveTimeBandwidth (T Om_unc Om_avg Om_dev : ℝ) : ℝ :=
  Real.sqrt ((T * Om_unc) * (T * Om_dev) + 4 * T * Om_avg)

theorem effectiveTimeBandwidth_def (T Om_unc Om_avg Om_dev : ℝ) :
    effectiveTimeBandwidth T Om_unc Om_avg Om_dev =
      Real.sqrt ((T * Om_unc) * (T * Om_dev) + 4 * T * Om_avg) := by
  rfl

/-- Unclamped performance bound function `F_bnd(x) = 1 - (exp((x / 2)^2) - 1)^2 / 2`. -/
def unclampedPerformanceBound (x : ℝ) : ℝ :=
  1 - (Real.exp ((x / 2) ^ 2) - 1) ^ 2 / 2

theorem unclampedPerformanceBound_def (x : ℝ) :
    unclampedPerformanceBound x = 1 - (Real.exp ((x / 2) ^ 2) - 1) ^ 2 / 2 := by
  rfl

/-- Universal robust performance limit fidelity lower bound
`F_lb(x) = max(1 - (exp((x / 2)^2) - 1)^2 / 2, 0)` evaluated at `x = T Ω_bnd`. -/
def performanceLimitBound (x : ℝ) : ℝ :=
  max (unclampedPerformanceBound x) 0

theorem performanceLimitBound_def (x : ℝ) :
    performanceLimitBound x = max (1 - (Real.exp ((x / 2) ^ 2) - 1) ^ 2 / 2) 0 := by
  rfl

end FidelitiesAndInteractionPicture

end Papers.arxiv_2507_01215
