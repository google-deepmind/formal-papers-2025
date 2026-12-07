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

public import Papers.arxiv_2507_01215.AveragingBound
public import Papers.arxiv_2507_01215.FidelityDistance

import TauCeti.Analysis.Matrix.SingularValues

/-!
# General Target Bath Unitary Optimization and Nuclear-Norm Gate Fidelity Bounds

Formalization of gate-error invariance under arbitrary target bath unitaries `W_B`, partial-trace
block-diagonal representations, nuclear-norm gate fidelity `nuclearNormFidelity`, unitary
Procrustes Frobenius minimization via polar and singular-value decompositions, the fidelity
lower-bound hierarchy `wcFidelityLowerBound ≤ avgFidelityLowerBound ≤ nuclearNormFidelity`, and
the time-bandwidth performance-limit infidelity over-bound chain under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2507_01215.relBathUnitary`, `Papers.arxiv_2507_01215.relBathUnitaryEquiv`,
  `Papers.arxiv_2507_01215.opNorm_and_frobeniusNorm_sub_target_kronecker`: relative bath unitary
  `Φ_B = φ* U_B(T)ᴴ W_B`, its bijection on `Matrix.unitaryGroup nB ℂ`, and simultaneous `ℓ²`
  operator-norm and Frobenius-norm error invariance at unit nominal system fidelity.
* `Papers.arxiv_2507_01215.partialTraceLeft_eq_sum_diagBlocks`,
  `Papers.arxiv_2507_01215.nuclearNormFidelity`,
  `Papers.arxiv_2507_01215.nuclearNormFidelity_eq_sum_singularValues`: block-diagonal sum
  formula for `Ũ.partialTraceLeft` and nuclear-norm fidelity `‖Tr_S(Ũ)‖_* / (d_S d_B)`.
* `Papers.arxiv_2507_01215.frobeniusNorm_sub_one_kronecker_sq`,
  `Papers.arxiv_2507_01215.two_mul_card_mul_one_sub_nuclearNormFidelity_le`,
  `Papers.arxiv_2507_01215.exists_mem_unitaryGroup_frobeniusNorm_sq_eq`,
  `Papers.arxiv_2507_01215.sInf_frobeniusNorm_sub_one_kronecker_sq`,
  `Papers.arxiv_2507_01215.sInf_frobeniusNorm_sub_target_kronecker_sq`,
  `Papers.arxiv_2507_01215.frobeniusNorm_sq_eq_of_svd`: exact unitary Procrustes minimization
  over `Matrix.unitaryGroup nB ℂ` and explicit singular-value decomposition minimizer `V_L V_Rᴴ`.
* `Papers.arxiv_2507_01215.nuclearNormFidelity_mem_Icc`,
  `Papers.arxiv_2507_01215.fidelity_lower_bound_hierarchy`,
  `Papers.arxiv_2507_01215.infidelity_hierarchy_le_one_sub_performanceLimitBound`: unit-interval
  bounds, hierarchy `F_wc^low ≤ F_avg^low ≤ F_nuc`, and universal time-bandwidth infidelity chain.

## Source correspondence

Corresponds to `arXiv:2507.01215v2` (`final.tex`), Appendix D
(`\label{sec:Fnuc}`, lines 3100–3163): `\label{eq:err Phib}`, and the limit infidelity
comparison `\label{nuc}`.

## Formalization notes

None in this module (see `Papers/arxiv_2507_01215/README.md`).
-/

public section
noncomputable section
namespace Papers.arxiv_2507_01215

open Matrix MeasureTheory Metric Set Complex
open scoped ComplexOrder InnerProductSpace Kronecker MatrixOrder Matrix.Norms.L2Operator

/-! ### 1. General bath unitary transformation and error norm invariance -/

section BathUnitaryInvariance

/-- Relative bath unitary `Φ_B = φ* U_BTᴴ W_B` comparing a free target bath unitary `W_B` to an
unperturbed bath unitary `U_BT` modulo a global system phase `φ`. -/
def relBathUnitary {nB : Type*} [Fintype nB] (φ : ℂ) (U_BT W_B : Matrix nB nB ℂ) :
    Matrix nB nB ℂ := star φ • (U_BTᴴ * W_B)

theorem relBathUnitary_def {nB : Type*} [Fintype nB] (φ : ℂ) (U_BT W_B : Matrix nB nB ℂ) :
    relBathUnitary φ U_BT W_B = star φ • (U_BTᴴ * W_B) := by rfl

@[simp]
theorem relBathUnitary_apply {nB : Type*} [Fintype nB] (φ : ℂ) (U_BT W_B : Matrix nB nB ℂ)
    (b₁ b₂ : nB) : relBathUnitary φ U_BT W_B b₁ b₂ = star φ * (U_BTᴴ * W_B) b₁ b₂ := by rfl

private theorem smul_mem_unitaryGroup_of_norm_eq_one {n : Type*} [Fintype n] [DecidableEq n]
    {φ : ℂ} (hφ : ‖φ‖ = 1) {M : Matrix n n ℂ} (hM : M ∈ Matrix.unitaryGroup n ℂ) :
    φ • M ∈ Matrix.unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, star_def, mul_comm _ φ, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hφ, one_pow, Complex.ofReal_one, one_smul]
  simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hM

/-- When `|φ| = 1` and both `U_BT` and `W_B` are unitary, `relBathUnitary φ U_BT W_B` lies in
`Matrix.unitaryGroup nB ℂ`. -/
theorem relBathUnitary_mem_unitaryGroup {nB : Type*} [Fintype nB] [DecidableEq nB] {φ : ℂ}
    {U_BT W_B : Matrix nB nB ℂ} (hφ : ‖φ‖ = 1) (hUB : U_BT ∈ Matrix.unitaryGroup nB ℂ)
    (hWB : W_B ∈ Matrix.unitaryGroup nB ℂ) :
    relBathUnitary φ U_BT W_B ∈ Matrix.unitaryGroup nB ℂ := by
  rw [relBathUnitary_def]
  have hUB_star : U_BTᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hUB
  exact smul_mem_unitaryGroup_of_norm_eq_one (by simpa using hφ) (Submonoid.mul_mem _ hUB_star hWB)

/-- Inverse reconstruction `W_B = φ • (U_BT * relBathUnitary φ U_BT W_B)` for `|φ| = 1` and
unitary `U_BT`. -/
theorem smul_mul_relBathUnitary {nB : Type*} [Fintype nB] [DecidableEq nB] {φ : ℂ}
    {U_BT : Matrix nB nB ℂ} (hφ : ‖φ‖ = 1) (hUB : U_BT ∈ Matrix.unitaryGroup nB ℂ)
    (W_B : Matrix nB nB ℂ) : φ • (U_BT * relBathUnitary φ U_BT W_B) = W_B := by
  have hUB_r : U_BT * U_BTᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hUB
  rw [relBathUnitary_def, Matrix.mul_smul, smul_smul, star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hφ, one_pow, Complex.ofReal_one, one_smul, ← Matrix.mul_assoc,
    hUB_r, Matrix.one_mul]

/-- Right-inverse identity `relBathUnitary φ U_BT (φ • (U_BT * Φ_B)) = Φ_B` for `|φ| = 1` and
unitary `U_BT`. -/
theorem relBathUnitary_smul_mul {nB : Type*} [Fintype nB] [DecidableEq nB] {φ : ℂ}
    {U_BT : Matrix nB nB ℂ} (hφ : ‖φ‖ = 1) (hUB : U_BT ∈ Matrix.unitaryGroup nB ℂ)
    (Φ_B : Matrix nB nB ℂ) : relBathUnitary φ U_BT (φ • (U_BT * Φ_B)) = Φ_B := by
  have hUB_l : U_BTᴴ * U_BT = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hUB
  rw [relBathUnitary_def, Matrix.mul_smul, smul_smul, star_def, mul_comm _ φ, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hφ, one_pow, Complex.ofReal_one, one_smul, ← Matrix.mul_assoc,
    hUB_l, Matrix.one_mul]

/-- Equivalence on `Matrix.unitaryGroup nB ℂ` induced by `W_B ↦ relBathUnitary φ U_BT W_B` when
`|φ| = 1` and `U_BT` is unitary. -/
def relBathUnitaryEquiv {nB : Type*} [Fintype nB] [DecidableEq nB] {φ : ℂ}
    {U_BT : Matrix nB nB ℂ} (hφ : ‖φ‖ = 1) (hUB : U_BT ∈ Matrix.unitaryGroup nB ℂ) :
    Matrix.unitaryGroup nB ℂ ≃ Matrix.unitaryGroup nB ℂ where
  toFun W := ⟨relBathUnitary φ U_BT W.1, relBathUnitary_mem_unitaryGroup hφ hUB W.2⟩
  invFun Φ :=
    ⟨φ • (U_BT * Φ.1), smul_mem_unitaryGroup_of_norm_eq_one hφ (Submonoid.mul_mem _ hUB Φ.2)⟩
  left_inv W := Subtype.ext (smul_mul_relBathUnitary hφ hUB W.1)
  right_inv Φ := Subtype.ext (relBathUnitary_smul_mul hφ hUB Φ.1)

@[simp]
theorem relBathUnitaryEquiv_apply_coe {nB : Type*} [Fintype nB] [DecidableEq nB] {φ : ℂ}
    {U_BT : Matrix nB nB ℂ} (hφ : ‖φ‖ = 1) (hUB : U_BT ∈ Matrix.unitaryGroup nB ℂ)
    (W : Matrix.unitaryGroup nB ℂ) :
    ((relBathUnitaryEquiv hφ hUB W : Matrix.unitaryGroup nB ℂ) : Matrix nB nB ℂ) =
      relBathUnitary φ U_BT W.1 := by rfl

/-- `relBathUnitary φ U_BT` restricts to a bijection from `Matrix.unitaryGroup nB ℂ` onto itself. -/
theorem bijOn_relBathUnitary_unitaryGroup {nB : Type*} [Fintype nB] [DecidableEq nB] {φ : ℂ}
    {U_BT : Matrix nB nB ℂ} (hφ : ‖φ‖ = 1) (hUB : U_BT ∈ Matrix.unitaryGroup nB ℂ) :
    BijOn (relBathUnitary φ U_BT)
      (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ))
      (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ)) :=
  ⟨fun _ hW ↦ relBathUnitary_mem_unitaryGroup hφ hUB hW,
    fun W₁ _ W₂ _ h ↦ by
      rw [← smul_mul_relBathUnitary hφ hUB W₁, ← smul_mul_relBathUnitary hφ hUB W₂, h],
    fun Φ hΦ ↦ ⟨φ • (U_BT * Φ),
      smul_mem_unitaryGroup_of_norm_eq_one hφ (Submonoid.mul_mem _ hUB hΦ),
      relBathUnitary_smul_mul hφ hUB Φ⟩⟩

/-- Final-time interaction reconstruction `(U_S t ⊗ U_B t) * interactionUnitary U_S U_B U t = U t`
for unitary `U_S t` and `U_B t`. -/
theorem kronecker_mul_interactionUnitary {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] {U_S : ℝ → Matrix nS nS ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) {t : ℝ}
    (hUS : U_S t ∈ Matrix.unitaryGroup nS ℂ) (hUB : U_B t ∈ Matrix.unitaryGroup nB ℂ) :
    (U_S t ⊗ₖ U_B t) * interactionUnitary U_S U_B U t = U t := by
  have hVV : (U_S t ⊗ₖ U_B t) * (U_S t ⊗ₖ U_B t)ᴴ = 1 := by
    simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp (kronecker_mem_unitaryGroup hUS hUB)
  rw [interactionUnitary_apply, ← Matrix.mul_assoc, hVV, Matrix.one_mul]

/-- Exact error factorization `U T - W_S ⊗ W_B = (U_S T ⊗ U_B T) * (Ũ T - I_S ⊗ Φ_B)` when
`U_S T = φ • W_S` with `|φ| = 1` and `U_B T` is unitary. -/
theorem sub_target_kronecker_eq_mul_interactionUnitary {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] {W_S : Matrix nS nS ℂ} {U_S : ℝ → Matrix nS nS ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) {T : ℝ} {φ : ℂ}
    (hW : W_S ∈ Matrix.unitaryGroup nS ℂ) (hUB : U_B T ∈ Matrix.unitaryGroup nB ℂ)
    (hφ : ‖φ‖ = 1) (hUST : U_S T = φ • W_S) (W_B : Matrix nB nB ℂ) :
    U T - W_S ⊗ₖ W_B = (U_S T ⊗ₖ U_B T) *
      (interactionUnitary U_S U_B U T -
        (1 : Matrix nS nS ℂ) ⊗ₖ relBathUnitary φ (U_B T) W_B) := by
  have hUS := hUST ▸ smul_mem_unitaryGroup_of_norm_eq_one hφ hW
  rw [Matrix.mul_sub, kronecker_mul_interactionUnitary U hUS hUB]; congr 1
  rw [← mul_kronecker_mul, Matrix.mul_one, hUST, smul_kronecker, ← kronecker_smul,
    smul_mul_relBathUnitary hφ hUB W_B]

/-- Simultaneous `ℓ²` operator-norm and Frobenius-norm error invariance for any target bath matrix
`W_B` when `U_S T = φ • W_S` (`|φ| = 1`) and `W_S`, `U_B T` are unitary. -/
theorem opNorm_and_frobeniusNorm_sub_target_kronecker {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] {W_S : Matrix nS nS ℂ} {U_S : ℝ → Matrix nS nS ℂ}
    {U_B : ℝ → Matrix nB nB ℂ} (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) {T : ℝ} {φ : ℂ}
    (hW : W_S ∈ Matrix.unitaryGroup nS ℂ) (hUB : U_B T ∈ Matrix.unitaryGroup nB ℂ)
    (hφ : ‖φ‖ = 1) (hUST : U_S T = φ • W_S) (W_B : Matrix nB nB ℂ) :
    ‖U T - W_S ⊗ₖ W_B‖ =
        ‖interactionUnitary U_S U_B U T - (1 : Matrix nS nS ℂ) ⊗ₖ relBathUnitary φ (U_B T) W_B‖ ∧
      frobeniusNorm (U T - W_S ⊗ₖ W_B) =
        frobeniusNorm (interactionUnitary U_S U_B U T -
          (1 : Matrix nS nS ℂ) ⊗ₖ relBathUnitary φ (U_B T) W_B) := by
  have hV := kronecker_mem_unitaryGroup (hUST ▸ smul_mem_unitaryGroup_of_norm_eq_one hφ hW) hUB
  have hfac := sub_target_kronecker_eq_mul_interactionUnitary U hW hUB hφ hUST W_B
  exact ⟨by rw [hfac, l2_opNorm_unitary_mul hV], by rw [hfac, frobeniusNorm_unitary_mul hV]⟩

/-- At unit nominal fidelity `nominalFidelity W_S (U_S T) = 1` on a nonempty system space, there
exists a unit-modulus global phase `φ` transforming `U T - W_S ⊗ W_B` isometrically into
`interactionUnitary U_S U_B U T - I_S ⊗ relBathUnitary φ (U_B T) W_B` in both norms. -/
theorem exists_relBathUnitary_of_nominalFidelity_eq_one {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] {W_S : Matrix nS nS ℂ}
    {U_S : ℝ → Matrix nS nS ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    (U : ℝ → Matrix (nS × nB) (nS × nB) ℂ) {T : ℝ}
    (hW : W_S ∈ Matrix.unitaryGroup nS ℂ) (hUS : U_S T ∈ Matrix.unitaryGroup nS ℂ)
    (hUB : U_B T ∈ Matrix.unitaryGroup nB ℂ) (hnom : nominalFidelity W_S (U_S T) = 1) :
    ∃ φ : ℂ, ‖φ‖ = 1 ∧ U_S T = φ • W_S ∧ ∀ W_B : Matrix nB nB ℂ,
      ‖U T - W_S ⊗ₖ W_B‖ =
          ‖interactionUnitary U_S U_B U T - (1 : Matrix nS nS ℂ) ⊗ₖ relBathUnitary φ (U_B T) W_B‖ ∧
        frobeniusNorm (U T - W_S ⊗ₖ W_B) =
          frobeniusNorm (interactionUnitary U_S U_B U T -
            (1 : Matrix nS nS ℂ) ⊗ₖ relBathUnitary φ (U_B T) W_B) := by
  obtain ⟨φ, hφ, hUST⟩ := (nominalFidelity_eq_one_iff hW hUS).mp hnom
  exact ⟨φ, hφ, hUST, opNorm_and_frobeniusNorm_sub_target_kronecker U hW hUB hφ hUST⟩

end BathUnitaryInvariance

/-! ### 2. Partial-trace block sum, nuclear-norm fidelity, and Procrustes minimization -/

section NuclearNormProcrustes

/-- Block-diagonal sum representation `Tr_S(Ũ) = ∑ i : nS, Ũ_{[i, i]}` of the partial trace over
the system index `nS`. -/
theorem partialTraceLeft_eq_sum_diagBlocks {nS nB : Type*} [Fintype nS]
    (U_tilde : Matrix (nS × nB) (nS × nB) ℂ) :
    U_tilde.partialTraceLeft =
      ∑ i : nS, Matrix.of (fun b₁ b₂ : nB ↦ U_tilde (i, b₁) (i, b₂)) := by
  ext b₁ b₂; simp [Matrix.partialTraceLeft_apply, Matrix.sum_apply]

/-- Nuclear-norm gate fidelity `F_nuc(Ũ) = ‖Tr_S(Ũ)‖_* / (d_S d_B)` of a bipartite matrix `Ũ`. -/
def nuclearNormFidelity {nS nB : Type*} [Fintype nS] [Fintype nB]
    (U_tilde : Matrix (nS × nB) (nS × nB) ℂ) : ℝ :=
  U_tilde.partialTraceLeft.traceNorm / (Fintype.card (nS × nB) : ℝ)

theorem nuclearNormFidelity_def {nS nB : Type*} [Fintype nS] [Fintype nB]
    (U_tilde : Matrix (nS × nB) (nS × nB) ℂ) :
    nuclearNormFidelity U_tilde =
      U_tilde.partialTraceLeft.traceNorm / (Fintype.card (nS × nB) : ℝ) := by rfl

/-- Normalized nuclear-norm identity `nuclearNormFidelity Ũ = ‖(1 / d) • Tr_S(Ũ)‖_*`. -/
theorem nuclearNormFidelity_eq_traceNorm_smul {nS nB : Type*} [Fintype nS] [Fintype nB]
    (U_tilde : Matrix (nS × nB) (nS × nB) ℂ) :
    nuclearNormFidelity U_tilde =
      (((Fintype.card (nS × nB) : ℂ)⁻¹) • U_tilde.partialTraceLeft).traceNorm := by
  rw [Matrix.traceNorm_smul, norm_inv, Complex.norm_natCast, inv_mul_eq_div,
    nuclearNormFidelity_def]

/-- Singular-value sum representation of `nuclearNormFidelity Ũ` over `Fin (Fintype.card nB)`. -/
theorem nuclearNormFidelity_eq_sum_singularValues {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nB] (U_tilde : Matrix (nS × nB) (nS × nB) ℂ) :
    nuclearNormFidelity U_tilde =
      (∑ j : Fin (Fintype.card nB),
        (toEuclideanLin U_tilde.partialTraceLeft).singularValues j) /
        (Fintype.card (nS × nB) : ℝ) := by
  rw [nuclearNormFidelity_def, Matrix.traceNorm_eq_sum_singularValues]

/-- Singular-value sum representation of `nuclearNormFidelity Ũ` when `nB = Fin m`. -/
theorem nuclearNormFidelity_eq_sum_singularValues_fin {nS : Type*} [Fintype nS] {m : ℕ}
    (U_tilde : Matrix (nS × Fin m) (nS × Fin m) ℂ) :
    nuclearNormFidelity U_tilde =
      (∑ j : Fin m, (toEuclideanLin U_tilde.partialTraceLeft).singularValues j) /
        (Fintype.card (nS × Fin m) : ℝ) := by
  rw [nuclearNormFidelity_def, Matrix.traceNorm_eq_sum_singularValues_fin]

/-- Exact squared Frobenius distance `‖Ũ - I_S ⊗ Φ_B‖_F^2 = 2 d - 2 Re Tr(Φ_Bᴴ Tr_S(Ũ))` for
unitary `Ũ` and `Φ_B`. -/
theorem frobeniusNorm_sub_one_kronecker_sq {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] {U_tilde : Matrix (nS × nB) (nS × nB) ℂ}
    {Φ_B : Matrix nB nB ℂ} (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ)
    (hΦ : Φ_B ∈ Matrix.unitaryGroup nB ℂ) :
    frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) ^ 2 =
      2 * (Fintype.card (nS × nB) : ℝ) - 2 * (Φ_Bᴴ * U_tilde.partialTraceLeft).trace.re := by
  have hΦ_star : Φ_Bᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hΦ
  have h1Φ_star := kronecker_mem_unitaryGroup (Submonoid.one_mem (Matrix.unitaryGroup nS ℂ))
    hΦ_star
  have hΦ_l : Φ_Bᴴ * Φ_B = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hΦ
  have hmul : ((1 : Matrix nS nS ℂ) ⊗ₖ Φ_Bᴴ) * (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) =
      ((1 : Matrix nS nS ℂ) ⊗ₖ Φ_Bᴴ) * U_tilde - 1 := by
    rw [Matrix.mul_sub, ← mul_kronecker_mul, Matrix.mul_one, hΦ_l, one_kronecker_one]
  rw [← frobeniusNorm_unitary_mul h1Φ_star (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B), hmul,
    frobeniusNorm_unitary_sub_one_sq (Submonoid.mul_mem _ h1Φ_star hU),
    ← Matrix.trace_partialTraceLeft (((1 : Matrix nS nS ℂ) ⊗ₖ Φ_Bᴴ) * U_tilde),
    Matrix.partialTraceLeft_one_kronecker_mul]

/-- Universal unitary lower bound `2 d (1 - F_nuc(Ũ)) ≤ ‖Ũ - I_S ⊗ Φ_B‖_F^2` for every bath
unitary `Φ_B ∈ Matrix.unitaryGroup nB ℂ`. -/
theorem two_mul_card_mul_one_sub_nuclearNormFidelity_le {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} {Φ_B : Matrix nB nB ℂ}
    (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ) (hΦ : Φ_B ∈ Matrix.unitaryGroup nB ℂ) :
    2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) ≤
      frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) ^ 2 := by
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  have hΦ_star : Φ_Bᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hΦ
  have htr_le : (Φ_Bᴴ * U_tilde.partialTraceLeft).trace.re ≤
      U_tilde.partialTraceLeft.traceNorm := by
    simpa [RCLike.re_eq_complex_re] using
      Matrix.re_trace_unitary_mul_le_traceNorm U_tilde.partialTraceLeft hΦ_star
  have halg : 2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) =
      2 * (Fintype.card (nS × nB) : ℝ) - 2 * U_tilde.partialTraceLeft.traceNorm := by
    rw [nuclearNormFidelity_def]; field_simp [hd_pos.ne']
  rw [frobeniusNorm_sub_one_kronecker_sq hU hΦ, halg]; linarith

/-- Polar-decomposition attainment: there exists an optimal bath unitary
`Φ_opt ∈ Matrix.unitaryGroup nB ℂ` achieving `‖Ũ - I_S ⊗ Φ_opt‖_F^2 = 2 d (1 - F_nuc(Ũ))`. -/
theorem exists_mem_unitaryGroup_frobeniusNorm_sq_eq {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ) :
    ∃ Φ_opt ∈ Matrix.unitaryGroup nB ℂ,
      frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_opt) ^ 2 =
        2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) := by
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨P, hP, hP_psd⟩ := Matrix.exists_unitary_mul_posSemidef U_tilde.partialTraceLeft
  have hP_star : Pᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hP
  refine ⟨Pᴴ, hP_star, ?_⟩
  have htr_eq : (Pᴴᴴ * U_tilde.partialTraceLeft).trace.re = U_tilde.partialTraceLeft.traceNorm := by
    rw [conjTranspose_conjTranspose, show (P * U_tilde.partialTraceLeft).trace.re =
        (P * U_tilde.partialTraceLeft).traceNorm from by
      simpa [RCLike.re_eq_complex_re] using hP_psd.traceNorm_eq_re_trace.symm]
    exact Matrix.traceNorm_unitary_mul ⟨P, hP⟩ U_tilde.partialTraceLeft
  rw [frobeniusNorm_sub_one_kronecker_sq hU hP_star, htr_eq, nuclearNormFidelity_def]
  field_simp [hd_pos.ne']

/-- Exact Procrustes minimum over `Matrix.unitaryGroup nB ℂ`:
`inf_{Φ_B ∈ U(n_B)} ‖Ũ - I_S ⊗ Φ_B‖_F^2 = 2 d (1 - F_nuc(Ũ))`. -/
theorem sInf_frobeniusNorm_sub_one_kronecker_sq {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ) :
    sInf ((fun Φ_B ↦ frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) ^ 2) ''
        (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ))) =
      2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) := by
  obtain ⟨Φ_opt, hΦ_opt, hmin⟩ := exists_mem_unitaryGroup_frobeniusNorm_sq_eq hU
  have hlb : ∀ y ∈ (fun Φ_B ↦ frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) ^ 2) ''
      (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ)),
      2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) ≤ y := by
    rintro _ ⟨Φ_B, hΦ_B, rfl⟩; exact two_mul_card_mul_one_sub_nuclearNormFidelity_le hU hΦ_B
  exact le_antisymm (csInf_le ⟨_, hlb⟩ ⟨Φ_opt, hΦ_opt, hmin⟩)
    (le_csInf ⟨_, ⟨Φ_opt, hΦ_opt, hmin⟩⟩ hlb)

/-- Variational characterization
`F_nuc(Ũ) = 1 - (1 / (2 d)) inf_{Φ_B ∈ U(n_B)} ‖Ũ - I_S ⊗ Φ_B‖_F^2` for unitary `Ũ` on a nonempty
bipartite space. -/
theorem nuclearNormFidelity_eq_one_sub_sInf {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ) :
    nuclearNormFidelity U_tilde =
      1 - sInf ((fun Φ_B ↦ frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) ^ 2) ''
          (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ))) /
        (2 * (Fintype.card (nS × nB) : ℝ)) := by
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  rw [sInf_frobeniusNorm_sub_one_kronecker_sq hU]; field_simp [hd_pos.ne']; ring

/-- Exact target bath unitary Procrustes minimization at unit nominal fidelity
`nominalFidelity W_S (U_S T) = 1`: optimizing `‖U(T) - W_S ⊗ W_B‖_F^2` over
`W_B ∈ Matrix.unitaryGroup nB ℂ` yields `2 d (1 - F_nuc(Ũ(T)))` and is attained on `U(n_B)`. -/
theorem sInf_frobeniusNorm_sub_target_kronecker_sq {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {W_S : Matrix nS nS ℂ} {U_S : ℝ → Matrix nS nS ℂ} {U_B : ℝ → Matrix nB nB ℂ}
    {U : ℝ → Matrix (nS × nB) (nS × nB) ℂ} {T : ℝ}
    (hW : W_S ∈ Matrix.unitaryGroup nS ℂ) (hUS : U_S T ∈ Matrix.unitaryGroup nS ℂ)
    (hUB : U_B T ∈ Matrix.unitaryGroup nB ℂ) (hUT : U T ∈ Matrix.unitaryGroup (nS × nB) ℂ)
    (hnom : nominalFidelity W_S (U_S T) = 1) :
    (∃ W_B_opt ∈ Matrix.unitaryGroup nB ℂ,
      frobeniusNorm (U T - W_S ⊗ₖ W_B_opt) ^ 2 =
        2 * (Fintype.card (nS × nB) : ℝ) *
          (1 - nuclearNormFidelity (interactionUnitary U_S U_B U T))) ∧
    sInf ((fun W_B ↦ frobeniusNorm (U T - W_S ⊗ₖ W_B) ^ 2) ''
        (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ))) =
      2 * (Fintype.card (nS × nB) : ℝ) *
        (1 - nuclearNormFidelity (interactionUnitary U_S U_B U T)) := by
  obtain ⟨φ, hφ, hUST⟩ := (nominalFidelity_eq_one_iff hW hUS).mp hnom
  have hU_tilde := interactionUnitary_mem_unitaryGroup hUS hUB hUT
  have hbij := bijOn_relBathUnitary_unitaryGroup hφ hUB
  have hpt : ∀ W_B : Matrix nB nB ℂ, frobeniusNorm (U T - W_S ⊗ₖ W_B) ^ 2 =
      frobeniusNorm (interactionUnitary U_S U_B U T -
        (1 : Matrix nS nS ℂ) ⊗ₖ relBathUnitary φ (U_B T) W_B) ^ 2 := fun W_B ↦ by
    rw [(opNorm_and_frobeniusNorm_sub_target_kronecker U hW hUB hφ hUST W_B).2]
  let g : Matrix nB nB ℂ → ℝ := fun Φ_B ↦
    frobeniusNorm (interactionUnitary U_S U_B U T - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) ^ 2
  have himg : (fun W_B ↦ frobeniusNorm (U T - W_S ⊗ₖ W_B) ^ 2) ''
        (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ)) =
      g '' (Matrix.unitaryGroup nB ℂ : Set (Matrix nB nB ℂ)) :=
    (Set.image_congr (g := g ∘ relBathUnitary φ (U_B T)) fun W_B _ ↦ hpt W_B).trans
      (by rw [Set.image_comp, hbij.image_eq])
  obtain ⟨Φ_opt, hΦ_opt, hmin⟩ := exists_mem_unitaryGroup_frobeniusNorm_sq_eq hU_tilde
  obtain ⟨W_opt, hW_opt, hrel⟩ := hbij.surjOn hΦ_opt
  exact ⟨⟨W_opt, hW_opt, by rw [hpt W_opt, hrel, hmin]⟩, by
    rw [himg, sInf_frobeniusNorm_sub_one_kronecker_sq hU_tilde]⟩

/-- Explicit singular-value decomposition Procrustes minimizer: if
`Ũ.partialTraceLeft = V_L * diag(σ) * V_Rᴴ` with unitary `V_L`, `V_R` and nonnegative `σ`, then
`Φ_opt := V_L * V_Rᴴ` is unitary, `‖Ũ.partialTraceLeft‖_* = ∑ j, σ j`, and `Φ_opt` achieves the
global minimum `2 d (1 - F_nuc(Ũ))`. -/
theorem frobeniusNorm_sq_eq_of_svd {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} {V_L V_R : Matrix nB nB ℂ} {σ : nB → ℝ}
    (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ)
    (hVL : V_L ∈ Matrix.unitaryGroup nB ℂ) (hVR : V_R ∈ Matrix.unitaryGroup nB ℂ)
    (hσ : ∀ j : nB, 0 ≤ σ j)
    (hΓ : U_tilde.partialTraceLeft = V_L * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * V_Rᴴ) :
    V_L * V_Rᴴ ∈ Matrix.unitaryGroup nB ℂ ∧
      U_tilde.partialTraceLeft.traceNorm = ∑ j : nB, σ j ∧
      frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ (V_L * V_Rᴴ)) ^ 2 =
        2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) := by
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  have hVR_star : V_Rᴴ ∈ Matrix.unitaryGroup nB ℂ := by
    simpa [star_eq_conjTranspose] using Unitary.star_mem hVR
  have hΦ_mem : V_L * V_Rᴴ ∈ Matrix.unitaryGroup nB ℂ := Submonoid.mul_mem _ hVL hVR_star
  have hVL_l : V_Lᴴ * V_L = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hVL
  have hVR_l : V_Rᴴ * V_R = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hVR
  have htn : U_tilde.partialTraceLeft.traceNorm = ∑ j : nB, σ j := by
    rw [hΓ, Matrix.mul_assoc, Matrix.traceNorm_unitary_mul ⟨V_L, hVL⟩,
      Matrix.traceNorm_mul_unitary _ ⟨V_Rᴴ, hVR_star⟩, Matrix.traceNorm_diagonal]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (hσ j)]
  have hprod : (V_L * V_Rᴴ)ᴴ * U_tilde.partialTraceLeft =
      V_R * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * V_Rᴴ := by
    rw [hΓ, conjTranspose_mul, conjTranspose_conjTranspose]
    calc (V_R * V_Lᴴ) * (V_L * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * V_Rᴴ)
        = V_R * (V_Lᴴ * V_L) * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * V_Rᴴ := by
          simp only [Matrix.mul_assoc]
      _ = V_R * Matrix.diagonal (fun j ↦ (σ j : ℂ)) * V_Rᴴ := by rw [hVL_l, Matrix.mul_one]
  have htr : ((V_L * V_Rᴴ)ᴴ * U_tilde.partialTraceLeft).trace.re = ∑ j : nB, σ j := by
    rw [hprod, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hVR_l, Matrix.one_mul,
      Matrix.trace_diagonal, Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Complex.ofReal_re (σ j)
  refine ⟨hΦ_mem, htn, ?_⟩
  rw [frobeniusNorm_sub_one_kronecker_sq hU hΦ_mem, htr, nuclearNormFidelity_def, htn]
  field_simp [hd_pos.ne']

/-- Existence of a singular-value decomposition
`Ũ.partialTraceLeft = V_L * diag(j ↦ sv_{e j}(Ũ.partialTraceLeft)) * V_Rᴴ` on any finite bath
index type `nB`. -/
theorem exists_svd_partialTraceLeft {nS nB : Type*} [Fintype nS] [Fintype nB] [DecidableEq nB]
    (U_tilde : Matrix (nS × nB) (nS × nB) ℂ) (e : nB ≃ Fin (Fintype.card nB)) :
    ∃ V_L ∈ Matrix.unitaryGroup nB ℂ, ∃ V_R ∈ Matrix.unitaryGroup nB ℂ,
      U_tilde.partialTraceLeft =
        V_L * Matrix.diagonal
          (fun j : nB ↦ ((toEuclideanLin U_tilde.partialTraceLeft).singularValues (e j) : ℂ)) *
          V_Rᴴ := by
  set Γ := U_tilde.partialTraceLeft; set A := Γ.submatrix e.symm e.symm
  obtain ⟨U, V, hA⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary A
  let eL : EuclideanSpace ℂ nB ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (Fintype.card nB)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  have hcomp : toEuclideanLin A =
      ((eL : EuclideanSpace ℂ nB →ₗ[ℂ] EuclideanSpace ℂ (Fin (Fintype.card nB))) ∘ₗ
        toEuclideanLin Γ) ∘ₗ
        (eL.symm : EuclideanSpace ℂ (Fin (Fintype.card nB)) →ₗ[ℂ] EuclideanSpace ℂ nB) := by
    ext x i
    simp only [A, toLpLin_apply, LinearMap.coe_comp, Function.comp_apply, submatrix_apply, mulVec,
      dotProduct, eL, LinearIsometryEquiv.piLpCongrLeft_symm]
    change ∑ k : Fin (Fintype.card nB), Γ (e.symm i) (e.symm k) * x k =
      ∑ b : nB, Γ (e.symm i) b * x (e b)
    simpa using Equiv.sum_comp e.symm fun b ↦ Γ (e.symm i) b * x (e b)
  have hsv : (toEuclideanLin A).singularValues = (toEuclideanLin Γ).singularValues := by
    rw [hcomp, LinearMap.singularValues_comp_linearIsometryEquiv,
      LinearMap.singularValues_linearIsometryEquiv_comp]
  let U_mat : Matrix (Fin (Fintype.card nB)) (Fin (Fintype.card nB)) ℂ := U.1
  let V_mat : Matrix (Fin (Fintype.card nB)) (Fin (Fintype.card nB)) ℂ := V.1
  let D_mat : Matrix (Fin (Fintype.card nB)) (Fin (Fintype.card nB)) ℂ :=
    Matrix.diagonal (fun i ↦ ((toEuclideanLin Γ).singularValues i : ℂ))
  let V_L : Matrix nB nB ℂ := U_mat.submatrix e e
  let V_R : Matrix nB nB ℂ := V_matᴴ.submatrix e e
  refine ⟨V_L, submatrix_equiv_mem_unitary.mpr U.2, V_R,
    submatrix_equiv_mem_unitary.mpr (by simpa [star_eq_conjTranspose] using Unitary.star_mem V.2),
    ?_⟩
  have hA' : A = U_mat * D_mat * V_mat := by simpa [U_mat, V_mat, D_mat, hsv] using hA
  have hVR_conj : V_Rᴴ = V_mat.submatrix e e := by simp [V_R, conjTranspose_submatrix]
  have hD_sub : D_mat.submatrix e e =
      Matrix.diagonal (fun j : nB ↦ ((toEuclideanLin Γ).singularValues (e j) : ℂ)) := by
    ext b₁ b₂; by_cases h : b₁ = b₂ <;> simp [D_mat, h]
  calc Γ = A.submatrix e e := by simp [A]
    _ = (U_mat * D_mat * V_mat).submatrix e e := by rw [hA']
    _ = (U_mat * D_mat).submatrix e e * V_mat.submatrix e e :=
        (Matrix.submatrix_mul_equiv (U_mat * D_mat) V_mat e e e).symm
    _ = V_L * D_mat.submatrix e e * V_Rᴴ := by
        rw [← Matrix.submatrix_mul_equiv U_mat D_mat e e e, hVR_conj]
    _ = V_L * Matrix.diagonal (fun j : nB ↦ ((toEuclideanLin Γ).singularValues (e j) : ℂ)) *
          V_Rᴴ := by rw [hD_sub]

end NuclearNormProcrustes

/-! ### 3. Fidelity lower-bound hierarchy and performance-limit infidelity bounds -/

section FidelityHierarchy

/-- On a nonempty bipartite space, `nuclearNormFidelity Ũ ∈ [0, 1]` for every unitary `Ũ`. -/
theorem nuclearNormFidelity_mem_Icc {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ) :
    nuclearNormFidelity U_tilde ∈ Icc 0 1 := by
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨Φ_opt, _, hmin⟩ := exists_mem_unitaryGroup_frobeniusNorm_sq_eq hU
  have hnn : 0 ≤ 2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde) :=
    hmin ▸ sq_nonneg (frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_opt))
  refine ⟨div_nonneg (Matrix.traceNorm_nonneg _) (Nat.cast_nonneg _), ?_⟩
  linarith [(mul_nonneg_iff_of_pos_left (by positivity : 0 < 2 * (Fintype.card (nS × nB) : ℝ))).mp
    hnn]

/-- Choosing `Φ_B = 1` shows that any Procrustes-optimal bath unitary `Φ_opt` has Frobenius error
at most `frobeniusNorm (Ũ - 1)`. -/
theorem frobeniusNorm_sub_one_kronecker_opt_le {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} {Φ_opt : Matrix nB nB ℂ}
    (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ)
    (hopt : frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_opt) ^ 2 =
      2 * (Fintype.card (nS × nB) : ℝ) * (1 - nuclearNormFidelity U_tilde)) :
    frobeniusNorm (U_tilde - (1 : Matrix nS nS ℂ) ⊗ₖ Φ_opt) ≤ frobeniusNorm (U_tilde - 1) :=
  (sq_le_sq₀ (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)).mp <| by
    rw [hopt, ← one_kronecker_one (α := ℂ) (m := nS) (n := nB)]
    exact two_mul_card_mul_one_sub_nuclearNormFidelity_le hU (Submonoid.one_mem _)

/-- Fidelity lower-bound hierarchy `F_wc^low(Ũ) ≤ F_avg^low(Ũ) ≤ F_nuc(Ũ)` for every unitary `Ũ`
on a nonempty bipartite space `nS × nB`. -/
theorem fidelity_lower_bound_hierarchy {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {U_tilde : Matrix (nS × nB) (nS × nB) ℂ} (hU : U_tilde ∈ Matrix.unitaryGroup (nS × nB) ℂ) :
    wcFidelityLowerBound U_tilde ≤ avgFidelityLowerBound U_tilde ∧
      avgFidelityLowerBound U_tilde ≤ nuclearNormFidelity U_tilde := by
  refine ⟨wcFidelityLowerBound_le_avgFidelityLowerBound U_tilde, ?_⟩
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := two_mul_card_mul_one_sub_nuclearNormFidelity_le hU
    (Submonoid.one_mem (Matrix.unitaryGroup nB ℂ))
  rw [one_kronecker_one] at h1
  have hdiv := (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * Fintype.card (nS × nB))).mpr h1
  rw [avgFidelityLowerBound_def]; exact max_le (by linarith) (nuclearNormFidelity_mem_Icc hU).1

/-- Operator-norm error bound `‖U - 1‖ ≤ exp((x / 2)^2) - 1` implies
`performanceLimitBound x ≤ wcFidelityLowerBound U`. -/
theorem performanceLimitBound_le_wcFidelityLowerBound {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} {x : ℝ} (hbnd : ‖U - 1‖ ≤ Real.exp ((x / 2) ^ 2) - 1) :
    performanceLimitBound x ≤ wcFidelityLowerBound U := by
  rw [performanceLimitBound_def, wcFidelityLowerBound_def]
  exact max_le_max_right 0 (by linarith [pow_le_pow_left₀ (norm_nonneg _) hbnd 2])

/-- Universal time-bandwidth infidelity over-bound chain: under the interaction-picture method of
averaging hypotheses on `[0, T]`, `1 - performanceLimitBound (T Ω_bnd)` simultaneously bounds
`1 - wcFidelityLowerBound (Ũ T)`, `1 - worstCaseFidelity (Ũ T)`,
`1 - avgFidelityLowerBound (Ũ T)`, and `1 - nuclearNormFidelity (Ũ T)`. -/
theorem infidelity_hierarchy_le_one_sub_performanceLimitBound {nS nB : Type*} [Fintype nS]
    [Fintype nB] [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {T Om_unc Om_avg Om_dev : ℝ} {H_tilde U_tilde : ℝ → Matrix (nS × nB) (nS × nB) ℂ}
    (hT : 0 < T) (hH_cont : ContinuousOn H_tilde (Icc 0 T))
    (hH_herm : ∀ t ∈ Icc 0 T, (H_tilde t).IsHermitian)
    (hU : IsSchrodingerPropagator H_tilde U_tilde T)
    (hOm_unc : ∀ t ∈ Icc 0 T, ‖H_tilde t‖ ≤ Om_unc) (hOm_avg : ‖timeAvg T H_tilde‖ ≤ Om_avg)
    (hOm_dev : ∀ t ∈ Icc 0 T, ‖H_tilde t - timeAvg T H_tilde‖ ≤ Om_dev) :
    1 - nuclearNormFidelity (U_tilde T) ≤ 1 - avgFidelityLowerBound (U_tilde T) ∧
      1 - avgFidelityLowerBound (U_tilde T) ≤ 1 - wcFidelityLowerBound (U_tilde T) ∧
      1 - wcFidelityLowerBound (U_tilde T) ≤
        1 - performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) ∧
      1 - worstCaseFidelity (U_tilde T) ≤
        1 - performanceLimitBound (effectiveTimeBandwidth T Om_unc Om_avg Om_dev) := by
  have hUT := hU.mem_unitaryGroup hH_herm T ⟨hT.le, le_rfl⟩
  have hhier := fidelity_lower_bound_hierarchy hUT
  have hperf := performanceLimitBound_le_wcFidelityLowerBound
    (norm_interactionUnitary_sub_one_le_exp_sub_one hT hH_cont hH_herm hU hOm_unc hOm_avg hOm_dev).2
  have hwc := (wcFidelityLowerBound_le_worstCaseFidelity hUT).1
  exact ⟨by linarith [hhier.2], by linarith [hhier.1], by linarith [hperf],
    by linarith [hperf, hwc]⟩

/-- Pure-bath evolution invariance: `nuclearNormFidelity ((1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) = 1` for
every bath unitary `Φ_B ∈ Matrix.unitaryGroup nB ℂ` on a nonempty bipartite space, witnessing
sharpness of `nuclearNormFidelity ≤ 1` and strict separation from `avgFidelityLowerBound` when
`Φ_B = -1`. -/
theorem nuclearNormFidelity_one_kronecker_eq_one {nS nB : Type*} [Fintype nS] [Fintype nB]
    [DecidableEq nS] [DecidableEq nB] [Nonempty nS] [Nonempty nB]
    {Φ_B : Matrix nB nB ℂ} (hΦ : Φ_B ∈ Matrix.unitaryGroup nB ℂ) :
    nuclearNormFidelity ((1 : Matrix nS nS ℂ) ⊗ₖ Φ_B) = 1 := by
  have hd_pos : (0 : ℝ) < Fintype.card (nS × nB) := Nat.cast_pos.mpr Fintype.card_pos
  have htn_Φ : Φ_B.traceNorm = Fintype.card nB := by
    simpa using Matrix.traceNorm_unitary_mul ⟨Φ_B, hΦ⟩ (1 : Matrix nB nB ℂ)
  rw [nuclearNormFidelity_def, Matrix.partialTraceLeft_kronecker, Matrix.trace_one,
    Matrix.traceNorm_smul, Complex.norm_natCast, htn_Φ, ← Nat.cast_mul, ← Fintype.card_prod,
    div_self hd_pos.ne']

/-- Concrete two-qubit sharpness and strict-separation witness (`nS = Fin 2`, `nB = Fin 2`): for
`Ũ = I_S ⊗ (-I_B)`, both `wcFidelityLowerBound Ũ = 0` and `avgFidelityLowerBound Ũ = 0` while
`nuclearNormFidelity Ũ = 1`. -/
theorem exists_unitary_strict_hierarchy_fin_two :
    ∃ U_tilde : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
      U_tilde ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ ∧
      wcFidelityLowerBound U_tilde = 0 ∧
      avgFidelityLowerBound U_tilde = 0 ∧
      nuclearNormFidelity U_tilde = 1 := by
  let Φ_B : Matrix (Fin 2) (Fin 2) ℂ := (-1 : ℂ) • 1
  have hΦ : Φ_B ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    smul_mem_unitaryGroup_of_norm_eq_one (by simp) (Submonoid.one_mem _)
  let U_tilde : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ Φ_B
  have hU : U_tilde ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
    kronecker_mem_unitaryGroup (Submonoid.one_mem _) hΦ
  have hU_eq : U_tilde = (-1 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    change (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((-1 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
    rw [kronecker_smul, one_kronecker_one]
  have hsub : U_tilde - 1 = (-2 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [hU_eq]; ext p q; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hop : ‖U_tilde - 1‖ = 2 := by
    rw [hsub, norm_smul, l2_opNorm_of_mem_unitaryGroup (Submonoid.one_mem _)]; norm_num
  have hfrob : frobeniusNorm (U_tilde - 1) ^ 2 = 16 := by
    rw [frobeniusNorm_unitary_sub_one_sq hU, hU_eq, Matrix.trace_smul, Matrix.trace_one]; norm_num
  exact ⟨U_tilde, hU, by rw [wcFidelityLowerBound_def, hop]; norm_num,
    by rw [avgFidelityLowerBound_def, hfrob]; norm_num, nuclearNormFidelity_one_kronecker_eq_one hΦ⟩

end FidelityHierarchy
end Papers.arxiv_2507_01215
