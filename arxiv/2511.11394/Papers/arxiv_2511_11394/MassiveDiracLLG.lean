module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_11394.Defs
import Papers.arxiv_2511_11394.BandGeometry
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-Band Massive Dirac Model and Landau-Lifshitz-Gilbert Reduction

Formalizes the two-band massive Dirac model and extended Hubbard interaction from Bruno Mera and
Tomoki Ozawa, *Relaxation toward an Ideal Chern Band through Coupling to a Markovian Bath*
(`arXiv:2511.11394v2`, Paragraph 7, `arxiv_v2.tex:219-272`):

1. **Bloch-sphere projector parametrization**: Hermiticity, unit trace, product formula, and
   unit-sphere characterization ($|\vec{n}|^2 = 1$) of idempotency and rank-$1$ Slater projectors.
2. **Massive Dirac model, periodicity, spectral gap, and hopping bounds**: Hermiticity,
   tracelessness, $2\pi$-periodicity on $\mathrm{BZ}^2$, non-vanishing gap at $M = -1/2$,
   unit-sphere hopping bounds $|\vec{d} \cdot \vec{n}| \le |\vec{d}|$, lower-band saturation,
   and lower-band eigenprojector identities.
3. **Calculus-linked LLG PDE equivalence, sphere conservation, and Bloch quantum geometry**:
   first and second partial derivatives of $P(\vec{n})$, identity
   $\frac{\delta H_S}{\delta P} = \frac{1}{2} \vec{h} \cdot \vec{\sigma}$, calculus-linked
   equivalence between the matrix metriplectic PDE and the LLG equation, conservation of
   $|\vec{n}(t)|^2$ along LLG trajectories, and Bloch-vector formulas for $E_T$, $g_{ij}$,
   $F_{12}$, $E_{\mathrm{D}}$, and $\mathcal{C}$.
4. **Extended Hubbard interaction and Dirichlet coupling**: even parity, quartic Taylor error
   bound, closed-form $\lambda_{\mathrm{D}}$, and the Fig. 2 enclosure
   $1.1825 < \lambda_{\mathrm{D}} < 1.1835$ at $(U, V, Q) = (8, 3/4, \pi/2)$.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory

/-! ### 1. Bloch-Sphere Projector Parametrization -/

/-- $P(\vec{n}) = \frac{1}{2}(I + \vec{n} \cdot \vec{\sigma})$ is Hermitian. -/
theorem isHermitian_blochProjector (nVec : Fin 3 → ℝ) :
    (blochProjector nVec).IsHermitian := by
  rw [blochProjector_def, Matrix.IsHermitian, conjTranspose_smul, conjTranspose_add,
    conjTranspose_one, (TauCeti.isHermitian_pauli nVec).eq]
  simp

/-- $P(\vec{n}) = \frac{1}{2}(I + \vec{n} \cdot \vec{\sigma})$ has unit trace. -/
@[simp]
theorem trace_blochProjector (nVec : Fin 3 → ℝ) :
    (blochProjector nVec).trace = 1 := by
  rw [blochProjector_def, trace_smul, trace_add, trace_one, TauCeti.trace_pauli]
  norm_num

/-- Product of two Bloch-sphere matrices decomposed into scalar and Pauli components. -/
theorem blochProjector_mul_blochProjector (n₁ n₂ : Fin 3 → ℝ) :
    blochProjector n₁ * blochProjector n₂ =
      (4⁻¹ : ℂ) • (((1 + (n₁ ⬝ᵥ n₂ : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        TauCeti.pauli (n₁ + n₂) + I • TauCeti.pauli (n₁ ⨯₃ n₂)) := by
  rw [blochProjector_def, blochProjector_def, smul_mul_smul_comm, add_mul, one_mul, mul_add,
    mul_one, TauCeti.pauli_mul_pauli, map_add]
  ext i j
  simp
  ring

/-- Square of $P(\vec{n})$:
$P(\vec{n})^2 = \frac{1}{4}\big((1 + |\vec{n}|^2) I + 2\,\vec{n} \cdot \vec{\sigma}\big)$. -/
theorem blochProjector_mul_self (nVec : Fin 3 → ℝ) :
    blochProjector nVec * blochProjector nVec =
      (4⁻¹ : ℂ) • (((1 + (nVec ⬝ᵥ nVec : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (2 : ℂ) • TauCeti.pauli nVec) := by
  rw [blochProjector_def, smul_mul_smul_comm, add_mul, one_mul, mul_add, mul_one,
    TauCeti.pauli_mul_self]
  ext i j
  simp
  ring

/-- Trace of $P(\vec{n})^2$ in terms of $\vec{n} \cdot \vec{n}$. -/
theorem trace_blochProjector_mul_self (nVec : Fin 3 → ℝ) :
    (blochProjector nVec * blochProjector nVec).trace =
      (2⁻¹ : ℂ) * (1 + ((nVec ⬝ᵥ nVec : ℝ) : ℂ)) := by
  rw [blochProjector_mul_self, trace_smul, trace_add, trace_smul, trace_smul, trace_one,
    TauCeti.trace_pauli]
  simp
  ring

/-- $P(\vec{n})$ is idempotent iff $\vec{n} \cdot \vec{n} = 1$. -/
theorem isIdempotentElem_blochProjector_iff (nVec : Fin 3 → ℝ) :
    IsIdempotentElem (blochProjector nVec) ↔ nVec ⬝ᵥ nVec = 1 := by
  rw [IsIdempotentElem]
  constructor
  · intro h
    have htr := congrArg Matrix.trace h
    rw [trace_blochProjector_mul_self, trace_blochProjector] at htr
    have hre := congrArg Complex.re htr
    simp at hre
    linarith
  · intro h
    rw [blochProjector_mul_self, h, blochProjector_def]
    ext i j
    simp
    ring

/-- $P(\vec{n})$ is a Slater projector iff $\vec{n} \cdot \vec{n} = 1$. -/
theorem isSlaterProjector_blochProjector_iff (nVec : Fin 3 → ℝ) :
    IsSlaterProjector (blochProjector nVec) ↔ nVec ⬝ᵥ nVec = 1 := by
  rw [isSlaterProjector_iff, and_iff_right (isHermitian_blochProjector nVec),
    isIdempotentElem_blochProjector_iff]

/-- $P(\vec{n})$ is a rank-$1$ Slater projector iff $\vec{n} \cdot \vec{n} = 1$. -/
theorem isRankSlaterProjector_one_blochProjector_iff (nVec : Fin 3 → ℝ) :
    IsRankSlaterProjector 1 (blochProjector nVec) ↔ nVec ⬝ᵥ nVec = 1 := by
  rw [isRankSlaterProjector_iff, trace_blochProjector, Nat.cast_one, and_iff_left rfl,
    isSlaterProjector_blochProjector_iff]

/-- Difference of two Bloch projectors:
$P(\vec{n}_1) - P(\vec{n}_2) = \frac{1}{2} (\vec{n}_1 - \vec{n}_2) \cdot \vec{\sigma}$. -/
theorem blochProjector_sub (n₁ n₂ : Fin 3 → ℝ) :
    blochProjector n₁ - blochProjector n₂ = (2⁻¹ : ℂ) • TauCeti.pauli (n₁ - n₂) := by
  rw [blochProjector_def, blochProjector_def, ← smul_sub, add_sub_add_left_eq_sub, ← map_sub]

/-- Complementary projector of a Bloch-sphere matrix: $I - P(\vec{n}) = P(-\vec{n})$. -/
theorem complProjector_blochProjector (nVec : Fin 3 → ℝ) :
    complProjector (blochProjector nVec) = blochProjector (-nVec) := by
  rw [complProjector_def, blochProjector_def, blochProjector_def, map_neg]
  ext i j
  simp
  ring

/-! ### 2. Two-Band Massive Dirac Model, Periodicity, Spectral Gap, and Hopping Bounds -/

/-- The massive Dirac Hamiltonian $T(\mathbf{k}) = \vec{d}(\mathbf{k}) \cdot \vec{\sigma}$ is
Hermitian. -/
theorem isHermitian_massiveDiracHamiltonian (M : ℝ) (k : Fin 2 → ℝ) :
    (massiveDiracHamiltonian M k).IsHermitian := by
  rw [massiveDiracHamiltonian_def]
  exact TauCeti.isHermitian_pauli (massiveDiracVec M k)

/-- The massive Dirac Hamiltonian $T(\mathbf{k}) = \vec{d}(\mathbf{k}) \cdot \vec{\sigma}$ is
traceless. -/
@[simp]
theorem trace_massiveDiracHamiltonian (M : ℝ) (k : Fin 2 → ℝ) :
    (massiveDiracHamiltonian M k).trace = 0 := by
  rw [massiveDiracHamiltonian_def]
  exact TauCeti.trace_pauli (massiveDiracVec M k)

/-- The massive Dirac Bloch vector $\vec{d}(\mathbf{k})$ is $2\pi$-periodic on $\mathrm{BZ}^2$. -/
theorem isBZPeriodic_massiveDiracVec (M : ℝ) : IsBZPeriodic (massiveDiracVec M) := by
  rw [isBZPeriodic_iff]
  constructor <;> intro k <;> ext i <;> fin_cases i <;>
    simp [Real.sin_add_two_pi, Real.cos_add_two_pi]

/-- The lower-band initial Bloch vector $\vec{n}(0, \mathbf{k})$ is $2\pi$-periodic on
$\mathrm{BZ}^2$. -/
theorem isBZPeriodic_massiveDiracInitialVec (M : ℝ) :
    IsBZPeriodic (massiveDiracInitialVec M) := by
  have hper := (isBZPeriodic_iff _).mp (isBZPeriodic_massiveDiracVec M)
  rw [isBZPeriodic_iff]
  exact ⟨fun k ↦ by simp [massiveDiracInitialVec_def, hper.1 k],
    fun k ↦ by simp [massiveDiracInitialVec_def, hper.2 k]⟩

private theorem dotProduct_self_fin3 (v : Fin 3 → ℝ) :
    v ⬝ᵥ v = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three, add_assoc]

private theorem dotProduct_self_nonneg_fin3 (v : Fin 3 → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dotProduct_self_fin3]
  nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)]

private theorem eq_zero_of_dotProduct_self_eq_zero {v : Fin 3 → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  have hexp := (dotProduct_self_fin3 v).symm.trans h
  ext i
  fin_cases i <;>
    exact mul_self_eq_zero.mp (by
      dsimp
      nlinarith [mul_self_nonneg (v 0), mul_self_nonneg (v 1), mul_self_nonneg (v 2)])

/-- At $M = -1/2$, the massive Dirac Bloch vector has strictly positive squared norm
$\vec{d}(\mathbf{k}) \cdot \vec{d}(\mathbf{k}) > 0$ for all $\mathbf{k} \in \mathbb{R}^2$. -/
theorem dotProduct_massiveDiracVec_self_pos_of_neg_half (k : Fin 2 → ℝ) :
    0 < massiveDiracVec (-1 / 2) k ⬝ᵥ massiveDiracVec (-1 / 2) k := by
  refine lt_of_le_of_ne (dotProduct_self_nonneg_fin3 _) ?_
  intro hzero
  have hv : massiveDiracVec (-1 / 2) k = 0 := eq_zero_of_dotProduct_self_eq_zero hzero.symm
  have hs0 : Real.sin (k 0) = 0 := by simpa using congrFun hv 0
  have hs1 : Real.sin (k 1) = 0 := by simpa using congrFun hv 1
  have hv2 : -1 / 2 - Real.cos (k 0) - Real.cos (k 1) = 0 := by simpa using congrFun hv 2
  have hsum : Real.cos (k 0) + Real.cos (k 1) = -1 / 2 := by linarith
  have hc0 : Real.cos (k 0) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (k 0), sq_eq_zero_iff.mpr hs0]
  have hc1 : Real.cos (k 1) ^ 2 = 1 := by
    linarith [Real.sin_sq_add_cos_sq (k 1), sq_eq_zero_iff.mpr hs1]
  have h2cc : 2 * Real.cos (k 0) * Real.cos (k 1) = -7 / 4 := by
    linear_combination (Real.cos (k 0) + Real.cos (k 1) - 1 / 2) * hsum - hc0 - hc1
  have h4 : (2 * Real.cos (k 0) * Real.cos (k 1)) ^ 2 = 4 := by
    linear_combination 4 * Real.cos (k 1) ^ 2 * hc0 + 4 * hc1
  nlinarith

/-- At $M = -1/2$, the massive Dirac vector $\vec{d}(\mathbf{k})$ never vanishes on
$\mathbb{R}^2$. -/
theorem massiveDiracVec_ne_zero_of_neg_half (k : Fin 2 → ℝ) :
    massiveDiracVec (-1 / 2) k ≠ 0 := by
  intro h
  have hpos := dotProduct_massiveDiracVec_self_pos_of_neg_half k
  rw [h, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Whenever $\vec{d}(\mathbf{k}) \cdot \vec{d}(\mathbf{k}) \ne 0$, the initial Bloch vector
$\vec{n}(0, \mathbf{k}) = -\vec{d}(\mathbf{k}) / |\vec{d}(\mathbf{k})|$ has unit length. -/
theorem dotProduct_massiveDiracInitialVec_self {M : ℝ} {k : Fin 2 → ℝ}
    (hd : massiveDiracVec M k ⬝ᵥ massiveDiracVec M k ≠ 0) :
    massiveDiracInitialVec M k ⬝ᵥ massiveDiracInitialVec M k = 1 := by
  rw [massiveDiracInitialVec_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  have hsq := Real.mul_self_sqrt (dotProduct_self_nonneg_fin3 (massiveDiracVec M k))
  have hne : Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (dotProduct_self_nonneg_fin3 _) (Ne.symm hd))
  field_simp [hne]
  linarith

/-- At $M = -1/2$, $\vec{n}(0, \mathbf{k})$ lies on the unit Bloch sphere for all $\mathbf{k}$. -/
@[simp]
theorem dotProduct_massiveDiracInitialVec_self_of_neg_half (k : Fin 2 → ℝ) :
    massiveDiracInitialVec (-1 / 2) k ⬝ᵥ massiveDiracInitialVec (-1 / 2) k = 1 :=
  dotProduct_massiveDiracInitialVec_self
    (ne_of_gt (dotProduct_massiveDiracVec_self_pos_of_neg_half k))

/-- At $M = -1/2$, $P(0, \mathbf{k})$ is unconditionally a rank-$1$ Slater projector. -/
theorem isRankSlaterProjector_blochProjector_massiveDiracInitialVec (k : Fin 2 → ℝ) :
    IsRankSlaterProjector 1 (blochProjector (massiveDiracInitialVec (-1 / 2) k)) := by
  rw [isRankSlaterProjector_one_blochProjector_iff]
  exact dotProduct_massiveDiracInitialVec_self_of_neg_half k

/-- Cauchy-Schwarz hopping-energy bound on the unit Bloch sphere: if $\vec{n} \cdot \vec{n} = 1$,
then $|\vec{d} \cdot \vec{n}| \le |\vec{d}|$. -/
theorem abs_dotProduct_le_norm_of_unit (dVec : Fin 3 → ℝ) {nVec : Fin 3 → ℝ}
    (hn : nVec ⬝ᵥ nVec = 1) :
    |dVec ⬝ᵥ nVec| ≤ Real.sqrt (dVec ⬝ᵥ dVec) := by
  have hdiff :
      (dVec ⬝ᵥ dVec) * (nVec ⬝ᵥ nVec) - (dVec ⬝ᵥ nVec) ^ 2 =
        (dVec 0 * nVec 1 - dVec 1 * nVec 0) ^ 2 + (dVec 0 * nVec 2 - dVec 2 * nVec 0) ^ 2 +
          (dVec 1 * nVec 2 - dVec 2 * nVec 1) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three]
    ring
  have hsq : (dVec ⬝ᵥ nVec) ^ 2 ≤ dVec ⬝ᵥ dVec := by
    rw [hn, mul_one] at hdiff
    nlinarith [sq_nonneg (dVec 0 * nVec 1 - dVec 1 * nVec 0),
      sq_nonneg (dVec 0 * nVec 2 - dVec 2 * nVec 0),
      sq_nonneg (dVec 1 * nVec 2 - dVec 2 * nVec 1)]
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hsq

/-- Lower-band hopping bound $-|\vec{d}| \le \vec{d} \cdot \vec{n}$ on the unit Bloch sphere. -/
theorem neg_norm_le_dotProduct_of_unit (dVec : Fin 3 → ℝ) {nVec : Fin 3 → ℝ}
    (hn : nVec ⬝ᵥ nVec = 1) :
    -Real.sqrt (dVec ⬝ᵥ dVec) ≤ dVec ⬝ᵥ nVec :=
  (abs_le.mp (abs_dotProduct_le_norm_of_unit dVec hn)).1

/-- Upper-band hopping bound $\vec{d} \cdot \vec{n} \le |\vec{d}|$ on the unit Bloch sphere. -/
theorem dotProduct_le_norm_of_unit (dVec : Fin 3 → ℝ) {nVec : Fin 3 → ℝ}
    (hn : nVec ⬝ᵥ nVec = 1) :
    dVec ⬝ᵥ nVec ≤ Real.sqrt (dVec ⬝ᵥ dVec) :=
  (abs_le.mp (abs_dotProduct_le_norm_of_unit dVec hn)).2

/-- The lower-band initial Bloch vector attains the lower-band hopping energy bound:
$\vec{d}(\mathbf{k}) \cdot \vec{n}(0, \mathbf{k}) = -|\vec{d}(\mathbf{k})|$. -/
theorem dotProduct_massiveDiracVec_initialVec (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracVec M k ⬝ᵥ massiveDiracInitialVec M k =
      -Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) := by
  by_cases hd : massiveDiracVec M k ⬝ᵥ massiveDiracVec M k = 0
  · rw [massiveDiracInitialVec_def, dotProduct_smul, smul_eq_mul, hd, Real.sqrt_zero,
      mul_zero, neg_zero]
  · have hnonneg := dotProduct_self_nonneg_fin3 (massiveDiracVec M k)
    have hne : Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne hnonneg (Ne.symm hd))
    rw [massiveDiracInitialVec_def, dotProduct_smul, smul_eq_mul]
    have hsq := Real.mul_self_sqrt hnonneg
    field_simp [hne]
    linarith

private theorem crossProduct_smul_self_right (c : ℝ) (v : Fin 3 → ℝ) : v ⨯₃ (c • v) = 0 := by
  ext i
  fin_cases i <;> · dsimp [crossProduct]; ring

/-- The initial projector $P(0, \mathbf{k})$ commutes with the massive Dirac Hamiltonian
$T(\mathbf{k})$. -/
theorem matrixComm_massiveDiracHamiltonian_initial_eq_zero (M : ℝ) (k : Fin 2 → ℝ) :
    matrixComm (massiveDiracHamiltonian M k)
      (blochProjector (massiveDiracInitialVec M k)) = 0 := by
  rw [matrixComm_def, massiveDiracHamiltonian_def, blochProjector_def, massiveDiracInitialVec_def,
    mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, ← smul_sub,
    add_sub_add_left_eq_sub, TauCeti.pauli_mul_sub_mul_pauli, crossProduct_smul_self_right,
    map_zero, smul_zero, smul_zero]

/-- At $M = -1/2$, $P(0, \mathbf{k})$ lies in the Hartree-Fock critical set of $T(\mathbf{k})$. -/
theorem blochProjector_massiveDiracInitialVec_mem_hartreeFockCriticalSet (k : Fin 2 → ℝ) :
    blochProjector (massiveDiracInitialVec (-1 / 2) k) ∈
      hartreeFockCriticalSet (fun _ ↦ massiveDiracHamiltonian (-1 / 2) k) := by
  rw [mem_hartreeFockCriticalSet_iff]
  refine ⟨((isRankSlaterProjector_iff _ _).mp
    (isRankSlaterProjector_blochProjector_massiveDiracInitialVec k)).1, ?_⟩
  rw [matrixComm_skew, matrixComm_massiveDiracHamiltonian_initial_eq_zero, neg_zero]

/-- Lower-band eigenprojector identity
$T(\mathbf{k}) P(0, \mathbf{k}) = -|\vec{d}(\mathbf{k})| P(0, \mathbf{k})$. -/
theorem massiveDiracHamiltonian_mul_blochProjector_initial (M : ℝ) (k : Fin 2 → ℝ) :
    massiveDiracHamiltonian M k * blochProjector (massiveDiracInitialVec M k) =
      -((Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) : ℂ) •
        blochProjector (massiveDiracInitialVec M k)) := by
  by_cases hd : massiveDiracVec M k ⬝ᵥ massiveDiracVec M k = 0
  · rw [massiveDiracHamiltonian_def, hd, eq_zero_of_dotProduct_self_eq_zero hd, map_zero,
      zero_mul, Real.sqrt_zero, ofReal_zero, zero_smul, neg_zero]
  · have hne : Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) ≠ 0 :=
      Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (dotProduct_self_nonneg_fin3 _) (Ne.symm hd))
    have hvec_eq : massiveDiracVec M k =
        -Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) •
          massiveDiracInitialVec M k := by
      rw [massiveDiracInitialVec_def, smul_smul]; ext i; simp [hne]
    rw [massiveDiracHamiltonian_def, blochProjector_def, mul_smul_comm, mul_add, mul_one,
      TauCeti.pauli_mul_pauli, dotProduct_massiveDiracVec_initialVec, massiveDiracInitialVec_def,
      crossProduct_smul_self_right, map_zero, smul_zero, add_zero, ← massiveDiracInitialVec_def]
    have hpauli : TauCeti.pauli (massiveDiracVec M k) =
        -((Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k) : ℂ) •
          TauCeti.pauli (massiveDiracInitialVec M k)) := by
      conv_lhs => rw [hvec_eq]
      rw [neg_smul, map_neg, map_smul, Complex.coe_smul]
    rw [hpauli]
    ext i j
    simp
    ring

/-! ### 3. Calculus-Linked Bloch Derivatives, LLG PDE Equivalence, and Quantum Geometry -/

private theorem hasDerivAt_half_pauli {v : ℝ → Fin 3 → ℝ} {dv : Fin 3 → ℝ} {t : ℝ}
    (hv : ∀ a, HasDerivAt (fun s ↦ v s a) (dv a) t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ ((2⁻¹ : ℂ) • TauCeti.pauli (v s)) i j)
      (((2⁻¹ : ℂ) • TauCeti.pauli dv) i j) t := by
  have h0 : HasDerivAt (fun s ↦ (v s 0 : ℂ)) (dv 0 : ℂ) t := (hv 0).ofReal_comp
  have h1 : HasDerivAt (fun s ↦ (v s 1 : ℂ)) (dv 1 : ℂ) t := (hv 1).ofReal_comp
  have h2 : HasDerivAt (fun s ↦ (v s 2 : ℂ)) (dv 2 : ℂ) t := (hv 2).ofReal_comp
  fin_cases i <;> fin_cases j
  · simpa [TauCeti.pauli_apply] using h2.const_mul (2⁻¹ : ℂ)
  · simpa [TauCeti.pauli_apply] using (h0.sub (h1.mul_const I)).const_mul (2⁻¹ : ℂ)
  · simpa [TauCeti.pauli_apply] using (h0.add (h1.mul_const I)).const_mul (2⁻¹ : ℂ)
  · simpa [TauCeti.pauli_apply] using h2.neg.const_mul (2⁻¹ : ℂ)

/-- Entrywise derivative of a Bloch projector:
$\frac{d}{ds} P(\vec{n}(s)) = \frac{1}{2} \vec{n}'(s) \cdot \vec{\sigma}$. -/
theorem hasDerivAt_blochProjector {nVec : ℝ → Fin 3 → ℝ} {dn : Fin 3 → ℝ} {t : ℝ}
    (hn : ∀ a, HasDerivAt (fun s ↦ nVec s a) (dn a) t) (i j : Fin 2) :
    HasDerivAt (fun s ↦ blochProjector (nVec s) i j)
      (((2⁻¹ : ℂ) • TauCeti.pauli dn) i j) t := by
  have heq : (fun s ↦ blochProjector (nVec s) i j) =
      fun s ↦ (2⁻¹ : ℂ) * (1 : Matrix (Fin 2) (Fin 2) ℂ) i j +
        ((2⁻¹ : ℂ) • TauCeti.pauli (nVec s)) i j := by
    ext s; rw [blochProjector_def]; simp [mul_add]
  rw [heq]
  exact (hasDerivAt_half_pauli hn i j).const_add _

private theorem hasDerivAt_partialDeriv_coord (r : Fin 2)
    (f : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ)
    (hf : ∀ a, DifferentiableAt ℝ (fun s ↦ f (Function.update k r s) a) (k r)) (a : Fin 3) :
    HasDerivAt (fun s ↦ f (Function.update k r s) a) (partialDeriv r f k a) (k r) := by
  have hpi : HasDerivAt (fun s ↦ f (Function.update k r s))
      (fun b ↦ deriv (fun s ↦ f (Function.update k r s) b) (k r)) (k r) :=
    hasDerivAt_pi.mpr fun b ↦ (hf b).hasDerivAt
  rw [partialDeriv_def, hpi.deriv]
  exact (hf a).hasDerivAt

/-- First coordinate partial derivative of a Bloch projector field:
$\partial_r P(\vec{n}(\mathbf{k})) = \frac{1}{2} (\partial_r \vec{n}(\mathbf{k})) \cdot
\vec{\sigma}$. -/
theorem matrixPartialDeriv_blochProjector (r : Fin 2)
    (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ)
    (hdiff : ∀ a, DifferentiableAt ℝ (fun s ↦ nField (Function.update k r s) a) (k r)) :
    matrixPartialDeriv r (fun x ↦ blochProjector (nField x)) k =
      (2⁻¹ : ℂ) • TauCeti.pauli (partialDeriv r nField k) := by
  ext i j
  rw [matrixPartialDeriv_apply, partialDeriv_def]
  exact (hasDerivAt_blochProjector (hasDerivAt_partialDeriv_coord r nField k hdiff) i j).deriv

/-- Second coordinate partial derivative of a Bloch projector field:
$\partial_r \partial_s P(\vec{n}(\mathbf{k})) =
\frac{1}{2} (\partial_r \partial_s \vec{n}(\mathbf{k})) \cdot \vec{\sigma}$. -/
theorem matrixPartialDeriv2_blochProjector (r s : Fin 2)
    (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ)
    (h1 : ∀ᶠ u in nhds (k r), ∀ a,
      DifferentiableAt ℝ (fun v ↦ nField (Function.update (Function.update k r u) s v) a)
        (Function.update k r u s))
    (h2 : ∀ a, DifferentiableAt ℝ (fun u ↦ partialDeriv s nField (Function.update k r u) a)
      (k r)) :
    matrixPartialDeriv2 r s (fun x ↦ blochProjector (nField x)) k =
      (2⁻¹ : ℂ) • TauCeti.pauli (partialDeriv2 r s nField k) := by
  ext i j
  rw [matrixPartialDeriv2_apply, partialDeriv2_def, partialDeriv_def]
  have hhd : HasDerivAt (fun u ↦ ((2⁻¹ : ℂ) • TauCeti.pauli
      (partialDeriv s nField (Function.update k r u))) i j)
      (((2⁻¹ : ℂ) • TauCeti.pauli (partialDeriv2 r s nField k)) i j) (k r) := by
    rw [partialDeriv2_def]
    exact hasDerivAt_half_pauli (hasDerivAt_partialDeriv_coord r (partialDeriv s nField) k h2) i j
  have hev : (fun u ↦ partialDeriv s (fun x ↦ blochProjector (nField x) i j)
      (Function.update k r u)) =ᶠ[nhds (k r)]
      fun u ↦ ((2⁻¹ : ℂ) • TauCeti.pauli
        (partialDeriv s nField (Function.update k r u))) i j := by
    filter_upwards [h1] with u hu
    have hmp := matrixPartialDeriv_blochProjector s nField (Function.update k r u) hu
    simpa [matrixPartialDeriv_apply] using congrFun (congrFun hmp i) j
  exact (hhd.congr_of_eventuallyEq hev).deriv

/-- For $h = I_2$, the anisotropic Laplacian of $\frac{1}{2}(\partial_i \partial_j \vec{n}) \cdot
\vec{\sigma}$ reduces to $\frac{1}{2} (\partial_0^2 \vec{n} + \partial_1^2 \vec{n}) \cdot
\vec{\sigma}$. -/
theorem anisotropicLaplacian_one_half_pauli (d2n : Fin 2 → Fin 2 → Fin 3 → ℝ) :
    anisotropicLaplacian 1 (fun i j ↦ (2⁻¹ : ℂ) • TauCeti.pauli (d2n i j)) =
      (2⁻¹ : ℂ) • TauCeti.pauli (d2n 0 0 + d2n 1 1) := by
  rw [anisotropicLaplacian_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, map_add,
    smul_add]
  simp

/-- Calculus-linked functional derivative identity on the Bloch sphere:
$\frac{\delta H_S}{\delta P(\mathbf{k})} = \frac{1}{2} \vec{h}(\mathbf{k}) \cdot \vec{\sigma}$. -/
theorem bzApproxFunctionalDeriv_blochProjector_eq_half_pauli_bzLLGEffectiveField
    (lamT lamD : ℝ) (dField nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ)
    (h1 : ∀ r : Fin 2, ∀ᶠ u in nhds (k r), ∀ a,
      DifferentiableAt ℝ (fun v ↦ nField (Function.update k r v) a) u)
    (h2 : ∀ r : Fin 2, ∀ a,
      DifferentiableAt ℝ (fun u ↦ partialDeriv r nField (Function.update k r u) a) (k r)) :
    bzApproxFunctionalDeriv lamT lamD 1 (fun x ↦ TauCeti.pauli (dField x))
      (fun x ↦ blochProjector (nField x)) k =
      (2⁻¹ : ℂ) • TauCeti.pauli (bzLLGEffectiveField lamT lamD dField nField k) := by
  have hdiag : ∀ r : Fin 2,
      matrixPartialDeriv2 r r (fun x ↦ blochProjector (nField x)) k =
        (2⁻¹ : ℂ) • TauCeti.pauli (partialDeriv2 r r nField k) := fun r ↦ by
    refine matrixPartialDeriv2_blochProjector r r nField k ?_ (h2 r)
    filter_upwards [h1 r] with u hu a
    simpa [Function.update_idem, Function.update_self] using hu a
  have hlap : bzAnisotropicLaplacian 1 (fun x ↦ blochProjector (nField x)) k =
      (2⁻¹ : ℂ) • TauCeti.pauli (vecLaplacian nField k) := by
    rw [bzAnisotropicLaplacian_def, anisotropicLaplacian_def, vecLaplacian_def, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two, map_add, smul_add]
    simp [hdiag 0, hdiag 1]
  rw [bzApproxFunctionalDeriv_def, bzRescaledApproxFunctionalDeriv_def, hlap,
    bzLLGEffectiveField_def, llgEffectiveField_def, rescaledLLGEffectiveField_def, map_smul,
    map_sub, map_smul, map_smul]
  ext i j
  simp [Complex.real_smul]
  ring

/-- Pauli commutator identity
$[P(\vec{n}), \frac{1}{2}\vec{h}\cdot\vec{\sigma}] =
\frac{i}{2}(\vec{n} \times \vec{h}) \cdot \vec{\sigma}$. -/
theorem matrixComm_blochProjector_half_pauli (nVec hVec : Fin 3 → ℝ) :
    matrixComm (blochProjector nVec) ((2⁻¹ : ℂ) • TauCeti.pauli hVec) =
      (2⁻¹ * I) • TauCeti.pauli (nVec ⨯₃ hVec) := by
  rw [matrixComm_def, blochProjector_def, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub,
    add_mul, one_mul, mul_add, mul_one, add_sub_add_left_eq_sub,
    TauCeti.pauli_mul_sub_mul_pauli, smul_smul]
  ring_nf

/-- Conservative Hamiltonian flow on the Bloch sphere:
$i[P(\vec{n}), \frac{1}{2}\vec{h}\cdot\vec{\sigma}] =
-\frac{1}{2}(\vec{n} \times \vec{h}) \cdot \vec{\sigma}$. -/
theorem hamiltonianFlowRHS_blochProjector_half_pauli (nVec hVec : Fin 3 → ℝ) :
    hamiltonianFlowRHS ((2⁻¹ : ℂ) • TauCeti.pauli hVec) (blochProjector nVec) =
      (2⁻¹ : ℂ) • TauCeti.pauli (-(nVec ⨯₃ hVec)) := by
  rw [hamiltonianFlowRHS_def, matrixComm_blochProjector_half_pauli, map_neg, smul_neg, smul_smul]
  have hI : I * (2⁻¹ * I) = -(2⁻¹ : ℂ) := by rw [mul_comm, mul_assoc, I_mul_I]; ring
  rw [hI, neg_smul]

/-- Grassmannian double-commutator tangent projection on the Bloch sphere:
$[P(\vec{n}), [P(\vec{n}), \frac{1}{2}\vec{h}\cdot\vec{\sigma}]] =
-\frac{1}{2}\big(\vec{n} \times (\vec{n} \times \vec{h})\big) \cdot \vec{\sigma}$. -/
theorem grassmannianProj_blochProjector_half_pauli (nVec hVec : Fin 3 → ℝ) :
    grassmannianProj (blochProjector nVec) ((2⁻¹ : ℂ) • TauCeti.pauli hVec) =
      -(2⁻¹ : ℂ) • TauCeti.pauli (nVec ⨯₃ (nVec ⨯₃ hVec)) := by
  rw [grassmannianProj_def, matrixComm_blochProjector_half_pauli]
  have hcomm : matrixComm (blochProjector nVec) ((2⁻¹ * I) • TauCeti.pauli (nVec ⨯₃ hVec)) =
      I • matrixComm (blochProjector nVec) ((2⁻¹ : ℂ) • TauCeti.pauli (nVec ⨯₃ hVec)) := by
    rw [matrixComm_def, matrixComm_def, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
      smul_mul_assoc, ← smul_sub, ← smul_sub, smul_smul, mul_comm I (2⁻¹ : ℂ)]
  rw [hcomm, matrixComm_blochProjector_half_pauli, smul_smul]
  have hI : I * (2⁻¹ * I) = -(2⁻¹ : ℂ) := by rw [mul_comm, mul_assoc, I_mul_I]; ring
  rw [hI]

/-- The matrix metriplectic flow right-hand side reduces to
$\frac{1}{2}\big(-\vec{n} \times \vec{h} +
\gamma\,\vec{n} \times (\vec{n} \times \vec{h})\big) \cdot \vec{\sigma}$. -/
theorem metriplecticFlowRHS_blochProjector_half_pauli (γ : ℝ) (nVec hVec : Fin 3 → ℝ) :
    metriplecticFlowRHS γ ((2⁻¹ : ℂ) • TauCeti.pauli hVec) (blochProjector nVec) =
      (2⁻¹ : ℂ) • TauCeti.pauli (llgRHS γ nVec hVec) := by
  rw [metriplecticFlowRHS_def, ← hamiltonianFlowRHS_def,
    hamiltonianFlowRHS_blochProjector_half_pauli, grassmannianProj_blochProjector_half_pauli,
    llgRHS_def, map_add, map_smul, Complex.coe_smul, smul_add]
  ext i j
  simp
  ring

/-- Pointwise algebraic equivalence between the matrix metriplectic equation and the
Landau-Lifshitz-Gilbert equation. -/
theorem metriplecticFlow_blochProjector_iff_llg (γ : ℝ) (dn nVec hVec : Fin 3 → ℝ) :
    (2⁻¹ : ℂ) • TauCeti.pauli dn =
      metriplecticFlowRHS γ ((2⁻¹ : ℂ) • TauCeti.pauli hVec) (blochProjector nVec) ↔
      dn = llgRHS γ nVec hVec := by
  rw [metriplecticFlowRHS_blochProjector_half_pauli]
  have h2 : (2⁻¹ : ℂ) ≠ 0 := by norm_num
  rw [smul_right_inj h2, TauCeti.pauli_injective.eq_iff]

/-- **Calculus-linked LLG PDE equivalence**: a Bloch projector field $P(t, \mathbf{k}) =
\frac{1}{2}(I + \vec{n}(t, \mathbf{k}) \cdot \vec{\sigma})$ satisfies the matrix metriplectic PDE
with $\frac{\delta H_S}{\delta P}$ iff $\vec{n}$ satisfies the Landau-Lifshitz-Gilbert PDE
$\partial_t \vec{n} = -\vec{n} \times \vec{h} + \gamma \vec{n} \times (\vec{n} \times \vec{h})$
with $(2\pi)^2 \vec{h} = 2\lambda_T \vec{d} - \lambda_{\mathrm{D}} \nabla^2 \vec{n}$. -/
theorem hasDerivAt_blochProjector_metriplecticFlow_iff_llg (γ lamT lamD : ℝ)
    (dField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (n : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (t : ℝ) (k : Fin 2 → ℝ) (dn : Fin 3 → ℝ)
    (ht : ∀ a, HasDerivAt (fun s ↦ n s k a) (dn a) t)
    (h1 : ∀ r : Fin 2, ∀ᶠ u in nhds (k r), ∀ a,
      DifferentiableAt ℝ (fun v ↦ n t (Function.update k r v) a) u)
    (h2 : ∀ r : Fin 2, ∀ a,
      DifferentiableAt ℝ (fun u ↦ partialDeriv r (n t) (Function.update k r u) a) (k r)) :
    (∀ i j, HasDerivAt (fun s ↦ blochProjector (n s k) i j)
      (metriplecticFlowRHS γ
        (bzApproxFunctionalDeriv lamT lamD 1 (fun x ↦ TauCeti.pauli (dField x))
          (fun x ↦ blochProjector (n t x)) k)
        (blochProjector (n t k)) i j) t) ↔
      dn = llgRHS γ (n t k) (bzLLGEffectiveField lamT lamD dField (n t) k) := by
  rw [bzApproxFunctionalDeriv_blochProjector_eq_half_pauli_bzLLGEffectiveField lamT lamD dField
    (n t) k h1 h2, ← metriplecticFlow_blochProjector_iff_llg]
  have hP := hasDerivAt_blochProjector ht
  exact ⟨fun hRHS ↦ by ext i j; exact (hP i j).unique (hRHS i j),
    fun heq i j ↦ heq ▸ hP i j⟩

/-- The LLG vector field is pointwise orthogonal to $\vec{n}$. -/
@[simp]
theorem dotProduct_llgRHS_self_eq_zero (γ : ℝ) (nVec hVec : Fin 3 → ℝ) :
    nVec ⬝ᵥ llgRHS γ nVec hVec = 0 := by
  rw [llgRHS_def]
  simp [dotProduct, Fin.sum_univ_three, crossProduct]
  ring

/-- Along any differentiable LLG trajectory, $\frac{d}{dt}(\vec{n}(t) \cdot \vec{n}(t)) = 0$. -/
theorem hasDerivAt_dotProduct_self_along_llg (γ : ℝ) (n h : ℝ → Fin 3 → ℝ) (t : ℝ)
    (hn : ∀ a, HasDerivAt (fun s ↦ n s a) (llgRHS γ (n t) (h t) a) t) :
    HasDerivAt (fun s ↦ n s ⬝ᵥ n s) 0 t := by
  have heq : (fun s ↦ n s ⬝ᵥ n s) =
      fun s ↦ n s 0 * n s 0 + n s 1 * n s 1 + n s 2 * n s 2 :=
    funext fun s ↦ dotProduct_self_fin3 (n s)
  rw [heq]
  refine ((((hn 0).mul (hn 0)).add ((hn 1).mul (hn 1))).add ((hn 2).mul (hn 2))).congr_deriv ?_
  have horth := dotProduct_llgRHS_self_eq_zero γ (n t) (h t)
  simp only [dotProduct, Fin.sum_univ_three] at horth
  linarith

/-- Conservation of the Bloch-sphere norm along LLG trajectories on $[a, b]$. -/
theorem dotProduct_self_const_along_llg (γ : ℝ) (n h : ℝ → Fin 3 → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hllg : ∀ t ∈ Set.Icc a b, ∀ i, HasDerivAt (fun s ↦ n s i) (llgRHS γ (n t) (h t) i) t) :
    n b ⬝ᵥ n b = n a ⬝ᵥ n a := by
  have h0 := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ n s ⬝ᵥ n s)
    (f' := fun _ ↦ (0 : ℝ))
    (fun t ht ↦ hasDerivAt_dotProduct_self_along_llg γ n h t
      (hllg t (by rwa [Set.uIcc_of_le hab] at ht)))
    intervalIntegrable_const
  simp at h0
  linarith

/-- Coupled global trajectory equivalence and unit-sphere preservation for the LLG PDE on
$[a, b]$: any spatially $C^2$ trajectory $\vec{n}(t, \mathbf{k})$ starting on the unit Bloch
sphere ($|\vec{n}(a, \mathbf{k})|^2 = 1$) and solving the LLG PDE with effective field
$\vec{h}$ stays a rank-$1$ Slater projector $P(\vec{n}(t, \mathbf{k}))$ for all $t \in [a, b]$
and solves the Brillouin-zone matrix metriplectic PDE. -/
theorem isRankSlaterProjector_and_metriplecticFlow_along_llg (γ lamT lamD : ℝ)
    (dField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (n : ℝ → (Fin 2 → ℝ) → (Fin 3 → ℝ)) {a b : ℝ}
    (hUnit0 : ∀ k, n a k ⬝ᵥ n a k = 1)
    (h1 : ∀ t ∈ Set.Icc a b, ∀ k : Fin 2 → ℝ, ∀ r : Fin 2, ∀ᶠ u in nhds (k r), ∀ c,
      DifferentiableAt ℝ (fun v ↦ n t (Function.update k r v) c) u)
    (h2 : ∀ t ∈ Set.Icc a b, ∀ k : Fin 2 → ℝ, ∀ r : Fin 2, ∀ c,
      DifferentiableAt ℝ (fun u ↦ partialDeriv r (n t) (Function.update k r u) c) (k r))
    (hLLG : ∀ t ∈ Set.Icc a b, ∀ k : Fin 2 → ℝ, ∀ c : Fin 3,
      HasDerivAt (fun s ↦ n s k c)
        (llgRHS γ (n t k) (bzLLGEffectiveField lamT lamD dField (n t) k) c) t) :
    (∀ t ∈ Set.Icc a b, ∀ k, IsRankSlaterProjector 1 (blochProjector (n t k))) ∧
      (∀ t ∈ Set.Icc a b, ∀ k i j, HasDerivAt (fun s ↦ blochProjector (n s k) i j)
        (metriplecticFlowRHS γ
          (bzApproxFunctionalDeriv lamT lamD 1 (fun x ↦ TauCeti.pauli (dField x))
            (fun x ↦ blochProjector (n t x)) k)
          (blochProjector (n t k)) i j) t) := by
  refine ⟨fun t ht k ↦ ?_, fun t ht k ↦ ?_⟩
  · have hconst := dotProduct_self_const_along_llg γ (fun s ↦ n s k)
      (fun s ↦ bzLLGEffectiveField lamT lamD dField (n s) k) ht.1
      (fun s hs c ↦ hLLG s ⟨hs.1, hs.2.trans ht.2⟩ k c)
    rw [isRankSlaterProjector_one_blochProjector_iff, hconst, hUnit0 k]
  · exact (hasDerivAt_blochProjector_metriplecticFlow_iff_llg γ lamT lamD dField n t k
      (llgRHS γ (n t k) (bzLLGEffectiveField lamT lamD dField (n t) k))
      (hLLG t ht k) (h1 t ht k) (h2 t ht k)).mpr rfl

/-- $\mathrm{tr}((\vec{d} \cdot \vec{\sigma}) P(\vec{n})) = \vec{d} \cdot \vec{n}$. -/
@[simp]
theorem trace_pauli_mul_blochProjector (dVec nVec : Fin 3 → ℝ) :
    (TauCeti.pauli dVec * blochProjector nVec).trace = ((dVec ⬝ᵥ nVec : ℝ) : ℂ) := by
  rw [blochProjector_def, mul_smul_comm, mul_add, mul_one, trace_smul, trace_add,
    TauCeti.trace_pauli, TauCeti.trace_pauli_mul_pauli]
  ring

/-- Brillouin-zone hopping energy functional for a two-band Bloch projector:
$E_T = \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}}{(2\pi)^2} \vec{d}(\mathbf{k}) \cdot
\vec{n}(\mathbf{k})$. -/
theorem bzKineticEnergy_pauli_blochProjector (d n : (Fin 2 → ℝ) → (Fin 3 → ℝ)) :
    bzKineticEnergy (fun k ↦ TauCeti.pauli (d k)) (fun k ↦ blochProjector (n k)) =
      ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ d k ⬝ᵥ n k) := by
  simp only [bzKineticEnergy_def, trace_pauli_mul_blochProjector, ofReal_re]

/-- Integrated lower-band and upper-band hopping energy bounds on $\mathrm{BZ}^2$:
for continuous $\vec{d}, \vec{n}$ with $|\vec{n}(\mathbf{k})|^2 = 1$ on $\mathrm{BZ}^2$,
$-\int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}}{(2\pi)^2} |\vec{d}(\mathbf{k})| \le
E_T(\vec{d}, P(\vec{n})) \le
\int_{\mathrm{BZ}^2} \frac{d^2\mathbf{k}}{(2\pi)^2} |\vec{d}(\mathbf{k})|$. -/
theorem bzKineticEnergy_pauli_blochProjector_bounds (d n : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hd : Continuous d) (hn : Continuous n) (hunit : ∀ k ∈ bzSet, n k ⬝ᵥ n k = 1) :
    -(((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ Real.sqrt (d k ⬝ᵥ d k))) ≤
        bzKineticEnergy (fun k ↦ TauCeti.pauli (d k)) (fun k ↦ blochProjector (n k)) ∧
      bzKineticEnergy (fun k ↦ TauCeti.pauli (d k)) (fun k ↦ blochProjector (n k)) ≤
        ((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ Real.sqrt (d k ⬝ᵥ d k)) := by
  have hdot : Continuous (fun k ↦ d k ⬝ᵥ n k) := by
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((continuous_apply 0).comp hd).mul ((continuous_apply 0).comp hn)).add
      (((continuous_apply 1).comp hd).mul ((continuous_apply 1).comp hn))).add
      (((continuous_apply 2).comp hd).mul ((continuous_apply 2).comp hn))
  have hnorm : Continuous (fun k ↦ Real.sqrt (d k ⬝ᵥ d k)) := by
    refine Real.continuous_sqrt.comp ?_
    simp only [dotProduct, Fin.sum_univ_three]
    exact ((((continuous_apply 0).comp hd).mul ((continuous_apply 0).comp hd)).add
      (((continuous_apply 1).comp hd).mul ((continuous_apply 1).comp hd))).add
      (((continuous_apply 2).comp hd).mul ((continuous_apply 2).comp hd))
  have hlo : bzIntegral (fun k ↦ -Real.sqrt (d k ⬝ᵥ d k)) ≤
      bzIntegral (fun k ↦ d k ⬝ᵥ n k) :=
    bzIntegral_mono hnorm.neg.continuousOn hdot.continuousOn
      fun k hk ↦ neg_norm_le_dotProduct_of_unit (d k) (hunit k hk)
  have hhi : bzIntegral (fun k ↦ d k ⬝ᵥ n k) ≤
      bzIntegral (fun k ↦ Real.sqrt (d k ⬝ᵥ d k)) :=
    bzIntegral_mono hdot.continuousOn hnorm.continuousOn
      fun k hk ↦ dotProduct_le_norm_of_unit (d k) (hunit k hk)
  have hneg : bzIntegral (fun k ↦ -Real.sqrt (d k ⬝ᵥ d k)) =
      -bzIntegral (fun k ↦ Real.sqrt (d k ⬝ᵥ d k)) := by
    simpa [neg_one_mul] using
      bzIntegral_const_mul (-1 : ℝ) (fun k ↦ Real.sqrt (d k ⬝ᵥ d k))
  have hc : (0 : ℝ) ≤ ((2 * Real.pi) ^ 2)⁻¹ := by positivity
  rw [bzKineticEnergy_pauli_blochProjector d n]
  rw [hneg] at hlo
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hc
    linarith
  · exact mul_le_mul_of_nonneg_left hhi hc

/-- Exact lower-band hopping energy saturation for the initial massive Dirac ground-state
projector $\vec{n}(0, \mathbf{k}) = -\vec{d}(\mathbf{k}) / |\vec{d}(\mathbf{k})|$. -/
theorem bzKineticEnergy_massiveDirac_initial (M : ℝ) :
    bzKineticEnergy (massiveDiracHamiltonian M)
        (fun k ↦ blochProjector (massiveDiracInitialVec M k)) =
      -(((2 * Real.pi) ^ 2)⁻¹ *
        bzIntegral (fun k ↦ Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k))) := by
  have hHam : massiveDiracHamiltonian M = fun k ↦ TauCeti.pauli (massiveDiracVec M k) :=
    funext fun k ↦ massiveDiracHamiltonian_def M k
  rw [hHam, bzKineticEnergy_pauli_blochProjector]
  simp_rw [dotProduct_massiveDiracVec_initialVec]
  have hneg : bzIntegral (fun k ↦ -Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k)) =
      -bzIntegral (fun k ↦ Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k)) := by
    simpa [neg_one_mul] using
      bzIntegral_const_mul (-1 : ℝ)
        (fun k ↦ Real.sqrt (massiveDiracVec M k ⬝ᵥ massiveDiracVec M k))
  rw [hneg]
  ring

/-- Bloch-vector quantum metric entry:
$g_{ij} = \mathrm{Re}\,\mathrm{tr}(\partial_i P \, \partial_j P) =
\frac{1}{2} (\partial_i \vec{n} \cdot \partial_j \vec{n})$. -/
theorem quantumMetricEntry_blochProjector (dn : Fin 2 → Fin 3 → ℝ) (i j : Fin 2) :
    quantumMetricEntry (fun a ↦ (2⁻¹ : ℂ) • TauCeti.pauli (dn a)) i j =
      2⁻¹ * (dn i ⬝ᵥ dn j) := by
  rw [quantumMetricEntry_apply, smul_mul_smul_comm, trace_smul, TauCeti.trace_pauli_mul_pauli]
  have h : (2⁻¹ * 2⁻¹ : ℂ) • (2 * ((dn i ⬝ᵥ dn j : ℝ) : ℂ)) =
      ((2⁻¹ * (dn i ⬝ᵥ dn j) : ℝ) : ℂ) := by push_cast; ring
  rw [h, ofReal_re]

/-- Pointwise Bloch-vector Berry curvature formula:
$F_{12} = -\vec{n} \cdot (\partial_0 \vec{n} \times \partial_1 \vec{n})$. -/
theorem berryCurvatureDensity_blochProjector (nVec : Fin 3 → ℝ) (dn : Fin 2 → Fin 3 → ℝ) :
    berryCurvatureDensity (blochProjector nVec) (fun i ↦ (2⁻¹ : ℂ) • TauCeti.pauli (dn i)) =
      -(nVec ⬝ᵥ (dn 0 ⨯₃ dn 1)) := by
  rw [berryCurvatureDensity_apply, matrixComm_def, smul_mul_smul_comm, smul_mul_smul_comm,
    ← smul_sub, TauCeti.pauli_mul_sub_mul_pauli, smul_smul, mul_smul_comm, trace_smul,
    trace_mul_comm, trace_pauli_mul_blochProjector, dotProduct_comm]
  have hscalar : (2⁻¹ * 2⁻¹ * (2 * I) : ℂ) • ((nVec ⬝ᵥ (dn 0 ⨯₃ dn 1) : ℝ) : ℂ) =
      ((2⁻¹ * (nVec ⬝ᵥ (dn 0 ⨯₃ dn 1)) : ℝ) : ℂ) * I := by push_cast; ring
  rw [hscalar, mul_I_im, ofReal_re]
  ring

/-- Calculus-linked Bloch-vector Berry curvature on $\mathrm{BZ}^2$. -/
theorem bzBerryCurvature_blochProjector (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (k : Fin 2 → ℝ)
    (hdiff : ∀ r : Fin 2, ∀ a : Fin 3,
      DifferentiableAt ℝ (fun s ↦ nField (Function.update k r s) a) (k r)) :
    bzBerryCurvature (fun x ↦ blochProjector (nField x)) k =
      -(nField k ⬝ᵥ (partialDeriv 0 nField k ⨯₃ partialDeriv 1 nField k)) := by
  rw [bzBerryCurvature_def]
  have hdP : (fun i ↦ matrixPartialDeriv i (fun x ↦ blochProjector (nField x)) k) =
      fun i ↦ (2⁻¹ : ℂ) • TauCeti.pauli (partialDeriv i nField k) :=
    funext fun i ↦ matrixPartialDeriv_blochProjector i nField k (hdiff i)
  rw [hdP]
  exact berryCurvatureDensity_blochProjector (nField k) (fun i ↦ partialDeriv i nField k)

/-- Bloch-vector Dirichlet energy functional for $h = I_2$:
$E_{\mathrm{D}}(P(\vec{n})) = \frac{1}{8} \int_{\mathrm{BZ}^2}
(|\partial_0 \vec{n}|^2 + |\partial_1 \vec{n}|^2)\,d^2\mathbf{k}$. -/
theorem bzDirichletEnergy_blochProjector (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hdiff : ∀ k ∈ bzSet, ∀ r : Fin 2, ∀ a : Fin 3,
      DifferentiableAt ℝ (fun s ↦ nField (Function.update k r s) a) (k r)) :
    bzDirichletEnergy 1 (fun x ↦ blochProjector (nField x)) =
      (8 : ℝ)⁻¹ * bzIntegral (fun k ↦
        partialDeriv 0 nField k ⬝ᵥ partialDeriv 0 nField k +
          partialDeriv 1 nField k ⬝ᵥ partialDeriv 1 nField k) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [bzDirichletEnergy_def, bzIntegral_def, bzIntegral_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun k₀ hk₀ ↦ ?_
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun k₁ hk₁ ↦ ?_
  have hmem : (![k₀, k₁] : Fin 2 → ℝ) ∈ bzSet := by
    rw [mem_bzSet_iff]; rw [Set.uIcc_of_le hpi] at hk₀ hk₁; exact ⟨hk₀, hk₁⟩
  have hdP : (fun i ↦ matrixPartialDeriv i (fun x ↦ blochProjector (nField x)) ![k₀, k₁]) =
      fun i ↦ (2⁻¹ : ℂ) • TauCeti.pauli (partialDeriv i nField ![k₀, k₁]) :=
    funext fun i ↦ matrixPartialDeriv_blochProjector i nField ![k₀, k₁] (hdiff _ hmem i)
  rw [dirichletEnergyDensity_def, anisotropicMetricTrace_def, hdP, Fin.sum_univ_two,
    Fin.sum_univ_two, Fin.sum_univ_two, quantumMetricEntry_blochProjector,
    quantumMetricEntry_blochProjector, quantumMetricEntry_blochProjector,
    quantumMetricEntry_blochProjector]
  simp
  ring

/-- Bloch-vector Chern number functional on $\mathrm{BZ}^2$:
$\mathcal{C}(P(\vec{n})) = -\frac{1}{4\pi} \int_{\mathrm{BZ}^2}
\vec{n}(\mathbf{k}) \cdot (\partial_0 \vec{n}(\mathbf{k}) \times
\partial_1 \vec{n}(\mathbf{k}))\,d^2\mathbf{k}$. -/
theorem bzChernNumber_blochProjector (nField : (Fin 2 → ℝ) → (Fin 3 → ℝ))
    (hdiff : ∀ k ∈ bzSet, ∀ r : Fin 2, ∀ a : Fin 3,
      DifferentiableAt ℝ (fun s ↦ nField (Function.update k r s) a) (k r)) :
    bzChernNumber (fun x ↦ blochProjector (nField x)) =
      -(4 * Real.pi)⁻¹ * bzIntegral (fun k ↦
        nField k ⬝ᵥ (partialDeriv 0 nField k ⨯₃ partialDeriv 1 nField k)) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  rw [bzChernNumber_def, bzIntegral_def, bzIntegral_def]
  have hint :
      (∫ k₀ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
          bzBerryCurvature (fun x ↦ blochProjector (nField x)) ![k₀, k₁]) =
        -(∫ k₀ in (0 : ℝ)..(2 * Real.pi), ∫ k₁ in (0 : ℝ)..(2 * Real.pi),
          nField ![k₀, k₁] ⬝ᵥ
            (partialDeriv 0 nField ![k₀, k₁] ⨯₃ partialDeriv 1 nField ![k₀, k₁])) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun k₀ hk₀ ↦ ?_
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun k₁ hk₁ ↦ ?_
    have hmem : (![k₀, k₁] : Fin 2 → ℝ) ∈ bzSet := by
      rw [mem_bzSet_iff]; rw [Set.uIcc_of_le hpi] at hk₀ hk₁; exact ⟨hk₀, hk₁⟩
    exact bzBerryCurvature_blochProjector nField ![k₀, k₁] (hdiff _ hmem)
  rw [hint]
  ring

/-! ### 4. Extended Hubbard Interaction, Quadratic Expansion, and Dirichlet Coupling -/

/-- Even momentum-inversion symmetry $v(-\mathbf{q}) = v(\mathbf{q})$. -/
@[simp]
theorem extendedHubbardPotential_neg (U V : ℝ) (q : Fin 2 → ℝ) :
    extendedHubbardPotential U V (-q) = extendedHubbardPotential U V q := by
  rw [extendedHubbardPotential_def, extendedHubbardPotential_def]
  simp [Real.cos_neg]

/-- Zero-momentum value $v(0) = U + 4V$. -/
@[simp]
theorem extendedHubbardPotential_zero (U V : ℝ) :
    extendedHubbardPotential U V 0 = U + 4 * V := by
  rw [extendedHubbardPotential_def]
  simp
  ring

/-- The extended Hubbard potential and its isotropic radial profile agree at $\mathbf{q} = 0$. -/
theorem extendedHubbardPotential_zero_eq_isotropicProfile (U V : ℝ) :
    extendedHubbardPotential U V 0 = extendedHubbardIsotropicProfile U V 0 := by
  rw [extendedHubbardPotential_zero, extendedHubbardIsotropicProfile_def]
  ring

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ t, 0 ≤ t → HasDerivAt f (f' t) t) (hpos : ∀ t, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (le_of_lt (by simpa using ht))).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt (by simpa using ht)
        rw [(hd t ht0).deriv]
        exact hpos t ht0)
  simpa [h0] using hmono (Set.mem_Ici.mpr le_rfl) hx hx

private theorem abs_cos_sub_one_sub_sq_div_two_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.cos y - (1 - y ^ 2 / 2)| ≤ y ^ 4 / 24 := by
    intro y hy
    have h1 : ∀ t, 0 ≤ t → 0 ≤ t - Real.sin t := fun t ht ↦
      nonneg_of_hasDerivAt_nonneg (by simp)
        (fun s _ ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
        (fun s _ ↦ sub_nonneg.mpr (Real.cos_le_one s)) ht
    have h2 : ∀ t, 0 ≤ t → 0 ≤ Real.cos t - (1 - t ^ 2 / 2) := fun t ht ↦
      nonneg_of_hasDerivAt_nonneg (by simp)
        (fun s _ ↦ ((Real.hasDerivAt_cos s).sub
          ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))).congr_deriv
            (by push_cast; ring))
        h1 ht
    have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.sin t - (t - t ^ 3 / 6) := fun t ht ↦
      nonneg_of_hasDerivAt_nonneg (by simp)
        (fun s _ ↦ ((Real.hasDerivAt_sin s).sub
          ((hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 6))).congr_deriv
            (by push_cast; ring))
        h2 ht
    have h4 : 0 ≤ (1 - y ^ 2 / 2 + y ^ 4 / 24) - Real.cos y :=
      nonneg_of_hasDerivAt_nonneg (by simp)
        (fun s _ ↦ ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
          ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)).congr_deriv
            (by push_cast; ring))
        h3 hy
    rw [abs_of_nonneg (h2 y hy)]
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    have h4 : (-x) ^ 4 = x ^ 4 := by ring
    simpa [Real.cos_neg, h4] using h

/-- Quartic Taylor error bound between the exact extended Hubbard potential and its isotropic
quadratic radial profile:
$|v(\mathbf{q}) - v_{\mathrm{iso}}(|\mathbf{q}|)| \le \frac{|V|}{12}(q_x^4 + q_y^4)$. -/
theorem abs_extendedHubbardPotential_sub_isotropicProfile_le (U V : ℝ) (q : Fin 2 → ℝ) :
    |extendedHubbardPotential U V q -
        extendedHubbardIsotropicProfile U V (Real.sqrt (q 0 ^ 2 + q 1 ^ 2))| ≤
      |V| / 12 * (q 0 ^ 4 + q 1 ^ 4) := by
  have hsq : Real.sqrt (q 0 ^ 2 + q 1 ^ 2) ^ 2 = q 0 ^ 2 + q 1 ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hdiff : extendedHubbardPotential U V q -
        extendedHubbardIsotropicProfile U V (Real.sqrt (q 0 ^ 2 + q 1 ^ 2)) =
      2 * V * ((Real.cos (q 0) - (1 - q 0 ^ 2 / 2)) +
        (Real.cos (q 1) - (1 - q 1 ^ 2 / 2))) := by
    rw [extendedHubbardPotential_def, extendedHubbardIsotropicProfile_def, hsq]
    ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h0 := abs_cos_sub_one_sub_sq_div_two_le (q 0)
  have h1 := abs_cos_sub_one_sub_sq_div_two_le (q 1)
  have htri := abs_add_le (Real.cos (q 0) - (1 - q 0 ^ 2 / 2))
    (Real.cos (q 1) - (1 - q 1 ^ 2 / 2))
  have hV : 0 ≤ |V| := abs_nonneg V
  nlinarith

/-- Closed-form Dirichlet coupling integral
$\lambda_{\mathrm{D}} = \frac{1}{4\pi}\left(\frac{U + 4V}{4} Q^4 - \frac{V}{6} Q^6\right)$. -/
theorem dirichletCoupling_extendedHubbardIsotropicProfile (U V Q : ℝ) :
    dirichletCoupling (extendedHubbardIsotropicProfile U V) Q =
      (4 * Real.pi)⁻¹ * ((U + 4 * V) / 4 * Q ^ 4 - V / 6 * Q ^ 6) := by
  rw [dirichletCoupling_def]
  congr 1
  have hderiv : ∀ q ∈ Set.uIcc (0 : ℝ) Q,
      HasDerivAt (fun x ↦ (U + 4 * V) / 4 * x ^ 4 - V / 6 * x ^ 6)
        (extendedHubbardIsotropicProfile U V q * q ^ 3) q := fun q _ ↦ by
    refine (((hasDerivAt_pow 4 q).const_mul ((U + 4 * V) / 4)).sub
      ((hasDerivAt_pow 6 q).const_mul (V / 6))).congr_deriv ?_
    rw [extendedHubbardIsotropicProfile_def]
    push_cast
    ring
  have hint : IntervalIntegrable (fun q ↦ extendedHubbardIsotropicProfile U V q * q ^ 3)
      volume 0 Q := by
    refine Continuous.intervalIntegrable ?_ 0 Q
    have hfun : (fun q ↦ extendedHubbardIsotropicProfile U V q * q ^ 3) =
        fun q ↦ (U + 4 * V - V * q ^ 2) * q ^ 3 :=
      funext fun q ↦ by rw [extendedHubbardIsotropicProfile_def]
    rw [hfun]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  ring

/-- Exact value of $\lambda_{\mathrm{D}}$ at the Fig. 2 benchmark parameters
$(U, V, Q) = (8, 3/4, \pi/2)$:
$\lambda_{\mathrm{D}} = \frac{\pi^3}{256}\left(11 - \frac{\pi^2}{8}\right)$. -/
theorem dirichletCoupling_extendedHubbardIsotropicProfile_fig2 :
    dirichletCoupling (extendedHubbardIsotropicProfile 8 (3 / 4)) (Real.pi / 2) =
      Real.pi ^ 3 / 256 * (11 - Real.pi ^ 2 / 8) := by
  rw [dirichletCoupling_extendedHubbardIsotropicProfile]
  field_simp [Real.pi_ne_zero]
  ring

/-- Sharp numerical enclosure for the Fig. 2 benchmark Dirichlet coupling constant
($1.1825 < \lambda_{\mathrm{D}} < 1.1835$, confirming $\lambda_{\mathrm{D}} \simeq 1.183$). -/
theorem dirichletCoupling_extendedHubbardIsotropicProfile_fig2_bounds :
    1.1825 < dirichletCoupling (extendedHubbardIsotropicProfile 8 (3 / 4)) (Real.pi / 2) ∧
      dirichletCoupling (extendedHubbardIsotropicProfile 8 (3 / 4)) (Real.pi / 2) < 1.1835 := by
  rw [dirichletCoupling_extendedHubbardIsotropicProfile_fig2]
  have hlo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hhi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq_lo : (3.1415 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hsq_hi : Real.pi ^ 2 < (3.1416 : ℝ) ^ 2 := by nlinarith
  have hcube_lo : (3.1415 : ℝ) ^ 3 < Real.pi ^ 3 := by nlinarith
  have hcube_hi : Real.pi ^ 3 < (3.1416 : ℝ) ^ 3 := by nlinarith
  constructor <;> nlinarith

/-- At the Fig. 2 benchmark parameters $(U, V, Q) = (8, 3/4, \pi/2)$, the Dirichlet coupling
constant is strictly positive. -/
theorem dirichletCoupling_extendedHubbardIsotropicProfile_fig2_pos :
    0 < dirichletCoupling (extendedHubbardIsotropicProfile 8 (3 / 4)) (Real.pi / 2) := by
  linarith [dirichletCoupling_extendedHubbardIsotropicProfile_fig2_bounds.1]

end Papers.arxiv_2511_11394
