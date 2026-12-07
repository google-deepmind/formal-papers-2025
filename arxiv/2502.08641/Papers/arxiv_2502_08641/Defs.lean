module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanwen Zhang, "Constructing optimal Wannier
   functions via potential theory: isolated single band for matrix models", arXiv:2502.08641
   (v3), https://arxiv.org/abs/2502.08641v3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.TorusHelmholtzDecomp
public import PaperLib.Analysis.Matrix.KatoEigenprojector
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Core Definitions for Matrix-Model Bloch Bands and Optimal Wannier Functions

This file establishes the mathematical objects and notation from Sections 2, 3, and 5 of
Hanwen Zhang, *"Constructing optimal Wannier functions via potential theory: isolated single
band for matrix models"* (`arXiv:2502.08641v3`):

* `BlochBandModel`: an analytic, $\Lambda^*$-periodic family of Hermitian $n \times n$ matrices
  $H(\mathbf{k})$ together with a continuous, $\Lambda^*$-periodic, non-degenerate energy band
  $E(\mathbf{k})$.
* `matConj`, `HasTRS`: entrywise complex conjugation and time-reversal symmetry
  $\overline{H(\mathbf{k})} = H(-\mathbf{k})$.
* `BlochBandModel.projector`, `BlochBandModel.E_analyticOnNhd`,
  `BlochBandModel.projector_analyticOnNhd`: the spectral eigenprojector $P(\mathbf{k})$ and
  real-analyticity of $E$ and $P$ via Kato's theorem.
* `uCoeff`, `wannierCenter`, `wannierSecondMoment`, `wannierVariance`, `wannierCenterIntegral`,
  `wannierSecondMomentIntegral`, `blochLikeFunction`, `wannierFunction`: Fourier coefficients,
  Wannier moments and variance, and Wannier orbitals.
* `IsBlochFrame`, `IsPeriodicAnalyticBlochFrame`, `berryConnectionX`, `berryConnectionY`,
  `berryConnection`, `berryConnection1`, `berryConnection2`, `berryCurvatureXY`,
  `berryCurvature12`, `firstChernNumberReal`, `firstChernNumber12`, `firstChernNumber`,
  `gaugeTransform`, `berryConnGaugeTransform`, `HasBerryTransport`, `HasBerryTransportKappa`:
  Bloch frames, Berry connections, Berry curvature, first Chern number, gauge transformations,
  and Berry parallel-transport equations.
-/

public section

noncomputable section

open Complex Filter Fourier Matrix MeasureTheory Set Topology
open scoped Matrix Matrix.Norms.Elementwise Real RealInnerProductSpace

namespace Papers.arxiv_2502_08641

/-! ### 1. Isolated Non-Degenerate Bloch Band Models and Time-Reversal Symmetry -/

/-- A two-dimensional isolated single-band tight-binding matrix model on a Bravais lattice `L`:
`H(k)` is real-analytic, $\Lambda^*$-periodic, and Hermitian, and `E(k)` is a continuous,
$\Lambda^*$-periodic, everywhere simple (non-degenerate) eigenvalue family of `H(k)`. -/
structure BlochBandModel (L : Lattice2D) (n : Type*) [Fintype n] where
  /-- Tight-binding Bloch Hamiltonian matrix family `H(k)`. -/
  H : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ
  /-- Selected isolated band energy `E(k)`. -/
  E : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Entrywise real-analyticity of `H` on `ℝ²`. -/
  H_analytic : AnalyticOnNhd ℝ H Set.univ
  /-- Reciprocal-lattice periodicity `H(k + G) = H(k)` for `G ∈ Λ*`. -/
  H_periodic : L.IsReciprocalPeriodic H
  /-- Hermiticity `H(k)ᴴ = H(k)` for every `k`. -/
  H_hermitian : ∀ k, (H k).IsHermitian
  /-- Continuity of the eigenvalue branch `E`. -/
  E_continuous : Continuous E
  /-- Reciprocal-lattice periodicity `E(k + G) = E(k)` for `G ∈ Λ*`. -/
  E_periodic : L.IsReciprocalPeriodic E
  /-- Non-degeneracy: `E(k)` is a simple eigenvalue of `H(k)` for every `k`. -/
  E_simple : ∀ k, (H k).IsGeomSimpleEigenvalue (E k : ℂ)

/-- Entrywise complex conjugation of a complex matrix, corresponding to $\bar{M}$ in (`eq:trs`). -/
def matConj {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ :=
  A.map star

theorem matConj_def {n : Type*} (A : Matrix n n ℂ) :
    matConj A = A.map star := by
  rw [matConj]

@[simp]
theorem matConj_apply {n : Type*} (A : Matrix n n ℂ) (i j : n) :
    matConj A i j = star (A i j) := by
  rw [matConj]; rfl

@[simp]
theorem matConj_matConj {n : Type*} (A : Matrix n n ℂ) :
    matConj (matConj A) = A := by
  ext i j; simp

@[simp]
theorem matConj_one {n : Type*} [DecidableEq n] :
    matConj (1 : Matrix n n ℂ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]

theorem matConj_mul {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    matConj (A * B) = matConj A * matConj B := by
  ext i j; simp [Matrix.mul_apply]

theorem matConj_smul {n : Type*} (c : ℂ) (A : Matrix n n ℂ) :
    matConj (c • A) = star c • matConj A := by
  ext i j; simp

theorem matConj_mulVec_star {n : Type*} [Fintype n] (A : Matrix n n ℂ) (v : n → ℂ) :
    matConj A *ᵥ star v = star (A *ᵥ v) := by
  ext i; simp [Matrix.mulVec, dotProduct]

theorem isHermitian_matConj {n : Type*} {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (matConj A).IsHermitian := by
  ext i j
  have hij := congr_fun (congr_fun hA.eq i) j
  simpa [Matrix.conjTranspose_apply] using congrArg star hij

/-- Time-reversal symmetry for a Hamiltonian matrix family `H`:
$\overline{H(\mathbf{k})} = H(-\mathbf{k})$ (`eq:trs`). -/
def HasTRS {n : Type*} (H : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ) : Prop :=
  ∀ k, matConj (H k) = H (-k)

theorem hasTRS_def {n : Type*} (H : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ) :
    HasTRS H = ∀ k, matConj (H k) = H (-k) := by
  rw [HasTRS]

@[simp]
theorem hasTRS_iff {n : Type*} (H : EuclideanSpace ℝ (Fin 2) → Matrix n n ℂ) :
    HasTRS H ↔ ∀ k, matConj (H k) = H (-k) := by
  rw [HasTRS]

/-! ### 2. Spectral Eigenprojector and Kato Analyticity -/

namespace BlochBandModel

variable {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)

/-- Orthogonal rank-1 eigenprojector `P(k)` onto the `E(k)` eigenspace of `H(k)` (`eq:projdef`).
-/
def projector (k : EuclideanSpace ℝ (Fin 2)) : Matrix n n ℂ :=
  (M.H k).eigenprojector (M.E k : ℂ)

theorem projector_def (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k = (M.H k).eigenprojector (M.E k : ℂ) := by
  rw [projector]

theorem projector_isHermitian (k : EuclideanSpace ℝ (Fin 2)) :
    (M.projector k).IsHermitian := by
  rw [projector]; exact eigenprojector_isHermitian (M.H_hermitian k) (M.E_simple k)

theorem projector_mul_self (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * M.projector k = M.projector k := by
  rw [projector]; exact eigenprojector_mul_self (M.H_hermitian k) (M.E_simple k)

theorem mul_projector (k : EuclideanSpace ℝ (Fin 2)) :
    M.H k * M.projector k = (M.E k : ℂ) • M.projector k := by
  rw [projector]; exact mul_eigenprojector (M.H_hermitian k) (M.E_simple k)

theorem projector_mul (k : EuclideanSpace ℝ (Fin 2)) :
    M.projector k * M.H k = (M.E k : ℂ) • M.projector k := by
  rw [projector]; exact eigenprojector_mul (M.H_hermitian k) (M.E_simple k)

theorem projector_trace (k : EuclideanSpace ℝ (Fin 2)) :
    (M.projector k).trace = 1 := by
  rw [projector]; exact eigenprojector_trace (M.H_hermitian k) (M.E_simple k)

theorem mulVec_eq_smul_iff_projector_mulVec_eq (k : EuclideanSpace ℝ (Fin 2)) (v : n → ℂ) :
    M.H k *ᵥ v = (M.E k : ℂ) • v ↔ M.projector k *ᵥ v = v := by
  rw [projector]
  exact mulVec_eq_smul_iff_eigenprojector_mulVec_eq (M.H_hermitian k) (M.E_simple k) v

theorem projector_eq_vecMulVec (k : EuclideanSpace ℝ (Fin 2)) {u : n → ℂ}
    (hu_norm : star u ⬝ᵥ u = 1) (hu_eig : M.H k *ᵥ u = (M.E k : ℂ) • u) :
    M.projector k = Matrix.of (fun i j ↦ u i * star (u j)) := by
  let Q : Matrix n n ℂ := Matrix.of fun i j ↦ u i * star (u j)
  have hQ_herm : Q.IsHermitian := by
    ext i j; simp [Q, Matrix.conjTranspose_apply, mul_comm]
  have hQ_idem : Q * Q = Q := by
    ext i j
    simp only [Q, Matrix.mul_apply, Matrix.of_apply]
    calc
      ∑ l : n, (u i * star (u l)) * (u l * star (u j))
          = u i * (∑ l : n, star (u l) * u l) * star (u j) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
      _ = u i * 1 * star (u j) := by
            have h1 : (∑ l : n, star (u l) * u l) = 1 := by simpa [dotProduct] using hu_norm
            rw [h1]
      _ = u i * star (u j) := by ring
  have hQ_mul : M.H k * Q = (M.E k : ℂ) • Q := by
    ext i j
    have heig := congr_fun hu_eig i
    simp only [Matrix.mul_apply, Q, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Pi.smul_apply] at heig ⊢
    calc
      ∑ l : n, M.H k i l * (u l * star (u j))
          = (∑ l : n, M.H k i l * u l) * star (u j) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
      _ = ((M.E k : ℂ) * u i) * star (u j) := by rw [heig]
      _ = (M.E k : ℂ) * (u i * star (u j)) := by ring
  have hQ_tr : Q.trace = 1 := by
    simpa [Q, Matrix.trace, Matrix.diag, dotProduct, mul_comm] using hu_norm
  rw [projector]
  exact (eq_eigenprojector_of_isSimpleEigenvalue (M.H_hermitian k) (M.E_simple k)
    hQ_herm hQ_idem hQ_mul hQ_tr).symm

theorem projector_periodic : L.IsReciprocalPeriodic M.projector := by
  intro k m
  have hHk : M.H (k + L.recVec m) = M.H k := M.H_periodic k m
  have hEk : M.E (k + L.recVec m) = M.E k := M.E_periodic k m
  simp only [projector, hHk, hEk]

private noncomputable def coordToSpace : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearEquiv

private theorem analyticOnNhd_pair :
    AnalyticOnNhd ℝ M.E Set.univ ∧ AnalyticOnNhd ℝ M.projector Set.univ := by
  let H₀ : (Fin 2 → ℝ) → Matrix n n ℂ := fun x ↦ M.H (coordToSpace x)
  let E₀ : (Fin 2 → ℝ) → ℝ := fun x ↦ M.E (coordToSpace x)
  have hH₀_ana : AnalyticOnNhd ℝ H₀ Set.univ := fun x _ ↦
    (M.H_analytic (coordToSpace x) trivial).comp (coordToSpace.analyticAt x)
  have hH₀_herm : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)), (H₀ x).IsHermitian :=
    fun x _ ↦ M.H_hermitian (coordToSpace x)
  have hE₀_cont : ContinuousOn E₀ Set.univ :=
    (M.E_continuous.comp coordToSpace.continuous).continuousOn
  have hE₀_simple : ∀ x ∈ (Set.univ : Set (Fin 2 → ℝ)),
      (H₀ x).IsGeomSimpleEigenvalue (E₀ x : ℂ) :=
    fun x _ ↦ M.E_simple (coordToSpace x)
  have hpair := analyticOnNhd_hermitianSimpleEigenpair_of_continuousOn isOpen_univ
    hH₀_ana hH₀_herm hE₀_cont hE₀_simple
  refine ⟨fun k _ ↦ ?_, fun k _ ↦ ?_⟩
  · have hE_at := (hpair.1 (coordToSpace.symm k) trivial).comp
      (coordToSpace.symm.analyticAt k)
    exact hE_at.congr (Eventually.of_forall fun y ↦ by simp [E₀])
  · have hP_at := (hpair.2 (coordToSpace.symm k) trivial).comp
      (coordToSpace.symm.analyticAt k)
    exact hP_at.congr (Eventually.of_forall fun y ↦ by simp [H₀, E₀, projector])

/-- The isolated band energy `M.E` is real-analytic on `ℝ²` (`thm:eigana`). -/
theorem E_analyticOnNhd : AnalyticOnNhd ℝ M.E Set.univ :=
  M.analyticOnNhd_pair.1

/-- The spectral eigenprojector `M.projector` is real-analytic on `ℝ²` (`thm:eigana`). -/
theorem projector_analyticOnNhd : AnalyticOnNhd ℝ M.projector Set.univ :=
  M.analyticOnNhd_pair.2

end BlochBandModel

/-! ### 3. Fourier Coefficients, Wannier Moments, Variance, and Bloch/Wannier Orbitals -/

/-- Fourier coefficient $u_{i, \mathbf{R}}$ of component `i` of a Bloch vector family `u` at
direct-lattice vector `R = L.vec m` (`eq:ufourc`). -/
def uCoeff {n : Type*} (L : Lattice2D) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (i : n) (m : Fin 2 → ℤ) : ℂ :=
  L.fourierCoeff (fun k ↦ u k i) m

theorem uCoeff_def {n : Type*} (L : Lattice2D) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (i : n) (m : Fin 2 → ℤ) :
    uCoeff L u i m = L.fourierCoeff (fun k ↦ u k i) m := by
  rw [uCoeff]

/-- First moment / Wannier center $\langle \mathbf{R} \rangle = \sum_i \sum_{\mathbf{R} \in \Lambda}
|u_{i,\mathbf{R}}|^2 (-\mathbf{R})$ (`eq:R2`). -/
def wannierCenter {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : EuclideanSpace ℝ (Fin 2) :=
  ∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 • (-L.vec m)

theorem wannierCenter_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    wannierCenter L u = ∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 • (-L.vec m) := by
  rw [wannierCenter]

/-- Second moment $\langle \|\mathbf{R}\|^2 \rangle = \sum_i \sum_{\mathbf{R} \in \Lambda}
|u_{i,\mathbf{R}}|^2 \|\mathbf{R}\|^2$ (`eq:R2`). -/
def wannierSecondMoment {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : ℝ :=
  ∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2

theorem wannierSecondMoment_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    wannierSecondMoment L u =
      ∑ i : n, ∑' m : Fin 2 → ℤ, ‖uCoeff L u i m‖ ^ 2 * ‖L.vec m‖ ^ 2 := by
  rw [wannierSecondMoment]

/-- Wannier localization variance $\langle \|\mathbf{R}\|^2 \rangle -
\|\langle \mathbf{R} \rangle\|^2$ (`eq:var`). -/
def wannierVariance {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : ℝ :=
  wannierSecondMoment L u - ‖wannierCenter L u‖ ^ 2

theorem wannierVariance_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    wannierVariance L u = wannierSecondMoment L u - ‖wannierCenter L u‖ ^ 2 := by
  rw [wannierVariance]

/-- Integral representation of the Wannier center $\frac{\mathrm{i} V_{\mathrm{puc}}}{(2\pi)^2}
\int_{D^*} \mathbf{u}^*(\mathbf{k}) \nabla_{\mathbf{k}} \mathbf{u}(\mathbf{k}) \, d\mathbf{k}$
(`eq:Ru`). -/
def wannierCenterIntegral {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : EuclideanSpace ℝ (Fin 2) :=
  (L.cellArea / (2 * Real.pi) ^ 2) •
    WithLp.toLp 2
      ![(Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivX u k).re,
        (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivY u k).re]

theorem wannierCenterIntegral_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    wannierCenterIntegral L u =
      (L.cellArea / (2 * Real.pi) ^ 2) •
        WithLp.toLp 2
          ![(Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivX u k).re,
            (Complex.I * ∫ k in L.recCell, star (u k) ⬝ᵥ kDerivY u k).re] := by
  rw [wannierCenterIntegral]

/-- Integral representation of the second moment $\frac{V_{\mathrm{puc}}}{(2\pi)^2}
\int_{D^*} \|\nabla_{\mathbf{k}} \mathbf{u}(\mathbf{k})\|^2 \, d\mathbf{k}$ (`eq:R2u`). -/
def wannierSecondMomentIntegral {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : ℝ :=
  (L.cellArea / (2 * Real.pi) ^ 2) *
    ∫ k in L.recCell,
      ((star (kDerivX u k) ⬝ᵥ kDerivX u k).re + (star (kDerivY u k) ⬝ᵥ kDerivY u k).re)

theorem wannierSecondMomentIntegral_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    wannierSecondMomentIntegral L u =
      (L.cellArea / (2 * Real.pi) ^ 2) *
        ∫ k in L.recCell,
          ((star (kDerivX u k) ⬝ᵥ kDerivX u k).re +
            (star (kDerivY u k) ⬝ᵥ kDerivY u k).re) := by
  rw [wannierSecondMomentIntegral]

/-- Tight-binding Bloch-like sum $\chi_{\mathbf{k}, i}(\mathbf{r}) = \sum_{\mathbf{R} \in \Lambda}
e^{-\mathrm{i}\mathbf{k}\cdot\mathbf{R}} \phi_i(\mathbf{r} + \mathbf{R})$ (`eq:blochlike`). -/
def blochLikeFunction (L : Lattice2D) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑' m : Fin 2 → ℤ,
    Complex.exp (-Complex.I * ⟪k, L.vec m⟫) * (φ (r + L.vec m) : ℂ)

theorem blochLikeFunction_def (L : Lattice2D) (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k r : EuclideanSpace ℝ (Fin 2)) :
    blochLikeFunction L φ k r =
      ∑' m : Fin 2 → ℤ,
        Complex.exp (-Complex.I * ⟪k, L.vec m⟫) * (φ (r + L.vec m) : ℂ) := by
  rw [blochLikeFunction]

/-- Tight-binding Wannier function $W_{\mathbf{R}}(\mathbf{r}) = \sum_{i} \sum_{\mathbf{R}' \in
\Lambda} u_{i,\mathbf{R}'} \phi_i(\mathbf{r} - \mathbf{R} + \mathbf{R}')$ (`eq:copy`,
`eq:wann2`). -/
def wannierFunction {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : Fin 2 → ℤ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∑ i : n, ∑' m : Fin 2 → ℤ,
    uCoeff L u i m * (φ i (r - L.vec R + L.vec m) : ℂ)

theorem wannierFunction_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : Fin 2 → ℤ) (r : EuclideanSpace ℝ (Fin 2)) :
    wannierFunction L u φ R r =
      ∑ i : n, ∑' m : Fin 2 → ℤ,
        uCoeff L u i m * (φ i (r - L.vec R + L.vec m) : ℂ) := by
  rw [wannierFunction]

theorem wannierFunction_shift {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (φ : n → EuclideanSpace ℝ (Fin 2) → ℝ)
    (R : Fin 2 → ℤ) (r : EuclideanSpace ℝ (Fin 2)) :
    wannierFunction L u φ R r = wannierFunction L u φ 0 (r - L.vec R) := by
  simp [wannierFunction_def, L.vec_zero]

/-! ### 4. Bloch Frames, Berry Connection, Berry Curvature, Chern Number, and Gauges -/

/-- `IsBlochFrame M u S` asserts that `u(k)` is a normalized eigenvector of `M.H k` with
eigenvalue `M.E k` for every `k ∈ S` (`eq:heig3`). -/
def IsBlochFrame {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (S : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ k ∈ S, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = 1

theorem isBlochFrame_def {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsBlochFrame M u S =
      ∀ k ∈ S, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = 1 := by
  rw [IsBlochFrame]

@[simp]
theorem isBlochFrame_iff {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsBlochFrame M u S ↔
      ∀ k ∈ S, M.H k *ᵥ u k = (M.E k : ℂ) • u k ∧ star (u k) ⬝ᵥ u k = 1 := by
  rw [IsBlochFrame]

/-- `IsPeriodicAnalyticBlochFrame M u` asserts that `u` is a global real-analytic,
$\Lambda^*$-periodic normalized eigenvector assignment of `M` on `ℝ²`. -/
def IsPeriodicAnalyticBlochFrame {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) : Prop :=
  AnalyticOnNhd ℝ u Set.univ ∧ L.IsReciprocalPeriodic u ∧ IsBlochFrame M u Set.univ

theorem isPeriodicAnalyticBlochFrame_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    IsPeriodicAnalyticBlochFrame M u =
      (AnalyticOnNhd ℝ u Set.univ ∧ L.IsReciprocalPeriodic u ∧ IsBlochFrame M u Set.univ) := by
  rw [IsPeriodicAnalyticBlochFrame]

@[simp]
theorem isPeriodicAnalyticBlochFrame_iff {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) :
    IsPeriodicAnalyticBlochFrame M u ↔
      AnalyticOnNhd ℝ u Set.univ ∧ L.IsReciprocalPeriodic u ∧ IsBlochFrame M u Set.univ := by
  rw [IsPeriodicAnalyticBlochFrame]

/-- $x$-component of the Berry connection $A_x = \mathrm{Re}(\mathrm{i} \mathbf{u}^*
\partial_{k_x} \mathbf{u})$ (`eq:phybcon`). -/
def berryConnectionX {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.I * (star (u k) ⬝ᵥ kDerivX u k)).re

theorem berryConnectionX_def {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnectionX u k = (Complex.I * (star (u k) ⬝ᵥ kDerivX u k)).re := by
  rw [berryConnectionX]

/-- $y$-component of the Berry connection $A_y = \mathrm{Re}(\mathrm{i} \mathbf{u}^*
\partial_{k_y} \mathbf{u})$ (`eq:phybcon`). -/
def berryConnectionY {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.I * (star (u k) ⬝ᵥ kDerivY u k)).re

theorem berryConnectionY_def {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnectionY u k = (Complex.I * (star (u k) ⬝ᵥ kDerivY u k)).re := by
  rw [berryConnectionY]

/-- Cartesian Berry connection vector field $\mathbf{A}(\mathbf{k}) = (A_x(\mathbf{k}),
A_y(\mathbf{k}))$ (`eq:avec`, `eq:phybcon`). -/
def berryConnection {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![berryConnectionX u k, berryConnectionY u k]

theorem berryConnection_def {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection u k = WithLp.toLp 2 ![berryConnectionX u k, berryConnectionY u k] := by
  rw [berryConnection]

@[simp]
theorem berryConnection_apply_zero {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection u k 0 = berryConnectionX u k := by
  rw [berryConnection]; rfl

@[simp]
theorem berryConnection_apply_one {n : Type*} [Fintype n]
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection u k 1 = berryConnectionY u k := by
  rw [berryConnection]; rfl

/-- First reciprocal-coordinate Berry connection $A_1 = \mathrm{Re}(\mathrm{i}\mathbf{u}^*
\partial_{\kappa_1} \mathbf{u})$ (`eq:odekk`). -/
def berryConnection1 {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.I * (star (u k) ⬝ᵥ kappaDeriv1 L u k)).re

theorem berryConnection1_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection1 L u k = (Complex.I * (star (u k) ⬝ᵥ kappaDeriv1 L u k)).re := by
  rw [berryConnection1]

/-- Second reciprocal-coordinate Berry connection $A_2 = \mathrm{Re}(\mathrm{i}\mathbf{u}^*
\partial_{\kappa_2} \mathbf{u})$ (`eq:odekk`). -/
def berryConnection2 {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.I * (star (u k) ⬝ᵥ kappaDeriv2 L u k)).re

theorem berryConnection2_def {n : Type*} [Fintype n] (L : Lattice2D)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnection2 L u k = (Complex.I * (star (u k) ⬝ᵥ kappaDeriv2 L u k)).re := by
  rw [berryConnection2]

/-- Berry curvature $\Omega_{xy} = \mathrm{Re}(\mathrm{i}\mathrm{Tr}(P [\partial_{k_x} P,
\partial_{k_y} P]))$ (`eq:bcurv`). -/
def berryCurvatureXY {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.I *
    (M.projector k *
      (kDerivX M.projector k * kDerivY M.projector k -
        kDerivY M.projector k * kDerivX M.projector k)).trace).re

theorem berryCurvatureXY_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (k : EuclideanSpace ℝ (Fin 2)) :
    berryCurvatureXY M k =
      (Complex.I *
        (M.projector k *
          (kDerivX M.projector k * kDerivY M.projector k -
            kDerivY M.projector k * kDerivX M.projector k)).trace).re := by
  rw [berryCurvatureXY]

/-- Berry curvature in $(\kappa_1, \kappa_2)$ coordinates:
$\Omega_{12} = \mathrm{Re}(\mathrm{i}\mathrm{Tr}(P [\partial_{\kappa_1} P,
\partial_{\kappa_2} P]))$. -/
def berryCurvature12 {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Complex.I *
    (M.projector k *
      (kappaDeriv1 L M.projector k * kappaDeriv2 L M.projector k -
        kappaDeriv2 L M.projector k * kappaDeriv1 L M.projector k)).trace).re

theorem berryCurvature12_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (k : EuclideanSpace ℝ (Fin 2)) :
    berryCurvature12 M k =
      (Complex.I *
        (M.projector k *
          (kappaDeriv1 L M.projector k * kappaDeriv2 L M.projector k -
            kappaDeriv2 L M.projector k * kappaDeriv1 L M.projector k)).trace).re := by
  rw [berryCurvature12]

/-- Real-valued first Chern integral $C_1 = \frac{1}{2\pi} \int_{D^*} \Omega_{xy}(\mathbf{k}) \,
d\mathbf{k}$ (`eq:chern`). -/
def firstChernNumberReal {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ k in L.recCell, berryCurvatureXY M k

theorem firstChernNumberReal_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) :
    firstChernNumberReal M = (1 / (2 * Real.pi)) * ∫ k in L.recCell, berryCurvatureXY M k := by
  rw [firstChernNumberReal]

/-- First Chern integral in $(\kappa_1, \kappa_2)$ coordinates (`eq:chernt`). -/
def firstChernNumber12 {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
      berryCurvature12 M (L.kEquiv ![κ₁, κ₂])

theorem firstChernNumber12_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) :
    firstChernNumber12 M =
      (1 / (2 * Real.pi)) *
        ∫ κ₁ in (-1 / 2 : ℝ)..(1 / 2), ∫ κ₂ in (-1 / 2 : ℝ)..(1 / 2),
          berryCurvature12 M (L.kEquiv ![κ₁, κ₂]) := by
  rw [firstChernNumber12]

/-- Integer first Chern number $C_1 \in \mathbb{Z}$, proved equal to `firstChernNumberReal M`
and `firstChernNumber12 M` in `Stage12Chern.lean`. -/
def firstChernNumber {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) : ℤ :=
  round (firstChernNumberReal M)

theorem firstChernNumber_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) :
    firstChernNumber M = round (firstChernNumberReal M) := by
  rw [firstChernNumber]

/-- Gauge transformation of a Bloch frame by a real phase $\varphi(\mathbf{k})$:
$\dbtilde{\mathbf{u}}(\mathbf{k}) = e^{-\mathrm{i}\varphi(\mathbf{k})} \tilde{\mathbf{u}}
(\mathbf{k})$ (`eq:gauget`). -/
def gaugeTransform {n : Type*} (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) : n → ℂ :=
  Complex.exp (-Complex.I * (φ k : ℂ)) • u k

theorem gaugeTransform_def {n : Type*} (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (k : EuclideanSpace ℝ (Fin 2)) :
    gaugeTransform φ u k = Complex.exp (-Complex.I * (φ k : ℂ)) • u k := by
  rw [gaugeTransform]

/-- Gauge transformation law for the Berry connection:
$\tilde{\mathbf{A}} = \mathbf{A} + \nabla_{\mathbf{k}} \varphi$ (`eq:bcontran`). -/
def berryConnGaugeTransform (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  A k + grad2D φ k

theorem berryConnGaugeTransform_def
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    berryConnGaugeTransform A φ k = A k + grad2D φ k := by
  rw [berryConnGaugeTransform]

/-- Berry-connection-modified Pfaffian system (`eq:odekn1`):
$\partial_{k_x} \mathbf{u} = \partial_{k_x} P\, \mathbf{u} - \mathrm{i} A_x \mathbf{u}$ and
$\partial_{k_y} \mathbf{u} = \partial_{k_y} P\, \mathbf{u} - \mathrm{i} A_y \mathbf{u}$ on `U`. -/
def HasBerryTransport {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ k ∈ U,
    DifferentiableAt ℝ u k ∧
      kDerivX u k = kDerivX M.projector k *ᵥ u k - (Complex.I * (A k 0 : ℂ)) • u k ∧
      kDerivY u k = kDerivY M.projector k *ᵥ u k - (Complex.I * (A k 1 : ℂ)) • u k

theorem hasBerryTransport_def {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasBerryTransport M A u U =
      (∀ k ∈ U,
        DifferentiableAt ℝ u k ∧
          kDerivX u k = kDerivX M.projector k *ᵥ u k - (Complex.I * (A k 0 : ℂ)) • u k ∧
          kDerivY u k = kDerivY M.projector k *ᵥ u k - (Complex.I * (A k 1 : ℂ)) • u k) := by
  rw [HasBerryTransport]

@[simp]
theorem hasBerryTransport_iff {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasBerryTransport M A u U ↔
      ∀ k ∈ U,
        DifferentiableAt ℝ u k ∧
          kDerivX u k = kDerivX M.projector k *ᵥ u k - (Complex.I * (A k 0 : ℂ)) • u k ∧
          kDerivY u k =
            kDerivY M.projector k *ᵥ u k - (Complex.I * (A k 1 : ℂ)) • u k := by
  rw [HasBerryTransport]

/-- Berry-connection-modified Pfaffian system in $(\kappa_1, \kappa_2)$ coordinates (`eq:odekk`). -/
def HasBerryTransportKappa {L : Lattice2D} {n : Type*} [Fintype n] (M : BlochBandModel L n)
    (A₁ A₂ : EuclideanSpace ℝ (Fin 2) → ℝ) (u : EuclideanSpace ℝ (Fin 2) → n → ℂ)
    (U : Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  ∀ k ∈ U,
    DifferentiableAt ℝ u k ∧
      kappaDeriv1 L u k = kappaDeriv1 L M.projector k *ᵥ u k - (Complex.I * (A₁ k : ℂ)) • u k ∧
      kappaDeriv2 L u k = kappaDeriv2 L M.projector k *ᵥ u k - (Complex.I * (A₂ k : ℂ)) • u k

theorem hasBerryTransportKappa_def {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (A₁ A₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasBerryTransportKappa M A₁ A₂ u U =
      (∀ k ∈ U,
        DifferentiableAt ℝ u k ∧
          kappaDeriv1 L u k =
            kappaDeriv1 L M.projector k *ᵥ u k - (Complex.I * (A₁ k : ℂ)) • u k ∧
          kappaDeriv2 L u k =
            kappaDeriv2 L M.projector k *ᵥ u k - (Complex.I * (A₂ k : ℂ)) • u k) := by
  rw [HasBerryTransportKappa]

@[simp]
theorem hasBerryTransportKappa_iff {L : Lattice2D} {n : Type*} [Fintype n]
    (M : BlochBandModel L n) (A₁ A₂ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (u : EuclideanSpace ℝ (Fin 2) → n → ℂ) (U : Set (EuclideanSpace ℝ (Fin 2))) :
    HasBerryTransportKappa M A₁ A₂ u U ↔
      ∀ k ∈ U,
        DifferentiableAt ℝ u k ∧
          kappaDeriv1 L u k =
            kappaDeriv1 L M.projector k *ᵥ u k - (Complex.I * (A₁ k : ℂ)) • u k ∧
          kappaDeriv2 L u k =
            kappaDeriv2 L M.projector k *ᵥ u k - (Complex.I * (A₂ k : ℂ)) • u k := by
  rw [HasBerryTransportKappa]

end Papers.arxiv_2502_08641
