module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Papers.arxiv_2503_13388.AlgebraicProbability
public import Papers.arxiv_2503_13388.UnitaryEmbeddings

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.UnitaryGroup.Connected

/-!
# Dynamics of State Evolution and the Liouville--von Neumann Equation

Formalization of Section 3.2 (`\label{ch:dynamic}`, lines 776--853) and Appendix A
(`\label{Appendix_1}`, lines 1763--1829) of Antonio Falcó, Daniela Falcó--Pomares, and Hermann G.
Matthies, *"A mathematical model for a universal digital quantum computer with an application to
the Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Commutator operator on $(\mathbb{M}_N(\mathbb{C}), \|\cdot\|_{HS})$**: `commutatorLin`,
  `commutatorCLM`, `commutatorCLM_isBoundedLinearMap`, `norm_commutatorCLM_apply_le`,
  `opNorm_commutatorCLM_le`, `hsInner_commutatorLin_left`, `hsInner_commutatorCLM_left`,
  `frobenius_inner_commutatorCLM_left`, `commutatorHilbertLin`, `commutatorHilbertCLM`,
  `commutatorHilbertLin_isSymmetric`, `commutatorHilbertCLM_adjoint_eq`,
  `commutatorHilbertCLM_isSelfAdjoint`.
- **Liouville--von Neumann equation & rank-stratified invariance**: `liouvilleEvolution`,
  `conjTranspose_exp_neg_I_smul`, `exp_neg_I_smul_mem_unitaryGroup`,
  `hasDerivAt_liouvilleEvolution`, `eq_liouvilleEvolution_of_hasDerivAt`,
  `liouville_von_neumann_unique`, `liouvilleEvolution_isDensityMatrix`,
  `liouvilleEvolution_rank`, `liouvilleEvolution_mem_densityMatrixOfRank`,
  `liouville_von_neumann`.
- **Skew-Hermitian exponential surjectivity & discrete unitary dynamics**:
  `unitaryGroup_eq_exp_skewAdjoint`, `quantumStateEvolution`,
  `exists_hermitian_liouvilleEvolution_one_eq`, `exists_liouvilleEvolution_time_one`,
  `instMulActionUnitaryDensityMatrix`, `instMulActionUnitaryDensityMatrixOfRank`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`):
- Appendix A (`\label{Appendix_1}`, Proposition `\label{bounded}`, lines 1767--1800):
  `commutatorLin`, `commutatorCLM`, `commutatorCLM_isBoundedLinearMap`,
  `hsInner_commutatorCLM_left`, `commutatorHilbertLin_isSymmetric`,
  `commutatorHilbertCLM_adjoint_eq`, `commutatorHilbertCLM_isSelfAdjoint`.
- Section 3.2 (`\label{Liouville-vonNeumann}`, `\eqref{dynamics}`, lines 788--812) and Appendix A
  (lines 1806--1828): `liouvilleEvolution`, `hasDerivAt_liouvilleEvolution`,
  `eq_liouvilleEvolution_of_hasDerivAt`, `liouville_von_neumann_unique`,
  `liouvilleEvolution_mem_densityMatrixOfRank`, `liouville_von_neumann`.
- Section 3.2 (`\eqref{eq:QPU}`, skew-Hermitian surjectivity, time-$1$ bridge, and discrete
  dynamical system remark, lines 778--785, 815--853): `unitaryGroup_eq_exp_skewAdjoint`,
  `quantumStateEvolution`, `exists_hermitian_liouvilleEvolution_one_eq`,
  `instMulActionUnitaryDensityMatrix`, `instMulActionUnitaryDensityMatrixOfRank`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2503_13388

variable {N : ℕ}

/-! ### 1. Boundedness and Hilbert--Schmidt self-adjointness of the commutator operator -/

/-- The $\mathbb{C}$-linear commutator operator $[H, \cdot] : A \mapsto H A - A H$ on
$\mathbb{M}_N(\mathbb{C})$. -/
def commutatorLin (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  toFun A := H * A - A * H
  map_add' A B := by simp [mul_add, add_mul, sub_add_sub_comm]
  map_smul' c A := by simp [smul_sub]

@[simp]
lemma commutatorLin_apply (H A : Matrix (Fin N) (Fin N) ℂ) :
    commutatorLin H A = H * A - A * H := by rfl

/-- Hilbert--Schmidt symmetry $\langle [H, A], B \rangle_{HS} = \langle A, [H, B] \rangle_{HS}$
for any Hermitian matrix $H \in \mathbb{M}_N(\mathbb{C})$, proved via cyclicity of the trace. -/
theorem hsInner_commutatorLin_left {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    hsInner (commutatorLin H A) B = hsInner A (commutatorLin H B) := by
  calc hsInner (commutatorLin H A) B
      = ((H * A - A * H)ᴴ * B).trace := by rw [hsInner_def, commutatorLin_apply]
    _ = ((Aᴴ * Hᴴ - Hᴴ * Aᴴ) * B).trace := by
          rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    _ = (Aᴴ * H * B).trace - (H * Aᴴ * B).trace := by
          rw [hH.eq, Matrix.sub_mul, Matrix.trace_sub]
    _ = (Aᴴ * H * B).trace - (Aᴴ * B * H).trace := by
          rw [Matrix.trace_mul_cycle H Aᴴ B, Matrix.trace_mul_cycle B H Aᴴ]
    _ = (Aᴴ * (H * B - B * H)).trace := by
          rw [Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_sub]
    _ = hsInner A (commutatorLin H B) := by rw [hsInner_def, commutatorLin_apply]

/-- Topology underlying the Frobenius norm on $\mathbb{M}_N(\mathbb{C})$. -/
noncomputable abbrev frobeniusTop (N : ℕ) :
    TopologicalSpace (Matrix (Fin N) (Fin N) ℂ) :=
  (Matrix.frobeniusSeminormedAddCommGroup
    (m := Fin N) (n := Fin N) (α := ℂ)).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Completeness of $\mathbb{M}_N(\mathbb{C})$ for the Frobenius uniformity. -/
lemma frobeniusComplete (N : ℕ) :
    @CompleteSpace (Matrix (Fin N) (Fin N) ℂ)
      (Matrix.frobeniusNormedAddCommGroup (m := Fin N) (n := Fin N) (α := ℂ)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (Fin N → Fin N → ℂ))

section FrobeniusCommutator

open scoped InnerProductSpace Matrix.Norms.Frobenius

attribute [local instance 2000] frobeniusTop
attribute [local instance] frobeniusComplete

section NormedSpaceCommutator

attribute [local instance 2000] Matrix.frobeniusNormedSpace

/-- The bounded (continuous) $\mathbb{C}$-linear commutator operator $[H, \cdot]$ on the
Hilbert--Schmidt space $(\mathbb{M}_N(\mathbb{C}), \|\cdot\|_{HS})$. -/
noncomputable def commutatorCLM (H : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ :=
  LinearMap.mkContinuous (commutatorLin H) (2 * ‖H‖) fun A ↦ by
    calc ‖H * A - A * H‖ ≤ ‖H * A‖ + ‖A * H‖ := norm_sub_le _ _
      _ ≤ ‖H‖ * ‖A‖ + ‖A‖ * ‖H‖ := add_le_add (norm_mul_le H A) (norm_mul_le A H)
      _ = 2 * ‖H‖ * ‖A‖ := by ring

@[simp]
lemma commutatorCLM_apply (H A : Matrix (Fin N) (Fin N) ℂ) :
    commutatorCLM H A = H * A - A * H := by rfl

lemma coe_commutatorCLM (H : Matrix (Fin N) (Fin N) ℂ) :
    (commutatorCLM H : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) =
      commutatorLin H := by rfl

/-- Boundedness of the commutator map $[H, \cdot]$ on
$(\mathbb{M}_N(\mathbb{C}), \|\cdot\|_{HS})$. -/
theorem commutatorCLM_isBoundedLinearMap (H : Matrix (Fin N) (Fin N) ℂ) :
    IsBoundedLinearMap ℂ (commutatorLin H) :=
  (commutatorCLM H).isBoundedLinearMap

/-- Operator-norm bound $\|[H, \cdot]\| \le 2 \|H\|_{HS}$ on
$(\mathbb{M}_N(\mathbb{C}), \|\cdot\|_{HS})$. -/
lemma opNorm_commutatorCLM_le (H : Matrix (Fin N) (Fin N) ℂ) :
    ‖commutatorCLM H‖ ≤ 2 * ‖H‖ :=
  LinearMap.mkContinuous_norm_le (commutatorLin H) (mul_nonneg zero_le_two (norm_nonneg H)) _

/-- Explicit Hilbert--Schmidt norm bound $\|[H, A]\|_{HS} \le 2 \|H\|_{HS} \|A\|_{HS}$, together
with the operator-norm bound $\|[H, A]\|_{HS} \le \|[H, \cdot]\| \cdot \|A\|_{HS}$. -/
lemma norm_commutatorCLM_apply_le (H A : Matrix (Fin N) (Fin N) ℂ) :
    ‖commutatorCLM H A‖ ≤ ‖commutatorCLM H‖ * ‖A‖ ∧
      ‖commutatorCLM H A‖ ≤ 2 * ‖H‖ * ‖A‖ :=
  ⟨(commutatorCLM H).le_opNorm A,
    ((commutatorCLM H).le_opNorm A).trans
      (mul_le_mul_of_nonneg_right (opNorm_commutatorCLM_le H) (norm_nonneg A))⟩

end NormedSpaceCommutator

/-- Hilbert--Schmidt symmetry $\langle [H, A], B \rangle_{HS} = \langle A, [H, B] \rangle_{HS}$
for the bounded commutator operator `commutatorCLM H` when $H$ is Hermitian. -/
theorem hsInner_commutatorCLM_left {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    hsInner (commutatorCLM H A) B = hsInner A (commutatorCLM H B) :=
  hsInner_commutatorLin_left hH A B

/-- Frobenius inner-product symmetry $\langle [H, A], B \rangle_{\mathbb{C}} =
\langle A, [H, B] \rangle_{\mathbb{C}}$ when $H$ is Hermitian. -/
theorem frobenius_inner_commutatorCLM_left {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    ⟪commutatorCLM H A, B⟫_ℂ = ⟪A, commutatorCLM H B⟫_ℂ := by
  rw [← hsInner_eq_frobenius_inner, ← hsInner_eq_frobenius_inner]
  exact hsInner_commutatorCLM_left hH A B

private lemma frobenius_smul_eq (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A = c • A := by
  refine ext_inner_right ℂ fun B ↦ ?_
  rw [Matrix.frobenius_inner_smul_left]
  exact @inner_smul_left ℂ (Matrix (Fin N) (Fin N) ℂ) _ Matrix.frobeniusSeminormedAddCommGroup
    Matrix.frobeniusInnerProductSpace A B c

/-- The commutator operator $[H, \cdot]$ typed directly over the Frobenius `InnerProductSpace`
module structure on $\mathbb{M}_N(\mathbb{C})$. -/
def commutatorHilbertLin (H : Matrix (Fin N) (Fin N) ℂ) :
    @LinearMap ℂ ℂ _ _ (RingHom.id ℂ) (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ) _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @LinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ) (Matrix (Fin N) (Fin N) ℂ) (Matrix (Fin N) (Fin N) ℂ) _ _
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    { toFun := fun A ↦ H * A - A * H
      map_add' := fun A B ↦ by simp [mul_add, add_mul, sub_add_sub_comm] }
    fun c A ↦ by
      change H * Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A -
          Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.smul c A * H =
        Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule.smul c (H * A - A * H)
      rw [frobenius_smul_eq, frobenius_smul_eq]
      simp [smul_sub]

/-- Bounded commutator operator $[H, \cdot]$ typed directly on the Frobenius Hilbert space
$(\mathbb{M}_N(\mathbb{C}), \langle\cdot,\cdot\rangle_{HS})$ so `ContinuousLinearMap.adjoint`
applies directly. -/
def commutatorHilbertCLM (H : Matrix (Fin N) (Fin N) ℂ) :
    @ContinuousLinearMap ℂ ℂ _ _ (RingHom.id ℂ)
      (Matrix (Fin N) (Fin N) ℂ) _ _ (Matrix (Fin N) (Fin N) ℂ) _ _
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
      Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule :=
  @ContinuousLinearMap.mk ℂ ℂ _ _ (RingHom.id ℂ)
    (Matrix (Fin N) (Fin N) ℂ) _ _ (Matrix (Fin N) (Fin N) ℂ) _ _
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    Matrix.frobeniusInnerProductSpace.toNormedSpace.toModule
    (commutatorHilbertLin H) (commutatorCLM H).continuous

@[simp]
lemma commutatorHilbertCLM_apply (H A : Matrix (Fin N) (Fin N) ℂ) :
    commutatorHilbertCLM H A = H * A - A * H := by rfl

/-- Symmetry of `commutatorHilbertLin H` as a linear operator on the Frobenius inner product space
when $H$ is Hermitian. -/
theorem commutatorHilbertLin_isSymmetric {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    (commutatorHilbertLin H).IsSymmetric := fun A B ↦
  frobenius_inner_commutatorCLM_left hH A B

/-- Self-adjointness `ContinuousLinearMap.adjoint (commutatorHilbertCLM H) = commutatorHilbertCLM H`
on the Hilbert--Schmidt space $(\mathbb{M}_N(\mathbb{C}), \|\cdot\|_{HS})$ when $H$ is Hermitian. -/
theorem commutatorHilbertCLM_adjoint_eq {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    ContinuousLinearMap.adjoint (commutatorHilbertCLM H) = commutatorHilbertCLM H :=
  (commutatorHilbertLin_isSymmetric hH).clm_adjoint_eq

/-- `commutatorHilbertCLM H` is self-adjoint (`IsSelfAdjoint`) in the $*$-algebra of bounded
operators on $(\mathbb{M}_N(\mathbb{C}), \|\cdot\|_{HS})$ when $H$ is Hermitian. -/
theorem commutatorHilbertCLM_isSelfAdjoint {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian) :
    IsSelfAdjoint (commutatorHilbertCLM H) :=
  isSelfAdjoint_iff.mpr (commutatorHilbertCLM_adjoint_eq hH)

end FrobeniusCommutator

/-! ### 2. The Liouville--von Neumann equation: existence, uniqueness, and rank invariance -/

/-- Closed-form unitary time evolution $\rho(t) = e^{-i t H} \rho_0 e^{i t H}$ governed by the
Hamiltonian $H \in \mathbb{M}_N(\mathbb{C})$ from initial state $\rho_0$. -/
noncomputable def liouvilleEvolution (H ρ₀ : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * ρ₀ *
    NormedSpace.exp ((Complex.I * (t : ℂ)) • H)

lemma liouvilleEvolution_def (H ρ₀ : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    liouvilleEvolution H ρ₀ t =
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) * ρ₀ *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by rfl

@[simp]
lemma liouvilleEvolution_zero (H ρ₀ : Matrix (Fin N) (Fin N) ℂ) :
    liouvilleEvolution H ρ₀ 0 = ρ₀ := by
  simp [liouvilleEvolution_def]

private lemma exp_smul_mul_exp_neg_smul (c : ℂ) (H : Matrix (Fin N) (Fin N) ℂ) :
    NormedSpace.exp (c • H) * NormedSpace.exp ((-c) • H) = 1 := by
  rw [neg_smul, ← Matrix.exp_add_of_commute (c • H) (-(c • H))
      (Commute.neg_right (Commute.refl (c • H))),
    add_neg_cancel, NormedSpace.exp_zero]

/-- For Hermitian $H \in \mathbb{M}_N(\mathbb{C})$, the conjugate transpose of
$e^{-i t H}$ is $e^{i t H}$. -/
theorem conjTranspose_exp_neg_I_smul {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp ((Complex.I * (t : ℂ)) • H) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
  congr 2
  simp

/-- For Hermitian $H \in \mathbb{M}_N(\mathbb{C})$ and $t \in \mathbb{R}$, the propagator
$e^{-i t H}$ belongs to the unitary group $\mathrm{U}(N)$. -/
theorem exp_neg_I_smul_mem_unitaryGroup {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup (Fin N) ℂ := by
  rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, conjTranspose_exp_neg_I_smul hH t]
  have h1 := exp_smul_mul_exp_neg_smul (Complex.I * (t : ℂ)) H
  rw [← neg_mul] at h1
  have h2 := exp_smul_mul_exp_neg_smul (-Complex.I * (t : ℂ)) H
  rw [← neg_mul, neg_neg] at h2
  exact ⟨h1, h2⟩

private lemma real_smul_complex_smul_matrix (u : ℝ) (c : ℂ) (H : Matrix (Fin N) (Fin N) ℂ) :
    (u : ℝ) • (c • H) = (c * (u : ℂ)) • H := by
  ext i j
  simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
  ring

private lemma rank_unitary_conj (U : Matrix.unitaryGroup (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (U.1 * A * U.1ᴴ).rank = A.rank := by
  have hdet : IsUnit U.1.det :=
    Matrix.isUnit_det_of_left_inverse (Unitary.star_mul_self_of_mem U.2)
  have hdetH : IsUnit U.1ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hdet.star
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdetH,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hdet]

/-- Unitary Liouville evolution under a Hermitian Hamiltonian preserves density matrices. -/
theorem liouvilleEvolution_isDensityMatrix {H ρ₀ : Matrix (Fin N) (Fin N) ℂ}
    (hH : H.IsHermitian) (hρ₀ : ρ₀.IsDensityMatrix) (t : ℝ) :
    (liouvilleEvolution H ρ₀ t).IsDensityMatrix := by
  let U : Matrix.unitaryGroup (Fin N) ℂ := ⟨_, exp_neg_I_smul_mem_unitaryGroup hH t⟩
  rw [liouvilleEvolution_def, ← conjTranspose_exp_neg_I_smul hH t]
  exact hρ₀.conj_of_conjTranspose_mul_self (Unitary.star_mul_self_of_mem U.2)

/-- Unitary Liouville evolution under a Hermitian Hamiltonian preserves matrix rank. -/
theorem liouvilleEvolution_rank {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (ρ₀ : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    (liouvilleEvolution H ρ₀ t).rank = ρ₀.rank := by
  let U : Matrix.unitaryGroup (Fin N) ℂ := ⟨_, exp_neg_I_smul_mem_unitaryGroup hH t⟩
  rw [liouvilleEvolution_def, ← conjTranspose_exp_neg_I_smul hH t]
  exact rank_unitary_conj U ρ₀

/-- Rank-stratified state invariance: if $\rho_0 \in \mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$ and
$H$ is Hermitian, then $\rho(t) \in \mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$ for all
$t \in \mathbb{R}$. -/
theorem liouvilleEvolution_mem_densityMatrixOfRank {H ρ₀ : Matrix (Fin N) (Fin N) ℂ} {r : ℕ}
    (hH : H.IsHermitian) (hρ₀ : ρ₀ ∈ densityMatrixOfRank N r) (t : ℝ) :
    liouvilleEvolution H ρ₀ t ∈ densityMatrixOfRank N r := by
  rw [mem_densityMatrixOfRank_iff] at hρ₀ ⊢
  exact ⟨liouvilleEvolution_isDensityMatrix hH hρ₀.1 t,
    (liouvilleEvolution_rank hH ρ₀ t).trans hρ₀.2⟩

section FrobeniusDynamics

open scoped Matrix.Norms.Frobenius

attribute [local instance 2000] frobeniusTop
attribute [local instance] frobeniusComplete

private lemma hasDerivAt_exp_mul_ofReal_smul (c : ℂ) (H : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H))
        ((c • H) * NormedSpace.exp ((c * (t : ℂ)) • H)) t ∧
      HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H))
        (NormedSpace.exp ((c * (t : ℂ)) • H) * (c • H)) t := by
  have heq : (fun u : ℝ ↦ NormedSpace.exp ((c * (u : ℂ)) • H)) =
      fun u : ℝ ↦ NormedSpace.exp (u • (c • H)) :=
    funext fun u ↦ congrArg NormedSpace.exp (real_smul_complex_smul_matrix u c H).symm
  have hpt : (t : ℝ) • (c • H) = (c * (t : ℂ)) • H := real_smul_complex_smul_matrix t c H
  rw [heq]
  exact ⟨hpt ▸ hasDerivAt_exp_smul_const' (c • H) t,
    hpt ▸ hasDerivAt_exp_smul_const (c • H) t⟩

/-- Differentiability of `liouvilleEvolution H ρ₀`: for every $t \in \mathbb{R}$,
$\frac{d}{dt}(e^{-i t H} \rho_0 e^{i t H}) = -i [H, e^{-i t H} \rho_0 e^{i t H}]$. -/
theorem hasDerivAt_liouvilleEvolution (H ρ₀ : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    HasDerivAt (liouvilleEvolution H ρ₀)
      (-Complex.I • commutatorLin H (liouvilleEvolution H ρ₀ t)) t := by
  let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦ NormedSpace.exp ((-Complex.I * (u : ℂ)) • H)
  let V : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦ NormedSpace.exp ((Complex.I * (u : ℂ)) • H)
  have hUρ : HasDerivAt (fun u ↦ U u * ρ₀) ((((-Complex.I) • H) * U t) * ρ₀) t :=
    (hasDerivAt_exp_mul_ofReal_smul (-Complex.I) H t).1.mul_const ρ₀
  have hV : HasDerivAt V (V t * (Complex.I • H)) t :=
    (hasDerivAt_exp_mul_ofReal_smul Complex.I H t).2
  refine (hUρ.fun_mul hV).congr_deriv ?_
  rw [liouvilleEvolution_def, commutatorLin_apply]
  simp only [U, V, neg_smul, smul_sub, Matrix.neg_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc]
  abel

/-- Global uniqueness for the Liouville--von Neumann initial value problem: any differentiable
curve $\rho : \mathbb{R} \to \mathbb{M}_N(\mathbb{C})$ satisfying
$\rho'(t) = -i [H, \rho(t)]$ for all $t \in \mathbb{R}$ and $\rho(0) = \rho_0$ equals
`liouvilleEvolution H ρ₀`. -/
theorem eq_liouvilleEvolution_of_hasDerivAt {H ρ₀ : Matrix (Fin N) (Fin N) ℂ}
    {ρ : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt ρ (-Complex.I • commutatorLin H (ρ t)) t)
    (h0 : ρ 0 = ρ₀) :
    ρ = liouvilleEvolution H ρ₀ := by
  let U : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦ NormedSpace.exp ((-Complex.I * (u : ℂ)) • H)
  let V : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦ NormedSpace.exp ((Complex.I * (u : ℂ)) • H)
  let F : ℝ → Matrix (Fin N) (Fin N) ℂ := fun u ↦ V u * ρ u * U u
  have hF_deriv (t : ℝ) : HasDerivAt F 0 t := by
    have hV : HasDerivAt V (V t * (Complex.I • H)) t :=
      (hasDerivAt_exp_mul_ofReal_smul Complex.I H t).2
    have hU : HasDerivAt U (((-Complex.I) • H) * U t) t :=
      (hasDerivAt_exp_mul_ofReal_smul (-Complex.I) H t).1
    have hVρ : HasDerivAt (fun u ↦ V u * ρ u) (Complex.I • (V t * ρ t * H)) t := by
      refine (hV.fun_mul (hderiv t)).congr_deriv ?_
      rw [commutatorLin_apply]
      simp only [neg_smul, smul_sub, Matrix.mul_sub, Matrix.mul_neg,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
      abel
    refine (hVρ.fun_mul hU).congr_deriv ?_
    simp only [neg_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_assoc]
    abel
  have hF_const (t : ℝ) : F t = ρ₀ := by
    have heq : F t = F 0 :=
      is_const_of_deriv_eq_zero (fun s ↦ (hF_deriv s).differentiableAt)
        (fun s ↦ (hF_deriv s).deriv) t 0
    simpa [F, U, V, h0] using heq
  funext t
  have hUV : U t * V t = 1 := by
    have h2 := exp_smul_mul_exp_neg_smul (-Complex.I * (t : ℂ)) H
    rwa [← neg_mul, neg_neg] at h2
  calc ρ t = (U t * V t) * ρ t * (U t * V t) := by rw [hUV, Matrix.one_mul, Matrix.mul_one]
    _ = U t * F t * V t := by simp only [F, Matrix.mul_assoc]
    _ = liouvilleEvolution H ρ₀ t := by rw [hF_const t]; rfl

/-- Unique global solvability of the Liouville--von Neumann equation
$\frac{d\rho}{dt} = -i [H, \rho]$ with initial condition $\rho(0) = \rho_0$. -/
theorem liouville_von_neumann_unique (H ρ₀ : Matrix (Fin N) (Fin N) ℂ) :
    ∃! ρ : ℝ → Matrix (Fin N) (Fin N) ℂ,
      (∀ t : ℝ, HasDerivAt ρ (-Complex.I • commutatorLin H (ρ t)) t) ∧ ρ 0 = ρ₀ :=
  ⟨liouvilleEvolution H ρ₀,
    ⟨hasDerivAt_liouvilleEvolution H ρ₀, liouvilleEvolution_zero H ρ₀⟩,
    fun _ ⟨hd, h0⟩ ↦ eq_liouvilleEvolution_of_hasDerivAt hd h0⟩

/-- **Liouville--von Neumann Theorem**: for any Hermitian Hamiltonian
$H \in \mathbb{M}_N(\mathbb{C})$ and initial matrix $\rho_0$, `liouvilleEvolution H ρ₀` is the
unique global solution of $\rho'(t) = -i [H, \rho(t)]$, $\rho(0) = \rho_0$, and preserves every
rank stratum $\mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$ for all $t \in \mathbb{R}$. -/
theorem liouville_von_neumann {H : Matrix (Fin N) (Fin N) ℂ} (hH : H.IsHermitian)
    (ρ₀ : Matrix (Fin N) (Fin N) ℂ) :
    (∀ t : ℝ, HasDerivAt (liouvilleEvolution H ρ₀)
      (-Complex.I • commutatorLin H (liouvilleEvolution H ρ₀ t)) t) ∧
    liouvilleEvolution H ρ₀ 0 = ρ₀ ∧
    (∀ ρ : ℝ → Matrix (Fin N) (Fin N) ℂ,
      (∀ t : ℝ, HasDerivAt ρ (-Complex.I • commutatorLin H (ρ t)) t) →
        ρ 0 = ρ₀ → ρ = liouvilleEvolution H ρ₀) ∧
    (∀ r : ℕ, ρ₀ ∈ densityMatrixOfRank N r →
      ∀ t : ℝ, liouvilleEvolution H ρ₀ t ∈ densityMatrixOfRank N r) :=
  ⟨hasDerivAt_liouvilleEvolution H ρ₀, liouvilleEvolution_zero H ρ₀,
    fun _ hd h0 ↦ eq_liouvilleEvolution_of_hasDerivAt hd h0,
    fun _ hρ₀ t ↦ liouvilleEvolution_mem_densityMatrixOfRank hH hρ₀ t⟩

end FrobeniusDynamics

/-! ### 3. Skew-Hermitian exponential surjectivity and discrete unitary dynamics -/

/-- Surjectivity and unitarity of the skew-Hermitian matrix exponential:
$\mathrm{U}(N) = \{e^G \mid G^{\star} = -G\}$. -/
theorem unitaryGroup_eq_exp_skewAdjoint (N : ℕ) :
    {U : Matrix (Fin N) (Fin N) ℂ | U ∈ Matrix.unitaryGroup (Fin N) ℂ} =
      {W | ∃ G : Matrix (Fin N) (Fin N) ℂ, Gᴴ = -G ∧ NormedSpace.exp G = W} := by
  ext W
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hW
    obtain ⟨H, hH⟩ := Matrix.UnitaryGroup.exists_expUnitary_eq ⟨W, hW⟩
    refine ⟨Complex.I • H.1, ?_, ?_⟩
    · have hH_sa : H.1ᴴ = H.1 := H.2
      rw [Matrix.conjTranspose_smul, hH_sa, Complex.star_def, Complex.conj_I, neg_smul]
    · simpa [selfAdjoint.expUnitary_coe] using congrArg Subtype.val hH
  · rintro ⟨G, hG, rfl⟩
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hG]
    exact ⟨by rw [← Matrix.exp_add_of_commute (-G) G (Commute.neg_left (Commute.refl G)),
        neg_add_cancel, NormedSpace.exp_zero],
      by rw [← Matrix.exp_add_of_commute G (-G) (Commute.neg_right (Commute.refl G)),
        add_neg_cancel, NormedSpace.exp_zero]⟩

/-- Discrete unitary state-evolution map $\mathcal{N}(U, \rho) = U \rho U^{\star}$ on
$\mathbb{M}_N(\mathbb{C})$. -/
def quantumStateEvolution (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  U.1 * ρ * U.1ᴴ

@[simp]
lemma quantumStateEvolution_apply (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    quantumStateEvolution U ρ = U.1 * ρ * U.1ᴴ := by rfl

lemma quantumStateEvolution_one (ρ : Matrix (Fin N) (Fin N) ℂ) :
    quantumStateEvolution 1 ρ = ρ := by
  simp [quantumStateEvolution_apply]

lemma quantumStateEvolution_mul (U V : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    quantumStateEvolution (U * V) ρ = quantumStateEvolution U (quantumStateEvolution V ρ) := by
  simp [quantumStateEvolution_apply, Matrix.mul_assoc]

/-- Time-$1$ bridge from continuous Liouville dynamics to discrete unitary gates: for every
$U \in \mathrm{U}(N)$, there exists a Hermitian Hamiltonian $H \in \mathbb{M}_N(\mathbb{C})$ such
that `liouvilleEvolution H ρ₀ 1 = U.1 * ρ₀ * U.1ᴴ` for all $\rho_0$. -/
theorem exists_hermitian_liouvilleEvolution_one_eq (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ H : Matrix (Fin N) (Fin N) ℂ, H.IsHermitian ∧
      ∀ ρ₀ : Matrix (Fin N) (Fin N) ℂ, liouvilleEvolution H ρ₀ 1 = U.1 * ρ₀ * U.1ᴴ := by
  have hmem : U.1 ∈ {W : Matrix (Fin N) (Fin N) ℂ | W ∈ Matrix.unitaryGroup (Fin N) ℂ} := U.2
  rw [unitaryGroup_eq_exp_skewAdjoint N] at hmem
  obtain ⟨G, hG, hexp⟩ := hmem
  refine ⟨Complex.I • G, ?_, fun ρ₀ ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hG, Complex.star_def, Complex.conj_I,
      smul_neg, neg_smul, neg_neg]
  · have h1 : ((-Complex.I * ((1 : ℝ) : ℂ)) • (Complex.I • G)) = G := by
      rw [smul_smul]; norm_num
    have h2 : ((Complex.I * ((1 : ℝ) : ℂ)) • (Complex.I • G)) = Gᴴ := by
      rw [smul_smul, hG]
      have hII : (Complex.I * ((1 : ℝ) : ℂ)) * Complex.I = -1 := by norm_num
      rw [hII, neg_one_smul]
    rw [liouvilleEvolution_def, h1, h2, Matrix.exp_conjTranspose, hexp]

/-- Pointwise time-$1$ Liouville realization for any $U \in \mathrm{U}(N)$ and initial matrix
$\rho_0 \in \mathbb{M}_N(\mathbb{C})$. -/
theorem exists_liouvilleEvolution_time_one (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ₀ : Matrix (Fin N) (Fin N) ℂ) :
    ∃ H : Matrix (Fin N) (Fin N) ℂ,
      H.IsHermitian ∧ liouvilleEvolution H ρ₀ 1 = U.1 * ρ₀ * U.1ᴴ := by
  obtain ⟨H, hH, h1⟩ := exists_hermitian_liouvilleEvolution_one_eq U
  exact ⟨H, hH, h1 ρ₀⟩

/-- Preservation of `IsDensityMatrix` under discrete unitary evolution $\mathcal{N}(U, \rho)$. -/
theorem quantumStateEvolution_isDensityMatrix (U : Matrix.unitaryGroup (Fin N) ℂ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    (quantumStateEvolution U ρ).IsDensityMatrix :=
  hρ.conj_of_conjTranspose_mul_self (Unitary.star_mul_self_of_mem U.2)

/-- Preservation of rank-stratified states $\mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$ under
discrete unitary evolution $\mathcal{N}(U, \rho)$. -/
theorem quantumStateEvolution_mem_densityMatrixOfRank {r : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ ∈ densityMatrixOfRank N r) :
    quantumStateEvolution U ρ ∈ densityMatrixOfRank N r := by
  rw [mem_densityMatrixOfRank_iff] at hρ ⊢
  exact ⟨quantumStateEvolution_isDensityMatrix U hρ.1, (rank_unitary_conj U ρ).trans hρ.2⟩

/-- Discrete dynamical system action of $\mathrm{U}(N)$ on the space
$\mathcal{S}(\mathbb{M}_N(\mathbb{C}))$ of density matrices via
$(U, \rho) \mapsto U \rho U^\star$. -/
scoped instance instMulActionUnitaryDensityMatrix :
    MulAction (Matrix.unitaryGroup (Fin N) ℂ)
      {ρ : Matrix (Fin N) (Fin N) ℂ // ρ.IsDensityMatrix} where
  smul U ρ := ⟨quantumStateEvolution U ρ.1, quantumStateEvolution_isDensityMatrix U ρ.2⟩
  one_smul ρ := Subtype.ext (quantumStateEvolution_one ρ.1)
  mul_smul U V ρ := Subtype.ext (quantumStateEvolution_mul U V ρ.1)

@[simp]
lemma smul_densityMatrix_coe (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : {ρ : Matrix (Fin N) (Fin N) ℂ // ρ.IsDensityMatrix}) :
    (U • ρ).1 = U.1 * ρ.1 * U.1ᴴ := by rfl

/-- Restricted discrete dynamical system action of $\mathrm{U}(N)$ on each rank stratum
$\mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$ via $(U, \rho) \mapsto U \rho U^\star$. -/
scoped instance instMulActionUnitaryDensityMatrixOfRank (r : ℕ) :
    MulAction (Matrix.unitaryGroup (Fin N) ℂ) (densityMatrixOfRank N r) where
  smul U ρ := ⟨quantumStateEvolution U ρ.1, quantumStateEvolution_mem_densityMatrixOfRank U ρ.2⟩
  one_smul ρ := Subtype.ext (quantumStateEvolution_one ρ.1)
  mul_smul U V ρ := Subtype.ext (quantumStateEvolution_mul U V ρ.1)

@[simp]
lemma smul_densityMatrixOfRank_coe {r : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (ρ : densityMatrixOfRank N r) :
    (U • ρ).1 = U.1 * ρ.1 * U.1ᴴ := by rfl

/-- Non-degenerate qubit witness: under the Pauli-$X$ Hamiltonian $H = \begin{bmatrix} 0 & 1 \\
1 & 0 \end{bmatrix}$ and initial pure state $\rho_0 = \ket{0}\bra{0} \in
\mathcal{S}_1(\mathbb{M}_2(\mathbb{C}))$, $H$ is Hermitian, $[H, \rho_0] \ne 0$, and
`liouvilleEvolution H ρ₀ t` remains in $\mathcal{S}_1(\mathbb{M}_2(\mathbb{C}))$ for all $t$. -/
theorem liouville_pauliX_witness :
    ∃ H ρ₀ : Matrix (Fin 2) (Fin 2) ℂ,
      H.IsHermitian ∧ ρ₀ ∈ densityMatrixOfRank 2 1 ∧ commutatorLin H ρ₀ ≠ 0 ∧
        ∀ t : ℝ, liouvilleEvolution H ρ₀ t ∈ densityMatrixOfRank 2 1 := by
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = j then 0 else 1
  let ψ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let ρ₀ : Matrix (Fin 2) (Fin 2) ℂ := ketBra ψ.ofLp ψ.ofLp
  have hH : H.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hψ : ‖ψ‖ = 1 := by
    rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp [ψ]
  have hρ₀ : ρ₀ ∈ densityMatrixOfRank 2 1 := (pure_state_iff ρ₀).mpr ⟨ψ, hψ, rfl⟩
  have hne : commutatorLin H ρ₀ ≠ 0 := by
    intro h0
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h0
    simp [commutatorLin_apply, H, ρ₀, ψ, ketBra_apply, Matrix.mul_apply, Fin.sum_univ_two] at h10
  exact ⟨H, ρ₀, hH, hρ₀, hne, liouvilleEvolution_mem_densityMatrixOfRank hH hρ₀⟩

end Papers.arxiv_2503_13388
