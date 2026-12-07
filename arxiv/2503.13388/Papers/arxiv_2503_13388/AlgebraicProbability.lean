module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.QuantumInformation.ProjectiveMeasurement
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Analysis.StarAlgebra.GNS.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Basic Notions of Finite-Dimensional Algebraic Probability

Formalization of Sections 2.1.1--2.1.3 (`\label{ch_2}`, lines 229--485) of Antonio Falcó,
Daniela Falcó--Pomares, and Hermann G. Matthies, *"A mathematical model for a universal digital
quantum computer with an application to the Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Algebraic states & classical embeddings**: `IsAlgebraicState`,
  `isAlgebraicState_iff_exists_starPositiveFunctional`, `pmfExpectationLinear`,
  `isAlgebraicState_pmfExpectationLinear`, `boundedMeasurableSubalgebra`,
  `probSpaceExpectationLinear`, `isAlgebraicState_probSpaceExpectationLinear`.
- **Outer products, bases & Hilbert--Schmidt structure**: `ketBra`, `trace_ketBra`,
  `trace_eq_sum_orthonormalBasis`, `span_ketBra_eq_top`, `ketBraVecBasis`, `ketBraBasis`,
  `hsInner`, `hsNorm_ketBra_self`, `hsNorm_ketBra_self_of_norm_eq_one`,
  `hsNorm_ketBra_self_ne_norm_counterexample`, `existsUnique_hsInner_eq`.
- **Density matrices & rank stratification** (reusing canonical `Matrix.IsDensityMatrix`):
  `isDensityMatrix_iff_isHermitian_eigenvalues_nonneg_trace_one`,
  `isDensityMatrix_iff_isDensityOperator`, `traceMulLinear`, `isAlgebraicState_traceMulLinear`,
  `state_density_matrix`, `fixedRankSet`, `densityMatrixOfRank`, `mem_fixedRankSet_one_iff`,
  `iUnion_fixedRankSet`, `iUnion_densityMatrixOfRank`.
- **Spectral theorem, pure states & extremal points**: `spectralProj`,
  `spectralProj_eq_starProjection`, `svd_spectral_theorem`, `isHermitian_rank_one_iff`,
  `pure_state_iff`, `hsNorm_le_one_of_isDensityMatrix`,
  `extremePoints_isDensityMatrix_eq_densityMatrixOfRank_one`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`), Section 2 (`\label{ch_2}`,
lines 229--485):
- Definition of algebraic probability spaces and classical `(Ω, ℱ, P)` embedding (lines 251--274):
  `IsAlgebraicState`, `isAlgebraicState_iff_exists_starPositiveFunctional`,
  `boundedMeasurableSubalgebra`, `probSpaceExpectationLinear`,
  `isAlgebraicState_probSpaceExpectationLinear`, `pmfExpectationLinear`.
- Sections 2.1.1--2.1.2 (`\label{trace_property}`, lines 276--380): `ketBra`, `trace_ketBra`,
  `trace_eq_sum_orthonormalBasis`, `span_ketBra_eq_top`, `ketBraVecBasis`, `ketBraBasis`,
  `hsInner`, `hsNorm_ketBra_self`, `existsUnique_hsInner_eq`.
- Section 2.1.3 (`\label{thm:state_density_matrix}`,
  lines 381--485): `state_density_matrix`, `fixedRankSet`, `densityMatrixOfRank`,
  `mem_fixedRankSet_one_iff`, `iUnion_fixedRankSet`, `iUnion_densityMatrixOfRank`,
  `svd_spectral_theorem`, `isHermitian_rank_one_iff`, `pure_state_iff`,
  `extremePoints_isDensityMatrix_eq_densityMatrixOfRank_one`.

## Formalization Notes

1. **Hilbert--Schmidt norm of an outer product** (`arXiv:2503.13388v5`, Sec. 2.1.2, line 368;
   Sec. 2.1.3, line 414): the preprint writes $\|\ket{\Psi}\bra{\Psi}\|_{HS} = \|\Psi\|$, whereas
   $\mathrm{tr}((\ket{\Psi}\bra{\Psi})^\star (\ket{\Psi}\bra{\Psi})) = \langle\Psi|\Psi\rangle^2$
   gives $\|\ket{\Psi}\bra{\Psi}\|_{HS} = \|\Psi\|^2$ (`hsNorm_ketBra_self`), refuted for nonzero
   non-unit vectors by `hsNorm_ketBra_self_ne_norm_counterexample` and matching $\|\Psi\|$ when
   $\|\Psi\| = 1$ (`hsNorm_ketBra_self_of_norm_eq_one`).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2503_13388

/-! ### 1. Algebraic probability spaces and classical embeddings -/

/-- An **algebraic state** on a unital associative $*$-algebra $\mathcal{A}$ over $\mathbb{C}$ is
a $\mathbb{C}$-linear functional $\varphi : \mathcal{A} \to \mathbb{C}$ satisfying positivity
$\varphi(a^* a) \ge 0$ for all $a \in \mathcal{A}$ and normalization $\varphi(1) = 1$. -/
def IsAlgebraicState {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] (φ : 𝒜 →ₗ[ℂ] ℂ) : Prop :=
  (∀ a : 𝒜, 0 ≤ φ (star a * a)) ∧ φ 1 = 1

@[simp, grind =]
lemma isAlgebraicState_iff {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] (φ : 𝒜 →ₗ[ℂ] ℂ) :
    IsAlgebraicState φ ↔ (∀ a : 𝒜, 0 ≤ φ (star a * a)) ∧ φ 1 = 1 := by exact Iff.rfl

/-- Bridge between `IsAlgebraicState` and normalized `TauCeti.StarPositiveFunctional`
functionals. -/
theorem isAlgebraicState_iff_exists_starPositiveFunctional {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]
    [StarRing 𝒜] (φ : 𝒜 →ₗ[ℂ] ℂ) :
    IsAlgebraicState φ ↔
      ∃ ψ : TauCeti.StarPositiveFunctional 𝒜, ψ.toLinearMap = φ ∧ ψ 1 = 1 := by
  rw [isAlgebraicState_iff]
  exact ⟨fun ⟨hpos, h1⟩ ↦ ⟨⟨φ, hpos⟩, rfl, h1⟩,
    fun ⟨ψ, hψ, h1⟩ ↦ ⟨fun a ↦ hψ ▸ ψ.square_nonneg a, by simpa [← hψ] using h1⟩⟩

/-- Expectation functional $f \mapsto \sum_{\omega \in \Omega} p(\omega) f(\omega)$ on
$\Omega \to \mathbb{C}$ induced by a finite probability mass function $p : \mathrm{PMF}\;\Omega$. -/
noncomputable def pmfExpectationLinear {Ω : Type*} [Fintype Ω] (p : PMF Ω) : (Ω → ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∑ ω : Ω, (p ω).toReal • f ω
  map_add' f g := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' c f := by simp [Complex.real_smul, Finset.mul_sum, mul_left_comm]

@[simp]
lemma pmfExpectationLinear_apply {Ω : Type*} [Fintype Ω] (p : PMF Ω) (f : Ω → ℂ) :
    pmfExpectationLinear p f = ∑ ω : Ω, (p ω).toReal • f ω := by rfl

/-- Every finite probability mass function $p : \mathrm{PMF}\;\Omega$ defines an algebraic state
on the commutative $*$-algebra $\Omega \to \mathbb{C}$. -/
theorem isAlgebraicState_pmfExpectationLinear {Ω : Type*} [Fintype Ω] (p : PMF Ω) :
    IsAlgebraicState (pmfExpectationLinear p) := by
  refine ⟨fun f ↦ Finset.sum_nonneg fun ω _ ↦ ?_, ?_⟩
  · rw [Pi.mul_apply, Pi.star_apply, Complex.real_smul]
    exact mul_nonneg (RCLike.ofReal_nonneg.mpr ENNReal.toReal_nonneg) (star_mul_self_nonneg (f ω))
  · have hsum_enn : (∑ ω : Ω, p ω) = 1 := by simpa [tsum_fintype] using p.tsum_coe
    have hsum_real : (∑ ω : Ω, (p ω).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun ω _ ↦ p.apply_ne_top ω), hsum_enn, ENNReal.toReal_one]
    simp only [pmfExpectationLinear_apply, Pi.one_apply, Complex.real_smul, mul_one,
      ← Complex.ofReal_sum, hsum_real, Complex.ofReal_one]

/-- Commutative unital $*$-subalgebra of bounded measurable complex-valued functions on a
measurable space $(\Omega, \mathcal{F})$ with pointwise conjugation $f^*(\omega) =
\overline{f(\omega)}$. -/
def boundedMeasurableSubalgebra (Ω : Type*) [MeasurableSpace Ω] : StarSubalgebra ℂ (Ω → ℂ) where
  carrier := {f : Ω → ℂ | Measurable f ∧ ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C}
  mul_mem' := by
    rintro f g ⟨hf, C₁, hC₁⟩ ⟨hg, C₂, hC₂⟩
    refine ⟨hf.mul hg, max C₁ 0 * max C₂ 0, fun ω ↦ ?_⟩
    rw [Pi.mul_apply, norm_mul]
    exact mul_le_mul ((hC₁ ω).trans (le_max_left _ _)) ((hC₂ ω).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  one_mem' := ⟨measurable_const, 1, fun _ ↦ by simp⟩
  add_mem' := by
    rintro f g ⟨hf, C₁, hC₁⟩ ⟨hg, C₂, hC₂⟩
    exact ⟨hf.add hg, C₁ + C₂, fun ω ↦ (norm_add_le _ _).trans (add_le_add (hC₁ ω) (hC₂ ω))⟩
  zero_mem' := ⟨measurable_const, 0, fun _ ↦ by simp⟩
  algebraMap_mem' r := ⟨measurable_const, ‖r‖, fun _ ↦ le_rfl⟩
  star_mem' := by
    rintro f ⟨hf, C, hC⟩
    exact ⟨continuous_star.measurable.comp hf, C, fun ω ↦ by simpa [Pi.star_apply] using hC ω⟩

@[simp]
lemma mem_boundedMeasurableSubalgebra_iff {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℂ} :
    f ∈ boundedMeasurableSubalgebra Ω ↔ Measurable f ∧ ∃ C : ℝ, ∀ ω, ‖f ω‖ ≤ C := by exact Iff.rfl

lemma integrable_coe_boundedMeasurableSubalgebra {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsFiniteMeasure P]
    (f : boundedMeasurableSubalgebra Ω) : MeasureTheory.Integrable f.1 P := by
  obtain ⟨hf, C, hC⟩ := f.2
  exact MeasureTheory.Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

/-- Expectation linear functional $f \mapsto \int_\Omega f(\omega)\,dP(\omega)$ on
`boundedMeasurableSubalgebra Ω` associated with a classical probability space
$(\Omega, \mathcal{F}, P)$. -/
noncomputable def probSpaceExpectationLinear {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] :
    boundedMeasurableSubalgebra Ω →ₗ[ℂ] ℂ where
  toFun f := ∫ ω, f.1 ω ∂P
  map_add' f g := MeasureTheory.integral_add (integrable_coe_boundedMeasurableSubalgebra P f)
    (integrable_coe_boundedMeasurableSubalgebra P g)
  map_smul' c f := by simpa using MeasureTheory.integral_smul c f.1

@[simp]
lemma probSpaceExpectationLinear_apply {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    (f : boundedMeasurableSubalgebra Ω) :
    probSpaceExpectationLinear P f = ∫ ω, f.1 ω ∂P := by rfl

/-- Embedding of any classical probability space $(\Omega, \mathcal{F}, P)$ into an algebraic
probability space: the expectation functional `probSpaceExpectationLinear P` is an algebraic
state on `boundedMeasurableSubalgebra Ω`. -/
theorem isAlgebraicState_probSpaceExpectationLinear {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P] :
    IsAlgebraicState (probSpaceExpectationLinear P) := by
  rw [isAlgebraicState_iff]
  refine ⟨fun f ↦ ?_, ?_⟩
  · rw [probSpaceExpectationLinear_apply]
    have hfun (ω : Ω) : (star f * f).1 ω = RCLike.ofReal (‖f.1 ω‖ ^ 2) := by
      change star (f.1 ω) * f.1 ω = RCLike.ofReal (‖f.1 ω‖ ^ 2)
      rw [Complex.star_def, RCLike.conj_mul, ← map_pow]
    simp_rw [hfun]
    rw [integral_ofReal]
    exact RCLike.ofReal_nonneg.mpr (MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg ‖f.1 ω‖)
  · rw [probSpaceExpectationLinear_apply]
    change (∫ _ : Ω, (1 : ℂ) ∂P) = 1
    simp

variable {N : ℕ}

/-! ### 2. Dirac outer products, bases, and Hilbert--Schmidt space -/

/-- Dirac outer product $\ket{\psi}\bra{\varphi} \in \mathbb{M}_N(\mathbb{C})$ of two vectors
$\psi, \varphi \in \mathbb{C}^N$, defined as `Matrix.vecMulVec ψ (star φ)`. -/
def ketBra (ψ φ : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ := Matrix.vecMulVec ψ (star φ)

lemma ketBra_def (ψ φ : Fin N → ℂ) : ketBra ψ φ = Matrix.vecMulVec ψ (star φ) := by rfl

@[simp]
lemma ketBra_apply (ψ φ : Fin N → ℂ) (i j : Fin N) : ketBra ψ φ i j = ψ i * star (φ j) := by rfl

@[simp]
lemma ketBra_conjTranspose (ψ φ : Fin N → ℂ) : (ketBra ψ φ)ᴴ = ketBra φ ψ := by
  ext i j; simp [ketBra_apply, mul_comm]

@[simp]
lemma ketBra_mul_ketBra (ψ₁ φ₁ ψ₂ φ₂ : Fin N → ℂ) :
    ketBra ψ₁ φ₁ * ketBra ψ₂ φ₂ = (star φ₁ ⬝ᵥ ψ₂) • ketBra ψ₁ φ₂ := by
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Matrix.smul_apply, smul_eq_mul, dotProduct,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

@[simp]
lemma ketBra_mulVec (ψ φ χ : Fin N → ℂ) : ketBra ψ φ *ᵥ χ = (star φ ⬝ᵥ χ) • ψ := by
  ext i; simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul,
    Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Trace property of Dirac outer products: $\mathrm{tr}(\ket{\psi}\bra{\varphi}) =
\sum_{i=1}^N \overline{\varphi_i}\psi_i$. -/
@[simp]
theorem trace_ketBra (ψ φ : Fin N → ℂ) : (ketBra ψ φ).trace = star φ ⬝ᵥ ψ := by
  simp only [Matrix.trace, Matrix.diag_apply, ketBra_apply, dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (ψ i) (star (φ i))

lemma trace_ketBra_euclidean (ψ φ : EuclideanSpace ℂ (Fin N)) :
    (ketBra ψ.ofLp φ.ofLp).trace = ⟪φ, ψ⟫_ℂ := by
  rw [trace_ketBra, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

lemma trace_ketBra_mul_ketBra (ψ u : EuclideanSpace ℂ (Fin N)) :
    (ketBra ψ.ofLp ψ.ofLp * ketBra u.ofLp u.ofLp).trace = ((‖⟪ψ, u⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [ketBra_mul_ketBra, Matrix.trace_smul, smul_eq_mul, ← trace_ketBra,
    trace_ketBra_euclidean, trace_ketBra_euclidean, ← inner_conj_symm u ψ, RCLike.mul_conj]
  norm_cast

lemma isHermitian_ketBra_self (ψ : Fin N → ℂ) : (ketBra ψ ψ).IsHermitian := by
  rw [Matrix.IsHermitian, ketBra_conjTranspose]

lemma posSemidef_ketBra_self (ψ : Fin N → ℂ) : (ketBra ψ ψ).PosSemidef := by
  exact Matrix.posSemidef_iff_eq_sum_vecMulVec.mpr ⟨1, fun _ ↦ ψ, by simp [ketBra_def]⟩

/-- Basis-independent trace formula: for any orthonormal basis $\{e_1, \dots, e_N\}$ of
$\mathbb{H}_N$, $\mathrm{tr}(A) = \sum_{j=1}^N \langle e_j, A e_j \rangle_{\mathbb{C}}$. -/
theorem trace_eq_sum_orthonormalBasis (A : Matrix (Fin N) (Fin N) ℂ)
    (e : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    A.trace = ∑ j : Fin N, ⟪e j, Matrix.toEuclideanLin A (e j)⟫_ℂ := by
  rw [← Matrix.trace_toLin_eq A (EuclideanSpace.basisFun (Fin N) ℂ).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.trace_eq_matrix_trace ℂ e.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [Matrix.diag_apply, LinearMap.toMatrix_apply, e.repr_apply_apply]

private lemma eq_sum_single (A : Matrix (Fin N) (Fin N) ℂ) :
    A = ∑ i : Fin N, ∑ j : Fin N, A i j • Matrix.single i j (1 : ℂ) := by
  ext r c; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single r (fun r' _ hr ↦ by simp [hr]) (by simp),
    Finset.sum_eq_single c (fun c' _ hc ↦ by simp [hc]) (by simp)]; simp

private lemma single_one_eq_ketBra (i j : Fin N) :
    Matrix.single i j (1 : ℂ) = ketBra (Pi.single i (1 : ℂ)) (Pi.single j (1 : ℂ)) := by
  ext r c; by_cases hr : i = r <;> by_cases hc : j = c <;> simp [ketBra_apply, hr, hc, eq_comm]

/-- Rank-one Dirac outer products span the full matrix algebra $\mathbb{M}_N(\mathbb{C})$. -/
theorem span_ketBra_eq_top (N : ℕ) :
    Submodule.span ℂ
      {M : Matrix (Fin N) (Fin N) ℂ | ∃ ψ φ : Fin N → ℂ, M = ketBra ψ φ} = ⊤ := by
  rw [eq_top_iff]; intro A _; rw [eq_sum_single A]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, single_one_eq_ketBra i j⟩)

private lemma linearIndependent_ketBra_of_basis (b : Module.Basis (Fin N) ℂ (Fin N → ℂ)) :
    LinearIndependent ℂ (fun p : Fin N × Fin N ↦ ketBra (b p.1) (b p.2)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc ⟨i₀, j₀⟩
  have hcol (s : Fin N) : ∑ i : Fin N, (∑ j : Fin N, c (i, j) * star (b j s)) • b i = 0 := by
    ext r
    have hrs := congrFun (congrFun hc r) s
    rw [Fintype.sum_prod_type] at hrs
    simp only [Matrix.sum_apply, Matrix.smul_apply, ketBra_apply, smul_eq_mul,
      Matrix.zero_apply, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply] at hrs ⊢
    rw [← hrs]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hrow (i : Fin N) : ∑ j : Fin N, star (c (i, j)) • b j = 0 := by
    ext s
    have his := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i' ↦ ∑ j : Fin N, c (i', j) * star (b j s)) (hcol s) i
    have hstar := congrArg star his
    simp only [star_sum, star_mul', star_star, star_zero, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply] at hstar ⊢
    exact hstar
  exact star_eq_zero.mp (Fintype.linearIndependent_iff.mp b.linearIndependent
    (fun j ↦ star (c (i₀, j))) (hrow i₀) j₀)

/-- For any basis $\{b_1, \dots, b_N\}$ of $\mathbb{C}^N$, the outer products
$\{\ket{b_i}\bra{b_j} : 1 \le i, j \le N\}$ form a basis of $\mathbb{M}_N(\mathbb{C})$. -/
noncomputable def ketBraVecBasis (b : Module.Basis (Fin N) ℂ (Fin N → ℂ)) :
    Module.Basis (Fin N × Fin N) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
  Module.Basis.mk (linearIndependent_ketBra_of_basis b) <| by
    have htop : Submodule.span ℂ
        (Set.range fun p : Fin N × Fin N ↦ ketBra (b p.1) (b p.2)) = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card (linearIndependent_ketBra_of_basis b),
          Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_prod]
    exact htop.ge

@[simp]
lemma ketBraVecBasis_apply (b : Module.Basis (Fin N) ℂ (Fin N → ℂ)) (p : Fin N × Fin N) :
    ketBraVecBasis b p = ketBra (b p.1) (b p.2) := by simp [ketBraVecBasis]

/-- For any basis $\{\Psi_1, \dots, \Psi_N\}$ of $\mathbb{H}_N$ (in particular `e.toBasis` for any
`e : OrthonormalBasis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))`), the outer products
$\{\ket{\Psi_i}\bra{\Psi_j} : 1 \le i, j \le N\}$ form a basis of $\mathbb{M}_N(\mathbb{C})$. -/
noncomputable def ketBraBasis (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N))) :
    Module.Basis (Fin N × Fin N) ℂ (Matrix (Fin N) (Fin N) ℂ) :=
  ketBraVecBasis (b.map (EuclideanSpace.equiv (Fin N) ℂ))

@[simp]
lemma ketBraBasis_apply (b : Module.Basis (Fin N) ℂ (EuclideanSpace ℂ (Fin N)))
    (p : Fin N × Fin N) :
    ketBraBasis b p = ketBra (b p.1).ofLp (b p.2).ofLp := by simp [ketBraBasis]; rfl

/-- The Hilbert--Schmidt inner product $\langle A, B \rangle_{HS} = \mathrm{tr}(A^{\star} B)$
on $\mathbb{M}_N(\mathbb{C})$. -/
def hsInner (A B : Matrix (Fin N) (Fin N) ℂ) : ℂ := (Aᴴ * B).trace

lemma hsInner_def (A B : Matrix (Fin N) (Fin N) ℂ) : hsInner A B = (Aᴴ * B).trace := by rfl

lemma hsInner_eq_frobenius_inner (A B : Matrix (Fin N) (Fin N) ℂ) : hsInner A B = ⟪A, B⟫_ℂ := by
  exact (Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B).symm

/-- Exact Hilbert--Schmidt norm of a rank-one self-outer-product:
$\|\ket{\psi}\bra{\psi}\|_{HS} = \|\psi\|^2$. -/
theorem hsNorm_ketBra_self (ψ : EuclideanSpace ℂ (Fin N)) :
    ‖ketBra ψ.ofLp ψ.ofLp‖ = ‖ψ‖ ^ 2 := by
  have hnorm (B : Matrix (Fin N) (Fin N) ℂ) : ((‖B‖ ^ 2 : ℝ) : ℂ) = (Bᴴ * B).trace := by
    rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
    push_cast; rfl
  have hsq : ((‖ketBra ψ.ofLp ψ.ofLp‖ ^ 2 : ℝ) : ℂ) = (((‖ψ‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
    rw [hnorm, ketBra_conjTranspose, ketBra_mul_ketBra, Matrix.trace_smul, smul_eq_mul,
      trace_ketBra, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K]
    change ((‖ψ‖ : ℂ) ^ 2) * ((‖ψ‖ : ℂ) ^ 2) = (((‖ψ‖ ^ 2) ^ 2 : ℝ) : ℂ); push_cast; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (sq_nonneg _)).mp (Complex.ofReal_injective hsq)

/-- For a unit vector $\psi \in \mathbb{H}_N$ ($\|\psi\| = 1$), the outer product
$\ket{\psi}\bra{\psi}$ has unit Hilbert--Schmidt norm. -/
theorem hsNorm_ketBra_self_of_norm_eq_one {ψ : EuclideanSpace ℂ (Fin N)} (hψ : ‖ψ‖ = 1) :
    ‖ketBra ψ.ofLp ψ.ofLp‖ = 1 := by rw [hsNorm_ketBra_self, hψ, one_pow]

/-- Counterexample witness showing that for nonzero non-unit vectors $\psi \in \mathbb{H}_2$,
$\|\ket{\psi}\bra{\psi}\|_{HS} \neq \|\psi\|$ (specifically $\|\psi\| = 2$ gives
$\|\ket{\psi}\bra{\psi}\|_{HS} = 4$). -/
theorem hsNorm_ketBra_self_ne_norm_counterexample :
    ∃ ψ : EuclideanSpace ℂ (Fin 2), ψ ≠ 0 ∧ ‖ketBra ψ.ofLp ψ.ofLp‖ ≠ ‖ψ‖ := by
  let ψ : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • EuclideanSpace.single 0 1
  have hnorm : ‖ψ‖ = 2 := by simp [ψ, norm_smul]
  refine ⟨ψ, fun h0 ↦ by simp [h0] at hnorm, ?_⟩
  rw [hsNorm_ketBra_self, hnorm]; norm_num

/-- Riesz representation on $(\mathbb{M}_N(\mathbb{C}), \langle\cdot,\cdot\rangle_{HS})$: every
complex linear functional $\varpi : \mathbb{M}_N(\mathbb{C}) \to \mathbb{C}$ is uniquely
represented as $\varpi(A) = \langle \rho, A \rangle_{HS}$. -/
theorem existsUnique_hsInner_eq (ϖ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, ∀ A : Matrix (Fin N) (Fin N) ℂ, ϖ A = hsInner ρ A := by
  let ρ₀ : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.of fun i j : Fin N ↦ star (ϖ (Matrix.single i j (1 : ℂ)))
  have hrep (A : Matrix (Fin N) (Fin N) ℂ) : ϖ A = hsInner ρ₀ A := by
    conv_lhs => rw [eq_sum_single A]; simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_comm, hsInner_def, Matrix.trace]
    simp only [ρ₀, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.of_apply, star_star]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine ⟨ρ₀, hrep, fun ρ₁ hρ₁ ↦ ?_⟩
  have hdiff : hsInner (ρ₁ - ρ₀) (ρ₁ - ρ₀) = 0 := by
    simp only [hsInner_def, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]
    rw [← hsInner_def ρ₁, ← hsInner_def ρ₀, ← hρ₁ (ρ₁ - ρ₀), ← hrep (ρ₁ - ρ₀), sub_self]
  rwa [hsInner_eq_frobenius_inner, inner_self_eq_zero, sub_eq_zero] at hdiff

/-! ### 3. States and density matrices on $\mathbb{M}_N(\mathbb{C})$ -/

/-- Spectral characterization of density matrices: $\rho \in \mathbb{M}_N(\mathbb{C})$ satisfies
`ρ.IsDensityMatrix` iff $\rho$ is Hermitian, all eigenvalues are nonnegative, and
$\mathrm{tr}(\rho) = 1$. -/
theorem isDensityMatrix_iff_isHermitian_eigenvalues_nonneg_trace_one
    (ρ : Matrix (Fin N) (Fin N) ℂ) :
    ρ.IsDensityMatrix ↔
      ∃ hρ : ρ.IsHermitian, (∀ i : Fin N, 0 ≤ hρ.eigenvalues i) ∧ ρ.trace = 1 := by
  refine ⟨fun h ↦ ⟨h.isHermitian, fun i ↦ h.posSemidef.eigenvalues_nonneg i, h.trace⟩, ?_⟩
  rintro ⟨hρ, heig, htr⟩
  exact Matrix.isDensityMatrix_iff.mpr ⟨hρ.posSemidef_iff_eigenvalues_nonneg.mpr heig, htr⟩

/-- Equivalence between matrix density matrices `ρ.IsDensityMatrix` and Hilbert-space density
operators `QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin ρ)`. -/
theorem isDensityMatrix_iff_isDensityOperator (ρ : Matrix (Fin N) (Fin N) ℂ) :
    ρ.IsDensityMatrix ↔ QuantumInformation.IsDensityOperator (Matrix.toEuclideanLin ρ) := by
  rw [Matrix.isDensityMatrix_iff, QuantumInformation.isDensityOperator_iff,
    Matrix.isPositive_toEuclideanLin_iff, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq]

/-- The trace functional $A \mapsto \mathrm{tr}(\rho A)$ on $\mathbb{M}_N(\mathbb{C})$
associated with a matrix $\rho \in \mathbb{M}_N(\mathbb{C})$. -/
def traceMulLinear (ρ : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ where
  toFun A := (ρ * A).trace
  map_add' A B := by simp [mul_add]
  map_smul' c A := by simp

@[simp]
lemma traceMulLinear_apply (ρ A : Matrix (Fin N) (Fin N) ℂ) :
    traceMulLinear ρ A = (ρ * A).trace := by rfl

lemma toEuclideanLin_mul_eq (A B : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A * Matrix.toEuclideanLin B := by
  ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- Every density matrix $\rho \in \mathbb{M}_N(\mathbb{C})$ induces an algebraic state
$A \mapsto \mathrm{tr}(\rho A)$ on $\mathbb{M}_N(\mathbb{C})$. -/
theorem isAlgebraicState_traceMulLinear {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    IsAlgebraicState (traceMulLinear ρ) := by
  refine ⟨fun A ↦ ?_, by simp [hρ.trace]⟩
  rw [traceMulLinear_apply, Matrix.star_eq_conjTranspose,
    ← Matrix.trace_toLin_eq (ρ * (Aᴴ * A)) (EuclideanSpace.basisFun (Fin N) ℂ).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_mul_eq]
  exact QuantumInformation.trace_mul_nonneg_of_isPositive
    (Matrix.isPositive_toEuclideanLin_iff.mpr hρ.posSemidef)
    (Matrix.isPositive_toEuclideanLin_iff.mpr (Matrix.posSemidef_conjTranspose_mul_self A))

private lemma trace_mul_single_eq (ρ : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) (c : ℂ) :
    (ρ * Matrix.single i j c).trace = ρ j i * c := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single j (fun r _ hr ↦ by simp [hr.symm]) (by simp),
    Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk.symm]) (by simp)]; simp

private lemma isHermitian_of_trace_mul_conjTranspose_mul_nonneg (ρ : Matrix (Fin N) (Fin N) ℂ)
    (hpos : ∀ A : Matrix (Fin N) (Fin N) ℂ, 0 ≤ (ρ * (Aᴴ * A)).trace) : ρ.IsHermitian := by
  have him_zero (B : Matrix (Fin N) (Fin N) ℂ) : (ρ * (B + Bᴴ)).trace.im = 0 := by
    have hid : (2 : ℂ) • (B + Bᴴ) = (1 + B)ᴴ * (1 + B) - (1 - B)ᴴ * (1 - B) := by
      ext i j; simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, Matrix.add_apply,
        Matrix.sub_apply, smul_eq_mul]; ring
    have hsub : (ρ * ((2 : ℂ) • (B + Bᴴ))).trace.im = 0 := by
      rw [hid, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_im,
        (Complex.nonneg_iff.mp (hpos (1 + B))).2.symm,
        (Complex.nonneg_iff.mp (hpos (1 - B))).2.symm, sub_zero]
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im] at hsub; simpa using hsub
  have him_entry (i j : Fin N) (c : ℂ) : (ρ j i * c + ρ i j * star c).im = 0 := by
    have h := him_zero (Matrix.single i j c)
    have hsingleH : (Matrix.single i j c)ᴴ = Matrix.single j i (star c) := by
      ext r s; by_cases hr : j = r <;> by_cases hs : i = s <;>
        simp [Matrix.conjTranspose_apply, hr, hs]
    rwa [Matrix.mul_add, Matrix.trace_add, hsingleH, trace_mul_single_eq, trace_mul_single_eq] at h
  ext i j
  have him1 := him_entry i j 1
  have himI := him_entry i j Complex.I
  simp only [mul_one, star_one, Complex.add_im] at him1
  simp only [Complex.star_def, Complex.conj_I, Complex.add_im, Complex.mul_im] at himI
  simp at himI; rw [Matrix.conjTranspose_apply, Complex.star_def]
  exact Complex.ext (by rw [Complex.conj_re]; linarith) (by rw [Complex.conj_im]; linarith)

private lemma trace_mul_ketBra_self (ρ : Matrix (Fin N) (Fin N) ℂ) (x : Fin N → ℂ) :
    (ρ * ketBra x x).trace = star x ⬝ᵥ (ρ *ᵥ x) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, ketBra_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Correspondence between algebraic states and density matrices: every algebraic state $\varphi$
on $\mathbb{M}_N(\mathbb{C})$ has a unique density matrix $\rho \in \mathbb{M}_N(\mathbb{C})$
such that $\varphi(A) = \mathrm{tr}(\rho A)$ for all $A \in \mathbb{M}_N(\mathbb{C})$. -/
theorem state_density_matrix (φ : Matrix (Fin N) (Fin N) ℂ →ₗ[ℂ] ℂ) (hφ : IsAlgebraicState φ) :
    ∃! ρ : Matrix (Fin N) (Fin N) ℂ, (∀ A, φ A = (ρ * A).trace) ∧ ρ.IsDensityMatrix := by
  obtain ⟨σ, hσ, hσ_uniq⟩ := existsUnique_hsInner_eq φ
  let ρ : Matrix (Fin N) (Fin N) ℂ := σᴴ
  have hrep (A : Matrix (Fin N) (Fin N) ℂ) : φ A = (ρ * A).trace := by rw [hσ A, hsInner_def]
  have hpos (A : Matrix (Fin N) (Fin N) ℂ) : 0 ≤ (ρ * (Aᴴ * A)).trace := by
    rw [← hrep (Aᴴ * A), ← Matrix.star_eq_conjTranspose]; exact hφ.1 A
  have hpsd : ρ.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (isHermitian_of_trace_mul_conjTranspose_mul_nonneg ρ hpos) fun x ↦ ?_
    rcases N with _ | n
    · simp [Subsingleton.elim x 0]
    · let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := ketBra (Pi.single (0 : Fin (n + 1)) 1) x
      have hAA : Aᴴ * A = ketBra x x := by
        simp only [A, ketBra_conjTranspose, ketBra_mul_ketBra]
        rw [show star (Pi.single (0 : Fin (n + 1)) (1 : ℂ)) ⬝ᵥ
          Pi.single (0 : Fin (n + 1)) (1 : ℂ) = 1 by simp [dotProduct, Pi.single_apply], one_smul]
      rw [← trace_mul_ketBra_self, ← hAA]; exact hpos A
  refine ⟨ρ, ⟨hrep, Matrix.isDensityMatrix_iff.mpr
    ⟨hpsd, by rw [← Matrix.mul_one ρ, ← hrep 1, hφ.2]⟩⟩, fun ρ₁ ⟨hρ₁, _⟩ ↦ ?_⟩
  have hconj : ρ₁ᴴ = σ := hσ_uniq ρ₁ᴴ fun A ↦ by
    rw [hρ₁ A, hsInner_def, Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.conjTranspose_conjTranspose ρ₁, hconj]

/-- The set $\mathcal{M}_r(\mathbb{M}_N(\mathbb{C}))$ of $N \times N$ matrices of rank $r$. -/
def fixedRankSet (N r : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) := {A | A.rank = r}

@[simp]
lemma mem_fixedRankSet_iff {A : Matrix (Fin N) (Fin N) ℂ} {r : ℕ} :
    A ∈ fixedRankSet N r ↔ A.rank = r := by exact Iff.rfl

/-- The set $\mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$ of $N \times N$ density matrices
of rank $r$. -/
def densityMatrixOfRank (N r : ℕ) : Set (Matrix (Fin N) (Fin N) ℂ) :=
  {ρ | ρ.IsDensityMatrix ∧ ρ.rank = r}

@[simp]
lemma mem_densityMatrixOfRank_iff {ρ : Matrix (Fin N) (Fin N) ℂ} {r : ℕ} :
    ρ ∈ densityMatrixOfRank N r ↔ ρ.IsDensityMatrix ∧ ρ.rank = r := by exact Iff.rfl

private lemma one_le_rank_of_ne_zero {A : Matrix (Fin N) (Fin N) ℂ} (hA : A ≠ 0) : 1 ≤ A.rank := by
  by_contra hlt
  have hrk : A.rank = 0 := by omega
  rw [Matrix.rank, Submodule.finrank_eq_zero] at hrk
  apply hA; ext i j
  have hv : A *ᵥ Pi.single j (1 : ℂ) = 0 := by
    have hmem : A.mulVecLin (Pi.single j (1 : ℂ)) ∈ LinearMap.range A.mulVecLin :=
      LinearMap.mem_range_self _ _
    rwa [hrk, Submodule.mem_bot] at hmem
  simpa [Matrix.mulVec_single_one] using congrFun hv i

/-- Rank-one characterization: $A \in \mathcal{M}_1(\mathbb{M}_N(\mathbb{C}))$ if and only if
$A = \lambda \ket{\psi}\bra{\varphi}$ for nonzero vectors $\psi, \varphi \in \mathbb{C}^N$ and
$\lambda \in \mathbb{C} \setminus \{0\}$. -/
theorem mem_fixedRankSet_one_iff (A : Matrix (Fin N) (Fin N) ℂ) :
    A ∈ fixedRankSet N 1 ↔
      ∃ (ψ φ : Fin N → ℂ) (c : ℂ), ψ ≠ 0 ∧ φ ≠ 0 ∧ c ≠ 0 ∧ A = c • ketBra ψ φ := by
  rw [mem_fixedRankSet_iff]
  constructor
  · intro hrk
    obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_fin_rank A
    let L₁ := L.submatrix id (finCongr hrk.symm)
    let R₁ := R.submatrix (finCongr hrk.symm) id
    have hLR₁ : A = L₁ * R₁ := by
      rw [hLR]; ext i j; simp only [L₁, R₁, Matrix.mul_apply, Matrix.submatrix_apply, id_eq]
      exact (Equiv.sum_comp (finCongr hrk.symm) fun k ↦ L i k * R k j).symm
    have hA_eq : A = (1 : ℂ) • ketBra (fun i ↦ L₁ i 0) (fun j ↦ star (R₁ 0 j)) := by
      rw [one_smul, hLR₁]; ext i j; simp [ketBra_apply, Matrix.mul_apply]
    have hne {χ : Fin N → ℂ} (himp : χ = 0 → A = 0) : χ ≠ 0 := fun h0 ↦ by
      have hz := himp h0; rw [hz, Matrix.rank_zero] at hrk; exact zero_ne_one hrk
    exact ⟨_, _, 1, hne (fun h0 ↦ by rw [hA_eq, h0]; ext i j; simp [ketBra_apply]),
      hne (fun h0 ↦ by rw [hA_eq, h0]; ext i j; simp [ketBra_apply]), one_ne_zero, hA_eq⟩
  · rintro ⟨ψ, φ, c, hψ, hφ, hc, rfl⟩
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := And.intro (Function.ne_iff.mp hψ) (Function.ne_iff.mp hφ)
    have hne : c • ketBra ψ φ ≠ 0 := fun h0 ↦ by
      have hij := congrFun (congrFun h0 i) j
      simp only [Matrix.smul_apply, ketBra_apply, smul_eq_mul, Matrix.zero_apply,
        mul_eq_zero, star_eq_zero] at hij
      rcases hij with rfl | h0 | h0
      exacts [hc rfl, hi h0, hj h0]
    refine le_antisymm ?_ (one_le_rank_of_ne_zero hne)
    rw [Matrix.rank_le_iff_exists_eq_mul _ 1]
    exact ⟨Matrix.of (fun r _ ↦ c * ψ r), Matrix.of (fun _ s ↦ star (φ s)),
      by ext r s; simp [Matrix.mul_apply, ketBra_apply, mul_assoc]⟩

lemma one_le_rank_of_isDensityMatrix {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix) :
    1 ≤ ρ.rank := by
  refine one_le_rank_of_ne_zero fun h0 ↦ ?_
  have htr := hρ.trace; rw [h0, Matrix.trace_zero] at htr; exact zero_ne_one htr

/-- Rank stratification
$\mathbb{M}_N(\mathbb{C}) = \bigcup_{r=0}^N \mathcal{M}_r(\mathbb{M}_N(\mathbb{C}))$. -/
theorem iUnion_fixedRankSet (N : ℕ) :
    (⋃ r ∈ Finset.range (N + 1), fixedRankSet N r) = Set.univ := by
  ext A; simp only [Set.mem_iUnion, mem_fixedRankSet_iff, Finset.mem_range,
    Nat.lt_succ_iff, Set.mem_univ, iff_true]
  exact ⟨A.rank, by simpa using A.rank_le_card_width, rfl⟩

/-- Rank stratification
$\mathcal{S}(\mathbb{M}_N(\mathbb{C})) =
\bigcup_{r=1}^N \mathcal{S}_r(\mathbb{M}_N(\mathbb{C}))$. -/
theorem iUnion_densityMatrixOfRank (N : ℕ) :
    (⋃ r ∈ Finset.Icc 1 N, densityMatrixOfRank N r) = {ρ | ρ.IsDensityMatrix} := by
  ext ρ; simp only [Set.mem_iUnion, mem_densityMatrixOfRank_iff, Set.mem_ofPred_eq, Finset.mem_Icc]
  exact ⟨fun ⟨_, _, hρ, _⟩ ↦ hρ, fun hρ ↦
    ⟨ρ.rank, ⟨one_le_rank_of_isDensityMatrix hρ, by simpa using ρ.rank_le_card_width⟩, hρ, rfl⟩⟩

/-! ### 4. Spectral theorem, pure states, and extremal points -/

private lemma unitary_mul_conjTranspose (U : Matrix.unitaryGroup (Fin N) ℂ) : U.1 * U.1ᴴ = 1 :=
  Unitary.mul_star_self_of_mem U.2

private lemma unitary_conjTranspose_mul (U : Matrix.unitaryGroup (Fin N) ℂ) : U.1ᴴ * U.1 = 1 :=
  Unitary.star_mul_self_of_mem U.2

/-- Spectral projection $P_x$ of a Hermitian matrix $A \in \mathbb{M}_N(\mathbb{C})$ onto the
eigenspace $\ker(A - x I_N)$ corresponding to $x \in \mathbb{R}$. -/
noncomputable def spectralProj {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (x : ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = x),
    ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp

lemma spectralProj_def {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (x : ℝ) :
    spectralProj hA x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = x),
        ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp := by rfl

lemma sum_image_filter_eigenvalues {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    {M : Type*} [AddCommMonoid M] (g : ℝ → Fin N → M) :
    (∑ x ∈ Finset.univ.image hA.eigenvalues,
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = x), g x i) =
    ∑ i : Fin N, g (hA.eigenvalues i) i := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image hA.eigenvalues)
    (fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (fun i ↦ g (hA.eigenvalues i) i)]
  exact Finset.sum_congr rfl fun x _ ↦
    Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]

private lemma toEuclideanLin_sub_smul_one (A : Matrix (Fin N) (Fin N) ℂ) (c : ℂ)
    (w : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (A - c • 1) w = Matrix.toEuclideanLin A w - c • w := by
  ext r; simp [Matrix.toLpLin_apply]

lemma eq_symm_toEuclideanLin_starProjection (M : Matrix (Fin N) (Fin N) ℂ)
    (K : Submodule ℂ (EuclideanSpace ℂ (Fin N)))
    (hmem : ∀ v : EuclideanSpace ℂ (Fin N), Matrix.toEuclideanLin M v ∈ K)
    (horth : ∀ v : EuclideanSpace ℂ (Fin N), ∀ w ∈ K, ⟪v - Matrix.toEuclideanLin M v, w⟫_ℂ = 0) :
    M = Matrix.toEuclideanLin.symm (Submodule.starProjection K).toLinearMap := by
  apply Matrix.toEuclideanLin.injective; rw [LinearEquiv.apply_symm_apply]; ext v : 1
  exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem v) (horth v)).symm

private lemma toEuclideanLin_ketBra (u v w : EuclideanSpace ℂ (Fin N)) :
    Matrix.toEuclideanLin (ketBra u.ofLp v.ofLp) w = ⟪v, w⟫_ℂ • u := by
  apply WithLp.ofLp_injective 2
  rw [Matrix.toLpLin_apply, ketBra_mulVec, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct]
  rfl

private lemma toEuclideanLin_spectralProj_eigenvector {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) (j : Fin N) :
    Matrix.toEuclideanLin (spectralProj hA x) (hA.eigenvectorBasis j) =
      if hA.eigenvalues j = x then hA.eigenvectorBasis j else 0 := by
  have hvec : Matrix.toEuclideanLin (spectralProj hA x) (hA.eigenvectorBasis j) =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = x),
        (if i = j then (1 : ℂ) else 0) • hA.eigenvectorBasis i := by
    rw [spectralProj_def, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toEuclideanLin_ketBra, hA.eigenvectorBasis.inner_eq_ite i j]
  rw [hvec]
  by_cases hj : hA.eigenvalues j = x
  · simp only [hj, ite_true]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij])
      (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) h)]; simp
  · simp only [hj, ite_false]
    exact Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ≠ j from fun h ↦ hj (h ▸ (Finset.mem_filter.mp hi).2)]

/-- Basis-independent characterization of `spectralProj`:
`Matrix.toEuclideanLin (spectralProj hA x)` is the orthogonal projection onto $\ker(A - x I_N)$. -/
theorem spectralProj_eq_starProjection {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x : ℝ) :
    spectralProj hA x =
      Matrix.toEuclideanLin.symm
        (Submodule.starProjection
          (LinearMap.ker (Matrix.toEuclideanLin (A - (x : ℂ) • 1)))).toLinearMap := by
  let K := LinearMap.ker (Matrix.toEuclideanLin (A - (x : ℂ) • 1))
  have heig (j : Fin N) : Matrix.toEuclideanLin A (hA.eigenvectorBasis j) =
      (hA.eigenvalues j : ℂ) • hA.eigenvectorBasis j := by
    ext r; simpa [Matrix.toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
      congrFun (hA.mulVec_eigenvectorBasis j) r
  refine eq_symm_toEuclideanLin_starProjection _ K (fun v ↦ ?_) (fun v w hw ↦ ?_)
  · rw [← hA.eigenvectorBasis.sum_repr' v, map_sum]
    refine Submodule.sum_mem K fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_spectralProj_eigenvector]
    split_ifs with hj
    · exact K.smul_mem _
        (by rw [LinearMap.mem_ker, toEuclideanLin_sub_smul_one, heig j, hj, sub_self])
    · simp
  · rw [LinearMap.mem_ker, toEuclideanLin_sub_smul_one, sub_eq_zero] at hw
    rw [← hA.eigenvectorBasis.sum_repr' v, map_sum, ← Finset.sum_sub_distrib, sum_inner]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, toEuclideanLin_spectralProj_eigenvector, ← smul_sub, inner_smul_left]
    split_ifs with hj
    · simp
    · rw [sub_zero]
      have hsymm := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA) (hA.eigenvectorBasis j) w
      rw [heig j, hw, inner_smul_left, inner_smul_right, Complex.conj_ofReal] at hsymm
      have hdiff : ((hA.eigenvalues j - x : ℝ) : ℂ) * ⟪hA.eigenvectorBasis j, w⟫_ℂ = 0 := by
        push_cast; linear_combination hsymm
      rw [(mul_eq_zero.mp hdiff).resolve_left
        (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hj)), mul_zero]

private lemma eigenvectorUnitary_mul_diagonal_mul_conjTranspose
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (d : Fin N → ℂ) :
    hA.eigenvectorUnitary.1 * Matrix.diagonal d * hA.eigenvectorUnitary.1ᴴ =
      ∑ i : Fin N, d i • ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp := by
  ext r c; rw [Matrix.sum_apply]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
    Matrix.IsHermitian.eigenvectorUnitary_apply, Matrix.smul_apply, ketBra_apply, smul_eq_mul,
    Complex.star_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]; simp only [ite_true]; ring

lemma spectralProj_eq_eigenvectorUnitary_mul_diagonal {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) :
    spectralProj hA x = hA.eigenvectorUnitary.1 *
      Matrix.diagonal (fun i : Fin N ↦ if hA.eigenvalues i = x then (1 : ℂ) else 0) *
      hA.eigenvectorUnitary.1ᴴ := by
  rw [eigenvectorUnitary_mul_diagonal_mul_conjTranspose]
  simp only [spectralProj_def, Finset.sum_filter, ite_smul, one_smul, zero_smul]

lemma rank_spectralProj {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (x : ℝ) :
    (spectralProj hA x).rank =
      (Finset.univ.filter (fun i : Fin N ↦ hA.eigenvalues i = x)).card := by
  rw [spectralProj_eq_eigenvectorUnitary_mul_diagonal]
  have hu1 : IsUnit hA.eigenvectorUnitary.1.det :=
    Matrix.isUnit_det_of_left_inverse (unitary_conjTranspose_mul hA.eigenvectorUnitary)
  have hu2 : IsUnit hA.eigenvectorUnitary.1ᴴ.det := by rw [Matrix.det_conjTranspose]; exact hu1.star
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu2,
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ hu1, Matrix.rank_diagonal]
  simp [Fintype.card_subtype]

lemma spectralProj_isHermitian {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (x : ℝ) :
    (spectralProj hA x).IsHermitian := by
  rw [Matrix.IsHermitian, spectralProj_def, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ ↦ ketBra_conjTranspose _ _

lemma spectralProj_posSemidef {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) (x : ℝ) :
    (spectralProj hA x).PosSemidef := by
  rw [spectralProj_eq_eigenvectorUnitary_mul_diagonal]
  exact (Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> simp).mul_mul_conjTranspose_same _

lemma spectralProj_mul_spectralProj {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (x y : ℝ) :
    spectralProj hA x * spectralProj hA y = if x = y then spectralProj hA x else 0 := by
  simp only [spectralProj_def, Finset.sum_mul, Finset.mul_sum, ketBra_mul_ketBra, dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct, hA.eigenvectorBasis.inner_eq_ite]
  by_cases hxy : x = y
  · subst hxy; simp only [ite_true]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun h ↦ absurd hi h)]; simp
  · simp only [hxy, ite_false]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hxy ((Finset.mem_filter.mp hj).2.symm.trans
      (h ▸ (Finset.mem_filter.mp hi).2))
    simp [hji]

lemma sum_spectralProj_eq_one {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∑ x ∈ Finset.univ.image hA.eigenvalues, spectralProj hA x = 1 := by
  simp_rw [spectralProj_def]
  rw [sum_image_filter_eigenvalues hA
    (fun _ i ↦ ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp)]
  have hdiag := eigenvectorUnitary_mul_diagonal_mul_conjTranspose hA (fun _ ↦ (1 : ℂ))
  simp only [one_smul, Matrix.diagonal_one, Matrix.mul_one] at hdiag
  rw [← hdiag]; exact unitary_mul_conjTranspose hA.eigenvectorUnitary

lemma eq_sum_ketBra_eigenvectorBasis {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A = ∑ i : Fin N, (hA.eigenvalues i : ℂ) •
      ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp := by
  conv_lhs => rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
  exact eigenvectorUnitary_mul_diagonal_mul_conjTranspose hA (RCLike.ofReal ∘ hA.eigenvalues)

lemma eq_sum_spectralProj {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A = ∑ x ∈ Finset.univ.image hA.eigenvalues, (x : ℂ) • spectralProj hA x := by
  simp_rw [spectralProj_def, Finset.smul_sum]
  rw [sum_image_filter_eigenvalues hA
    (fun x i ↦ (x : ℂ) • ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp),
    ← eq_sum_ketBra_eigenvectorBasis hA]

lemma rank_eq_sum_rank_spectralProj {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    A.rank = ∑ x ∈ (Finset.univ.image hA.eigenvalues).erase 0, (spectralProj hA x).rank := by
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_eq_sum_card_fiberwise (f := hA.eigenvalues)
      (t := (Finset.univ.image hA.eigenvalues).erase 0) fun i hi ↦ by
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr
          ⟨hi, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [rank_spectralProj]; congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ (Finset.mem_erase.mp hx).1, h⟩⟩

/-- **Spectral Theorem** for Hermitian matrices: any Hermitian matrix
$A \in \mathbb{M}_N(\mathbb{C})$ admits a unitary diagonalization $A = U D U^{\star}$, a rank-one
eigenvector expansion $A = \sum_{i=1}^N \lambda_i \ket{u_i}\bra{u_i}$, a spectral projection
decomposition $A = \sum_{\lambda \in \sigma(A)} \lambda P_\lambda$, and the rank characterization
$\mathrm{rank}(A) = r \iff r = \sum_{\lambda \in \sigma(A) \setminus \{0\}}
\mathrm{rank}(P_\lambda)$. -/
theorem svd_spectral_theorem {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∃ (U : Matrix.unitaryGroup (Fin N) ℂ) (D : Matrix (Fin N) (Fin N) ℂ),
      D = Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) ∧
      A = U.1 * D * U.1ᴴ ∧
      A = ∑ i : Fin N, (hA.eigenvalues i : ℂ) •
        ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp ∧
      A = ∑ x ∈ Finset.univ.image hA.eigenvalues, (x : ℂ) • spectralProj hA x ∧
      (∀ r : ℕ, A.rank = r ↔
        r = ∑ x ∈ (Finset.univ.image hA.eigenvalues).erase 0, (spectralProj hA x).rank) := by
  refine ⟨hA.eigenvectorUnitary, Matrix.diagonal (fun i ↦ (hA.eigenvalues i : ℂ)), rfl,
    by conv_lhs => rw [hA.spectral_theorem]
       rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]; rfl,
    eq_sum_ketBra_eigenvectorBasis hA, eq_sum_spectralProj hA,
    fun r ↦ by rw [rank_eq_sum_rank_spectralProj hA, eq_comm]⟩

/-- A rank-one matrix $A \in \mathcal{M}_1(\mathbb{M}_N(\mathbb{C}))$ is Hermitian if and only if
$A = \lambda \ket{\psi}\bra{\psi}$ for some unit vector $\psi \in \mathbb{H}_N$ and nonzero real
scalar $\lambda \in \mathbb{R} \setminus \{0\}$. -/
theorem isHermitian_rank_one_iff (A : Matrix (Fin N) (Fin N) ℂ) :
    (A ∈ fixedRankSet N 1 ∧ A.IsHermitian) ↔
      ∃ (ψ : EuclideanSpace ℂ (Fin N)) (c : ℝ),
        ‖ψ‖ = 1 ∧ c ≠ 0 ∧ A = (c : ℂ) • ketBra ψ.ofLp ψ.ofLp := by
  rw [mem_fixedRankSet_iff]
  constructor
  · rintro ⟨hrk, hA⟩
    rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff] at hrk
    obtain ⟨⟨i₀, hi₀⟩, huniq⟩ := hrk
    refine ⟨hA.eigenvectorBasis i₀, hA.eigenvalues i₀,
      hA.eigenvectorBasis.orthonormal.1 i₀, hi₀, ?_⟩
    conv_lhs => rw [eq_sum_ketBra_eigenvectorBasis hA]
    refine Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ ?_) (by simp)
    have h0 : hA.eigenvalues i = 0 :=
      by_contra fun hne ↦ hii₀ (congrArg Subtype.val (huniq ⟨i, hne⟩))
    simp [h0]
  · rintro ⟨ψ, c, hψ, hc, rfl⟩
    refine ⟨(mem_fixedRankSet_one_iff _).mpr ⟨ψ.ofLp, ψ.ofLp, (c : ℂ),
      fun h0 ↦ by have h := WithLp.ofLp_injective 2 h0; simp [h] at hψ,
      fun h0 ↦ by have h := WithLp.ofLp_injective 2 h0; simp [h] at hψ,
      Complex.ofReal_ne_zero.mpr hc, rfl⟩, ?_⟩
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, ketBra_conjTranspose]

/-- Characterization of pure states: $\rho \in \mathcal{S}_1(\mathbb{M}_N(\mathbb{C}))$ if and
only if $\rho = \ket{\psi}\bra{\psi}$ for a unit vector $\psi \in \mathbb{H}_N$. -/
theorem pure_state_iff (ρ : Matrix (Fin N) (Fin N) ℂ) :
    ρ ∈ densityMatrixOfRank N 1 ↔
      ∃ ψ : EuclideanSpace ℂ (Fin N), ‖ψ‖ = 1 ∧ ρ = ketBra ψ.ofLp ψ.ofLp := by
  rw [mem_densityMatrixOfRank_iff]
  constructor
  · rintro ⟨hρ, hrk⟩
    obtain ⟨ψ, c, hψ, _, rfl⟩ := (isHermitian_rank_one_iff ρ).mp ⟨hrk, hρ.isHermitian⟩
    have htr : ((c : ℂ) • ketBra ψ.ofLp ψ.ofLp).trace = 1 := hρ.trace
    rw [Matrix.trace_smul, smul_eq_mul, trace_ketBra_euclidean, inner_self_eq_norm_sq_to_K,
      hψ] at htr
    exact ⟨ψ, hψ, by rw [show (c : ℂ) = 1 by simpa using htr, one_smul]⟩
  · rintro ⟨ψ, hψ, rfl⟩
    exact ⟨Matrix.isDensityMatrix_iff.mpr ⟨posSemidef_ketBra_self ψ.ofLp,
        by rw [trace_ketBra_euclidean, inner_self_eq_norm_sq_to_K, hψ]; simp⟩,
      ((isHermitian_rank_one_iff _).mpr ⟨ψ, 1, hψ, one_ne_zero, by simp⟩).1⟩

private lemma sum_eigenvalues_of_isDensityMatrix {σ : Matrix (Fin N) (Fin N) ℂ}
    (hσ : σ.IsDensityMatrix) : ∑ i : Fin N, hσ.isHermitian.eigenvalues i = 1 := by
  have htr := hσ.isHermitian.trace_eq_sum_eigenvalues
  rw [hσ.trace] at htr
  simpa using congrArg RCLike.re htr.symm

/-- Every density matrix $\sigma \in \mathcal{S}(\mathbb{M}_N(\mathbb{C}))$ has Hilbert--Schmidt
norm at most $1$: $\|\sigma\|_{HS} \le 1$. -/
lemma hsNorm_le_one_of_isDensityMatrix {σ : Matrix (Fin N) (Fin N) ℂ} (hσ : σ.IsDensityMatrix) :
    ‖σ‖ ≤ 1 := by
  let hH := hσ.isHermitian
  have hsum_eig : ∑ i : Fin N, hH.eigenvalues i = 1 := sum_eigenvalues_of_isDensityMatrix hσ
  have hsq_eq : ‖σ‖ ^ 2 = ∑ i : Fin N, (hH.eigenvalues i) ^ 2 := by
    have hC : ((‖σ‖ ^ 2 : ℝ) : ℂ) = ∑ i : Fin N, ((hH.eigenvalues i ^ 2 : ℝ) : ℂ) := by
      have hnormC : ((‖σ‖ ^ 2 : ℝ) : ℂ) = (σ * σ).trace := by
        calc ((‖σ‖ ^ 2 : ℝ) : ℂ) = ⟪σ, σ⟫_ℂ := by simp
          _ = (σᴴ * σ).trace := Matrix.frobenius_inner_eq_trace_conjTranspose_mul σ σ
          _ = (σ * σ).trace := by rw [hH.eq]
      let U := hH.eigenvectorUnitary
      let d := hH.eigenvalues
      have hspec : σ = U.1 * Matrix.diagonal (fun i ↦ (d i : ℂ)) * U.1ᴴ := by
        conv_lhs => rw [hH.spectral_theorem]
        rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]; rfl
      have hmul : σ * σ = U.1 * Matrix.diagonal (fun i ↦ ((d i ^ 2 : ℝ) : ℂ)) * U.1ᴴ := by
        conv_lhs => rw [hspec]
        simp only [Matrix.mul_assoc]; congr 1
        rw [← Matrix.mul_assoc U.1ᴴ, unitary_conjTranspose_mul U, Matrix.one_mul,
          ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
        congr 1; ext i; push_cast; ring
      rw [hnormC, hmul, Matrix.trace_mul_cycle, unitary_conjTranspose_mul U,
        Matrix.one_mul, Matrix.trace_diagonal]
    exact Complex.ofReal_injective (by simpa using hC)
  have hsq_le : ‖σ‖ ^ 2 ≤ 1 := by
    rw [hsq_eq, ← hsum_eig]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hnonneg : 0 ≤ hH.eigenvalues i := hσ.posSemidef.eigenvalues_nonneg i
    have hle1 : hH.eigenvalues i ≤ 1 := by
      rw [← hsum_eig]
      exact Finset.single_le_sum (fun j _ ↦ hσ.posSemidef.eigenvalues_nonneg j) (Finset.mem_univ i)
    nlinarith
  nlinarith [norm_nonneg σ]

/-- The extremal points of the convex set $\mathcal{S}(\mathbb{M}_N(\mathbb{C}))$ of density
matrices are precisely the rank-one density matrices (pure states)
$\mathcal{S}_1(\mathbb{M}_N(\mathbb{C}))$. -/
theorem extremePoints_isDensityMatrix_eq_densityMatrixOfRank_one (N : ℕ) :
    Set.extremePoints ℝ {ρ : Matrix (Fin N) (Fin N) ℂ | ρ.IsDensityMatrix} =
      densityMatrixOfRank N 1 := by
  ext ρ
  rw [mem_extremePoints_iff_left, mem_densityMatrixOfRank_iff]
  constructor
  · rintro ⟨hρ, hext⟩
    refine ⟨hρ, ?_⟩
    by_contra hrk_ne
    let hH := hρ.isHermitian
    have hcard : 1 < Fintype.card {i : Fin N // hH.eigenvalues i ≠ 0} := by
      have h1 := one_le_rank_of_isDensityMatrix hρ
      rw [← hH.rank_eq_card_non_zero_eigs]; omega
    obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩, hii⟩ := Fintype.one_lt_card_iff.mp hcard
    have hii' : i₀ ≠ i₁ := fun h ↦ hii (Subtype.ext h)
    let p₀ : ℝ := hH.eigenvalues i₀
    have hp₀_pos : 0 < p₀ := lt_of_le_of_ne (hρ.posSemidef.eigenvalues_nonneg i₀) (Ne.symm hi₀)
    have hp₁_pos : 0 < hH.eigenvalues i₁ :=
      lt_of_le_of_ne (hρ.posSemidef.eigenvalues_nonneg i₁) (Ne.symm hi₁)
    have hsum_eig : ∑ i : Fin N, hH.eigenvalues i = 1 := sum_eigenvalues_of_isDensityMatrix hρ
    have herase_sum : ∑ i ∈ Finset.univ.erase i₀, hH.eigenvalues i = 1 - p₀ := by
      have hsplit := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀)
      linarith
    have h1mp₀_pos : 0 < 1 - p₀ := by
      have hi₁_mem : i₁ ∈ Finset.univ.erase i₀ :=
        Finset.mem_erase.mpr ⟨hii'.symm, Finset.mem_univ i₁⟩
      have hle := Finset.single_le_sum (fun j _ ↦ hρ.posSemidef.eigenvalues_nonneg j) hi₁_mem
      linarith
    let P₀ : Matrix (Fin N) (Fin N) ℂ :=
      ketBra (hH.eigenvectorBasis i₀).ofLp (hH.eigenvectorBasis i₀).ofLp
    have hP₀_pure : P₀ ∈ densityMatrixOfRank N 1 :=
      (pure_state_iff P₀).mpr ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.1 i₀, rfl⟩
    let S : Matrix (Fin N) (Fin N) ℂ :=
      ∑ i ∈ Finset.univ.erase i₀,
        (hH.eigenvalues i : ℝ) • ketBra (hH.eigenvectorBasis i).ofLp (hH.eigenvectorBasis i).ofLp
    let σ₂ : Matrix (Fin N) (Fin N) ℂ := (1 - p₀)⁻¹ • S
    have hS_psd : S.PosSemidef :=
      Finset.sum_induction _ Matrix.PosSemidef (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero
        fun i _ ↦ (posSemidef_ketBra_self _).smul (hρ.posSemidef.eigenvalues_nonneg i)
    have htr_i (i : Fin N) :
        (ketBra (hH.eigenvectorBasis i).ofLp (hH.eigenvectorBasis i).ofLp).trace = 1 := by
      rw [trace_ketBra_euclidean, inner_self_eq_norm_sq_to_K, hH.eigenvectorBasis.orthonormal.1]
      simp
    have hσ₂_dm : σ₂.IsDensityMatrix := by
      refine Matrix.isDensityMatrix_iff.mpr ⟨hS_psd.smul (inv_nonneg.mpr h1mp₀_pos.le), ?_⟩
      simp only [σ₂, S, Matrix.trace_smul, Matrix.trace_sum, htr_i, Complex.real_smul, mul_one,
        ← Complex.ofReal_sum, herase_sum]
      rw [← Complex.ofReal_mul, inv_mul_cancel₀ h1mp₀_pos.ne', Complex.ofReal_one]
    have hcomb : p₀ • P₀ + (1 - p₀) • σ₂ = ρ := by
      rw [show (1 - p₀) • σ₂ = S by simp [σ₂, smul_smul, mul_inv_cancel₀ h1mp₀_pos.ne']]
      conv_rhs => rw [eq_sum_ketBra_eigenvectorBasis hH]
      have hsplit := Finset.add_sum_erase Finset.univ
        (fun i : Fin N ↦ (hH.eigenvalues i : ℂ) •
          ketBra (hH.eigenvectorBasis i).ofLp (hH.eigenvectorBasis i).ofLp) (Finset.mem_univ i₀)
      rw [← hsplit]; simp [P₀, S, p₀]
    have hP₀_eq_ρ : P₀ = ρ :=
      hext P₀ (mem_densityMatrixOfRank_iff.mp hP₀_pure).1 σ₂ hσ₂_dm
        ⟨p₀, 1 - p₀, hp₀_pos, h1mp₀_pos, by ring, hcomb⟩
    exact hrk_ne (hP₀_eq_ρ ▸ (mem_densityMatrixOfRank_iff.mp hP₀_pure).2)
  · rintro ⟨hρ, hrk⟩
    obtain ⟨ψ, hψ, rfl⟩ := (pure_state_iff ρ).mp (mem_densityMatrixOfRank_iff.mpr ⟨hρ, hrk⟩)
    let P := ketBra ψ.ofLp ψ.ofLp
    have hnorm_ρ : ‖P‖ = 1 := hsNorm_ketBra_self_of_norm_eq_one hψ
    refine ⟨hρ, fun σ₁ hσ₁ σ₂ hσ₂ ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    change a • σ₁ + b • σ₂ = P at hcomb
    have hnorm₁ : ‖σ₁‖ ≤ 1 := hsNorm_le_one_of_isDensityMatrix hσ₁
    have hnorm₂ : ‖σ₂‖ ≤ 1 := hsNorm_le_one_of_isDensityMatrix hσ₂
    let r₁ : ℝ := (⟪σ₁, P⟫_ℂ).re
    let r₂ : ℝ := (⟪σ₂, P⟫_ℂ).re
    have hr₁ : r₁ ≤ 1 := by
      calc r₁ ≤ ‖⟪σ₁, P⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖σ₁‖ * ‖P‖ := norm_inner_le_norm _ _
        _ ≤ 1 := by rw [hnorm_ρ, mul_one]; exact hnorm₁
    have hr₂ : r₂ ≤ 1 := by
      calc r₂ ≤ ‖⟪σ₂, P⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖σ₂‖ * ‖P‖ := norm_inner_le_norm _ _
        _ ≤ 1 := by rw [hnorm_ρ, mul_one]; exact hnorm₂
    have harb : a * r₁ + b * r₂ = 1 := by
      have htr := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ (Mᴴ * P).trace.re) hcomb
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        star_trivial, star_trivial, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc,
        Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Complex.add_re,
        Complex.real_smul, Complex.real_smul] at htr
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K,
        hnorm_ρ] at htr
      simpa [r₁, r₂] using htr
    have hr₁_eq : r₁ = 1 := by nlinarith
    have hsub_sq : ‖σ₁ - P‖ ^ 2 = 0 := by
      have hns := @norm_sub_sq ℂ _ _ _ _ σ₁ P
      have hns' : ‖σ₁ - P‖ ^ 2 = ‖σ₁‖ ^ 2 - 2 * r₁ + ‖P‖ ^ 2 := by simpa [r₁] using hns
      nlinarith [sq_nonneg ‖σ₁ - P‖, norm_nonneg σ₁]
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsub_sq))

end Papers.arxiv_2503_13388
