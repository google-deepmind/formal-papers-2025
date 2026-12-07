module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2503_13388.AlgebraicProbability

/-!
# Quantum Random Variables, Spectral Events, and Probability Laws

Formalization of Section 2.1.4 (lines 486--623) of Antonio Falcó, Daniela Falcó--Pomares, and
Hermann G. Matthies, *"A mathematical model for a universal digital quantum computer with an
application to the Grover-Rudolph algorithm"* (`arXiv:2503.13388v5`).

All results in this module are proved under standard Lean axioms.

## Main declarations

- **Quantum random variables & spectral events**: `IsQuantumRandomVariable`, `spectralEvent`,
  `spectralEventLt`, `spectralEventGt`, `spectralEvent_mul_spectralEvent`,
  `sum_spectralEvent_eq_one`, `spectralEventLt_add_spectralEvent_add_spectralEventGt`.
- **Quantum probability laws & Born-rule bridge**: `quantumLaw`, `quantumLaw_nonneg`,
  `sum_quantumLaw_eq_one`, `spectralMeasurement`, `isProjectiveMeasurement_spectralMeasurement`,
  `quantumLaw_eq_bornFinsupp`, `quantumLaw_eq_toReal_bornPMF`.
- **Diagonal observables**: `spectralEvent_diagonal_of_injective`,
  `quantumLaw_diagonal_of_injective`, `quantumLaw_ketBra_diagonal_of_injective`.
- **Bernoulli & general laws, unitary invariance**: `bernoulli_quantumLaw_of_ne_zero`,
  `bernoulli_quantumLaw`, `bernoulli_nonunit_counterexample`, `general_quantumLaw`,
  `unitary_invariance_quantumLaw`.

## Source correspondence

`article_v5.tex` (`arXiv:2503.13388v5`), Section 2.1.4
(lines 486--623):
- Definitions of random variables, spectral events, orthogonality, and laws (lines 486--547):
  `IsQuantumRandomVariable`, `spectralEvent`, `spectralEventLt`, `spectralEventGt`,
  `spectralEvent_mul_spectralEvent`, `sum_spectralEvent_eq_one`, `quantumLaw`,
  `quantumLaw_nonneg`, `sum_quantumLaw_eq_one`.
- Bernoulli random variable example (lines 551--575): `bernoulli_quantumLaw_of_ne_zero`,
  `bernoulli_quantumLaw`, `bernoulli_nonunit_counterexample`.
- General random variable example and unitary invariance theorem (lines 577--623):
  `general_quantumLaw`, `unitary_invariance_quantumLaw`.

## Formalization Notes

1. **Bernoulli observable hypotheses** (`arXiv:2503.13388v5`, Sec. 2.1.4, lines 554--575): the
   preprint takes $A = \ket{u}\bra{u} \in \mathcal{M}_1(\mathbb{M}_N(\mathbb{C}))$ without assuming
   $\|u\| = 1$ or $N \ge 2$, writes $\sigma(A) = \{0, 1\}$, and sets
   $P_{\{A = 1\}} = \ket{u}\bra{u} / \|u\|^2$. When $\|u\| \neq 1$, $1 \notin \sigma(A)$ and
   $P_{\{A = 1\}} = 0 \neq \ket{u}\bra{u} / \|u\|^2$ (`bernoulli_nonunit_counterexample`). For
   general $u \neq 0$, the nonzero eigenvalue is $\|u\|^2$ with projection
   $\ket{u}\bra{u} / \|u\|^2$ (`bernoulli_quantumLaw_of_ne_zero`); when $\|u\| = 1$ and $N \ge 2$,
   $\sigma(A) = \{0, 1\}$ (`bernoulli_quantumLaw`).
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2503_13388

variable {N : ℕ}

/-! ### 1. Quantum random variables and spectral events -/

/-- A matrix $A \in \mathbb{M}_N(\mathbb{C})$ is a **quantum random variable** if it is
Hermitian ($A = A^{\star}$). -/
def IsQuantumRandomVariable (A : Matrix (Fin N) (Fin N) ℂ) : Prop := A.IsHermitian

/-- Unfolding characterization of `IsQuantumRandomVariable`. -/
@[simp, grind =]
lemma isQuantumRandomVariable_iff (A : Matrix (Fin N) (Fin N) ℂ) :
    IsQuantumRandomVariable A ↔ A.IsHermitian := by
  exact Iff.rfl

/-- The spectral event $\{A = x\}$ of $A \in \mathbb{M}_N(\mathbb{C})$ at $x \in \mathbb{R}$,
equal to `spectralProj hA x` when $A$ is Hermitian and $0$ otherwise. -/
noncomputable def spectralEvent (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := by
  classical exact if hA : A.IsHermitian then spectralProj hA x else 0

/-- The spectral event $\{A < x\}$ of $A \in \mathbb{M}_N(\mathbb{C})$ at $x \in \mathbb{R}$,
summing the rank-one eigenprojections over eigenvalues strictly less than $x$. -/
noncomputable def spectralEventLt (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := by
  classical exact if hA : A.IsHermitian then
    ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < x),
      ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp else 0

/-- The spectral event $\{A > x\}$ of $A \in \mathbb{M}_N(\mathbb{C})$ at $x \in \mathbb{R}$,
summing the rank-one eigenprojections over eigenvalues strictly greater than $x$. -/
noncomputable def spectralEventGt (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    Matrix (Fin N) (Fin N) ℂ := by
  classical exact if hA : A.IsHermitian then
    ∑ i ∈ Finset.univ.filter (fun i ↦ x < hA.eigenvalues i),
      ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp else 0

/-- Reduction of `spectralEvent A x` to `spectralProj hA x` when $A$ is Hermitian. -/
@[simp]
lemma spectralEvent_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) :
    spectralEvent A x = spectralProj hA x := by
  dsimp only [spectralEvent]; split_ifs; rfl

/-- Vanishing of `spectralEvent A x` when $A$ is not Hermitian. -/
lemma spectralEvent_of_not_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : ¬ A.IsHermitian) (x : ℝ) : spectralEvent A x = 0 := by
  dsimp only [spectralEvent]; split_ifs; rfl

/-- Evaluation of `spectralEventLt A x` when $A$ is Hermitian. -/
@[simp]
lemma spectralEventLt_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) :
    spectralEventLt A x = ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i < x),
      ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp := by
  dsimp only [spectralEventLt]; split_ifs; rfl

/-- Evaluation of `spectralEventGt A x` when $A$ is Hermitian. -/
@[simp]
lemma spectralEventGt_of_isHermitian {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) :
    spectralEventGt A x = ∑ i ∈ Finset.univ.filter (fun i ↦ x < hA.eigenvalues i),
      ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp := by
  dsimp only [spectralEventGt]; split_ifs; rfl

/-- Every spectral event `spectralEvent A x` is Hermitian. -/
lemma spectralEvent_isHermitian (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    (spectralEvent A x).IsHermitian := by
  dsimp only [spectralEvent]; split_ifs with hA
  exacts [spectralProj_isHermitian hA x, Matrix.isHermitian_zero]

/-- Every spectral event `spectralEvent A x` is positive semidefinite. -/
lemma spectralEvent_posSemidef (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    (spectralEvent A x).PosSemidef := by
  dsimp only [spectralEvent]; split_ifs with hA
  exacts [spectralProj_posSemidef hA x, Matrix.PosSemidef.zero]

/-- Every strict sublevel spectral event `spectralEventLt A x` is Hermitian. -/
lemma spectralEventLt_isHermitian (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    (spectralEventLt A x).IsHermitian := by
  dsimp only [spectralEventLt]; split_ifs with hA
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ketBra_conjTranspose _ _
  · exact Matrix.isHermitian_zero

/-- Every strict superlevel spectral event `spectralEventGt A x` is Hermitian. -/
lemma spectralEventGt_isHermitian (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    (spectralEventGt A x).IsHermitian := by
  dsimp only [spectralEventGt]; split_ifs with hA
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ ↦ ketBra_conjTranspose _ _
  · exact Matrix.isHermitian_zero

/-- Vanishing of `spectralEvent A x` outside the real spectrum $\sigma_{\mathbb{R}}(A)$. -/
lemma spectralEvent_eq_zero_of_not_mem_spectrum (A : Matrix (Fin N) (Fin N) ℂ)
    {x : ℝ} (hx : x ∉ spectrum ℝ A) : spectralEvent A x = 0 := by
  by_cases hA : A.IsHermitian
  · rw [spectralEvent_of_isHermitian hA, spectralProj_def]
    rw [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range, not_exists] at hx
    rw [Finset.filter_eq_empty_iff.mpr (fun i _ ↦ hx i), Finset.sum_empty]
  · exact spectralEvent_of_not_isHermitian hA x

/-- Orthogonality and idempotence of spectral events:
$P_{\{A = x\}} P_{\{A = y\}} = \delta_{x, y} P_{\{A = x\}}$. -/
theorem spectralEvent_mul_spectralEvent (A : Matrix (Fin N) (Fin N) ℂ) (x y : ℝ) :
    spectralEvent A x * spectralEvent A y = if x = y then spectralEvent A x else 0 := by
  by_cases hA : A.IsHermitian <;>
    simp [spectralEvent_of_isHermitian, spectralEvent_of_not_isHermitian, hA,
      spectralProj_mul_spectralProj]

/-- Completeness of spectral events for a Hermitian matrix:
$\sum_{\lambda \in \sigma(A)} P_{\{A = \lambda\}} = I_N$. -/
theorem sum_spectralEvent_eq_one {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∑ x ∈ Finset.univ.image hA.eigenvalues, spectralEvent A x = 1 := by
  simp only [spectralEvent_of_isHermitian hA]; exact sum_spectralProj_eq_one hA

/-- Trichotomy decomposition $P_{\{A < x\}} + P_{\{A = x\}} + P_{\{A > x\}} = I_N$ for any
Hermitian observable $A$ and threshold $x \in \mathbb{R}$. -/
theorem spectralEventLt_add_spectralEvent_add_spectralEventGt {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) (x : ℝ) :
    spectralEventLt A x + spectralEvent A x + spectralEventGt A x = 1 := by
  rw [spectralEventLt_of_isHermitian hA, spectralEvent_of_isHermitian hA, spectralProj_def,
    spectralEventGt_of_isHermitian hA]
  let f := fun i : Fin N ↦ ketBra (hA.eigenvectorBasis i).ofLp (hA.eigenvectorBasis i).ofLp
  let sLt := Finset.univ.filter (fun i : Fin N ↦ hA.eigenvalues i < x)
  let sEq := Finset.univ.filter (fun i : Fin N ↦ hA.eigenvalues i = x)
  let sGt := Finset.univ.filter (fun i : Fin N ↦ x < hA.eigenvalues i)
  have hd1 : Disjoint sLt sEq := Finset.disjoint_filter.mpr fun _ _ hlt heq ↦ hlt.ne heq
  have hd2 : Disjoint (sLt ∪ sEq) sGt := Finset.disjoint_left.mpr fun i hle hgt ↦ by
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hle hgt
    rcases hle with h | h <;> linarith
  have hunion : (sLt ∪ sEq) ∪ sGt = Finset.univ := by
    ext i
    simp only [sLt, sEq, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy (hA.eigenvalues i) x with h | h | h
    exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
  change ∑ i ∈ sLt, f i + ∑ i ∈ sEq, f i + ∑ i ∈ sGt, f i = 1
  rw [← Finset.sum_union hd1, ← Finset.sum_union hd2, hunion]
  have hsum1 := sum_spectralProj_eq_one hA
  simp_rw [spectralProj_def] at hsum1
  rwa [sum_image_filter_eigenvalues hA (fun _ i ↦ f i)] at hsum1

/-! ### 2. Quantum probability laws and Born-rule bridge -/

/-- The **law** $\mathbb{P}_\rho(A = x) = \mathrm{Re}\langle \rho, P_{\{A = x\}} \rangle_{HS}$
of a quantum random variable $A$ with respect to $\rho \in \mathbb{M}_N(\mathbb{C})$. -/
noncomputable def quantumLaw (ρ A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) : ℝ :=
  (hsInner ρ (spectralEvent A x)).re

lemma quantumLaw_def (ρ A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    quantumLaw ρ A x = (hsInner ρ (spectralEvent A x)).re := by rfl

lemma quantumLaw_eq_re_trace_mul {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian)
    (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    quantumLaw ρ A x = (ρ * spectralEvent A x).trace.re := by
  rw [quantumLaw_def, hsInner_def, hρ.eq]

lemma quantumLaw_eq_zero_of_not_mem_spectrum (ρ A : Matrix (Fin N) (Fin N) ℂ)
    {x : ℝ} (hx : x ∉ spectrum ℝ A) : quantumLaw ρ A x = 0 := by
  rw [quantumLaw_def, spectralEvent_eq_zero_of_not_mem_spectrum A hx, hsInner_def,
    Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Nonnegativity of the quantum probability law $\mathbb{P}_\rho(A = x) \ge 0$ for any density
matrix $\rho$. -/
theorem quantumLaw_nonneg {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) : 0 ≤ quantumLaw ρ A x := by
  rw [quantumLaw_eq_re_trace_mul hρ.isHermitian,
    ← Matrix.trace_toLin_eq (ρ * spectralEvent A x) (EuclideanSpace.basisFun (Fin N) ℂ).toBasis,
    ← Matrix.toEuclideanLin_eq_toLin_orthonormal, toEuclideanLin_mul_eq]
  exact QuantumInformation.re_trace_mul_nonneg_of_isPositive
    (Matrix.isPositive_toEuclideanLin_iff.mpr hρ.posSemidef)
    (Matrix.isPositive_toEuclideanLin_iff.mpr (spectralEvent_posSemidef A x))

/-- Normalization of the quantum law over the spectrum of a Hermitian observable:
$\sum_{\lambda \in \sigma(A)} \mathbb{P}_\rho(A = \lambda) = 1$. -/
theorem sum_quantumLaw_eq_one {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsDensityMatrix)
    {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian) :
    ∑ x ∈ Finset.univ.image hA.eigenvalues, quantumLaw ρ A x = 1 := by
  simp only [quantumLaw_def, hsInner_def]
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, sum_spectralEvent_eq_one hA,
    Matrix.mul_one, hρ.isHermitian.eq, hρ.trace, Complex.one_re]

/-- Finitely supported projective-measurement operator family on $\mathbb{H}_N$ sending each
real outcome $x \in \mathbb{R}$ to `Matrix.toEuclideanLin (spectralEvent A x)`. -/
noncomputable def spectralMeasurement (A : Matrix (Fin N) (Fin N) ℂ) :
    ℝ →₀ (EuclideanSpace ℂ (Fin N) →ₗ[ℂ] EuclideanSpace ℂ (Fin N)) := by
  classical
  exact if hA : A.IsHermitian then
    Finsupp.onFinset (Finset.univ.image hA.eigenvalues)
      (fun x ↦ Matrix.toEuclideanLin (spectralEvent A x))
      (fun x hx ↦ by
        by_contra hnot
        apply hx
        have hnot_spec : x ∉ spectrum ℝ A := by
          rw [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range]
          simpa using hnot
        rw [spectralEvent_eq_zero_of_not_mem_spectrum A hnot_spec, map_zero])
  else 0

@[simp]
lemma spectralMeasurement_apply (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    spectralMeasurement A x = Matrix.toEuclideanLin (spectralEvent A x) := by
  dsimp only [spectralMeasurement]
  split_ifs with hA
  · rfl
  · rw [spectralEvent_of_not_isHermitian hA, map_zero, Finsupp.zero_apply]

/-- For every Hermitian observable $A \in \mathbb{M}_N(\mathbb{C})$, `spectralMeasurement A` is a
canonical `QuantumInformation.IsProjectiveMeasurement`. -/
theorem isProjectiveMeasurement_spectralMeasurement {A : Matrix (Fin N) (Fin N) ℂ}
    (hA : A.IsHermitian) :
    QuantumInformation.IsProjectiveMeasurement (spectralMeasurement A) := by
  rw [QuantumInformation.isProjectiveMeasurement_iff]
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_, ?_⟩
  · rw [spectralMeasurement_apply, LinearMap.isStarProjection_iff_isSymmetricProjection]
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr (spectralEvent_isHermitian A x)⟩
    rw [IsIdempotentElem, ← toEuclideanLin_mul_eq, spectralEvent_mul_spectralEvent]
    simp only [ite_true]
  · rw [spectralMeasurement_apply, spectralMeasurement_apply, ← toEuclideanLin_mul_eq,
      spectralEvent_mul_spectralEvent]
    simp [hxy]
  · have hsupp : (spectralMeasurement A).support ⊆ Finset.univ.image hA.eigenvalues := by
      intro x hx
      rw [Finsupp.mem_support_iff, spectralMeasurement_apply] at hx
      by_contra hnot
      have hnot_spec : x ∉ spectrum ℝ A := by
        rw [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range]
        simpa using hnot
      exact hx (by rw [spectralEvent_eq_zero_of_not_mem_spectrum A hnot_spec, map_zero])
    rw [Finsupp.sum_of_support_subset _ hsupp (fun _ T ↦ T) (fun _ _ ↦ rfl)]
    simp_rw [spectralMeasurement_apply]
    rw [← map_sum, sum_spectralEvent_eq_one hA]
    ext v i; simp

/-- Agreement between `quantumLaw ρ A` and the finitely supported Born-rule distribution
`QuantumInformation.bornFinsupp` for any Hermitian matrix $\rho$. -/
theorem quantumLaw_eq_bornFinsupp {ρ : Matrix (Fin N) (Fin N) ℂ} (hρ : ρ.IsHermitian)
    (A : Matrix (Fin N) (Fin N) ℂ) (x : ℝ) :
    quantumLaw ρ A x =
      QuantumInformation.bornFinsupp (Matrix.toEuclideanLin ρ) (spectralMeasurement A) x := by
  rw [QuantumInformation.bornFinsupp_apply, spectralMeasurement_apply, ← toEuclideanLin_mul_eq,
    Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq,
    quantumLaw_eq_re_trace_mul hρ]

/-- Bridge between `quantumLaw ρ A` and the Born-rule `PMF`
`QuantumInformation.IsDensityOperator.bornPMF` for any density matrix $\rho$ and Hermitian
observable $A$. -/
theorem quantumLaw_eq_toReal_bornPMF {ρ A : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hA : A.IsHermitian) (x : ℝ) :
    quantumLaw ρ A x =
      (((isDensityMatrix_iff_isDensityOperator ρ).mp hρ).bornPMF
        (isProjectiveMeasurement_spectralMeasurement hA) x).toReal := by
  rw [QuantumInformation.toReal_bornPMF_apply, quantumLaw_eq_bornFinsupp hρ.isHermitian]

/-! ### 3. Diagonal observables in the computational basis -/

lemma isHermitian_diagonal_ofReal (d : Fin N → ℝ) :
    (Matrix.diagonal (fun i : Fin N ↦ (d i : ℂ))).IsHermitian := by
  ext i j; by_cases h : i = j <;> simp [h, eq_comm]

/-- For an injective real diagonal profile $d : \mathrm{Fin}\;N \to \mathbb{R}$, the spectral event
of $\mathrm{diag}(d_0, \dots, d_{N-1})$ at $d_k$ is the computational-basis rank-one projector
$\ket{e_k}\bra{e_k}$. -/
theorem spectralEvent_diagonal_of_injective {d : Fin N → ℝ} (hd : Function.Injective d)
    (k : Fin N) :
    spectralEvent (Matrix.diagonal (fun i ↦ (d i : ℂ))) (d k) =
      ketBra (Pi.single k 1) (Pi.single k 1) := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal (fun i ↦ (d i : ℂ))
  have hD : D.IsHermitian := isHermitian_diagonal_ofReal d
  rw [spectralEvent_of_isHermitian hD, spectralProj_eq_starProjection hD (d k)]
  let K := LinearMap.ker (Matrix.toEuclideanLin (D - (d k : ℂ) • 1))
  have hmemK (w : EuclideanSpace ℂ (Fin N)) : w ∈ K ↔ ∀ i : Fin N, i ≠ k → w i = 0 := by
    rw [LinearMap.mem_ker]
    constructor
    · intro hw i hik
      have hi := congrFun (congrArg WithLp.ofLp hw) i
      simp only [D, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply, sub_eq_zero] at hi
      have hsub : ((d i : ℂ) - (d k : ℂ)) * w i = 0 := by linear_combination hi
      exact (mul_eq_zero.mp hsub).resolve_left
        (sub_ne_zero.mpr (Complex.ofReal_injective.ne (hd.ne hik)))
    · intro hw
      ext i
      simp only [D, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.mulVec_diagonal,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply]
      by_cases hik : i = k
      · subst hik; ring
      · rw [hw i hik]; ring
  symm
  refine eq_symm_toEuclideanLin_starProjection _ K (fun v ↦ ?_) (fun v w hw ↦ ?_)
  · rw [hmemK]
    intro i hik
    simp [Matrix.toLpLin_apply, ketBra_mulVec, dotProduct, Pi.single_apply, hik]
  · rw [hmemK] at hw
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hik : i = k
    · subst hik
      simp [Matrix.toLpLin_apply, ketBra_mulVec, dotProduct, Pi.single_apply]
    · rw [Pi.star_apply, hw i hik, zero_mul]

/-- For an injective real diagonal profile $d : \mathrm{Fin}\;N \to \mathbb{R}$, the quantum law
of $\mathrm{diag}(d_0, \dots, d_{N-1})$ at outcome $d_k$ extracts the real diagonal entry
$\mathrm{Re}(\rho_{kk})$. -/
theorem quantumLaw_diagonal_of_injective (ρ : Matrix (Fin N) (Fin N) ℂ) {d : Fin N → ℝ}
    (hd : Function.Injective d) (k : Fin N) :
    quantumLaw ρ (Matrix.diagonal (fun i ↦ (d i : ℂ))) (d k) = (ρ k k).re := by
  rw [quantumLaw_def, spectralEvent_diagonal_of_injective hd k, hsInner_def]
  have htr : (ρᴴ * ketBra (Pi.single k 1) (Pi.single k 1)).trace = star (ρ k k) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      ketBra_apply, Pi.single_apply]
    rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp),
      Finset.sum_eq_single k (fun j _ hjk ↦ by simp [hjk]) (by simp)]
    simp
  rw [htr, Complex.star_def, Complex.conj_re]

lemma quantumLaw_diagonal_of_injective_conjTranspose (ρ : Matrix (Fin N) (Fin N) ℂ) {d : Fin N → ℝ}
    (hd : Function.Injective d) (k : Fin N) :
    quantumLaw ρ (Matrix.diagonal (fun i ↦ (d i : ℂ))) (d k) = (ρᴴ k k).re := by
  rw [quantumLaw_diagonal_of_injective ρ hd k, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.conj_re]

/-- Born-rule coordinate formula for a pure state $\ket{\psi}\bra{\psi}$ and an injective diagonal
observable: $\mathbb{P}_{\ket{\psi}\bra{\psi}}(\mathrm{diag}(d) = d_k) = |\psi_k|^2$. -/
theorem quantumLaw_ketBra_diagonal_of_injective (ψ : EuclideanSpace ℂ (Fin N)) {d : Fin N → ℝ}
    (hd : Function.Injective d) (k : Fin N) :
    quantumLaw (ketBra ψ.ofLp ψ.ofLp) (Matrix.diagonal (fun i ↦ (d i : ℂ))) (d k) =
      ‖ψ k‖ ^ 2 := by
  rw [quantumLaw_diagonal_of_injective _ hd k, ketBra_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-! ### 4. Bernoulli and general quantum laws, and unitary invariance -/

private lemma ketBra_self_eigenvalues_cases {u : EuclideanSpace ℂ (Fin N)} (hu : u ≠ 0) :
    ∃ i₀ : Fin N, (isHermitian_ketBra_self u.ofLp).eigenvalues i₀ = ‖u‖ ^ 2 ∧
      ∀ i : Fin N, i ≠ i₀ → (isHermitian_ketBra_self u.ofLp).eigenvalues i = 0 := by
  let A : Matrix (Fin N) (Fin N) ℂ := ketBra u.ofLp u.ofLp
  let hA : A.IsHermitian := isHermitian_ketBra_self u.ofLp
  have hne : u.ofLp ≠ 0 := fun h0 ↦ hu (WithLp.ofLp_injective 2 h0)
  have hrk : A.rank = 1 := by
    rw [← mem_fixedRankSet_iff]
    exact (mem_fixedRankSet_one_iff A).mpr ⟨u.ofLp, u.ofLp, 1, hne, hne, one_ne_zero, by simp [A]⟩
  rw [hA.rank_eq_card_non_zero_eigs, Fintype.card_eq_one_iff] at hrk
  obtain ⟨⟨i₀, _⟩, huniq⟩ := hrk
  have hother (i : Fin N) (hii₀ : i ≠ i₀) : hA.eigenvalues i = 0 :=
    by_contra fun hne ↦ hii₀ (congrArg Subtype.val (huniq ⟨i, hne⟩))
  have htr : ((‖u‖ ^ 2 : ℝ) : ℂ) = (hA.eigenvalues i₀ : ℂ) := by
    rw [← show A.trace = ((‖u‖ ^ 2 : ℝ) : ℂ) by
          rw [trace_ketBra_euclidean, inner_self_eq_norm_sq_to_K]; push_cast; rfl,
      hA.trace_eq_sum_eigenvalues]
    exact Finset.sum_eq_single i₀ (fun i _ hii₀ ↦ by simp [hother i hii₀]) (by simp)
  exact ⟨i₀, Complex.ofReal_injective htr.symm, hother⟩

private lemma ketBra_self_spectralEvents {u : EuclideanSpace ℂ (Fin N)} (hu : u ≠ 0) :
    spectralEvent (ketBra u.ofLp u.ofLp) (‖u‖ ^ 2) =
        ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketBra u.ofLp u.ofLp ∧
      spectralEvent (ketBra u.ofLp u.ofLp) 0 =
        1 - ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketBra u.ofLp u.ofLp := by
  let A : Matrix (Fin N) (Fin N) ℂ := ketBra u.ofLp u.ofLp
  let hA : A.IsHermitian := isHermitian_ketBra_self u.ofLp
  obtain ⟨i₀, heig_i₀, hother⟩ := ketBra_self_eigenvalues_cases hu
  have hpos : (0 : ℝ) < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hsub : Finset.univ.image hA.eigenvalues ⊆ ({0, ‖u‖ ^ 2} : Finset ℝ) := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    by_cases hii₀ : i = i₀ <;> simp [hii₀, heig_i₀, hother]
  have hzero (x : ℝ) (_ : x ∈ ({0, ‖u‖ ^ 2} : Finset ℝ))
      (hx : x ∉ Finset.univ.image hA.eigenvalues) : spectralEvent A x = 0 :=
    spectralEvent_eq_zero_of_not_mem_spectrum A
      (by rw [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range]; simpa using hx)
  have hA_eq : A = ((‖u‖ ^ 2 : ℝ) : ℂ) • spectralEvent A (‖u‖ ^ 2) := by
    conv_lhs => rw [eq_sum_spectralProj hA]
    simp_rw [← spectralEvent_of_isHermitian hA]
    rw [Finset.sum_subset hsub (fun x hx h ↦ by rw [hzero x hx h, smul_zero]),
      Finset.sum_pair hpos.ne, Complex.ofReal_zero, zero_smul, zero_add]
  have hev1 : spectralEvent A (‖u‖ ^ 2) = ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • A := by
    nth_rw 2 [hA_eq]; rw [inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]
  have hsum1 : spectralEvent A 0 + spectralEvent A (‖u‖ ^ 2) = 1 := by
    rw [← Finset.sum_pair hpos.ne, ← Finset.sum_subset hsub hzero, sum_spectralEvent_eq_one hA]
  exact ⟨hev1, by rw [← hev1]; exact eq_sub_of_add_eq hsum1⟩

/-- General Bernoulli quantum law for $A = \ket{u}\bra{u}$ ($u \neq 0$) in a pure state
$\rho = \ket{\psi}\bra{\psi}$ ($\|\psi\| = 1$): the nonzero spectral projection at $\|u\|^2$ is
$\ket{u}\bra{u} / \|u\|^2$ with outcome probability $|\langle\psi, u\rangle|^2 / \|u\|^2$,
and the zero-outcome probability is $1 - |\langle\psi, u\rangle|^2 / \|u\|^2$. -/
theorem bernoulli_quantumLaw_of_ne_zero {u ψ : EuclideanSpace ℂ (Fin N)}
    (hu : u ≠ 0) (hψ : ‖ψ‖ = 1) :
    spectralEvent (ketBra u.ofLp u.ofLp) (‖u‖ ^ 2) =
        ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketBra u.ofLp u.ofLp ∧
      spectralEvent (ketBra u.ofLp u.ofLp) 0 =
        1 - ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketBra u.ofLp u.ofLp ∧
      quantumLaw (ketBra ψ.ofLp ψ.ofLp) (ketBra u.ofLp u.ofLp) (‖u‖ ^ 2) =
        ‖⟪ψ, u⟫_ℂ‖ ^ 2 / ‖u‖ ^ 2 ∧
      quantumLaw (ketBra ψ.ofLp ψ.ofLp) (ketBra u.ofLp u.ofLp) 0 =
        1 - ‖⟪ψ, u⟫_ℂ‖ ^ 2 / ‖u‖ ^ 2 := by
  obtain ⟨hev1, hev0⟩ := ketBra_self_spectralEvents hu
  have hterm : (ketBra ψ.ofLp ψ.ofLp *
      (((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketBra u.ofLp u.ofLp)).trace =
      ((‖⟪ψ, u⟫_ℂ‖ ^ 2 / ‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_ketBra_mul_ketBra,
      ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_inv_mul]
  exact ⟨hev1, hev0,
    by rw [quantumLaw_def, hev1, hsInner_def, ketBra_conjTranspose, hterm, Complex.ofReal_re],
    by rw [quantumLaw_def, hev0, hsInner_def, ketBra_conjTranspose, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub, trace_ketBra_euclidean, inner_self_eq_norm_sq_to_K, hψ, hterm,
      Complex.sub_re, Complex.ofReal_re]; simp⟩

/-- Bernoulli quantum random variable example: when $\|u\| = 1$, $\|\psi\| = 1$, and $2 \le N$,
the observable $A = \ket{u}\bra{u}$ has spectrum $\sigma(A) = \{0, 1\}$, spectral projections
$P_{\{A = 1\}} = \ket{u}\bra{u}$ and $P_{\{A = 0\}} = I_N - \ket{u}\bra{u}$, and Bernoulli outcome
probabilities $p = |\langle\psi, u\rangle|^2$ and $1 - p$. -/
theorem bernoulli_quantumLaw (hN : 2 ≤ N) {u ψ : EuclideanSpace ℂ (Fin N)}
    (hu : ‖u‖ = 1) (hψ : ‖ψ‖ = 1) :
    spectrum ℝ (ketBra u.ofLp u.ofLp) = {0, 1} ∧
      spectralEvent (ketBra u.ofLp u.ofLp) 1 = ketBra u.ofLp u.ofLp ∧
      spectralEvent (ketBra u.ofLp u.ofLp) 0 = 1 - ketBra u.ofLp u.ofLp ∧
      quantumLaw (ketBra ψ.ofLp ψ.ofLp) (ketBra u.ofLp u.ofLp) 1 = ‖⟪ψ, u⟫_ℂ‖ ^ 2 ∧
      quantumLaw (ketBra ψ.ofLp ψ.ofLp) (ketBra u.ofLp u.ofLp) 0 = 1 - ‖⟪ψ, u⟫_ℂ‖ ^ 2 := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  obtain ⟨hev1, hev0, hlaw1, hlaw0⟩ := bernoulli_quantumLaw_of_ne_zero hu_ne hψ
  rw [hu] at hev1 hev0 hlaw1 hlaw0
  simp only [one_pow, Complex.ofReal_one, inv_one, one_smul, div_one] at hev1 hev0 hlaw1 hlaw0
  refine ⟨?_, hev1, hev0, hlaw1, hlaw0⟩
  let hA := isHermitian_ketBra_self u.ofLp
  obtain ⟨i₀, heig_i₀, hother⟩ := ketBra_self_eigenvalues_cases hu_ne
  rw [hu, one_pow] at heig_i₀
  obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin N, hA.eigenvalues i₁ = 0 :=
    if h0 : (⟨0, by omega⟩ : Fin N) = i₀ then
      ⟨⟨1, by omega⟩, hother _ fun h1 ↦ zero_ne_one (congrArg Fin.val (h0.trans h1.symm))⟩
    else ⟨⟨0, by omega⟩, hother _ h0⟩
  rw [hA.spectrum_real_eq_range_eigenvalues]; ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by by_cases hii₀ : i = i₀ <;> simp [← hi, hii₀, heig_i₀, hother],
    fun h ↦ h.elim (fun h0 ↦ ⟨i₁, h0 ▸ hi₁⟩) (fun h1 ↦ ⟨i₀, h1 ▸ heig_i₀⟩)⟩

/-- Counterexample witness for non-unit Bernoulli vectors: for $u = 2 e_0 \in \mathbb{H}_2$,
$\ket{u}\bra{u} \in \mathcal{M}_1(\mathbb{M}_2(\mathbb{C}))$, yet
$1 \notin \sigma_{\mathbb{R}}(\ket{u}\bra{u})$ and
$P_{\{\ket{u}\bra{u} = 1\}} = 0 \neq \ket{u}\bra{u} / \|u\|^2$. -/
theorem bernoulli_nonunit_counterexample :
    ∃ u : EuclideanSpace ℂ (Fin 2),
      ketBra u.ofLp u.ofLp ∈ fixedRankSet 2 1 ∧
        (1 : ℝ) ∉ spectrum ℝ (ketBra u.ofLp u.ofLp) ∧
        spectralEvent (ketBra u.ofLp u.ofLp) 1 ≠
          ((‖u‖ ^ 2 : ℝ) : ℂ)⁻¹ • ketBra u.ofLp u.ofLp := by
  let u : EuclideanSpace ℂ (Fin 2) := (2 : ℂ) • EuclideanSpace.single 0 1
  have hnorm : ‖u‖ = 2 := by simp [u, norm_smul]
  have hu : u ≠ 0 := fun h0 ↦ by simp [h0] at hnorm
  have hu_ofLp : u.ofLp ≠ 0 := fun h0 ↦ hu (WithLp.ofLp_injective 2 h0)
  have hrk : ketBra u.ofLp u.ofLp ∈ fixedRankSet 2 1 :=
    (mem_fixedRankSet_one_iff _).mpr ⟨u.ofLp, u.ofLp, 1, hu_ofLp, hu_ofLp, one_ne_zero, by simp⟩
  have hnot1 : (1 : ℝ) ∉ spectrum ℝ (ketBra u.ofLp u.ofLp) := by
    let hA := isHermitian_ketBra_self u.ofLp
    obtain ⟨i₀, heig_i₀, hother⟩ := ketBra_self_eigenvalues_cases hu
    rw [hA.spectrum_real_eq_range_eigenvalues, Set.mem_range]
    rintro ⟨i, hi⟩
    by_cases hii₀ : i = i₀
    · subst hii₀; rw [heig_i₀, hnorm] at hi; norm_num at hi
    · rw [hother i hii₀] at hi; norm_num at hi
  refine ⟨u, hrk, hnot1, ?_⟩
  rw [spectralEvent_eq_zero_of_not_mem_spectrum _ hnot1]
  intro h0
  have h00 := congrFun (congrFun h0.symm 0) 0
  simp [u, hnorm, ketBra_apply] at h00

/-- General spectral formula for the quantum law $\mathbb{P}_\rho(A = x)$ of a Hermitian
observable $A$ in a density matrix state $\rho$: $\mathbb{P}_\rho(A = x) =
\sum_{u_i \in \mathrm{col}\,U \cap \ker(A - x I_N)} \sum_{p \in \sigma(\rho)}
\sum_{\psi_j \in \mathrm{col}\,V \cap \ker(\rho - p I_N)} p\, |\langle \psi_j, u_i \rangle|^2$. -/
theorem general_quantumLaw {ρ A : Matrix (Fin N) (Fin N) ℂ}
    (hρ : ρ.IsDensityMatrix) (hA : A.IsHermitian) (x : ℝ) :
    quantumLaw ρ A x =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = x),
        ∑ p ∈ Finset.univ.image hρ.isHermitian.eigenvalues,
          ∑ j ∈ Finset.univ.filter (fun j ↦ hρ.isHermitian.eigenvalues j = p),
            p * ‖⟪hρ.isHermitian.eigenvectorBasis j, hA.eigenvectorBasis i⟫_ℂ‖ ^ 2 := by
  simp_rw [sum_image_filter_eigenvalues hρ.isHermitian
    (fun p j ↦ p * ‖⟪hρ.isHermitian.eigenvectorBasis j, hA.eigenvectorBasis _⟫_ℂ‖ ^ 2)]
  rw [quantumLaw_eq_re_trace_mul hρ.isHermitian, spectralEvent_of_isHermitian hA]
  conv_lhs => rw [eq_sum_ketBra_eigenvectorBasis hρ.isHermitian, spectralProj_def, Finset.sum_mul,
    Matrix.trace_sum]
  rw [Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_ketBra_mul_ketBra,
      ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Unitary invariance of quantum laws: for Hermitian $A$, state $\rho$, and $V \in \mathrm{U}(N)$,
$V A V^{\star}$ is Hermitian with $\sigma(V A V^{\star}) = \sigma(A)$,
$V P_{\{A = x\}} V^{\star} = P_{\{V A V^{\star} = x\}}$, and
$\mathbb{P}_{V \rho V^{\star}}(V A V^{\star} = x) = \mathbb{P}_\rho(A = x)$. -/
theorem unitary_invariance_quantumLaw {A : Matrix (Fin N) (Fin N) ℂ} (hA : A.IsHermitian)
    (ρ : Matrix (Fin N) (Fin N) ℂ) (V : Matrix.unitaryGroup (Fin N) ℂ) :
    (V.1 * A * V.1ᴴ).IsHermitian ∧
      spectrum ℝ (V.1 * A * V.1ᴴ) = spectrum ℝ A ∧
      (∀ x : ℝ, V.1 * spectralEvent A x * V.1ᴴ = spectralEvent (V.1 * A * V.1ᴴ) x) ∧
      (∀ x : ℝ, quantumLaw (V.1 * ρ * V.1ᴴ) (V.1 * A * V.1ᴴ) x = quantumLaw ρ A x) := by
  have hVAV : (V.1 * A * V.1ᴴ).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hspec : spectrum ℝ (V.1 * A * V.1ᴴ) = spectrum ℝ A := by
    have hspecC : spectrum ℂ (V.1 * A * V.1ᴴ) = spectrum ℂ A := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        AlgEquiv.spectrum_eq (Unitary.conjStarAlgAut ℂ _ V) A
    ext x; exact (spectrum.algebraMap_mem_iff ℂ).symm.trans
      ((Set.ext_iff.mp hspecC (algebraMap ℝ ℂ x)).trans (spectrum.algebraMap_mem_iff ℂ))
  have hVVH : V.1 * V.1ᴴ = 1 := Unitary.mul_star_self_of_mem V.2
  have hVHV : V.1ᴴ * V.1 = 1 := Unitary.star_mul_self_of_mem V.2
  have hevent (x : ℝ) : V.1 * spectralEvent A x * V.1ᴴ = spectralEvent (V.1 * A * V.1ᴴ) x := by
    rw [spectralEvent_of_isHermitian hA, spectralEvent_of_isHermitian hVAV,
      spectralProj_eq_starProjection, spectralProj_eq_starProjection]
    have hmul {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ} (v : EuclideanSpace ℂ (Fin N)) :
        Matrix.toEuclideanLin (M₁ * M₂) v = Matrix.toEuclideanLin M₁ (Matrix.toEuclideanLin M₂ v) :=
      LinearMap.congr_fun (toEuclideanLin_mul_eq M₁ M₂) v
    have hmul_id {U₁ U₂ : Matrix (Fin N) (Fin N) ℂ} (hU : U₁ * U₂ = 1)
        (v : EuclideanSpace ℂ (Fin N)) :
        Matrix.toEuclideanLin U₁ (Matrix.toEuclideanLin U₂ v) = v := by
      ext i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, hU]
    have hadj (y z : EuclideanSpace ℂ (Fin N)) :
        ⟪Matrix.toEuclideanLin V.1 y, z⟫_ℂ = ⟪y, Matrix.toEuclideanLin V.1ᴴ z⟫_ℂ := by
      simp only [Matrix.toLpLin_apply, EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec]
      rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct_comm]
    let KA := LinearMap.ker (Matrix.toEuclideanLin (A - (x : ℂ) • 1))
    let KB := LinearMap.ker (Matrix.toEuclideanLin ((V.1 * A * V.1ᴴ) - (x : ℂ) • 1))
    have hconj_sub : V.1 * (A - (x : ℂ) • 1) * V.1ᴴ = (V.1 * A * V.1ᴴ) - (x : ℂ) • 1 := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, smul_mul_assoc, Matrix.mul_one, hVVH]
    have hmem_iff (z : EuclideanSpace ℂ (Fin N)) : z ∈ KB ↔ Matrix.toEuclideanLin V.1ᴴ z ∈ KA := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hconj_sub, hmul, hmul]
      exact ⟨fun hz ↦ by simpa [hmul_id hVHV] using congrArg (Matrix.toEuclideanLin V.1ᴴ) hz,
        fun hz ↦ by rw [hz, map_zero]⟩
    let PA := (Submodule.starProjection KA).toLinearMap
    have hlhs (w : EuclideanSpace ℂ (Fin N)) :
        Matrix.toEuclideanLin (V.1 * Matrix.toEuclideanLin.symm PA * V.1ᴴ) w =
          Matrix.toEuclideanLin V.1 (PA (Matrix.toEuclideanLin V.1ᴴ w)) := by
      rw [hmul, hmul, LinearEquiv.apply_symm_apply]
    refine eq_symm_toEuclideanLin_starProjection _ KB
      (fun w ↦ by rw [hlhs w, hmem_iff, hmul_id hVHV]; exact Submodule.coe_mem _) (fun w v hv ↦ ?_)
    rw [hlhs w, show w - Matrix.toEuclideanLin V.1 (PA (Matrix.toEuclideanLin V.1ᴴ w)) =
      Matrix.toEuclideanLin V.1 (Matrix.toEuclideanLin V.1ᴴ w - PA (Matrix.toEuclideanLin V.1ᴴ w))
      by rw [map_sub, hmul_id hVVH], hadj]
    exact Submodule.starProjection_inner_eq_zero _ _ ((hmem_iff v).mp hv)
  refine ⟨hVAV, hspec, hevent, fun x ↦ ?_⟩
  rw [quantumLaw_def, quantumLaw_def, ← hevent x, hsInner_def, hsInner_def,
    show (V.1 * ρ * V.1ᴴ)ᴴ * (V.1 * spectralEvent A x * V.1ᴴ) =
      V.1 * (ρᴴ * spectralEvent A x) * V.1ᴴ by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      congr 2; rw [← Matrix.mul_assoc V.1ᴴ, hVHV, Matrix.one_mul],
    Matrix.trace_mul_cycle, hVHV, Matrix.one_mul]

end Papers.arxiv_2503_13388
