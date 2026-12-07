module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rémy Degenne, David Ledvinka, Etienne
   Marion, Peter Pfaffelhuber, "Formalization of Brownian motion in Lean", arXiv:2511.20118v2,
   https://arxiv.org/abs/2511.20118. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Probability.BrownianMotion.GaussianProjectiveFamily
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Process.HasIndepIncrements.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Process.HasIndepIncrements.IsGaussianProcess

/-!
# Gaussian Random Variables, Gaussian Processes, and the Brownian Projective Family

This module formalizes the random-variable law formalism, Gaussian measures and characteristic
functions, Fernique moment finiteness, Euclidean affine Gaussian pushforwards, Gram-matrix
positive semidefiniteness, and the finite-dimensional Gaussian projective family of Brownian
motion from Sections 3, 4.3, and 5 of Rémy Degenne, David Ledvinka, Etienne Marion, and Peter
Pfaffelhuber, *"Formalization of Brownian motion in Lean"* (`arXiv:2511.20118v2`), verified
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2511.20118».hasLaw_integral_comp`, `hasLaw_comp`, `indepFun_hasLaw_add`,
  `hasGaussianLaw_map_clm`, `hasGaussianLaw_eval_of_pi`, `hasGaussianLaw_iIndepFun_of_cov`,
  `hasGaussianLaw_iIndepFun_fin_of_cov`: Random-variable laws (`HasLaw`, `HasGaussianLaw`) and
  mutual independence of jointly Gaussian Banach-space random variables.
* `Papers.«arxiv-2511.20118».isGaussianProcess_iff_forall_tuple`,
  `isGaussianProcess_indepFun_of_cov_strongDual`, `isGaussianProcess_indepFun_of_cov_inner`,
  `isGaussianProcess_indepFun_of_cov_real`, `isGaussianProcess_of_clm`,
  `hasIndepIncrements_isGaussianProcess`: Tuple characterization, covariance-zero independence,
  continuous linear stability, and independent-increment Gaussianity of processes.
* `Papers.«arxiv-2511.20118».measure_ext_of_charFunDual`, `indepFun_iff_charFunDual_mul`,
  `isPosSemidef_covarianceBilin_measure`, `isGaussian_iff_charFun_covarianceBilin`,
  `isGaussian_pi_stdNormal`, `fernique_exists_integrable_exp_sq`, `isGaussian_memLp_id`:
  Characteristic-function characterizations of Gaussian measures and Fernique moment bounds.
* `Papers.«arxiv-2511.20118».stdGaussian_basis_indep`, `multivariateGaussian_map_affine`,
  `exists_sqrt_stdGaussian_map_eq_multivariateGaussian`, `posSemidef_gramMatrix`,
  `integral_indicator_Icc_mul_eq_min`, `inner_indicatorLp_Icc_eq_min`,
  `posSemidef_brownianCovMatrix`, `isProjectiveMeasureFamily_brownianProjectiveFamily`:
  Euclidean affine Gaussian pushforwards, Gram matrices, and Brownian projective consistency.

## Source correspondence

* Section 3 (`\label{S:RV-formalism}`, `arXiv:2511.20118v2` lines 252–310):
  `\label{lem:gauss-indep}`, `\label{def:guass-proc}`, `\label{lem:indepGaussProc}`.
* Section 4.3 (`\label{S:gaussian}`, `arXiv:2511.20118v2` lines 550–662):
  `\label{def:gaussian}`, `\label{thm:gaussian_charFun}`, Fernique's theorem, Euclidean Gaussian
  pushforwards, Gram matrices, and Brownian projective consistency.
* Section 5 (`arXiv:2511.20118v2` lines 1071–1073, 1096–1098):
  `\label{lem:isGaussOfIsGauss}` and `HasIndepIncrements.isGaussianProcess`.

## Formalization notes

In `multivariateGaussian_map_affine` (`main.tex` L630, cf. `\eqref{eq:gausslin}` at L205–L208),
the pushforward covariance matrix under `x ↦ A x + b` is `A * C * A.transpose` rather than
`A.transpose * C * A`; see `README.md#formalization-notes` and
`Papers/arxiv_2511_20118/ErrataCounterexamples.lean`.
-/

public section

namespace Papers.arxiv_2511_20118

open MeasureTheory ProbabilityTheory Complex Matrix WithLp Finset
open scoped ENNReal NNReal InnerProductSpace MatrixOrder

/-! ### Random-variable laws and Gaussian random variables -/

section RandomVariableLaws

/-- If a random variable `X` has law `μ` under `P`, the expectation of `f (X ω)` under `P`
equals the integral of `f` against `μ`. -/
theorem hasLaw_integral_comp {Ω 𝓧 E : Type*} {mΩ : MeasurableSpace Ω}
    {m𝓧 : MeasurableSpace 𝓧} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} {μ : Measure 𝓧} {X : Ω → 𝓧} {f : 𝓧 → E}
    (hX : HasLaw X μ P) (hf : AEStronglyMeasurable f μ) :
    (∫ ω, f (X ω) ∂P) = ∫ x, f x ∂μ := by
  rw [← hX.map_eq, integral_map hX.aemeasurable (hX.map_eq ▸ hf)]

/-- Composition of laws: if `X` has law `μ` under `P` and `f` has law `ν` under `μ`, then
`f ∘ X` has law `ν` under `P`. -/
theorem hasLaw_comp {Ω 𝓧 𝓨 : Type*} {mΩ : MeasurableSpace Ω} {m𝓧 : MeasurableSpace 𝓧}
    {m𝓨 : MeasurableSpace 𝓨} {P : Measure Ω} {μ : Measure 𝓧} {ν : Measure 𝓨}
    {X : Ω → 𝓧} {f : 𝓧 → 𝓨} (hf : HasLaw f ν μ) (hX : HasLaw X μ P) :
    HasLaw (f ∘ X) ν P :=
  hf.comp hX

/-- The law of the sum of two independent random variables with laws `μ` and `ν` is the
additive convolution `μ ∗ ν`. -/
theorem indepFun_hasLaw_add {Ω M : Type*} {mΩ : MeasurableSpace Ω} [AddCommMonoid M]
    {mM : MeasurableSpace M} [MeasurableAdd₂ M] {P : Measure Ω} {μ ν : Measure M}
    [SigmaFinite μ] [SigmaFinite ν] {X Y : Ω → M}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hXY : IndepFun X Y P) :
    HasLaw (X + Y) (μ ∗ ν) P :=
  hXY.hasLaw_add hX hY

/-- Continuous linear maps preserve `HasGaussianLaw`. -/
theorem hasGaussianLaw_map_clm {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {X : Ω → E} (hX : HasGaussianLaw X P) (L : E →L[ℝ] F) :
    HasGaussianLaw (L ∘ X) P :=
  hX.map L

/-- Every coordinate marginal `X i` of a jointly Gaussian family `ω ↦ (X · ω)` has a Gaussian
law, obtained by composing with the coordinate continuous linear projection. -/
theorem hasGaussianLaw_eval_of_pi {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {P : Measure Ω} {X : (i : ι) → Ω → E i}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P) (i : ι) :
    HasGaussianLaw (X i) P :=
  hX.eval i

/-- Two jointly Gaussian real random variables with zero covariance are independent. -/
theorem hasGaussianLaw_indepFun_of_cov_real {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X Y : Ω → ℝ}
    (hXY : HasGaussianLaw (fun ω ↦ (X ω, Y ω)) P) (hcov : cov[X, Y; P] = 0) :
    IndepFun X Y P :=
  hXY.indepFun_of_covariance_eq_zero hcov

/-- Mutual independence criterion for a finite jointly Gaussian family of random variables
valued in second-countable real Banach spaces: vanishing cross-covariances of all continuous
linear functionals for distinct indices imply `iIndepFun`. -/
theorem hasGaussianLaw_iIndepFun_of_cov {Ω ι : Type*} [Finite ι] {mΩ : MeasurableSpace Ω}
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {P : Measure Ω} {X : (i : ι) → Ω → E i}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hcov : ∀ i j, i ≠ j → ∀ (L₁ : StrongDual ℝ (E i)) (L₂ : StrongDual ℝ (E j)),
      cov[L₁ ∘ X i, L₂ ∘ X j; P] = 0) :
    iIndepFun X P :=
  HasGaussianLaw.iIndepFun_of_covariance_strongDual hX hcov

/-- `Fin n`-indexed specialization of mutual independence for jointly Gaussian random variables
valued in second-countable Banach spaces with vanishing dual cross-covariances. -/
theorem hasGaussianLaw_iIndepFun_fin_of_cov {Ω : Type*} {mΩ : MeasurableSpace Ω} {n : ℕ}
    {E : Fin n → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, CompleteSpace (E i)] [∀ i, SecondCountableTopology (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
    {P : Measure Ω} {X : (i : Fin n) → Ω → E i}
    (hX : HasGaussianLaw (fun ω i ↦ X i ω) P)
    (hcov : ∀ i j : Fin n, i ≠ j → ∀ (L₁ : StrongDual ℝ (E i)) (L₂ : StrongDual ℝ (E j)),
      cov[L₁ ∘ X i, L₂ ∘ X j; P] = 0) :
    iIndepFun X P :=
  hasGaussianLaw_iIndepFun_of_cov hX hcov

end RandomVariableLaws

/-! ### Gaussian processes and independence from vanishing covariance -/

section GaussianProcesses

/-- A stochastic process `X : T → Ω → E` taking values in a second-countable normed space is a
Gaussian process if and only if for every `n : ℕ` and every tuple `t : Fin n → T`, the random
vector `ω ↦ (X (t 0) ω, …, X (t (n - 1)) ω)` has a Gaussian law. -/
theorem isGaussianProcess_iff_forall_tuple {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : T → Ω → E} :
    IsGaussianProcess X P ↔
      ∀ (n : ℕ) (t : Fin n → T), HasGaussianLaw (fun ω (i : Fin n) ↦ X (t i) ω) P := by
  constructor
  · intro hX n t
    classical
    let I : Finset T := Finset.univ.image t
    let L : (I → E) →L[ℝ] (Fin n → E) :=
      { toFun := fun x i ↦ x ⟨t i, Finset.mem_image_of_mem t (Finset.mem_univ i)⟩
        map_add' := fun x y ↦ by ext i; rfl
        map_smul' := fun c x ↦ by ext i; rfl
        cont := by fun_prop }
    have hcomp : (fun ω (i : Fin n) ↦ X (t i) ω) =
        L ∘ (fun ω ↦ I.restrict (X · ω)) := by ext ω i; rfl
    rw [hcomp]
    exact (hX.hasGaussianLaw I).map L
  · intro htuple
    refine ⟨fun I ↦ ?_⟩
    let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
    let L : (Fin (Fintype.card I) → E) →L[ℝ] (I → E) :=
      { toFun := fun x j ↦ x (e.symm j)
        map_add' := fun x y ↦ by ext j; rfl
        map_smul' := fun c x ↦ by ext j; rfl
        cont := by fun_prop }
    have hcomp : (fun ω ↦ I.restrict (X · ω)) =
        L ∘ (fun ω (i : Fin (Fintype.card I)) ↦ X (e i : T) ω) := by
      ext ω j
      simp [L]
    rw [hcomp]
    exact (htuple (Fintype.card I) (fun i ↦ (e i : T))).map L

/-- Two stochastic processes `X : S → Ω → E` and `Y : T → Ω → E` valued in a second-countable
Banach space whose disjoint-sum process `Sum.elim X Y` is Gaussian are independent as soon as
`L₁ (X s)` and `L₂ (Y t)` have zero covariance for all indices and continuous linear forms. -/
theorem isGaussianProcess_indepFun_of_cov_strongDual {S T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω} {X : S → Ω → E} {Y : T → Ω → E}
    (hXY : IsGaussianProcess (Sum.elim X Y) P)
    (hcov : ∀ s t (L₁ L₂ : StrongDual ℝ E), cov[L₁ ∘ X s, L₂ ∘ Y t; P] = 0) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P :=
  hXY.indepFun_of_covariance_strongDual
    (fun s ↦ hXY.aemeasurable (.inl s)) (fun t ↦ hXY.aemeasurable (.inr t)) hcov

/-- Hilbert-space form of Gaussian-process independence: if `Sum.elim X Y` is a Gaussian
process in a second-countable real Hilbert space and all inner-product projections of `X s`
and `Y t` are uncorrelated, then `X` and `Y` are independent processes. -/
theorem isGaussianProcess_indepFun_of_cov_inner {S T Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : S → Ω → E} {Y : T → Ω → E}
    (hXY : IsGaussianProcess (Sum.elim X Y) P)
    (hcov : ∀ s t (x y : E), cov[fun ω ↦ ⟪x, X s ω⟫_ℝ, fun ω ↦ ⟪y, Y t ω⟫_ℝ; P] = 0) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P :=
  hXY.indepFun_of_covariance_inner
    (fun s ↦ hXY.aemeasurable (.inl s)) (fun t ↦ hXY.aemeasurable (.inr t)) hcov

/-- Real-valued Gaussian-process independence: if the joint process `Sum.elim X Y` on `S ⊕ T`
is Gaussian and `cov[X s, Y t; P] = 0` for all `s : S` and `t : T`, then `X` and `Y` are
independent processes. -/
theorem isGaussianProcess_indepFun_of_cov_real {S T Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : S → Ω → ℝ} {Y : T → Ω → ℝ}
    (hXY : IsGaussianProcess (Sum.elim X Y) P)
    (hcov : ∀ s t, cov[X s, Y t; P] = 0) :
    IndepFun (fun ω s ↦ X s ω) (fun ω t ↦ Y t ω) P :=
  hXY.indepFun_of_covariance_eq_zero
    (fun s ↦ hXY.aemeasurable (.inl s)) (fun t ↦ hXY.aemeasurable (.inr t)) hcov

/-- If each marginal `Y s` of a process `Y : S → Ω → F` is a continuous linear function of
finitely many coordinates of a Gaussian process `X : T → Ω → E`, then `Y` is a Gaussian
process. -/
theorem isGaussianProcess_of_clm {S T Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {P : Measure Ω} {X : T → Ω → E} {Y : S → Ω → F}
    (hX : IsGaussianProcess X P)
    (hY : ∀ s, ∃ I : Finset T, ∃ L : (I → E) →L[ℝ] F, ∀ ω, Y s ω = L (I.restrict (X · ω))) :
    IsGaussianProcess Y P := by
  refine ⟨fun I ↦ ?_⟩
  choose J L hL using hY
  classical
  let K : (I.biUnion J → E) →L[ℝ] (I → F) :=
    { toFun := fun x s ↦ L s (fun t ↦ x ⟨t.1, Finset.mem_biUnion.mpr ⟨s.1, s.2, t.2⟩⟩)
      map_add' := fun x y ↦ by ext s; simp [← Pi.add_def]
      map_smul' := fun c x ↦ by ext s; simp [← Pi.smul_def]
      cont := by fun_prop }
  have hcomp : (fun ω ↦ I.restrict (Y · ω)) =
      K ∘ (fun ω ↦ (I.biUnion J).restrict (X · ω)) := by
    ext ω s
    simp [K, hL, Finset.restrict_def]
  rw [hcomp]
  exact (hX.hasGaussianLaw (I.biUnion J)).map K

/-- On a linearly ordered index set `T` with least element `⊥`, an `E`-valued stochastic
process in a second-countable Banach space with independent increments, Gaussian marginals,
and `X ⊥ = 0` almost surely is a Gaussian process. -/
theorem hasIndepIncrements_isGaussianProcess {T Ω E : Type*} [LinearOrder T] [OrderBot T]
    {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {P : Measure Ω} {X : T → Ω → E}
    (hlaw : ∀ t, HasGaussianLaw (X t) P) (hbot : ∀ᵐ ω ∂P, X ⊥ ω = 0)
    (hincr : HasIndepIncrements X P) :
    IsGaussianProcess X P :=
  hincr.isGaussianProcess hlaw hbot

end GaussianProcesses

/-! ### Gaussian measures, characteristic functions, Fernique, and Euclidean Gaussians -/

section GaussianMeasuresAndCharFun

/-- On a second-countable real Banach space equipped with its Borel `σ`-algebra, finite
measures are uniquely determined by their dual characteristic functions `charFunDual`. -/
theorem measure_ext_of_charFunDual {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : charFunDual μ = charFunDual ν) : μ = ν :=
  Measure.ext_of_charFunDual h

/-- Under a finite measure `P`, two almost-everywhere measurable random variables into
second-countable Banach spaces are independent if and only if the dual characteristic function
of their joint law factors into the product of the marginal dual characteristic functions. -/
theorem indepFun_iff_charFunDual_mul {Ω E F : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [SecondCountableTopology F]
    [MeasurableSpace F] [BorelSpace F]
    {X : Ω → E} {Y : Ω → F} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) :
    IndepFun X Y P ↔
      ∀ L : StrongDual ℝ (E × F),
        charFunDual (P.map (fun ω ↦ (X ω, Y ω))) L =
          charFunDual (P.map X) (L.comp (.inl ℝ E F)) *
            charFunDual (P.map Y) (L.comp (.inr ℝ E F)) :=
  indepFun_iff_charFunDual_prod hX hY

/-- For a finite measure `μ` with finite second moment on a real Hilbert space, the covariance
bilinear form evaluates at `(s, t)` as the covariance of `x ↦ ⟪s, x⟫_ℝ` and `x ↦ ⟪t, x⟫_ℝ`. -/
theorem covarianceBilin_apply_eq_cov_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] (hμ : MemLp id 2 μ) (s t : E) :
    covarianceBilin μ s t = cov[fun x ↦ ⟪s, x⟫_ℝ, fun x ↦ ⟪t, x⟫_ℝ; μ] :=
  covarianceBilin_apply_eq_cov hμ s t

/-- The covariance bilinear form `covarianceBilin μ` of any measure on a Borel real inner
product space is symmetric and positive semidefinite. -/
theorem isPosSemidef_covarianceBilin_measure {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) :
    (covarianceBilin μ).toBilinForm.IsPosSemidef :=
  isPosSemidef_covarianceBilin

/-- Characteristic-function characterization of Gaussian measures on a second-countable real
Hilbert space: a finite measure `μ` is Gaussian if and only if for every `t : E`,
`charFun μ t = exp (I * ⟪t, ∫ x, x ∂μ⟫_ℝ - covarianceBilin μ t t / 2)`. -/
theorem isGaussian_iff_charFun_covarianceBilin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsFiniteMeasure μ] :
    IsGaussian μ ↔
      ∀ t : E, charFun μ t =
        Complex.exp (Complex.I * ↑⟪t, ∫ x, x ∂μ⟫_ℝ - ↑(covarianceBilin μ t t) / 2) := by
  constructor
  · intro hμ t
    rw [hμ.charFun_eq']
    congr 2
    rw [mul_comm]
    rfl
  · intro hchar
    refine isGaussian_iff_gaussian_charFun.mpr ⟨∫ x, x ∂μ, covarianceBilin μ,
      isPosSemidef_covarianceBilin, fun t ↦ ?_⟩
    rw [hchar t, mul_comm Complex.I]

/-- The `n`-fold product measure `N(0, 1)^⊗n` on `Fin n → ℝ` is a Gaussian measure. -/
theorem isGaussian_pi_stdNormal (n : ℕ) :
    IsGaussian (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let μ : Fin n → Measure ℝ := fun _ ↦ gaussianReal 0 1
  have hlaw : ∀ i : Fin n, HasGaussianLaw (fun x : Fin n → ℝ ↦ x i) (Measure.pi μ) := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, by
      rw [(MeasureTheory.measurePreserving_eval μ i).map_eq]; infer_instance⟩
  have hindep : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) (Measure.pi μ) :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  simpa [Measure.map_id] using (hindep.hasGaussianLaw hlaw).isGaussian_map

/-- Fernique's theorem: for any Gaussian measure `μ` on a second-countable real Banach space,
there exists `C > 0` such that `x ↦ exp (C * ‖x‖ ^ 2)` is `μ`-integrable. -/
theorem fernique_exists_integrable_exp_sq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsGaussian μ] :
    ∃ C : ℝ, 0 < C ∧ Integrable (fun x ↦ Real.exp (C * ‖x‖ ^ 2)) μ :=
  IsGaussian.exists_integrable_exp_sq μ

/-- Every Gaussian measure on a second-countable real Banach space has finite moments of all
finite orders `p ≠ ⊤`. -/
theorem isGaussian_memLp_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsGaussian μ] {p : ℝ≥0∞} (hp : p ≠ ⊤) :
    MemLp id p μ :=
  IsGaussian.memLp_id μ p hp

/-- The standard Gaussian measure `stdGaussian E` on a finite-dimensional real inner product
space coincides with the pushforward of `N(0, 1)^⊗ι` along expansion in any orthonormal basis
`b : OrthonormalBasis ι ℝ E`, and hence is independent of the choice of orthonormal basis. -/
theorem stdGaussian_basis_indep {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (b : OrthonormalBasis ι ℝ E) :
    stdGaussian E = (Measure.pi fun _ : ι ↦ gaussianReal 0 1).map (fun x ↦ ∑ i, x i • b i) :=
  stdGaussian_eq_map_pi_orthonormalBasis b

/-- The standard Gaussian measure on a finite-dimensional real inner product space has mean
`0` and covariance bilinear form `innerSL ℝ`. -/
theorem stdGaussian_mean_and_covariance {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (∫ x, x ∂stdGaussian E) = 0 ∧ covarianceBilin (stdGaussian E) = innerSL ℝ :=
  ⟨integral_id_stdGaussian, covarianceBilin_stdGaussian⟩

/-- On `EuclideanSpace ℝ ι`, the centered multivariate Gaussian with identity covariance
matrix `1` coincides with `stdGaussian (EuclideanSpace ℝ ι)`. -/
theorem multivariateGaussian_zero_one_eq_stdGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    multivariateGaussian 0 (1 : Matrix ι ι ℝ) = stdGaussian (EuclideanSpace ℝ ι) :=
  multivariateGaussian_zero_one

private lemma posSemidef_mul_transpose_same {ι : Type*} [Fintype ι]
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (A : Matrix ι ι ℝ) :
    (A * C * A.transpose).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    have hCsymm : C.transpose = C := by
      simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hC.isHermitian
    rw [hCsymm]
  · have hquad : star x ⬝ᵥ (A * C * A.transpose) *ᵥ x =
        star (A.transpose *ᵥ x) ⬝ᵥ C *ᵥ (A.transpose *ᵥ x) := by
      simp only [star_trivial, ← Matrix.mulVec_mulVec]
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [hquad]
    exact hC.dotProduct_mulVec_nonneg (A.transpose *ᵥ x)

/-- Pushforward of a multivariate Gaussian measure `multivariateGaussian m C` (`C` positive
semidefinite) on `EuclideanSpace ℝ ι` under the affine map `x ↦ A x + b` is the multivariate
Gaussian measure with mean `A m + b` and covariance matrix `A * C * A.transpose`. -/
theorem multivariateGaussian_map_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m b : EuclideanSpace ℝ ι) {C : Matrix ι ι ℝ} (hC : C.PosSemidef)
    (A : Matrix ι ι ℝ) :
    (multivariateGaussian m C).map (fun x ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) + b) =
      multivariateGaussian (WithLp.toLp 2 (A *ᵥ WithLp.ofLp m) + b) (A * C * A.transpose) := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hfun : (fun x : EuclideanSpace ℝ ι ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp x) + b) =
      (fun y : EuclideanSpace ℝ ι ↦ b + y) ∘ L := by
    ext x i
    simp [L, Matrix.ofLp_toEuclideanCLM, add_comm]
  rw [hfun, ← Measure.map_map (measurable_const_add b) L.continuous.measurable]
  have hACA : (A * C * A.transpose).PosSemidef := posSemidef_mul_transpose_same hC A
  apply IsGaussian.ext
  · change (∫ y, y ∂((multivariateGaussian m C).map L).map (fun y ↦ b + y)) =
      ∫ y, y ∂multivariateGaussian (WithLp.toLp 2 (A *ᵥ WithLp.ofLp m) + b)
        (A * C * A.transpose)
    rw [integral_id_multivariateGaussian, integral_map (by fun_prop) (by fun_prop),
      integral_add (integrable_const b) IsGaussian.integrable_fun_id, integral_const]
    have hprob : IsProbabilityMeasure ((multivariateGaussian m C).map L) := inferInstance
    rw [L.integral_id_map IsGaussian.integrable_id, integral_id_multivariateGaussian]
    ext i
    simp [L, Matrix.ofLp_toEuclideanCLM, add_comm]
  · ext u v
    rw [covarianceBilin_map_const_add,
      covarianceBilin_map IsGaussian.memLp_two_id L u v,
      covarianceBilin_multivariateGaussian hC,
      covarianceBilin_multivariateGaussian hACA]
    have hadj : ∀ w : EuclideanSpace ℝ ι,
        WithLp.ofLp (L.adjoint w) = A.transpose *ᵥ WithLp.ofLp w := by
      intro w
      have hinner : ∀ z : EuclideanSpace ℝ ι,
          ⟪L.adjoint w, z⟫_ℝ = ⟪WithLp.toLp 2 (A.transpose *ᵥ WithLp.ofLp w), z⟫_ℝ := by
        intro z
        rw [ContinuousLinearMap.adjoint_inner_left, EuclideanSpace.inner_eq_star_dotProduct,
          EuclideanSpace.inner_eq_star_dotProduct]
        simp only [L, Matrix.ofLp_toEuclideanCLM, star_trivial]
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      exact congrArg WithLp.ofLp (ext_inner_right ℝ hinner)
    rw [hadj u, hadj v]
    simp only [← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec u.ofLp A, ← Matrix.mulVec_transpose A u.ofLp]

/-- Every positive semidefinite matrix `A` on `ι` admits a symmetric square root `S` with
`A = S.transpose * S` such that pushing `stdGaussian (EuclideanSpace ℝ ι)` forward along
`x ↦ S x + b` yields `multivariateGaussian b A`. -/
theorem exists_sqrt_stdGaussian_map_eq_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] (b : EuclideanSpace ℝ ι) {A : Matrix ι ι ℝ} (hA : A.PosSemidef) :
    ∃ S : Matrix ι ι ℝ, A = S.transpose * S ∧
      (stdGaussian (EuclideanSpace ℝ ι)).map
        (fun x ↦ WithLp.toLp 2 (S *ᵥ WithLp.ofLp x) + b) = multivariateGaussian b A := by
  let S : Matrix ι ι ℝ := CFC.sqrt A
  have hS_pos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_symm : S.transpose = S := by
    simpa [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hS_pos.isHermitian
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  refine ⟨S, by rw [hS_symm, hSS], ?_⟩
  rw [← multivariateGaussian_zero_one,
    multivariateGaussian_map_affine 0 b Matrix.PosSemidef.one S]
  simp [hS_symm, hSS]

end GaussianMeasuresAndCharFun

/-! ### Gram matrices and the Brownian Gaussian projective family -/

section GramAndBrownianProjectiveFamily

/-- Quadratic-form identity for Gram matrices in a real inner product space: for any finite
family `v : ι → V` and vector `t : ι → ℝ`,
`t ⬝ᵥ (Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ) *ᵥ t = ‖∑ i, t i • v i‖ ^ 2`. -/
theorem gramMatrix_dotProduct_mulVec_eq_norm_sq {ι V : Type*} [Fintype ι]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : ι → V) (t : ι → ℝ) :
    t ⬝ᵥ (Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ) *ᵥ t = ‖∑ i, t i • v i‖ ^ 2 := by
  calc
    t ⬝ᵥ (Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ) *ᵥ t
        = ∑ i, t i * ∑ j, ⟪v i, v j⟫_ℝ * t j := by
          simp [dotProduct, Matrix.mulVec]
    _ = ∑ i, ∑ j, t i * (t j * ⟪v i, v j⟫_ℝ) := by
          congr with i
          rw [Finset.mul_sum]
          congr with j
          ring
    _ = ⟪∑ i, t i • v i, ∑ j, t j • v j⟫_ℝ := by
          rw [sum_inner]
          congr with i
          rw [inner_sum]
          congr with j
          rw [real_inner_smul_left, real_inner_smul_right]
    _ = ‖∑ i, t i • v i‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- Every finite Gram matrix `G_{ij} = ⟪v i, v j⟫_ℝ` of vectors in a real inner product space
is positive semidefinite. -/
theorem posSemidef_gramMatrix {ι V : Type*} [Finite ι] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (v : ι → V) :
    (Matrix.of fun i j ↦ ⟪v i, v j⟫_ℝ).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun t ↦ ?_
  · ext i j
    simp [real_inner_comm]
  · simp only [star_trivial, gramMatrix_dotProduct_mulVec_eq_norm_sq]
    positivity

/-- Lebesgue integral of the product of indicator functions `1_{[0, s]}` and `1_{[0, t]}` on
`ℝ` equals `min s t` for all `s, t : ℝ≥0`. -/
theorem integral_indicator_Icc_mul_eq_min (s t : ℝ≥0) :
    ∫ x : ℝ, (Set.Icc (0 : ℝ) s).indicator (1 : ℝ → ℝ) x *
      (Set.Icc (0 : ℝ) t).indicator (1 : ℝ → ℝ) x = min (s : ℝ) (t : ℝ) := by
  have hprod : (fun x : ℝ ↦ (Set.Icc (0 : ℝ) s).indicator (1 : ℝ → ℝ) x *
        (Set.Icc (0 : ℝ) t).indicator (1 : ℝ → ℝ) x) =
      (Set.Icc (0 : ℝ) (min (s : ℝ) (t : ℝ))).indicator (1 : ℝ → ℝ) := by
    ext x
    rw [← Set.inter_indicator_mul, Set.Icc_inter_Icc, max_self]
    simp only [Pi.one_apply, mul_one]
    rfl
  rw [hprod, integral_indicator_one measurableSet_Icc, Real.volume_real_Icc_of_le (by positivity),
    sub_zero]

/-- In `Lp ℝ 2 volume`, the inner product of the indicator functions `1_{[0, s]}` and
`1_{[0, t]}` equals `min s t`. -/
theorem inner_indicatorLp_Icc_eq_min (s t : ℝ≥0) :
    ⟪indicatorConstLp 2 (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) s)
        measurableSet_Icc isCompact_Icc.measure_ne_top (1 : ℝ),
      indicatorConstLp 2 (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) t)
        measurableSet_Icc isCompact_Icc.measure_ne_top (1 : ℝ)⟫_ℝ = min (s : ℝ) (t : ℝ) := by
  rw [L2.inner_def, ← integral_indicator_Icc_mul_eq_min s t]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) s)))
      (hμs := isCompact_Icc.measure_ne_top) (c := (1 : ℝ)),
    indicatorConstLp_coeFn (p := 2) (μ := (volume : Measure ℝ))
      (hs := (measurableSet_Icc : MeasurableSet (Set.Icc (0 : ℝ) t)))
      (hμs := isCompact_Icc.measure_ne_top) (c := (1 : ℝ))] with x hxs hxt
  rw [hxs, hxt, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
    mul_comm]
  rfl

/-- Positive semidefiniteness of the Brownian covariance matrix `(covMatrix I)_{s, t} = min s t`,
established directly by realizing `BrownianReal.covMatrix I` as the Gram matrix of
`(1_{[0, t]})_{t ∈ I}` in `Lp ℝ 2 volume`. -/
theorem posSemidef_brownianCovMatrix (I : Finset ℝ≥0) :
    (BrownianReal.covMatrix I).PosSemidef := by
  let v : I → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦
    indicatorConstLp 2 (μ := (volume : Measure ℝ)) (s := Set.Icc (0 : ℝ) (s : ℝ≥0))
      measurableSet_Icc isCompact_Icc.measure_ne_top (1 : ℝ)
  have hgram : BrownianReal.covMatrix I = Matrix.of fun s t : I ↦ ⟪v s, v t⟫_ℝ := by
    ext s t
    rw [BrownianReal.covMatrix_apply, NNReal.coe_min, Matrix.of_apply,
      ← inner_indicatorLp_Icc_eq_min s.1 t.1]
  rw [hgram]
  exact posSemidef_gramMatrix v

/-- The centered multivariate Gaussian measures `BrownianReal.projectiveFamily` with covariance
matrices `min s t` form a projective family of finite-dimensional distributions indexed by
`Finset ℝ≥0`. -/
theorem isProjectiveMeasureFamily_brownianProjectiveFamily :
    IsProjectiveMeasureFamily (α := fun _ : ℝ≥0 ↦ ℝ) BrownianReal.projectiveFamily := by
  intro I J hJI
  rw [← (BrownianReal.measurePreserving_ofLp_multivariateGaussian I).map_eq, Measure.map_map]
  · have hcomp : (Finset.restrict₂ (π := fun _ : ℝ≥0 ↦ ℝ) hJI ∘ WithLp.ofLp) =
        WithLp.ofLp ∘ EuclideanSpace.restrict₂ hJI := by ext x i; rfl
    rw [hcomp, ((BrownianReal.measurePreserving_ofLp_multivariateGaussian J).comp
      (measurePreserving_restrict₂_multivariateGaussian
        (posSemidef_brownianCovMatrix I) hJI)).map_eq]
  · exact Finset.measurable_restrict₂ _
  · fun_prop

end GramAndBrownianProjectiveFamily

end Papers.arxiv_2511_20118
