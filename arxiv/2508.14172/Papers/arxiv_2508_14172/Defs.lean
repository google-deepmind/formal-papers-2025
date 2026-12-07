module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wouter Buijsman, "Average weighted ratio of
   consecutive level spacings for infinite-dimensional orthogonal random matrices",
   arXiv:2508.14172 (v2), https://arxiv.org/abs/2508.14172v2, DOI:
   https://doi.org/10.1103/ny3r-6cmg. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Algebra.Star

/-!
# Core Definitions for Average Weighted Ratio of Consecutive Level Spacings

This module defines the level-spacing ratio $r_n = s_{n+1} / s_n$, the logarithmically weighted
ratio $q_n = \ln(1 + r_n)$, expectation functionals over spacing and ratio densities, Wigner
surmise and Wigner surmise-inspired probability densities for Dyson indices $\beta \in \{1, 2, 4\}$,
Poissonian (Erlang) spacing and ratio densities, the Painlevé V $\sigma$-system, asymptotic
boundary condition, and Fredholm gap probabilities $E_\beta(s)$ for infinite-dimensional random
matrices, the Ginibre and circular ensemble probability measures ($\mathrm{GinUE}_N$,
$\mathrm{CUE}_N$, $\mathrm{COE}_N$), and the complex dilogarithm contour integral.

## Main declarations

* `Papers.arxiv_2508_14172.spacingRatio`: ratio $r = s_2 / s_1$ of consecutive level spacings.
* `Papers.arxiv_2508_14172.weightedSpacingRatio`: logarithmically weighted ratio $q = \ln(1 + r)$.
* `Papers.arxiv_2508_14172.expectedWeightedRatioFromRatioDensity`: expectation
  $\int_0^\infty \ln(1 + r) P(r)\,dr$.
* `Papers.arxiv_2508_14172.expectedWeightedRatioFromSpacingDensities`: orthogonal expectation
  $\int_0^\infty (\frac{1}{2} P_4(s/2) - P_1(s)) \ln(s)\,ds$.
* `Papers.arxiv_2508_14172.wignerSpacingParamB`,
  `Papers.arxiv_2508_14172.wignerSpacingParamA`,
  `Papers.arxiv_2508_14172.wignerSpacingDensity`: two-dimensional Wigner surmise density
  $P_{W,\beta}(s) = A_\beta s^\beta e^{-B_\beta s^2}$.
* `Papers.arxiv_2508_14172.wignerRatioDensity`,
  `Papers.arxiv_2508_14172.wignerRatioNormConstOne`,
  `Papers.arxiv_2508_14172.wignerRatioNormConstTwo`,
  `Papers.arxiv_2508_14172.wignerRatioNormConstFour`: three-dimensional Wigner surmise-inspired
  ratio density $P_{W,\beta}(r)$ and normalization constants.
* `Papers.arxiv_2508_14172.erlangSpacingDensity`,
  `Papers.arxiv_2508_14172.poissonRatioDensity`: Poissonian $n$-fold spacing density
  $P_{P,n}(s)$ and consecutive ratio density $P_P(r)$.
* `Papers.arxiv_2508_14172.wignerLogRatioDensity`,
  `Papers.arxiv_2508_14172.poissonLogRatioDensity`: induced probability densities of
  $q = \ln(1 + r)$.
* `Papers.arxiv_2508_14172.IsPainleveVSineKernelSigma`,
  `Papers.arxiv_2508_14172.HasPainleveVSineKernelAsymptotics`,
  `Papers.arxiv_2508_14172.unitaryGapProb`,
  `Papers.arxiv_2508_14172.unitarySpacingFromSigma`,
  `Papers.arxiv_2508_14172.orthogonalGapProb`,
  `Papers.arxiv_2508_14172.symplecticHalfGapProb`: Painlevé V $\sigma$-system, small-$t$
  boundary asymptotics, and Fredholm gap probabilities $E_\beta(s)$ for $\beta \in \{1, 2, 4\}$.
* `Papers.arxiv_2508_14172.ginibreUnitaryMeasure`,
  `Papers.arxiv_2508_14172.cueMeasure`,
  `Papers.arxiv_2508_14172.coeMeasure`: Ginibre unitary ($\mathrm{GinUE}_N$), circular unitary
  ($\mathrm{CUE}_N$), and circular orthogonal ($\mathrm{COE}_N$) ensemble measures.
* `Papers.arxiv_2508_14172.dilogContourIntegral`: contour integral representation of
  $\mathrm{Li}_2(z)$.

## Source correspondence

Corresponds to `average-ratio.tex` (`arXiv:2508.14172v2`):
* Eqs. (1)–(4): `spacingRatio`,
  `weightedSpacingRatio`, `expectedWeightedRatioFromRatioDensity`,
  `expectedWeightedRatioFromSpacingDensities`.
* Eq. (5): `wignerSpacingParamB`, `wignerSpacingParamA`,
  `wignerSpacingDensity`.
* Eq. (8): `wignerRatioDensity`,
  `wignerRatioNormConstOne`, `wignerRatioNormConstTwo`, `wignerRatioNormConstFour`.
* Eqs. (11), (14), (15): `erlangSpacingDensity`,
  `poissonRatioDensity`, `wignerLogRatioDensity`, `poissonLogRatioDensity`.
* Eqs. (17)–(23):
  `IsPainleveVSineKernelSigma`, `HasPainleveVSineKernelAsymptotics`, `unitaryGapProb`,
  `unitarySpacingFromSigma`, `orthogonalGapProb`, `symplecticHalfGapProb`.
* Eqs. (24)–(26): `ginibreUnitaryMeasure`, `cueMeasure`, `coeMeasure`.
* Appendix Eq. (29): `dilogContourIntegral`.
-/

@[expose] public section

namespace Papers.arxiv_2508_14172

open Filter MeasureTheory Set
open scoped Topology

/-! ### Spacing Ratios and Expectation Functionals -/

/-- Ratio $r = s_2 / s_1$ of two consecutive level spacings $s_1, s_2$. -/
noncomputable def spacingRatio (s₁ s₂ : ℝ) : ℝ := s₂ / s₁

theorem spacingRatio_def (s₁ s₂ : ℝ) : spacingRatio s₁ s₂ = s₂ / s₁ := rfl

@[simp]
theorem spacingRatio_apply (s₁ s₂ : ℝ) : spacingRatio s₁ s₂ = s₂ / s₁ := rfl

/-- Logarithmically weighted ratio $q = \ln(1 + r)$ of consecutive level spacings $s_1, s_2$. -/
noncomputable def weightedSpacingRatio (s₁ s₂ : ℝ) : ℝ :=
  Real.log (1 + spacingRatio s₁ s₂)

theorem weightedSpacingRatio_def (s₁ s₂ : ℝ) :
    weightedSpacingRatio s₁ s₂ = Real.log (1 + spacingRatio s₁ s₂) := rfl

@[simp]
theorem weightedSpacingRatio_apply (s₁ s₂ : ℝ) :
    weightedSpacingRatio s₁ s₂ = Real.log (1 + s₂ / s₁) := rfl

/-- Average of $q = \ln(1 + r)$ with respect to a ratio probability density $P(r)$ on
$(0, \infty)$. -/
noncomputable def expectedWeightedRatioFromRatioDensity (P_r : ℝ → ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) * P_r r

theorem expectedWeightedRatioFromRatioDensity_def (P_r : ℝ → ℝ) :
    expectedWeightedRatioFromRatioDensity P_r =
      ∫ r in Set.Ioi (0 : ℝ), Real.log (1 + r) * P_r r := rfl

/-- Average of $q$ for orthogonal ensembles expressed via single-spacing density $P_1(s)$ and
symplectic spacing density $P_4(s)$: $\int_0^\infty (\frac{1}{2} P_4(s/2) - P_1(s)) \ln(s)\,ds$. -/
noncomputable def expectedWeightedRatioFromSpacingDensities (P₁ P₄ : ℝ → ℝ) : ℝ :=
  ∫ s in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * P₄ (s / 2) - P₁ s) * Real.log s

theorem expectedWeightedRatioFromSpacingDensities_def (P₁ P₄ : ℝ → ℝ) :
    expectedWeightedRatioFromSpacingDensities P₁ P₄ =
      ∫ s in Set.Ioi (0 : ℝ), ((1 / 2 : ℝ) * P₄ (s / 2) - P₁ s) * Real.log s := rfl

/-! ### Wigner Surmise and Wigner Surmise-Inspired Densities -/

/-- Scale parameter $B_\beta = (\Gamma((\beta + 2)/2) / \Gamma((\beta + 1)/2))^2$ fixing unit mean
spacing in the Wigner surmise $P_{W,\beta}(s) = A_\beta s^\beta e^{-B_\beta s^2}$. -/
noncomputable def wignerSpacingParamB (β : ℝ) : ℝ :=
  (Real.Gamma ((β + 2) / 2) / Real.Gamma ((β + 1) / 2)) ^ 2

theorem wignerSpacingParamB_def (β : ℝ) :
    wignerSpacingParamB β =
      (Real.Gamma ((β + 2) / 2) / Real.Gamma ((β + 1) / 2)) ^ 2 := rfl

/-- Normalization constant $A_\beta = 2 B_\beta^{(\beta + 1)/2} / \Gamma((\beta + 1)/2)$ in the
Wigner surmise $P_{W,\beta}(s) = A_\beta s^\beta e^{-B_\beta s^2}$. -/
noncomputable def wignerSpacingParamA (β : ℝ) : ℝ :=
  2 * (wignerSpacingParamB β) ^ ((β + 1) / 2) / Real.Gamma ((β + 1) / 2)

theorem wignerSpacingParamA_def (β : ℝ) :
    wignerSpacingParamA β =
      2 * (wignerSpacingParamB β) ^ ((β + 1) / 2) / Real.Gamma ((β + 1) / 2) := rfl

/-- Two-dimensional Wigner surmise level spacing density
$P_{W,\beta}(s) = A_\beta s^\beta e^{-B_\beta s^2}$ for $s > 0$. -/
noncomputable def wignerSpacingDensity (β s : ℝ) : ℝ :=
  wignerSpacingParamA β * s ^ β * Real.exp (-wignerSpacingParamB β * s ^ 2)

theorem wignerSpacingDensity_def (β s : ℝ) :
    wignerSpacingDensity β s =
      wignerSpacingParamA β * s ^ β * Real.exp (-wignerSpacingParamB β * s ^ 2) := rfl

/-- Three-dimensional Wigner surmise-inspired ratio density
$P_{W,\beta}(r) = \frac{1}{Z} \frac{(r + r^2)^\beta}{(1 + r + r^2)^{1 + 3\beta/2}}$. -/
noncomputable def wignerRatioDensity (β Z r : ℝ) : ℝ :=
  (1 / Z) * ((r + r ^ 2) ^ β / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * β))

theorem wignerRatioDensity_def (β Z r : ℝ) :
    wignerRatioDensity β Z r =
      (1 / Z) * ((r + r ^ 2) ^ β / (1 + r + r ^ 2) ^ (1 + (3 / 2 : ℝ) * β)) := rfl

/-- Normalization constant $Z_1 = 8 / 27$ for the orthogonal ($\beta = 1$) Wigner surmise-inspired
ratio distribution. -/
noncomputable def wignerRatioNormConstOne : ℝ := 8 / 27

theorem wignerRatioNormConstOne_def : wignerRatioNormConstOne = 8 / 27 := rfl

/-- Normalization constant $Z_2 = 4\pi / (81\sqrt{3})$ for the unitary ($\beta = 2$) Wigner
surmise-inspired ratio distribution. -/
noncomputable def wignerRatioNormConstTwo : ℝ := 4 * Real.pi / (81 * Real.sqrt 3)

theorem wignerRatioNormConstTwo_def :
    wignerRatioNormConstTwo = 4 * Real.pi / (81 * Real.sqrt 3) := rfl

/-- Normalization constant $Z_4 = 4\pi / (729\sqrt{3})$ for the symplectic ($\beta = 4$) Wigner
surmise-inspired ratio distribution. -/
noncomputable def wignerRatioNormConstFour : ℝ := 4 * Real.pi / (729 * Real.sqrt 3)

theorem wignerRatioNormConstFour_def :
    wignerRatioNormConstFour = 4 * Real.pi / (729 * Real.sqrt 3) := rfl

/-! ### Poissonian Densities and Induced $q$-Densities -/

/-- Erlang distribution $P_{P,n}(s) = \frac{s^{n - 1} e^{-s}}{(n - 1)!}$ for the sum of $n$
consecutive Poissonian level spacings with unit mean. -/
noncomputable def erlangSpacingDensity (n : ℕ) (s : ℝ) : ℝ :=
  s ^ (n - 1) * Real.exp (-s) / (Nat.factorial (n - 1) : ℝ)

theorem erlangSpacingDensity_def (n : ℕ) (s : ℝ) :
    erlangSpacingDensity n s =
      s ^ (n - 1) * Real.exp (-s) / (Nat.factorial (n - 1) : ℝ) := rfl

/-- Poissonian consecutive level spacing ratio density $P_P(r) = (1 + r)^{-2}$. -/
noncomputable def poissonRatioDensity (r : ℝ) : ℝ := 1 / (1 + r) ^ 2

theorem poissonRatioDensity_def (r : ℝ) : poissonRatioDensity r = 1 / (1 + r) ^ 2 := rfl

/-- Probability density $P_{W,\beta}(q)$ of $q = \ln(1 + r)$ induced by the Wigner
surmise-inspired ratio distribution under $r = e^q - 1$. -/
noncomputable def wignerLogRatioDensity (β Z q : ℝ) : ℝ :=
  Real.exp q * wignerRatioDensity β Z (Real.exp q - 1)

theorem wignerLogRatioDensity_def (β Z q : ℝ) :
    wignerLogRatioDensity β Z q =
      Real.exp q * wignerRatioDensity β Z (Real.exp q - 1) := rfl

/-- Probability density $P_P(q) = e^{-q}$ of $q = \ln(1 + r)$ for Poissonian level statistics. -/
noncomputable def poissonLogRatioDensity (q : ℝ) : ℝ := Real.exp (-q)

theorem poissonLogRatioDensity_def (q : ℝ) : poissonLogRatioDensity q = Real.exp (-q) := rfl

/-! ### Painlevé V $\sigma$-System and Fredholm Gap Probabilities -/

/-- Predicate expressing that $\sigma : \mathbb{R} \to \mathbb{R}$ solves the Jimbo–Miwa–Mori–Sato
Painlevé V $\sigma$-equation (Eq. 17 of `arXiv:2508.14172v2`)
$\sigma''(t) = -\frac{2}{t}\sqrt{(\sigma(t) - t\sigma'(t))(t\sigma'(t) - \sigma(t) + \sigma'(t)^2)}$
with nonnegative radicand on a subset $I \subseteq (0, \infty)$. -/
def IsPainleveVSineKernelSigma (σ : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I,
    DifferentiableAt ℝ σ t ∧
    DifferentiableAt ℝ (deriv σ) t ∧
    0 ≤ (σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2) ∧
    deriv (deriv σ) t =
      -(2 / t) * Real.sqrt
        ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2))

theorem isPainleveVSineKernelSigma_def (σ : ℝ → ℝ) (I : Set ℝ) :
    IsPainleveVSineKernelSigma σ I ↔
      ∀ t ∈ I,
        DifferentiableAt ℝ σ t ∧
        DifferentiableAt ℝ (deriv σ) t ∧
        0 ≤ (σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2) ∧
        deriv (deriv σ) t =
          -(2 / t) * Real.sqrt
            ((σ t - t * deriv σ t) * (t * deriv σ t - σ t + (deriv σ t) ^ 2)) := Iff.rfl

/-- Small-$t$ boundary condition (Eq. 18 of `arXiv:2508.14172v2`)
$\sigma(t) = -\frac{t}{\pi} - \bigl(\frac{t}{\pi}\bigr)^2 + o(t^2)$ as $t \to 0^+$. -/
def HasPainleveVSineKernelAsymptotics (σ : ℝ → ℝ) : Prop :=
  Tendsto (fun t : ℝ ↦ (σ t + t / Real.pi + (t / Real.pi) ^ 2) / t ^ 2)
    (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)

theorem hasPainleveVSineKernelAsymptotics_def (σ : ℝ → ℝ) :
    HasPainleveVSineKernelAsymptotics σ ↔
      Tendsto (fun t : ℝ ↦ (σ t + t / Real.pi + (t / Real.pi) ^ 2) / t ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := Iff.rfl

/-- Fredholm gap probability $E_2(s) = \exp\bigl(\int_0^{\pi s} \frac{\sigma(t)}{t}\,dt\bigr)$
for infinite-dimensional unitary random matrices (Eq. 20 of `arXiv:2508.14172v2`). -/
noncomputable def unitaryGapProb (σ : ℝ → ℝ) (s : ℝ) : ℝ :=
  Real.exp (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), σ t / t)

theorem unitaryGapProb_def (σ : ℝ → ℝ) (s : ℝ) :
    unitaryGapProb σ s =
      Real.exp (∫ t in Set.Ioc (0 : ℝ) (Real.pi * s), σ t / t) := rfl

/-- Explicit Painlevé V formula
$P_2(s) = \frac{1}{s^2}(\pi s\,\sigma'(\pi s) - \sigma(\pi s) + \sigma(\pi s)^2) E_2(s)$
for the level spacing density of infinite-dimensional unitary random matrices (Eq. 21 of
`arXiv:2508.14172v2`). -/
noncomputable def unitarySpacingFromSigma (σ σ' : ℝ → ℝ) (s : ℝ) : ℝ :=
  (1 / s ^ 2) * (Real.pi * s * σ' (Real.pi * s) - σ (Real.pi * s) + (σ (Real.pi * s)) ^ 2) *
    unitaryGapProb σ s

theorem unitarySpacingFromSigma_def (σ σ' : ℝ → ℝ) (s : ℝ) :
    unitarySpacingFromSigma σ σ' s =
      (1 / s ^ 2) * (Real.pi * s * σ' (Real.pi * s) - σ (Real.pi * s) + (σ (Real.pi * s)) ^ 2) *
        unitaryGapProb σ s := rfl

/-- Dyson–Mehta–Forrester expression for the orthogonal ($\beta = 1$) gap probability $E_1(s)$ in
terms of $E_2(s)$ and $\sigma(t)$ (Eq. 22 of `arXiv:2508.14172v2`). Since
$\frac{d}{dt}(\sigma(t)/t) \le 0$ on $(0, \infty)$, evaluating Eq. (22) with the
negative-imaginary square-root branch $(\cdot)^{1/2} = -i\sqrt{-\,\cdot}$ is equivalent, under
Lean's principal half-power $z^{1/2}$ (which maps $x \le 0$ to $+i\sqrt{-x}$), to using the
prefactor $+\frac{i}{2}$, yielding $E_1(s) = \sqrt{E_2(s)} \exp(-\Psi(s))$ with
$E_1'(0^+) = -1$. -/
noncomputable def orthogonalGapProb (σ : ℝ → ℝ) (s : ℝ) : ℂ :=
  (Real.sqrt (unitaryGapProb σ s) : ℂ) *
    Complex.exp ((Complex.I / 2) *
      ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
        ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2))

theorem orthogonalGapProb_def (σ : ℝ → ℝ) (s : ℝ) :
    orthogonalGapProb σ s =
      (Real.sqrt (unitaryGapProb σ s) : ℂ) *
        Complex.exp ((Complex.I / 2) *
          ∫ t in Set.Ioc (0 : ℝ) (Real.pi * s),
            ((deriv (fun u : ℝ ↦ σ u / u) t : ℝ) : ℂ) ^ ((1 : ℂ) / 2)) := rfl

/-- Dyson–Mehta–Forrester relation $E_4(s/2) = \frac{1}{2}(E_1(s) + E_2(s) / E_1(s))$ linking
symplectic and orthogonal gap probabilities (Eq. 23 of `arXiv:2508.14172v2`). -/
noncomputable def symplecticHalfGapProb (E₁ E₂ : ℝ → ℂ) (s : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (E₁ s + E₂ s / E₁ s)

theorem symplecticHalfGapProb_def (E₁ E₂ : ℝ → ℂ) (s : ℝ) :
    symplecticHalfGapProb E₁ E₂ s = (1 / 2 : ℂ) * (E₁ s + E₂ s / E₁ s) := rfl

/-! ### Ginibre and Circular Random Matrix Ensembles (Section 5) -/

/-- Ginibre unitary ensemble ($\mathrm{GinUE}_N$) probability measure on $N \times N$ complex
matrices whose entries have independent standard normal ($\mathcal{N}(0, 1)$) real and imaginary
parts (Eq. 24 of `arXiv:2508.14172v2`). -/
noncomputable def ginibreUnitaryMeasure (N : ℕ) :
    @Measure (Matrix (Fin N) (Fin N) ℂ) (borel (Matrix (Fin N) (Fin N) ℂ)) :=
  @Measure.map _ _ MeasurableSpace.pi (borel (Matrix (Fin N) (Fin N) ℂ))
    (fun (x : Fin N × Fin N × Bool → ℝ) ↦
      Matrix.of fun (i j : Fin N) ↦ (⟨x (i, j, true), x (i, j, false)⟩ : ℂ))
    (Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1)

theorem ginibreUnitaryMeasure_def (N : ℕ) :
    ginibreUnitaryMeasure N =
      @Measure.map _ _ MeasurableSpace.pi (borel (Matrix (Fin N) (Fin N) ℂ))
        (fun (x : Fin N × Fin N × Bool → ℝ) ↦
          Matrix.of fun (i j : Fin N) ↦ (⟨x (i, j, true), x (i, j, false)⟩ : ℂ))
        (Measure.pi fun _ : Fin N × Fin N × Bool ↦ ProbabilityTheory.gaussianReal 0 1) := rfl

/-- Circular unitary ensemble ($\mathrm{CUE}_N$) normalized Haar probability measure on the
compact unitary group $U(N)$ (Eq. 25 of `arXiv:2508.14172v2`). -/
noncomputable def cueMeasure (N : ℕ)
    [IsTopologicalGroup (Matrix.unitaryGroup (Fin N) ℂ)]
    [CompactSpace (Matrix.unitaryGroup (Fin N) ℂ)] :
    @Measure (Matrix.unitaryGroup (Fin N) ℂ) (borel (Matrix.unitaryGroup (Fin N) ℂ)) :=
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) :=
    borel (Matrix.unitaryGroup (Fin N) ℂ)
  have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ))

theorem cueMeasure_def (N : ℕ)
    [IsTopologicalGroup (Matrix.unitaryGroup (Fin N) ℂ)]
    [CompactSpace (Matrix.unitaryGroup (Fin N) ℂ)] :
    cueMeasure N =
      let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) :=
        borel (Matrix.unitaryGroup (Fin N) ℂ)
      have _ : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
      Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts (Matrix.unitaryGroup (Fin N) ℂ)) := rfl

/-- Circular orthogonal ensemble ($\mathrm{COE}_N$) probability measure on $U(N)$ obtained as
the pushforward of $\mathrm{CUE}_N$ under $U \mapsto U^T U$ (Eq. 26 of `arXiv:2508.14172v2`). -/
noncomputable def coeMeasure (N : ℕ)
    [IsTopologicalGroup (Matrix.unitaryGroup (Fin N) ℂ)]
    [CompactSpace (Matrix.unitaryGroup (Fin N) ℂ)] :
    @Measure (Matrix.unitaryGroup (Fin N) ℂ) (borel (Matrix.unitaryGroup (Fin N) ℂ)) :=
  let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) :=
    borel (Matrix.unitaryGroup (Fin N) ℂ)
  (cueMeasure N).map fun U ↦ Matrix.UnitaryGroup.transpose U * U

theorem coeMeasure_def (N : ℕ)
    [IsTopologicalGroup (Matrix.unitaryGroup (Fin N) ℂ)]
    [CompactSpace (Matrix.unitaryGroup (Fin N) ℂ)] :
    coeMeasure N =
      let _ : MeasurableSpace (Matrix.unitaryGroup (Fin N) ℂ) :=
        borel (Matrix.unitaryGroup (Fin N) ℂ)
      (cueMeasure N).map fun U ↦ Matrix.UnitaryGroup.transpose U * U := rfl

/-! ### Complex Dilogarithm Contour Integral -/

/-- Straight-line contour integral $\mathrm{Li}_2(z) = -\int_0^z \frac{\ln(1 - u)}{u}\,du$
parameterized by $u = t z$ for $t \in [0, 1]$ (Appendix Eq. 29 of `arXiv:2508.14172v2`). -/
noncomputable def dilogContourIntegral (z : ℂ) : ℂ :=
  -∫ t : ℝ in (0 : ℝ)..1, (Complex.log (1 - (t : ℂ) * z) / ((t : ℂ) * z)) * z

theorem dilogContourIntegral_def (z : ℂ) :
    dilogContourIntegral z =
      -∫ t : ℝ in (0 : ℝ)..1, (Complex.log (1 - (t : ℂ) * z) / ((t : ℂ) * z)) * z := rfl

end Papers.arxiv_2508_14172
