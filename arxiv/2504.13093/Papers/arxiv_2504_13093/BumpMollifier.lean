module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youssef Lazar, "A lattice point counting
   approach for the study of the number of self-avoiding walks on $\mathbb{Z}^{d}$",
   arXiv:2504.13093v2, https://arxiv.org/abs/2504.13093. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BallFourier
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
public import TauCeti.Analysis.Fourier.PoissonSummation

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Iterated Frequency Convolution and Smooth Compactly Supported Mollifiers

This module develops two general harmonic-analysis tools on finite-dimensional real inner product
spaces and Euclidean spaces $\mathbb{R}^{\iota}$ under standard Lean axioms:

1. **Iterated $L^1 \cap L^2$ frequency convolution**: defines the binary frequency convolution
   `freqConv` and its finite-index fold `iteratedConvFin`, proves congruence
   (`iteratedConvFin_congr`), and establishes by induction on $M$ using the $L^1 \cap L^2$
   product-to-convolution identity (`MeasureTheory.fourierIntegral_mul_eq_convolution`) that the
   Fourier transform of a product $\bigl(\prod_{i=0}^{M-1} f_i\bigr) g$ equals the iterated
   frequency convolution `iteratedConvFin` of the individual Fourier transforms
   (`fourierIntegral_prod_eq_iteratedConvFin`), specializing at $\xi = 0$ to the integral identity
   `iteratedConvFin_zero_eq_integral` (with corollaries for bounded compactly supported functions).
2. **Smooth compactly supported radial mollifiers and Poisson summation**: constructs the radial
   `ContDiffBump` mollifier `radialBump` of inner radius $\varepsilon / 2$ and outer radius
   $\varepsilon$, its $L^1$-normalized complex-valued kernel `complexMollifier`, and the
   mollification operator `mollifyComplex`, proving compact support, $C^{\infty}$ smoothness, unit
   mass, local reproduction on balls where $f$ is constant (`mollifyComplex_eq_of_eq_on_ball`),
   packaging into Schwartz space (`mollifySchwartz`), the Fourier product identity
   `fourierIntegral_mollifyComplex`, convergence of $\widehat{\eta_\varepsilon}(\xi) \to 1$ as
   $\varepsilon \to 0^+$ (`tendsto_fourierIntegral_complexMollifier_one`), and the mollified Poisson
   summation identity over $\mathbb{Z}^{\iota}$ (`tsum_lattice_eq_tsum_fourier_mollified`).

## Main declarations

* `Papers.arxiv_2504_13093.freqConv`, `Papers.arxiv_2504_13093.iteratedConvFin`,
  `Papers.arxiv_2504_13093.iteratedConvFin_congr`: binary and iterated frequency convolutions.
* `Papers.arxiv_2504_13093.fourierIntegral_prod_eq_iteratedConvFin`,
  `Papers.arxiv_2504_13093.iteratedConvFin_zero_eq_integral`: Fourier transform of finite
  products as iterated frequency convolutions and evaluation at the origin.
* `Papers.arxiv_2504_13093.radialBump`, `Papers.arxiv_2504_13093.complexMollifier`,
  `Papers.arxiv_2504_13093.mollifyComplex`, `Papers.arxiv_2504_13093.mollifySchwartz`:
  smooth compactly supported radial mollifier and Schwartz regularization.
* `Papers.arxiv_2504_13093.mollifyComplex_eq_of_eq_on_ball`,
  `Papers.arxiv_2504_13093.fourierIntegral_mollifyComplex`,
  `Papers.arxiv_2504_13093.tendsto_fourierIntegral_complexMollifier_one`,
  `Papers.arxiv_2504_13093.latticePt`,
  `Papers.arxiv_2504_13093.tsum_lattice_eq_tsum_fourier_mollified`: local constancy reproduction,
  Fourier multiplication, approximate identity limit, and Poisson summation on $\mathbb{Z}^{\iota}$.

## Source correspondence

* `main.tex` (`arXiv:2504.13093v2`, Section 3.2, "An approximation
  of $c_n$"): mollifier regularization, Poisson summation, and $m$-fold frequency convolution of
  Fourier transforms.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal FourierTransform Real RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2504_13093

/-! ### Part 1: Iterated L¹ ∩ L² Frequency Convolution -/

/-- Binary frequency convolution `(F * G)(ξ) = ∫ η, F η * G (ξ - η)` on a normed additive
commutative group equipped with a measure. -/
noncomputable def freqConv {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (F G : E → ℂ) (ξ : E) : ℂ :=
  ∫ η, F η * G (ξ - η)

/-- Definitional unfolding lemma for `freqConv`. -/
theorem freqConv_def {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (F G : E → ℂ) (ξ : E) :
    freqConv F G ξ = ∫ η, F η * G (ξ - η) :=
  rfl

/-- Pointwise congruence for binary frequency convolution `freqConv`. -/
theorem freqConv_congr {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {F₁ F₂ G₁ G₂ : E → ℂ} (hF : ∀ x, F₁ x = F₂ x) (hG : ∀ x, G₁ x = G₂ x) (ξ : E) :
    freqConv F₁ G₁ ξ = freqConv F₂ G₂ ξ := by
  simp only [freqConv, hF, hG]

/-- Iterated frequency convolution of a finite family `F : Fin M → E → ℂ` against a tail function
`G : E → ℂ`, folding from index `0` to `M - 1`. -/
noncomputable def iteratedConvFin {E : Type*} [NormedAddCommGroup E] [MeasureSpace E] :
    ∀ {M : ℕ}, (Fin M → E → ℂ) → (E → ℂ) → E → ℂ
  | 0, _, G, v => G v
  | _ + 1, F, G, v => freqConv (F 0) (iteratedConvFin (fun i ↦ F i.succ) G) v

/-- Base case (`M = 0`) of `iteratedConvFin`. -/
@[simp]
theorem iteratedConvFin_zero {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (F : Fin 0 → E → ℂ) (G : E → ℂ) (v : E) :
    iteratedConvFin F G v = G v :=
  rfl

/-- Inductive step (`M + 1`) of `iteratedConvFin`. -/
@[simp]
theorem iteratedConvFin_succ {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {M : ℕ} (F : Fin (M + 1) → E → ℂ) (G : E → ℂ) (v : E) :
    iteratedConvFin F G v = freqConv (F 0) (iteratedConvFin (fun i ↦ F i.succ) G) v :=
  rfl

/-- Pointwise congruence for `iteratedConvFin` in both the finite family `F` and tail `G`. -/
theorem iteratedConvFin_congr {E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    {M : ℕ} {F₁ F₂ : Fin M → E → ℂ} {G₁ G₂ : E → ℂ}
    (hF : ∀ i x, F₁ i x = F₂ i x) (hG : ∀ x, G₁ x = G₂ x) (v : E) :
    iteratedConvFin F₁ G₁ v = iteratedConvFin F₂ G₂ v := by
  induction M generalizing v with
  | zero => exact hG v
  | succ M ih =>
    simp only [iteratedConvFin_succ]
    exact freqConv_congr (hF 0) (fun x ↦ ih (fun i ↦ hF i.succ) x) v

private lemma prod_integrable_memLp_bdd {E : Type*} [MeasureSpace E]
    {M : ℕ} (f : Fin M → E → ℂ) (g : E → ℂ)
    (hf_int : ∀ i, Integrable (f i)) (hf_bdd : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C)
    (hg_int : Integrable g) (hg_sq : MemLp g 2) (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    Integrable (fun x ↦ (∏ i : Fin M, f i x) * g x) ∧
      MemLp (fun x ↦ (∏ i : Fin M, f i x) * g x) 2 ∧
      ∃ C, ∀ x, ‖(∏ i : Fin M, f i x) * g x‖ ≤ C := by
  induction M with
  | zero =>
    simpa using ⟨hg_int, hg_sq, hg_bdd⟩
  | succ M ih =>
    obtain ⟨hh_int, hh_sq, C', hC'⟩ :=
      ih (fun i ↦ f i.succ) (fun i ↦ hf_int i.succ) (fun i ↦ hf_bdd i.succ)
    obtain ⟨C₀, hC₀⟩ := hf_bdd 0
    have hprod_eq : (fun x ↦ (∏ i : Fin (M + 1), f i x) * g x) =
        fun x ↦ f 0 x * ((∏ i : Fin M, f i.succ x) * g x) := by
      ext x
      rw [Fin.prod_univ_succ, mul_assoc]
    rw [hprod_eq]
    have hmeas : AEStronglyMeasurable (fun x ↦ f 0 x * ((∏ i : Fin M, f i.succ x) * g x)) volume :=
      (hf_int 0).aestronglyMeasurable.mul hh_int.aestronglyMeasurable
    refine ⟨hh_int.bdd_mul (hf_int 0).aestronglyMeasurable (.of_forall hC₀), ?_, ?_⟩
    · refine (hh_sq.const_mul (C₀ : ℂ)).mono hmeas (.of_forall fun x ↦ ?_)
      rw [norm_mul (f 0 x), norm_mul (C₀ : ℂ), Complex.norm_real,
        Real.norm_of_nonneg ((norm_nonneg _).trans (hC₀ x))]
      exact mul_le_mul_of_nonneg_right (hC₀ x) (norm_nonneg _)
    · refine ⟨C₀ * C', fun x ↦ ?_⟩
      rw [Fin.prod_univ_succ, mul_assoc, norm_mul (f 0 x)]
      exact mul_le_mul (hC₀ x) (hC' x) (norm_nonneg _) ((norm_nonneg _).trans (hC₀ x))

/-- A bounded, compactly supported, `volume`-a.e. strongly measurable function on a
finite-dimensional inner product space is `Integrable`. -/
theorem integrable_of_hasCompactSupport_bdd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℂ} (hmeas : AEStronglyMeasurable h volume) (hcs : HasCompactSupport h)
    (hbdd : ∃ C, ∀ x, ‖h x‖ ≤ C) :
    Integrable h volume := by
  obtain ⟨C, hC⟩ := hbdd
  have hind : Integrable (Set.indicator (tsupport h) (fun _ ↦ ‖C‖)) volume :=
    (integrableOn_const hcs.isCompact.measure_lt_top.ne).integrable_indicator
      hcs.isCompact.measurableSet
  refine hind.mono' hmeas (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport h
  · simp only [hx, Set.indicator_of_mem]
    exact (hC x).trans (le_abs_self C)
  · have hx0 : h x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [hx, hx0]

/-- A bounded, compactly supported, `volume`-a.e. strongly measurable function on a
finite-dimensional inner product space belongs to `L²(volume)`. -/
theorem memLp_two_of_hasCompactSupport_bdd {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {h : E → ℂ} (hmeas : AEStronglyMeasurable h volume) (hcs : HasCompactSupport h)
    (hbdd : ∃ C, ∀ x, ‖h x‖ ≤ C) :
    MemLp h 2 volume := by
  obtain ⟨C, hC⟩ := hbdd
  have hind : MemLp (Set.indicator (tsupport h) (fun _ ↦ ‖C‖)) 2 volume :=
    memLp_indicator_const 2 hcs.isCompact.measurableSet.nullMeasurableSet ‖C‖
      (Or.inr hcs.isCompact.measure_lt_top.ne)
  refine hind.mono' hmeas (.of_forall fun x ↦ ?_)
  by_cases hx : x ∈ tsupport h
  · simp only [hx, Set.indicator_of_mem]
    exact (hC x).trans (le_abs_self C)
  · have hx0 : h x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    simp [hx, hx0]

/-- **Fourier transform of a finite product as an iterated frequency convolution**: for functions
`f : Fin M → EuclideanSpace ℝ ι → ℂ` and `g : EuclideanSpace ℝ ι → ℂ` in `L¹ ∩ L² ∩ L^∞`, the
Fourier transform of `x ↦ (∏ i, f i x) * g x` equals `iteratedConvFin (fun i ↦ 𝓕 (f i)) (𝓕 g)`. -/
theorem fourierIntegral_prod_eq_iteratedConvFin {ι : Type*} [Fintype ι] {M : ℕ}
    (f : Fin M → EuclideanSpace ℝ ι → ℂ) (g : EuclideanSpace ℝ ι → ℂ)
    (hf_int : ∀ i, Integrable (f i)) (hf_sq : ∀ i, MemLp (f i) 2)
    (hf_bdd : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C)
    (hg_int : Integrable g) (hg_sq : MemLp g 2)
    (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C)
    (v : EuclideanSpace ℝ ι) :
    𝓕 (fun x ↦ (∏ i : Fin M, f i x) * g x) v =
      iteratedConvFin (fun i ↦ 𝓕 (f i)) (𝓕 g) v := by
  induction M generalizing v with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, iteratedConvFin_zero]
  | succ M ih =>
    let h : EuclideanSpace ℝ ι → ℂ := fun x ↦ (∏ i : Fin M, f i.succ x) * g x
    have hprod_eq : (fun x ↦ (∏ i : Fin (M + 1), f i x) * g x) = fun x ↦ f 0 x * h x := by
      ext x
      rw [Fin.prod_univ_succ, mul_assoc]
    obtain ⟨hh_int, hh_sq, _⟩ :=
      prod_integrable_memLp_bdd (fun i ↦ f i.succ) g (fun i ↦ hf_int i.succ)
        (fun i ↦ hf_bdd i.succ) hg_int hg_sq hg_bdd
    rw [hprod_eq, MeasureTheory.fourierIntegral_mul_eq_convolution (hf_int 0) (hf_sq 0)
      hh_int hh_sq v]
    change freqConv (𝓕 (f 0)) (𝓕 h) v = _
    rw [iteratedConvFin_succ]
    refine freqConv_congr (fun _ ↦ rfl) (fun ξ ↦ ?_) v
    exact ih (fun i ↦ f i.succ) (fun i ↦ hf_int i.succ) (fun i ↦ hf_sq i.succ)
      (fun i ↦ hf_bdd i.succ) ξ

/-- **Integral of a finite product as an iterated frequency convolution at `0`**: under
`L¹ ∩ L² ∩ L^∞` hypotheses on `f` and `g`, `iteratedConvFin (fun i ↦ 𝓕 (f i)) (𝓕 g) 0` equals
`∫ x, (∏ i, f i x) * g x`. -/
theorem iteratedConvFin_zero_eq_integral {ι : Type*} [Fintype ι] {M : ℕ}
    (f : Fin M → EuclideanSpace ℝ ι → ℂ) (g : EuclideanSpace ℝ ι → ℂ)
    (hf_int : ∀ i, Integrable (f i)) (hf_sq : ∀ i, MemLp (f i) 2)
    (hf_bdd : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C)
    (hg_int : Integrable g) (hg_sq : MemLp g 2)
    (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    iteratedConvFin (fun i ↦ 𝓕 (f i)) (𝓕 g) 0 =
      ∫ x, (∏ i : Fin M, f i x) * g x := by
  rw [← fourierIntegral_prod_eq_iteratedConvFin f g hf_int hf_sq hf_bdd hg_int hg_sq hg_bdd 0,
    Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp

/-- Compactly supported, bounded, measurable version of
`fourierIntegral_prod_eq_iteratedConvFin`. -/
theorem fourierIntegral_prod_eq_iteratedConvFin_of_hasCompactSupport {ι : Type*} [Fintype ι]
    {M : ℕ} (f : Fin M → EuclideanSpace ℝ ι → ℂ) (g : EuclideanSpace ℝ ι → ℂ)
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) volume)
    (hf_cs : ∀ i, HasCompactSupport (f i))
    (hf_bdd : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_cs : HasCompactSupport g)
    (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C)
    (v : EuclideanSpace ℝ ι) :
    𝓕 (fun x ↦ (∏ i : Fin M, f i x) * g x) v =
      iteratedConvFin (fun i ↦ 𝓕 (f i)) (𝓕 g) v :=
  fourierIntegral_prod_eq_iteratedConvFin f g
    (fun i ↦ integrable_of_hasCompactSupport_bdd (hf_meas i) (hf_cs i) (hf_bdd i))
    (fun i ↦ memLp_two_of_hasCompactSupport_bdd (hf_meas i) (hf_cs i) (hf_bdd i))
    hf_bdd
    (integrable_of_hasCompactSupport_bdd hg_meas hg_cs hg_bdd)
    (memLp_two_of_hasCompactSupport_bdd hg_meas hg_cs hg_bdd)
    hg_bdd v

/-- Compactly supported, bounded, measurable version of `iteratedConvFin_zero_eq_integral`. -/
theorem iteratedConvFin_zero_eq_integral_of_hasCompactSupport {ι : Type*} [Fintype ι]
    {M : ℕ} (f : Fin M → EuclideanSpace ℝ ι → ℂ) (g : EuclideanSpace ℝ ι → ℂ)
    (hf_meas : ∀ i, AEStronglyMeasurable (f i) volume)
    (hf_cs : ∀ i, HasCompactSupport (f i))
    (hf_bdd : ∀ i, ∃ C, ∀ x, ‖f i x‖ ≤ C)
    (hg_meas : AEStronglyMeasurable g volume)
    (hg_cs : HasCompactSupport g)
    (hg_bdd : ∃ C, ∀ x, ‖g x‖ ≤ C) :
    iteratedConvFin (fun i ↦ 𝓕 (f i)) (𝓕 g) 0 =
      ∫ x, (∏ i : Fin M, f i x) * g x :=
  iteratedConvFin_zero_eq_integral f g
    (fun i ↦ integrable_of_hasCompactSupport_bdd (hf_meas i) (hf_cs i) (hf_bdd i))
    (fun i ↦ memLp_two_of_hasCompactSupport_bdd (hf_meas i) (hf_cs i) (hf_bdd i))
    hf_bdd
    (integrable_of_hasCompactSupport_bdd hg_meas hg_cs hg_bdd)
    (memLp_two_of_hasCompactSupport_bdd hg_meas hg_cs hg_bdd)
    hg_bdd

/-! ### Part 2: Smooth Compactly Supported Radial Mollifiers and Poisson Summation -/

/-- Radial smooth bump function centered at `0` with inner radius `ε / 2` and outer radius `ε`. -/
noncomputable def radialBump (E : Type*) [NormedAddCommGroup E]
    (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : E) where
  rIn := ε / 2
  rOut := ε
  rIn_pos := half_pos hε
  rIn_lt_rOut := half_lt_self hε

/-- Inner radius of `radialBump`. -/
@[simp]
theorem radialBump_rIn (E : Type*) [NormedAddCommGroup E]
    (ε : ℝ) (hε : 0 < ε) :
    (radialBump E ε hε).rIn = ε / 2 :=
  rfl

/-- Outer radius of `radialBump`. -/
@[simp]
theorem radialBump_rOut (E : Type*) [NormedAddCommGroup E]
    (ε : ℝ) (hε : 0 < ε) :
    (radialBump E ε hε).rOut = ε :=
  rfl

/-- Complex-valued $L^1$-normalized smooth radial mollifier of support radius `ε` on `E`. -/
noncomputable def complexMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    (x : E) : ℂ :=
  ((radialBump E ε hε).normed volume x : ℂ)

/-- Definitional unfolding lemma for `complexMollifier`. -/
theorem complexMollifier_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    (x : E) :
    complexMollifier E ε hε x = ((radialBump E ε hε).normed volume x : ℂ) :=
  rfl

/-- Convolution mollification `(η_ε * f)(x) = ∫ y, η_ε (x - y) * f y` on `E`. -/
noncomputable def mollifyComplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    (f : E → ℂ) (x : E) : ℂ :=
  ∫ y, complexMollifier E ε hε (x - y) * f y

/-- Definitional unfolding lemma for `mollifyComplex`. -/
theorem mollifyComplex_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    (f : E → ℂ) (x : E) :
    mollifyComplex E ε hε f x = ∫ y, complexMollifier E ε hε (x - y) * f y :=
  rfl

/-- The complex mollifier `complexMollifier E ε hε` has compact support. -/
theorem hasCompactSupport_complexMollifier (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (complexMollifier E ε hε) :=
  (radialBump E ε hε).hasCompactSupport_normed.comp_left Complex.ofReal_zero

/-- The complex mollifier `complexMollifier E ε hε` is $C^{\infty}$ smooth. -/
theorem contDiff_complexMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε) :
    ContDiff ℝ ∞ (complexMollifier E ε hε) :=
  Complex.ofRealCLM.contDiff.comp (radialBump E ε hε).contDiff_normed

/-- The complex mollifier `complexMollifier E ε hε` is `volume`-integrable. -/
theorem integrable_complexMollifier (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε) :
    Integrable (complexMollifier E ε hε) volume :=
  Complex.ofRealCLM.integrable_comp (radialBump E ε hε).integrable_normed

/-- The complex mollifier `complexMollifier E ε hε` has total integral `1`. -/
theorem integral_complexMollifier_eq_one (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ) (hε : 0 < ε) :
    ∫ x, complexMollifier E ε hε x = 1 := by
  change ∫ x, Complex.ofRealCLM ((radialBump E ε hε).normed volume x) = 1
  rw [Complex.ofRealCLM.integral_comp_comm (radialBump E ε hε).integrable_normed,
    (radialBump E ε hε).integral_normed, Complex.ofRealCLM_apply, Complex.ofReal_one]

/-- If `f` is constant on `Metric.ball x₀ ε`, then `mollifyComplex E ε hε f x₀ = f x₀`. -/
theorem mollifyComplex_eq_of_eq_on_ball (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℂ} {x₀ : E}
    (hball : ∀ y ∈ Metric.ball x₀ ε, f y = f x₀) :
    mollifyComplex E ε hε f x₀ = f x₀ := by
  have hcongr : ∀ y : E, complexMollifier E ε hε (x₀ - y) * f y =
      complexMollifier E ε hε (x₀ - y) * f x₀ := by
    intro y
    by_cases hy : y ∈ Metric.ball x₀ ε
    · rw [hball y hy]
    · have hy_out : x₀ - y ∉ Function.support ((radialBump E ε hε).normed volume) := by
        rw [(radialBump E ε hε).support_normed_eq, radialBump_rOut, Metric.mem_ball,
          dist_zero_right, ← dist_eq_norm']
        exact hy
      rw [Function.notMem_support] at hy_out
      simp [complexMollifier, hy_out]
  simp_rw [mollifyComplex, hcongr, integral_mul_const, integral_sub_left_eq_self,
    integral_complexMollifier_eq_one, one_mul]

private lemma mollifyComplex_eq_convolution (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ) (hε : 0 < ε) (f : E → ℂ) :
    mollifyComplex E ε hε f = f ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] complexMollifier E ε hε := by
  ext x
  change (∫ y, complexMollifier E ε hε (x - y) * f y) =
    ∫ y, f y * complexMollifier E ε hε (x - y)
  simp_rw [mul_comm]

/-- If `f` has compact support, then `mollifyComplex E ε hε f` also has compact support. -/
theorem hasCompactSupport_mollifyComplex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℂ} (hcf : HasCompactSupport f) :
    HasCompactSupport (mollifyComplex E ε hε f) := by
  rw [mollifyComplex_eq_convolution]
  exact hcf.convolution (ContinuousLinearMap.mul ℝ ℂ) (hasCompactSupport_complexMollifier E ε hε)

/-- If `f` is `volume`-integrable, then `mollifyComplex E ε hε f` is $C^{\infty}$ smooth. -/
theorem contDiff_mollifyComplex (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    {f : E → ℂ} (hf : Integrable f) :
    ContDiff ℝ ∞ (mollifyComplex E ε hε f) := by
  rw [mollifyComplex_eq_convolution]
  exact (hasCompactSupport_complexMollifier E ε hε).contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℂ) hf.locallyIntegrable (contDiff_complexMollifier E ε hε)

/-- Packages the mollified function `mollifyComplex E ε hε f` as a Schwartz function in `𝓢(E, ℂ)`
when `f` is integrable and compactly supported. -/
noncomputable def mollifySchwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    {f : E → ℂ} (hcf : HasCompactSupport f) (hf : Integrable f) : 𝓢(E, ℂ) :=
  (hasCompactSupport_mollifyComplex E ε hε hcf).toSchwartzMap
    (contDiff_mollifyComplex E ε hε hf)

/-- Pointwise evaluation of `mollifySchwartz`. -/
@[simp]
theorem mollifySchwartz_apply (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ε : ℝ) (hε : 0 < ε)
    {f : E → ℂ} (hcf : HasCompactSupport f) (hf : Integrable f) (x : E) :
    mollifySchwartz E ε hε hcf hf x = mollifyComplex E ε hε f x :=
  rfl

/-- **Fourier transform of a mollified function**: for `f` integrable on `E`,
`𝓕 (mollifyComplex E ε hε f) ξ = 𝓕 (complexMollifier E ε hε) ξ * 𝓕 f ξ`. -/
theorem fourierIntegral_mollifyComplex (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ε : ℝ) (hε : 0 < ε) {f : E → ℂ} (hf : Integrable f) (ξ : E) :
    𝓕 (mollifyComplex E ε hε f) ξ = 𝓕 (complexMollifier E ε hε) ξ * 𝓕 f ξ := by
  set φ := complexMollifier E ε hε
  have hφ : Integrable φ := integrable_complexMollifier E ε hε
  have hφ_cont : Continuous φ := (contDiff_complexMollifier E ε hε).continuous
  let c : E → ℂ := fun x ↦ Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I)
  have hc_apply : ∀ x : E, Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫) * Complex.I) = c x :=
    fun _ ↦ rfl
  have hc_cont : Continuous c := by fun_prop
  have hc_norm : ∀ x : E, ‖c x‖ = 1 := fun x ↦ Complex.norm_exp_ofReal_mul_I _
  have h1 : AEStronglyMeasurable (fun p : E × E ↦ c p.1) (volume.prod volume) :=
    (hc_cont.comp continuous_fst).aestronglyMeasurable
  have h2 : AEStronglyMeasurable (fun p : E × E ↦ φ (p.1 - p.2)) (volume.prod volume) :=
    (hφ_cont.comp (by fun_prop : Continuous fun p : E × E ↦ p.1 - p.2)).aestronglyMeasurable
  have h3 : AEStronglyMeasurable (fun p : E × E ↦ f p.2) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  have hF_meas : AEStronglyMeasurable
      (fun p : E × E ↦ c p.1 * (φ (p.1 - p.2) * f p.2)) (volume.prod volume) :=
    h1.mul (h2.mul h3)
  have hconv_prod : Integrable (fun p : E × E ↦ f p.2 * φ (p.1 - p.2)) (volume.prod volume) :=
    hf.convolution_integrand (ContinuousLinearMap.mul ℝ ℂ) hφ
  have hF_int : Integrable
      (fun p : E × E ↦ c p.1 * (φ (p.1 - p.2) * f p.2)) (volume.prod volume) := by
    refine hconv_prod.norm.mono' hF_meas (.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, hc_norm p.1, one_mul, norm_mul, mul_comm ‖f p.2‖]
  calc 𝓕 (mollifyComplex E ε hε f) ξ
      = ∫ x, c x * ∫ y, φ (x - y) * f y := by
          rw [Real.fourier_eq']
          simp_rw [smul_eq_mul, hc_apply]
          rfl
    _ = ∫ x, ∫ y, c x * (φ (x - y) * f y) := by
          refine integral_congr_ae (.of_forall fun x ↦ ?_)
          exact (integral_const_mul _ _).symm
    _ = ∫ y, ∫ x, c x * (φ (x - y) * f y) :=
          integral_integral_swap hF_int
    _ = ∫ y, ∫ u, c (u + y) * (φ u * f y) := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          have hsub : (∫ u : E, c (u + y) * (φ u * f y)) = ∫ x : E, c x * (φ (x - y) * f y) := by
            rw [← integral_sub_right_eq_self (fun u : E ↦ c (u + y) * (φ u * f y)) y]
            simp only [sub_add_cancel]
          exact hsub.symm
    _ = ∫ y, 𝓕 φ ξ * (c y * f y) := by
          refine integral_congr_ae (.of_forall fun y ↦ ?_)
          dsimp only
          have hsplit : (fun u : E ↦ c (u + y) * (φ u * f y)) =
              fun u : E ↦ (c u * φ u) * (c y * f y) := by
            ext u
            have hcadd : c (u + y) = c u * c y := by
              simp only [c, ← Complex.exp_add]
              congr 1
              rw [inner_add_left]
              push_cast
              ring
            rw [hcadd]
            ring
          rw [hsplit, integral_mul_const, Real.fourier_eq']
          simp_rw [smul_eq_mul, hc_apply]
    _ = 𝓕 φ ξ * 𝓕 f ξ := by
          rw [integral_const_mul, Real.fourier_eq', Real.fourier_eq']
          simp_rw [smul_eq_mul, hc_apply]

/-- **Approximate identity limit on the Fourier side**: for every `ξ : E`,
`𝓕 (complexMollifier E ε h) ξ → 1` as `ε → 0` within `Set.Ioi 0`. -/
theorem tendsto_fourierIntegral_complexMollifier_one (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (ξ : E) :
    Filter.Tendsto (fun ε : ℝ ↦ if h : 0 < ε then 𝓕 (complexMollifier E ε h) ξ else 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  let χ : E → ℂ := fun y ↦ (𝐞 ⟪y, ξ⟫ : ℂ)
  have hχ_cont : Continuous χ := by fun_prop
  let φ : ℝ → ContDiffBump (0 : E) := fun ε ↦
    if h : 0 < ε then radialBump E ε h else radialBump E 1 zero_lt_one
  have hrOut : Tendsto (fun ε : ℝ ↦ (φ ε).rOut) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hid : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    refine hid.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [φ, hε]
  have htend := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hrOut hχ_cont 0
  have hχ0 : χ 0 = 1 := by simp [χ]
  rw [hχ0] at htend
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [φ, hε, ↓reduceDIte, convolution_lsmul, zero_sub, χ, inner_neg_left]
  rw [Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp [complexMollifier, Circle.smul_def, Complex.real_smul, mul_comm]

/-- The standard integer lattice point in `EuclideanSpace ℝ ι` associated to `z : ι → ℤ`. -/
def latticePt {ι : Type*} (z : ι → ℤ) : EuclideanSpace ℝ ι :=
  (WithLp.equiv 2 (ι → ℝ)).symm (fun i ↦ (z i : ℝ))

/-- Coordinate evaluation of `latticePt`. -/
@[simp]
theorem latticePt_apply {ι : Type*} (z : ι → ℤ) (i : ι) :
    latticePt z i = (z i : ℝ) :=
  rfl

private noncomputable def latticeEquiv (ι : Type*) [Fintype ι] :
    (ι → ℤ) ≃ Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis) :=
  ((EuclideanSpace.basisFun ι ℝ).toBasis.restrictScalars ℤ).equivFun.symm.toEquiv

private lemma coe_latticeEquiv {ι : Type*} [Fintype ι] (z : ι → ℤ) :
    ((latticeEquiv ι z :
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun ι ℝ).toBasis)) :
      EuclideanSpace ℝ ι) = latticePt z := by
  let o := EuclideanSpace.basisFun ι ℝ
  apply o.repr.injective
  refine PiLp.ext fun i ↦ ?_
  rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ,
    ← Module.Basis.equivFun_apply]
  change (((o.toBasis.restrictScalars ℤ).equivFun
    ((o.toBasis.restrictScalars ℤ).equivFun.symm z) i : ℤ) : ℝ) = latticePt z i
  rw [LinearEquiv.apply_symm_apply, latticePt_apply]

/-- **Summability of the mollified Fourier series on `ℤ^ι`**: for `f` integrable and compactly
supported on `EuclideanSpace ℝ ι`, the product `𝓕 (complexMollifier _ ε hε) * 𝓕 f` restricted to
`latticePt` is summable over `ι → ℤ`. -/
theorem summable_fourier_mollified_lattice {ι : Type*} [Fintype ι]
    (ε : ℝ) (hε : 0 < ε) {f : EuclideanSpace ℝ ι → ℂ} (hcf : HasCompactSupport f)
    (hf : Integrable f) :
    Summable fun v : ι → ℤ ↦
      𝓕 (complexMollifier (EuclideanSpace ℝ ι) ε hε) (latticePt v) * 𝓕 f (latticePt v) := by
  classical
  let E := EuclideanSpace ℝ ι
  let o := EuclideanSpace.basisFun ι ℝ
  let g := mollifySchwartz E ε hε hcf hf
  have hs : Summable fun ℓ : Submodule.span ℤ (Set.range o) ↦ 𝓕 (g : E → ℂ) ℓ := by
    simpa [SchwartzMap.fourier_coe] using
      ZLattice.summable_poisson_left (Submodule.span ℤ (Set.range o)) (𝓕 g) 0
  rw [← o.coe_toBasis] at hs
  have hs' := (latticeEquiv ι).summable_iff.2 hs
  refine hs'.congr fun v ↦ ?_
  simp only [Function.comp_apply, coe_latticeEquiv]
  exact fourierIntegral_mollifyComplex E ε hε hf (latticePt v)

/-- **Poisson summation for locally constant compactly supported functions via radial mollifiers**:
if `f : EuclideanSpace ℝ ι → ℂ` has compact support, is integrable, and is constant on the open
`ε`-ball around each integer lattice point `latticePt z`, then summing `f` over `latticePt`
equals summing `𝓕 (complexMollifier _ ε hε) * 𝓕 f` over `latticePt`. -/
theorem tsum_lattice_eq_tsum_fourier_mollified {ι : Type*} [Fintype ι]
    (ε : ℝ) (hε : 0 < ε) {f : EuclideanSpace ℝ ι → ℂ} (hcf : HasCompactSupport f)
    (hf : Integrable f)
    (hball : ∀ z : ι → ℤ, ∀ y ∈ Metric.ball (latticePt z) ε, f y = f (latticePt z)) :
    ∑' z : ι → ℤ, f (latticePt z) =
      ∑' v : ι → ℤ,
        𝓕 (complexMollifier (EuclideanSpace ℝ ι) ε hε) (latticePt v) * 𝓕 f (latticePt v) := by
  classical
  let E := EuclideanSpace ℝ ι
  let o := EuclideanSpace.basisFun ι ℝ
  let g := mollifySchwartz E ε hε hcf hf
  have hpoisson := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis g o 0
  rw [← o.coe_toBasis] at hpoisson
  rw [← (latticeEquiv ι).tsum_eq] at hpoisson
  have hpoisson_rhs := ((latticeEquiv ι).tsum_eq fun m : Submodule.span ℤ (Set.range o.toBasis) ↦
    𝓕 (g : E → ℂ) m * Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (m : E)⟫)).symm
  rw [hpoisson_rhs] at hpoisson
  have hlhs : (∑' z : ι → ℤ, g (0 + (latticeEquiv ι z : E))) = ∑' z : ι → ℤ, f (latticePt z) := by
    refine tsum_congr fun z ↦ ?_
    rw [zero_add, coe_latticeEquiv]
    exact mollifyComplex_eq_of_eq_on_ball E ε hε (hball z)
  have hrhs : (∑' v : ι → ℤ, 𝓕 (g : E → ℂ) (latticeEquiv ι v) *
      Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : E), (latticeEquiv ι v : E)⟫)) =
      ∑' v : ι → ℤ,
        𝓕 (complexMollifier E ε hε) (latticePt v) * 𝓕 f (latticePt v) := by
    refine tsum_congr fun v ↦ ?_
    rw [coe_latticeEquiv, inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    exact fourierIntegral_mollifyComplex E ε hε hf (latticePt v)
  exact hlhs.symm.trans (hpoisson.trans hrhs)

end Papers.arxiv_2504_13093
