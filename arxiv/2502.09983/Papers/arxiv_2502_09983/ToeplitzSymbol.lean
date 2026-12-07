module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sui Huang, Xin Hu, "Toeplitz Operators on
   Fock Space $F_{\alpha}^{\infty}$", arXiv:2502.09983v1, https://arxiv.org/abs/2502.09983.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09983.ToeplitzMeasure

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Symbol-Induced Toeplitz Operators $T_{\varphi}$ on $F_{\alpha}^{\infty}$

This module formalizes symbol-induced Toeplitz operators $T_{\varphi}$ on $F_{\alpha}^{\infty}$
from Section 4 of Sui Huang and Xin Hu, *Toeplitz Operators on Fock Space $F_{\alpha}^{\infty}$*
(`arXiv:2502.09983v1`), covering non-negative symbols with condition $(I_1)$ (Theorems 4.3–4.4),
fixed-radius Fock-space `BMO^1` (`MemFockBMO`) and classical `BMO(ℂ, dA)` symbols
(Theorems 4.5–4.7), and the kernel integral counterexample.

## Main declarations

- `Papers.arxiv_2502_09983.toeplitzSymbolFun`,
  `Papers.arxiv_2502_09983.toeplitzSymbolFun_eq_toeplitzMeasureFun_withDensity`,
  `Papers.arxiv_2502_09983.fockInner_toeplitzSymbolFun_fockNormKernelFun`
- `Papers.arxiv_2502_09983.IsBoundedToeplitzSymbol`,
  `Papers.arxiv_2502_09983.IsCompactToeplitzSymbol`,
  `Papers.arxiv_2502_09983.toeplitzSymbolCLM`,
  `Papers.arxiv_2502_09983.isCompactToeplitzSymbol_iff_isCompactOperator`
- `Papers.arxiv_2502_09983.isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_nonneg`
  (Theorem 4.3)
- `Papers.arxiv_2502_09983.isCompactToeplitzSymbol_iff_tendsto_cocompact_berezinFun_of_nonneg`
  (Theorem 4.4)
- `Papers.arxiv_2502_09983.isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO`,
  `Papers.arxiv_2502_09983.isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memBMO`
  (Theorem 4.5)
- `Papers.arxiv_2502_09983.tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memFockBMO`,
  `Papers.arxiv_2502_09983.tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memBMO`
  (Theorem 4.6)
- Theorem 4.7 (in `Papers.arxiv_2502_09983`):
  `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO`,
  `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memBMO`,
  `counterexample_theorem4_7_kernel_integral`

## Source correspondence

From `main.tex` (`arXiv:2502.09983v1`):

- Section 1 & Section 4 setup (`main.tex:70, 81-87, 483-487`): `toeplitzSymbolFun`,
  `toeplitzSymbolFun_eq_toeplitzMeasureFun_withDensity`,
  `fockInner_toeplitzSymbolFun_fockNormKernelFun`.
- Theorem 4.3 (`main.tex:488-514`):
  `isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_nonneg`.
- Theorem 4.4 (`main.tex:515-538`):
  `isCompactToeplitzSymbol_iff_tendsto_cocompact_berezinFun_of_nonneg`.
- Theorem 4.5 (`main.tex:539-565`):
  `isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO` (with `*_of_memBMO` corollary).
- Theorem 4.6 (`main.tex:566-576`):
  `tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memFockBMO` (with `*_of_memBMO`
  corollary).
- Theorem 4.7 (`main.tex:578-611`):
  `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO` (with `*_of_memBMO`
  corollary), `counterexample_theorem4_7_kernel_integral`.

## Formalization Notes

- Theorems 4.5–4.7 (`main.tex:539-611`) cite Zhu [1] for `BMO^1` (`MemFockBMO` in `FockBMO.lean`),
  formalized in full generality (`*_of_memFockBMO`), with the classical `TauCeti.MemBMO` results
  (`*_of_memBMO`) preserved as immediate corollaries via `MemFockBMO.of_memBMO`.
- Theorem 4.7 (`main.tex:592-593`) claims that `φ ∈ BMO` implies
  `∫_ℂ |φ(ω)| |K_z(ω)| dλ_α(ω) ≤ C` uniformly in `z ∈ ℂ`; even for `φ ≡ 1`, this integral equals
  `exp((α/4)|z|^2) → ∞` as `|z| → ∞` (`counterexample_theorem4_7_kernel_integral`). The proof
  repairs the local estimate on `‖ω‖ ≤ R` using `‖K_z(ω)‖ e^{-α|z|^2/2} ≤ exp((α/2) R^2)`
  uniformly in `z ∈ ℂ`.
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace Papers.arxiv_2502_09983

/-! ### 1. Symbol-Induced Toeplitz Operators $T_\varphi$ on $F_\alpha^\infty$ -/

/-- Toeplitz operator with function symbol `φ` (`main.tex:70, 81-87, 485-487`):
`T_φ f(z) = ∫_ℂ φ(ω) f(ω) conj(K_z(ω)) dλ_α(ω)`. -/
@[expose] def toeplitzSymbolFun (α : ℝ) (φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ ω : ℂ, φ ω * f ω * conj (Complex.fockRawKernel α z ω) ∂(Complex.gaussianPlanarMeasure α)

/-- Definitional unfolding of `toeplitzSymbolFun`. -/
theorem toeplitzSymbolFun_def (α : ℝ) (φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    toeplitzSymbolFun α φ f z =
      ∫ ω : ℂ, φ ω * f ω * conj (Complex.fockRawKernel α z ω) ∂(Complex.gaussianPlanarMeasure α) :=
  rfl

@[simp, grind =] theorem toeplitzSymbolFun_apply (α : ℝ) (φ : ℂ → ℂ) (f : ℂ → ℂ) (z : ℂ) :
    toeplitzSymbolFun α φ f z =
      ∫ ω : ℂ, φ ω * f ω * conj (Complex.fockRawKernel α z ω) ∂(Complex.gaussianPlanarMeasure α) :=
  rfl

/-- Identification `T_φ = T_μ` for `dμ = φ dA` (`0 ≤ φ`, `main.tex:81-87, 485-487`). -/
theorem toeplitzSymbolFun_eq_toeplitzMeasureFun_withDensity {α : ℝ} (hα : 0 ≤ α)
    {φ : ℂ → ℝ} (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : 0 ≤ᵐ[volume] φ)
    (f : ℂ → ℂ) (z : ℂ) :
    toeplitzSymbolFun α (fun ω : ℂ ↦ (φ ω : ℂ)) f z =
      toeplitzMeasureFun α (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) f z := by
  rw [toeplitzSymbolFun_apply, toeplitzMeasureFun_apply,
    Complex.integral_gaussianPlanarMeasure hα,
    integral_withDensity_eq_integral_toReal_smul₀ hφ_meas.aemeasurable.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hφ_nn] with ω hω
  rw [ENNReal.toReal_ofReal hω, Complex.real_smul, Complex.real_smul]
  push_cast; ring

/-- Diagonal Berezin identity for symbol Toeplitz operators (`main.tex:508-509, 562`):
`⟨T_φ k_z, k_z⟩ = \tilde{φ}_2(z)`. -/
theorem fockInner_toeplitzSymbolFun_fockNormKernelFun {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (z : ℂ) (hTf : Complex.MemFockLp α ∞ (toeplitzSymbolFun α φ (Complex.fockNormKernelFun α z))) :
    fockInner α (toeplitzSymbolFun α φ (Complex.fockNormKernelFun α z))
      (Complex.fockNormKernelFun α z) =
      Complex.berezinFun α 2 φ z := by
  rw [fockInner_fockNormKernelFun_right hα hTf z, toeplitzSymbolFun_apply,
    Complex.integral_gaussianPlanarMeasure hα.le, Complex.berezinFun_apply,
    Complex.gaussianHeatTransform_apply, ← integral_mul_const, ← integral_const_mul]
  congr 1; ext ω
  rw [Complex.real_smul, Complex.ofReal_mul]
  have hker := fockNormKernelFun_mul_conj_raw_weights α z ω
  calc ((α / π : ℝ) : ℂ) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) *
          (φ ω * Complex.fockNormKernelFun α z ω * conj (Complex.fockRawKernel α z ω)) *
          (Complex.fockWeightAlpha α z : ℂ)
      = ((α / π : ℝ) : ℂ) * (φ ω *
          (Complex.fockNormKernelFun α z ω * conj (Complex.fockRawKernel α z ω) *
            (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) * (Complex.fockWeightAlpha α z : ℂ))) := by ring
    _ = ((α * 2 / 2 : ℝ) : ℂ) / (π : ℂ) *
          (φ ω * (Real.exp (-(α * 2 / 2) * ‖z - ω‖ ^ 2) : ℂ)) := by
          rw [hker]; push_cast; ring_nf

/-- Boundedness of `T_φ` on `F_α^∞` (`main.tex:490, 540`). -/
@[expose] def IsBoundedToeplitzSymbol (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  Complex.SatisfiesConditionI1 (α / 2) φ ∧
    ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α ∞ f →
      Complex.MemFockLp α ∞ (toeplitzSymbolFun α φ f) ∧
        Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ f) ≤ C * Complex.fockAlphaNorm α ∞ f

/-- Definitional unfolding of `IsBoundedToeplitzSymbol`. -/
theorem isBoundedToeplitzSymbol_def (α : ℝ) (φ : ℂ → ℂ) :
    IsBoundedToeplitzSymbol α φ ↔
      Complex.SatisfiesConditionI1 (α / 2) φ ∧
        ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α ∞ f →
          Complex.MemFockLp α ∞ (toeplitzSymbolFun α φ f) ∧
            Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ f) ≤
              C * Complex.fockAlphaNorm α ∞ f := Iff.rfl

@[simp, grind =] theorem isBoundedToeplitzSymbol_iff (α : ℝ) (φ : ℂ → ℂ) :
    IsBoundedToeplitzSymbol α φ ↔
      Complex.SatisfiesConditionI1 (α / 2) φ ∧
        ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α ∞ f →
          Complex.MemFockLp α ∞ (toeplitzSymbolFun α φ f) ∧
            Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ f) ≤
              C * Complex.fockAlphaNorm α ∞ f := Iff.rfl

/-- Compactness of `T_φ` on `F_α^∞` (`main.tex:517, 567, 579`). -/
@[expose] def IsCompactToeplitzSymbol (α : ℝ) (φ : ℂ → ℂ) : Prop :=
  IsBoundedToeplitzSymbol α φ ∧
    ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α ∞ f →
      Tendsto (fun n : ℕ ↦ Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ (f n))) atTop (𝓝 0)

/-- Definitional unfolding of `IsCompactToeplitzSymbol`. -/
theorem isCompactToeplitzSymbol_def (α : ℝ) (φ : ℂ → ℂ) :
    IsCompactToeplitzSymbol α φ ↔
      IsBoundedToeplitzSymbol α φ ∧
        ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α ∞ f →
          Tendsto (fun n : ℕ ↦ Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ (f n)))
            atTop (𝓝 0) := Iff.rfl

@[simp, grind =] theorem isCompactToeplitzSymbol_iff (α : ℝ) (φ : ℂ → ℂ) :
    IsCompactToeplitzSymbol α φ ↔
      IsBoundedToeplitzSymbol α φ ∧
        ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α ∞ f →
          Tendsto (fun n : ℕ ↦ Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ (f n)))
            atTop (𝓝 0) := Iff.rfl

private lemma integrable_toeplitzSymbolFun_integrand {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : Complex.SatisfiesConditionI1 (α / 2) φ) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) (z : ℂ) :
    Integrable (fun ω : ℂ ↦ φ ω * f ω * conj (Complex.fockRawKernel α z ω))
      (Complex.gaussianPlanarMeasure α) := by
  rw [Complex.integrable_gaussianPlanarMeasure_iff hα.le]
  obtain ⟨hφ_meas, hφ_int⟩ :=
    (Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm (half_pos hα)).mp hφ
  have hdom : Integrable
      (fun ω : ℂ ↦ ((α / π) * Complex.fockAlphaNorm α ∞ f * Real.exp ((α / 2) * ‖z‖ ^ 2)) *
        (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2))) volume :=
    (hφ_int z).const_mul _
  have hcont_rest : Continuous (fun ω : ℂ ↦ ((α / π : ℝ) : ℂ) *
      (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) * (f ω * conj (Complex.fockRawKernel α z ω))) := by
    have hfc := hf.1.continuous
    change Continuous fun ω : ℂ ↦ ((α / π : ℝ) : ℂ) * (Real.exp (-α * ‖ω‖ ^ 2) : ℂ) *
      (f ω * conj (Complex.exp ((α : ℂ) * conj z * ω)))
    fun_prop
  have haes : AEStronglyMeasurable
      (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
        (φ ω * f ω * conj (Complex.fockRawKernel α z ω))) volume := by
    refine (hφ_meas.mul hcont_rest.aestronglyMeasurable).congr (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply]; rw [Complex.real_smul, Complex.ofReal_mul]; ring
  refine hdom.mono' haes (.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul,
    norm_conj_fockRawKernel_eq]
  have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ω
  rw [Complex.fockWeightAlpha_apply] at hpt
  have hexp_cancel : Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-α * ‖ω‖ ^ 2) =
      Real.exp (-(α / 2) * ‖ω‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
          (‖φ ω‖ * ‖f ω‖ * (Real.exp ((α / 2) * ‖ω‖ ^ 2) *
            Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) * Real.exp ((α / 2) * ‖z‖ ^ 2)))
      = (α / π) * ‖φ ω‖ * (‖f ω‖ * Real.exp (-(α / 2) * ‖ω‖ ^ 2)) *
          Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
          rw [← hexp_cancel]; ring
    _ ≤ (α / π) * ‖φ ω‖ * Complex.fockAlphaNorm α ∞ f *
          Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by gcongr
    _ = ((α / π) * Complex.fockAlphaNorm α ∞ f * Real.exp ((α / 2) * ‖z‖ ^ 2)) *
          (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by ring

private lemma differentiable_toeplitzSymbolFun {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : Complex.SatisfiesConditionI1 (α / 2) φ) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) :
    Differentiable ℂ (toeplitzSymbolFun α φ f) := by
  obtain ⟨hφ_meas, hφ_int⟩ :=
    (Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm (half_pos hα)).mp hφ
  intro z₀
  let F : ℂ → ℂ → ℂ := fun z ω ↦ φ ω * f ω * conj (Complex.fockRawKernel α z ω)
  let F' : ℂ → ℂ → ℂ := fun z ω ↦
    φ ω * f ω * (((α : ℂ) * conj ω) * conj (Complex.fockRawKernel α z ω))
  have hconj_ker : ∀ z ω : ℂ,
      conj (Complex.fockRawKernel α z ω) = Complex.exp ((α : ℂ) * conj ω * z) := fun z ω ↦ by
    change conj (Complex.exp ((α : ℂ) * conj z * ω)) = Complex.exp ((α : ℂ) * conj ω * z)
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]; ring
  have hF_meas : ∀ z : ℂ, AEStronglyMeasurable (F z) (Complex.gaussianPlanarMeasure α) := fun z ↦
    (integrable_toeplitzSymbolFun_integrand hα hφ hf z).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' z₀) (Complex.gaussianPlanarMeasure α) := by
    have hcont : Continuous (fun ω : ℂ ↦
        f ω * (((α : ℂ) * conj ω) * conj (Complex.fockRawKernel α z₀ ω))) := by
      have hfc := hf.1.continuous
      change Continuous fun ω : ℂ ↦
        f ω * (((α : ℂ) * conj ω) * conj (Complex.exp ((α : ℂ) * conj z₀ * ω)))
      fun_prop
    have hle : Complex.gaussianPlanarMeasure α ≤ (ENNReal.ofReal (α / π)) • volume := by
      intro s
      rw [Complex.gaussianPlanarMeasure_def, withDensity_apply' _ s, smul_apply, smul_eq_mul,
        ← setLIntegral_const]
      refine setLIntegral_mono (by fun_prop) fun ω _ ↦ ENNReal.ofReal_le_ofReal ?_
      have hexp1 : Real.exp (-α * ‖ω‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖ω‖])
      nlinarith [div_pos hα Real.pi_pos]
    exact ((hφ_meas.mul hcont.aestronglyMeasurable).smul_measure _).mono_measure hle |>.congr
      (.of_forall fun ω ↦ by dsimp only [F', Pi.mul_apply]; ring)
  let C₀ : ℝ := α * Complex.fockAlphaNorm α ∞ f *
    ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α))
  have hC₀_nn : 0 ≤ C₀ := by
    dsimp only [C₀]
    have := Complex.fockAlphaNorm_nonneg α ∞ f
    positivity
  let corners : ℂ → ℝ := fun ω ↦
    Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
    Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
    Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
    Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)
  let bound : ℂ → ℝ := fun ω ↦ C₀ * ‖φ ω‖ * Real.exp (α * ‖ω‖ ^ 2) * corners ω
  have hbound_int : Integrable bound (Complex.gaussianPlanarMeasure α) := by
    rw [Complex.integrable_gaussianPlanarMeasure_iff hα.le]
    have hvol : Integrable
        (fun ω : ℂ ↦ ((α / π) * C₀) *
          (‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
           ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
           ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
           ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2))) volume :=
      ((((hφ_int _).add (hφ_int _)).add (hφ_int _)).add (hφ_int _)).const_mul _
    have haes : AEStronglyMeasurable
        (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) • bound ω) volume := by
      have hcont : Continuous (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
          (C₀ * Real.exp (α * ‖ω‖ ^ 2) * corners ω)) := by
        dsimp only [corners]; fun_prop
      refine (hφ_meas.norm.mul hcont.aestronglyMeasurable).congr (.of_forall fun ω ↦ ?_)
      dsimp only [bound, smul_eq_mul, Pi.mul_apply]; ring
    refine hvol.mono' haes (.of_forall fun ω ↦ ?_)
    dsimp only [bound, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (by dsimp only [corners]; positivity)]
    have hexp_cancel : Real.exp (-α * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have heq : ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
        (C₀ * ‖φ ω‖ * Real.exp (α * ‖ω‖ ^ 2) * corners ω) =
        ((α / π) * C₀) *
          (‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
           ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
           ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
           ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
      calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
              (C₀ * ‖φ ω‖ * Real.exp (α * ‖ω‖ ^ 2) * corners ω)
          = ((α / π) * C₀) * (‖φ ω‖ * corners ω) *
              (Real.exp (-α * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2)) := by ring
        _ = ((α / π) * C₀) *
              (‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
               ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
               ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
               ‖φ ω‖ * Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
              rw [hexp_cancel, mul_one]; dsimp only [corners]; ring
    exact le_of_eq heq
  have h_bound : ∀ᵐ ω ∂(Complex.gaussianPlanarMeasure α),
      ∀ z ∈ ball z₀ (1 / 2), ‖F' z ω‖ ≤ bound ω := by
    refine .of_forall fun ω z hz ↦ ?_
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hα.le, Complex.norm_conj]
    have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ω
    rw [Complex.fockWeightAlpha_apply] at hpt
    have hker := norm_conj_fockRawKernel_le_ball hα hz ω
    have hexp_cancel : Real.exp (-(α / 2) * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2) =
        Real.exp ((α / 2) * ‖ω‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    dsimp only [bound, corners, C₀]
    calc ‖φ ω‖ * ‖f ω‖ * (α * ‖ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖)
        = ‖φ ω‖ * ‖f ω‖ * (α * (‖ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖)) := by ring
      _ ≤ ‖φ ω‖ * ‖f ω‖ * (α * (((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
            Real.exp ((α / 2) * ‖ω‖ ^ 2) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)))) := by gcongr
      _ = α * (‖f ω‖ * Real.exp (-(α / 2) * ‖ω‖ ^ 2)) *
            ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
            ‖φ ω‖ * Real.exp (α * ‖ω‖ ^ 2) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
          rw [← hexp_cancel]; ring
      _ ≤ α * Complex.fockAlphaNorm α ∞ f *
            ((2 / α) * Real.exp ((α / 2) * ‖z₀‖ ^ 2 + 2 * α * ‖z₀‖ + α)) *
            ‖φ ω‖ * Real.exp (α * ‖ω‖ ^ 2) *
            (Real.exp (-(α / 2) * ‖(z₀ + 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ + 1 - Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 + Complex.I) - ω‖ ^ 2) +
             Real.exp (-(α / 2) * ‖(z₀ - 1 - Complex.I) - ω‖ ^ 2)) := by
          gcongr
  have h_diff : ∀ᵐ ω ∂(Complex.gaussianPlanarMeasure α),
      ∀ z ∈ ball z₀ (1 / 2), HasDerivAt (fun w : ℂ ↦ F w ω) (F' z ω) z := by
    refine .of_forall fun ω z _ ↦ ?_
    have hfun : (fun w : ℂ ↦ F w ω) = fun w : ℂ ↦
        φ ω * f ω * Complex.exp ((α : ℂ) * conj ω * w) := by
      ext w; simp only [F, hconj_ker]
    rw [hfun]
    have hd1 : HasDerivAt (fun w : ℂ ↦ (α : ℂ) * conj ω * w) ((α : ℂ) * conj ω) z := by
      simpa using (hasDerivAt_id z).const_mul ((α : ℂ) * conj ω)
    convert (hd1.cexp.const_mul (φ ω * f ω)) using 1
    dsimp only [F']; rw [hconj_ker]; ring
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (ball_mem_nhds z₀ (by positivity)) (.of_forall hF_meas)
    (integrable_toeplitzSymbolFun_integrand hα hφ hf z₀) hF'_meas h_bound hbound_int h_diff
  exact hderiv_int.differentiableAt

private lemma norm_toeplitzSymbolFun_mul_exp_le {α : ℝ} (hα : 0 < α) {φ : ℂ → ℂ}
    (hφ : Complex.SatisfiesConditionI1 (α / 2) φ) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) (z : ℂ) :
    ‖toeplitzSymbolFun α φ f z‖ * Complex.fockWeightAlpha α z ≤
      2 * Complex.fockAlphaNorm α ∞ f *
        ‖Complex.berezinFun α 1 (fun ω : ℂ ↦ (‖φ ω‖ : ℂ)) z‖ := by
  obtain ⟨_, hφ_int⟩ :=
    (Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm (half_pos hα)).mp hφ
  have hwz_nn : 0 ≤ Complex.fockWeightAlpha α z := Complex.fockWeightAlpha_nonneg α z
  have hberezin_eq : ‖Complex.berezinFun α 1 (fun ω : ℂ ↦ (‖φ ω‖ : ℂ)) z‖ =
      (α / (2 * π)) * ∫ ω : ℂ, ‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
    rw [Complex.berezinFun_apply, Complex.gaussianHeatTransform_apply, norm_mul,
      Complex.norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hcongr : (fun ω : ℂ ↦ (‖φ ω‖ : ℂ) * (Real.exp (-(α * 1 / 2) * ‖z - ω‖ ^ 2) : ℂ)) =
        fun ω : ℂ ↦ ((‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) : ℝ) : ℂ) := by
      ext ω; rw [← Complex.ofReal_mul, mul_one]
    rw [hcongr, integral_complex_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    ring
  rw [toeplitzSymbolFun_apply, Complex.integral_gaussianPlanarMeasure hα.le, hberezin_eq]
  have hdom : Integrable
      (fun ω : ℂ ↦ ((α / π) * Complex.fockAlphaNorm α ∞ f) *
        (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2))) volume :=
    (hφ_int z).const_mul _
  calc ‖∫ ω : ℂ, ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
          (φ ω * f ω * conj (Complex.fockRawKernel α z ω))‖ * Complex.fockWeightAlpha α z
      ≤ (∫ ω : ℂ, ‖((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
          (φ ω * f ω * conj (Complex.fockRawKernel α z ω))‖) * Complex.fockWeightAlpha α z :=
          mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) hwz_nn
    _ = ∫ ω : ℂ, ‖((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
          (φ ω * f ω * conj (Complex.fockRawKernel α z ω))‖ * Complex.fockWeightAlpha α z :=
          (integral_mul_const _ _).symm
    _ ≤ ∫ ω : ℂ, ((α / π) * Complex.fockAlphaNorm α ∞ f) *
          (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ by positivity) hdom
            (.of_forall fun ω ↦ ?_)
          dsimp only; rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul]
          have hker := norm_conj_fockRawKernel_mul_weights α z ω
          have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ω
          calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
                  (‖φ ω‖ * ‖f ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖) *
                  Complex.fockWeightAlpha α z
              = (α / π) * ‖φ ω‖ * ‖f ω‖ *
                  (‖conj (Complex.fockRawKernel α z ω)‖ *
                    (Real.exp (-α * ‖ω‖ ^ 2) * Complex.fockWeightAlpha α z)) := by ring
            _ = (α / π) * ‖φ ω‖ *
                  ((‖f ω‖ * Complex.fockWeightAlpha α ω) *
                    Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by rw [hker]; ring
            _ ≤ (α / π) * ‖φ ω‖ *
                  (Complex.fockAlphaNorm α ∞ f * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by
                  gcongr
            _ = ((α / π) * Complex.fockAlphaNorm α ∞ f) *
                  (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by ring
    _ = 2 * Complex.fockAlphaNorm α ∞ f *
          ((α / (2 * π)) * ∫ ω : ℂ, ‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by
          rw [integral_const_mul]; field_simp [Real.pi_pos.ne']

/-- Bundled continuous linear operator `T_φ : F_α^∞ →L[ℂ] F_α^∞`. -/
@[expose] def toeplitzSymbolCLM (α : ℝ) [hα : Fact (0 < α)] (φ : ℂ → ℂ)
    (hφ : IsBoundedToeplitzSymbol α φ) :
    Complex.FockSpaceLp α ∞ →L[ℂ] Complex.FockSpaceLp α ∞ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨toeplitzSymbolFun α φ f.1, (hφ.2.choose_spec.2 f.1 f.2).1⟩
      map_add' := fun f g ↦ by
        ext z
        change toeplitzSymbolFun α φ (f.1 + g.1) z =
          toeplitzSymbolFun α φ f.1 z + toeplitzSymbolFun α φ g.1 z
        rw [toeplitzSymbolFun_apply, toeplitzSymbolFun_apply, toeplitzSymbolFun_apply]
        have hf_int := integrable_toeplitzSymbolFun_integrand hα.out hφ.1 f.2 z
        have hg_int := integrable_toeplitzSymbolFun_integrand hα.out hφ.1 g.2 z
        have hsum : (fun ω : ℂ ↦ φ ω * (f.1 + g.1) ω * conj (Complex.fockRawKernel α z ω)) =
            (fun ω : ℂ ↦ φ ω * f.1 ω * conj (Complex.fockRawKernel α z ω)) +
            (fun ω : ℂ ↦ φ ω * g.1 ω * conj (Complex.fockRawKernel α z ω)) := by
          ext ω; dsimp only [Pi.add_apply]; ring
        rw [hsum]
        exact integral_add hf_int hg_int
      map_smul' := fun c f ↦ by
        ext z
        change toeplitzSymbolFun α φ (c • f.1) z = c * toeplitzSymbolFun α φ f.1 z
        rw [toeplitzSymbolFun_apply, toeplitzSymbolFun_apply]
        have hsmul : (fun ω : ℂ ↦ φ ω * (c • f.1) ω * conj (Complex.fockRawKernel α z ω)) =
            fun ω : ℂ ↦ c * (φ ω * f.1 ω * conj (Complex.fockRawKernel α z ω)) := by
          ext ω; dsimp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [hsmul, integral_const_mul] }
    hφ.2.choose (fun f ↦ (hφ.2.choose_spec.2 f.1 f.2).2)

/-- Pointwise evaluation of `toeplitzSymbolCLM`. -/
theorem toeplitzSymbolCLM_apply (α : ℝ) [Fact (0 < α)] (φ : ℂ → ℂ)
    (hφ : IsBoundedToeplitzSymbol α φ) (f : Complex.FockSpaceLp α ∞) (z : ℂ) :
    toeplitzSymbolCLM α φ hφ f z = toeplitzSymbolFun α φ f.1 z := rfl

private lemma tendsto_toeplitzSymbolFun_of_boundedLocallyNull {α : ℝ} (hα : 0 < α)
    {φ : ℂ → ℂ} (hφ : Complex.SatisfiesConditionI1 (α / 2) φ)
    {f : ℕ → ℂ → ℂ} (hf : BoundedLocallyNull α ∞ f) (z : ℂ) :
    Tendsto (fun n : ℕ ↦ toeplitzSymbolFun α φ (f n) z) atTop (𝓝 0) := by
  rcases hf with ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩
  obtain ⟨hφ_meas, hφ_int⟩ :=
    (Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm (half_pos hα)).mp hφ
  let bound : ℂ → ℝ := fun ω ↦
    (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2)) * ‖φ ω‖ *
      Real.exp (α * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)
  have hdom : Integrable bound (Complex.gaussianPlanarMeasure α) := by
    rw [Complex.integrable_gaussianPlanarMeasure_iff hα.le]
    have hvol : Integrable
        (fun ω : ℂ ↦ ((α / π) * (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2))) *
          (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2))) volume :=
      (hφ_int z).const_mul _
    have haes : AEStronglyMeasurable
        (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) • bound ω) volume := by
      have hcont : Continuous (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
          ((max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2)) * Real.exp (α * ‖ω‖ ^ 2) *
            Real.exp (-(α / 2) * ‖z - ω‖ ^ 2))) := by fun_prop
      refine (hφ_meas.norm.mul hcont.aestronglyMeasurable).congr (.of_forall fun ω ↦ ?_)
      dsimp only [bound, smul_eq_mul, Pi.mul_apply]; ring
    refine hvol.mono' haes (.of_forall fun ω ↦ ?_)
    dsimp only [bound, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hexp_cancel : Real.exp (-α * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2) = 1 := by
      rw [← Real.exp_add]; simp
    have heq : ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
        (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2) * ‖φ ω‖ *
          Real.exp (α * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) =
        ((α / π) * (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2))) *
          (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by
      calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
              (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2) * ‖φ ω‖ *
                Real.exp (α * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2))
          = ((α / π) * (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2))) *
              (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) *
              (Real.exp (-α * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2)) := by ring
        _ = ((α / π) * (max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2))) *
              (‖φ ω‖ * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)) := by rw [hexp_cancel, mul_one]
    exact le_of_eq heq
  have hdct := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (F := fun (n : ℕ) (ω : ℂ) ↦ φ ω * f n ω * conj (Complex.fockRawKernel α z ω))
    (f := 0) bound
    (.of_forall fun n ↦
      (integrable_toeplitzSymbolFun_integrand hα hφ (hf_mem n) z).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) hdom (.of_forall fun ω ↦ ?_)
  · simpa [toeplitzSymbolFun_apply] using hdct
  · dsimp only [bound]
    rw [norm_mul, norm_mul, norm_conj_fockRawKernel_eq]
    have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) ω).trans
      ((hM n).trans (le_max_left M 0))
    rw [Complex.fockWeightAlpha_apply] at hpt
    have hexp_split : Real.exp (-(α / 2) * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2) =
        Real.exp ((α / 2) * ‖ω‖ ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    calc ‖φ ω‖ * ‖f n ω‖ *
            (Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) *
              Real.exp ((α / 2) * ‖z‖ ^ 2))
        = (‖f n ω‖ * (Real.exp (-(α / 2) * ‖ω‖ ^ 2) * Real.exp (α * ‖ω‖ ^ 2))) *
            ‖φ ω‖ * Real.exp ((α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
          rw [hexp_split]; ring
      _ = (‖f n ω‖ * Real.exp (-(α / 2) * ‖ω‖ ^ 2)) * Real.exp ((α / 2) * ‖z‖ ^ 2) *
            ‖φ ω‖ * Real.exp (α * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by ring
      _ ≤ max M 0 * Real.exp ((α / 2) * ‖z‖ ^ 2) * ‖φ ω‖ *
            Real.exp (α * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by gcongr
  · have hf_at : Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      obtain ⟨t, ht, htn⟩ := (Metric.tendstoLocallyUniformly_iff.mp hf_loc) ε hε ω
      filter_upwards [htn] with n hn
      simpa [dist_comm] using hn ω (mem_of_mem_nhds ht)
    simpa using (hf_at.const_mul (φ ω)).mul_const (conj (Complex.fockRawKernel α z ω))

/-- Equivalence between `IsCompactToeplitzSymbol` and `IsCompactOperator (toeplitzSymbolCLM ...)`.
-/
theorem isCompactToeplitzSymbol_iff_isCompactOperator {α : ℝ} [hα : Fact (0 < α)]
    (φ : ℂ → ℂ) :
    IsCompactToeplitzSymbol α φ ↔
      ∃ hφ : IsBoundedToeplitzSymbol α φ,
        IsCompactOperator
          (toeplitzSymbolCLM α φ hφ : Complex.FockSpaceLp α ∞ → Complex.FockSpaceLp α ∞) := by
  constructor
  · rintro ⟨hφ, hcomp⟩
    refine ⟨hφ, isCompactOperator_of_tendsto_of_boundedLocallyNull _ fun u hu ↦ ?_⟩
    exact hcomp (fun n ↦ (u n : ℂ → ℂ)) hu
  · rintro ⟨hφ, hcomp⟩
    refine ⟨hφ, fun f hf ↦ ?_⟩
    exact ((isCompactOperator_iff_tendsto_of_boundedLocallyNull (toeplitzSymbolCLM α φ hφ)
      fun v hv z ↦ tendsto_toeplitzSymbolFun_of_boundedLocallyNull hα.out hφ.1 hv z).mp hcomp)
      (fun n ↦ ⟨f n, hf.1 n⟩) hf

/-! ### 4. Boundedness and Compactness of $T_\varphi$ (Theorems 4.3–4.7) -/

private lemma hasGaussianHeat_ofReal_iff_hasFiniteBerezinMeasure {α t : ℝ} (_hα : 0 < α)
    {φ : ℂ → ℝ} (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : ∀ ω : ℂ, 0 ≤ φ ω) :
    Complex.HasGaussianHeat (α * t / 2) (fun ω : ℂ ↦ (φ ω : ℂ)) ↔
      Complex.HasFiniteBerezinMeasure α t
        (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
  rw [Complex.hasGaussianHeat_iff, Complex.hasFiniteBerezinMeasure_iff]
  refine forall_congr' fun z ↦ ?_
  rw [integrable_withDensity_iff_integrable_smul₀' hφ_meas.aemeasurable.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integrable_norm_iff]
  · refine integrable_congr (.of_forall fun ω ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [ENNReal.toReal_ofReal (hφ_nn ω), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (hφ_nn ω), Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  · have hcont : Continuous (fun ω : ℂ ↦ (Real.exp (-(α * t / 2) * ‖z - ω‖ ^ 2) : ℂ)) := by
      fun_prop
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_meas).mul
      hcont.aestronglyMeasurable

private lemma isBoundedToeplitzSymbol_ofReal_iff_measure {α : ℝ} (hα : 0 < α)
    {φ : ℂ → ℝ} (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : ∀ ω : ℂ, 0 ≤ φ ω) :
    IsBoundedToeplitzSymbol α (fun ω : ℂ ↦ (φ ω : ℂ)) ↔
      IsBoundedToeplitzMeasure α
        (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
  have heq_op : toeplitzSymbolFun α (fun ω : ℂ ↦ (φ ω : ℂ)) =
      toeplitzMeasureFun α (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
    ext f z
    exact toeplitzSymbolFun_eq_toeplitzMeasureFun_withDensity hα.le hφ_meas (.of_forall hφ_nn) f z
  have hI1_iff : Complex.SatisfiesConditionI1 (α / 2) (fun ω : ℂ ↦ (φ ω : ℂ)) ↔
      Complex.HasFiniteBerezinMeasure α 1
        (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
    have hM_iff : Complex.HasFiniteBerezinMeasure α 1
        (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) ↔
        Complex.SatisfiesConditionM (α / 2)
          (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
      rw [Complex.satisfiesConditionM_iff_hasFiniteBerezinMeasure_two,
        Complex.hasFiniteBerezinMeasure_iff, Complex.hasFiniteBerezinMeasure_iff]
      refine forall_congr' fun z ↦ integrable_congr (.of_forall fun ω ↦ ?_)
      dsimp only; congr 1; ring
    rw [hM_iff, Complex.satisfiesConditionM_withDensity_iff_satisfiesConditionI1 (half_pos hα)
      hφ_meas (.of_forall hφ_nn)]
  simp only [isBoundedToeplitzSymbol_iff, isBoundedToeplitzMeasure_iff, hI1_iff, heq_op]

private lemma isCompactToeplitzSymbol_ofReal_iff_measure {α : ℝ} (hα : 0 < α)
    {φ : ℂ → ℝ} (hφ_meas : AEStronglyMeasurable φ volume) (hφ_nn : ∀ ω : ℂ, 0 ≤ φ ω) :
    IsCompactToeplitzSymbol α (fun ω : ℂ ↦ (φ ω : ℂ)) ↔
      IsCompactToeplitzMeasure α
        (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
  have heq_op : toeplitzSymbolFun α (fun ω : ℂ ↦ (φ ω : ℂ)) =
      toeplitzMeasureFun α (volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))) := by
    ext f z
    exact toeplitzSymbolFun_eq_toeplitzMeasureFun_withDensity hα.le hφ_meas (.of_forall hφ_nn) f z
  simp only [isCompactToeplitzSymbol_iff, isCompactToeplitzMeasure_iff,
    isBoundedToeplitzSymbol_ofReal_iff_measure hα hφ_meas hφ_nn, heq_op]

/-- Theorem 4.3 (`main.tex:488-514`): for `0 ≤ φ` satisfying condition `(I_1)`, `T_φ` is
bounded on `F_α^∞` if and only if `\tilde{φ}_t ∈ L^∞(ℂ, dA)` (`0 < α`, `0 < t`). -/
theorem isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_nonneg {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) {φ : ℂ → ℝ} (hφ_nn : ∀ ω : ℂ, 0 ≤ φ ω)
    (hφ_I1 : Complex.SatisfiesConditionI1 α (fun ω : ℂ ↦ (φ ω : ℂ))) :
    IsBoundedToeplitzSymbol α (fun ω : ℂ ↦ (φ ω : ℂ)) ↔
      Complex.HasGaussianHeat (α * t / 2) (fun ω : ℂ ↦ (φ ω : ℂ)) ∧
        MemLp (Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ))) ∞ volume := by
  have hφ_meas : AEStronglyMeasurable φ volume := by
    have hm := ((Complex.satisfiesConditionI1_iff α _).mp hφ_I1).1
    exact (Complex.continuous_re.comp_aestronglyMeasurable hm).congr (.of_forall fun _ ↦ rfl)
  let μ : Measure ℂ := volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))
  rw [isBoundedToeplitzSymbol_ofReal_iff_measure hα hφ_meas hφ_nn,
    isBoundedToeplitzMeasure_iff_memLp_top_berezinMeasure hα ht μ,
    ← hasGaussianHeat_ofReal_iff_hasFiniteBerezinMeasure hα hφ_meas hφ_nn]
  refine and_congr_right fun hheat ↦ ?_
  have hfin : Complex.HasFiniteBerezinMeasure α t μ :=
    (hasGaussianHeat_ofReal_iff_hasFiniteBerezinMeasure hα hφ_meas hφ_nn).mp hheat
  have hrel : Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) =
      fun z : ℂ ↦ ((t / 2 : ℝ) : ℂ) * (Complex.berezinMeasure α t μ z : ℂ) := by
    ext z
    have h1 := Complex.berezinMeasure_withDensity_eq_berezinFun α ht hφ_meas (.of_forall hφ_nn) z
    have hc : ((t / 2 : ℝ) : ℂ) * ((2 / t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; field_simp [ht.ne']; simp
    calc Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z
        = (((t / 2 : ℝ) : ℂ) * ((2 / t : ℝ) : ℂ)) *
            Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z := by rw [hc, one_mul]
      _ = ((t / 2 : ℝ) : ℂ) * (((2 / t : ℝ) : ℂ) *
            Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z) := by ring
      _ = ((t / 2 : ℝ) : ℂ) * (Complex.berezinMeasure α t
            (volume.withDensity fun w : ℂ ↦ ENNReal.ofReal (φ w)) z : ℂ) := by
            congr 1; exact_mod_cast h1.symm
  have hcont_m := hfin.continuous_berezinMeasure (by positivity)
  have hcont_f : Continuous (Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ))) := by
    rw [hrel]; fun_prop
  have hnorm_eq : (fun z : ℂ ↦ ‖Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z‖) =
      fun z : ℂ ↦ (t / 2) * Complex.berezinMeasure α t μ z := by
    ext z
    rw [hrel, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_real, Real.norm_of_nonneg (Complex.berezinMeasure_nonneg hα.le t μ z)]
  rw [← memLp_norm_iff hcont_f.aestronglyMeasurable, hnorm_eq]
  refine ⟨fun h ↦ h.const_mul (t / 2), fun h ↦ ?_⟩
  exact (h.const_mul ((t / 2)⁻¹)).ae_eq (.of_forall fun z ↦ by
    rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (t / 2 : ℝ) ≠ 0), one_mul])

/-- Theorem 4.4 (`main.tex:515-538`): for `0 ≤ φ` satisfying condition `(I_1)`, `T_φ` is
compact on `F_α^∞` if and only if `\tilde{φ}_t ∈ C_0(ℂ)` (`0 < α`, `0 < t`). -/
theorem isCompactToeplitzSymbol_iff_tendsto_cocompact_berezinFun_of_nonneg {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) {φ : ℂ → ℝ} (hφ_nn : ∀ ω : ℂ, 0 ≤ φ ω)
    (hφ_I1 : Complex.SatisfiesConditionI1 α (fun ω : ℂ ↦ (φ ω : ℂ))) :
    IsCompactToeplitzSymbol α (fun ω : ℂ ↦ (φ ω : ℂ)) ↔
      Complex.HasGaussianHeat (α * t / 2) (fun ω : ℂ ↦ (φ ω : ℂ)) ∧
        Tendsto (Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ))) (cocompact ℂ) (𝓝 0) := by
  have hφ_meas : AEStronglyMeasurable φ volume := by
    have hm := ((Complex.satisfiesConditionI1_iff α _).mp hφ_I1).1
    exact (Complex.continuous_re.comp_aestronglyMeasurable hm).congr (.of_forall fun _ ↦ rfl)
  let μ : Measure ℂ := volume.withDensity (fun ω : ℂ ↦ ENNReal.ofReal (φ ω))
  rw [isCompactToeplitzSymbol_ofReal_iff_measure hα hφ_meas hφ_nn,
    isCompactToeplitzMeasure_iff_tendsto_cocompact_berezinMeasure hα ht μ,
    ← hasGaussianHeat_ofReal_iff_hasFiniteBerezinMeasure hα hφ_meas hφ_nn]
  refine and_congr_right fun _ ↦ ?_
  have hrel : Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) =
      fun z : ℂ ↦ ((t / 2 : ℝ) : ℂ) * (Complex.berezinMeasure α t μ z : ℂ) := by
    ext z
    have h1 := Complex.berezinMeasure_withDensity_eq_berezinFun α ht hφ_meas (.of_forall hφ_nn) z
    have hc : ((t / 2 : ℝ) : ℂ) * ((2 / t : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul]; field_simp [ht.ne']; simp
    calc Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z
        = (((t / 2 : ℝ) : ℂ) * ((2 / t : ℝ) : ℂ)) *
            Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z := by rw [hc, one_mul]
      _ = ((t / 2 : ℝ) : ℂ) * (((2 / t : ℝ) : ℂ) *
            Complex.berezinFun α t (fun ω : ℂ ↦ (φ ω : ℂ)) z) := by ring
      _ = ((t / 2 : ℝ) : ℂ) * (Complex.berezinMeasure α t
            (volume.withDensity fun w : ℂ ↦ ENNReal.ofReal (φ w)) z : ℂ) := by
            congr 1; exact_mod_cast h1.symm
  rw [hrel]
  constructor
  · intro hc0
    have h1 : Tendsto (fun z : ℂ ↦ ((t / 2 : ℝ) : ℂ) * (Complex.berezinMeasure α t μ z : ℂ))
        (cocompact ℂ) (𝓝 (((t / 2 : ℝ) : ℂ) * (0 : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hc0)
    simpa using h1
  · intro hc0
    have hmul := tendsto_const_nhds (x := ((2 / t : ℝ) : ℂ)).mul hc0
    have hcongr : (fun z : ℂ ↦ ((2 / t : ℝ) : ℂ) *
        (((t / 2 : ℝ) : ℂ) * (Complex.berezinMeasure α t μ z : ℂ))) =
        fun z : ℂ ↦ (Complex.berezinMeasure α t μ z : ℂ) := by
      ext z; rw [← mul_assoc, ← Complex.ofReal_mul]; field_simp [ht.ne']; simp
    rw [hcongr, mul_zero] at hmul
    exact Complex.continuous_re.continuousAt.tendsto.comp hmul

/-- Theorem 4.5 (`main.tex:539-565`): for `φ ∈ BMO^1` (`MemFockBMO`), `T_φ` is bounded on
`F_α^∞` if and only if `\tilde{φ}_t ∈ L^∞(ℂ, dA)` (`0 < α`, `0 < t`). -/
theorem isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) {φ : ℂ → ℂ} (hφ : MemFockBMO φ) :
    IsBoundedToeplitzSymbol α φ ↔ MemLp (Complex.berezinFun α t φ) ∞ volume := by
  constructor
  · rintro ⟨_, C, _, hC⟩
    have hbound2 : ∀ z : ℂ, ‖Complex.berezinFun α 2 φ z‖ ≤ C := fun z ↦ by
      have hk := Complex.memFockLp_fockNormKernelFun hα (by norm_num : (1 : ℝ≥0∞) ≤ ∞) z
      have hkn := Complex.fockAlphaNorm_fockNormKernelFun hα (by norm_num : (1 : ℝ≥0∞) ≤ ∞) z
      obtain ⟨hTk, hTk_norm⟩ := hC (Complex.fockNormKernelFun α z) hk
      have hdiag := fockInner_toeplitzSymbolFun_fockNormKernelFun hα z hTk
      calc ‖Complex.berezinFun α 2 φ z‖
          = ‖fockInner α (toeplitzSymbolFun α φ (Complex.fockNormKernelFun α z))
              (Complex.fockNormKernelFun α z)‖ := by rw [hdiag]
        _ ≤ Complex.fockAlphaNorm α ∞
              (toeplitzSymbolFun α φ (Complex.fockNormKernelFun α z)) :=
            norm_fockInner_fockNormKernelFun_le hα hTk z
        _ ≤ C * Complex.fockAlphaNorm α ∞ (Complex.fockNormKernelFun α z) := hTk_norm
        _ = C := by rw [hkn, mul_one]
    have hLp2 : MemLp (Complex.berezinFun α 2 φ) ∞ volume :=
      memLp_top_of_bound
        (continuous_berezinFun_of_memFockBMO hα two_pos hφ).aestronglyMeasurable
        C (.of_forall hbound2)
    exact (memLp_top_berezinFun_iff_of_memFockBMO hα two_pos ht hφ).mp hLp2
  · intro hLp_t
    have hLp1 : MemLp (Complex.berezinFun α 1 φ) ∞ volume :=
      (memLp_top_berezinFun_iff_of_memFockBMO hα ht one_pos hφ).mp hLp_t
    have hLp_norm : MemLp (Complex.berezinFun α 1 (fun ω : ℂ ↦ (‖φ ω‖ : ℂ))) ∞ volume :=
      (memLp_top_berezinFun_iff_norm_of_memFockBMO hα one_pos hφ).mp hLp1
    have hcont_norm : Continuous (Complex.berezinFun α 1 (fun ω : ℂ ↦ (‖φ ω‖ : ℂ))) :=
      continuous_berezinFun_of_memFockBMO hα one_pos (memFockBMO_ofReal_norm_of_memFockBMO hφ)
    obtain ⟨M, hM0, hM⟩ := exists_forall_norm_le_of_memLp_top_of_continuous hcont_norm hLp_norm
    have hI1 : Complex.SatisfiesConditionI1 (α / 2) φ :=
      satisfiesConditionI1_of_memFockBMO (half_pos hα) hφ
    refine ⟨hI1, max (2 * M) 1, by positivity, fun f hf ↦ ?_⟩
    refine norm_fockAlphaNorm_top_le_of_forall
      (M := max (2 * M) 1 * Complex.fockAlphaNorm α ∞ f)
      (differentiable_toeplitzSymbolFun hα hI1 hf)
      (mul_nonneg (by positivity) (Complex.fockAlphaNorm_nonneg α ∞ f)) fun z ↦ ?_
    calc ‖toeplitzSymbolFun α φ f z‖ * Complex.fockWeightAlpha α z
        ≤ 2 * Complex.fockAlphaNorm α ∞ f *
            ‖Complex.berezinFun α 1 (fun ω : ℂ ↦ (‖φ ω‖ : ℂ)) z‖ :=
          norm_toeplitzSymbolFun_mul_exp_le hα hI1 hf z
      _ ≤ 2 * Complex.fockAlphaNorm α ∞ f * M := by
          have := Complex.fockAlphaNorm_nonneg α ∞ f; have := hM z; gcongr
      _ ≤ max (2 * M) 1 * Complex.fockAlphaNorm α ∞ f := by
          have h1 : 2 * M ≤ max (2 * M) 1 := le_max_left _ _
          have h2 : 0 ≤ Complex.fockAlphaNorm α ∞ f := Complex.fockAlphaNorm_nonneg α ∞ f
          calc 2 * Complex.fockAlphaNorm α ∞ f * M
              = (2 * M) * Complex.fockAlphaNorm α ∞ f := by ring
            _ ≤ max (2 * M) 1 * Complex.fockAlphaNorm α ∞ f :=
                mul_le_mul_of_nonneg_right h1 h2

/-- Corollary of `isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO` for classical
`TauCeti.MemBMO`: for `φ ∈ BMO(ℂ, dA)`, `T_φ` is bounded on `F_α^∞` if and only if
`\tilde{φ}_t ∈ L^∞(ℂ, dA)` (`0 < α`, `0 < t`). -/
theorem isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memBMO {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume) :
    IsBoundedToeplitzSymbol α φ ↔ MemLp (Complex.berezinFun α t φ) ∞ volume :=
  isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO hα ht (MemFockBMO.of_memBMO hφ)

/-- Theorem 4.6 (`main.tex:566-576`): for `φ ∈ BMO^1` (`MemFockBMO`), if `T_φ` is compact on
`F_α^∞`, then `\tilde{φ}_t ∈ C_0(ℂ)` (`0 < α`, `0 < t`). -/
theorem tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memFockBMO {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) {φ : ℂ → ℂ} (hφ : MemFockBMO φ)
    (hT : IsCompactToeplitzSymbol α φ) :
    Tendsto (Complex.berezinFun α t φ) (cocompact ℂ) (𝓝 0) := by
  rw [← tendsto_cocompact_berezinFun_iff_of_memFockBMO hα two_pos ht hφ]
  by_contra hnot
  obtain ⟨ε, hε, z, hz_co, hz_ge⟩ := exists_seq_cocompact_ge_of_not_tendsto hnot
  let f : ℕ → ℂ → ℂ := fun n ↦ Complex.fockNormKernelFun α (z n)
  have hf_bln : BoundedLocallyNull α ∞ f := by
    refine ⟨fun n ↦ Complex.memFockLp_fockNormKernelFun hα (by norm_num : (1 : ℝ≥0∞) ≤ ∞) (z n),
      ⟨1, fun n ↦ le_of_eq
        (Complex.fockAlphaNorm_fockNormKernelFun hα (by norm_num : (1 : ℝ≥0∞) ≤ ∞) (z n))⟩,
      ?_⟩
    rw [Metric.tendstoLocallyUniformly_iff]; intro δ hδ x
    obtain ⟨t', ht', htc⟩ :=
      (Metric.tendstoLocallyUniformly_iff.mp
        (Complex.tendstoLocallyUniformly_fockNormKernelFun hα)) δ hδ x
    exact ⟨t', ht', hz_co.eventually htc⟩
  have hlow : ∀ n : ℕ, ε ≤ Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ (f n)) := fun n ↦ by
    have hTn := (hT.1.2.choose_spec.2 (f n) (hf_bln.1 n)).1
    have hdiag := fockInner_toeplitzSymbolFun_fockNormKernelFun hα (z n) hTn
    calc ε ≤ ‖Complex.berezinFun α 2 φ (z n)‖ := hz_ge n
      _ = ‖fockInner α (toeplitzSymbolFun α φ (f n)) (f n)‖ := by rw [hdiag]
      _ ≤ Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ (f n)) :=
            norm_fockInner_fockNormKernelFun_le hα hTn (z n)
  linarith [ge_of_tendsto' (hT.2 f hf_bln) hlow]

/-- Corollary of `tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memFockBMO` for
classical `TauCeti.MemBMO`: for `φ ∈ BMO(ℂ, dA)`, if `T_φ` is compact on `F_α^∞`, then
`\tilde{φ}_t ∈ C_0(ℂ)` (`0 < α`, `0 < t`). -/
theorem tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memBMO {α t : ℝ} (hα : 0 < α)
    (ht : 0 < t) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume)
    (hT : IsCompactToeplitzSymbol α φ) :
    Tendsto (Complex.berezinFun α t φ) (cocompact ℂ) (𝓝 0) :=
  tendsto_cocompact_berezinFun_of_isCompactToeplitzSymbol_of_memFockBMO
    hα ht (MemFockBMO.of_memBMO hφ) hT

/-- Theorem 4.7 (`main.tex:578-611`): for `φ ∈ BMO^1` (`MemFockBMO`), if
`\widetilde{|φ|}_t ∈ C_0(ℂ)`, then `T_φ` is compact on `F_α^∞` (`0 < α`, `0 < t`). -/
theorem isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) {φ : ℂ → ℂ} (hφ : MemFockBMO φ)
    (hc0 : Tendsto (Complex.berezinFun α t (fun ω : ℂ ↦ (‖φ ω‖ : ℂ))) (cocompact ℂ) (𝓝 0)) :
    IsCompactToeplitzSymbol α φ := by
  let φ_abs : ℂ → ℂ := fun ω : ℂ ↦ (‖φ ω‖ : ℂ)
  have hφ_abs_bmo : MemFockBMO φ_abs := memFockBMO_ofReal_norm_of_memFockBMO hφ
  have hc0_1 : Tendsto (Complex.berezinFun α 1 φ_abs) (cocompact ℂ) (𝓝 0) :=
    (tendsto_cocompact_berezinFun_iff_of_memFockBMO hα ht one_pos hφ_abs_bmo).mp hc0
  have hLp1_abs : MemLp (Complex.berezinFun α 1 φ_abs) ∞ volume :=
    memLp_top_of_continuous_of_tendsto_cocompact
      (continuous_berezinFun_of_memFockBMO hα one_pos hφ_abs_bmo) hc0_1
  have hLp1 : MemLp (Complex.berezinFun α 1 φ) ∞ volume :=
    (memLp_top_berezinFun_iff_norm_of_memFockBMO hα one_pos hφ).mpr hLp1_abs
  have hbdd : IsBoundedToeplitzSymbol α φ :=
    (isBoundedToeplitzSymbol_iff_memLp_top_berezinFun_of_memFockBMO hα one_pos hφ).mpr hLp1
  have hI1_half : Complex.SatisfiesConditionI1 (α / 2) φ :=
    satisfiesConditionI1_of_memFockBMO (half_pos hα) hφ
  have hI1_quarter : Complex.SatisfiesConditionI1 (α / 4) φ :=
    satisfiesConditionI1_of_memFockBMO (by positivity) hφ
  obtain ⟨hφ_meas, hφ_int_q⟩ :=
    (Complex.satisfiesConditionI1_iff_hasGaussianHeat_norm (by positivity : 0 < α / 4)).mp
      hI1_quarter
  refine ⟨hbdd, fun f hf ↦ ?_⟩
  rcases hf with ⟨hf_mem, ⟨M, hM⟩, hf_loc⟩
  let M₁ : ℝ := max M 0
  have hM₁ : 0 ≤ M₁ := le_max_right M 0
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK, hK_out⟩ := mem_cocompact.mp
    (Metric.tendsto_nhds.mp hc0_1 (ε / (4 * (M₁ + 1))) (by positivity))
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  let C_R : ℝ := (α / π) * Real.exp ((α / 2) * R ^ 2)
  have hCR_nn : 0 ≤ C_R := by dsimp [C_R]; positivity
  let g_dom : ℕ → ℂ → ℝ := fun n ω ↦
    C_R * ‖φ ω‖ * (‖f n ω‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g_dom n) volume := fun n ↦ by
    have hcont : Continuous (fun ω : ℂ ↦
        C_R * (‖f n ω‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)) := by
      have hfc := (hf_mem n).1.continuous; fun_prop
    refine (hφ_meas.norm.mul hcont.aestronglyMeasurable).congr (.of_forall fun ω ↦ ?_)
    dsimp only [g_dom, Pi.mul_apply]; ring
  have hg_lim : Tendsto (fun n : ℕ ↦ ∫ ω : ℂ, g_dom n ω) atTop (𝓝 0) := by
    have hdct := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
      (F := g_dom) (f := 0)
      (fun ω : ℂ ↦ (C_R * M₁) * (‖φ ω‖ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)))
      (.of_forall hg_meas)
      (.of_forall fun n ↦ .of_forall fun ω ↦ by
        dsimp only [g_dom]
        have hw_nn := Complex.fockWeightAlpha_nonneg α ω
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) ω).trans
          ((hM n).trans (le_max_left M 0))
        calc C_R * ‖φ ω‖ * (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)
            ≤ C_R * ‖φ ω‖ * M₁ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by gcongr
          _ = (C_R * M₁) * (‖φ ω‖ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)) := by ring)
      ((hφ_int_q 0).const_mul _)
      (.of_forall fun ω ↦ by
        have hf_at : Tendsto (fun n : ℕ ↦ f n ω) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]; intro δ hδ
          obtain ⟨t', ht', htn⟩ := (Metric.tendstoLocallyUniformly_iff.mp hf_loc) δ hδ ω
          filter_upwards [htn] with n hn
          simpa [dist_comm] using hn ω (mem_of_mem_nhds ht')
        have hlim0 : Tendsto (fun n : ℕ ↦ C_R * ‖φ ω‖ *
            (‖f n ω‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2))
            atTop (𝓝 (C_R * ‖φ ω‖ *
              (‖(0 : ℂ)‖ * Complex.fockWeightAlpha α ω) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2))) :=
          (((hf_at.norm.mul tendsto_const_nhds).const_mul (C_R * ‖φ ω‖)).mul tendsto_const_nhds)
        simpa [g_dom] using hlim0)
    simpa using hdct
  filter_upwards [(Metric.tendsto_nhds.mp hg_lim) (ε / 2) (half_pos hε)] with n hn_int
  have hn_int_lt : ∫ ω : ℂ, g_dom n ω < ε / 2 := by
    have hnn : 0 ≤ ∫ ω : ℂ, g_dom n ω := integral_nonneg fun x ↦ by
      dsimp [g_dom]; have := Complex.fockWeightAlpha_nonneg α x; positivity
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hn_int
  have hTn := (hbdd.2.choose_spec.2 (f n) (hf_mem n)).1
  have hnorm_le : Complex.fockAlphaNorm α ∞ (toeplitzSymbolFun α φ (f n)) ≤ ε / 2 := by
    refine (norm_fockAlphaNorm_top_le_of_forall hTn.1 (half_pos hε).le fun z ↦ ?_).2
    by_cases hz : z ∈ closedBall (0 : ℂ) R
    · have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hz
      rw [toeplitzSymbolFun_apply, Complex.integral_gaussianPlanarMeasure hα.le]
      have hdom_g : Integrable (g_dom n) volume :=
        ((hφ_int_q 0).const_mul (C_R * M₁)).mono' (hg_meas n) (.of_forall fun ω ↦ by
          dsimp only [g_dom]
          have hw_nn := Complex.fockWeightAlpha_nonneg α ω
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have hpt := (Complex.norm_apply_mul_exp_le_fockAlphaNorm_top (hf_mem n) ω).trans
            ((hM n).trans (le_max_left M 0))
          calc C_R * ‖φ ω‖ * (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                  Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)
              ≤ C_R * ‖φ ω‖ * M₁ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by gcongr
            _ = (C_R * M₁) * (‖φ ω‖ * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)) := by ring)
      have hpt_le : ‖∫ ω : ℂ, ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
          (φ ω * f n ω * conj (Complex.fockRawKernel α z ω))‖ * Complex.fockWeightAlpha α z ≤
          ∫ ω : ℂ, g_dom n ω := by
        calc ‖∫ ω : ℂ, ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
                (φ ω * f n ω * conj (Complex.fockRawKernel α z ω))‖ * Complex.fockWeightAlpha α z
            ≤ (∫ ω : ℂ, ‖((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
                (φ ω * f n ω * conj (Complex.fockRawKernel α z ω))‖) *
                Complex.fockWeightAlpha α z :=
                mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _)
                  (Complex.fockWeightAlpha_nonneg α z)
          _ = ∫ ω : ℂ, ‖((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
                (φ ω * f n ω * conj (Complex.fockRawKernel α z ω))‖ *
                Complex.fockWeightAlpha α z := (integral_mul_const _ _).symm
          _ ≤ ∫ ω : ℂ, g_dom n ω := by
                refine integral_mono_of_nonneg (.of_forall fun x ↦ by
                    dsimp [g_dom]; have := Complex.fockWeightAlpha_nonneg α x; positivity) hdom_g
                  (.of_forall fun ω ↦ ?_)
                dsimp only [g_dom, C_R]
                have hw_nn := Complex.fockWeightAlpha_nonneg α ω
                rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, norm_mul]
                have hker := norm_conj_fockRawKernel_mul_weights α z ω
                have hquad0 : -(α / 2) * ‖z - ω‖ ^ 2 ≤ (α / 2) * R ^ 2 - (α / 4) * ‖0 - ω‖ ^ 2 := by
                  have htri : ‖0 - ω‖ ≤ R + ‖z - ω‖ := by
                    calc ‖0 - ω‖ = ‖(0 - z) + (z - ω)‖ := by ring_nf
                      _ ≤ ‖0 - z‖ + ‖z - ω‖ := norm_add_le _ _
                      _ ≤ R + ‖z - ω‖ := by simpa [dist_zero_right] using hzR
                  have hsq : ‖0 - ω‖ ^ 2 ≤ 2 * R ^ 2 + 2 * ‖z - ω‖ ^ 2 := by
                    nlinarith [norm_nonneg (0 - ω), norm_nonneg (z - ω), sq_nonneg (R - ‖z - ω‖)]
                  nlinarith
                have hexp_le : Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) ≤
                    Real.exp ((α / 2) * R ^ 2) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by
                  calc Real.exp (-(α / 2) * ‖z - ω‖ ^ 2)
                      ≤ Real.exp ((α / 2) * R ^ 2 - (α / 4) * ‖0 - ω‖ ^ 2) :=
                        Real.exp_le_exp.mpr hquad0
                    _ = Real.exp ((α / 2) * R ^ 2) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by
                        rw [sub_eq_add_neg, Real.exp_add]; ring_nf
                calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
                        (‖φ ω‖ * ‖f n ω‖ * ‖conj (Complex.fockRawKernel α z ω)‖) *
                        Complex.fockWeightAlpha α z
                    = (α / π) * ‖φ ω‖ * ‖f n ω‖ *
                        (‖conj (Complex.fockRawKernel α z ω)‖ *
                          (Real.exp (-α * ‖ω‖ ^ 2) * Complex.fockWeightAlpha α z)) := by ring
                  _ = (α / π) * ‖φ ω‖ * (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                        Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by rw [hker]; ring
                  _ ≤ (α / π) * ‖φ ω‖ * (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                        (Real.exp ((α / 2) * R ^ 2) * Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2)) := by
                      gcongr
                  _ = (α / π) * Real.exp ((α / 2) * R ^ 2) * ‖φ ω‖ *
                        (‖f n ω‖ * Complex.fockWeightAlpha α ω) *
                        Real.exp (-(α / 4) * ‖0 - ω‖ ^ 2) := by ring
      exact hpt_le.trans hn_int_lt.le
    · have hzK : z ∉ K := fun hmem ↦
        hz (closedBall_subset_closedBall (le_max_left R₀ 0) (hKR₀ hmem))
      have hb_lt : ‖Complex.berezinFun α 1 φ_abs z‖ < ε / (4 * (M₁ + 1)) := by
        simpa [dist_zero_right] using hK_out hzK
      have hfn_le : Complex.fockAlphaNorm α ∞ (f n) ≤ M₁ := (hM n).trans (le_max_left M 0)
      calc ‖toeplitzSymbolFun α φ (f n) z‖ * Complex.fockWeightAlpha α z
          ≤ 2 * Complex.fockAlphaNorm α ∞ (f n) * ‖Complex.berezinFun α 1 φ_abs z‖ :=
            norm_toeplitzSymbolFun_mul_exp_le hα hI1_half (hf_mem n) z
        _ ≤ 2 * M₁ * (ε / (4 * (M₁ + 1))) := by gcongr
        _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
            nlinarith [hε]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.fockAlphaNorm_nonneg α ∞ _)]
  exact lt_of_le_of_lt hnorm_le (half_lt_self hε)

/-- Corollary of `isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO`
for classical `TauCeti.MemBMO`: for `φ ∈ BMO(ℂ, dA)`, if `\widetilde{|φ|}_t ∈ C_0(ℂ)`, then `T_φ` is
compact on `F_α^∞` (`0 < α`, `0 < t`). -/
theorem isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memBMO {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) {φ : ℂ → ℂ} (hφ : TauCeti.MemBMO φ volume)
    (hc0 : Tendsto (Complex.berezinFun α t (fun ω : ℂ ↦ (‖φ ω‖ : ℂ))) (cocompact ℂ) (𝓝 0)) :
    IsCompactToeplitzSymbol α φ :=
  isCompactToeplitzSymbol_of_tendsto_cocompact_berezinFun_norm_of_memFockBMO
    hα ht (MemFockBMO.of_memBMO hφ) hc0

/-- Source erratum witness for Theorem 4.7 (`main.tex:592-593`): even for the constant BMO symbol
`φ ≡ 1`, `∫_ℂ ‖φ(ω)‖ ‖K_z(ω)‖ dλ_α(ω) = exp((α/4) ‖z‖^2)`, so no uniform constant `C > 0`
bounds this integral across all `z ∈ ℂ`. -/
theorem counterexample_theorem4_7_kernel_integral {α : ℝ} (hα : 0 < α) :
    let φ : ℂ → ℂ := fun _ : ℂ ↦ (1 : ℂ)
    TauCeti.MemBMO φ volume ∧
      (∀ z : ℂ,
        ∫ ω : ℂ, ‖φ ω‖ * ‖Complex.fockRawKernel α z ω‖ ∂(Complex.gaussianPlanarMeasure α) =
          Real.exp ((α / 4) * ‖z‖ ^ 2)) ∧
      ¬ ∃ C > 0, ∀ z : ℂ,
        ∫ ω : ℂ, ‖φ ω‖ * ‖Complex.fockRawKernel α z ω‖ ∂(Complex.gaussianPlanarMeasure α) ≤ C := by
  intro φ
  have heval : ∀ z : ℂ,
      ∫ ω : ℂ, ‖φ ω‖ * ‖Complex.fockRawKernel α z ω‖ ∂(Complex.gaussianPlanarMeasure α) =
        Real.exp ((α / 4) * ‖z‖ ^ 2) := fun z ↦ by
    rw [Complex.integral_gaussianPlanarMeasure hα.le]
    have hcongr : (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
        (‖φ ω‖ * ‖Complex.fockRawKernel α z ω‖)) =
        fun ω : ℂ ↦ Real.exp ((α / 4) * ‖z‖ ^ 2) *
          (((α / π) * Real.exp (-α * ‖ω - (1 / 2 : ℂ) * z‖ ^ 2)) • (1 : ℝ)) := by
      ext ω
      have h1 := norm_conj_fockRawKernel_eq α z ω
      rw [Complex.norm_conj] at h1
      dsimp only [φ, smul_eq_mul]
      rw [norm_one, one_mul, h1]
      have hquad : -α * ‖ω‖ ^ 2 + (α / 2) * ‖ω‖ ^ 2 +
          -(α / 2) * ‖z - ω‖ ^ 2 + (α / 2) * ‖z‖ ^ 2 =
          (α / 4) * ‖z‖ ^ 2 + -α * ‖ω - (1 / 2 : ℂ) * z‖ ^ 2 := by
        simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
          Complex.one_re, Complex.one_im]
        ring
      calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
              (Real.exp ((α / 2) * ‖ω‖ ^ 2) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) *
                Real.exp ((α / 2) * ‖z‖ ^ 2))
          = (α / π) * (Real.exp (-α * ‖ω‖ ^ 2) * Real.exp ((α / 2) * ‖ω‖ ^ 2) *
              Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) * Real.exp ((α / 2) * ‖z‖ ^ 2)) := by ring
        _ = (α / π) * Real.exp (-α * ‖ω‖ ^ 2 + (α / 2) * ‖ω‖ ^ 2 +
              -(α / 2) * ‖z - ω‖ ^ 2 + (α / 2) * ‖z‖ ^ 2) := by
            simp only [← Real.exp_add]
        _ = (α / π) * Real.exp ((α / 4) * ‖z‖ ^ 2 + -α * ‖ω - (1 / 2 : ℂ) * z‖ ^ 2) := by
            rw [hquad]
        _ = Real.exp ((α / 4) * ‖z‖ ^ 2) *
              ((α / π) * Real.exp (-α * ‖ω - (1 / 2 : ℂ) * z‖ ^ 2) * 1) := by
            rw [Real.exp_add]; ring
    have hshift : ∫ a : ℂ, ((α / π) * Real.exp (-α * ‖a - (1 / 2 : ℂ) * z‖ ^ 2)) • (1 : ℝ) =
        ∫ a : ℂ, ((α / π) * Real.exp (-α * ‖a‖ ^ 2)) • (1 : ℝ) :=
      integral_sub_right_eq_self
        (f := fun a : ℂ ↦ ((α / π) * Real.exp (-α * ‖a‖ ^ 2)) • (1 : ℝ)) ((1 / 2 : ℂ) * z)
    rw [hcongr, integral_const_mul, hshift, ← Complex.integral_gaussianPlanarMeasure hα.le,
      integral_const, Measure.real, Complex.gaussianPlanarMeasure_univ hα, ENNReal.toReal_one,
      smul_eq_mul, mul_one, mul_one]
  refine ⟨TauCeti.memBMO_const (1 : ℂ), heval, ?_⟩
  rintro ⟨C, hC, hbound⟩
  let r : ℝ := Real.sqrt ((4 / α) * max 0 (Real.log (C + 1))) + 1
  have hr_pos : 0 < r := by positivity
  have h1 := hbound (r : ℂ)
  rw [heval, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
  have hr_sq : (4 / α) * max 0 (Real.log (C + 1)) < r ^ 2 := by
    have hsq : Real.sqrt ((4 / α) * max 0 (Real.log (C + 1))) ^ 2 < r ^ 2 := by
      dsimp [r]; nlinarith [Real.sqrt_nonneg ((4 / α) * max 0 (Real.log (C + 1)))]
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hlog_lt : Real.log (C + 1) < (α / 4) * r ^ 2 := by
    have hmul : (α / 4) * ((4 / α) * max 0 (Real.log (C + 1))) < (α / 4) * r ^ 2 :=
      mul_lt_mul_of_pos_left hr_sq (by positivity)
    have hsimp : (α / 4) * ((4 / α) * max 0 (Real.log (C + 1))) =
        max 0 (Real.log (C + 1)) := by field_simp [hα.ne']
    linarith [le_max_right (0 : ℝ) (Real.log (C + 1))]
  have hexp_gt : C + 1 < Real.exp ((α / 4) * r ^ 2) := by
    calc C + 1 = Real.exp (Real.log (C + 1)) := (Real.exp_log (by linarith)).symm
      _ < Real.exp ((α / 4) * r ^ 2) := Real.exp_lt_exp.mpr hlog_lt
  linarith

end Papers.arxiv_2502_09983
