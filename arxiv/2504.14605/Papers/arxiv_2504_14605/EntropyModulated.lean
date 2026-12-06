module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Ataei, Xiaogang Wang, "Generalized
   Derangetropy Functionals for Modeling Cyclical Information Flow", arXiv:2504.14605 (v1),
   https://arxiv.org/abs/2504.14605, DOI: https://doi.org/10.3390/e27060608. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2504_14605.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2504_14605.ContourIntegrals

/-!
# PDF Preservation, Derivatives, and Smoothness for Type-I and Type-II Derangetropy

This file formalizes Theorems 1 and 3, the recursive iterate properties, the integrating factors,
the general first-derivative formulas (including repaired equation (17)), and the $C^\infty$
regularity on smooth positive-density loci from Sections 2.2 and 3.3 of Masoud Ataei and
Xiaogang Wang, *Generalized Derangetropy Functionals for Modeling Cyclical Information Flow*
(`arXiv:2504.14605v1`, *Entropy* 27(6), 2025, 608).

## Main declarations

- **Theorem 1** (`Papers.«arxiv-2504.14605».isProbabilityDensity_typeIDerangetropy`) and iterates
  `isProbabilityDensity_typeIDerangetropyIter`, `memLp_typeIDerangetropyIter`,
  `typeIDerangetropyIter_succ_eq_exp_entropy`: for every valid PDF $f$, $\rho_f$ and
  $\rho_f^{(n)}$ are valid PDFs (preserving $L^2(\mathbb{R})$ membership).
- **Theorem 3** (`Papers.«arxiv-2504.14605».isProbabilityDensity_typeIIDerangetropy`) and iterates
  `isProbabilityDensity_typeIIDerangetropyIter`, `memLp_typeIIDerangetropyIter`,
  `typeIIDerangetropyIter_succ_eq_exp_entropy`: for every valid PDF $f$, $\tau_f$ and
  $\tau_f^{(n)}$ are valid PDFs (preserving $L^2(\mathbb{R})$ membership).
- Integrating factors `integratingFactorTypeI` ($\mu_1(z) = z^z (1 - z)^{1 - z}$) and
  `integratingFactorTypeII` ($\mu_2(z) = z^{-z} (1 - z)^{-(1 - z)}$), with smoothness and
  derivatives on $(0, 1)$.
- General first derivatives `hasDerivAt_typeIDerangetropy` and `hasDerivAt_typeIIDerangetropy`
  (repaired equation (17)) and repaired $C^\infty$ regularity (`contDiffOn_typeIDerangetropy`,
  `contDiffOn_typeIIDerangetropy`) on open sets where $f \in C^\infty$ and $0 < F(x) < 1$.

## Source correspondence

- `main.tex` (`arXiv:2504.14605v1`):
  - Section 2.2, line 190 ($C^\infty$ claim): `contDiffOn_typeIDerangetropy`.
  - Section 2.2, Theorem 1 (lines 191–209): `isProbabilityDensity_typeIDerangetropy`.
  - Section 2.2, recursive Type-I (lines 212–223):
    `isProbabilityDensity_typeIDerangetropyIter`, `typeIDerangetropyIter_succ_eq_exp_entropy`.
  - Section 2.2, integrating factor $\mu_1$ (lines 241–248): `integratingFactorTypeI`.
  - Section 3.3, line 331 and equation (17) (lines 332–335): `contDiffOn_typeIIDerangetropy`,
    `hasDerivAt_typeIIDerangetropy`.
  - Section 3.3, Theorem 3 (lines 339–357): `isProbabilityDensity_typeIIDerangetropy`.
  - Section 3.3, recursive Type-II (lines 363–373):
    `isProbabilityDensity_typeIIDerangetropyIter`, `typeIIDerangetropyIter_succ_eq_exp_entropy`.
  - Section 3.3, integrating factor $\mu_2$ (lines 392–399): `integratingFactorTypeII`.

## Formalization notes

- Sections 2.2 (`main.tex`, line 190) and 3.3 (`main.tex`, line 331) assert that $\rho_f$ and
  $\tau_f$ belong to $C^\infty(\mathbb{R})$ for any absolutely continuous PDF $f$; this fails at
  points where $f$ is nonsmooth or where $F(x) \in \{0, 1\}$, and holds on open sets where
  $f \in C^\infty$ and $0 < F(x) < 1$ (`contDiffOn_typeIDerangetropy`,
  `contDiffOn_typeIIDerangetropy`).
- Equation (17) (`main.tex`, line 334) omits the factor $f(x)$ from the first two bracketed terms
  and writes $\log(F(x)/(1 - F(x)))$ in place of $\log((1 - F(x))/F(x))$;
  `hasDerivAt_typeIIDerangetropy` proves the repaired derivative identity.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped Real ContDiff

namespace Papers.arxiv_2504_14605

/-! ### PDF Preservation and Iterates for Type-I and Type-II Derangetropy -/

/-- For any valid probability density function `f`, the Type-I derangetropy functional
`typeIDerangetropy f` is a valid probability density function. -/
theorem isProbabilityDensity_typeIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    IsProbabilityDensity (typeIDerangetropy f) := by
  refine isProbabilityDensity_iff.mpr
    ⟨typeIDerangetropy_nonneg hf, integrable_typeIDerangetropy hf, ?_⟩
  let g : ℝ → ℝ := fun z ↦
    (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * z) * z ^ z * (1 - z) ^ (1 - z)
  have hcongr : typeIDerangetropy f = fun x ↦ g (realCdf f x) * f x := by
    ext x
    rw [typeIDerangetropy_def]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have h1 : Measurable (fun z : ℝ ↦ z ^ z) := by fun_prop
    have h2 : Measurable (fun z : ℝ ↦ (1 - z) ^ (1 - z)) := by fun_prop
    have hm : Measurable g :=
      ((measurable_const.mul (Real.measurable_sin.comp
        (measurable_const.mul measurable_id))).mul h1).mul h2
    exact hm.aestronglyMeasurable
  rw [hcongr, integral_comp_realCdf_mul_eq hf hg_meas]
  have hmul : (∫ z in (0 : ℝ)..1, g z) =
      (24 / (Real.pi * Real.exp 1)) *
        ∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) * z ^ z * (1 - z) ^ (1 - z) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    ext z
    simp only [g]
    ring
  rw [hmul, integral_sin_pi_mul_rpow_self_mul_one_sub]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp

/-- Every recursive Type-I derangetropy iterate $\rho_f^{(n)}$ of a valid PDF `f` is a valid PDF. -/
theorem isProbabilityDensity_typeIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (n : ℕ) : IsProbabilityDensity (typeIDerangetropyIter f n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa using isProbabilityDensity_typeIDerangetropy ih

/-- Recursive Type-I iterates preserve $L^2(\mathbb{R})$ membership on probability densities. -/
theorem memLp_typeIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 volume) (n : ℕ) : MemLp (typeIDerangetropyIter f n) 2 volume := by
  induction n with
  | zero => simpa using hf2
  | succ n ih =>
    rw [typeIDerangetropyIter_succ]
    exact memLp_typeIDerangetropy (isProbabilityDensity_typeIDerangetropyIter hf n) ih

/-- Recursive entropy-exponential relation linking $\rho_f^{(n+1)}$ to $\rho_f^{(n)}$ and its
cumulative distribution function $\mathcal{G}_f^{(n)}$. -/
theorem typeIDerangetropyIter_succ_eq_exp_entropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (n : ℕ) (x : ℝ) :
    typeIDerangetropyIter f (n + 1) x =
      (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf (typeIDerangetropyIter f n) x) *
        Real.exp (-Real.binEntropy (realCdf (typeIDerangetropyIter f n) x)) *
          typeIDerangetropyIter f n x := by
  rw [typeIDerangetropyIter_succ]
  exact typeIDerangetropy_eq_exp_entropy (isProbabilityDensity_typeIDerangetropyIter hf n) x

/-- For any valid probability density function `f`, the Type-II derangetropy functional
`typeIIDerangetropy f` is a valid probability density function. -/
theorem isProbabilityDensity_typeIIDerangetropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f) :
    IsProbabilityDensity (typeIIDerangetropy f) := by
  refine isProbabilityDensity_iff.mpr
    ⟨typeIIDerangetropy_nonneg hf, integrable_typeIIDerangetropy hf, ?_⟩
  let g : ℝ → ℝ := fun z ↦
    (Real.exp 1 / Real.pi) * (Real.sin (Real.pi * z) / (z ^ z * (1 - z) ^ (1 - z)))
  have hcongr : typeIIDerangetropy f = fun x ↦ g (realCdf f x) * f x := by
    ext x
    rw [typeIIDerangetropy_def]
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Set.Icc (0 : ℝ) 1)) := by
    have h1 : Measurable (fun z : ℝ ↦ z ^ z) := by fun_prop
    have h2 : Measurable (fun z : ℝ ↦ (1 - z) ^ (1 - z)) := by fun_prop
    have hm : Measurable g :=
      measurable_const.mul ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).div
        (h1.mul h2))
    exact hm.aestronglyMeasurable
  rw [hcongr, integral_comp_realCdf_mul_eq hf hg_meas]
  have hmul : (∫ z in (0 : ℝ)..1, g z) =
      (Real.exp 1 / Real.pi) *
        ∫ z in (0 : ℝ)..1, Real.sin (Real.pi * z) / (z ^ z * (1 - z) ^ (1 - z)) := by
    rw [← intervalIntegral.integral_const_mul]
  rw [hmul, integral_sin_pi_div_rpow_self_mul_one_sub]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hexp : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
  field_simp

/-- Every recursive Type-II derangetropy iterate $\tau_f^{(n)}$ of a valid PDF `f` is a
valid PDF. -/
theorem isProbabilityDensity_typeIIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (n : ℕ) : IsProbabilityDensity (typeIIDerangetropyIter f n) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => simpa using isProbabilityDensity_typeIIDerangetropy ih

/-- Recursive Type-II iterates preserve $L^2(\mathbb{R})$ membership on probability densities. -/
theorem memLp_typeIIDerangetropyIter {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (hf2 : MemLp f 2 volume) (n : ℕ) : MemLp (typeIIDerangetropyIter f n) 2 volume := by
  induction n with
  | zero => simpa using hf2
  | succ n ih =>
    rw [typeIIDerangetropyIter_succ]
    exact memLp_typeIIDerangetropy (isProbabilityDensity_typeIIDerangetropyIter hf n) ih

/-- Recursive entropy-exponential relation linking $\tau_f^{(n+1)}$ to $\tau_f^{(n)}$ and its
cumulative distribution function $\mathcal{G}_f^{(n)}$. -/
theorem typeIIDerangetropyIter_succ_eq_exp_entropy {f : ℝ → ℝ} (hf : IsProbabilityDensity f)
    (n : ℕ) (x : ℝ) :
    typeIIDerangetropyIter f (n + 1) x =
      (Real.exp 1 / Real.pi) * Real.sin (Real.pi * realCdf (typeIIDerangetropyIter f n) x) *
        Real.exp (Real.binEntropy (realCdf (typeIIDerangetropyIter f n) x)) *
          typeIIDerangetropyIter f n x := by
  rw [typeIIDerangetropyIter_succ]
  exact typeIIDerangetropy_eq_exp_entropy (isProbabilityDensity_typeIIDerangetropyIter hf n) x

/-! ### Integrating Factors and Calculus of `z ^ z * (1 - z) ^ (1 - z)` on `(0, 1)` -/

/-- Integrating factor $\mu_1(z) = z^z (1 - z)^{1 - z} = e^{-H_B(z)}$ for Type-I derangetropy. -/
def integratingFactorTypeI (z : ℝ) : ℝ :=
  z ^ z * (1 - z) ^ (1 - z)

theorem integratingFactorTypeI_def (z : ℝ) :
    integratingFactorTypeI z = z ^ z * (1 - z) ^ (1 - z) := by
  rfl

/-- Integrating factor $\mu_2(z) = z^{-z} (1 - z)^{-(1 - z)} = e^{H_B(z)}$ for Type-II
derangetropy. -/
def integratingFactorTypeII (z : ℝ) : ℝ :=
  (z ^ z * (1 - z) ^ (1 - z))⁻¹

theorem integratingFactorTypeII_def (z : ℝ) :
    integratingFactorTypeII z = (z ^ z * (1 - z) ^ (1 - z))⁻¹ := by
  rfl

/-- Positivity of `integratingFactorTypeI` on `(0, 1)`. -/
theorem integratingFactorTypeI_pos_on_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < integratingFactorTypeI z := by
  rw [integratingFactorTypeI_def]
  exact rpow_self_mul_one_sub_pos hz0.le hz1.le

/-- Positivity of `integratingFactorTypeII` on `(0, 1)`. -/
theorem integratingFactorTypeII_pos_on_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    0 < integratingFactorTypeII z := by
  rw [integratingFactorTypeII_def, inv_pos]
  exact rpow_self_mul_one_sub_pos hz0.le hz1.le

/-- Exponential representation of `integratingFactorTypeI` on `(0, 1)`. -/
theorem integratingFactorTypeI_eq_exp_on_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    integratingFactorTypeI z = Real.exp (z * Real.log z + (1 - z) * Real.log (1 - z)) := by
  rw [integratingFactorTypeI_def, Real.rpow_def_of_pos hz0,
    Real.rpow_def_of_pos (sub_pos.mpr hz1), ← Real.exp_add, mul_comm z (Real.log z),
    mul_comm (1 - z) (Real.log (1 - z))]

/-- Exponential representation of `integratingFactorTypeII` on `(0, 1)`. -/
theorem integratingFactorTypeII_eq_exp_on_Ioo {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    integratingFactorTypeII z = Real.exp (-(z * Real.log z + (1 - z) * Real.log (1 - z))) := by
  rw [integratingFactorTypeII_def, ← integratingFactorTypeI_def,
    integratingFactorTypeI_eq_exp_on_Ioo hz0 hz1, Real.exp_neg]

/-- Smoothness ($C^\infty$) of `integratingFactorTypeI` on `(0, 1)`. -/
theorem contDiffOn_integratingFactorTypeI :
    ContDiffOn ℝ ∞ integratingFactorTypeI (Set.Ioo (0 : ℝ) 1) := by
  have heq : Set.EqOn integratingFactorTypeI
      (fun z : ℝ ↦ Real.exp (z * Real.log z + (1 - z) * Real.log (1 - z)))
      (Set.Ioo (0 : ℝ) 1) :=
    fun _ hz ↦ integratingFactorTypeI_eq_exp_on_Ioo hz.1 hz.2
  refine ContDiffOn.congr ?_ heq
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ ↦ z * Real.log z) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_id.mul (contDiffOn_id.log fun _ hz ↦ hz.1.ne')
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ ↦ (1 - z) * Real.log (1 - z))
      (Set.Ioo (0 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).mul
      ((contDiffOn_const.sub contDiffOn_id).log fun _ hz ↦ (sub_pos.mpr hz.2).ne')
  exact (h1.add h2).exp

/-- Smoothness ($C^\infty$) of `integratingFactorTypeII` on `(0, 1)`. -/
theorem contDiffOn_integratingFactorTypeII :
    ContDiffOn ℝ ∞ integratingFactorTypeII (Set.Ioo (0 : ℝ) 1) := by
  have heq : Set.EqOn integratingFactorTypeII
      (fun z : ℝ ↦ Real.exp (-(z * Real.log z + (1 - z) * Real.log (1 - z))))
      (Set.Ioo (0 : ℝ) 1) :=
    fun _ hz ↦ integratingFactorTypeII_eq_exp_on_Ioo hz.1 hz.2
  refine ContDiffOn.congr ?_ heq
  have h1 : ContDiffOn ℝ ∞ (fun z : ℝ ↦ z * Real.log z) (Set.Ioo (0 : ℝ) 1) :=
    contDiffOn_id.mul (contDiffOn_id.log fun _ hz ↦ hz.1.ne')
  have h2 : ContDiffOn ℝ ∞ (fun z : ℝ ↦ (1 - z) * Real.log (1 - z))
      (Set.Ioo (0 : ℝ) 1) :=
    (contDiffOn_const.sub contDiffOn_id).mul
      ((contDiffOn_const.sub contDiffOn_id).log fun _ hz ↦ (sub_pos.mpr hz.2).ne')
  exact (h1.add h2).neg.exp

private lemma hasDerivAt_log_mul_add_one_sub {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun x : ℝ ↦ x * Real.log x + (1 - x) * Real.log (1 - x))
      (-Real.log ((1 - z) / z)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log z + 1) z := by
    convert (hasDerivAt_id' z).fun_mul (Real.hasDerivAt_log hz0.ne') using 1
    field_simp [hz0.ne']
  have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x)) (-Real.log (1 - z) - 1) z := by
    have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
      simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - z)⁻¹) z := by
      convert hsub.log (sub_pos.mpr hz1).ne' using 1
      ring
    convert hsub.fun_mul hlog using 1
    have hq : (1 - z) ≠ 0 := (sub_pos.mpr hz1).ne'
    field_simp
    ring
  convert h1.fun_add h2 using 1
  rw [Real.log_div (sub_pos.mpr hz1).ne' hz0.ne']
  ring

/-- Derivative of `integratingFactorTypeI` on `(0, 1)`. -/
theorem hasDerivAt_integratingFactorTypeI {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt integratingFactorTypeI
      (-Real.log ((1 - z) / z) * integratingFactorTypeI z) z := by
  have hev : integratingFactorTypeI =ᶠ[𝓝 z]
      fun x : ℝ ↦ Real.exp (x * Real.log x + (1 - x) * Real.log (1 - x)) := by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with x hx
    exact integratingFactorTypeI_eq_exp_on_Ioo hx.1 hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rw [integratingFactorTypeI_eq_exp_on_Ioo hz0 hz1]
  convert (hasDerivAt_log_mul_add_one_sub hz0 hz1).exp using 1
  ring

/-- Derivative of `integratingFactorTypeII` on `(0, 1)`. -/
theorem hasDerivAt_integratingFactorTypeII {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt integratingFactorTypeII
      (Real.log ((1 - z) / z) * integratingFactorTypeII z) z := by
  have hev : integratingFactorTypeII =ᶠ[𝓝 z]
      fun x : ℝ ↦ Real.exp (-(x * Real.log x + (1 - x) * Real.log (1 - x))) := by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with x hx
    exact integratingFactorTypeII_eq_exp_on_Ioo hx.1 hx.2
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  rw [integratingFactorTypeII_eq_exp_on_Ioo hz0 hz1]
  convert (hasDerivAt_log_mul_add_one_sub hz0 hz1).fun_neg.exp using 1
  ring

/-- Derivative of the log-odds function $z \mapsto \log((1 - z) / z)$ on $(0, 1)$ is
$-(z(1 - z))^{-1}$. -/
theorem hasDerivAt_log_one_sub_div {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (fun x : ℝ ↦ Real.log ((1 - x) / x)) (-(z * (1 - z))⁻¹) z := by
  have hev : (fun x : ℝ ↦ Real.log ((1 - x) / x)) =ᶠ[𝓝 z]
      fun x : ℝ ↦ Real.log (1 - x) - Real.log x := by
    filter_upwards [Ioo_mem_nhds hz0 hz1] with x hx
    exact Real.log_div (sub_pos.mpr hx.2).ne' hx.1.ne'
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_id' z)
  have hlog1 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-(1 - z)⁻¹) z := by
    convert hsub.log (sub_pos.mpr hz1).ne' using 1
    ring
  convert hlog1.fun_sub (Real.hasDerivAt_log hz0.ne') using 1
  have hq : 1 - z ≠ 0 := (sub_pos.mpr hz1).ne'
  have hz : z ≠ 0 := hz0.ne'
  field_simp
  ring

/-! ### General First-Derivative Formulas and Smoothness on `C^∞` Loci -/

/-- If `f` is Lebesgue integrable on `ℝ` and $C^\infty$ on an open set `s`, then `realCdf f` is
$C^\infty$ on `s`. -/
theorem contDiffOn_realCdf {f : ℝ → ℝ} (hf_int : Integrable f volume) {s : Set ℝ}
    (hs : IsOpen s) (hf_cd : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (realCdf f) s := by
  have hder : ∀ x ∈ s, HasDerivAt (realCdf f) (f x) x := fun x hx ↦
    hasDerivAt_realCdf hf_int (hf_cd.continuousOn.continuousAt (hs.mem_nhds hx))
  have hdiff : DifferentiableOn ℝ (realCdf f) s := fun x hx ↦
    (hder x hx).differentiableAt.differentiableWithinAt
  have heq : Set.EqOn (deriv (realCdf f)) f s := fun x hx ↦ (hder x hx).deriv
  exact (contDiffOn_infty_iff_deriv_of_isOpen hs).mpr ⟨hdiff, hf_cd.congr heq⟩

/-- If `f` is integrable and globally $C^\infty(\mathbb{R})$, then `realCdf f` is globally
$C^\infty(\mathbb{R})$. -/
theorem contDiff_realCdf {f : ℝ → ℝ} (hf_int : Integrable f volume)
    (hf_cd : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (realCdf f) := by
  rw [← contDiffOn_univ] at hf_cd ⊢
  exact contDiffOn_realCdf hf_int isOpen_univ hf_cd

/-- General first-derivative identity for Type-I derangetropy:
$$\frac{d}{dx}\rho_f(x) = \rho_f(x) \left[ \pi \cot(\pi F(x)) f(x) +
\log\left(\frac{F(x)}{1 - F(x)}\right) f(x) + \frac{f'(x)}{f(x)} \right].$$ -/
theorem hasDerivAt_typeIDerangetropy {f : ℝ → ℝ} {x f' : ℝ}
    (hF : HasDerivAt (realCdf f) (f x) x) (hf : HasDerivAt f f' x)
    (hF0 : 0 < realCdf f x) (hF1 : realCdf f x < 1) (hfx : f x ≠ 0) :
    HasDerivAt (typeIDerangetropy f)
      (typeIDerangetropy f x *
        (Real.pi * Real.cot (Real.pi * realCdf f x) * f x +
          Real.log (realCdf f x / (1 - realCdf f x)) * f x + f' / f x)) x := by
  have hcongr : typeIDerangetropy f = fun t ↦
      (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f t) *
        integratingFactorTypeI (realCdf f t) * f t := by
    ext t
    rw [typeIDerangetropy_def, integratingFactorTypeI_def]
    ring
  rw [hcongr]
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.pi * realCdf f t))
      (Real.cos (Real.pi * realCdf f x) * (Real.pi * f x)) x := by
    have harg : HasDerivAt (fun t ↦ Real.pi * realCdf f t) (Real.pi * f x) x :=
      hF.const_mul Real.pi
    exact (Real.hasDerivAt_sin (Real.pi * realCdf f x)).comp x harg
  have hmu : HasDerivAt (fun t ↦ integratingFactorTypeI (realCdf f t))
      ((-Real.log ((1 - realCdf f x) / realCdf f x) * integratingFactorTypeI (realCdf f x)) *
        f x) x :=
    (hasDerivAt_integratingFactorTypeI hF0 hF1).comp x hF
  have hprod := ((hsin.const_mul (24 / (Real.pi * Real.exp 1))).fun_mul hmu).fun_mul hf
  convert hprod using 1
  have hsin_ne : Real.sin (Real.pi * realCdf f x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hF0)
      (mul_lt_of_lt_one_right Real.pi_pos hF1)).ne'
  have hlog_inv : -Real.log ((1 - realCdf f x) / realCdf f x) =
      Real.log (realCdf f x / (1 - realCdf f x)) := by
    rw [← Real.log_inv, inv_div]
  rw [Real.cot_eq_cos_div_sin, hlog_inv]
  field_simp [hsin_ne, hfx]

/-- General first-derivative identity for Type-II derangetropy:
$$\frac{d}{dx}\tau_f(x) = \tau_f(x) \left[ \pi \cot(\pi F(x)) f(x) +
\log\left(\frac{1 - F(x)}{F(x)}\right) f(x) + \frac{f'(x)}{f(x)} \right].$$ -/
theorem hasDerivAt_typeIIDerangetropy {f : ℝ → ℝ} {x f' : ℝ}
    (hF : HasDerivAt (realCdf f) (f x) x) (hf : HasDerivAt f f' x)
    (hF0 : 0 < realCdf f x) (hF1 : realCdf f x < 1) (hfx : f x ≠ 0) :
    HasDerivAt (typeIIDerangetropy f)
      (typeIIDerangetropy f x *
        (Real.pi * Real.cot (Real.pi * realCdf f x) * f x +
          Real.log ((1 - realCdf f x) / realCdf f x) * f x + f' / f x)) x := by
  have hcongr : typeIIDerangetropy f = fun t ↦
      (Real.exp 1 / Real.pi) * Real.sin (Real.pi * realCdf f t) *
        integratingFactorTypeII (realCdf f t) * f t := by
    ext t
    rw [typeIIDerangetropy_def, integratingFactorTypeII_def, div_eq_mul_inv]
    ring
  rw [hcongr]
  have hsin : HasDerivAt (fun t ↦ Real.sin (Real.pi * realCdf f t))
      (Real.cos (Real.pi * realCdf f x) * (Real.pi * f x)) x := by
    have harg : HasDerivAt (fun t ↦ Real.pi * realCdf f t) (Real.pi * f x) x :=
      hF.const_mul Real.pi
    exact (Real.hasDerivAt_sin (Real.pi * realCdf f x)).comp x harg
  have hmu : HasDerivAt (fun t ↦ integratingFactorTypeII (realCdf f t))
      ((Real.log ((1 - realCdf f x) / realCdf f x) * integratingFactorTypeII (realCdf f x)) *
        f x) x :=
    (hasDerivAt_integratingFactorTypeII hF0 hF1).comp x hF
  have hprod := ((hsin.const_mul (Real.exp 1 / Real.pi)).fun_mul hmu).fun_mul hf
  convert hprod using 1
  have hsin_ne : Real.sin (Real.pi * realCdf f x) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hF0)
      (mul_lt_of_lt_one_right Real.pi_pos hF1)).ne'
  rw [Real.cot_eq_cos_div_sin]
  field_simp [hsin_ne, hfx]

/-- Smoothness ($C^\infty$) of Type-I derangetropy on open sets where $f$ is integrable and
$C^\infty$ and $0 < F(x) < 1$. -/
theorem contDiffOn_typeIDerangetropy {f : ℝ → ℝ} (hf_int : Integrable f volume) {s : Set ℝ}
    (hs : IsOpen s) (hf_cd : ContDiffOn ℝ ∞ f s)
    (hF_Ioo : ∀ x ∈ s, realCdf f x ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (typeIDerangetropy f) s := by
  have hcongr : Set.EqOn (typeIDerangetropy f) (fun x ↦
      (24 / (Real.pi * Real.exp 1)) * Real.sin (Real.pi * realCdf f x) *
        integratingFactorTypeI (realCdf f x) * f x) s := fun x _ ↦ by
    dsimp only
    rw [typeIDerangetropy_def, integratingFactorTypeI_def]
    ring
  refine ContDiffOn.congr ?_ hcongr
  have hF_cd := contDiffOn_realCdf hf_int hs hf_cd
  have hsin : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (Real.pi * realCdf f x)) s :=
    (contDiffOn_const.mul hF_cd).sin
  have hmu : ContDiffOn ℝ ∞ (fun x ↦ integratingFactorTypeI (realCdf f x)) s :=
    contDiffOn_integratingFactorTypeI.comp hF_cd hF_Ioo
  exact ((contDiffOn_const.mul hsin).mul hmu).mul hf_cd

/-- Smoothness ($C^\infty$) of Type-II derangetropy on open sets where $f$ is integrable and
$C^\infty$ and $0 < F(x) < 1$. -/
theorem contDiffOn_typeIIDerangetropy {f : ℝ → ℝ} (hf_int : Integrable f volume) {s : Set ℝ}
    (hs : IsOpen s) (hf_cd : ContDiffOn ℝ ∞ f s)
    (hF_Ioo : ∀ x ∈ s, realCdf f x ∈ Set.Ioo (0 : ℝ) 1) :
    ContDiffOn ℝ ∞ (typeIIDerangetropy f) s := by
  have hcongr : Set.EqOn (typeIIDerangetropy f) (fun x ↦
      (Real.exp 1 / Real.pi) * Real.sin (Real.pi * realCdf f x) *
        integratingFactorTypeII (realCdf f x) * f x) s := fun x _ ↦ by
    dsimp only
    rw [typeIIDerangetropy_def, integratingFactorTypeII_def, div_eq_mul_inv]
    ring
  refine ContDiffOn.congr ?_ hcongr
  have hF_cd := contDiffOn_realCdf hf_int hs hf_cd
  have hsin : ContDiffOn ℝ ∞ (fun x ↦ Real.sin (Real.pi * realCdf f x)) s :=
    (contDiffOn_const.mul hF_cd).sin
  have hmu : ContDiffOn ℝ ∞ (fun x ↦ integratingFactorTypeII (realCdf f x)) s :=
    contDiffOn_integratingFactorTypeII.comp hF_cd hF_Ioo
  exact ((contDiffOn_const.mul hsin).mul hmu).mul hf_cd

end Papers.arxiv_2504_14605
