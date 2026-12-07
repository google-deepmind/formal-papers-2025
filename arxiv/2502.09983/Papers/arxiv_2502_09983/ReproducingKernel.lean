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

public import PaperLib.Analysis.FockSpace.BanachFock
public import PaperLib.Analysis.UnconditionalBasisRigidity.DyadicKhintchine
public import Papers.arxiv_2502_09983.FockBMO

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Reproducing Kernel Pairing, Sub-Mean-Value Inequality, and Fock-Carleson Definitions

This module formalizes the foundational definitions, reproducing-kernel pairings, sub-mean-value
inequality, and preliminary results from Sections 1–2 of Sui Huang and Xin Hu, *Toeplitz Operators
on Fock Space $F_{\alpha}^{\infty}$* (`arXiv:2502.09983v1`).

## Main declarations

- `Papers.arxiv_2502_09983.fockInner`,
  `Papers.arxiv_2502_09983.fockInner_fockNormKernelFun_right`,
  `Papers.arxiv_2502_09983.fockInner_fockRawKernel_right`,
  `Papers.arxiv_2502_09983.norm_fockInner_fockNormKernelFun_le`,
  `Papers.arxiv_2502_09983.norm_fockInner_le_two_mul`
- `Papers.arxiv_2502_09983.IsRLattice`, `Papers.arxiv_2502_09983.not_exists_paper_rLattice`
- `Papers.arxiv_2502_09983.submean_norm_apply_mul_exp_rpow_le`,
  `Papers.arxiv_2502_09983.counterexample_lemma1_2`
- `Papers.arxiv_2502_09983.berezin_memLp_tfae`,
  `Papers.arxiv_2502_09983.berezin_c0_iff_of_memFockBMO`,
  `Papers.arxiv_2502_09983.berezin_c0_iff_of_memBMO`
- `Papers.arxiv_2502_09983.IsWeightedFockLp`, `Papers.arxiv_2502_09983.weightedFockENorm`,
  `Papers.arxiv_2502_09983.weightedFockNorm`
- `Papers.arxiv_2502_09983.IsFockCarlesonMeasure`,
  `Papers.arxiv_2502_09983.IsInftyQFockCarlesonMeasure`,
  `Papers.arxiv_2502_09983.IsPInftyFockCarlesonMeasure`,
  `Papers.arxiv_2502_09983.BoundedLocallyNull`,
  `Papers.arxiv_2502_09983.IsPQVanishingFockCarlesonMeasure`,
  `Papers.arxiv_2502_09983.IsInftyQVanishingFockCarlesonMeasure`,
  `Papers.arxiv_2502_09983.IsPInftyVanishingFockCarlesonMeasure`,
  `Papers.arxiv_2502_09983.tendsto_fockNorm_atTop_of_memFockLp`,
  `Papers.arxiv_2502_09983.rademacher_lattice_lower_bound`

## Source correspondence

From `main.tex` (`arXiv:2502.09983v1`):

- Section 1 (`main.tex:52-63`): `fockInner`, `fockInner_fockNormKernelFun_right`,
  `fockInner_fockRawKernel_right`, `norm_fockInner_fockNormKernelFun_le`,
  `norm_fockInner_le_two_mul`.
- Definition 1.1 (`main.tex:134-140`): `IsRLattice`, `not_exists_paper_rLattice`.
- Lemma 1.2 (`main.tex:141-144`): `submean_norm_apply_mul_exp_rpow_le`, `counterexample_lemma1_2`.
- Lemma 1.3 (`main.tex:145-149`): `berezin_memLp_tfae`.
- Lemma 1.5 (`main.tex:159-160`): `berezin_c0_iff_of_memFockBMO` (with `berezin_c0_iff_of_memBMO`
  as a corollary for classical `TauCeti.MemBMO`).
- Definition 2.1 (`main.tex:166-179`): `IsWeightedFockLp`, `weightedFockENorm`, `weightedFockNorm`.
- Definition 2.2 (`main.tex:181-193`): `IsFockCarlesonMeasure`, `IsInftyQFockCarlesonMeasure`,
  `IsPInftyFockCarlesonMeasure`.
- Definition 2.3 (`main.tex:195-203`): `BoundedLocallyNull`, `IsPQVanishingFockCarlesonMeasure`,
  `IsInftyQVanishingFockCarlesonMeasure`, `IsPInftyVanishingFockCarlesonMeasure`.
- Lemma 2.4 (`main.tex:205-207`): `tendsto_fockNorm_atTop_of_memFockLp`.

## Formalization Notes

- Lemma 1.5 (`main.tex:159-160`) cites Zhu [1] for `BMO^1` (`MemFockBMO` in `FockBMO.lean`, using
  fixed-radius balls, independent of `r > 0` and strictly larger than classical scale-invariant
  `TauCeti.MemBMO` via `MemFockBMO.of_memBMO` and `memFockBMO_re_and_not_memBMO`).
  `berezin_c0_iff_of_memFockBMO` formalizes the full `MemFockBMO` statement while
  `berezin_c0_iff_of_memBMO` preserves the classical `TauCeti.MemBMO` corollary.
- Definition 1.1 (`main.tex:134-140`) requires pairwise disjointness of `{B(a_k, r)}` rather
  than `{B(a_k, r / 2)}` alongside `⋃_k B(a_k, r) = ℂ`, which is impossible because `ℂ` is
  connected and unbounded (`not_exists_paper_rLattice`). Formalized via `Complex.IsPlanarLattice`.
- Lemma 1.2 (`main.tex:141-144`) claims a single constant `C > 0` works uniformly for all `r > 0`;
  this fails as `r → ∞` for `f = 1`, `a = 0` (`counterexample_lemma1_2`), and holds sharply for
  `0 < r ≤ r₀` with `C = (1 / π) * exp (p * α * r₀ ^ 2 / 2)`
  (`submean_norm_apply_mul_exp_rpow_le`).
-/

public noncomputable section

open MeasureTheory Filter Metric Set TopologicalSpace Topology
open scoped Real ENNReal NNReal ComplexConjugate ZeroAtInfty

namespace Papers.arxiv_2502_09983

/-! ### 1. Gaussian Inner Product and Reproducing Kernel Pairing on $F_\alpha^\infty$ -/

/-- The Gaussian sesquilinear pairing
`⟨f, g⟩ = ∫ z, f z * conj (g z) ∂(Complex.gaussianPlanarMeasure α)` (`main.tex:54`),
linear in the first slot and conjugate-linear in the second slot. -/
@[expose] def fockInner (α : ℝ) (f g : ℂ → ℂ) : ℂ :=
  ∫ z : ℂ, f z * conj (g z) ∂(Complex.gaussianPlanarMeasure α)

/-- Definitional unfolding of `fockInner`. -/
theorem fockInner_def (α : ℝ) (f g : ℂ → ℂ) :
    fockInner α f g = ∫ z : ℂ, f z * conj (g z) ∂(Complex.gaussianPlanarMeasure α) := rfl

@[simp, grind =] theorem fockInner_apply (α : ℝ) (f g : ℂ → ℂ) :
    fockInner α f g = ∫ z : ℂ, f z * conj (g z) ∂(Complex.gaussianPlanarMeasure α) := rfl

private lemma integrable_exp_neg_mul_norm_sub_sq_vol {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    Integrable (fun ω : ℂ ↦ Real.exp (-β * ‖z - ω‖ ^ 2)) volume := by
  have h0 : Integrable (fun ω : ℂ ↦ (β / π) * Real.exp (-β * ‖ω‖ ^ 2)) volume := by
    simpa using (Complex.integrable_gaussianPlanarMeasure_iff hβ.le).mp
      (Complex.integrable_norm_pow_gaussianPlanarMeasure hβ 0)
  have hc : β / π ≠ 0 := by positivity
  exact (((integrable_const_mul_iff hc.isUnit _).mp h0).comp_sub_right z).congr
    (.of_forall fun ω ↦ by dsimp only; rw [norm_sub_rev])

private lemma fockInner_fockNormKernelFun_right_of_memFockLp_one {α : ℝ} (hα : 0 < α)
    {g : ℂ → ℂ} (hg : Complex.MemFockLp α 1 g) (z : ℂ) :
    fockInner α g (Complex.fockNormKernelFun α z) = g z * (Complex.fockWeightAlpha α z : ℂ) := by
  have : Fact (0 < α) := ⟨hα⟩
  have hg2 : MemLp g 2 (Complex.gaussianPlanarMeasure α) := by
    have hm1 := hg.mono hα le_rfl (q := 2) (by norm_num)
    rw [Complex.memFockLp_iff] at hm1
    have hcont : Continuous (Complex.fockWeightedAlpha α g) := by
      have hgc := hg.1.continuous
      change Continuous fun ω : ℂ ↦ g ω * (Complex.fockWeightAlpha α ω : ℂ); fun_prop
    have hint2 : Integrable (fun ω : ℂ ↦ ‖Complex.fockWeightedAlpha α g ω‖ ^ (2 : ℝ)) volume :=
      (integrable_norm_rpow_iff hcont.aestronglyMeasurable (by norm_num) (by norm_num)).mpr hm1.2
    refine (memLp_two_iff_integrable_sq_norm hg.1.continuous.aestronglyMeasurable).mpr ?_
    rw [Complex.integrable_gaussianPlanarMeasure_iff hα.le]
    refine (hint2.const_mul (α / π)).congr (.of_forall fun ω ↦ ?_)
    dsimp only [smul_eq_mul]
    rw [Complex.norm_fockWeightedAlpha_apply, Real.mul_rpow (norm_nonneg _)
      (Complex.fockWeightAlpha_nonneg α ω), Complex.fockWeightAlpha_apply, ← Real.exp_mul,
      Real.rpow_two]
    have hexp : Real.exp (-α * ‖ω‖ ^ 2) = Real.exp (-(α / 2) * ‖ω‖ ^ 2 * 2) := by
      congr 1; ring
    rw [hexp]; ring
  let G : Complex.BargmannFockSpace α := Complex.BargmannFockSpace.ofEntire hg.1 hg2
  have hinner := Complex.inner_fockNormKernel_left (α := α) z G
  rw [Complex.BargmannFockSpace.inner_eq_integral, Complex.BargmannFockSpace.ofEntire_apply]
    at hinner
  rw [fockInner_apply]
  have hcongr : (∫ ω : ℂ, g ω * conj (Complex.fockNormKernelFun α z ω)
      ∂Complex.gaussianPlanarMeasure α) =
      ∫ ω : ℂ, conj (Complex.fockNormKernel α z ω) * G ω ∂Complex.gaussianPlanarMeasure α := by
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    change g ω * conj (Complex.exp ((α : ℂ) * conj z * ω -
      ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ))) = conj (Complex.fockNormKernel α z ω) * G ω
    rw [Complex.fockNormKernel_apply, Complex.BargmannFockSpace.ofEntire_apply, mul_comm]
  rw [hcongr, hinner, Complex.fockWeightAlpha_apply, Complex.ofReal_exp]

/-- Reproducing kernel pairing on `F_α^∞`: for `0 < α`, `f ∈ F_α^∞`, and `z : ℂ`,
`fockInner α f (Complex.fockNormKernelFun α z) = f z * (Complex.fockWeightAlpha α z : ℂ)`. -/
theorem fockInner_fockNormKernelFun_right {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) (z : ℂ) :
    fockInner α f (Complex.fockNormKernelFun α z) = f z * (Complex.fockWeightAlpha α z : ℂ) := by
  let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n : ℕ, 0 ≤ r n := fun n ↦ by
    dsimp [r]; rw [sub_nonneg, div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hr1 : ∀ n : ℕ, r n < 1 := fun n ↦ by
    dsimp [r]; rw [sub_lt_self_iff]; positivity
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have h_dil : ∀ n : ℕ, fockInner α (Complex.fockRadialDilate (r n) f)
      (Complex.fockNormKernelFun α z) =
      Complex.fockRadialDilate (r n) f z * (Complex.fockWeightAlpha α z : ℂ) := fun n ↦
    fockInner_fockNormKernelFun_right_of_memFockLp_one hα
      (Complex.memFockLp_one_fockRadialDilate hα (hr0 n) (hr1 n) hf) z
  have hbound_int : Integrable
      (fun ω : ℂ ↦ Complex.fockAlphaNorm α ∞ f * (Complex.fockWeightAlpha α ω)⁻¹ *
        ‖Complex.fockNormKernelFun α z ω‖)
      (Complex.gaussianPlanarMeasure α) := by
    rw [Complex.integrable_gaussianPlanarMeasure_iff hα.le]
    have heq : (fun ω : ℂ ↦ ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) •
        (Complex.fockAlphaNorm α ∞ f * (Complex.fockWeightAlpha α ω)⁻¹ *
          ‖Complex.fockNormKernelFun α z ω‖)) =
        fun ω : ℂ ↦ ((α / π) * Complex.fockAlphaNorm α ∞ f) *
          Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
      ext ω
      dsimp only [smul_eq_mul]
      have hker_w : Complex.fockWeightAlpha α ω * ‖Complex.fockNormKernelFun α z ω‖ =
          Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
        rw [mul_comm, ← Complex.norm_fockWeightedAlpha_apply,
          Complex.norm_fockWeightedAlpha_fockNormKernelFun, norm_sub_rev]
      have hw_rel : Real.exp (-α * ‖ω‖ ^ 2) * (Complex.fockWeightAlpha α ω)⁻¹ =
          Complex.fockWeightAlpha α ω := by
        have hw0 : Complex.fockWeightAlpha α ω ≠ 0 := (Complex.fockWeightAlpha_pos α ω).ne'
        rw [eq_comm, ← div_eq_mul_inv, eq_div_iff hw0, Complex.fockWeightAlpha_apply,
          ← Real.exp_add]
        congr 1; ring
      calc ((α / π) * Real.exp (-α * ‖ω‖ ^ 2)) *
              (Complex.fockAlphaNorm α ∞ f * (Complex.fockWeightAlpha α ω)⁻¹ *
                ‖Complex.fockNormKernelFun α z ω‖)
          = ((α / π) * Complex.fockAlphaNorm α ∞ f) *
              ((Real.exp (-α * ‖ω‖ ^ 2) * (Complex.fockWeightAlpha α ω)⁻¹) *
                ‖Complex.fockNormKernelFun α z ω‖) := by ring
        _ = ((α / π) * Complex.fockAlphaNorm α ∞ f) *
              (Complex.fockWeightAlpha α ω * ‖Complex.fockNormKernelFun α z ω‖) := by rw [hw_rel]
        _ = ((α / π) * Complex.fockAlphaNorm α ∞ f) * Real.exp (-(α / 2) * ‖z - ω‖ ^ 2) := by
              rw [hker_w]
    rw [heq]
    exact (integrable_exp_neg_mul_norm_sub_sq_vol (half_pos hα) z).const_mul _
  have hfc := hf.1.continuous
  have hker_cont : Continuous (fun ω : ℂ ↦ conj (Complex.fockNormKernelFun α z ω)) := by
    change Continuous fun ω : ℂ ↦
      conj (Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)))
    fun_prop
  have hdct := tendsto_integral_filter_of_dominated_convergence (l := (atTop : Filter ℕ))
    (F := fun (n : ℕ) (ω : ℂ) ↦
      Complex.fockRadialDilate (r n) f ω * conj (Complex.fockNormKernelFun α z ω))
    (f := fun ω : ℂ ↦ f ω * conj (Complex.fockNormKernelFun α z ω))
    (fun ω : ℂ ↦ Complex.fockAlphaNorm α ∞ f * (Complex.fockWeightAlpha α ω)⁻¹ *
      ‖Complex.fockNormKernelFun α z ω‖)
    (.of_forall fun n ↦
      ((hfc.comp (continuous_const.mul (continuous_id : Continuous fun ω : ℂ ↦ ω))).mul
        hker_cont).aestronglyMeasurable)
    (.of_forall fun n ↦ .of_forall fun ω ↦ ?_) hbound_int (.of_forall fun ω ↦ ?_)
  · have hrhs_lim : Tendsto
        (fun n : ℕ ↦ Complex.fockRadialDilate (r n) f z * (Complex.fockWeightAlpha α z : ℂ))
        atTop (𝓝 (f z * (Complex.fockWeightAlpha α z : ℂ))) := by
      have h1 : Tendsto (fun n : ℕ ↦ ((r n : ℂ) * z)) atTop (𝓝 z) := by
        simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const z
      exact ((hfc.tendsto z).comp h1).mul tendsto_const_nhds
    simp_rw [← fockInner_apply, h_dil] at hdct
    exact tendsto_nhds_unique hdct hrhs_lim
  · rw [norm_mul, Complex.norm_conj]
    change ‖f ((r n : ℂ) * ω)‖ * ‖Complex.fockNormKernelFun α z ω‖ ≤ _
    have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf ((r n : ℂ) * ω)
    have hrn0 := hr0 n
    have hrn1 := (hr1 n).le
    have hw : Complex.fockWeightAlpha α ω ≤ Complex.fockWeightAlpha α ((r n : ℂ) * ω) := by
      rw [Complex.fockWeightAlpha_apply, Complex.fockWeightAlpha_apply]
      refine Real.exp_le_exp.mpr ?_
      have hnorm : ‖(r n : ℂ) * ω‖ = r n * ‖ω‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrn0]
      rw [hnorm]
      have hsq : (r n * ‖ω‖) ^ 2 ≤ ‖ω‖ ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
      exact mul_le_mul_of_nonpos_left hsq (by linarith)
    have h1 : ‖f ((r n : ℂ) * ω)‖ * Complex.fockWeightAlpha α ω ≤ Complex.fockAlphaNorm α ∞ f :=
      (mul_le_mul_of_nonneg_left hw (norm_nonneg _)).trans hpt
    have hw0 : Complex.fockWeightAlpha α ω ≠ 0 := (Complex.fockWeightAlpha_pos α ω).ne'
    have h2 : ‖f ((r n : ℂ) * ω)‖ ≤
        Complex.fockAlphaNorm α ∞ f * (Complex.fockWeightAlpha α ω)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Complex.fockWeightAlpha_pos α ω)]
      exact h1
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  · have h1 : Tendsto (fun n : ℕ ↦ ((r n : ℂ) * ω)) atTop (𝓝 ω) := by
      simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hr_lim).mul_const ω
    exact ((hfc.tendsto ω).comp h1).mul tendsto_const_nhds

/-- Reproducing kernel pairing against the unnormalized kernel (`main.tex:61`):
for `0 < α`, `f ∈ F_α^∞`, and `z : ℂ`, `fockInner α f (Complex.fockRawKernel α z) = f z`. -/
theorem fockInner_fockRawKernel_right {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) (z : ℂ) :
    fockInner α f (Complex.fockRawKernel α z) = f z := by
  have hker_eq : (fun ω : ℂ ↦ Complex.fockNormKernelFun α z ω) =
      fun ω : ℂ ↦ Complex.fockRawKernel α z ω * (Complex.fockWeightAlpha α z : ℂ) := by
    ext ω
    change Complex.exp ((α : ℂ) * conj z * ω - ((α / 2 * ‖z‖ ^ 2 : ℝ) : ℂ)) =
      Complex.exp ((α : ℂ) * conj z * ω) * (Complex.fockWeightAlpha α z : ℂ)
    rw [Complex.fockWeightAlpha_apply, Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add]
    congr 2; push_cast; ring
  have hmul_eq : fockInner α f (Complex.fockNormKernelFun α z) =
      (Complex.fockWeightAlpha α z : ℂ) * fockInner α f (Complex.fockRawKernel α z) := by
    rw [fockInner_apply, fockInner_apply, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [congrFun hker_eq ω]
    simp only [map_mul, Complex.conj_ofReal]; ring
  have hnorm := fockInner_fockNormKernelFun_right hα hf z
  rw [hmul_eq, mul_comm (Complex.fockWeightAlpha α z : ℂ)] at hnorm
  have hw0 : (Complex.fockWeightAlpha α z : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Complex.fockWeightAlpha_pos α z).ne'
  exact mul_right_cancel₀ hw0 hnorm

/-- Sharp reproducing bound `‖fockInner α f (Complex.fockNormKernelFun α z)‖ ≤
Complex.fockAlphaNorm α ∞ f` (`0 < α`, `f ∈ F_α^∞`). -/
theorem norm_fockInner_fockNormKernelFun_le {α : ℝ} (hα : 0 < α) {f : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) (z : ℂ) :
    ‖fockInner α f (Complex.fockNormKernelFun α z)‖ ≤ Complex.fockAlphaNorm α ∞ f := by
  rw [fockInner_fockNormKernelFun_right hα hf z, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Complex.fockWeightAlpha_nonneg α z)]
  exact Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf z

/-- Integral pairing bound `‖fockInner α f g‖ ≤ 2 * Complex.fockAlphaNorm α ∞ f *
Complex.fockAlphaNorm α 1 g` for `0 < α`, `f ∈ F_α^∞`, `g ∈ F_α^1`. -/
theorem norm_fockInner_le_two_mul {α : ℝ} (hα : 0 < α) {f g : ℂ → ℂ}
    (hf : Complex.MemFockLp α ∞ f) (hg : Complex.MemFockLp α 1 g) :
    ‖fockInner α f g‖ ≤ 2 * Complex.fockAlphaNorm α ∞ f * Complex.fockAlphaNorm α 1 g := by
  rw [fockInner_apply, Complex.integral_gaussianPlanarMeasure hα.le]
  have hint_g1 : Integrable (fun z : ℂ ↦ ‖Complex.fockWeightedAlpha α g z‖) volume :=
    (memLp_one_iff_integrable.mp hg.2).norm
  have hnorm1 : Complex.fockAlphaNorm α 1 g =
      (α / (2 * π)) * ∫ z : ℂ, ‖Complex.fockWeightedAlpha α g z‖ := by
    change (Complex.fockAlphaENorm α 1 g).toReal =
      (α / (2 * π)) * ∫ z : ℂ, ‖Complex.fockWeightedAlpha α g z‖
    rw [Complex.fockAlphaENorm_of_ne_top α (by norm_num),
      ENNReal.toReal_mul, ENNReal.toReal_one, div_one, Real.rpow_one,
      ENNReal.toReal_ofReal (by positivity), eLpNorm_one_eq_lintegral_eNorm,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ norm_nonneg _)
        hg.2.aestronglyMeasurable.norm]
    · simp only [ofReal_norm]; ring
    · exact hg.2.aestronglyMeasurable
  have hdom : Integrable
      (fun z : ℂ ↦ (2 * Complex.fockAlphaNorm α ∞ f * (α / (2 * π))) *
        ‖Complex.fockWeightedAlpha α g z‖) volume :=
    hint_g1.const_mul _
  calc ‖∫ z : ℂ, ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • (f z * conj (g z))‖
      ≤ ∫ z : ℂ, ‖((α / π) * Real.exp (-α * ‖z‖ ^ 2)) • (f z * conj (g z))‖ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ z : ℂ, (2 * Complex.fockAlphaNorm α ∞ f * (α / (2 * π))) *
          ‖Complex.fockWeightedAlpha α g z‖ := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hdom
            (.of_forall fun z ↦ ?_)
          dsimp only
          rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul, Complex.norm_conj,
            Complex.norm_fockWeightedAlpha_apply, Complex.fockWeightAlpha_apply]
          have hexp : Real.exp (-α * ‖z‖ ^ 2) =
              Real.exp (-(α / 2) * ‖z‖ ^ 2) * Real.exp (-(α / 2) * ‖z‖ ^ 2) := by
            rw [← Real.exp_add]; congr 1; ring
          have hpt := Complex.norm_apply_mul_exp_le_fockAlphaNorm_top hf z
          rw [Complex.fockWeightAlpha_apply] at hpt
          have hcoef : α / π = 2 * (α / (2 * π)) := by field_simp [Real.pi_pos.ne']
          calc ((α / π) * Real.exp (-α * ‖z‖ ^ 2)) * (‖f z‖ * ‖g z‖)
              = 2 * (α / (2 * π)) * (‖f z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) *
                  (‖g z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) := by rw [hexp, hcoef]; ring
            _ ≤ 2 * (α / (2 * π)) * Complex.fockAlphaNorm α ∞ f *
                  (‖g z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) := by gcongr
            _ = (2 * Complex.fockAlphaNorm α ∞ f * (α / (2 * π))) *
                  (‖g z‖ * Real.exp (-(α / 2) * ‖z‖ ^ 2)) := by ring
    _ = 2 * Complex.fockAlphaNorm α ∞ f * Complex.fockAlphaNorm α 1 g := by
          rw [integral_const_mul, hnorm1]; ring

/-! ### 2. Planar $r$-Lattices and Sub-Mean-Value Inequality (Definition 1.1, Lemma 1.2) -/

/-- Planar `r`-lattice (`main.tex:134-140`, corrected to half-radius disjointness per Zhu [1]):
`a : ℕ → ℂ` satisfies `Complex.IsPlanarLattice r a`. -/
@[expose] def IsRLattice (r : ℝ) (a : ℕ → ℂ) : Prop :=
  Complex.IsPlanarLattice r a

/-- Definitional unfolding of `IsRLattice`. -/
theorem isRLattice_def (r : ℝ) (a : ℕ → ℂ) :
    IsRLattice r a ↔ Complex.IsPlanarLattice r a := Iff.rfl

@[simp, grind =] theorem isRLattice_iff (r : ℝ) (a : ℕ → ℂ) :
    IsRLattice r a ↔ Complex.IsPlanarLattice r a := Iff.rfl

/-- Source erratum witness for Definition 1.1 (`main.tex:136-137`): no sequence `a : ℕ → ℂ` and
radius `r > 0` can simultaneously cover `ℂ` by open balls `ball (a k) r` and make `{ball (a k) r}`
pairwise disjoint, since `ℂ` is connected and unbounded. -/
theorem not_exists_paper_rLattice :
    ¬ ∃ (r : ℝ) (a : ℕ → ℂ), 0 < r ∧ (⋃ k : ℕ, ball (a k) r) = univ ∧
      Pairwise (fun j k ↦ Disjoint (ball (a j) r) (ball (a k) r)) := by
  rintro ⟨r, a, hr, hcov, hdisj⟩
  have hne0 : (ball (a 0) r).Nonempty := ⟨a 0, mem_ball_self hr⟩
  have hcl : IsClopen (ball (a 0) r) := by
    refine ⟨?_, isOpen_ball⟩
    have hcompl : (⋃ k ∈ ({0} : Set ℕ)ᶜ, ball (a k) r) = (ball (a 0) r)ᶜ := by
      ext z; constructor
      · intro hz
        rcases mem_iUnion₂.mp hz with ⟨k, hk0, hzk⟩
        intro h0k
        exact Set.disjoint_left.mp (hdisj (Ne.symm hk0)) h0k hzk
      · intro hz
        obtain ⟨k, hzk⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ z)
        have hk0 : k ≠ 0 := fun h0 ↦ hz (h0 ▸ hzk)
        exact mem_iUnion₂.mpr ⟨k, hk0, hzk⟩
    rw [← isOpen_compl_iff, ← hcompl]
    exact isOpen_biUnion fun _ _ ↦ isOpen_ball
  have heq : ball (a 0) r = univ := IsClopen.eq_univ hcl hne0
  have hz : a 0 + ((r + 1 : ℝ) : ℂ) ∈ ball (a 0) r := heq ▸ mem_univ _
  rw [mem_ball, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hz
  linarith

private lemma finite_zeros_on_closedBall_of_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 ≠ 0) (ρ : ℝ) :
    {z : ℂ | z ∈ closedBall (0 : ℂ) ρ ∧ g z = 0}.Finite := by
  have han : AnalyticOnNhd ℂ g univ := fun z _ ↦ hg.analyticAt z
  have hnot_zero : ¬ EqOn g 0 univ := fun h ↦ hg0 (h (mem_univ 0))
  have hiso : ∀ z : ℂ, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ U ∩ {w : ℂ | g w = 0} ⊆ {z} := by
    intro z
    rcases (hg.analyticAt z).eventually_eq_zero_or_eventually_ne_zero with hloc0 | hloc_ne
    · exact absurd (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isPreconnected_univ (mem_univ z) hloc0) hnot_zero
    · rw [eventually_nhdsWithin_iff, _root_.eventually_nhds_iff] at hloc_ne
      rcases hloc_ne with ⟨U, hUsub, hUopen, hzU⟩
      refine ⟨U, hUopen, hzU, fun w ⟨hwU, hw0⟩ ↦ ?_⟩
      by_contra hne
      exact hUsub w hwU hne hw0
  choose U hUopen hzU hUsub using hiso
  have hcomp : IsCompact (closedBall (0 : ℂ) ρ ∩ {z : ℂ | g z = 0}) :=
    (isCompact_closedBall 0 ρ).inter_right (isClosed_eq hg.continuous continuous_const)
  rcases hcomp.elim_nhds_subcover U (fun z _ ↦ (hUopen z).mem_nhds (hzU z)) with ⟨s, _, hs⟩
  refine s.finite_toSet.subset fun z hz ↦ ?_
  rcases mem_iUnion₂.mp (hs hz) with ⟨w, hws, hzw⟩
  have heq : z = w := mem_singleton_iff.mp (hUsub w ⟨hzw, hz.2⟩)
  simpa [heq] using hws

private lemma circleAverage_log_norm_le_rpow_avg {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hg0 : g 0 ≠ 0) {p ρ : ℝ} (hp : 0 < p) (hρ : 0 < ρ) :
    ‖g 0‖ ^ p ≤ (2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p := by
  have han : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) |ρ|) := fun z _ ↦ hg.analyticAt z
  have hjensen := han.circleAverage_log_norm hg0
  have hsum_nn : 0 ≤ ∑ᶠ u, MeromorphicOn.divisor g (closedBall (0 : ℂ) |ρ|) u *
      Real.log (ρ * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u ↦ ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |ρ|
    · by_cases hu0 : u = 0
      · simp [hu0]
      · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply han hu]
        refine mul_nonneg (by cases analyticOrderAt g u <;> simp) ?_
        have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
        have hnorm_le : ‖u‖ ≤ ρ := by
          simpa [mem_closedBall, dist_zero_right, abs_of_pos hρ] using hu
        refine Real.log_nonneg ?_
        rw [zero_sub, norm_neg, ← div_eq_mul_inv, one_le_div hnorm_pos]
        exact hnorm_le
    · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu, Int.cast_zero, zero_mul]
  have hlog0_le : Real.log ‖g 0‖ ≤ Real.circleAverage (fun z ↦ Real.log ‖g z‖) 0 ρ := by
    linarith [hjensen]
  have hplog0_le : p * Real.log ‖g 0‖ ≤
      ⨍ θ in (0 : ℝ)..(2 * π), p * Real.log ‖g (circleMap 0 ρ θ)‖ := by
    rw [Real.circleAverage_eq_intervalAverage] at hlog0_le
    have hsmul : ⨍ θ in (0 : ℝ)..(2 * π), p * Real.log ‖g (circleMap 0 ρ θ)‖ =
        p * ⨍ θ in (0 : ℝ)..(2 * π), Real.log ‖g (circleMap 0 ρ θ)‖ := by
      rw [interval_average_eq, interval_average_eq, intervalIntegral.integral_const_mul,
        smul_eq_mul, smul_eq_mul]; ring
    rw [hsmul]
    exact mul_le_mul_of_nonneg_left hlog0_le hp.le
  have hzero_fin : {θ ∈ uIoc (0 : ℝ) (2 * π) | g (circleMap 0 ρ θ) = 0}.Finite := by
    refine Finite.of_finite_image (f := circleMap 0 ρ)
      ((finite_zeros_on_closedBall_of_entire hg hg0 ρ).subset ?_) ?_
    · rintro z ⟨θ, ⟨_, hz⟩, rfl⟩
      exact ⟨by simp [mem_closedBall, dist_zero_right, abs_of_pos hρ], hz⟩
    · intro θ₁ hθ₁ θ₂ hθ₂ hcm
      exact injOn_circleMap_of_abs_sub_le hρ.ne' (by simp [abs_of_pos Real.two_pi_pos])
        hθ₁.1 hθ₂.1 hcm
  have hae_exp : ∀ᵐ θ : ℝ ∂volume.restrict (uIoc 0 (2 * π)),
      Real.exp (p * Real.log ‖g (circleMap 0 ρ θ)‖) = ‖g (circleMap 0 ρ θ)‖ ^ p := by
    rw [ae_restrict_iff' measurableSet_uIoc]
    refine Filter.Eventually.mono (compl_mem_ae_iff.mpr (hzero_fin.measure_zero volume))
      fun θ hθ hθ_mem ↦ ?_
    have hne : g (circleMap 0 ρ θ) ≠ 0 := fun hz ↦ hθ ⟨hθ_mem, hz⟩
    rw [mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.mpr hne)]
  have hci : CircleIntegrable (fun z ↦ Real.log ‖g z‖) 0 ρ :=
    (han.mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hint1 : IntegrableOn (fun θ : ℝ ↦ p * Real.log ‖g (circleMap 0 ρ θ)‖)
      (uIoc 0 (2 * π)) volume := by
    rw [uIoc_of_le Real.two_pi_pos.le]
    exact hci.1.const_mul p
  have hcont_p : Continuous (fun θ : ℝ ↦ ‖g (circleMap 0 ρ θ)‖ ^ p) :=
    ((hg.continuous.comp (continuous_circleMap 0 ρ)).norm).rpow_const fun _ ↦ Or.inr hp.le
  have hint2 : IntegrableOn (fun θ : ℝ ↦ Real.exp (p * Real.log ‖g (circleMap 0 ρ θ)‖))
      (uIoc 0 (2 * π)) volume :=
    (integrable_congr hae_exp).mpr hcont_p.integrableOn_uIoc
  have : IsFiniteMeasure (volume.restrict (uIoc (0 : ℝ) (2 * π))) := by
    rw [uIoc_of_le Real.two_pi_pos.le]; infer_instance
  have : NeZero (volume (uIoc (0 : ℝ) (2 * π))) := ⟨by simp [Real.pi_pos]⟩
  have hjensen_exp := convexOn_exp.map_average_le Real.continuousOn_exp isClosed_univ
    (.of_forall fun _ ↦ mem_univ _) hint1 hint2
  have havg_eq : ⨍ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ p =
      (2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p := by
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖g (circleMap 0 ρ θ)‖ ^ p) (2 * π) :=
      fun θ ↦ by simp [periodic_circleMap 0 ρ θ]
    have h0eq : (∫ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ p) =
        ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p := by
      simpa [show -π + 2 * π = π by ring, zero_add] using
        (hper.intervalIntegral_add_eq (-π) 0).symm
    rw [interval_average_eq, sub_zero, smul_eq_mul, h0eq]
  calc ‖g 0‖ ^ p
      = Real.exp (p * Real.log ‖g 0‖) := by
          rw [mul_comm, Real.exp_mul, Real.exp_log (norm_pos_iff.mpr hg0)]
    _ ≤ Real.exp (⨍ θ in (0 : ℝ)..(2 * π), p * Real.log ‖g (circleMap 0 ρ θ)‖) :=
          Real.exp_le_exp.mpr hplog0_le
    _ ≤ ⨍ θ in (0 : ℝ)..(2 * π), Real.exp (p * Real.log ‖g (circleMap 0 ρ θ)‖) := hjensen_exp
    _ = ⨍ θ in (0 : ℝ)..(2 * π), ‖g (circleMap 0 ρ θ)‖ ^ p := average_congr hae_exp
    _ = (2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p := havg_eq

/-- Sub-mean-value inequality on Fock-weighted entire functions (`main.tex:141-144`, sharp local
form for `0 < r ≤ r₀` and all `p > 0`):
`‖f a * (Complex.fockWeightAlpha α a : ℂ)‖ ^ p ≤ ((1 / π) * Real.exp (p * α * r₀ ^ 2 / 2) / r ^ 2) *
∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p`. -/
theorem submean_norm_apply_mul_exp_rpow_le {α p r₀ r : ℝ} (hα : 0 < α) (hp : 0 < p)
    (hr : 0 < r) (hrr₀ : r ≤ r₀) {f : ℂ → ℂ} (hf : Differentiable ℂ f) (a : ℂ) :
    ‖f a * (Complex.fockWeightAlpha α a : ℂ)‖ ^ p ≤
      ((1 / π) * Real.exp (p * α * r₀ ^ 2 / 2) / r ^ 2) *
        ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p := by
  by_cases hfa : f a = 0
  · simp only [hfa, zero_mul, norm_zero, Real.zero_rpow hp.ne']
    exact mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_ball fun _ _ ↦
      Real.rpow_nonneg (norm_nonneg _) _)
  let g : ℂ → ℂ := fun η ↦
    f (a + η) * Complex.exp (-((α : ℂ) * conj a * η) - ((α / 2 * ‖a‖ ^ 2 : ℝ) : ℂ))
  have hg_diff : Differentiable ℂ g := by
    change Differentiable ℂ fun η : ℂ ↦
      f (a + η) * Complex.exp (-((α : ℂ) * conj a * η) - ((α / 2 * ‖a‖ ^ 2 : ℝ) : ℂ))
    fun_prop
  have hg0_eq : ‖g 0‖ = ‖f a * (Complex.fockWeightAlpha α a : ℂ)‖ := by
    simp only [g, Complex.fockWeightAlpha_apply, add_zero, mul_zero, neg_zero, zero_sub,
      norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    ring_nf
  have hg0_ne : g 0 ≠ 0 := by
    rw [← norm_ne_zero_iff, hg0_eq, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Complex.fockWeightAlpha_nonneg α a)]
    exact mul_ne_zero (norm_ne_zero_iff.mpr hfa) (Complex.fockWeightAlpha_pos α a).ne'
  have hg_shift : ∀ η : ℂ, ‖g η‖ * Complex.fockWeightAlpha α η =
      ‖f (a + η) * (Complex.fockWeightAlpha α (a + η) : ℂ)‖ := fun η ↦ by
    simp only [g, Complex.fockWeightAlpha_apply, norm_mul, Complex.norm_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    congr 2
    simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.sq_norm, Complex.normSq_apply]
    ring
  have hrad_le : ∀ ρ : ℝ, 0 < ρ →
      ρ * ‖g 0‖ ^ p ≤ (2 * π)⁻¹ * (ρ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p) := fun ρ hρ ↦ by
    have hc :=
      mul_le_mul_of_nonneg_left (circleAverage_log_norm_le_rpow_avg hg_diff hg0_ne hp hρ) hρ.le
    linarith [show ρ * ((2 * π)⁻¹ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p) =
      (2 * π)⁻¹ * (ρ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p) by ring]
  have hcont_gp : Continuous (fun z : ℂ ↦ ‖g z‖ ^ p) :=
    hg_diff.continuous.norm.rpow_const fun _ ↦ Or.inr hp.le
  have hcont_cm : Continuous (fun q : ℝ × ℝ ↦ ‖g (circleMap 0 q.1 q.2)‖ ^ p) :=
    hcont_gp.comp (by fun_prop : Continuous fun q : ℝ × ℝ ↦ circleMap 0 q.1 q.2)
  have hint_rad : IntervalIntegrable
      (fun ρ : ℝ ↦ ρ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p) volume 0 r :=
    ((continuous_id : Continuous (fun ρ : ℝ ↦ ρ)).mul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        hcont_cm (-π) π)).intervalIntegrable 0 r
  have hint_lhs : IntervalIntegrable (fun ρ : ℝ ↦ ρ * ‖g 0‖ ^ p) volume 0 r :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 r
  have hint_mono := intervalIntegral.integral_mono_on_of_le_Ioo hr.le hint_lhs
    (hint_rad.const_mul (2 * π)⁻¹) fun ρ hρ ↦ hrad_le ρ hρ.1
  have hlhs_val : (∫ ρ in (0 : ℝ)..r, ρ * ‖g 0‖ ^ p) = (r ^ 2 / 2) * ‖g 0‖ ^ p := by
    rw [intervalIntegral.integral_mul_const, integral_id]; ring
  have hpol : (∫ ρ in (0 : ℝ)..r, ρ * ∫ θ in -π..π, ‖g (circleMap 0 ρ θ)‖ ^ p) =
      ∫ η in closedBall (0 : ℂ) r, ‖g η‖ ^ p := by
    have ha := TauCeti.integral_annulus_eq_integral_circleMap (f := fun η : ℂ ↦ ‖g η‖ ^ p)
      (z₀ := 0) le_rfl hr.le hcont_gp.continuousOn
    have hset : {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ r} = closedBall (0 : ℂ) r := by
      ext z; simp [mem_closedBall, dist_zero_right]
    rw [hset] at ha
    simpa only [smul_eq_mul] using ha.symm
  rw [hlhs_val, intervalIntegral.integral_const_mul, hpol] at hint_mono
  have hball_eq : (∫ η in closedBall (0 : ℂ) r, ‖g η‖ ^ p) =
      ∫ η in ball (0 : ℂ) r, ‖g η‖ ^ p := by
    refine setIntegral_congr_set ?_
    refine ae_eq_set.mpr ⟨?_, by rw [sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]⟩
    rw [closedBall_sdiff_ball]
    exact Measure.addHaar_sphere volume 0 r
  rw [hball_eq] at hint_mono
  have hdom_ball : (∫ η in ball (0 : ℂ) r, ‖g η‖ ^ p) ≤
      Real.exp (p * α * r₀ ^ 2 / 2) *
        ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p := by
    have htrans : (∫ η in ball (0 : ℂ) r,
        ‖f (a + η) * (Complex.fockWeightAlpha α (a + η) : ℂ)‖ ^ p) =
        ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p := by
      have hpre : (fun η : ℂ ↦ a + η) ⁻¹' ball a r = ball (0 : ℂ) r := by
        ext η; simp [mem_ball, dist_eq_norm]
      rw [← hpre]
      exact (measurePreserving_add_left volume a).setIntegral_preimage_emb
        (measurableEmbedding_addLeft a)
        (fun z : ℂ ↦ ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p) (ball a r)
    rw [← htrans, ← integral_const_mul]
    have hfc := hf.continuous
    have hcont_f : Continuous (fun η : ℂ ↦
        ‖f (a + η) * (Complex.fockWeightAlpha α (a + η) : ℂ)‖ ^ p) := by
      have hc : Continuous fun η : ℂ ↦
          f (a + η) * (Complex.fockWeightAlpha α (a + η) : ℂ) := by fun_prop
      exact hc.norm.rpow_const fun _ ↦ Or.inr hp.le
    refine setIntegral_mono_on
      ((hcont_gp.continuousOn.integrableOn_compact (isCompact_closedBall 0 r)).mono_set
        ball_subset_closedBall)
      (((hcont_f.const_mul _).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 r)).mono_set ball_subset_closedBall)
      measurableSet_ball fun η hη ↦ ?_
    have hη_le : ‖η‖ ≤ r₀ := by
      rw [mem_ball, dist_zero_right] at hη; exact hη.le.trans hrr₀
    have hw_inv : (1 : ℝ) ≤ Real.exp (p * α * r₀ ^ 2 / 2) * Complex.fockWeightAlpha α η ^ p := by
      rw [Complex.fockWeightAlpha_apply, ← Real.exp_mul, ← Real.exp_add, Real.one_le_exp_iff]
      have hsq : ‖η‖ ^ 2 ≤ r₀ ^ 2 := by nlinarith [norm_nonneg η]
      have hmul : p * α * ‖η‖ ^ 2 ≤ p * α * r₀ ^ 2 := by nlinarith [mul_pos hp hα]
      linarith
    calc ‖g η‖ ^ p
        = 1 * ‖g η‖ ^ p := (one_mul _).symm
      _ ≤ (Real.exp (p * α * r₀ ^ 2 / 2) * Complex.fockWeightAlpha α η ^ p) * ‖g η‖ ^ p :=
            mul_le_mul_of_nonneg_right hw_inv (Real.rpow_nonneg (norm_nonneg _) _)
      _ = Real.exp (p * α * r₀ ^ 2 / 2) * (‖g η‖ * Complex.fockWeightAlpha α η) ^ p := by
            rw [Real.mul_rpow (norm_nonneg _) (Complex.fockWeightAlpha_nonneg α η)]; ring
      _ = Real.exp (p * α * r₀ ^ 2 / 2) *
            ‖f (a + η) * (Complex.fockWeightAlpha α (a + η) : ℂ)‖ ^ p := by
            rw [hg_shift]
  have h1 : (r ^ 2 / 2) * ‖g 0‖ ^ p ≤
      (2 * π)⁻¹ * (Real.exp (p * α * r₀ ^ 2 / 2) *
        ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p) :=
    hint_mono.trans (mul_le_mul_of_nonneg_left hdom_ball (by positivity))
  rw [hg0_eq] at h1
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  calc ‖f a * (Complex.fockWeightAlpha α a : ℂ)‖ ^ p
      = (2 / r ^ 2) * ((r ^ 2 / 2) * ‖f a * (Complex.fockWeightAlpha α a : ℂ)‖ ^ p) := by
          field_simp [hr2.ne']
    _ ≤ (2 / r ^ 2) * ((2 * π)⁻¹ * (Real.exp (p * α * r₀ ^ 2 / 2) *
          ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((1 / π) * Real.exp (p * α * r₀ ^ 2 / 2) / r ^ 2) *
          ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p := by
          field_simp [Real.pi_pos.ne', hr2.ne']

/-- Source erratum witness for Lemma 1.2 (`main.tex:141-144`): no single constant `C > 0`
for an entire function `f` satisfies
`‖f a * exp (-α/2 * ‖a‖^2)‖^p ≤ (C / r^2) * ∫_{B(a, r)} ‖f z * exp (-α/2 * ‖z‖^2)‖^p`
for all `a : ℂ` and `r > 0`, as shown by `f = 1` and `a = 0` when `r → ∞`. -/
theorem counterexample_lemma1_2 {α p : ℝ} (hα : 0 < α) (hp : 0 < p) :
    ¬ ∀ (f : ℂ → ℂ), Differentiable ℂ f → ∃ C > 0, ∀ (a : ℂ) (r : ℝ), 0 < r →
      ‖f a * (Complex.fockWeightAlpha α a : ℂ)‖ ^ p ≤
        (C / r ^ 2) * ∫ z in ball a r, ‖f z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p := by
  intro h
  obtain ⟨C, hC, hC_bound⟩ := h (fun _ ↦ (1 : ℂ)) (differentiable_const 1)
  let β : ℝ := p * α / 2
  have hβ : 0 < β := by positivity
  have hint_all : Integrable (fun z : ℂ ↦ Real.exp (-β * ‖(0 : ℂ) - z‖ ^ 2)) volume :=
    integrable_exp_neg_mul_norm_sub_sq_vol hβ 0
  set I : ℝ := ∫ z : ℂ, Real.exp (-β * ‖(0 : ℂ) - z‖ ^ 2)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set r : ℝ := Real.sqrt (C * (I + 1)) + 1
  have hr : 0 < r := by positivity
  have h1 := hC_bound 0 r hr
  have hlhs : ‖(1 : ℂ) * (Complex.fockWeightAlpha α 0 : ℂ)‖ ^ p = 1 := by
    simp [Complex.fockWeightAlpha_apply]
  have hint_ball_le : (∫ z in ball (0 : ℂ) r,
      ‖(1 : ℂ) * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p) ≤ I := by
    have heq : (fun z : ℂ ↦ ‖(1 : ℂ) * (Complex.fockWeightAlpha α z : ℂ)‖ ^ p) =
        fun z : ℂ ↦ Real.exp (-β * ‖(0 : ℂ) - z‖ ^ 2) := by
      ext z
      rw [one_mul, Complex.norm_real, Real.norm_of_nonneg (Complex.fockWeightAlpha_nonneg α z),
        Complex.fockWeightAlpha_apply, ← Real.exp_mul, zero_sub, norm_neg]
      congr 1; dsimp [β]; ring
    rw [heq]
    exact setIntegral_le_integral hint_all (.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [hlhs] at h1
  have h2 : (1 : ℝ) ≤ (C / r ^ 2) * I :=
    h1.trans (mul_le_mul_of_nonneg_left hint_ball_le (by positivity))
  have hr_sq : C * (I + 1) < r ^ 2 := by
    have hsq : Real.sqrt (C * (I + 1)) ^ 2 < r ^ 2 := by
      dsimp [r]; nlinarith [Real.sqrt_nonneg (C * (I + 1))]
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have h3 : (C / r ^ 2) * I < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hr)]
    nlinarith
  linarith

/-! ### 3. $L^p$ and $C_0$ Equivalences for Berezin Transforms (Lemmas 1.3 and 1.5) -/

/-- Lemma 1.3 (`main.tex:145-149`): for `1 ≤ p ≤ ∞`, `α > 0`, `t > 0`, `δ > 0`, and any
planar `r`-lattice `a`, `L^p(ℂ, dA)` integrability of `Complex.berezinMeasure α t μ`,
`z ↦ (μ (ball z δ)).toReal`, and `ℓ^p` summability of `k ↦ (μ (ball (a k) r)).toReal` are
equivalent. -/
theorem berezin_memLp_tfae {α t δ r : ℝ} {a : ℕ → ℂ} (hα : 0 < α) (ht : 0 < t)
    (hδ : 0 < δ) (ha : IsRLattice r a) {p : ℝ≥0∞} (hp : 1 ≤ p) (μ : Measure ℂ) :
    List.TFAE
      [Complex.HasFiniteBerezinMeasure α t μ ∧ MemLp (Complex.berezinMeasure α t μ) p volume,
       IsLocallyFiniteMeasure μ ∧ MemLp (fun z : ℂ ↦ (μ (ball z δ)).toReal) p volume,
       (∀ k : ℕ, μ (ball (a k) r) < ∞) ∧ Memℓp (fun k : ℕ ↦ (μ (ball (a k) r)).toReal) p] := by
  have htfae := Complex.berezinMeasure_memLp_tfae hα ht hδ ha hp μ
  tfae_have 1 ↔ 2 := htfae.out 2 4
  tfae_have 2 ↔ 3 := htfae.out 4 5
  tfae_finish

/-- Lemma 1.5 (`main.tex:159-160`): for `f ∈ BMO^1` (`MemFockBMO`), `α > 0`, `s > 0`, and
`t > 0`, `Complex.berezinFun α s f` vanishes at infinity if and only if
`Complex.berezinFun α t f` vanishes at infinity. -/
theorem berezin_c0_iff_of_memFockBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    {f : ℂ → ℂ} (hf : MemFockBMO f) :
    Tendsto (Complex.berezinFun α s f) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (Complex.berezinFun α t f) (cocompact ℂ) (𝓝 0) :=
  tendsto_cocompact_berezinFun_iff_of_memFockBMO hα hs ht hf

/-- Corollary of `berezin_c0_iff_of_memFockBMO` for classical `TauCeti.MemBMO`:
for `f ∈ BMO(ℂ, dA)`, `α > 0`, `s > 0`, and `t > 0`, `Complex.berezinFun α s f` vanishes at
infinity if and only if `Complex.berezinFun α t f` vanishes at infinity. -/
theorem berezin_c0_iff_of_memBMO {α s t : ℝ} (hα : 0 < α) (hs : 0 < s) (ht : 0 < t)
    {f : ℂ → ℂ} (hf : TauCeti.MemBMO f volume) :
    Tendsto (Complex.berezinFun α s f) (cocompact ℂ) (𝓝 0) ↔
      Tendsto (Complex.berezinFun α t f) (cocompact ℂ) (𝓝 0) :=
  berezin_c0_iff_of_memFockBMO hα hs ht (MemFockBMO.of_memBMO hf)

/-! ### 4. Weighted Spaces $L_\alpha^p(\mathrm{d}\mu)$ and Fock-Carleson (Defs 2.1–2.3, Lem 2.4) -/

/-- Membership in `L_α^p(dμ)` (`main.tex:166-178`). -/
@[expose] def IsWeightedFockLp (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : Prop :=
  Complex.MemWeightedFockLp α μ p f

/-- Definitional unfolding of `IsWeightedFockLp`. -/
theorem isWeightedFockLp_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    IsWeightedFockLp α μ p f ↔ Complex.MemWeightedFockLp α μ p f := Iff.rfl

@[simp, grind =] theorem isWeightedFockLp_iff (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    IsWeightedFockLp α μ p f ↔ Complex.MemWeightedFockLp α μ p f := Iff.rfl

/-- Extended `L_α^p(dμ)` seminorm in `ℝ≥0∞` (`main.tex:171, 176`). -/
@[expose] def weightedFockENorm (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ≥0∞ :=
  Complex.weightedFockLpENorm α μ p f

/-- Definitional unfolding of `weightedFockENorm`. -/
theorem weightedFockENorm_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedFockENorm α μ p f = Complex.weightedFockLpENorm α μ p f := rfl

@[simp, grind =] theorem weightedFockENorm_apply (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedFockENorm α μ p f = Complex.weightedFockLpENorm α μ p f := rfl

/-- Real-valued `L_α^p(dμ)` norm `‖f‖_{p, μ}` (`main.tex:171, 176`). -/
@[expose] def weightedFockNorm (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) : ℝ :=
  Complex.weightedFockLpNorm α μ p f

/-- Definitional unfolding of `weightedFockNorm`. -/
theorem weightedFockNorm_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedFockNorm α μ p f = Complex.weightedFockLpNorm α μ p f := rfl

@[simp, grind =] theorem weightedFockNorm_apply (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) (f : ℂ → ℂ) :
    weightedFockNorm α μ p f = Complex.weightedFockLpNorm α μ p f := rfl

/-- A positive Borel measure `μ` on `ℂ` is a `(p, q)` Fock-Carleson measure at scale `α` if the
inclusion `F_α^p → L_α^q(dμ)` is bounded (`main.tex:181-193`). -/
@[expose] def IsFockCarlesonMeasure (α : ℝ) (μ : Measure ℂ) (p q : ℝ≥0∞) : Prop :=
  ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α p f →
    weightedFockENorm α μ q f ≤ ENNReal.ofReal C * Complex.fockAlphaENorm α p f

/-- Definitional unfolding of `IsFockCarlesonMeasure`. -/
theorem isFockCarlesonMeasure_def (α : ℝ) (μ : Measure ℂ) (p q : ℝ≥0∞) :
    IsFockCarlesonMeasure α μ p q ↔
      ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α p f →
        weightedFockENorm α μ q f ≤ ENNReal.ofReal C * Complex.fockAlphaENorm α p f := Iff.rfl

@[simp, grind =] theorem isFockCarlesonMeasure_iff (α : ℝ) (μ : Measure ℂ) (p q : ℝ≥0∞) :
    IsFockCarlesonMeasure α μ p q ↔
      ∃ C > 0, ∀ f : ℂ → ℂ, Complex.MemFockLp α p f →
        weightedFockENorm α μ q f ≤ ENNReal.ofReal C * Complex.fockAlphaENorm α p f := Iff.rfl

/-- `(∞, q)` Fock-Carleson measure (`main.tex:186-188`). -/
@[expose] def IsInftyQFockCarlesonMeasure (α : ℝ) (μ : Measure ℂ) (q : ℝ≥0∞) : Prop :=
  IsFockCarlesonMeasure α μ ∞ q

/-- Definitional unfolding of `IsInftyQFockCarlesonMeasure`. -/
theorem isInftyQFockCarlesonMeasure_def (α : ℝ) (μ : Measure ℂ) (q : ℝ≥0∞) :
    IsInftyQFockCarlesonMeasure α μ q ↔ IsFockCarlesonMeasure α μ ∞ q := Iff.rfl

@[simp, grind =] theorem isInftyQFockCarlesonMeasure_iff (α : ℝ) (μ : Measure ℂ) (q : ℝ≥0∞) :
    IsInftyQFockCarlesonMeasure α μ q ↔ IsFockCarlesonMeasure α μ ∞ q := Iff.rfl

/-- `(p, ∞)` Fock-Carleson measure (`main.tex:190-192`). -/
@[expose] def IsPInftyFockCarlesonMeasure (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) : Prop :=
  IsFockCarlesonMeasure α μ p ∞

/-- Definitional unfolding of `IsPInftyFockCarlesonMeasure`. -/
theorem isPInftyFockCarlesonMeasure_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) :
    IsPInftyFockCarlesonMeasure α μ p ↔ IsFockCarlesonMeasure α μ p ∞ := Iff.rfl

@[simp, grind =] theorem isPInftyFockCarlesonMeasure_iff (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) :
    IsPInftyFockCarlesonMeasure α μ p ↔ IsFockCarlesonMeasure α μ p ∞ := Iff.rfl

/-- A sequence `f : ℕ → ℂ → ℂ` is bounded in `F_α^p` and converges to `0` uniformly on compact
subsets of `ℂ` (`main.tex:199-200`). -/
@[expose] def BoundedLocallyNull (α : ℝ) (p : ℝ≥0∞) (f : ℕ → ℂ → ℂ) : Prop :=
  (∀ n : ℕ, Complex.MemFockLp α p (f n)) ∧
    (∃ M : ℝ, ∀ n : ℕ, Complex.fockAlphaNorm α p (f n) ≤ M) ∧
    TendstoLocallyUniformly f 0 Filter.atTop

/-- Definitional unfolding of `BoundedLocallyNull`. -/
theorem boundedLocallyNull_def (α : ℝ) (p : ℝ≥0∞) (f : ℕ → ℂ → ℂ) :
    BoundedLocallyNull α p f ↔
      (∀ n : ℕ, Complex.MemFockLp α p (f n)) ∧
        (∃ M : ℝ, ∀ n : ℕ, Complex.fockAlphaNorm α p (f n) ≤ M) ∧
        TendstoLocallyUniformly f 0 Filter.atTop := Iff.rfl

@[simp, grind =] theorem boundedLocallyNull_iff (α : ℝ) (p : ℝ≥0∞) (f : ℕ → ℂ → ℂ) :
    BoundedLocallyNull α p f ↔
      (∀ n : ℕ, Complex.MemFockLp α p (f n)) ∧
        (∃ M : ℝ, ∀ n : ℕ, Complex.fockAlphaNorm α p (f n) ≤ M) ∧
        TendstoLocallyUniformly f 0 Filter.atTop := Iff.rfl

/-- `(p, q)` vanishing Fock-Carleson measure (`main.tex:153, 195-202`). -/
@[expose] def IsPQVanishingFockCarlesonMeasure (α : ℝ) (μ : Measure ℂ) (p q : ℝ≥0∞) : Prop :=
  ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α p f →
    Tendsto (fun n : ℕ ↦ weightedFockENorm α μ q (f n)) atTop (𝓝 0)

/-- Definitional unfolding of `IsPQVanishingFockCarlesonMeasure`. -/
theorem isPQVanishingFockCarlesonMeasure_def (α : ℝ) (μ : Measure ℂ) (p q : ℝ≥0∞) :
    IsPQVanishingFockCarlesonMeasure α μ p q ↔
      ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α p f →
        Tendsto (fun n : ℕ ↦ weightedFockENorm α μ q (f n)) atTop (𝓝 0) := Iff.rfl

@[simp, grind =] theorem isPQVanishingFockCarlesonMeasure_iff (α : ℝ) (μ : Measure ℂ)
    (p q : ℝ≥0∞) :
    IsPQVanishingFockCarlesonMeasure α μ p q ↔
      ∀ f : ℕ → ℂ → ℂ, BoundedLocallyNull α p f →
        Tendsto (fun n : ℕ ↦ weightedFockENorm α μ q (f n)) atTop (𝓝 0) := Iff.rfl

/-- `(∞, q)` vanishing Fock-Carleson measure (`main.tex:195-199`). -/
@[expose] def IsInftyQVanishingFockCarlesonMeasure (α : ℝ) (μ : Measure ℂ) (q : ℝ≥0∞) : Prop :=
  IsPQVanishingFockCarlesonMeasure α μ ∞ q

/-- Definitional unfolding of `IsInftyQVanishingFockCarlesonMeasure`. -/
theorem isInftyQVanishingFockCarlesonMeasure_def (α : ℝ) (μ : Measure ℂ) (q : ℝ≥0∞) :
    IsInftyQVanishingFockCarlesonMeasure α μ q ↔
      IsPQVanishingFockCarlesonMeasure α μ ∞ q := Iff.rfl

@[simp, grind =] theorem isInftyQVanishingFockCarlesonMeasure_iff (α : ℝ) (μ : Measure ℂ)
    (q : ℝ≥0∞) :
    IsInftyQVanishingFockCarlesonMeasure α μ q ↔
      IsPQVanishingFockCarlesonMeasure α μ ∞ q := Iff.rfl

/-- `(p, ∞)` vanishing Fock-Carleson measure (`main.tex:200-202`). -/
@[expose] def IsPInftyVanishingFockCarlesonMeasure (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) : Prop :=
  IsPQVanishingFockCarlesonMeasure α μ p ∞

/-- Definitional unfolding of `IsPInftyVanishingFockCarlesonMeasure`. -/
theorem isPInftyVanishingFockCarlesonMeasure_def (α : ℝ) (μ : Measure ℂ) (p : ℝ≥0∞) :
    IsPInftyVanishingFockCarlesonMeasure α μ p ↔
      IsPQVanishingFockCarlesonMeasure α μ p ∞ := Iff.rfl

@[simp, grind =] theorem isPInftyVanishingFockCarlesonMeasure_iff (α : ℝ) (μ : Measure ℂ)
    (p : ℝ≥0∞) :
    IsPInftyVanishingFockCarlesonMeasure α μ p ↔
      IsPQVanishingFockCarlesonMeasure α μ p ∞ := Iff.rfl

/-- Lemma 2.4 (`main.tex:205-207`): if `f ∈ ⋃_{p ≥ 1} F_α^p`, then
`lim_{p → ∞} ‖f‖_{p, α} = ‖f‖_{∞, α}`. -/
theorem tendsto_fockNorm_atTop_of_memFockLp {α : ℝ} (hα : 0 < α) {p₀ : ℝ≥0∞} (hp₀ : 1 ≤ p₀)
    (hp₀_top : p₀ ≠ ∞) {f : ℂ → ℂ} (hf : Complex.MemFockLp α p₀ f) :
    Tendsto (fun p : ℝ ↦ Complex.fockAlphaNorm α (ENNReal.ofReal p) f) atTop
      (𝓝 (Complex.fockAlphaNorm α ∞ f)) :=
  Complex.tendsto_fockAlphaNorm_atTop_of_memFockLp hα hp₀ hp₀_top hf

/-! ### 5. Shared Lattice-Rademacher Lower Bound for Khintchine Arguments -/

/-- Pointwise Rademacher-Khintchine lower bound on a planar `r`-lattice `a`: for `α > 0`,
`q > 0`, `F : Finset ℕ`, and `c : ℕ → ℝ`, there is a constant `κ > 0` depending only on `α, q, r`
such that for every `z : ℂ`,
`κ * ∑ k ∈ F, |c k| ^ q * (ball (a k) r).indicator 1 z ≤
((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : F → Bool,
  ‖(∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) •
    Complex.fockNormKernelFun α (a k)) z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ q`. -/
theorem rademacher_lattice_lower_bound {α q r : ℝ} (hα : 0 < α) (hq : 0 < q)
    {a : ℕ → ℂ} (ha : Complex.IsPlanarLattice r a) :
    ∃ κ > 0, ∀ (F : Finset ℕ) (c : ℕ → ℝ) (z : ℂ),
      κ * ∑ k ∈ F, |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z ≤
        ((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : F → Bool,
          ‖(∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) •
            Complex.fockNormKernelFun α (a k)) z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ q := by
  classical
  let N : ℕ := ⌊((r + r / 2) / (r / 2)) ^ 2⌋₊ + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  let c_kh : ℝ := if q < 2 then (3 : ℝ) ^ (-(2 - q) / 2) else 1
  have hc_kh_pos : 0 < c_kh := by dsimp [c_kh]; split_ifs <;> positivity
  refine ⟨c_kh * (N : ℝ)⁻¹ * Real.exp (-(α * q * r ^ 2 / 2)), by positivity, fun F c z ↦ ?_⟩
  let v : F → Unit → ℂ := fun k _ ↦
    (c k : ℂ) * (Complex.fockNormKernelFun α (a k) z * (Complex.fockWeightAlpha α z : ℂ))
  have hv_norm : ∀ k : F, ‖v k ()‖ = |c k| * Real.exp (-(α / 2) * ‖z - a k‖ ^ 2) := fun k ↦ by
    dsimp only [v]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      ← Complex.fockWeightedAlpha_apply α (Complex.fockNormKernelFun α (a k)) z,
      Complex.norm_fockWeightedAlpha_fockNormKernelFun, norm_sub_rev]
  have hrad_eq : ∀ ε : F → Bool,
      ‖(∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) •
          Complex.fockNormKernelFun α (a k)) z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ q =
        (∑ _ : Unit, ‖∑ k : F, PolydiscHardy.radSign ℂ (ε k) * v k ()‖ ^ 2) ^ (q / 2) :=
    fun ε ↦ by
      simp only [Finset.univ_unique, Finset.sum_singleton, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul, v, mul_assoc]
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
        mul_div_cancel₀ q two_ne_zero]
  have hkh : c_kh * (∑ k : F, ‖v k ()‖ ^ 2) ^ (q / 2) ≤
      ((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : F → Bool,
        ‖(∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) •
          Complex.fockNormKernelFun α (a k)) z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ q := by
    simp_rw [hrad_eq]
    by_cases hq2 : q < 2
    · have hlow :=
        PolydiscHardy.rademacher_ell2_khintchine_lower hq hq2 (Finset.univ : Finset Unit) v
      simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_coe] at hlow
      simpa [c_kh, hq2] using hlow
    · have hnot : ¬ q < 2 := hq2
      have hq2_nn : 0 ≤ q / 2 := by linarith [not_lt.mp hq2]
      simp only [c_kh, hnot, ↓reduceIte, one_mul]
      let Z : (F → Bool) → ℝ := fun ε ↦ ‖∑ k : F, PolydiscHardy.radSign ℂ (ε k) * v k ()‖ ^ 2
      have hZ_nn : ∀ ε, 0 ≤ Z ε := fun _ ↦ sq_nonneg _
      have hsec := PolydiscHardy.rademacher_ell2_second_moment (Finset.univ : Finset Unit) v
      simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_coe] at hsec
      have hμ₀ : IsProbabilityMeasure
          ((ENNReal.ofReal (((2 : ℝ) ^ F.card)⁻¹)) • (Measure.count : Measure (F → Bool))) := by
        refine ⟨?_⟩
        rw [smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
          Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, smul_eq_mul,
          ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, Nat.cast_pow, Nat.cast_ofNat,
          ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
      have hconv : ConvexOn ℝ (Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ (q / 2)) :=
        convexOn_rpow (by linarith)
      have hj := hconv.map_integral_le
        (μ := (ENNReal.ofReal (((2 : ℝ) ^ F.card)⁻¹)) • (Measure.count : Measure (F → Bool)))
        (Real.continuous_rpow_const (by positivity)).continuousOn
        isClosed_Ici (.of_forall hZ_nn) (Integrable.of_finite) (Integrable.of_finite)
      rw [integral_smul_measure, integral_smul_measure, integral_count, integral_count] at hj
      simp only [smul_eq_mul, Z] at hj
      rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg zero_le_two _))] at hj
      rw [hsec] at hj
      simpa only [Finset.univ_unique, Finset.sum_singleton] using hj
  let S : Finset F := (Finset.univ : Finset F).filter fun k : F ↦ z ∈ ball (a k) r
  have hS_card : S.card ≤ N := by
    have hfin := ha.finite_mem_ball r z
    have hsub : S.image (Subtype.val : F → ℕ) ⊆ hfin.toFinset := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨k', hk', rfl⟩
      rw [Finset.mem_filter] at hk'
      exact hfin.mem_toFinset.mpr hk'.2
    have hcard_le : S.card ≤ {k : ℕ | z ∈ ball (a k) r}.ncard := by
      rw [Set.ncard_eq_toFinset_card _ hfin,
        ← Finset.card_image_of_injective S Subtype.val_injective]
      exact Finset.card_le_card hsub
    exact hcard_le.trans ((ha.ncard_mem_ball_le ha.pos z).trans (Nat.le_succ _))
  have hsum_lower : (N : ℝ)⁻¹ * Real.exp (-(α * q * r ^ 2 / 2)) *
      ∑ k ∈ F, |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z ≤
      (∑ k : F, ‖v k ()‖ ^ 2) ^ (q / 2) := by
    have hsum_F : (∑ k ∈ F, |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z) =
        ∑ k ∈ S, |c k| ^ q := by
      rw [← Finset.sum_coe_sort F (fun k ↦
        |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z)]
      change ∑ k : F, |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z = ∑ k ∈ S, |c k| ^ q
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hzk : z ∈ ball (a k) r <;> simp [hzk]
    rw [hsum_F]
    have hS_bound : ∀ k ∈ S, |c k| ^ q * Real.exp (-(α * q * r ^ 2 / 2)) ≤
        (∑ j : F, ‖v j ()‖ ^ 2) ^ (q / 2) := fun k hk ↦ by
      have hzk : z ∈ ball (a k) r := (Finset.mem_filter.mp hk).2
      have hdist : ‖z - a k‖ < r := by simpa [mem_ball, dist_eq_norm] using hzk
      have hvk_le : ‖v k ()‖ ^ 2 ≤ ∑ j : F, ‖v j ()‖ ^ 2 :=
        Finset.single_le_sum (f := fun j : F ↦ ‖v j ()‖ ^ 2) (fun _ _ ↦ sq_nonneg _)
          (Finset.mem_univ k)
      have hrpow_le := Real.rpow_le_rpow (sq_nonneg _) hvk_le (half_pos hq).le
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat,
        mul_div_cancel₀ q two_ne_zero, hv_norm,
        Real.mul_rpow (abs_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow_le
      refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (Real.rpow_nonneg (abs_nonneg _) _)).trans hrpow_le
      have hsq : ‖z - a k‖ ^ 2 ≤ r ^ 2 := by nlinarith [norm_nonneg (z - a k)]
      nlinarith [mul_pos hα hq]
    calc (N : ℝ)⁻¹ * Real.exp (-(α * q * r ^ 2 / 2)) * ∑ k ∈ S, |c k| ^ q
        = (N : ℝ)⁻¹ * ∑ k ∈ S, |c k| ^ q * Real.exp (-(α * q * r ^ 2 / 2)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ (N : ℝ)⁻¹ * ∑ _ ∈ S, (∑ j : F, ‖v j ()‖ ^ 2) ^ (q / 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hS_bound) (by positivity)
      _ = ((S.card : ℝ) / (N : ℝ)) * (∑ j : F, ‖v j ()‖ ^ 2) ^ (q / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 1 * (∑ j : F, ‖v j ()‖ ^ 2) ^ (q / 2) := by
            refine mul_le_mul_of_nonneg_right ?_
              (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
            rw [div_le_one hN_pos]
            exact_mod_cast hS_card
      _ = (∑ j : F, ‖v j ()‖ ^ 2) ^ (q / 2) := one_mul _
  calc (c_kh * (N : ℝ)⁻¹ * Real.exp (-(α * q * r ^ 2 / 2))) *
          ∑ k ∈ F, |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z
      = c_kh * ((N : ℝ)⁻¹ * Real.exp (-(α * q * r ^ 2 / 2)) *
          ∑ k ∈ F, |c k| ^ q * (ball (a k) r).indicator (fun _ ↦ (1 : ℝ)) z) := by ring
    _ ≤ c_kh * (∑ k : F, ‖v k ()‖ ^ 2) ^ (q / 2) :=
          mul_le_mul_of_nonneg_left hsum_lower hc_kh_pos.le
    _ ≤ ((2 : ℝ) ^ F.card)⁻¹ * ∑ ε : F → Bool,
          ‖(∑ k : F, (PolydiscHardy.radSign ℂ (ε k) * (c k : ℂ)) •
            Complex.fockNormKernelFun α (a k)) z * (Complex.fockWeightAlpha α z : ℂ)‖ ^ q := hkh

end Papers.arxiv_2502_09983
