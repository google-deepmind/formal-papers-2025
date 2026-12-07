module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Yserentant, "The regularity of
   electronic wave functions in Barron spaces", arXiv:2502.17950,
   https://arxiv.org/abs/2502.17950, DOI: https://doi.org/10.1051/m2an/2026015. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.CoulombEigenfunction.HardyEigenfunction
public import Papers.arxiv_2502_17950.InterSpace
public import Papers.arxiv_2502_17950.MultiParticle
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent

/-!
# Momentum-Space Schrödinger Operator, Hardy Bounds, and Barron Estimates

This module formalizes the first part of Section 4 (Eqs. `(4.2)`–`(4.6)`,
Lemmas 4.1–4.2) of Harry Yserentant, *The regularity of electronic wave functions in Barron
spaces* (`arXiv:2502.17950`, ESAIM: M2AN 60, 2026, 689–699): the Fourier–Sobolev bridge from
$\widehat{H}^1$ to $W^{1,2}$, boundedness of the Coulomb potential operator $V : H^1 \to L^2$ via
the Hardy inequality, the Green multiplier $G(\lambda)$ (eq. `(4.3)`) and iteration operator
$T(\lambda) = -G(\lambda) \mathcal{F}_2 V \mathcal{F}_2^{-1}$ (eq. `(4.4)`), Lemma 4.1
(eq. `(4.5)`), the equivalence between the weak electronic Schrödinger
equation (eq. `(1.1)`) and its momentum representation (eq. `(4.2)`), and Lemma 4.2
(eq. `(4.6)`).

## Main declarations

* `Papers.arxiv_2502_17950.exists_w1p_re_im_of_weightedL2`: Fourier–Sobolev bridge sending
  $u \in \widehat{H}^1(E)$ to real and imaginary $W^{1,2}(E)$ components of $\mathcal{F}_2^{-1} u$
  with the Parseval gradient identity.
* `Papers.arxiv_2502_17950.coulombPotOp`, `Papers.arxiv_2502_17950.fourierCoulombOp`:
  bounded operators $V \mathcal{F}_2^{-1}$ and $\mathcal{F}_2 V \mathcal{F}_2^{-1}$ from
  $\widehat{H}^1(\mathrm{ConfSpace}\,N)$ to $L^2(\mathrm{ConfSpace}\,N)$ via the $N$-body Hardy
  inequality.
* `Papers.arxiv_2502_17950.greenWeight`, `Papers.arxiv_2502_17950.greenOp`,
  `Papers.arxiv_2502_17950.schrodingerIterOp`, `Papers.arxiv_2502_17950.schrodingerIterH1`:
  the Green multiplier $G(\lambda) = 2 / (\|\omega\|^2 - 2\lambda)$ (eq. `(4.3)`) and
  iteration operator $T(\lambda) = -G(\lambda) \mathcal{F}_2 V \mathcal{F}_2^{-1}$
  (eq. `(4.4)`).
* `Papers.arxiv_2502_17950.schrodingerH2Const`,
  `Papers.arxiv_2502_17950.norm_schrodingerIterOp_apply_le`: Lemma 4.1 (eq. `(4.5)`),
  boundedness of $T(\lambda) : \widehat{H}^1 \to \widehat{H}^2$.
* `Papers.arxiv_2502_17950.IsWeakElectronicEigenfunction`,
  `Papers.arxiv_2502_17950.IsMomentumEigenfunction`,
  `Papers.arxiv_2502_17950.isWeakElectronicEigenfunction_iff_isMomentumEigenfunction`:
  equivalence between the weak electronic Schrödinger equation (eq. `(1.1)`) and the momentum
  equation $u + G(\lambda) \mathcal{F}_2 V \mathcal{F}_2^{-1} u = 0$ (eq. `(4.2)`).
* `Papers.arxiv_2502_17950.schrodingerBarronConst`,
  `Papers.arxiv_2502_17950.fourierCoulombOp_schwartz_coeFn_ae`,
  `Papers.arxiv_2502_17950.memLp_barron_schrodingerIterOp_schwartz`,
  `Papers.arxiv_2502_17950.norm_barron_schrodingerIterOp_schwartz_le`: Lemma 4.2
  (eq. `(4.6)`), weighted $L^1$ Barron bound for $T(\lambda)$ on Schwartz functions.

## Source correspondence

* `paper.tex` (Section 4):
  * Eqs. `(1.1)`, `(4.2)` (`paper.tex:700–707`): `IsWeakElectronicEigenfunction`,
    `IsMomentumEigenfunction`, `isWeakElectronicEigenfunction_iff_isMomentumEigenfunction`.
  * Eq. `(4.3)`: `greenWeight`, `greenWeight_mul_one_add_norm_sq_le`, `greenOp`.
  * Eq. `(4.4)`: `schrodingerIterOp`, `schrodingerIterH1`.
  * Lemma 4.1, eq. `(4.5)`: `coulombPotOp`, `fourierCoulombOp`, `schrodingerH2Const`,
    `norm_schrodingerIterOp_apply_le`.
  * Lemma 4.2, eq. `(4.6)`: `schrodingerBarronConst`,
    `fourierCoulombOp_schwartz_coeFn_ae`, `memLp_barron_schrodingerIterOp_schwartz`,
    `integral_barron_schrodingerIterOp_schwartz_le`, `norm_barron_schrodingerIterOp_schwartz_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2502_17950

open Filter MeasureTheory Module Real Set Topology
open scoped ENNReal FourierTransform Gradient InnerProductSpace Laplacian LineDeriv
  RealInnerProductSpace SchwartzMap

/-! ### Fourier–Sobolev Bridge (`WeightedL2 E 1` to `TauCeti.W1p`) -/

section FourierSobolevGeom

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private lemma inner_gradient_postcomp (L : ℂ →L[ℝ] ℝ) (ψ : 𝓢(E, ℂ)) (x v : E) :
    ⟪v, ∇ (ψ.postcompCLM L : E → ℝ) x⟫_ℝ = L (∂_{v} ψ x) := by
  have hdiff : HasFDerivAt (ψ.postcompCLM L : E → ℝ) (L.comp (fderiv ℝ (ψ : E → ℂ) x)) x :=
    L.hasFDerivAt.comp x (ψ.hasFDerivAt x)
  rw [real_inner_comm,
    show ∇ (ψ.postcompCLM L : E → ℝ) x =
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ψ.postcompCLM L : E → ℝ) x) from rfl,
    InnerProductSpace.toDual_symm_apply, hdiff.fderiv, ContinuousLinearMap.comp_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]

end FourierSobolevGeom

section FourierSobolevBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma lp2_norm_sq_eq_integral_local {F : Type*} [NormedAddCommGroup F]
    (u : Lp F (2 : ℝ≥0∞) (volume : Measure E)) :
    ‖u‖ ^ 2 = ∫ x : E, ‖(u : E → F) x‖ ^ 2 := by
  have hu := Lp.memLp u
  have h1 := hu.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
  rw [Lp.norm_def, h1, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  norm_num

private lemma lp2_norm_sq_eq_integral_restrict_top {F : Type*} [NormedAddCommGroup F]
    (u : Lp F (2 : ℝ≥0∞) ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E))) :
    ‖u‖ ^ 2 = ∫ x : E, ‖(u : E → F) x‖ ^ 2 := by
  have hu := Lp.memLp u
  have h1 := hu.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top
  rw [Lp.norm_def, h1, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ by positivity)]
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  norm_num

private lemma weightedL2ToL2_schwartzToWeightedL2 (f : 𝓢(E, ℂ)) :
    weightedL2ToL2 (E := E) zero_le_one (schwartzToWeightedL2 E 1 f) =
      f.toLp (2 : ℝ≥0∞) volume := by
  refine Lp.ext_iff.mpr ?_
  filter_upwards [weightedL2ToL2_coeFn_ae (E := E) zero_le_one (schwartzToWeightedL2 E 1 f),
    schwartzToWeightedL2_coeFn_ae (E := E) (s := 1) f, f.coeFn_toLp (2 : ℝ≥0∞) volume]
    with ω h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

private lemma unitaryFourier_lineDerivOp_apply (ψ : 𝓢(E, ℂ)) (v ω : E) :
    unitaryFourier (∂_{v} ψ : 𝓢(E, ℂ)) ω =
      (Complex.I * (⟪ω, v⟫_ℝ : ℂ)) * unitaryFourier ψ ω := by
  rw [unitaryFourier_def, unitaryFourier_def, ← SchwartzMap.fourier_coe (∂_{v} ψ),
    ← SchwartzMap.fourier_coe ψ, SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul,
    inner_smul_left]
  have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  simp only [RCLike.conj_to_real]
  push_cast
  field_simp [hpi]

private lemma memLp_gradient_schwartz_real (g : 𝓢(E, ℝ)) :
    MemLp (∇ (g : E → ℝ)) 2 volume := by
  let h : 𝓢(E, E) := (SchwartzMap.fderivCLM ℝ E ℝ g).postcompCLM
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hEq : (h : E → E) = ∇ (g : E → ℝ) := funext fun x ↦ by
    change (InnerProductSpace.toDual ℝ E).symm (SchwartzMap.fderivCLM ℝ E ℝ g x) = _
    rw [SchwartzMap.fderivCLM_apply]; rfl
  rw [← hEq]
  exact h.memLp 2 volume

private lemma schwartz_gradient_sq_eq (f : 𝓢(E, ℂ)) :
    let ψ := unitaryFourierInvSchwartzCLM E f
    (∫ x : E, ‖∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x‖ ^ 2) +
        (∫ x : E, ‖∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x‖ ^ 2) =
      ∫ ω : E, ‖ω‖ ^ 2 * ‖f ω‖ ^ 2 := by
  intro ψ
  let b := stdOrthonormalBasis ℝ E
  have huf_ψ : ∀ ω : E, unitaryFourier ψ ω = f ω := fun ω ↦ by
    rw [← unitaryFourierSchwartzCLM_apply,
      unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM]
  have hre_int : Integrable (fun x : E ↦ ‖∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x‖ ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_gradient_schwartz_real (ψ.postcompCLM Complex.reCLM)).aestronglyMeasurable).mp
      (memLp_gradient_schwartz_real (ψ.postcompCLM Complex.reCLM))
  have him_int : Integrable (fun x : E ↦ ‖∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x‖ ^ 2)
      volume :=
    (memLp_two_iff_integrable_sq_norm
      (memLp_gradient_schwartz_real (ψ.postcompCLM Complex.imCLM)).aestronglyMeasurable).mp
      (memLp_gradient_schwartz_real (ψ.postcompCLM Complex.imCLM))
  have hdir : ∀ i, ∫ x : E, ‖∂_{b i} ψ x‖ ^ 2 = ∫ ω : E, ⟪ω, b i⟫_ℝ ^ 2 * ‖f ω‖ ^ 2 := fun i ↦ by
    have hsq : ‖(unitaryFourierSchwartzCLM E (∂_{b i} ψ : 𝓢(E, ℂ))).toLp (2 : ℝ≥0∞)‖ ^ 2 =
        ‖(∂_{b i} ψ : 𝓢(E, ℂ)).toLp (2 : ℝ≥0∞)‖ ^ 2 := by
      rw [norm_toLp_unitaryFourierSchwartzCLM]
    rw [lp2_norm_sq_eq_integral_local, lp2_norm_sq_eq_integral_local] at hsq
    have h1 : ∫ ω : E, ‖((unitaryFourierSchwartzCLM E (∂_{b i} ψ : 𝓢(E, ℂ))).toLp
          (2 : ℝ≥0∞) : E → ℂ) ω‖ ^ 2 = ∫ ω : E, ⟪ω, b i⟫_ℝ ^ 2 * ‖f ω‖ ^ 2 :=
      integral_congr_ae (((unitaryFourierSchwartzCLM E (∂_{b i} ψ : 𝓢(E, ℂ))).coeFn_toLp
        (2 : ℝ≥0∞) volume).mono fun ω hω ↦ by
        dsimp only
        rw [hω, unitaryFourierSchwartzCLM_apply, unitaryFourier_lineDerivOp_apply, huf_ψ,
          norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow,
          Real.norm_eq_abs, sq_abs])
    have h2 : ∫ x : E, ‖((∂_{b i} ψ : 𝓢(E, ℂ)).toLp (2 : ℝ≥0∞) : E → ℂ) x‖ ^ 2 =
        ∫ x : E, ‖∂_{b i} ψ x‖ ^ 2 :=
      integral_congr_ae (((∂_{b i} ψ : 𝓢(E, ℂ)).coeFn_toLp (2 : ℝ≥0∞) volume).mono
        fun x hx ↦ by dsimp only; rw [hx])
    rw [← h2, ← hsq, h1]
  have hpt_x : ∀ x : E,
      ‖∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x‖ ^ 2 +
          ‖∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x‖ ^ 2 =
        ∑ i, ‖∂_{b i} ψ x‖ ^ 2 := fun x ↦ by
    have hre_sum : ‖∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x‖ ^ 2 =
        ∑ i, ⟪b i, ∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x⟫_ℝ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (b.sum_sq_norm_inner_right (∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x)).symm
    have him_sum : ‖∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x‖ ^ 2 =
        ∑ i, ⟪b i, ∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x⟫_ℝ ^ 2 := by
      simpa [Real.norm_eq_abs, sq_abs] using
        (b.sum_sq_norm_inner_right (∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x)).symm
    rw [hre_sum, him_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_gradient_postcomp Complex.reCLM, inner_gradient_postcomp Complex.imCLM,
      Complex.reCLM_apply, Complex.imCLM_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, sq, sq]
  have hpt_ω : ∀ ω : E, ∑ i, ⟪ω, b i⟫_ℝ ^ 2 * ‖f ω‖ ^ 2 = ‖ω‖ ^ 2 * ‖f ω‖ ^ 2 := fun ω ↦ by
    rw [← Finset.sum_mul]; congr 1
    simpa [Real.norm_eq_abs, sq_abs, real_inner_comm] using b.sum_sq_norm_inner_right ω
  have hdir_int : ∀ i, Integrable (fun x : E ↦ ‖∂_{b i} ψ x‖ ^ 2) volume := fun i ↦
    (memLp_two_iff_integrable_sq_norm
      ((∂_{b i} ψ : 𝓢(E, ℂ)).memLp 2 volume).aestronglyMeasurable).mp
      ((∂_{b i} ψ : 𝓢(E, ℂ)).memLp 2 volume)
  have hfreq_int : ∀ i, Integrable (fun ω : E ↦ ⟪ω, b i⟫_ℝ ^ 2 * ‖f ω‖ ^ 2) volume := fun i ↦ by
    have hmem := (unitaryFourierSchwartzCLM E (∂_{b i} ψ : 𝓢(E, ℂ))).memLp 2 volume
    refine ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem).congr
      (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [unitaryFourierSchwartzCLM_apply, unitaryFourier_lineDerivOp_apply, huf_ψ, norm_mul,
      norm_mul, Complex.norm_I, one_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
  calc (∫ x : E, ‖∇ (ψ.postcompCLM Complex.reCLM : E → ℝ) x‖ ^ 2) +
          (∫ x : E, ‖∇ (ψ.postcompCLM Complex.imCLM : E → ℝ) x‖ ^ 2)
      = ∫ x : E, ∑ i, ‖∂_{b i} ψ x‖ ^ 2 := by
        rw [← integral_add hre_int him_int]
        exact integral_congr_ae (Eventually.of_forall hpt_x)
    _ = ∑ i, ∫ x : E, ‖∂_{b i} ψ x‖ ^ 2 := integral_finsetSum Finset.univ fun i _ ↦ hdir_int i
    _ = ∑ i, ∫ ω : E, ⟪ω, b i⟫_ℝ ^ 2 * ‖f ω‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ hdir i
    _ = ∫ ω : E, ∑ i, ⟪ω, b i⟫_ℝ ^ 2 * ‖f ω‖ ^ 2 :=
        (integral_finsetSum Finset.univ fun i _ ↦ hfreq_int i).symm
    _ = ∫ ω : E, ‖ω‖ ^ 2 * ‖f ω‖ ^ 2 := integral_congr_ae (Eventually.of_forall hpt_ω)

private lemma exists_w1p_re_im_schwartz (f : 𝓢(E, ℂ)) :
    ∃ ψRe ψIm : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value ψRe : E → ℝ) =ᵐ[volume]
        (fun x ↦ (unitaryFourierInvSchwartzCLM E f x).re) ∧
      (TauCeti.W1p.value ψIm : E → ℝ) =ᵐ[volume]
        (fun x ↦ (unitaryFourierInvSchwartzCLM E f x).im) ∧
      ‖ψRe‖ ^ 2 + ‖ψIm‖ ^ 2 = ‖schwartzToWeightedL2 E 1 f‖ ^ 2 ∧
      ‖TauCeti.W1p.gradient ψRe‖ ^ 2 + ‖TauCeti.W1p.gradient ψIm‖ ^ 2 =
        ‖schwartzToWeightedL2 E 1 f‖ ^ 2 - ‖f.toLp (2 : ℝ≥0∞) volume‖ ^ 2 := by
  let ψ := unitaryFourierInvSchwartzCLM E f
  let gRe : 𝓢(E, ℝ) := ψ.postcompCLM Complex.reCLM
  let gIm : 𝓢(E, ℝ) := ψ.postcompCLM Complex.imCLM
  obtain ⟨ψRe, hRe_val, hRe_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) (u := (gRe : E → ℝ))
    (gRe.smooth 1).contDiffOn
    (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using gRe.memLp 2 volume)
    (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      memLp_gradient_schwartz_real gRe)
  obtain ⟨ψIm, hIm_val, hIm_grad⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_contDiffOn
    (mu := (volume : Measure E)) (Omega := ⊤) (p := 2) (u := (gIm : E → ℝ))
    (gIm.smooth 1).contDiffOn
    (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using gIm.memLp 2 volume)
    (by simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      memLp_gradient_schwartz_real gIm)
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
    at hRe_val hRe_grad hIm_val hIm_grad
  have hgrad_sum : ‖TauCeti.W1p.gradient ψRe‖ ^ 2 + ‖TauCeti.W1p.gradient ψIm‖ ^ 2 =
      ∫ ω : E, ‖ω‖ ^ 2 * ‖f ω‖ ^ 2 := by
    have hgRe := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ψRe
    have hgIm := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ψIm
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hgRe hgIm
    have hre_eq : ∫ x : E, ‖(TauCeti.W1p.gradient ψRe : E → E) x‖ ^ 2 =
        ∫ x : E, ‖∇ (gRe : E → ℝ) x‖ ^ 2 :=
      integral_congr_ae (hRe_grad.mono fun x hx ↦ by dsimp only; rw [hx])
    have him_eq : ∫ x : E, ‖(TauCeti.W1p.gradient ψIm : E → E) x‖ ^ 2 =
        ∫ x : E, ‖∇ (gIm : E → ℝ) x‖ ^ 2 :=
      integral_congr_ae (hIm_grad.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hgRe, ← hgIm, hre_eq, him_eq]
    exact schwartz_gradient_sq_eq f
  have hval_sum : ‖TauCeti.W1p.value ψRe‖ ^ 2 + ‖TauCeti.W1p.value ψIm‖ ^ 2 =
      ‖f.toLp (2 : ℝ≥0∞) volume‖ ^ 2 := by
    have hvRe := TauCeti.W1p.integral_value_sq_eq_norm_value_sq ψRe
    have hvIm := TauCeti.W1p.integral_value_sq_eq_norm_value_sq ψIm
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hvRe hvIm
    have hre_eq : ∫ x : E, (TauCeti.W1p.value ψRe : E → ℝ) x ^ 2 =
        ∫ x : E, (gRe : E → ℝ) x ^ 2 :=
      integral_congr_ae (hRe_val.mono fun x hx ↦ by dsimp only; rw [hx])
    have him_eq : ∫ x : E, (TauCeti.W1p.value ψIm : E → ℝ) x ^ 2 =
        ∫ x : E, (gIm : E → ℝ) x ^ 2 :=
      integral_congr_ae (hIm_val.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [← hvRe, ← hvIm, hre_eq, him_eq,
      ← integral_add
        ((memLp_two_iff_integrable_sq (gRe.memLp 2 volume).aestronglyMeasurable).mp
          (gRe.memLp 2 volume))
        ((memLp_two_iff_integrable_sq (gIm.memLp 2 volume).aestronglyMeasurable).mp
          (gIm.memLp 2 volume))]
    have hpt : ∀ x : E, (gRe x) ^ 2 + (gIm x) ^ 2 = ‖ψ x‖ ^ 2 := fun x ↦ by
      change (ψ x).re ^ 2 + (ψ x).im ^ 2 = ‖ψ x‖ ^ 2
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hplanch : ‖ψ.toLp (2 : ℝ≥0∞) volume‖ ^ 2 = ‖f.toLp (2 : ℝ≥0∞) volume‖ ^ 2 := by
      have h := norm_toLp_unitaryFourierSchwartzCLM ψ
      rw [unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM] at h; rw [h]
    rw [integral_congr_ae (Eventually.of_forall hpt), ← hplanch, lp2_norm_sq_eq_integral_local]
    exact integral_congr_ae ((ψ.coeFn_toLp (2 : ℝ≥0∞) volume).mono fun x hx ↦ by
      dsimp only; rw [hx])
  have hfreq_split : ‖schwartzToWeightedL2 E 1 f‖ ^ 2 =
      ‖f.toLp (2 : ℝ≥0∞) volume‖ ^ 2 + ∫ ω : E, ‖ω‖ ^ 2 * ‖f ω‖ ^ 2 := by
    rw [norm_schwartzToWeightedL2_sq, lp2_norm_sq_eq_integral_local]
    have hL2 : ∫ ω : E, ‖(f.toLp (2 : ℝ≥0∞) volume : E → ℂ) ω‖ ^ 2 = ∫ ω : E, ‖f ω‖ ^ 2 :=
      integral_congr_ae ((f.coeFn_toLp (2 : ℝ≥0∞) volume).mono fun ω hω ↦ by dsimp only; rw [hω])
    have hint1 : Integrable (fun ω : E ↦ ‖f ω‖ ^ 2) volume :=
      (memLp_two_iff_integrable_sq_norm (f.memLp 2 volume).aestronglyMeasurable).mp
        (f.memLp 2 volume)
    have hint_tot : Integrable (fun ω : E ↦ (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖f ω‖ ^ 2) volume := by
      refine (memLp_two_sobolevMeasure_iff.mp (Lp.memLp (schwartzToWeightedL2 E 1 f))).2.congr ?_
      filter_upwards [schwartzToWeightedL2_coeFn_ae (E := E) (s := 1) f] with ω hω
      rw [sobolevWeight_def, hω]
    have hint2 : Integrable (fun ω : E ↦ ‖ω‖ ^ 2 * ‖f ω‖ ^ 2) volume :=
      (hint_tot.sub hint1).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.sub_apply]; rw [Real.rpow_one]; ring)
    rw [hL2, ← integral_add hint1 hint2]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [Real.rpow_one]; ring)
  refine ⟨ψRe, ψIm, hRe_val, hIm_val, ?_, ?_⟩
  · rw [TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq ψRe,
      TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq ψIm, hfreq_split]; linarith
  · linarith

private lemma weightedL2_norm_sq_sub_l2_eq (u : WeightedL2 E 1) :
    ‖u‖ ^ 2 - ‖weightedL2ToL2 zero_le_one u‖ ^ 2 =
      ∫ ω : E, ‖ω‖ ^ 2 * ‖(u : E → ℂ) ω‖ ^ 2 := by
  rw [weightedL2_norm_sq_eq_integral, lp2_norm_sq_eq_integral_local]
  have h1 : Integrable (fun ω : E ↦ (1 + ‖ω‖ ^ 2) ^ (1 : ℝ) * ‖(u : E → ℂ) ω‖ ^ 2) volume :=
    (memLp_two_sobolevMeasure_iff.mp (Lp.memLp u)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [sobolevWeight_def])
  have h2_eq : ∫ ω : E, ‖(weightedL2ToL2 zero_le_one u : E → ℂ) ω‖ ^ 2 =
      ∫ ω : E, ‖(u : E → ℂ) ω‖ ^ 2 :=
    integral_congr_ae ((weightedL2ToL2_coeFn_ae zero_le_one u).mono fun ω hω ↦ by
      dsimp only; rw [hω])
  have h2 : Integrable (fun ω : E ↦ ‖(u : E → ℂ) ω‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm
      (Lp.memLp (weightedL2ToL2 zero_le_one u)).aestronglyMeasurable).mp
      (Lp.memLp (weightedL2ToL2 zero_le_one u))).congr
      ((weightedL2ToL2_coeFn_ae zero_le_one u).mono fun ω hω ↦ by dsimp only; rw [hω])
  rw [h2_eq, ← integral_sub h1 h2]
  exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
    dsimp only [Pi.sub_apply]; rw [Real.rpow_one]; ring)

private lemma exists_w1p_limit_of_tendsto_comp {L : ℂ →L[ℝ] ℝ} (hL_norm : ∀ z : ℂ, ‖L z‖ ≤ ‖z‖)
    {f : ℕ → 𝓢(E, ℂ)} {ψ : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)}
    (hψ_tend : Tendsto (fun n ↦ (unitaryFourierInvSchwartzCLM E (f n)).toLp (2 : ℝ≥0∞) volume)
      atTop (𝓝 ψ))
    {uComp : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2}
    (hu_val : ∀ n, (TauCeti.W1p.value (uComp n) : E → ℝ) =ᵐ[volume]
      fun x ↦ L (unitaryFourierInvSchwartzCLM E (f n) x))
    (hcauchy : CauchySeq uComp) :
    ∃ ψComp : TauCeti.W1p (volume : Measure E) ⊤ 2,
      Tendsto uComp atTop (𝓝 ψComp) ∧
      (TauCeti.W1p.value ψComp : E → ℝ) =ᵐ[volume] fun x ↦ L ((ψ : E → ℂ) x) := by
  obtain ⟨ψComp, hψComp⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hψ_mem : MemLp (fun x ↦ L ((ψ : E → ℂ) x)) 2
      ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E)) := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using
      (Lp.memLp ψ).continuousLinearMap_comp L
  let compLp : Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E)) :=
    hψ_mem.toLp _
  have hcomp_ae : (compLp : E → ℝ) =ᵐ[volume] fun x ↦ L ((ψ : E → ℂ) x) := by
    simpa only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] using hψ_mem.coeFn_toLp
  have h_lim : Tendsto (fun n ↦ TauCeti.W1p.value (uComp n)) atTop (𝓝 compLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hψ_tend)
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), lp2_norm_sq_eq_integral_restrict_top,
      lp2_norm_sq_eq_integral_local]
    have hsub_ae : ((TauCeti.W1p.value (uComp n) - compLp :
          Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E))) :
          E → ℝ) =ᵐ[volume]
        fun x ↦ L (unitaryFourierInvSchwartzCLM E (f n) x) - L ((ψ : E → ℂ) x) := by
      have hs := Lp.coeFn_sub (TauCeti.W1p.value (uComp n)) compLp
      simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hs
      filter_upwards [hs, hu_val n, hcomp_ae] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have hsub_r : (((unitaryFourierInvSchwartzCLM E (f n)).toLp (2 : ℝ≥0∞) volume - ψ :
          Lp ℂ 2 volume) : E → ℂ) =ᵐ[volume]
        fun x ↦ unitaryFourierInvSchwartzCLM E (f n) x - (ψ : E → ℂ) x := by
      filter_upwards [Lp.coeFn_sub ((unitaryFourierInvSchwartzCLM E (f n)).toLp (2 : ℝ≥0∞) volume)
        ψ, (unitaryFourierInvSchwartzCLM E (f n)).coeFn_toLp (2 : ℝ≥0∞) volume] with x h1 h2
      rw [h1, Pi.sub_apply, h2]
    have hdiff_mem : MemLp (fun x ↦ unitaryFourierInvSchwartzCLM E (f n) x - (ψ : E → ℂ) x) 2
        volume :=
      ((unitaryFourierInvSchwartzCLM E (f n)).memLp 2 volume).sub (Lp.memLp ψ)
    have hL_mem : MemLp (fun x ↦ L (unitaryFourierInvSchwartzCLM E (f n) x) - L ((ψ : E → ℂ) x))
        2 volume := by
      simpa only [map_sub] using hdiff_mem.continuousLinearMap_comp L
    have hintL := (memLp_two_iff_integrable_sq_norm hL_mem.aestronglyMeasurable).mp hL_mem
    have hintR := (memLp_two_iff_integrable_sq_norm hdiff_mem.aestronglyMeasurable).mp hdiff_mem
    have hL_eq :
        ∫ x : E, ‖((TauCeti.W1p.value (uComp n) - compLp :
            Lp ℝ 2 ((volume : Measure E).restrict ((⊤ : TopologicalSpace.Opens E) : Set E))) :
            E → ℝ) x‖ ^ 2 =
          ∫ x : E, ‖L (unitaryFourierInvSchwartzCLM E (f n) x) - L ((ψ : E → ℂ) x)‖ ^ 2 :=
      integral_congr_ae (hsub_ae.mono fun x hx ↦ by dsimp only; rw [hx])
    have hR_eq :
        ∫ x : E, ‖(((unitaryFourierInvSchwartzCLM E (f n)).toLp (2 : ℝ≥0∞) volume - ψ :
            Lp ℂ 2 volume) : E → ℂ) x‖ ^ 2 =
          ∫ x : E, ‖unitaryFourierInvSchwartzCLM E (f n) x - (ψ : E → ℂ) x‖ ^ 2 :=
      integral_congr_ae (hsub_r.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hL_eq, hR_eq]
    refine integral_mono hintL hintR fun x ↦ ?_
    rw [← map_sub L]
    exact pow_le_pow_left₀ (norm_nonneg _) (hL_norm _) 2
  have hval_eq : TauCeti.W1p.value ψComp = compLp :=
    tendsto_nhds_unique (TauCeti.W1p.tendsto_iff_value_gradient.mp hψComp).1 h_lim
  exact ⟨ψComp, hψComp, hval_eq ▸ hcomp_ae⟩

/-- Fourier–Sobolev bridge from `WeightedL2 E 1` to `TauCeti.W1p (volume : Measure E) ⊤ 2`:
for every `u ∈ WeightedL2 E 1`, the real and imaginary parts of `ψ = F₂⁻¹ u` belong to
`W^{1,2}(E)` and satisfy the Parseval gradient identity
`∫ x, ‖∇ ψRe x‖^2 + ∫ x, ‖∇ ψIm x‖^2 = ∫ ω, ‖ω‖^2 * ‖u ω‖^2`. -/
theorem exists_w1p_re_im_of_weightedL2 (u : WeightedL2 E 1) :
    ∃ ψRe ψIm : TauCeti.W1p (volume : Measure E) ⊤ 2,
      (TauCeti.W1p.value ψRe : E → ℝ) =ᵐ[volume]
        (fun x ↦ (((unitaryFourierL2 E).symm (weightedL2ToL2 zero_le_one u) : E → ℂ) x).re) ∧
      (TauCeti.W1p.value ψIm : E → ℝ) =ᵐ[volume]
        (fun x ↦ (((unitaryFourierL2 E).symm (weightedL2ToL2 zero_le_one u) : E → ℂ) x).im) ∧
      (∫ x : E, ‖TauCeti.W1p.gradient ψRe x‖ ^ 2) +
          (∫ x : E, ‖TauCeti.W1p.gradient ψIm x‖ ^ 2) =
        ∫ ω : E, ‖ω‖ ^ 2 * ‖(u : E → ℂ) ω‖ ^ 2 := by
  have hmem : u ∈ closure (range (schwartzToWeightedL2 E 1)) :=
    (denseRange_schwartzToWeightedL2 (E := E) 1).closure_eq.symm ▸ mem_univ u
  obtain ⟨v, hv_range, hv_tend⟩ := mem_closure_iff_seq_limit.mp hmem
  choose f hf using hv_range
  have hf_tend : Tendsto (fun n ↦ schwartzToWeightedL2 E 1 (f n)) atTop (𝓝 u) :=
    hv_tend.congr fun n ↦ (hf n).symm
  choose uRe uIm huRe_val huIm_val _ hu_grad using
    fun n ↦ exists_w1p_re_im_schwartz (E := E) (f n)
  have hdiff_norm : ∀ m n : ℕ,
      ‖uRe m - uRe n‖ ^ 2 + ‖uIm m - uIm n‖ ^ 2 =
        ‖schwartzToWeightedL2 E 1 (f m) - schwartzToWeightedL2 E 1 (f n)‖ ^ 2 := fun m n ↦ by
    obtain ⟨dRe, dIm, hdRe, hdIm, hd_norm, _⟩ :=
      exists_w1p_re_im_schwartz (E := E) (f m - f n)
    have hRe_sub := TauCeti.W1p.value_sub_ae (uRe m) (uRe n)
    have hIm_sub := TauCeti.W1p.value_sub_ae (uIm m) (uIm n)
    simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hRe_sub hIm_sub
    have hRe_eq : uRe m - uRe n = dRe := by
      refine TauCeti.W1p.ext_value (Lp.ext_iff.mpr ?_)
      simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hRe_sub, huRe_val m, huRe_val n, hdRe] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, map_sub, sub_apply, Complex.sub_re]
    have hIm_eq : uIm m - uIm n = dIm := by
      refine TauCeti.W1p.ext_value (Lp.ext_iff.mpr ?_)
      simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
      filter_upwards [hIm_sub, huIm_val m, huIm_val n, hdIm] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, map_sub, sub_apply, Complex.sub_im]
    rw [hRe_eq, hIm_eq, hd_norm, map_sub]
  have hcauchy_u : CauchySeq (fun n ↦ schwartzToWeightedL2 E 1 (f n)) := hf_tend.cauchySeq
  have hcauchy_of : ∀ w : ℕ → TauCeti.W1p (volume : Measure E) ⊤ 2,
      (∀ m n, ‖w m - w n‖ ^ 2 ≤
        ‖schwartzToWeightedL2 E 1 (f m) - schwartzToWeightedL2 E 1 (f n)‖ ^ 2) →
      CauchySeq w := fun w hw ↦ by
    rw [Metric.cauchySeq_iff] at hcauchy_u ⊢
    intro ε hε; obtain ⟨N, hN⟩ := hcauchy_u ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn; rw [dist_eq_norm] at h1 ⊢
    have hle := hw m n
    nlinarith [norm_nonneg (w m - w n),
      norm_nonneg (schwartzToWeightedL2 E 1 (f m) - schwartzToWeightedL2 E 1 (f n))]
  have hcauchy_re := hcauchy_of uRe fun m n ↦ by
    linarith [hdiff_norm m n, sq_nonneg ‖uIm m - uIm n‖]
  have hcauchy_im := hcauchy_of uIm fun m n ↦ by
    linarith [hdiff_norm m n, sq_nonneg ‖uRe m - uRe n‖]
  let ψ : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) :=
    (unitaryFourierL2 E).symm (weightedL2ToL2 zero_le_one u)
  have hψ_tend : Tendsto (fun n ↦ (unitaryFourierInvSchwartzCLM E (f n)).toLp (2 : ℝ≥0∞) volume)
      atTop (𝓝 ψ) := by
    have h1 : Tendsto (fun n ↦ (unitaryFourierL2 E).symm
        (weightedL2ToL2 zero_le_one (schwartzToWeightedL2 E 1 (f n)))) atTop (𝓝 ψ) :=
      ((unitaryFourierL2 E).symm.continuous.comp (weightedL2ToL2 zero_le_one).continuous).tendsto u
        |>.comp hf_tend
    exact h1.congr fun n ↦ by
      rw [weightedL2ToL2_schwartzToWeightedL2, unitaryFourierL2_symm_toLp_schwartz]
  obtain ⟨ψRe, hψRe, hψRe_ae⟩ := exists_w1p_limit_of_tendsto_comp (L := Complex.reCLM)
    Complex.abs_re_le_norm hψ_tend huRe_val hcauchy_re
  obtain ⟨ψIm, hψIm, hψIm_ae⟩ := exists_w1p_limit_of_tendsto_comp (L := Complex.imCLM)
    Complex.abs_im_le_norm hψ_tend huIm_val hcauchy_im
  have hgrad_lim1 : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (uRe n)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (uIm n)‖ ^ 2) atTop
      (𝓝 (‖TauCeti.W1p.gradient ψRe‖ ^ 2 + ‖TauCeti.W1p.gradient ψIm‖ ^ 2)) :=
    (((TauCeti.W1p.tendsto_iff_value_gradient.mp hψRe).2.norm.pow 2).add
      ((TauCeti.W1p.tendsto_iff_value_gradient.mp hψIm).2.norm.pow 2))
  have hgrad_lim2 : Tendsto (fun n ↦ ‖TauCeti.W1p.gradient (uRe n)‖ ^ 2 +
        ‖TauCeti.W1p.gradient (uIm n)‖ ^ 2) atTop
      (𝓝 (‖u‖ ^ 2 - ‖weightedL2ToL2 zero_le_one u‖ ^ 2)) := by
    have h1 := (hf_tend.norm.pow 2).sub
      ((((weightedL2ToL2 zero_le_one).continuous.tendsto u).comp hf_tend).norm.pow 2)
    exact h1.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [weightedL2ToL2_schwartzToWeightedL2, ← hu_grad n]
  have hgrad_eq : ‖TauCeti.W1p.gradient ψRe‖ ^ 2 + ‖TauCeti.W1p.gradient ψIm‖ ^ 2 =
      ∫ ω : E, ‖ω‖ ^ 2 * ‖(u : E → ℂ) ω‖ ^ 2 := by
    rw [← weightedL2_norm_sq_sub_l2_eq u]
    exact tendsto_nhds_unique hgrad_lim1 hgrad_lim2
  refine ⟨ψRe, ψIm, hψRe_ae, hψIm_ae, ?_⟩
  have hgRe := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ψRe
  have hgIm := TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq ψIm
  simp only [TopologicalSpace.Opens.coe_top, Measure.restrict_univ] at hgRe hgIm
  rw [hgRe, hgIm, hgrad_eq]

end FourierSobolevBridge

/-! ### Hardy Boundedness of the Coulomb Potential Operator -/

section HardyOperator

private lemma measurable_coulombPotential_local {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ) :
    Measurable (CoulombEigenfunction.coulombPotential (N := N) a Z) := by
  have h : CoulombEigenfunction.coulombPotential (N := N) a Z = fun x ↦
      -∑ l : Fin K, ∑ j : Fin N, Z l / ‖x j - a l‖ +
        ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ else 0 :=
    funext (CoulombEigenfunction.coulombPotential_def a Z)
  rw [h]; fun_prop

/-- For every `u ∈ WeightedL2 (ConfSpace N) 1`, multiplication of `F₂⁻¹ u` by the multi-center
Coulomb potential `V` belongs to `L²(ConfSpace N)`. -/
theorem memLp_coulombPotential_mul_fourierInv {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : WeightedL2 (ConfSpace N) 1) :
    MemLp (fun x : ConfSpace N ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) *
        ((unitaryFourierL2 (ConfSpace N)).symm
          (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) x) 2 volume := by
  let ψ := (unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u)
  obtain ⟨ψRe, ψIm, hRe, hIm, _⟩ := exists_w1p_re_im_of_weightedL2 u
  have hRe_int := (CoulombEigenfunction.coulombPotential_sq_mul_le_gradient_sq a Z ψRe).1
  have hIm_int := (CoulombEigenfunction.coulombPotential_sq_mul_le_gradient_sq a Z ψIm).1
  have hsm : AEStronglyMeasurable (fun x : ConfSpace N ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) * (ψ : ConfSpace N → ℂ) x) volume :=
    (Complex.continuous_ofReal.measurable.comp
      (measurable_coulombPotential_local a Z)).aestronglyMeasurable.mul
      (Lp.memLp ψ).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hsm]
  refine (hRe_int.add hIm_int).congr ?_
  filter_upwards [hRe, hIm] with x hxRe hxIm
  dsimp only [Pi.add_apply, ψ]
  rw [hxRe, hxIm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

/-- Quadratic Coulomb–Hardy estimate on `WeightedL2 (ConfSpace N) 1`:
`∫ x, ‖V(x) * (F₂⁻¹ u)(x)‖^2 ≤ coulombHardyConst N Z * ‖u‖^2`. -/
theorem integral_norm_sq_coulombPotential_mul_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : WeightedL2 (ConfSpace N) 1) :
    ∫ x : ConfSpace N,
        ‖(CoulombEigenfunction.coulombPotential a Z x : ℂ) *
          ((unitaryFourierL2 (ConfSpace N)).symm
            (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) x‖ ^ 2 ≤
      CoulombEigenfunction.coulombHardyConst N Z * ‖u‖ ^ 2 := by
  let ψ := (unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u)
  obtain ⟨ψRe, ψIm, hRe, hIm, hgrad⟩ := exists_w1p_re_im_of_weightedL2 u
  have h1 := CoulombEigenfunction.coulombPotential_sq_mul_le_gradient_sq a Z ψRe
  have h2 := CoulombEigenfunction.coulombPotential_sq_mul_le_gradient_sq a Z ψIm
  have hsplit : ∫ x : ConfSpace N,
        ‖(CoulombEigenfunction.coulombPotential a Z x : ℂ) * (ψ : ConfSpace N → ℂ) x‖ ^ 2 =
      (∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x) ^ 2 *
          (TauCeti.W1p.value ψRe x) ^ 2) +
        (∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x) ^ 2 *
          (TauCeti.W1p.value ψIm x) ^ 2) := by
    rw [← integral_add h1.1 h2.1]
    refine integral_congr_ae ?_
    filter_upwards [hRe, hIm] with x hxRe hxIm
    dsimp only [Pi.add_apply, ψ]
    rw [hxRe, hxIm, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hfreq_le : ∫ ω : ConfSpace N, ‖ω‖ ^ 2 * ‖(u : ConfSpace N → ℂ) ω‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [← weightedL2_norm_sq_sub_l2_eq u]
    linarith [sq_nonneg ‖weightedL2ToL2 zero_le_one u‖]
  calc ∫ x : ConfSpace N,
          ‖(CoulombEigenfunction.coulombPotential a Z x : ℂ) * (ψ : ConfSpace N → ℂ) x‖ ^ 2
      = (∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x) ^ 2 *
            (TauCeti.W1p.value ψRe x) ^ 2) +
          (∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x) ^ 2 *
            (TauCeti.W1p.value ψIm x) ^ 2) := hsplit
    _ ≤ CoulombEigenfunction.coulombHardyConst N Z *
            (∫ x : ConfSpace N, ‖TauCeti.W1p.gradient ψRe x‖ ^ 2) +
          CoulombEigenfunction.coulombHardyConst N Z *
            (∫ x : ConfSpace N, ‖TauCeti.W1p.gradient ψIm x‖ ^ 2) := add_le_add h1.2 h2.2
    _ = CoulombEigenfunction.coulombHardyConst N Z *
          ((∫ x : ConfSpace N, ‖TauCeti.W1p.gradient ψRe x‖ ^ 2) +
            (∫ x : ConfSpace N, ‖TauCeti.W1p.gradient ψIm x‖ ^ 2)) := by ring
    _ = CoulombEigenfunction.coulombHardyConst N Z *
          ∫ ω : ConfSpace N, ‖ω‖ ^ 2 * ‖(u : ConfSpace N → ℂ) ω‖ ^ 2 := by rw [hgrad]
    _ ≤ CoulombEigenfunction.coulombHardyConst N Z * ‖u‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hfreq_le (CoulombEigenfunction.coulombHardyConst_nonneg N Z)

/-- Bounded linear operator `V ∘ F₂⁻¹ : WeightedL2 (ConfSpace N) 1 →L[ℂ] Lp ℂ 2 volume`
multiplying the inverse Fourier transform of `u` by the multi-center Coulomb potential. -/
def coulombPotOp {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ) :
    WeightedL2 (ConfSpace N) 1 →L[ℂ] Lp ℂ 2 (volume : Measure (ConfSpace N)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_coulombPotential_mul_fourierInv a Z u).toLp _
      map_add' := fun u₁ u₂ ↦ by
        refine Lp.ext_iff.mpr ?_
        have hlin : ((unitaryFourierL2 (ConfSpace N)).symm
              (weightedL2ToL2 zero_le_one (u₁ + u₂)) : ConfSpace N → ℂ) =ᵐ[volume]
            fun x ↦ ((unitaryFourierL2 (ConfSpace N)).symm
                (weightedL2ToL2 zero_le_one u₁) : ConfSpace N → ℂ) x +
              ((unitaryFourierL2 (ConfSpace N)).symm
                (weightedL2ToL2 zero_le_one u₂) : ConfSpace N → ℂ) x := by
          rw [map_add, map_add]
          exact Lp.coeFn_add _ _
        filter_upwards [(memLp_coulombPotential_mul_fourierInv a Z (u₁ + u₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_coulombPotential_mul_fourierInv a Z u₁).toLp _)
            ((memLp_coulombPotential_mul_fourierInv a Z u₂).toLp _),
          (memLp_coulombPotential_mul_fourierInv a Z u₁).coeFn_toLp,
          (memLp_coulombPotential_mul_fourierInv a Z u₂).coeFn_toLp, hlin]
          with x h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, mul_add]
      map_smul' := fun c u ↦ by
        refine Lp.ext_iff.mpr ?_
        have hlin : ((unitaryFourierL2 (ConfSpace N)).symm
              (weightedL2ToL2 zero_le_one (c • u)) : ConfSpace N → ℂ) =ᵐ[volume]
            fun x ↦ c * ((unitaryFourierL2 (ConfSpace N)).symm
              (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) x := by
          rw [map_smul, map_smul]
          exact (Lp.coeFn_smul c _).mono fun x hx ↦ by rw [hx]; rfl
        filter_upwards [(memLp_coulombPotential_mul_fourierInv a Z (c • u)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_coulombPotential_mul_fourierInv a Z u).toLp _),
          (memLp_coulombPotential_mul_fourierInv a Z u).coeFn_toLp, hlin]
          with x h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, smul_eq_mul]; ring }
    (Real.sqrt (CoulombEigenfunction.coulombHardyConst N Z))
    (fun u ↦ by
      change ‖(memLp_coulombPotential_mul_fourierInv a Z u).toLp _‖ ≤
        Real.sqrt (CoulombEigenfunction.coulombHardyConst N Z) * ‖u‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
        mul_pow, Real.sq_sqrt (CoulombEigenfunction.coulombHardyConst_nonneg N Z),
        lp2_norm_sq_eq_integral_local]
      have hcongr : ∫ x : ConfSpace N,
            ‖((memLp_coulombPotential_mul_fourierInv a Z u).toLp _ : ConfSpace N → ℂ) x‖ ^ 2 =
          ∫ x : ConfSpace N, ‖(CoulombEigenfunction.coulombPotential a Z x : ℂ) *
            ((unitaryFourierL2 (ConfSpace N)).symm
              (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) x‖ ^ 2 :=
        integral_congr_ae ((memLp_coulombPotential_mul_fourierInv a Z u).coeFn_toLp.mono
          fun x hx ↦ by dsimp only; rw [hx])
      rw [hcongr]
      exact integral_norm_sq_coulombPotential_mul_le a Z u)

/-- Almost-everywhere characterization of `coulombPotOp a Z u`. -/
theorem coulombPotOp_coeFn_ae {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : WeightedL2 (ConfSpace N) 1) :
    (coulombPotOp a Z u : ConfSpace N → ℂ) =ᵐ[volume] fun x ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) *
        ((unitaryFourierL2 (ConfSpace N)).symm
          (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) x :=
  (memLp_coulombPotential_mul_fourierInv a Z u).coeFn_toLp

/-- Norm bound for `coulombPotOp a Z`:
`‖coulombPotOp a Z u‖ ≤ √(coulombHardyConst N Z) * ‖u‖`. -/
theorem norm_coulombPotOp_apply_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : WeightedL2 (ConfSpace N) 1) :
    ‖coulombPotOp a Z u‖ ≤ Real.sqrt (CoulombEigenfunction.coulombHardyConst N Z) * ‖u‖ :=
  ((coulombPotOp a Z).le_opNorm u).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _) (norm_nonneg u))

/-- Momentum-space Coulomb operator `F₂ V F₂⁻¹ : WeightedL2 (ConfSpace N) 1 →L[ℂ] Lp ℂ 2 volume`. -/
def fourierCoulombOp {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ) :
    WeightedL2 (ConfSpace N) 1 →L[ℂ] Lp ℂ 2 (volume : Measure (ConfSpace N)) :=
  (unitaryFourierL2 (ConfSpace N)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (coulombPotOp a Z)

/-- Pointwise evaluation of `fourierCoulombOp`. -/
theorem fourierCoulombOp_apply {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : WeightedL2 (ConfSpace N) 1) :
    fourierCoulombOp a Z u = unitaryFourierL2 (ConfSpace N) (coulombPotOp a Z u) := by
  rw [fourierCoulombOp]; rfl

/-- Norm bound for `fourierCoulombOp a Z`:
`‖fourierCoulombOp a Z u‖ ≤ √(coulombHardyConst N Z) * ‖u‖`. -/
theorem norm_fourierCoulombOp_apply_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : WeightedL2 (ConfSpace N) 1) :
    ‖fourierCoulombOp a Z u‖ ≤ Real.sqrt (CoulombEigenfunction.coulombHardyConst N Z) * ‖u‖ := by
  rw [fourierCoulombOp_apply, LinearIsometryEquiv.norm_map]
  exact norm_coulombPotOp_apply_le a Z u

end HardyOperator

/-! ### Green Multiplier `G(λ)`, Iteration Operator `T(λ)`, and Lemma 4.1 -/

section GreenAndLemma41

/-- The momentum-space resolvent multiplier `G(λ)(ω) = 2 / (‖ω‖^2 - 2λ)`. -/
def greenWeight {N : ℕ} (lam : ℝ) (ω : ConfSpace N) : ℝ :=
  2 / (‖ω‖ ^ 2 - 2 * lam)

/-- Unfolding lemma for `greenWeight`. -/
theorem greenWeight_def {N : ℕ} (lam : ℝ) (ω : ConfSpace N) :
    greenWeight lam ω = 2 / (‖ω‖ ^ 2 - 2 * lam) := by
  rw [greenWeight]

/-- For `λ < 0`, `greenWeight lam ω > 0` for every `ω : ConfSpace N`. -/
theorem greenWeight_pos {N : ℕ} {lam : ℝ} (hlam : lam < 0) (ω : ConfSpace N) :
    0 < greenWeight lam ω := by
  rw [greenWeight_def]
  exact div_pos zero_lt_two (by linarith [sq_nonneg ‖ω‖])

/-- For `λ < 0`, `greenWeight lam ω` is nonnegative. -/
theorem greenWeight_nonneg {N : ℕ} {lam : ℝ} (hlam : lam < 0) (ω : ConfSpace N) :
    0 ≤ greenWeight lam ω :=
  (greenWeight_pos hlam ω).le

/-- Continuity of `greenWeight lam` for `λ < 0`. -/
theorem continuous_greenWeight {N : ℕ} {lam : ℝ} (hlam : lam < 0) :
    Continuous (greenWeight (N := N) lam) := by
  rw [show (greenWeight (N := N) lam) = fun ω ↦ 2 / (‖ω‖ ^ 2 - 2 * lam) from
    funext (greenWeight_def lam)]
  exact continuous_const.div ((continuous_norm.pow 2).sub continuous_const)
    fun ω ↦ by linarith [sq_nonneg ‖ω‖]

/-- Uniform frequency estimate `2 (1 + ‖ω‖^2) / (‖ω‖^2 - 2λ) ≤ max 2 (-λ⁻¹)` for `λ < 0`. -/
theorem greenWeight_mul_one_add_norm_sq_le {N : ℕ} {lam : ℝ} (hlam : lam < 0) (ω : ConfSpace N) :
    greenWeight lam ω * (1 + ‖ω‖ ^ 2) ≤ max 2 (-lam⁻¹) := by
  rw [greenWeight_def, div_mul_eq_mul_div, div_le_iff₀ (by linarith [sq_nonneg ‖ω‖])]
  set M := max 2 (-lam⁻¹)
  have hM1 : 2 ≤ M := le_max_left _ _
  have hM2 : -lam⁻¹ ≤ M := le_max_right _ _
  have hlam_ne : lam ≠ 0 := hlam.ne
  have hconst : 2 ≤ M * (-2 * lam) := by
    have hmul := mul_le_mul_of_nonneg_right hM2 (show 0 ≤ -2 * lam by linarith)
    have hcalc : (-lam⁻¹) * (-2 * lam) = 2 := by field_simp [hlam_ne]
    linarith
  nlinarith [sq_nonneg ‖ω‖]

private lemma memLp_greenWeight_mul {N : ℕ} {lam : ℝ} (hlam : lam < 0)
    (f : Lp ℂ 2 (volume : Measure (ConfSpace N))) :
    MemLp (fun ω : ConfSpace N ↦ (greenWeight lam ω : ℂ) * (f : ConfSpace N → ℂ) ω)
      2 (sobolevMeasure (ConfSpace N) 2) := by
  rw [memLp_two_sobolevMeasure_iff]
  refine ⟨(Complex.continuous_ofReal.comp (continuous_greenWeight hlam)).aestronglyMeasurable.mul
    (Lp.memLp f).aestronglyMeasurable, ?_⟩
  have hf_int : Integrable (fun ω : ConfSpace N ↦ ‖(f : ConfSpace N → ℂ) ω‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  refine (hf_int.const_mul (max (2 : ℝ) (-lam⁻¹) ^ 2)).mono'
    ((continuous_sobolevWeight 2).aestronglyMeasurable.mul
      (((Complex.continuous_ofReal.comp (continuous_greenWeight hlam)).aestronglyMeasurable.mul
        (Lp.memLp f).aestronglyMeasurable).norm.pow 2))
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sobolevWeight_nonneg 2 ω) (sq_nonneg _)),
    sobolevWeight_def, Real.rpow_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (greenWeight_nonneg hlam ω), mul_pow, ← mul_assoc, ← mul_pow]
  have hbound : (1 + ‖ω‖ ^ 2) * greenWeight lam ω ≤ max 2 (-lam⁻¹) := by
    rw [mul_comm]; exact greenWeight_mul_one_add_norm_sq_le hlam ω
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (mul_nonneg (by positivity) (greenWeight_nonneg hlam ω)) hbound 2)
    (sq_nonneg _)

/-- Bounded linear Green multiplier operator
`G(λ) : Lp ℂ 2 volume →L[ℂ] WeightedL2 (ConfSpace N) 2` for `λ < 0`. -/
def greenOp (N : ℕ) {lam : ℝ} (hlam : lam < 0) :
    Lp ℂ 2 (volume : Measure (ConfSpace N)) →L[ℂ] WeightedL2 (ConfSpace N) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_greenWeight_mul hlam f).toLp _
      map_add' := fun f₁ f₂ ↦ by
        refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
        filter_upwards [ae_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam (f₁ + f₂)).coeFn_toLp,
          ae_sobolevMeasure_iff.mp (Lp.coeFn_add ((memLp_greenWeight_mul hlam f₁).toLp _)
            ((memLp_greenWeight_mul hlam f₂).toLp _)),
          ae_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam f₁).coeFn_toLp,
          ae_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂] with ω h1 h2 h3 h4 h5
        rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        refine Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr ?_)
        filter_upwards [ae_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam (c • f)).coeFn_toLp,
          ae_sobolevMeasure_iff.mp (Lp.coeFn_smul c ((memLp_greenWeight_mul hlam f).toLp _)),
          ae_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam f).coeFn_toLp,
          Lp.coeFn_smul c f] with ω h1 h2 h3 h4
        rw [RingHom.id_apply, h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, smul_eq_mul,
          smul_eq_mul]; ring }
    (max 2 (-lam⁻¹))
    (fun f ↦ by
      have hM_nn : 0 ≤ max (2 : ℝ) (-lam⁻¹) := le_trans zero_le_two (le_max_left _ _)
      change ‖(memLp_greenWeight_mul hlam f).toLp _‖ ≤ max 2 (-lam⁻¹) * ‖f‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nn (norm_nonneg _)),
        weightedL2_norm_sq_eq_integral, mul_pow, lp2_norm_sq_eq_integral_local,
        ← integral_const_mul]
      have hcongr : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (2 : ℝ) *
            ‖((memLp_greenWeight_mul hlam f).toLp _ : ConfSpace N → ℂ) ω‖ ^ 2 =
          ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (2 : ℝ) *
            ‖(greenWeight lam ω : ℂ) * (f : ConfSpace N → ℂ) ω‖ ^ 2 :=
        integral_congr_ae ((ae_sobolevMeasure_iff.mp
          (memLp_greenWeight_mul hlam f).coeFn_toLp).mono fun ω hω ↦ by dsimp only; rw [hω])
      rw [hcongr]
      have hL : Integrable (fun ω : ConfSpace N ↦
          (1 + ‖ω‖ ^ 2) ^ (2 : ℝ) * ‖(greenWeight lam ω : ℂ) * (f : ConfSpace N → ℂ) ω‖ ^ 2)
          volume :=
        (memLp_two_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam f)).2.congr
          (Eventually.of_forall fun ω ↦ by dsimp only; rw [sobolevWeight_def])
      have hR : Integrable (fun ω : ConfSpace N ↦
          max (2 : ℝ) (-lam⁻¹) ^ 2 * ‖(f : ConfSpace N → ℂ) ω‖ ^ 2) volume :=
        ((memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp
          (Lp.memLp f)).const_mul _
      refine integral_mono hL hR fun ω ↦ ?_
      rw [Real.rpow_two, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (greenWeight_nonneg hlam ω), mul_pow, ← mul_assoc, ← mul_pow]
      have hbound : (1 + ‖ω‖ ^ 2) * greenWeight lam ω ≤ max 2 (-lam⁻¹) := by
        rw [mul_comm]; exact greenWeight_mul_one_add_norm_sq_le hlam ω
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (mul_nonneg (by positivity) (greenWeight_nonneg hlam ω)) hbound 2)
        (sq_nonneg _))

/-- Almost-everywhere characterization of `greenOp N hlam f`. -/
theorem greenOp_coeFn_ae {N : ℕ} {lam : ℝ} (hlam : lam < 0)
    (f : Lp ℂ 2 (volume : Measure (ConfSpace N))) :
    (greenOp N hlam f : ConfSpace N → ℂ) =ᵐ[volume]
      fun ω ↦ (greenWeight lam ω : ℂ) * (f : ConfSpace N → ℂ) ω :=
  ae_sobolevMeasure_iff.mp (memLp_greenWeight_mul hlam f).coeFn_toLp

/-- Norm bound for `greenOp N hlam`: `‖greenOp N hlam f‖ ≤ max 2 (-lam⁻¹) * ‖f‖`. -/
theorem norm_greenOp_apply_le {N : ℕ} {lam : ℝ} (hlam : lam < 0)
    (f : Lp ℂ 2 (volume : Measure (ConfSpace N))) :
    ‖greenOp N hlam f‖ ≤ max 2 (-lam⁻¹) * ‖f‖ :=
  ((greenOp N hlam).le_opNorm f).trans (mul_le_mul_of_nonneg_right
    (LinearMap.mkContinuous_norm_le _ (le_trans zero_le_two (le_max_left _ _)) _) (norm_nonneg f))

/-- The momentum-space iteration operator `T(λ) = -G(λ) F₂ V F₂⁻¹` mapping
`WeightedL2 (ConfSpace N) 1` continuously into `WeightedL2 (ConfSpace N) 2`. -/
def schrodingerIterOp {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ) {lam : ℝ} (hlam : lam < 0) :
    WeightedL2 (ConfSpace N) 1 →L[ℂ] WeightedL2 (ConfSpace N) 2 :=
  -(greenOp N hlam).comp (fourierCoulombOp a Z)

/-- Pointwise evaluation of `schrodingerIterOp`. -/
theorem schrodingerIterOp_apply {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    schrodingerIterOp a Z hlam u = -greenOp N hlam (fourierCoulombOp a Z u) := by
  rw [schrodingerIterOp]; rfl

/-- Almost-everywhere characterization of `schrodingerIterOp a Z hlam u`. -/
theorem schrodingerIterOp_coeFn_ae {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    (schrodingerIterOp a Z hlam u : ConfSpace N → ℂ) =ᵐ[volume]
      fun ω ↦ -((greenWeight lam ω : ℂ) * (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω) := by
  rw [schrodingerIterOp_apply]
  filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_neg (greenOp N hlam (fourierCoulombOp a Z u))),
    greenOp_coeFn_ae hlam (fourierCoulombOp a Z u)] with ω h1 h2
  rw [h1, Pi.neg_apply, h2]

/-- The momentum-space iteration operator `T(λ)` viewed as an endomorphism of
`WeightedL2 (ConfSpace N) 1`. -/
def schrodingerIterH1 {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ) {lam : ℝ} (hlam : lam < 0) :
    WeightedL2 (ConfSpace N) 1 →L[ℂ] WeightedL2 (ConfSpace N) 1 :=
  (weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2)).comp (schrodingerIterOp a Z hlam)

/-- `schrodingerIterH1 a Z hlam u` agrees a.e. with `schrodingerIterOp a Z hlam u`. -/
theorem schrodingerIterH1_coeFn_ae {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    (schrodingerIterH1 a Z hlam u : ConfSpace N → ℂ) =ᵐ[volume]
      (schrodingerIterOp a Z hlam u : ConfSpace N → ℂ) :=
  weightedL2Mono_coeFn_ae (by norm_num : (1 : ℝ) ≤ 2) (schrodingerIterOp a Z hlam u)

/-- Explicit operator norm constant `max 2 (-λ⁻¹) * √(coulombHardyConst N Z)` bounding
`T(λ) : WeightedL2 (ConfSpace N) 1 →L[ℂ] WeightedL2 (ConfSpace N) 2`. -/
def schrodingerH2Const (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (lam : ℝ) : ℝ :=
  max 2 (-lam⁻¹) * Real.sqrt (CoulombEigenfunction.coulombHardyConst N Z)

/-- Unfolding lemma for `schrodingerH2Const`. -/
theorem schrodingerH2Const_def (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (lam : ℝ) :
    schrodingerH2Const N Z lam =
      max 2 (-lam⁻¹) * Real.sqrt (CoulombEigenfunction.coulombHardyConst N Z) := by
  rw [schrodingerH2Const]

/-- Nonnegativity of `schrodingerH2Const N Z lam`. -/
theorem schrodingerH2Const_nonneg (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (lam : ℝ) :
    0 ≤ schrodingerH2Const N Z lam := by
  rw [schrodingerH2Const_def]
  exact mul_nonneg (le_trans zero_le_two (le_max_left _ _)) (Real.sqrt_nonneg _)

/-- Boundedness of `T(λ)` from `WeightedL2 (ConfSpace N) 1` to `WeightedL2 (ConfSpace N) 2`:
for `λ < 0`, `‖T(λ) u‖_{2,2} ≤ schrodingerH2Const N Z lam * ‖u‖_{2,1}`. -/
theorem norm_schrodingerIterOp_apply_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    ‖schrodingerIterOp a Z hlam u‖ ≤ schrodingerH2Const N Z lam * ‖u‖ := by
  rw [schrodingerIterOp_apply, norm_neg, schrodingerH2Const_def, mul_assoc]
  exact (norm_greenOp_apply_le hlam (fourierCoulombOp a Z u)).trans
    (mul_le_mul_of_nonneg_left (norm_fourierCoulombOp_apply_le a Z u)
      (le_trans zero_le_two (le_max_left _ _)))

end GreenAndLemma41

/-! ### Weak Electronic Schrödinger Equation ↔ Momentum Representation (Eq. `(4.2)`) -/

section WeakMomentumEquivalence

/-- Weak electronic Schrödinger eigenfunction predicate: `ψ ∈ L²(ConfSpace N)` satisfying
`(1/2) ∫ ψ (-Δ φ) + ∫ V ψ φ = λ ∫ ψ φ` for all `φ ∈ C_c^∞(ConfSpace N, ℂ)`. -/
def IsWeakElectronicEigenfunction {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (lam : ℝ) (ψ : ConfSpace N → ℂ) : Prop :=
  MemLp ψ 2 volume ∧
    ∀ φ : ConfSpace N → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ((1 / 2 : ℂ) * ∫ x : ConfSpace N, ψ x * (-Laplacian.laplacian φ x)) +
          ∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ x * φ x =
        (lam : ℂ) * ∫ x : ConfSpace N, ψ x * φ x

/-- Unfolding lemma for `IsWeakElectronicEigenfunction`. -/
theorem isWeakElectronicEigenfunction_def {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (lam : ℝ) (ψ : ConfSpace N → ℂ) :
    IsWeakElectronicEigenfunction a Z lam ψ ↔
      MemLp ψ 2 volume ∧
        ∀ φ : ConfSpace N → ℂ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
          ((1 / 2 : ℂ) * ∫ x : ConfSpace N, ψ x * (-Laplacian.laplacian φ x)) +
              ∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ x * φ x =
            (lam : ℂ) * ∫ x : ConfSpace N, ψ x * φ x := by
  rw [IsWeakElectronicEigenfunction]

/-- `IsWeakElectronicEigenfunction` is invariant under almost-everywhere equality. -/
theorem IsWeakElectronicEigenfunction.congr_ae {N K : ℕ} {a : Fin K → Vec3} {Z : Fin K → ℝ}
    {lam : ℝ} {ψ₁ ψ₂ : ConfSpace N → ℂ} (h : IsWeakElectronicEigenfunction a Z lam ψ₁)
    (hae : ψ₁ =ᵐ[volume] ψ₂) : IsWeakElectronicEigenfunction a Z lam ψ₂ := by
  refine ⟨h.1.ae_eq hae, fun φ hφ_cd hφ_cs ↦ ?_⟩
  have h1 : ∫ x : ConfSpace N, ψ₂ x * (-Laplacian.laplacian φ x) =
      ∫ x : ConfSpace N, ψ₁ x * (-Laplacian.laplacian φ x) :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  have h2 : ∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ₂ x * φ x =
      ∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ₁ x * φ x :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  have h3 : ∫ x : ConfSpace N, ψ₂ x * φ x = ∫ x : ConfSpace N, ψ₁ x * φ x :=
    integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [h1, h2, h3]
  exact h.2 φ hφ_cd hφ_cs

/-- Momentum-space electronic Schrödinger equation `u + G(λ) F₂ V F₂⁻¹ u = 0`. -/
def IsMomentumEigenfunction {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) : Prop :=
  u + weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2)
    (greenOp N hlam (fourierCoulombOp a Z u)) = 0

/-- Unfolding lemma for `IsMomentumEigenfunction`. -/
theorem isMomentumEigenfunction_def {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    IsMomentumEigenfunction a Z hlam u ↔
      u + weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2)
        (greenOp N hlam (fourierCoulombOp a Z u)) = 0 := by
  rw [IsMomentumEigenfunction]

/-- `IsMomentumEigenfunction` is equivalent to the fixed-point equation `u = T(λ) u`. -/
theorem isMomentumEigenfunction_iff_eq_iter {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    IsMomentumEigenfunction a Z hlam u ↔ u = schrodingerIterH1 a Z hlam u := by
  rw [isMomentumEigenfunction_def]
  have hT : schrodingerIterH1 a Z hlam u =
      -(weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2)
        (greenOp N hlam (fourierCoulombOp a Z u))) := by
    change weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) (schrodingerIterOp a Z hlam u) = _
    rw [schrodingerIterOp_apply, map_neg]
  rw [hT, add_eq_zero_iff_eq_neg]

private lemma pairL2CLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (g h : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) :
    InnerProductSpace.toDual ℂ (Lp ℂ (2 : ℝ≥0∞) (volume : Measure E))
        ((Lp.memLp g).star.toLp (star (g : E → ℂ))) h =
      ∫ x : E, (g : E → ℂ) x * (h : E → ℂ) x := by
  rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(Lp.memLp g).star.coeFn_toLp] with x hx
  rw [hx, Pi.star_apply, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]

private lemma integral_unitaryFourierL2_mul_schwartz_local {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (v : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) (φ : 𝓢(E, ℂ)) :
    ∫ ω : E, (unitaryFourierL2 E v : E → ℂ) ω * φ ω =
      ∫ x : E, (v : E → ℂ) x * unitaryFourier φ x := by
  let g1 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) :=
    (φ.memLp (2 : ℝ≥0∞) volume).star.toLp (star (φ : E → ℂ))
  let L1 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) →L[ℂ] ℂ :=
    (InnerProductSpace.toDual ℂ (Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) g1).comp
      (unitaryFourierL2 E).toContinuousLinearEquiv.toContinuousLinearMap
  have hL1 : ∀ w, L1 w = ∫ ω : E, (unitaryFourierL2 E w : E → ℂ) ω * φ ω := fun w ↦ by
    change InnerProductSpace.toDual ℂ _ g1 (unitaryFourierL2 E w) = _
    rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(φ.memLp (2 : ℝ≥0∞) volume).star.coeFn_toLp] with ω hω
    dsimp only [g1]
    rw [hω, Pi.star_apply, RCLike.inner_apply, starRingEnd_apply, star_star, mul_comm]
  let g2 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) :=
    ((unitaryFourierSchwartzCLM E φ).memLp (2 : ℝ≥0∞) volume).star.toLp
      (star (unitaryFourierSchwartzCLM E φ : E → ℂ))
  let L2 : Lp ℂ (2 : ℝ≥0∞) (volume : Measure E) →L[ℂ] ℂ :=
    InnerProductSpace.toDual ℂ (Lp ℂ (2 : ℝ≥0∞) (volume : Measure E)) g2
  have hL2 : ∀ w, L2 w = ∫ x : E, (w : E → ℂ) x * unitaryFourier φ x := fun w ↦ by
    rw [InnerProductSpace.toDual_apply_apply, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [((unitaryFourierSchwartzCLM E φ).memLp (2 : ℝ≥0∞) volume).star.coeFn_toLp]
      with x hx
    dsimp only [g2]
    rw [hx, Pi.star_apply, RCLike.inner_apply, starRingEnd_apply, star_star,
      unitaryFourierSchwartzCLM_apply, mul_comm]
  have hd : DenseRange (SchwartzMap.toLpCLM ℂ (E := E) ℂ (2 : ℝ≥0∞) (volume : Measure E)) :=
    SchwartzMap.denseRange_toLpCLM (E := E) (F := ℂ) (p := 2) ENNReal.ofNat_ne_top
  have heq : L1 = L2 := ContinuousLinearMap.ext fun w ↦ congrFun
    (hd.equalizer L1.continuous L2.continuous (funext fun f ↦ by
      dsimp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      rw [hL1, hL2, unitaryFourierL2_toLp_schwartz]
      have hA : ∫ ω : E, ((unitaryFourierSchwartzCLM E f).toLp (2 : ℝ≥0∞) volume : E → ℂ) ω *
            φ ω = ∫ ω : E, unitaryFourier f ω * φ ω :=
        integral_congr_ae (((unitaryFourierSchwartzCLM E f).coeFn_toLp (2 : ℝ≥0∞) volume).mono
          fun ω hω ↦ by dsimp only; rw [hω, unitaryFourierSchwartzCLM_apply])
      have hB : ∫ x : E, (f.toLp (2 : ℝ≥0∞) volume : E → ℂ) x * unitaryFourier φ x =
          ∫ x : E, f x * unitaryFourier φ x :=
        integral_congr_ae ((f.coeFn_toLp (2 : ℝ≥0∞) volume).mono fun x hx ↦ by dsimp only; rw [hx])
      rw [hA, hB]
      exact integral_unitaryFourier_mul_eq (f.integrable (μ := volume))
        (φ.integrable (μ := volume)))) w
  rw [← hL1, ← hL2, heq]

private lemma unitaryFourierInv_neg_laplacian_apply {N : ℕ} (η : 𝓢(ConfSpace N, ℂ))
    (ω : ConfSpace N) :
    unitaryFourierInv (-(Δ η) : 𝓢(ConfSpace N, ℂ)) ω =
      ((‖ω‖ ^ 2 : ℝ) : ℂ) * unitaryFourierInv η ω := by
  rw [unitaryFourierInv_eq_unitaryFourier_neg, unitaryFourierInv_eq_unitaryFourier_neg,
    unitaryFourier_def, unitaryFourier_def, ← SchwartzMap.fourier_coe (-(Δ η)),
    ← SchwartzMap.fourier_coe η, FourierTransform.fourier_neg, neg_apply,
    SchwartzMap.fourier_laplacian_apply, Complex.real_smul, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr two_pi_pos.le)]
  have hpi : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
  push_cast
  field_simp [hpi]

private lemma weak_residual_eq_momentum_integral {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (lam : ℝ) (u : WeightedL2 (ConfSpace N) 1) (η : 𝓢(ConfSpace N, ℂ)) :
    let ψ := ((unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u) :
      ConfSpace N → ℂ)
    ((1 / 2 : ℂ) * ∫ x : ConfSpace N, ψ x * (-Laplacian.laplacian (η : ConfSpace N → ℂ) x)) +
        (∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ x * η x) -
        (lam : ℂ) * ∫ x : ConfSpace N, ψ x * η x =
      ∫ ω : ConfSpace N,
        ((((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω +
            (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω) *
          unitaryFourierInv η ω := by
  intro ψ
  let ψLp := (unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u)
  have hpair_ψ : ∀ ζ : 𝓢(ConfSpace N, ℂ),
      ∫ x : ConfSpace N, ψ x * ζ x =
        ∫ ω : ConfSpace N, (u : ConfSpace N → ℂ) ω * unitaryFourierInv ζ ω := fun ζ ↦ by
    have h1 := integral_unitaryFourierL2_mul_schwartz_local ψLp
      (unitaryFourierInvSchwartzCLM (ConfSpace N) ζ)
    have hinv : unitaryFourierL2 (ConfSpace N) ψLp = weightedL2ToL2 zero_le_one u :=
      (unitaryFourierL2 (ConfSpace N)).apply_symm_apply _
    rw [hinv] at h1
    have hR : ∫ x : ConfSpace N, (ψLp : ConfSpace N → ℂ) x *
          unitaryFourier (unitaryFourierInvSchwartzCLM (ConfSpace N) ζ) x =
        ∫ x : ConfSpace N, ψ x * ζ x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only [ψ]
        rw [← unitaryFourierSchwartzCLM_apply,
          unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM])
    have hL : ∫ ω : ConfSpace N, (weightedL2ToL2 zero_le_one u : ConfSpace N → ℂ) ω *
          unitaryFourierInvSchwartzCLM (ConfSpace N) ζ ω =
        ∫ ω : ConfSpace N, (u : ConfSpace N → ℂ) ω * unitaryFourierInv ζ ω :=
      integral_congr_ae ((weightedL2ToL2_coeFn_ae zero_le_one u).mono fun ω hω ↦ by
        dsimp only; rw [hω, unitaryFourierInvSchwartzCLM_apply])
    rw [← hR, ← h1, hL]
  have h1 : ∫ x : ConfSpace N, ψ x * (-Laplacian.laplacian (η : ConfSpace N → ℂ) x) =
      ∫ ω : ConfSpace N, ((‖ω‖ ^ 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω *
        unitaryFourierInv η ω := by
    have hlap := hpair_ψ (-(Δ η))
    have hL : ∫ x : ConfSpace N, ψ x * (-(Δ η) : 𝓢(ConfSpace N, ℂ)) x =
        ∫ x : ConfSpace N, ψ x * (-Laplacian.laplacian (η : ConfSpace N → ℂ) x) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        dsimp only; rw [neg_apply, SchwartzMap.laplacian_apply])
    rw [← hL, hlap]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [unitaryFourierInv_neg_laplacian_apply]; ring
  have h2 : ∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ x * η x =
      ∫ ω : ConfSpace N, (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω *
        unitaryFourierInv η ω := by
    have hp := integral_unitaryFourierL2_mul_schwartz_local (coulombPotOp a Z u)
      (unitaryFourierInvSchwartzCLM (ConfSpace N) η)
    rw [← fourierCoulombOp_apply] at hp
    have hL : ∫ ω : ConfSpace N, (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω *
          unitaryFourierInvSchwartzCLM (ConfSpace N) η ω =
        ∫ ω : ConfSpace N, (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω *
          unitaryFourierInv η ω :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [unitaryFourierInvSchwartzCLM_apply])
    have hR : ∫ x : ConfSpace N, (coulombPotOp a Z u : ConfSpace N → ℂ) x *
          unitaryFourier (unitaryFourierInvSchwartzCLM (ConfSpace N) η) x =
        ∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) * ψ x * η x :=
      integral_congr_ae ((coulombPotOp_coeFn_ae a Z u).mono fun x hx ↦ by
        dsimp only [ψ]
        rw [hx, ← unitaryFourierSchwartzCLM_apply,
          unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM])
    rw [← hR, ← hp, hL]
  have h3 : ∫ x : ConfSpace N, ψ x * η x =
      ∫ ω : ConfSpace N, (u : ConfSpace N → ℂ) ω * unitaryFourierInv η ω := hpair_ψ η
  have huL2 : MemLp (u : ConfSpace N → ℂ) 2 volume :=
    (Lp.memLp (weightedL2ToL2 zero_le_one u)).ae_eq (weightedL2ToL2_coeFn_ae zero_le_one u)
  have hint1 : Integrable (fun ω : ConfSpace N ↦
      (1 / 2 : ℂ) * (((‖ω‖ ^ 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω *
        unitaryFourierInv η ω)) volume := by
    have hbase := huL2.integrable_mul
      ((unitaryFourierInvSchwartzCLM (ConfSpace N) (-(Δ η))).memLp 2 volume)
    refine (hbase.const_mul (1 / 2 : ℂ)).congr (Eventually.of_forall fun ω ↦ ?_)
    dsimp only [Pi.mul_apply]
    rw [unitaryFourierInvSchwartzCLM_apply, unitaryFourierInv_neg_laplacian_apply]; ring
  have hint2 : Integrable (fun ω : ConfSpace N ↦
      (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω * unitaryFourierInv η ω) volume :=
    ((Lp.memLp (fourierCoulombOp a Z u)).integrable_mul
      ((unitaryFourierInvSchwartzCLM (ConfSpace N) η).memLp 2 volume)).congr
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.mul_apply]; rw [unitaryFourierInvSchwartzCLM_apply])
  have hint3 : Integrable (fun ω : ConfSpace N ↦
      (lam : ℂ) * ((u : ConfSpace N → ℂ) ω * unitaryFourierInv η ω)) volume :=
    ((huL2.integrable_mul ((unitaryFourierInvSchwartzCLM (ConfSpace N) η).memLp 2 volume)).const_mul
      (lam : ℂ)).congr (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.mul_apply]; rw [unitaryFourierInvSchwartzCLM_apply])
  have hint12 : Integrable (fun ω : ConfSpace N ↦
      (1 / 2 : ℂ) * (((‖ω‖ ^ 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω * unitaryFourierInv η ω) +
        (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω * unitaryFourierInv η ω) volume :=
    hint1.add hint2
  rw [h1, h2, h3, ← integral_const_mul, ← integral_const_mul, ← integral_add hint1 hint2,
    ← integral_sub hint12 hint3]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring

private lemma hasTemperateGrowth_greenWeight_complex {N : ℕ} {lam : ℝ} (hlam : lam < 0) :
    Function.HasTemperateGrowth (fun ω : ConfSpace N ↦ (greenWeight lam ω : ℂ)) := by
  have hr : Function.HasTemperateGrowth (greenWeight (N := N) lam) := by
    have hbase := TauCeti.hasTemperateGrowth_inv_mul_norm_sq_add (E := ConfSpace N)
      (a := 1) (c := -2 * lam) zero_le_one (by linarith)
    have hEq : (greenWeight (N := N) lam) = fun ω ↦ (2 : ℝ) * (1 * ‖ω‖ ^ 2 + -2 * lam)⁻¹ :=
      funext fun ω ↦ by rw [greenWeight_def, div_eq_mul_inv, one_mul, sub_eq_add_neg]; ring
    rw [hEq]
    exact (Function.HasTemperateGrowth.const (2 : ℝ)).mul hbase
  exact Complex.ofRealCLM.hasTemperateGrowth.comp hr

/-- Equivalence between the weak electronic Schrödinger equation for `F₂⁻¹ u` and the momentum
representation `u + G(λ) F₂ V F₂⁻¹ u = 0` for `u ∈ WeightedL2 (ConfSpace N) 1` and `λ < 0`. -/
theorem isWeakElectronicEigenfunction_iff_isMomentumEigenfunction {N K : ℕ} (a : Fin K → Vec3)
    (Z : Fin K → ℝ) {lam : ℝ} (hlam : lam < 0) (u : WeightedL2 (ConfSpace N) 1) :
    IsWeakElectronicEigenfunction a Z lam
      ((unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u) : ConfSpace N → ℂ) ↔
      IsMomentumEigenfunction a Z hlam u := by
  let ψLp := (unitaryFourierL2 (ConfSpace N)).symm (weightedL2ToL2 zero_le_one u)
  let r : WeightedL2 (ConfSpace N) 1 :=
    u + weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) (greenOp N hlam (fourierCoulombOp a Z u))
  have hr_ae : (r : ConfSpace N → ℂ) =ᵐ[volume] fun ω ↦
      (u : ConfSpace N → ℂ) ω +
        (greenWeight lam ω : ℂ) * (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω := by
    filter_upwards [ae_sobolevMeasure_iff.mp (Lp.coeFn_add u
        (weightedL2Mono (by norm_num : (1 : ℝ) ≤ 2) (greenOp N hlam (fourierCoulombOp a Z u)))),
      weightedL2Mono_coeFn_ae (by norm_num : (1 : ℝ) ≤ 2)
        (greenOp N hlam (fourierCoulombOp a Z u)),
      greenOp_coeFn_ae hlam (fourierCoulombOp a Z u)] with ω h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3]
  have hgw_mul : ∀ ω : ConfSpace N,
      (((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) * (greenWeight lam ω : ℂ) = 1 := fun ω ↦ by
    rw [greenWeight_def]
    have hpos : ‖ω‖ ^ 2 - 2 * lam ≠ 0 := by linarith [sq_nonneg ‖ω‖]
    norm_cast; field_simp [hpos]
  constructor
  · intro hweak
    let L : 𝓢(ConfSpace N, ℂ) →L[ℂ] ℂ :=
      (1 / 2 : ℂ) • ((InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure (ConfSpace N)))
          ((Lp.memLp ψLp).star.toLp (star (ψLp : ConfSpace N → ℂ)))).comp
          ((SchwartzMap.toLpCLM ℂ ℂ 2 volume).comp
            (-LineDeriv.laplacianCLM ℂ (ConfSpace N) 𝓢(ConfSpace N, ℂ)))) +
        ((InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure (ConfSpace N)))
          ((Lp.memLp (coulombPotOp a Z u)).star.toLp
            (star (coulombPotOp a Z u : ConfSpace N → ℂ)))).comp
          (SchwartzMap.toLpCLM ℂ ℂ 2 volume)) -
        (lam : ℂ) • ((InnerProductSpace.toDual ℂ (Lp ℂ 2 (volume : Measure (ConfSpace N)))
          ((Lp.memLp ψLp).star.toLp (star (ψLp : ConfSpace N → ℂ)))).comp
          (SchwartzMap.toLpCLM ℂ ℂ 2 volume))
    have hL_apply : ∀ η : 𝓢(ConfSpace N, ℂ),
        L η = ((1 / 2 : ℂ) * ∫ x : ConfSpace N,
            (ψLp : ConfSpace N → ℂ) x * (-Laplacian.laplacian (η : ConfSpace N → ℂ) x)) +
          (∫ x : ConfSpace N, (CoulombEigenfunction.coulombPotential a Z x : ℂ) *
            (ψLp : ConfSpace N → ℂ) x * η x) -
          (lam : ℂ) * ∫ x : ConfSpace N, (ψLp : ConfSpace N → ℂ) x * η x := fun η ↦ by
      simp only [L, sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        neg_apply, SchwartzMap.toLpCLM_apply, smul_eq_mul, pairL2CLM_apply]
      congr 1
      · congr 1
        · congr 1
          refine integral_congr_ae ?_
          filter_upwards [((-LineDeriv.laplacianCLM ℂ (ConfSpace N)
            𝓢(ConfSpace N, ℂ) η : 𝓢(ConfSpace N, ℂ))).coeFn_toLp 2 volume] with x hx
          rw [hx, neg_apply, SchwartzMap.laplacianCLM_eq, SchwartzMap.laplacian_apply]
        · refine integral_congr_ae ?_
          filter_upwards [coulombPotOp_coeFn_ae a Z u, η.coeFn_toLp 2 volume] with x h1 h2
          rw [h1, h2]
      · congr 1
        refine integral_congr_ae ?_
        filter_upwards [η.coeFn_toLp 2 volume] with x hx
        rw [hx]
    have hL_zero : ∀ η : 𝓢(ConfSpace N, ℂ), L η = 0 := by
      have hclosed : IsClosed {η : 𝓢(ConfSpace N, ℂ) | L η = 0} :=
        isClosed_eq L.continuous continuous_const
      have hsub : {η : 𝓢(ConfSpace N, ℂ) | HasCompactSupport (η : ConfSpace N → ℂ)} ⊆
          {η : 𝓢(ConfSpace N, ℂ) | L η = 0} := fun η hη_cs ↦ by
        change L η = 0; rw [hL_apply η, sub_eq_zero]
        exact hweak.2 (η : ConfSpace N → ℂ) (η.smooth ⊤) hη_cs
      exact fun η ↦ ((SchwartzMap.dense_hasCompactSupport
        (E := ConfSpace N) (F := ℂ)).closure_eq ▸ closure_minimal hsub hclosed) (Set.mem_univ η)
    have hr_loc : LocallyIntegrable (r : ConfSpace N → ℂ) volume :=
      ((Lp.memLp (weightedL2ToL2 zero_le_one r)).ae_eq
        (weightedL2ToL2_coeFn_ae zero_le_one r)).locallyIntegrable (by norm_num)
    have hr_ae0 : (r : ConfSpace N → ℂ) =ᵐ[volume] 0 := by
      refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hr_loc fun g hg_cd hg_cs ↦ ?_
      let gc : 𝓢(ConfSpace N, ℂ) :=
        (hg_cs.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg_cd)
      let ξ : 𝓢(ConfSpace N, ℂ) :=
        SchwartzMap.smulLeftCLM ℂ (fun ω : ConfSpace N ↦ (greenWeight lam ω : ℂ)) gc
      let η : 𝓢(ConfSpace N, ℂ) := unitaryFourierSchwartzCLM (ConfSpace N) ξ
      have hη_zero := hL_zero η
      rw [hL_apply η, weak_residual_eq_momentum_integral] at hη_zero
      rw [← hη_zero]
      refine integral_congr_ae ?_
      filter_upwards [hr_ae] with ω hω
      rw [hω, Complex.real_smul, ← unitaryFourierInvSchwartzCLM_apply,
        unitaryFourierInvSchwartzCLM_unitaryFourierSchwartzCLM]
      have hξ : ξ ω = (greenWeight lam ω : ℂ) * (g ω : ℂ) := by
        have hg_coe : gc ω = (g ω : ℂ) :=
          (hg_cs.comp_left Complex.ofReal_zero).toSchwartzMap_toFun
            (Complex.ofRealCLM.contDiff.comp hg_cd) ω
        rw [← hg_coe]
        simpa [ξ, smul_eq_mul] using
          SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_greenWeight_complex hlam) gc ω
      rw [hξ]
      calc (g ω : ℂ) * ((u : ConfSpace N → ℂ) ω +
              (greenWeight lam ω : ℂ) * (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω)
          = (g ω : ℂ) * (((((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) * (greenWeight lam ω : ℂ)) *
                (u : ConfSpace N → ℂ) ω +
              (greenWeight lam ω : ℂ) * (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω) := by
            rw [hgw_mul ω, one_mul]
        _ = ((((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω +
              (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω) *
              ((greenWeight lam ω : ℂ) * (g ω : ℂ)) := by ring
    have hzero_ae : ((0 : WeightedL2 (ConfSpace N) 1) : ConfSpace N → ℂ) =ᵐ[volume] 0 :=
      ae_sobolevMeasure_iff.mp (Lp.coeFn_zero ℂ 2 (sobolevMeasure (ConfSpace N) 1))
    exact Lp.ext_iff.mpr (ae_sobolevMeasure_iff.mpr (hr_ae0.trans hzero_ae.symm))
  · intro hmom
    refine ⟨Lp.memLp ψLp, fun φ hφ_cd hφ_cs ↦ ?_⟩
    let η : 𝓢(ConfSpace N, ℂ) := hφ_cs.toSchwartzMap hφ_cd
    have hr0 : (r : ConfSpace N → ℂ) =ᵐ[volume] 0 := by
      have : r = 0 := hmom
      rw [this]
      exact ae_sobolevMeasure_iff.mp (Lp.coeFn_zero ℂ 2 (sobolevMeasure (ConfSpace N) 1))
    have hres_zero := weak_residual_eq_momentum_integral a Z lam u η
    have hint0 : ∫ ω : ConfSpace N,
          ((((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω +
              (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω) *
            unitaryFourierInv η ω = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hr_ae, hr0] with ω hω h0
      rw [Pi.zero_apply] at h0
      have hsum0 : (u : ConfSpace N → ℂ) ω +
          (greenWeight lam ω : ℂ) * (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω = 0 := by
        rw [← hω, h0]
      have hfactor : (((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) * (u : ConfSpace N → ℂ) ω +
            (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω =
          (((‖ω‖ ^ 2 - 2 * lam) / 2 : ℝ) : ℂ) *
            ((u : ConfSpace N → ℂ) ω +
              (greenWeight lam ω : ℂ) * (fourierCoulombOp a Z u : ConfSpace N → ℂ) ω) := by
        rw [mul_add, ← mul_assoc, hgw_mul ω, one_mul]
      rw [hfactor, hsum0, mul_zero, zero_mul]
      simp only [Pi.zero_apply]
    rw [hint0, sub_eq_zero] at hres_zero
    exact hres_zero

end WeakMomentumEquivalence

/-! ### Lemma 4.2: Weighted `L¹` Barron Estimate on Schwartz Functions (Eq. `(4.6)`) -/

section Lemma42

/-- Explicit `s`-independent constant `max 2 (-λ⁻¹) * multiCoulombConst N Z` appearing in the
weighted `L¹` estimates for `T(λ)`. -/
def schrodingerBarronConst (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (lam : ℝ) : ℝ :=
  max 2 (-lam⁻¹) * multiCoulombConst N Z

/-- Unfolding lemma for `schrodingerBarronConst`. -/
theorem schrodingerBarronConst_def (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (lam : ℝ) :
    schrodingerBarronConst N Z lam = max 2 (-lam⁻¹) * multiCoulombConst N Z := by
  rw [schrodingerBarronConst]

/-- Nonnegativity of `schrodingerBarronConst N Z lam`. -/
theorem schrodingerBarronConst_nonneg (N : ℕ) {K : ℕ} (Z : Fin K → ℝ) (lam : ℝ) :
    0 ≤ schrodingerBarronConst N Z lam := by
  rw [schrodingerBarronConst_def]
  exact mul_nonneg (le_trans zero_le_two (le_max_left _ _)) (multiCoulombConst_nonneg N Z)

/-- Almost-everywhere agreement `F₂ V F₂⁻¹ u = multiCoulombKernelOp a Z u` for Schwartz
functions `u`. -/
theorem fourierCoulombOp_schwartz_coeFn_ae {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    (u : 𝓢(ConfSpace N, ℂ)) :
    (fourierCoulombOp a Z (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ) =ᵐ[volume]
      multiCoulombKernelOp a Z u := by
  let v : 𝓢(ConfSpace N, ℂ) := unitaryFourierInvSchwartzCLM (ConfSpace N) u
  have hv_l2 : (unitaryFourierL2 (ConfSpace N)).symm
      (weightedL2ToL2 zero_le_one (schwartzToWeightedL2 (ConfSpace N) 1 u)) =
      v.toLp (2 : ℝ≥0∞) volume := by
    rw [weightedL2ToL2_schwartzToWeightedL2, unitaryFourierL2_symm_toLp_schwartz]
  have hpot_ae : (coulombPotOp a Z (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ)
      =ᵐ[volume] fun x : ConfSpace N ↦ (CoulombEigenfunction.coulombPotential a Z x : ℂ) * v x := by
    filter_upwards [coulombPotOp_coeFn_ae a Z (schwartzToWeightedL2 (ConfSpace N) 1 u),
      v.coeFn_toLp (2 : ℝ≥0∞) volume] with x h1 h2
    rw [h1, hv_l2, h2]
  have hpot_mem : MemLp (fun x : ConfSpace N ↦
      (CoulombEigenfunction.coulombPotential a Z x : ℂ) * v x) 2 volume :=
    (Lp.memLp (coulombPotOp a Z (schwartzToWeightedL2 (ConfSpace N) 1 u))).ae_eq hpot_ae
  have hpot_eq : coulombPotOp a Z (schwartzToWeightedL2 (ConfSpace N) 1 u) = hpot_mem.toLp _ :=
    Lp.ext_iff.mpr (hpot_ae.trans hpot_mem.coeFn_toLp.symm)
  have huf_v : unitaryFourier v = (u : ConfSpace N → ℂ) := funext fun ω ↦ by
    rw [← unitaryFourierSchwartzCLM_apply,
      unitaryFourierSchwartzCLM_unitaryFourierInvSchwartzCLM]
  rw [fourierCoulombOp_apply, hpot_eq]
  filter_upwards [unitaryFourierL2_eq_unitaryFourier_ae
    (integrable_coulombPotential_mul_schwartz a Z v) hpot_mem] with ω hω
  rw [hω, unitaryFourier_coulombPotential_mul a Z v ω, huf_v]

private lemma barronWeight_mul_greenWeight_le {N : ℕ} {lam : ℝ} (hlam : lam < 0) (s : ℝ)
    (ω : ConfSpace N) :
    barronWeight s ω * greenWeight lam ω ≤ max 2 (-lam⁻¹) * barronWeight (s - 2) ω := by
  have hsplit : barronWeight s ω = (1 + ‖ω‖ ^ 2) * barronWeight (s - 2) ω := by
    rw [barronWeight_def, barronWeight_def, show s / 2 = 1 + (s - 2) / 2 by ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  rw [hsplit]
  calc (1 + ‖ω‖ ^ 2) * barronWeight (s - 2) ω * greenWeight lam ω
      = (greenWeight lam ω * (1 + ‖ω‖ ^ 2)) * barronWeight (s - 2) ω := by ring
    _ ≤ max 2 (-lam⁻¹) * barronWeight (s - 2) ω :=
        mul_le_mul_of_nonneg_right (greenWeight_mul_one_add_norm_sq_le hlam ω)
          (barronWeight_nonneg (s - 2) ω)

/-- Weighted `L¹` integrability of `T(λ) u` on Schwartz functions: for `λ < 0`, `s < 1`, and
`u : 𝓢(ConfSpace N, ℂ)`, `T(λ) u` belongs to `L¹(barronMeasure (ConfSpace N) s)`. -/
theorem memLp_barron_schrodingerIterOp_schwartz {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : 𝓢(ConfSpace N, ℂ)) :
    MemLp (schrodingerIterOp a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u) :
      ConfSpace N → ℂ) 1 (barronMeasure (ConfSpace N) s) := by
  rw [memLp_one_barronMeasure_iff]
  have hsm : AEStronglyMeasurable
      (schrodingerIterOp a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ)
      volume :=
    aestronglyMeasurable_sobolevMeasure_iff.mp (Lp.memLp _).aestronglyMeasurable
  have hK := (memLp_one_barronMeasure_iff.mp
    (memLp_multiCoulombKernelOp a Z (show s - 2 < -1 by linarith) u)).2
  have hae : (schrodingerIterOp a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u) :
        ConfSpace N → ℂ) =ᵐ[volume]
      fun ω ↦ -((greenWeight lam ω : ℂ) * multiCoulombKernelOp a Z u ω) := by
    filter_upwards [schrodingerIterOp_coeFn_ae a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u),
      fourierCoulombOp_schwartz_coeFn_ae a Z u] with ω h1 h2
    rw [h1, h2]
  refine ⟨hsm, (hK.const_mul (max (2 : ℝ) (-lam⁻¹))).mono'
    ((continuous_barronWeight s).aestronglyMeasurable.mul hsm.norm) ?_⟩
  filter_upwards [hae] with ω hω
  rw [hω, Real.norm_of_nonneg (mul_nonneg (barronWeight_nonneg s ω) (norm_nonneg _)), norm_neg,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (greenWeight_nonneg hlam ω), ← mul_assoc]
  calc barronWeight s ω * greenWeight lam ω * ‖multiCoulombKernelOp a Z u ω‖
      ≤ max 2 (-lam⁻¹) * barronWeight (s - 2) ω * ‖multiCoulombKernelOp a Z u ω‖ :=
        mul_le_mul_of_nonneg_right (barronWeight_mul_greenWeight_le hlam s ω) (norm_nonneg _)
    _ = max 2 (-lam⁻¹) * (barronWeight (s - 2) ω * ‖multiCoulombKernelOp a Z u ω‖) := by ring

/-- Integral weighted `L¹` bound for `T(λ)` on Schwartz functions: for `λ < 0`, `s < 1`, and
`u : 𝓢(ConfSpace N, ℂ)`, `∫ ω, (1 + ‖ω‖^2)^(s/2) * ‖T(λ) u ω‖` is bounded by
`schrodingerBarronConst N Z lam * kappa (2 - s) * ∫ ω, ‖u ω‖`. -/
theorem integral_barron_schrodingerIterOp_schwartz_le {N K : ℕ} (a : Fin K → Vec3)
    (Z : Fin K → ℝ) {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : 𝓢(ConfSpace N, ℂ)) :
    ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖(schrodingerIterOp a Z hlam
          (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ) ω‖ ≤
      schrodingerBarronConst N Z lam * kappa (2 - s) * ∫ ω : ConfSpace N, ‖u ω‖ := by
  have hs2 : s - 2 < -1 := by linarith
  have hL : Integrable (fun ω : ConfSpace N ↦ (1 + ‖ω‖ ^ 2) ^ (s / 2) *
      ‖(schrodingerIterOp a Z hlam
        (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ) ω‖) volume :=
    (memLp_one_barronMeasure_iff.mp
      (memLp_barron_schrodingerIterOp_schwartz a Z hlam hs u)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [barronWeight_def])
  have hK : Integrable (fun ω : ConfSpace N ↦
      (1 + ‖ω‖ ^ 2) ^ ((s - 2) / 2) * ‖multiCoulombKernelOp a Z u ω‖) volume :=
    (memLp_one_barronMeasure_iff.mp (memLp_multiCoulombKernelOp a Z hs2 u)).2.congr
      (Eventually.of_forall fun ω ↦ by dsimp only; rw [barronWeight_def])
  have hae : (schrodingerIterOp a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u) :
        ConfSpace N → ℂ) =ᵐ[volume]
      fun ω ↦ -((greenWeight lam ω : ℂ) * multiCoulombKernelOp a Z u ω) := by
    filter_upwards [schrodingerIterOp_coeFn_ae a Z hlam (schwartzToWeightedL2 (ConfSpace N) 1 u),
      fourierCoulombOp_schwartz_coeFn_ae a Z u] with ω h1 h2
    rw [h1, h2]
  have hpt : ∀ᵐ ω : ConfSpace N ∂volume,
      (1 + ‖ω‖ ^ 2) ^ (s / 2) *
          ‖(schrodingerIterOp a Z hlam
            (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ) ω‖ ≤
        max 2 (-lam⁻¹) * ((1 + ‖ω‖ ^ 2) ^ ((s - 2) / 2) * ‖multiCoulombKernelOp a Z u ω‖) := by
    filter_upwards [hae] with ω hω
    rw [hω, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (greenWeight_nonneg hlam ω), ← barronWeight_def, ← barronWeight_def,
      ← mul_assoc]
    calc barronWeight s ω * greenWeight lam ω * ‖multiCoulombKernelOp a Z u ω‖
        ≤ max 2 (-lam⁻¹) * barronWeight (s - 2) ω * ‖multiCoulombKernelOp a Z u ω‖ :=
          mul_le_mul_of_nonneg_right (barronWeight_mul_greenWeight_le hlam s ω) (norm_nonneg _)
      _ = max 2 (-lam⁻¹) * (barronWeight (s - 2) ω * ‖multiCoulombKernelOp a Z u ω‖) := by ring
  have hM_nn : 0 ≤ max (2 : ℝ) (-lam⁻¹) := le_trans zero_le_two (le_max_left _ _)
  have hbound := multiCoulombKernelOp_weightedL1_bound a Z hs2 u
  rw [show -(s - 2) = 2 - s by ring] at hbound
  calc ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
          ‖(schrodingerIterOp a Z hlam
            (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ) ω‖
      ≤ ∫ ω : ConfSpace N, max 2 (-lam⁻¹) *
          ((1 + ‖ω‖ ^ 2) ^ ((s - 2) / 2) * ‖multiCoulombKernelOp a Z u ω‖) :=
        integral_mono_ae hL (hK.const_mul _) hpt
    _ = max 2 (-lam⁻¹) * ∫ ω : ConfSpace N,
          (1 + ‖ω‖ ^ 2) ^ ((s - 2) / 2) * ‖multiCoulombKernelOp a Z u ω‖ :=
        integral_const_mul _ _
    _ ≤ max 2 (-lam⁻¹) * (multiCoulombConst N Z * kappa (2 - s) * ∫ ω : ConfSpace N, ‖u ω‖) :=
        mul_le_mul_of_nonneg_left hbound hM_nn
    _ = schrodingerBarronConst N Z lam * kappa (2 - s) * ∫ ω : ConfSpace N, ‖u ω‖ := by
        rw [schrodingerBarronConst_def]; ring

/-- Bundled `WeightedL1` norm estimate for `T(λ)` on Schwartz functions `u : 𝓢(ConfSpace N, ℂ)`
with `λ < 0` and `s < 1`. -/
theorem norm_barron_schrodingerIterOp_schwartz_le {N K : ℕ} (a : Fin K → Vec3) (Z : Fin K → ℝ)
    {lam : ℝ} (hlam : lam < 0) {s : ℝ} (hs : s < 1) (u : 𝓢(ConfSpace N, ℂ)) :
    ‖(memLp_barron_schrodingerIterOp_schwartz a Z hlam hs u).toLp _‖ ≤
      schrodingerBarronConst N Z lam * kappa (2 - s) *
        ‖schwartzToWeightedL1 (ConfSpace N) 0 u‖ := by
  rw [weightedL1_norm_eq_integral_raw, norm_schwartzToWeightedL1]
  have hlhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖((memLp_barron_schrodingerIterOp_schwartz a Z hlam hs u).toLp _ :
          ConfSpace N → ℂ) ω‖ =
      ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ (s / 2) *
        ‖(schrodingerIterOp a Z hlam
          (schwartzToWeightedL2 (ConfSpace N) 1 u) : ConfSpace N → ℂ) ω‖ :=
    integral_congr_ae ((ae_barronMeasure_iff.mp
      (memLp_barron_schrodingerIterOp_schwartz a Z hlam hs u).coeFn_toLp).mono fun ω hω ↦ by
      dsimp only; rw [hω])
  have hrhs : ∫ ω : ConfSpace N, (1 + ‖ω‖ ^ 2) ^ ((0 : ℝ) / 2) * ‖u ω‖ =
      ∫ ω : ConfSpace N, ‖u ω‖ := by simp
  rw [hlhs, hrhs]
  exact integral_barron_schrodingerIterOp_schwartz_le a Z hlam hs u

end Lemma42

end Papers.arxiv_2502_17950
