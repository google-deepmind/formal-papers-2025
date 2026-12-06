module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. E. Egwe, "Invariant Differential
   Operators on the Heisenberg Group", arXiv:2512.11806, https://arxiv.org/abs/2512.11806.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11806.PlancherelOps
public import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.HilbertBasis.Basic

/-!
# Schrödinger Integral Kernel, Hilbert–Schmidt Identification, and `|\lambda|` Decay

This module constructs the explicit integral kernel $K_f^\lambda(u, v)$ of the integrated
Schrödinger operator $\Pi_\lambda(f)$ for $f \in C_c^\infty(\mathbb{H}_n)$ and $\lambda \ne 0$,
identifies $\Pi_\lambda(f)$ with `MeasureTheory.hilbertSchmidtIntegralCLM` on
`schrodingerKernelLp`, establishes the exact `L^2` Hilbert–Schmidt norm formula via Plancherel in
$y$, and proves arbitrary-order polynomial decay in $|\lambda|$ via
`integratedSchrodinger_pdoT_pow`.

## Main declarations

- `schrodingerKernel`, `schrodingerKernel_def`, `continuous_schrodingerKernel`:
  explicit kernel $K_f^\lambda(u, v)$ and its continuity.
- `tFourierSlice`, `contDiff_tFourierSlice`, `hasCompactSupport_tFourierSlice_right`,
  `hasCompactSupport_tFourierSlice_prod`, `tFourierSliceSchwartz`, `schrodingerKernel_eq_fourier`:
  smooth compactly supported $t$-Fourier slices and Fourier relation for $K_f^\lambda$.
- `memLp_schrodingerKernel`, `schrodingerKernelLp`, `coeFn_schrodingerKernelLp`,
  `norm_sq_schrodingerKernel_eq`: $L^2$ membership and exact $|\lambda|^n \int |K_f^\lambda|^2$.
- `integratedSchrodinger_eq_hilbertSchmidtIntegralCLM`, `isHilbertSchmidt_integratedSchrodinger`,
  `hilbertSchmidtNorm_sq_integratedSchrodinger`, `exists_bound_lam_pow_hilbertSchmidtNorm_sq`:
  Hilbert–Schmidt identification of $\Pi_\lambda(f)$ and rapid decay in $|\lambda|$.

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L200–L225).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate SchwartzMap
open scoped Distributions ContDiff FourierTransform

public section

namespace Papers.arxiv_2512_11806

section SchrodingerKernel

private lemma continuous_horizRe_ker (n : ℕ) : Continuous (horizRe (n := n)) := by
  have heq : horizRe (n := n) = fun p ↦ (hnSplitEquiv n p).1 :=
    funext fun p ↦ by rw [hnSplitEquiv_apply]
  rw [heq]
  exact continuous_fst.comp (hnSplitEquiv n).continuous

private lemma continuous_horizIm_ker (n : ℕ) : Continuous (horizIm (n := n)) := by
  have heq : horizIm (n := n) = fun p ↦ (hnSplitEquiv n p).2.1 :=
    funext fun p ↦ by rw [hnSplitEquiv_apply]
  rw [heq]
  exact continuous_fst.comp (continuous_snd.comp (hnSplitEquiv n).continuous)

private lemma horizRe_hnSplit_symm {n : ℕ} (x y : EuclidRn n) (t : ℝ) :
    horizRe ((hnSplitEquiv n).symm (x, y, t)) = x := by
  have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (x, y, t))).symm.trans
    ((hnSplitEquiv n).apply_symm_apply (x, y, t))
  exact congrArg Prod.fst h

private lemma horizIm_hnSplit_symm {n : ℕ} (x y : EuclidRn n) (t : ℝ) :
    horizIm ((hnSplitEquiv n).symm (x, y, t)) = y := by
  have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (x, y, t))).symm.trans
    ((hnSplitEquiv n).apply_symm_apply (x, y, t))
  exact congrArg (Prod.fst ∘ Prod.snd) h

private lemma vert_hnSplit_symm {n : ℕ} (x y : EuclidRn n) (t : ℝ) :
    ((hnSplitEquiv n).symm (x, y, t)).vert = t := by
  have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (x, y, t))).symm.trans
    ((hnSplitEquiv n).apply_symm_apply (x, y, t))
  exact congrArg (Prod.snd ∘ Prod.snd) h

/-- Explicit integral kernel of `integratedSchrodinger n lam f`:
$$K_f^\lambda(u, v) = 2^{-n}|\lambda|^{-n/2} \int_{\mathbb{R}^n \times \mathbb{R}}
f\!\left(\frac{v-u}{2\sqrt{|\lambda|}}, y, t\right)
e^{i(\lambda t - \mathrm{sgn}(\lambda)\sqrt{|\lambda|}\langle u+v, y\rangle)}\,dy\,dt.$$ -/
def schrodingerKernel (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ)
    (uv : EuclidRn n × EuclidRn n) : ℂ :=
  ((((2 * Real.sqrt |lam|) ^ n)⁻¹ : ℝ) : ℂ) *
    ∫ yt : EuclidRn n × ℝ,
      f ((hnSplitEquiv n).symm
        (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (uv.2 - uv.1), yt.1, yt.2)) *
      Complex.exp (Complex.I * ((lam * yt.2 -
        Real.sign lam * Real.sqrt |lam| * inner ℝ (uv.1 + uv.2) yt.1 : ℝ) : ℂ))

private lemma schrodingerKernel_def_aux (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ)
    (uv : EuclidRn n × EuclidRn n) :
    schrodingerKernel n lam f uv =
      ((((2 * Real.sqrt |lam|) ^ n)⁻¹ : ℝ) : ℂ) *
        ∫ yt : EuclidRn n × ℝ,
          f ((hnSplitEquiv n).symm
            (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (uv.2 - uv.1), yt.1, yt.2)) *
          Complex.exp (Complex.I * ((lam * yt.2 -
            Real.sign lam * Real.sqrt |lam| * inner ℝ (uv.1 + uv.2) yt.1 : ℝ) : ℂ)) := rfl

theorem schrodingerKernel_def (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ)
    (uv : EuclidRn n × EuclidRn n) :
    schrodingerKernel n lam f uv =
      ((((2 * Real.sqrt |lam|) ^ n)⁻¹ : ℝ) : ℂ) *
        ∫ yt : EuclidRn n × ℝ,
          f ((hnSplitEquiv n).symm
            (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (uv.2 - uv.1), yt.1, yt.2)) *
          Complex.exp (Complex.I * ((lam * yt.2 -
            Real.sign lam * Real.sqrt |lam| * inner ℝ (uv.1 + uv.2) yt.1 : ℝ) : ℂ)) :=
  schrodingerKernel_def_aux n lam f uv

private def kernelYtProj {n : ℕ} {f : CRHeisenberg n → ℂ} (_hsupp : HasCompactSupport f) :
    Set (EuclidRn n × ℝ) :=
  (fun p : CRHeisenberg n ↦ (horizIm p, p.vert)) '' tsupport f

private lemma isCompact_kernelYtProj {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hsupp : HasCompactSupport f) : IsCompact (kernelYtProj hsupp) :=
  hsupp.image ((continuous_horizIm_ker n).prodMk CRHeisenberg.continuous_vert)

private lemma kernelYtProj_mem_of_ne_zero {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hsupp : HasCompactSupport f) {x y : EuclidRn n} {t : ℝ}
    (h : f ((hnSplitEquiv n).symm (x, y, t)) ≠ 0) :
    (y, t) ∈ kernelYtProj hsupp :=
  ⟨(hnSplitEquiv n).symm (x, y, t), subset_tsupport f h,
    Prod.ext (horizIm_hnSplit_symm x y t) (vert_hnSplit_symm x y t)⟩

/-- Continuity of `schrodingerKernel n lam f` on `EuclidRn n × EuclidRn n`. -/
theorem continuous_schrodingerKernel {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : Continuous f) (hsupp : HasCompactSupport f) :
    Continuous (schrodingerKernel n lam f) := by
  have hdef : schrodingerKernel n lam f = fun uv : EuclidRn n × EuclidRn n ↦
      ((((2 * Real.sqrt |lam|) ^ n)⁻¹ : ℝ) : ℂ) *
        ∫ yt : EuclidRn n × ℝ,
          f ((hnSplitEquiv n).symm
            (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (uv.2 - uv.1), yt.1, yt.2)) *
          Complex.exp (Complex.I * ((lam * yt.2 -
            Real.sign lam * Real.sqrt |lam| * inner ℝ (uv.1 + uv.2) yt.1 : ℝ) : ℂ)) :=
    funext (schrodingerKernel_def n lam f)
  rw [hdef]
  refine continuous_const.mul ?_
  let K : Set (EuclidRn n × ℝ) := kernelYtProj hsupp
  have hK : IsCompact K := isCompact_kernelYtProj hsupp
  obtain ⟨p₀, hp₀⟩ := hf.norm.exists_forall_ge_of_hasCompactSupport hsupp.norm
  let C : ℝ := ‖f p₀‖
  let bound : EuclidRn n × ℝ → ℝ := K.indicator (fun _ ↦ C)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  refine continuous_of_dominated (bound := bound) ?_ (fun uv ↦ ae_of_all _ fun yt ↦ ?_)
    hbound_int (ae_of_all _ fun yt ↦ ?_)
  · intro uv
    have hcont_yt : Continuous (fun yt : EuclidRn n × ℝ ↦
        f ((hnSplitEquiv n).symm (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (uv.2 - uv.1), yt.1, yt.2)) *
          Complex.exp (Complex.I * ((lam * yt.2 -
            Real.sign lam * Real.sqrt |lam| * inner ℝ (uv.1 + uv.2) yt.1 : ℝ) : ℂ))) := by
      refine (hf.comp ((hnSplitEquiv n).symm.continuous.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))).mul ?_
      exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul continuous_snd).sub
          (continuous_const.mul (continuous_const.inner continuous_fst)))))
    exact hcont_yt.aestronglyMeasurable
  · by_cases hyt : yt ∈ K
    · dsimp only [bound]
      rw [Set.indicator_of_mem hyt, norm_mul, mul_comm Complex.I _,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hp₀ _
    · have h0 : f ((hnSplitEquiv n).symm
          (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (uv.2 - uv.1), yt.1, yt.2)) = 0 := by
        by_contra hne
        exact hyt (kernelYtProj_mem_of_ne_zero hsupp hne)
      dsimp only [bound]
      rw [h0, zero_mul, norm_zero, Set.indicator_of_notMem hyt]
  · refine (hf.comp ((hnSplitEquiv n).symm.continuous.comp
        (((continuous_const (y := ((2 * Real.sqrt |lam|)⁻¹ : ℝ))).smul
          (continuous_snd.sub continuous_fst)).prodMk continuous_const))).mul ?_
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_const.mul
        ((continuous_fst.add continuous_snd).inner continuous_const)))))

/-- Fiberwise $t$-Fourier slice `(x, y) ↦ ∫ t, f(x, y, t) e^{i λ t} dt`. -/
def tFourierSlice (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ) (x y : EuclidRn n) : ℂ :=
  ∫ t : ℝ, f ((hnSplitEquiv n).symm (x, y, t)) *
    Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))

private lemma tFourierSlice_def_aux (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ)
    (x y : EuclidRn n) :
    tFourierSlice n lam f x y =
      ∫ t : ℝ, f ((hnSplitEquiv n).symm (x, y, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) := rfl

theorem tFourierSlice_def (n : ℕ) (lam : ℝ) (f : CRHeisenberg n → ℂ) (x y : EuclidRn n) :
    tFourierSlice n lam f x y =
      ∫ t : ℝ, f ((hnSplitEquiv n).symm (x, y, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) :=
  tFourierSlice_def_aux n lam f x y

private lemma kernelTProj_isCompact {n : ℕ} {f : CRHeisenberg n → ℂ} (hsupp : HasCompactSupport f) :
    IsCompact ((fun p : CRHeisenberg n ↦ p.vert) '' tsupport f) :=
  hsupp.image CRHeisenberg.continuous_vert

private lemma kernelYProj_isCompact {n : ℕ} {f : CRHeisenberg n → ℂ} (hsupp : HasCompactSupport f) :
    IsCompact ((fun p : CRHeisenberg n ↦ horizIm p) '' tsupport f) :=
  hsupp.image (continuous_horizIm_ker n)

private lemma kernelXProj_isCompact {n : ℕ} {f : CRHeisenberg n → ℂ} (hsupp : HasCompactSupport f) :
    IsCompact ((fun p : CRHeisenberg n ↦ horizRe p) '' tsupport f) :=
  hsupp.image (continuous_horizRe_ker n)

theorem contDiff_tFourierSlice {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun xy : EuclidRn n × EuclidRn n ↦ tFourierSlice n lam f xy.1 xy.2) := by
  let Kt := (fun p : CRHeisenberg n ↦ p.vert) '' tsupport f
  have hKt : IsCompact Kt := kernelTProj_isCompact hsupp
  have heq : (fun xy : EuclidRn n × EuclidRn n ↦ tFourierSlice n lam f xy.1 xy.2) =
      fun xy ↦ ∫ t in Kt, f ((hnSplitEquiv n).symm (xy.1, xy.2, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) := by
    ext xy
    rw [tFourierSlice_def]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    have h0 : f ((hnSplitEquiv n).symm (xy.1, xy.2, t)) = 0 := by
      by_contra hne
      exact ht ⟨_, subset_tsupport f hne, vert_hnSplit_symm xy.1 xy.2 t⟩
    rw [h0, zero_mul]
  rw [heq]
  have hf_split : ContDiff ℝ (⊤ : ℕ∞) (f ∘ (hnSplitEquiv n).symm) :=
    (isSmoothHn_iff_hnSplit f).mp hf
  have hunc : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fun (xy : EuclidRn n × EuclidRn n) (t : ℝ) ↦
      f ((hnSplitEquiv n).symm (xy.1, xy.2, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))) := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (EuclidRn n × EuclidRn n) × ℝ ↦
        (f ∘ (hnSplitEquiv n).symm) (p.1.1, p.1.2, p.2)) :=
      hf_split.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (EuclidRn n × EuclidRn n) × ℝ ↦
        Complex.exp (Complex.I * ((lam * p.2 : ℝ) : ℂ))) :=
      ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).comp
        (contDiff_const.mul ((Complex.ofRealCLM.contDiff.of_le le_top).comp
          (contDiff_const.mul contDiff_snd)))
    exact h1.mul h2
  exact ContDiff.parametric_integral hKt Subset.rfl hKt.measure_lt_top.ne hunc

theorem hasCompactSupport_tFourierSlice_right {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hsupp : HasCompactSupport f) (x : EuclidRn n) :
    HasCompactSupport (fun y : EuclidRn n ↦ tFourierSlice n lam f x y) := by
  refine HasCompactSupport.intro (kernelYProj_isCompact hsupp) fun y hy ↦ ?_
  have h0 : ∀ t : ℝ, f ((hnSplitEquiv n).symm (x, y, t)) = 0 := fun t ↦ by
    by_contra hne
    exact hy ⟨_, subset_tsupport f hne, horizIm_hnSplit_symm x y t⟩
  simp only [tFourierSlice_def, h0, zero_mul, integral_zero]

theorem hasCompactSupport_tFourierSlice_prod {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hsupp : HasCompactSupport f) :
    HasCompactSupport (fun xy : EuclidRn n × EuclidRn n ↦ tFourierSlice n lam f xy.1 xy.2) := by
  refine HasCompactSupport.intro ((kernelXProj_isCompact hsupp).prod (kernelYProj_isCompact hsupp))
    fun xy hxy ↦ ?_
  have h0 : ∀ t : ℝ, f ((hnSplitEquiv n).symm (xy.1, xy.2, t)) = 0 := fun t ↦ by
    by_contra hne
    exact hxy ⟨⟨_, subset_tsupport f hne, horizRe_hnSplit_symm xy.1 xy.2 t⟩,
      ⟨_, subset_tsupport f hne, horizIm_hnSplit_symm xy.1 xy.2 t⟩⟩
  simp only [tFourierSlice_def, h0, zero_mul, integral_zero]

/-- Schwartz map `y ↦ tFourierSlice n lam f x y` for fixed `(lam, x)`. -/
def tFourierSliceSchwartz {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (x : EuclidRn n) :
    𝓢(EuclidRn n, ℂ) :=
  (hasCompactSupport_tFourierSlice_right lam hsupp x).toSchwartzMap
    ((contDiff_tFourierSlice lam hf hsupp).comp (contDiff_const.prodMk contDiff_id))

private lemma tFourierSliceSchwartz_apply_aux {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (x y : EuclidRn n) :
    tFourierSliceSchwartz lam hf hsupp x y = tFourierSlice n lam f x y := rfl

@[simp] theorem tFourierSliceSchwartz_apply {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (x y : EuclidRn n) :
    tFourierSliceSchwartz lam hf hsupp x y = tFourierSlice n lam f x y :=
  tFourierSliceSchwartz_apply_aux lam hf hsupp x y

/-- Exact Fourier relation for `schrodingerKernel`:
`K_f^λ(u, v) = (2√|λ|)^{-n} 𝓕(tFourierSliceSchwartz lam hf hsupp x)(c (u + v))`. -/
theorem schrodingerKernel_eq_fourier {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (u v : EuclidRn n) :
    schrodingerKernel n lam f (u, v) =
      ((((2 * Real.sqrt |lam|) ^ n)⁻¹ : ℝ) : ℂ) *
        𝓕 (tFourierSliceSchwartz lam hf hsupp (((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (v - u)) :
            EuclidRn n → ℂ)
          ((Real.sign lam * Real.sqrt |lam| / (2 * Real.pi)) • (u + v)) := by
  let x : EuclidRn n := ((2 * Real.sqrt |lam|)⁻¹ : ℝ) • (v - u)
  let w : EuclidRn n := (Real.sign lam * Real.sqrt |lam| / (2 * Real.pi)) • (u + v)
  have hint_yt : Integrable (fun yt : EuclidRn n × ℝ ↦
      f ((hnSplitEquiv n).symm (x, yt.1, yt.2)) *
        Complex.exp (Complex.I * ((lam * yt.2 -
          Real.sign lam * Real.sqrt |lam| * inner ℝ (u + v) yt.1 : ℝ) : ℂ))) volume := by
    have hcont : Continuous (fun yt : EuclidRn n × ℝ ↦
        f ((hnSplitEquiv n).symm (x, yt.1, yt.2)) *
          Complex.exp (Complex.I * ((lam * yt.2 -
            Real.sign lam * Real.sqrt |lam| * inner ℝ (u + v) yt.1 : ℝ) : ℂ))) :=
      (hf.continuous.comp ((hnSplitEquiv n).symm.continuous.comp
        (continuous_const.prodMk (continuous_fst.prodMk continuous_snd)))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_snd).sub
            (continuous_const.mul (continuous_const.inner continuous_fst))))))
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_kernelYtProj hsupp) fun yt hyt ↦ ?_)
    have h0 : f ((hnSplitEquiv n).symm (x, yt.1, yt.2)) = 0 := by
      by_contra hne; exact hyt (kernelYtProj_mem_of_ne_zero hsupp hne)
    rw [h0, zero_mul]
  rw [Measure.volume_eq_prod] at hint_yt
  rw [schrodingerKernel_def, Real.fourier_eq']
  congr 1
  rw [Measure.volume_eq_prod, integral_prod _ hint_yt]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  have hcexp : (fun t : ℝ ↦ f ((hnSplitEquiv n).symm (x, y, t)) *
      Complex.exp (Complex.I * ((lam * t -
        Real.sign lam * Real.sqrt |lam| * inner ℝ (u + v) y : ℝ) : ℂ))) =
      fun t : ℝ ↦ (f ((hnSplitEquiv n).symm (x, y, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((-2 * Real.pi * inner ℝ y w : ℝ) : ℂ)) := by
    ext t
    symm
    rw [mul_assoc, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
    congr 3
    dsimp only [w]
    rw [inner_smul_right, real_inner_comm y (u + v)]
    field_simp [Real.pi_pos.ne']
    ring
  simp_rw [hcexp, integral_mul_const]
  rw [smul_eq_mul, mul_comm (Complex.exp _)]
  simp only [tFourierSliceSchwartz_apply, tFourierSlice_def, mul_comm Complex.I _]
  dsimp only [x, w]

private lemma lintegral_comp_smul_euclid (n : ℕ) {R : ℝ} (hR : R ≠ 0)
    {g : EuclidRn n → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ u : EuclidRn n, g (R • u) ∂volume =
      ENNReal.ofReal |(R ^ n)⁻¹| * ∫⁻ v : EuclidRn n, g v ∂volume := by
  have hmp := Measure.map_addHaar_smul (volume : Measure (EuclidRn n)) hR
  have hfin : Module.finrank ℝ (EuclidRn n) = n := finrank_euclideanSpace_fin
  rw [hfin] at hmp
  have hm : Measurable (fun u : EuclidRn n ↦ R • u) := (continuous_const_smul R).measurable
  rw [← lintegral_map hg hm, hmp, lintegral_smul_measure, smul_eq_mul]

private lemma abs_sign_mul_sqrt_div_pi {lam : ℝ} (hlam : lam ≠ 0) :
    |Real.sign lam * Real.sqrt |lam| / Real.pi| = Real.sqrt |lam| / Real.pi := by
  have hsgn : |Real.sign lam| = 1 := by
    rcases lt_or_gt_of_ne hlam with h | h
    · rw [Real.sign_of_neg h, abs_neg, abs_one]
    · rw [Real.sign_of_pos h, abs_one]
  rw [abs_div, abs_mul, hsgn, one_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos Real.pi_pos]

private lemma continuous_fourier_tFourierSlice {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    Continuous (fun p : EuclidRn n × EuclidRn n ↦
      𝓕 (tFourierSliceSchwartz lam hf hsupp p.1 : EuclidRn n → ℂ) p.2) := by
  have hcont_t : Continuous (fun p : EuclidRn n × EuclidRn n ↦
      tFourierSlice n lam f p.1 p.2) := (contDiff_tFourierSlice lam hf hsupp).continuous
  let Ky := (fun p : CRHeisenberg n ↦ horizIm p) '' tsupport f
  have hKy : IsCompact Ky := kernelYProj_isCompact hsupp
  obtain ⟨xy₀, hxy₀⟩ := hcont_t.norm.exists_forall_ge_of_hasCompactSupport
    (hasCompactSupport_tFourierSlice_prod lam hsupp).norm
  let M : ℝ := ‖tFourierSlice n lam f xy₀.1 xy₀.2‖
  have hM_int : Integrable (Ky.indicator fun _ ↦ M) volume :=
    (integrableOn_const hKy.measure_lt_top.ne).integrable_indicator hKy.measurableSet
  simp_rw [Real.fourier_eq']
  refine continuous_of_dominated (bound := Ky.indicator fun _ ↦ M)
    (fun xξ ↦ ?_) (fun xξ ↦ ae_of_all _ fun y ↦ ?_) hM_int (ae_of_all _ fun y ↦ ?_)
  · exact ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner continuous_const))).mul
        continuous_const)).smul
      (hcont_t.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · by_cases hy : y ∈ Ky
    · rw [Set.indicator_of_mem hy, norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hxy₀ (xξ.1, y)
    · have h0 : tFourierSlice n lam f xξ.1 y = 0 := by
        have ht0 : ∀ t : ℝ, f ((hnSplitEquiv n).symm (xξ.1, y, t)) = 0 := fun t ↦ by
          by_contra hne
          exact hy ⟨_, subset_tsupport f hne, horizIm_hnSplit_symm xξ.1 y t⟩
        simp only [tFourierSlice_def, ht0, zero_mul, integral_zero]
      change ‖_ • tFourierSlice n lam f xξ.1 y‖ ≤ _
      rw [h0, smul_zero, norm_zero, Set.indicator_of_notMem hy]
  · exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_snd))).mul
        continuous_const)).smul
      (hcont_t.comp (continuous_fst.prodMk continuous_const))

private def sliceFourierSq {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (x ξ : EuclidRn n) : ℝ≥0∞ :=
  ‖𝓕 (tFourierSliceSchwartz lam hf hsupp x : EuclidRn n → ℂ) ξ‖ₑ ^ 2

private lemma sliceFourierSq_def {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (x ξ : EuclidRn n) :
    sliceFourierSq lam hf hsupp x ξ =
      ‖𝓕 (tFourierSliceSchwartz lam hf hsupp x : EuclidRn n → ℂ) ξ‖ₑ ^ 2 := rfl

private lemma measurable_sliceFourierSq {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    Measurable (Function.uncurry (sliceFourierSq lam hf hsupp)) :=
  (continuous_fourier_tFourierSlice lam hf hsupp).eNorm.measurable.pow_const 2

private lemma lintegral_sq_schrodingerKernel_step1 {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f)
    (hmeas_K : Measurable (fun uv : EuclidRn n × EuclidRn n ↦
      ‖schrodingerKernel n lam f uv‖ₑ ^ 2)) (u : EuclidRn n) :
    (∫⁻ v : EuclidRn n, ‖schrodingerKernel n lam f (u, v)‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal ((2 * Real.sqrt |lam|) ^ n * ((2 * Real.sqrt |lam|) ^ n)⁻¹ ^ 2) *
        ∫⁻ x : EuclidRn n,
          sliceFourierSq lam hf hsupp x
            ((Real.sign lam * Real.sqrt |lam| / Real.pi) • (u + Real.sqrt |lam| • x))
          ∂volume := by
  let r : ℝ := 2 * Real.sqrt |lam|
  let c : ℝ := Real.sign lam * Real.sqrt |lam| / (2 * Real.pi)
  let c2 : ℝ := Real.sign lam * Real.sqrt |lam| / Real.pi
  have hr_pos : 0 < r := by positivity
  have htr := lintegral_add_left_eq_self (μ := (volume : Measure (EuclidRn n)))
    (fun y : EuclidRn n ↦ ‖schrodingerKernel n lam f (u, y)‖ₑ ^ 2) u
  have hm2 : Measurable (fun v : EuclidRn n ↦ ‖schrodingerKernel n lam f (u, u + v)‖ₑ ^ 2) :=
    hmeas_K.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  have hsc := lintegral_comp_smul_euclid n hr_pos.ne' hm2
  have hinv : (∫⁻ v : EuclidRn n, ‖schrodingerKernel n lam f (u, u + v)‖ₑ ^ 2 ∂volume) =
      ENNReal.ofReal (r ^ n) *
        ∫⁻ x : EuclidRn n, ‖schrodingerKernel n lam f (u, u + r • x)‖ₑ ^ 2 ∂volume := by
    rw [hsc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      abs_of_pos (inv_pos.mpr (pow_pos hr_pos n)),
      mul_inv_cancel₀ (pow_pos hr_pos n).ne', ENNReal.ofReal_one, one_mul]
  have heq_in : (fun x : EuclidRn n ↦ ‖schrodingerKernel n lam f (u, u + r • x)‖ₑ ^ 2) =
      fun x ↦ ENNReal.ofReal ((r ^ n)⁻¹ ^ 2) *
        sliceFourierSq lam hf hsupp x (c2 • (u + Real.sqrt |lam| • x)) := by
    ext x
    rw [schrodingerKernel_eq_fourier lam hf hsupp u (u + r • x), eNorm_mul, mul_pow,
      sliceFourierSq_def]
    have hx_eq : r⁻¹ • (u + r • x - u) = x := by
      rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr_pos.ne', one_smul]
    have hξ_eq : c • (u + (u + r • x)) = c2 • (u + Real.sqrt |lam| • x) := by
      have h2c : 2 * c = c2 := by dsimp only [c, c2]; ring
      have h2s : r = 2 * Real.sqrt |lam| := rfl
      rw [show u + (u + r • x) = (2 : ℝ) • (u + Real.sqrt |lam| • x) by
        rw [smul_add, smul_smul, ← h2s, two_smul]; abel, smul_smul, mul_comm c 2, h2c]
    dsimp only [r, c] at hx_eq hξ_eq ⊢
    rw [hx_eq, hξ_eq]
    congr 1
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      ← ENNReal.ofReal_pow (by positivity)]
  rw [← htr, hinv, heq_in, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]

private lemma lintegral_sq_schrodingerKernel_step2 {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f)
    (x : EuclidRn n) :
    (∫⁻ u : EuclidRn n,
        sliceFourierSq lam hf hsupp x
          ((Real.sign lam * Real.sqrt |lam| / Real.pi) • (u + Real.sqrt |lam| • x)) ∂volume) =
      ENNReal.ofReal |((Real.sign lam * Real.sqrt |lam| / Real.pi) ^ n)⁻¹| *
        ENNReal.ofReal (∫ y : EuclidRn n, ‖tFourierSlice n lam f x y‖ ^ 2) := by
  let c2 : ℝ := Real.sign lam * Real.sqrt |lam| / Real.pi
  have hc2_ne : c2 ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hlam))) Real.pi_pos.ne'
    rcases lt_or_gt_of_ne hlam with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have htr := lintegral_add_right_eq_self (μ := (volume : Measure (EuclidRn n)))
    (fun u : EuclidRn n ↦ sliceFourierSq lam hf hsupp x (c2 • u)) (Real.sqrt |lam| • x)
  have hsc := lintegral_comp_smul_euclid n hc2_ne
    ((measurable_sliceFourierSq lam hf hsupp).comp
      ((measurable_const (a := x)).prodMk measurable_id))
  change (∫⁻ u : EuclidRn n, sliceFourierSq lam hf hsupp x (c2 • u) ∂volume) =
    ENNReal.ofReal |(c2 ^ n)⁻¹| *
      ∫⁻ v : EuclidRn n, sliceFourierSq lam hf hsupp x v ∂volume at hsc
  rw [htr, hsc]
  refine congrArg (ENNReal.ofReal |(c2 ^ n)⁻¹| * ·) ?_
  have hfourier_int : Integrable (fun ξ : EuclidRn n ↦
      ‖𝓕 (tFourierSliceSchwartz lam hf hsupp x : EuclidRn n → ℂ) ξ‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm
      (𝓕 (tFourierSliceSchwartz lam hf hsupp x)).continuous.aestronglyMeasurable).mp
      ((𝓕 (tFourierSliceSchwartz lam hf hsupp x)).memLp 2 volume)
  have hG_norm : (fun ξ : EuclidRn n ↦ sliceFourierSq lam hf hsupp x ξ) = fun ξ ↦
      ENNReal.ofReal (‖𝓕 (tFourierSliceSchwartz lam hf hsupp x : EuclidRn n → ℂ) ξ‖ ^ 2) :=
    funext fun ξ ↦ by
      rw [sliceFourierSq_def, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hG_norm, ← ofReal_integral_eq_lintegral_ofReal hfourier_int
      (ae_of_all _ fun _ ↦ sq_nonneg _),
    ← SchwartzMap.fourier_coe, SchwartzMap.integral_norm_sq_fourier]
  rfl

private lemma measurable_sliceFourierSq_comp {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (c₁ c₂ : ℝ) :
    Measurable (fun xu : EuclidRn n × EuclidRn n ↦
      sliceFourierSq lam hf hsupp xu.1 (c₁ • (xu.2 + c₂ • xu.1))) := by
  have hg : Continuous (fun xu : EuclidRn n × EuclidRn n ↦
      (xu.1, c₁ • (xu.2 + c₂ • xu.1))) :=
    continuous_fst.prodMk ((continuous_const (y := c₁)).smul
      (continuous_snd.add ((continuous_const (y := c₂)).smul continuous_fst)))
  have hcomp : (fun xu : EuclidRn n × EuclidRn n ↦
        sliceFourierSq lam hf hsupp xu.1 (c₁ • (xu.2 + c₂ • xu.1))) =
      fun xu ↦ ‖(fun p : EuclidRn n × EuclidRn n ↦
        𝓕 (tFourierSliceSchwartz lam hf hsupp p.1 : EuclidRn n → ℂ) p.2)
        (xu.1, c₁ • (xu.2 + c₂ • xu.1))‖ₑ ^ 2 :=
    funext fun xu ↦ sliceFourierSq_def lam hf hsupp xu.1 (c₁ • (xu.2 + c₂ • xu.1))
  rw [hcomp]
  exact ((continuous_fourier_tFourierSlice lam hf hsupp).comp hg).eNorm.measurable.pow_const 2

private lemma lintegral_sliceFourierSq_swap {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (c₁ c₂ : ℝ) :
    (∫⁻ a : EuclidRn n, ∫⁻ x : EuclidRn n,
        sliceFourierSq lam hf hsupp x (c₁ • (a + c₂ • x)) ∂volume) =
      ∫⁻ x : EuclidRn n, ∫⁻ a : EuclidRn n,
        sliceFourierSq lam hf hsupp x (c₁ • (a + c₂ • x)) ∂volume := by
  have hm := measurable_sliceFourierSq_comp lam hf hsupp c₁ c₂
  rw [← lintegral_prod_symm _ hm.aemeasurable, lintegral_prod _ hm.aemeasurable]

private lemma lintegral_sq_schrodingerKernel_eq {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (∫⁻ uv : EuclidRn n × EuclidRn n, ‖schrodingerKernel n lam f uv‖ₑ ^ 2 ∂(volume.prod volume)) =
      ENNReal.ofReal ((2 : ℝ)⁻¹ ^ n * Real.pi ^ n * (|lam| ^ n)⁻¹) *
        ∫⁻ x : EuclidRn n, ENNReal.ofReal (∫ y : EuclidRn n, ‖tFourierSlice n lam f x y‖ ^ 2) := by
  have hconst :
      ((2 * Real.sqrt |lam|) ^ n * ((2 * Real.sqrt |lam|) ^ n)⁻¹ ^ 2) *
          |((Real.sign lam * Real.sqrt |lam| / Real.pi) ^ n)⁻¹| =
        (2 : ℝ)⁻¹ ^ n * Real.pi ^ n * (|lam| ^ n)⁻¹ := by
    have hc2_abs : |((Real.sign lam * Real.sqrt |lam| / Real.pi) ^ n)⁻¹| =
        Real.pi ^ n * (Real.sqrt |lam| ^ n)⁻¹ := by
      rw [abs_inv, abs_pow, abs_sign_mul_sqrt_div_pi hlam, div_pow, inv_div, div_eq_mul_inv]
    have hr_pow : (2 * Real.sqrt |lam|) ^ n = (2 : ℝ) ^ n * Real.sqrt |lam| ^ n := by ring
    have hsq : Real.sqrt |lam| ^ n * Real.sqrt |lam| ^ n = |lam| ^ n := by
      rw [← mul_pow, Real.mul_self_sqrt (abs_nonneg lam)]
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    have hs : Real.sqrt |lam| ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
    rw [hc2_abs, hr_pow, ← hsq, inv_pow 2 n]
    field_simp [h2, hs]
  have hmeas_K : Measurable (fun uv : EuclidRn n × EuclidRn n ↦
      ‖schrodingerKernel n lam f uv‖ₑ ^ 2) :=
    (continuous_schrodingerKernel lam hf.continuous hsupp).eNorm.measurable.pow_const 2
  rw [lintegral_prod _ hmeas_K.aemeasurable,
    lintegral_congr (lintegral_sq_schrodingerKernel_step1 hlam hf hsupp hmeas_K),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_sliceFourierSq_swap lam hf hsupp (Real.sign lam * Real.sqrt |lam| / Real.pi)
      (Real.sqrt |lam|),
    lintegral_congr (lintegral_sq_schrodingerKernel_step2 hlam hf hsupp),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), hconst]

/-- `schrodingerKernel n lam f` belongs to `L^2(EuclidRn n × EuclidRn n)` for every `lam ≠ 0`. -/
theorem memLp_schrodingerKernel {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    MemLp (schrodingerKernel n lam f) 2
      ((volume : Measure (EuclidRn n)).prod (volume : Measure (EuclidRn n))) := by
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (continuous_schrodingerKernel lam hf.continuous hsupp).aestronglyMeasurable,
    ENNReal.toReal_ofNat, one_div]
  simp_rw [ENNReal.rpow_two]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  rw [lintegral_sq_schrodingerKernel_eq hlam hf hsupp]
  refine (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_).ne
  have hcont_y : Continuous (fun xy : EuclidRn n × EuclidRn n ↦
      ‖tFourierSlice n lam f xy.1 xy.2‖ ^ 2) :=
    ((contDiff_tFourierSlice lam hf hsupp).continuous.norm.pow 2)
  have hsupp_y : HasCompactSupport (fun xy : EuclidRn n × EuclidRn n ↦
      ‖tFourierSlice n lam f xy.1 xy.2‖ ^ 2) :=
    (hasCompactSupport_tFourierSlice_prod lam hsupp).norm.comp_left
      (g := fun r : ℝ ↦ r ^ 2) (by norm_num)
  obtain ⟨xy₀, hxy₀⟩ := hcont_y.exists_forall_ge_of_hasCompactSupport hsupp_y
  let Kx := (fun p : CRHeisenberg n ↦ horizRe p) '' tsupport f
  let Ky := (fun p : CRHeisenberg n ↦ horizIm p) '' tsupport f
  have hKx : IsCompact Kx := kernelXProj_isCompact hsupp
  have hKy : IsCompact Ky := kernelYProj_isCompact hsupp
  let M : ℝ := ‖tFourierSlice n lam f xy₀.1 xy₀.2‖ ^ 2 * (volume.real Ky)
  have hle : ∀ x : EuclidRn n,
      ENNReal.ofReal (∫ y : EuclidRn n, ‖tFourierSlice n lam f x y‖ ^ 2) ≤
        Kx.indicator (fun _ ↦ ENNReal.ofReal M) x := fun x ↦ by
    by_cases hx : x ∈ Kx
    · rw [Set.indicator_of_mem hx]
      refine ENNReal.ofReal_le_ofReal ?_
      have hset : (∫ y : EuclidRn n, ‖tFourierSlice n lam f x y‖ ^ 2) =
          ∫ y in Ky, ‖tFourierSlice n lam f x y‖ ^ 2 := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_).symm
        have h0 : tFourierSlice n lam f x y = 0 := by
          have h0' : ∀ t : ℝ, f ((hnSplitEquiv n).symm (x, y, t)) = 0 := fun t ↦ by
            by_contra hne
            exact hy ⟨_, subset_tsupport f hne, horizIm_hnSplit_symm x y t⟩
          simp only [tFourierSlice_def, h0', zero_mul, integral_zero]
        simp [h0]
      rw [hset]
      refine (setIntegral_mono_on ?_ (integrableOn_const hKy.measure_lt_top.ne)
        hKy.measurableSet fun y _ ↦ hxy₀ (x, y)).trans_eq ?_
      · exact ((hcont_y.comp
          (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hKy)
      · rw [setIntegral_const, smul_eq_mul, mul_comm]
    · have h0 : ∀ y : EuclidRn n, tFourierSlice n lam f x y = 0 := fun y ↦ by
        have h0' : ∀ t : ℝ, f ((hnSplitEquiv n).symm (x, y, t)) = 0 := fun t ↦ by
          by_contra hne
          exact hx ⟨_, subset_tsupport f hne, horizRe_hnSplit_symm x y t⟩
        simp only [tFourierSlice_def, h0', zero_mul, integral_zero]
      simp [h0, Set.indicator_of_notMem hx]
  calc ∫⁻ x : EuclidRn n, ENNReal.ofReal (∫ y : EuclidRn n, ‖tFourierSlice n lam f x y‖ ^ 2)
        ≤ ∫⁻ x : EuclidRn n, Kx.indicator (fun _ ↦ ENNReal.ofReal M) x := lintegral_mono hle
    _ = ENNReal.ofReal M * volume Kx :=
        lintegral_indicator_const hKx.measurableSet (ENNReal.ofReal M)
    _ < (⊤ : ℝ≥0∞) := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hKx.measure_lt_top

/-- `schrodingerKernel n lam f` packaged as an `Lp ℂ 2 (volume.prod volume)` element. -/
def schrodingerKernelLp {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    Lp ℂ 2 ((volume : Measure (EuclidRn n)).prod (volume : Measure (EuclidRn n))) :=
  (memLp_schrodingerKernel hlam hf hsupp).toLp (schrodingerKernel n lam f)

theorem coeFn_schrodingerKernelLp {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (schrodingerKernelLp hlam hf hsupp : EuclidRn n × EuclidRn n → ℂ) =ᵐ[volume.prod volume]
      schrodingerKernel n lam f :=
  MemLp.coeFn_toLp (memLp_schrodingerKernel hlam hf hsupp)

/-- Exact `L^2` norm squared formula for `schrodingerKernelLp`:
`|\lambda|^n \int |K_f^\lambda|^2 = 2^{-n} \pi^n \int_{x, y} |tFourierSlice n lam f x y|^2`. -/
theorem norm_sq_schrodingerKernel_eq {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    |lam| ^ n * ‖schrodingerKernelLp hlam hf hsupp‖ ^ 2 =
      (2 : ℝ)⁻¹ ^ n * Real.pi ^ n *
        ∫ xy : EuclidRn n × EuclidRn n, ‖tFourierSlice n lam f xy.1 xy.2‖ ^ 2 := by
  have hnorm : ‖schrodingerKernelLp hlam hf hsupp‖ ^ 2 =
      (∫⁻ uv : EuclidRn n × EuclidRn n,
        ‖schrodingerKernel n lam f uv‖ₑ ^ 2 ∂(volume.prod volume)).toReal := by
    rw [schrodingerKernelLp, Lp.norm_toLp,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        (continuous_schrodingerKernel lam hf.continuous hsupp).aestronglyMeasurable,
      ENNReal.toReal_ofNat, one_div]
    simp_rw [ENNReal.rpow_two]
    rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg]
    norm_num
  have hxy_int : Integrable (fun xy : EuclidRn n × EuclidRn n ↦
      ‖tFourierSlice n lam f xy.1 xy.2‖ ^ 2)
      ((volume : Measure (EuclidRn n)).prod (volume : Measure (EuclidRn n))) := by
    rw [← Measure.volume_eq_prod]
    have hs := hasCompactSupport_tFourierSlice_prod lam hsupp
    exact (((contDiff_tFourierSlice lam hf hsupp).continuous.norm.mul
      (contDiff_tFourierSlice lam hf hsupp).continuous.norm).integrable_of_hasCompactSupport
      hs.norm.mul_right).congr (.of_forall fun xy ↦ by simp [sq])
  have hxy_fubini : (∫⁻ x : EuclidRn n,
      ENNReal.ofReal (∫ y : EuclidRn n, ‖tFourierSlice n lam f x y‖ ^ 2)) =
      ENNReal.ofReal (∫ xy : EuclidRn n × EuclidRn n, ‖tFourierSlice n lam f xy.1 xy.2‖ ^ 2) := by
    rw [Measure.volume_eq_prod, integral_prod _ hxy_int,
      ofReal_integral_eq_lintegral_ofReal hxy_int.integral_prod_left
        (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  rw [hnorm, lintegral_sq_schrodingerKernel_eq hlam hf hsupp, hxy_fubini,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
  have hlam_ne : |lam| ^ n ≠ 0 := pow_ne_zero n (abs_ne_zero.mpr hlam)
  field_simp [hlam_ne]

/-- Exact identification of `integratedSchrodinger` with `hilbertSchmidtIntegralCLM` on
`schrodingerKernelLp`. -/
theorem integratedSchrodinger_eq_hilbertSchmidtIntegralCLM {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    integratedSchrodinger n lam f =
      hilbertSchmidtIntegralCLM (schrodingerKernelLp hlam hf hsupp) := by
  refine HilbertBasis.ext_inner_apply (hermitePiBasis n) (hermitePiBasis n) fun a b ↦ ?_
  set φ : 𝓢(EuclidRn n, ℂ) := hermitePiSchwartz n b
  set ψ : SchrodingerHilbert n := hermitePiBasis n a
  rw [hermitePiBasis_eq_toLp n b, inner_integratedSchrodinger_toLp lam hf hsupp φ ψ,
    inner_hilbertSchmidtIntegralCLM_right]
  have hR_int : Integrable (fun uv : EuclidRn n × EuclidRn n ↦
      starRingEnd ℂ ((ψ : EuclidRn n → ℂ) uv.1) *
        (schrodingerKernelLp hlam hf hsupp : EuclidRn n × EuclidRn n → ℂ) uv *
        ((φ.toLp 2 (volume : Measure (EuclidRn n)) : EuclidRn n → ℂ) uv.2))
      ((volume : Measure (EuclidRn n)).prod volume) :=
    integrable_conj_mul_kernel_mul (schrodingerKernelLp hlam hf hsupp) (φ.toLp 2 volume) ψ
  have hae_K : (fun uv : EuclidRn n × EuclidRn n ↦
      starRingEnd ℂ ((ψ : EuclidRn n → ℂ) uv.1) *
        (schrodingerKernelLp hlam hf hsupp : EuclidRn n × EuclidRn n → ℂ) uv *
        ((φ.toLp 2 (volume : Measure (EuclidRn n)) : EuclidRn n → ℂ) uv.2)) =ᵐ[volume.prod volume]
      fun uv ↦ starRingEnd ℂ ((ψ : EuclidRn n → ℂ) uv.1) *
        schrodingerKernel n lam f uv * (φ : EuclidRn n → ℂ) uv.2 := by
    filter_upwards [coeFn_schrodingerKernelLp hlam hf hsupp,
      Measure.quasiMeasurePreserving_snd.ae_eq_comp
        (φ.coeFn_toLp 2 (volume : Measure (EuclidRn n)))] with uv hK hφ
    dsimp only [Function.comp_apply] at hφ ⊢
    rw [hK, hφ]
  have hR_int2 : Integrable (fun uv : EuclidRn n × EuclidRn n ↦
      starRingEnd ℂ ((ψ : EuclidRn n → ℂ) uv.1) *
        schrodingerKernel n lam f uv * (φ : EuclidRn n → ℂ) uv.2)
      ((volume : Measure (EuclidRn n)).prod volume) :=
    hR_int.congr hae_K
  have hR_eq : (∫ uv : EuclidRn n × EuclidRn n,
      starRingEnd ℂ ((ψ : EuclidRn n → ℂ) uv.1) *
        (schrodingerKernelLp hlam hf hsupp : EuclidRn n × EuclidRn n → ℂ) uv *
        ((φ.toLp 2 (volume : Measure (EuclidRn n)) : EuclidRn n → ℂ) uv.2)
        ∂(volume.prod volume)) =
      ∫ u : EuclidRn n, starRingEnd ℂ ((ψ : EuclidRn n → ℂ) u) *
        ∫ v : EuclidRn n, schrodingerKernel n lam f (u, v) * (φ : EuclidRn n → ℂ) v := by
    rw [integral_congr_ae hae_K, integral_prod _ hR_int2]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun v ↦ by ring)
  rw [hR_eq]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  dsimp only
  congr 1
  let e_sp : CRHeisenberg n ≃ᵐ EuclidRn n × EuclidRn n × ℝ := (hnSplitEquiv n).toMeasurableEquiv
  have hmp_sp :
      MeasurePreserving e_sp.symm volume (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    (measurePreserving_hnSplitEquiv n).symm e_sp
  have he_sp : ∀ xyz, e_sp.symm xyz = (hnSplitEquiv n).symm xyz := fun _ ↦ rfl
  let F : EuclidRn n → (EuclidRn n × ℝ) → ℂ := fun x yt ↦
    f ((hnSplitEquiv n).symm (x, yt.1, yt.2)) *
      schrodingerRepFun n lam ((hnSplitEquiv n).symm (x, yt.1, yt.2)) (φ : EuclidRn n → ℂ) u
  have hpull : (∫ p : CRHeisenberg n,
        f p * schrodingerRepFun n lam p (φ : EuclidRn n → ℂ) u
          ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ∫ p : EuclidRn n × (EuclidRn n × ℝ), F p.1 p.2 ∂volume := by
    rw [← hmp_sp.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.comp_apply, F]
    rw [he_sp]
  have hF_form : ∀ x : EuclidRn n, ∀ yt : EuclidRn n × ℝ,
      F x yt = f ((hnSplitEquiv n).symm (x, yt.1, yt.2)) *
        Complex.exp (Complex.I * ((lam * yt.2 -
          2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u yt.1 -
          2 * lam * inner ℝ x yt.1 : ℝ) : ℂ)) *
        (φ : EuclidRn n → ℂ) (u + (2 * Real.sqrt |lam|) • x) := fun x yt ↦ by
    dsimp only [F]
    rw [schrodingerRepFun_def, horizRe_hnSplit_symm, horizIm_hnSplit_symm, vert_hnSplit_symm]
    ring
  have hF_cont : Continuous (Function.uncurry F) := by
    have heq : Function.uncurry F = fun p : EuclidRn n × (EuclidRn n × ℝ) ↦
        f ((hnSplitEquiv n).symm (p.1, p.2.1, p.2.2)) *
          Complex.exp (Complex.I * ((lam * p.2.2 -
            2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u p.2.1 -
            2 * lam * inner ℝ p.1 p.2.1 : ℝ) : ℂ)) *
          (φ : EuclidRn n → ℂ) (u + (2 * Real.sqrt |lam|) • p.1) := by
      ext ⟨x, yt⟩; exact hF_form x yt
    rw [heq]
    have hf' : Continuous (fun p : EuclidRn n × (EuclidRn n × ℝ) ↦
        f ((hnSplitEquiv n).symm (p.1, p.2.1, p.2.2))) :=
      hf.continuous.comp ((hnSplitEquiv n).symm.continuous.comp
        (continuous_fst.prodMk (continuous_snd.fst.prodMk continuous_snd.snd)))
    have hexp' : Continuous (fun p : EuclidRn n × (EuclidRn n × ℝ) ↦
        Complex.exp (Complex.I * ((lam * p.2.2 -
          2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u p.2.1 -
          2 * lam * inner ℝ p.1 p.2.1 : ℝ) : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul continuous_snd.snd).sub
          (continuous_const.mul (continuous_const.inner continuous_snd.fst))).sub
          (continuous_const.mul (continuous_fst.inner continuous_snd.fst)))))
    have hφ' : Continuous (fun p : EuclidRn n × (EuclidRn n × ℝ) ↦
        (φ : EuclidRn n → ℂ) (u + (2 * Real.sqrt |lam|) • p.1)) :=
      φ.continuous.comp (continuous_const.add
        ((continuous_const (y := 2 * Real.sqrt |lam|)).smul continuous_fst))
    exact (hf'.mul hexp').mul hφ'
  have hF_supp : HasCompactSupport (Function.uncurry F) := by
    refine HasCompactSupport.intro
      ((kernelXProj_isCompact hsupp).prod (isCompact_kernelYtProj hsupp)) fun p hp ↦ ?_
    have hf0 : f ((hnSplitEquiv n).symm (p.1, p.2.1, p.2.2)) = 0 := by
      by_contra hne
      exact hp ⟨⟨_, subset_tsupport f hne, horizRe_hnSplit_symm p.1 p.2.1 p.2.2⟩,
        kernelYtProj_mem_of_ne_zero hsupp hne⟩
    dsimp only [Function.uncurry, F]
    rw [hf0, zero_mul]
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (EuclidRn n)).prod (volume : Measure (EuclidRn n × ℝ))) := by
    rw [← Measure.volume_eq_prod]
    exact hF_cont.integrable_of_hasCompactSupport hF_supp
  let r : ℝ := 2 * Real.sqrt |lam|
  have hr_pos : 0 < r := by positivity
  let G : EuclidRn n → ℂ := fun x ↦ ∫ yt : EuclidRn n × ℝ, F x yt
  have hG_sc : (∫ x : EuclidRn n, G x) =
      ((((r ^ n)⁻¹ : ℝ) : ℂ)) * ∫ v : EuclidRn n, G (r⁻¹ • (v - u)) := by
    have hinv :=
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (EuclidRn n)) G hr_pos.le
    rw [finrank_euclideanSpace_fin] at hinv
    have hshift : (∫ v : EuclidRn n, G (r⁻¹ • (v - u))) = ∫ w : EuclidRn n, G (r⁻¹ • w) := by
      have hs := integral_add_right_eq_self (μ := (volume : Measure (EuclidRn n)))
        (fun w : EuclidRn n ↦ G (r⁻¹ • w)) (-u)
      simpa only [sub_eq_add_neg] using hs
    rw [hshift, hinv, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_pos hr_pos n).ne', Complex.ofReal_one, one_mul]
  rw [hpull, Measure.volume_eq_prod]
  change (∫ z : EuclidRn n × (EuclidRn n × ℝ), Function.uncurry F z ∂volume.prod volume) = _
  rw [integral_prod _ hF_int]
  change (∫ x : EuclidRn n, G x) = _
  rw [hG_sc, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only [G]
  rw [schrodingerKernel_def, mul_right_comm _ _ (φ v), mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun yt ↦ ?_)
  rw [hF_form]
  have hu_eq : u + r • (r⁻¹ • (v - u)) = v := by
    rw [smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, add_sub_cancel]
  have harg : lam * yt.2 - 2 * Real.sign lam * Real.sqrt |lam| * inner ℝ u yt.1 -
      2 * lam * inner ℝ (r⁻¹ • (v - u)) yt.1 =
      lam * yt.2 - Real.sign lam * Real.sqrt |lam| * inner ℝ (u + v) yt.1 := by
    have hcoeff : 2 * lam * r⁻¹ = Real.sign lam * Real.sqrt |lam| := by
      have hlam_eq : lam = Real.sign lam * (Real.sqrt |lam| * Real.sqrt |lam|) := by
        rw [Real.mul_self_sqrt (abs_nonneg lam)]
        rcases lt_or_gt_of_ne hlam with h | h
        · rw [Real.sign_of_neg h, abs_of_neg h]; ring
        · rw [Real.sign_of_pos h, abs_of_pos h]; ring
      dsimp only [r]
      nth_rw 1 [hlam_eq]
      have hs_ne : Real.sqrt |lam| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
      field_simp [hs_ne]
    rw [real_inner_smul_left, inner_sub_left, inner_add_left,
      show 2 * lam * (r⁻¹ * (inner ℝ v yt.1 - inner ℝ u yt.1)) =
        (2 * lam * r⁻¹) * (inner ℝ v yt.1 - inner ℝ u yt.1) by ring, hcoeff]
    ring
  rw [show u + (2 * Real.sqrt |lam|) • (r⁻¹ • (v - u)) = v from hu_eq, harg]
  dsimp only [r]
  ring

/-- `integratedSchrodinger n lam f` is Hilbert–Schmidt whenever `lam ≠ 0` and `f ∈ C_c^\infty`. -/
theorem isHilbertSchmidt_integratedSchrodinger {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (integratedSchrodinger n lam f).IsHilbertSchmidt := by
  rw [integratedSchrodinger_eq_hilbertSchmidtIntegralCLM hlam hf hsupp]
  exact PaperLib.MeasureTheory.isHilbertSchmidt_hilbertSchmidtIntegralCLM _

/-- Exact Hilbert–Schmidt norm squared of `integratedSchrodinger n lam f`. -/
theorem hilbertSchmidtNorm_sq_integratedSchrodinger {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    |lam| ^ n * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 =
      (2 : ℝ)⁻¹ ^ n * Real.pi ^ n *
        ∫ xy : EuclidRn n × EuclidRn n, ‖tFourierSlice n lam f xy.1 xy.2‖ ^ 2 := by
  rw [integratedSchrodinger_eq_hilbertSchmidtIntegralCLM hlam hf hsupp,
    PaperLib.MeasureTheory.hilbertSchmidtNorm_hilbertSchmidtIntegralCLM,
    norm_sq_schrodingerKernel_eq hlam hf hsupp]

private lemma hilbertSchmidtNorm_smul_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (c : ℂ) (T : H →L[ℂ] H) :
    (c • T).hilbertSchmidtNorm = ‖c‖ * T.hilbertSchmidtNorm := by
  obtain ⟨_, b, -⟩ := exists_hilbertBasis ℂ H
  have hE : (c • T).hilbertSchmidtEnergy b = ‖c‖ₑ ^ 2 * T.hilbertSchmidtEnergy b := by
    rw [ContinuousLinearMap.hilbertSchmidtEnergy_def, ContinuousLinearMap.hilbertSchmidtEnergy_def,
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [smul_apply, eNorm_smul, mul_pow]
  rw [ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b,
    ContinuousLinearMap.hilbertSchmidtNorm_eq_sqrt _ b, hE, ENNReal.toReal_mul,
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg c), ENNReal.toReal_ofReal (sq_nonneg _),
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]

/-- Rapid `|\lambda|` decay of the Hilbert–Schmidt norm of `integratedSchrodinger n lam f`:
for every `k : ℕ`, `|\lambda|^{n + 2k} \|\Pi_\lambda(f)\|_{HS}^2` is uniformly bounded over
all `lam ≠ 0`. -/
theorem exists_bound_lam_pow_hilbertSchmidtNorm_sq {n : ℕ} (k : ℕ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {lam : ℝ}, lam ≠ 0 →
      |lam| ^ (n + 2 * k) * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 ≤ C := by
  let g : CRHeisenberg n → ℂ := ((-pdoT n) ^ k).apply f
  have hg : IsSmoothHn n g := LeftInvariantPDO.isSmoothHn_apply _ hf
  have hgsupp : HasCompactSupport g := hasCompactSupport_apply_pdo _ hf hsupp
  obtain ⟨p₀, hp₀⟩ := hg.continuous.norm.exists_forall_ge_of_hasCompactSupport hgsupp.norm
  let M : ℝ := ‖g p₀‖
  let Kt : Set ℝ := (fun p : CRHeisenberg n ↦ p.vert) '' tsupport g
  let Kxy : Set (EuclidRn n × EuclidRn n) :=
    ((fun p : CRHeisenberg n ↦ horizRe p) '' tsupport g) ×ˢ
      ((fun p : CRHeisenberg n ↦ horizIm p) '' tsupport g)
  have hKt : IsCompact Kt := kernelTProj_isCompact hgsupp
  have hKxy : IsCompact Kxy := (kernelXProj_isCompact hgsupp).prod (kernelYProj_isCompact hgsupp)
  let B : ℝ := M * volume.real Kt
  let C : ℝ := (2 : ℝ)⁻¹ ^ n * Real.pi ^ n * (B ^ 2 * volume.real Kxy)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun {lam} hlam ↦ ?_⟩
  have hpow : (integratedSchrodinger n lam g).hilbertSchmidtNorm =
      |lam| ^ k * (integratedSchrodinger n lam f).hilbertSchmidtNorm := by
    rw [integratedSchrodinger_pdoT_pow lam k hf hsupp, hilbertSchmidtNorm_smul_eq,
      norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have hsq : |lam| ^ (n + 2 * k) * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 =
      |lam| ^ n * (integratedSchrodinger n lam g).hilbertSchmidtNorm ^ 2 := by
    rw [hpow, mul_pow, ← pow_mul |lam| k 2, mul_comm k 2, pow_add]
    ring
  rw [hsq, hilbertSchmidtNorm_sq_integratedSchrodinger hlam hg hgsupp]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hslice_le : ∀ x y : EuclidRn n, ‖tFourierSlice n lam g x y‖ ≤ B := fun x y ↦ by
    rw [tFourierSlice_def]
    have hset : (∫ t : ℝ, g ((hnSplitEquiv n).symm (x, y, t)) *
          Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))) =
        ∫ t in Kt, g ((hnSplitEquiv n).symm (x, y, t)) *
          Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
      have h0 : g ((hnSplitEquiv n).symm (x, y, t)) = 0 := by
        by_contra hne
        exact ht ⟨_, subset_tsupport g hne, vert_hnSplit_symm x y t⟩
      rw [h0, zero_mul]
    rw [hset]
    have hnorm_le : ∀ t ∈ Kt, ‖g ((hnSplitEquiv n).symm (x, y, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ))‖ ≤ M := fun t _ ↦ by
      rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hp₀ _
    exact norm_setIntegral_le_of_norm_le_const hKt.measure_lt_top hnorm_le
  have hint_sq : IntegrableOn (fun xy : EuclidRn n × EuclidRn n ↦
      ‖tFourierSlice n lam g xy.1 xy.2‖ ^ 2) Kxy volume :=
    ((contDiff_tFourierSlice lam hg hgsupp).continuous.norm.pow 2).continuousOn.integrableOn_compact
      hKxy
  have hset_xy : (∫ xy : EuclidRn n × EuclidRn n, ‖tFourierSlice n lam g xy.1 xy.2‖ ^ 2) =
      ∫ xy in Kxy, ‖tFourierSlice n lam g xy.1 xy.2‖ ^ 2 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun xy hxy ↦ ?_).symm
    have h0 : tFourierSlice n lam g xy.1 xy.2 = 0 := by
      have ht0 : ∀ t : ℝ, g ((hnSplitEquiv n).symm (xy.1, xy.2, t)) = 0 := fun t ↦ by
        by_contra hne
        exact hxy ⟨⟨_, subset_tsupport g hne, horizRe_hnSplit_symm xy.1 xy.2 t⟩,
          ⟨_, subset_tsupport g hne, horizIm_hnSplit_symm xy.1 xy.2 t⟩⟩
      simp only [tFourierSlice_def, ht0, zero_mul, integral_zero]
    simp [h0]
  rw [hset_xy]
  refine (setIntegral_mono_on hint_sq (integrableOn_const hKxy.measure_lt_top.ne)
    hKxy.measurableSet fun xy _ ↦ sq_le_sq' (by
      linarith [norm_nonneg (tFourierSlice n lam g xy.1 xy.2), hslice_le xy.1 xy.2])
    (hslice_le xy.1 xy.2)).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

end SchrodingerKernel

end Papers.arxiv_2512_11806

end
