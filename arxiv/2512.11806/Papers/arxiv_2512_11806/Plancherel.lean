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

public import Papers.arxiv_2512_11806.PlancherelKernel
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.BrislawnTrace

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Trace-Class Property, Heisenberg Inversion Formula, and Plancherel Theorem

This module proves that the integrated Schrödinger operator $\Pi_\lambda(f)$ is trace class for
every $f \in C_c^\infty(\mathbb{H}_n)$ and $\lambda \neq 0$, evaluates its canonical operator
trace via Brislawn's continuous-kernel diagonal formula against an explicit symmetric box
$D'$-sequence on $\mathbb{R}^n$, deduces the exact Heisenberg Fourier inversion formula
$$f(g) = \frac{2^{n-1}}{\pi^{n+1}} \int_{\mathbb{R}^*} \mathrm{tr}(\pi_\lambda(g)^{-1}
\Pi_\lambda(f))\,|\lambda|^n\,d\lambda,$$
and establishes the Heisenberg Plancherel and Parseval theorems with $c_n = 2^{n-1}/\pi^{n+1}$
(expressed uniformly for all $n \ge 0$ as $2^n / (2\pi^{n+1})$).

## Main declarations

- `symmBoxDPrimeSequence`: explicit symmetric box $D'$-sequence on
  `Multiplicative (EuclidRn n)`.
- `mem_traceClass_integratedSchrodinger`, `operatorTrace_integratedSchrodinger`,
  `operatorTrace_integratedSchrodinger_eq`: trace-class membership and exact diagonal trace of
  `integratedSchrodinger n lam f`.
- `plancherelConst`, `heisenberg_inversion_at_one`, `heisenberg_inversion`,
  `heisenberg_inversion_groupFourierTransform`: exact Heisenberg inversion formula at `1` and at
  arbitrary `g : CRHeisenberg n`.
- `hasCompactSupport_haarConv`, `isSmoothHn_haarConv`: closure of $C_c^\infty(\mathbb{H}_n)$ under
  Haar convolution.
- `heisenberg_plancherel`, `heisenberg_parseval`,
  `heisenberg_plancherel_groupFourierTransform`: Heisenberg Plancherel and Parseval theorems.

## Source correspondence

- `Invariant_DOP_Hn.tex` §3 (`arXiv:2512.11806`, L200–L255).
-/

noncomputable section

open Complex Filter Function MeasureTheory Set TopologicalSpace InnerProductSpace
open scoped ENNReal NNReal Real Topology ComplexConjugate SchwartzMap FourierTransform
open scoped Pointwise ContDiff

public section

namespace Papers.arxiv_2512_11806

/-! ### 1. Trace-Class Property and Brislawn Diagonal Trace -/

section TraceClassAndDiagonal

private lemma isHilbertSchmidt_zero_dim
    (T : SchrodingerHilbert 0 →L[ℂ] SchrodingerHilbert 0) : T.IsHilbertSchmidt := by
  rw [ContinuousLinearMap.isHilbertSchmidt_iff_hilbertSchmidtEnergy_ne_top _ (hermitePiBasis 0),
    ContinuousLinearMap.hilbertSchmidtEnergy_def, tsum_fintype]
  exact ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.pow_ne_top eNorm_ne_top

/-- `integratedSchrodinger n lam f` belongs to the trace-class ideal for all `n : ℕ`, `lam ≠ 0`,
and `f ∈ C_c^\infty(\mathbb{H}_n)`. -/
theorem mem_traceClass_integratedSchrodinger {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    integratedSchrodinger n lam f ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge
        (SchrodingerHilbert n) (SchrodingerHilbert n)).finiteSubmodule := by
  by_cases hn : n = 0
  · subst hn
    have hid : (ContinuousLinearMap.id ℂ (SchrodingerHilbert 0)).IsHilbertSchmidt :=
      isHilbertSchmidt_zero_dim _
    have hT : (integratedSchrodinger 0 lam f).IsHilbertSchmidt :=
      isHilbertSchmidt_zero_dim _
    rw [show integratedSchrodinger 0 lam f =
        (ContinuousLinearMap.id ℂ (SchrodingerHilbert 0)).comp (integratedSchrodinger 0 lam f)
      from (ContinuousLinearMap.id_comp _).symm]
    exact hid.comp_mem_traceClass hT
  · have : NeZero n := ⟨hn⟩
    have hfac := integratedSchrodinger_eq_comp_invLaplacianPowOp n hlam
      (Nat.lt_succ_self n) hf hsupp
    set A := integratedSchrodinger n lam (((-heisenbergLaplacian n) ^ (n + 1)).apply f)
    set c : ℂ := (((|lam| ^ (n + 1) : ℝ)⁻¹ : ℝ) : ℂ)
    have hrew : integratedSchrodinger n lam f =
        (c • A).comp (invLaplacianPowOp n (Real.sign lam) (n + 1)) := by
      rw [hfac]
      ext v
      simp [ContinuousLinearMap.comp_apply]
    have hinv_lt : (invLaplacianPowOp n (Real.sign lam) (n + 1)).nuclearENorm < (⊤ : ℝ≥0∞) := by
      simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass] using
        invLaplacianPowOp_mem_traceClass n (Real.sign lam) (n + 1) (Nat.lt_succ_self n)
    rw [hrew]
    exact ContinuousLinearMap.comp_left_mem_traceClass_of_nuclearENorm_lt_top hinv_lt (c • A)

theorem nuclearENorm_integratedSchrodinger_ne_top {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (integratedSchrodinger n lam f).nuclearENorm ≠ (⊤ : ℝ≥0∞) := by
  have hmem := mem_traceClass_integratedSchrodinger hlam hf hsupp
  simpa [TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply,
    TauCeti.OperatorIdealFamily.gauge_traceClass, lt_top_iff_ne_top] using hmem

private def boxSet (n : ℕ) (r : ℝ) : Set (EuclidRn n) :=
  {x : EuclidRn n | ∀ j : Fin n, x j ∈ Icc (-r) r}

private lemma measurableSet_boxSet (n : ℕ) (r : ℝ) : MeasurableSet (boxSet n r) := by
  have heq : boxSet n r =
      ⋂ j : Fin n, (fun x : EuclidRn n ↦ x j) ⁻¹' Icc (-r) r := by
    ext x; simp [boxSet]
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable

private lemma volume_boxSet (n : ℕ) (r : ℝ) :
    (volume : Measure (EuclidRn n)) (boxSet n r) = (ENNReal.ofReal (2 * r)) ^ n := by
  let e := PiLp.volume_preserving_toLp (ι := Fin n)
  have hpre : (WithLp.toLp 2) ⁻¹' (boxSet n r) =
      Set.univ.pi (fun _ : Fin n ↦ Icc (-r) r) := by
    ext x; simp [boxSet, Pi.le_def, forall_and]
  have heq : (volume : Measure (EuclidRn n)) (boxSet n r) =
      (Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) ((WithLp.toLp 2) ⁻¹' (boxSet n r)) := by
    rw [← e.measure_preimage (measurableSet_boxSet n r).nullMeasurableSet]
    rfl
  rw [heq, hpre, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.volume_Icc]
  congr 2
  linarith

/-- Explicit symmetric box `DPrimeSequence` on `Multiplicative (EuclidRn n)` with respect to
Lebesgue volume. -/
def symmBoxDPrimeSequence (n : ℕ) :
    DPrimeSequence (Multiplicative (EuclidRn n)) (volume : Measure (EuclidRn n)) where
  sets k := (boxSet n (1 / (k + 1 : ℝ)) : Set (EuclidRn n))
  measurableSet_sets k := measurableSet_boxSet n (1 / (k + 1 : ℝ))
  antitone_sets k l hkl x hx j := by
    have hk : (0 : ℝ) < k + 1 := by positivity
    have hl : (k : ℝ) + 1 ≤ l + 1 := by exact_mod_cast Nat.add_le_add_right hkl 1
    have hle := one_div_le_one_div_of_le hk hl
    exact Icc_subset_Icc (neg_le_neg hle) hle (hx j)
  measure_pos k := by
    change 0 < (volume : Measure (EuclidRn n)) (boxSet n (1 / (k + 1 : ℝ)))
    rw [volume_boxSet n]
    exact pos_iff_ne_zero.mpr (pow_ne_zero n (ENNReal.ofReal_pos.mpr (by positivity)).ne')
  measure_ne_top k := by
    change (volume : Measure (EuclidRn n)) (boxSet n (1 / (k + 1 : ℝ))) ≠ ⊤
    rw [volume_boxSet n]
    exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  doublingConst := (2 : ℝ) ^ n
  doublingConst_pos := by positivity
  measure_mul_inv_le k := by
    let r : ℝ := 1 / (k + 1 : ℝ)
    let B : Set (Multiplicative (EuclidRn n)) := (boxSet n r : Set (EuclidRn n))
    have hsub : (B * B⁻¹ : Set (EuclidRn n)) ⊆ boxSet n (2 * r) := by
      rintro z ⟨a, ha, b, hb, rfl⟩ j
      have ha' : Multiplicative.toAdd a ∈ boxSet n r := ha
      have hb' : Multiplicative.toAdd b⁻¹ ∈ boxSet n r := hb
      have hbj : Multiplicative.toAdd b j = -(Multiplicative.toAdd b⁻¹ j) := by
        change Multiplicative.toAdd b j = -(-(Multiplicative.toAdd b j))
        ring
      have hzj : Multiplicative.toAdd (a * b) j =
          Multiplicative.toAdd a j + Multiplicative.toAdd b j := rfl
      change Multiplicative.toAdd (a * b) j ∈ Icc (-(2 * r)) (2 * r)
      rw [hzj, hbj]
      exact ⟨by linarith [(ha' j).1, (hb' j).2], by linarith [(ha' j).2, (hb' j).1]⟩
    have hle : (volume : Measure (EuclidRn n)) (B * B⁻¹ : Set (EuclidRn n)) ≤
        (volume : Measure (EuclidRn n)) (boxSet n (2 * r)) :=
      measure_mono (μ := (volume : Measure (EuclidRn n)))
        (s := (B * B⁻¹ : Set (EuclidRn n))) (t := boxSet n (2 * r)) hsub
    change (volume : Measure (EuclidRn n)) (B * B⁻¹ : Set (EuclidRn n)) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n) * (volume : Measure (EuclidRn n)) (boxSet n r)
    refine hle.trans_eq ?_
    rw [volume_boxSet n, volume_boxSet n,
      ENNReal.ofReal_pow (by norm_num), ← mul_pow,
      ← ENNReal.ofReal_mul (by norm_num)]
  eventually_subset_nhds_one V hV := by
    have hV0 : V ∈ 𝓝 (0 : EuclidRn n) := hV
    obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhds_iff.mp hV0
    have hpos : 0 < ε / (Real.sqrt n + 1) := by positivity
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    refine ⟨k, fun x hx ↦ hε_sub ?_⟩
    let x' : EuclidRn n := Multiplicative.toAdd x
    change x' ∈ Metric.ball (0 : EuclidRn n) ε
    have hx' : x' ∈ boxSet n (1 / (k + 1 : ℝ)) := hx
    rw [Metric.mem_ball, dist_zero_right]
    have hsq : ‖x'‖ ^ 2 ≤ n * (1 / (k + 1 : ℝ)) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      calc ∑ j : Fin n, ‖x' j‖ ^ 2
          ≤ ∑ _ : Fin n, (1 / (k + 1 : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs]
            exact sq_le_sq' (hx' j).1 (hx' j).2
        _ = n * (1 / (k + 1 : ℝ)) ^ 2 := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hnorm : ‖x'‖ ≤ Real.sqrt n * (1 / (k + 1 : ℝ)) := by
      have hsq' : ‖x'‖ ^ 2 ≤ (Real.sqrt n * (1 / (k + 1 : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        exact hsq
      have h1 := Real.sqrt_le_sqrt hsq'
      rwa [Real.sqrt_sq (norm_nonneg x'),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg n) (by positivity))] at h1
    have hlt : Real.sqrt n * (1 / (k + 1 : ℝ)) < ε := by
      have hk1 : (1 / (k + 1 : ℝ)) * (Real.sqrt n + 1) < ε := by
        rw [← lt_div_iff₀ (by positivity : 0 < Real.sqrt n + 1)]
        simpa [one_div] using hk
      nlinarith [show (0 : ℝ) ≤ 1 / (k + 1 : ℝ) by positivity]
    exact hnorm.trans_lt hlt

/-- Brislawn diagonal trace formula for `integratedSchrodinger n lam f`:
`\mathrm{tr}(\Pi_\lambda(f)) = \int_{\mathbb{R}^n} K_f^\lambda(u, u)\,du`. -/
theorem operatorTrace_integratedSchrodinger {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (integratedSchrodinger n lam f).operatorTrace =
      ∫ u : EuclidRn n, schrodingerKernel n lam f (u, u) := by
  have hfc : IsFiniteMeasureOnCompacts (α := Multiplicative (EuclidRn n))
      (volume : Measure (EuclidRn n)) :=
    TauCeti.instIsFiniteMeasureOnCompactsMultiplicative (volume : Measure (EuclidRn n))
  have hloc : IsLocallyFiniteMeasure (α := Multiplicative (EuclidRn n))
      (volume : Measure (EuclidRn n)) :=
    @MeasureTheory.isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
      (Multiplicative (EuclidRn n)) _ _ _ _ hfc
  have hT : (integratedSchrodinger n lam f).nuclearENorm ≠ (⊤ : ℝ≥0∞) :=
    nuclearENorm_integratedSchrodinger_ne_top hlam hf hsupp
  have hK : hilbertSchmidtIntegralCLM (schrodingerKernelLp hlam hf hsupp) =
      integratedSchrodinger n lam f :=
    (integratedSchrodinger_eq_hilbertSchmidtIntegralCLM hlam hf hsupp).symm
  have hk_cont : Continuous (schrodingerKernel n lam f :
      Multiplicative (EuclidRn n) × Multiplicative (EuclidRn n) → ℂ) :=
    continuous_schrodingerKernel lam hf.continuous hsupp
  have hk_ae : (schrodingerKernelLp hlam hf hsupp :
      Multiplicative (EuclidRn n) × Multiplicative (EuclidRn n) → ℂ) =ᵐ[volume.prod volume]
      schrodingerKernel n lam f :=
    coeFn_schrodingerKernelLp hlam hf hsupp
  exact @MeasureTheory.operatorTrace_eq_integral_diag_of_continuous_kernel
    (Multiplicative (EuclidRn n)) _ _ _ _ _ _ _ (volume : Measure (EuclidRn n)) hloc
    (TauCeti.instIsMulLeftInvariantMultiplicative (volume : Measure (EuclidRn n)))
    (symmBoxDPrimeSequence n) _ hT _ hK _ hk_cont hk_ae

end TraceClassAndDiagonal

/-! ### 2. Exact Diagonal Trace Formula and Heisenberg Inversion -/

section HeisenbergInversion

private lemma integral_comp_smul_euclid {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {c : ℝ} (hc : c ≠ 0) {g : E → ℂ} (hg : Continuous g) :
    ∫ x : E, g (c • x) = |(c ^ Module.finrank ℝ E)⁻¹| • ∫ y : E, g y := by
  have hm : Measurable (fun x : E ↦ c • x) := (continuous_const_smul c).measurable
  have hmp := Measure.map_addHaar_smul (volume : Measure E) hc
  calc ∫ x : E, g (c • x)
      = ∫ y : E, g y ∂Measure.map (fun x : E ↦ c • x) volume :=
        (integral_map hm.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y : E, g y ∂(ENNReal.ofReal |(c ^ Module.finrank ℝ E)⁻¹| • volume) := by rw [hmp]
    _ = |(c ^ Module.finrank ℝ E)⁻¹| • ∫ y : E, g y := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma integral_fourier_schwartz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (φ : 𝓢(V, ℂ)) :
    ∫ ξ : V, 𝓕 (φ : V → ℂ) ξ = φ 0 := by
  have hinv := congrArg (fun ψ : 𝓢(V, ℂ) ↦ ψ 0)
    (FourierTransform.fourierInv_fourier_eq (E := 𝓢(V, ℂ)) (F := 𝓢(V, ℂ)) φ)
  rw [← hinv, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul]
  rfl

/-- Exact diagonal trace evaluation:
`\int_{\mathbb{R}^n} K_f^\lambda(u, u)\,du = (\pi/2)^n |\lambda|^{-n} \int_{\mathbb{R}}
f(0, 0, t) e^{i\lambda t}\,dt`. -/
theorem integral_diag_schrodingerKernel {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (∫ u : EuclidRn n, schrodingerKernel n lam f (u, u)) =
      (((Real.pi / 2 : ℝ) ^ n * (|lam| ^ n)⁻¹ : ℝ) : ℂ) *
        ∫ t : ℝ, f ((hnSplitEquiv n).symm (0, 0, t)) *
          Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) := by
  let ψ : 𝓢(EuclidRn n, ℂ) := tFourierSliceSchwartz lam hf hsupp 0
  let Fψ : 𝓢(EuclidRn n, ℂ) := 𝓕 ψ
  let c : ℝ := Real.sign lam * Real.sqrt |lam| / Real.pi
  have hc_ne : c ≠ 0 := by
    refine div_ne_zero (mul_ne_zero ?_ (Real.sqrt_ne_zero'.mpr (abs_pos.mpr hlam)))
      Real.pi_pos.ne'
    rcases lt_or_gt_of_ne hlam with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hfun : (fun u : EuclidRn n ↦ schrodingerKernel n lam f (u, u)) =
      fun u ↦ ((((2 * Real.sqrt |lam|) ^ n)⁻¹ : ℝ) : ℂ) * (Fψ : EuclidRn n → ℂ) (c • u) := by
    ext u
    rw [schrodingerKernel_eq_fourier lam hf hsupp u u, sub_self, smul_zero]
    have hcu : (Real.sign lam * Real.sqrt |lam| / (2 * Real.pi)) • (u + u) = c • u := by
      rw [← two_smul ℝ u, smul_smul]
      congr 1
      dsimp only [c]
      ring
    rw [hcu]
    change _ = _ * (Fψ : EuclidRn n → ℂ) (c • u)
    rw [show (Fψ : EuclidRn n → ℂ) (c • u) = 𝓕 (ψ : EuclidRn n → ℂ) (c • u) from
      congrFun (SchwartzMap.fourier_coe ψ) (c • u)]
  rw [hfun, integral_const_mul,
    integral_comp_smul_euclid hc_ne Fψ.continuous, finrank_euclideanSpace_fin,
    Complex.real_smul, show (Fψ : EuclidRn n → ℂ) = 𝓕 (ψ : EuclidRn n → ℂ) from
      SchwartzMap.fourier_coe ψ,
    integral_fourier_schwartz ψ]
  have hψ0 : ψ 0 =
      ∫ t : ℝ, f ((hnSplitEquiv n).symm (0, 0, t)) *
        Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) := by
    simp [ψ, tFourierSliceSchwartz_apply, tFourierSlice_def]
  rw [hψ0, ← mul_assoc, ← Complex.ofReal_mul]
  congr 2
  have hsgn : |Real.sign lam| = 1 := by
    rcases lt_or_gt_of_ne hlam with h | h <;> simp [Real.sign_of_neg, Real.sign_of_pos, h]
  have hc_abs : |(c ^ n)⁻¹| = Real.pi ^ n * (Real.sqrt |lam| ^ n)⁻¹ := by
    dsimp only [c]
    rw [abs_inv, abs_pow, abs_div, abs_mul, hsgn, one_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos Real.pi_pos, div_pow, inv_div,
      div_eq_mul_inv]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hs : Real.sqrt |lam| ^ n ≠ 0 := pow_ne_zero n (Real.sqrt_pos.mpr (abs_pos.mpr hlam)).ne'
  have hsq : Real.sqrt |lam| ^ n * Real.sqrt |lam| ^ n = |lam| ^ n := by
    rw [← mul_pow, Real.mul_self_sqrt (abs_nonneg lam)]
  rw [hc_abs, mul_pow, ← hsq, div_pow]
  field_simp [h2, hs]

/-- Exact closed formula for `(integratedSchrodinger n lam f).operatorTrace` (`lam ≠ 0`,
`f ∈ C_c^\infty(\mathbb{H}_n)`). -/
theorem operatorTrace_integratedSchrodinger_eq {n : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (integratedSchrodinger n lam f).operatorTrace =
      (((Real.pi / 2 : ℝ) ^ n * (|lam| ^ n)⁻¹ : ℝ) : ℂ) *
        ∫ t : ℝ, f ((hnSplitEquiv n).symm (0, 0, t)) *
          Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) :=
  (operatorTrace_integratedSchrodinger hlam hf hsupp).trans
    (integral_diag_schrodingerKernel hlam hf hsupp)

/-- Exact Heisenberg Plancherel and inversion constant `c_n = 2^{n - 1} / \pi^{n + 1}` for
`n \ge 1` (and `1 / (2\pi)` for `n = 0`), defined uniformly for all `n : ℕ` as
`2^n / (2 \pi^{n + 1})`. -/
def plancherelConst (n : ℕ) : ℝ := (2 : ℝ) ^ n / (2 * Real.pi ^ (n + 1))

private lemma plancherelConst_def_aux (n : ℕ) :
    plancherelConst n = (2 : ℝ) ^ n / (2 * Real.pi ^ (n + 1)) := rfl

theorem plancherelConst_def (n : ℕ) :
    plancherelConst n = (2 : ℝ) ^ n / (2 * Real.pi ^ (n + 1)) :=
  plancherelConst_def_aux n

theorem plancherelConst_pos (n : ℕ) : 0 < plancherelConst n := by
  rw [plancherelConst_def]
  positivity

theorem plancherelConst_eq_pos (n : ℕ) [NeZero n] :
    plancherelConst n = (2 : ℝ) ^ (n - 1) / Real.pi ^ (n + 1) := by
  rw [plancherelConst_def]
  have hn : 1 ≤ n := NeZero.pos n
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    calc (2 : ℝ) ^ n = (2 : ℝ) ^ (1 + (n - 1)) := by rw [Nat.add_sub_cancel' hn]
      _ = 2 * (2 : ℝ) ^ (n - 1) := by rw [pow_add, pow_one]
  rw [hpow]
  field_simp

theorem plancherelConst_zero : plancherelConst 0 = 1 / (2 * Real.pi) := by
  simp [plancherelConst_def]

private def vertSliceSchwartz {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (hsupp : HasCompactSupport f) : 𝓢(ℝ, ℂ) :=
  let g : ℝ → ℂ := fun t ↦ f ((hnSplitEquiv n).symm (0, 0, t))
  have hg_cd : ContDiff ℝ (⊤ : ℕ∞) g :=
    ((isSmoothHn_iff_hnSplit f).mp hf).comp
      (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
  have hg_supp : HasCompactSupport g := by
    refine HasCompactSupport.intro
      (hsupp.image CRHeisenberg.continuous_vert) fun t ht ↦ ?_
    have h0 : f ((hnSplitEquiv n).symm (0, 0, t)) = 0 := by
      by_contra hne
      refine ht ⟨(hnSplitEquiv n).symm (0, 0, t), subset_tsupport f hne, ?_⟩
      have h := (hnSplitEquiv_apply ((hnSplitEquiv n).symm (0, 0, t))).symm.trans
        ((hnSplitEquiv n).apply_symm_apply (0, 0, t))
      exact congrArg (Prod.snd ∘ Prod.snd) h
    exact h0
  hg_supp.toSchwartzMap hg_cd

private lemma vertSliceSchwartz_apply {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (hsupp : HasCompactSupport f) (t : ℝ) :
    vertSliceSchwartz hf hsupp t = f ((hnSplitEquiv n).symm (0, 0, t)) := rfl

private lemma trace_lam_pow_ae_eq {n : ℕ} {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f)
    (hsupp : HasCompactSupport f) :
    (fun lam : ℝ ↦
        ((|lam| ^ n : ℝ) : ℂ) * (integratedSchrodinger n lam f).operatorTrace) =ᵐ[volume]
      fun lam : ℝ ↦
        ((Real.pi / 2 : ℝ) ^ n : ℂ) *
          ((𝓕 (vertSliceSchwartz hf hsupp) : 𝓢(ℝ, ℂ)) : ℝ → ℂ) (-lam / (2 * Real.pi)) := by
  have hne0 : ∀ᵐ lam : ℝ ∂volume, lam ≠ 0 :=
    compl_mem_ae_iff.mpr (measure_singleton 0)
  refine hne0.mono fun lam hlam ↦ ?_
  dsimp only
  rw [operatorTrace_integratedSchrodinger_eq hlam hf hsupp, ← mul_assoc,
    mul_comm _ (((Real.pi / 2 : ℝ) ^ n * (|lam| ^ n)⁻¹ : ℝ) : ℂ),
    ← Complex.ofReal_mul]
  have hlam_ne : |lam| ^ n ≠ 0 := pow_ne_zero n (abs_ne_zero.mpr hlam)
  have hcoeff : ((Real.pi / 2 : ℝ) ^ n * (|lam| ^ n)⁻¹) * |lam| ^ n = (Real.pi / 2 : ℝ) ^ n := by
    field_simp [hlam_ne]
  rw [hcoeff]
  congr 1
  · rw [Complex.ofReal_pow]
  change _ = 𝓕 (vertSliceSchwartz hf hsupp : ℝ → ℂ) (-lam / (2 * Real.pi))
  rw [Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [vertSliceSchwartz_apply, mul_comm (f _), smul_eq_mul]
  congr 2
  have hi : inner ℝ t (-lam / (2 * Real.pi)) = (-lam / (2 * Real.pi)) * t := rfl
  rw [hi]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  push_cast
  field_simp [hpi]

/-- Integrability of `lam ↦ |lam|^n * tr(Π_λ(f))` over `ℝ` for `f ∈ C_c^\infty(\mathbb{H}_n)`. -/
theorem integrable_lam_pow_operatorTrace {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    Integrable (fun lam : ℝ ↦
      ((|lam| ^ n : ℝ) : ℂ) * (integratedSchrodinger n lam f).operatorTrace) volume := by
  let g : 𝓢(ℝ, ℂ) := 𝓕 (vertSliceSchwartz hf hsupp)
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hg_int : Integrable (fun lam : ℝ ↦ (g : ℝ → ℂ) (c • lam)) volume := by
    have hmp := Measure.map_addHaar_smul (volume : Measure ℝ) hc_ne
    have hm : Measurable (fun lam : ℝ ↦ c • lam) := (continuous_const_smul c).measurable
    change Integrable ((g : ℝ → ℂ) ∘ fun lam : ℝ ↦ c • lam) volume
    rw [← integrable_map_measure g.continuous.aestronglyMeasurable hm.aemeasurable, hmp]
    exact g.integrable.smul_measure ENNReal.ofReal_lt_top.ne
  have hcomp_eq : (fun lam : ℝ ↦ ((Real.pi / 2 : ℝ) ^ n : ℂ) * (g : ℝ → ℂ) (c • lam)) =
      fun lam : ℝ ↦ ((Real.pi / 2 : ℝ) ^ n : ℂ) * (g : ℝ → ℂ) (-lam / (2 * Real.pi)) := by
    ext lam
    congr 2
    dsimp only [c, smul_eq_mul]
    ring
  have hint := hg_int.const_mul (((Real.pi / 2 : ℝ) ^ n : ℂ))
  rw [hcomp_eq] at hint
  exact hint.congr (trace_lam_pow_ae_eq hf hsupp).symm

/-- **Heisenberg Fourier Inversion Formula at `1`**:
$$f(1) = c_n \int_{\mathbb{R}} |\lambda|^n\,\mathrm{tr}(\Pi_\lambda(f))\,d\lambda$$
for every $f \in C_c^\infty(\mathbb{H}_n)$. -/
theorem heisenberg_inversion_at_one {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    f 1 = ((plancherelConst n : ℝ) : ℂ) *
      ∫ lam : ℝ, ((|lam| ^ n : ℝ) : ℂ) * (integratedSchrodinger n lam f).operatorTrace := by
  let ψ : 𝓢(ℝ, ℂ) := vertSliceSchwartz hf hsupp
  let Fψ : 𝓢(ℝ, ℂ) := 𝓕 ψ
  let c : ℝ := -(2 * Real.pi)⁻¹
  have hc_ne : c ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hae := trace_lam_pow_ae_eq hf hsupp
  have hrew : (fun lam : ℝ ↦ ((Real.pi / 2 : ℝ) ^ n : ℂ) *
        (Fψ : ℝ → ℂ) (-lam / (2 * Real.pi))) =
      fun lam ↦ ((Real.pi / 2 : ℝ) ^ n : ℂ) * (Fψ : ℝ → ℂ) (c • lam) := by
    ext lam; congr 2; dsimp only [c, smul_eq_mul]; ring
  rw [integral_congr_ae hae, hrew, integral_const_mul,
    integral_comp_smul_euclid hc_ne Fψ.continuous]
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, pow_one, Complex.real_smul,
    show (Fψ : ℝ → ℂ) = 𝓕 (ψ : ℝ → ℂ) from SchwartzMap.fourier_coe ψ,
    integral_fourier_schwartz ψ, vertSliceSchwartz_apply]
  have h1 : (hnSplitEquiv n).symm (0, 0, 0) = (1 : CRHeisenberg n) := by
    rw [hnSplitEquiv_symm_apply]
    ext j <;> simp [Complex.ext_iff]
  have hc_abs : |c⁻¹| = 2 * Real.pi := by
    dsimp only [c]
    rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
  have hconst : plancherelConst n * ((Real.pi / 2) ^ n * |c⁻¹|) = 1 := by
    rw [hc_abs, plancherelConst_def]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [pow_succ, div_pow]
    field_simp [hpi]
  rw [h1, ← Complex.ofReal_pow, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, mul_assoc (plancherelConst n), hconst, Complex.ofReal_one, one_mul]

private lemma integratedSchrodinger_leftTranslate {n : ℕ} (lam : ℝ) (g : CRHeisenberg n)
    {f : CRHeisenberg n → ℂ} (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    integratedSchrodinger n lam (fun x ↦ f (g * x)) =
      (schrodingerRep n lam g⁻¹).comp (integratedSchrodinger n lam f) := by
  have hf_int := integrable_of_isSmoothHn_hasCompactSupport hf hsupp
  have hfg_sm : IsSmoothHn n (fun x ↦ f (g * x)) := hf.comp_mul_left g
  have hfg_supp : HasCompactSupport (fun x ↦ f (g * x)) :=
    hsupp.comp_homeomorph (Homeomorph.mulLeft g)
  have hfg_int := integrable_of_isSmoothHn_hasCompactSupport hfg_sm hfg_supp
  ext1 v
  rw [ContinuousLinearMap.comp_apply,
    integratedSchrodinger_apply lam hfg_int,
    integratedSchrodinger_apply lam hf_int]
  have hint : Integrable (fun x : CRHeisenberg n ↦ f x • schrodingerRep n lam x v)
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    (hf.continuous.smul ((isStronglyContinuousUnitary_schrodingerRep n lam).continuous_apply v)
      ).integrable_of_hasCompactSupport hsupp.smul_right
  have hL := integral_mul_left_eq_self (μ := HomogeneousGroup.haarMeasure (CRHeisenberg n))
    (fun x ↦ f x • schrodingerRep n lam x v) g
  rw [← hL, ← (schrodingerRep n lam g⁻¹).integral_comp_comm]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [map_smul]
    congr 1
    change schrodingerRep n lam x v = (schrodingerRep n lam g⁻¹ * schrodingerRep n lam (g * x)) v
    rw [← map_mul, inv_mul_cancel_left]
  · have hmp_L : MeasurePreserving (fun x : CRHeisenberg n ↦ g * x)
        (HomogeneousGroup.haarMeasure (CRHeisenberg n))
        (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
      MeasureTheory.measurePreserving_mul_left (HomogeneousGroup.haarMeasure (CRHeisenberg n)) g
    exact (hmp_L.integrable_comp_emb
      (Homeomorph.mulLeft g).toMeasurableEquiv.measurableEmbedding).mpr hint

private lemma integratedSchrodinger_flipHn_eq {n : ℕ} (lam : ℝ) {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    integratedSchrodinger n lam (flipHn f) =
      HomogeneousGroup.groupFourierTransform (schrodingerRep n lam) f := by
  have hf_int := integrable_of_isSmoothHn_hasCompactSupport hf hsupp
  ext1 v
  rw [integratedSchrodinger_apply lam (integrable_flipHn hf_int),
    HomogeneousGroup.groupFourierTransform_apply
      (isStronglyContinuousUnitary_schrodingerRep n lam) hf_int]
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv
  have hcomp : (fun x : CRHeisenberg n ↦ flipHn f x • schrodingerRep n lam x v) =
      (fun g : CRHeisenberg n ↦ f g • schrodingerRep n lam g⁻¹ v) ∘ e :=
    funext fun x ↦ by simp [e, flipHn_apply]
  rw [hcomp]
  exact (measurePreserving_inv_haarMeasure n).integral_comp' (f := e)
    (fun g : CRHeisenberg n ↦ f g • schrodingerRep n lam g⁻¹ v)

/-- **Heisenberg Fourier Inversion Formula** (`Invariant_DOP_Hn.tex`, `L200–255`):
$$f(g) = \frac{2^{n-1}}{\pi^{n+1}} \int_{\mathbb{R}} |\lambda|^n\,
\mathrm{tr}(\pi_\lambda(g)^{-1}\,\Pi_\lambda(f))\,d\lambda$$
for all $f \in C_c^\infty(\mathbb{H}_n)$ and $g \in \mathbb{H}_n$. -/
theorem heisenberg_inversion {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (g : CRHeisenberg n) :
    f g = ((plancherelConst n : ℝ) : ℂ) *
      ∫ lam : ℝ, ((|lam| ^ n : ℝ) : ℂ) *
        ((schrodingerRep n lam g⁻¹).comp (integratedSchrodinger n lam f)).operatorTrace := by
  let f_g : CRHeisenberg n → ℂ := fun x ↦ f (g * x)
  have hf_g_sm : IsSmoothHn n f_g := hf.comp_mul_left g
  have hf_g_supp : HasCompactSupport f_g := hsupp.comp_homeomorph (Homeomorph.mulLeft g)
  have h1 := heisenberg_inversion_at_one hf_g_sm hf_g_supp
  have hfg1 : f_g 1 = f g := by simp [f_g]
  rw [hfg1] at h1
  refine h1.trans ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
  dsimp only [f_g]
  rw [integratedSchrodinger_leftTranslate lam g hf hsupp]

/-- Group-Fourier-transform version of the Heisenberg inversion formula (`f g` via
`HomogeneousGroup.groupFourierTransform (schrodingerRep n lam) f`). -/
theorem heisenberg_inversion_groupFourierTransform {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) (g : CRHeisenberg n) :
    f g = ((plancherelConst n : ℝ) : ℂ) *
      ∫ lam : ℝ, ((|lam| ^ n : ℝ) : ℂ) *
        ((schrodingerRep n lam g).comp
          (HomogeneousGroup.groupFourierTransform (schrodingerRep n lam) f)).operatorTrace := by
  have hflip := heisenberg_inversion (isSmoothHn_flipHn hf) (hasCompactSupport_flipHn hsupp) g⁻¹
  rw [flipHn_apply, inv_inv] at hflip
  refine hflip.trans ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
  dsimp only
  rw [integratedSchrodinger_flipHn_eq lam hf hsupp]

end HeisenbergInversion

/-! ### 3. Convolution Smoothness, Plancherel, and Parseval -/

section HeisenbergPlancherel

/-- Compact-support closure under Haar convolution on `CRHeisenberg n`. -/
theorem hasCompactSupport_haarConv {n : ℕ} {f g : CRHeisenberg n → ℂ}
    (hf : HasCompactSupport f) (hg : HasCompactSupport g) :
    HasCompactSupport (HomogeneousGroup.haarConv f g) := by
  let K : Set (CRHeisenberg n) :=
    (fun p : CRHeisenberg n × CRHeisenberg n ↦ p.1 * p.2) '' (tsupport f ×ˢ tsupport g)
  have hK : IsCompact K := (hf.prod hg).image continuous_mul
  refine HasCompactSupport.intro hK fun x hx ↦ ?_
  rw [HomogeneousGroup.haarConv_def]
  have h0 : ∀ y : CRHeisenberg n, f y • g (y⁻¹ * x) = 0 := fun y ↦ by
    by_cases hy : y ∈ tsupport f
    · have hyx : y⁻¹ * x ∉ tsupport g := fun hmem ↦
        hx ⟨(y, y⁻¹ * x), ⟨hy, hmem⟩, mul_inv_cancel_left y x⟩
      rw [image_eq_zero_of_notMem_tsupport hyx, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
  simp only [h0, integral_zero]

private lemma coord_mul_inv_euclidCoords {n : ℕ}
    (z w : EuclideanSpace ℝ (Fin (2 * n + 1))) (i : Fin (2 * n + 1)) :
    CRHeisenberg.euclidCoords n
        (((CRHeisenberg.euclidCoords n).symm z)⁻¹ * (CRHeisenberg.euclidCoords n).symm w) i =
      match (CRHeisenberg.coordIdxEquiv n).symm i with
      | Sum.inl (Sum.inl j) => w (xIdx j) - z (xIdx j)
      | Sum.inl (Sum.inr j) => w (yIdx j) - z (yIdx j)
      | Sum.inr () => w (tIdx n) - z (tIdx n) +
          2 * ∑ j : Fin n, (w (yIdx j) * z (xIdx j) - w (xIdx j) * z (yIdx j)) := by
  set pz := (CRHeisenberg.euclidCoords n).symm z
  set pw := (CRHeisenberg.euclidCoords n).symm w
  have hz_eq : CRHeisenberg.euclidCoords n pz = z :=
    (CRHeisenberg.euclidCoords n).apply_symm_apply z
  have hw_eq : CRHeisenberg.euclidCoords n pw = w :=
    (CRHeisenberg.euclidCoords n).apply_symm_apply w
  have hpx : ∀ j, (pz.horiz j).re = z (xIdx j) := fun j ↦ by
    have h := xCoord_euclidCoords j pz; rw [hz_eq] at h; exact h.symm
  have hpy : ∀ j, (pz.horiz j).im = z (yIdx j) := fun j ↦ by
    have h := yCoord_euclidCoords j pz; rw [hz_eq] at h; exact h.symm
  have hpt : pz.vert = z (tIdx n) := by
    have h := tCoord_euclidCoords pz; rw [hz_eq] at h; exact h.symm
  have hqx : ∀ j, (pw.horiz j).re = w (xIdx j) := fun j ↦ by
    have h := xCoord_euclidCoords j pw; rw [hw_eq] at h; exact h.symm
  have hqy : ∀ j, (pw.horiz j).im = w (yIdx j) := fun j ↦ by
    have h := yCoord_euclidCoords j pw; rw [hw_eq] at h; exact h.symm
  have hqt : pw.vert = w (tIdx n) := by
    have h := tCoord_euclidCoords pw; rw [hw_eq] at h; exact h.symm
  rw [CRHeisenberg.euclidCoords_apply]
  rcases h : (CRHeisenberg.coordIdxEquiv n).symm i with (j | j) | ⟨⟩
  · have hi' : i = xIdx j := (Equiv.symm_apply_eq (CRHeisenberg.coordIdxEquiv n)).mp h
    subst hi'
    change CRHeisenberg.coords n (pz⁻¹ * pw) (xIdx j) = _
    rw [show xIdx j = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inl j)) from rfl,
      CRHeisenberg.coords_re, CRHeisenberg.mul_horiz, PiLp.add_apply, CRHeisenberg.inv_horiz,
      PiLp.neg_apply, Complex.add_re, Complex.neg_re, hpx, hqx]
    ring
  · have hi' : i = yIdx j := (Equiv.symm_apply_eq (CRHeisenberg.coordIdxEquiv n)).mp h
    subst hi'
    change CRHeisenberg.coords n (pz⁻¹ * pw) (yIdx j) = _
    rw [show yIdx j = CRHeisenberg.coordIdxEquiv n (Sum.inl (Sum.inr j)) from rfl,
      CRHeisenberg.coords_im, CRHeisenberg.mul_horiz, PiLp.add_apply, CRHeisenberg.inv_horiz,
      PiLp.neg_apply, Complex.add_im, Complex.neg_im, hpy, hqy]
    ring
  · have hi' : i = tIdx n := (Equiv.symm_apply_eq (CRHeisenberg.coordIdxEquiv n)).mp h
    subst hi'
    change CRHeisenberg.coords n (pz⁻¹ * pw) (tIdx n) = _
    rw [show tIdx n = CRHeisenberg.coordIdxEquiv n (Sum.inr ()) from rfl,
      CRHeisenberg.coords_vert, CRHeisenberg.mul_vert, CRHeisenberg.inv_vert,
      CRHeisenberg.inv_horiz, PiLp.inner_apply]
    simp only [PiLp.neg_apply, RCLike.inner_apply, Complex.im_sum, hpt, hqt]
    have hsum_eq : (∑ j : Fin n, (-pz.horiz.ofLp j * starRingEnd ℂ (pw.horiz.ofLp j)).im) =
        ∑ j : Fin n, (w (yIdx j) * z (xIdx j) - w (xIdx j) * z (yIdx j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [neg_mul, Complex.neg_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        hpx, hpy, hqx, hqy]
      ring
    rw [hsum_eq, show CRHeisenberg.coordIdxEquiv n (Sum.inr ()) = tIdx n from rfl]
    ring

/-- Smoothness closure under Haar convolution on `CRHeisenberg n` when both factors are in
$C_c^\infty(\mathbb{H}_n)$. -/
theorem isSmoothHn_haarConv {n : ℕ} {f g : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hf_supp : HasCompactSupport f) (hg : IsSmoothHn n g) :
    IsSmoothHn n (HomogeneousGroup.haarConv f g) := by
  rw [isSmoothHn_iff]
  let K₀ : Set (EuclideanSpace ℝ (Fin (2 * n + 1))) :=
    (CRHeisenberg.euclidCoords n) '' tsupport f
  have hK₀ : IsCompact K₀ := hf_supp.image (CRHeisenberg.euclidCoords n).continuous
  let e_m : EuclideanSpace ℝ (Fin (2 * n + 1)) ≃ᵐ CRHeisenberg n :=
    (CRHeisenberg.euclidCoords n).symm.toMeasurableEquiv
  have hmp : MeasurePreserving e_m
      (volume : Measure (EuclideanSpace ℝ (Fin (2 * n + 1))))
      (HomogeneousGroup.haarMeasure (CRHeisenberg n)) :=
    ⟨(CRHeisenberg.euclidCoords n).symm.continuous.measurable,
      CRHeisenberg.map_euclidCoords_symm_volume n⟩
  have he_m : ∀ z, e_m z = (CRHeisenberg.euclidCoords n).symm z := fun _ ↦ rfl
  let mulC : EuclideanSpace ℝ (Fin (2 * n + 1)) × EuclideanSpace ℝ (Fin (2 * n + 1)) →
      EuclideanSpace ℝ (Fin (2 * n + 1)) :=
    fun wz ↦ CRHeisenberg.euclidCoords n
      (((CRHeisenberg.euclidCoords n).symm wz.2)⁻¹ * (CRHeisenberg.euclidCoords n).symm wz.1)
  have hmulC_cd : ContDiff ℝ (⊤ : ℕ∞) mulC := by
    let toPi : (Fin (2 * n + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * n + 1)) :=
      (WithLp.linearEquiv 2 ℝ (Fin (2 * n + 1) → ℝ)).symm.toContinuousLinearEquiv
        |>.toContinuousLinearMap
    have hcomp : mulC = toPi ∘ fun wz i ↦ mulC wz i := by
      ext wz i; rfl
    rw [hcomp]
    refine (toPi.contDiff.of_le le_top).comp (contDiff_pi.mpr fun i ↦ ?_)
    have heq : (fun wz : EuclideanSpace ℝ (Fin (2 * n + 1)) ×
          EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ mulC wz i) =
        fun wz ↦ match (CRHeisenberg.coordIdxEquiv n).symm i with
        | Sum.inl (Sum.inl j) => wz.1 (xIdx j) - wz.2 (xIdx j)
        | Sum.inl (Sum.inr j) => wz.1 (yIdx j) - wz.2 (yIdx j)
        | Sum.inr () => wz.1 (tIdx n) - wz.2 (tIdx n) +
            2 * ∑ j : Fin n, (wz.1 (yIdx j) * wz.2 (xIdx j) - wz.1 (xIdx j) * wz.2 (yIdx j)) :=
      funext fun wz ↦ coord_mul_inv_euclidCoords wz.2 wz.1 i
    rw [heq]
    have hproj1 : ∀ k : Fin (2 * n + 1), ContDiff ℝ (⊤ : ℕ∞)
        (fun wz : EuclideanSpace ℝ (Fin (2 * n + 1)) ×
          EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ wz.1 k) := fun k ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top).comp contDiff_fst
    have hproj2 : ∀ k : Fin (2 * n + 1), ContDiff ℝ (⊤ : ℕ∞)
        (fun wz : EuclideanSpace ℝ (Fin (2 * n + 1)) ×
          EuclideanSpace ℝ (Fin (2 * n + 1)) ↦ wz.2 k) := fun k ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.of_le le_top).comp contDiff_snd
    rcases (CRHeisenberg.coordIdxEquiv n).symm i with (j | j) | ⟨⟩
    · exact (hproj1 (xIdx j)).sub (hproj2 (xIdx j))
    · exact (hproj1 (yIdx j)).sub (hproj2 (yIdx j))
    · refine ((hproj1 (tIdx n)).sub (hproj2 (tIdx n))).add (contDiff_const.mul ?_)
      exact ContDiff.sum fun j _ ↦
        ((hproj1 (yIdx j)).mul (hproj2 (xIdx j))).sub ((hproj1 (xIdx j)).mul (hproj2 (yIdx j)))
  let F : EuclideanSpace ℝ (Fin (2 * n + 1)) × EuclideanSpace ℝ (Fin (2 * n + 1)) → ℂ :=
    fun wz ↦ coordPull f wz.2 * coordPull g (mulC wz)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
    (hf.comp contDiff_snd).mul (hg.comp hmulC_cd)
  have heq : (HomogeneousGroup.haarConv f g) ∘ (CRHeisenberg.euclidCoords n).symm =
      fun w ↦ ∫ z in K₀, F (w, z) ∂volume := by
    ext w
    rw [Function.comp_apply, HomogeneousGroup.haarConv_def,
      ← hmp.integral_comp' (fun y ↦ f y • g (y⁻¹ * (CRHeisenberg.euclidCoords n).symm w))]
    have hpt :
        (fun z : EuclideanSpace ℝ (Fin (2 * n + 1)) ↦
          (fun y ↦ f y • g (y⁻¹ * (CRHeisenberg.euclidCoords n).symm w)) (e_m z)) =
          fun z ↦ F (w, z) := by
      ext z
      dsimp only [F, mulC]
      rw [he_m, smul_eq_mul, coordPull_apply, coordPull_apply,
        (CRHeisenberg.euclidCoords n).symm_apply_apply]
    rw [hpt]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz ↦ ?_).symm
    have hz' : (CRHeisenberg.euclidCoords n).symm z ∉ tsupport f := fun hmem ↦
      hz ⟨_, hmem, (CRHeisenberg.euclidCoords n).apply_symm_apply z⟩
    dsimp only [F]
    rw [coordPull_apply, image_eq_zero_of_notMem_tsupport hz', zero_mul]
  rw [heq]
  exact ContDiff.parametric_integral hK₀ Subset.rfl hK₀.measure_lt_top.ne hF_cd

private lemma haarConv_starFlipHn_apply_one {n : ℕ} (f g : CRHeisenberg n → ℂ) :
    HomogeneousGroup.haarConv (starFlipHn f) g 1 =
      ∫ p : CRHeisenberg n, starRingEnd ℂ (f p) * g p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
  rw [HomogeneousGroup.haarConv_def]
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv
  have hcomp : (fun y : CRHeisenberg n ↦ starFlipHn f y • g (y⁻¹ * 1)) =
      (fun p : CRHeisenberg n ↦ starRingEnd ℂ (f p) * g p) ∘ e := by
    ext y
    simp [e, starFlipHn_apply, smul_eq_mul]
  rw [hcomp]
  exact (measurePreserving_inv_haarMeasure n).integral_comp' (f := e)
    (fun p : CRHeisenberg n ↦ starRingEnd ℂ (f p) * g p)

/-- **Heisenberg Parseval Identity**:
$$\int_{\mathbb{H}_n} \overline{f(p)}\,g(p)\,dp = \frac{2^{n-1}}{\pi^{n+1}} \int_{\mathbb{R}}
|\lambda|^n \langle \Pi_\lambda(f), \Pi_\lambda(g) \rangle_{\mathrm{HS}}\,d\lambda$$
for all $f, g \in C_c^\infty(\mathbb{H}_n)$. -/
theorem heisenberg_parseval {n : ℕ} {f g : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hf_supp : HasCompactSupport f)
    (hg : IsSmoothHn n g) (hg_supp : HasCompactSupport g) :
    (∫ p : CRHeisenberg n, starRingEnd ℂ (f p) * g p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ((plancherelConst n : ℝ) : ℂ) *
        ∫ lam : ℝ, ((|lam| ^ n : ℝ) : ℂ) *
          (integratedSchrodinger n lam f).hilbertSchmidtInner
            (integratedSchrodinger n lam g) := by
  let F := HomogeneousGroup.haarConv (starFlipHn f) g
  have hF_sm : IsSmoothHn n F :=
    isSmoothHn_haarConv (isSmoothHn_starFlipHn hf) (hasCompactSupport_starFlipHn hf_supp) hg
  have hF_supp : HasCompactSupport F :=
    hasCompactSupport_haarConv (hasCompactSupport_starFlipHn hf_supp) hg_supp
  have hinv := heisenberg_inversion_at_one hF_sm hF_supp
  dsimp only [F] at hinv
  rw [haarConv_starFlipHn_apply_one] at hinv
  refine hinv.trans ?_
  congr 1
  refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
  dsimp only
  have hf_int := integrable_of_isSmoothHn_hasCompactSupport hf hf_supp
  have hsf_int := integrable_starFlipHn hf_int
  have hg_int := integrable_of_isSmoothHn_hasCompactSupport hg hg_supp
  rw [integratedSchrodinger_haarConv lam hsf_int hg_int,
    ← adjoint_integratedSchrodinger lam hf_int,
    ContinuousLinearMap.operatorTrace_adjoint_comp]

/-- Integrability of `lam ↦ |lam|^n * ‖Π_λ(f)‖_{HS}^2` over `ℝ` for
$f \in C_c^\infty(\mathbb{H}_n)$. -/
theorem integrable_lam_pow_hilbertSchmidtNorm_sq {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    Integrable (fun lam : ℝ ↦
      |lam| ^ n * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2) volume := by
  let F := HomogeneousGroup.haarConv (starFlipHn f) f
  have hF_sm : IsSmoothHn n F :=
    isSmoothHn_haarConv (isSmoothHn_starFlipHn hf) (hasCompactSupport_starFlipHn hsupp) hf
  have hF_supp : HasCompactSupport F :=
    hasCompactSupport_haarConv (hasCompactSupport_starFlipHn hsupp) hsupp
  have hintC := integrable_lam_pow_operatorTrace hF_sm hF_supp
  have hf_int := integrable_of_isSmoothHn_hasCompactSupport hf hsupp
  have hsf_int := integrable_starFlipHn hf_int
  have hrew : (fun lam : ℝ ↦
      ((|lam| ^ n : ℝ) : ℂ) * (integratedSchrodinger n lam F).operatorTrace) =
      fun lam : ℝ ↦
        ((|lam| ^ n * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 : ℝ) : ℂ) := by
    ext lam
    dsimp only [F]
    rw [integratedSchrodinger_haarConv lam hsf_int hf_int,
      ← adjoint_integratedSchrodinger lam hf_int,
      ContinuousLinearMap.operatorTrace_adjoint_comp,
      ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
    push_cast
    rfl
  rw [hrew] at hintC
  exact Complex.reCLM.integrable_comp hintC

/-- **Heisenberg Plancherel Theorem** (`Invariant_DOP_Hn.tex`, `L200–255`):
$$\int_{\mathbb{H}_n} |f(p)|^2\,dp = \frac{2^{n-1}}{\pi^{n+1}} \int_{\mathbb{R}}
|\lambda|^n \|\Pi_\lambda(f)\|_{\mathrm{HS}}^2\,d\lambda$$
for every $f \in C_c^\infty(\mathbb{H}_n)$. -/
theorem heisenberg_plancherel {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (∫ p : CRHeisenberg n, ‖f p‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      plancherelConst n *
        ∫ lam : ℝ, |lam| ^ n * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 := by
  have hp := heisenberg_parseval hf hsupp hf hsupp
  have hL : (∫ p : CRHeisenberg n, starRingEnd ℂ (f p) * f p
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ((∫ p : CRHeisenberg n, ‖f p‖ ^ 2
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) : ℝ) : ℂ) := by
    have hpt : (fun p : CRHeisenberg n ↦ starRingEnd ℂ (f p) * f p) =
        fun p ↦ ((‖f p‖ ^ 2 : ℝ) : ℂ) := by
      ext p
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [hpt]
    exact Complex.ofRealCLM.integral_comp_comm <| by
      have hsq : HasCompactSupport (fun p : CRHeisenberg n ↦ ‖f p‖ * ‖f p‖) :=
        hsupp.norm.mul_right
      exact ((hf.continuous.norm.mul hf.continuous.norm).integrable_of_hasCompactSupport
        hsq).congr (.of_forall fun p ↦ (sq ‖f p‖).symm)
  have hR : ((plancherelConst n : ℝ) : ℂ) *
        (∫ lam : ℝ, ((|lam| ^ n : ℝ) : ℂ) *
          (integratedSchrodinger n lam f).hilbertSchmidtInner
            (integratedSchrodinger n lam f)) =
      ((plancherelConst n *
        ∫ lam : ℝ, |lam| ^ n * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 : ℝ) :
          ℂ) := by
    have hpt : (fun lam : ℝ ↦ ((|lam| ^ n : ℝ) : ℂ) *
        (integratedSchrodinger n lam f).hilbertSchmidtInner
          (integratedSchrodinger n lam f)) =
        fun lam ↦ ((|lam| ^ n * (integratedSchrodinger n lam f).hilbertSchmidtNorm ^ 2 : ℝ) :
          ℂ) := by
      ext lam
      rw [ContinuousLinearMap.hilbertSchmidtInner_self_eq_sq_hilbertSchmidtNorm]
      push_cast
      rfl
    have hc := Complex.ofRealCLM.integral_comp_comm
      (integrable_lam_pow_hilbertSchmidtNorm_sq hf hsupp)
    dsimp only [Complex.ofRealCLM_apply] at hc
    rw [hpt, hc]
    push_cast
    rfl
  rw [hL, hR] at hp
  exact Complex.ofReal_injective hp

/-- Group-Fourier-transform version of the Heisenberg Plancherel theorem. -/
theorem heisenberg_plancherel_groupFourierTransform {n : ℕ} {f : CRHeisenberg n → ℂ}
    (hf : IsSmoothHn n f) (hsupp : HasCompactSupport f) :
    (∫ p : CRHeisenberg n, ‖f p‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      plancherelConst n *
        ∫ lam : ℝ, |lam| ^ n *
          (HomogeneousGroup.groupFourierTransform
            (schrodingerRep n lam) f).hilbertSchmidtNorm ^ 2 := by
  have hflip := heisenberg_plancherel (isSmoothHn_flipHn hf) (hasCompactSupport_flipHn hsupp)
  let e : CRHeisenberg n ≃ᵐ CRHeisenberg n :=
    (Homeomorph.inv (CRHeisenberg n)).toMeasurableEquiv
  have hL : (∫ p : CRHeisenberg n, ‖flipHn f p‖ ^ 2
        ∂HomogeneousGroup.haarMeasure (CRHeisenberg n)) =
      ∫ p : CRHeisenberg n, ‖f p‖ ^ 2 ∂HomogeneousGroup.haarMeasure (CRHeisenberg n) := by
    have hcomp : (fun p : CRHeisenberg n ↦ ‖flipHn f p‖ ^ 2) = (fun p ↦ ‖f p‖ ^ 2) ∘ e :=
      funext fun p ↦ by simp [e, flipHn_apply]
    rw [hcomp]
    exact (measurePreserving_inv_haarMeasure n).integral_comp' (f := e) (fun p ↦ ‖f p‖ ^ 2)
  rw [hL] at hflip
  refine hflip.trans (congrArg (plancherelConst n * ·) ?_)
  refine integral_congr_ae (ae_of_all _ fun lam ↦ ?_)
  dsimp only
  rw [integratedSchrodinger_flipHn_eq lam hf hsupp]

end HeisenbergPlancherel

end Papers.arxiv_2512_11806

end
