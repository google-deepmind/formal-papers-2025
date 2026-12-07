module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaspard Ohlmann, "Scattering of Rational
   Solutions to the Half-Wave Maps Equation", arXiv:2502.08604,
   https://arxiv.org/abs/2502.08604v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08604.SobolevNorms
public import PaperLib.Analysis.FunctionalSpaces.HomogeneousSobolev
public import TauCeti.Analysis.Sobolev.BesselPotential.Postcomp

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Canonical $L^2$, Homogeneous Sobolev, and `BesselPotentialSpace` Bridges

Canonical $L^2(\mathbb{R})$, homogeneous Sobolev (`homSobolevNorm`), and `BesselPotentialSpace`
($H^r(\mathbb{R})$) realizations for rational soliton functions and their derivatives, together
with Hilbert-transform and $|\nabla|$ consistency
(`hilbertTransformCLM_derivCLM_postcomp_ratSolPerturbBessel`), following Section 2.2 of Gaspard
Ohlmann, "Scattering of Rational Solutions to the Half-Wave Maps Equation" (arXiv:2502.08604).
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08604

open MeasureTheory Filter Topology Finset FourierTransform
open scoped ComplexConjugate ENNReal BesselPotentialSpace SchwartzMap ZeroAtInfty

private lemma integrable_fourierKernel_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (φ : 𝓢(ℝ, F)) (ξ : ℝ) : Integrable (fun v : ℝ ↦
      Complex.exp (↑(-2 * Real.pi * inner ℝ v ξ) * Complex.I) • φ v)
      (volume : Measure ℝ) :=
  (φ.integrable (μ := volume)).norm.mono' ((Complex.continuous_exp.comp
    (by fun_prop)).aestronglyMeasurable.smul φ.continuous.aestronglyMeasurable)
    (.of_forall fun v ↦ by rw [norm_smul, Complex.norm_exp]; simp [Complex.mul_re])

private lemma compLp_schwartz {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (φ : 𝓢(ℝ, F)) :
    L.compLp (SchwartzMap.toLpCLM ℝ F 2 volume φ) =
      (φ.postcompCLM L).toLp 2 (volume : Measure ℝ) := Lp.ext <| by
  filter_upwards [L.coeFn_compLp (φ.toLp 2 volume), φ.coeFn_toLp 2 volume,
    (φ.postcompCLM L).coeFn_toLp 2 volume] with x h₁ h₂ h₃
  rw [SchwartzMap.toLpCLM_apply, h₁, h₂, h₃]; rfl

theorem fourier_compLp_linear {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : F →L[ℂ] G) (f : Lp F 2 (volume : Measure ℝ)) :
    𝓕 (L.compLp f) = L.compLp (𝓕 f) := by
  refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2)
    ENNReal.ofNat_ne_top) f (isClosed_eq ((Lp.fourierTransformₗᵢ ℝ G).continuous.comp
    (L.compLpL 2 volume).continuous) ((L.compLpL 2 volume).continuous.comp
    (Lp.fourierTransformₗᵢ ℝ F).continuous)) fun φ ↦ ?_
  have hL : L.compLp (SchwartzMap.toLpCLM ℝ F 2 volume φ) =
      (φ.postcompCLM (L.restrictScalars ℝ)).toLp 2 volume :=
    compLp_schwartz (L.restrictScalars ℝ) φ
  rw [hL, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
  refine Lp.ext ?_
  filter_upwards [(𝓕 (φ.postcompCLM (L.restrictScalars ℝ))).coeFn_toLp 2 volume,
    L.coeFn_compLp ((𝓕 φ).toLp 2 volume), (𝓕 φ).coeFn_toLp 2 volume] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq',
    Real.fourier_eq', ← L.integral_comp_comm (integrable_fourierKernel_smul φ ξ)]
  exact integral_congr_ae (.of_forall fun v ↦ by
    dsimp only; rw [SchwartzMap.postcompCLM_apply]; exact (L.map_smul _ _).symm)

theorem fourier_conjLinear_compLp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (L : F →L[ℝ] F)
    (hconj : ∀ (c : ℂ) (x : F), L (c • x) = star c • L x) (f : Lp F 2 (volume : Measure ℝ)) :
    (𝓕 (L.compLp f) : Lp F 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ : ℝ ↦
      L ((𝓕 f : Lp F 2 (volume : Measure ℝ)) (-ξ)) := by
  let negL2 := Lp.compMeasurePreservingₗᵢ (p := (2 : ℝ≥0∞)) (E := F) ℝ
    (fun ξ : ℝ ↦ -ξ) (Measure.measurePreserving_neg volume)
  have hneg : ∀ h : Lp F 2 (volume : Measure ℝ), (negL2 h : Lp F 2 volume) =ᵐ[volume]
      fun ξ ↦ h (-ξ) := fun h ↦ Lp.coeFn_compMeasurePreserving h (Measure.measurePreserving_neg _)
  have heq : 𝓕 (L.compLp f) = L.compLp (negL2 (𝓕 f)) := by
    refine DenseRange.induction_on (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := F) (p := 2)
      ENNReal.ofNat_ne_top) f (isClosed_eq ((Lp.fourierTransformₗᵢ ℝ F).continuous.comp
      (L.compLpL 2 volume).continuous) ((L.compLpL 2 volume).continuous.comp
      (negL2.continuous.comp (Lp.fourierTransformₗᵢ ℝ F).continuous))) fun φ ↦ ?_
    rw [compLp_schwartz L φ, SchwartzMap.toLpCLM_apply, SchwartzMap.toLp_fourier_eq,
      SchwartzMap.toLp_fourier_eq]
    refine Lp.ext ?_
    have h4 :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
        ((𝓕 φ).coeFn_toLp 2 volume)
    filter_upwards [(𝓕 (φ.postcompCLM L)).coeFn_toLp 2 volume,
      L.coeFn_compLp (negL2 ((𝓕 φ).toLp 2 volume)), hneg ((𝓕 φ).toLp 2 volume), h4] with
      ξ h₁ h₂ h₃ h₄
    dsimp only [Function.comp_def] at h₄
    rw [h₁, h₂, h₃, h₄, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_eq',
      Real.fourier_eq', ← L.integral_comp_comm (integrable_fourierKernel_smul φ (-ξ))]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only; rw [SchwartzMap.postcompCLM_apply, hconj]; congr 1
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [RCLike.inner_apply, conj_trivial, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  rw [heq]; filter_upwards [L.coeFn_compLp (negL2 (𝓕 f)), hneg (𝓕 f)] with ξ h₁ h₂; rw [h₁, h₂]

private lemma ae_homSobolev_conjLinear {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (L : F →L[ℝ] F)
    (hconj : ∀ (c : ℂ) (x : F), L (c • x) = star c • L x) (hiso : ∀ x : F, ‖L x‖ = ‖x‖)
    (r : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    (fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
        ‖(𝓕 (L.compLp f) : Lp F 2 (volume : Measure ℝ)) ξ‖ ^ 2) =ᵐ[volume]
      fun ξ : ℝ ↦ (2 * Real.pi * ‖-ξ‖) ^ (2 * r) *
        ‖(𝓕 f : Lp F 2 (volume : Measure ℝ)) (-ξ)‖ ^ 2 := by
  filter_upwards [fourier_conjLinear_compLp L hconj f] with ξ hξ; rw [hξ, hiso, norm_neg]

theorem memHomSobolev_conjLinear {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (L : F →L[ℝ] F)
    (hconj : ∀ (c : ℂ) (x : F), L (c • x) = star c • L x) (hiso : ∀ x : F, ‖L x‖ = ‖x‖)
    (r : ℝ) (f : Lp F 2 (volume : Measure ℝ)) :
    MeasureTheory.Lp.MemHomSobolev r (L.compLp f) ↔ MeasureTheory.Lp.MemHomSobolev r f := by
  rw [MeasureTheory.Lp.memHomSobolev_iff, MeasureTheory.Lp.memHomSobolev_iff,
    integrable_congr (ae_homSobolev_conjLinear L hconj hiso r f)]
  change Integrable ((fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
      ‖(𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ‖ ^ 2) ∘ ⇑(MeasurableEquiv.neg ℝ)) volume ↔ _
  exact (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_emb
    (MeasurableEquiv.neg ℝ).measurableEmbedding

theorem homSobolevNorm_conjLinear {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (L : F →L[ℝ] F)
    (hconj : ∀ (c : ℂ) (x : F), L (c • x) = star c • L x) (hiso : ∀ x : F, ‖L x‖ = ‖x‖)
    {r : ℝ} {f : Lp F 2 (volume : Measure ℝ)} (hf : MeasureTheory.Lp.MemHomSobolev r f) :
    MeasureTheory.Lp.homSobolevNorm r (L.compLp f) = MeasureTheory.Lp.homSobolevNorm r f := by
  have hsq : MeasureTheory.Lp.homSobolevNorm r (L.compLp f) ^ 2 =
      MeasureTheory.Lp.homSobolevNorm r f ^ 2 := by
    rw [MeasureTheory.Lp.homSobolevNorm_sq_eq_integral
        ((memHomSobolev_conjLinear L hconj hiso r f).2 hf),
      MeasureTheory.Lp.homSobolevNorm_sq_eq_integral hf,
      integral_congr_ae (ae_homSobolev_conjLinear L hconj hiso r f)]
    exact MeasureTheory.integral_neg_eq_self (fun ξ : ℝ ↦ (2 * Real.pi * ‖ξ‖) ^ (2 * r) *
      ‖(𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ‖ ^ 2) volume
  nlinarith [MeasureTheory.Lp.homSobolevNorm_nonneg r (L.compLp f),
    MeasureTheory.Lp.homSobolevNorm_nonneg r f]

/-- Real-linear isometric complex-conjugation operator on `EuclideanSpace ℂ (Fin 3)`. -/
def conjVecCLM : EuclideanSpace ℂ (Fin 3) →L[ℝ] EuclideanSpace ℂ (Fin 3) :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ WithLp.toLp 2 (vecConj v.ofLp)
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun _ _ ↦ by ext i; simp }
    1 fun v ↦ by
      rw [one_mul, ← spinNorm_eq_euclideanNorm, ← spinNorm_eq_euclideanNorm]
      exact (spinNorm_conj v.ofLp).le

theorem conjVecCLM_apply (v : EuclideanSpace ℂ (Fin 3)) :
    conjVecCLM v = WithLp.toLp 2 (vecConj v.ofLp) := by rfl

theorem conjVecCLM_smul (c : ℂ) (v : EuclideanSpace ℂ (Fin 3)) :
    conjVecCLM (c • v) = star c • conjVecCLM v := by ext i; simp [conjVecCLM_apply]

theorem conjVecCLM_norm (v : EuclideanSpace ℂ (Fin 3)) : ‖conjVecCLM v‖ = ‖v‖ := by
  rw [conjVecCLM_apply, ← spinNorm_eq_euclideanNorm, ← spinNorm_eq_euclideanNorm]
  exact spinNorm_conj v.ofLp

theorem norm_sq_Lp_eq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (g : Lp F 2 (volume : Measure ℝ)) : ‖g‖ ^ 2 = ∫ u : ℝ, ‖g u‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) g, L2.inner_def,
    ← integral_re (L2.integrable_inner (𝕜 := ℂ) g g)]
  exact integral_congr_ae (.of_forall fun u ↦ (norm_sq_eq_re_inner (𝕜 := ℂ) (g u)).symm)

theorem norm_sq_Lp_euclidean_eq_integral
    (g : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) (f : ℝ → Fin 3 → ℂ)
    (hg : (g : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume] fun u ↦ WithLp.toLp 2 (f u)) :
    ‖g‖ ^ 2 = ∫ u : ℝ, spinNormSq (f u) := by
  rw [norm_sq_Lp_eq_integral g]; refine integral_congr_ae ?_; filter_upwards [hg] with u hu
  rw [hu, ← spinNorm_eq_euclideanNorm, spinNorm_sq]

theorem norm_conjVecCLM_compLp (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) :
    ‖conjVecCLM.compLp f‖ = ‖f‖ := by
  rw [← MeasureTheory.Lp.homSobolevNorm_zero_order (conjVecCLM.compLp f),
    ← MeasureTheory.Lp.homSobolevNorm_zero_order f]
  exact homSobolevNorm_conjLinear conjVecCLM conjVecCLM_smul conjVecCLM_norm
    (MeasureTheory.Lp.memHomSobolev_zero_order f)

theorem integral_spinNormSq_add_vecConj
    (g : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) (f : ℝ → Fin 3 → ℂ)
    (hg : (g : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume] fun u ↦ WithLp.toLp 2 (f u))
    (hfou : ∀ᵐ ξ : ℝ ∂volume, 0 ≤ ξ →
      (𝓕 g : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) ξ = 0) :
    ∫ u : ℝ, spinNormSq (f u + vecConj (f u)) = 2 * ∫ u : ℝ, spinNormSq (f u) := by
  let h := conjVecCLM.compLp g
  have horth : inner ℂ g h = 0 := by
    rw [← (Lp.fourierTransformₗᵢ ℝ (EuclideanSpace ℂ (Fin 3))).inner_map_map, L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    have hneg_ae :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hfou
    filter_upwards [hfou, hneg_ae,
      fourier_conjLinear_compLp conjVecCLM conjVecCLM_smul g] with ξ h1 h2 h3
    change inner ℂ ((𝓕 g : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ)
      ((𝓕 (conjVecCLM.compLp g) : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) ξ) = 0
    rw [h3]; rcases lt_or_ge ξ 0 with hlt | hge
    · rw [h2 (by linarith), map_zero, inner_zero_right]
    · rw [h1 hge, inner_zero_left]
  have hadd : ((g + h : Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) :
      ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume] fun u ↦ WithLp.toLp 2 (f u + vecConj (f u)) := by
    filter_upwards [Lp.coeFn_add g h, hg, conjVecCLM.coeFn_compLp g] with u ha hb hc
    rw [ha, Pi.add_apply, hc, hb, conjVecCLM_apply, ← WithLp.toLp_add]
  rw [← norm_sq_Lp_euclidean_eq_integral _ _ hadd, ← norm_sq_Lp_euclidean_eq_integral g f hg,
    norm_add_sq (𝕜 := ℂ) g h, horth, map_zero, mul_zero, add_zero, norm_conjVecCLM_compLp g,
    two_mul]

theorem fourier_toBesselPotentialSpace_toLp {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {r : ℝ} (hr : 0 ≤ r)
    {f : Lp F 2 (volume : Measure ℝ)} (hf : MeasureTheory.Lp.MemHomSobolev r f) :
    (𝓕 (MeasureTheory.Lp.toBesselPotentialSpace hr hf).toLp : Lp F 2 (volume : Measure ℝ))
      =ᵐ[volume] fun ξ : ℝ ↦
        (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) • (𝓕 f : Lp F 2 (volume : Measure ℝ)) ξ := by
  let u := MeasureTheory.Lp.toBesselPotentialSpace hr hf
  have hinc : (BesselPotentialSpace.inclusion hr u).toLp = f := by
    refine LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot (F := F)
      (μ := (volume : Measure ℝ)) (p := 2)) ?_
    simp only [ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    rw [BesselPotentialSpace.toDistr_toLp_inclusion hr u,
      MeasureTheory.Lp.toDistr_toBesselPotentialSpace hr hf]
  filter_upwards [BesselPotentialSpace.fourier_toLp_inclusion hr u] with ξ hξ
  rw [hinc] at hξ; rw [hξ, smul_smul, ← Complex.ofReal_mul]
  have hpow : (1 + ξ ^ 2) ^ (r / 2) * (1 + ‖ξ‖ ^ 2) ^ ((0 - r) / 2) = 1 := by
    rw [Real.norm_eq_abs, sq_abs, ← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  rw [hpow, Complex.ofReal_one, one_smul]

theorem toBesselPotentialSpace_sub {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] {r : ℝ} (hr : 0 ≤ r)
    {f g : Lp F 2 (volume : Measure ℝ)} (hf : MeasureTheory.Lp.MemHomSobolev r f)
    (hg : MeasureTheory.Lp.MemHomSobolev r g) :
    MeasureTheory.Lp.toBesselPotentialSpace hr hf - MeasureTheory.Lp.toBesselPotentialSpace hr hg =
      MeasureTheory.Lp.toBesselPotentialSpace hr (hf.sub hg) := BesselPotentialSpace.ext <| by
  rw [BesselPotentialSpace.toDistr_sub, MeasureTheory.Lp.toDistr_toBesselPotentialSpace,
    MeasureTheory.Lp.toDistr_toBesselPotentialSpace,
    MeasureTheory.Lp.toDistr_toBesselPotentialSpace, MeasureTheory.Lp.toTemperedDistribution_sub]

/-- Canonical $L^2(\mathbb{R}; \mathbb{C})$ element for $x \mapsto ((x - a)^{k+1})^{-1}$. -/
def invSubLp (k : ℕ) {a : ℂ} (ha : a.im ≠ 0) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_inv_sub_pow k ha).toLp (fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹)

theorem invSubLp_def (k : ℕ) {a : ℂ} (ha : a.im ≠ 0) :
    invSubLp k ha =
      (memLp_inv_sub_pow k ha).toLp (fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹) := by rfl

theorem coeFn_invSubLp (k : ℕ) {a : ℂ} (ha : a.im ≠ 0) :
    (invSubLp k ha : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (((x : ℂ) - a) ^ (k + 1))⁻¹ :=
  (memLp_inv_sub_pow k ha).coeFn_toLp

theorem fourier_invSubLp_zero {a : ℂ} (ha : 0 < a.im) :
    𝓕 (invSubLp 0 ha.ne') = (memLp_cauchyFourier ha).toLp (cauchyFourier a) := by
  rw [invSubLp_def]; exact fourier_inv_sub_toLp ha

theorem fourier_invSubLp_of_pos (k : ℕ) {a : ℂ} (ha : 0 < a.im) :
    (𝓕 (invSubLp k ha.ne') : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ : ℝ ↦
      ((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹ *
        ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier a ξ) := by
  let c : ℂ := (-1 : ℂ) ^ k * (k.factorial : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero k (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hsmul : c • invSubLp k ha.ne' = ((memLp_inv_sub_pow k ha.ne').const_mul c).toLp _ :=
    Lp.ext <| by
      filter_upwards [Lp.coeFn_smul c (invSubLp k ha.ne'), coeFn_invSubLp k ha.ne',
        ((memLp_inv_sub_pow k ha.ne').const_mul c).coeFn_toLp] with x h₁ h₂ h₃
      rw [h₁, Pi.smul_apply, h₂, h₃, smul_eq_mul]
  have hf := fourier_iteratedDeriv_inv_sub_toLp k ha
  rw [← hsmul, FourierTransform.fourier_smul] at hf
  have hinv : 𝓕 (invSubLp k ha.ne') = c⁻¹ • (memLp_pow_mul_cauchyFourier k ha).toLp _ := by
    rw [← hf, smul_smul, inv_mul_cancel₀ hc, one_smul]
  rw [hinv]; filter_upwards [Lp.coeFn_smul c⁻¹ ((memLp_pow_mul_cauchyFourier k ha).toLp _),
    (memLp_pow_mul_cauchyFourier k ha).coeFn_toLp] with ξ h₁ h₂
  rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]

/-- Scalar $L^2(\mathbb{R}; \mathbb{C})$ function lifted along vector `v : Fin 3 → ℂ`. -/
def spanLp (v : Fin 3 → ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ) :=
  (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).compLp f

theorem spanLp_def (v : Fin 3 → ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    spanLp v f = (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).compLp f := by rfl

theorem norm_spanLp_le (v : Fin 3 → ℂ) (f : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖spanLp v f‖ ≤ spinNorm v * ‖f‖ := by
  rw [spanLp_def]
  exact ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).norm_compLp_le f).trans_eq
    (by rw [ContinuousLinearMap.norm_toSpanSingleton, ← spinNorm_eq_euclideanNorm])

theorem spanLp_sub_eq (v₁ v₂ : Fin 3 → ℂ) (f₁ f₂ : Lp ℂ 2 (volume : Measure ℝ)) :
    spanLp v₁ f₁ - spanLp v₂ f₂ = spanLp (v₁ - v₂) f₁ + spanLp v₂ (f₁ - f₂) := Lp.ext <| by
  rw [spanLp_def, spanLp_def, spanLp_def, spanLp_def]
  filter_upwards [Lp.coeFn_sub
      ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v₁)).compLp f₁)
      ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v₂)).compLp f₂),
    Lp.coeFn_add
      ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 (v₁ - v₂))).compLp f₁)
      ((ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v₂)).compLp (f₁ - f₂)),
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v₁)).coeFn_compLp f₁,
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v₂)).coeFn_compLp f₂,
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 (v₁ - v₂))).coeFn_compLp f₁,
    (ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v₂)).coeFn_compLp (f₁ - f₂),
    Lp.coeFn_sub f₁ f₂] with u hs0 ha0 h1 h2 h3 h4 h5
  ext i; rw [hs0, ha0]
  simp only [Pi.sub_apply, Pi.add_apply, PiLp.sub_apply, PiLp.add_apply, h1, h2, h3, h4, h5,
    ContinuousLinearMap.toSpanSingleton_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem coeFn_spanInvSub (k : ℕ) (v : Fin 3 → ℂ) {a : ℂ} (ha : a.im ≠ 0) :
    (spanLp v (invSubLp k ha) : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2 ((((u : ℂ) - a) ^ (k + 1))⁻¹ • v) := by
  rw [spanLp_def]
  filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 v)).coeFn_compLp
    (invSubLp k ha), coeFn_invSubLp k ha] with u h₁ h₂
  rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂, WithLp.toLp_smul]

theorem coeFn_sum_spanInvSub {N : ℕ} (k : ℕ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, (x j).im ≠ 0) :
    ((∑ j : Fin N, spanLp (s j) (invSubLp k (hx j)) :
        Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2 (∑ j : Fin N, (((u : ℂ) - x j) ^ (k + 1))⁻¹ • s j) := by
  filter_upwards [Lp.coeFn_fun_finsetSum (univ : Finset (Fin N))
      (fun j ↦ spanLp (s j) (invSubLp k (hx j))),
    eventually_all.2 fun j ↦ coeFn_spanInvSub k (s j) (hx j)] with u hsum ht
  rw [hsum, WithLp.toLp_sum]; exact sum_congr rfl fun j _ ↦ ht j

theorem fourier_sum_spanInvSub {N : ℕ} (k : ℕ) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    (𝓕 (∑ j : Fin N, spanLp (s j) (invSubLp k (hx j).ne')) :
        Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) =ᵐ[volume]
      fun ξ : ℝ ↦ WithLp.toLp 2 (∑ j : Fin N, (((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹ *
        ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k * cauchyFourier (x j) ξ)) • s j) := by
  rw [FourierTransform.fourier_sum]
  have hmem : ∀ j : Fin N, (𝓕 (spanLp (s j) (invSubLp k (hx j).ne')) :
      Lp (EuclideanSpace ℂ (Fin 3)) 2 volume) =ᵐ[volume] fun ξ : ℝ ↦ WithLp.toLp 2
      ((((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹ * ((2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k *
        cauchyFourier (x j) ξ)) • s j) := fun j ↦ by
    rw [spanLp_def, fourier_compLp_linear]
    filter_upwards [(ContinuousLinearMap.toSpanSingleton ℂ (WithLp.toLp 2 (s j))).coeFn_compLp _,
      fourier_invSubLp_of_pos k (hx j)] with ξ h₁ h₂
    rw [h₁, ContinuousLinearMap.toSpanSingleton_apply, h₂, WithLp.toLp_smul]
  filter_upwards [Lp.coeFn_fun_finsetSum (univ : Finset (Fin N))
      (fun j ↦ 𝓕 (spanLp (s j) (invSubLp k (hx j).ne'))),
    eventually_all.2 hmem] with ξ hsum ht
  rw [hsum, WithLp.toLp_sum]; exact sum_congr rfl fun j _ ↦ ht j

/-- Canonical $L^2(\mathbb{R}; \mathbb{C}^3)$ element for `ratSolNeg s x`. -/
def ratSolNegLp {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ) :=
  ∑ j : Fin N, spanLp (s j) (invSubLp 0 (hx j).ne')

theorem ratSolNegLp_def {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    ratSolNegLp s x hx = ∑ j : Fin N, spanLp (s j) (invSubLp 0 (hx j).ne') := by rfl

theorem coeFn_ratSolNegLp {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    (ratSolNegLp s x hx : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2 (ratSolNeg s x u) := by
  rw [ratSolNegLp_def]
  filter_upwards [coeFn_sum_spanInvSub 0 s x (fun j ↦ (hx j).ne')] with u hu
  simpa [ratSolNeg_def] using hu

theorem fourier_ratSolNegLp {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    (𝓕 (ratSolNegLp s x hx) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ WithLp.toLp 2 (∑ j : Fin N, cauchyFourier (x j) ξ • s j) := by
  rw [ratSolNegLp_def]
  filter_upwards [fourier_sum_spanInvSub 0 s x hx] with ξ hξ
  simpa using hξ

/-- Canonical $L^2(\mathbb{R}; \mathbb{C}^3)$ element for `ratSolSpin m₀ s x - vecReal m₀`. -/
def ratSolPerturbLp {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ) :=
  ratSolNegLp s x hx + ∑ j : Fin N,
    spanLp (vecConj (s j)) (invSubLp 0 (by simp; linarith [hx j] : (conj (x j)).im ≠ 0))

theorem ratSolPerturbLp_def {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    ratSolPerturbLp s x hx = ratSolNegLp s x hx + ∑ j : Fin N,
      spanLp (vecConj (s j))
        (invSubLp 0 (by simp; linarith [hx j] : (conj (x j)).im ≠ 0)) := by rfl

theorem ratSolPerturbLp_eq_add_conjVecL2 {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    ratSolPerturbLp s x hx = ratSolNegLp s x hx + conjVecCLM.compLp (ratSolNegLp s x hx) := by
  rw [ratSolPerturbLp_def]; congr 1; refine Lp.ext ?_
  filter_upwards [coeFn_sum_spanInvSub 0 (fun j ↦ vecConj (s j)) (fun j ↦ conj (x j))
      (fun j ↦ by simp; linarith [hx j]),
    conjVecCLM.coeFn_compLp (ratSolNegLp s x hx), coeFn_ratSolNegLp s x hx] with u hs hL hn
  rw [hs, hL, hn, conjVecCLM_apply, vecConj_ratSolNeg, Complex.conj_ofReal, ratSolNeg_def]
  congr 1; exact sum_congr rfl fun j _ ↦ by simp

theorem coeFn_ratSolPerturbLp {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) (m₀ : Fin 3 → ℝ) :
    (ratSolPerturbLp s x hx : ℝ → EuclideanSpace ℂ (Fin 3)) =ᵐ[volume]
      fun u : ℝ ↦ WithLp.toLp 2 (ratSolSpin m₀ s x u - vecReal m₀) := by
  rw [ratSolPerturbLp_eq_add_conjVecL2]
  filter_upwards [Lp.coeFn_add (ratSolNegLp s x hx) (conjVecCLM.compLp (ratSolNegLp s x hx)),
    coeFn_ratSolNegLp s x hx, conjVecCLM.coeFn_compLp (ratSolNegLp s x hx)] with u hadd h1 h2
  rw [hadd, Pi.add_apply, h2, h1, conjVecCLM_apply, ← WithLp.toLp_add]
  congr 1; rw [ratSolSpin_def, vecConj_ratSolNeg, Complex.conj_ofReal]; abel

theorem fourier_ratSolPerturbLp {N : ℕ} (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    (𝓕 (ratSolPerturbLp s x hx) : Lp (EuclideanSpace ℂ (Fin 3)) 2 (volume : Measure ℝ))
      =ᵐ[volume] fun ξ : ℝ ↦ WithLp.toLp 2 (∑ j : Fin N,
        (cauchyFourier (x j) ξ • s j + cauchyFourierPos (x j) ξ • vecConj (s j))) := by
  rw [ratSolPerturbLp_eq_add_conjVecL2, FourierTransform.fourier_add]
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (fourier_ratSolNegLp s x hx)
  filter_upwards [Lp.coeFn_add (𝓕 (ratSolNegLp s x hx)) _, fourier_ratSolNegLp s x hx,
    fourier_conjLinear_compLp conjVecCLM conjVecCLM_smul (ratSolNegLp s x hx), hneg] with
    ξ hadd hn hc hneg0
  dsimp only [Function.comp_def] at hneg0
  rw [hadd, Pi.add_apply, hn, hc, hneg0, conjVecCLM_apply, WithLp.ofLp_toLp, ← WithLp.toLp_add]
  congr 1; ext i; simp_rw [cauchyFourierPos_eq_conj_neg]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecConj_apply, map_sum,
    map_mul]; rw [← sum_add_distrib]

private lemma memHomSobolev_invSubLp_pos (k : ℕ) {a : ℂ} (ha : 0 < a.im) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.Lp.MemHomSobolev r (invSubLp k ha.ne') := by
  rw [MeasureTheory.Lp.memHomSobolev_def]
  let c : ℂ := ((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹ * (2 * Real.pi * Complex.I) ^ k
  refine ((memLp_bessel_mul_cauchyFourier (r + k) ha).norm.const_mul
    ((2 * Real.pi) ^ r * ‖c‖)).mono'
    ((Complex.continuous_ofReal.measurable.comp
      ((continuous_const.mul continuous_norm).measurable.pow_const r)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [fourier_invSubLp_of_pos k ha] with ξ hξ
  have hle : ‖ξ‖ ^ 2 ≤ 1 + ξ ^ 2 := by rw [Real.norm_eq_abs, sq_abs]; linarith
  have hpow : ∀ p : ℝ, 0 ≤ p → ‖ξ‖ ^ p ≤ (1 + ξ ^ 2) ^ (p / 2) := fun p hp ↦
    calc ‖ξ‖ ^ p = (‖ξ‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_two ‖ξ‖, ← Real.rpow_mul (norm_nonneg ξ)]; ring_nf
      _ ≤ (1 + ξ ^ 2) ^ (p / 2) := Real.rpow_le_rpow (sq_nonneg _) hle (by positivity)
  have hL : ‖(((2 * Real.pi * ‖ξ‖) ^ r : ℝ) : ℂ) •
      (𝓕 (invSubLp k ha.ne') : Lp ℂ 2 volume) ξ‖ =
      (2 * Real.pi) ^ r * ‖c‖ * (‖ξ‖ ^ r * ‖ξ‖ ^ k * ‖cauchyFourier a ξ‖) := by
    rw [hξ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _), norm_mul, norm_mul,
      show ‖(2 * Real.pi * Complex.I * (ξ : ℂ)) ^ k‖ =
        ‖(2 * Real.pi * Complex.I) ^ k‖ * ‖ξ‖ ^ k by
        rw [mul_pow, norm_mul, Complex.norm_pow, Complex.norm_pow, Complex.norm_real,
          Real.norm_eq_abs, ← Real.norm_eq_abs]]
    rw [show ‖c‖ = ‖((-1 : ℂ) ^ k * (k.factorial : ℂ))⁻¹‖ * ‖(2 * Real.pi * Complex.I) ^ k‖ from
      norm_mul _ _]; ring
  have hR : ((2 * Real.pi) ^ r * ‖c‖) *
      ‖(((1 + ξ ^ 2) ^ ((r + k) / 2) : ℝ) : ℂ) * cauchyFourier a ξ‖ =
      (2 * Real.pi) ^ r * ‖c‖ *
        ((1 + ξ ^ 2) ^ (r / 2) * (1 + ξ ^ 2) ^ ((k : ℝ) / 2) * ‖cauchyFourier a ξ‖) := by
    rw [show ‖(((1 + ξ ^ 2) ^ ((r + k) / 2) : ℝ) : ℂ) * cauchyFourier a ξ‖ =
        (1 + ξ ^ 2) ^ ((r + k) / 2) * ‖cauchyFourier a ξ‖ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)],
      show (1 + ξ ^ 2) ^ ((r + k) / 2) = (1 + ξ ^ 2) ^ (r / 2) * (1 + ξ ^ 2) ^ ((k : ℝ) / 2) by
        rw [← Real.rpow_add (by positivity), add_div]]
  rw [hL, hR]
  have h1 := hpow r hr
  have h2 : ‖ξ‖ ^ k ≤ (1 + ξ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [← Real.rpow_natCast ‖ξ‖ k]; exact hpow (k : ℝ) (Nat.cast_nonneg k)
  gcongr

theorem memHomSobolev_invSubLp (k : ℕ) {a : ℂ} (ha : a.im ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    MeasureTheory.Lp.MemHomSobolev r (invSubLp k ha) := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hcp : 0 < (conj a).im := by simp; linarith
    have heq : invSubLp k ha = Complex.conjCLE.toContinuousLinearMap.compLp (invSubLp k hcp.ne') :=
      Lp.ext <| by
        filter_upwards [coeFn_invSubLp k ha, Complex.conjCLE.toContinuousLinearMap.coeFn_compLp
          (invSubLp k hcp.ne'), coeFn_invSubLp k hcp.ne'] with x h₁ h₂ h₃
        rw [h₁, h₂, h₃]; simp
    rw [heq]
    exact (memHomSobolev_conjLinear Complex.conjCLE.toContinuousLinearMap
      (fun _ _ ↦ by simp) Complex.norm_conj r _).2 (memHomSobolev_invSubLp_pos k hcp hr)
  · exact memHomSobolev_invSubLp_pos k hpos hr

private lemma memHomSobolev_compLp_linear {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [NormedAddCommGroup G] [InnerProductSpace ℂ G]
    [CompleteSpace G] (L : F →L[ℂ] G) {r : ℝ} {f : Lp F 2 (volume : Measure ℝ)}
    (hf : MeasureTheory.Lp.MemHomSobolev r f) :
    MeasureTheory.Lp.MemHomSobolev r (L.compLp f) := by
  rw [MeasureTheory.Lp.memHomSobolev_def] at hf ⊢
  refine (hf.norm.const_mul ‖L‖).mono'
    ((Complex.continuous_ofReal.measurable.comp
      ((continuous_const.mul continuous_norm).measurable.pow_const r)).aestronglyMeasurable.smul
      (Lp.aestronglyMeasurable _)) ?_
  filter_upwards [L.coeFn_compLp (𝓕 f)] with ξ hξ
  rw [fourier_compLp_linear L f, norm_smul, Complex.norm_real, hξ, norm_smul, Complex.norm_real,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (L.le_opNorm _) (norm_nonneg _)

theorem memHomSobolev_ratSolNegLp {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    MeasureTheory.Lp.MemHomSobolev r (ratSolNegLp s x hx) := by
  rw [ratSolNegLp_def]
  induction (univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [MeasureTheory.Lp.memHomSobolev_zero]
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (memHomSobolev_compLp_linear _ (memHomSobolev_invSubLp 0 (hx j).ne' hr)).add ih

theorem memHomSobolev_ratSolPerturbLp {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    MeasureTheory.Lp.MemHomSobolev r (ratSolPerturbLp s x hx) := by
  rw [ratSolPerturbLp_eq_add_conjVecL2]
  exact (memHomSobolev_ratSolNegLp hr s x hx).add
    ((memHomSobolev_conjLinear conjVecCLM conjVecCLM_smul conjVecCLM_norm r _).2
      (memHomSobolev_ratSolNegLp hr s x hx))

/-- Canonical $H^{r}(\mathbb{R})$ lift of $x \mapsto (x - a)^{-1}$ for $\mathrm{Im}(a) > 0$. -/
def invSubBessel (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) : H^{r}(ℝ) :=
  MeasureTheory.Lp.toBesselPotentialSpace hr (memHomSobolev_invSubLp 0 ha.ne' hr)

theorem invSubBessel_def (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    invSubBessel r hr ha =
      MeasureTheory.Lp.toBesselPotentialSpace hr (memHomSobolev_invSubLp 0 ha.ne' hr) := by rfl

@[simp] theorem toDistr_invSubBessel (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    (invSubBessel r hr ha).toDistr = (invSubLp 0 ha.ne' : 𝓢'(ℝ, ℂ)) := by
  rw [invSubBessel_def, MeasureTheory.Lp.toDistr_toBesselPotentialSpace]

/-- Canonical $H^{r}(\mathbb{R}; \mathbb{C}^3)$ lift of `ratSolNeg s x`. -/
def ratSolNegBessel {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) : H^{r}(ℝ, EuclideanSpace ℂ (Fin 3)) :=
  MeasureTheory.Lp.toBesselPotentialSpace hr (memHomSobolev_ratSolNegLp hr s x hx)

theorem ratSolNegBessel_def {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) :
    ratSolNegBessel r hr s x hx =
      MeasureTheory.Lp.toBesselPotentialSpace hr (memHomSobolev_ratSolNegLp hr s x hx) := by rfl

@[simp] theorem toDistr_ratSolNegBessel {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    (ratSolNegBessel r hr s x hx).toDistr =
      (ratSolNegLp s x hx : 𝓢'(ℝ, EuclideanSpace ℂ (Fin 3))) := by
  rw [ratSolNegBessel_def, MeasureTheory.Lp.toDistr_toBesselPotentialSpace]

/-- Canonical $H^{r}(\mathbb{R}; \mathbb{C}^3)$ lift of `ratSolSpin m₀ s x - vecReal m₀`. -/
def ratSolPerturbBessel {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ)
    (hx : ∀ j, 0 < (x j).im) : H^{r}(ℝ, EuclideanSpace ℂ (Fin 3)) :=
  MeasureTheory.Lp.toBesselPotentialSpace hr (memHomSobolev_ratSolPerturbLp hr s x hx)

theorem ratSolPerturbBessel_def {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    ratSolPerturbBessel r hr s x hx = MeasureTheory.Lp.toBesselPotentialSpace hr
      (memHomSobolev_ratSolPerturbLp hr s x hx) := by rfl

@[simp] theorem toDistr_ratSolPerturbBessel {N : ℕ} (r : ℝ) (hr : 0 ≤ r) (s : Fin N → Fin 3 → ℂ)
    (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) :
    (ratSolPerturbBessel r hr s x hx).toDistr =
      (ratSolPerturbLp s x hx : 𝓢'(ℝ, EuclideanSpace ℂ (Fin 3))) := by
  rw [ratSolPerturbBessel_def, MeasureTheory.Lp.toDistr_toBesselPotentialSpace]

private lemma fourier_invSubBessel (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    (𝓕 (invSubBessel r hr ha).toLp : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume]
      fun ξ : ℝ ↦ (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * cauchyFourier a ξ := by
  rw [invSubBessel_def]
  have h0 : (𝓕 (invSubLp 0 ha.ne') : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] cauchyFourier a := by
    rw [fourier_invSubLp_zero ha]; exact (memLp_cauchyFourier ha).coeFn_toLp
  filter_upwards [fourier_toBesselPotentialSpace_toLp hr (memHomSobolev_invSubLp 0 ha.ne' hr),
    h0] with ξ h₁ h₂; rw [h₁, smul_eq_mul, h₂]

theorem hardyNegCLM_invSubBessel (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    BesselPotentialSpace.hardyNegCLM r (invSubBessel r hr ha) = invSubBessel r hr ha := by
  refine BesselPotentialSpace.injective_toLp ℝ ℂ r 2
    ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  filter_upwards [BesselPotentialSpace.fourier_toLp_hardyNegCLM r (invSubBessel r hr ha),
    fourier_invSubBessel r hr ha] with ξ h₁ h₂
  change (𝓕 (BesselPotentialSpace.hardyNegCLM r (invSubBessel r hr ha)).toLp :
      Lp ℂ 2 (volume : Measure ℝ)) ξ = (𝓕 (invSubBessel r hr ha).toLp : Lp ℂ 2 volume) ξ
  rw [h₁]; by_cases hlt : ξ < 0
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]; rw [h₂, cauchyFourier_def, ite_eq_right (fun h ↦ (hlt h).elim),
      mul_zero]

theorem hardyPosCLM_invSubBessel (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    BesselPotentialSpace.hardyPosCLM r (invSubBessel r hr ha) = 0 := by
  have h := congrArg (fun T : H^{r}(ℝ) →L[ℂ] H^{r}(ℝ) ↦ T (invSubBessel r hr ha))
    (BesselPotentialSpace.hardyPosCLM_comp_hardyNegCLM r)
  simpa only [ContinuousLinearMap.comp_apply, zero_apply, hardyNegCLM_invSubBessel] using h

theorem hilbertTransformCLM_invSubBessel (r : ℝ) (hr : 0 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    BesselPotentialSpace.hilbertTransformCLM r (invSubBessel r hr ha) =
      Complex.I • invSubBessel r hr ha := by
  have h := congrArg (fun T : H^{r}(ℝ) →L[ℂ] H^{r}(ℝ) ↦ T (invSubBessel r hr ha))
    (BesselPotentialSpace.hilbertTransformCLM_comp_hardyNegCLM r)
  simpa only [ContinuousLinearMap.comp_apply, smul_apply, hardyNegCLM_invSubBessel] using h

private lemma derivCLM_invSubBessel {r : ℝ} (hr1 : 1 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    BesselPotentialSpace.derivCLM r (invSubBessel r (by linarith) ha) =
      (-1 : ℂ) • MeasureTheory.Lp.toBesselPotentialSpace (sub_nonneg.2 hr1)
        (memHomSobolev_invSubLp 1 ha.ne' (sub_nonneg.2 hr1)) := by
  refine BesselPotentialSpace.injective_toLp ℝ ℂ (r - 1) 2
    ((Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_))
  let w := MeasureTheory.Lp.toBesselPotentialSpace (sub_nonneg.2 hr1)
    (memHomSobolev_invSubLp 1 ha.ne' (sub_nonneg.2 hr1))
  change (𝓕 (BesselPotentialSpace.derivCLM r (invSubBessel r (by linarith) ha)).toLp :
      Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] (𝓕 ((-1 : ℂ) • w).toLp : Lp ℂ 2 volume)
  rw [BesselPotentialSpace.toLp_smul, FourierTransform.fourier_smul]
  filter_upwards [BesselPotentialSpace.fourier_toLp_derivCLM r (invSubBessel r (by linarith) ha),
    fourier_invSubBessel r (by linarith) ha, Lp.coeFn_smul (-1 : ℂ) (𝓕 w.toLp),
    fourier_toBesselPotentialSpace_toLp (sub_nonneg.2 hr1)
      (memHomSobolev_invSubLp 1 ha.ne' (sub_nonneg.2 hr1)),
    fourier_invSubLp_of_pos 1 ha] with ξ hd hf hs ht h1
  rw [hd, hf, hs, Pi.smul_apply, ht, h1]
  have hpow : (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) * (1 + ξ ^ 2) ^ (r / 2) =
      (1 + ξ ^ 2) ^ ((r - 1) / 2) := by rw [← Real.rpow_add (by positivity)]; congr 1; ring
  simp only [smul_eq_mul, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
  rw [show (-1 : ℂ)⁻¹ = -1 by norm_num]
  have hc : (((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) * (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) =
      (ξ : ℂ) * (((1 + ξ ^ 2) ^ ((r - 1) / 2) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, mul_assoc, ← Complex.ofReal_mul, hpow]
  linear_combination (2 * Real.pi * Complex.I * cauchyFourier a ξ) * hc

theorem hilbertTransformCLM_derivCLM_invSubBessel {r : ℝ} (hr1 : 1 ≤ r) {a : ℂ} (ha : 0 < a.im) :
    BesselPotentialSpace.hilbertTransformCLM (r - 1)
        (BesselPotentialSpace.derivCLM r (invSubBessel r (by linarith) ha)) =
      (-Complex.I) • MeasureTheory.Lp.toBesselPotentialSpace (sub_nonneg.2 hr1)
        (memHomSobolev_invSubLp 1 ha.ne' (sub_nonneg.2 hr1)) := by
  rw [← BesselPotentialSpace.derivCLM_hilbertTransformCLM, hilbertTransformCLM_invSubBessel,
    map_smul, derivCLM_invSubBessel hr1 ha, smul_smul, mul_neg, mul_one]

theorem toDistr_hilbertTransformCLM_derivCLM_invSubBessel {r : ℝ} (hr1 : 1 ≤ r) {a : ℂ}
    (ha : 0 < a.im) :
    (BesselPotentialSpace.hilbertTransformCLM (r - 1)
        (BesselPotentialSpace.derivCLM r (invSubBessel r (by linarith) ha))).toDistr =
      (((-Complex.I) • invSubLp 1 ha.ne' : Lp ℂ 2 (volume : Measure ℝ)) : 𝓢'(ℝ, ℂ)) := by
  rw [hilbertTransformCLM_derivCLM_invSubBessel hr1 ha, BesselPotentialSpace.toDistr_smul,
    MeasureTheory.Lp.toDistr_toBesselPotentialSpace, MeasureTheory.Lp.toTemperedDistribution_smul]

private lemma fourier_invSubLp_conj_one {a : ℂ} (ha : 0 < a.im) :
    let hne : (conj a).im ≠ 0 := by simp; linarith
    (𝓕 (invSubLp 1 hne) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ : ℝ ↦
      -(2 * Real.pi * Complex.I * (ξ : ℂ)) * cauchyFourierPos a ξ := by
  intro hne
  have heq : invSubLp 1 hne = Complex.conjCLE.toContinuousLinearMap.compLp (invSubLp 1 ha.ne') :=
    Lp.ext <| by
      filter_upwards [coeFn_invSubLp 1 hne,
        Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (invSubLp 1 ha.ne'),
        coeFn_invSubLp 1 ha.ne'] with x ha1 ha2 ha3
      rw [ha1, ha2, ha3]; simp
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (fourier_invSubLp_of_pos 1 ha)
  filter_upwards [heq ▸ fourier_conjLinear_compLp Complex.conjCLE.toContinuousLinearMap
    (fun _ _ ↦ by simp) (invSubLp 1 ha.ne'), hneg] with ξ hc1 hc2
  rw [hc1]; change starRingEnd ℂ ((𝓕 (invSubLp 1 ha.ne') : Lp ℂ 2 volume) (-ξ)) = _
  rw [hc2, pow_one, pow_one, Nat.factorial_one, Nat.cast_one, mul_one,
    show (-1 : ℂ)⁻¹ = -1 by norm_num, neg_one_mul, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg,
    map_mul, map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.conj_ofReal, ← cauchyFourierPos_eq_conj_neg]
  ring

theorem hilbertTransformCLM_derivCLM_postcomp_ratSolPerturbBessel {N : ℕ} {r : ℝ} (hr1 : 1 ≤ r)
    (s : Fin N → Fin 3 → ℂ) (x : Fin N → ℂ) (hx : ∀ j, 0 < (x j).im) (i : Fin 3) :
    ((BesselPotentialSpace.inclusion (sub_nonneg.2 hr1)
        (BesselPotentialSpace.hilbertTransformCLM (r - 1)
          (BesselPotentialSpace.derivCLM r
            (BesselPotentialSpace.postcomp ℝ r 2 (EuclideanSpace.proj i)
              (ratSolPerturbBessel r (by linarith) s x hx))))).toLp : ℝ → ℂ) =ᵐ[volume]
      fun u : ℝ ↦ halfLaplacianRatSpin s x u i := by
  let L := EuclideanSpace.proj (ι := Fin 3) (𝕜 := ℂ) i
  have hr : 0 ≤ r := by linarith
  have hne : ∀ j : Fin N, (conj (x j)).im ≠ 0 := fun j ↦ by simp; linarith [hx j]
  let f1 (j : Fin N) := (-Complex.I * s j i) • invSubLp 1 (hx j).ne'
  let f2 (j : Fin N) := (Complex.I * vecConj (s j) i) • invSubLp 1 (hne j)
  let targetLp : Lp ℂ 2 (volume : Measure ℝ) := ∑ j : Fin N, f1 j + ∑ j : Fin N, f2 j
  let post := BesselPotentialSpace.postcomp ℝ r 2 L (ratSolPerturbBessel r hr s x hx)
  let drv := BesselPotentialSpace.derivCLM r post
  let hilb := BesselPotentialSpace.hilbertTransformCLM (r - 1) drv
  let inc := BesselPotentialSpace.inclusion (sub_nonneg.2 hr1) hilb
  have hinc : inc.toLp = targetLp := by
    refine (Lp.fourierTransformₗᵢ ℝ ℂ).injective (Lp.ext ?_)
    have hF_post : (𝓕 post.toLp : Lp ℂ 2 volume) =ᵐ[volume] fun ξ : ℝ ↦
        (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * ∑ j : Fin N,
          (cauchyFourier (x j) ξ * s j i + cauchyFourierPos (x j) ξ * vecConj (s j) i) := by
      rw [BesselPotentialSpace.toLp_postcomp, fourier_compLp_linear, ratSolPerturbBessel_def]
      filter_upwards [L.coeFn_compLp _, fourier_toBesselPotentialSpace_toLp hr
          (memHomSobolev_ratSolPerturbLp hr s x hx), fourier_ratSolPerturbLp s x hx] with
        ξ hL fb fp
      rw [hL, fb, fp, map_smul, smul_eq_mul]; congr 1
      change (∑ j : Fin N, (cauchyFourier (x j) ξ • s j +
        cauchyFourierPos (x j) ξ • vecConj (s j))) i = _
      simp [Finset.sum_apply, mul_comm]
    have hF_tgt : (𝓕 targetLp : Lp ℂ 2 volume) =ᵐ[volume] fun ξ : ℝ ↦
        ∑ j : Fin N, (-(2 * Real.pi * Complex.I * (ξ : ℂ))) *
          ((-Complex.I * s j i) * cauchyFourier (x j) ξ +
           (Complex.I * vecConj (s j) i) * cauchyFourierPos (x j) ξ) := by
      have hFl : 𝓕 targetLp = ∑ j : Fin N, 𝓕 (f1 j) + ∑ j : Fin N, 𝓕 (f2 j) := by
        simp only [targetLp, FourierTransform.fourier_add, FourierTransform.fourier_sum]
      rw [hFl]
      filter_upwards [Lp.coeFn_add (∑ j : Fin N, 𝓕 (f1 j)) (∑ j : Fin N, 𝓕 (f2 j)),
        Lp.coeFn_fun_finsetSum univ (fun j ↦ 𝓕 (f1 j)),
        Lp.coeFn_fun_finsetSum univ (fun j ↦ 𝓕 (f2 j)),
        eventually_all.2 fun j ↦ Lp.coeFn_smul (-Complex.I * s j i) (𝓕 (invSubLp 1 (hx j).ne')),
        eventually_all.2 fun j ↦
          Lp.coeFn_smul (Complex.I * vecConj (s j) i) (𝓕 (invSubLp 1 (hne j))),
        eventually_all.2 fun j ↦ fourier_invSubLp_of_pos 1 (hx j),
        eventually_all.2 fun j ↦ fourier_invSubLp_conj_one (hx j)] with
        ξ hadd hs1 hs2 hm1 hm2 hf1 hf2
      rw [hadd, Pi.add_apply, hs1, hs2, ← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      change ((𝓕 ((-Complex.I * s j i) • invSubLp 1 (hx j).ne') : Lp ℂ 2 volume) ξ +
        (𝓕 ((Complex.I * vecConj (s j) i) • invSubLp 1 (hne j)) : Lp ℂ 2 volume) ξ) = _
      rw [FourierTransform.fourier_smul, FourierTransform.fourier_smul, hm1 j, hm2 j, Pi.smul_apply,
        Pi.smul_apply, hf1 j, hf2 j]
      simp only [smul_eq_mul, pow_one, Nat.factorial_one, Nat.cast_one, mul_one]
      rw [show (-1 : ℂ)⁻¹ = -1 by norm_num]; ring
    have hH := BesselPotentialSpace.fourier_toLp_fourierMultiplierCLM (r - 1)
      (TauCeti.rieszSymbolLp (1 : ℝ)) drv
    rw [← BesselPotentialSpace.hilbertTransformCLM_def] at hH
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ)),
      BesselPotentialSpace.fourier_toLp_inclusion (sub_nonneg.2 hr1) hilb,
      Lp.coeFn_lpSMul (r := 2) (TauCeti.rieszSymbolLp (1 : ℝ)) (𝓕 drv.toLp),
      TauCeti.coeFn_rieszSymbolLp (1 : ℝ),
      BesselPotentialSpace.fourier_toLp_derivCLM r post,
      hF_post, hF_tgt] with ξ hξ0 hinc' hsmul hriesz hd hp ht
    change (𝓕 inc.toLp : Lp ℂ 2 volume) ξ = (𝓕 targetLp : Lp ℂ 2 volume) ξ
    rw [hinc', hH, hsmul, Pi.smul_apply', hriesz, TauCeti.rieszSymbol_apply, hd, hp, ht]
    have hfac : (((1 + |ξ| ^ 2) ^ ((0 - (r - 1)) / 2) : ℝ) : ℂ) *
        (((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) * (((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) =
        (ξ : ℂ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
      have hpow : (1 + ξ ^ 2) ^ ((0 - (r - 1)) / 2) * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) *
          (1 + ξ ^ 2) ^ (r / 2) = 1 := by
        rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
        have hexp : (0 - (r - 1)) / 2 + -1 / 2 + r / 2 = (0 : ℝ) := by ring
        rw [hexp, Real.rpow_zero]
      rw [sq_abs]; linear_combination ξ * hpow
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial, one_mul, Real.norm_eq_abs]
    have hmul : (((1 + |ξ| ^ 2) ^ ((0 - (r - 1)) / 2) : ℝ) : ℂ) *
        (-Complex.I * ((ξ / |ξ| : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * (((ξ * (1 + ξ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ)) *
            ((((1 + ξ ^ 2) ^ (r / 2) : ℝ) : ℂ) * ∑ j : Fin N,
              (cauchyFourier (x j) ξ * s j i + cauchyFourierPos (x j) ξ * vecConj (s j) i)))) =
        (-Complex.I * ((ξ / |ξ| : ℝ) : ℂ) * (2 * Real.pi * Complex.I * (ξ : ℂ))) *
          ∑ j : Fin N, (cauchyFourier (x j) ξ * s j i +
            cauchyFourierPos (x j) ξ * vecConj (s j) i) := by
      linear_combination (-Complex.I * ((ξ / |ξ| : ℝ) : ℂ) * (2 * Real.pi * Complex.I) *
        ∑ j : Fin N, (cauchyFourier (x j) ξ * s j i +
          cauchyFourierPos (x j) ξ * vecConj (s j) i)) * hfac
    rw [hmul, mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
    rcases lt_or_gt_of_ne hξ0 with hlt | hgt
    · have hp0 : cauchyFourierPos (x j) ξ = 0 := by
        rw [cauchyFourierPos_def, ite_eq_right (fun h ↦ by linarith)]
      rw [hp0, abs_of_neg hlt, div_neg, div_self hlt.ne, Complex.ofReal_neg, Complex.ofReal_one]
      ring
    · have hn0 : cauchyFourier (x j) ξ = 0 := by
        rw [cauchyFourier_def, ite_eq_right (fun h ↦ by linarith)]
      rw [hn0, abs_of_pos hgt, div_self hgt.ne', Complex.ofReal_one]
      ring
  rw [hinc]
  filter_upwards [Lp.coeFn_add (∑ j : Fin N, f1 j) (∑ j : Fin N, f2 j),
    Lp.coeFn_fun_finsetSum univ f1, Lp.coeFn_fun_finsetSum univ f2,
    eventually_all.2 fun j ↦ Lp.coeFn_smul (-Complex.I * s j i) (invSubLp 1 (hx j).ne'),
    eventually_all.2 fun j ↦ Lp.coeFn_smul (Complex.I * vecConj (s j) i) (invSubLp 1 (hne j)),
    eventually_all.2 fun j ↦ coeFn_invSubLp 1 (hx j).ne',
    eventually_all.2 fun j ↦ coeFn_invSubLp 1 (hne j)] with u hadd hs1 hs2 hm1 hm2 hi1 hi2
  rw [hadd, Pi.add_apply, hs1, hs2, halfLaplacianRatSpin_def]
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1 <;> exact sum_congr rfl fun j _ ↦ by
    first | (dsimp only [f1]; rw [hm1 j, Pi.smul_apply, hi1 j, smul_eq_mul, div_eq_mul_inv]; ring)
          | (dsimp only [f2]; rw [hm2 j, Pi.smul_apply, hi2 j, smul_eq_mul, div_eq_mul_inv]; ring)

end Papers.arxiv_2502_08604
