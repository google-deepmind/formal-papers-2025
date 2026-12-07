module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.ColeHopfSOCP
public import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
public import PaperLib.Probability.LinearQuadraticGaussian.Picard
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Measure.NNReal

/-!
# Joint Non-Vacuity Witnesses for Cole-Hopf SDE Verification and Section 4.3 SOCP

This module constructs two concrete `MultiWienerSpace (Fin d)` joint non-vacuity witnesses (`d ≥ 1`)
satisfying all hypotheses simultaneously on genuine continuous-time filtered Brownian diffusions:

- `coleHopf_gaussian_diffusion_sde_witness`: inhabits `IsC12On s T v`, `IsDiffusionSDESolution`
  for `gaussianSdePath`, `quadHjbOp = 0`, nonzero spatial Hessian, and the general Cole-Hopf
  verification identity `coleHopf_stochastic_verification`.
- `riccatiColeHopfValue` and `riccati_socp_joint_witness`: inhabits `IsC12On 0 T v`,
  `quadHjbOp = 0`, `v T = g`, nonzero spatial Hessian, `IsSocpAdmissibleControl` for both `u = 0`
  and the closed-loop optimal feedback
  `u^*(t, x) = -c \sigma(t, x)^\top \partial_x v(t, x)` (via `linearItoSDE` Picard solutions),
  `socp_optimal_feedback_eq`, `socp_optimal_feedback_isMinOn`, `coleHopf_stochastic_verification`,
  and `coleHopf_socp_zero_control_init_eq`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix.Norms.Frobenius ENNReal NNReal Topology

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

section GaussianColeHopfWitness

private lemma memLp_multiWienerCoord {d : ℕ} (j : Fin d) (t : ℝ≥0) :
    MemLp (multiWienerCoord j t) 2 (multiWienerMeasure (Fin d)) := by
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hcW : ∀ᵐ ω ∂(multiWienerMeasure (Fin d)), Continuous (fun r ↦ multiWienerCoord j r ω) :=
    .of_forall (continuous_multiWienerCoord j)
  have h1 := (hW.coord_isFilteredPreBrownianReal j).memLp_itoIntegral hcW
    (TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩) t
  have h2 := ((hW.coord_isFilteredPreBrownianReal j).itoIntegral_one_indist hcW).ae_eq_eval t
  exact h1.ae_eq h2

private lemma isLinearItoSDESolution_gaussianSdePath {d : ℕ} (b₀ : Euc d) (σ₀ : Mat d d)
    (x : Euc d) :
    IsLinearItoSDESolution (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d))
      (multiWienerMeasure (Fin d))
      (isFilteredIndepPreBrownian_multiWiener (Fin d)).coord_isFilteredPreBrownianReal
      0 (fun _ _ ↦ b₀) 0 (fun k _ _ ↦ WithLp.toLp 2 fun i ↦ σ₀ i k) (fun _ ↦ x)
      (gaussianSdePath b₀ σ₀ x) := by
  let ℱ := multiWienerFiltration (Fin d)
  let W := multiWienerCoord (κ := Fin d)
  let P := multiWienerMeasure (Fin d)
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin d)
  rw [isLinearItoSDESolution_iff]
  intro i
  have hrew_X : (fun (t : ℝ≥0) ω ↦ (gaussianSdePath b₀ σ₀ x t ω).ofLp i) =
      fun (t : ℝ≥0) ω ↦ x i + (t : ℝ) * b₀ i + ∑ j : Fin d, σ₀ i j * W j t ω := by
    ext t ω
    rw [gaussianSdePath_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, toEuclideanLin_coord]
    dsimp only [W]
  have hrew_b : (fun (s : ℝ≥0) ω ↦
      Matrix.mulVec ((0 : ℝ≥0 → Mat d d) s) (gaussianSdePath b₀ σ₀ x s ω).ofLp i + b₀.ofLp i) =
      fun _ _ ↦ b₀ i := by
    ext s ω; simp [Matrix.zero_mulVec]
  have hrew_σ : (fun (k : Fin d) (s : ℝ≥0) ω ↦
      Matrix.mulVec ((0 : Fin d → ℝ≥0 → Mat d d) k s) (gaussianSdePath b₀ σ₀ x s ω).ofLp i +
        (WithLp.toLp 2 (fun i' ↦ σ₀ i' k)).ofLp i) = fun k _ _ ↦ σ₀ i k := by
    ext k s ω; simp [Matrix.zero_mulVec]
  rw [hrew_X, hrew_b, hrew_σ]
  have hX_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦
      x i + (t : ℝ) * b₀ i + ∑ j : Fin d, σ₀ i j * W j t ω) := fun ω ↦
    (continuous_const.add (NNReal.continuous_coe.mul continuous_const)).add
      (continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (continuous_multiWienerCoord j ω))
  have hX_ad : StronglyAdapted ℱ (fun (t : ℝ≥0) ω ↦
      x i + (t : ℝ) * b₀ i + ∑ j : Fin d, σ₀ i j * W j t ω) := fun t ↦ by
    let : MeasurableSpace (MultiWienerSpace (Fin d)) := ℱ t
    exact ((measurable_const.add measurable_const).add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_const.mul (adapted_multiWienerCoord j t))).stronglyMeasurable
  rw [isMultiItoProcess_iff]
  refine ⟨stronglyMeasurable_const, memLp_const _,
    hX_ad.isStronglyPredictable_of_continuous hX_cont, .of_forall hX_cont, fun t ↦ ?_,
    TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
    fun j ↦ TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩,
    fun t ↦ ?_⟩
  · exact ((memLp_const _).add (memLp_const _)).add
      (memLp_finsetSum _ fun j _ ↦ (memLp_multiWienerCoord j t).const_mul (σ₀ i j))
  · have hconst (k : Fin d) :
        (hW.coord_isFilteredPreBrownianReal k).itoIntegral (fun _ _ ↦ σ₀ i k) t =ᵐ[P]
          fun ω ↦ σ₀ i k * W k t ω := by
      have hid := ((hW.coord_isFilteredPreBrownianReal k).itoIntegral_const_indist
        (.of_forall (continuous_multiWienerCoord k)) (ξ := fun _ ↦ σ₀ i k)
        stronglyMeasurable_const (memLp_const _)).ae_eq_eval t
      filter_upwards [hid] with ω hω
      simpa [W, multiWienerCoord_zero] using hω
    have hint_b : ∫ _ in Set.Ioc 0 t, b₀ i ∂nnvolume = (t : ℝ) * b₀ i := by
      rw [setIntegral_const, Measure.real_def, TauCeti.nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal,
        smul_eq_mul]
    filter_upwards [ae_all_iff.mpr hconst] with ω hω
    simp_rw [hint_b, hω]

private lemma contDiff_gaussianColeHopfValue {d : ℕ} (b₀ α : Euc d) (σ₀ : Mat d d)
    (c T : ℝ) : ContDiff ℝ 2 (Function.uncurry (gaussianColeHopfValue b₀ α σ₀ c T)) := by
  have hlin : ContDiff ℝ 2 (fun p : ℝ × Euc d ↦
      inner ℝ α p.2 + (T - p.1) * gaussianColeHopfRate b₀ α σ₀) :=
    ((innerSL ℝ α).contDiff.comp contDiff_snd).add
      ((contDiff_const.sub contDiff_fst).mul contDiff_const)
  have hpos : ∀ p : ℝ × Euc d, 1 + Real.exp (inner ℝ α p.2 +
      (T - p.1) * gaussianColeHopfRate b₀ α σ₀) ≠ 0 := fun _ ↦ by positivity
  have heq : Function.uncurry (gaussianColeHopfValue b₀ α σ₀ c T) = fun p : ℝ × Euc d ↦
      -(1 / c ^ 2) * Real.log (1 + Real.exp (inner ℝ α p.2 +
        (T - p.1) * gaussianColeHopfRate b₀ α σ₀)) := by
    ext ⟨t, y⟩; simp [gaussianColeHopfValue_apply, gaussianColeHopfRate_apply]
  rw [heq]
  exact contDiff_const.mul ((contDiff_const.add (Real.contDiff_exp.comp hlin)).log hpos)

/-- Joint non-vacuity witness on `MultiWienerSpace (Fin d)` (`d ≥ 1`) satisfying all hypotheses of
`coleHopf_stochastic_verification`, `IsC12On`, `IsDiffusionSDESolution`, `quadHjbOp = 0`, and
non-vanishing spatial Hessian (`α ≠ 0`). -/
theorem coleHopf_gaussian_diffusion_sde_witness {d : ℕ} (hd : 1 ≤ d) (b₀ α : Euc d)
    (σ₀ : Mat d d) {c s T : ℝ} (hc : c ≠ 0) (hs : s ∈ Set.Icc 0 T) (x : Euc d) :
    let T₀ : ℝ≥0 := ⟨T - s, sub_nonneg.mpr hs.2⟩
    let v := gaussianColeHopfValue b₀ α σ₀ c T
    let g : Euc d → ℝ := fun y ↦ -(1 / c ^ 2) * Real.log (1 + Real.exp (inner ℝ α y))
    let X := gaussianSdePath b₀ σ₀ x
    IsC12On s T v ∧
    IsDiffusionSDESolution (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d))
      (multiWienerMeasure (Fin d)) (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) s T₀ (fun _ ↦ x) X ∧
    (∀ t : ℝ, ∀ y : Euc d, quadHjbOp (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) c v t y = 0) ∧
    (∀ y : Euc d, v T y = g y) ∧
    (α ≠ 0 → hessianX v 0 0 ≠ 0) ∧
    (∃ α₀ : Euc d, hessianX (gaussianColeHopfValue b₀ α₀ σ₀ c T) 0 0 ≠ 0) ∧
    Integrable (fun ω ↦ Real.exp (-c ^ 2 * g (X T₀ ω))) (multiWienerMeasure (Fin d)) ∧
    v s x = -(1 / c ^ 2) * Real.log (∫ ω, Real.exp (-c ^ 2 * g (X T₀ ω))
      ∂(multiWienerMeasure (Fin d))) := by
  extract_lets T₀ v g X
  let ℱ := multiWienerFiltration (Fin d)
  let W := multiWienerCoord (κ := Fin d)
  let P := multiWienerMeasure (Fin d)
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hX : IsDiffusionSDESolution ℱ W P (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) s T₀ (fun _ ↦ x) X := by
    refine isDiffusionSDESolution_of_isLinearItoSDESolution hW
      (fun k ↦ .of_forall (continuous_multiWienerCoord k))
      (isLinearItoSDESolution_gaussianSdePath b₀ σ₀ x) s T₀ ?_ ?_
    · exact .of_forall fun ω r _ i ↦ by simp
    · intro r _ ω i k; simp
  have hv : IsC12On s T v := IsC12On.of_contDiff s T (contDiff_gaussianColeHopfValue b₀ α σ₀ c T)
  have hpde : ∀ t : ℝ, ∀ y : Euc d, quadHjbOp (fun _ _ ↦ b₀) (fun _ _ ↦ σ₀) c v t y = 0 :=
    quadHjbOp_gaussianColeHopfValue b₀ α σ₀ hc T
  have hterm : ∀ y : Euc d, v T y = g y := fun y ↦ by simp [v, g, gaussianColeHopfValue_apply]
  have hH_lp : ∀ k : Fin d, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦ ∑ i : Fin d,
        partialX i (coleHopfExp c v) (s + (r : ℝ)) (X r ω) * σ₀ i k) r)
      2 ((timeMeasure T₀).prod P) := by
    let u : Euc d := σ₀.transpose.toEuclideanLin α
    let z₀ : ℝ := inner ℝ α x + (T - s) * gaussianColeHopfRate b₀ α σ₀
    let a₀ : ℝ := -(1 / 2 : ℝ) * ‖u‖ ^ 2
    let E (r : ℝ≥0) (ω : MultiWienerSpace (Fin d)) : ℝ :=
      Real.exp (z₀ + a₀ * (r : ℝ) + ∑ j : Fin d, u j * W j r ω)
    have hE_eq (r : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
        gaussianColeHopfExpTerm b₀ α σ₀ T (s + (r : ℝ)) (X r ω) = E r ω := by
      rw [gaussianColeHopfExpTerm_apply]
      dsimp only [E]
      rw [show inner ℝ α (X r ω) = inner ℝ α x + (r : ℝ) * inner ℝ α b₀ +
          ∑ j : Fin d, u j * W j r ω by
        simp only [X, gaussianSdePath_apply, inner_add_right, real_inner_smul_right]
        rw [real_inner_comm (σ₀.toEuclideanLin _) α, inner_toEuclideanLin_eq_transpose]
        simp only [u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]; rfl]
      congr 1; dsimp only [z₀, a₀]; rw [gaussianColeHopfRate_apply]; dsimp only [u]; ring
    have hsum_eq (k : Fin d) (r : ℝ≥0) (ω : MultiWienerSpace (Fin d)) :
        (∑ i : Fin d, partialX i (coleHopfExp c v) (s + (r : ℝ)) (X r ω) * σ₀ i k) =
          E r ω * u k := by
      have hterm_i (i : Fin d) :
          partialX i (coleHopfExp c v) (s + (r : ℝ)) (X r ω) = E r ω * α i := by
        rw [partialX_apply, ← spatialPartial_apply,
          coleHopfExp_gaussianColeHopfValue b₀ α σ₀ T hc,
          spatialPartial_gaussianColeHopfDenom, hE_eq]
      simp_rw [hterm_i, show u k = ∑ i : Fin d, σ₀ i k * α i by
        simp [u, toEuclideanLin_coord, Matrix.transpose_apply], Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hE_cont (ω : MultiWienerSpace (Fin d)) : Continuous (fun r : ℝ≥0 ↦ E r ω) :=
      Real.continuous_exp.comp ((continuous_const.add
        (continuous_const.mul NNReal.continuous_coe)).add
        (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (continuous_multiWienerCoord j ω)))
    have hE_ad : StronglyAdapted ℱ E := fun t ↦ by
      let : MeasurableSpace (MultiWienerSpace (Fin d)) := ℱ t
      exact (Real.continuous_exp.measurable.comp ((measurable_const.add measurable_const).add
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul (adapted_multiWienerCoord j t)))).stronglyMeasurable
    have hE_L2 (r : ℝ≥0) : MemLp (E r) 2 P ∧
        ∫ ω, (E r ω) ^ 2 ∂P = Real.exp (2 * z₀ + (r : ℝ) * ‖u‖ ^ 2) := by
      have hsq : ∀ ω, (E r ω) ^ 2 = Real.exp ((2 * z₀ + 2 * a₀ * (r : ℝ)) +
          ∑ j : Fin d, (2 * u j) * W j r ω) := fun ω ↦ by
        dsimp only [E]; rw [← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat, mul_add, Finset.mul_sum, mul_assoc]
      obtain ⟨hInt, hEq⟩ := integrable_and_integral_exp_linear_multiWiener
        (2 * z₀ + 2 * a₀ * (r : ℝ)) (fun j ↦ 2 * u j) r
      refine ⟨(memLp_two_iff_integrable_sq
        ((hE_ad r).mono (ℱ.le r)).aestronglyMeasurable).mpr
          (by simpa only [hsq] using hInt), ?_⟩
      simp_rw [hsq]
      rw [hEq, show ∑ j : Fin d, (2 * u j) ^ 2 = 4 * ‖u‖ ^ 2 by
        rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by simp [Real.norm_eq_abs]; ring]
      dsimp only [a₀]; congr 1; ring
    intro k
    have hbi : BrownianIntegrable ℱ P (fun r ω ↦ E r ω * u k) :=
      brownianIntegrable_of_uniform_L2_bound
        ((hE_ad.isStronglyPredictable_of_continuous hE_cont).mul_const (u k)) fun S ↦
        ⟨(u k) ^ 2 * Real.exp (2 * z₀ + (S : ℝ) * ‖u‖ ^ 2), fun r hr ↦ by
          obtain ⟨hmem, hsq⟩ := hE_L2 r
          refine ⟨hmem.mul_const (u k), ?_⟩
          rw [show ∫ ω, (E r ω * u k) ^ 2 ∂P = (u k) ^ 2 * ∫ ω, (E r ω) ^ 2 ∂P by
            simp_rw [mul_pow, mul_comm _ ((u k) ^ 2), integral_const_mul], hsq]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            nlinarith [show (r : ℝ) ≤ (S : ℝ) from NNReal.coe_le_coe.mpr hr, sq_nonneg ‖u‖]))
            (sq_nonneg _)⟩
    have hmem_raw : MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ E r ω * u k)
        2 ((timeMeasure T₀).prod P) := by
      simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hbi.memLp T₀
    have hae_ioc : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ∈ Set.Ioc 0 T₀ := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    refine hmem_raw.ae_eq (hae_ioc.mono fun ⟨r, ω⟩ hr ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr.2), hsum_eq]
  obtain ⟨hInt, hEq⟩ := coleHopf_stochastic_verification hc hs x hX hv
    (fun t _ y ↦ hpde t y) hterm hH_lp
  refine ⟨hv, hX, hpde, hterm, hessianX_gaussianColeHopfValue_ne_zero b₀ α σ₀ hc T,
    ⟨EuclideanSpace.single ⟨0, hd⟩ 1, hessianX_gaussianColeHopfValue_ne_zero b₀ _ σ₀ hc T fun h0 ↦
      by simpa using congr_arg (fun w : Euc d ↦ w ⟨0, hd⟩) h0⟩, hInt, hEq⟩

end GaussianColeHopfWitness

section RiccatiSocpWitness

/-- Explicit quadratic-logarithmic HJB/Cole-Hopf value function for `b = 0`, `σ = I_d`,
`g(x) = ‖x‖² / (2 c²)`: `v(t, x) = ‖x‖² / (2 c² (T - t + 1)) + (d / (2 c²)) log(T - t + 1)`. -/
noncomputable def riccatiColeHopfValue (d : ℕ) (c T t : ℝ) (x : Euc d) : ℝ :=
  ‖x‖ ^ 2 / (2 * c ^ 2 * (T - t + 1)) + ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - t + 1)

theorem riccatiColeHopfValue_def (d : ℕ) (c T : ℝ) :
    riccatiColeHopfValue d c T = fun t x ↦
      ‖x‖ ^ 2 / (2 * c ^ 2 * (T - t + 1)) + ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - t + 1) := by
  rfl

@[simp, grind =]
theorem riccatiColeHopfValue_apply (d : ℕ) (c T t : ℝ) (x : Euc d) :
    riccatiColeHopfValue d c T t x =
      ‖x‖ ^ 2 / (2 * c ^ 2 * (T - t + 1)) + ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - t + 1) := by
  rfl

private lemma partialT_riccatiColeHopfValue {d : ℕ} {c T t : ℝ} (hc : c ≠ 0) (ht : t < T + 1)
    (x : Euc d) :
    DifferentiableAt ℝ (fun s ↦ riccatiColeHopfValue d c T s x) t ∧
    partialT (riccatiColeHopfValue d c T) t x =
      ‖x‖ ^ 2 / (2 * c ^ 2 * (T - t + 1) ^ 2) - (d : ℝ) / (2 * c ^ 2 * (T - t + 1)) := by
  have hφ_pos : 0 < T - t + 1 := by linarith
  have hφ_ne : T - t + 1 ≠ 0 := hφ_pos.ne'
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have hφ : HasDerivAt (fun s : ℝ ↦ T - s + 1) (-1) t := by
    simpa using (((hasDerivAt_id t).const_sub T).add_const 1)
  have hd1 : HasDerivAt (fun s : ℝ ↦ (‖x‖ ^ 2 / (2 * c ^ 2)) * (T - s + 1)⁻¹)
      ((‖x‖ ^ 2 / (2 * c ^ 2)) * (-(-1) / (T - t + 1) ^ 2)) t :=
    (hφ.inv hφ_ne).const_mul _
  have hd2 : HasDerivAt (fun s : ℝ ↦ ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - s + 1))
      (((d : ℝ) / (2 * c ^ 2)) * (-1 / (T - t + 1))) t :=
    (hφ.log hφ_ne).const_mul _
  have hsum : HasDerivAt (fun s ↦ riccatiColeHopfValue d c T s x)
      ((‖x‖ ^ 2 / (2 * c ^ 2)) * (-(-1) / (T - t + 1) ^ 2) +
        ((d : ℝ) / (2 * c ^ 2)) * (-1 / (T - t + 1))) t :=
    (hd1.add hd2).congr_of_eventuallyEq (.of_forall fun s ↦ by
      simp only [Pi.add_apply, riccatiColeHopfValue_apply, div_eq_mul_inv, mul_inv]; ring)
  refine ⟨hsum.differentiableAt, ?_⟩
  rw [partialT_apply, hsum.deriv]
  field_simp [hc2, hφ_ne]
  ring

private lemma partialX_riccatiColeHopfValue {d : ℕ} (c T t : ℝ) (i : Fin d) (y : Euc d) :
    partialX i (riccatiColeHopfValue d c T) t y = y i / (c ^ 2 * (T - t + 1)) := by
  by_cases hφ : T - t + 1 = 0
  · have hzero : riccatiColeHopfValue d c T t = fun _ ↦ (0 : ℝ) := by
      ext z; simp [riccatiColeHopfValue_apply, hφ]
    rw [partialX_apply, hzero, (hasFDerivAt_const (0 : ℝ) y).fderiv]
    simp [hφ]
  · have hd : HasFDerivAt (fun z : Euc d ↦ ‖z‖ ^ 2 / (2 * c ^ 2 * (T - t + 1)) +
        ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - t + 1))
        ((2 * c ^ 2 * (T - t + 1))⁻¹ • (2 • innerSL ℝ y)) y := by
      have hsq : HasFDerivAt (fun z : Euc d ↦ ‖z‖ ^ 2) (2 • innerSL ℝ y) y := by
        simpa [fderiv_norm_sq_apply] using
          ((contDiff_norm_sq (𝕜 := ℝ) (E := Euc d) (n := 2)).differentiable
            (by norm_num) y).hasFDerivAt
      simpa only [div_eq_mul_inv, mul_comm _ (2 * c ^ 2 * (T - t + 1))⁻¹] using
        (hsq.const_mul (2 * c ^ 2 * (T - t + 1))⁻¹).add_const _
    rw [partialX_apply, show riccatiColeHopfValue d c T t =
        fun z : Euc d ↦ ‖z‖ ^ 2 / (2 * c ^ 2 * (T - t + 1)) +
          ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - t + 1) from rfl, hd.fderiv]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
    rw [show inner ℝ y (EuclideanSpace.single i (1 : ℝ)) = y i by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]]
    rw [nsmul_eq_mul, Nat.cast_ofNat,
      show 2 * c ^ 2 * (T - t + 1) = 2 * (c ^ 2 * (T - t + 1)) by ring, mul_inv,
      show 2⁻¹ * (c ^ 2 * (T - t + 1))⁻¹ * (2 * y i) =
        (2⁻¹ * 2) * (y i * (c ^ 2 * (T - t + 1))⁻¹) by ring,
      inv_mul_cancel₀ two_ne_zero, one_mul, div_eq_mul_inv]

private lemma gradX_riccatiColeHopfValue {d : ℕ} (c T t : ℝ) (y : Euc d) :
    gradX (riccatiColeHopfValue d c T) t y = (1 / (c ^ 2 * (T - t + 1))) • y := by
  ext i
  rw [gradX_apply, ← partialX_apply, partialX_riccatiColeHopfValue, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma hessianX_riccatiColeHopfValue {d : ℕ} (c T t : ℝ) (y : Euc d) (i j : Fin d) :
    hessianX (riccatiColeHopfValue d c T) t y i j =
      if i = j then 1 / (c ^ 2 * (T - t + 1)) else 0 := by
  have hfn : spatialPartial j (riccatiColeHopfValue d c T t) =
      fun z : Euc d ↦ (1 / (c ^ 2 * (T - t + 1))) * EuclideanSpace.proj j z := by
    ext z
    have hpt := partialX_riccatiColeHopfValue c T t j z
    rw [partialX_apply, ← spatialPartial_apply] at hpt
    rw [hpt, PiLp.proj_apply]
    ring
  have hd : HasFDerivAt (fun z : Euc d ↦ (1 / (c ^ 2 * (T - t + 1))) * EuclideanSpace.proj j z)
      ((1 / (c ^ 2 * (T - t + 1))) • (EuclideanSpace.proj (𝕜 := ℝ) j : Euc d →L[ℝ] ℝ)) y :=
    (EuclideanSpace.proj (𝕜 := ℝ) j : Euc d →L[ℝ] ℝ).hasFDerivAt.const_mul _
  rw [hessianX_apply, spatialPartial_apply, hfn, hd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, PiLp.proj_apply]
  change (1 / (c ^ 2 * (T - t + 1))) * (EuclideanSpace.single i (1 : ℝ)) j = _
  simp only [PiLp.single_apply, mul_ite, mul_one, mul_zero, eq_comm (a := j) (b := i)]

private lemma isC12On_riccatiColeHopfValue {d : ℕ} {c T : ℝ} (hc : c ≠ 0) :
    IsC12On 0 T (riccatiColeHopfValue d c T) := by
  have hφ_pos : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Euc d)), 0 < T - p.1 + 1 :=
    fun p hp ↦ by linarith [hp.1.2]
  have hφ_ne : ∀ p ∈ Set.Icc (0 : ℝ) T ×ˢ (Set.univ : Set (Euc d)), T - p.1 + 1 ≠ 0 :=
    fun p hp ↦ (hφ_pos p hp).ne'
  have hcont_φ : ContinuousOn (fun p : ℝ × Euc d ↦ T - p.1 + 1) (Set.Icc 0 T ×ˢ Set.univ) :=
    ((continuous_const.sub continuous_fst).add continuous_const).continuousOn
  have hcont_norm : ContinuousOn (fun p : ℝ × Euc d ↦ ‖p.2‖ ^ 2) (Set.Icc 0 T ×ˢ Set.univ) :=
    (continuous_snd.norm.pow 2).continuousOn
  refine ⟨fun t ht x ↦ (partialT_riccatiColeHopfValue hc (by linarith [ht.2]) x).1,
    fun t _ ↦ ((contDiff_norm_sq (𝕜 := ℝ) (E := Euc d) (n := 2)).div_const _).add contDiff_const,
    ?_, ?_, fun i ↦ ?_, fun i j ↦ ?_⟩
  · have hval : ContinuousOn (fun p : ℝ × Euc d ↦
        ‖p.2‖ ^ 2 / (2 * c ^ 2 * (T - p.1 + 1)) +
          ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - p.1 + 1)) (Set.Icc 0 T ×ˢ Set.univ) :=
      (hcont_norm.div (continuousOn_const.mul hcont_φ)
        fun p hp ↦ mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)) (hφ_ne p hp)).add
        (continuousOn_const.mul (Real.continuousOn_log.comp hcont_φ fun p hp ↦ hφ_ne p hp))
    exact hval.congr fun ⟨t, y⟩ _ ↦ by simp [riccatiColeHopfValue_apply]
  · have hpt : ContinuousOn (fun p : ℝ × Euc d ↦
        ‖p.2‖ ^ 2 / (2 * c ^ 2 * (T - p.1 + 1) ^ 2) -
          (d : ℝ) / (2 * c ^ 2 * (T - p.1 + 1))) (Set.Icc 0 T ×ˢ Set.univ) :=
      (hcont_norm.div (continuousOn_const.mul (hcont_φ.pow 2)) fun p hp ↦
        mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc))
          (pow_ne_zero 2 (hφ_ne p hp))).sub
        (continuousOn_const.div (continuousOn_const.mul hcont_φ) fun p hp ↦
          mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hc)) (hφ_ne p hp))
    exact hpt.congr fun ⟨t, y⟩ hp ↦
      (partialT_riccatiColeHopfValue hc (by linarith [hp.1.2]) y).2
  · have hpx : ContinuousOn (fun p : ℝ × Euc d ↦
        (EuclideanSpace.proj i p.2) / (c ^ 2 * (T - p.1 + 1))) (Set.Icc 0 T ×ˢ Set.univ) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd).continuousOn.div
        (continuousOn_const.mul hcont_φ)
        fun p hp ↦ mul_ne_zero (pow_ne_zero 2 hc) (hφ_ne p hp)
    exact hpx.congr fun ⟨t, y⟩ _ ↦ by
      change partialX i (riccatiColeHopfValue d c T) t y = _
      rw [partialX_riccatiColeHopfValue]; rfl
  · have hhx : ContinuousOn (fun p : ℝ × Euc d ↦
        if i = j then 1 / (c ^ 2 * (T - p.1 + 1)) else 0) (Set.Icc 0 T ×ˢ Set.univ) := by
      by_cases hij : i = j
      · simp only [hij, ↓reduceIte]
        exact continuousOn_const.div (continuousOn_const.mul hcont_φ)
          fun p hp ↦ mul_ne_zero (pow_ne_zero 2 hc) (hφ_ne p hp)
      · simp only [hij, ↓reduceIte]; exact continuousOn_const
    exact hhx.congr fun ⟨t, y⟩ _ ↦ hessianX_riccatiColeHopfValue c T t y i j

private lemma toEuclideanLin_one {d : ℕ} (y : Euc d) :
    (1 : Mat d d).toEuclideanLin y = y := by
  ext i; simp

private lemma quadHjbOp_riccatiColeHopfValue {d : ℕ} {c T t : ℝ} (hc : c ≠ 0) (ht : t < T + 1)
    (y : Euc d) :
    quadHjbOp (fun _ _ ↦ 0) (fun _ _ ↦ (1 : Mat d d)) c (riccatiColeHopfValue d c T) t y = 0 := by
  have hφ_ne : T - t + 1 ≠ 0 := by linarith
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  have htr : Matrix.trace ((1 : Mat d d) * (1 : Mat d d).transpose *
      hessianX (riccatiColeHopfValue d c T) t y) = (d : ℝ) / (c ^ 2 * (T - t + 1)) := by
    rw [Matrix.transpose_one, Matrix.one_mul, Matrix.one_mul, Matrix.trace]
    simp only [Matrix.diag, hessianX_riccatiColeHopfValue, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, one_mul]
  have hnorm : ‖((1 : Mat d d).transpose.toEuclideanLin
      (gradX (riccatiColeHopfValue d c T) t y))‖ ^ 2 =
      ‖y‖ ^ 2 / (c ^ 4 * (T - t + 1) ^ 2) := by
    rw [Matrix.transpose_one, toEuclideanLin_one, gradX_riccatiColeHopfValue, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hc2, hφ_ne]
  rw [quadHjbOp_apply, (partialT_riccatiColeHopfValue hc ht y).2, inner_zero_left, htr, hnorm]
  field_simp [hc2, hφ_ne]
  ring

private lemma measurePreserving_coe_Ioc_Icc_wit (T₀ : ℝ≥0) :
    MeasurePreserving ((↑) : ℝ≥0 → ℝ)
      (nnvolume.restrict (Set.Ioc 0 T₀)) (volume.restrict (Set.Icc 0 (T₀ : ℝ))) := by
  refine ⟨NNReal.continuous_coe.measurable, ?_⟩
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T₀ : ℝ) = Set.Ioc 0 T₀ := by
    ext s; simp [NNReal.coe_pos, NNReal.coe_le_coe]
  have hinter : Set.Ioc (0 : ℝ) (T₀ : ℝ) ∩ Set.Ici 0 = Set.Ioc (0 : ℝ) (T₀ : ℝ) :=
    Set.inter_eq_left.mpr fun _ hx ↦ hx.1.le
  rw [← hpre, ← Measure.restrict_map NNReal.continuous_coe.measurable measurableSet_Ioc,
    TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, hinter,
    restrict_Ioc_eq_restrict_Icc]

/-- Joint non-vacuity witness for Section 4.3 SOCP (`IsSocpAdmissibleControl`,
`socp_optimal_feedback_eq`, `socp_optimal_feedback_isMinOn`, `coleHopf_stochastic_verification`,
and `coleHopf_socp_zero_control_init_eq`) on `MultiWienerSpace (Fin d)` (`d ≥ 1`) for the
quadratic-terminal problem `b = 0`, `σ = I_d`, `g(x) = ‖x‖² / (2 c²)` (`riccatiColeHopfValue`). -/
theorem riccati_socp_joint_witness {d : ℕ} (hd : 1 ≤ d) {c T : ℝ} (hc : c ≠ 0) (hT : 0 < T)
    (x : Euc d) :
    let T₀ : ℝ≥0 := ⟨T, hT.le⟩
    let ℱ := multiWienerFiltration (Fin d)
    let W := multiWienerCoord (κ := Fin d)
    let P := multiWienerMeasure (Fin d)
    let b : ℝ → Euc d → Euc d := fun _ _ ↦ 0
    let σ : ℝ → Euc d → Mat d d := fun _ _ ↦ (1 : Mat d d)
    let v := riccatiColeHopfValue d c T
    let g : Euc d → ℝ := fun y ↦ ‖y‖ ^ 2 / (2 * c ^ 2)
    let uStar : ℝ → Euc d → Euc d :=
      fun t y ↦ -c • (σ t y).transpose.toEuclideanLin (gradX v t y)
    IsC12On 0 T v ∧
    (∀ t ∈ Set.Ico 0 T, ∀ y : Euc d, quadHjbOp b σ c v t y = 0) ∧
    (∀ y : Euc d, v T y = g y) ∧
    0 < v 0 x ∧
    hessianX v 0 0 ≠ 0 ∧
    ∃ (huStar : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) uStar)
      (hu0 : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) (0 : ℝ → Euc d → Euc d)),
      socpCostFunctional P g T uStar (fun t ω ↦ socpStateProcess huStar t.toNNReal ω) = v 0 x ∧
      (∀ (u : ℝ → Euc d → Euc d) (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u),
        (∀ k : Fin d, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
            σ (r : ℝ) (socpStateProcess hu r ω) i k) r) 2 ((timeMeasure T₀).prod P)) →
        socpCostFunctional P g T uStar (fun t ω ↦ socpStateProcess huStar t.toNNReal ω) ≤
          socpCostFunctional P g T u (fun t ω ↦ socpStateProcess hu t.toNNReal ω)) ∧
      socpCostFunctional P g T uStar (fun t ω ↦ socpStateProcess huStar t.toNNReal ω) ≤
        socpCostFunctional P g T (0 : ℝ → Euc d → Euc d)
          (fun t ω ↦ socpStateProcess hu0 t.toNNReal ω) ∧
      v 0 x = -(1 / c ^ 2) * Real.log (∫ ω, Real.exp (-c ^ 2 * g
        (socpStateProcess hu0 T₀ ω)) ∂P) := by
  extract_lets T₀ ℱ W P b σ v g uStar
  let hW := isFilteredIndepPreBrownian_multiWiener (Fin d)
  have hcW : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun r ↦ W k r ω) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hv : IsC12On 0 T v := isC12On_riccatiColeHopfValue hc
  have hpde : ∀ t ∈ Set.Ico 0 T, ∀ y : Euc d, quadHjbOp b σ c v t y = 0 :=
    fun t ht y ↦ quadHjbOp_riccatiColeHopfValue hc (by linarith [ht.2]) y
  have hterm : ∀ y : Euc d, v T y = g y := fun y ↦ by simp [v, g, riccatiColeHopfValue_apply]
  have hv_pos : 0 < v 0 x := by
    dsimp only [v]
    rw [riccatiColeHopfValue_apply, sub_zero]
    have h1 : 0 ≤ ‖x‖ ^ 2 / (2 * c ^ 2 * (T + 1)) := by positivity
    have h2 : 0 < ((d : ℝ) / (2 * c ^ 2)) * Real.log (T + 1) :=
      mul_pos (div_pos (Nat.cast_pos.mpr hd) (by positivity)) (Real.log_pos (by linarith))
    linarith
  have hhess_ne : hessianX v 0 0 ≠ 0 := by
    intro h0
    have h00 : hessianX v 0 0 ⟨0, hd⟩ ⟨0, hd⟩ = 0 := by rw [h0]; rfl
    rw [hessianX_riccatiColeHopfValue, ite_eq_left rfl, sub_zero] at h00
    exact one_div_ne_zero (mul_ne_zero (pow_ne_zero 2 hc) (by linarith)) h00
  have huStar_eq (t : ℝ) (y : Euc d) : uStar t y = -(1 / (c * (T - t + 1))) • y := by
    dsimp only [uStar, v, σ]
    rw [Matrix.transpose_one, toEuclideanLin_one, gradX_riccatiColeHopfValue, smul_smul]
    by_cases hφ : T - t + 1 = 0
    · simp [hφ]
    · congr 1; field_simp [hc, hφ]
  have hdrift_eq (t : ℝ) (y : Euc d) :
      controlledDrift b σ c uStar t y = -(1 / (T - t + 1)) • y := by
    rw [controlledDrift_apply, huStar_eq]
    dsimp only [b, σ]
    rw [toEuclideanLin_one, zero_add, smul_smul]
    by_cases hφ : T - t + 1 = 0
    · simp [hφ]
    · congr 1; field_simp [hc, hφ]
  let σ_lin : Fin d → ℝ≥0 → MultiWienerSpace (Fin d) → Euc d :=
    fun k _ _ ↦ EuclideanSpace.single k (1 : ℝ)
  have hσ_bi (k : Fin d) (i : Fin d) :
      BrownianIntegrable ℱ P (fun r ω ↦ (σ_lin k r ω).ofLp i) :=
    TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  let b0_lin : ℝ≥0 → MultiWienerSpace (Fin d) → Euc d := 0
  let C0_lin : Fin d → ℝ≥0 → Mat d d := 0
  have hb0_bi (i : Fin d) :
      BrownianIntegrable ℱ P (fun r ω ↦ (b0_lin r ω).ofLp i) :=
    TauCeti.brownianIntegrable_const_iff.mpr ⟨stronglyMeasurable_const, memLp_const _⟩
  let A_star (r : ℝ≥0) : Mat d d := -(1 / (max 0 (T - (r : ℝ)) + 1)) • (1 : Mat d d)
  have hA_meas : Measurable A_star := by
    have hden : Continuous (fun r : ℝ≥0 ↦ max (0 : ℝ) (T - (r : ℝ)) + 1) :=
      (continuous_const.max (continuous_const.sub NNReal.continuous_coe)).add continuous_const
    have hsc : Continuous (fun r : ℝ≥0 ↦ -(1 / (max 0 (T - (r : ℝ)) + 1))) :=
      (continuous_const.div hden fun r ↦ by linarith [le_max_left (0 : ℝ) (T - (r : ℝ))]).neg
    exact (hsc.smul continuous_const).measurable
  have hA_bdd : ∀ S : ℝ≥0, ∀ i j : Fin d, BddAbove ((fun s ↦ |A_star s i j|) '' Set.Icc 0 S) :=
    fun _ i j ↦ ⟨1, by
      rintro _ ⟨s, _, rfl⟩
      dsimp only [A_star]
      by_cases hij : i = j
      · rw [Matrix.smul_apply, hij, Matrix.one_apply_eq, smul_eq_mul, mul_one, abs_neg, one_div,
          abs_inv]
        have hge : 1 ≤ max (0 : ℝ) (T - (s : ℝ)) + 1 := by
          linarith [le_max_left (0 : ℝ) (T - (s : ℝ))]
        rw [abs_of_pos (by linarith)]
        exact inv_le_one_of_one_le₀ hge
      · simp [hij]⟩
  let X_star := linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal A_star b0_lin C0_lin σ_lin
    (fun _ ↦ x)
  have hX_star_lin := isLinearItoSDESolution_linearItoSDE hW.coord_isFilteredPreBrownianReal hcW
    hA_meas hA_bdd hb0_bi (C := C0_lin) (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [C0_lin]⟩) hσ_bi (X₀ := fun _ ↦ x)
    stronglyMeasurable_const (memLp_const x)
  have hX_star : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c uStar) σ 0 T₀
      (fun _ ↦ x) X_star := by
    refine isDiffusionSDESolution_of_isLinearItoSDESolution hW hcW hX_star_lin 0 T₀ ?_ ?_
    · refine .of_forall fun ω r hr i ↦ ?_
      rw [zero_add, hdrift_eq, PiLp.smul_apply, smul_eq_mul]
      dsimp only [A_star, b0_lin]
      rw [max_eq_right (sub_nonneg.mpr (show (r : ℝ) ≤ T from hr)),
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, neg_mul, one_div]
      simp only [Pi.zero_apply, PiLp.zero_apply, add_zero]
    · intro r _ ω i k
      simp [C0_lin, Matrix.zero_mulVec, σ, σ_lin, Matrix.one_apply, PiLp.single_apply]
  have huniq_star : ∀ X X' : ℝ≥0 → MultiWienerSpace (Fin d) → Euc d,
      IsDiffusionSDESolution ℱ W P (controlledDrift b σ c uStar) σ 0 T₀ (fun _ ↦ x) X →
      IsDiffusionSDESolution ℱ W P (controlledDrift b σ c uStar) σ 0 T₀ (fun _ ↦ x) X' →
      ∀ᵐ ω ∂P, ∀ t ≤ T₀, X' t ω = X t ω := fun X X' h1 h2 ↦
    isDiffusionSDESolution_indist_of_affine h1 h2 (L := 1) zero_le_one fun r hr y₁ y₂ ↦ by
      rw [zero_add, hdrift_eq, hdrift_eq, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_neg,
        one_div, abs_inv]
      have hge : 1 ≤ T - (r : ℝ) + 1 := by linarith [show (r : ℝ) ≤ T from hr]
      rw [abs_of_pos (by linarith), one_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hge)
  have huStar_meas : Measurable (Function.uncurry uStar) := by
    have heq : Function.uncurry uStar =
        fun p : ℝ × Euc d ↦ -(1 / (c * (T - p.1 + 1))) • p.2 := by
      ext ⟨t, y⟩ i; exact congr_arg (fun z : Euc d ↦ z i) (huStar_eq t y)
    rw [heq]
    exact ((measurable_const.div (measurable_const.mul
      ((measurable_const.sub measurable_fst).add measurable_const))).neg).smul measurable_snd
  have hemb_prod :
      MeasurableEmbedding (Prod.map ((↑) : ℝ≥0 → ℝ) (id : MultiWienerSpace (Fin d) → _)) :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ici).prodMap MeasurableEmbedding.id
  have hmp_prod : MeasurePreserving
      (Prod.map ((↑) : ℝ≥0 → ℝ) (id : MultiWienerSpace (Fin d) → _))
      ((nnvolume.restrict (Set.Ioc 0 T₀)).prod P)
      ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) :=
    (measurePreserving_coe_Ioc_Icc_wit T₀).prod (MeasurePreserving.id P)
  have hX_star_sq_int : Integrable (fun p : ℝ × MultiWienerSpace (Fin d) ↦
      ‖X_star p.1.toNNReal p.2‖ ^ 2) ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) := by
    have htm := (hX_star_lin.memLp_timeMeasure hcW T₀).norm.integrable_sq
    rw [timeMeasure_eq_nnvolume_restrict] at htm
    exact (hmp_prod.integrable_comp_emb hemb_prod).mp
      (by simpa only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, Real.toNNReal_coe,
        Function.uncurry_def] using htm)
  have hX_star_meas : Measurable (Function.uncurry X_star) :=
    (hX_star_lin.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
  have huStar_int : Integrable (fun p : ℝ × MultiWienerSpace (Fin d) ↦
      ‖uStar p.1 (X_star p.1.toNNReal p.2)‖ ^ 2)
      ((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P) := by
    refine (hX_star_sq_int.const_mul (1 / c ^ 2)).mono' ?_ ?_
    · exact ((huStar_meas.comp (measurable_fst.prodMk (hX_star_meas.comp
        ((continuous_real_toNNReal.measurable.comp measurable_fst).prodMk
          measurable_snd)))).norm.pow_const 2).aestronglyMeasurable
    · have hae : ∀ᵐ p : ℝ × MultiWienerSpace (Fin d)
          ∂((volume.restrict (Set.Icc 0 (T₀ : ℝ))).prod P), p.1 ∈ Set.Icc 0 (T₀ : ℝ) :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
      refine hae.mono fun ⟨t, ω⟩ ht ↦ ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), huStar_eq, norm_smul, Real.norm_eq_abs,
        mul_pow, abs_neg, sq_abs]
      have hge : 1 ≤ T - t + 1 := by linarith [show t ≤ T from ht.2]
      have hle : (1 / (c * (T - t + 1))) ^ 2 ≤ 1 / c ^ 2 := by
        rw [div_pow, one_pow, mul_pow, one_div, one_div]
        exact inv_anti₀ (by positivity) (le_mul_of_one_le_right (sq_nonneg c) (by nlinarith))
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hg_star_int : Integrable (fun ω ↦ g (X_star T₀ ω)) P :=
    ((hX_star_lin.memLp T₀).norm.integrable_sq.div_const (2 * c ^ 2)).congr
      (.of_forall fun _ ↦ rfl)
  let huStar : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) uStar :=
    ⟨huStar_meas, ⟨X_star, hX_star, huStar_int, hg_star_int⟩, huniq_star⟩
  let A0_lin : ℝ≥0 → Mat d d := 0
  let X_zero := linearItoSDE ℱ W P hW.coord_isFilteredPreBrownianReal A0_lin b0_lin C0_lin σ_lin
    (fun _ ↦ x)
  have hX_zero_lin := isLinearItoSDESolution_linearItoSDE hW.coord_isFilteredPreBrownianReal hcW
    (A := A0_lin) measurable_const (fun _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [A0_lin]⟩)
    hb0_bi (C := C0_lin) (fun _ ↦ measurable_const)
    (fun _ _ _ _ ↦ ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [C0_lin]⟩)
    hσ_bi (X₀ := fun _ ↦ x) stronglyMeasurable_const (memLp_const x)
  have hX_zero : IsDiffusionSDESolution ℱ W P b σ 0 T₀ (fun _ ↦ x) X_zero := by
    refine isDiffusionSDESolution_of_isLinearItoSDESolution hW hcW hX_zero_lin 0 T₀ ?_ ?_
    · exact .of_forall fun ω r _ i ↦ by simp [b, A0_lin, b0_lin, Matrix.zero_mulVec]
    · intro r _ ω i k
      simp [C0_lin, Matrix.zero_mulVec, σ, σ_lin, Matrix.one_apply, PiLp.single_apply]
  have hX_zero_ctrl : IsDiffusionSDESolution ℱ W P (controlledDrift b σ c (0 : ℝ → Euc d → Euc d))
      σ 0 T₀ (fun _ ↦ x) X_zero := by
    simpa only [controlledDrift_zero] using hX_zero
  have huniq_zero : ∀ X X' : ℝ≥0 → MultiWienerSpace (Fin d) → Euc d,
      IsDiffusionSDESolution ℱ W P (controlledDrift b σ c (0 : ℝ → Euc d → Euc d))
        σ 0 T₀ (fun _ ↦ x) X →
      IsDiffusionSDESolution ℱ W P (controlledDrift b σ c (0 : ℝ → Euc d → Euc d))
        σ 0 T₀ (fun _ ↦ x) X' →
      ∀ᵐ ω ∂P, ∀ t ≤ T₀, X' t ω = X t ω := fun X X' h1 h2 ↦
    isDiffusionSDESolution_indist_of_affine h1 h2 (L := 0) le_rfl fun r _ y₁ y₂ ↦ by
      simp [b]
  have hg_zero_int : Integrable (fun ω ↦ g (X_zero T₀ ω)) P :=
    ((hX_zero_lin.memLp T₀).norm.integrable_sq.div_const (2 * c ^ 2)).congr
      (.of_forall fun _ ↦ rfl)
  let hu0 : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) (0 : ℝ → Euc d → Euc d) :=
    ⟨measurable_const, ⟨X_zero, hX_zero_ctrl, by simp, hg_zero_int⟩, huniq_zero⟩
  have hH_lp_star : ∀ k : Fin d, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦ ∑ i : Fin d, partialX i v (r : ℝ)
        (socpStateProcess huStar r ω) * σ (r : ℝ) (socpStateProcess huStar r ω) i k) r)
      2 ((timeMeasure T₀).prod P) := by
    have hae_st := socpStateProcess_eq_ae huStar hX_star
    have hae_prod : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ≤ T₀ →
        socpStateProcess huStar p.1 p.2 = X_star p.1 p.2 :=
      (Measure.quasiMeasurePreserving_snd.ae hae_st).mono fun p hp hpt ↦ (hp p.1 hpt).symm
    have hX_tm := hX_star_lin.memLp_timeMeasure hcW T₀
    have hae_ioc : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ∈ Set.Ioc 0 T₀ := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    intro k
    have hind_sm : StronglyMeasurable (Function.uncurry fun (r : ℝ≥0) ω ↦
        (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i v (r : ℝ) (X_star r ω) * σ (r : ℝ) (X_star r ω) i k) r) := by
      have heq : (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i v (r : ℝ) (X_star r ω) * σ (r : ℝ) (X_star r ω) i k) r) =
          (Set.Iic T₀ ×ˢ (Set.univ : Set (MultiWienerSpace (Fin d)))).indicator
            fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦
              (X_star p.1 p.2 k) / (c ^ 2 * (T - (p.1 : ℝ) + 1)) := by
        ext ⟨r, ω⟩
        dsimp only [Function.uncurry_apply_pair]
        by_cases hr : r ≤ T₀
        · have hsum : (∑ i : Fin d, partialX i v (r : ℝ) (X_star r ω) *
              σ (r : ℝ) (X_star r ω) i k) = X_star r ω k / (c ^ 2 * (T - (r : ℝ) + 1)) := by
            simp only [σ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, v, partialX_riccatiColeHopfValue]
          rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr),
            Set.indicator_of_mem (show (r, ω) ∈ Set.Iic T₀ ×ˢ Set.univ from ⟨hr, trivial⟩),
            hsum]
        · rw [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hr),
            Set.indicator_of_notMem
              (show (r, ω) ∉ Set.Iic T₀ ×ˢ Set.univ from fun h ↦ hr h.1)]
      rw [heq]
      refine Measurable.stronglyMeasurable (Measurable.indicator ?_
        (measurableSet_Iic.prod MeasurableSet.univ))
      exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hX_star_meas).div
        (measurable_const.mul ((measurable_const.sub
          (NNReal.continuous_coe.measurable.comp measurable_fst)).add measurable_const))
    have hmem_X : MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X_star r ω) * σ (r : ℝ) (X_star r ω) i k) r)
        2 ((timeMeasure T₀).prod P) := by
      refine (hX_tm.norm.const_mul (1 / c ^ 2)).mono' hind_sm.aestronglyMeasurable ?_
      filter_upwards [hae_ioc] with ⟨r, ω⟩ hr
      have hsum : (∑ i : Fin d, partialX i v (r : ℝ) (X_star r ω) *
          σ (r : ℝ) (X_star r ω) i k) = X_star r ω k / (c ^ 2 * (T - (r : ℝ) + 1)) := by
        simp only [σ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, v, partialX_riccatiColeHopfValue]
      dsimp only [Function.uncurry_apply_pair]
      rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr.2), hsum, Real.norm_eq_abs, abs_div,
        abs_mul, abs_pow]
      have hge : 1 ≤ T - (r : ℝ) + 1 := by linarith [show (r : ℝ) ≤ T from hr.2]
      rw [abs_of_pos (show 0 < T - (r : ℝ) + 1 by linarith), sq_abs c]
      calc |X_star r ω k| / (c ^ 2 * (T - (r : ℝ) + 1))
          ≤ ‖X_star r ω‖ / (c ^ 2 * 1) := by
            gcongr
            exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (X_star r ω) k)
        _ = (1 / c ^ 2) * ‖X_star r ω‖ := by ring
    refine hmem_X.ae_eq (hae_prod.mono fun ⟨r, ω⟩ hr ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    by_cases hpt : r ≤ T₀
    · simp only [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hpt), hr hpt]
    · simp only [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hpt)]
  have hH_lp_coleHopf : ∀ k : Fin d, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦
      (Set.Iic T₀).indicator (fun _ ↦ ∑ i : Fin d,
        partialX i (coleHopfExp c v) (r : ℝ) (X_zero r ω) * σ (r : ℝ) (X_zero r ω) i k) r)
      2 ((timeMeasure T₀).prod P) := by
    have hX0_tm := hX_zero_lin.memLp_timeMeasure hcW T₀
    have hX0_meas : Measurable (Function.uncurry X_zero) :=
      (hX_zero_lin.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
    have hae_ioc : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ∈ Set.Ioc 0 T₀ := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    intro k
    have hind_sm : StronglyMeasurable (Function.uncurry fun (r : ℝ≥0) ω ↦
        (Set.Iic T₀).indicator (fun _ ↦ ∑ i : Fin d,
          partialX i (coleHopfExp c v) (r : ℝ) (X_zero r ω) * σ (r : ℝ) (X_zero r ω) i k) r) := by
      have heq : (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i (coleHopfExp c v) (r : ℝ) (X_zero r ω) *
            σ (r : ℝ) (X_zero r ω) i k) r) =
          (Set.Iic T₀ ×ˢ (Set.univ : Set (MultiWienerSpace (Fin d)))).indicator
            fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦
              -(coleHopfExp c v (p.1 : ℝ) (X_zero p.1 p.2) *
                (X_zero p.1 p.2 k / (T - (p.1 : ℝ) + 1))) := by
        ext ⟨r, ω⟩
        dsimp only [Function.uncurry_apply_pair]
        by_cases hr : r ≤ T₀
        · have hdiff : Differentiable ℝ (v (r : ℝ)) :=
            ((hv.spatial_contDiff2 (r : ℝ) ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr⟩).of_le
              (m := 1) (by norm_num)).differentiable one_ne_zero
          have hsum : (∑ i : Fin d, partialX i (coleHopfExp c v) (r : ℝ) (X_zero r ω) *
              σ (r : ℝ) (X_zero r ω) i k) = -(coleHopfExp c v (r : ℝ) (X_zero r ω) *
              (X_zero r ω k / (T - (r : ℝ) + 1))) := by
            have hterm_k : partialX k (coleHopfExp c v) (r : ℝ) (X_zero r ω) =
                -(coleHopfExp c v (r : ℝ) (X_zero r ω) *
                  (X_zero r ω k / (T - (r : ℝ) + 1))) := by
              rw [partialX_apply, ← spatialPartial_apply, spatialPartial_coleHopfExp c hdiff k,
                spatialPartial_apply, ← partialX_apply, partialX_riccatiColeHopfValue]
              have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
              have hφ_ne : T - (r : ℝ) + 1 ≠ 0 := by linarith [show (r : ℝ) ≤ T from hr]
              field_simp [hc2, hφ_ne]
            rw [← hterm_k]
            simp only [σ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte]
          rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr),
            Set.indicator_of_mem (show (r, ω) ∈ Set.Iic T₀ ×ˢ Set.univ from ⟨hr, trivial⟩),
            hsum]
        · rw [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hr),
            Set.indicator_of_notMem
              (show (r, ω) ∉ Set.Iic T₀ ×ˢ Set.univ from fun h ↦ hr h.1)]
      rw [heq]
      refine Measurable.stronglyMeasurable (Measurable.indicator ?_
        (measurableSet_Iic.prod MeasurableSet.univ))
      have hce_meas : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦
          coleHopfExp c v (p.1 : ℝ) (X_zero p.1 p.2)) := by
        have hfn : (fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦
            coleHopfExp c v (p.1 : ℝ) (X_zero p.1 p.2)) = fun p ↦ Real.exp (-c ^ 2 *
              (‖X_zero p.1 p.2‖ ^ 2 / (2 * c ^ 2 * (T - (p.1 : ℝ) + 1)) +
                ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - (p.1 : ℝ) + 1))) := by
          ext p; simp only [coleHopfExp_apply, v, riccatiColeHopfValue_apply]
        rw [hfn]
        refine Real.measurable_exp.comp (measurable_const.mul ?_)
        have hφ_m : Measurable (fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦ T - (p.1 : ℝ) + 1) :=
          (measurable_const.sub (NNReal.continuous_coe.measurable.comp measurable_fst)).add
            measurable_const
        exact (((hX0_meas.norm.pow_const 2).div (measurable_const.mul hφ_m)).add
          (measurable_const.mul (Real.measurable_log.comp hφ_m)))
      exact (hce_meas.mul (((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp
        hX0_meas).div ((measurable_const.sub
          (NNReal.continuous_coe.measurable.comp measurable_fst)).add measurable_const))).neg
    refine (hX0_tm.norm.const_mul 1).mono' hind_sm.aestronglyMeasurable ?_
    filter_upwards [hae_ioc] with ⟨r, ω⟩ hr
    have hdiff : Differentiable ℝ (v (r : ℝ)) :=
      ((hv.spatial_contDiff2 (r : ℝ) ⟨r.coe_nonneg, NNReal.coe_le_coe.mpr hr.2⟩).of_le
        (m := 1) (by norm_num)).differentiable one_ne_zero
    have hsum : (∑ i : Fin d, partialX i (coleHopfExp c v) (r : ℝ) (X_zero r ω) *
        σ (r : ℝ) (X_zero r ω) i k) = -(coleHopfExp c v (r : ℝ) (X_zero r ω) *
        (X_zero r ω k / (T - (r : ℝ) + 1))) := by
      have hterm_k : partialX k (coleHopfExp c v) (r : ℝ) (X_zero r ω) =
          -(coleHopfExp c v (r : ℝ) (X_zero r ω) * (X_zero r ω k / (T - (r : ℝ) + 1))) := by
        rw [partialX_apply, ← spatialPartial_apply, spatialPartial_coleHopfExp c hdiff k,
          spatialPartial_apply, ← partialX_apply, partialX_riccatiColeHopfValue]
        have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
        have hφ_ne : T - (r : ℝ) + 1 ≠ 0 := by linarith [show (r : ℝ) ≤ T from hr.2]
        field_simp [hc2, hφ_ne]
      rw [← hterm_k]
      simp only [σ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    have hge : 1 ≤ T - (r : ℝ) + 1 := by linarith [show (r : ℝ) ≤ T from hr.2]
    have hv_nn : 0 ≤ v (r : ℝ) (X_zero r ω) := by
      dsimp only [v]; rw [riccatiColeHopfValue_apply]
      have h1 : 0 ≤ ‖X_zero r ω‖ ^ 2 / (2 * c ^ 2 * (T - (r : ℝ) + 1)) := by
        have : 0 < 2 * c ^ 2 * (T - (r : ℝ) + 1) := by positivity
        exact div_nonneg (sq_nonneg _) this.le
      have h2 : 0 ≤ ((d : ℝ) / (2 * c ^ 2)) * Real.log (T - (r : ℝ) + 1) :=
        mul_nonneg (by positivity) (Real.log_nonneg hge)
      linarith
    have hce_le : coleHopfExp c v (r : ℝ) (X_zero r ω) ≤ 1 := by
      rw [coleHopfExp_apply, Real.exp_le_one_iff]
      nlinarith [sq_nonneg c]
    dsimp only [Function.uncurry_apply_pair]
    rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr.2), hsum, Real.norm_eq_abs, abs_neg,
      abs_mul, abs_div, abs_of_pos (coleHopfExp_pos c v (r : ℝ) (X_zero r ω)),
      abs_of_pos (show 0 < T - (r : ℝ) + 1 by linarith)]
    calc coleHopfExp c v (r : ℝ) (X_zero r ω) * (|X_zero r ω k| / (T - (r : ℝ) + 1))
        ≤ 1 * (‖X_zero r ω‖ / 1) := by
          gcongr
          exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (X_zero r ω) k)
      _ = 1 * ‖X_zero r ω‖ := by ring
  have hopt_eq : socpCostFunctional P g T uStar (fun t ω ↦ socpStateProcess huStar t.toNNReal ω) =
      v 0 x :=
    socp_optimal_feedback_eq huStar hv hpde hterm (fun _ _ _ ↦ rfl) hH_lp_star
  have hmin : ∀ (u : ℝ → Euc d → Euc d)
      (hu : IsSocpAdmissibleControl T₀ ℱ W P b σ c g (fun _ ↦ x) u),
      (∀ k : Fin d, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu r ω) *
          σ (r : ℝ) (socpStateProcess hu r ω) i k) r) 2 ((timeMeasure T₀).prod P)) →
      socpCostFunctional P g T uStar (fun t ω ↦ socpStateProcess huStar t.toNNReal ω) ≤
        socpCostFunctional P g T u (fun t ω ↦ socpStateProcess hu t.toNNReal ω) :=
    fun _ hu hH_lp_u ↦
      socp_optimal_feedback_isMinOn (T₀ := T₀) hv hpde hterm huStar hH_lp_star hu hH_lp_u
  have hH_lp_0 : ∀ k : Fin d, MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator
      (fun _ ↦ ∑ i : Fin d, partialX i v (r : ℝ) (socpStateProcess hu0 r ω) *
        σ (r : ℝ) (socpStateProcess hu0 r ω) i k) r) 2 ((timeMeasure T₀).prod P) := by
    have hae_st := socpStateProcess_eq_ae hu0 hX_zero_ctrl
    have hae_prod : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ≤ T₀ →
        socpStateProcess hu0 p.1 p.2 = X_zero p.1 p.2 :=
      (Measure.quasiMeasurePreserving_snd.ae hae_st).mono fun p hp hpt ↦ (hp p.1 hpt).symm
    have hX0_tm := hX_zero_lin.memLp_timeMeasure hcW T₀
    have hX0_meas : Measurable (Function.uncurry X_zero) :=
      (hX_zero_lin.isStronglyPredictable.mono ℱ.predictable_le_prod).measurable
    have hae_ioc : ∀ᵐ p ∂((timeMeasure T₀).prod P), p.1 ∈ Set.Ioc 0 T₀ := by
      rw [timeMeasure_eq_nnvolume_restrict]
      exact Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    intro k
    have hind_sm : StronglyMeasurable (Function.uncurry fun (r : ℝ≥0) ω ↦
        (Set.Iic T₀).indicator (fun _ ↦ ∑ i : Fin d,
          partialX i v (r : ℝ) (X_zero r ω) * σ (r : ℝ) (X_zero r ω) i k) r) := by
      have heq : (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i v (r : ℝ) (X_zero r ω) * σ (r : ℝ) (X_zero r ω) i k) r) =
          (Set.Iic T₀ ×ˢ (Set.univ : Set (MultiWienerSpace (Fin d)))).indicator
            fun p : ℝ≥0 × MultiWienerSpace (Fin d) ↦
              (X_zero p.1 p.2 k) / (c ^ 2 * (T - (p.1 : ℝ) + 1)) := by
        ext ⟨r, ω⟩
        dsimp only [Function.uncurry_apply_pair]
        by_cases hr : r ≤ T₀
        · have hsum : (∑ i : Fin d, partialX i v (r : ℝ) (X_zero r ω) *
              σ (r : ℝ) (X_zero r ω) i k) = X_zero r ω k / (c ^ 2 * (T - (r : ℝ) + 1)) := by
            simp only [σ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
              Finset.mem_univ, ↓reduceIte, v, partialX_riccatiColeHopfValue]
          rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr),
            Set.indicator_of_mem (show (r, ω) ∈ Set.Iic T₀ ×ˢ Set.univ from ⟨hr, trivial⟩),
            hsum]
        · rw [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hr),
            Set.indicator_of_notMem
              (show (r, ω) ∉ Set.Iic T₀ ×ˢ Set.univ from fun h ↦ hr h.1)]
      rw [heq]
      refine Measurable.stronglyMeasurable (Measurable.indicator ?_
        (measurableSet_Iic.prod MeasurableSet.univ))
      exact ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.measurable.comp hX0_meas).div
        (measurable_const.mul ((measurable_const.sub
          (NNReal.continuous_coe.measurable.comp measurable_fst)).add measurable_const))
    have hmem_X0 : MemLp (Function.uncurry fun (r : ℝ≥0) ω ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i v (r : ℝ) (X_zero r ω) * σ (r : ℝ) (X_zero r ω) i k) r)
        2 ((timeMeasure T₀).prod P) := by
      refine (hX0_tm.norm.const_mul (1 / c ^ 2)).mono' hind_sm.aestronglyMeasurable ?_
      filter_upwards [hae_ioc] with ⟨r, ω⟩ hr
      have hsum : (∑ i : Fin d, partialX i v (r : ℝ) (X_zero r ω) *
          σ (r : ℝ) (X_zero r ω) i k) = X_zero r ω k / (c ^ 2 * (T - (r : ℝ) + 1)) := by
        simp only [σ, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, v, partialX_riccatiColeHopfValue]
      dsimp only [Function.uncurry_apply_pair]
      rw [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hr.2), hsum, Real.norm_eq_abs, abs_div,
        abs_mul, abs_pow]
      have hge : 1 ≤ T - (r : ℝ) + 1 := by linarith [show (r : ℝ) ≤ T from hr.2]
      rw [abs_of_pos (show 0 < T - (r : ℝ) + 1 by linarith), sq_abs c]
      calc |X_zero r ω k| / (c ^ 2 * (T - (r : ℝ) + 1))
          ≤ ‖X_zero r ω‖ / (c ^ 2 * 1) := by
            gcongr
            exact (Real.norm_eq_abs _).symm.le.trans (PiLp.norm_apply_le (X_zero r ω) k)
        _ = (1 / c ^ 2) * ‖X_zero r ω‖ := by ring
    refine hmem_X0.ae_eq (hae_prod.mono fun ⟨r, ω⟩ hr ↦ ?_)
    dsimp only [Function.uncurry_apply_pair]
    by_cases hpt : r ≤ T₀
    · simp only [Set.indicator_of_mem (show r ∈ Set.Iic T₀ from hpt), hr hpt]
    · simp only [Set.indicator_of_notMem (show r ∉ Set.Iic T₀ from hpt)]
  have hzero_ch := (coleHopf_socp_zero_control_init_eq hc hu0 hX_zero hv hpde hterm
    hH_lp_coleHopf).2.2
  simp_rw [show (T₀ : ℝ) = T from rfl, hterm] at hzero_ch
  exact ⟨hv, hpde, hterm, hv_pos, hhess_ne, huStar, hu0, hopt_eq, hmin, hmin 0 hu0 hH_lp_0,
    hzero_ch⟩

end RiccatiSocpWitness

end Papers.arxiv_2506_20308
