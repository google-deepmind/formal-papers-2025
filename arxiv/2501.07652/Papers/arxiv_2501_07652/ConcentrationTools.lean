module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianProcess
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Analysis.InnerProductSpace.BilinearNet
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Module.CoveringNumber
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Concentration Tools, Spherical Hoeffding, and Net Arguments

Probabilistic concentration tools and random-matrix discretization lemmas for *Finite Sample
Identification of Partially Observed Bilinear Dynamical Systems* (`arXiv:2501.07652v2`), proved
under standard Lean axioms:
* Vector linear-map and block-stacking lemmas for canonical `ProbabilityTheory.IsSubgaussianVec`
  (`main.tex:1281, 2241, 2248`).
* Scaled uniform sphere law `uniformScaledSphereMeasure p` on `√p · 𝒮^{p-1}` (`main.tex:1330`)
  and the spherical Hoeffding lemma (Appendix D, `main.tex:2247-2249`).
* Conditional subgaussian vectors (`IsCondSubgaussianVec`), Freedman's martingale inequality
  (Appendix D, Lemma 5, `lem:freedman`, `main.tex:2240-2245`), and an independence bridge.
* One-sided `ε`-net operator-norm tail bounds (Appendix D, Lemma 7, `lem:net argument`,
  `main.tex:2251-2256`) and the one-sided nonnegative Bernstein inequality (`main.tex:2006-2017`).
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open MeasureTheory ProbabilityTheory Metric
open scoped Matrix.Norms.L2Operator ENNReal NNReal InnerProductSpace RealInnerProductSpace

private def euclideanProj {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) i).comp (EuclideanSpace.equiv ι ℝ).toContinuousLinearMap

private theorem isProbabilityMeasure_map_of_aemeasurable {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → β} (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-! ### Vector calculus helpers for `ProbabilityTheory.IsSubgaussianVec`
(`main.tex:1281, 2241, 2248`) -/

section SubgaussianVec
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]

/-- Linear transformation of a `c`-subgaussian vector by `M` is `(‖M‖₊ ^ 2 * c)`-subgaussian. -/
theorem isSubgaussianVec_toEuclideanLin {κ : Type*} [Fintype κ] [DecidableEq ι]
    {X : Ω → EuclideanSpace ℝ ι} {c : ℝ≥0} {μ : Measure Ω}
    (h : ProbabilityTheory.IsSubgaussianVec X c μ) (M : Matrix κ ι ℝ) :
    ProbabilityTheory.IsSubgaussianVec (fun ω ↦ M.toEuclideanLin (X ω)) (‖M‖₊ ^ 2 * c) μ := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ := M.toEuclideanLin.toContinuousLinearMap
  have hLM : ‖L‖ = ‖M‖ := (Matrix.l2_opNorm_def M).symm
  intro α
  let θ : EuclideanSpace ℝ ι := L.adjoint α
  have hθ_norm : ‖θ‖ ≤ ‖M‖ * ‖α‖ :=
    (L.adjoint.le_opNorm α).trans_eq (by rw [LinearIsometryEquiv.norm_map, hLM])
  have hsub : HasSubgaussianMGF (fun ω ↦ ⟪α, M.toEuclideanLin (X ω)⟫_ℝ) (‖θ‖₊ ^ 2 * c) μ :=
    (h θ).congr <| Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right L (X ω) α,
        real_inner_comm]; rfl
  refine hsub.mono ?_
  have hnn : ‖θ‖₊ ≤ ‖α‖₊ * ‖M‖₊ := by exact_mod_cast hθ_norm.trans_eq (mul_comm _ _)
  calc ‖θ‖₊ ^ 2 * c ≤ (‖α‖₊ * ‖M‖₊) ^ 2 * c :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left' hnn 2) zero_le
    _ = ‖α‖₊ ^ 2 * (‖M‖₊ ^ 2 * c) := by ring

/-- Direct-sum concatenation of two independent `c`-subgaussian vectors preserves `c`. -/
theorem isSubgaussianVec_sumElim_of_indepFun {κ : Type*} [Fintype κ]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → EuclideanSpace ℝ κ} {c : ℝ≥0} {μ : Measure Ω}
    (hX : ProbabilityTheory.IsSubgaussianVec X c μ)
    (hY : ProbabilityTheory.IsSubgaussianVec Y c μ) (hind : IndepFun X Y μ) :
    ProbabilityTheory.IsSubgaussianVec
      (fun ω ↦ WithLp.toLp 2 (Sum.elim (X ω).ofLp (Y ω).ofLp)) c μ := by
  intro θ
  let θ₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i ↦ θ (Sum.inl i))
  let θ₂ : EuclideanSpace ℝ κ := WithLp.toLp 2 (fun k ↦ θ (Sum.inr k))
  have hnorm : ‖θ₁‖₊ ^ 2 * c + ‖θ₂‖₊ ^ 2 * c = ‖θ‖₊ ^ 2 * c := by
    apply NNReal.eq; push_cast
    have hsq : ‖θ₁‖ ^ 2 + ‖θ₂‖ ^ 2 = ‖θ‖ ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, θ₁, θ₂]
    rw [← add_mul, hsq]
  have hsum := (hX θ₁).add_of_indepFun (hY θ₂)
    (hind.comp (innerSL ℝ θ₁).measurable (innerSL ℝ θ₂).measurable)
  refine (hnorm ▸ hsum).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type, θ₁, θ₂]

/-- Stacking a mutually independent family of `c`-subgaussian random vectors preserves `c`. -/
theorem isSubgaussianVec_pi_of_iIndepFun {κ : Type*} [Fintype κ] {μ : Measure Ω}
    {w : κ → Ω → EuclideanSpace ℝ ι} {c : ℝ≥0}
    (hw : ∀ k, ProbabilityTheory.IsSubgaussianVec (w k) c μ) (hind : iIndepFun w μ) :
    ProbabilityTheory.IsSubgaussianVec
      (fun ω ↦ WithLp.toLp 2 (fun ki : κ × ι ↦ w ki.1 ω ki.2)) c μ := by
  intro θ
  let θk : κ → EuclideanSpace ℝ ι := fun k ↦ WithLp.toLp 2 (fun i ↦ θ (k, i))
  let ck : κ → ℝ≥0 := fun k ↦ ‖θk k‖₊ ^ 2 * c
  have hsum := HasSubgaussianMGF.sum_of_iIndepFun
    (hind.comp (fun k x ↦ ⟪θk k, x⟫_ℝ) fun k ↦ (innerSL ℝ (θk k)).measurable)
    (s := Finset.univ) (c := ck) (fun k _ ↦ hw k (θk k))
  have hnorm : ∑ k : κ, ‖θk k‖ ^ 2 = ‖θ‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, θk]
  have hc : ∑ k : κ, ck k = ‖θ‖₊ ^ 2 * c := by
    apply NNReal.eq; push_cast
    simp_rw [ck, NNReal.coe_mul, NNReal.coe_pow, coe_nnNorm, ← Finset.sum_mul, hnorm]
  refine (hc ▸ hsum).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_prod_type, θk]

/-- Block-stacking `z₀` with mutually independent blocks `wBlock` jointly independent of `z₀`
preserves the variance proxy `c`. -/
theorem isSubgaussianVec_blockStack_of_indepFun {ι₀ κ : Type*} [Fintype ι₀] [Fintype κ]
    {μ : Measure Ω} {z₀ : Ω → EuclideanSpace ℝ ι₀}
    {wBlock : κ → Ω → EuclideanSpace ℝ ι} {c : ℝ≥0}
    (hz₀ : ProbabilityTheory.IsSubgaussianVec z₀ c μ)
    (hw : ∀ k, ProbabilityTheory.IsSubgaussianVec (wBlock k) c μ)
    (hind_zw : IndepFun z₀ (fun ω k ↦ wBlock k ω) μ) (hind_w : iIndepFun wBlock μ) :
    ProbabilityTheory.IsSubgaussianVec (fun ω ↦ WithLp.toLp 2
      (Sum.elim (z₀ ω).ofLp (fun ki : κ × ι ↦ wBlock ki.1 ω ki.2))) c μ := by
  have hpack : Measurable (fun f : κ → EuclideanSpace ℝ ι ↦
      WithLp.toLp 2 (fun ki : κ × ι ↦ f ki.1 ki.2)) :=
    (EuclideanSpace.equiv (κ × ι) ℝ).symm.continuous.measurable.comp <|
      Measurable.of_eval fun ki ↦ (euclideanProj ki.2).measurable.comp (measurable_pi_apply ki.1)
  exact isSubgaussianVec_sumElim_of_indepFun hz₀ (isSubgaussianVec_pi_of_iIndepFun hw hind_w)
    (hind_zw.comp measurable_id hpack)

end SubgaussianVec

/-! ### Uniform distribution on `√p · 𝒮^{p-1}` and spherical Hoeffding
(`main.tex:1330, 2247-2249`) -/

/-- The uniform probability distribution on `√p · 𝒮^{p-1}` in `EuclideanSpace ℝ (Fin p)`, defined
as the pushforward of `uniformSphereMeasure` by radial scaling `x ↦ √p • x`. -/
def uniformScaledSphereMeasure (p : ℕ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map
    (fun x : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      Real.sqrt p • (x : EuclideanSpace ℝ (Fin p)))

/-- Definitional unfolding of `uniformScaledSphereMeasure`. -/
theorem uniformScaledSphereMeasure_def (p : ℕ) :
    uniformScaledSphereMeasure p =
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin p))).map
        (fun x : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
          Real.sqrt p • (x : EuclideanSpace ℝ (Fin p))) := by
  rw [uniformScaledSphereMeasure]

private theorem continuous_scaleSphere (p : ℕ) :
    Continuous (fun x : sphere (0 : EuclideanSpace ℝ (Fin p)) 1 ↦
      Real.sqrt p • (x : EuclideanSpace ℝ (Fin p))) := by fun_prop

/-- For `1 ≤ p`, `uniformScaledSphereMeasure p` is a probability measure. -/
theorem isProbabilityMeasure_uniformScaledSphereMeasure {p : ℕ} (hp : 1 ≤ p) :
    IsProbabilityMeasure (uniformScaledSphereMeasure p) := by
  have _ : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  rw [uniformScaledSphereMeasure_def]
  exact isProbabilityMeasure_map_of_aemeasurable (continuous_scaleSphere p).aemeasurable

section UniformScaledSphere
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ} {u : Ω → EuclideanSpace ℝ (Fin p)}

/-- A random vector with law `uniformScaledSphereMeasure p` lies a.s. on `sphere 0 √p`. -/
theorem ae_mem_sphere_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) :
    ∀ᵐ ω ∂μ, u ω ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) (Real.sqrt p) := by
  have hcl : MeasurableSet (sphere (0 : EuclideanSpace ℝ (Fin p)) (Real.sqrt p)) :=
    isClosed_sphere.measurableSet
  refine (ae_map_iff hu.aemeasurable
    (p := fun z ↦ z ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) (Real.sqrt p)) hcl).mp ?_
  rw [hu.map_eq, uniformScaledSphereMeasure_def]
  exact (ae_map_iff (continuous_scaleSphere p).aemeasurable
    (p := fun z ↦ z ∈ sphere (0 : EuclideanSpace ℝ (Fin p)) (Real.sqrt p)) hcl).mpr
    (Filter.Eventually.of_forall fun _ ↦ by simp [norm_smul, abs_of_nonneg (Real.sqrt_nonneg p)])

/-- A random vector with law `uniformScaledSphereMeasure p` has Euclidean norm `√p` a.s. -/
theorem ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) : ∀ᵐ ω ∂μ, ‖u ω‖ = Real.sqrt p :=
  (ae_mem_sphere_of_hasLaw_uniformScaledSphere hu).mono fun _ hω ↦ mem_sphere_zero_iff_norm.mp hω

/-- A random vector with law `uniformScaledSphereMeasure p` has squared norm `p` a.s. -/
theorem ae_norm_sq_eq_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) : ∀ᵐ ω ∂μ, ‖u ω‖ ^ 2 = (p : ℝ) :=
  (ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere hu).mono fun _ hω ↦ by
    rw [hω, Real.sq_sqrt (Nat.cast_nonneg p)]

/-- A random vector with law `uniformScaledSphereMeasure p` is Bochner integrable. -/
theorem integrable_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) : Integrable u μ := by
  refine hu.integrable ?_
  rw [uniformScaledSphereMeasure_def,
    integrable_map_measure aestronglyMeasurable_id (continuous_scaleSphere p).aemeasurable]
  exact ((TauCeti.Probability.memLp_coe_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin p)) 1).integrable le_rfl).smul (Real.sqrt p)

/-- A random vector with law `uniformScaledSphereMeasure p` has expectation zero. -/
theorem integral_eq_zero_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) : ∫ ω, u ω ∂μ = 0 := by
  rw [hu.integral_eq, uniformScaledSphereMeasure_def,
    integral_map (continuous_scaleSphere p).aemeasurable (by fun_prop)]
  simp [integral_smul, TauCeti.Probability.integral_coe_uniformSphereMeasure]

/-- Isotropy of `uniformScaledSphereMeasure p`: `𝔼[⟪x, u⟫ ⟪y, u⟫] = ⟪x, y⟫`. -/
theorem integral_inner_mul_inner_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) (x y : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪x, u ω⟫_ℝ * ⟪y, u ω⟫_ℝ ∂μ = ⟪x, y⟫_ℝ := by
  by_cases hp : p = 0
  · subst hp; simp [Subsingleton.elim x 0]
  · have hp_pos : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    let f : EuclideanSpace ℝ (Fin p) → ℝ := fun z ↦ ⟪x, z⟫_ℝ * ⟪y, z⟫_ℝ
    have hf : Continuous f := ((innerSL ℝ x).continuous).mul ((innerSL ℝ y).continuous)
    have hpull : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin p)) 1,
        f (Real.sqrt p • (z : EuclideanSpace ℝ (Fin p))) =
          (p : ℝ) * (⟪x, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ *
            ⟪y, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ) := fun z ↦ by
      simp only [f, inner_smul_right]
      rw [show (Real.sqrt p * ⟪x, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ) *
          (Real.sqrt p * ⟪y, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ) =
        (Real.sqrt p) ^ 2 * (⟪x, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ *
          ⟪y, (z : EuclideanSpace ℝ (Fin p))⟫_ℝ) by ring, Real.sq_sqrt (Nat.cast_nonneg p)]
    change ∫ ω, (f ∘ u) ω ∂μ = ⟪x, y⟫_ℝ
    rw [hu.integral_comp hf.aestronglyMeasurable, uniformScaledSphereMeasure_def,
      integral_map (continuous_scaleSphere p).aemeasurable hf.aestronglyMeasurable]
    simp_rw [hpull, integral_const_mul,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      finrank_euclideanSpace_fin]
    field_simp

/-- Second-moment isotropy identity `𝔼[⟪x, u⟫²] = ‖x‖²` for `u ~ Unif(√p · 𝒮^{p-1})`. -/
theorem integral_inner_sq_of_hasLaw_uniformScaledSphere
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) (x : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, ⟪x, u ω⟫_ℝ ^ 2 ∂μ = ‖x‖ ^ 2 := by
  simpa [sq, real_inner_self_eq_norm_sq] using
    integral_inner_mul_inner_of_hasLaw_uniformScaledSphere hu x x

/-- Sharp subgaussianity of `u ~ Unif(√p · 𝒮^{p-1})` with variance proxy `p` via Hoeffding's
lemma. -/
theorem isSubgaussianVec_sqrt_of_hasLaw_uniformScaledSphere [IsProbabilityMeasure μ]
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) :
    ProbabilityTheory.IsSubgaussianVec u (p : ℝ≥0) μ := by
  intro θ
  let R : ℝ := ‖θ‖ * Real.sqrt p
  have hIcc : ∀ᵐ ω ∂μ, ⟪θ, u ω⟫_ℝ ∈ Set.Icc (-R) R := by
    filter_upwards [ae_norm_eq_sqrt_of_hasLaw_uniformScaledSphere hu] with ω hω
    rw [Set.mem_Icc, ← abs_le]; exact (abs_real_inner_le_norm θ (u ω)).trans_eq (by rw [hω])
  have hmean : ∫ ω, ⟪θ, u ω⟫_ℝ ∂μ = 0 := by
    rw [integral_inner (integrable_of_hasLaw_uniformScaledSphere hu),
      integral_eq_zero_of_hasLaw_uniformScaledSphere hu, inner_zero_right]
  have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((innerSL ℝ θ).measurable.comp_aemeasurable hu.aemeasurable) hIcc hmean
  have hc : ((‖R - -R‖₊ / 2) ^ 2 : ℝ≥0) = ‖θ‖₊ ^ 2 * (p : ℝ≥0) := by
    apply NNReal.eq
    rw [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, NNReal.coe_ofNat, NNReal.coe_mul,
      NNReal.coe_pow, coe_nnNorm, NNReal.coe_natCast]
    rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_nonneg (by positivity),
      show (2 * R) / 2 = ‖θ‖ * Real.sqrt p by ring, mul_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  exact hc ▸ hsub

/-- Zero-mean `4p`-subgaussianity of `u ~ Unif(√p · 𝒮^{p-1})`. -/
theorem isSubgaussianVec_of_hasLaw_uniformScaledSphere [IsProbabilityMeasure μ]
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) :
    ProbabilityTheory.IsSubgaussianVec u (4 * (p : ℝ≥0)) μ :=
  (isSubgaussianVec_sqrt_of_hasLaw_uniformScaledSphere hu).mono
    (le_mul_of_one_le_left zero_le (by norm_num))

/-- Directional MGF bound `𝔼[exp ⟪θ, u⟫] ≤ exp (2 ‖θ‖² p)` for `u ~ Unif(√p · 𝒮^{p-1})`. -/
theorem mgf_inner_uniformScaledSphere_le [IsProbabilityMeasure μ]
    (hu : HasLaw u (uniformScaledSphereMeasure p) μ) (θ : EuclideanSpace ℝ (Fin p)) :
    ∫ ω, Real.exp ⟪θ, u ω⟫_ℝ ∂μ ≤ Real.exp (2 * ‖θ‖ ^ 2 * p) := by
  have h := ((isSubgaussianVec_of_hasLaw_uniformScaledSphere hu) θ).mgf_le 1
  simp only [mgf, one_mul] at h
  exact h.trans_eq (by congr 1; push_cast; ring)

end UniformScaledSphere

/-! ### Freedman / Azuma–Hoeffding martingale tail bound
(`\label{lem:freedman}`, `main.tex:2240-2245`) -/

/-- A random vector `η` is conditionally `σ²`-subgaussian given a sub-σ-algebra `m` if `0 ≤ σ`,
`η` is strongly measurable, and for every `m`-strongly-measurable vector `x` with `‖x‖ ≤ K` a.s.,
`exp (t * ⟪x, η⟫)` is integrable with conditional expectation `≤ exp (σ² K² t² / 2)` a.s. -/
def IsCondSubgaussianVec {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    (m : MeasurableSpace Ω) (η : Ω → EuclideanSpace ℝ ι) (σ : ℝ) (μ : Measure[mΩ] Ω) : Prop :=
  0 ≤ σ ∧ StronglyMeasurable[mΩ] η ∧
    ∀ (x : Ω → EuclideanSpace ℝ ι) (K : ℝ), 0 ≤ K → StronglyMeasurable[m] x →
      (∀ᵐ ω ∂μ, ‖x ω‖ ≤ K) → ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * ⟪x ω, η ω⟫_ℝ)) μ ∧
        μ[fun ω ↦ Real.exp (t * ⟪x ω, η ω⟫_ℝ) | m] ≤ᵐ[μ]
          fun _ ↦ Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2)

/-- Definitional unfolding of `IsCondSubgaussianVec`. -/
theorem isCondSubgaussianVec_def {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    (m : MeasurableSpace Ω) (η : Ω → EuclideanSpace ℝ ι) (σ : ℝ) (μ : Measure[mΩ] Ω) :
    IsCondSubgaussianVec m η σ μ = (0 ≤ σ ∧ StronglyMeasurable[mΩ] η ∧
      ∀ (x : Ω → EuclideanSpace ℝ ι) (K : ℝ), 0 ≤ K → StronglyMeasurable[m] x →
        (∀ᵐ ω ∂μ, ‖x ω‖ ≤ K) → ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * ⟪x ω, η ω⟫_ℝ)) μ ∧
          μ[fun ω ↦ Real.exp (t * ⟪x ω, η ω⟫_ℝ) | m] ≤ᵐ[μ]
            fun _ ↦ Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2)) := by
  rw [IsCondSubgaussianVec]

/-- Characterization of `IsCondSubgaussianVec`. -/
@[simp]
theorem isCondSubgaussianVec_iff {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι]
    {m : MeasurableSpace Ω} {η : Ω → EuclideanSpace ℝ ι} {σ : ℝ} {μ : Measure[mΩ] Ω} :
    IsCondSubgaussianVec m η σ μ ↔ 0 ≤ σ ∧ StronglyMeasurable[mΩ] η ∧
      ∀ (x : Ω → EuclideanSpace ℝ ι) (K : ℝ), 0 ≤ K → StronglyMeasurable[m] x →
        (∀ᵐ ω ∂μ, ‖x ω‖ ≤ K) → ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * ⟪x ω, η ω⟫_ℝ)) μ ∧
          μ[fun ω ↦ Real.exp (t * ⟪x ω, η ω⟫_ℝ) | m] ≤ᵐ[μ]
            fun _ ↦ Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2) := by
  rw [IsCondSubgaussianVec]

private theorem measureReal_mono_any {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A B : Set Ω} (hAB : A ⊆ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ B) (measure_mono hAB)

private theorem sqrt_two_mul_var_eq {σ K a : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K) (T : ℕ) :
    Real.sqrt (2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * a) = σ * K * Real.sqrt (2 * T * a) := by
  rw [show 2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * a = (σ * K) ^ 2 * (2 * T * a) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hσ hK)]

private theorem hasSubgaussianMGF_of_lintegral_exp_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℝ} {c : ℝ≥0} (hZ : AEMeasurable Z μ)
    (hb : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Z ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((c : ℝ) * t ^ 2 / 2))) : HasSubgaussianMGF Z c μ := by
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hm : AEMeasurable (fun ω ↦ Real.exp (t * Z ω)) μ :=
      Real.continuous_exp.measurable.comp_aemeasurable (hZ.const_mul t)
    exact ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)).mpr
      ((hb t).trans_lt ENNReal.ofReal_lt_top)⟩
  · have hm : AEMeasurable (fun ω ↦ Real.exp (t * Z ω)) μ :=
      Real.continuous_exp.measurable.comp_aemeasurable (hZ.const_mul t)
    rw [mgf, integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _) hm.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hb t)).trans_eq
      (ENNReal.toReal_ofReal (Real.exp_nonneg _))

private theorem hasSubgaussianMGF_measure_gt_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    μ.real {ω | Real.sqrt (2 * (c : ℝ) * Real.log (1 / δ)) < X ω} ≤ δ := by
  let ε : ℝ := Real.sqrt (2 * (c : ℝ) * Real.log (1 / δ))
  have hlog : 0 ≤ Real.log (1 / δ) := Real.log_nonneg ((one_le_div hδ0).mpr hδ1)
  by_cases hc : c = 0
  · subst hc
    have hnull : μ {ω | ε < X ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hX.ae_eq_zero_of_hasSubgaussianMGF_zero] with ω hω; simp [ε, hω]
    exact (show μ.real {ω | ε < X ω} = 0 by simp [Measure.real, hnull]).trans_le hδ0.le
  · have hc_pos : 0 < (c : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hc
    have hsub : {ω | ε < X ω} ⊆ {ω | ε ≤ X ω} := fun _ (hω : ε < X _) ↦ hω.le
    refine (measureReal_mono_any hsub).trans ((hX.measure_ge_le (Real.sqrt_nonneg _)).trans_eq ?_)
    have hsq : ε ^ 2 = 2 * (c : ℝ) * Real.log (1 / δ) := Real.sq_sqrt (by positivity)
    have hexp : -(2 * (c : ℝ) * Real.log (1 / δ)) / (2 * (c : ℝ)) = Real.log δ := by
      have : -(2 * (c : ℝ) * Real.log (1 / δ)) / (2 * (c : ℝ)) = -Real.log (1 / δ) := by field_simp
      rw [this, one_div, Real.log_inv, neg_neg]
    rw [hsq, hexp, Real.exp_log hδ0]

private theorem hasSubgaussianMGF_measure_abs_gt_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ ≤ 2) :
    μ.real {ω | Real.sqrt (2 * (c : ℝ) * Real.log (2 / δ)) < |X ω|} ≤ δ := by
  let ε : ℝ := Real.sqrt (2 * (c : ℝ) * Real.log (2 / δ))
  have h1 : μ.real {ω | ε < X ω} ≤ δ / 2 := by
    have := hasSubgaussianMGF_measure_gt_le_delta hX (half_pos hδ0) (by linarith)
    rwa [show (1 : ℝ) / (δ / 2) = 2 / δ by field_simp [hδ0.ne']] at this
  have h2 : μ.real {ω | ε < -X ω} ≤ δ / 2 := by
    have := hasSubgaussianMGF_measure_gt_le_delta hX.neg (half_pos hδ0) (by linarith)
    rwa [show (1 : ℝ) / (δ / 2) = 2 / δ by field_simp [hδ0.ne']] at this
  have hu : {ω | ε < |X ω|} ⊆ {ω | ε < X ω} ∪ {ω | ε < -X ω} := fun _ (h : ε < |X _|) ↦ lt_abs.mp h
  exact ((measureReal_mono_any hu).trans (measureReal_union_le _ _)).trans
    ((add_le_add h1 h2).trans_eq (add_halves δ))

private theorem hasSubgaussianMGF_measure_abs_le_ge_one_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hm : Measurable X) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | |X ω| ≤ Real.sqrt (2 * (c : ℝ) * Real.log (2 / δ))} := by
  let R : ℝ := Real.sqrt (2 * (c : ℝ) * Real.log (2 / δ))
  have hcompl : {ω | |X ω| ≤ R} = {ω | R < |X ω|}ᶜ := by
    ext ω; change |X ω| ≤ R ↔ ¬ R < |X ω|; exact not_lt.symm
  have hms : MeasurableSet {ω | R < |X ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  rw [hcompl, probReal_compl_eq_one_sub hms]
  linarith [hasSubgaussianMGF_measure_abs_gt_le_delta hX hδ0 (by linarith)]

private theorem stronglyMeasurable_inner_euclidean {Ω ι : Type*} [Fintype ι]
    {m : MeasurableSpace Ω} {f g : Ω → EuclideanSpace ℝ ι}
    (hf : StronglyMeasurable[m] f) (hg : StronglyMeasurable[m] g) :
    StronglyMeasurable[m] (fun ω ↦ ⟪f ω, g ω⟫_ℝ) := by
  rw [show (fun ω ↦ ⟪f ω, g ω⟫_ℝ) =
      ∑ i : ι, fun ω ↦ (euclideanProj i (g ω)) * (euclideanProj i (f ω)) by
    ext ω; simp [euclideanProj, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    ((euclideanProj i).continuous.comp_stronglyMeasurable hg).mul
      ((euclideanProj i).continuous.comp_stronglyMeasurable hf)

section Freedman
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] {μ : Measure Ω}
  [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {η x : ℕ → Ω → EuclideanSpace ℝ ι}

/-- Subgaussian MGF bound for `∑ k < T, ⟪x k ω, η k ω⟫_ℝ` with variance proxy `T * σ² * K²`. -/
theorem hasSubgaussianMGF_sum_inner_of_isCondSubgaussianVec {σ K : ℝ} (hK : 0 ≤ K) (T : ℕ)
    (hη_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hx_meas : ∀ k < T, StronglyMeasurable[ℱ k] (x k))
    (hx_norm : ∀ k < T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hη_subG : ∀ k < T, IsCondSubgaussianVec (ℱ k) (η k) σ μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ)
      ⟨(T : ℝ) * σ ^ 2 * K ^ 2, by positivity⟩ μ := by
  induction T with
  | zero =>
    have h0 : (⟨((0 : ℕ) : ℝ) * σ ^ 2 * K ^ 2, by positivity⟩ : ℝ≥0) = 0 := by ext; simp
    simp only [Finset.range_zero, Finset.sum_empty, h0]; exact HasSubgaussianMGF.fun_zero
  | succ n ih =>
    have ih' := ih (fun k hk ↦ hη_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hx_meas k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hx_norm k (Nat.lt_succ_of_lt hk)) (fun k hk ↦ hη_subG k (Nat.lt_succ_of_lt hk))
    let S : Ω → ℝ := fun ω ↦ ∑ k ∈ Finset.range n, ⟪x k ω, η k ω⟫_ℝ
    let Y : Ω → ℝ := fun ω ↦ ⟪x n ω, η n ω⟫_ℝ
    have hS_sm : StronglyMeasurable[ℱ n] S := by
      rw [show S = ∑ k ∈ Finset.range n, fun ω ↦ ⟪x k ω, η k ω⟫_ℝ from
        funext fun ω ↦ (Finset.sum_apply ω (Finset.range n) fun k ω' ↦ ⟪x k ω', η k ω'⟫_ℝ).symm]
      refine Finset.stronglyMeasurable_sum (Finset.range n) fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      exact stronglyMeasurable_inner_euclidean
        ((hx_meas k (Nat.lt_succ_of_lt hk_lt)).mono (ℱ.mono hk_lt.le))
        ((hη_meas k (Nat.lt_succ_of_lt hk_lt)).mono (ℱ.mono hk_lt))
    have hY_sm : StronglyMeasurable Y :=
      stronglyMeasurable_inner_euclidean ((hx_meas n (Nat.lt_succ_self n)).mono (ℱ.le n))
        ((hη_meas n (Nat.lt_succ_self n)).mono (ℱ.le (n + 1)))
    rw [show (fun ω ↦ ∑ k ∈ Finset.range (n + 1), ⟪x k ω, η k ω⟫_ℝ) = fun ω ↦ S ω + Y ω from
      funext fun _ ↦ Finset.sum_range_succ _ n]
    refine hasSubgaussianMGF_of_lintegral_exp_le
      (((hS_sm.mono (ℱ.le n)).add hY_sm).measurable.aemeasurable) fun t ↦ ?_
    obtain ⟨hg_int, hg_cond⟩ := (isCondSubgaussianVec_iff.mp
      (hη_subG n (Nat.lt_succ_self n))).2.2 (x n) K hK
      (hx_meas n (Nat.lt_succ_self n)) (hx_norm n (Nat.lt_succ_self n)) t
    let g : Ω → ℝ := fun ω ↦ Real.exp (t * Y ω)
    let f : ℕ → Ω → ℝ := fun M ω ↦ min (Real.exp (t * S ω)) (M : ℝ)
    let C : ℝ := Real.exp ((((n + 1 : ℕ) : ℝ) * σ ^ 2 * K ^ 2) * t ^ 2 / 2)
    have hf_sm : ∀ M : ℕ, StronglyMeasurable[ℱ n] (f M) := fun M ↦
      (continuous_id.min continuous_const).comp_stronglyMeasurable
        (Real.continuous_exp.comp_stronglyMeasurable (hS_sm.const_mul t))
    have hf_nn : ∀ (M : ℕ) (ω : Ω), 0 ≤ f M ω := fun M _ ↦
      le_min (Real.exp_nonneg _) (Nat.cast_nonneg M)
    have hf_bdd : ∀ (M : ℕ) (ω : Ω), ‖f M ω‖ ≤ (M : ℝ) := fun M ω ↦ by
      rw [Real.norm_of_nonneg (hf_nn M ω)]; exact min_le_right _ _
    have hM : ∀ M : ℕ, ∫⁻ ω, ENNReal.ofReal (f M ω * g ω) ∂μ ≤ ENNReal.ofReal C := fun M ↦ by
      have hfg_int : Integrable (f M * g) μ :=
        hg_int.bdd_mul ((hf_sm M).mono (ℱ.le n)).aestronglyMeasurable
          (Filter.Eventually.of_forall (hf_bdd M))
      have hpull : μ[f M * g | ℱ n] =ᵐ[μ] f M * μ[g | ℱ n] :=
        condExp_stronglyMeasurable_mul_of_bound (ℱ.le n) (hf_sm M) hg_int (M : ℝ)
          (Filter.Eventually.of_forall (hf_bdd M))
      have hdom : (fun ω ↦ f M ω * μ[g | ℱ n] ω) ≤ᵐ[μ]
          fun ω ↦ Real.exp (t * S ω) * Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2) := by
        filter_upwards [hg_cond] with ω hω
        exact (mul_le_mul_of_nonneg_left hω (hf_nn M ω)).trans
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _))
      have hint_le : ∫ ω, f M ω * g ω ∂μ ≤ C := by
        calc ∫ ω, f M ω * g ω ∂μ = ∫ ω, μ[f M * g | ℱ n] ω ∂μ := (integral_condExp (ℱ.le n)).symm
          _ = ∫ ω, f M ω * μ[g | ℱ n] ω ∂μ := integral_congr_ae hpull
          _ ≤ ∫ ω, Real.exp (t * S ω) * Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2) ∂μ :=
              integral_mono_ae (integrable_condExp.congr hpull)
                ((ih'.integrable_exp_mul t).mul_const _) hdom
          _ = (∫ ω, Real.exp (t * S ω) ∂μ) * Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2) :=
              integral_mul_const _ _
          _ ≤ Real.exp (((n : ℝ) * σ ^ 2 * K ^ 2) * t ^ 2 / 2) *
                Real.exp (σ ^ 2 * K ^ 2 * t ^ 2 / 2) :=
              mul_le_mul_of_nonneg_right (ih'.mgf_le t) (Real.exp_nonneg _)
          _ = C := by rw [← Real.exp_add]; congr 1; push_cast; ring
      change ∫⁻ ω, ENNReal.ofReal ((f M * g) ω) ∂μ ≤ ENNReal.ofReal C
      rw [← ofReal_integral_eq_lintegral_ofReal hfg_int
        (Filter.Eventually.of_forall fun ω ↦ mul_nonneg (hf_nn M ω) (Real.exp_nonneg _))]
      exact ENNReal.ofReal_le_ofReal hint_le
    have hmono : Monotone (fun (M : ℕ) ω ↦ ENNReal.ofReal (f M ω * g ω)) := fun _ _ h12 _ ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (min_le_min_left _ (Nat.cast_le.mpr h12)) (Real.exp_nonneg _))
    have hmeas_M : ∀ M : ℕ, Measurable (fun ω ↦ ENNReal.ofReal (f M ω * g ω)) := fun M ↦
      ENNReal.measurable_ofReal.comp ((((hf_sm M).mono (ℱ.le n)).measurable).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hY_sm.measurable)))
    have hsup_eq : ∀ ω, (⨆ M : ℕ, ENNReal.ofReal (f M ω * g ω)) =
        ENNReal.ofReal (Real.exp (t * (S ω + Y ω))) := fun ω ↦ by
      rw [show Real.exp (t * (S ω + Y ω)) = Real.exp (t * S ω) * g ω by
        simp [g, mul_add, Real.exp_add]]
      refine le_antisymm (iSup_le fun M ↦ ENNReal.ofReal_le_ofReal <|
        mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _)) ?_
      let M₀ : ℕ := ⌈Real.exp (t * S ω)⌉₊
      exact (min_eq_left (Nat.le_ceil _) : f M₀ ω = Real.exp (t * S ω)) ▸
        le_iSup (fun M : ℕ ↦ ENNReal.ofReal (f M ω * g ω)) M₀
    simp_rw [← hsup_eq]; rw [lintegral_iSup hmeas_M hmono]; exact iSup_le hM

/-- Upper-tail Freedman / Azuma–Hoeffding bound for predictable vector inner-product sums. -/
theorem measure_sum_inner_gt_le_of_isCondSubgaussianVec {σ K : ℝ} (hσ : 0 < σ) (hK : 0 < K)
    {T : ℕ} (hT : 1 ≤ T) (hη_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hx_meas : ∀ k < T, StronglyMeasurable[ℱ k] (x k))
    (hx_norm : ∀ k < T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hη_subG : ∀ k < T, IsCondSubgaussianVec (ℱ k) (η k) σ μ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε < ∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ} ≤
      Real.exp (-ε ^ 2 / (2 * T * σ ^ 2 * K ^ 2)) := by
  have hsub := hasSubgaussianMGF_sum_inner_of_isCondSubgaussianVec ℱ hK.le T
    hη_meas hx_meas hx_norm hη_subG
  have hT0 : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hT)
  have hd1 : 2 * ((T : ℝ) * σ ^ 2 * K ^ 2) ≠ 0 :=
    mul_ne_zero two_ne_zero (mul_ne_zero (mul_ne_zero hT0 (pow_ne_zero 2 hσ.ne'))
      (pow_ne_zero 2 hK.ne'))
  have hd2 : 2 * (T : ℝ) * σ ^ 2 * K ^ 2 ≠ 0 := by convert hd1 using 1; ring
  have hs : {ω | ε < ∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ} ⊆
      {ω | ε ≤ ∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ} :=
    fun _ (hω : ε < ∑ k ∈ Finset.range T, ⟪x k _, η k _⟫_ℝ) ↦ hω.le
  refine (measureReal_mono_any hs).trans ((hsub.measure_ge_le hε).trans_eq ?_)
  congr 1
  change -ε ^ 2 / (2 * ((T : ℝ) * σ ^ 2 * K ^ 2)) = -ε ^ 2 / (2 * (T : ℝ) * σ ^ 2 * K ^ 2)
  rw [div_eq_div_iff hd1 hd2]; ring

/-- Two-sided tail probability bound of Freedman's inequality (`≤ δ` form). -/
theorem measure_abs_sum_inner_gt_le_of_isCondSubgaussianVec {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (T : ℕ) (hη_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hx_meas : ∀ k < T, StronglyMeasurable[ℱ k] (x k))
    (hx_norm : ∀ k < T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hη_subG : ∀ k < T, IsCondSubgaussianVec (ℱ k) (η k) σ μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | σ * K * Real.sqrt (2 * T * Real.log (2 / δ)) <
      |∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ|} ≤ δ := by
  have hbound : μ.real {ω | Real.sqrt (2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * Real.log (2 / δ)) <
      |∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ|} ≤ δ :=
    hasSubgaussianMGF_measure_abs_gt_le_delta
      (hasSubgaussianMGF_sum_inner_of_isCondSubgaussianVec ℱ hK T hη_meas hx_meas hx_norm hη_subG)
      hδ0 (by linarith)
  rwa [sqrt_two_mul_var_eq hσ hK T] at hbound

/-- High-probability confidence-band form of Freedman's inequality (`≥ 1 - δ` form). -/
theorem measure_abs_sum_inner_le_of_isCondSubgaussianVec {σ K : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (T : ℕ) (hη_meas : ∀ k < T, StronglyMeasurable[ℱ (k + 1)] (η k))
    (hx_meas : ∀ k < T, StronglyMeasurable[ℱ k] (x k))
    (hx_norm : ∀ k < T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hη_subG : ∀ k < T, IsCondSubgaussianVec (ℱ k) (η k) σ μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | |∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ| ≤
      σ * K * Real.sqrt (2 * T * Real.log (2 / δ))} := by
  have hS_meas : Measurable (fun ω ↦ ∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ) :=
    Finset.measurable_sum (Finset.range T) fun k hk ↦
      (stronglyMeasurable_inner_euclidean
        ((hx_meas k (Finset.mem_range.mp hk)).mono (ℱ.le k))
        ((hη_meas k (Finset.mem_range.mp hk)).mono (ℱ.le (k + 1)))).measurable
  have h : 1 - δ ≤ μ.real {ω | |∑ k ∈ Finset.range T, ⟪x k ω, η k ω⟫_ℝ| ≤
      Real.sqrt (2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * Real.log (2 / δ))} :=
    hasSubgaussianMGF_measure_abs_le_ge_one_sub
      (hasSubgaussianMGF_sum_inner_of_isCondSubgaussianVec ℱ hK T hη_meas hx_meas hx_norm hη_subG)
      hS_meas hδ0 hδ1
  rwa [sqrt_two_mul_var_eq hσ hK T] at h

end Freedman

/-! ### Independence bridge for predictable inner-product sums -/

private theorem hasSubgaussianMGF_add_inner_of_indepFun {Ω ι : Type*}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : Ω → ℝ} {x η : Ω → EuclideanSpace ℝ ι} {c cη : ℝ≥0} {K : ℝ}
    (hS : HasSubgaussianMGF S c μ) (hS_meas : Measurable S)
    (hx_meas : Measurable x) (hη_meas : Measurable η)
    (hη_subG : ProbabilityTheory.IsSubgaussianVec η cη μ)
    (hx_norm : ∀ᵐ ω ∂μ, ‖x ω‖ ≤ K) (hind : IndepFun (fun ω ↦ (S ω, x ω)) η μ) :
    HasSubgaussianMGF (fun ω ↦ S ω + ⟪x ω, η ω⟫_ℝ)
      ⟨(c : ℝ) + (cη : ℝ) * K ^ 2, by positivity⟩ μ := by
  let Z : Ω → ℝ × EuclideanSpace ℝ ι := fun ω ↦ (S ω, x ω)
  have hZ_meas : Measurable Z := hS_meas.prodMk hx_meas
  have htot_meas : Measurable (fun ω ↦ S ω + ⟪x ω, η ω⟫_ℝ) := by fun_prop
  refine hasSubgaussianMGF_of_lintegral_exp_le htot_meas.aemeasurable fun t ↦ ?_
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (S ω + ⟪x ω, η ω⟫_ℝ))) ∂μ ≤
    ENNReal.ofReal (Real.exp (((c : ℝ) + (cη : ℝ) * K ^ 2) * t ^ 2 / 2))
  let ν₁ : Measure (ℝ × EuclideanSpace ℝ ι) := μ.map Z
  let ν₂ : Measure (EuclideanSpace ℝ ι) := μ.map η
  have _ : IsProbabilityMeasure ν₁ :=
    isProbabilityMeasure_map_of_aemeasurable hZ_meas.aemeasurable
  have _ : IsProbabilityMeasure ν₂ :=
    isProbabilityMeasure_map_of_aemeasurable hη_meas.aemeasurable
  have hLaw : HasLaw (fun ω ↦ (Z ω, η ω)) (ν₁.prod ν₂) μ :=
    (indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hZ_meas.aemeasurable)
      (hasLaw_map hη_meas.aemeasurable)).mp hind
  let F : (ℝ × EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (Real.exp (t * p.1.1)) * ENNReal.ofReal (Real.exp (t * ⟪p.1.2, p.2⟫_ℝ))
  have hF_meas : Measurable F := by fun_prop
  have hm1 : Measurable (fun p : ℝ × EuclideanSpace ℝ ι ↦
      ENNReal.ofReal (Real.exp (t * p.1))) := by fun_prop
  have hinner : ∀ v : EuclideanSpace ℝ ι, ∫⁻ w, ENNReal.ofReal (Real.exp (t * ⟪v, w⟫_ℝ)) ∂ν₂ ≤
      ENNReal.ofReal (Real.exp ((cη : ℝ) * ‖v‖ ^ 2 * t ^ 2 / 2)) := fun v ↦ by
    have hm : Measurable (fun w : EuclideanSpace ℝ ι ↦
        ENNReal.ofReal (Real.exp (t * ⟪v, w⟫_ℝ))) := by fun_prop
    dsimp only [ν₂]
    rw [lintegral_map hm hη_meas, ← ofReal_integral_eq_lintegral_ofReal
      ((hη_subG v).integrable_exp_mul t)
      (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (((hη_subG v).mgf_le t).trans_eq (by congr 1; push_cast; ring))
  have hae_K : ∀ᵐ p : ℝ × EuclideanSpace ℝ ι ∂ν₁, ‖p.2‖ ≤ K :=
    (ae_map_iff hZ_meas.aemeasurable (p := fun p : ℝ × EuclideanSpace ℝ ι ↦ ‖p.2‖ ≤ K)
      (isClosed_le (continuous_norm.comp continuous_snd)
        continuous_const).measurableSet).mpr hx_norm
  simp_rw [show ∀ ω, ENNReal.ofReal (Real.exp (t * (S ω + ⟪x ω, η ω⟫_ℝ))) = F (Z ω, η ω) from
    fun ω ↦ by simp only [F, Z, mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _)]]
  rw [hLaw.lintegral_comp hF_meas.aemeasurable, lintegral_prod F hF_meas.aemeasurable]
  have hlhs : (∫⁻ p : ℝ × EuclideanSpace ℝ ι, ∫⁻ w : EuclideanSpace ℝ ι, F (p, w) ∂ν₂ ∂ν₁) =
      ∫⁻ p : ℝ × EuclideanSpace ℝ ι, ENNReal.ofReal (Real.exp (t * p.1)) *
        ∫⁻ w : EuclideanSpace ℝ ι, ENNReal.ofReal (Real.exp (t * ⟪p.2, w⟫_ℝ)) ∂ν₂ ∂ν₁ :=
    lintegral_congr fun p ↦ lintegral_const_mul (ENNReal.ofReal (Real.exp (t * p.1)))
      (show Measurable (fun w ↦ ENNReal.ofReal (Real.exp (t * ⟪p.2, w⟫_ℝ))) from by fun_prop)
  rw [hlhs]
  have hae_step : (fun p : ℝ × EuclideanSpace ℝ ι ↦ ENNReal.ofReal (Real.exp (t * p.1)) *
      ∫⁻ w, ENNReal.ofReal (Real.exp (t * ⟪p.2, w⟫_ℝ)) ∂ν₂) ≤ᵐ[ν₁]
      fun p ↦ ENNReal.ofReal (Real.exp (t * p.1)) *
        ENNReal.ofReal (Real.exp ((cη : ℝ) * K ^ 2 * t ^ 2 / 2)) := by
    filter_upwards [hae_K] with p hp
    have hsq : ‖p.2‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    have hbp : ∫⁻ w, ENNReal.ofReal (Real.exp (t * ⟪p.2, w⟫_ℝ)) ∂ν₂ ≤
        ENNReal.ofReal (Real.exp ((cη : ℝ) * K ^ 2 * t ^ 2 / 2)) :=
      (hinner p.2).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by gcongr)))
    gcongr
  calc ∫⁻ p, ENNReal.ofReal (Real.exp (t * p.1)) *
        (∫⁻ w, ENNReal.ofReal (Real.exp (t * ⟪p.2, w⟫_ℝ)) ∂ν₂) ∂ν₁
      ≤ ∫⁻ p, ENNReal.ofReal (Real.exp (t * p.1)) *
          ENNReal.ofReal (Real.exp ((cη : ℝ) * K ^ 2 * t ^ 2 / 2)) ∂ν₁ :=
        lintegral_mono_ae hae_step
    _ = (∫⁻ ω, ENNReal.ofReal (Real.exp (t * S ω)) ∂μ) *
          ENNReal.ofReal (Real.exp ((cη : ℝ) * K ^ 2 * t ^ 2 / 2)) := by
        dsimp only [ν₁]; rw [lintegral_mul_const _ hm1, lintegral_map hm1 hZ_meas]
    _ ≤ ENNReal.ofReal (Real.exp ((c : ℝ) * t ^ 2 / 2)) *
          ENNReal.ofReal (Real.exp ((cη : ℝ) * K ^ 2 * t ^ 2 / 2)) := by
        have hih : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * S ω)) ∂μ ≤
            ENNReal.ofReal (Real.exp ((c : ℝ) * t ^ 2 / 2)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (hS.integrable_exp_mul t)
            (Filter.Eventually.of_forall fun _ ↦ Real.exp_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hS.mgf_le t)
        gcongr
    _ = ENNReal.ofReal (Real.exp (((c : ℝ) + (cη : ℝ) * K ^ 2) * t ^ 2 / 2)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]; congr 2; ring

section IndepBridge
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {T : ℕ} {x η : Fin T → Ω → EuclideanSpace ℝ ι} {K : ℝ}

/-- Subgaussian MGF bound for `∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ` under step-by-step independence. -/
theorem hasSubgaussianMGF_sum_inner_of_indep_isSubgaussianVec {c : ℝ≥0}
    (hη_subG : ∀ k : Fin T, ProbabilityTheory.IsSubgaussianVec (η k) c μ)
    (hη_meas : ∀ k : Fin T, Measurable (η k)) (hx_meas : ∀ k : Fin T, Measurable (x k))
    (hx_norm : ∀ k : Fin T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hind : ∀ k : Fin T, IndepFun (fun ω ↦ (fun j : {j : Fin T // j ≤ k} ↦ x j.1 ω,
      fun j : {j : Fin T // j < k} ↦ η j.1 ω)) (η k) μ) :
    HasSubgaussianMGF (fun ω ↦ ∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ)
      ⟨(T : ℝ) * (c : ℝ) * K ^ 2, by positivity⟩ μ := by
  induction T with
  | zero =>
    have h0 : (⟨((0 : ℕ) : ℝ) * (c : ℝ) * K ^ 2, by positivity⟩ : ℝ≥0) = 0 := by ext; simp
    simp only [Finset.univ_eq_empty, Finset.sum_empty, h0]; exact HasSubgaussianMGF.fun_zero
  | succ n ih =>
    have hind_prev : ∀ j : Fin n, IndepFun
        (fun ω ↦ (fun i : {i : Fin n // i ≤ j} ↦ x i.1.castSucc ω,
          fun i : {i : Fin n // i < j} ↦ η i.1.castSucc ω)) (η j.castSucc) μ := fun j ↦ by
      have hres : Measurable (fun p : (({i : Fin (n + 1) // i ≤ j.castSucc} →
          EuclideanSpace ℝ ι) × ({i : Fin (n + 1) // i < j.castSucc} → EuclideanSpace ℝ ι)) ↦
          (fun i : {i : Fin n // i ≤ j} ↦ p.1 ⟨i.1.castSucc, Fin.castSucc_le_castSucc_iff.mpr i.2⟩,
           fun i : {i : Fin n // i < j} ↦
             p.2 ⟨i.1.castSucc, Fin.castSucc_lt_castSucc_iff.mpr i.2⟩)) := by fun_prop
      exact (hind j.castSucc).comp hres measurable_id
    have ih' := ih (x := fun j ↦ x j.castSucc) (η := fun j ↦ η j.castSucc)
      (fun j ↦ hη_subG j.castSucc) (fun j ↦ hη_meas j.castSucc)
      (fun j ↦ hx_meas j.castSucc) (fun j ↦ hx_norm j.castSucc) hind_prev
    let S : Ω → ℝ := fun ω ↦ ∑ j : Fin n, ⟪x j.castSucc ω, η j.castSucc ω⟫_ℝ
    have hZ_indep : IndepFun (fun ω ↦ (S ω, x (Fin.last n) ω)) (η (Fin.last n)) μ := by
      have hΦ : Measurable (fun p : (({i : Fin (n + 1) // i ≤ Fin.last n} →
          EuclideanSpace ℝ ι) × ({i : Fin (n + 1) // i < Fin.last n} → EuclideanSpace ℝ ι)) ↦
          (∑ j : Fin n, ⟪p.1 ⟨j.castSucc, Fin.le_last _⟩,
            p.2 ⟨j.castSucc, Fin.castSucc_lt_last j⟩⟫_ℝ, p.1 ⟨Fin.last n, le_rfl⟩)) := by fun_prop
      exact (hind (Fin.last n)).comp hΦ measurable_id
    have hstep := hasSubgaussianMGF_add_inner_of_indepFun ih' (by fun_prop) (hx_meas (Fin.last n))
      (hη_meas (Fin.last n)) (hη_subG (Fin.last n)) (hx_norm (Fin.last n)) hZ_indep
    have hc : (⟨((n : ℝ) * (c : ℝ) * K ^ 2) + (c : ℝ) * K ^ 2, by positivity⟩ : ℝ≥0) =
        ⟨((n + 1 : ℕ) : ℝ) * (c : ℝ) * K ^ 2, by positivity⟩ := by
      apply Subtype.ext; change (n : ℝ) * (c : ℝ) * K ^ 2 + (c : ℝ) * K ^ 2 =
        ((n + 1 : ℕ) : ℝ) * (c : ℝ) * K ^ 2; push_cast; ring
    exact (hc ▸ hstep).congr (Filter.Eventually.of_forall fun ω ↦
      (Fin.sum_univ_castSucc (fun j : Fin (n + 1) ↦ ⟪x j ω, η j ω⟫_ℝ)).symm)

/-- Moment-generating function bound for predictable inner-product sums under independence. -/
theorem mgf_sum_inner_le_of_indep_isSubgaussianVec {c : ℝ≥0}
    (hη_subG : ∀ k : Fin T, ProbabilityTheory.IsSubgaussianVec (η k) c μ)
    (hη_meas : ∀ k : Fin T, Measurable (η k)) (hx_meas : ∀ k : Fin T, Measurable (x k))
    (hx_norm : ∀ k : Fin T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hind : ∀ k : Fin T, IndepFun (fun ω ↦ (fun j : {j : Fin T // j ≤ k} ↦ x j.1 ω,
      fun j : {j : Fin T // j < k} ↦ η j.1 ω)) (η k) μ) (t : ℝ) :
    ∫ ω, Real.exp (t * ∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ) ∂μ ≤
      Real.exp (T * (c : ℝ) * K ^ 2 * t ^ 2 / 2) := by
  have hmgf : ∫ ω, Real.exp (t * ∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ) ∂μ ≤
      Real.exp (((T : ℝ) * (c : ℝ) * K ^ 2) * t ^ 2 / 2) :=
    (hasSubgaussianMGF_sum_inner_of_indep_isSubgaussianVec
      hη_subG hη_meas hx_meas hx_norm hind).mgf_le t
  exact hmgf.trans_eq (by ring_nf)

/-- One-sided tail bound (`≤ δ` form) for predictable inner-product sums under independence. -/
theorem measure_sum_inner_gt_le_of_indep_isSubgaussianVec {σ : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hη_subG : ∀ k : Fin T, ProbabilityTheory.IsSubgaussianVec (η k) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hη_meas : ∀ k : Fin T, Measurable (η k)) (hx_meas : ∀ k : Fin T, Measurable (x k))
    (hx_norm : ∀ k : Fin T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hind : ∀ k : Fin T, IndepFun (fun ω ↦ (fun j : {j : Fin T // j ≤ k} ↦ x j.1 ω,
      fun j : {j : Fin T // j < k} ↦ η j.1 ω)) (η k) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | σ * K * Real.sqrt (2 * T * Real.log (1 / δ)) < ∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ} ≤
      δ := by
  have hbound : μ.real {ω | Real.sqrt (2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * Real.log (1 / δ)) <
      ∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ} ≤ δ :=
    hasSubgaussianMGF_measure_gt_le_delta (hasSubgaussianMGF_sum_inner_of_indep_isSubgaussianVec
      hη_subG hη_meas hx_meas hx_norm hind) hδ0 hδ1.le
  rwa [sqrt_two_mul_var_eq hσ hK T] at hbound

/-- Two-sided tail bound (`≤ δ` form) for predictable inner-product sums under independence. -/
theorem measure_abs_sum_inner_gt_le_of_indep_isSubgaussianVec {σ : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hη_subG : ∀ k : Fin T, ProbabilityTheory.IsSubgaussianVec (η k) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hη_meas : ∀ k : Fin T, Measurable (η k)) (hx_meas : ∀ k : Fin T, Measurable (x k))
    (hx_norm : ∀ k : Fin T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hind : ∀ k : Fin T, IndepFun (fun ω ↦ (fun j : {j : Fin T // j ≤ k} ↦ x j.1 ω,
      fun j : {j : Fin T // j < k} ↦ η j.1 ω)) (η k) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    μ.real {ω | σ * K * Real.sqrt (2 * T * Real.log (2 / δ)) <
      |∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ|} ≤ δ := by
  have hbound : μ.real {ω | Real.sqrt (2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * Real.log (2 / δ)) <
      |∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ|} ≤ δ :=
    hasSubgaussianMGF_measure_abs_gt_le_delta
      (hasSubgaussianMGF_sum_inner_of_indep_isSubgaussianVec
        hη_subG hη_meas hx_meas hx_norm hind) hδ0 (by linarith)
  rwa [sqrt_two_mul_var_eq hσ hK T] at hbound

/-- High-probability confidence-band bound (`≥ 1 - δ` form) under step-by-step independence. -/
theorem measure_abs_sum_inner_le_of_indep_isSubgaussianVec {σ : ℝ} (hσ : 0 ≤ σ) (hK : 0 ≤ K)
    (hη_subG : ∀ k : Fin T, ProbabilityTheory.IsSubgaussianVec (η k) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hη_meas : ∀ k : Fin T, Measurable (η k)) (hx_meas : ∀ k : Fin T, Measurable (x k))
    (hx_norm : ∀ k : Fin T, ∀ᵐ ω ∂μ, ‖x k ω‖ ≤ K)
    (hind : ∀ k : Fin T, IndepFun (fun ω ↦ (fun j : {j : Fin T // j ≤ k} ↦ x j.1 ω,
      fun j : {j : Fin T // j < k} ↦ η j.1 ω)) (η k) μ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    1 - δ ≤ μ.real {ω | |∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ| ≤
      σ * K * Real.sqrt (2 * T * Real.log (2 / δ))} := by
  have h : 1 - δ ≤ μ.real {ω | |∑ k : Fin T, ⟪x k ω, η k ω⟫_ℝ| ≤
      Real.sqrt (2 * ((T : ℝ) * σ ^ 2 * K ^ 2) * Real.log (2 / δ))} :=
    hasSubgaussianMGF_measure_abs_le_ge_one_sub
      (hasSubgaussianMGF_sum_inner_of_indep_isSubgaussianVec hη_subG hη_meas hx_meas hx_norm hind)
      (by fun_prop) hδ0 hδ1
  rwa [sqrt_two_mul_var_eq hσ hK T] at h

end IndepBridge

/-! ### `ε`-net operator-norm tail bound (`\label{lem:net argument}`, `main.tex:2251-2256`) -/

/-- Deterministic one-sided `ε`-net bound for the Euclidean operator norm of a real matrix `W`. -/
theorem matrix_opNorm_le_of_isCover_sphere_oneSided {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq κ] (W : Matrix ι κ ℝ) {ε : ℝ≥0} (hε : (ε : ℝ) < 1 / 2)
    {M : Set (EuclideanSpace ℝ ι)} {N : Set (EuclideanSpace ℝ κ)}
    (hM_ball : M ⊆ closedBall (0 : EuclideanSpace ℝ ι) 1)
    (hM_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ ι) 1) M)
    (hN_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ κ) 1) N) {r : ℝ} (hr : 0 ≤ r)
    (hbound : ∀ x ∈ M, ∀ y ∈ N, ⟪x, W.toEuclideanLin y⟫_ℝ ≤ r) :
    ‖W‖ ≤ r / (1 - 2 * (ε : ℝ)) := by
  let T : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι := W.toEuclideanLin.toContinuousLinearMap
  have hε0 : 0 ≤ (ε : ℝ) := ε.coe_nonneg
  have hunit : ∀ y₀ : EuclideanSpace ℝ κ, ‖y₀‖ = 1 → ‖T y₀‖ ≤ r + 2 * (ε : ℝ) * ‖T‖ := by
    intro y₀ hy₀
    obtain ⟨y, hyN, hy⟩ := hN_cover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hy₀)
    by_cases hTy : T y₀ = 0
    · rw [hTy, norm_zero]; positivity
    · let x₀ : EuclideanSpace ℝ ι := ‖T y₀‖⁻¹ • T y₀
      have hx₀ : ‖x₀‖ = 1 := by
        simpa only [x₀, RCLike.ofReal_real_eq_id, id_eq] using norm_smul_inv_norm (𝕜 := ℝ) hTy
      have hinner₀ : ⟪x₀, T y₀⟫_ℝ = ‖T y₀‖ := by
        dsimp only [x₀]; rw [real_inner_smul_self_left]
        have : 0 < ‖T y₀‖ := norm_pos_iff.mpr hTy
        field_simp
      obtain ⟨x, hxM, hx⟩ := hM_cover.exists_norm_sub_le (mem_sphere_zero_iff_norm.mpr hx₀)
      have herr := T.abs_real_inner_sub_le hy₀.le (mem_closedBall_zero_iff.mp (hM_ball hxM)) hy hx
      have hxy : ⟪x, T y⟫_ℝ ≤ r := hbound x hxM y hyN
      linarith [hinner₀, (le_abs_self _).trans herr, hxy]
  have hT_le : ‖T‖ ≤ r + 2 * (ε : ℝ) * ‖T‖ :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) hunit
  have hWT : ‖W‖ = ‖T‖ := Matrix.l2_opNorm_def W
  rw [hWT, le_div_iff₀ (by linarith)]; linarith

private theorem measureReal_biUnion_finset_le {Ω α : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (s : Finset α) (f : α → Set Ω) :
    μ.real (⋃ a ∈ s, f a) ≤ ∑ a ∈ s, μ.real (f a) :=
  (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μ _)
    (measure_biUnion_finset_le s f)).trans_eq (ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _)

section EpsNet
variable {Ω ι κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Uniform-bound `ε`-net operator-norm tail inequality for one-sided bilinear tail bounds. -/
theorem measure_opNorm_gt_le_of_isCover_sphere_of_le (W : Ω → Matrix ι κ ℝ)
    {ε : ℝ≥0} (hε0 : ε ≠ 0) (hε : (ε : ℝ) < 1 / 2)
    {M : Finset (EuclideanSpace ℝ ι)} {N : Finset (EuclideanSpace ℝ κ)}
    (hM_sub : (M : Set (EuclideanSpace ℝ ι)) ⊆ sphere (0 : EuclideanSpace ℝ ι) 1)
    (hM_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ ι) 1) M)
    (hN_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ κ) 1) N)
    (hM_card : (M.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ Fintype.card ι)
    (hN_card : (N.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ Fintype.card κ)
    {r p₀ : ℝ} (hr : 0 ≤ r) (hp₀ : 0 ≤ p₀)
    (htail : ∀ x ∈ M, ∀ y ∈ N, μ.real {ω | r < ⟪x, (W ω).toEuclideanLin y⟫_ℝ} ≤ p₀) :
    μ.real {ω | r / (1 - 2 * (ε : ℝ)) < ‖W ω‖} ≤
      (1 + 2 / (ε : ℝ)) ^ (Fintype.card ι + Fintype.card κ) * p₀ := by
  let Exy : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → Set Ω :=
    fun x y ↦ {ω | r < ⟪x, (W ω).toEuclideanLin y⟫_ℝ}
  have hcov : {ω | r / (1 - 2 * (ε : ℝ)) < ‖W ω‖} ⊆ ⋃ x ∈ M, ⋃ y ∈ N, Exy x y := by
    intro ω (hω : r / (1 - 2 * (ε : ℝ)) < ‖W ω‖)
    by_contra hnot
    simp only [Set.mem_iUnion, exists_prop, not_exists, not_and, Exy, Set.mem_ofPred, not_lt]
      at hnot
    linarith [matrix_opNorm_le_of_isCover_sphere_oneSided (W ω) hε
      (hM_sub.trans sphere_subset_closedBall) hM_cover hN_cover hr fun x hx y hy ↦
        hnot x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)]
  have hε_pos : 0 < (ε : ℝ) := by exact_mod_cast pos_iff_ne_zero.mpr hε0
  have hbase_nn : 0 ≤ (1 + 2 / (ε : ℝ)) ^ Fintype.card ι :=
    pow_nonneg (by linarith [div_pos zero_lt_two hε_pos]) _
  calc μ.real {ω | r / (1 - 2 * (ε : ℝ)) < ‖W ω‖}
      ≤ μ.real (⋃ x ∈ M, ⋃ y ∈ N, Exy x y) := measureReal_mono_any hcov
    _ ≤ ∑ x ∈ M, μ.real (⋃ y ∈ N, Exy x y) := measureReal_biUnion_finset_le M _
    _ ≤ ∑ x ∈ M, ∑ y ∈ N, μ.real (Exy x y) :=
        Finset.sum_le_sum fun x _ ↦ measureReal_biUnion_finset_le N _
    _ ≤ ∑ _x ∈ M, ∑ _y ∈ N, p₀ :=
        Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ htail x hx y hy
    _ = ((M.card : ℝ) * (N.card : ℝ)) * p₀ := by simp [mul_assoc]
    _ ≤ ((1 + 2 / (ε : ℝ)) ^ Fintype.card ι * (1 + 2 / (ε : ℝ)) ^ Fintype.card κ) * p₀ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hM_card hN_card (Nat.cast_nonneg _) hbase_nn) hp₀
    _ = (1 + 2 / (ε : ℝ)) ^ (Fintype.card ι + Fintype.card κ) * p₀ := by rw [pow_add]

/-- Any `ε`-cover `M` of the unit sphere in a nonempty Euclidean space is nonempty. -/
theorem nonempty_of_isCover_sphere [Nonempty ι] {ε : ℝ≥0} {M : Finset (EuclideanSpace ℝ ι)}
    (hM : IsCover ε (sphere (0 : EuclideanSpace ℝ ι) 1) M) : M.Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ ι)
  have he : ‖v‖⁻¹ • v ∈ sphere (0 : EuclideanSpace ℝ ι) 1 := by
    rw [mem_sphere_zero_iff_norm]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using norm_smul_inv_norm (𝕜 := ℝ) hv
  obtain ⟨x, hx, _⟩ := hM.exists_norm_sub_le he
  exact ⟨x, Finset.mem_coe.mp hx⟩

/-- One-sided `ε`-net operator-norm tail bound for finite nonempty index types `ι, κ`. -/
theorem measure_opNorm_gt_le_of_isCover_sphere [Nonempty ι] [Nonempty κ] (W : Ω → Matrix ι κ ℝ)
    {ε : ℝ≥0} (hε0 : ε ≠ 0) (hε : (ε : ℝ) < 1 / 2)
    {M : Finset (EuclideanSpace ℝ ι)} {N : Finset (EuclideanSpace ℝ κ)}
    (hM_sub : (M : Set (EuclideanSpace ℝ ι)) ⊆ sphere (0 : EuclideanSpace ℝ ι) 1)
    (hM_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ ι) 1) M)
    (hN_cover : IsCover ε (sphere (0 : EuclideanSpace ℝ κ) 1) N)
    (hM_card : (M.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ Fintype.card ι)
    (hN_card : (N.card : ℝ) ≤ (1 + 2 / (ε : ℝ)) ^ Fintype.card κ) {r : ℝ} (hr : 0 < r) :
    μ.real {ω | r / (1 - 2 * (ε : ℝ)) < ‖W ω‖} ≤
      (1 + 2 / (ε : ℝ)) ^ (Fintype.card ι + Fintype.card κ) *
        M.sup' (nonempty_of_isCover_sphere hM_cover) (fun x ↦
          N.sup' (nonempty_of_isCover_sphere hN_cover) (fun y ↦
            μ.real {ω | r < ⟪x, (W ω).toEuclideanLin y⟫_ℝ})) := by
  have hM_ne := nonempty_of_isCover_sphere hM_cover
  have hN_ne := nonempty_of_isCover_sphere hN_cover
  let f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ → ℝ :=
    fun x y ↦ μ.real {ω | r < ⟪x, (W ω).toEuclideanLin y⟫_ℝ}
  obtain ⟨x₀, hx₀⟩ := nonempty_of_isCover_sphere hM_cover
  obtain ⟨y₀, hy₀⟩ := nonempty_of_isCover_sphere hN_cover
  have hp₀ : 0 ≤ M.sup' hM_ne (fun x ↦ N.sup' hN_ne (f x)) :=
    (measureReal_nonneg.trans (Finset.le_sup' (f := f x₀) hy₀)).trans
      (Finset.le_sup' (f := fun x ↦ N.sup' hN_ne (f x)) hx₀)
  exact measure_opNorm_gt_le_of_isCover_sphere_of_le W hε0 hε hM_sub hM_cover hN_cover
    hM_card hN_card hr.le hp₀ fun x hx y hy ↦
      (Finset.le_sup' (f := f x) hy).trans (Finset.le_sup' (f := fun x ↦ N.sup' hN_ne (f x)) hx)

/-- Specialization of the `ε`-net operator-norm tail bound to `ε = 1 / 4`, yielding threshold
`2 * r` and factor `9^(card ι + card κ)` for all finite index types `ι, κ`. -/
theorem measure_opNorm_gt_two_mul_le_nine_pow (W : Ω → Matrix ι κ ℝ) {r p₀ : ℝ}
    (hr : 0 < r) (hp₀ : 0 ≤ p₀)
    (htail : ∀ x ∈ sphere (0 : EuclideanSpace ℝ ι) 1, ∀ y ∈ sphere (0 : EuclideanSpace ℝ κ) 1,
      μ.real {ω | r < ⟪x, (W ω).toEuclideanLin y⟫_ℝ} ≤ p₀) :
    μ.real {ω | 2 * r < ‖W ω‖} ≤ (9 : ℝ) ^ (Fintype.card ι + Fintype.card κ) * p₀ := by
  let ε : ℝ≥0 := 1 / 4
  have hε0 : ε ≠ 0 := by norm_num [ε]
  obtain ⟨M, hM_sub, hM_cover, hM_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ ι) hε0
  obtain ⟨N, hN_sub, hN_cover, hN_card⟩ :=
    TauCeti.exists_finset_isCover_sphere (E := EuclideanSpace ℝ κ) hε0
  rw [finrank_euclideanSpace] at hM_card hN_card
  have h := measure_opNorm_gt_le_of_isCover_sphere_of_le W hε0 (by norm_num [ε]) hM_sub
    hM_cover hN_cover hM_card hN_card hr.le hp₀ fun x hx y hy ↦ htail x (hM_sub hx) y (hN_sub hy)
  rwa [show r / (1 - 2 * (ε : ℝ)) = 2 * r by push_cast [ε]; ring,
    show 1 + 2 / (ε : ℝ) = 9 by push_cast [ε]; norm_num] at h

end EpsNet

/-! ### One-sided Bernstein inequality for independent nonnegative variables
(`main.tex:2006-2017`) -/

/-- Quadratic upper bound `exp (-x) ≤ 1 - x + x² / 2` for `x ≥ 0`. -/
theorem exp_neg_le_one_sub_add_half_sq {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let f : ℝ → ℝ := fun u ↦ 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hf_deriv : ∀ u : ℝ, 0 ≤ deriv f u := fun u ↦ by
    have hd : HasDerivAt f (0 - 1 + (2 * u) / 2 - -Real.exp (-u)) u :=
      (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
        (by simpa using (hasDerivAt_pow 2 u).div_const 2)).sub
        (by simpa using (hasDerivAt_neg u).exp)
    rw [hd.deriv]; linarith [Real.add_one_le_exp (-u)]
  have h0 : 0 ≤ f x := by simpa [f] using monotone_of_deriv_nonneg (by fun_prop) hf_deriv hx
  linarith [show f x = 1 - x + x ^ 2 / 2 - Real.exp (-x) from rfl]

private theorem ae_finset_sum_nonneg {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {Z : ι → Ω → ℝ} (h : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Z i ω) :
    ∀ᵐ ω ∂μ, 0 ≤ ∑ i ∈ s, Z i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    filter_upwards [h a (Finset.mem_insert_self a t),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with ω ha ht
    rw [Finset.sum_insert hat]; exact add_nonneg ha ht

section Bernstein
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- One-sided lower-tail Bernstein inequality (`≤` form) for independent nonnegative random
variables with unit mean and second moment at most `Ξ > 0`. -/
theorem measure_sum_le_of_nonneg_iIndepFun (s : Finset ι) {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hLp : ∀ i ∈ s, MemLp (Z i) 2 μ)
    (hnonneg : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Z i ω) (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 1)
    {Ξ : ℝ} (hΞ : 0 < Ξ) (h2 : ∀ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ Ξ) {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | ∑ i ∈ s, Z i ω ≤ (s.card : ℝ) * (1 - η)} ≤
      Real.exp (-(s.card : ℝ) * η ^ 2 / (2 * Ξ)) := by
  let lam : ℝ := η / Ξ
  have hlam : 0 ≤ lam := div_nonneg hη hΞ.le
  have hmgf_single : ∀ i ∈ s, mgf (Z i) μ (-lam) ≤ Real.exp (-lam + lam ^ 2 * Ξ / 2) := by
    intro i hi
    have hZi_int : Integrable (Z i) μ := (hLp i hi).integrable one_le_two
    have hexp_int : Integrable (fun ω ↦ Real.exp ((-lam) * Z i ω)) μ := by
      rw [show (fun ω ↦ Real.exp ((-lam) * Z i ω)) = fun ω ↦ Real.exp (lam * (-Z i ω)) from
        funext fun _ ↦ by ring_nf]
      exact ProbabilityTheory.integrable_exp_mul_of_le lam 0 hlam
        (hLp i hi).aestronglyMeasurable.aemeasurable.neg
        ((hnonneg i hi).mono fun _ hω ↦ neg_nonpos.mpr hω)
    have hae_le : (fun ω ↦ Real.exp ((-lam) * Z i ω)) ≤ᵐ[μ]
        fun ω ↦ (1 - lam * Z i ω) + lam ^ 2 / 2 * (Z i ω) ^ 2 :=
      (hnonneg i hi).mono fun ω hω ↦ by
        calc Real.exp ((-lam) * Z i ω) = Real.exp (-(lam * Z i ω)) := by ring_nf
          _ ≤ 1 - lam * Z i ω + (lam * Z i ω) ^ 2 / 2 :=
              exp_neg_le_one_sub_add_half_sq (mul_nonneg hlam hω)
          _ = (1 - lam * Z i ω) + lam ^ 2 / 2 * (Z i ω) ^ 2 := by ring
    have h1_int : Integrable (fun ω ↦ 1 - lam * Z i ω) μ :=
      (integrable_const (1 : ℝ)).sub (hZi_int.const_mul lam)
    have h2_int : Integrable (fun ω ↦ lam ^ 2 / 2 * (Z i ω) ^ 2) μ :=
      (hLp i hi).integrable_sq.const_mul (lam ^ 2 / 2)
    calc mgf (Z i) μ (-lam) = ∫ ω, Real.exp ((-lam) * Z i ω) ∂μ := rfl
      _ ≤ ∫ ω, ((1 - lam * Z i ω) + lam ^ 2 / 2 * (Z i ω) ^ 2) ∂μ :=
          integral_mono_ae hexp_int (h1_int.add h2_int) hae_le
      _ = 1 - lam * (∫ ω, Z i ω ∂μ) + lam ^ 2 / 2 * (∫ ω, (Z i ω) ^ 2 ∂μ) := by
          rw [integral_add h1_int h2_int,
            integral_sub (integrable_const (1 : ℝ)) (hZi_int.const_mul lam),
            integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
      _ ≤ 1 - lam + lam ^ 2 / 2 * Ξ := by rw [hmean i hi, mul_one]; gcongr; exact h2 i hi
      _ = (-lam + lam ^ 2 * Ξ / 2) + 1 := by ring
      _ ≤ Real.exp (-lam + lam ^ 2 * Ξ / 2) := Real.add_one_le_exp _
  let Zs : s → Ω → ℝ := fun i ↦ Z i.1
  have hsum_ae : AEMeasurable (fun ω ↦ ∑ i ∈ s, Z i ω) μ :=
    (s.aemeasurable_sum fun i hi ↦ (hLp i hi).aestronglyMeasurable.aemeasurable).congr
      (Filter.Eventually.of_forall fun ω ↦ Finset.sum_apply ω s Z)
  have hsum_exp_int : Integrable (fun ω ↦ Real.exp ((-lam) * ∑ i ∈ s, Z i ω)) μ := by
    rw [show (fun ω ↦ Real.exp ((-lam) * ∑ i ∈ s, Z i ω)) =
      fun ω ↦ Real.exp (lam * -(∑ i ∈ s, Z i ω)) from funext fun _ ↦ by ring_nf]
    exact ProbabilityTheory.integrable_exp_mul_of_le lam 0 hlam hsum_ae.neg
      ((ae_finset_sum_nonneg s hnonneg).mono fun _ hω ↦ neg_nonpos.mpr hω)
  have hmgf_sum : mgf (fun ω ↦ ∑ i ∈ s, Z i ω) μ (-lam) ≤
      Real.exp ((s.card : ℝ) * (-lam + lam ^ 2 * Ξ / 2)) := by
    rw [mgf_congr (Filter.Eventually.of_forall fun ω ↦ by
      rw [Finset.sum_apply]; exact (Finset.sum_coe_sort s (fun i ↦ Z i ω)).symm :
      (fun ω ↦ ∑ i ∈ s, Z i ω) =ᵐ[μ] ∑ i : s, Zs i),
      (hind.precomp Subtype.val_injective).mgf_sum₀
        (fun i ↦ (hLp i.1 i.2).aestronglyMeasurable.aemeasurable) Finset.univ (t := -lam)]
    have hprod_le : ∏ i : s, mgf (Zs i) μ (-lam) ≤
        ∏ _i : s, Real.exp (-lam + lam ^ 2 * Ξ / 2) := by
      gcongr with i
      · exact fun _ _ ↦ mgf_nonneg
      · exact hmgf_single i.1 i.2
    exact hprod_le.trans_eq (by simp [← Real.exp_nat_mul])
  calc μ.real {ω | ∑ i ∈ s, Z i ω ≤ (s.card : ℝ) * (1 - η)}
      ≤ Real.exp (-(-lam) * ((s.card : ℝ) * (1 - η))) * mgf (fun ω ↦ ∑ i ∈ s, Z i ω) μ (-lam) :=
        ProbabilityTheory.measure_le_le_exp_mul_mgf ((s.card : ℝ) * (1 - η))
          (neg_nonpos.mpr hlam) hsum_exp_int
    _ ≤ Real.exp (-(-lam) * ((s.card : ℝ) * (1 - η))) *
          Real.exp ((s.card : ℝ) * (-lam + lam ^ 2 * Ξ / 2)) :=
        mul_le_mul_of_nonneg_left hmgf_sum (Real.exp_nonneg _)
    _ = Real.exp (-(s.card : ℝ) * η ^ 2 / (2 * Ξ)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [lam]
        have : Ξ ≠ 0 := hΞ.ne'; field_simp; ring

/-- Strict lower-tail (`<` form) one-sided Bernstein inequality for independent nonnegative
random variables. -/
theorem measure_sum_lt_of_nonneg_iIndepFun (s : Finset ι) {Z : ι → Ω → ℝ}
    (hind : iIndepFun Z μ) (hLp : ∀ i ∈ s, MemLp (Z i) 2 μ)
    (hnonneg : ∀ i ∈ s, ∀ᵐ ω ∂μ, 0 ≤ Z i ω) (hmean : ∀ i ∈ s, ∫ ω, Z i ω ∂μ = 1)
    {Ξ : ℝ} (hΞ : 0 < Ξ) (h2 : ∀ i ∈ s, ∫ ω, (Z i ω) ^ 2 ∂μ ≤ Ξ) {η : ℝ} (hη : 0 ≤ η) :
    μ.real {ω | ∑ i ∈ s, Z i ω < (s.card : ℝ) * (1 - η)} ≤
      Real.exp (-(s.card : ℝ) * η ^ 2 / (2 * Ξ)) := by
  have hs : {ω | ∑ i ∈ s, Z i ω < (s.card : ℝ) * (1 - η)} ⊆
      {ω | ∑ i ∈ s, Z i ω ≤ (s.card : ℝ) * (1 - η)} :=
    fun _ (hω : ∑ i ∈ s, Z i _ < (s.card : ℝ) * (1 - η)) ↦ hω.le
  exact (measureReal_mono_any hs).trans
    (measure_sum_le_of_nonneg_iIndepFun s hind hLp hnonneg hmean hΞ h2 hη)

end Bernstein

end Papers.arxiv_2501_07652
