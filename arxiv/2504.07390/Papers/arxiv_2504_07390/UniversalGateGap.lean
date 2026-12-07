module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yada, Ryotaro Suzuki, Yosuke
   Mitsuhashi, Nobuyuki Yoshioka, "Non-Haar random circuits form unitary designs as fast as Haar
   random circuits", arXiv:2504.07390, https://arxiv.org/abs/2504.07390, DOI:
   https://doi.org/10.1103/q172-8cmt. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_07390.MomentOperator
public import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Positive Local Spectral Gap for Universal Gate Ensembles (`arXiv:2504.07390`)

This file formalizes the characterization of strictly positive local spectral gaps
`\Delta_\nu^{(t)} > 0` for unitary ensembles supported on a universal gate set together with the
identity operator (`main.tex` lines 215–216):

* `eq_of_mem_support_of_norm_toEuclideanCLM_momentOp_eq`: if `\|v\| = 1` and
  `\|M_\nu^{(t)} v\| = 1`, then `U^{\otimes t, t} v = M_\nu^{(t)} v` for every
  `U \in \mathrm{supp}(\nu)`.
* `spectralGap_pos_iff_fixed_subset_invariant`: for any probability measure `\nu` on `U(q)` with
  `1 \in \mathrm{supp}(\nu)`, `\Delta_\nu^{(t)} > 0` if and only if every vector fixed by all
  `U \in \mathrm{supp}(\nu)` under `U^{\otimes t, t}` lies in `\mathrm{Inv}(U(q)^{\otimes t, t})`.
* `spectralGap_pos_of_one_mem_support_of_dense` and
  `spectralGap_pos_of_one_mem_support_of_universal_up_to_phase`: any probability ensemble supported
  on the identity and a gate set generating a dense subgroup of `U(q)` (or of `U(q)` modulo global
  phases) has strictly positive spectral gap `\Delta_\nu^{(t)} > 0` for all `t`.
* `spectralGap_dirac_pauliX_eq_zero` and `spectralGap_hsCosetMix_eq_zero`: explicit counterexamples
  at `t = 1`; `hsCosetMix = \frac{1}{2} \delta_H + \frac{1}{2} \delta_{HS}` has
  `1 \notin \mathrm{supp}(\nu)` and satisfies the invariant-subspace fixed-vector condition
  (`hsCosetMix_fixed_subset_invariant`), yet `\Delta_\nu^{(1)} = 0`.
-/

public section

open Matrix MeasureTheory
open scoped MeasureTheory InnerProductSpace

namespace Papers.arxiv_2504_07390

section UniversalGateGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma residualOp_eq_mul_one_sub
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ) :
    residualOp ν t = momentOp ν t * (1 - haarMomentOp ι t) := by
  rw [mul_sub, mul_one, momentOp_mul_haarMomentOp, residualOp_eq]

private lemma norm_toEuclideanCLM_momentKernel_apply
    (U : Matrix.unitaryGroup ι ℂ) (t : ℕ)
    (v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v‖ = ‖v‖ := by
  have hmem := momentKernel_mem_unitaryGroup U.prop t
  have hU : (momentKernel (U : Matrix ι ι ℂ) t)ᴴ * momentKernel (U : Matrix ι ι ℂ) t = 1 :=
    (Matrix.mem_unitaryGroup_iff').mp hmem
  let K := momentKernel (U : Matrix ι ι ℂ) t
  let T := Matrix.toEuclideanCLM (𝕜 := ℂ) K
  have hinner : ⟪T v, T v⟫_ℂ = ⟪v, v⟫_ℂ := by
    calc
      ⟪T v, T v⟫_ℂ
        = star (T v).ofLp ⬝ᵥ (T v).ofLp := by
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      _ = star (K *ᵥ v.ofLp) ⬝ᵥ (K *ᵥ v.ofLp) := by
            simp [T, Matrix.ofLp_toEuclideanCLM]
      _ = (star v.ofLp ᵥ* Kᴴ) ⬝ᵥ (K *ᵥ v.ofLp) := by
            rw [Matrix.star_mulVec, Matrix.vecMul_conjTranspose, star_star]
      _ = star v.ofLp ⬝ᵥ ((Kᴴ * K) *ᵥ v.ofLp) := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star v.ofLp ⬝ᵥ v.ofLp := by rw [hU, Matrix.one_mulVec]
      _ = ⟪v, v⟫_ℂ := by rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h1 : ⟪T v, T v⟫_ℂ = (‖T v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K (T v)
  have h2 : ⟪v, v⟫_ℂ = (‖v‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K v
  have hsq_c : ((‖T v‖ ^ 2 : ℝ) : ℂ) = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← h1, ← h2, hinner]
  have hsq : ‖T v‖ ^ 2 = ‖v‖ ^ 2 := Complex.ofReal_injective hsq_c
  nlinarith [norm_nonneg (T v), norm_nonneg v]

private lemma continuous_toEuclideanCLM_matrix
    {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (fun A : Matrix n n ℂ ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) A) :=
  let f : Matrix n n ℂ →ₗ[ℂ] EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    { toFun := Matrix.toEuclideanCLM (𝕜 := ℂ)
      map_add' := map_add _
      map_smul' := map_smul _ }
  f.continuous_of_finiteDimensional

/-- If `v` has unit norm and `‖M_\nu^{(t)} v‖ = 1` for a probability measure `\nu`, then every
`U \in \mathrm{supp}(\nu)` acts identically on `v`: `U^{\otimes t, t} v = M_\nu^{(t)} v`. -/
theorem eq_of_mem_support_of_norm_toEuclideanCLM_momentOp_eq
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    {v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))} (hv : ‖v‖ = 1)
    (hMv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v‖ = 1)
    {U : Matrix.unitaryGroup ι ℂ} (hU : U ∈ Measure.support ν) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v := by
  let E := EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))
  let u : E := Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v
  let f : Matrix.unitaryGroup ι ℂ → E :=
    fun g ↦ Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (g : Matrix ι ι ℂ) t) v
  have hf_cont : Continuous f :=
    (continuous_toEuclideanCLM_matrix.comp (continuous_momentKernel_unitary t)).clm_apply
      continuous_const
  have hf_int : Integrable f ν :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hf_norm : ∀ g : Matrix.unitaryGroup ι ℂ, ‖f g‖ = 1 := fun g ↦ by
    simpa [f, hv] using norm_toEuclideanCLM_momentKernel_apply g t v
  have hu_eq : u = ∫ g, f g ∂ν := by
    simpa [u, f] using toEuclideanCLM_momentOp_apply ν t v
  let L : E →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ u).restrictScalars ℝ)
  have hLu_int : ∫ g, L (f g) ∂ν = 1 := by
    have hcomm : L (∫ g, f g ∂ν) = ∫ g, L (f g) ∂ν := (L.integral_comp_comm hf_int).symm
    rw [← hcomm, ← hu_eq]
    have hre : L u = ‖u‖ ^ 2 := by
      have hc : ⟪u, u⟫_ℂ = (‖u‖ : ℂ) ^ 2 := inner_self_eq_norm_sq_to_K u
      change (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2
      rw [hc, ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hre, hMv, one_pow]
  let φ : Matrix.unitaryGroup ι ℂ → ℝ := fun g ↦ 1 - L (f g)
  have hφ_cont : Continuous φ := continuous_const.sub (L.continuous.comp hf_cont)
  have hφ_nonneg : ∀ g, 0 ≤ φ g := fun g ↦ by
    have hre : (⟪u, f g⟫_ℂ).re ≤ 1 := by
      calc
        (⟪u, f g⟫_ℂ).re ≤ ‖⟪u, f g⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖u‖ * ‖f g‖ := norm_inner_le_norm _ _
        _ = 1 := by rw [hMv, hf_norm g, mul_one]
    exact sub_nonneg.mpr hre
  have hφ_int : Integrable φ ν :=
    hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hφ_zero : ∫ g, φ g ∂ν = 0 := by
    have hsub : ∫ g, (1 - L (f g)) ∂ν =
        (∫ _ : Matrix.unitaryGroup ι ℂ, (1 : ℝ) ∂ν) - ∫ g, L (f g) ∂ν :=
      integral_sub (integrable_const (1 : ℝ)) (L.integrable_comp hf_int)
    rw [show φ = fun g ↦ 1 - L (f g) from rfl, hsub, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, mul_one, hLu_int, sub_self]
  have hae : φ =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hφ_nonneg) hφ_int).mp hφ_zero
  have hsupp_zero : φ U = 0 := by
    by_contra hne
    have hopen : IsOpen {g : Matrix.unitaryGroup ι ℂ | φ g ≠ 0} :=
      isOpen_ne.preimage hφ_cont
    have hnhds : {g : Matrix.unitaryGroup ι ℂ | φ g ≠ 0} ∈ nhds U := hopen.mem_nhds hne
    have hfreq := Measure.mem_support_iff.mp hU
    have hev : ∀ᶠ s in (nhds U).smallSets, s ⊆ {g : Matrix.unitaryGroup ι ℂ | φ g ≠ 0} :=
      Filter.eventually_smallSets.mpr ⟨_, hnhds, fun _ hs ↦ hs⟩
    obtain ⟨s, hνs, hs_sub⟩ := (hfreq.and_eventually hev).exists
    have hpos : 0 < ν {g : Matrix.unitaryGroup ι ℂ | φ g ≠ 0} :=
      lt_of_lt_of_le hνs (measure_mono hs_sub)
    have hmeas_zero : ν {g : Matrix.unitaryGroup ι ℂ | φ g ≠ 0} = 0 := by
      have hae' : ∀ᵐ g ∂ν, φ g = 0 := hae
      rwa [ae_iff] at hae'
    exact hpos.ne' hmeas_zero
  have hre_eq : (⟪u, f U⟫_ℂ).re = 1 := by
    have : 1 - (⟪u, f U⟫_ℂ).re = 0 := hsupp_zero
    linarith
  have hdiff_sq : ‖u - f U‖ ^ 2 = 0 := by
    have h1 : ‖u - f U‖ ^ 2 = ‖u‖ ^ 2 - 2 * RCLike.re ⟪u, f U⟫_ℂ + ‖f U‖ ^ 2 :=
      @norm_sub_sq ℂ _ _ _ _ u (f U)
    rw [h1, hMv, hf_norm U]
    change (1 : ℝ) ^ 2 - 2 * (⟪u, f U⟫_ℂ).re + 1 ^ 2 = 0
    rw [hre_eq]
    norm_num
  have hdiff_zero : ‖u - f U‖ = 0 := by nlinarith [norm_nonneg (u - f U)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hdiff_zero)).symm

/-- If `1 \in \mathrm{supp}(\nu)`, `\|v\| = 1`, and `\|M_\nu^{(t)} v\| = 1`, then
`U^{\otimes t, t} v = v` for every `U \in \mathrm{supp}(\nu)`. -/
theorem fixed_of_mem_support_of_one_mem_support
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    (hone : (1 : Matrix.unitaryGroup ι ℂ) ∈ Measure.support ν)
    {v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))} (hv : ‖v‖ = 1)
    (hMv : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v‖ = 1)
    {U : Matrix.unitaryGroup ι ℂ} (hU : U ∈ Measure.support ν) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v := by
  have h1 := eq_of_mem_support_of_norm_toEuclideanCLM_momentOp_eq ν t hv hMv hone
  have hU_eq := eq_of_mem_support_of_norm_toEuclideanCLM_momentOp_eq ν t hv hMv hU
  have hv1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel ((1 : Matrix.unitaryGroup ι ℂ) :
      Matrix ι ι ℂ) t) v = v := by
    simp [momentKernel_one]
  rw [hU_eq, ← h1, hv1]

/-- Vectors fixed by every element of a set `S \subseteq U(q)` are fixed by every element in
the topological closure of the subgroup generated by `S`. -/
theorem fixed_of_mem_closure_subgroup
    {S : Set (Matrix.unitaryGroup ι ℂ)} (t : ℕ)
    {v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))}
    (hS : ∀ U ∈ S, Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v)
    {U : Matrix.unitaryGroup ι ℂ}
    (hU : U ∈ closure (Subgroup.closure S : Set (Matrix.unitaryGroup ι ℂ))) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v := by
  have hsubgroup : ∀ g ∈ (Subgroup.closure S : Set (Matrix.unitaryGroup ι ℂ)),
      Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (g : Matrix ι ι ℂ) t) v = v := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hS g hg
    | one => simp [momentKernel_one]
    | mul g₁ g₂ _ _ ih₁ ih₂ =>
        change Matrix.toEuclideanCLM (𝕜 := ℂ)
            (momentKernel ((g₁ : Matrix ι ι ℂ) * (g₂ : Matrix ι ι ℂ)) t) v = v
        rw [momentKernel_mul, map_mul]
        change Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (g₁ : Matrix ι ι ℂ) t)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (g₂ : Matrix ι ι ℂ) t) v) = v
        rw [ih₂, ih₁]
    | inv g _ ih =>
        have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel ((g⁻¹ : Matrix.unitaryGroup ι ℂ) :
            Matrix ι ι ℂ) t) (Matrix.toEuclideanCLM (𝕜 := ℂ)
            (momentKernel (g : Matrix ι ι ℂ) t) v) = v := by
          change (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel ((g⁻¹ : Matrix.unitaryGroup ι ℂ) :
              Matrix ι ι ℂ) t) * Matrix.toEuclideanCLM (𝕜 := ℂ)
              (momentKernel (g : Matrix ι ι ℂ) t)) v = v
          rw [← map_mul, ← momentKernel_mul]
          have hinv : ((g⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) *
              (g : Matrix ι ι ℂ) = 1 :=
            congrArg Subtype.val (inv_mul_cancel g)
          rw [hinv, momentKernel_one, map_one, one_apply_eq_self]
        simpa [ih] using hmul
  have hclosed : IsClosed {g : Matrix.unitaryGroup ι ℂ |
      Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (g : Matrix ι ι ℂ) t) v = v} := by
    have hcont : Continuous (fun g : Matrix.unitaryGroup ι ℂ ↦
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (g : Matrix ι ι ℂ) t) v) :=
      (continuous_toEuclideanCLM_matrix.comp (continuous_momentKernel_unitary t)).clm_apply
        continuous_const
    exact isClosed_eq hcont continuous_const
  exact (closure_minimal (fun g hg ↦ hsubgroup g hg) hclosed) hU

/-- Global `U(1)` phase invariance of the `t`-th moment kernel:
`(c U)^{\otimes t, t} = U^{\otimes t, t}` whenever `‖c‖ = 1`. -/
lemma momentKernel_smul_unitary {ι' : Type*} {c : ℂ} (hc : ‖c‖ = 1) (U : Matrix ι' ι' ℂ) (t : ℕ) :
    momentKernel (c • U) t = momentKernel U t := by
  ext p q
  simp only [momentKernel_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_fin]
  have hc_mul : c * star c = 1 := by
    change c * (starRingEnd ℂ) c = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc, one_pow, Complex.ofReal_one]
  calc
    (c ^ t * ∏ k : Fin t, U (p.1 k) (q.1 k)) *
        star (c ^ t * ∏ k : Fin t, U (p.2 k) (q.2 k))
      = (c * star c) ^ t *
          ((∏ k : Fin t, U (p.1 k) (q.1 k)) * star (∏ k : Fin t, U (p.2 k) (q.2 k))) := by
          rw [star_mul', star_pow, mul_pow]
          ring
    _ = (∏ k : Fin t, U (p.1 k) (q.1 k)) * star (∏ k : Fin t, U (p.2 k) (q.2 k)) := by
          rw [hc_mul, one_pow, one_mul]

/-- Exact characterization of strictly positive spectral gap for ensembles containing the identity
(`1 \in \mathrm{supp}(\nu)`): `\Delta_\nu^{(t)} > 0` if and only if every vector fixed by all
`U \in \mathrm{supp}(\nu)` under `U^{\otimes t, t}` belongs to the global invariant subspace
`\mathrm{Inv}(U(q)^{\otimes t, t})`. -/
theorem spectralGap_pos_iff_fixed_subset_invariant
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    (hone : (1 : Matrix.unitaryGroup ι ℂ) ∈ Measure.support ν) :
    0 < spectralGap ν t ↔
      ∀ v : EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι)),
        (∀ U ∈ Measure.support ν,
          Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v) →
        v ∈ momentInvariantSubspace ι t := by
  let E := EuclideanSpace ℂ ((Fin t → ι) × (Fin t → ι))
  constructor
  · intro hpos v hv_supp
    have hnorm_lt : opNormMat (residualOp ν t) < 1 := by
      rw [spectralGap_eq] at hpos
      linarith
    have hMv_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) v = v := by
      rw [toEuclideanCLM_momentOp_apply]
      have hae : (fun U : Matrix.unitaryGroup ι ℂ ↦
          Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v) =ᵐ[ν]
          fun _ ↦ v := by
        have : SecondCountableTopology (Matrix ι ι ℂ) :=
          inferInstanceAs (SecondCountableTopology (ι → ι → ℂ))
        have : SecondCountableTopology (Matrix.unitaryGroup ι ℂ) :=
          Topology.IsInducing.secondCountableTopology Topology.IsInducing.subtypeVal
        have hcomp : ν (Measure.support ν)ᶜ = 0 := Measure.measure_compl_support
        have hsub : {U : Matrix.unitaryGroup ι ℂ |
            ¬ Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) v = v} ⊆
            (Measure.support ν)ᶜ :=
          fun U hU hmem ↦ hU (hv_supp U hmem)
        rw [Filter.EventuallyEq, ae_iff]
        exact measure_mono_null hsub hcomp
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    let w : E := Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - haarMomentOp ι t) v
    have hRw : Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) w = w := by
      have hproj : (1 - haarMomentOp ι t) * (1 - haarMomentOp ι t) = 1 - haarMomentOp ι t := by
        have hs : IsStarProjection (1 - haarMomentOp ι t) :=
          (haarMomentOp_isStarProjection (ι := ι) t).one_sub
        exact hs.isIdempotentElem
      calc
        Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) w
          = Matrix.toEuclideanCLM (𝕜 := ℂ)
              (momentOp ν t * (1 - haarMomentOp ι t) * (1 - haarMomentOp ι t)) v := by
              rw [residualOp_eq_mul_one_sub]
              simp [w, map_mul]
        _ = Matrix.toEuclideanCLM (𝕜 := ℂ)
              (momentOp ν t * (1 - haarMomentOp ι t)) v := by
              rw [Matrix.mul_assoc, hproj]
        _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t - haarMomentOp ι t) v := by
              rw [mul_sub, mul_one, momentOp_mul_haarMomentOp]
        _ = v - Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) v := by
              rw [map_sub, sub_apply, hMv_eq]
        _ = w := by
              simp [w, map_sub]
    have hw_zero : w = 0 := by
      by_contra hne
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hne
      have hle : ‖w‖ ≤ opNormMat (residualOp ν t) * ‖w‖ := by
        calc
          ‖w‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) w‖ := by rw [hRw]
          _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t)‖ * ‖w‖ :=
              ContinuousLinearMap.le_opNorm _ w
          _ = opNormMat (residualOp ν t) * ‖w‖ := by
              rw [opNormMat_eq_norm_toEuclideanCLM]
      have h1 : 1 ≤ opNormMat (residualOp ν t) := by nlinarith
      linarith
    have hv_eq : v = Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) v := by
      have : v - Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) v = 0 := by
        simpa [w, map_sub] using hw_zero
      exact sub_eq_zero.mp this
    rw [hv_eq, mem_momentInvariantSubspace_iff]
    intro U
    have hmul : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) := by
      rw [← map_mul, momentKernel_mul_haarMomentOp]
    exact congrArg (fun f ↦ f v) hmul
  · intro hfixed
    by_contra hnot
    have hle1 : opNormMat (residualOp ν t) ≤ 1 := opNormMat_residualOp_le_one ν t
    have hge1 : 1 ≤ opNormMat (residualOp ν t) := by
      rw [spectralGap_eq] at hnot
      linarith
    have heq1 : opNormMat (residualOp ν t) = 1 := le_antisymm hle1 hge1
    have hRne : Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) ≠ 0 := by
      intro h0
      have : opNormMat (residualOp ν t) = 0 := by
        rw [opNormMat_eq_norm_toEuclideanCLM, h0, norm_zero]
      linarith
    have hNontriv : Nontrivial E := by
      by_contra hsub
      rw [not_nontrivial_iff_subsingleton] at hsub
      exact hRne (Subsingleton.elim _ _)
    let S : Set E := Metric.sphere (0 : E) 1
    have hS_compact : IsCompact S := isCompact_sphere 0 1
    have hS_ne : S.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
      have hx₀_pos : ‖x₀‖ ≠ 0 := norm_ne_zero_iff.mpr hx₀
      refine ⟨‖x₀‖⁻¹ • x₀, ?_⟩
      simp [S, norm_smul, inv_mul_cancel₀ hx₀_pos]
    let g : E → ℝ := fun x ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) x‖
    have hg_cont : Continuous g :=
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t)).continuous.norm
    obtain ⟨x, hxS, hx_max⟩ := hS_compact.exists_isMaxOn hS_ne hg_cont.continuousOn
    have hx_norm : ‖x‖ = 1 := by simpa [S] using hxS
    have hgx_eq : g x = 1 := by
      refine le_antisymm ?_ ?_
      · calc
          g x ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t)‖ * ‖x‖ :=
              ContinuousLinearMap.le_opNorm _ x
          _ = opNormMat (residualOp ν t) * ‖x‖ := by
              rw [opNormMat_eq_norm_toEuclideanCLM]
          _ = 1 := by rw [heq1, hx_norm, mul_one]
      · have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t)‖ ≤ g x := by
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦ ?_
          by_cases hy : y = 0
          · simp [hy]
          · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
            have hyS : (‖y‖⁻¹ • y) ∈ S := by
              simp [S, norm_smul, inv_mul_cancel₀ hy_pos.ne']
            have hle_max : g (‖y‖⁻¹ • y) ≤ g x := hx_max hyS
            have hscaled : g (‖y‖⁻¹ • y) = ‖y‖⁻¹ * g y := by
              simp [g, norm_smul]
            rw [hscaled, inv_mul_le_iff₀ hy_pos] at hle_max
            simpa [mul_comm] using hle_max
        simpa [← heq1, opNormMat_eq_norm_toEuclideanCLM] using hop
    let w : E := Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - haarMomentOp ι t) x
    have hw_orth : Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) w = 0 := by
      have hmul : haarMomentOp ι t * (1 - haarMomentOp ι t) = 0 := by
        rw [mul_sub, mul_one, haarMomentOp_mul_self, sub_self]
      calc
        Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) w
          = Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t * (1 - haarMomentOp ι t)) x := by
              simp [w, map_mul]
        _ = 0 := by rw [hmul, map_zero, zero_apply]
    have hw_le_one : ‖w‖ ≤ 1 := by
      have hnormP : opNormMat (1 - haarMomentOp ι t) ≤ 1 := opNormMat_one_sub_haarMomentOp_le_one t
      let Q : Matrix ((Fin t → ι) × (Fin t → ι)) ((Fin t → ι) × (Fin t → ι)) ℂ :=
        1 - haarMomentOp ι t
      calc
        ‖w‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) Q‖ * ‖x‖ :=
            ContinuousLinearMap.le_opNorm _ x
        _ = opNormMat Q * ‖x‖ := by
            rw [opNormMat_eq_norm_toEuclideanCLM]
        _ ≤ 1 * 1 := mul_le_mul hnormP hx_norm.le (norm_nonneg x) zero_le_one
        _ = 1 := one_mul 1
    have hMw_eq : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) w =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp ν t) x := by
      rw [residualOp_eq_mul_one_sub]
      simp [w, map_mul]
    have hMw_norm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) w‖ = 1 := by
      rw [hMw_eq]
      exact hgx_eq
    have hw_ge_one : 1 ≤ ‖w‖ := by
      calc
        1 = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t) w‖ := hMw_norm.symm
        _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp ν t)‖ * ‖w‖ :=
            ContinuousLinearMap.le_opNorm _ w
        _ = opNormMat (momentOp ν t) * ‖w‖ := by
            rw [opNormMat_eq_norm_toEuclideanCLM]
        _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (opNormMat_momentOp_le_one ν t) (norm_nonneg w)
        _ = ‖w‖ := one_mul _
    have hw_norm : ‖w‖ = 1 := le_antisymm hw_le_one hw_ge_one
    have hw_supp : ∀ U ∈ Measure.support ν,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix ι ι ℂ) t) w = w :=
      fun U hU ↦ fixed_of_mem_support_of_one_mem_support ν t hone hw_norm hMw_norm hU
    have hw_inv : w ∈ momentInvariantSubspace ι t := hfixed w hw_supp
    have hw_eq_P : Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp ι t) w = w := by
      rw [haarMomentOp_eq_starProjection_invariants]
      exact Submodule.starProjection_eq_self_iff.mpr hw_inv
    rw [hw_orth] at hw_eq_P
    simp [← hw_eq_P] at hw_norm

/-- **Positive spectral gap from a universal gate set containing the identity**:
if `\nu` is a probability measure on `U(q)` with `1 \in \mathrm{supp}(\nu)` and the subgroup
generated by `\mathrm{supp}(\nu)` is dense in `U(q)`, then `\Delta_\nu^{(t)} > 0` for every
`t : \mathbb{N}`. -/
theorem spectralGap_pos_of_one_mem_support_of_dense
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    (hone : (1 : Matrix.unitaryGroup ι ℂ) ∈ Measure.support ν)
    (hdense : Dense (Subgroup.closure (Measure.support ν) : Set (Matrix.unitaryGroup ι ℂ))) :
    0 < spectralGap ν t := by
  rw [spectralGap_pos_iff_fixed_subset_invariant ν t hone]
  intro v hv_supp
  rw [mem_momentInvariantSubspace_iff]
  intro U
  have hmem : U ∈ closure (Subgroup.closure (Measure.support ν) :
      Set (Matrix.unitaryGroup ι ℂ)) := by
    rw [hdense.closure_eq]
    exact Set.mem_univ U
  exact fixed_of_mem_closure_subgroup t hv_supp hmem

/-- **Positive spectral gap from a universal gate set (up to global phase) containing the
identity**: if `1 \in \mathrm{supp}(\nu)` and `G \subseteq \mathrm{supp}(\nu)` generates a subgroup
whose closure meets every `U(1)`-coset of `U(q)` (e.g., contains `SU(q)`), then
`\Delta_\nu^{(t)} > 0` for every `t : \mathbb{N}`. -/
theorem spectralGap_pos_of_one_mem_support_of_universal_up_to_phase
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    (hone : (1 : Matrix.unitaryGroup ι ℂ) ∈ Measure.support ν)
    {G : Set (Matrix.unitaryGroup ι ℂ)} (hG : G ⊆ Measure.support ν)
    (huniv : ∀ U : Matrix.unitaryGroup ι ℂ, ∃ c : ℂ, ‖c‖ = 1 ∧
      ∃ V ∈ closure (Subgroup.closure G : Set (Matrix.unitaryGroup ι ℂ)),
        (V : Matrix ι ι ℂ) = c • (U : Matrix ι ι ℂ)) :
    0 < spectralGap ν t := by
  rw [spectralGap_pos_iff_fixed_subset_invariant ν t hone]
  intro v hv_supp
  rw [mem_momentInvariantSubspace_iff]
  intro U
  obtain ⟨c, hc, V, hV_cl, hV_eq⟩ := huniv U
  have hv_V := fixed_of_mem_closure_subgroup t (fun g hg ↦ hv_supp g (hG hg)) hV_cl
  rw [hV_eq, momentKernel_smul_unitary hc] at hv_V
  exact hv_V

/-- Convenient atom-based specialization: if `\nu` is a probability measure on `U(q)` assigning
positive mass to the identity (`0 < \nu {1}`) and to every gate in a universal set `G`
(`0 < \nu {g}` for `g \in G`), then `\Delta_\nu^{(t)} > 0` for every `t : \mathbb{N}`. -/
theorem spectralGap_pos_of_atom_one_and_dense
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) [IsProbabilityMeasure ν] (t : ℕ)
    (hone : 0 < ν {1})
    {G : Set (Matrix.unitaryGroup ι ℂ)} (hG : ∀ g ∈ G, 0 < ν {g})
    (hdense : Dense (Subgroup.closure G : Set (Matrix.unitaryGroup ι ℂ))) :
    0 < spectralGap ν t := by
  have hmem_supp : ∀ g : Matrix.unitaryGroup ι ℂ, 0 < ν {g} → g ∈ Measure.support ν := by
    intro g hg
    rw [Measure.mem_support_iff, Filter.Frequently]
    intro hev
    rw [Filter.eventually_smallSets] at hev
    obtain ⟨s, hs, hle⟩ := hev
    have h0 : ¬ 0 < ν {g} := hle {g} (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hs))
    exact h0 hg
  refine spectralGap_pos_of_one_mem_support_of_dense ν t (hmem_supp 1 hone) ?_
  have hsub : (Subgroup.closure G : Set (Matrix.unitaryGroup ι ℂ)) ⊆
      (Subgroup.closure (Measure.support ν) : Set (Matrix.unitaryGroup ι ℂ)) :=
    Subgroup.closure_mono fun g hg ↦ hmem_supp g (hG g hg)
  exact hdense.mono hsub

/-- Single-qubit Pauli `X` unitary matrix in `U(2)`. -/
noncomputable def pauliXUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(0 : ℂ), 1; 1, 0], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma pauliXUnitary_eq :
    (pauliXUnitary : Matrix (Fin 2) (Fin 2) ℂ) = !![(0 : ℂ), 1; 1, 0] := by
  rw [pauliXUnitary]

/-- Single-qubit Dirac ensemble supported solely on Pauli `X` has zero spectral gap at `t = 1`
(`spectralGap (Measure.dirac pauliXUnitary) 1 = 0`). Note that `Measure.dirac pauliXUnitary`
does not satisfy the invariant-subspace fixed-vector condition (adding `1` still leaves the gap
zero); see `hsCosetMix` below for the sharp counterexample showing that `1 ∈ Measure.support ν`
cannot be omitted from `spectralGap_pos_iff_fixed_subset_invariant`. -/
theorem spectralGap_dirac_pauliX_eq_zero :
    spectralGap (Measure.dirac pauliXUnitary) 1 = 0 := by
  let v_fun : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → ℂ := fun p ↦
    if p.1 0 = 0 ∧ p.2 0 = 0 then 1
    else if p.1 0 = 1 ∧ p.2 0 = 1 then -1
    else 0
  let v : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) := WithLp.toLp 2 v_fun
  have hv_ne : v ≠ 0 := by
    intro h0
    have h00 := congrArg (fun x : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ↦
      x (fun _ ↦ 0, fun _ ↦ 0)) h0
    simp [v, v_fun] at h00
  have hM_mul : momentOp (Measure.dirac pauliXUnitary) 1 *ᵥ v_fun = -v_fun := by
    rw [momentOp_dirac]
    ext ⟨a, b⟩
    simp only [Matrix.mulVec, dotProduct, Pi.neg_apply, momentKernel_apply]
    rw [Fintype.sum_prod_type]
    have hsum1 : ∀ f : (Fin 1 → Fin 2) → ℂ,
        ∑ x : Fin 1 → Fin 2, f x = f (fun _ ↦ 0) + f (fun _ ↦ 1) := by
      intro f
      let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
        { toFun := fun g ↦ g 0
          invFun := fun i _ ↦ i
          left_inv := fun g ↦ by ext j; fin_cases j; rfl
          right_inv := fun i ↦ rfl }
      rw [← Equiv.sum_comp e.symm, Fin.sum_univ_two]
      dsimp [e]
    simp only [hsum1, Fin.prod_univ_one]
    have hFin2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := fun x ↦ by fin_cases x <;> simp
    have ha : a 0 = 0 ∨ a 0 = 1 := hFin2 (a 0)
    have hb : b 0 = 0 ∨ b 0 = 1 := hFin2 (b 0)
    rcases ha with ha0 | ha0 <;> rcases hb with hb0 | hb0 <;>
      simp [pauliXUnitary, v_fun, ha0, hb0]
  have hP_mul : haarMomentOp (Fin 2) 1 *ᵥ v_fun = 0 := by
    have hPM : haarMomentOp (Fin 2) 1 * momentOp (Measure.dirac pauliXUnitary) 1 =
        haarMomentOp (Fin 2) 1 :=
      haarMomentOp_mul_momentOp (Measure.dirac pauliXUnitary) 1
    have heq : haarMomentOp (Fin 2) 1 *ᵥ v_fun = -(haarMomentOp (Fin 2) 1 *ᵥ v_fun) := by
      calc
        haarMomentOp (Fin 2) 1 *ᵥ v_fun
          = (haarMomentOp (Fin 2) 1 * momentOp (Measure.dirac pauliXUnitary) 1) *ᵥ v_fun := by
              rw [hPM]
        _ = haarMomentOp (Fin 2) 1 *ᵥ (momentOp (Measure.dirac pauliXUnitary) 1 *ᵥ v_fun) := by
              rw [Matrix.mulVec_mulVec]
        _ = haarMomentOp (Fin 2) 1 *ᵥ (-v_fun) := by rw [hM_mul]
        _ = -(haarMomentOp (Fin 2) 1 *ᵥ v_fun) := Matrix.mulVec_neg _ _
    ext p
    have hp := congrArg (fun f ↦ f p) heq
    simp only [Pi.neg_apply, Pi.zero_apply] at hp ⊢
    have h2 : (2 : ℂ) * (haarMomentOp (Fin 2) 1 *ᵥ v_fun) p = 0 := by
      calc
        (2 : ℂ) * (haarMomentOp (Fin 2) 1 *ᵥ v_fun) p
          = (haarMomentOp (Fin 2) 1 *ᵥ v_fun) p + (haarMomentOp (Fin 2) 1 *ᵥ v_fun) p := by ring
        _ = (haarMomentOp (Fin 2) 1 *ᵥ v_fun) p - -(haarMomentOp (Fin 2) 1 *ᵥ v_fun) p := by
            ring
        _ = 0 := sub_eq_zero.mpr hp
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  have hR_mul : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (residualOp (Measure.dirac pauliXUnitary) 1) v = -v := by
    ext p
    have hM' : momentOp (Measure.dirac pauliXUnitary) 1 *ᵥ v.ofLp = -v.ofLp := hM_mul
    have hP' : haarMomentOp (Fin 2) 1 *ᵥ v.ofLp = 0 := hP_mul
    rw [Matrix.ofLp_toEuclideanCLM, residualOp_eq, Matrix.sub_mulVec, hM', hP', sub_zero]
    rfl
  have hge1 : 1 ≤ opNormMat (residualOp (Measure.dirac pauliXUnitary) 1) := by
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hle := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp (Measure.dirac pauliXUnitary) 1)) v
    rw [hR_mul, norm_neg, ← opNormMat_eq_norm_toEuclideanCLM] at hle
    nlinarith
  have hle1 : opNormMat (residualOp (Measure.dirac pauliXUnitary) 1) ≤ 1 :=
    opNormMat_residualOp_le_one (Measure.dirac pauliXUnitary) 1
  rw [spectralGap_eq, le_antisymm hle1 hge1, sub_self]

section DropIdentityCounterexample

private lemma toEuclideanCLM_val {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) (i : n) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) A v) i = ∑ j : n, A i j * v j := rfl

private lemma mem_support_of_singleton_pos
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} (hx : 0 < μ {x}) : x ∈ μ.support := by
  rw [Measure.mem_support_iff, Filter.Frequently]
  intro hev
  rw [Filter.eventually_smallSets] at hev
  obtain ⟨s, hs, hle⟩ := hev
  have h0 : ¬ 0 < μ {x} := hle {x} (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hs))
  exact h0 hx

private lemma notMem_support_of_isOpen_measure_zero
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {x : X} {U : Set X}
    (hU : IsOpen U) (hx : x ∈ U) (hμ : μ U = 0) : x ∉ μ.support := by
  rw [Measure.notMem_support_iff, Filter.eventually_smallSets]
  exact ⟨U, hU.mem_nhds hx, fun t ht ↦ measure_mono_null ht hμ⟩

private def f0 : Fin 1 → Fin 2 := fun _ ↦ 0
private def f1 : Fin 1 → Fin 2 := fun _ ↦ 1

private lemma f0_ne_f1 : f0 ≠ f1 := fun h ↦ by
  have := congrFun h 0; simp [f0, f1] at this

private lemma sum_fin1_fin2_prod {M : Type*} [AddCommMonoid M]
    (g : (Fin 1 → Fin 2) × (Fin 1 → Fin 2) → M) :
    ∑ p : (Fin 1 → Fin 2) × (Fin 1 → Fin 2), g p =
      g (f0, f0) + g (f0, f1) + g (f1, f0) + g (f1, f1) := by
  have h1 : (Finset.univ : Finset (Fin 1 → Fin 2)) = {f0, f1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    generalize hx : x 0 = a
    fin_cases a
    · left; ext k; fin_cases k; exact congrArg Fin.val hx
    · right; ext k; fin_cases k; exact congrArg Fin.val hx
  rw [Fintype.sum_prod_type, h1]
  simp only [Finset.sum_pair f0_ne_f1]
  abel

private lemma ext_fin1_fin2_cases (p : (Fin 1 → Fin 2) × (Fin 1 → Fin 2)) :
    p = (f0, f0) ∨ p = (f0, f1) ∨ p = (f1, f0) ∨ p = (f1, f1) := by
  generalize ha : p.1 0 = a
  generalize hb : p.2 0 = b
  fin_cases a <;> fin_cases b
  · left; exact Prod.ext (funext fun k ↦ by fin_cases k; exact ha)
      (funext fun k ↦ by fin_cases k; exact hb)
  · right; left; exact Prod.ext (funext fun k ↦ by fin_cases k; exact ha)
      (funext fun k ↦ by fin_cases k; exact hb)
  · right; right; left; exact Prod.ext (funext fun k ↦ by fin_cases k; exact ha)
      (funext fun k ↦ by fin_cases k; exact hb)
  · right; right; right; exact Prod.ext (funext fun k ↦ by fin_cases k; exact ha)
      (funext fun k ↦ by fin_cases k; exact hb)

private noncomputable def vZ :
    EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) :=
  WithLp.toLp 2 fun p ↦
    if p = (f0, f0) then (1 : ℂ) else if p = (f1, f1) then -1 else 0

private noncomputable def vX :
    EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) :=
  WithLp.toLp 2 fun p ↦
    if p = (f0, f1) then (1 : ℂ) else if p = (f1, f0) then 1 else 0

private lemma norm_vZ : ‖vZ‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]; congr 1
  rw [sum_fin1_fin2_prod]
  simp [vZ, f0_ne_f1, f0_ne_f1.symm]; norm_num

private lemma norm_vX : ‖vX‖ = Real.sqrt 2 := by
  rw [EuclideanSpace.norm_eq]; congr 1
  rw [sum_fin1_fin2_prod]
  simp [vX, f0_ne_f1, f0_ne_f1.symm]; norm_num

private lemma haarMomentOp_vZ :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) vZ = 0 := by
  have hX_vZ :
      Matrix.toEuclideanCLM (𝕜 := ℂ)
          (momentKernel (pauliXUnitary : Matrix (Fin 2) (Fin 2) ℂ) 1) vZ = -vZ := by
    ext p
    rw [toEuclideanCLM_val, sum_fin1_fin2_prod]
    rcases ext_fin1_fin2_cases p with rfl | rfl | rfl | rfl <;>
      simp [vZ, pauliXUnitary, momentKernel_apply, f0, f1, f0_ne_f1, f0_ne_f1.symm]
  have hP : Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) vZ =
      -Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) vZ := by
    calc
      Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) vZ
        = Matrix.toEuclideanCLM (𝕜 := ℂ)
            (haarMomentOp (Fin 2) 1 * momentKernel (pauliXUnitary : Matrix _ _ ℂ) 1) vZ := by
            rw [haarMomentOp_mul_momentKernel]
      _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1)
            (Matrix.toEuclideanCLM (𝕜 := ℂ)
              (momentKernel (pauliXUnitary : Matrix _ _ ℂ) 1) vZ) := by
            rw [map_mul]; rfl
      _ = Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) (-vZ) := by rw [hX_vZ]
      _ = -Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) vZ := map_neg _ _
  ext p
  have hp := congrArg (fun w : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)) ↦ w p) hP
  simp only [PiLp.neg_apply, PiLp.zero_apply] at hp ⊢
  have h2 : (2 : ℂ) * (Matrix.toEuclideanCLM (𝕜 := ℂ) (haarMomentOp (Fin 2) 1) vZ) p = 0 := by
    linear_combination hp
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma inv_sqrt2_sq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have hsq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [← mul_inv, hsq]

private lemma toEuclideanCLM_mul_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) A (Matrix.toEuclideanCLM (𝕜 := ℂ) B v) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (A * B) v := by
  rw [map_mul]
  rfl

/-- Single-qubit Hadamard unitary matrix `H` in `U(2)`. -/
noncomputable def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1], by
    rw [Matrix.mem_unitaryGroup_iff', star_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    have hsc : star ((Real.sqrt 2 : ℂ)⁻¹) * (Real.sqrt 2 : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
      simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal]
      exact inv_sqrt2_sq
    have hMM : star (!![(1 : ℂ), 1; 1, -1]) * !![(1 : ℂ), 1; 1, -1] =
        (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, one_add_one_eq_two]
    rw [hsc, hMM, smul_smul]
    norm_num⟩

lemma hadamardUnitary_eq :
    (hadamardUnitary : Matrix (Fin 2) (Fin 2) ℂ) =
      ((Real.sqrt 2 : ℂ)⁻¹) • !![(1 : ℂ), 1; 1, -1] := by
  rw [hadamardUnitary]

/-- Single-qubit phase gate `S = \mathrm{diag}(1, i)` in `U(2)`. -/
noncomputable def phaseSUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![(1 : ℂ), 0; 0, Complex.I], by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

lemma phaseSUnitary_eq :
    (phaseSUnitary : Matrix (Fin 2) (Fin 2) ℂ) = !![(1 : ℂ), 0; 0, Complex.I] := by
  rw [phaseSUnitary]

/-- Single-qubit coset mixture `\nu_{\mathrm{HS}} = \frac{1}{2} \delta_H + \frac{1}{2} \delta_{HS}`
on `U(2)`: its support omits the identity `1`, every vector fixed by its support is already
globally `U(2)^{\otimes 1, 1}`-invariant, yet `\Delta_{\nu_{\mathrm{HS}}}^{(1)} = 0`. -/
noncomputable def hsCosetMix : Measure (Matrix.unitaryGroup (Fin 2) ℂ) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac hadamardUnitary +
    ENNReal.ofReal (1 / 2) • Measure.dirac (hadamardUnitary * phaseSUnitary)

lemma hsCosetMix_def :
    hsCosetMix =
      ENNReal.ofReal (1 / 2) • Measure.dirac hadamardUnitary +
        ENNReal.ofReal (1 / 2) • Measure.dirac (hadamardUnitary * phaseSUnitary) := by
  rw [hsCosetMix]

lemma isProbabilityMeasure_hsCosetMix : IsProbabilityMeasure hsCosetMix := by
  refine ⟨?_⟩
  simp only [hsCosetMix, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma hadamard_vZ :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1) vZ =
      vX := by
  ext p
  rw [toEuclideanCLM_val, sum_fin1_fin2_prod]
  rcases ext_fin1_fin2_cases p with rfl | rfl | rfl | rfl <;>
    simp only [vZ, vX, PiLp.toLp_apply, ↓reduceIte, Prod.mk.injEq, f0_ne_f1, f0_ne_f1.symm,
      and_false, false_and, mul_zero, add_zero, hadamardUnitary,
      momentKernel_apply, f0, f1, Fin.prod_univ_one, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal,
      star_neg, mul_one, mul_neg, neg_mul, neg_neg]
  · ring
  · linear_combination (2 : ℂ) * inv_sqrt2_sq
  · linear_combination (2 : ℂ) * inv_sqrt2_sq
  · ring

private lemma phaseS_vZ :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (phaseSUnitary : Matrix _ _ ℂ) 1) vZ =
      vZ := by
  ext p
  rw [toEuclideanCLM_val, sum_fin1_fin2_prod]
  rcases ext_fin1_fin2_cases p with rfl | rfl | rfl | rfl <;>
    simp [vZ, phaseSUnitary, momentKernel_apply, f0, f1, f0_ne_f1, f0_ne_f1.symm]

private lemma hsCosetMix_momentOp :
    momentOp hsCosetMix 1 =
      ((1 / 2 : ℝ) : ℂ) • momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1 +
        ((1 / 2 : ℝ) : ℂ) • momentKernel
          ((hadamardUnitary * phaseSUnitary : Matrix.unitaryGroup (Fin 2) ℂ) :
            Matrix _ _ ℂ) 1 := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac hadamardUnitary) :=
    ⟨by simp⟩
  have h2 : IsFiniteMeasure
      (ENNReal.ofReal (1 / 2) • Measure.dirac (hadamardUnitary * phaseSUnitary)) :=
    ⟨by simp⟩
  unfold hsCosetMix
  rw [momentOp_add, momentOp_smul, momentOp_smul, momentOp_dirac, momentOp_dirac]
  simp

/-- The identity gate `1` does not belong to `hsCosetMix.support`. -/
theorem one_notMem_support_hsCosetMix :
    (1 : Matrix.unitaryGroup (Fin 2) ℂ) ∉ hsCosetMix.support := by
  have hne2 : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Real.sqrt_pos.mpr (by norm_num)))
  have hopen : IsOpen (({hadamardUnitary, hadamardUnitary * phaseSUnitary} :
      Set (Matrix.unitaryGroup (Fin 2) ℂ))ᶜ) :=
    ((isClosed_singleton).union isClosed_singleton).isOpen_compl
  have hzero : hsCosetMix
      (({hadamardUnitary, hadamardUnitary * phaseSUnitary} : Set _)ᶜ) = 0 := by
    simp only [hsCosetMix, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul]
    rw [Measure.dirac_apply' _ hopen.measurableSet, Measure.dirac_apply' _ hopen.measurableSet]
    simp
  refine notMem_support_of_isOpen_measure_zero hopen ?_ hzero
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrArg
      (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp [hadamardUnitary] at h01
    exact hne2 h01.symm
  · intro h
    have h01 := congrArg
      (fun U : Matrix.unitaryGroup (Fin 2) ℂ ↦ (U : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h
    simp [hadamardUnitary, phaseSUnitary] at h01

/-- Every vector fixed by all gates in `hsCosetMix.support` at `t = 1` lies in the global
invariant subspace `momentInvariantSubspace (Fin 2) 1`. -/
theorem hsCosetMix_fixed_subset_invariant :
    ∀ v : EuclideanSpace ℂ ((Fin 1 → Fin 2) × (Fin 1 → Fin 2)),
      (∀ U ∈ hsCosetMix.support,
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (U : Matrix (Fin 2) (Fin 2) ℂ) 1) v = v) →
      v ∈ momentInvariantSubspace (Fin 2) 1 := by
  have hH_mem : hadamardUnitary ∈ hsCosetMix.support := by
    refine mem_support_of_singleton_pos ?_
    calc (0 : ENNReal) < ENNReal.ofReal (1 / 2) := by simp
      _ = ENNReal.ofReal (1 / 2) * Measure.dirac hadamardUnitary {hadamardUnitary} := by
          simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      _ ≤ hsCosetMix {hadamardUnitary} := by simp [hsCosetMix]
  have hHS_mem : hadamardUnitary * phaseSUnitary ∈ hsCosetMix.support := by
    refine mem_support_of_singleton_pos ?_
    calc (0 : ENNReal) < ENNReal.ofReal (1 / 2) := by simp
      _ = ENNReal.ofReal (1 / 2) *
            Measure.dirac (hadamardUnitary * phaseSUnitary)
              {hadamardUnitary * phaseSUnitary} := by
          simp [Measure.dirac_apply' _ (MeasurableSet.singleton _)]
      _ ≤ hsCosetMix {hadamardUnitary * phaseSUnitary} := by simp [hsCosetMix]
  intro v hv
  have hvH := hv hadamardUnitary hH_mem
  have hvHS := hv (hadamardUnitary * phaseSUnitary) hHS_mem
  have hvS :
      Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (phaseSUnitary : Matrix _ _ ℂ) 1) v = v := by
    have h1 : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (phaseSUnitary : Matrix _ _ ℂ) 1) v) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1) v := by
      have hcomp :
          Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1)
            (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (phaseSUnitary : Matrix _ _ ℂ) 1) v) =
          Matrix.toEuclideanCLM (𝕜 := ℂ)
            (momentKernel ((hadamardUnitary : Matrix _ _ ℂ) *
              (phaseSUnitary : Matrix _ _ ℂ)) 1) v := by
        rw [toEuclideanCLM_mul_apply, momentKernel_mul]
      rw [hcomp]
      exact hvHS.trans hvH.symm
    have h2 := congrArg
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ)ᴴ 1)) h1
    have hunit : (hadamardUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (hadamardUnitary : Matrix _ _ ℂ) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hadamardUnitary.2
    have hL : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ)ᴴ 1)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1)
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (phaseSUnitary : Matrix _ _ ℂ) 1) v)) =
        Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (phaseSUnitary : Matrix _ _ ℂ) 1) v := by
      rw [toEuclideanCLM_mul_apply, ← momentKernel_mul, hunit, momentKernel_one, map_one]
      rfl
    have hR : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ)ᴴ 1)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (momentKernel (hadamardUnitary : Matrix _ _ ℂ) 1) v) =
        v := by
      rw [toEuclideanCLM_mul_apply, ← momentKernel_mul, hunit, momentKernel_one, map_one]
      rfl
    exact hL.symm.trans (h2.trans hR)
  have h01_zero : v (f0, f1) = 0 := by
    have hcoord := congrArg (fun w : EuclideanSpace ℂ _ ↦ w (f0, f1)) hvS
    rw [toEuclideanCLM_val, sum_fin1_fin2_prod] at hcoord
    have hmul : -Complex.I * v (f0, f1) = v (f0, f1) := by
      simpa [phaseSUnitary, momentKernel_apply, f0, f1] using hcoord
    have hneI : (-Complex.I - 1 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact (mul_eq_zero.mp (by linear_combination hmul :
      (-Complex.I - 1) * v (f0, f1) = 0)).resolve_left hneI
  have h10_zero : v (f1, f0) = 0 := by
    have hcoord := congrArg (fun w : EuclideanSpace ℂ _ ↦ w (f1, f0)) hvS
    rw [toEuclideanCLM_val, sum_fin1_fin2_prod] at hcoord
    have hmul : Complex.I * v (f1, f0) = v (f1, f0) := by
      simpa [phaseSUnitary, momentKernel_apply, f0, f1] using hcoord
    have hneI : (Complex.I - 1 : ℂ) ≠ 0 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact (mul_eq_zero.mp (by linear_combination hmul :
      (Complex.I - 1) * v (f1, f0) = 0)).resolve_left hneI
  have hdiag_eq : v (f0, f0) = v (f1, f1) := by
    have hcoord := congrArg (fun w : EuclideanSpace ℂ _ ↦ w (f0, f1)) hvH
    rw [toEuclideanCLM_val, sum_fin1_fin2_prod, h01_zero, h10_zero] at hcoord
    simp only [hadamardUnitary, momentKernel_apply, f0, f1, Fin.prod_univ_one,
      Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, mul_zero, add_zero,
      star_inv₀, Complex.star_def, Complex.conj_ofReal, star_neg,
      mul_one, mul_neg, neg_mul] at hcoord
    have hmul : (2 : ℂ)⁻¹ * (v (f0, f0) - v (f1, f1)) = 0 := by
      linear_combination hcoord - (v (f0, f0) - v (f1, f1)) * inv_sqrt2_sq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by norm_num))
  rw [mem_momentInvariantSubspace_iff]
  intro U
  ext p
  rw [toEuclideanCLM_val, sum_fin1_fin2_prod, h01_zero, h10_zero]
  simp only [mul_zero, add_zero, momentKernel_apply, Fin.prod_univ_one, f0, f1]
  rw [← hdiag_eq, ← add_mul]
  have hunit := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M (p.1 0) (p.2 0)) hunit
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.star_apply] at hU
  rw [hU]
  rcases ext_fin1_fin2_cases p with rfl | rfl | rfl | rfl <;>
    simp [f0, f1, h01_zero, h10_zero, hdiag_eq]

/-- **Sharp necessity of `1 ∈ Measure.support ν`** (`main.tex` line 216):
`hsCosetMix` has `1 ∉ hsCosetMix.support`, satisfies the invariant-subspace fixed-vector
condition `hsCosetMix_fixed_subset_invariant`, yet has zero spectral gap (`spectralGap = 0`). -/
theorem spectralGap_hsCosetMix_eq_zero : spectralGap hsCosetMix 1 = 0 := by
  have : IsProbabilityMeasure hsCosetMix := isProbabilityMeasure_hsCosetMix
  have hHS_vZ : Matrix.toEuclideanCLM (𝕜 := ℂ)
      (momentKernel ((hadamardUnitary * phaseSUnitary : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix _ _ ℂ) 1) vZ = vX := by
    have hcoe : ((hadamardUnitary * phaseSUnitary : Matrix.unitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ) =
        (hadamardUnitary : Matrix _ _ ℂ) * (phaseSUnitary : Matrix _ _ ℂ) := rfl
    rw [hcoe, momentKernel_mul, ← toEuclideanCLM_mul_apply, phaseS_vZ, hadamard_vZ]
  have hM_vZ : Matrix.toEuclideanCLM (𝕜 := ℂ) (momentOp hsCosetMix 1) vZ = vX := by
    rw [hsCosetMix_momentOp, map_add, map_smul, map_smul, add_apply,
      smul_apply, smul_apply, hadamard_vZ, hHS_vZ, ← add_smul]
    norm_num
  have hR_vZ : Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp hsCosetMix 1) vZ = vX := by
    rw [residualOp_eq, map_sub, sub_apply, hM_vZ, haarMomentOp_vZ, sub_zero]
  have hnorm_ge : 1 ≤ opNormMat (residualOp hsCosetMix 1) := by
    have h1 := ContinuousLinearMap.le_opNorm
      (Matrix.toEuclideanCLM (𝕜 := ℂ) (residualOp hsCosetMix 1)) vZ
    rw [hR_vZ, ← opNormMat_eq_norm_toEuclideanCLM, norm_vZ, norm_vX] at h1
    have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    nlinarith
  have hnonneg := spectralGap_nonneg hsCosetMix 1
  rw [spectralGap_eq] at hnonneg ⊢
  linarith

end DropIdentityCounterexample

end UniversalGateGap

end Papers.arxiv_2504_07390
