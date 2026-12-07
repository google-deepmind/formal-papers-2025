module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Scott, Dáire O'Kane, Andraž
   Jelinčič, James Foster, "Underdamped Langevin MCMC with third order convergence",
   arXiv:2508.16485 (v1), https://arxiv.org/abs/2508.16485. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16485.GlobalError
public import Papers.arxiv_2508_16485.Potentials
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Coupling
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.KolmogorovExpectation

/-!
# `W_2` Wasserstein Convergence of QUICSORT and Non-Vacuous Multi-D Witnesses (`arXiv:2508.16485v1`)

This module proves the `W_2 <= L_2` coupling inequality (`eq:W2_L2_bound`), the third-order
`2`-Wasserstein convergence theorem for constant-stepsize QUICSORT (`thm:W2_convergence`) via
optimal `2`-Wasserstein coupling and Markov distributional invariance, and concrete
multi-dimensional (`d >= 2`) witnesses verifying that all hypotheses of `global_error_bound` and
`quicsort_W2_convergence` hold jointly on both `quadraticPotential` (`d = 2`) and the Bayesian
logistic regression potential `logisticPotential` (`d + 1 = 3`), all under standard Lean axioms.

## Source correspondence

* `eq:W2_L2_bound` and `thm:W2_convergence` (lines 140–146) in `arXiv:2508.16485v1`.

## Formalization notes

* `thm:W2_convergence` (line 142) omits the small-step constraint `h <= h₀` (`quicsortMaxStep`),
  the Theorem 7 / Theorem 39 friction hypothesis `γ ≥ 2 √(u M₁)`, and `c > 0` in the existential
  quantifier (though used in the bound), and relies on `X₀ ∈ L_2(μ₀)` and `V₀ ~ N(0, u I_d)`
  independent of `(X₀, W)` to define the synchronous coupling with stationarity. See
  `ErrataGlobalDivergence.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_16485

open MeasureTheory ProbabilityTheory Real Set TauCeti
open scoped ENNReal NNReal BigOperators Topology RealInnerProductSpace

/-! ### `W_2 <= L_2` Coupling Bound (`eq:W2_L2_bound`) -/

section WassersteinCouplingBound

/-- For any coupling `(X, Y)` on `(Ω, P)` with `X ~ μ`, `Y ~ ν` and `X - Y ∈ L_2(P)`,
the `2`-Wasserstein extended distance satisfies `W_2(μ, ν) <= ‖X - Y‖_{L_2(P)}`
(`eq:W2_L2_bound`). -/
theorem wassersteinEDist_le_lpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hdiff : MemLp (fun ω ↦ X ω - Y ω) 2 P) :
    wassersteinEDist 2 μ ν ≤ ENNReal.ofReal (lpNorm (fun ω ↦ X ω - Y ω) 2 P) := by
  have hπ : IsCoupling (P.map fun ω ↦ (X ω, Y ω)) μ ν :=
    TauCeti.isCoupling_map_prodMk_of_aemeasurable hX.aemeasurable hY.aemeasurable
      hX.map_eq hY.map_eq
  refine (wassersteinEDist_le hπ 2).trans ?_
  rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable
    (hX.aemeasurable.prodMk hY.aemeasurable)]
  change eLpNorm (fun ω ↦ edist (X ω) (Y ω)) 2 P ≤ _
  have hcongr : eLpNorm (fun ω ↦ edist (X ω) (Y ω)) 2 P = eLpNorm (fun ω ↦ X ω - Y ω) 2 P :=
    eLpNorm_congr_eNorm_ae
      ((measurable_edist.comp_aemeasurable
        (hX.aemeasurable.prodMk hY.aemeasurable)).aestronglyMeasurable)
      hdiff.aestronglyMeasurable
      (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])
  rw [hcongr, lpNorm, ENNReal.ofReal_toReal hdiff.eLpNorm_ne_top]

/-- Real-valued version of `wassersteinEDist_le_lpNorm_two` (`eq:W2_L2_bound`). -/
theorem wassersteinEDist_toReal_le_lpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {μ ν : Measure (EuclideanSpace ℝ (Fin d))} {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : HasLaw X μ P) (hY : HasLaw Y ν P) (hdiff : MemLp (fun ω ↦ X ω - Y ω) 2 P) :
    (wassersteinEDist 2 μ ν).toReal ≤ lpNorm (fun ω ↦ X ω - Y ω) 2 P :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (wassersteinEDist_le_lpNorm_two hX hY hdiff)).trans_eq
    (ENNReal.toReal_ofReal lpNorm_nonneg)

/-- Pushforward specialization of `wassersteinEDist_le_lpNorm_two` (`eq:W2_L2_bound`). -/
theorem wassersteinEDist_map_le_lpNorm_two {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hdiff : MemLp (fun ω ↦ X ω - Y ω) 2 P) :
    wassersteinEDist 2 (P.map X) (P.map Y) ≤
      ENNReal.ofReal (lpNorm (fun ω ↦ X ω - Y ω) 2 P) :=
  wassersteinEDist_le_lpNorm_two ⟨hX, rfl⟩ ⟨hY, rfl⟩ hdiff

end WassersteinCouplingBound

/-! ### Canonical Law of Brownian Functionals and QUICSORT Markov Invariance -/

section DistributionalInvariance

private noncomputable def bmVecLaw (d : ℕ) (k : Fin 4) (h : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (bmVariance k h))).map
    (WithLp.toLp 2)

private noncomputable def bmWHKLaw (d : ℕ) (h : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun k : Fin 4 ↦ bmVecLaw d k h).map (fun p ↦ (p 0, p 1, p 2))

private lemma measurable_coord_lin_bm_integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (i : Fin d)
    (a b : ℝ) {c : ℝ → ℝ} (hc : Continuous c) :
    Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
      (fun ω ↦ a * (∫ u in (0 : ℝ)..(t₁ - t₀), c u • (W (t₀ + u) ω - W t₀ ω)) i +
        b * (W t₁ ω i - W t₀ ω i)) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.mpr hlt
  have ht1_eq : (t₀ : ℝ) + (t₁ - t₀) = t₁ := add_sub_cancel _ _
  have hinc : ∀ u : ℝ, 0 ≤ u →
      Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
        (fun ω ↦ W (t₀ + u) ω i - W t₀ ω i) := fun u hu ↦ by
    have heq : (fun ω ↦ W (t₀ + u) ω i - W t₀ ω i) =
        (fun f : ℝ≥0 → ℝ ↦ f (t₀ + u.toNNReal) - f t₀) ∘
          (fun ω (s : ℝ≥0) ↦ W s ω i) := by
      ext ω
      simp [Real.coe_toNNReal u hu]
    rw [heq]
    exact ((measurable_pi_apply (t₀ + u.toNNReal)).sub (measurable_pi_apply t₀)).comp
      (measurable_iff_comap_le.mpr le_rfl)
  have hW_end :
      Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
        (fun ω ↦ W t₁ ω i - W t₀ ω i) := by
    simpa [ht1_eq] using hinc (t₁ - t₀) hpos.le
  have hcont_i : ∀ ω, Continuous (fun u : ℝ ↦ c u * (W (t₀ + u) ω i - W t₀ ω i)) := fun ω ↦
    hc.mul (((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
      ((hW.continuous_path ω).comp (continuous_const.add continuous_id))).sub continuous_const)
  have heq_proj : ∀ ω, (∫ u in (0 : ℝ)..(t₁ - t₀), c u • (W (t₀ + u) ω - W t₀ ω)) i =
      ∫ u in (0 : ℝ)..(t₁ - t₀), c u * (W (t₀ + u) ω i - W t₀ ω i) := fun ω ↦ by
    have hcont_w : Continuous (fun u : ℝ ↦ c u • (W (t₀ + u) ω - W t₀ ω)) :=
      hc.smul (((hW.continuous_path ω).comp (continuous_const.add continuous_id)).sub
        continuous_const)
    exact ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hcont_w.intervalIntegrable 0 _)).symm
  simp_rw [heq_proj]
  have hint := measurable_intervalIntegral_of_continuous_of_measurable hpos.le hcont_i
    fun u hu ↦ (hinc u hu.1).const_mul _
  exact (hint.const_mul a).add (hW_end.const_mul b)

private lemma measurable_coord_bmVec_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (i : Fin d) (k : Fin 4) :
    Measurable[MeasurableSpace.comap (fun ω (s : ℝ≥0) ↦ W s ω i) inferInstance]
      (fun ω ↦ bmVec k W t₀ t₁ ω i) := by
  fin_cases k
  · have h := measurable_coord_lin_bm_integral hW t₀ hlt i 0 1 (c := fun _ ↦ 0) continuous_zero
    convert h using 2 with ω
    change bmVec 0 W t₀ t₁ ω i = _
    rw [bmVec_zero, bmW_eq]
    simp
  · have h := measurable_coord_lin_bm_integral hW t₀ hlt i (t₁ - t₀)⁻¹ (-(1 / 2 : ℝ))
      (c := fun _ ↦ 1) continuous_one
    convert h using 2 with ω
    change bmVec 1 W t₀ t₁ ω i = _
    rw [bmVec_one, bmH_eq_shifted hW hlt]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, one_smul]
    ring
  · have h := measurable_coord_lin_bm_integral hW t₀ hlt i ((t₁ - t₀) ^ 2)⁻¹ (1 / 12 : ℝ)
      (c := fun u ↦ (t₁ - t₀) / 2 - u) (continuous_const.sub continuous_id)
    convert h using 2 with ω
    change bmVec 2 W t₀ t₁ ω i = _
    rw [bmVec_two, bmK_eq_shifted hW hlt]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  · have h := measurable_coord_lin_bm_integral hW t₀ hlt i ((t₁ - t₀) ^ 3)⁻¹ (-(1 / 120 : ℝ))
      (c := fun u ↦ (t₁ - t₀) ^ 2 / 10 - u * (t₁ - t₀) / 2 + u ^ 2 / 2)
      (((continuous_const.sub ((continuous_id.mul continuous_const).div_const 2)).add
        ((continuous_pow 2).div_const 2)))
    convert h using 2 with ω
    change bmVec 3 W t₀ t₁ ω i = _
    rw [bmVec_three, bmM_eq_shifted hW hlt]
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma map_bmVec_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) (k : Fin 4) :
    P.map (bmVec k W t₀ t₁) = bmVecLaw d k (t₁ - t₀) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hind_W := (iIndepFun_iff_iIndep _ _ _).mp hW.coord_indep
  have hind_k : iIndepFun (fun i ω ↦ bmVec k W t₀ t₁ ω i) P := by
    rw [iIndepFun_iff_iIndep]
    rw [iIndep_iff] at hind_W ⊢
    intro s f hf
    exact hind_W s fun i hi ↦ (measurable_coord_bmVec_local hW t₀ hlt i k).comap_le _ (hf i hi)
  have hm_coord : ∀ i : Fin d, Measurable (fun ω ↦ bmVec k W t₀ t₁ ω i) := fun i ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (measurable_bmVec hW t₀ hlt k)
  have hpi : P.map (fun ω (i : Fin d) ↦ bmVec k W t₀ t₁ ω i) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (Real.toNNReal (bmVariance k (t₁ - t₀))) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun i ↦ (hm_coord i).aemeasurable).mp hind_k]
    congr 1
    funext i
    exact (bmVec_coord_hasLaw hW t₀ hlt k i).map_eq
  have hcomp : bmVec k W t₀ t₁ =
      (WithLp.toLp 2) ∘ fun ω (i : Fin d) ↦ bmVec k W t₀ t₁ ω i := by
    ext ω i; rfl
  rw [hcomp, ← Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
    (measurable_pi_iff.mpr hm_coord), hpi, bmVecLaw]

private lemma map_bmWHK_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    (t₀ : ℝ≥0) {t₁ : ℝ} (hlt : (t₀ : ℝ) < t₁) :
    P.map (fun ω ↦ (bmW W t₀ t₁ ω, bmH W t₀ t₁ ω, bmK W t₀ t₁ ω)) = bmWHKLaw d (t₁ - t₀) := by
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hind := iIndepFun_bmVec hW t₀ hlt
  have hpi : P.map (fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω) =
      Measure.pi fun k : Fin 4 ↦ bmVecLaw d k (t₁ - t₀) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦
      (measurable_bmVec hW t₀ hlt k).aemeasurable).mp hind]
    congr 1
    funext k
    exact map_bmVec_eq hW t₀ hlt k
  have hcomp : (fun ω ↦ (bmW W t₀ t₁ ω, bmH W t₀ t₁ ω, bmK W t₀ t₁ ω)) =
      (fun p : Fin 4 → EuclideanSpace ℝ (Fin d) ↦ (p 0, p 1, p 2)) ∘
        fun ω (k : Fin 4) ↦ bmVec k W t₀ t₁ ω := by
    funext ω; simp only [Function.comp_apply, bmVec_zero, bmVec_one, bmVec_two]
  rw [hcomp, ← Measure.map_map
    ((measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2)))
    (measurable_pi_iff.mpr fun k ↦ measurable_bmVec hW t₀ hlt k), hpi, bmWHKLaw]

private lemma quicsortProcess_map_eq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d : ℕ} {M₁ : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hh0 : 0 < h)
    {W₁ : ℝ → Ω₁ → EuclideanSpace ℝ (Fin d)} (hW₁ : IsStandardBrownianVec W₁ P₁)
    {W₂ : ℝ → Ω₂ → EuclideanSpace ℝ (Fin d)} (hW₂ : IsStandardBrownianVec W₂ P₂)
    {X₁ V₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} {X₂ V₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hX₁ : AEMeasurable X₁ P₁) (hV₁ : AEMeasurable V₁ P₁)
    (hX₂ : AEMeasurable X₂ P₂) (hV₂ : AEMeasurable V₂ P₂)
    (hinit : P₁.map (fun ω ↦ (X₁ ω, V₁ ω)) = P₂.map (fun ω ↦ (X₂ ω, V₂ ω)))
    (hind₁ : IndepFun (fun ω ↦ (X₁ ω, V₁ ω)) (fun ω (s : ℝ≥0) ↦ W₁ (s : ℝ) ω) P₁)
    (hind₂ : IndepFun (fun ω ↦ (X₂ ω, V₂ ω)) (fun ω (s : ℝ≥0) ↦ W₂ (s : ℝ) ω) P₂)
    (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    P₁.map (quicsortProcess f γ u t W₁ (fun ω ↦ (X₁ ω, V₁ ω)) n) =
      P₂.map (quicsortProcess f γ u t W₂ (fun ω ↦ (X₂ ω, V₂ ω)) n) := by
  intro t
  have : IsProbabilityMeasure P₁ := hW₁.isProbabilityMeasure
  have : IsProbabilityMeasure P₂ := hW₂.isProbabilityMeasure
  let X₁' := hX₁.mk X₁
  let V₁' := hV₁.mk V₁
  let X₂' := hX₂.mk X₂
  let V₂' := hV₂.mk V₂
  have hX₁_m : Measurable X₁' := hX₁.measurable_mk
  have hV₁_m : Measurable V₁' := hV₁.measurable_mk
  have hX₂_m : Measurable X₂' := hX₂.measurable_mk
  have hV₂_m : Measurable V₂' := hV₂.measurable_mk
  have hae₁ : (fun ω ↦ (X₁ ω, V₁ ω)) =ᵐ[P₁] fun ω ↦ (X₁' ω, V₁' ω) := by
    filter_upwards [hX₁.ae_eq_mk, hV₁.ae_eq_mk] with ω h1 h2; exact Prod.ext h1 h2
  have hae₂ : (fun ω ↦ (X₂ ω, V₂ ω)) =ᵐ[P₂] fun ω ↦ (X₂' ω, V₂' ω) := by
    filter_upwards [hX₂.ae_eq_mk, hV₂.ae_eq_mk] with ω h1 h2; exact Prod.ext h1 h2
  have hmap₁ : P₁.map (quicsortProcess f γ u t W₁ (fun ω ↦ (X₁ ω, V₁ ω)) n) =
      P₁.map (quicsortProcess f γ u t W₁ (fun ω ↦ (X₁' ω, V₁' ω)) n) :=
    Measure.map_congr (quicsortProcess_ae_congr f γ u t W₁ hX₁.ae_eq_mk hV₁.ae_eq_mk n)
  have hmap₂ : P₂.map (quicsortProcess f γ u t W₂ (fun ω ↦ (X₂ ω, V₂ ω)) n) =
      P₂.map (quicsortProcess f γ u t W₂ (fun ω ↦ (X₂' ω, V₂' ω)) n) :=
    Measure.map_congr (quicsortProcess_ae_congr f γ u t W₂ hX₂.ae_eq_mk hV₂.ae_eq_mk n)
  rw [hmap₁, hmap₂]
  clear hmap₁ hmap₂
  have hinit' : P₁.map (fun ω ↦ (X₁' ω, V₁' ω)) = P₂.map (fun ω ↦ (X₂' ω, V₂' ω)) := by
    rw [← Measure.map_congr hae₁, ← Measure.map_congr hae₂, hinit]
  have hind₁' : IndepFun (fun ω ↦ (X₁' ω, V₁' ω)) (fun ω (s : ℝ≥0) ↦ W₁ (s : ℝ) ω) P₁ :=
    hind₁.congr hae₁ .rfl
  have hind₂' : IndepFun (fun ω ↦ (X₂' ω, V₂' ω)) (fun ω (s : ℝ≥0) ↦ W₂ (s : ℝ) ω) P₂ :=
    hind₂.congr hae₂ .rfl
  have hF₁ := isFilteredStandardBrownianVec_sup_comap hW₁ (hX₁_m.prodMk hV₁_m) hind₁'
  have hF₂ := isFilteredStandardBrownianVec_sup_comap hW₂ (hX₂_m.prodMk hV₂_m) hind₂'
  have hX₁_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₁' ω, V₁' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W₁ (s : ℝ) ω)
        (fun s ↦ (hW₁.measurable_eval s).stronglyMeasurable) 0)] X₁' :=
    (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hV₁_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₁' ω, V₁' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W₁ (s : ℝ) ω)
        (fun s ↦ (hW₁.measurable_eval s).stronglyMeasurable) 0)] V₁' :=
    (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hX₂_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₂' ω, V₂' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W₂ (s : ℝ) ω)
        (fun s ↦ (hW₂.measurable_eval s).stronglyMeasurable) 0)] X₂' :=
    (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hV₂_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (X₂' ω, V₂' ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W₂ (s : ℝ) ω)
        (fun s ↦ (hW₂.measurable_eval s).stronglyMeasurable) 0)] V₂' :=
    (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  let stepFn : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) :=
    fun p ↦ quicsortNext f γ u h p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
  have hstep_m : Measurable stepFn := by
    have hc : Continuous stepFn :=
      (continuous_quicsortNext ha2 γ u h).comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk
            ((continuous_fst.comp continuous_snd).prodMk
              ((continuous_fst.comp (continuous_snd.comp continuous_snd)).prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd))))))
    exact hc.measurable
  induction n with
  | zero =>
      rw [show quicsortProcess f γ u t W₁ (fun ω ↦ (X₁' ω, V₁' ω)) 0 = fun ω ↦ (X₁' ω, V₁' ω)
          from funext fun ω ↦ quicsortProcess_zero ..,
        show quicsortProcess f γ u t W₂ (fun ω ↦ (X₂' ω, V₂' ω)) 0 = fun ω ↦ (X₂' ω, V₂' ω)
          from funext fun ω ↦ quicsortProcess_zero ..]
      exact hinit'
  | succ k ih =>
      let tₙ : ℝ≥0 := ⟨(k : ℝ) * h, mul_nonneg (Nat.cast_nonneg k) hh0.le⟩
      have htn_coe : (tₙ : ℝ) = t k := rfl
      have hsub_t : t (k + 1) - t k = h := by dsimp only [t]; push_cast; ring
      have hlt : (tₙ : ℝ) < t (k + 1) := by
        change (k : ℝ) * h < ((k + 1 : ℕ) : ℝ) * h; push_cast; linarith
      have hsub_nn : t (k + 1) - (tₙ : ℝ) = h := by rw [htn_coe]; exact hsub_t
      let Q₁ := quicsortProcess f γ u t W₁ (fun ω ↦ (X₁' ω, V₁' ω)) k
      let Q₂ := quicsortProcess f γ u t W₂ (fun ω ↦ (X₂' ω, V₂' ω)) k
      let B₁ : Ω₁ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ (bmW W₁ (t k) (t (k + 1)) ω, bmH W₁ (t k) (t (k + 1)) ω,
          bmK W₁ (t k) (t (k + 1)) ω)
      let B₂ : Ω₂ → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ×
          EuclideanSpace ℝ (Fin d) :=
        fun ω ↦ (bmW W₂ (t k) (t (k + 1)) ω, bmH W₂ (t k) (t (k + 1)) ω,
          bmK W₂ (t k) (t (k + 1)) ω)
      have hQ₁_f :=
        measurable_quicsortProcess_filtration (γ := γ) (u := u) ha2 hh0 hF₁ hX₁_f hV₁_f k
      have hQ₂_f :=
        measurable_quicsortProcess_filtration (γ := γ) (u := u) ha2 hh0 hF₂ hX₂_f hV₂_f k
      have hQ₁_m : Measurable Q₁ := hQ₁_f.mono (Filtration.le _ _) le_rfl
      have hQ₂_m : Measurable Q₂ := hQ₂_f.mono (Filtration.le _ _) le_rfl
      have hB₁_m : Measurable B₁ :=
        (measurable_bmW hW₁ tₙ hlt).prodMk
          ((measurable_bmH hW₁ tₙ hlt).prodMk (measurable_bmK hW₁ tₙ hlt))
      have hB₂_m : Measurable B₂ :=
        (measurable_bmW hW₂ tₙ hlt).prodMk
          ((measurable_bmH hW₂ tₙ hlt).prodMk (measurable_bmK hW₂ tₙ hlt))
      have hB₁_ind : IndepFun Q₁ B₁ P₁ :=
        (IndepFun_iff_Indep _ _ _).mpr
          (indep_of_indep_of_le_right (indep_bmWHK_filtration hF₁ tₙ hlt) hQ₁_f.comap_le).symm
      have hB₂_ind : IndepFun Q₂ B₂ P₂ :=
        (IndepFun_iff_Indep _ _ _).mpr
          (indep_of_indep_of_le_right (indep_bmWHK_filtration hF₂ tₙ hlt) hQ₂_f.comap_le).symm
      have hjoint₁ : P₁.map (fun ω ↦ (Q₁ ω, B₁ ω)) =
          (P₁.map Q₁).prod (bmWHKLaw d h) := by
        have hB₁_law : P₁.map B₁ = bmWHKLaw d (t (k + 1) - (tₙ : ℝ)) :=
          map_bmWHK_eq hW₁ tₙ hlt
        rw [(indepFun_iff_map_prod_eq_prod_map_map hQ₁_m.aemeasurable hB₁_m.aemeasurable).mp
          hB₁_ind, hB₁_law, hsub_nn]
      have hjoint₂ : P₂.map (fun ω ↦ (Q₂ ω, B₂ ω)) =
          (P₂.map Q₂).prod (bmWHKLaw d h) := by
        have hB₂_law : P₂.map B₂ = bmWHKLaw d (t (k + 1) - (tₙ : ℝ)) :=
          map_bmWHK_eq hW₂ tₙ hlt
        rw [(indepFun_iff_map_prod_eq_prod_map_map hQ₂_m.aemeasurable hB₂_m.aemeasurable).mp
          hB₂_ind, hB₂_law, hsub_nn]
      have hsucc₁ : quicsortProcess f γ u t W₁ (fun ω ↦ (X₁' ω, V₁' ω)) (k + 1) =
          stepFn ∘ fun ω ↦ (Q₁ ω, B₁ ω) := funext fun ω ↦ by
        simp only [Function.comp_apply, stepFn, Q₁, B₁, quicsortProcess_succ, hsub_t]
      have hsucc₂ : quicsortProcess f γ u t W₂ (fun ω ↦ (X₂' ω, V₂' ω)) (k + 1) =
          stepFn ∘ fun ω ↦ (Q₂ ω, B₂ ω) := funext fun ω ↦ by
        simp only [Function.comp_apply, stepFn, Q₂, B₂, quicsortProcess_succ, hsub_t]
      rw [hsucc₁, hsucc₂, ← Measure.map_map hstep_m (hQ₁_m.prodMk hB₁_m),
        ← Measure.map_map hstep_m (hQ₂_m.prodMk hB₂_m), hjoint₁, hjoint₂, ih]

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  exact Measure.map_id

private lemma aemeasurable_quicsortProcess {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {M₁ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} (ha2 : HasPotentialA2 M₁ f)
    {γ u h : ℝ} (hh0 : 0 < h)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ V₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : AEMeasurable X₀ P) (hV₀ : AEMeasurable V₀ P)
    (hind : IndepFun (fun ω ↦ (X₀ ω, V₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P)
    (n : ℕ) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    AEMeasurable (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n) P := by
  intro t
  let Xn := hX₀.mk X₀
  let Vn := hV₀.mk V₀
  have hae : (fun ω ↦ (X₀ ω, V₀ ω)) =ᵐ[P] fun ω ↦ (Xn ω, Vn ω) := by
    filter_upwards [hX₀.ae_eq_mk, hV₀.ae_eq_mk] with ω h1 h2; exact Prod.ext h1 h2
  have hFn := isFilteredStandardBrownianVec_sup_comap hW
    (hX₀.measurable_mk.prodMk hV₀.measurable_mk) (hind.congr hae .rfl)
  have hXn_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (Xn ω, Vn ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] Xn :=
    (measurable_fst.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hVn_f : Measurable[(MeasurableSpace.comap (fun ω ↦ (Xn ω, Vn ω)) inferInstance ⊔
      Filtration.natural (u := fun (s : ℝ≥0) ω ↦ W (s : ℝ) ω)
        (fun s ↦ (hW.measurable_eval s).stronglyMeasurable) 0)] Vn :=
    (measurable_snd.comp (measurable_iff_comap_le.mpr le_rfl)).mono le_sup_left le_rfl
  have hm_mk : Measurable (quicsortProcess f γ u t W (fun ω ↦ (Xn ω, Vn ω)) n) :=
    (measurable_quicsortProcess_filtration ha2 hh0 hFn hXn_f hVn_f n).mono (Filtration.le _ _)
      le_rfl
  exact hm_mk.aemeasurable.congr
    (quicsortProcess_ae_congr f γ u t W hX₀.ae_eq_mk hV₀.ae_eq_mk n).symm

private lemma isStandardBrownianVec_comp_snd {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}
    [IsProbabilityMeasure μ₀] {d : ℕ} :
    IsStandardBrownianVec
      (fun t (ω : Ω₀ × canonicalBrownianSpace d) ↦ canonicalBrownianProcess d t ω.2)
      (μ₀.prod (canonicalBrownianMeasure d)) := by
  let W₀ := canonicalBrownianProcess d
  let P₀ := canonicalBrownianMeasure d
  have hW₀ := isStandardBrownianVec_canonical d
  have : IsProbabilityMeasure P₀ := hW₀.isProbabilityMeasure
  have hmp : MeasurePreserving (Prod.snd : Ω₀ × canonicalBrownianSpace d → _)
      (μ₀.prod P₀) P₀ := MeasureTheory.measurePreserving_snd
  refine ⟨fun ω ↦ hW₀.init_zero ω.2, fun ω ↦ hW₀.continuous_path ω.2,
    fun t ↦ (hW₀.measurable_eval t).comp measurable_snd,
    fun i ↦ ⟨fun I ↦ ((hW₀.coord_preBrownian i).hasLaw I).comp hmp.hasLaw⟩, ?_⟩
  have hmeas : ∀ i : Fin d, Measurable (fun (η : canonicalBrownianSpace d) (t : ℝ≥0) ↦ W₀ t η i) :=
    fun i ↦ .of_eval fun t ↦
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp (hW₀.measurable_eval t)
  change iIndepFun (fun i ↦ (fun η (t : ℝ≥0) ↦ W₀ t η i) ∘ Prod.snd) (μ₀.prod P₀)
  rw [iIndepFun_iff_map_fun_eq_pi_map fun i ↦ ((hmeas i).comp measurable_snd).aemeasurable]
  have hlhs : (μ₀.prod P₀).map (fun ω (i : Fin d) (t : ℝ≥0) ↦ W₀ t ω.2 i) =
      P₀.map (fun η (i : Fin d) (t : ℝ≥0) ↦ W₀ t η i) := by
    change (μ₀.prod P₀).map ((fun η (i : Fin d) (t : ℝ≥0) ↦ W₀ t η i) ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_pi_iff.mpr hmeas) measurable_snd, hmp.map_eq]
  change (μ₀.prod P₀).map (fun ω (i : Fin d) (t : ℝ≥0) ↦ W₀ t ω.2 i) = _
  rw [hlhs, hW₀.coord_indep.map_fun_eq_pi_map fun i ↦ (hmeas i).aemeasurable]
  congr 1; funext i
  rw [← Measure.map_map (hmeas i) measurable_snd, hmp.map_eq]

end DistributionalInvariance

/-! ### `W_2` Convergence Theorem for QUICSORT (`thm:W2_convergence`) -/

section WassersteinConvergenceTheorem

/-- Third-order `2`-Wasserstein convergence of constant-stepsize QUICSORT (`thm:W2_convergence`,
lines 140–146): if `(X₀, V₀)` is independent of `W` with `X₀ ~ μ₀` (`MemLp id 2 μ₀`) and
`V₀ ~ gaussianVec u`, and `0 < h <= quicsortMaxStep γ u m M₁` with `2 √(u M₁) <= γ`, then there
exist `d`- and `h`-independent constants `β, c, C > 0` such that at every step `n`:
`W_2(Law(X_n), π) <= c * exp(-n * β * h) * W_2(μ₀, π) + C * d^(3/2) * h^3`. -/
theorem quicsort_W2_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 2 μ₀)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ V₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : HasLaw X₀ μ₀ P) (hV₀ : HasLaw V₀ (gaussianVec u) P)
    (hind_XV : IndepFun X₀ V₀ P)
    (hind_W : IndepFun (fun ω ↦ (X₀ ω, V₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    let t : ℕ → ℝ := fun k ↦ (k : ℝ) * h
    let β := (1 / 2 : ℝ) * globalErrBeta γ u m M₁
    let c := coordCondNum 0 γ
    let C := globalErrC3 γ u m M₁ M₂ M₃
    0 < β ∧ 0 < c ∧ 0 < C ∧
    ∀ n : ℕ,
      let μₙ := P.map (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).1)
      wassersteinEDist 2 μₙ (targetGibbsMeasure f) ≤
        ENNReal.ofReal (c * Real.exp (-((n : ℝ) * β * h)) *
            (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal +
          C * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
  intro t β c C
  have : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have : IsProbabilityMeasure (targetGibbsMeasure f) := ha1.isProbabilityMeasure_targetGibbsMeasure
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  have hgam_sq := gamma_sq_gt_quadrature_of_ge_two_sqrt hγ hu ha2.nonneg hgam
  have hβ_pos : 0 < β := mul_pos (by norm_num) (globalErrBeta_pos hγ hu ha1.pos ha2.nonneg hgam)
  have hc_pos : 0 < c := coordCondNum_pos hγ.ne
  have hC_pos : 0 < C := globalErrC3_pos hγ hu ha1.pos ha2.nonneg ha3.nonneg ha4.nonneg hgam
  refine ⟨hβ_pos, hc_pos, hC_pos, fun n ↦ ?_⟩
  obtain ⟨π₀, hπ₀_coup, hπ₀_opt⟩ := exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := (2 : ℝ≥0∞)) two_ne_zero ENNReal.ofNat_ne_top μ₀ (targetGibbsMeasure f)
    ⟨μ₀.prod (targetGibbsMeasure f), TauCeti.isCoupling_prod _ _⟩
  have : IsProbabilityMeasure π₀ := hπ₀_coup.isProbabilityMeasure
  have hmem_gibbs : MemLp id 2 (targetGibbsMeasure f) :=
    ha1.memLp_id_targetGibbsMeasure (p := 2) ENNReal.ofNat_ne_top
  have hw2_lt_top : wassersteinEDist 2 μ₀ (targetGibbsMeasure f) < ∞ := by
    have hsub_mem : MemLp (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        z.1 - z.2) 2 (μ₀.prod (targetGibbsMeasure f)) :=
      (hμ₀.comp_measurePreserving MeasureTheory.measurePreserving_fst).sub
        (hmem_gibbs.comp_measurePreserving MeasureTheory.measurePreserving_snd)
    have hle := wassersteinEDist_le (TauCeti.isCoupling_prod μ₀ (targetGibbsMeasure f)) 2
    have hcongr : eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        edist z.1 z.2) 2 (μ₀.prod (targetGibbsMeasure f)) =
        eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          z.1 - z.2) 2 (μ₀.prod (targetGibbsMeasure f)) :=
      eLpNorm_congr_eNorm_ae measurable_edist.aestronglyMeasurable hsub_mem.aestronglyMeasurable
        (.of_forall fun z ↦ by simp [eDist_eq_eNorm_sub])
    rw [hcongr] at hle
    exact lt_of_le_of_lt hle hsub_mem.eLpNorm_lt_top
  let Ω' := ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin d)) × canonicalBrownianSpace d
  let P' : Measure Ω' := (π₀.prod (gaussianVec u)).prod (canonicalBrownianMeasure d)
  let X₀' : Ω' → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.1.1
  let x₀' : Ω' → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.1.2
  let v₀' : Ω' → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.2
  let W' : ℝ → Ω' → EuclideanSpace ℝ (Fin d) := fun s ω ↦ canonicalBrownianProcess d s ω.2
  have hW' : IsStandardBrownianVec W' P' := isStandardBrownianVec_comp_snd
  have hm_X₀' : Measurable X₀' := measurable_fst.comp (measurable_fst.comp measurable_fst)
  have hm_x₀' : Measurable x₀' := measurable_snd.comp (measurable_fst.comp measurable_fst)
  have hm_v₀' : Measurable v₀' := measurable_snd.comp measurable_fst
  have hX₀'_law : HasLaw X₀' μ₀ P' := by
    refine ⟨hm_X₀'.aemeasurable, ?_⟩
    have hcomp : X₀' = Prod.fst ∘ (Prod.fst ∘ Prod.fst) := rfl
    rw [hcomp, ← Measure.map_map measurable_fst (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    exact hπ₀_coup.fst_eq
  have hx₀'_law : HasLaw x₀' (targetGibbsMeasure f) P' := by
    refine ⟨hm_x₀'.aemeasurable, ?_⟩
    have hcomp : x₀' = Prod.snd ∘ (Prod.fst ∘ Prod.fst) := rfl
    rw [hcomp, ← Measure.map_map measurable_snd (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    exact hπ₀_coup.snd_eq
  have hz₀' : HasLaw (fun ω ↦ phasePack d (x₀' ω, v₀' ω)) (gibbsMeasure f u) P' := by
    refine ⟨((phasePack d).continuous.measurable.comp (hm_x₀'.prodMk hm_v₀')).aemeasurable, ?_⟩
    have hcomp : (fun ω : Ω' ↦ phasePack d (x₀' ω, v₀' ω)) =
        phasePack d ∘ (Prod.map Prod.snd id ∘ Prod.fst) := rfl
    have hproj_law : (π₀.prod (gaussianVec (d := d) u)).map (Prod.map Prod.snd id) =
        (targetGibbsMeasure f).prod (gaussianVec (d := d) u) :=
      ((hπ₀_coup.measurePreserving_snd).prod
        (MeasurePreserving.id (gaussianVec (d := d) u))).map_eq
    rw [hcomp, ← Measure.map_map (phasePack d).continuous.measurable
      ((measurable_snd.prodMap measurable_id).comp measurable_fst),
      ← Measure.map_map (measurable_snd.prodMap measurable_id) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, hproj_law, gibbsMeasure_def]
  have hX₀'_mem : MemLp X₀' 2 P' := by
    have h := hμ₀
    rw [← hX₀'_law.map_eq, memLp_map_measure_iff measurable_id.aestronglyMeasurable
      hm_X₀'.aemeasurable] at h
    exact h
  have hind'_W : IndepFun (fun ω ↦ (X₀' ω, x₀' ω, v₀' ω))
      (fun ω (s : ℝ≥0) ↦ W' (s : ℝ) ω) P' := by
    have hfst_snd := indepFun_fst_snd_prod (π₀.prod (gaussianVec (d := d) u))
      (canonicalBrownianMeasure d)
    have hL : (fun ω : Ω' ↦ (X₀' ω, x₀' ω, v₀' ω)) =
        (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦ (q.1.1, q.1.2, q.2)) ∘ Prod.fst := rfl
    have hR : (fun ω : Ω' ↦ fun (s : ℝ≥0) ↦ W' (s : ℝ) ω) =
        (fun η (s : ℝ≥0) ↦ canonicalBrownianProcess d s η) ∘ Prod.snd := rfl
    rw [hL, hR]
    exact hfst_snd.comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      (measurable_pi_iff.mpr fun s ↦ (isStandardBrownianVec_canonical d).measurable_eval s)
  have hxv_indep_W' : IndepFun (fun ω ↦ (X₀' ω, v₀' ω))
      (fun ω (s : ℝ≥0) ↦ W' (s : ℝ) ω) P' :=
    hind'_W.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) measurable_id
  have hXV'_law : P'.map (fun ω ↦ (X₀' ω, v₀' ω)) = μ₀.prod (gaussianVec u) := by
    have hcomp : (fun ω : Ω' ↦ (X₀' ω, v₀' ω)) = Prod.map Prod.fst id ∘ Prod.fst := rfl
    have hproj_law : (π₀.prod (gaussianVec (d := d) u)).map (Prod.map Prod.fst id) =
        μ₀.prod (gaussianVec (d := d) u) :=
      ((hπ₀_coup.measurePreserving_fst).prod
        (MeasurePreserving.id (gaussianVec (d := d) u))).map_eq
    rw [hcomp, ← Measure.map_map (measurable_fst.prodMap measurable_id) measurable_fst,
      Measure.map_fst_prod, measure_univ, one_smul, hproj_law]
  have hXV_law : P.map (fun ω ↦ (X₀ ω, V₀ ω)) = μ₀.prod (gaussianVec u) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX₀.aemeasurable hV₀.aemeasurable).mp hind_XV,
      hX₀.map_eq, hV₀.map_eq]
  have hproc_eq :
      P.map (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n) =
        P'.map (quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n) :=
    quicsortProcess_map_eq ha2 hh0 hW hW' hX₀.aemeasurable hV₀.aemeasurable
      hm_X₀'.aemeasurable hm_v₀'.aemeasurable (hXV_law.trans hXV'_law.symm) hind_W hxv_indep_W' n
  have hQ'_m : AEMeasurable (quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n) P' :=
    aemeasurable_quicsortProcess ha2 hh0 hW' hm_X₀'.aemeasurable hm_v₀'.aemeasurable
      hxv_indep_W' n
  have hμₙ_eq :
      P.map (fun ω ↦ (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).1) =
        P'.map (fun ω ↦ (quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1) := by
    have hQ_m : AEMeasurable (quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n) P :=
      aemeasurable_quicsortProcess ha2 hh0 hW hX₀.aemeasurable hV₀.aemeasurable hind_W n
    change P.map (Prod.fst ∘ quicsortProcess f γ u t W (fun ω ↦ (X₀ ω, V₀ ω)) n) =
      P'.map (Prod.fst ∘ quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n)
    rw [← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hQ_m,
      ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hQ'_m, hproc_eq]
  rw [hμₙ_eq]
  have hQ'_fst_aem : AEMeasurable
      (fun ω ↦ (quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1) P' :=
    measurable_fst.comp_aemeasurable hQ'_m
  have hind'_uld : IndepFun (fun ω ↦ (x₀' ω, v₀' ω))
      (fun ω (s : ℝ≥0) ↦ W' (s : ℝ) ω) P' :=
    hind'_W.comp ((measurable_fst.comp measurable_snd).prodMk
      (measurable_snd.comp measurable_snd)) measurable_id
  have htn_nn : 0 ≤ t n := mul_nonneg (Nat.cast_nonneg n) hh0.le
  have huld_law : HasLaw (uldPos f γ u W' x₀' v₀' (t n)) (targetGibbsMeasure f) P' :=
    hasLaw_uldPos_targetGibbsMeasure ha1 ha2 hγ.le hu hW' hz₀' hind'_uld htn_nn
  obtain ⟨⟨hm_pos, _⟩, hL2⟩ := global_error_bound_three ha1 ha2 ha3 ha4 hγ hu hgam_sq hh0 hh_le
    hW' hz₀' hX₀'_mem hind'_W n
  have hsub_mem : MemLp (fun ω ↦
      (quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1 -
        uldPos f γ u W' x₀' v₀' (t n) ω) 2 P' := hm_pos
  have hW2_le := wassersteinEDist_le_lpNorm_two ⟨hQ'_fst_aem, rfl⟩ huld_law hsub_mem
  have hinit_lp : lpNorm (fun ω ↦ X₀' ω - x₀' ω) 2 P' =
      (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal := by
    have hmap_pair : P'.map (fun ω ↦ (X₀' ω, x₀' ω)) = π₀ := by
      have hcomp : (fun ω : Ω' ↦ (X₀' ω, x₀' ω)) = Prod.fst ∘ Prod.fst := rfl
      rw [hcomp, ← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul, Measure.map_fst_prod, measure_univ, one_smul]
    have hdiff_aem : AEStronglyMeasurable (fun ω ↦ X₀' ω - x₀' ω) P' :=
      (hm_X₀'.sub hm_x₀').aestronglyMeasurable
    have hed_eq : eLpNorm (fun ω ↦ X₀' ω - x₀' ω) 2 P' =
        eLpNorm (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ edist z.1 z.2)
          2 π₀ := by
      rw [← hmap_pair, eLpNorm_map_measure measurable_edist.aestronglyMeasurable
        (hm_X₀'.prodMk hm_x₀').aemeasurable]
      exact eLpNorm_congr_eNorm_ae hdiff_aem
        (measurable_edist.comp (hm_X₀'.prodMk hm_x₀')).aestronglyMeasurable
        (.of_forall fun ω ↦ by simp [eDist_eq_eNorm_sub])
    rw [lpNorm, hed_eq, hπ₀_opt]
  have hrate_ge : β ≤ quicsortContractRate γ u m M₁ 0 h / 2 := by
    have hge := quicsortContractRate_ge_half_of_le hγ hu ha1.pos ha2.nonneg hgam hh_le
    have hrate0_pos : 0 < quicsortContractRate0 γ u m M₁ 0 :=
      (quicsortContractRate_pos_of_gamma_sq hγ hu ha1.pos ha2.nonneg hgam_sq).1
    dsimp only [β]
    rw [globalErrBeta_def]
    linarith [hge, hrate0_pos]
  have hexp_le :
      Real.exp (-((n : ℝ) * (quicsortContractRate γ u m M₁ 0 h / 2) * h)) ≤
        Real.exp (-((n : ℝ) * β * h)) := by
    refine Real.exp_le_exp.mpr ?_
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith [mul_nonneg hn0 hh0.le]
  have hbound_le :
      lpNorm (fun ω ↦ (quicsortProcess f γ u t W' (fun ω ↦ (X₀' ω, v₀' ω)) n ω).1 -
          uldPos f γ u W' x₀' v₀' (t n) ω) 2 P' ≤
        c * Real.exp (-((n : ℝ) * β * h)) *
            (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal +
          C * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
    rw [hinit_lp] at hL2
    have hm1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp_le hc_pos.le)
      (ENNReal.toReal_nonneg (a := wassersteinEDist 2 μ₀ (targetGibbsMeasure f)))
    linarith [hL2, hm1]
  exact hW2_le.trans (ENNReal.ofReal_le_ofReal hbound_le)

/-- Real-valued version of `quicsort_W2_convergence` (`thm:W2_convergence`). -/
theorem quicsort_W2_convergence_toReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 2 μ₀)
    {W : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hW : IsStandardBrownianVec W P)
    {X₀ V₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hX₀ : HasLaw X₀ μ₀ P) (hV₀ : HasLaw V₀ (gaussianVec u) P)
    (hind_XV : IndepFun X₀ V₀ P)
    (hind_W : IndepFun (fun ω ↦ (X₀ ω, V₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P) :
    let β := (1 / 2 : ℝ) * globalErrBeta γ u m M₁
    let c := coordCondNum 0 γ
    let C := globalErrC3 γ u m M₁ M₂ M₃
    0 < β ∧ 0 < c ∧ 0 < C ∧
    ∀ n : ℕ,
      let μₙ := P.map (fun ω ↦
        (quicsortProcess f γ u (fun k ↦ (k : ℝ) * h) W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).1)
      (wassersteinEDist 2 μₙ (targetGibbsMeasure f)).toReal ≤
        c * Real.exp (-((n : ℝ) * β * h)) *
            (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal +
          C * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
  intro β c C
  obtain ⟨hβ, hc, hC, hbd⟩ := quicsort_W2_convergence ha1 ha2 ha3 ha4 hγ hu hgam hh0 hh_le hμ₀
    hW hX₀ hV₀ hind_XV hind_W
  refine ⟨hβ, hc, hC, fun n ↦ ?_⟩
  have hnonneg : 0 ≤ c * Real.exp (-((n : ℝ) * β * h)) *
      (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal +
      C * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3 := by
    exact add_nonneg
      (mul_nonneg (mul_nonneg hc.le (Real.exp_pos _).le) ENNReal.toReal_nonneg)
      (mul_nonneg (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (pow_nonneg hh0.le 3))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbd n)).trans_eq
    (ENNReal.toReal_ofReal hnonneg)

/-- Canonical probability space existence form of `quicsort_W2_convergence` (`thm:W2_convergence`):
for every `μ₀` with finite second moment there exist `(Ω, P, W, X₀, V₀)` supporting QUICSORT and
satisfying the `O(h^3)` `W_2` convergence bound. -/
theorem exists_quicsort_W2_convergence_space {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m M₁ M₂ M₃ : ℝ}
    (ha1 : HasPotentialA1 m f) (ha2 : HasPotentialA2 M₁ f)
    (ha3 : HasPotentialA3 M₂ f) (ha4 : HasPotentialA4 M₃ f)
    {γ u h : ℝ} (hγ : 0 < γ) (hu : 0 < u) (hgam : 2 * Real.sqrt (u * M₁) ≤ γ)
    (hh0 : 0 < h) (hh_le : h ≤ quicsortMaxStep γ u m M₁)
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 2 μ₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin d)) (X₀ V₀ : Ω → EuclideanSpace ℝ (Fin d)),
      IsStandardBrownianVec W P ∧ HasLaw X₀ μ₀ P ∧ HasLaw V₀ (gaussianVec u) P ∧
      IndepFun X₀ V₀ P ∧
      IndepFun (fun ω ↦ (X₀ ω, V₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      0 < (1 / 2 : ℝ) * globalErrBeta γ u m M₁ ∧
      0 < coordCondNum 0 γ ∧
      0 < globalErrC3 γ u m M₁ M₂ M₃ ∧
      ∀ n : ℕ,
        let μₙ := P.map (fun ω ↦
          (quicsortProcess f γ u (fun k ↦ (k : ℝ) * h) W (fun ω ↦ (X₀ ω, V₀ ω)) n ω).1)
        wassersteinEDist 2 μₙ (targetGibbsMeasure f) ≤
          ENNReal.ofReal (coordCondNum 0 γ *
              Real.exp (-((n : ℝ) * ((1 / 2 : ℝ) * globalErrBeta γ u m M₁) * h)) *
              (wassersteinEDist 2 μ₀ (targetGibbsMeasure f)).toReal +
            globalErrC3 γ u m M₁ M₂ M₃ * (d : ℝ) ^ (1.5 : ℝ) * h ^ 3) := by
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  let Ω := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × canonicalBrownianSpace d
  let P : Measure Ω := (μ₀.prod (gaussianVec u)).prod (canonicalBrownianMeasure d)
  let X₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.1
  let V₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.2
  let W : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ canonicalBrownianProcess d s ω.2
  have hW : IsStandardBrownianVec W P := isStandardBrownianVec_comp_snd
  have hm_X₀ : Measurable X₀ := measurable_fst.comp measurable_fst
  have hm_V₀ : Measurable V₀ := measurable_snd.comp measurable_fst
  have hX₀ : HasLaw X₀ μ₀ P := ⟨hm_X₀.aemeasurable, by
    change P.map (Prod.fst ∘ Prod.fst) = μ₀
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hV₀ : HasLaw V₀ (gaussianVec u) P := ⟨hm_V₀.aemeasurable, by
    change P.map (Prod.snd ∘ Prod.fst) = gaussianVec u
    rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hind_XV : IndepFun X₀ V₀ P := by
    have hcomp : P.map (fun ω : Ω ↦ (X₀ ω, V₀ ω)) = μ₀.prod (gaussianVec u) := by
      change P.map Prod.fst = _
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    exact (indepFun_iff_map_prod_eq_prod_map_map hm_X₀.aemeasurable hm_V₀.aemeasurable).mpr
      (by rw [hcomp, hX₀.map_eq, hV₀.map_eq])
  have hind_W : IndepFun (fun ω ↦ (X₀ ω, V₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
    have hfst : (fun ω : Ω ↦ (X₀ ω, V₀ ω)) = Prod.fst := by ext ω <;> rfl
    have hR : (fun ω : Ω ↦ fun (s : ℝ≥0) ↦ W (s : ℝ) ω) =
        (fun η (s : ℝ≥0) ↦ canonicalBrownianProcess d s η) ∘ Prod.snd := rfl
    rw [hfst, hR]
    exact (indepFun_fst_snd_prod (μ₀.prod (gaussianVec (d := d) u))
      (canonicalBrownianMeasure d)).comp measurable_id
      (measurable_pi_iff.mpr fun s ↦ (isStandardBrownianVec_canonical d).measurable_eval s)
  exact ⟨Ω, inferInstance, P, W, X₀, V₀, hW, hX₀, hV₀, hind_XV, hind_W,
    quicsort_W2_convergence ha1 ha2 ha3 ha4 hγ hu hgam hh0 hh_le hμ₀ hW hX₀ hV₀ hind_XV hind_W⟩

end WassersteinConvergenceTheorem

/-! ### Multi-Dimensional Non-Vacuity Witnesses (`quadraticPotential` & `logisticPotential`) -/

section NonVacuityWitnesses

private lemma build_product_witness_space {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m : ℝ} (ha1 : HasPotentialA1 m f) (u : ℝ)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀] (hμ₀ : MemLp id 2 μ₀) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin d))
      (X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin d)),
      IsStandardBrownianVec W P ∧
      HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P ∧
      MemLp X₀ 2 P ∧ HasLaw X₀ μ₀ P ∧ HasLaw v₀ (gaussianVec u) P ∧
      IndepFun X₀ v₀ P ∧
      IndepFun (fun ω ↦ (X₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
  have : IsProbabilityMeasure (gibbsMeasure f u) := ha1.isProbabilityMeasure_gibbsMeasure u
  have : IsProbabilityMeasure (gaussianVec (d := d) u) := isProbabilityMeasure_gaussianVec u
  have : IsProbabilityMeasure (canonicalBrownianMeasure d) :=
    (isStandardBrownianVec_canonical d).isProbabilityMeasure
  let Ω := (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin (d + d))) ×
    canonicalBrownianSpace d
  let P : Measure Ω := (μ₀.prod (gibbsMeasure f u)).prod (canonicalBrownianMeasure d)
  let X₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ ω.1.1
  let x₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ phaseFst d ω.1.2
  let v₀ : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦ phaseSnd d ω.1.2
  let W : ℝ → Ω → EuclideanSpace ℝ (Fin d) := fun s ω ↦ canonicalBrownianProcess d s ω.2
  have hm_X₀ : Measurable X₀ := measurable_fst.comp measurable_fst
  have hm_Z₀ : Measurable (fun ω : Ω ↦ ω.1.2) := measurable_snd.comp measurable_fst
  have hX₀ : HasLaw X₀ μ₀ P := ⟨hm_X₀.aemeasurable, by
    change P.map (Prod.fst ∘ Prod.fst) = μ₀
    rw [← Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]⟩
  have hZ₀ : HasLaw (fun ω : Ω ↦ ω.1.2) (gibbsMeasure f u) P :=
    ⟨hm_Z₀.aemeasurable, by
      change P.map (Prod.snd ∘ Prod.fst) = gibbsMeasure f u
      rw [← Measure.map_map measurable_snd measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hz₀ : HasLaw (fun ω ↦ phasePack d (x₀ ω, v₀ ω)) (gibbsMeasure f u) P :=
    hZ₀.congr (.of_forall fun ω ↦ by
      dsimp only [x₀, v₀]; exact phasePack_phaseFst_phaseSnd ω.1.2)
  have hv₀_law : HasLaw (phaseSnd d) (gaussianVec u) (gibbsMeasure f u) :=
    ⟨(phaseSnd d).continuous.measurable.aemeasurable, ha1.map_phaseSnd_gibbsMeasure u⟩
  have hv₀ : HasLaw v₀ (gaussianVec u) P := hv₀_law.comp hZ₀
  have hX₀_mem : MemLp X₀ 2 P := by
    have h := hμ₀
    rw [← hX₀.map_eq, memLp_map_measure_iff measurable_id.aestronglyMeasurable
      hm_X₀.aemeasurable] at h
    exact h
  have hind_XZ : IndepFun X₀ (fun ω : Ω ↦ ω.1.2) P := by
    have hcomp : (fun ω : Ω ↦ (X₀ ω, ω.1.2)) = Prod.fst := by ext ω <;> rfl
    rw [indepFun_iff_map_prod_eq_prod_map_map hm_X₀.aemeasurable hm_Z₀.aemeasurable, hcomp,
      Measure.map_fst_prod, measure_univ, one_smul, hX₀.map_eq, hZ₀.map_eq]
  have hind_XV : IndepFun X₀ v₀ P :=
    hind_XZ.comp measurable_id (phaseSnd d).continuous.measurable
  have hind_W_base : IndepFun (Prod.fst : Ω → _) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P := by
    have hR : (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) =
        (fun η (s : ℝ≥0) ↦ canonicalBrownianProcess d s η) ∘ Prod.snd := rfl
    rw [hR]
    exact (indepFun_fst_snd_prod (μ₀.prod (gibbsMeasure f u))
      (canonicalBrownianMeasure d)).comp measurable_id
      (measurable_pi_iff.mpr fun s ↦ (isStandardBrownianVec_canonical d).measurable_eval s)
  have hind_W2 : IndepFun (fun ω ↦ (X₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
    hind_W_base.comp
      (measurable_fst.prodMk ((phaseSnd d).continuous.measurable.comp measurable_snd))
      measurable_id
  have hind_W3 : IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P :=
    hind_W_base.comp (measurable_fst.prodMk
      (((phaseFst d).continuous.measurable.comp measurable_snd).prodMk
        ((phaseSnd d).continuous.measurable.comp measurable_snd))) measurable_id
  exact ⟨Ω, inferInstance, P, W, X₀, x₀, v₀, isStandardBrownianVec_comp_snd,
    hz₀, hX₀_mem, hX₀, hv₀, hind_XV, hind_W2, hind_W3⟩

/-- Concrete `d = 2` non-vacuity witness for `quadraticPotential (d := 2) 1` demonstrating that all
hypotheses of both `global_error_bound` and `quicsort_W2_convergence` hold jointly on a genuine
multi-dimensional space with `α, β, c, C₁, C₂, C₃, K > 0` and nonzero `W_2`/`L_2` initial error.
-/
theorem quadraticPotential_global_and_W2_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadraticPotential 1
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (EuclideanSpace.single 0 1)
    let γ : ℝ := 2
    let u : ℝ := 1
    let h : ℝ := quicsortMaxStep γ u 1 1
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin 2)),
      HasPotentialA1 1 f ∧ HasPotentialA2 1 f ∧ HasPotentialA3 0 f ∧ HasPotentialA4 0 f ∧
      0 < γ ∧ 0 < u ∧ 2 * Real.sqrt (u * 1) ≤ γ ∧ 0 < h ∧ h ≤ quicsortMaxStep γ u 1 1 ∧
      IsProbabilityMeasure μ₀ ∧ MemLp id 2 μ₀ ∧
      IsStandardBrownianVec W P ∧
      HasLaw (fun ω ↦ phasePack 2 (x₀ ω, v₀ ω)) (gibbsMeasure f u) P ∧
      MemLp X₀ 2 P ∧ HasLaw X₀ μ₀ P ∧ HasLaw v₀ (gaussianVec u) P ∧
      IndepFun X₀ v₀ P ∧
      IndepFun (fun ω ↦ (X₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      0 < quicsortContractRate γ u 1 1 0 h ∧
      0 < (1 / 2 : ℝ) * globalErrBeta γ u 1 1 ∧
      0 < coordCondNum 0 γ ∧
      0 < globalErrC3 γ u 1 1 0 0 := by
  intro f μ₀ γ u h
  have ha1 : HasPotentialA1 1 f := hasPotentialA1_quadraticPotential zero_lt_one
  have ha2 : HasPotentialA2 1 f := hasPotentialA2_quadraticPotential zero_le_one
  have ha3 : HasPotentialA3 0 f := hasPotentialA3_quadraticPotential 1
  have ha4 : HasPotentialA4 0 f := hasPotentialA4_quadraticPotential 1
  have hγ : 0 < γ := by norm_num [γ]
  have hu : 0 < u := by norm_num [u]
  have hgam : 2 * Real.sqrt (u * 1) ≤ γ := by norm_num [u, γ]
  have hh0 : 0 < h := quicsortMaxStep_pos hγ hu ha1.pos ha2.nonneg hgam
  have hμ₀_prob : IsProbabilityMeasure μ₀ := Measure.dirac.isProbabilityMeasure
  have hμ₀_mem : MemLp id 2 μ₀ :=
    memLp_dirac (by simp : ‖id (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ₑ < ∞)
  obtain ⟨Ω, mΩ, P, W, X₀, x₀, v₀, hW, hz₀, hX₀_mem, hX₀, hv₀, hind_XV, hind_W2, hind_W3⟩ :=
    build_product_witness_space ha1 u hμ₀_mem
  have hβ : 0 < (1 / 2 : ℝ) * globalErrBeta γ u 1 1 :=
    mul_pos (by norm_num) (globalErrBeta_pos hγ hu ha1.pos ha2.nonneg hgam)
  have hC3 : 0 < globalErrC3 γ u 1 1 0 0 :=
    globalErrC3_pos hγ hu ha1.pos ha2.nonneg le_rfl le_rfl hgam
  have hα : 0 < quicsortContractRate γ u 1 1 0 h := by
    have hge := quicsortContractRate_ge_half_of_le hγ hu ha1.pos ha2.nonneg hgam le_rfl
    rw [← globalErrBeta_def] at hge
    exact lt_of_lt_of_le (globalErrBeta_pos hγ hu ha1.pos ha2.nonneg hgam) hge
  exact ⟨Ω, mΩ, P, W, X₀, x₀, v₀, ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, le_rfl,
    hμ₀_prob, hμ₀_mem, hW, hz₀, hX₀_mem, hX₀, hv₀, hind_XV, hind_W2, hind_W3,
    hα, hβ, coordCondNum_pos hγ.ne, hC3⟩

/-- Concrete `d + 1 = 3` non-vacuity witness for the Bayesian logistic regression potential
`logisticPotential` demonstrating that all hypotheses of both `global_error_bound` and
`quicsort_W2_convergence` hold jointly with strictly positive constants `m, M₁, M₂, M₃, β, c, C₃`.
-/
theorem logisticPotential_global_and_W2_witness :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (y : Fin 2 → ℝ)
      (m₀ M₁ M₂ M₃ γ u h : ℝ)
      (μ₀ : Measure (EuclideanSpace ℝ (Fin (2 + 1))))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (W : ℝ → Ω → EuclideanSpace ℝ (Fin (2 + 1)))
      (X₀ x₀ v₀ : Ω → EuclideanSpace ℝ (Fin (2 + 1))),
      let f := logisticPotential x y (datasetVar x)
      0 < datasetVar x ∧ 0 < m₀ ∧ 0 < M₁ ∧ 0 < M₂ ∧ 0 < M₃ ∧
      HasPotentialA1 m₀ f ∧ HasPotentialA2 M₁ f ∧
      HasPotentialA3 M₂ f ∧ HasPotentialA4 M₃ f ∧
      0 < γ ∧ 0 < u ∧ 2 * Real.sqrt (u * M₁) ≤ γ ∧ 0 < h ∧ h ≤ quicsortMaxStep γ u m₀ M₁ ∧
      IsProbabilityMeasure μ₀ ∧ MemLp id 2 μ₀ ∧
      IsStandardBrownianVec W P ∧
      HasLaw (fun ω ↦ phasePack (2 + 1) (x₀ ω, v₀ ω)) (gibbsMeasure f u) P ∧
      MemLp X₀ 2 P ∧ HasLaw X₀ μ₀ P ∧ HasLaw v₀ (gaussianVec u) P ∧
      IndepFun X₀ v₀ P ∧
      IndepFun (fun ω ↦ (X₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      IndepFun (fun ω ↦ (X₀ ω, x₀ ω, v₀ ω)) (fun ω (s : ℝ≥0) ↦ W (s : ℝ) ω) P ∧
      0 < (1 / 2 : ℝ) * globalErrBeta γ u m₀ M₁ ∧
      0 < coordCondNum 0 γ ∧
      0 < globalErrC3 γ u m₀ M₁ M₂ M₃ := by
  obtain ⟨x, y, m₀, M₁, M₂, M₃, hv, hm₀, hM₁, hM₂, hM₃, ha1, ha2, ha3, ha4⟩ :=
    logisticPotential_witness_nonvacuous
  let u : ℝ := 1
  let γ : ℝ := 2 * Real.sqrt (u * M₁)
  let h : ℝ := quicsortMaxStep γ u m₀ M₁
  have hu : 0 < u := one_pos
  have hγ : 0 < γ := mul_pos two_pos (Real.sqrt_pos.mpr (mul_pos hu hM₁))
  have hgam : 2 * Real.sqrt (u * M₁) ≤ γ := le_rfl
  have hh0 : 0 < h := quicsortMaxStep_pos hγ hu ha1.pos ha2.nonneg hgam
  let μ₀ : Measure (EuclideanSpace ℝ (Fin (2 + 1))) := gaussianVec 1
  have hμ₀_prob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_gaussianVec 1
  have hμ₀_mem : MemLp id 2 μ₀ := memLp_id_gaussianVec zero_le_one ENNReal.ofNat_ne_top
  obtain ⟨Ω, mΩ, P, W, X₀, x₀, v₀, hW, hz₀, hX₀_mem, hX₀, hv₀, hind_XV, hind_W2, hind_W3⟩ :=
    build_product_witness_space ha1 u hμ₀_mem
  have hβ : 0 < (1 / 2 : ℝ) * globalErrBeta γ u m₀ M₁ :=
    mul_pos (by norm_num) (globalErrBeta_pos hγ hu ha1.pos ha2.nonneg hgam)
  have hC3 : 0 < globalErrC3 γ u m₀ M₁ M₂ M₃ :=
    globalErrC3_pos hγ hu ha1.pos ha2.nonneg ha3.nonneg ha4.nonneg hgam
  exact ⟨x, y, m₀, M₁, M₂, M₃, γ, u, h, μ₀, Ω, mΩ, P, W, X₀, x₀, v₀,
    hv, hm₀, hM₁, hM₂, hM₃, ha1, ha2, ha3, ha4, hγ, hu, hgam, hh0, le_rfl,
    hμ₀_prob, hμ₀_mem, hW, hz₀, hX₀_mem, hX₀, hv₀, hind_XV, hind_W2, hind_W3,
    hβ, coordCondNum_pos hγ.ne, hC3⟩

end NonVacuityWitnesses

end Papers.arxiv_2508_16485

end
