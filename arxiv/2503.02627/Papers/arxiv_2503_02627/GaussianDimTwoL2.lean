module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.GaussianDimTwoL2Cumulants

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Order.Filter.ENNReal
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Dimension-2 Bounded-Variance Central Limit Theorem (Section 3.2.1)

Formalizes Section 3.2.1 of Gabriel Mastrilli, *Asymptotic fluctuations
of smooth linear statistics of independently perturbed lattices*, `arXiv:2503.02627v1`, using
standard Lean axioms: the $L^2$ dimension-$2$ CLT (Theorem 3.2,
`thm_tcl_var_bouded`, with verified $2\pi^2$ variance factor), the counterexample to the paper's
`1/2` factor (`not_thm_tcl_var_bouded_half_coeff`), and the bounded-variance converse
(Proposition 3.1, `prop_var_bounded`).
-/

public section

namespace Papers.arxiv_2503_02627

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev UnivPart (m : ℕ) := Finpartition (Finset.univ : Finset (Fin m))
private lemma cont_coord (a : Fin 2) : Continuous fun x : E2 ↦ x a := PiLp.continuous_apply 2 _ a

/-! ### 1. Cumulant Shift Invariance -/

private noncomputable def finpartEquiv {m : ℕ} (Q : UnivPart m) :
    Finset (Fin m) ≃ ((I : Q.parts) → I.1.powerset) where
  toFun T I := ⟨I.1 ∩ T, Finset.mem_powerset.mpr Finset.inter_subset_left⟩
  invFun A := Finset.univ.biUnion fun I : Q.parts ↦ (A I).1
  left_inv T := Finset.ext fun x ↦ by
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_inter, true_and, Subtype.exists]
    exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun hx ↦
      let ⟨I, hI, hxI⟩ := Q.exists_mem (Finset.mem_univ x); ⟨I, hI, hxI, hx⟩⟩
  right_inv A := funext fun ⟨I₀, hI₀⟩ ↦ Subtype.ext <| Finset.ext fun x ↦ by
    simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ, true_and, Subtype.exists]
    exact ⟨fun ⟨hx, I, hI, hxA⟩ ↦ (Q.eq_of_mem_parts hI hI₀
      (Finset.mem_powerset.mp (A ⟨I, hI⟩).2 hxA) hx) ▸ hxA,
      fun hx ↦ ⟨Finset.mem_powerset.mp (A ⟨I₀, hI₀⟩).2 hx, I₀, hI₀, hx⟩⟩

private lemma diagCumulant_sub_const_local {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX_int : ∀ k : ℕ, Integrable (fun ω ↦ X ω ^ k) P)
    (c : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    diagCumulant m (fun ω ↦ X ω - c) P = diagCumulant m X P := by
  classical
  let f : Finset (Fin m) → Fin m → Ω → ℝ := fun T i ω ↦ if i ∈ T then X ω else -c
  have hmom (T I : Finset (Fin m)) : jointMomentSetFun (f T) P I =
      (-c) ^ (I \ (I ∩ T)).card * ∫ ω, X ω ^ (I ∩ T).card ∂P := by
    rw [jointMomentSetFun_def, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
      simp only [f, Finset.prod_ite, Finset.prod_const, mul_comm, show I.filter (· ∈ T) = I ∩ T by
        ext; simp, show I.filter (fun i ↦ ¬ i ∈ T) = I \ (I ∩ T) by ext; simp])
  have hint_prod (Q : UnivPart m) : (∏ I ∈ Q.parts, ∫ ω, ∏ _i ∈ I, (X ω + -c) ∂P) =
      ∑ T : Finset (Fin m), ∏ I ∈ Q.parts, jointMomentSetFun (f T) P I := by
    have hI (I : Finset (Fin m)) (_ : I ∈ Q.parts) : (∫ ω, ∏ _i ∈ I, (X ω + -c) ∂P) =
        ∑ A : I.powerset, (-c) ^ (I \ A.1).card * ∫ ω, X ω ^ A.1.card ∂P := by
      simp_rw [Finset.prod_add, Finset.prod_const, mul_comm (X _ ^ _)]
      rw [integral_finsetSum _ fun A _ ↦ (hX_int A.card).const_mul _, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun _ _ ↦ integral_const_mul _ _
    rw [Finset.prod_congr rfl hI, ← Finset.prod_coe_sort Q.parts, Fintype.prod_sum]
    exact (Fintype.sum_bijective (finpartEquiv Q) (finpartEquiv Q).bijective _ _ fun T ↦ by
      rw [← Finset.prod_coe_sort Q.parts (fun I ↦ jointMomentSetFun (f T) P I)]
      exact Finset.prod_congr rfl fun I _ ↦ hmom T I.1).symm
  have hvanish (T : Finset (Fin m)) (hT : T ≠ Finset.univ) :
      setCumulant Finset.univ (jointMomentSetFun (f T) P) = 0 := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, i₀ ∉ T := by
      by_contra! h; exact hT (Finset.eq_univ_iff_forall.mpr h)
    refine setCumulant_eq_zero_of_mul_disjoint (M := {i₀}) (N := Finset.univ.erase i₀)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _)) ⟨i₀, by simp⟩
      (Finset.card_pos.mp (by simp; omega)) (Finset.insert_erase (Finset.mem_univ i₀))
      fun I hI J hJ ↦ ?_
    rcases Finset.subset_singleton_iff.mp hI with rfl | rfl
    · rw [Finset.empty_union, jointMomentSetFun_empty, probReal_univ, one_mul]
    · rw [jointMomentSetFun_singleton, jointMomentSetFun_def, jointMomentSetFun_def]
      simp_rw [Finset.singleton_union, Finset.prod_insert (fun h ↦ Finset.notMem_erase i₀ _
        (hJ h)), show ∀ ω, f T i₀ ω = -c from fun _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hi₀,
        integral_const_mul, integral_const, probReal_univ, one_smul]
  simp_rw [sub_eq_add_neg, diagCumulant_def]; rw [jointCumulant_eq_sum_finpartition]
  simp_rw [hint_prod, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_congr rfl fun T _ ↦
    (setCumulant_eq_sum_finpartition Finset.univ (jointMomentSetFun (f T) P)).symm,
    Finset.sum_eq_single Finset.univ (fun T _ hT ↦ hvanish T hT) (by simp), jointCumulant_def]
  exact setCumulant_congr fun _ _ _ ↦ jointMomentSetFun_congr fun _ _ _ ↦ by simp [f]

/-! ### 2. $L^2$ Dimension-$2$ CLT, `1/2`-Factor Counterexample, and Bounded-Variance Converse -/

private lemma exists_measurable_indep_copies {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (X : Ω → E2) (hX : AEMeasurable X P) :
    ∃ X₀ : Ω → E2, Measurable X₀ ∧ IdentDistrib X₀ X P P ∧
      IdentDistrib (fun p : Ω × Ω ↦ X₀ p.1) X (P.prod P) P ∧
      IdentDistrib (fun p : Ω × Ω ↦ X₀ p.2) X (P.prod P) P ∧
      (fun p : Ω × Ω ↦ X₀ p.1) ⟂ᵢ[P.prod P] (fun p : Ω × Ω ↦ X₀ p.2) :=
  let X₀ := hX.mk X; have hm := hX.measurable_mk
  have hid : IdentDistrib X₀ X P P := ⟨hm.aemeasurable, hX, Measure.map_congr hX.ae_eq_mk.symm⟩
  let mk {g : Ω × Ω → Ω} (hg : Measurable g) (hp : (P.prod P).map g = P) :
      IdentDistrib (fun p ↦ X₀ (g p)) X (P.prod P) P := ⟨(hm.comp hg).aemeasurable, hX,
    by rw [← Function.comp_def X₀ g, ← Measure.map_map hm hg, hp, hid.map_eq]⟩
  ⟨X₀, hm, hid, mk measurable_fst (by simp), mk measurable_snd (by simp), indepFun_prod hm hm⟩

/-- Dimension-$2$ bounded-variance central limit theorem: in
dimension $d = 2$ with i.i.d. perturbations satisfying $\mathbb{E}[\|\xi_0\|^2] < \infty$,
$T_r^0 - r^2 \int_{\mathbb{R}^2} f(x)\,\mathrm{d}x$ converges in distribution to
$\mathcal{N}(0, 2\pi^2 \int_{\mathbb{R}^2} |\mathcal{F}[f](x)|^2
\mathbb{E}[|\langle \xi_1 - \xi_2, x\rangle|^2]\,\mathrm{d}x)$. -/
theorem thm_tcl_var_bouded (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    {Ω Ω' Ω'' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P)
    {ξ₁ ξ₂ : Ω' → EuclideanSpace ℝ (Fin 2)}
    (hξ₁ : IdentDistrib ξ₁ (ξ 0) P' P) (hξ₂ : IdentDistrib ξ₂ (ξ 0) P' P)
    (hindep₁₂ : ξ₁ ⟂ᵢ[P'] ξ₂) {Z : Ω'' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 ⟨2 * Real.pi ^ 2 *
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 *
        ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P', by positivity⟩) P'') :
    TendstoInDistribution (fun r ω ↦ nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x)
      atTop Z (fun _ ↦ P) P'' := by
  let v : ℝ≥0 := ⟨2 * Real.pi ^ 2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 *
    ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P', by positivity⟩
  let X : ℝ → Ω → ℝ := fun r ω ↦ nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x
  have h1 {r : ℝ} (hr : 0 < r) : Integrable (nonStatLinearStat f ξ r) P := by
    simpa using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1
  have hX_int (k : ℕ) : ∀ᶠ r in atTop, Integrable (fun ω ↦ X r ω ^ k) P :=
    (eventually_gt_atTop 0).mono fun r hr ↦ (show (fun ω ↦ X r ω ^ k) = fun ω ↦
      ∑ j ∈ Finset.range (k + 1), ((k.choose j : ℝ) * (-(r ^ 2 * ∫ x, f x)) ^ (k - j)) *
        nonStatLinearStat f ξ r ω ^ j from funext fun ω ↦ by
      dsimp only [X]; rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      ) ▸ integrable_finsetSum _ fun j _ ↦
        (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr j).const_mul _
  have hmean : Tendsto (fun r : ℝ ↦ ∫ ω, X r ω ∂P) atTop (𝓝 0) := by
    rcases cor_expec_var_mean (d := 2) f hξ_indep hξ_id zero_lt_one with ⟨Cm, _, hCm⟩
    refine squeeze_zero_norm' ((eventually_gt_atTop 0).mono fun r hr ↦ ?_)
      (by simpa using tendsto_inv_atTop_zero.const_mul Cm)
    dsimp only [X]; rw [integral_sub (h1 hr) (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul, Real.norm_eq_abs]; simpa [Real.rpow_neg_one] using hCm hr
  have hvar : Tendsto (fun r : ℝ ↦ ∫ ω, X r ω ^ 2 ∂P) atTop (𝓝 (v : ℝ)) := by
    refine (add_zero (v : ℝ) ▸ (tendsto_variance_nonStatLinearStat_dim_two f hξ_indep hξ_id hξ_L2
      hξ₁ hξ₂ hindep₁₂).add (by simpa using hmean.pow 2)).congr' ?_
    filter_upwards [eventually_gt_atTop 0, hX_int 2] with r hr hX2
    have hv := (variance_sub_const (h1 hr).aestronglyMeasurable (r ^ 2 * ∫ x, f x)).symm
    have hX2m : MemLp (X r) 2 P := (memLp_two_iff_integrable_sq
      ((h1 hr).sub (integrable_const _)).aestronglyMeasurable).mpr hX2
    rw [variance_eq_sub hX2m] at hv
    change variance (nonStatLinearStat f ξ r) P = (∫ ω, X r ω ^ 2 ∂P) - (∫ ω, X r ω ∂P) ^ 2 at hv
    linarith
  exact tendstoInDistribution_gaussianReal_of_cumulants v (fun r ↦ (aemeasurable_nonStatLinearStat
    (by decide : 1 ≤ 2) f hξ_indep hξ_id r).sub aemeasurable_const) hZ hX_int hmean hvar fun m hm ↦
    (tendsto_diagCumulant_zero_of_L2 f hξ_indep hξ_id hξ_L2 hm).congr'
      ((eventually_gt_atTop 0).mono fun r hr ↦ (diagCumulant_sub_const_local
        (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr) (r ^ 2 * ∫ x, f x)
        (by omega)).symm)

/-- Counterexample showing that the paper's `1/2` variance factor in
Theorem 3.2 fails for $f(x) = \exp(-\|x\|^2)$ and i.i.d. perturbations
$\xi_x = (G_x, 0)$ with $G_x \sim \mathcal{N}(0, 1)$, because the true limiting factor is
$2\pi^2$ (`thm_tcl_var_bouded`). See `Papers/arxiv_2503_02627/README.md`
(`## Formalization Notes`). -/
theorem not_thm_tcl_var_bouded_half_coeff :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
      (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
      (Ω'' : Type) (_ : MeasurableSpace Ω'') (P'' : Measure Ω'') (_ : IsProbabilityMeasure P'')
      (ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2))
      (ξ₁ ξ₂ : Ω' → EuclideanSpace ℝ (Fin 2)) (Z : Ω'' → ℝ),
      iIndepFun ξ P ∧ (∀ x, IdentDistrib (ξ x) (ξ 0) P P) ∧
      Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P ∧
      IdentDistrib ξ₁ (ξ 0) P' P ∧ IdentDistrib ξ₂ (ξ 0) P' P ∧ ξ₁ ⟂ᵢ[P'] ξ₂ ∧
      HasLaw Z (gaussianReal 0 ⟨(1 / 2 : ℝ) *
        ∫ x : EuclideanSpace ℝ (Fin 2), ‖fourierPaperReal f x‖ ^ 2 *
          ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P', by positivity⟩) P'' ∧
      ¬ TendstoInDistribution
        (fun r ω ↦ nonStatLinearStat f ξ r ω - r ^ 2 * ∫ x, f x)
        atTop Z (fun _ ↦ P) P'' := by
  let f : 𝓢(E2, ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
    (SchwartzMap.gaussian (V := E2) (b := (1 : ℂ)) (by norm_num))
  let Ω := (Fin 2 → ℤ) → ℝ; let μ₀ : Measure ℝ := gaussianReal 0 1
  let P : Measure Ω := Measure.infinitePi fun _ ↦ μ₀
  let emb : ℝ → E2 := (· • EuclideanSpace.single 0 (1 : ℝ))
  have hemb : Measurable emb := (continuous_id.smul continuous_const).measurable
  let ξ : (Fin 2 → ℤ) → Ω → E2 := fun x ω ↦ emb (ω x)
  have hev (y : Fin 2 → ℤ) : IdentDistrib (· y) id P μ₀ := ⟨(measurable_pi_apply y).aemeasurable,
    aemeasurable_id, by simpa using Measure.infinitePi_map_eval (fun _ : Fin 2 → ℤ ↦ μ₀) y⟩
  have hξ_id (x : Fin 2 → ℤ) : IdentDistrib (ξ x) (ξ 0) P P :=
    ((hev x).comp hemb).trans ((hev 0).comp hemb).symm
  have hμ₀ := memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2
  have hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P :=
    (((hev 0).symm.comp (continuous_pow 2).measurable).integrable_iff.mp hμ₀.integrable_sq).congr
      (Eventually.of_forall fun ω ↦ by dsimp only [ξ, emb]; simp [norm_smul, sq_abs])
  let P' := μ₀.prod μ₀; let ξ₁ : ℝ × ℝ → E2 := (emb ·.1); let ξ₂ : ℝ × ℝ → E2 := (emb ·.2)
  have hξ₁ : IdentDistrib ξ₁ (ξ 0) P' P := (⟨measurable_fst.aemeasurable, aemeasurable_id,
    by simp [P']⟩ : IdentDistrib Prod.fst id P' μ₀).comp hemb |>.trans ((hev 0).comp hemb).symm
  have hξ₂ : IdentDistrib ξ₂ (ξ 0) P' P := (⟨measurable_snd.aemeasurable, aemeasurable_id,
    by simp [P']⟩ : IdentDistrib Prod.snd id P' μ₀).comp hemb |>.trans ((hev 0).comp hemb).symm
  let I_lim : ℝ := ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 * ∫ ω', ⟪ξ₁ ω' - ξ₂ ω', x⟫ ^ 2 ∂P'
  let v_half : ℝ≥0 := ⟨(1 / 2 : ℝ) * I_lim, by positivity⟩
  let v_true : ℝ≥0 := ⟨2 * Real.pi ^ 2 * I_lim, by positivity⟩
  refine ⟨f, Ω, inferInstance, P, inferInstance, ℝ × ℝ, inferInstance, P', inferInstance, ℝ,
    inferInstance, gaussianReal 0 v_half, inferInstance, ξ, ξ₁, ξ₂, id,
    iIndepFun_infinitePi fun _ ↦ hemb, hξ_id, hξ_L2, hξ₁, hξ₂, indepFun_prod hemb hemb,
    HasLaw.id, fun hfalse ↦ ?_⟩
  let P_true : Measure ℝ := gaussianReal 0 v_true
  have heq := tendstoInDistribution_unique _ (thm_tcl_var_bouded f
    (iIndepFun_infinitePi fun _ ↦ hemb) hξ_id hξ_L2 hξ₁ hξ₂ (indepFun_prod hemb hemb)
    (P'' := P_true) (Z := id) HasLaw.id) hfalse
  rw [Measure.map_id, Measure.map_id, gaussianReal_ext_iff] at heq
  have hI_pos : 0 < I_lim := by
    have hsq1 : ∫ t : ℝ, t ^ 2 ∂μ₀ = 1 := by
      simpa [μ₀, integral_id_gaussianReal, variance_id_gaussianReal] using
        (variance_eq_sub hμ₀).symm
    have hm1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) P' := hμ₀.integrable_sq.comp_fst μ₀
    have hm2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) P' := hμ₀.integrable_sq.comp_snd μ₀
    have hm12 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) P' :=
      (hμ₀.integrable one_le_two).mul_prod (hμ₀.integrable one_le_two)
    have hp1 : ∫ p : ℝ × ℝ, p.1 ^ 2 ∂P' = 1 := by
      simpa [hsq1] using integral_prod (fun p : ℝ × ℝ ↦ p.1 ^ 2) hm1
    have hp2 : ∫ p : ℝ × ℝ, p.2 ^ 2 ∂P' = 1 := by
      simpa [hsq1] using integral_prod (fun p : ℝ × ℝ ↦ p.2 ^ 2) hm2
    have hdiff2 : ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂P' = 2 := by
      have h1 := integral_add hm1 hm2
      have h2 := integral_sub (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 + p.2 ^ 2)
        (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (hm1.add hm2) (hm12.const_mul 2)
      simp only [hp1, hp2] at h1
      simp only [integral_const_mul, integral_prod_mul (fun t : ℝ ↦ t) (fun t ↦ t), P', μ₀,
        integral_id_gaussianReal, mul_zero] at h2
      rw [show (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) = fun p ↦ p.1 ^ 2 + p.2 ^ 2 - 2 * (p.1 * p.2)
            from funext fun _ ↦ by ring, h2, h1]; norm_num
    have hinner (x : E2) : (∫ p : ℝ × ℝ, ⟪ξ₁ p - ξ₂ p, x⟫ ^ 2 ∂P') = 2 * x 0 ^ 2 := by
      rw [show (fun p : ℝ × ℝ ↦ ⟪ξ₁ p - ξ₂ p, x⟫ ^ 2) = fun p ↦ (p.1 - p.2) ^ 2 * x 0 ^ 2 from
        funext fun p ↦ by dsimp only [ξ₁, ξ₂, emb]; rw [← sub_smul, inner_smul_left,
          EuclideanSpace.inner_single_left]; simp; ring, integral_mul_const, hdiff2]
    have hF0 : 0 < ‖fourierPaperReal f 0‖ := by
      have hf_pos (x : E2) : 0 < f x := by
        simpa [f, ← Complex.ofReal_pow, ← Complex.ofReal_neg, Complex.exp_ofReal_re] using
          Real.exp_pos (-‖x‖ ^ 2)
      have hp := (integral_pos_iff_support_of_nonneg (fun x ↦ (hf_pos x).le) f.integrable).mpr
        (f.continuous.isOpen_support.measure_pos volume ⟨0, (hf_pos 0).ne'⟩)
      rwa [fourierPaperReal_zero, integral_complex_ofReal, Complex.norm_real,
        Real.norm_of_nonneg hp.le]
    obtain ⟨ρ, hρ0, hρ⟩ := Metric.continuousAt_iff.mp
      (continuous_fourierPaperReal_schwartz f).norm.continuousAt _ (half_pos hF0)
    let k₁ : E2 := (ρ / 2) • EuclideanSpace.single 0 1
    have hcont : Continuous (fun x : E2 ↦ ‖fourierPaperReal f x‖ ^ 2 * (2 * x 0 ^ 2)) :=
      ((continuous_fourierPaperReal_schwartz f).norm.pow 2).mul
        (continuous_const.mul ((cont_coord 0).pow 2))
    have hint : Integrable (fun x : E2 ↦ ‖fourierPaperReal f x‖ ^ 2 * (2 * x 0 ^ 2)) volume :=
      ((integrable_norm_sq_fourierPaperReal_mul_norm_sq f).const_mul 2).mono'
        hcont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
          have hx0 : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
            simpa [Real.norm_eq_abs, sq_abs] using
              pow_le_pow_left₀ (norm_nonneg (x 0)) (PiLp.norm_apply_le x 0) 2
          rw [Real.norm_of_nonneg (by positivity)]; nlinarith [sq_nonneg ‖fourierPaperReal f x‖])
    dsimp only [I_lim]; simp_rw [hinner]
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ by positivity) hint]
    have hd := hρ (show dist k₁ 0 < ρ by
      simpa [k₁, norm_smul, Real.norm_of_nonneg (half_pos hρ0).le] using half_lt_self hρ0)
    exact hcont.isOpen_support.measure_pos volume ⟨k₁, (mul_pos (pow_pos (by
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hd)).1]) 2) (mul_pos two_pos
      (sq_pos_of_ne_zero (by simp [k₁, hρ0.ne'])))).ne'⟩
  nlinarith [Real.two_le_pi, mul_right_cancel₀ hI_pos.ne' (congrArg NNReal.toReal heq.2)]

private lemma bddAbove_variance_nonneg_of_L2 (f : 𝓢(E2, ℝ)) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : (Fin 2 → ℤ) → Ω → E2}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_L2 : Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P) :
    ∃ C ≥ 0, ∀ r : ℝ, 0 ≤ r → variance (nonStatLinearStat f ξ r) P ≤ C := by
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 4 0 f
  have hf_le (u : E2) : f u ^ 2 ≤ M ^ 2 * (1 + ‖u‖ ^ 4)⁻¹ := by
    have h1 : |f u| * (1 + ‖u‖ ^ 4) ≤ M := by
      have h0 := SchwartzMap.le_seminorm ℝ 0 0 f u; have h4 := SchwartzMap.le_seminorm ℝ 4 0 f u
      simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, one_mul] at h0 h4
      dsimp only [M]; linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      ((le_mul_inv_iff₀ (by positivity : 0 < 1 + ‖u‖ ^ 4)).mpr h1) 2
    rw [sq_abs, mul_pow, sq ((1 + ‖u‖ ^ 4)⁻¹)] at hsq
    exact hsq.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
      (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))) (sq_nonneg M))
  rcases uniform_tsum_inv_one_add_norm_pow_two_mul (d := 2) with ⟨B, _, hB⟩
  have hsmall {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
      variance (nonStatLinearStat f ξ r) P ≤ M ^ 2 * B := by
    rcases diagCumulant_nonStatLinearStat_eq_tsum_singleSite (by decide : 1 ≤ 2) f hξ_indep hξ_id
      hr with ⟨hs, heq⟩
    rw [← diagCumulant_two_nonStatLinearStat f hξ_indep hξ_id hr, heq]
    let maj : (Fin 2 → ℤ) → Ω → ℝ := fun x ω ↦ M ^ 2 * (1 + ‖intLatticeVec x + ξ 0 ω‖ ^ 4)⁻¹
    have hmaj (x : Fin 2 → ℤ) : Integrable (maj x) P := Integrable.of_bound
      ((continuous_const.mul ((by fun_prop : Continuous fun v : E2 ↦
        1 + ‖intLatticeVec x + v‖ ^ 4).inv₀ fun _ ↦ by positivity)).aestronglyMeasurable
          |>.comp_aemeasurable (hξ_id 0).aemeasurable_snd) (M ^ 2) (Eventually.of_forall fun ω ↦ by
        dsimp only [maj]; rw [Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (sq_nonneg M)
          (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))))
    have hpt (x : Fin 2 → ℤ) (ω : Ω) : f (r⁻¹ • (intLatticeVec x + ξ 0 ω)) ^ 2 ≤ maj x ω :=
      (hf_le _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by
        have hn : ‖intLatticeVec x + ξ 0 ω‖ ≤ ‖r⁻¹ • (intLatticeVec x + ξ 0 ω)‖ := by
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
          exact le_mul_of_one_le_left (norm_nonneg _) ((one_le_inv₀ hr).mpr hr1)
        linarith [pow_le_pow_left₀ (norm_nonneg _) hn 4])) (sq_nonneg M))
    refine le_of_tendsto hs.hasSum (Eventually.of_forall fun F ↦ (Finset.sum_le_sum fun x _ ↦ ?_
      ).trans ((integral_finsetSum F fun x _ ↦ hmaj x).symm.trans_le ((integral_mono
        (integrable_finsetSum F fun x _ ↦ hmaj x) (integrable_const (M ^ 2 * B)) fun ω ↦ by
          dsimp only [maj]; rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (((hB (ξ 0 ω)).1.sum_le_tsum F
            fun _ _ ↦ by positivity).trans (hB (ξ 0 ω)).2) (sq_nonneg M)).trans_eq (by simp))))
    rw [diagCumulant_two]
    exact (sub_le_self _ (sq_nonneg _)).trans (integral_mono ((hmaj x).mono'
      ((by fun_prop : Continuous fun v : E2 ↦ f (r⁻¹ • (intLatticeVec x + v)) ^ 2
        ).aestronglyMeasurable.comp_aemeasurable (hξ_id 0).aemeasurable_snd)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt x ω))
      (hmaj x) (hpt x))
  have hξ₀_m := (hξ_id 0).aemeasurable_snd
  obtain ⟨ξ₀, _, _, hξ₁, hξ₂, hind⟩ := exists_measurable_indep_copies (ξ 0) hξ₀_m
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (tendsto_variance_nonStatLinearStat_dim_two f
    hξ_indep hξ_id hξ_L2 hξ₁ hξ₂ hind) 1 one_pos
  let L_var : ℝ := 2 * Real.pi ^ 2 * ∫ x : E2, ‖fourierPaperReal f x‖ ^ 2 *
    ∫ p : Ω × Ω, ⟪ξ₀ p.1 - ξ₀ p.2, x⟫ ^ 2 ∂(P.prod P)
  rcases cor_expec_var_variance (d := 2) f hξ_indep hξ_id zero_lt_one with ⟨C_var, _, hCv⟩
  let R₀ := max R 1; let C_mid := R₀ ^ 2 * (∫ x : E2, ‖fourierPaperReal f x‖ ^ 2) + C_var
  refine ⟨max (M ^ 2 * B) (max C_mid (L_var + 1)), by positivity, fun r hr0 ↦ ?_⟩
  rcases eq_or_lt_of_le hr0 with rfl | hr
  · rw [nonStatLinearStat_zero_eq f ξ (by decide), variance_zero]; positivity
  · by_cases hr1 : r ≤ 1
    · exact (hsmall hr hr1).trans (le_max_left _ _)
    · by_cases hrR : r ≤ R₀
      · rcases integrable_fourier_sq_mul_one_sub_charFun f hξ₀_m r with ⟨hbd, _, hle⟩
        have h1 := (abs_le.mp (hCv hr)).2
        have h2 := mul_le_mul (pow_le_pow_left₀ hr.le hrR 2) hle
          (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hbd x).1) (sq_nonneg R₀)
        have h3 : r ^ (-1 : ℝ) ≤ 1 :=
          Real.rpow_neg_one r ▸ inv_le_one_of_one_le₀ (le_of_not_ge hr1)
        exact (by dsimp only [C_mid]; nlinarith : variance (nonStatLinearStat f ξ r) P ≤ C_mid
          ).trans ((le_max_left _ _).trans (le_max_right _ _))
      · have := Real.dist_eq _ _ ▸ hR r ((le_max_left R 1).trans (le_of_not_ge hrR))
        exact (by linarith [(abs_lt.mp this).2] : variance (nonStatLinearStat f ξ r) P ≤
          L_var + 1).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma norm_sq_le_two_inner_sq {y₁ y₂ : E2} (hy₁ : y₁ ≠ 0)
    (hy₂ : y₂ ∉ Submodule.span ℝ ({y₁} : Set E2)) :
    ∃ K ≥ 0, ∀ v : E2, ‖v‖ ^ 2 ≤ K * (⟪v, y₁⟫ ^ 2 + ⟪v, y₂⟫ ^ 2) := by
  let D : ℝ := y₁ 0 * y₂ 1 - y₁ 1 * y₂ 0
  have hD : D ≠ 0 := fun h0 ↦ by
    have hdet := sub_eq_zero.mp h0
    have hy_eq (c : ℝ) (h0 : y₁ 0 * c = y₂ 0) (h1 : y₁ 1 * c = y₂ 1) : y₂ = c • y₁ := by
      ext i; fin_cases i <;> [simp [← h0, mul_comm]; simp [← h1, mul_comm]]
    by_cases h00 : y₁ 0 = 0
    · have h01 : y₁ 1 ≠ 0 := fun h1 ↦ hy₁ (by ext i; fin_cases i <;> simp [h00, h1])
      exact hy₂ (Submodule.mem_span_singleton.mpr ⟨y₂ 1 / y₁ 1, (hy_eq (y₂ 1 / y₁ 1) (by
        rw [h00, zero_mul]; exact ((mul_eq_zero.mp (by simpa [h00] using hdet.symm)).resolve_left
          h01).symm) (mul_div_cancel₀ _ h01)).symm⟩)
    · exact hy₂ (Submodule.mem_span_singleton.mpr ⟨y₂ 0 / y₁ 0,
        (hy_eq (y₂ 0 / y₁ 0) (mul_div_cancel₀ _ h00) (by field_simp [h00]; linarith)).symm⟩)
  refine ⟨2 * (y₁ 0 ^ 2 + y₁ 1 ^ 2 + y₂ 0 ^ 2 + y₂ 1 ^ 2) / D ^ 2, by positivity, fun v ↦ ?_⟩
  have hsq : D ^ 2 * ‖v‖ ^ 2 = (y₂ 1 * ⟪v, y₁⟫ - y₁ 1 * ⟪v, y₂⟫) ^ 2 +
      (y₁ 0 * ⟪v, y₂⟫ - y₂ 0 * ⟪v, y₁⟫) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; dsimp only [D]; ring
  rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_ne_zero hD), mul_comm _ (D ^ 2), hsq]
  nlinarith [sq_nonneg (y₂ 1 * ⟪v, y₁⟫ + y₁ 1 * ⟪v, y₂⟫),
    sq_nonneg (y₁ 0 * ⟪v, y₂⟫ + y₂ 0 * ⟪v, y₁⟫), sq_nonneg ⟪v, y₁⟫, sq_nonneg ⟪v, y₂⟫,
    sq_nonneg (y₁ 0), sq_nonneg (y₁ 1), sq_nonneg (y₂ 0), sq_nonneg (y₂ 1)]

private lemma meas_ofReal_ip_sq {α : Type*} [MeasurableSpace α] {g : α → E2} (hg : Measurable g)
    (x : E2) : Measurable fun a ↦ ENNReal.ofReal (⟪g a, x⟫ ^ 2) := by fun_prop

private lemma lintegral_fourier_sq_mul_inner_sq_lt_top (f : 𝓢(E2, ℝ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → E2} (hξ_indep : iIndepFun ξ P)
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) {C : ℝ}
    (hC : ∀ r : ℝ, variance (nonStatLinearStat f ξ r) P ≤ C) {ξ₀ : Ω → E2}
    (hξ₀_meas : Measurable ξ₀)
    (hξ₁ : IdentDistrib (fun p : Ω × Ω ↦ ξ₀ p.1) (ξ 0) (P.prod P) P)
    (hξ₂ : IdentDistrib (fun p : Ω × Ω ↦ ξ₀ p.2) (ξ 0) (P.prod P) P)
    (hind : (fun p : Ω × Ω ↦ ξ₀ p.1) ⟂ᵢ[P.prod P] (fun p : Ω × Ω ↦ ξ₀ p.2)) :
    ∫⁻ x : E2, ENNReal.ofReal (‖fourierPaperReal f x‖ ^ 2) *
      ∫⁻ p : Ω × Ω, ENNReal.ofReal (⟪ξ₀ p.1 - ξ₀ p.2, x⟫ ^ 2) ∂(P.prod P) < ⊤ := by
  rcases cor_expec_var_variance (d := 2) f hξ_indep hξ_id zero_lt_one with ⟨C_var, hCv0, hCv⟩
  let C₀ : ℝ := max (C + C_var) 0
  have hm_diff : Measurable (fun p : Ω × Ω ↦ ξ₀ p.1 - ξ₀ p.2) :=
    (hξ₀_meas.comp measurable_fst).sub (hξ₀_meas.comp measurable_snd)
  let term (n : ℕ) (x : E2) (p : Ω × Ω) : ℝ :=
    (n + 1 : ℝ) ^ 2 * Real.sin (Real.pi * ⟪ξ₀ p.1 - ξ₀ p.2, x⟫ / (n + 1 : ℝ)) ^ 2
  have hm_term (n : ℕ) : Measurable (fun q : E2 × Ω × Ω ↦ ENNReal.ofReal (term n q.1 q.2)) := by
    dsimp only [term]; fun_prop
  have hg_le (n : ℕ) : ∫⁻ x, ENNReal.ofReal (‖fourierPaperReal f x‖ ^ 2) *
      ∫⁻ p, ENNReal.ofReal (term n x p) ∂(P.prod P) ∂volume ≤ ENNReal.ofReal (C₀ / 2) := by
    let r : ℝ := n + 1; have hr : 0 < r := by positivity
    rcases integrable_fourier_sq_mul_one_sub_charFun f (hξ_id 0).aemeasurable_snd r with
      ⟨hbd, hi1, _⟩
    have hg_eq (x : E2) : ENNReal.ofReal (‖fourierPaperReal f x‖ ^ 2) *
        ∫⁻ p, ENNReal.ofReal (term n x p) ∂(P.prod P) = ENNReal.ofReal (‖fourierPaperReal f x‖ ^ 2
          * ((r ^ 2 / 2) * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2))) := by
      have hm : ∫ p, term n x p ∂(P.prod P) = (r ^ 2 / 2) *
          (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) := by
        linarith [two_mul_integral_r_sq_sin_sq_eq hξ₁ hξ₂ hind r x]
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_r_sq_sin_sq hm_diff.aemeasurable r x)
        (Eventually.of_forall fun _ ↦ by positivity), hm, ← ENNReal.ofReal_mul (sq_nonneg _)]
    simp_rw [hg_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi1.const_mul (r ^ 2 / 2)).congr
        (Eventually.of_forall fun _ ↦ by dsimp; ring)) (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (hbd _).1))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hr1 : r ^ (-1 : ℝ) ≤ 1 :=
      Real.rpow_neg_one r ▸ inv_le_one_of_one_le₀ (by dsimp [r]; linarith)
    have heq_tot : 2 * ∫ x, ‖fourierPaperReal f x‖ ^ 2 * ((r ^ 2 / 2) *
          (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2)) = r ^ 2 * ∫ x, ‖fourierPaperReal f x‖
          ^ 2 * (1 - ‖perturbationCharFun (ξ 0) P (r⁻¹ • x)‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp; ring)
    linarith [hC r, (abs_le.mp (hCv hr)).1, mul_le_mul_of_nonneg_left hr1 hCv0,
      le_max_left (C + C_var) 0]
  have hfatou : ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ x, ENNReal.ofReal (‖fourierPaperReal f x‖ ^ 2) *
      ∫⁻ p : Ω × Ω, ENNReal.ofReal (⟪ξ₀ p.1 - ξ₀ p.2, x⟫ ^ 2) ∂(P.prod P) ≤
      ENNReal.ofReal (C₀ / 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_mono fun x ↦ ?_).trans ((lintegral_liminf_le (u := (atTop : Filter ℕ))
      fun n ↦ (ENNReal.continuous_ofReal.measurable.comp
        ((continuous_fourierPaperReal_schwartz f).norm.pow 2).measurable).mul
        (Measurable.lintegral_prod_right (hm_term n))).trans
      (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hg_le).frequently))
    have hpi_eq : ENNReal.ofReal (Real.pi ^ 2) * ∫⁻ p, ENNReal.ofReal (⟪ξ₀ p.1 - ξ₀ p.2, x⟫ ^ 2)
        ∂(P.prod P) = ∫⁻ p, Filter.liminf (fun n : ℕ ↦ ENNReal.ofReal (term n x p)) atTop
        ∂(P.prod P) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_congr fun p ↦ (ENNReal.ofReal_mul (sq_nonneg Real.pi)).symm.trans
        (((ENNReal.continuous_ofReal.tendsto _).comp ((tendsto_sq_mul_sin_sq_div _).comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))).liminf_eq).symm
    have hfat := hpi_eq ▸ MeasureTheory.lintegral_liminf_le (u := (atTop : Filter ℕ))
      (fun n ↦ (hm_term n).comp (measurable_const.prodMk measurable_id)) (μ := P.prod P)
    rw [← mul_assoc, mul_comm (ENNReal.ofReal (Real.pi ^ 2)), mul_assoc]
    exact (mul_le_mul_of_nonneg_left hfat (by positivity)).trans_eq
      (ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top).symm
  have hne_top := (hfatou.trans_lt ENNReal.ofReal_lt_top).ne
  by_contra htop; rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos Real.pi_pos)).ne'] at hne_top
  exact hne_top rfl

/-- Bounded-variance converse: in dimension $d = 2$ with non-null
$\mathcal{F}[f]$ and i.i.d. perturbations, $\mathrm{Var}[T_r^0]$ is bounded in $r \in \mathbb{R}$
if and only if $\mathbb{E}[\|\xi_0\|^2] < \infty$. -/
theorem prop_var_bounded (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ))
    (hf : ∃ x₀, fourierPaperReal f x₀ ≠ 0)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : (Fin 2 → ℤ) → Ω → EuclideanSpace ℝ (Fin 2)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P) :
    BddAbove (range fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) P) ↔
      Integrable (fun ω ↦ ‖ξ 0 ω‖ ^ 2) P := by
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨ξ₀, hξ₀_m, hξ₀_id, hξ₁, hξ₂, hind⟩ :=
      exists_measurable_indep_copies (ξ 0) (hξ_id 0).aemeasurable_snd
    let P' := P.prod P; let ξ₁ : Ω × Ω → E2 := (ξ₀ ·.1); let ξ₂ : Ω × Ω → E2 := (ξ₀ ·.2)
    have hm_diff : Measurable (fun p : Ω × Ω ↦ ξ₁ p - ξ₂ p) :=
      (hξ₀_m.comp measurable_fst).sub (hξ₀_m.comp measurable_snd)
    let f2 : E2 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (‖fourierPaperReal f x‖ ^ 2)
    have hm_f2 : Measurable f2 := ENNReal.continuous_ofReal.measurable.comp
      ((continuous_fourierPaperReal_schwartz f).norm.pow 2).measurable
    let Ψ : E2 → ℝ≥0∞ := fun x ↦ ∫⁻ p, ENNReal.ofReal (⟪ξ₁ p - ξ₂ p, x⟫ ^ 2) ∂P'
    have hΨ_bd := lintegral_fourier_sq_mul_inner_sq_lt_top f hξ_indep hξ_id
      (fun r ↦ hC ⟨r, rfl⟩) hξ₀_m hξ₁ hξ₂ hind
    have hU : (⋃ N : ℕ, {ω | ‖ξ₀ ω‖ ≤ (N : ℝ)}) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iUnion.mpr ⟨⌈‖ξ₀ ω‖⌉₊, by simp [Nat.le_ceil]⟩
    have hT : Tendsto (fun N : ℕ ↦ P {ω | ‖ξ₀ ω‖ ≤ (N : ℝ)}) atTop (𝓝 1) := by
      simpa [hU, measure_univ, Function.comp_def] using tendsto_measure_iUnion_atTop (μ := P)
        (s := fun N : ℕ ↦ {ω | ‖ξ₀ ω‖ ≤ (N : ℝ)})
        (fun _ _ hnm _ (hω : ‖ξ₀ _‖ ≤ _) ↦ hω.trans (Nat.cast_le.mpr hnm))
    obtain ⟨N, hE_pos⟩ := (hT.eventually (Ioi_mem_nhds zero_lt_one)).exists
    let E : Set Ω := {ω | ‖ξ₀ ω‖ ≤ (N : ℝ)}; let M₀ : ℝ := N
    have hE_m : MeasurableSet E := measurableSet_le hξ₀_m.norm measurable_const
    let Φ : E2 → ℝ≥0∞ := fun x ↦ ∫⁻ ω, ENNReal.ofReal (⟪ξ₀ ω, x⟫ ^ 2) ∂P
    have hΦ_meas : Measurable Φ := Measurable.lintegral_prod_right (by fun_prop)
    have hΦ_bd_x (x : E2) : P E * Φ x ≤ 2 * Ψ x + P E * ENNReal.ofReal (2 * M₀ ^ 2 * ‖x‖ ^ 2) := by
      let ind : Ω → ℝ≥0∞ := E.indicator (fun _ ↦ 1)
      have hind_m : Measurable ind := measurable_const.indicator hE_m
      have hind_int : ∫⁻ ω, ind ω ∂P = P E := by simp [ind, lintegral_indicator hE_m]
      have hm2dx : Measurable fun p : Ω × Ω ↦ 2 * ENNReal.ofReal (⟪ξ₁ p - ξ₂ p, x⟫ ^ 2) :=
        (meas_ofReal_ip_sq hm_diff x).const_mul 2
      rw [show P E * Φ x = ∫⁻ p : Ω × Ω, ENNReal.ofReal (⟪ξ₀ p.1, x⟫ ^ 2) * ind p.2 ∂P' from by
        dsimp only [P', Φ]; rw [lintegral_prod_mul (meas_ofReal_ip_sq hξ₀_m x).aemeasurable
          hind_m.aemeasurable, hind_int, mul_comm]]
      refine (lintegral_mono (g := fun p : Ω × Ω ↦ 2 * ENNReal.ofReal (⟪ξ₁ p - ξ₂ p, x⟫ ^ 2) +
          ENNReal.ofReal (2 * M₀ ^ 2 * ‖x‖ ^ 2) * ind p.2) fun p ↦ ?_).trans_eq ?_
      · by_cases hp2 : p.2 ∈ E
        · have hip : ⟪ξ₀ p.1, x⟫ ^ 2 ≤ 2 * ⟪ξ₁ p - ξ₂ p, x⟫ ^ 2 + 2 * M₀ ^ 2 * ‖x‖ ^ 2 := by
            rw [show ⟪ξ₀ p.1, x⟫ = ⟪ξ₁ p - ξ₂ p, x⟫ + ⟪ξ₀ p.2, x⟫ from by
              dsimp only [ξ₁, ξ₂]; rw [← inner_add_left, sub_add_cancel]]
            nlinarith [(ip_sq_le (ξ₀ p.2) x).trans (mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (norm_nonneg _) hp2 2) (sq_nonneg _)),
              sq_nonneg (⟪ξ₁ p - ξ₂ p, x⟫ - ⟪ξ₀ p.2, x⟫)]
          dsimp only [ind]; rw [Set.indicator_of_mem hp2, mul_one, mul_one]
          exact (ENNReal.ofReal_le_ofReal hip).trans (by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num)]; norm_num)
        · simp [ind, hp2]
      · dsimp only [P', Ψ]; rw [lintegral_add_left hm2dx, lintegral_const_mul' 2 _ (by norm_num),
          lintegral_const_mul' _ (fun p : Ω × Ω ↦ ind p.2) ENNReal.ofReal_ne_top,
          lintegral_prod (fun p : Ω × Ω ↦ ind p.2) (hind_m.comp measurable_snd).aemeasurable]
        simp [hind_int, mul_comm]
    have hΦ_int : ∫⁻ x, f2 x * Φ x < ⊤ := by
      have hPE_top : P E ≠ ⊤ := measure_ne_top P E
      have hm2fΨ : Measurable fun x : E2 ↦ 2 * (f2 x * Ψ x) :=
        (hm_f2.mul (Measurable.lintegral_prod_right (by fun_prop))).const_mul 2
      have hstep : P E * ∫⁻ x, f2 x * Φ x ≤ 2 * (∫⁻ x, f2 x * Ψ x) + P E * ENNReal.ofReal
          (∫ x, ‖fourierPaperReal f x‖ ^ 2 * (2 * M₀ ^ 2 * ‖x‖ ^ 2)) := by
        rw [← lintegral_const_mul' _ _ hPE_top]
        refine (lintegral_mono (g := fun x ↦ 2 * (f2 x * Ψ x) + P E * ENNReal.ofReal
            (‖fourierPaperReal f x‖ ^ 2 * (2 * M₀ ^ 2 * ‖x‖ ^ 2))) fun x ↦ ?_).trans ?_
        · rw [mul_left_comm]; exact (mul_le_mul_of_nonneg_left (hΦ_bd_x x) (by positivity)).trans_eq
            (by dsimp only [f2]; rw [mul_add, mul_left_comm _ (P E), ← ENNReal.ofReal_mul
              (sq_nonneg _), mul_left_comm _ (2 : ℝ≥0∞)])
        · rw [lintegral_add_left hm2fΨ, lintegral_const_mul' _ _ (by norm_num),
            lintegral_const_mul' _ _ hPE_top, ← ofReal_integral_eq_lintegral_ofReal
              (((integrable_norm_sq_fourierPaperReal_mul_norm_sq f).const_mul (2 * M₀ ^ 2)).congr
                (Eventually.of_forall fun _ ↦ by dsimp; ring))
              (Eventually.of_forall fun _ ↦ by positivity)]
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top hE_pos.ne'] at hstep
      exact (hstep.trans_lt (ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hΨ_bd,
        ENNReal.mul_lt_top hPE_top.lt_top ENNReal.ofReal_lt_top⟩)).false
    rcases hf with ⟨x₀, hx₀⟩
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp
      (continuous_fourierPaperReal_schwartz f).norm.continuousAt _ (half_pos (norm_pos_iff.mpr hx₀))
    let S_bad : Set E2 := {x | Φ x = ⊤} ∩ Metric.ball x₀ ρ
    have hS_bad_null : volume S_bad = 0 := by
      refine measure_mono_null (fun x ⟨hxΦ, hx_b⟩ ↦ ?_)
        (ae_iff.mp (ae_lt_top (hm_f2.mul hΦ_meas) hΦ_int.ne))
      have hxF : 0 < ‖fourierPaperReal f x‖ := by
        linarith [norm_pos_iff.mpr hx₀, (abs_lt.mp (Real.dist_eq _ _ ▸ hρ hx_b)).1]
      simp only [Set.mem_ofPred_eq, Pi.mul_apply, not_lt, top_le_iff, f2]
      rw [show Φ x = ⊤ from hxΦ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hxF)).ne']
    have hpick (S : Set E2) (hS : volume S = 0) : ∃ y ∈ Metric.ball x₀ ρ, y ∉ S_bad ∪ S := by
      by_contra! hsub
      have hle := (measure_mono (μ := volume) hsub).trans (measure_union_le S_bad S)
      rw [hS_bad_null, hS, add_zero] at hle
      exact not_le_of_gt (Metric.measure_ball_pos volume x₀ hρ_pos) hle
    obtain ⟨y₁, hy₁_b, hy₁_n⟩ := hpick ({0} : Set E2) (measure_singleton 0)
    have hy₁_ne : y₁ ≠ 0 := fun h0 ↦ hy₁_n (Or.inr h0)
    have hL₁_ne : Submodule.span ℝ ({y₁} : Set E2) ≠ ⊤ := fun h ↦ absurd ((finrank_span_singleton
      hy₁_ne).symm.trans (by rw [h, finrank_top, finrank_euclideanSpace_fin])) (by decide)
    obtain ⟨y₂, hy₂_b, hy₂_n⟩ := hpick _ (Measure.addHaar_submodule volume _ hL₁_ne)
    obtain ⟨K, hK0, hK⟩ := norm_sq_le_two_inner_sq hy₁_ne (fun h ↦ hy₂_n (Or.inr h))
    have hξ₀_L2_lint : ∫⁻ ω, ENNReal.ofReal (‖ξ₀ ω‖ ^ 2) ∂P < ⊤ := by
      refine (lintegral_mono fun ω ↦ (ENNReal.ofReal_le_ofReal (hK (ξ₀ ω))).trans (by
        rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)])).trans_lt ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_add_left (meas_ofReal_ip_sq hξ₀_m y₁)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.mpr
        ⟨lt_top_iff_ne_top.mpr fun h ↦ hy₁_n (Or.inl ⟨h, hy₁_b⟩),
         lt_top_iff_ne_top.mpr fun h ↦ hy₂_n (Or.inl ⟨h, hy₂_b⟩)⟩)
    exact (hξ₀_id.comp (continuous_norm.pow 2).measurable).integrable_iff.mp
      ((lintegral_ofReal_ne_top_iff_integrable (hξ₀_m.norm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).mp hξ₀_L2_lint.ne)
  · intro hξ_L2
    obtain ⟨C_pos, _, hC_pos⟩ := bddAbove_variance_nonneg_of_L2 f hξ_indep hξ_id hξ_L2
    let ξ_neg : (Fin 2 → ℤ) → Ω → E2 := fun x ω ↦ -ξ (-x) ω
    obtain ⟨C_neg, _, hC_neg⟩ := bddAbove_variance_nonneg_of_L2 f (iIndepFun_neg_reindexed hξ_indep)
      (fun x ↦ by simpa [ξ_neg] using identDistrib_neg_reindexed hξ_id x)
      (by simpa [ξ_neg] using hξ_L2)
    refine ⟨max C_pos C_neg, ?_⟩; rintro _ ⟨r, rfl⟩
    rcases le_total 0 r with hr | hr
    · exact (hC_pos r hr).trans (le_max_left _ _)
    · rw [show (fun r ↦ variance (nonStatLinearStat f ξ r) P) r =
          variance (nonStatLinearStat f ξ r) P from rfl, show nonStatLinearStat f ξ r =
          nonStatLinearStat f ξ_neg (-r) from funext fun ω ↦ nonStatLinearStat_neg_eq f ξ ω]
      exact (hC_neg (-r) (neg_nonneg.mpr hr)).trans (le_max_right _ _)

end Papers.arxiv_2503_02627
