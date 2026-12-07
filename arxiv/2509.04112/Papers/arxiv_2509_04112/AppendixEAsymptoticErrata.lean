module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirmohammad Farzaneh, Matteo Zecchin,
   Osvaldo Simeone, "Synthetic Counterfactual Labels for Efficient Conformal Counterfactual
   Inference", arXiv:2509.04112 (v3), https://arxiv.org/abs/2509.04112. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04112.Efficiency

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.Probability.Independence.Conditional

/-!
# Appendix E Asymptotic Counterexample for SP-CCI++

This module formalizes the standard-Lean-axioms counterexample for the unguarded $\varepsilon = 0$
limit in Appendix E, Theorem E.1, Eq. (32) of Farzaneh, Zecchin, and Simeone (`neurips_2026.tex`,
`arXiv:2509.04112v3`):

- `Papers.arxiv_2509_04112.erratum_spcciPPWidening_continuous_counterexample`: exhibits an
  intended-domain continuous outcome model (`Y₁ ~ Unif[0, 1]`) and filter sequence with
  $\delta_m \to 0$, $n_1(m) \to \infty$, and $\log(1/\delta_m)/n_1(m) \to 0$ where
  $\eta \mapsto L_\eta$ is continuous everywhere on $\mathbb{R}$ (so $L_{\eta_1^\star} = \alpha$,
  without a threshold jump), and proves $\neg\,\mathrm{Tendsto}(\lambda m,\, \Pr(\hat{\eta}^{++}
  \le \hat{\eta}(0)))\;\mathrm{atTop}\;(\mathcal{N}\,1)$.
-/

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2509_04112

public section

private noncomputable def unifBoolA : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac false + (1 / 2 : ℝ≥0∞) • Measure.dirac true

private lemma unifBoolA_univ : unifBoolA Set.univ = 1 := by
  simp only [unifBoolA, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private instance instIsProbabilityMeasureUnifBoolA : IsProbabilityMeasure unifBoolA :=
  ⟨unifBoolA_univ⟩

private lemma unifBoolA_singleton (b : Bool) : unifBoolA {b} = (1 / 2 : ℝ≥0∞) := by
  cases b <;> simp [unifBoolA]

private lemma condExp_fst_true_of_le_comap_sndA {β : Type*} [MeasurableSpace β]
    {ν : Measure β} [IsProbabilityMeasure ν] {m : MeasurableSpace (Bool × β)}
    (hm : m ≤ MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance) :
    (unifBoolA.prod ν)[{ω : Bool × β | ω.1 = true}.indicator (fun _ ↦ (1 : ℝ)) | m] =ᵐ[
      unifBoolA.prod ν] (fun _ ↦ (1 / 2 : ℝ)) := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq
    (hm.trans measurable_snd.comap_le)
    ((integrable_const (1 : ℝ)).indicator (measurable_fst (MeasurableSet.singleton true)))
    (fun s _ _ ↦ integrableOn_const (measure_ne_top _ _))
    (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rcases hm s hs with ⟨t, ht, rfl⟩
  have hpre : (Prod.snd : Bool × β → β) ⁻¹' t = (Set.univ : Set Bool) ×ˢ t := by
    ext ⟨a, b⟩; simp
  have hint_eq : (Set.univ : Set Bool) ×ˢ t ∩ (Prod.fst : Bool × β → Bool) ⁻¹' {true} =
      ({true} : Set Bool) ×ˢ t := by
    ext ⟨a, b⟩; simp [and_comm]
  rw [hpre, setIntegral_const,
    setIntegral_indicator (measurable_fst (MeasurableSet.singleton true)), hint_eq,
    setIntegral_const]
  simp only [smul_eq_mul, mul_one, measureReal_def, Measure.prod_prod, unifBoolA_univ,
    unifBoolA_singleton, one_mul, one_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  ring

private lemma measurableSet_comap_bool_casesA {Ω : Type*} (A : Ω → Bool) {s : Set Ω}
    (hs : MeasurableSet[MeasurableSpace.comap A inferInstance] s) :
    s = ∅ ∨ s = Set.univ ∨ s = {ω | A ω = true} ∨ s = {ω | A ω = false} := by
  rcases hs with ⟨t, _, rfl⟩
  by_cases ht : true ∈ t <;> by_cases hf : false ∈ t
  · right; left; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · right; right; left; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · right; right; right; ext ω; cases h : A ω <;> simp [h, ht, hf]
  · left; ext ω; cases h : A ω <;> simp [h, ht, hf]

private lemma condIndep_comap_bool_of_condExp_eqA {Ω : Type*} {mC mM mΩ : MeasurableSpace Ω}
    [StandardBorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {A : Ω → Bool}
    (hA : Measurable A) (hmC : mC ≤ mΩ) (hmM : mM ≤ mΩ)
    (hEq : μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mM ⊔ mC] =ᵐ[μ]
      μ[{ω | A ω = true}.indicator (fun _ ↦ (1 : ℝ)) | mC]) :
    CondIndep mC (MeasurableSpace.comap A inferInstance) mM hmC μ := by
  refine CondIndep.symm (TauCeti.Probability.condIndep_of_indicator_condExp_eq
    hmM hmC hA.comap_le fun s hs ↦ ?_)
  rcases measurableSet_comap_bool_casesA A hs with rfl | rfl | rfl | rfl
  · simp
  · have hu₁ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | mM ⊔ mC] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const (sup_le hmM hmC) (1 : ℝ)
    have hu₂ : μ[Set.univ.indicator (fun _ ↦ (1 : ℝ)) | mC] = fun _ ↦ (1 : ℝ) := by
      simpa using condExp_const hmC (1 : ℝ)
    rw [hu₁, hu₂]
  · exact hEq
  · refine (condExp_indicator_false_ae_eq_one_sub_propensityScore (sup_le hmM hmC) hA).trans ?_
    refine EventuallyEq.trans ?_
      (condExp_indicator_false_ae_eq_one_sub_propensityScore hmC hA).symm
    rw [propensityScore_def, propensityScore_def]
    exact EventuallyEq.sub EventuallyEq.rfl hEq

private lemma condIndep_const_X_of_prodA {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [StandardBorelSpace (Bool × β)] [MeasurableSpace γ]
    {ν : Measure β} [IsProbabilityMeasure ν] {X : Bool × β → α} (hX_const : ∃ c, ∀ ω, X ω = c)
    {Z : β → γ} (hZ : Measurable Z) :
    CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap (Prod.fst : Bool × β → Bool) inferInstance)
      (MeasurableSpace.comap (Z ∘ Prod.snd : Bool × β → γ) inferInstance)
      (by rcases hX_const with ⟨c, hc⟩
          have : X = fun _ ↦ c := funext hc
          rw [this]; exact measurable_const.comap_le)
      (unifBoolA.prod ν) := by
  rcases hX_const with ⟨c, hc⟩
  have hmX : MeasurableSpace.comap X inferInstance = ⊥ := by
    refine le_bot_iff.mp fun s ⟨t, _, hs⟩ ↦ ?_
    rw [← hs]
    by_cases hct : c ∈ t
    · have hEq : X ⁻¹' t = Set.univ := by ext ω; simp [hc ω, hct]
      rw [hEq]; exact @MeasurableSet.univ _ ⊥
    · have hEq : X ⁻¹' t = ∅ := by ext ω; simp [hc ω, hct]
      rw [hEq]; exact @MeasurableSet.empty _ ⊥
  have hmX_le : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance := by
    rw [hmX]; exact bot_le
  have hmZ : MeasurableSpace.comap (Z ∘ Prod.snd : Bool × β → γ) inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance := by
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hZ.comap_le
  have hm_sup : MeasurableSpace.comap (Z ∘ Prod.snd : Bool × β → γ) inferInstance ⊔
      MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (Prod.snd : Bool × β → β) inferInstance :=
    sup_le hmZ hmX_le
  exact condIndep_comap_bool_of_condExp_eqA measurable_fst
    (hmX_le.trans measurable_snd.comap_le) ((hZ.comp measurable_snd).comap_le)
    ((condExp_fst_true_of_le_comap_sndA hm_sup).trans
      (condExp_fst_true_of_le_comap_sndA hmX_le).symm)

private lemma groupMember_eq_of_one {n r : ℕ} (hr : r = groupSize n n)
    (h1 : r = 1) (i : Fin n) (k : Fin r) : groupMember hr i k = i := by
  have hval : (groupMember hr i k).1 = r * i.1 + k.1 := rfl
  have hk0 : k.1 = 0 := Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt h1)
  exact Fin.ext (by rw [hval, hk0, add_zero, h1, one_mul])

private noncomputable def nuUnif : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

private lemma nuUnif_univ : nuUnif Set.univ = 1 := by
  rw [nuUnif, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

private instance instIsProbabilityMeasureNuUnif : IsProbabilityMeasure nuUnif :=
  ⟨nuUnif_univ⟩

private lemma nuUnif_singleton (x : ℝ) : nuUnif {x} = 0 := by
  rw [nuUnif, Measure.restrict_apply (MeasurableSet.singleton x)]
  exact measure_mono_null Set.inter_subset_left Real.volume_singleton

private abbrev ContSpace : Type := Bool × ℝ × Bool

private noncomputable def contMeasure : Measure ContSpace :=
  unifBoolA.prod (nuUnif.prod unifBoolA)

private instance instIsProbabilityMeasureContMeasure : IsProbabilityMeasure contMeasure := by
  dsimp only [contMeasure]; infer_instance

private def flipCont (ω : ContSpace) : ContSpace :=
  (ω.1, ω.2.1, !ω.2.2)

private lemma measurable_flipCont : Measurable flipCont :=
  measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (Measurable.of_discrete.comp (measurable_snd.comp measurable_snd)))

private lemma measurePreserving_flipBool :
    MeasurePreserving (fun b : Bool ↦ !b) unifBoolA unifBoolA :=
  ⟨Measurable.of_discrete, by
    refine Measure.ext_iff_singleton.mpr fun b ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (MeasurableSet.singleton b)]
    cases b
    · have : (fun x : Bool ↦ !x) ⁻¹' {false} = {true} := by ext x; cases x <;> simp
      rw [this, unifBoolA_singleton, unifBoolA_singleton]
    · have : (fun x : Bool ↦ !x) ⁻¹' {true} = {false} := by ext x; cases x <;> simp
      rw [this, unifBoolA_singleton, unifBoolA_singleton]⟩

private lemma measurePreserving_flipCont : MeasurePreserving flipCont contMeasure contMeasure := by
  have h1 : MeasurePreserving (Prod.map (id : ℝ → ℝ) (fun b : Bool ↦ !b))
      (nuUnif.prod unifBoolA) (nuUnif.prod unifBoolA) :=
    (MeasurePreserving.id nuUnif).prod measurePreserving_flipBool
  have h2 := (MeasurePreserving.id unifBoolA).prod h1
  rw [show flipCont = Prod.map id (Prod.map id fun b ↦ !b) from rfl, contMeasure]
  exact h2

private lemma exp_add_exp_neg_two_lt_two {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 4) :
    Real.exp t + Real.exp (-(2 * t)) < 2 := by
  have h1 : 1 - t < Real.exp (-t) := by
    have h := Real.add_one_lt_exp (by linarith : (-t) ≠ 0)
    linarith
  have hexp_t : Real.exp t < (1 - t)⁻¹ := by
    have hneg : Real.exp t = (Real.exp (-t))⁻¹ := by rw [Real.exp_neg, inv_inv]
    rw [hneg]
    exact inv_strictAnti₀ (by linarith) h1
  have h2 : 1 + 2 * t + 2 * t ^ 2 ≤ Real.exp (2 * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ 2 * t) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    linarith
  have hexp_neg2 : Real.exp (-(2 * t)) ≤ (1 + 2 * t + 2 * t ^ 2)⁻¹ := by
    rw [Real.exp_neg]
    exact inv_anti₀ (by nlinarith) h2
  have hnum_pos : 0 < t * (1 - 2 * t - 4 * t ^ 2) := by
    have hpoly : 0 < 1 - 2 * t - 4 * t ^ 2 := by nlinarith
    exact mul_pos ht0 hpoly
  have hden_pos : 0 < (1 - t) * (1 + 2 * t + 2 * t ^ 2) := by nlinarith
  have hdiff : (1 - t)⁻¹ + (1 + 2 * t + 2 * t ^ 2)⁻¹ < 2 := by
    rw [← sub_pos]
    have hid : 2 - ((1 - t)⁻¹ + (1 + 2 * t + 2 * t ^ 2)⁻¹) =
        t * (1 - 2 * t - 4 * t ^ 2) / ((1 - t) * (1 + 2 * t + 2 * t ^ 2)) := by
      have hne1 : 1 - t ≠ 0 := by linarith
      have hne2 : 1 + 2 * t + 2 * t ^ 2 ≠ 0 := by nlinarith
      field_simp [hne1, hne2]; ring
    rw [hid]
    exact div_pos hnum_pos hden_pos
  linarith

private lemma tendsto_log_add_two_div_add_one :
    Tendsto (fun m : ℕ ↦ Real.log ((m : ℝ) + 2) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h3 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have heq : ∀ m : ℕ, ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := fun m ↦ by
      have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      field_simp [hpos.ne']; ring
    simp_rw [heq]
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0))
  have hprod := (h1.comp h2).mul h3
  rw [zero_mul] at hprod
  refine hprod.congr fun m ↦ ?_
  have hpos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  simp only [Function.comp_apply]
  field_simp [hpos.ne']

private lemma contMeasure_A_true : contMeasure {ω | ω.1 = true} = (1 / 2 : ℝ≥0∞) := by
  have hset : {ω : ContSpace | ω.1 = true} = {true} ×ˢ (Set.univ : Set (ℝ × Bool)) := by
    ext ⟨a, b, c⟩; simp
  rw [contMeasure, hset, Measure.prod_prod, unifBoolA_singleton true, measure_univ, mul_one]

private lemma contMeasure_A_false : contMeasure {ω | ω.1 = false} = (1 / 2 : ℝ≥0∞) := by
  have hset : {ω : ContSpace | ω.1 = false} = {false} ×ˢ (Set.univ : Set (ℝ × Bool)) := by
    ext ⟨a, b, c⟩; simp
  rw [contMeasure, hset, Measure.prod_prod, unifBoolA_singleton false, measure_univ, mul_one]

private noncomputable def contμ₁ : Measure ContSpace :=
  (contMeasure {ω | ω.1 = true})⁻¹ • contMeasure.restrict {ω | ω.1 = true}

private noncomputable def contμ₀ : Measure ContSpace :=
  (contMeasure {ω | ω.1 = false})⁻¹ • contMeasure.restrict {ω | ω.1 = false}

private instance instIsProbabilityMeasureContμ₁ : IsProbabilityMeasure contμ₁ := by
  constructor
  rw [contμ₁, smul_apply, Measure.restrict_apply_univ, contMeasure_A_true, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private instance instIsProbabilityMeasureContμ₀ : IsProbabilityMeasure contμ₀ := by
  constructor
  rw [contμ₀, smul_apply, Measure.restrict_apply_univ, contMeasure_A_false, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private noncomputable def contProd (n : ℕ) : Measure (Fin n → ContSpace × ContSpace) :=
  Measure.pi (fun _ ↦ contμ₁.prod contμ₀)

private instance instIsProbabilityMeasureContProd (n : ℕ) : IsProbabilityMeasure (contProd n) := by
  dsimp only [contProd]; infer_instance

private def contDiff (n : ℕ) (i : Fin n) (ω' : Fin n → ContSpace × ContSpace) : ℝ :=
  (if (ω' i).2.2.2 then (1 : ℝ) else 0) - (if (ω' i).1.2.2 then (1 : ℝ) else 0)

private def contSum (n : ℕ) (ω' : Fin n → ContSpace × ContSpace) : ℝ :=
  ∑ i : Fin n, contDiff n i ω'

private lemma measurable_contDiff (n : ℕ) (i : Fin n) : Measurable (contDiff n i) := by
  have h1 : Measurable (fun ω' : Fin n → ContSpace × ContSpace ↦ (ω' i).2.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_pi_apply i)))
  have h2 : Measurable (fun ω' : Fin n → ContSpace × ContSpace ↦ (ω' i).1.2.2) :=
    measurable_snd.comp (measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i)))
  exact (measurable_const.ite (measurableSet_eq_fun h1 measurable_const) measurable_const).sub
    (measurable_const.ite (measurableSet_eq_fun h2 measurable_const) measurable_const)

private lemma measurable_contSum (n : ℕ) : Measurable (contSum n) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_contDiff n i

private lemma integral_comp_measurePreserving {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → α} (hmp : MeasurePreserving f μ μ)
    {g : α → ℝ} (hg : Measurable g) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂μ :=
  (integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable).symm.trans (by rw [hmp.map_eq])

private lemma prob_contSum_ge_three (n : ℕ) (hn : 36 ≤ n) :
    (1 / 96 : ℝ) ≤ (contProd n).real {ω' | 3 ≤ contSum n ω'} := by
  let flipPair : ContSpace × ContSpace → ContSpace × ContSpace :=
    fun p ↦ (flipCont p.1, flipCont p.2)
  have hmp_b : ∀ b : Bool, MeasurePreserving flipCont
      ((contMeasure {ω | ω.1 = b})⁻¹ • contMeasure.restrict {ω | ω.1 = b})
      ((contMeasure {ω | ω.1 = b})⁻¹ • contMeasure.restrict {ω | ω.1 = b}) := fun b ↦ by
    refine ⟨measurable_flipCont, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply measurable_flipCont hs, smul_apply, smul_apply,
      Measure.restrict_apply (measurable_flipCont hs), Measure.restrict_apply hs]
    have hpre : flipCont ⁻¹' s ∩ {ω : ContSpace | ω.1 = b} =
        flipCont ⁻¹' (s ∩ {ω : ContSpace | ω.1 = b}) := by ext ω; simp [flipCont]
    rw [hpre, ← Measure.map_apply measurable_flipCont
      (hs.inter (measurableSet_eq_fun measurable_fst measurable_const)),
      measurePreserving_flipCont.map_eq]
  have hmp_pair : MeasurePreserving flipPair (contμ₁.prod contμ₀) (contμ₁.prod contμ₀) :=
    (hmp_b true).prod (hmp_b false)
  let flipCoord : Fin n → (Fin n → ContSpace × ContSpace) → (Fin n → ContSpace × ContSpace) :=
    fun k ω' j ↦ (if j = k then flipPair else id) (ω' j)
  have hmp_coord : ∀ k, MeasurePreserving (flipCoord k) (contProd n) (contProd n) := fun k ↦ by
    refine ⟨Measurable.of_eval fun j ↦ ?_, ?_⟩
    · by_cases hjk : j = k
      · subst hjk; simp only [flipCoord, ↓reduceIte]
        exact hmp_pair.measurable.comp (measurable_pi_apply _)
      · simp only [flipCoord, hjk, ↓reduceIte]; exact measurable_pi_apply j
    · dsimp only [contProd]
      refine (Measure.pi_map_pi fun j ↦ ?_).trans ?_
      · by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]; exact hmp_pair.measurable.aemeasurable
        · simp only [hjk, ↓reduceIte]; exact measurable_id.aemeasurable
      · congr 1; funext j; by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte, hmp_pair.map_eq]
        · simp only [hjk, ↓reduceIte, Measure.map_id]
  let flipAll : (Fin n → ContSpace × ContSpace) → (Fin n → ContSpace × ContSpace) :=
    fun ω' j ↦ flipPair (ω' j)
  have hmp_all : MeasurePreserving flipAll (contProd n) (contProd n) := by
    refine ⟨Measurable.of_eval fun j ↦ hmp_pair.measurable.comp (measurable_pi_apply j), ?_⟩
    dsimp only [contProd]
    exact (Measure.pi_map_pi fun _ ↦ hmp_pair.measurable.aemeasurable).trans
      (by simp [hmp_pair.map_eq])
  have hD_flip : ∀ (k i : Fin n) (ω' : Fin n → ContSpace × ContSpace),
      contDiff n i (flipCoord k ω') = if i = k then - contDiff n i ω' else contDiff n i ω' :=
    fun k i ω' ↦ by
      by_cases hik : i = k
      · simp only [contDiff, flipCoord, flipPair, flipCont, hik, ↓reduceIte]
        cases (ω' k).2.2.2 <;> cases (ω' k).1.2.2 <;> norm_num
      · simp only [contDiff, flipCoord, hik, ↓reduceIte]; rfl
  have hS_flip : ∀ ω' : Fin n → ContSpace × ContSpace, contSum n (flipAll ω') = - contSum n ω' :=
    fun ω' ↦ by
      dsimp only [contSum, flipAll, flipPair, flipCont, contDiff]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hb : ∀ b1 b2 : Bool,
          ((if !b2 = true then (1 : ℝ) else 0) - if !b1 = true then 1 else 0) =
          -((if b2 = true then 1 else 0) - if b1 = true then 1 else 0) := by
        rintro (_ | _) (_ | _) <;> norm_num
      exact hb _ _
  have hD_sq_int : ∀ i : Fin n, ∫ ω', contDiff n i ω' ^ 2 ∂(contProd n) = 1 / 2 := fun i ↦ by
    let sqd : ContSpace × ContSpace → ℝ := fun p ↦
      ((if p.2.2.2 then (1 : ℝ) else 0) - (if p.1.2.2 then (1 : ℝ) else 0)) ^ 2
    have hsqd_meas : Measurable sqd := by
      have h1 : Measurable (fun p : ContSpace × ContSpace ↦ p.2.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_snd)
      have h2 : Measurable (fun p : ContSpace × ContSpace ↦ p.1.2.2) :=
        measurable_snd.comp (measurable_snd.comp measurable_fst)
      exact ((measurable_const.ite (measurableSet_eq_fun h1 measurable_const)
          measurable_const).sub
        (measurable_const.ite (measurableSet_eq_fun h2 measurable_const)
          measurable_const)).pow_const 2
    have hcomp : (fun ω' ↦ contDiff n i ω' ^ 2) = fun ω' ↦ sqd (ω' i) := rfl
    have heval_i : Measure.map (fun ω' : Fin n → ContSpace × ContSpace ↦ ω' i) (contProd n) =
        contμ₁.prod contμ₀ :=
      (MeasureTheory.measurePreserving_eval (fun _ : Fin n ↦ contμ₁.prod contμ₀) i).map_eq
    rw [hcomp,
      ← integral_map (measurable_pi_apply i).aemeasurable hsqd_meas.aestronglyMeasurable,
      heval_i]
    have hb_law : ∀ b : Bool, Measure.map (fun ω : ContSpace ↦ ω.2.2)
        ((contMeasure {ω | ω.1 = b})⁻¹ • contMeasure.restrict {ω | ω.1 = b}) = unifBoolA :=
      fun b ↦ by
        refine Measure.ext_iff_singleton.mpr fun c ↦ ?_
        have hm : Measurable (fun ω : ContSpace ↦ ω.2.2) := measurable_snd.comp measurable_snd
        have hAb : contMeasure {ω | ω.1 = b} = (1 / 2 : ℝ≥0∞) := by
          cases b <;> [exact contMeasure_A_false; exact contMeasure_A_true]
        rw [Measure.map_apply hm (MeasurableSet.singleton c), smul_apply,
          Measure.restrict_apply (hm (MeasurableSet.singleton c)), hAb, smul_eq_mul]
        have hinter : (fun ω : ContSpace ↦ ω.2.2) ⁻¹' {c} ∩ {ω : ContSpace | ω.1 = b} =
            {b} ×ˢ ((Set.univ : Set ℝ) ×ˢ {c}) := by ext ⟨a, x, d⟩; simp [and_comm]
        rw [hinter, contMeasure, Measure.prod_prod, Measure.prod_prod, unifBoolA_singleton b,
          nuUnif_univ, one_mul, unifBoolA_singleton c, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
    have hmap_bb : Measure.map (fun p : ContSpace × ContSpace ↦ (p.1.2.2, p.2.2.2))
        (contμ₁.prod contμ₀) = unifBoolA.prod unifBoolA := by
      have hm1 : Measurable (fun ω : ContSpace ↦ ω.2.2) := measurable_snd.comp measurable_snd
      have hfac : (fun p : ContSpace × ContSpace ↦ (p.1.2.2, p.2.2.2)) =
          Prod.map (fun ω : ContSpace ↦ ω.2.2) (fun ω : ContSpace ↦ ω.2.2) := rfl
      rw [hfac, ← Measure.map_prod_map contμ₁ contμ₀ hm1 hm1]
      dsimp only [contμ₁, contμ₀]; rw [hb_law true, hb_law false]
    let sqb : Bool × Bool → ℝ := fun bc ↦
      ((if bc.2 then (1 : ℝ) else 0) - (if bc.1 then (1 : ℝ) else 0)) ^ 2
    have hm_bb : Measurable (fun p : ContSpace × ContSpace ↦ (p.1.2.2, p.2.2.2)) :=
      ((measurable_snd.comp measurable_snd).comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_snd).comp measurable_snd)
    change ∫ p, sqb (p.1.2.2, p.2.2.2) ∂(contμ₁.prod contμ₀) = 1 / 2
    rw [← integral_map hm_bb.aemeasurable (Measurable.of_discrete.aestronglyMeasurable), hmap_bb,
      integral_fintype (f := sqb) Integrable.of_finite, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, measureReal_def]
    simp only [show ∀ a b : Bool, ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} from
      fun a b ↦ by ext ⟨x, y⟩; simp [Prod.ext_iff],
      Measure.prod_prod, unifBoolA_singleton, sqb, smul_eq_mul]
    have h14 : ((1 / 2 : ℝ≥0∞) * (1 / 2)).toReal = 1 / 4 := by norm_num
    rw [h14]; norm_num
  have hD_bdd : ∀ i ω', |contDiff n i ω'| ≤ 1 := fun i ω' ↦ by
    dsimp only [contDiff]
    cases (ω' i).2.2.2 <;> cases (ω' i).1.2.2 <;> norm_num
  have hD_pair_zero : ∀ i j : Fin n, i ≠ j →
      ∫ ω', contDiff n i ω' * contDiff n j ω' ∂(contProd n) = 0 := fun i j hij ↦ by
    have hint_eq := integral_comp_measurePreserving (hmp_coord i)
      ((measurable_contDiff n i).mul (measurable_contDiff n j))
    dsimp only [Pi.mul_apply] at hint_eq
    have hneg : ∫ ω', contDiff n i (flipCoord i ω') * contDiff n j (flipCoord i ω')
        ∂(contProd n) = - ∫ ω', contDiff n i ω' * contDiff n j ω' ∂(contProd n) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only; rw [hD_flip i i ω', hD_flip i j ω']
      simp only [↓reduceIte, hij.symm]; ring
    linarith
  have hS_sq_int : ∫ ω', contSum n ω' ^ 2 ∂(contProd n) = (n : ℝ) / 2 := by
    have hS2 : ∀ ω', contSum n ω' ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, contDiff n i ω' * contDiff n j ω' := fun ω' ↦ by
      dsimp only [contSum]; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    simp_rw [hS2]
    have hint_ij : ∀ i j : Fin n,
        Integrable (fun ω' ↦ contDiff n i ω' * contDiff n j ω') (contProd n) := fun i j ↦
      Integrable.of_bound
        ((measurable_contDiff n i).mul (measurable_contDiff n j)).aestronglyMeasurable
        1 (Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          nlinarith [hD_bdd i ω', hD_bdd j ω',
            abs_nonneg (contDiff n i ω'), abs_nonneg (contDiff n j ω')])
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n, ∫ ω', contDiff n i ω' * contDiff n j ω' ∂(contProd n)) = 1 / 2 := fun i ↦ by
      rw [Finset.sum_eq_single i (fun j _ hji ↦ hD_pair_zero i j hji.symm)
        (fun hi ↦ absurd (Finset.mem_univ i) hi)]
      simpa [sq] using hD_sq_int i
    have hsum : ∀ i : Fin n,
        ∫ ω', (∑ j : Fin n, contDiff n i ω' * contDiff n j ω') ∂(contProd n) =
        ∑ j : Fin n, ∫ ω', contDiff n i ω' * contDiff n j ω' ∂(contProd n) := fun i ↦
      integral_finsetSum _ fun j _ ↦ hint_ij i j
    simp_rw [hsum, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hD_quad_zero : ∀ i₁ i₂ i₃ i₄ : Fin n,
      (∃ k, ([i₁, i₂, i₃, i₄].count k) % 2 = 1) →
      ∫ ω', contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω'
        ∂(contProd n) = 0 := fun i₁ i₂ i₃ i₄ ⟨k, hk⟩ ↦ by
    have hmeas4 : Measurable (fun ω' ↦
        contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω') :=
      (((measurable_contDiff n i₁).mul (measurable_contDiff n i₂)).mul
        (measurable_contDiff n i₃)).mul (measurable_contDiff n i₄)
    have hint_eq := integral_comp_measurePreserving (hmp_coord k) hmeas4
    have hsign : (if i₁ = k then (-1 : ℝ) else 1) * (if i₂ = k then (-1 : ℝ) else 1) *
        (if i₃ = k then (-1 : ℝ) else 1) * (if i₄ = k then (-1 : ℝ) else 1) = -1 := by
      by_cases h1 : i₁ = k <;> by_cases h2 : i₂ = k <;>
        by_cases h3 : i₃ = k <;> by_cases h4 : i₄ = k <;>
        simp only [h1, h2, h3, h4, List.count_cons, List.count_nil, beq_iff_eq,
          ↓reduceIte] at hk ⊢ <;>
        first | omega | norm_num
    have hneg : ∫ ω', contDiff n i₁ (flipCoord k ω') * contDiff n i₂ (flipCoord k ω') *
        contDiff n i₃ (flipCoord k ω') * contDiff n i₄ (flipCoord k ω') ∂(contProd n) =
        - ∫ ω', contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω'
          ∂(contProd n) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
      dsimp only
      have hfac : contDiff n i₁ (flipCoord k ω') * contDiff n i₂ (flipCoord k ω') *
          contDiff n i₃ (flipCoord k ω') * contDiff n i₄ (flipCoord k ω') =
          ((if i₁ = k then (-1 : ℝ) else 1) * (if i₂ = k then (-1 : ℝ) else 1) *
            (if i₃ = k then (-1 : ℝ) else 1) * (if i₄ = k then (-1 : ℝ) else 1)) *
          (contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω') := by
        simp only [hD_flip k]; split_ifs <;> ring
      rw [hfac, hsign, neg_one_mul]
    linarith
  have hD_quad_bdd : ∀ (i₁ i₂ i₃ i₄ : Fin n) ω',
      |contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω'| ≤ 1 :=
    fun i₁ i₂ i₃ i₄ ω' ↦ by
      have h12 : |contDiff n i₁ ω' * contDiff n i₂ ω'| ≤ 1 := by
        rw [abs_mul]
        nlinarith [hD_bdd i₁ ω', hD_bdd i₂ ω',
          abs_nonneg (contDiff n i₁ ω'), abs_nonneg (contDiff n i₂ ω')]
      have h34 : |contDiff n i₃ ω' * contDiff n i₄ ω'| ≤ 1 := by
        rw [abs_mul]
        nlinarith [hD_bdd i₃ ω', hD_bdd i₄ ω',
          abs_nonneg (contDiff n i₃ ω'), abs_nonneg (contDiff n i₄ ω')]
      rw [mul_assoc (contDiff n i₁ ω' * contDiff n i₂ ω'), abs_mul]
      nlinarith [h12, h34,
        abs_nonneg (contDiff n i₁ ω' * contDiff n i₂ ω'),
        abs_nonneg (contDiff n i₃ ω' * contDiff n i₄ ω')]
  have hD_quad_le : ∀ i₁ i₂ i₃ i₄ : Fin n,
      ∫ ω', contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω'
        ∂(contProd n) ≤
      if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃) then 1 else 0 := by
    intro i₁ i₂ i₃ i₄
    by_cases hp : (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
    · simp only [hp, ↓reduceIte]
      have hi : Integrable (fun ω' ↦
          contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω') (contProd n) :=
        Integrable.of_bound
          ((((measurable_contDiff n i₁).mul (measurable_contDiff n i₂)).mul
            (measurable_contDiff n i₃)).mul (measurable_contDiff n i₄)).aestronglyMeasurable
          1 (Eventually.of_forall fun ω' ↦ by
            simpa [Real.norm_eq_abs] using hD_quad_bdd i₁ i₂ i₃ i₄ ω')
      exact (integral_mono hi (integrable_const 1) fun ω' ↦
        (abs_le.mp (hD_quad_bdd i₁ i₂ i₃ i₄ ω')).2).trans_eq (by simp)
    · simp only [hp, ↓reduceIte]
      have hcount : ∀ k : Fin n, [i₁, i₂, i₃, i₄].count k =
          (if i₁ = k then 1 else 0) + (if i₂ = k then 1 else 0) +
          (if i₃ = k then 1 else 0) + (if i₄ = k then 1 else 0) := fun k ↦ by
        simp only [List.count_cons, List.count_nil, beq_iff_eq]; omega
      have hodd : ∃ k, ([i₁, i₂, i₃, i₄].count k) % 2 = 1 := by
        by_contra hall
        push Not at hall
        have heven : ∀ k, ([i₁, i₂, i₃, i₄].count k) % 2 = 0 := fun k ↦ by
          have := hall k; omega
        by_cases h12 : i₁ = i₂
        · subst h12
          have h34 : i₃ = i₄ := by
            by_contra hne; have hk := heven i₃; rw [hcount] at hk
            split_ifs at hk <;> simp_all
          exact hp (Or.inl ⟨rfl, h34⟩)
        · by_cases h13 : i₁ = i₃
          · subst h13
            have h24 : i₂ = i₄ := by
              by_contra hne; have hk := heven i₂; rw [hcount] at hk
              split_ifs at hk <;> simp_all
            exact hp (Or.inr (Or.inl ⟨rfl, h24⟩))
          · by_cases h14 : i₁ = i₄
            · subst h14
              have h23 : i₂ = i₃ := by
                by_contra hne; have hk := heven i₂; rw [hcount] at hk
                split_ifs at hk <;> simp_all
              exact hp (Or.inr (Or.inr ⟨rfl, h23⟩))
            · have hk := heven i₁; rw [hcount] at hk
              split_ifs at hk <;> simp_all
      exact (hD_quad_zero i₁ i₂ i₃ i₄ hodd).le
  have hS_four_int : ∫ ω', contSum n ω' ^ 4 ∂(contProd n) ≤ 3 * (n : ℝ) ^ 2 := by
    have hS4 : ∀ ω', contSum n ω' ^ 4 =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
          contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω' := fun ω' ↦
      (show ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
          contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω' =
          contSum n ω' ^ 4 from by
        dsimp only [contSum]; simp only [← Finset.mul_sum, ← Finset.sum_mul]; ring).symm
    have hint_quad : ∀ i₁ i₂ i₃ i₄ : Fin n,
        Integrable (fun ω' ↦
          contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω')
          (contProd n) :=
      fun i₁ i₂ i₃ i₄ ↦ Integrable.of_bound
        ((((measurable_contDiff n i₁).mul (measurable_contDiff n i₂)).mul
          (measurable_contDiff n i₃)).mul (measurable_contDiff n i₄)).aestronglyMeasurable
        1 (Eventually.of_forall fun ω' ↦ by
          simpa [Real.norm_eq_abs] using hD_quad_bdd i₁ i₂ i₃ i₄ ω')
    simp_rw [hS4]
    rw [integral_finsetSum _ fun i₁ _ ↦ integrable_finsetSum _ fun i₂ _ ↦
      integrable_finsetSum _ fun i₃ _ ↦ integrable_finsetSum _ fun i₄ _ ↦
      hint_quad i₁ i₂ i₃ i₄]
    have hsum_push : ∑ i₁ : Fin n, ∫ ω', (∑ i₂ : Fin n, ∑ i₃ : Fin n,
        ∑ i₄ : Fin n, contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω')
        ∂(contProd n) =
        ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
          ∫ ω', contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω'
            ∂(contProd n) := by
      refine Finset.sum_congr rfl fun i₁ _ ↦
        (integral_finsetSum _ fun i₂ _ ↦ integrable_finsetSum _ fun i₃ _ ↦
          integrable_finsetSum _ fun i₄ _ ↦ hint_quad i₁ i₂ i₃ i₄).trans
          (Finset.sum_congr rfl fun i₂ _ ↦
            (integral_finsetSum _ fun i₃ _ ↦ integrable_finsetSum _ fun i₄ _ ↦
              hint_quad i₁ i₂ i₃ i₄).trans
              (Finset.sum_congr rfl fun i₃ _ ↦ integral_finsetSum _ fun i₄ _ ↦
                hint_quad i₁ i₂ i₃ i₄))
    rw [hsum_push]
    calc ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
          ∫ ω', contDiff n i₁ ω' * contDiff n i₂ ω' * contDiff n i₃ ω' * contDiff n i₄ ω'
            ∂(contProd n)
        ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
            if (i₁ = i₂ ∧ i₃ = i₄) ∨ (i₁ = i₃ ∧ i₂ = i₄) ∨ (i₁ = i₄ ∧ i₂ = i₃)
            then (1 : ℝ) else 0 :=
          Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
            Finset.sum_le_sum fun i₃ _ ↦ Finset.sum_le_sum fun i₄ _ ↦
              hD_quad_le i₁ i₂ i₃ i₄
      _ ≤ ∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
            ((if i₁ = i₂ ∧ i₃ = i₄ then (1 : ℝ) else 0) +
              (if i₁ = i₃ ∧ i₂ = i₄ then 1 else 0) +
              (if i₁ = i₄ ∧ i₂ = i₃ then 1 else 0)) := by
          have h3ite : ∀ (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R],
              (if P ∨ Q ∨ R then (1 : ℝ) else 0) ≤
                (if P then 1 else 0) + (if Q then 1 else 0) + (if R then 1 else 0) :=
            fun P Q R _ _ _ ↦ by
              by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;>
                simp [hP, hQ, hR]
          exact Finset.sum_le_sum fun i₁ _ ↦ Finset.sum_le_sum fun i₂ _ ↦
            Finset.sum_le_sum fun i₃ _ ↦ Finset.sum_le_sum fun i₄ _ ↦ h3ite _ _ _
      _ = 3 * (n : ℝ) ^ 2 := by
          simp only [Finset.sum_add_distrib, ite_and]
          have s1 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
              if i₁ = i₂ then if i₃ = i₄ then (1 : ℝ) else 0 else 0) = (n : ℝ) ^ 2 := by
            simp [sq]
          have s2 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
              if i₁ = i₃ then if i₂ = i₄ then (1 : ℝ) else 0 else 0) = (n : ℝ) ^ 2 := by
            have hinner : ∀ i₁ i₂ i₃ : Fin n, (∑ i₄ : Fin n,
                if i₁ = i₃ then if i₂ = i₄ then (1 : ℝ) else 0 else 0) =
                if i₁ = i₃ then (1 : ℝ) else 0 := fun i₁ i₂ i₃ ↦ by
              by_cases h : i₁ = i₃ <;> simp [h]
            simp_rw [hinner]; simp [sq]
          have s3 : (∑ i₁ : Fin n, ∑ i₂ : Fin n, ∑ i₃ : Fin n, ∑ i₄ : Fin n,
              if i₁ = i₄ then if i₂ = i₃ then (1 : ℝ) else 0 else 0) = (n : ℝ) ^ 2 := by
            have hinner : ∀ i₁ i₂ i₃ : Fin n, (∑ i₄ : Fin n,
                if i₁ = i₄ then if i₂ = i₃ then (1 : ℝ) else 0 else 0) =
                if i₂ = i₃ then 1 else 0 := fun i₁ i₂ i₃ ↦ by
              simp [Finset.mem_univ]
            simp_rw [hinner]; simp [sq]
          rw [s1, s2, s3]; ring
  let Aset : Set (Fin n → ContSpace × ContSpace) := {ω' | 9 ≤ contSum n ω' ^ 2}
  have hS_meas : Measurable (contSum n) := measurable_contSum n
  have hA_meas : MeasurableSet Aset := measurableSet_le measurable_const (hS_meas.pow_const 2)
  have hS_bdd : ∀ ω', |contSum n ω'| ≤ (n : ℝ) := fun ω' ↦
    (Finset.abs_sum_le_sum_abs _ _).trans
      (by simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hD_bdd i ω')
  have hS2_int : Integrable (fun ω' ↦ contSum n ω' ^ 2) (contProd n) :=
    Integrable.of_bound (hS_meas.pow_const 2).aestronglyMeasurable ((n : ℝ) ^ 2)
      (Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω') 2)
  have hS4_int : Integrable (fun ω' ↦ contSum n ω' ^ 4) (contProd n) :=
    Integrable.of_bound (hS_meas.pow_const 4).aestronglyMeasurable ((n : ℝ) ^ 4)
      (Eventually.of_forall fun ω' ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),
          show contSum n ω' ^ 4 = (|contSum n ω'|) ^ 4 from by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) (hS_bdd ω') 4)
  have hAc_bound : ∫ ω' in Asetᶜ, contSum n ω' ^ 2 ∂(contProd n) ≤ 9 := by
    have hm := setIntegral_mono_on hS2_int.integrableOn (integrable_const (9 : ℝ)).integrableOn
      hA_meas.compl fun ω' hω' ↦ by
        simp only [Aset, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω'; exact hω'.le
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hm
    exact hm.trans (by nlinarith [measureReal_le_one (μ := contProd n) (s := Asetᶜ)])
  have hA_S2_ge : (n : ℝ) / 4 ≤
      ∫ ω', Aset.indicator (fun _ ↦ (1 : ℝ)) ω' * contSum n ω' ^ 2 ∂(contProd n) := by
    have hsplit := integral_add_compl hA_meas hS2_int
    have h1 : (n : ℝ) / 4 ≤ ∫ ω' in Aset, contSum n ω' ^ 2 ∂(contProd n) := by
      have hn36 : (36 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [hS_sq_int, hAc_bound, hsplit]
    rw [← integral_indicator hA_meas] at h1
    refine h1.trans_eq (integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_))
    by_cases h : ω' ∈ Aset <;> simp [h]
  have hPA_ge : (1 / 48 : ℝ) ≤ (contProd n).real Aset := by
    let c : ℝ := 12 * (n : ℝ)
    let indA : (Fin n → ContSpace × ContSpace) → ℝ := Aset.indicator (fun _ ↦ (1 : ℝ))
    have hindA_int : Integrable indA (contProd n) := (integrable_const (1 : ℝ)).indicator hA_meas
    have hindA2_int : Integrable (fun ω' ↦ indA ω' * contSum n ω' ^ 2) (contProd n) :=
      (hS2_int.indicator hA_meas).congr (Eventually.of_forall fun ω' ↦ by
        by_cases h : ω' ∈ Aset <;> simp [indA, h])
    have hnonneg : 0 ≤ ∫ ω', (c * indA ω' - contSum n ω' ^ 2) ^ 2 ∂(contProd n) :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∀ ω', (c * indA ω' - contSum n ω' ^ 2) ^ 2 =
        c ^ 2 * indA ω' - 2 * c * (indA ω' * contSum n ω' ^ 2) + contSum n ω' ^ 4 := fun ω' ↦ by
      by_cases h : ω' ∈ Aset <;> simp [indA, h] <;> ring
    have hint_expand : ∫ ω', (c * indA ω' - contSum n ω' ^ 2) ^ 2 ∂(contProd n) =
        c ^ 2 * (contProd n).real Aset -
          2 * c * ∫ ω', indA ω' * contSum n ω' ^ 2 ∂(contProd n) +
          ∫ ω', contSum n ω' ^ 4 ∂(contProd n) := by
      have hsub1 : Integrable (fun ω' ↦ c ^ 2 * indA ω' - 2 * c * (indA ω' * contSum n ω' ^ 2))
          (contProd n) := (hindA_int.const_mul (c ^ 2)).sub (hindA2_int.const_mul (2 * c))
      simp_rw [hexp]
      rw [integral_add hsub1 hS4_int,
        integral_sub (hindA_int.const_mul (c ^ 2)) (hindA2_int.const_mul (2 * c)),
        integral_const_mul, integral_const_mul,
        show ∫ ω', indA ω' ∂(contProd n) = (contProd n).real Aset from by
          rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_one]]
    have hmul : 2 * c * ((n : ℝ) / 4) ≤ 2 * c * ∫ ω', indA ω' * contSum n ω' ^ 2 ∂(contProd n) :=
      mul_le_mul_of_nonneg_left hA_S2_ge (by positivity)
    have hpos_n : (0 : ℝ) < (n : ℝ) := by positivity
    have hquad : 3 * (n : ℝ) ^ 2 ≤ c ^ 2 * (contProd n).real Aset := by
      have heq : 2 * c * ((n : ℝ) / 4) - 3 * (n : ℝ) ^ 2 = 3 * (n : ℝ) ^ 2 := by dsimp [c]; ring
      linarith [hnonneg, hint_expand, hmul, hS_four_int, heq]
    have hdiv : 3 * (n : ℝ) ^ 2 / c ^ 2 = 1 / 48 := by dsimp [c]; field_simp [hpos_n.ne']; norm_num
    rw [← hdiv, div_le_iff₀ (by dsimp [c]; positivity)]
    linarith
  have hsymm_eq : (contProd n).real {ω' | 3 ≤ contSum n ω'} =
      (contProd n).real {ω' | contSum n ω' ≤ -3} := by
    have hpre : {ω' | 3 ≤ contSum n ω'} = flipAll ⁻¹' {ω' | contSum n ω' ≤ -3} := by
      ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_preimage, hS_flip ω']
      constructor <;> intro h <;> linarith
    rw [measureReal_def, measureReal_def, hpre,
      ← Measure.map_apply hmp_all.measurable (measurableSet_le hS_meas measurable_const),
      hmp_all.map_eq]
  have hA_sub : Aset ⊆ {ω' | 3 ≤ contSum n ω'} ∪ {ω' | contSum n ω' ≤ -3} := fun ω' hω' ↦ by
    simp only [Aset, Set.mem_ofPred_eq] at hω'
    have h3 : (3 : ℝ) ≤ |contSum n ω'| := by
      nlinarith [sq_abs (contSum n ω'), abs_nonneg (contSum n ω')]
    rcases le_abs.mp h3 with h | h
    · exact Or.inl h
    · exact Or.inr (by change contSum n ω' ≤ -3; linarith)
  have hsum_le : (contProd n).real Aset ≤
      (contProd n).real {ω' | 3 ≤ contSum n ω'} + (contProd n).real {ω' | contSum n ω' ≤ -3} :=
    (measureReal_mono hA_sub).trans (measureReal_union_le _ _)
  linarith

/-- Counterexample showing that when $L_\eta$ is continuous at $\eta_1^\star$ (so the threshold
jump condition $L_{\eta_1^\star} < \alpha$ fails), the unguarded $\varepsilon = 0$ assertion
$\Pr(\hat{\eta}^{++} \le \hat{\eta}(0)) \to 1$ of Appendix E, Theorem E.1, Eq. (32) fails even
under all standing hypotheses and $\delta \to 0$, $n_1 \to \infty$, $\log(1/\delta)/n_1 \to 0$. -/
theorem erratum_spcciPPWidening_continuous_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω)
      (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (n₀ n₁ r : ℕ → ℕ) (δ : ℕ → ℝ)
      (X : Ω → Unit) (A : Ω → Bool) (Y₀ Y₁ Yhat₁ : Ω → ℝ) (qLo qHi e : Unit → ℝ)
      (eMin eMax αLevel : ℝ)
      (Ω' : ℕ → Type) (_ : ∀ m, MeasurableSpace (Ω' m)) (P : ∀ m, Measure (Ω' m))
      (_ : ∀ m, IsProbabilityMeasure (P m))
      (X₁ : ∀ m, Fin (n₁ m) → Ω' m → Unit)
      (Y₁s Yhat₁s : ∀ m, Fin (n₁ m) → Ω' m → ℝ)
      (X₀ : ∀ m, Fin (n₀ m) → Ω' m → Unit)
      (Yhat₀s : ∀ m, Fin (n₀ m) → Ω' m → ℝ)
      (Λ : Finset ℝ) (prior : ℝ → ℝ),
      ∃ (hr : ∀ m, r m = groupSize (n₀ m) (n₁ m)) (hX : Measurable X),
        (∀ m i, Measurable (X₁ m i)) ∧ (∀ m i, Measurable (Y₁s m i)) ∧
        (∀ m i, Measurable (Yhat₁s m i)) ∧ (∀ m j, Measurable (X₀ m j)) ∧
        (∀ m j, Measurable (Yhat₀s m j)) ∧
        (∀ m, 0 < n₁ m) ∧ (∀ m, n₁ m ≤ n₀ m) ∧
        Tendsto (fun m ↦ (n₁ m : ℝ)) atTop atTop ∧
        (∀ m, 0 < δ m) ∧ (∀ m, δ m < 1) ∧ Tendsto δ atTop (𝓝 0) ∧
        Tendsto (fun m ↦ Real.log (1 / δ m) / (n₁ m : ℝ)) atTop (𝓝 0) ∧
        Measurable A ∧ Measurable Y₀ ∧ Measurable Y₁ ∧ Measurable Yhat₁ ∧
        Measurable e ∧ Measurable qLo ∧ Measurable qHi ∧
        0 < eMin ∧ eMax < 1 ∧ (∀ x, eMin ≤ e x ∧ e x ≤ eMax) ∧
        0 < αLevel ∧ αLevel < 1 ∧
        propensityScore A (MeasurableSpace.comap X inferInstance) μ =ᵐ[μ] e ∘ X ∧
        IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance) hX.comap_le μ ∧
        CondIndep (MeasurableSpace.comap X inferInstance)
          (MeasurableSpace.comap A inferInstance)
          (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le μ ∧
        (∀ m (i : Fin (n₁ m)),
          Measure.map (fun ω' ↦ (X₁ m i ω', Y₁s m i ω', Yhat₁s m i ω')) (P m) =
            Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
              (ProbabilityTheory.cond μ {ω | A ω = true})) ∧
        (∀ m (j : Fin (n₀ m)),
          Measure.map (fun ω' ↦ (X₀ m j ω', Yhat₀s m j ω')) (P m) =
            Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
              (ProbabilityTheory.cond μ {ω | A ω = false})) ∧
        (∀ m, iIndepFun (calibrationGroup (hr m) (X₁ m) (Y₁s m) (Yhat₁s m) (X₀ m) (Yhat₀s m))
          (P m)) ∧
        (∀ lam ∈ Λ, lam ∈ Set.Icc (0 : ℝ) 1) ∧ (0 : ℝ) ∈ Λ ∧
        (∀ lam ∈ Λ, 0 ≤ prior lam) ∧ 0 < prior 0 ∧ ∑ lam ∈ Λ, prior lam = 1 ∧
        Continuous (expectedMiscoverageLoss μ X Y₁ qLo qHi) ∧
        expectedMiscoverageLoss μ X Y₁ qLo qHi (spcciOracleThreshold μ X Y₁ qLo qHi αLevel) =
          αLevel ∧
        ¬ Tendsto (fun m ↦ (P m).real {ω' |
          spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
            (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
            (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
            (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
            Λ prior (hoeffdingRangeConst eMin eMax) (δ m) αLevel ≤
          spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
            (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
            (fun i' ↦ treatedWeight (μ.real {ω | A ω = true}) e (X₁ m i' ω'))
            (fun j' ↦ controlWeight (μ.real {ω | A ω = false}) e (X₀ m j' ω'))
            (hoeffdingRangeConst eMin eMax) (δ m) αLevel 0}) atTop (𝓝 1) := by
  let n₀ : ℕ → ℕ := fun m ↦ m + 1
  let n₁ : ℕ → ℕ := fun m ↦ m + 1
  let r : ℕ → ℕ := fun _ ↦ 1
  let δ : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  let X : ContSpace → Unit := fun _ ↦ ()
  let A : ContSpace → Bool := Prod.fst
  let Y₀ : ContSpace → ℝ := fun _ ↦ 0
  let Y₁ : ContSpace → ℝ := fun ω ↦ ω.2.1
  let Yhat₁ : ContSpace → ℝ := fun ω ↦ if ω.2.2 then 10 else 0
  let qLo : Unit → ℝ := fun _ ↦ 0
  let qHi : Unit → ℝ := fun _ ↦ 0
  let e : Unit → ℝ := fun _ ↦ 1 / 2
  have hX : Measurable X := measurable_const
  have hA : Measurable A := measurable_fst
  have hY₁_meas : Measurable Y₁ := measurable_fst.comp measurable_snd
  have hYhat₁_meas : Measurable Yhat₁ :=
    (measurable_const.ite (measurable_snd.comp measurable_snd |>
      (measurableSet_eq_fun · measurable_const)) measurable_const)
  have hμA1 : contMeasure {ω | A ω = true} = (1 / 2 : ℝ≥0∞) := by
    have hset : {ω : ContSpace | A ω = true} = {true} ×ˢ (Set.univ : Set (ℝ × Bool)) := by
      ext ⟨a, b, c⟩; simp [A]
    rw [contMeasure, hset, Measure.prod_prod, unifBoolA_singleton true, measure_univ, mul_one]
  have hμA0 : contMeasure {ω | A ω = false} = (1 / 2 : ℝ≥0∞) := by
    have hset : {ω : ContSpace | A ω = false} = {false} ×ˢ (Set.univ : Set (ℝ × Bool)) := by
      ext ⟨a, b, c⟩; simp [A]
    rw [contMeasure, hset, Measure.prod_prod, unifBoolA_singleton false, measure_univ, mul_one]
  let μ₁ : Measure ContSpace := contμ₁
  let μ₀ : Measure ContSpace := contμ₀
  let Ω' : ℕ → Type := fun m ↦ Fin (n₁ m) → ContSpace × ContSpace
  let P : ∀ m, Measure (Ω' m) := fun m ↦ contProd (n₁ m)
  have hprobP : ∀ m, IsProbabilityMeasure (P m) := fun _ ↦ inferInstance
  let X₁ : ∀ m, Fin (n₁ m) → Ω' m → Unit := fun _ _ _ ↦ ()
  let Y₁s : ∀ m, Fin (n₁ m) → Ω' m → ℝ := fun _ i ω' ↦ Y₁ (ω' i).1
  let Yhat₁s : ∀ m, Fin (n₁ m) → Ω' m → ℝ := fun _ i ω' ↦ Yhat₁ (ω' i).1
  let X₀ : ∀ m, Fin (n₀ m) → Ω' m → Unit := fun _ _ _ ↦ ()
  let Yhat₀s : ∀ m, Fin (n₀ m) → Ω' m → ℝ := fun _ j ω' ↦ Yhat₁ (ω' j).2
  have hX₁ : ∀ m i, Measurable (X₁ m i) := fun _ _ ↦ measurable_const
  have hY₁s : ∀ m i, Measurable (Y₁s m i) := fun _ i ↦
    (hY₁_meas.comp measurable_fst).comp (measurable_pi_apply i)
  have hYhat₁s : ∀ m i, Measurable (Yhat₁s m i) := fun _ i ↦
    (hYhat₁_meas.comp measurable_fst).comp (measurable_pi_apply i)
  have hX₀ : ∀ m j, Measurable (X₀ m j) := fun _ _ ↦ measurable_const
  have hYhat₀s : ∀ m j, Measurable (Yhat₀s m j) := fun _ j ↦
    (hYhat₁_meas.comp measurable_snd).comp (measurable_pi_apply j)
  have hr : ∀ m, r m = groupSize (n₀ m) (n₁ m) := fun m ↦ by
    dsimp only [r, n₀, n₁]; rw [groupSize_def]; exact (Nat.div_self (Nat.succ_pos m)).symm
  have hprop : propensityScore A (MeasurableSpace.comap X inferInstance) contMeasure =ᵐ[contMeasure]
      e ∘ X := by
    have hmX : MeasurableSpace.comap X inferInstance = ⊥ := by
      refine le_bot_iff.mp fun s ⟨t, _, hs⟩ ↦ ?_
      rw [← hs]; by_cases h : () ∈ t
      · rw [show X ⁻¹' t = Set.univ from by ext; simp [X, h]]; exact @MeasurableSet.univ _ ⊥
      · rw [show X ⁻¹' t = ∅ from by ext; simp [X, h]]; exact @MeasurableSet.empty _ ⊥
    have hmX_le : MeasurableSpace.comap X inferInstance ≤
        MeasurableSpace.comap (Prod.snd : Bool × ℝ × Bool → ℝ × Bool) inferInstance := by
      rw [hmX]; exact bot_le
    rw [propensityScore_def]
    exact (condExp_fst_true_of_le_comap_sndA hmX_le).trans
      (Eventually.of_forall fun _ ↦ by simp [e])
  have hUnc : IsUnconfounded A Y₀ Y₁ (MeasurableSpace.comap X inferInstance)
      hX.comap_le contMeasure := by
    refine isUnconfounded_iff.mpr ?_
    let Z : ℝ × Bool → ℝ × ℝ := fun rb ↦ (0, rb.1)
    have hZ : Measurable Z := measurable_const.prodMk measurable_fst
    exact condIndep_const_X_of_prodA ⟨(), fun _ ↦ rfl⟩ hZ
  have hCI_yhat : CondIndep (MeasurableSpace.comap X inferInstance)
      (MeasurableSpace.comap A inferInstance)
      (MeasurableSpace.comap Yhat₁ inferInstance) hX.comap_le contMeasure := by
    let Z : ℝ × Bool → ℝ := fun rb ↦ if rb.2 then 10 else 0
    have hZ : Measurable Z := measurable_const.ite
      (measurableSet_eq_fun measurable_snd measurable_const) measurable_const
    exact condIndep_const_X_of_prodA ⟨(), fun _ ↦ rfl⟩ hZ
  have heval_map : ∀ m (i : Fin (n₁ m)),
      Measure.map (fun ω' : Ω' m ↦ ω' i) (P m) = μ₁.prod μ₀ := fun m i ↦
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (n₁ m) ↦ μ₁.prod μ₀) i).map_eq
  have hlaw₁ : ∀ m (i : Fin (n₁ m)),
      Measure.map (fun ω' ↦ (X₁ m i ω', Y₁s m i ω', Yhat₁s m i ω')) (P m) =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω))
          (ProbabilityTheory.cond contMeasure {ω | A ω = true}) := fun m i ↦ by
    have hcomp : (fun ω' : Ω' m ↦ (X₁ m i ω', Y₁s m i ω', Yhat₁s m i ω')) =
        ((fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) ∘ Prod.fst) ∘ (fun ω' ↦ ω' i) := rfl
    rw [hcomp, ← Measure.map_map ((hX.prodMk (hY₁_meas.prodMk hYhat₁_meas)).comp measurable_fst)
      (measurable_pi_apply i), heval_map m i]
    have hfst : Measure.map ((fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) ∘ Prod.fst) (μ₁.prod μ₀) =
        Measure.map (fun ω ↦ (X ω, Y₁ ω, Yhat₁ ω)) (Measure.map Prod.fst (μ₁.prod μ₀)) := by
      rw [Measure.map_map (hX.prodMk (hY₁_meas.prodMk hYhat₁_meas)) measurable_fst]
    rw [hfst, Measure.map_fst_prod]; simp only [measure_univ, one_smul]; rfl
  have hlaw₀ : ∀ m (j : Fin (n₀ m)),
      Measure.map (fun ω' ↦ (X₀ m j ω', Yhat₀s m j ω')) (P m) =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω))
          (ProbabilityTheory.cond contMeasure {ω | A ω = false}) := fun m j ↦ by
    have hcomp : (fun ω' : Ω' m ↦ (X₀ m j ω', Yhat₀s m j ω')) =
        ((fun ω ↦ (X ω, Yhat₁ ω)) ∘ Prod.snd) ∘ (fun ω' ↦ ω' j) := rfl
    rw [hcomp, ← Measure.map_map ((hX.prodMk hYhat₁_meas).comp measurable_snd)
      (measurable_pi_apply j), heval_map m j]
    have hsnd : Measure.map ((fun ω ↦ (X ω, Yhat₁ ω)) ∘ Prod.snd) (μ₁.prod μ₀) =
        Measure.map (fun ω ↦ (X ω, Yhat₁ ω)) (Measure.map Prod.snd (μ₁.prod μ₀)) := by
      rw [Measure.map_map (hX.prodMk hYhat₁_meas) measurable_snd]
    rw [hsnd, Measure.map_snd_prod]; simp only [measure_univ, one_smul]; rfl
  have hind : ∀ m, iIndepFun
      (calibrationGroup (hr m) (X₁ m) (Y₁s m) (Yhat₁s m) (X₀ m) (Yhat₀s m)) (P m) := fun m ↦ by
    have hpi : iIndepFun (fun i (ω' : Ω' m) ↦ ω' i) (P m) :=
      iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)
    let g : (ContSpace × ContSpace) → (Unit × ℝ × ℝ) × (Fin (r m) → Unit × ℝ) :=
      fun p ↦ ((X p.1, Y₁ p.1, Yhat₁ p.1), fun _ ↦ (X p.2, Yhat₁ p.2))
    have hg : Measurable g :=
      (hX.prodMk (hY₁_meas.prodMk hYhat₁_meas)).comp measurable_fst |>.prodMk
        (Measurable.of_eval fun _ ↦ (hX.prodMk hYhat₁_meas).comp measurable_snd)
    have hgm : ∀ (i : Fin (n₁ m)) (k : Fin (r m)), groupMember (hr m) i k = i := fun i k ↦
      groupMember_eq_of_one (hr m) rfl i k
    have hcg : calibrationGroup (hr m) (X₁ m) (Y₁s m) (Yhat₁s m) (X₀ m) (Yhat₀s m) =
        fun i ω' ↦ g (ω' i) := by
      funext i ω'
      simp only [calibrationGroup_def, g, X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, hgm]
    exact hcg ▸ hpi.comp (fun _ ↦ g) (fun _ ↦ hg)
  have hY₁_law : Measure.map Y₁ contMeasure = nuUnif := by
    have hcomp : Y₁ = Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map measurable_fst measurable_snd, contMeasure,
      Measure.map_snd_prod, unifBoolA_univ, one_smul, Measure.map_fst_prod,
      unifBoolA_univ, one_smul]
  have hL_eq : ∀ η : ℝ, expectedMiscoverageLoss contMeasure X Y₁ qLo qHi η =
      max 0 (min 1 (1 - η)) := fun η ↦ by
    have hpre : {ω : ContSpace | Y₁ ω ∉ spcciInterval qLo qHi η (X ω)} =
        Y₁ ⁻¹' ({y : ℝ | y ∉ Set.Icc (-η) η}) := by
      ext ω; simp [qLo, qHi, mem_spcciInterval_iff]
    have hms : MeasurableSet ({y : ℝ | y ∉ Set.Icc (-η) η}) :=
      measurableSet_Icc.compl
    have hmeas : MeasurableSet {ω : ContSpace | Y₁ ω ∉ spcciInterval qLo qHi η (X ω)} :=
      hpre ▸ hY₁_meas hms
    rw [expectedMiscoverageLoss_eq_measureReal hmeas, measureReal_def,
      hpre, ← Measure.map_apply hY₁_meas hms, hY₁_law]
    by_cases hη0 : η ≤ 0
    · have hinter : {y : ℝ | y ∉ Set.Icc (-η) η} ∩ Set.Icc (0 : ℝ) 1 =
          if η = 0 then Set.Ioc (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1 := by
        split_ifs with h0
        · subst h0
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc,
            neg_zero, not_and, not_le]
          constructor
          · rintro ⟨hnot, hy0, hy1⟩
            exact ⟨lt_of_le_of_ne hy0 fun heq ↦
              not_le.mpr (hnot (heq ▸ le_rfl)) (heq ▸ le_rfl), hy1⟩
          · rintro ⟨hgt, hy1⟩; exact ⟨fun _ ↦ hgt, hgt.le, hy1⟩
        · ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, not_and, not_le]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ by linarith [lt_of_le_of_ne hη0 h0], h⟩⟩
      rw [nuUnif, Measure.restrict_apply hms, hinter]
      have hvol : (volume (if η = 0 then Set.Ioc (0 : ℝ) 1 else Set.Icc (0 : ℝ) 1)).toReal = 1 := by
        split_ifs <;> simp
      rw [hvol, min_eq_left (by linarith), max_eq_right (by norm_num)]
    · push Not at hη0
      by_cases hη1 : η ≤ 1
      · have hinter : {y : ℝ | y ∉ Set.Icc (-η) η} ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc η 1 := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioc,
            not_and, not_le]
          constructor
          · rintro ⟨hnot, hy0, hy1⟩
            exact ⟨lt_of_not_ge fun hle ↦ not_lt.mpr hle (hnot (by linarith)), hy1⟩
          · rintro ⟨hgt, hy1⟩
            exact ⟨fun _ ↦ hgt, by linarith, hy1⟩
        rw [nuUnif, Measure.restrict_apply hms, hinter, Real.volume_Ioc, ENNReal.toReal_ofReal
          (by linarith), min_eq_right (by linarith), max_eq_right (by linarith)]
      · push Not at hη1
        have hinter : {y : ℝ | y ∉ Set.Icc (-η) η} ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
          ext y; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc,
            Set.mem_empty_iff_false, iff_false]
          intro hnot
          exact hnot.1 ⟨by linarith [hnot.2.1], by linarith [hnot.2.2]⟩
        rw [nuUnif, Measure.restrict_apply hms, hinter, measure_empty, ENNReal.toReal_zero,
          min_eq_right (by linarith), max_eq_left (by linarith)]
  have hL_cont : Continuous (expectedMiscoverageLoss contMeasure X Y₁ qLo qHi) := by
    have hfun : expectedMiscoverageLoss contMeasure X Y₁ qLo qHi = fun η ↦ max 0 (min 1 (1 - η)) :=
      funext hL_eq
    rw [hfun]
    exact continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
  have horacle : spcciOracleThreshold contMeasure X Y₁ qLo qHi (1 / 2) = 1 / 2 := by
    have hset : {η : ℝ | 0 ≤ η ∧ expectedMiscoverageLoss contMeasure X Y₁ qLo qHi η < 1 / 2} =
        Set.Ioi (1 / 2 : ℝ) := by
      ext η; rw [Set.mem_ofPred_eq, Set.mem_Ioi, hL_eq η]
      constructor
      · rintro ⟨_, hlt⟩
        have h1 : 1 - η < 1 / 2 := by
          by_contra hle; push Not at hle
          have : 1 / 2 ≤ max (0 : ℝ) (min 1 (1 - η)) :=
            le_max_of_le_right (le_min (by norm_num) hle)
          linarith
        linarith
      · intro hgt
        refine ⟨by linarith, max_lt (by norm_num) (lt_of_le_of_lt (min_le_right _ _) (by linarith))⟩
    rw [spcciOracleThreshold_def, hset, csInf_Ioi]
  let Λ : Finset ℝ := {0, 1}
  let prior : ℝ → ℝ := fun _ ↦ 1 / 2
  have hΛ01 : (0 : ℝ) ≠ 1 := by norm_num
  have hprior_sum : ∑ lam ∈ Λ, prior lam = 1 := by
    simp [Λ, prior, Finset.sum_pair hΛ01]; norm_num
  have hδ₀ : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hδ₁ : ∀ m, δ m < 1 := fun m ↦ by
    dsimp [δ]; rw [div_lt_one (by positivity)]; linarith
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)).div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlog_lim : Tendsto (fun m ↦ Real.log (1 / δ m) / (n₁ m : ℝ)) atTop (𝓝 0) := by
    refine tendsto_log_add_two_div_add_one.congr fun m ↦ ?_
    dsimp [δ, n₁]; push_cast; rw [one_div_one_div]
  refine ⟨ContSpace, inferInstance, inferInstance, contMeasure, inferInstance,
    n₀, n₁, r, δ, X, A, Y₀, Y₁, Yhat₁, qLo, qHi, e, 1 / 2, 1 / 2, 1 / 2,
    Ω', fun _ ↦ inferInstance, P, hprobP, X₁, Y₁s, Yhat₁s, X₀, Yhat₀s, Λ, prior,
    hr, hX, hX₁, hY₁s, hYhat₁s, hX₀, hYhat₀s,
    fun m ↦ Nat.succ_pos m, fun _ ↦ le_rfl,
    by simpa [n₁] using (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))),
    hδ₀, hδ₁, hδ_lim, hlog_lim,
    hA, measurable_const, hY₁_meas, hYhat₁_meas, measurable_const, measurable_const,
    measurable_const, by norm_num, by norm_num, fun _ ↦ by simp [e],
    by norm_num, by norm_num, hprop, hUnc, hCI_yhat, hlaw₁, hlaw₀, hind,
    fun lam hlam ↦ by
      simp only [Λ, Finset.mem_insert, Finset.mem_singleton] at hlam
      rcases hlam with rfl | rfl <;> norm_num,
    by simp [Λ], fun _ _ ↦ by norm_num, by norm_num, hprior_sum, hL_cont,
    by rw [horacle, hL_eq]; norm_num, ?_⟩
  -- Core contradiction: prove `∀ᶠ m in atTop, (P m).real {Wpp ≤ W₀} ≤ 1 - 1 / 96`
  have hp₁ : contMeasure.real {ω | A ω = true} = 1 / 2 := by
    rw [measureReal_def, hμA1]; simp
  have hp₀ : contMeasure.real {ω | A ω = false} = 1 / 2 := by
    rw [measureReal_def, hμA0]; simp
  let C : ℝ := hoeffdingRangeConst (1 / 2) (1 / 2)
  have hC_pos : 0 < C := by simp [C, hoeffdingRangeConst_def]; norm_num
  have hw_one : ∀ m i ω',
      treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i ω') = 1 := fun _ _ _ ↦ by
    simp [treatedWeight_def, hp₁, e]
  have hw₀_one : ∀ m j ω',
      controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j ω') = 1 := fun _ _ _ ↦ by
    simp [controlWeight_def, hp₀, e]; norm_num
  -- Unpack eventually large `m` (`36 ≤ m + 1`, `hoeffdingRadius ≤ 1 / 4`, `0 < tTilt ≤ 1 / 4`)
  have hrad_lim : Tendsto (fun m ↦ hoeffdingRadius C (n₁ m) (δ m)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ C * Real.sqrt (Real.log (1 / δ m) / (2 * (n₁ m : ℝ)))) atTop
        (𝓝 (C * Real.sqrt (0 / 2))) := by
      refine tendsto_const_nhds.mul (Tendsto.sqrt ?_)
      have heq : (fun m ↦ Real.log (1 / δ m) / (2 * (n₁ m : ℝ))) =
          fun m ↦ (Real.log (1 / δ m) / (n₁ m : ℝ)) / 2 := funext fun m ↦ by ring
      rw [heq]
      exact hlog_lim.div_const 2
    have h0' : Tendsto (fun m ↦ C * Real.sqrt (Real.log (1 / δ m) / (2 * (n₁ m : ℝ)))) atTop
        (𝓝 0) := by
      simpa [zero_div, Real.sqrt_zero, mul_zero] using h0
    refine h0'.congr fun m ↦ ?_
    rw [hoeffdingRadius_def]; congr 2; ring
  have htTilt_lim :
      Tendsto (fun m ↦ Real.sqrt (8 * Real.log (1 / δ m) / ((n₁ m : ℝ) * C ^ 2)))
        atTop (𝓝 0) := by
    have h0 : Tendsto (fun m ↦ Real.sqrt (8 / C ^ 2 * (Real.log (1 / δ m) / (n₁ m : ℝ))))
        atTop (𝓝 0) := by
      simpa [mul_zero, Real.sqrt_zero] using (tendsto_const_nhds.mul hlog_lim).sqrt
    refine h0.congr fun m ↦ ?_
    congr 1; ring
  have hrad_ev : ∀ᶠ m in atTop, hoeffdingRadius C (n₁ m) (δ m) ≤ 1 / 4 :=
    hrad_lim.eventually (ge_mem_nhds (by norm_num))
  have htTilt_ev : ∀ᶠ m in atTop,
      Real.sqrt (8 * Real.log (1 / δ m) / ((n₁ m : ℝ) * C ^ 2)) ≤ 1 / 4 :=
    htTilt_lim.eventually (ge_mem_nhds (by norm_num))
  have hm_ge : ∀ᶠ m in atTop, 36 ≤ n₁ m :=
    eventually_atTop.mpr ⟨35, fun m hm ↦ by dsimp [n₁]; omega⟩
  have hev : ∀ᶠ m in atTop,
      (P m).real {ω' |
        spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω'))
          (fun j' ↦ controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω'))
          Λ prior C (δ m) (1 / 2) ≤
        spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω'))
          (fun j' ↦ controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω'))
          C (δ m) (1 / 2) 0} ≤ 1 - 1 / 96 := by
    filter_upwards [hm_ge, hrad_ev, htTilt_ev] with m hm36 hrad14 ht14
    let D : Fin (n₁ m) → Ω' m → ℝ := contDiff (n₁ m)
    let S : Ω' m → ℝ := contSum (n₁ m)
    let E_distinct : Set (Ω' m) :=
      {ω' | Pairwise (fun i j ↦ Y₁s m i ω' ≠ Y₁s m j ω') ∧
        ∀ i, 0 < Y₁s m i ω' ∧ Y₁s m i ω' ≤ 1}
    let E_bad : Set (Ω' m) := E_distinct ∩ {ω' | 3 ≤ S ω'}
    have hS_meas : Measurable S := measurable_contSum (n₁ m)
    -- 1. Show `P m E_distinct = 1`
    have hY₁_law1 : Measure.map Y₁ μ₁ = nuUnif := by
      have hμ₁_pt : ∀ t, MeasurableSet t →
          μ₁ (Y₁ ⁻¹' t) = contMeasure (Y₁ ⁻¹' t ∩ {ω | A ω = true}) * 2 := by
        intro t ht
        dsimp only [μ₁, contμ₁]
        rw [smul_apply, Measure.restrict_apply (hY₁_meas ht), hμA1, smul_eq_mul, mul_comm]
        congr 1; simp
      refine Measure.ext fun t ht ↦ ?_
      rw [Measure.map_apply hY₁_meas ht, hμ₁_pt t ht]
      have hset : Y₁ ⁻¹' t ∩ {ω : ContSpace | A ω = true} =
          {true} ×ˢ (t ×ˢ (Set.univ : Set Bool)) := by
        ext ⟨a, b, c⟩; simp [Y₁, A, and_comm]
      rw [hset, contMeasure, Measure.prod_prod, Measure.prod_prod,
        unifBoolA_singleton true, measure_univ, mul_one, mul_comm, ← mul_assoc, one_div,
        ENNReal.mul_inv_cancel (by norm_num) ENNReal.ofNat_ne_top, one_mul]
    have hmap_Y₁ : ∀ k : Fin (n₁ m), Measure.map (Y₁s m k) (P m) = nuUnif := fun k ↦ by
      have hc : Y₁s m k = (Y₁ ∘ Prod.fst) ∘ (fun ω' ↦ ω' k) := rfl
      rw [hc, ← Measure.map_map (hY₁_meas.comp measurable_fst) (measurable_pi_apply k),
        heval_map m k, ← Measure.map_map hY₁_meas measurable_fst, Measure.map_fst_prod]
      simp [measure_univ, hY₁_law1]
    have hE_distinct_null : P m E_distinctᶜ = 0 := by
      have hpair_null : ∀ i j : Fin (n₁ m), i ≠ j →
          P m {ω' | Y₁s m i ω' = Y₁s m j ω'} = 0 := fun i j hij ↦ by
        have hpi : iIndepFun (fun k (ω' : Ω' m) ↦ Y₁s m k ω') (P m) :=
          (iIndepFun_pi (fun _ ↦ measurable_id.aemeasurable)).comp
            (fun _ (p : ContSpace × ContSpace) ↦ Y₁ p.1) (fun _ ↦ hY₁_meas.comp measurable_fst)
        have hindij : (Y₁s m i) ⟂ᵢ[P m] (Y₁s m j) := hpi.indepFun hij
        have hdiag_meas : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
          measurableSet_eq_fun measurable_fst measurable_snd
        have hprod_map : Measure.map (fun ω' ↦ (Y₁s m i ω', Y₁s m j ω')) (P m) =
            nuUnif.prod nuUnif := by
          rw [hindij.map_prod_eq_prod_map_map (hY₁s m i).aemeasurable (hY₁s m j).aemeasurable,
            hmap_Y₁ i, hmap_Y₁ j]
        have hpre : {ω' | Y₁s m i ω' = Y₁s m j ω'} =
            (fun ω' ↦ (Y₁s m i ω', Y₁s m j ω')) ⁻¹' {p : ℝ × ℝ | p.1 = p.2} := rfl
        rw [hpre, ← Measure.map_apply ((hY₁s m i).prodMk (hY₁s m j)) hdiag_meas, hprod_map,
          Measure.prod_apply hdiag_meas]
        have hz : ∀ x : ℝ, nuUnif (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x ↦ by
          have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
          rw [this, nuUnif_singleton]
        simp_rw [hz]; simp
      have hrange_null : ∀ i : Fin (n₁ m),
          P m {ω' | ¬ (0 < Y₁s m i ω' ∧ Y₁s m i ω' ≤ 1)} = 0 := fun i ↦ by
        have hms : MeasurableSet ((Set.Ioc (0 : ℝ) 1)ᶜ) := measurableSet_Ioc.compl
        have hpre : {ω' | ¬ (0 < Y₁s m i ω' ∧ Y₁s m i ω' ≤ 1)} =
            Y₁s m i ⁻¹' (Set.Ioc (0 : ℝ) 1)ᶜ := rfl
        rw [hpre, ← Measure.map_apply (hY₁s m i) hms, hmap_Y₁ i, nuUnif, Measure.restrict_apply hms]
        have hinter : (Set.Ioc (0 : ℝ) 1)ᶜ ∩ Set.Icc (0 : ℝ) 1 = {0} := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_Ioc, not_and, Set.mem_Icc,
            Set.mem_singleton_iff]
          constructor
          · rintro ⟨h, h0, h1⟩
            by_cases hy0 : 0 < y
            · exact absurd h1 (h hy0)
            · exact le_antisymm (not_lt.mp hy0) h0
          · rintro rfl; exact ⟨fun h ↦ absurd h (lt_irrefl 0), le_rfl, zero_le_one⟩
        rw [hinter, Real.volume_singleton]
      have hsub : E_distinctᶜ ⊆
          (⋃ i : Fin (n₁ m), ⋃ j : Fin (n₁ m),
            if i = j then ∅ else {ω' | Y₁s m i ω' = Y₁s m j ω'}) ∪
          (⋃ i : Fin (n₁ m), {ω' | ¬ (0 < Y₁s m i ω' ∧ Y₁s m i ω' ≤ 1)}) := by
        intro ω' hω'
        simp only [E_distinct, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_forall] at hω'
        by_cases hp : Pairwise (fun i j ↦ Y₁s m i ω' ≠ Y₁s m j ω')
        · rcases hω' hp with ⟨i, hi⟩
          exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, fun h ↦ hi h.1 h.2⟩)
        · simp only [Pairwise, not_forall, not_ne_iff] at hp
          rcases hp with ⟨i, j, hij, heq⟩
          exact Set.mem_union_left _
            (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by simp [hij, heq]⟩⟩)
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ ?_
        split_ifs with hij
        · simp
        · exact hpair_null i j hij
      · exact measure_iUnion_null hrange_null
    -- 2. Show `1 / 96 ≤ (P m).real {3 ≤ S}` via extracted `prob_contSum_ge_three`
    have hS_prob : (1 / 96 : ℝ) ≤ (P m).real {ω' | 3 ≤ S ω'} :=
      prob_contSum_ge_three (n₁ m) hm36
    -- 3. On `E_bad := E_distinct ∩ {3 ≤ S}`, prove `W₀ < Wpp`
    have hdm : MeasurableSet E_distinct := by
      have hp : MeasurableSet {ω' : Ω' m | Pairwise fun i j ↦ Y₁s m i ω' ≠ Y₁s m j ω'} := by
        have heq : {ω' : Ω' m | Pairwise fun i j ↦ Y₁s m i ω' ≠ Y₁s m j ω'} =
            ⋂ i : Fin (n₁ m), ⋂ j : Fin (n₁ m),
              if i = j then Set.univ else {ω' | Y₁s m i ω' ≠ Y₁s m j ω'} := by
          ext ω'; simp [Pairwise]
        rw [heq]
        refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
        split_ifs
        · exact MeasurableSet.univ
        · exact (measurableSet_eq_fun (hY₁s m i) (hY₁s m j)).compl
      have hrng : MeasurableSet {ω' : Ω' m | ∀ i, 0 < Y₁s m i ω' ∧ Y₁s m i ω' ≤ 1} := by
        have heq : {ω' : Ω' m | ∀ i, 0 < Y₁s m i ω' ∧ Y₁s m i ω' ≤ 1} =
            ⋂ i : Fin (n₁ m), (Y₁s m i) ⁻¹' Set.Ioc 0 1 := by
          ext ω'; simp
        rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Ioc.preimage (hY₁s m i)
      exact hp.inter hrng
    have hE_bad_prob : (1 / 96 : ℝ) ≤ (P m).real E_bad := by
      have hcompl : (P m).real E_distinctᶜ = 0 := by
        rw [measureReal_def, hE_distinct_null, ENNReal.toReal_zero]
      have huniv : (P m).real Set.univ = 1 := by
        rw [measureReal_def, measure_univ, ENNReal.toReal_one]
      have hdist_one : (P m).real E_distinct = 1 := by
        rw [← sub_zero (1 : ℝ), ← huniv, ← hcompl, measureReal_compl hdm]; ring
      have hunion : (P m).real {ω' | 3 ≤ S ω'} ≤ (P m).real E_bad + (P m).real E_distinctᶜ := by
        have hsub : {ω' | 3 ≤ S ω'} ⊆ E_bad ∪ E_distinctᶜ := fun ω' hω' ↦ by
          by_cases he : ω' ∈ E_distinct
          · exact Or.inl ⟨he, hω'⟩
          · exact Or.inr he
        exact (measureReal_mono hsub).trans (measureReal_union_le _ _)
      linarith
    have hE_bad_lt : ∀ ω' ∈ E_bad,
        spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω'))
          (fun j' ↦ controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω'))
          C (δ m) (1 / 2) 0 <
        spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω'))
          (fun j' ↦ controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω'))
          Λ prior C (δ m) (1 / 2) := by
      intro ω' ⟨⟨hpair, hrng⟩, hS3⟩
      let w₁ : Fin (n₁ m) → ℝ := fun i' ↦
        treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω')
      let w₀ : Fin (n₀ m) → ℝ := fun j' ↦
        controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω')
      have hw1_eq : ∀ i', w₁ i' = 1 := fun i' ↦ hw_one m i' ω'
      have hw0_eq : ∀ j', w₀ j' = 1 := fun j' ↦ hw₀_one m j' ω'
      have hn1_pos : (0 : ℝ) < (n₁ m : ℝ) := by dsimp [n₁]; positivity
      let ρ := hoeffdingRadius C (n₁ m) (δ m)
      have hlog_pos : 0 < Real.log (1 / δ m) := Real.log_pos (one_lt_one_div (hδ₀ m) (hδ₁ m))
      have hρ_pos : 0 < ρ := by
        dsimp only [ρ]; rw [hoeffdingRadius_def]
        exact mul_pos hC_pos
          (Real.sqrt_pos.mpr (mul_pos (one_div_pos.mpr (mul_pos two_pos hn1_pos)) hlog_pos))
      have hrcps := spcciSingleWidening_zero_eq_rcps (hr m) (fun i' ↦ X₁ m i' ω')
        (fun i' ↦ Y₁s m i' ω') (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω')
        (fun j' ↦ Yhat₀s m j' ω') qLo qHi w₁ w₀ (Nat.succ_pos m)
        (fun i' ↦ by rw [hw1_eq i']; norm_num) (αLevel := 1 / 2) hC_pos (hδ₀ m) (hδ₁ m)
      let S₀ : Set ℝ := {η : ℝ | 0 ≤ η ∧
        (n₁ m : ℝ)⁻¹ * ∑ i : Fin (n₁ m),
          miscoverageLoss qLo qHi η () (Y₁s m i ω') + ρ ≤ 1 / 2}
      let W₀ := sInf S₀
      have hW0_eq : spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          w₁ w₀ C (δ m) (1 / 2) 0 = W₀ := by
        rw [hrcps]; congr 1; ext η; simp [S₀, hw1_eq, X₁, ρ]
      have h1_mem : (1 : ℝ) ∈ S₀ := by
        refine ⟨zero_le_one, ?_⟩
        have h0s : ∀ i : Fin (n₁ m), miscoverageLoss qLo qHi 1 () (Y₁s m i ω') = 0 := fun i ↦ by
          rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
          dsimp only [qLo, qHi]; exact ⟨by linarith [(hrng i).1], by linarith [(hrng i).2]⟩
        simp [h0s]; linarith [hrad14]
      have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ h ↦ h.1⟩
      have hW0_nn : 0 ≤ W₀ := le_csInf ⟨1, h1_mem⟩ fun _ h ↦ h.1
      have hW0_le1 : W₀ ≤ 1 := csInf_le hS₀_bdd h1_mem
      have hW0_pos : 0 < W₀ := by
        have hmin_le : (Finset.univ.image (fun i : Fin (n₁ m) ↦ Y₁s m i ω')).min'
            (Finset.univ_nonempty.image _) ≤ W₀ := by
          refine le_csInf ⟨1, h1_mem⟩ fun η hη ↦ ?_
          by_contra hlt; push Not at hlt
          have h1s : ∀ i : Fin (n₁ m), miscoverageLoss qLo qHi η () (Y₁s m i ω') = 1 := fun i ↦ by
            rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]
            have hle_i : (Finset.univ.image (fun i : Fin (n₁ m) ↦ Y₁s m i ω')).min'
                (Finset.univ_nonempty.image _) ≤ Y₁s m i ω' :=
              Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
            intro ⟨_, hhi⟩; simp [qHi] at hhi; linarith
          have hsum : (n₁ m : ℝ)⁻¹ * ∑ i : Fin (n₁ m), miscoverageLoss qLo qHi η () (Y₁s m i ω') =
              1 := by
            simp [h1s, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          linarith [hη.2, hρ_pos]
        have hmin_pos : 0 < (Finset.univ.image (fun i : Fin (n₁ m) ↦ Y₁s m i ω')).min'
            (Finset.univ_nonempty.image _) := by
          rcases Finset.mem_image.mp (Finset.min'_mem _
              (Finset.univ_nonempty.image (fun i : Fin (n₁ m) ↦ Y₁s m i ω'))) with
            ⟨i, _, hi⟩
          rw [← hi]; exact (hrng i).1
        exact lt_of_lt_of_le hmin_pos hmin_le
      -- Find `η₁ < W₀` strictly above all sample values `< W₀`
      let below : Finset ℝ :=
        (Finset.univ.image (fun i : Fin (n₁ m) ↦ Y₁s m i ω')).filter (fun y ↦ y < W₀)
      let b : ℝ := if h : below.Nonempty then below.max' h else 0
      have hb_lt : b < W₀ := by
        dsimp [b]; split_ifs with hb
        · exact (Finset.mem_filter.mp (Finset.max'_mem _ hb)).2
        · exact hW0_pos
      have hb_nn : 0 ≤ b := by
        dsimp [b]; split_ifs with hb
        · rcases Finset.mem_image.mp (Finset.mem_filter.mp (Finset.max'_mem _ hb)).1 with
            ⟨i, _, hi⟩
          rw [← hi]; exact (hrng i).1.le
        · exact le_rfl
      let η₁ : ℝ := (b + W₀) / 2
      have hη₁_nn : 0 ≤ η₁ := by dsimp [η₁]; linarith
      have hη₁_lt : η₁ < W₀ := by dsimp [η₁]; linarith
      have hη₁_not_mem : η₁ ∉ S₀ := fun h ↦ absurd (csInf_le hS₀_bdd h) (not_le.mpr hη₁_lt)
      have hη₁_gt : 1 / 2 - ρ < (n₁ m : ℝ)⁻¹ * ∑ i : Fin (n₁ m),
          miscoverageLoss qLo qHi η₁ () (Y₁s m i ω') := by
        simp only [S₀, Set.mem_ofPred_eq, not_and, not_le] at hη₁_not_mem
        linarith [hη₁_not_mem hη₁_nn]
      -- At most one index has `Y₁s m i ω' = W₀`, and none lie in `(η₁, W₀)`
      let L₀ : ℝ → ℝ := fun η ↦
        weightedDebiasedLossEst (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω')
          qLo qHi w₁ w₀ 0 η
      have hL₀_eq : ∀ η, L₀ η = (n₁ m : ℝ)⁻¹ * ∑ i : Fin (n₁ m),
          miscoverageLoss qLo qHi η () (Y₁s m i ω') := fun η ↦ by
        dsimp only [L₀]
        rw [weightedDebiasedLossEst_def]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [weightedGroupDebiasedLoss_zero, hw1_eq i, one_mul, show X₁ m i ω' = () from rfl]
      have hL0_diff : L₀ η₁ - L₀ W₀ ≤ 1 / (n₁ m : ℝ) := by
        have hsub : ∀ i : Fin (n₁ m),
            miscoverageLoss qLo qHi η₁ () (Y₁s m i ω') -
              miscoverageLoss qLo qHi W₀ () (Y₁s m i ω') ≤
            if Y₁s m i ω' = W₀ then (1 : ℝ) else 0 := fun i ↦ by
          by_cases heq : Y₁s m i ω' = W₀
          · have h1 := miscoverageLoss_le_one qLo qHi η₁ () (Y₁s m i ω')
            have h0 := miscoverageLoss_nonneg qLo qHi W₀ () (Y₁s m i ω')
            rw [heq] at h1 h0; simp only [heq, ↓reduceIte]; linarith
          · simp only [heq, ↓reduceIte]
            by_cases hgt : W₀ < Y₁s m i ω'
            · have ha : miscoverageLoss qLo qHi η₁ () (Y₁s m i ω') = 1 := by
                rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]
                intro ⟨_, hhi⟩; simp [qHi] at hhi; linarith
              have hb : miscoverageLoss qLo qHi W₀ () (Y₁s m i ω') = 1 := by
                rw [miscoverageLoss_eq_one_iff, mem_spcciInterval_iff]
                intro ⟨_, hhi⟩; simp [qHi] at hhi; linarith
              linarith
            · have hle_lt : Y₁s m i ω' < W₀ := lt_of_le_of_ne (not_lt.mp hgt) heq
              have hmem : Y₁s m i ω' ∈ below :=
                Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hle_lt⟩
              have hleb : Y₁s m i ω' ≤ b := by
                have hne : below.Nonempty := ⟨_, hmem⟩
                dsimp [b]; simp only [hne, ↓reduceDIte]; exact Finset.le_max' _ _ hmem
              have ha : miscoverageLoss qLo qHi η₁ () (Y₁s m i ω') = 0 := by
                rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
                dsimp only [qLo, qHi, η₁]; exact ⟨by linarith [(hrng i).1], by linarith⟩
              have hb : miscoverageLoss qLo qHi W₀ () (Y₁s m i ω') = 0 := by
                rw [miscoverageLoss_eq_zero_iff, mem_spcciInterval_iff]
                dsimp only [qLo, qHi]; exact ⟨by linarith [(hrng i).1], by linarith [hle_lt.le]⟩
              linarith
        have hsum_le : ∑ i : Fin (n₁ m),
            (miscoverageLoss qLo qHi η₁ () (Y₁s m i ω') -
              miscoverageLoss qLo qHi W₀ () (Y₁s m i ω')) ≤ 1 := by
          calc ∑ i : Fin (n₁ m),
                (miscoverageLoss qLo qHi η₁ () (Y₁s m i ω') -
                  miscoverageLoss qLo qHi W₀ () (Y₁s m i ω'))
              ≤ ∑ i : Fin (n₁ m), (if Y₁s m i ω' = W₀ then (1 : ℝ) else 0) :=
                Finset.sum_le_sum fun i _ ↦ hsub i
            _ ≤ 1 := by
                by_cases hex : ∃ i₀ : Fin (n₁ m), Y₁s m i₀ ω' = W₀
                · rcases hex with ⟨i₀, hi₀⟩
                  rw [Finset.sum_eq_single i₀
                    (fun i _ hii ↦ by
                      have hne : Y₁s m i ω' ≠ W₀ := fun h ↦ hpair hii (h.trans hi₀.symm)
                      simp only [hne, ↓reduceIte])
                    (fun hi ↦ absurd (Finset.mem_univ i₀) hi)]
                  simp only [hi₀, ↓reduceIte, le_rfl]
                · push Not at hex
                  simp only [show ∀ i, (if Y₁s m i ω' = W₀ then (1 : ℝ) else 0) = 0 from fun i ↦ by
                    simp only [hex i, ↓reduceIte], Finset.sum_const_zero, zero_le_one]
        rw [hL₀_eq η₁, hL₀_eq W₀, ← mul_sub, ← Finset.sum_sub_distrib, one_div]
        exact (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hn1_pos.le)).trans_eq (mul_one _)
      have hL0_lower : 1 / 2 - ρ - 1 / (n₁ m : ℝ) < L₀ W₀ := by
        rw [← hL₀_eq η₁] at hη₁_gt; linarith [hη₁_gt, hL0_diff]
      -- Compute `L₁ W₀ = L₀ W₀ + S ω' / n₁ m`
      let L₁ : ℝ → ℝ := fun η ↦
        weightedDebiasedLossEst (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω')
          qLo qHi w₁ w₀ 1 η
      have hL1_eq : L₁ W₀ = L₀ W₀ + S ω' / (n₁ m : ℝ) := by
        have h0_in : (0 : ℝ) ∈ spcciInterval qLo qHi W₀ () := by
          rw [mem_spcciInterval_iff]; dsimp only [qLo, qHi]; exact ⟨by linarith, by linarith⟩
        have h10_out : (10 : ℝ) ∉ spcciInterval qLo qHi W₀ () := by
          rw [mem_spcciInterval_iff]; dsimp only [qLo, qHi]; intro ⟨_, hhi⟩; linarith
        have hyhat1 : ∀ i, miscoverageLoss qLo qHi W₀ () (Yhat₁s m i ω') =
            if (ω' i).1.2.2 then (1 : ℝ) else 0 := fun i ↦ by
          dsimp [Yhat₁s, Yhat₁]
          split_ifs with hb
          · exact miscoverageLoss_eq_one_iff.mpr h10_out
          · exact miscoverageLoss_eq_zero_iff.mpr h0_in
        have hyhat0 : ∀ i, miscoverageLoss qLo qHi W₀ () (Yhat₀s m i ω') =
            if (ω' i).2.2.2 then (1 : ℝ) else 0 := fun i ↦ by
          dsimp [Yhat₀s, Yhat₁]
          split_ifs with hb
          · exact miscoverageLoss_eq_one_iff.mpr h10_out
          · exact miscoverageLoss_eq_zero_iff.mpr h0_in
        rw [hL₀_eq W₀]
        dsimp only [L₁, S, D]
        rw [weightedDebiasedLossEst_def]
        have hgm : ∀ i : Fin (n₁ m), groupMember (hr m) i 0 = i := fun i ↦
          groupMember_eq_of_one (hr m) rfl i 0
        have hsum : ∑ i : Fin (n₁ m),
            weightedGroupDebiasedLoss (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
              (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω')
              qLo qHi w₁ w₀ 1 W₀ i =
            ∑ i : Fin (n₁ m),
              (miscoverageLoss qLo qHi W₀ () (Y₁s m i ω') +
                ((if (ω' i).2.2.2 then (1 : ℝ) else 0) -
                  (if (ω' i).1.2.2 then (1 : ℝ) else 0))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [weightedGroupDebiasedLoss_one, groupDebiasedLoss_def]
          have hr1 : r m = 1 := rfl
          have hinv : ((r m : ℕ) : ℝ)⁻¹ = 1 := by simp [hr1]
          have hsum_k : (∑ k : Fin (r m), w₀ (groupMember (hr m) i k) *
              miscoverageLoss qLo qHi W₀ (X₀ m (groupMember (hr m) i k) ω')
                (Yhat₀s m (groupMember (hr m) i k) ω')) =
              w₀ (groupMember (hr m) i 0) *
                miscoverageLoss qLo qHi W₀ (X₀ m (groupMember (hr m) i 0) ω')
                  (Yhat₀s m (groupMember (hr m) i 0) ω') :=
            Finset.sum_eq_single 0
              (fun k _ hk ↦ absurd (Fin.ext (Nat.lt_one_iff.mp (lt_of_lt_of_eq k.isLt hr1))) hk)
              (fun h0 ↦ absurd (Finset.mem_univ _) h0)
          rw [hinv, hsum_k, hgm i, hw0_eq i, hw1_eq i]
          simp only [one_mul, X₀, X₁, hyhat0 i, hyhat1 i]
          ring
        rw [hsum, Finset.sum_add_distrib, mul_add, div_eq_inv_mul]
        rfl
      have hL1_lower : 1 / 2 - ρ + 2 / (n₁ m : ℝ) < L₁ W₀ := by
        have hS_div : 3 / (n₁ m : ℝ) ≤ S ω' / (n₁ m : ℝ) :=
          div_le_div_of_nonneg_right hS3 hn1_pos.le
        have h2 : 3 / (n₁ m : ℝ) - 1 / (n₁ m : ℝ) = 2 / (n₁ m : ℝ) := by ring
        rw [hL1_eq]; linarith [hL0_lower, hS_div, h2]
      -- Bound `E^0` and `E^1` at `η = W₀`, `k = n₁ m`
      let tTilt := Real.sqrt (8 * Real.log (1 / δ m) / ((n₁ m : ℝ) * C ^ 2))
      have ht_pos : 0 < tTilt := Real.sqrt_pos.mpr (by positivity)
      have hprod_tρ : tTilt * (n₁ m : ℝ) * ρ = 2 * Real.log (1 / δ m) := by
        have hsqrt_id : tTilt * (n₁ m : ℝ) * ρ = Real.sqrt (4 * (Real.log (1 / δ m)) ^ 2) := by
          dsimp only [tTilt, ρ]; rw [hoeffdingRadius_def]
          rw [show Real.sqrt (8 * Real.log (1 / δ m) / ((n₁ m : ℝ) * C ^ 2)) * (n₁ m : ℝ) *
              (C * Real.sqrt (1 / (2 * (n₁ m : ℝ)) * Real.log (1 / δ m))) =
              Real.sqrt (8 * Real.log (1 / δ m) / ((n₁ m : ℝ) * C ^ 2)) *
                Real.sqrt (1 / (2 * (n₁ m : ℝ)) * Real.log (1 / δ m)) *
                ((n₁ m : ℝ) * C) from by ring]
          rw [← Real.sqrt_mul (by positivity),
            ← Real.sqrt_sq (mul_nonneg hn1_pos.le hC_pos.le),
            ← Real.sqrt_mul (by positivity)]
          congr 1; field_simp [hn1_pos.ne', hC_pos.ne']; ring
        rw [hsqrt_id,
          show (4 : ℝ) * (Real.log (1 / δ m)) ^ 2 = (2 * Real.log (1 / δ m)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
      have hE0_lt : spcciExpProcess (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          w₁ w₀ C (δ m) (1 / 2) 0 W₀ (n₁ m) < (1 / δ m) * Real.exp tTilt := by
        conv_rhs => rw [← Real.exp_log (one_div_pos.mpr (hδ₀ m)), ← Real.exp_add]
        rw [spcciExpProcess_horizon (hr m) (Nat.succ_ne_zero m), Real.exp_lt_exp]
        change tTilt * (n₁ m : ℝ) * (1 / 2 - L₀ W₀) - Real.log (1 / δ m) <
          Real.log (1 / δ m) + tTilt
        have hgap : 1 / 2 - L₀ W₀ < ρ + 1 / (n₁ m : ℝ) := by linarith [hL0_lower]
        have hmul := mul_lt_mul_of_pos_left hgap (mul_pos ht_pos hn1_pos)
        have heq : tTilt * (n₁ m : ℝ) * (ρ + 1 / (n₁ m : ℝ)) - Real.log (1 / δ m) =
            Real.log (1 / δ m) + tTilt := by
          have hcancel : (n₁ m : ℝ) * (1 / (n₁ m : ℝ)) = 1 := mul_one_div_cancel hn1_pos.ne'
          linear_combination hprod_tρ + tTilt * hcancel
        linarith
      have hE1_lt : spcciExpProcess (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          w₁ w₀ C (δ m) (1 / 2) 1 W₀ (n₁ m) < (1 / δ m) * Real.exp (-(2 * tTilt)) := by
        conv_rhs => rw [← Real.exp_log (one_div_pos.mpr (hδ₀ m)), ← Real.exp_add]
        rw [spcciExpProcess_horizon (hr m) (Nat.succ_ne_zero m), Real.exp_lt_exp]
        change tTilt * (n₁ m : ℝ) * (1 / 2 - L₁ W₀) - Real.log (1 / δ m) <
          Real.log (1 / δ m) + -(2 * tTilt)
        have hgap : 1 / 2 - L₁ W₀ < ρ - 2 / (n₁ m : ℝ) := by linarith [hL1_lower]
        have hmul := mul_lt_mul_of_pos_left hgap (mul_pos ht_pos hn1_pos)
        have heq : tTilt * (n₁ m : ℝ) * (ρ - 2 / (n₁ m : ℝ)) - Real.log (1 / δ m) =
            Real.log (1 / δ m) + -(2 * tTilt) := by
          have hcancel : (n₁ m : ℝ) * (1 / (n₁ m : ℝ)) = 1 := mul_one_div_cancel hn1_pos.ne'
          linear_combination hprod_tρ - 2 * tTilt * hcancel
        linarith
      have hmix_lt : spcciMixtureProcess (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          w₁ w₀ Λ prior C (δ m) (1 / 2) W₀ (n₁ m) < 1 / δ m := by
        rw [spcciMixtureProcess_def, Finset.sum_pair hΛ01]
        dsimp [prior]
        have hexp_bound := exp_add_exp_neg_two_lt_two ht_pos ht14
        have hsum_lt : (1 / 2 : ℝ) * ((1 / δ m) * Real.exp tTilt) +
            (1 / 2 : ℝ) * ((1 / δ m) * Real.exp (-(2 * tTilt))) < 1 / δ m := by
          have h1 : (1 / 2 : ℝ) * ((1 / δ m) * Real.exp tTilt) +
              (1 / 2 : ℝ) * ((1 / δ m) * Real.exp (-(2 * tTilt))) =
              (1 / δ m) * ((Real.exp tTilt + Real.exp (-(2 * tTilt))) / 2) := by ring
          rw [h1]
          exact (mul_lt_mul_of_pos_left (by linarith) (one_div_pos.mpr (hδ₀ m))).trans_eq
            (mul_one _)
        linarith
      rw [hW0_eq]
      by_contra hle; push Not at hle
      have hiff := (spcciPPWidening_le_iff (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
        (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
        w₁ w₀ (Nat.succ_pos m) hprior_sum hC_pos (hδ₀ m) (hδ₁ m) (by linarith [hrad14]) W₀).mp hle
      exact absurd (hiff.2 W₀ le_rfl) (not_le.mpr hmix_lt)
    -- Convert `∀ ω' ∈ E_bad, W₀ ω' < Wpp ω'` into `(P m).real {Wpp ≤ W₀} ≤ 1 - 1 / 96`
    have hsub : {ω' : Ω' m |
        spcciPPWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω'))
          (fun j' ↦ controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω'))
          Λ prior C (δ m) (1 / 2) ≤
        spcciSingleWidening (hr m) (fun i' ↦ X₁ m i' ω') (fun i' ↦ Y₁s m i' ω')
          (fun i' ↦ Yhat₁s m i' ω') (fun j' ↦ X₀ m j' ω') (fun j' ↦ Yhat₀s m j' ω') qLo qHi
          (fun i' ↦ treatedWeight (contMeasure.real {ω | A ω = true}) e (X₁ m i' ω'))
          (fun j' ↦ controlWeight (contMeasure.real {ω | A ω = false}) e (X₀ m j' ω'))
          C (δ m) (1 / 2) 0} ⊆ E_badᶜ := fun ω' hω' hbad ↦
      absurd hω' (not_le.mpr (hE_bad_lt ω' hbad))
    have hbad_meas : MeasurableSet E_bad :=
      hdm.inter (measurableSet_le measurable_const hS_meas)
    have huniv : (P m).real Set.univ = 1 := by
      rw [measureReal_def, measure_univ, ENNReal.toReal_one]
    calc (P m).real {ω' | _ ≤ _}
        ≤ (P m).real E_badᶜ := measureReal_mono hsub
      _ = 1 - (P m).real E_bad := by rw [measureReal_compl hbad_meas, huniv]
      _ ≤ 1 - 1 / 96 := by linarith [hE_bad_prob]
  intro hlim
  have h1 : ∀ᶠ m in atTop, (1 - 1 / 192 : ℝ) < (P m).real {ω' | _ ≤ _} :=
    hlim.eventually (lt_mem_nhds (by norm_num))
  rcases (hev.and h1).exists with ⟨m, hm1, hm2⟩
  linarith

end

end Papers.arxiv_2509_04112
