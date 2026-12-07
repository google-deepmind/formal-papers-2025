module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gaigall, Stefan Weber, "Jointly
   Exchangeable Collective Risk Models: Interaction, Structure, and Limit Theorems",
   arXiv:2504.06287 (v2), https://arxiv.org/abs/2504.06287. Original paper copyright (c) 2026
   Daniel Gaigall, Stefan Weber (retained under CC BY 4.0:
   https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2504_06287.Defs
public import TauCeti.Probability.Process.Array.AldousHoover.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2504_06287.Moments
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Basic
import TauCeti.Probability.Exchangeability.Arrays.AldousHoover.Dissociated
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Basic
import TauCeti.Probability.Renewal.Count
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Probability.Renewal.Exponential.Independence

/-!
# Relation to the Collective Risk Model, Remark 15, and Inheritance

Formalizes Theorem 14 (Section 3.5, `thmrel`, `thmrel_sameSpace`), Remark 15 (Section 3.5,
`rmk4_claimCount_eq_diag`, `rmk4_a`, `rmk4_b`), and Section 2.4 inheritance
(`actualLoss_jointlyExchangeable_of_indep`, `actualLoss_jointlyDissociated_of_indep`).

## Axioms

All definitions and theorems in this module use only the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_06287

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ## Theorem 14 (Section 3.5): Relation to the Collective Risk Model -/
section CollectiveModelEquivalence

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private def sumGridR (n : ℕ) (x : ℕ × ℕ → ℝ) : ℝ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x (i, j)

private def sumGridN (n : ℕ) (x : ℕ × ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x (i, j)

private lemma meas_sumGridR (n : ℕ) : Measurable (sumGridR n) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply (i, j)

private lemma meas_sumGridN (n : ℕ) : Measurable (sumGridN n) :=
  Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply (i, j)

private lemma aem_counting_a3 {N : ℝ≥0 → Ω → ℕ} (h3 : Assumption3 P N) (t : ℝ≥0) :
    AEMeasurable (N t) P :=
  (show N t = fun ω ↦ Nat.floor (N t ω : ℝ) from funext fun _ ↦ (Nat.floor_natCast _).symm) ▸
    Nat.floor_mono.measurable.comp_aemeasurable (h3.memLp t).aestronglyMeasurable.aemeasurable

private lemma aem_stopped {E : Type*} [MeasurableSpace E] {N' : Ω → ℕ}
    (hN' : AEMeasurable N' P) {f : ℕ → Ω → E} (hf : ∀ m, Measurable (f m)) :
    AEMeasurable (fun ω ↦ f (N' ω) ω) P :=
  ⟨fun ω ↦ f (hN'.mk N' ω) ω, fun s hs ↦
    (show (fun ω ↦ f (hN'.mk N' ω) ω) ⁻¹' s =
        ⋃ m : ℕ, (hN'.mk N' ⁻¹' {m}) ∩ (f m ⁻¹' s) by ext ω; simp) ▸
      MeasurableSet.iUnion fun m ↦ (hN'.measurable_mk (measurableSet_singleton m)).inter (hf m hs),
    hN'.ae_eq_mk.mono fun ω hω ↦ by dsimp only; change N' ω = hN'.mk N' ω at hω; rw [hω]⟩

private lemma aem_range_sum {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {M' : Ω' → ℕ} (hM' : AEMeasurable M' P') {X : ℕ → Ω' → ℝ} (hX : ∀ i, AEMeasurable (X i) P') :
    AEMeasurable (fun ω' ↦ ∑ i ∈ Finset.range (M' ω'), X i ω') P' := by
  have hae : (fun ω' ↦ ∑ i ∈ Finset.range (M' ω'), X i ω') =ᵐ[P']
      fun ω' ↦ ∑ i ∈ Finset.range (M' ω'), (hX i).mk (X i) ω' := by
    filter_upwards [ae_all_iff.mpr fun i ↦ (hX i).ae_eq_mk] with ω' hω'
    exact Finset.sum_congr rfl fun i _ ↦ hω' i
  exact (aem_stopped hM' fun m ↦ Finset.measurable_sum _ fun i _ ↦
    (hX i).measurable_mk).congr hae.symm

private lemma aem_claimCount {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {N : ℝ≥0 → Ω → ℕ}
    (hI : ∀ k p, Measurable (Iₖ k p)) {t : ℝ≥0} (hN : AEMeasurable (N t) P) (n : ℕ) :
    AEMeasurable (claimCount Iₖ N n t) P :=
  (show claimCount Iₖ N n t = fun ω ↦ ∑ k ∈ Finset.range (N t ω), sumGridN n (Iₖ k · ω) by
    ext ω; exact claimCount_def Iₖ N n t ω) ▸
    aem_stopped hN fun m ↦ Finset.measurable_sum _ fun k _ ↦
      Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ hI k (i, j)

private lemma aem_totalLoss_a3 {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ}
    {G : ℕ × ℕ → Ω → ℝ} {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ} (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (n : ℕ) (t : ℝ≥0) : AEMeasurable (totalLoss Gₖ N n t) P :=
  (funext (totalLoss_eq_fixedCountTotalLoss Gₖ N n t)) ▸
    aem_stopped (aem_counting_a3 h3 t) fun m ↦ measurable_fixedCountTotalLoss h4.measurable_copy n m

private lemma meas_cexp_lin (u v : ℝ) : Measurable fun p : ℝ × ℕ ↦
    Complex.exp (((u : ℂ) * (p.1 : ℂ) + (v : ℂ) * (p.2 : ℂ)) * Complex.I) :=
  (by continuity : Continuous fun q : ℝ × ℝ ↦
    Complex.exp (((u : ℂ) * (q.1 : ℂ) + (v : ℂ) * (q.2 : ℂ)) * Complex.I)).measurable.comp
      (measurable_fst.prodMk (measurable_from_nat.comp measurable_snd))

private lemma meas_cexp_mul (u : ℝ) :
    Measurable fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) :=
  (by continuity : Continuous fun x : ℝ ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)).measurable

private lemma norm_cexp_lin_le (u v x y : ℝ) :
    ‖Complex.exp (((u : ℂ) * (x : ℂ) + (v : ℂ) * (y : ℂ)) * Complex.I)‖ ≤ 1 := by
  rw [show ((u : ℂ) * (x : ℂ) + (v : ℂ) * (y : ℂ)) * Complex.I =
      ((u * x + v * y : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact (Complex.norm_exp_ofReal_mul_I _).le

private lemma norm_charFun_cexp_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (u v : ℝ) :
    ‖charFun μ u * Complex.exp ((v : ℂ) * Complex.I)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I v, mul_one]; exact norm_charFun_le_one u

private lemma norm_pow_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) : ‖z ^ m‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz

private lemma integral_counting_split [IsProbabilityMeasure P] {N' : Ω → ℕ}
    (hN' : AEMeasurable N' P) {f : Ω → ℂ} (hf_aem : AEStronglyMeasurable f P)
    (hf_bd : ∀ ω, ‖f ω‖ ≤ 1) :
    HasSum (fun m : ℕ ↦ ∫ ω in N' ⁻¹' {m}, f ω ∂P) (∫ ω, f ω ∂P) := by
  have hsum := hasSum_integral_iUnion_ae (fun m ↦ hN'.nullMeasurableSet_preimage
    (measurableSet_singleton m)) (fun _ _ hij ↦ Disjoint.aedisjoint (Set.disjoint_left.mpr
      fun _ hi hj ↦ hij (hi.symm.trans hj)))
    (Integrable.of_bound hf_aem 1 (.of_forall hf_bd)).integrableOn
  rwa [show (⋃ m : ℕ, N' ⁻¹' {m}) = Set.univ by ext ω; simp, Measure.restrict_univ] at hsum

private lemma setIntegral_indepFun_comp {Ω' β : Type*} [MeasurableSpace Ω'] [MeasurableSpace β]
    {P' : Measure Ω'} {M' : Ω' → ℕ} (hM' : AEMeasurable M' P')
    {Y : Ω' → β} (hYm : AEMeasurable Y P') (hMY : IndepFun M' Y P') {g : β → ℂ}
    (hg : Measurable g) (m : ℕ) :
    ∫ ω in M' ⁻¹' {m}, g (Y ω) ∂P' = (P'.real (M' ⁻¹' {m}) : ℂ) * ∫ ω, g (Y ω) ∂P' := by
  let s := M' ⁻¹' {m}; let ind : Ω' → ℂ := s.indicator fun _ ↦ 1
  have hs := hM'.nullMeasurableSet_preimage (measurableSet_singleton m)
  have hind : IndepFun ind (fun ω ↦ g (Y ω)) P' :=
    (show ind = (fun k : ℕ ↦ if k = m then (1 : ℂ) else 0) ∘ M' by
      ext ω; by_cases hω : M' ω = m <;> simp [ind, s, hω]) ▸
        hMY.comp (measurable_of_countable _) hg
  rw [← integral_indicator₀ hs, show s.indicator (fun ω ↦ g (Y ω)) = fun ω ↦ ind ω * g (Y ω) by
      ext ω; by_cases hω : ω ∈ s <;> simp [ind, Set.indicator, hω],
    hind.integral_fun_mul_eq_mul_integral ((aestronglyMeasurable_const :
      AEStronglyMeasurable (fun _ : Ω' ↦ (1 : ℂ)) P').indicator₀ hs)
      (hg.comp_aemeasurable hYm).aestronglyMeasurable]
  dsimp only [ind]
  rw [integral_indicator₀ hs, setIntegral_const, Complex.real_smul, mul_one]

private lemma zprod_integral_eq [IsProbabilityMeasure P] {Z : ℕ × ℕ → Ω → ℝ}
    (hZm : ∀ p, Measurable (Z p)) (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P) {n : ℕ} (b : Fin n × Fin n → Bool)
    (u : ℝ) :
    ∫ ω, (∏ p : Fin n × Fin n, if b p then Complex.exp ((u : ℂ) * (Z (p.1.1, p.2.1) ω : ℂ) *
        Complex.I) else 1) ∂P =
      charFun (P.map (Z (0, 0))) u ^ (∑ p : Fin n × Fin n, if b p then 1 else 0) := by
  let fac (p : Fin n × Fin n) (ω : Ω) : ℂ :=
    if b p then Complex.exp ((u : ℂ) * (Z (p.1.1, p.2.1) ω : ℂ) * Complex.I) else 1
  have hinj : Function.Injective (fun p : Fin n × Fin n ↦ (p.1.1, p.2.1)) :=
    fun p q h ↦ Prod.ext (Fin.val_injective (congrArg Prod.fst h))
      (Fin.val_injective (congrArg Prod.snd h))
  have hfac_indep : iIndepFun fac P := (hZ_indep.precomp hinj).comp
    (fun p x ↦ if b p then Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I) else 1)
    fun p ↦ by by_cases hb : b p <;> simp [hb, meas_cexp_mul]
  have hfac_m (p : Fin n × Fin n) : AEStronglyMeasurable (fac p) P := by
    by_cases hb : b p
    · exact ((meas_cexp_mul u).comp (hZm (p.1.1, p.2.1))).aestronglyMeasurable.congr
        (.of_forall fun ω ↦ by simp [fac, hb])
    · exact (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (1 : ℂ)) P).congr
        (.of_forall fun ω ↦ by simp [fac, hb])
  have hfac_val (p : Fin n × Fin n) :
      ∫ ω, fac p ω ∂P = if b p then charFun (P.map (Z (0, 0))) u else 1 := by
    by_cases hb : b p
    · simp only [fac, hb, ↓reduceIte, charFun_apply_real]
      rw [integral_map (hZm (0, 0)).aemeasurable (meas_cexp_mul u).aestronglyMeasurable]
      exact ((hZ_ident (p.1.1, p.2.1)).comp (meas_cexp_mul u)).integral_eq
    · simp [fac, hb]
  change ∫ ω, (∏ p : Fin n × Fin n, fac p ω) ∂P = _
  rw [hfac_indep.integral_fun_prod_eq_prod_integral hfac_m]; simp_rw [hfac_val]
  calc (∏ p : Fin n × Fin n, if b p then charFun (P.map (Z (0, 0))) u else 1)
      = ∏ p : Fin n × Fin n, charFun (P.map (Z (0, 0))) u ^ (if b p then 1 else 0) :=
        Finset.prod_congr rfl fun p _ ↦ by cases b p <;> simp
    _ = _ := Finset.prod_pow_eq_pow_sum Finset.univ _ _

private lemma charFun_singleEvent_proto_b [IsProbabilityMeasure P]
    {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    (hI : IsLossIndicators I) (hZ : IsLossExpenditures Z)
    (hG : ∀ p ω, G p ω = actualLoss I Z p ω)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P)
    {n : ℕ} (b : Fin n × Fin n → Bool) (u v : ℝ) :
    ∫ ω, (if (fun p : Fin n × Fin n ↦ decide (I (p.1.1, p.2.1) ω = 1)) = b then (1 : ℂ)
        else 0) * Complex.exp (((u : ℂ) * (sumGridR n (G · ω) : ℂ) +
        (v : ℂ) * (sumGridN n (I · ω) : ℂ)) * Complex.I) ∂P =
      ∫ ω, (if (fun p : Fin n × Fin n ↦ decide (I (p.1.1, p.2.1) ω = 1)) = b then (1 : ℂ)
        else 0) * (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)) ^
        sumGridN n (I · ω) ∂P := by
  let β (ω : Ω) (p : Fin n × Fin n) : Bool := decide (I (p.1.1, p.2.1) ω = 1)
  let wt : ℕ := ∑ p : Fin n × Fin n, if b p then 1 else 0
  let ind_b (ω : Ω) : ℂ := if β ω = b then 1 else 0
  let Zprod_b (ω : Ω) : ℂ := ∏ p : Fin n × Fin n,
    if b p then Complex.exp ((u : ℂ) * (Z (p.1.1, p.2.1) ω : ℂ) * Complex.I) else 1
  have hI_val (ω : Ω) (i j : Fin n) : I (i.1, j.1) ω = if β ω (i, j) then 1 else 0 := by
    rcases hI.zero_or_one (i.1, j.1) ω with h | h <;> simp [β, h]
  have h_sum_I (ω : Ω) (hω : β ω = b) : sumGridN n (I · ω) = wt := by
    dsimp only [sumGridN, wt]; rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range, hI_val ω, hω]; exact (Fintype.sum_prod_type' _).symm
  have h_sum_G (ω : Ω) (hω : β ω = b) : sumGridR n (G · ω) =
      ∑ p : Fin n × Fin n, if b p then Z (p.1.1, p.2.1) ω else 0 := by
    dsimp only [sumGridR]; rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [← Fin.sum_univ_eq_sum_range, hG, actualLoss_def, hI_val ω, hω]
    rw [← Fintype.sum_prod_type']; refine Finset.sum_congr rfl fun p _ ↦ ?_; cases b p <;> simp
  have hind_eq (ω : Ω) : ind_b ω * Complex.exp (((u : ℂ) * (sumGridR n (G · ω) : ℂ) +
      (v : ℂ) * (sumGridN n (I · ω) : ℂ)) * Complex.I) =
      Complex.exp ((v : ℂ) * (wt : ℂ) * Complex.I) * (ind_b ω * Zprod_b ω) := by
    by_cases hω : β ω = b
    · simp only [ind_b, hω, ↓reduceIte, one_mul, h_sum_G ω hω, h_sum_I ω hω]
      have hprod : Zprod_b ω = Complex.exp ((u : ℂ) * ((∑ p : Fin n × Fin n,
          if b p then Z (p.1.1, p.2.1) ω else 0 : ℝ) : ℂ) * Complex.I) := by
        dsimp only [Zprod_b]; rw [Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul,
          Complex.exp_sum]
        exact Finset.prod_congr rfl fun p _ ↦ by cases b p <;> simp
      rw [hprod, ← Complex.exp_add]; congr 1; ring
    · simp [ind_b, hω]
  have hR_eq (ω : Ω) : ind_b ω * (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) *
      Complex.I)) ^ sumGridN n (I · ω) =
      ind_b ω * (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)) ^ wt := by
    by_cases hω : β ω = b <;> simp [ind_b, hω, h_sum_I]
  let sel (f : ℕ × ℕ → ℕ) (p : Fin n × Fin n) : Bool := decide (f (p.1.1, p.2.1) = 1)
  have hsel : Measurable sel := Measurable.of_eval fun p ↦
    (measurable_of_countable (fun k : ℕ ↦ decide (k = 1))).comp (measurable_pi_apply (p.1.1, p.2.1))
  let ind_fn (f : ℕ × ℕ → ℕ) : ℂ := if sel f = b then 1 else 0
  have hind_fn : Measurable ind_fn :=
    Measurable.ite (hsel (measurableSet_singleton b)) measurable_const measurable_const
  let zfac (p : Fin n × Fin n) (g : ℕ × ℕ → ℝ) : ℂ :=
    if b p then Complex.exp ((u : ℂ) * (g (p.1.1, p.2.1) : ℂ) * Complex.I) else 1
  have hzfac (p : Fin n × Fin n) : Measurable (zfac p) := by
    by_cases hb : b p
    · simp only [zfac, hb, ↓reduceIte]
      exact (meas_cexp_mul u).comp (measurable_pi_apply (p.1.1, p.2.1))
    · simp [zfac, hb]
  let zprod_fn (g : ℕ × ℕ → ℝ) : ℂ := ∏ p : Fin n × Fin n, zfac p g
  have hzprod_fn : Measurable zprod_fn := Finset.measurable_prod _ fun p _ ↦ hzfac p
  have hind_indep : IndepFun ind_b Zprod_b P := by
    change IndepFun (ind_fn ∘ fun ω p ↦ I p ω) (zprod_fn ∘ fun ω p ↦ Z p ω) P
    exact hIZ.comp hind_fn hzprod_fn
  have hβ_m : Measurable β := Measurable.of_eval fun p ↦
    (measurable_of_countable (fun k : ℕ ↦ decide (k = 1))).comp (hI.measurable (p.1.1, p.2.1))
  have hind_m : AEStronglyMeasurable ind_b P := (Measurable.ite
    (hβ_m (measurableSet_singleton b)) measurable_const measurable_const).aestronglyMeasurable
  have hZprod_m : AEStronglyMeasurable Zprod_b P := (Finset.measurable_prod _ fun p _ ↦ by
    by_cases hb : b p
    · simp only [hb, ↓reduceIte]; exact (meas_cexp_mul u).comp (hZ.measurable (p.1.1, p.2.1))
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]; exact measurable_const).aestronglyMeasurable
  change ∫ ω, ind_b ω * _ ∂P = ∫ ω, ind_b ω * _ ∂P
  simp_rw [hind_eq, hR_eq, integral_const_mul, hind_indep.integral_fun_mul_eq_mul_integral hind_m
    hZprod_m, integral_mul_const]
  dsimp only [Zprod_b]
  rw [zprod_integral_eq hZ.measurable hZ_indep hZ_ident b u]
  rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, mul_comm (Complex.exp _)]
  congr 1; rw [mul_pow, ← Complex.exp_nat_mul]; congr 2; ring

private lemma charFun_singleEvent_eq {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ}
    {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ} {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ}
    {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P) (n k : ℕ) (u v : ℝ) :
    ∫ ω, Complex.exp (((u : ℂ) * (eventLoss Gₖ n k ω : ℂ) +
        (v : ℂ) * (sumGridN n (Iₖ k · ω) : ℂ)) * Complex.I) ∂P =
      ∫ ω, (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)) ^
        sumGridN n (Iₖ k · ω) ∂P := by
  have := h4.isProbabilityMeasure
  let z : ℂ := charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)
  let L_fn (x : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) : ℂ :=
    Complex.exp (((u : ℂ) * (sumGridR n x.1 : ℂ) + (v : ℂ) * (sumGridN n x.2.1 : ℂ)) *
      Complex.I)
  let R_fn (x : (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) : ℂ := z ^ sumGridN n x.2.1
  have hL_m : Measurable L_fn := (meas_cexp_lin u v).comp
    ((meas_sumGridR n).comp measurable_fst |>.prodMk
      ((meas_sumGridN n).comp (measurable_fst.comp measurable_snd)))
  have hR_m : Measurable R_fn := (measurable_of_countable (fun m : ℕ ↦ z ^ m)).comp
    ((meas_sumGridN n).comp (measurable_fst.comp measurable_snd))
  have hLid : ∫ ω, Complex.exp (((u : ℂ) * (eventLoss Gₖ n k ω : ℂ) +
      (v : ℂ) * (sumGridN n (Iₖ k · ω) : ℂ)) * Complex.I) ∂P =
      ∫ ω, L_fn (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω) ∂P := by
    simp_rw [eventLoss_def]; exact ((h4.identDistrib_triple k).comp hL_m).integral_eq
  have hRid : ∫ ω, z ^ sumGridN n (Iₖ k · ω) ∂P =
      ∫ ω, R_fn (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω) ∂P :=
    ((h4.identDistrib_triple k).comp hR_m).integral_eq
  rw [hLid, hRid]
  let B := Fin n × Fin n → Bool
  let β (ω : Ω) (p : Fin n × Fin n) : Bool := decide (I (p.1.1, p.2.1) ω = 1)
  have hβ_m : Measurable β := Measurable.of_eval fun p ↦
    (measurable_of_countable (fun m : ℕ ↦ decide (m = 1))).comp
      (h4.isLossIndicators.measurable (p.1.1, p.2.1))
  have hz_bd : ‖z‖ ≤ 1 := by
    have : IsProbabilityMeasure (P.map (Z (0, 0))) := (Measure.isProbabilityMeasure_map_iff
      (h4.isLossExpenditures.measurable (0, 0)).aemeasurable).mpr inferInstance
    exact norm_charFun_cexp_le u v
  have ht_m : Measurable fun ω ↦ (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω) :=
    (Measurable.of_eval h4.measurable_prototype).prodMk ((Measurable.of_eval
      h4.isLossIndicators.measurable).prodMk (Measurable.of_eval h4.isLossExpenditures.measurable))
  have hsplit (F : ((ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) → ℂ) (hF : Measurable F)
      (hbd : ∀ ω, ‖F (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)‖ ≤ 1) :
      ∫ ω, F (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω) ∂P =
        ∑ b : B, ∫ ω, (if β ω = b then (1 : ℂ) else 0) *
          F (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω) ∂P := by
    rw [show (fun ω ↦ F (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω)) =
        fun ω ↦ ∑ b : B, (if β ω = b then (1 : ℂ) else 0) *
          F (fun p ↦ G p ω, fun p ↦ I p ω, fun p ↦ Z p ω) by
      ext ω; simp only [← Finset.sum_mul,
        show (∑ b : B, if β ω = b then (1 : ℂ) else 0) = 1 by
          rw [Finset.sum_eq_single (β ω)] <;> simp [eq_comm]]; simp only [one_mul],
      integral_finsetSum]
    exact fun b _ ↦ Integrable.of_bound ((Measurable.ite (hβ_m (measurableSet_singleton b))
      measurable_const measurable_const).mul (hF.comp ht_m)).aestronglyMeasurable 1
      (.of_forall fun ω ↦ by by_cases hω : β ω = b <;> simp [hω, hbd ω])
  rw [hsplit L_fn hL_m fun _ ↦ norm_cexp_lin_le u v _ _,
    hsplit R_fn hR_m fun ω ↦ norm_pow_le_one hz_bd _]
  exact Finset.sum_congr rfl fun b _ ↦ charFun_singleEvent_proto_b h4.isLossIndicators
    h4.isLossExpenditures h4.eq_actualLoss hIZ hZ_indep hZ_ident b u v

private lemma charFun_fixedCount_eq {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ}
    {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ} {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ}
    {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P) (n η : ℕ) (u v : ℝ) :
    ∫ ω, Complex.exp (((u : ℂ) * (fixedCountTotalLoss Gₖ n η ω : ℂ) +
        (v : ℂ) * ((∑ k ∈ Finset.range η, sumGridN n (Iₖ k · ω) : ℕ) : ℂ)) *
        Complex.I) ∂P =
      ∫ ω, (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)) ^
        (∑ k ∈ Finset.range η, sumGridN n (Iₖ k · ω)) ∂P := by
  have := h4.isProbabilityMeasure
  let z : ℂ := charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)
  let L_k (k : Fin η) (ω : Ω) : ℂ := Complex.exp (((u : ℂ) * (sumGridR n (Gₖ k.1 · ω) : ℂ) +
    (v : ℂ) * (sumGridN n (Iₖ k.1 · ω) : ℂ)) * Complex.I)
  let R_k (k : Fin η) (ω : Ω) : ℂ := z ^ sumGridN n (Iₖ k.1 · ω)
  have hL_indep : iIndepFun L_k P := (h4.iIndepFun_triple.precomp Fin.val_injective).comp
    (fun _ x ↦ Complex.exp (((u : ℂ) * (sumGridR n x.1 : ℂ) +
      (v : ℂ) * (sumGridN n x.2.1 : ℂ)) * Complex.I))
    fun _ ↦ (meas_cexp_lin u v).comp ((meas_sumGridR n).comp measurable_fst |>.prodMk
      ((meas_sumGridN n).comp (measurable_fst.comp measurable_snd)))
  have hR_indep : iIndepFun R_k P := (h4.iIndepFun_triple.precomp Fin.val_injective).comp
    (fun _ x ↦ z ^ sumGridN n x.2.1) fun _ ↦ (measurable_of_countable (fun m : ℕ ↦ z ^ m)).comp
      ((meas_sumGridN n).comp (measurable_fst.comp measurable_snd))
  have hL_m (k : Fin η) : AEStronglyMeasurable (L_k k) P := ((meas_cexp_lin u v).comp
    (((meas_sumGridR n).comp (Measurable.of_eval (h4.measurable_copy k.1))).prodMk
      ((meas_sumGridN n).comp (Measurable.of_eval
        (h4.isLossIndicators_copy k.1).measurable)))).aestronglyMeasurable
  have hR_m (k : Fin η) : AEStronglyMeasurable (R_k k) P :=
    ((measurable_of_countable (fun m : ℕ ↦ z ^ m)).comp ((meas_sumGridN n).comp
      (Measurable.of_eval (h4.isLossIndicators_copy k.1).measurable))).aestronglyMeasurable
  have hL_prod : (fun ω ↦ Complex.exp (((u : ℂ) * (fixedCountTotalLoss Gₖ n η ω : ℂ) +
      (v : ℂ) * ((∑ k ∈ Finset.range η, sumGridN n (Iₖ k · ω) : ℕ) : ℂ)) * Complex.I)) =
      fun ω ↦ ∏ k : Fin η, L_k k ω := by
    ext ω; simp only [L_k, fixedCountTotalLoss_eq_sum_eventLoss, eventLoss_def, sumGridR,
      sumGridN, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Complex.ofReal_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.sum_mul, Complex.exp_sum]
  have hR_prod : (fun ω ↦ z ^ (∑ k ∈ Finset.range η, sumGridN n (Iₖ k · ω))) =
      fun ω ↦ ∏ k : Fin η, R_k k ω := by
    ext ω; simp only [R_k, ← Fin.sum_univ_eq_sum_range, Finset.prod_pow_eq_pow_sum]
  rw [hL_prod, hR_prod, hL_indep.integral_fun_prod_eq_prod_integral hL_m,
    hR_indep.integral_fun_prod_eq_prod_integral hR_m]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simpa only [L_k, sumGridR, ← eventLoss_def] using
    charFun_singleEvent_eq h4 hIZ hZ_indep hZ_ident n k.1 u v

private lemma charFun_totalLoss_claimCount_eq {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ}
    {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ} {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ}
    {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P) (n : ℕ) (t : ℝ≥0) (u v : ℝ) :
    ∫ ω, Complex.exp (((u : ℂ) * (totalLoss Gₖ N n t ω : ℂ) +
        (v : ℂ) * (claimCount Iₖ N n t ω : ℂ)) * Complex.I) ∂P =
      ∫ ω, (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)) ^
        claimCount Iₖ N n t ω ∂P := by
  have := h4.isProbabilityMeasure
  let z : ℂ := charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)
  have hz_bd : ‖z‖ ≤ 1 := by
    have : IsProbabilityMeasure (P.map (Z (0, 0))) := (Measure.isProbabilityMeasure_map_iff
      (h4.isLossExpenditures.measurable (0, 0)).aemeasurable).mpr inferInstance
    exact norm_charFun_cexp_le u v
  have hN_aem := aem_counting_a3 h3 t
  have hM_aem := aem_claimCount (fun k p ↦ (h4.isLossIndicators_copy k).measurable p) hN_aem n
  have hsumL := integral_counting_split hN_aem (((meas_cexp_lin u v).comp_aemeasurable
    ((aem_totalLoss_a3 h3 h4 n t).prodMk hM_aem)).aestronglyMeasurable)
    fun ω ↦ norm_cexp_lin_le u v _ _
  have hsumR := integral_counting_split hN_aem (((measurable_of_countable
    (fun m : ℕ ↦ z ^ m)).comp_aemeasurable hM_aem).aestronglyMeasurable)
    fun ω ↦ norm_pow_le_one hz_bd _
  refine hsumL.unique (hsumR.congr_fun fun η ↦ ?_)
  let s : Set Ω := N t ⁻¹' {η}
  have hs_null := hN_aem.nullMeasurableSet_preimage (measurableSet_singleton η)
  let Φ₁ (x : ℕ → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) : ℝ :=
    ∑ k ∈ Finset.range η, sumGridR n (x k).1
  let Φ₂ (x : ℕ → (ℕ × ℕ → ℝ) × (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) : ℕ :=
    ∑ k ∈ Finset.range η, sumGridN n (x k).2.1
  have hΦ₁ : Measurable Φ₁ := Finset.measurable_sum _ fun k _ ↦
    (meas_sumGridR n).comp (measurable_fst.comp (measurable_pi_apply k))
  have hΦ₂ : Measurable Φ₂ := Finset.measurable_sum _ fun k _ ↦
    (meas_sumGridN n).comp ((measurable_fst.comp measurable_snd).comp (measurable_pi_apply k))
  let Y (ω : Ω) k := (fun p ↦ Gₖ k p ω, fun p ↦ Iₖ k p ω, fun p ↦ Zₖ k p ω)
  have hYm : Measurable Y :=
    Measurable.of_eval fun k ↦ (Measurable.of_eval (h4.measurable_copy k)).prodMk
    ((Measurable.of_eval (h4.isLossIndicators_copy k).measurable).prodMk
      (Measurable.of_eval (h4.isLossExpenditures_copy k).measurable))
  have hNY : IndepFun (N t) Y P :=
    h4.indepFun_counting_copies.comp (measurable_pi_apply t) measurable_id
  have haeL : (fun ω ↦ Complex.exp (((u : ℂ) * (totalLoss Gₖ N n t ω : ℂ) +
      (v : ℂ) * (claimCount Iₖ N n t ω : ℂ)) * Complex.I)) =ᵐ[P.restrict s]
      fun ω ↦ Complex.exp (((u : ℂ) * (Φ₁ (Y ω) : ℂ) + (v : ℂ) * (Φ₂ (Y ω) : ℂ)) * Complex.I) := by
    filter_upwards [ae_restrict_mem₀ hs_null] with ω hω
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [Φ₁, Φ₂, Y, sumGridR, sumGridN, ← eventLoss_def,
      ← fixedCountTotalLoss_eq_sum_eventLoss,
      totalLoss_eq_fixedCountTotalLoss, claimCount_def, hω]
  have haeR : (fun ω ↦ z ^ claimCount Iₖ N n t ω) =ᵐ[P.restrict s] fun ω ↦ z ^ Φ₂ (Y ω) := by
    filter_upwards [ae_restrict_mem₀ hs_null] with ω hω
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω
    simp only [Φ₂, Y, sumGridN, claimCount_def, hω]
  have hg₂ : Measurable fun x ↦ z ^ Φ₂ x :=
    (measurable_of_countable (fun m : ℕ ↦ z ^ m)).comp hΦ₂
  have hg₁ : Measurable fun x ↦
      Complex.exp (((u : ℂ) * (Φ₁ x : ℂ) + (v : ℂ) * (Φ₂ x : ℂ)) * Complex.I) :=
    (meas_cexp_lin u v).comp (hΦ₁.prodMk hΦ₂)
  dsimp only [Function.comp_apply]
  rw [integral_congr_ae haeR, integral_congr_ae haeL,
    setIntegral_indepFun_comp hN_aem hYm.aemeasurable hNY hg₂ η,
    setIntegral_indepFun_comp hN_aem hYm.aemeasurable hNY hg₁ η]
  refine congrArg ((P.real s : ℂ) * ·) ?_
  dsimp only [Φ₁, Φ₂, Y, sumGridR, z]
  simp only [← eventLoss_def, ← fixedCountTotalLoss_eq_sum_eventLoss]
  exact charFun_fixedCount_eq h4 hIZ hZ_indep hZ_ident n η u v

private lemma charFun_collectiveSum_eq {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : ℕ × ℕ → Ω → ℝ} {Ztilde : ℕ → Ω' → ℝ} {M_t : Ω' → ℕ}
    [IsProbabilityMeasure P] (hZ0_aem : AEMeasurable (Z (0, 0)) P) (hMt_aem : AEMeasurable M_t P')
    (hZtilde_indep : iIndepFun Ztilde P')
    (hZtilde_ident : ∀ i, IdentDistrib (Ztilde i) (Z (0, 0)) P' P)
    (hMZ_indep : IndepFun M_t (fun ω' i ↦ Ztilde i ω') P') (u v : ℝ) :
    ∫ ω', Complex.exp (((u : ℂ) * (∑ i ∈ Finset.range (M_t ω'), Ztilde i ω' : ℝ) +
        (v : ℂ) * ((M_t ω' : ℕ) : ℂ)) * Complex.I) ∂P' =
      ∫ ω', (charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)) ^ M_t ω' ∂P' := by
  let z : ℂ := charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)
  have hz_bd : ‖z‖ ≤ 1 := by
    have : IsProbabilityMeasure (P.map (Z (0, 0))) :=
      (Measure.isProbabilityMeasure_map_iff hZ0_aem).mpr inferInstance
    exact norm_charFun_cexp_le u v
  have hZ_aem (i : ℕ) : AEMeasurable (Ztilde i) P' := (hZtilde_ident i).aemeasurable_fst
  have hsumL := integral_counting_split hMt_aem (((meas_cexp_lin u v).comp_aemeasurable
    ((aem_range_sum hMt_aem hZ_aem).prodMk hMt_aem)).aestronglyMeasurable)
    fun ω' ↦ norm_cexp_lin_le u v _ _
  have hsumR := integral_counting_split hMt_aem (((measurable_of_countable
    (fun m : ℕ ↦ z ^ m)).comp_aemeasurable hMt_aem).aestronglyMeasurable)
    fun ω' ↦ norm_pow_le_one hz_bd _
  refine hsumL.unique (hsumR.congr_fun fun m ↦ ?_)
  let s : Set Ω' := M_t ⁻¹' {m}
  have hs_null := hMt_aem.nullMeasurableSet_preimage (measurableSet_singleton m)
  let Φ (x : ℕ → ℝ) : ℂ := Complex.exp (((u : ℂ) * (∑ i ∈ Finset.range m, x i : ℝ) +
    (v : ℂ) * ((m : ℕ) : ℂ)) * Complex.I)
  have hΦ_m : Measurable Φ := (meas_cexp_lin u v).comp
    (((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i :
      Measurable fun x : ℕ → ℝ ↦ ∑ i ∈ Finset.range m, x i)).prodMk measurable_const)
  have haeL : (fun ω' ↦ Complex.exp (((u : ℂ) * (∑ i ∈ Finset.range (M_t ω'), Ztilde i ω' : ℝ) +
      (v : ℂ) * ((M_t ω' : ℕ) : ℂ)) * Complex.I)) =ᵐ[P'.restrict s]
      fun ω' ↦ Φ (fun i ↦ Ztilde i ω') := by
    filter_upwards [ae_restrict_mem₀ hs_null] with ω' hω'
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω'; simp only [Φ, hω']
  have haeR : (fun ω' ↦ z ^ M_t ω') =ᵐ[P'.restrict s] fun _ ↦ z ^ m := by
    filter_upwards [ae_restrict_mem₀ hs_null] with ω' hω'
    rw [Set.mem_preimage, Set.mem_singleton_iff] at hω'; rw [hω']
  have hprod_int : ∫ ω', Φ (fun i ↦ Ztilde i ω') ∂P' = z ^ m := by
    let fac (i : Fin m) (ω' : Ω') : ℂ := Complex.exp ((u : ℂ) * (Ztilde i.1 ω' : ℂ) * Complex.I)
    have hfac_indep : iIndepFun fac P' := (hZtilde_indep.precomp Fin.val_injective).comp
      (fun _ x ↦ Complex.exp ((u : ℂ) * (x : ℂ) * Complex.I)) fun _ ↦ meas_cexp_mul u
    have hfac_val (i : Fin m) : ∫ ω', fac i ω' ∂P' = charFun (P.map (Z (0, 0))) u := by
      rw [charFun_apply_real, integral_map hZ0_aem (meas_cexp_mul u).aestronglyMeasurable]
      exact ((hZtilde_ident i.1).comp (meas_cexp_mul u)).integral_eq
    have hΦ_eq : (fun ω' ↦ Φ (fun i ↦ Ztilde i ω')) =
        fun ω' ↦ Complex.exp ((v : ℂ) * ((m : ℕ) : ℂ) * Complex.I) * ∏ i : Fin m, fac i ω' := by
      ext ω'; dsimp only [Φ, fac]
      rw [← Fin.sum_univ_eq_sum_range, Complex.ofReal_sum, Finset.mul_sum, add_mul, Finset.sum_mul,
        Complex.exp_add, Complex.exp_sum, mul_comm (Complex.exp ((v : ℂ) * ((m : ℕ) : ℂ) *
        Complex.I))]
    rw [hΦ_eq, integral_const_mul, hfac_indep.integral_fun_prod_eq_prod_integral fun i ↦
      ((meas_cexp_mul u).comp_aemeasurable (hZ_aem i.1)).aestronglyMeasurable]
    simp_rw [hfac_val, Finset.prod_const, Finset.card_fin]
    rw [show z ^ m = (charFun (P.map (Z (0, 0))) u) ^ m *
        (Complex.exp ((v : ℂ) * Complex.I)) ^ m by simp [z, mul_pow],
      ← Complex.exp_nat_mul, mul_comm]; congr 2; ring
  dsimp only [Function.comp_apply]
  rw [integral_congr_ae haeR, integral_congr_ae haeL,
    setIntegral_indepFun_comp hMt_aem (aemeasurable_pi_iff.mpr hZ_aem) hMZ_indep hΦ_m m,
    hprod_int, setIntegral_const, Complex.real_smul]

private lemma thmrel_of_pointwise {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ}
    {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ} {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ}
    {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ztilde : ℕ → Ω' → ℝ} {M_t : Ω' → ℕ} (n : ℕ) (t : ℝ≥0)
    (hMt_ident : IdentDistrib M_t (claimCount Iₖ N n t) P' P)
    (hZtilde_indep : iIndepFun Ztilde P')
    (hZtilde_ident : ∀ i, IdentDistrib (Ztilde i) (Z (0, 0)) P' P)
    (hMZtilde_indep : IndepFun M_t (fun ω' i ↦ Ztilde i ω') P') :
    IdentDistrib
      (fun ω ↦ (totalLoss Gₖ N n t ω, claimCount Iₖ N n t ω))
      (fun ω' ↦ (∑ i ∈ Finset.range (M_t ω'), Ztilde i ω', M_t ω')) P P' := by
  have := h4.isProbabilityMeasure
  let f₁ (ω : Ω) : ℝ × ℕ := (totalLoss Gₖ N n t ω, claimCount Iₖ N n t ω)
  let f₂ (ω' : Ω') : ℝ × ℕ := (∑ i ∈ Finset.range (M_t ω'), Ztilde i ω', M_t ω')
  have hf₁ : AEMeasurable f₁ P := (aem_totalLoss_a3 h3 h4 n t).prodMk
    (aem_claimCount (fun k p ↦ (h4.isLossIndicators_copy k).measurable p) (aem_counting_a3 h3 t) n)
  have hf₂ : AEMeasurable f₂ P' := (aem_range_sum hMt_ident.aemeasurable_fst fun i ↦
    (hZtilde_ident i).aemeasurable_fst).prodMk hMt_ident.aemeasurable_fst
  let φ : ℝ × ℕ → ℝ × ℝ := Prod.map id (Nat.cast : ℕ → ℝ)
  have hφ_emb : MeasurableEmbedding φ :=
    MeasurableEmbedding.id.prodMap (MeasurableEmbedding.natCast (α := ℝ))
  have hmap_real : (P.map f₁).map φ = (P'.map f₂).map φ := by
    refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
    let u : ℝ := L (1, 0); let v : ℝ := L (0, 1)
    have hL_eval (x y : ℝ) : L (x, y) = u * x + v * y := by
      rw [show (x, y) = x • (1, 0) + y • (0, 1) by ext <;> simp, map_add, map_smul, map_smul,
        smul_eq_mul, smul_eq_mul]; dsimp only [u, v]; ring
    have hgL : Measurable fun p : ℝ × ℝ ↦ Complex.exp ((L p : ℂ) * Complex.I) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul continuous_const)).measurable
    rw [charFunDual_apply, charFunDual_apply,
      AEMeasurable.map_map_of_aemeasurable hφ_emb.measurable.aemeasurable hf₁,
      AEMeasurable.map_map_of_aemeasurable hφ_emb.measurable.aemeasurable hf₂,
      integral_map (hφ_emb.measurable.comp_aemeasurable hf₁) hgL.aestronglyMeasurable,
      integral_map (hφ_emb.measurable.comp_aemeasurable hf₂) hgL.aestronglyMeasurable]
    have hL1 (ω : Ω) : Complex.exp ((L (φ (f₁ ω)) : ℂ) * Complex.I) =
        Complex.exp (((u : ℂ) * (totalLoss Gₖ N n t ω : ℂ) +
          (v : ℂ) * (claimCount Iₖ N n t ω : ℂ)) * Complex.I) := by
      simp only [φ, Prod.map_apply, id_eq, f₁, hL_eval]; push_cast; ring_nf
    have hL2 (ω' : Ω') : Complex.exp ((L (φ (f₂ ω')) : ℂ) * Complex.I) =
        Complex.exp (((u : ℂ) * (∑ i ∈ Finset.range (M_t ω'), Ztilde i ω' : ℝ) +
          (v : ℂ) * ((M_t ω' : ℕ) : ℂ)) * Complex.I) := by
      simp only [φ, Prod.map_apply, id_eq, f₂, hL_eval]; push_cast; ring_nf
    simp_rw [Function.comp_apply, hL1, hL2]
    rw [charFun_totalLoss_claimCount_eq h3 h4 hIZ hZ_indep hZ_ident n t u v,
      charFun_collectiveSum_eq (h4.isLossExpenditures.measurable (0, 0)).aemeasurable
        hMt_ident.aemeasurable_fst hZtilde_indep hZtilde_ident hMZtilde_indep u v]
    let z : ℂ := charFun (P.map (Z (0, 0))) u * Complex.exp ((v : ℂ) * Complex.I)
    exact (hMt_ident.symm.comp (measurable_of_countable (fun m : ℕ ↦ z ^ m))).integral_eq
  exact ⟨hf₁, hf₂, hφ_emb.map_injective hmap_real⟩

/-- **Theorem 14** (Section 3.5): when conditional loss expenditures `Z` are i.i.d. and
independent of `I`, `(totalLoss Gₖ N n t, claimCount Iₖ N n t)` has the same joint distribution
as a classical collective risk model `(∑ i ∈ range (M_count t), Ztilde i, M_count t)`. -/
theorem thmrel
    {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (_h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Ztilde : ℕ → Ω' → ℝ} {M_count : ℝ≥0 → Ω' → ℕ} {n : ℕ}
    (hM_ident : IdentDistrib (fun ω' t ↦ M_count t ω') (fun ω t ↦ claimCount Iₖ N n t ω) P' P)
    (hZtilde_indep : iIndepFun Ztilde P')
    (hZtilde_ident : ∀ i, IdentDistrib (Ztilde i) (Z (0, 0)) P' P)
    (hMZtilde_indep : IndepFun (fun ω' t ↦ M_count t ω') (fun ω' i ↦ Ztilde i ω') P')
    (t : ℝ≥0) :
    IdentDistrib
      (fun ω ↦ (totalLoss Gₖ N n t ω, claimCount Iₖ N n t ω))
      (fun ω' ↦ (∑ i ∈ Finset.range (M_count t ω'), Ztilde i ω', M_count t ω')) P P' :=
  thmrel_of_pointwise h3 h4 hIZ hZ_indep hZ_ident n t (hM_ident.comp (measurable_pi_apply t))
    hZtilde_indep hZtilde_ident (hMZtilde_indep.comp (measurable_pi_apply t) measurable_id)

/-- Same-space specialization of **Theorem 14** (Section 3.5), with `P' = P` and
`M_count = claimCount Iₖ N n`. -/
theorem thmrel_sameSpace
    {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (_h1 : Assumption1 P G) (_h2 : Assumption2 P G)
    (h3 : Assumption3 P N) (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ)
    (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hZ_indep : iIndepFun (fun p : ℕ × ℕ ↦ fun ω ↦ Z p ω) P)
    (hZ_ident : ∀ p, IdentDistrib (Z p) (Z (0, 0)) P P)
    {Ztilde : ℕ → Ω → ℝ} {n : ℕ}
    (hZtilde_indep : iIndepFun Ztilde P)
    (hZtilde_ident : ∀ i, IdentDistrib (Ztilde i) (Z (0, 0)) P P)
    (hMZtilde_indep : IndepFun (fun ω t ↦ claimCount Iₖ N n t ω) (fun ω i ↦ Ztilde i ω) P)
    (t : ℝ≥0) :
    IdentDistrib
      (fun ω ↦ (totalLoss Gₖ N n t ω, claimCount Iₖ N n t ω))
      (fun ω ↦ (∑ i ∈ Finset.range (claimCount Iₖ N n t ω), Ztilde i ω,
        claimCount Iₖ N n t ω)) P P :=
  have := h4.isProbabilityMeasure
  thmrel_of_pointwise h3 h4 hIZ hZ_indep hZ_ident n t
    (IdentDistrib.refl (aem_claimCount (fun k p ↦ (h4.isLossIndicators_copy k).measurable p)
      (aem_counting_a3 h3 t) n))
    hZtilde_indep hZtilde_ident (hMZtilde_indep.comp (measurable_pi_apply t) measurable_id)

end CollectiveModelEquivalence

/-! ## Remark 15 (Section 3.5): Binomial and Poisson Claim-Count Specializations -/
section Remark4

variable {Ω : Type*}

/-- **Remark 15** (Section 3.5, diagonal reduction): when off-diagonal transmission
indicators vanish, the claim
count reduces to the sum of diagonal infection indicators. -/
theorem rmk4_claimCount_eq_diag (Iₖ : ℕ → ℕ × ℕ → Ω → ℕ) (N : ℝ≥0 → Ω → ℕ)
    (n : ℕ) (t : ℝ≥0) {ω : Ω} (hdiag : ∀ k i j, i ≠ j → Iₖ k (i, j) ω = 0) :
    claimCount Iₖ N n t ω =
      ∑ k ∈ Finset.range (N t ω), ∑ i ∈ Finset.range n, Iₖ k (i, i) ω := by
  rw [claimCount_def]; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i hi ↦
    Finset.sum_eq_single i (fun j _ hji ↦ hdiag k i j hji.symm) fun hni ↦ absurd hi hni

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **Remark 15(a)** (Section 3.5): when `N t ≡ 1`, off-diagonal indicators vanish, and
diagonal indicators are
i.i.d. Bernoulli(`pJ`), `claimCount Iₖ N n t` has the Binomial(`n`, `pJ`) law. -/
theorem rmk4_a
    {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {n : ℕ} {t : ℝ≥0} (hN : ∀ ω, N t ω = 1)
    (hdiag : ∀ k i j ω, i ≠ j → Iₖ k (i, j) ω = 0) (hind : iIndepFun (fun i ω ↦ I (i, i) ω) P)
    {pJ : ℝ} (hp0 : 0 ≤ pJ) (hp1 : pJ ≤ 1) (hp : ∀ i, P.real {ω | I (i, i) ω = 1} = pJ) :
    HasLaw (claimCount Iₖ N n t) (binomial n ⟨pJ, hp0, hp1⟩) P := by
  have := h4.isProbabilityMeasure; let p : unitInterval := ⟨pJ, hp0, hp1⟩
  have hI_law (i : ℕ) : HasLaw (fun ω ↦ I (i, i) ω) (bernoulliMeasure (1 : ℕ) 0 p) P := by
    let s : Set Ω := {ω | I (i, i) ω = 1}
    have h_ind : (fun ω ↦ I (i, i) ω) = s.indicator (1 : Ω → ℕ) := by
      ext ω; by_cases hω : I (i, i) ω = 1
      · simp [s, hω]
      · simp [s, (h4.isLossIndicators.zero_or_one (i, i) ω).resolve_right hω]
    have hl := hasLaw_indicator_one_bernoulliMeasure (P := P) (M := ℕ)
      ((h4.isLossIndicators.measurable (i, i)) (measurableSet_singleton 1)).nullMeasurableSet
    change HasLaw (s.indicator (1 : Ω → ℕ)) _ P at hl
    rw [← h_ind] at hl; convert hl using 2; exact Subtype.ext (hp i).symm
  have hfin_law : HasLaw (fun ω ↦ ∑ i : Fin n, I (i.1, i.1) ω) (binomial n p) P := by
    simpa only [Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
      (hind.precomp Fin.val_injective) fun i : Fin n ↦ hI_law i.1
  have hid0 : IdentDistrib (fun ω ↦ ∑ i ∈ Finset.range n, Iₖ 0 (i, i) ω)
      (fun ω ↦ ∑ i ∈ Finset.range n, I (i, i) ω) P P := (h4.identDistrib_triple 0).comp
    (((Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply (i, i) :
      Measurable fun x : ℕ × ℕ → ℕ ↦ ∑ i ∈ Finset.range n, x (i, i))).comp
      (measurable_fst.comp measurable_snd))
  rw [show claimCount Iₖ N n t = fun ω ↦ ∑ i ∈ Finset.range n, Iₖ 0 (i, i) ω by
    ext ω; rw [rmk4_claimCount_eq_diag Iₖ N n t (fun k i j h ↦ hdiag k i j ω h), hN ω,
      Finset.sum_range_one]]
  refine hid0.symm.hasLaw ?_
  change HasLaw (fun ω ↦ ∑ i ∈ Finset.range n, I (i, i) ω) (binomial n p) P
  convert hfin_law using 1
  ext ω; exact (Fin.sum_univ_eq_sum_range (fun i ↦ I (i, i) ω) n).symm

/-- **Remark 15(b)** (Section 3.5): when `N` is a homogeneous Poisson process with rate `r`,
`n = 1`, and
`P(I (0, 0) = 1) = 1`, `claimCount Iₖ N 1 t` has law `poissonMeasure (r * t)`. -/
theorem rmk4_b
    {N : ℝ≥0 → Ω → ℕ} {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} {G : ℕ × ℕ → Ω → ℝ}
    {Iₖ : ℕ → ℕ × ℕ → Ω → ℕ} {Zₖ : ℕ → ℕ × ℕ → Ω → ℝ} {Gₖ : ℕ → ℕ × ℕ → Ω → ℝ}
    (h4 : Assumption4 P N I Z G Iₖ Zₖ Gₖ) {r : ℝ≥0} (hN : IsHomogeneousPoissonProcess P N r)
    (hI0 : P.real {ω | I (0, 0) ω = 1} = 1) (t : ℝ≥0) :
    HasLaw (claimCount Iₖ N 1 t) (poissonMeasure (r * t)) P := by
  have := h4.isProbabilityMeasure
  have hae_k (k : ℕ) : ∀ᵐ ω ∂P, Iₖ k (0, 0) ω = 1 := by
    have hprob := ((h4.identDistrib_triple k).comp ((measurable_pi_apply (0, 0)).comp
      (measurable_fst.comp measurable_snd))).measure_mem_eq (measurableSet_singleton 1)
    change P (Iₖ k (0, 0) ⁻¹' {1}) = P {ω | I (0, 0) ω = 1} at hprob
    have hP1 : P {ω | I (0, 0) ω = 1} = 1 := by
      rw [← ofReal_measureReal, hI0, ENNReal.ofReal_one]
    rw [hP1] at hprob
    rw [ae_iff, show {ω | Iₖ k (0, 0) ω ≠ 1} = (Iₖ k (0, 0) ⁻¹' {1})ᶜ by ext; simp]
    simpa only [hprob, measure_univ, tsub_self] using
      measure_compl ((h4.isLossIndicators_copy k).measurable (0, 0) (measurableSet_singleton 1))
        (measure_ne_top P _)
  have hae_claim : claimCount Iₖ N 1 t =ᵐ[P] N t := by
    filter_upwards [ae_all_iff.mpr hae_k] with ω hω
    simp only [claimCount_def, Finset.sum_range_one, hω, Finset.sum_const, Finset.card_range,
      smul_eq_mul, mul_one]
  exact (hN.hasLaw_eval t).congr hae_claim

end Remark4

/-! ## Section 2.4: Inheritance of Joint Exchangeability and Dissociation -/
section Inheritance

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

private lemma map_prodProdProdComm_eq {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ₁ : Measure A) (μ₂ : Measure B) (ν₁ : Measure C) (ν₂ : Measure D)
    [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] :
    ((μ₁.prod μ₂).prod (ν₁.prod ν₂)).map
        (fun x : (A × B) × (C × D) ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))) =
      (μ₁.prod ν₁).prod (μ₂.prod ν₂) := by
  let swap : (A × B) × (C × D) → (A × C) × (B × D) := fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hswap : Measurable swap :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  refine Measure.ext fun E hE ↦ ?_
  let f : (A × C) × (B × D) → ℝ≥0∞ := E.indicator 1
  have hf : Measurable f := measurable_one.indicator hE
  rw [Measure.map_apply hswap hE, ← lintegral_indicator_one hE,
    ← lintegral_indicator_one (hswap hE)]
  change ∫⁻ x, (swap ⁻¹' E).indicator (1 : (A × B) × (C × D) → ℝ≥0∞) x
      ∂((μ₁.prod μ₂).prod (ν₁.prod ν₂)) = ∫⁻ z, f z ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂))
  rw [show (swap ⁻¹' E).indicator (1 : (A × B) × (C × D) → ℝ≥0∞) = f ∘ swap by
    ext x; by_cases hx : swap x ∈ E <;> simp [f, hx]]
  change ∫⁻ z, (f ∘ swap) z ∂((μ₁.prod μ₂).prod (ν₁.prod ν₂)) =
      ∫⁻ z, f z ∂((μ₁.prod ν₁).prod (μ₂.prod ν₂))
  rw [lintegral_prod _ (hf.comp hswap).aemeasurable, lintegral_prod _ hf.aemeasurable]
  rw [lintegral_prod _ (Measurable.lintegral_prod_right' (hf.comp hswap)).aemeasurable,
    lintegral_prod _ (Measurable.lintegral_prod_right' hf).aemeasurable]
  have hL (a : A) (b : B) : ∫⁻ q : C × D, f (swap ((a, b), q)) ∂(ν₁.prod ν₂) =
      ∫⁻ c : C, ∫⁻ d : D, f ((a, c), (b, d)) ∂ν₂ ∂ν₁ :=
    lintegral_prod _ ((hf.comp hswap).comp measurable_prodMk_left).aemeasurable
  have hR (a : A) (c : C) : ∫⁻ q : B × D, f ((a, c), q) ∂(μ₂.prod ν₂) =
      ∫⁻ b : B, ∫⁻ d : D, f ((a, c), (b, d)) ∂ν₂ ∂μ₂ :=
    lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
  simp_rw [Function.comp_apply, hL, hR]
  refine lintegral_congr fun a₁ ↦ lintegral_lintegral_swap (Measurable.lintegral_prod_right'
    (hf.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).aemeasurable

/-- Section 2.4 inheritance (`Risk-model.tex:271`): if `I` and `Z` are independent and both are
jointly exchangeable, then `actualLoss I Z` is jointly exchangeable. -/
theorem actualLoss_jointlyExchangeable_of_indep [IsProbabilityMeasure P]
    {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} (hI_m : ∀ p, Measurable (I p))
    (hZ_m : ∀ p, Measurable (Z p)) (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hI_ex : TauCeti.Probability.JointlyExchangeable P I)
    (hZ_ex : TauCeti.Probability.JointlyExchangeable P Z) :
    TauCeti.Probability.JointlyExchangeable P (actualLoss I Z) := by
  rw [TauCeti.Probability.jointlyExchangeable_iff] at hI_ex hZ_ex ⊢; intro σ
  have hfI : Measurable (fun ω p ↦ I p ω) := Measurable.of_eval hI_m
  have hfZ : Measurable (fun ω p ↦ Z p ω) := Measurable.of_eval hZ_m
  let comb : (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ := fun ab p ↦ (ab.1 p : ℝ) * ab.2 p
  let permI : (ℕ × ℕ → ℕ) → ℕ × ℕ → ℕ := fun a p ↦ a (σ p.1, σ p.2)
  let permZ : (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ := fun b p ↦ b (σ p.1, σ p.2)
  have hcomb : Measurable comb := Measurable.of_eval fun p ↦
    (measurable_from_nat.comp ((measurable_pi_apply p).comp measurable_fst)).mul
      ((measurable_pi_apply p).comp measurable_snd)
  have hpermI : Measurable permI := Measurable.of_eval fun p ↦ measurable_pi_apply (σ p.1, σ p.2)
  have hpermZ : Measurable permZ := Measurable.of_eval fun p ↦ measurable_pi_apply (σ p.1, σ p.2)
  have h_map : P.map (fun ω ↦ (permI (fun p ↦ I p ω), permZ (fun p ↦ Z p ω))) =
      P.map (fun ω ↦ (fun p ↦ I p ω, fun p ↦ Z p ω)) := by
    rw [show (fun ω ↦ (permI (fun p ↦ I p ω), permZ (fun p ↦ Z p ω))) =
        fun ω ↦ ((permI ∘ fun ω p ↦ I p ω) ω, (permZ ∘ fun ω p ↦ Z p ω) ω) from rfl,
      (hIZ.comp hpermI hpermZ).map_prod_eq_prod_map_map (hpermI.comp hfI).aemeasurable
        (hpermZ.comp hfZ).aemeasurable,
      hIZ.map_prod_eq_prod_map_map hfI.aemeasurable hfZ.aemeasurable,
      show Measure.map (permI ∘ fun ω p ↦ I p ω) P = Measure.map (fun ω p ↦ I (σ p.1, σ p.2) ω) P
        from rfl,
      show Measure.map (permZ ∘ fun ω p ↦ Z p ω) P = Measure.map (fun ω p ↦ Z (σ p.1, σ p.2) ω) P
        from rfl, hI_ex σ, hZ_ex σ]
  have h1 : (fun ω p ↦ actualLoss I Z (σ p.1, σ p.2) ω) =
      comb ∘ fun ω ↦ (permI (fun p ↦ I p ω), permZ (fun p ↦ Z p ω)) := by
    ext ω p; rw [actualLoss_def]; rfl
  have h2 : (fun ω p ↦ actualLoss I Z p ω) =
      comb ∘ fun ω ↦ (fun p ↦ I p ω, fun p ↦ Z p ω) := by ext ω p; rw [actualLoss_def]; rfl
  have h_m1 : Measurable fun ω ↦ (permI fun p ↦ I p ω, permZ fun p ↦ Z p ω) :=
    (hpermI.comp hfI).prodMk (hpermZ.comp hfZ)
  have h_m2 : Measurable fun ω ↦ (fun p ↦ I p ω, fun p ↦ Z p ω) := hfI.prodMk hfZ
  have hc := congrArg (Measure.map comb) h_map
  rwa [Measure.map_map hcomb h_m1, Measure.map_map hcomb h_m2, ← h1, ← h2] at hc

/-- Section 2.4 inheritance (`Risk-model.tex:271`): if `I` and `Z` are independent and both are
jointly dissociated, then `actualLoss I Z` satisfies `Assumption2` (`JointlyDissociated`). -/
theorem actualLoss_jointlyDissociated_of_indep [IsProbabilityMeasure P]
    {I : ℕ × ℕ → Ω → ℕ} {Z : ℕ × ℕ → Ω → ℝ} (hI_m : ∀ p, Measurable (I p))
    (hZ_m : ∀ p, Measurable (Z p)) (hIZ : IndepFun (fun ω p ↦ I p ω) (fun ω p ↦ Z p ω) P)
    (hI_dis : TauCeti.Probability.JointlyDissociated P I)
    (hZ_dis : TauCeti.Probability.JointlyDissociated P Z) :
    Assumption2 P (actualLoss I Z) := by
  rw [assumption2_def, TauCeti.Probability.jointlyDissociated_iff]; intro e e' hdisj
  let πI₁ (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) := f (e p.1, e p.2)
  let πI₂ (f : ℕ × ℕ → ℕ) (p : ℕ × ℕ) := f (e' p.1, e' p.2)
  let πZ₁ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) := f (e p.1, e p.2)
  let πZ₂ (f : ℕ × ℕ → ℝ) (p : ℕ × ℕ) := f (e' p.1, e' p.2)
  have hπI₁ : Measurable πI₁ :=
    Measurable.of_eval fun p : ℕ × ℕ ↦ measurable_pi_apply (e p.1, e p.2)
  have hπI₂ : Measurable πI₂ :=
    Measurable.of_eval fun p : ℕ × ℕ ↦ measurable_pi_apply (e' p.1, e' p.2)
  have hπZ₁ : Measurable πZ₁ :=
    Measurable.of_eval fun p : ℕ × ℕ ↦ measurable_pi_apply (e p.1, e p.2)
  have hπZ₂ : Measurable πZ₂ :=
    Measurable.of_eval fun p : ℕ × ℕ ↦ measurable_pi_apply (e' p.1, e' p.2)
  have hIm₁ : Measurable (fun ω (p : ℕ × ℕ) ↦ I (e p.1, e p.2) ω) :=
    Measurable.of_eval fun p ↦ hI_m (e p.1, e p.2)
  have hIm₂ : Measurable (fun ω (p : ℕ × ℕ) ↦ I (e' p.1, e' p.2) ω) :=
    Measurable.of_eval fun p ↦ hI_m (e' p.1, e' p.2)
  have hZm₁ : Measurable (fun ω (p : ℕ × ℕ) ↦ Z (e p.1, e p.2) ω) :=
    Measurable.of_eval fun p ↦ hZ_m (e p.1, e p.2)
  have hZm₂ : Measurable (fun ω (p : ℕ × ℕ) ↦ Z (e' p.1, e' p.2) ω) :=
    Measurable.of_eval fun p ↦ hZ_m (e' p.1, e' p.2)
  let swap : ((ℕ × ℕ → ℕ) × (ℕ × ℕ → ℕ)) × ((ℕ × ℕ → ℝ) × (ℕ × ℕ → ℝ)) →
      ((ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) × ((ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ)) :=
    fun x ↦ ((x.1.1, x.2.1), (x.1.2, x.2.2))
  have hswap : Measurable swap :=
    ((measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)).prodMk
      ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
  have h_prod : IndepFun
      (fun ω ↦ (fun p : ℕ × ℕ ↦ I (e p.1, e p.2) ω, fun p : ℕ × ℕ ↦ Z (e p.1, e p.2) ω))
      (fun ω ↦ (fun p : ℕ × ℕ ↦ I (e' p.1, e' p.2) ω, fun p : ℕ × ℕ ↦ Z (e' p.1, e' p.2) ω)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hIm₁.prodMk hZm₁).aemeasurable
      (hIm₂.prodMk hZm₂).aemeasurable]
    have hmap : P.map (fun ω ↦ ((fun p ↦ I (e p.1, e p.2) ω, fun p ↦ Z (e p.1, e p.2) ω),
        (fun p ↦ I (e' p.1, e' p.2) ω, fun p ↦ Z (e' p.1, e' p.2) ω))) =
        (((P.map fun ω p ↦ I (e p.1, e p.2) ω).prod (P.map fun ω p ↦ I (e' p.1, e' p.2) ω)).prod
          ((P.map fun ω p ↦ Z (e p.1, e p.2) ω).prod
            (P.map fun ω p ↦ Z (e' p.1, e' p.2) ω))).map swap := by
      rw [← ((TauCeti.Probability.jointlyDissociated_iff.mp hI_dis) e e'
          hdisj).map_prod_eq_prod_map_map hIm₁.aemeasurable hIm₂.aemeasurable,
        ← ((TauCeti.Probability.jointlyDissociated_iff.mp hZ_dis) e e'
          hdisj).map_prod_eq_prod_map_map hZm₁.aemeasurable hZm₂.aemeasurable,
        ← (hIZ.comp (hπI₁.prodMk hπI₂) (hπZ₁.prodMk hπZ₂)).map_prod_eq_prod_map_map
          (hIm₁.prodMk hIm₂).aemeasurable (hZm₁.prodMk hZm₂).aemeasurable,
        Measure.map_map hswap ((hIm₁.prodMk hIm₂).prodMk (hZm₁.prodMk hZm₂))]; rfl
    have := (Measure.isProbabilityMeasure_map_iff hIm₁.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure P)
    have := (Measure.isProbabilityMeasure_map_iff hIm₂.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure P)
    have := (Measure.isProbabilityMeasure_map_iff hZm₁.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure P)
    have := (Measure.isProbabilityMeasure_map_iff hZm₂.aemeasurable).mpr
      (inferInstance : IsProbabilityMeasure P)
    rw [hmap, (hIZ.comp hπI₁ hπZ₁).map_prod_eq_prod_map_map hIm₁.aemeasurable hZm₁.aemeasurable,
      (hIZ.comp hπI₂ hπZ₂).map_prod_eq_prod_map_map hIm₂.aemeasurable hZm₂.aemeasurable]
    exact map_prodProdProdComm_eq _ _ _ _
  let mult : (ℕ × ℕ → ℕ) × (ℕ × ℕ → ℝ) → ℕ × ℕ → ℝ := fun ab p ↦ (ab.1 p : ℝ) * ab.2 p
  have hmult : Measurable mult := Measurable.of_eval fun p ↦
    (measurable_from_nat.comp ((measurable_pi_apply p).comp measurable_fst)).mul
      ((measurable_pi_apply p).comp measurable_snd)
  have hc := h_prod.comp hmult hmult
  have h1 : mult ∘ (fun ω ↦ (fun p ↦ I (e p.1, e p.2) ω, fun p ↦ Z (e p.1, e p.2) ω)) =
      fun ω p ↦ actualLoss I Z (e p.1, e p.2) ω := by ext ω p; rw [actualLoss_def]; rfl
  have h2 : mult ∘ (fun ω ↦ (fun p ↦ I (e' p.1, e' p.2) ω, fun p ↦ Z (e' p.1, e' p.2) ω)) =
      fun ω p ↦ actualLoss I Z (e' p.1, e' p.2) ω := by ext ω p; rw [actualLoss_def]; rfl
  rwa [h1, h2] at hc

end Inheritance

end Papers.arxiv_2504_06287
