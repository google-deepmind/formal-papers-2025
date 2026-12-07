module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2501_12066.TypicalSet
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Moments.Pi
import TauCeti.Probability.StrongLaw

/-!
# Relative Entropy δ-Typical Sets

Formalizes Section III (`sec:KLtypical`) of Fahs, Abou Faycal, and Issa (`arXiv:2501.12066v2`)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations
`klDivBase`, `klTypicalSet`, `isKLGood`, density/restriction bounds, subset measure bound
(`isKLGood.eventually_measureReal_ge`), i.i.d. KL additivity (`klDiv_pi_const`), WLLN goodness
(`isKLGood_iid_linear`), and CLT threshold criteria (`tendsto_measureReal_klTypicalSet_iid_clt`,
`not_kl_iid_clt_iff_unrestricted`).

## Source correspondence
- `sec:KLtypical`, `def:KLgood`, `eq:KLdeltaprop`, `prop:KLTset_1`, `prop:KLTset`, `lm:KLOtherSets`,
  and the i.i.d. WLLN/CLT examples in Section III.

## Formalization notes
- Section III i.i.d. CLT `iff` claim (`ISIT_arxiv.tex` L549–560): the unrestricted varying-`ε`
  equivalence fails at `p₁ = N(0, 2)`, `q₁ = N(0, 1)`, `b = exp 1`, `δ_n = 2 n`,
  `ε_n = 2 Q(√(8 n))` (`not_kl_iid_clt_iff_unrestricted`); repaired asymptotically for constant
  `ε₀ ∈ (0, 1)` and `δ_n = c √n` via strict threshold inequalities (`isKLGood_iid_clt_of_lt`,
  `not_isKLGood_iid_clt_of_lt`).
-/

public section

open MeasureTheory InformationTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2501_12066

section BaseKLDivergence

variable {α : Type*} [MeasurableSpace α]

/-- Base-`b` Kullback–Leibler divergence `D_b(p ‖ q) = (klDiv p q).toReal / log b`. -/
@[expose] noncomputable def klDivBase (b : ℝ) (p q : Measure α) : ℝ :=
  (klDiv p q).toReal / Real.log b

/-- Defining equation for `klDivBase`. -/
theorem klDivBase_def (b : ℝ) (p q : Measure α) :
    klDivBase b p q = (klDiv p q).toReal / Real.log b := rfl

/-- Base-`e` relative entropy coincides with `(klDiv p q).toReal`. -/
@[simp] theorem klDivBase_exp_one (p q : Measure α) :
    klDivBase (Real.exp 1) p q = (klDiv p q).toReal := by
  rw [klDivBase_def, Real.log_exp, div_one]

/-- Base-`b` relative entropy is nonnegative whenever `1 ≤ b`. -/
theorem klDivBase_nonneg {b : ℝ} (hb : 1 ≤ b) (p q : Measure α) : 0 ≤ klDivBase b p q :=
  div_nonneg ENNReal.toReal_nonneg (Real.log_nonneg hb)

/-- For equal-mass finite measures with `p ≪ q`, `klDivBase b p q` equals the `p`-integral of
`Real.logb b (p.rnDeriv q x).toReal`. -/
theorem klDivBase_eq_integral_logb {b : ℝ} {p q : Measure α}
    [IsFiniteMeasure p] [IsFiniteMeasure q] (hpq : p ≪ q) (h_eq : p Set.univ = q Set.univ) :
    klDivBase b p q = ∫ x, Real.logb b (p.rnDeriv q x).toReal ∂p := by
  rw [klDivBase_def, toReal_klDiv_of_measure_eq hpq h_eq, ← integral_div]; rfl

/-- Discrete formula for `klDivBase` on a countable space with measurable singletons. -/
theorem klDivBase_countable [Countable α] [MeasurableSingletonClass α]
    {b : ℝ} {p q : Measure α} [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hkl : klDiv p q ≠ ∞) (h_eq : p Set.univ = q Set.univ) :
    klDivBase b p q = ∑' x : α, p.real {x} * Real.logb b (p.real {x} / q.real {x}) := by
  obtain ⟨hpq, hint⟩ := klDiv_ne_top_iff.mp hkl
  rw [klDivBase_eq_integral_logb hpq h_eq, integral_countable
    (f := fun x ↦ Real.logb b (p.rnDeriv q x).toReal)
    ((hint.div_const (Real.log b)).congr (.of_forall fun _ ↦ rfl))]
  refine tsum_congr fun x ↦ ?_; rw [smul_eq_mul]
  by_cases hpx : p.real {x} = 0
  · simp [hpx]
  · have hqx_ne : q {x} ≠ 0 := fun hq ↦ hpx (by simp [measureReal_def, hpq hq])
    rw [Measure.rnDeriv_eq_measure_singleton_div hqx_ne (measure_ne_top q _), ENNReal.toReal_div]
    rfl

/-- The relative-entropy `δ`-typical set `A^[n](p, q, δ)` of sequences whose base-`b`
log-likelihood ratio lies within `δ` of `klDivBase b p q`, excluding `0` and `∞` densities. -/
@[expose] noncomputable def klTypicalSet (b : ℝ) (p q : Measure α) (δ : ℝ) : Set α :=
  {x | p.rnDeriv q x ≠ 0 ∧ p.rnDeriv q x ≠ ∞ ∧
    klDivBase b p q - δ ≤ Real.logb b (p.rnDeriv q x).toReal ∧
    Real.logb b (p.rnDeriv q x).toReal ≤ klDivBase b p q + δ}

/-- Defining equation for `klTypicalSet`. -/
theorem klTypicalSet_def (b : ℝ) (p q : Measure α) (δ : ℝ) :
    klTypicalSet b p q δ = {x | p.rnDeriv q x ≠ 0 ∧ p.rnDeriv q x ≠ ∞ ∧
      klDivBase b p q - δ ≤ Real.logb b (p.rnDeriv q x).toReal ∧
      Real.logb b (p.rnDeriv q x).toReal ≤ klDivBase b p q + δ} := rfl

/-- Membership characterization for `klTypicalSet`. -/
@[simp, grind =]
theorem mem_klTypicalSet_iff {b : ℝ} {p q : Measure α} {δ : ℝ} {x : α} :
    x ∈ klTypicalSet b p q δ ↔ p.rnDeriv q x ≠ 0 ∧ p.rnDeriv q x ≠ ∞ ∧
      klDivBase b p q - δ ≤ Real.logb b (p.rnDeriv q x).toReal ∧
      Real.logb b (p.rnDeriv q x).toReal ≤ klDivBase b p q + δ := Iff.rfl

/-- `klTypicalSet b p q δ` is measurable. -/
@[measurability]
theorem measurableSet_klTypicalSet (b : ℝ) (p q : Measure α) (δ : ℝ) :
    MeasurableSet (klTypicalSet b p q δ) := by
  have hrn := Measure.measurable_rnDeriv p q
  have hlog : Measurable (fun x ↦ Real.logb b (p.rnDeriv q x).toReal) :=
    hrn.ennreal_toReal.log.div_const (Real.log b)
  rw [klTypicalSet_def]
  exact (hrn (measurableSet_singleton 0)).compl.inter
    ((hrn (measurableSet_singleton ∞)).compl.inter (measurableSet_Icc.preimage hlog))

/-- `klTypicalSet` is monotone in the tolerance `δ`. -/
theorem klTypicalSet_mono {b : ℝ} {p q : Measure α} {δ δ' : ℝ} (hδ : δ ≤ δ') :
    klTypicalSet b p q δ ⊆ klTypicalSet b p q δ' := fun _ hx ↦
  ⟨hx.1, hx.2.1, by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩

/-- Radon–Nikodym derivative of two measures with densities `f` and `g` with respect to a
`σ`-finite reference measure `μ`. -/
theorem rnDeriv_withDensity_ofReal_div {μ : Measure α} [SigmaFinite μ] {f g : α → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_nonneg : ∀ᵐ x ∂μ, 0 ≤ f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))).rnDeriv
        (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) =ᵐ[μ]
      fun x ↦ ENNReal.ofReal (f x / g x) := by
  have hf' : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf
  have hg' : AEMeasurable (fun x ↦ ENNReal.ofReal (g x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg
  have : SigmaFinite (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) :=
    SigmaFinite.withDensity_of_ne_top (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hright := Measure.rnDeriv_withDensity_right
    (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) μ hg'
    (hg_pos.mono fun _ hx ↦ (ENNReal.ofReal_pos.mpr hx).ne')
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  have hleft := Measure.rnDeriv_withDensity_left (μ := μ) (ν := μ) hf'
    (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)
  filter_upwards [hright, hleft, Measure.rnDeriv_self μ, hf_nonneg, hg_pos] with
    x h1 h2 h3 hf0 hg0
  rw [h1, h2, h3, mul_one, mul_comm, ← ENNReal.ofReal_inv_of_pos hg0,
    ← ENNReal.ofReal_mul hf0, div_eq_mul_inv]

/-- Almost-everywhere membership equivalence for `klTypicalSet` in terms of the density ratio
`f x / g x` when `p` and `q` have positive densities `f, g` with respect to `μ`. -/
theorem eventually_mem_klTypicalSet_withDensity_iff {μ : Measure α} [SigmaFinite μ]
    {b δ : ℝ} {f g : α → ℝ} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x) :
    ∀ᵐ x ∂μ,
      (x ∈ klTypicalSet b (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
          (μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) δ ↔
        klDivBase b (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
            (μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) - δ ≤ Real.logb b (f x / g x) ∧
          Real.logb b (f x / g x) ≤ klDivBase b (μ.withDensity (fun y ↦ ENNReal.ofReal (f y)))
            (μ.withDensity (fun y ↦ ENNReal.ofReal (g y))) + δ) := by
  filter_upwards [rnDeriv_withDensity_ofReal_div hf hg (hf_pos.mono fun _ h ↦ h.le) hg_pos,
    hf_pos, hg_pos] with x hx hfx hgx
  have hpos : 0 < f x / g x := div_pos hfx hgx
  rw [mem_klTypicalSet_iff, hx]
  simp only [ENNReal.ofReal_ne_zero_iff.mpr hpos, ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hpos.le, ne_eq, not_false_eq_true, true_and]

/-- Absolutely continuous formula for `klDivBase` when `p` and `q` have positive densities
`f, g` with respect to `μ` and equal total mass. -/
theorem klDivBase_withDensity_ofReal {μ : Measure α} [SigmaFinite μ] {b : ℝ} {f g : α → ℝ}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hf_pos : ∀ᵐ x ∂μ, 0 < f x) (hg_pos : ∀ᵐ x ∂μ, 0 < g x)
    [IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))]
    [IsFiniteMeasure (μ.withDensity (fun x ↦ ENNReal.ofReal (g x)))]
    (h_eq : (μ.withDensity (fun x ↦ ENNReal.ofReal (f x))) Set.univ =
      (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) Set.univ) :
    klDivBase b (μ.withDensity (fun x ↦ ENNReal.ofReal (f x)))
        (μ.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      ∫ x, f x * Real.logb b (f x / g x) ∂μ := by
  let p := μ.withDensity (fun x ↦ ENNReal.ofReal (f x))
  let q := μ.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hpμ : p ≪ μ := withDensity_absolutelyContinuous _ _
  have hμq : μ ≪ q := withDensity_absolutelyContinuous'
    (ENNReal.measurable_ofReal.comp_aemeasurable hg)
    (hg_pos.mono fun _ h ↦ (ENNReal.ofReal_pos.mpr h).ne')
  rw [klDivBase_eq_integral_logb (hpμ.trans hμq) h_eq]
  have hrn_p : (fun x ↦ (p.rnDeriv μ x).toReal) =ᵐ[μ] f := by
    filter_upwards [Measure.rnDeriv_withDensity₀ μ (f := fun x ↦ ENNReal.ofReal (f x))
      (ENNReal.measurable_ofReal.comp_aemeasurable hf), hf_pos] with x hx hfx
    rw [show p = μ.withDensity (fun x ↦ ENNReal.ofReal (f x)) from rfl, hx,
      ENNReal.toReal_ofReal hfx.le]
  have hae_p : (fun x ↦ Real.logb b (p.rnDeriv q x).toReal) =ᵐ[p]
      fun x ↦ Real.logb b (f x / g x) := hpμ.ae_le <| by
    filter_upwards [rnDeriv_withDensity_ofReal_div hf hg (hf_pos.mono fun _ h ↦ h.le) hg_pos,
      hf_pos, hg_pos] with x hx hfx hgx
    rw [hx, ENNReal.toReal_ofReal (div_pos hfx hgx).le]
  rw [integral_congr_ae hae_p, ← integral_toReal_rnDeriv_mul hpμ]
  exact integral_congr_ae <| hrn_p.mono fun _ hx ↦ by dsimp only at hx ⊢; rw [hx]

/-- Lower bound on the Radon–Nikodym derivative on `klTypicalSet`. -/
theorem rpow_sub_le_toReal_rnDeriv_of_mem_klTypicalSet {b : ℝ} (hb : 1 < b)
    {p q : Measure α} {δ : ℝ} {x : α} (hx : x ∈ klTypicalSet b p q δ) :
    b ^ (klDivBase b p q - δ) ≤ (p.rnDeriv q x).toReal :=
  (Real.le_logb_iff_rpow_le hb (ENNReal.toReal_pos hx.1 hx.2.1)).mp hx.2.2.1

/-- Upper bound on the Radon–Nikodym derivative on `klTypicalSet`. -/
theorem toReal_rnDeriv_le_rpow_add_of_mem_klTypicalSet {b : ℝ} (hb : 1 < b)
    {p q : Measure α} {δ : ℝ} {x : α} (hx : x ∈ klTypicalSet b p q δ) :
    (p.rnDeriv q x).toReal ≤ b ^ (klDivBase b p q + δ) :=
  (Real.logb_le_iff_le_rpow hb (ENNReal.toReal_pos hx.1 hx.2.1)).mp hx.2.2.2

/-- Lower `ℝ≥0∞` bound on the Radon–Nikodym derivative on `klTypicalSet`. -/
theorem ofReal_rpow_sub_le_rnDeriv_of_mem_klTypicalSet {b : ℝ} (hb : 1 < b)
    {p q : Measure α} {δ : ℝ} {x : α} (hx : x ∈ klTypicalSet b p q δ) :
    ENNReal.ofReal (b ^ (klDivBase b p q - δ)) ≤ p.rnDeriv q x :=
  (ENNReal.ofReal_le_iff_le_toReal hx.2.1).mpr
    (rpow_sub_le_toReal_rnDeriv_of_mem_klTypicalSet hb hx)

/-- Upper `ℝ≥0∞` bound on the Radon–Nikodym derivative on `klTypicalSet`. -/
theorem rnDeriv_le_ofReal_rpow_add_of_mem_klTypicalSet {b : ℝ} (hb : 1 < b)
    {p q : Measure α} {δ : ℝ} {x : α} (hx : x ∈ klTypicalSet b p q δ) :
    p.rnDeriv q x ≤ ENNReal.ofReal (b ^ (klDivBase b p q + δ)) :=
  (ENNReal.le_ofReal_iff_toReal_le hx.2.1
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).le).mpr
    (toReal_rnDeriv_le_rpow_add_of_mem_klTypicalSet hb hx)

/-- Measure-restriction upper bound on `klTypicalSet`: `q` restricted to `klTypicalSet b p q δ`
is bounded by `b ^ (-(klDivBase b p q - δ)) • p` without requiring `p ≪ q`. -/
theorem restrict_klTypicalSet_le {b : ℝ} (hb : 1 < b) (p q : Measure α) (δ : ℝ) :
    q.restrict (klTypicalSet b p q δ) ≤
      ENNReal.ofReal (b ^ (-(klDivBase b p q - δ))) • p.restrict (klTypicalSet b p q δ) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hc_pos : 0 < b ^ (klDivBase b p q - δ) := Real.rpow_pos_of_pos hb_pos _
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
    Real.rpow_neg hb_pos.le, ENNReal.ofReal_inv_of_pos hc_pos]
  have hmul : ENNReal.ofReal (b ^ (klDivBase b p q - δ)) * q (s ∩ klTypicalSet b p q δ) ≤
      p (s ∩ klTypicalSet b p q δ) := (setLIntegral_const _ _).symm.trans_le <|
    (setLIntegral_mono' (hs.inter (measurableSet_klTypicalSet b p q δ))
      fun _ hx ↦ ofReal_rpow_sub_le_rnDeriv_of_mem_klTypicalSet hb hx.2).trans
      (Measure.setLIntegral_rnDeriv_le _)
  rw [← one_mul (q (s ∩ klTypicalSet b p q δ)), ← ENNReal.inv_mul_cancel
    (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top, mul_assoc]
  exact mul_le_mul_right hmul _

/-- Measure-restriction lower bound on `klTypicalSet` under absolute continuity `p ≪ q`. -/
theorem smul_restrict_klTypicalSet_le {b : ℝ} (hb : 1 < b)
    {p q : Measure α} [p.HaveLebesgueDecomposition q] (hpq : p ≪ q) (δ : ℝ) :
    ENNReal.ofReal (b ^ (-(klDivBase b p q + δ))) • p.restrict (klTypicalSet b p q δ) ≤
      q.restrict (klTypicalSet b p q δ) := by
  have hb_pos : 0 < b := zero_lt_one.trans hb
  have hd_pos : 0 < b ^ (klDivBase b p q + δ) := Real.rpow_pos_of_pos hb_pos _
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply hs, Measure.restrict_apply hs,
    Real.rpow_neg hb_pos.le, ENNReal.ofReal_inv_of_pos hd_pos]
  have hmul : p (s ∩ klTypicalSet b p q δ) ≤
      ENNReal.ofReal (b ^ (klDivBase b p q + δ)) * q (s ∩ klTypicalSet b p q δ) := by
    rw [← Measure.setLIntegral_rnDeriv' hpq (hs.inter (measurableSet_klTypicalSet b p q δ)),
      ← setLIntegral_const _ _]
    exact setLIntegral_mono' (hs.inter (measurableSet_klTypicalSet b p q δ))
      fun _ hx ↦ rnDeriv_le_ofReal_rpow_add_of_mem_klTypicalSet hb hx.2
  refine (mul_le_mul_right hmul _).trans_eq ?_
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hd_pos).ne'
    ENNReal.ofReal_ne_top, one_mul]

/-- Measure-restriction lower bound on `klTypicalSet` when `klDiv p q ≠ ∞`. -/
theorem smul_restrict_klTypicalSet_le_of_klDiv_ne_top {b : ℝ} (hb : 1 < b)
    {p q : Measure α} [SigmaFinite p] [SigmaFinite q] (hkl : klDiv p q ≠ ∞) (δ : ℝ) :
    ENNReal.ofReal (b ^ (-(klDivBase b p q + δ))) • p.restrict (klTypicalSet b p q δ) ≤
      q.restrict (klTypicalSet b p q δ) :=
  smul_restrict_klTypicalSet_le hb (klDiv_ne_top_iff.mp hkl).1 δ

/-- Real-valued lower bound `b^(-(D + δ)) * p.real (s ∩ A) ≤ q.real (s ∩ A)` for any set `s`
when `klDiv p q ≠ ∞`. -/
theorem rpow_mul_measureReal_inter_klTypicalSet_le {b : ℝ} (hb : 1 < b)
    {p q : Measure α} [IsFiniteMeasure p] [IsFiniteMeasure q] (hkl : klDiv p q ≠ ∞)
    (δ : ℝ) (s : Set α) :
    b ^ (-(klDivBase b p q + δ)) * p.real (s ∩ klTypicalSet b p q δ) ≤
      q.real (s ∩ klTypicalSet b p q δ) := by
  have hle := Measure.le_iff'.mp (smul_restrict_klTypicalSet_le_of_klDiv_ne_top hb hkl δ) s
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply' (measurableSet_klTypicalSet b p q δ),
    Measure.restrict_apply' (measurableSet_klTypicalSet b p q δ)] at hle
  have hreal := ENNReal.toReal_mono (measure_ne_top q _) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).le] at hreal

/-- Upper bound `q (klTypicalSet b p q δ) ≤ ENNReal.ofReal (b ^ (-(D - δ)))` (no `p ≪ q`). -/
theorem measure_klTypicalSet_le {b : ℝ} (hb : 1 < b) (p q : Measure α) [IsProbabilityMeasure p]
    (δ : ℝ) :
    q (klTypicalSet b p q δ) ≤ ENNReal.ofReal (b ^ (-(klDivBase b p q - δ))) := by
  have hle := Measure.le_iff'.mp (restrict_klTypicalSet_le hb p q δ) Set.univ
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Measure.restrict_apply_univ] at hle
  exact hle.trans (mul_le_of_le_one_right' prob_le_one)

/-- Real-valued upper bound `q.real (klTypicalSet b p q δ) ≤ b ^ (-(D - δ))` (no `p ≪ q`). -/
theorem measureReal_klTypicalSet_le {b : ℝ} (hb : 1 < b) (p q : Measure α)
    [IsProbabilityMeasure p] (δ : ℝ) :
    q.real (klTypicalSet b p q δ) ≤ b ^ (-(klDivBase b p q - δ)) :=
  ENNReal.toReal_le_of_le_ofReal (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).le
    (measure_klTypicalSet_le hb p q δ)

end BaseKLDivergence

section Goodness

variable {X : ℕ → Type*} [∀ n, MeasurableSpace (X n)]

/-- `δ` is `ε`-good for `(p, q)` if eventually `(p n).real (klTypicalSet ...) ≥ 1 - ε n`. -/
@[expose] def isKLGood (b : ℝ) (p q : ∀ n, Measure (X n)) (δ ε : ℕ → ℝ) : Prop :=
  ∀ᶠ n in Filter.atTop, 1 - ε n ≤ (p n).real (klTypicalSet b (p n) (q n) (δ n))

/-- Defining equation for `isKLGood`. -/
theorem isKLGood_def (b : ℝ) (p q : ∀ n, Measure (X n)) (δ ε : ℕ → ℝ) :
    isKLGood b p q δ ε =
      ∀ᶠ n in Filter.atTop, 1 - ε n ≤ (p n).real (klTypicalSet b (p n) (q n) (δ n)) := rfl

/-- Characterization of `isKLGood`. -/
@[simp, grind =]
theorem isKLGood_iff {b : ℝ} {p q : ∀ n, Measure (X n)} {δ ε : ℕ → ℝ} :
    isKLGood b p q δ ε ↔
      ∀ᶠ n in Filter.atTop, 1 - ε n ≤ (p n).real (klTypicalSet b (p n) (q n) (δ n)) := Iff.rfl

/-- Extracting the eventual lower bound from `isKLGood`. -/
theorem isKLGood.eventually {b : ℝ} {p q : ∀ n, Measure (X n)} {δ ε : ℕ → ℝ}
    (h : isKLGood b p q δ ε) :
    ∀ᶠ n in Filter.atTop, 1 - ε n ≤ (p n).real (klTypicalSet b (p n) (q n) (δ n)) := h

/-- Eventual monotonicity of `isKLGood` in `(δ, ε)`. -/
theorem isKLGood.mono_eventually {b : ℝ} {p q : ∀ n, Measure (X n)}
    [∀ n, IsFiniteMeasure (p n)] {δ δ' ε ε' : ℕ → ℝ}
    (h : isKLGood b p q δ ε) (hδ : ∀ᶠ n in Filter.atTop, δ n ≤ δ' n)
    (hε : ∀ᶠ n in Filter.atTop, ε n ≤ ε' n) : isKLGood b p q δ' ε' := by
  filter_upwards [h.eventually, hδ, hε] with n hn hnδ hnε
  exact (sub_le_sub_left hnε 1).trans (hn.trans (measureReal_mono (klTypicalSet_mono hnδ)))

/-- Monotonicity of `isKLGood` in `(δ, ε)`. -/
theorem isKLGood.mono {b : ℝ} {p q : ∀ n, Measure (X n)}
    [∀ n, IsFiniteMeasure (p n)] {δ δ' ε ε' : ℕ → ℝ}
    (h : isKLGood b p q δ ε) (hδ : δ ≤ δ') (hε : ε ≤ ε') : isKLGood b p q δ' ε' :=
  h.mono_eventually (.of_forall hδ) (.of_forall hε)

/-- Eventual `p`-measure lower bound for `ε`-good `δ`-typical sets (`prop:KLTset`(a)). -/
theorem isKLGood.eventually_measureReal_klTypicalSet_ge {b : ℝ} {p q : ∀ n, Measure (X n)}
    {δ ε : ℕ → ℝ} (hgood : isKLGood b p q δ ε) :
    ∀ᶠ n in Filter.atTop, 1 - ε n ≤ (p n).real (klTypicalSet b (p n) (q n) (δ n)) :=
  hgood.eventually

/-- Eventual `q`-measure lower bound for `ε`-good `δ`-typical sets (`prop:KLTset`(b)). -/
theorem isKLGood.eventually_measureReal_klTypicalSet_q_ge {b : ℝ} (hb : 1 < b)
    {p q : ∀ n, Measure (X n)} [∀ n, IsFiniteMeasure (p n)] [∀ n, IsFiniteMeasure (q n)]
    {δ ε : ℕ → ℝ} (hgood : isKLGood b p q δ ε)
    (hkl : ∀ᶠ n in Filter.atTop, klDiv (p n) (q n) ≠ ∞) :
    ∀ᶠ n in Filter.atTop,
      (1 - ε n) * b ^ (-(klDivBase b (p n) (q n) + δ n)) ≤
        (q n).real (klTypicalSet b (p n) (q n) (δ n)) := by
  filter_upwards [hgood.eventually, hkl] with n hn hkl_n
  have hle := rpow_mul_measureReal_inter_klTypicalSet_le hb hkl_n (δ n) Set.univ
  rw [Set.univ_inter, mul_comm] at hle
  exact (mul_le_mul_of_nonneg_right hn
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).le).trans hle

/-- Lemma (`lm:KLOtherSets`): any sequence of sets `B n` with eventual `p n`-probability at least
`1 - η n` has eventual `q n`-probability at least `(1 - ε n - η n) * b^(-(D_n + δ_n))`. -/
theorem isKLGood.eventually_measureReal_ge {b : ℝ} (hb : 1 < b)
    {p q : ∀ n, Measure (X n)} [∀ n, IsProbabilityMeasure (p n)] [∀ n, IsFiniteMeasure (q n)]
    {δ ε η : ℕ → ℝ} {B : ∀ n, Set (X n)}
    (hB : ∀ᶠ n in Filter.atTop, 1 - η n ≤ (p n).real (B n))
    (hgood : isKLGood b p q δ ε)
    (hkl : ∀ᶠ n in Filter.atTop, klDiv (p n) (q n) ≠ ∞) :
    ∀ᶠ n in Filter.atTop,
      (1 - ε n - η n) * b ^ (-(klDivBase b (p n) (q n) + δ n)) ≤ (q n).real (B n) := by
  filter_upwards [hB, hgood.eventually, hkl] with n hnB hnA hkl_n
  let A := klTypicalSet b (p n) (q n) (δ n)
  have hadd := measureReal_union_add_inter₀' (μ := p n)
    (measurableSet_klTypicalSet b (p n) (q n) (δ n)).nullMeasurableSet (t := B n)
  have hinter : 1 - ε n - η n ≤ (p n).real (B n ∩ A) := by
    rw [Set.inter_comm]; linarith [show (p n).real (A ∪ B n) ≤ 1 by simp]
  have hle := (mul_le_mul_of_nonneg_left hinter
    (Real.rpow_pos_of_pos (zero_lt_one.trans hb) _).le).trans
    (rpow_mul_measureReal_inter_klTypicalSet_le hb hkl_n (δ n) (B n))
  rw [mul_comm] at hle; exact hle.trans (measureReal_mono Set.inter_subset_left)

end Goodness

section IIDExamples

private lemma klDiv_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : α ≃ᵐ β) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν :=
  le_antisymm (klDiv_map_le μ ν e.measurable) <| by
    simpa [Measure.map_map e.symm.measurable e.measurable] using
      klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable

variable {α : Type*} [MeasurableSpace α]

/-- Relative entropy of `n`-fold i.i.d. product measures equals `n * klDiv p₁ q₁`. -/
theorem klDiv_pi_const (p₁ q₁ : Measure α) [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁]
    (n : ℕ) :
    klDiv (Measure.pi (fun _ : Fin n ↦ p₁)) (Measure.pi (fun _ : Fin n ↦ q₁)) =
      (n : ℝ≥0∞) * klDiv p₁ q₁ := by
  induction n with
  | zero =>
    have hsub : Measure.pi (fun _ : Fin 0 ↦ p₁) = Measure.pi (fun _ : Fin 0 ↦ q₁) := by
      ext s _; rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
    rw [hsub, klDiv_self]; simp
  | succ n ih =>
    rw [← klDiv_map_measurableEquiv _ _ (MeasurableEquiv.piFinSuccAbove _ 0),
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ p₁) 0).map_eq,
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ q₁) 0).map_eq,
      TauCeti.klDiv_prod_prod, ih, Nat.cast_succ, add_mul, one_mul, add_comm]

/-- Base-`b` KL divergence of `n`-fold i.i.d. product measures equals `n * klDivBase b p₁ q₁`. -/
theorem klDivBase_pi_const (b : ℝ) (p₁ q₁ : Measure α)
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (n : ℕ) :
    klDivBase b (Measure.pi (fun _ : Fin n ↦ p₁)) (Measure.pi (fun _ : Fin n ↦ q₁)) =
      n * klDivBase b p₁ q₁ := by
  rw [klDivBase_def, klDivBase_def, klDiv_pi_const]
  rcases eq_or_ne (klDiv p₁ q₁) ∞ with htop | hfin
  · rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [htop, ENNReal.mul_top (Nat.cast_ne_zero.mpr hn), ENNReal.toReal_top, zero_div, mul_zero]
  · rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_div_assoc]

/-- Radon–Nikodym derivative of `n`-fold i.i.d. product measures when `p₁ ≪ q₁`. -/
theorem rnDeriv_pi_const {p₁ q₁ : Measure α} [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁]
    (hpq : p₁ ≪ q₁) (n : ℕ) :
    (Measure.pi (fun _ : Fin n ↦ p₁)).rnDeriv (Measure.pi (fun _ : Fin n ↦ q₁)) =ᵐ[
      Measure.pi (fun _ : Fin n ↦ q₁)] fun x ↦ ∏ k : Fin n, p₁.rnDeriv q₁ (x k) := by
  have : SigmaFinite (q₁.withDensity (p₁.rnDeriv q₁)) := by
    rw [Measure.withDensity_rnDeriv_eq p₁ q₁ hpq]; infer_instance
  have hpi : Measure.pi (fun _ : Fin n ↦ p₁) = (Measure.pi (fun _ : Fin n ↦ q₁)).withDensity
      (fun x ↦ ∏ k : Fin n, p₁.rnDeriv q₁ (x k)) := by
    simpa only [Measure.withDensity_rnDeriv_eq p₁ q₁ hpq] using
      TauCeti.pi_withDensity (fun _ : Fin n ↦ q₁) (fun _ ↦ Measure.measurable_rnDeriv p₁ q₁)
  rw [hpi]
  exact Measure.rnDeriv_withDensity _ (Finset.measurable_prod Finset.univ fun k _ ↦
    (Measure.measurable_rnDeriv p₁ q₁).comp (measurable_pi_apply k))

/-- Almost-everywhere membership in `klTypicalSet` for `n`-fold i.i.d. products via the sum of
coordinate log-likelihood ratios. -/
theorem eventually_mem_klTypicalSet_pi_iff (b : ℝ) {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁) (n : ℕ) (δ : ℝ) :
    ∀ᵐ x ∂(Measure.pi (fun _ : Fin n ↦ p₁)),
      (x ∈ klTypicalSet b (Measure.pi (fun _ : Fin n ↦ p₁))
          (Measure.pi (fun _ : Fin n ↦ q₁)) δ ↔
        n * klDivBase b p₁ q₁ - δ ≤ ∑ k : Fin n, Real.logb b (p₁.rnDeriv q₁ (x k)).toReal ∧
          ∑ k : Fin n, Real.logb b (p₁.rnDeriv q₁ (x k)).toReal ≤
            n * klDivBase b p₁ q₁ + δ) := by
  let P := Measure.pi (fun _ : Fin n ↦ p₁)
  have hae : ∀ᵐ x ∂P, ∀ k : Fin n, 0 < p₁.rnDeriv q₁ (x k) ∧ p₁.rnDeriv q₁ (x k) < ∞ :=
    ae_all_iff.mpr fun k ↦
      (measurePreserving_eval (fun _ : Fin n ↦ p₁) k).quasiMeasurePreserving.ae
        ((Measure.rnDeriv_pos hpq).and (hpq.ae_le (Measure.rnDeriv_lt_top p₁ q₁)))
  filter_upwards [(Measure.AbsolutelyContinuous.pi fun _ ↦ hpq).ae_le (rnDeriv_pi_const hpq n),
    hae] with x hx h
  have h0 : (∏ k : Fin n, p₁.rnDeriv q₁ (x k)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ (h k).1.ne'
  have hlog : Real.logb b (∏ k : Fin n, (p₁.rnDeriv q₁ (x k)).toReal) =
      ∑ k : Fin n, Real.logb b (p₁.rnDeriv q₁ (x k)).toReal := by
    simp only [Real.logb]
    rw [Real.log_prod fun k _ ↦ (ENNReal.toReal_pos (h k).1.ne' (h k).2.ne).ne', Finset.sum_div]
  rw [mem_klTypicalSet_iff, hx, ENNReal.toReal_prod, hlog, klDivBase_pi_const]
  simp only [h0, ENNReal.prod_ne_top fun k _ ↦ (h k).2.ne, ne_eq, not_false_eq_true, true_and]

private lemma memLp_logb_rnDeriv {b : ℝ} {p₁ q₁ : Measure α} (hL2 : MemLp (llr p₁ q₁) 2 p₁) :
    MemLp (fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal) 2 p₁ :=
  (show (fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal) =
      fun x ↦ (Real.log b)⁻¹ * llr p₁ q₁ x from by
    ext x; simp [Real.logb, llr, div_eq_inv_mul]) ▸ hL2.const_mul (Real.log b)⁻¹

private lemma integral_logb_rnDeriv {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁) :
    ∫ x, Real.logb b (p₁.rnDeriv q₁ x).toReal ∂p₁ = klDivBase b p₁ q₁ :=
  (klDivBase_eq_integral_logb hpq (by simp)).symm

/-- Quantitative Chebyshev upper bound on the complement of the i.i.d. `δ`-typical set for linear
tolerance `δ = n * ξ` (`ξ > 0`) when `llr p₁ q₁ ∈ L²(p₁)`. -/
theorem measureReal_compl_klTypicalSet_iid_le (b : ℝ) {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁) {ξ : ℝ} (hξ : 0 < ξ) {n : ℕ} (hn : 0 < n) :
    (Measure.pi (fun _ : Fin n ↦ p₁)).real
        (klTypicalSet b (Measure.pi (fun _ : Fin n ↦ p₁))
          (Measure.pi (fun _ : Fin n ↦ q₁)) (n * ξ))ᶜ ≤
      Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] / (n * ξ ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let Z : α → ℝ := fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal
  have hcheb := TauCeti.meas_ge_le_variance_div_card_mul_sq_pi (ι := Fin n)
    (memLp_logb_rnDeriv (b := b) hL2) hξ
  simp only [Fintype.card_fin] at hcheb
  have hsub : (klTypicalSet b (Measure.pi fun _ ↦ p₁) (Measure.pi fun _ ↦ q₁) (n * ξ))ᶜ ≤ᵐ[
      Measure.pi fun _ ↦ p₁]
      {x : Fin n → α | ξ ≤ |(∑ k : Fin n, Z (x k)) / n - ∫ a, Z a ∂p₁|} := by
    filter_upwards [eventually_mem_klTypicalSet_pi_iff b hpq n (n * ξ)] with x hx hx_not
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [integral_logb_rnDeriv hpq, show (∑ k : Fin n, Z (x k)) / n - klDivBase b p₁ q₁ =
        ((∑ k : Fin n, Z (x k)) - n * klDivBase b p₁ q₁) / n by
      rw [sub_div, mul_div_cancel_left₀ _ hn_pos.ne'], abs_div, abs_of_pos hn_pos,
      le_div_iff₀ hn_pos]
    rcases lt_or_ge (∑ k : Fin n, Z (x k)) (n * klDivBase b p₁ q₁ - n * ξ) with hlt | hge
    · rw [abs_of_neg (by linarith [mul_pos hn_pos hξ])]; linarith
    · have : n * klDivBase b p₁ q₁ + n * ξ < ∑ k : Fin n, Z (x k) :=
        lt_of_not_ge fun h ↦ hx_not (hx.mpr ⟨hge, h⟩)
      rw [abs_of_nonneg (by linarith [mul_pos hn_pos hξ])]; linarith
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg (variance_nonneg _ _) (by positivity))
    ((measure_mono_ae hsub).trans hcheb)

/-- Weak-law `ε`-goodness of `δ n = n * ξ` (`ξ > 0`) for i.i.d. product laws and any positive
constant `ε₀ > 0` whenever `klDiv p₁ q₁ ≠ ∞` (without requiring finite second moment). -/
theorem isKLGood_iid_linear (b : ℝ) {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hkl : klDiv p₁ q₁ ≠ ∞)
    {ξ ε₀ : ℝ} (hξ : 0 < ξ) (hε₀ : 0 < ε₀) :
    isKLGood b (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ q₁)) (fun n ↦ n * ξ) (fun _ ↦ ε₀) := by
  obtain ⟨hpq, hint_llr⟩ := klDiv_ne_top_iff.mp hkl
  let Z : α → ℝ := fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal
  have hZ_eq : Z = fun x ↦ (Real.log b)⁻¹ * llr p₁ q₁ x := by
    ext x; simp [Z, Real.logb, llr, div_eq_inv_mul]
  have hint_Z : Integrable Z p₁ := hZ_eq ▸ hint_llr.const_mul (Real.log b)⁻¹
  let D₁ : ℝ := klDivBase b p₁ q₁
  let P : Measure (ℕ → α) := Measure.infinitePi fun _ : ℕ ↦ p₁
  let proj : ∀ n, (ℕ → α) → (Fin n → α) := fun n ω k ↦ ω k.1
  let A : ∀ n, Set (Fin n → α) := fun n ↦
    klTypicalSet b (Measure.pi fun _ : Fin n ↦ p₁) (Measure.pi fun _ : Fin n ↦ q₁)
      ((n : ℝ) * ξ)
  let F : ℕ → (ℕ → α) → ℝ := fun n ω ↦ (proj n ⁻¹' A n).indicator (fun _ ↦ (1 : ℝ)) ω
  have hπ (n : ℕ) : Measurable (proj n) :=
    Measurable.of_eval fun k : Fin n ↦ measurable_pi_apply k.1
  have hAm (n : ℕ) : MeasurableSet (A n) := measurableSet_klTypicalSet _ _ _ _
  have hmap (n : ℕ) : P.map (proj n) = Measure.pi fun _ : Fin n ↦ p₁ := by
    rw [Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]
  have hae_mem : ∀ᵐ ω ∂P, ∀ n : ℕ,
      (proj n ω ∈ A n ↔ (n : ℝ) * D₁ - (n : ℝ) * ξ ≤ ∑ k : Fin n, Z (ω k.1) ∧
        ∑ k : Fin n, Z (ω k.1) ≤ (n : ℝ) * D₁ + (n : ℝ) * ξ) :=
    ae_all_iff.mpr fun n ↦
      (MeasurePreserving.quasiMeasurePreserving ⟨hπ n, hmap n⟩).ae
        (eventually_mem_klTypicalSet_pi_iff b hpq n ((n : ℝ) * ξ))
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 1) := by
    filter_upwards [TauCeti.Probability.strong_law_ae_infinitePi p₁ hint_Z, hae_mem] with
      ω hsl hmem
    have hsl' : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Z (ω i)) atTop (𝓝 D₁) := by
      simpa only [smul_eq_mul, Z, integral_logb_rnDeriv hpq] using hsl
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_order.mp hsl').1 (D₁ - ξ) (by linarith),
      (tendsto_order.mp hsl').2 (D₁ + ξ) (by linarith), eventually_ge_atTop 1] with n hlo hhi hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_eq : ∑ k : Fin n, Z (ω k.1) = ∑ i ∈ Finset.range n, Z (ω i) :=
      Fin.sum_univ_eq_sum_range (fun i ↦ Z (ω i)) n
    have hlo' : (n : ℝ) * D₁ - (n : ℝ) * ξ ≤ ∑ k : Fin n, Z (ω k.1) := by
      rw [hsum_eq]; rw [inv_mul_eq_div, lt_div_iff₀ hnpos] at hlo; linarith
    have hhi' : ∑ k : Fin n, Z (ω k.1) ≤ (n : ℝ) * D₁ + (n : ℝ) * ξ := by
      rw [hsum_eq]; rw [inv_mul_eq_div, div_lt_iff₀ hnpos] at hhi; linarith
    have hmem_proj : ω ∈ proj n ⁻¹' A n := (hmem n).mpr ⟨hlo', hhi'⟩
    exact (Set.indicator_of_mem hmem_proj (fun _ ↦ (1 : ℝ))).symm
  have htend_int := tendsto_integral_of_dominated_convergence (F := F)
    (fun _ : ℕ → α ↦ (1 : ℝ))
    (fun n ↦ (measurable_one.indicator ((hAm n).preimage (hπ n))).aestronglyMeasurable)
    (integrable_const _) (fun n ↦ .of_forall fun ω ↦ by
      change ‖(proj n ⁻¹' A n).indicator (fun _ ↦ (1 : ℝ)) ω‖ ≤ 1
      by_cases hω : ω ∈ proj n ⁻¹' A n <;> simp [hω]) hae_lim
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at htend_int
  have htend : Tendsto (fun n : ℕ ↦ (Measure.pi fun _ : Fin n ↦ p₁).real (A n)) atTop (𝓝 1) :=
    htend_int.congr fun n ↦ by
      change ∫ ω, (proj n ⁻¹' A n).indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
      rw [integral_indicator_const (1 : ℝ) ((hAm n).preimage (hπ n)), smul_eq_mul, mul_one,
        ← map_measureReal_apply (hπ n) (hAm n), hmap n]
  rw [isKLGood_iff]
  exact ((tendsto_order.mp htend).1 (1 - ε₀) (by linarith)).mono fun _ hn ↦ hn.le

private theorem tendstoInDistribution_inv_sqrt_sum_pi
    {p₁ : Measure α} [IsProbabilityMeasure p₁] {Y : α → ℝ} {v : ℝ≥0}
    (hY_meas : Measurable Y) (hY_L2 : MemLp Y 2 p₁)
    (hmean_Y : ∫ x, Y x ∂p₁ = 0) (hvar_Y : ∫ x, Y x ^ 2 ∂p₁ = (v : ℝ)) :
    TendstoInDistribution (fun n (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ * ∑ k : Fin n, Y (x k))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁)) (gaussianReal 0 v) := by
  let P : ∀ n : ℕ, Measure (Fin n → α) := fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁)
  let X : ∀ n : ℕ, ℕ → (Fin n → α) → ℝ :=
    fun n j x ↦ if h : j < n then (√(n : ℝ))⁻¹ * Y (x ⟨j, h⟩) else 0
  have hX_eq (n j : ℕ) (hj : j < n) :
      X n j = fun x : Fin n → α ↦ (√(n : ℝ))⁻¹ * Y (x ⟨j, hj⟩) := by ext x; simp [X, hj]
  have hX_sq (n j : ℕ) (hj : j < n) :
      (fun ω : Fin n → α ↦ X n j ω ^ 2) = fun ω ↦ (n : ℝ)⁻¹ * Y (ω ⟨j, hj⟩) ^ 2 := by
    ext ω; simp [X, hj, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hX_mem : ∀ n, ∀ j < n, MemLp (X n j) 2 (P n) := fun n j hj ↦ hX_eq n j hj ▸
    (hY_L2.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ p₁) ⟨j, hj⟩)).const_mul _
  have htail : ∀ ε > 0, Tendsto (fun n ↦ ∑ j ∈ Finset.range n,
      ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n) atTop (𝓝 0) := fun ε hε ↦ by
    have hs (n : ℕ) : MeasurableSet {y : α | ε * √(n : ℝ) < |Y y|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hY_meas)
    have hdom : Tendsto (fun n : ℕ ↦ ∫ y in {y | ε * √(n : ℝ) < |Y y|}, Y y ^ 2 ∂p₁)
        atTop (𝓝 0) := by
      have ht := tendsto_integral_of_dominated_convergence (fun y ↦ Y y ^ 2)
        (fun n : ℕ ↦ ((hY_meas.pow_const 2).indicator (hs n)).aestronglyMeasurable)
        hY_L2.integrable_sq (fun n ↦ .of_forall fun y ↦ by
          by_cases hy : ε * √(n : ℝ) < |Y y| <;> simp [Set.indicator, hy, sq_nonneg])
        (.of_forall fun y ↦ (tendsto_const_nhds (x := (0 : ℝ))).congr' <|
          ((tendsto_atTop.mp ((tendsto_const_mul_atTop_of_pos hε).mpr
            (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)))
            (|Y y| + 1)).mono fun n (hn : |Y y| + 1 ≤ ε * √(n : ℝ)) ↦
            (Set.indicator_of_notMem (s := {y | ε * √(n : ℝ) < |Y y|})
              (not_lt.mpr (by linarith : |Y y| ≤ ε * √(n : ℝ))) _).symm)
      rw [integral_zero] at ht; exact ht.congr fun n : ℕ ↦ integral_indicator (hs n)
    refine hdom.congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    have hterm (j : ℕ) (hjn : j < n) : ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n =
        (n : ℝ)⁻¹ * ∫ y in {y | ε * √(n : ℝ) < |Y y|}, Y y ^ 2 ∂p₁ := by
      have hset : {ω : Fin n → α | ε < |X n j ω|} =
          Function.eval ⟨j, hjn⟩ ⁻¹' {y : α | ε * √(n : ℝ) < |Y y|} := by
        ext ω; simp only [hX_eq n j hjn, Set.mem_ofPred_eq, mem_preimage, Function.eval,
          abs_mul, abs_of_pos (inv_pos.mpr hsq), lt_inv_mul_iff₀ hsq, mul_comm ε]
      rw [hset, hX_sq n j hjn, ← integral_indicator ((hs n).preimage (measurable_pi_apply _))]
      exact (integral_comp_eval (μ := fun _ : Fin n ↦ p₁) (i := ⟨j, hjn⟩) (((hY_meas.pow_const
        2).const_mul (n : ℝ)⁻¹).indicator (hs n)).aestronglyMeasurable).trans
        (by rw [integral_indicator (hs n), integral_const_mul])
    dsimp only; rw [Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  have hindep : ∀ n, iIndepFun ((Finset.range n).restrict (X n)) (P n) := fun n ↦ by
    let e : ↥(Finset.range n) → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
    have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
    have hcomp : (fun (k : Fin n) (x : Fin n → α) ↦ (√(n : ℝ))⁻¹ * Y (x k)) ∘ e =
        (Finset.range n).restrict (X n) := by
      funext j; exact (hX_eq n j.1 (Finset.mem_range.mp j.2)).symm
    exact hcomp ▸ (iIndepFun_pi (μ := fun _ : Fin n ↦ p₁) (X := fun _ (y : α) ↦
      (√(n : ℝ))⁻¹ * Y y) fun _ ↦ (measurable_const.mul hY_meas).aemeasurable).precomp
      (g := e) he
  have hmean : ∀ n, ∀ j < n, ∫ ω, X n j ω ∂P n = 0 := fun n j hj ↦ by
    rw [hX_eq n j hj, integral_const_mul, integral_comp_eval (μ := fun _ : Fin n ↦ p₁)
      (i := ⟨j, hj⟩) hY_meas.aestronglyMeasurable, hmean_Y, mul_zero]
  have hvar :
      Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, X n j ω ^ 2 ∂P n) atTop (𝓝 (v : ℝ)) := by
    refine tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ ?_
    have hterm (j : ℕ) (hjn : j < n) : ∫ ω, X n j ω ^ 2 ∂P n = (n : ℝ)⁻¹ * (v : ℝ) := by
      rw [hX_sq n j hjn, integral_const_mul, integral_comp_eval (μ := fun _ : Fin n ↦ p₁)
        (i := ⟨j, hjn⟩) (hY_meas.pow_const 2).aestronglyMeasurable, hvar_Y]
    dsimp only; rw [Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj),
      Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hn.ne')]
  refine ((isLindebergArray_iff.mpr ⟨hX_mem, htail⟩).tendstoInDistribution_sum hindep hmean
    hvar (HasLaw.id (μ := gaussianReal 0 v))).congr
    (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun _ ↦ rfl)
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X n j x) n]; dsimp only; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by dsimp only [X]; rw [dite_eq_left k.isLt]

/-- **I.i.d. CLT for the log-likelihood ratio**: when `p₁ ≪ q₁` and `llr p₁ q₁ ∈ L²(p₁)`,
`(√n)⁻¹ ∑_k (log_b(dp₁/dq₁(x_k)) - D_b(p₁ ‖ q₁))` converges in distribution to `N(0, v)`. -/
theorem tendstoInDistribution_llr_pi_iid {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁) :
    TendstoInDistribution
      (fun n (x : Fin n → α) ↦
        (√(n : ℝ))⁻¹ * ∑ k : Fin n,
          (Real.logb b (p₁.rnDeriv q₁ (x k)).toReal - klDivBase b p₁ q₁))
      atTop (id : ℝ → ℝ) (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁))
      (gaussianReal 0 (Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁]).toNNReal) := by
  let Z : α → ℝ := fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal
  have hZ_L2 : MemLp Z 2 p₁ := memLp_logb_rnDeriv hL2
  have hY_meas : Measurable (fun x ↦ Z x - klDivBase b p₁ q₁) :=
    ((Measure.measurable_rnDeriv p₁ q₁).ennreal_toReal.log.div_const _).sub measurable_const
  refine tendstoInDistribution_inv_sqrt_sum_pi (Y := fun x ↦ Z x - klDivBase b p₁ q₁)
    hY_meas (hZ_L2.sub (memLp_const _)) ?_ ?_
  · rw [integral_sub (hZ_L2.integrable one_le_two) (integrable_const _), integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_logb_rnDeriv hpq, sub_self]
  · rw [Real.coe_toNNReal _ (variance_nonneg Z p₁),
      variance_eq_integral hZ_L2.aemeasurable (μ := p₁), integral_logb_rnDeriv hpq]

/-- **I.i.d. CLT limit for typical-set probability**: for `llr p₁ q₁ ∈ L²(p₁)` and nonzero
`v := Var[log_b (dp₁/dq₁); p₁]`, `p₁^n(klTypicalSet _ _ _ (c √n)) → 1 - 2 Q(c / √v)`. -/
theorem tendsto_measureReal_klTypicalSet_iid_clt {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁)
    (hv : Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] ≠ 0) {c : ℝ} (hc : 0 ≤ c) :
    Tendsto (fun n : ℕ ↦
      (Measure.pi (fun _ : Fin n ↦ p₁)).real
        (klTypicalSet b (Measure.pi (fun _ : Fin n ↦ p₁))
          (Measure.pi (fun _ : Fin n ↦ q₁)) (c * √(n : ℝ)))) atTop
      (𝓝 (1 - 2 * (gaussianReal 0 1).real
        (Set.Ioi (c / √Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁])))) := by
  let Z : α → ℝ := fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal
  let P : ∀ n : ℕ, Measure (Fin n → α) := fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁)
  let S : ∀ n : ℕ, (Fin n → α) → ℝ :=
    fun n x ↦ (√(n : ℝ))⁻¹ * ∑ k : Fin n, (Z (x k) - klDivBase b p₁ q₁)
  let v : ℝ≥0 := (Var[Z; p₁]).toNNReal
  have hv_coe : (v : ℝ) = Var[Z; p₁] := Real.coe_toNNReal _ (variance_nonneg Z p₁)
  have hv' : v ≠ 0 := fun h ↦ hv (by rw [← hv_coe, h, NNReal.coe_zero])
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv'
  have hcont : Continuous (cdf (gaussianReal 0 v)) :=
    by simpa only [Measure.map_id] using Measure.continuous_cdf_of_noAtoms (gaussianReal 0 v)
  have hcdf (y : ℝ) :
      Tendsto (fun n ↦ cdf ((P n).map (S n)) y) atTop (𝓝 (cdf (gaussianReal 0 v) y)) := by
    simpa only [Measure.map_id] using (tendstoInDistribution_llr_pi_iid (b := b) hpq
      hL2).tendsto_cdf_of_continuousAt (by simpa only [Measure.map_id] using hcont.continuousAt)
  have hlim_val : cdf (gaussianReal 0 v) c - cdf (gaussianReal 0 v) (-c) =
      1 - 2 * (gaussianReal 0 1).real (Set.Ioi (c / √(v : ℝ))) := by
    rw [TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv' c,
      TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one 0 hv' (-c), sub_zero, sub_zero,
      neg_div, TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      Measure.measureReal_Ioi_eq_one_sub_cdf]; ring
  have hprob_eq : ∀ᶠ n in atTop,
      (P n).real (klTypicalSet b (P n) (Measure.pi (fun _ : Fin n ↦ q₁)) (c * √(n : ℝ))) =
        (P n).real {x | S n x ∈ Set.Icc (-c) c} := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsq_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    refine measureReal_congr ?_
    filter_upwards [eventually_mem_klTypicalSet_pi_iff b hpq n (c * √(n : ℝ))] with x hx
    change (x ∈ klTypicalSet b (P n) (Measure.pi fun _ ↦ q₁)
      (c * √(n : ℝ))) ↔ -c ≤ S n x ∧ S n x ≤ c
    rw [hx]; simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ hsq_pos, div_le_iff₀ hsq_pos]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦ measurable_const.mul
    (Finset.measurable_sum Finset.univ fun k _ ↦ (((Measure.measurable_rnDeriv p₁ q₁).comp
      (measurable_pi_apply k)).ennreal_toReal.log.div_const (Real.log b)).sub measurable_const)
  rw [show Var[Z; p₁] = (v : ℝ) from hv_coe.symm, ← hlim_val]
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨d, hd_pos, hd⟩ := Metric.continuousAt_iff.mp hcont.continuousAt _ (half_pos hε)
  have hη : 0 < d / 2 := half_pos hd_pos
  have hcdf_eta : |cdf (gaussianReal 0 v) (-c - d / 2) - cdf (gaussianReal 0 v) (-c)| <
      ε / 2 := hd (by
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη]; exact half_lt_self hd_pos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (hprob_eq.and (((hcdf c).sub (hcdf (-c))).eventually
    (Metric.ball_mem_nhds _ (half_pos hε)))).and (((hcdf c).sub
      (hcdf (-c - d / 2))).eventually (Metric.ball_mem_nhds _ (half_pos hε)))
  refine ⟨N, fun n hn ↦ ?_⟩; obtain ⟨⟨h1, h2⟩, h3⟩ := hN n hn
  simp only [Real.dist_eq] at h2 h3 ⊢
  have hIoc (a : ℝ) (ha : a ≤ c) : cdf ((P n).map (S n)) c - cdf ((P n).map (S n)) a =
      (P n).real (S n ⁻¹' Set.Ioc a c) := by
    rw [← Measure.measureReal_Ioc_eq_cdf_sub _ ha,
      map_measureReal_apply (hS_meas n) measurableSet_Ioc]
  have hlo : cdf ((P n).map (S n)) c - cdf ((P n).map (S n)) (-c) ≤
      (P n).real {x | S n x ∈ Set.Icc (-c) c} := by
    rw [hIoc (-c) (by linarith)]; exact measureReal_mono fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  have hhi : (P n).real {x | S n x ∈ Set.Icc (-c) c} ≤
      cdf ((P n).map (S n)) c - cdf ((P n).map (S n)) (-c - d / 2) := by
    rw [hIoc (-c - d / 2) (by linarith [hc, hη])]
    exact measureReal_mono fun _ hx ↦ ⟨by linarith [hx.1, hη], hx.2⟩
  rw [h1]; rw [abs_lt] at h2 h3 hcdf_eta ⊢; exact ⟨by linarith, by linarith⟩

/-- Asymptotic CLT `ε`-goodness criterion: if `0 ≤ c` satisfies
`2 * Q(c / √Var[log_b (dp₁/dq₁); p₁]) < ε₀`, then `δ n = c * √n` is `(fun _ ↦ ε₀)`-good. -/
theorem isKLGood_iid_clt_of_lt {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁)
    (hv : Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] ≠ 0) {c ε₀ : ℝ} (hc : 0 ≤ c)
    (hε₀ : 2 * (gaussianReal 0 1).real
      (Set.Ioi (c / √Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁])) < ε₀) :
    isKLGood b (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ q₁)) (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) := by
  rw [isKLGood_iff]
  exact ((tendsto_order.mp (tendsto_measureReal_klTypicalSet_iid_clt (b := b) hpq hL2 hv hc)).1
    (1 - ε₀) (by linarith)).mono fun _ h ↦ h.le

/-- Inverse-`Q` CLT `ε`-goodness criterion: for `0 < ε₀ ≤ 1`,
`√Var[log_b (dp₁/dq₁); p₁] * (√2 * erfInv (1 - ε₀)) < c` implies `(fun _ ↦ ε₀)`-goodness. -/
theorem isKLGood_iid_clt_erfInv {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁)
    (hv : Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] ≠ 0)
    {c ε₀ : ℝ} (hε₀ : 0 < ε₀) (hε₁ : ε₀ ≤ 1)
    (hc : √Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] *
      (√2 * Real.erfInv (1 - ε₀)) < c) :
    isKLGood b (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ q₁)) (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) := by
  have hsqrt : 0 < √Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] :=
    Real.sqrt_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) hv.symm)
  have hmem : 1 - ε₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have herf0 : 0 ≤ Real.erfInv (1 - ε₀) := by_contra fun hlt ↦ by
    have h := TauCeti.Real.strictMono_erf (lt_of_not_ge hlt)
    rw [Real.erf_erfInv hmem, TauCeti.Real.erf_zero] at h; linarith
  have herf : 1 - ε₀ <
      TauCeti.Real.erf (c / √(2 * Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁])) :=
    (Real.erfInv_lt_iff hmem).mp (by
      rw [Real.sqrt_mul zero_le_two, lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hsqrt)]
      linarith)
  refine isKLGood_iid_clt_of_lt hpq hL2 hv ((mul_nonneg hsqrt.le
    (mul_nonneg (Real.sqrt_pos.mpr zero_lt_two).le herf0)).trans hc.le) ?_
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal 0 one_ne_zero, sub_zero, NNReal.coe_one,
    mul_one, TauCeti.Real.erfc_def, div_div, ← Real.sqrt_mul (variance_nonneg _ _), mul_comm _ 2]
  linarith

/-- Converse asymptotic CLT criterion: if `0 ≤ c` satisfies
`ε₀ < 2 * Q(c / √Var[log_b (dp₁/dq₁); p₁])`, then `δ n = c * √n` is not `(fun _ ↦ ε₀)`-good. -/
theorem not_isKLGood_iid_clt_of_lt {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁)
    (hv : Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] ≠ 0) {c ε₀ : ℝ} (hc : 0 ≤ c)
    (hε₀ : ε₀ < 2 * (gaussianReal 0 1).real
      (Set.Ioi (c / √Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁]))) :
    ¬ isKLGood b (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ q₁)) (fun n ↦ c * √(n : ℝ)) (fun _ ↦ ε₀) :=
  fun hgood ↦ absurd (ge_of_tendsto
    (tendsto_measureReal_klTypicalSet_iid_clt (b := b) hpq hL2 hv hc) hgood.eventually)
    (by linarith)

/-- Any tolerance family `δ` satisfying `δ n / √n → ∞` is `ε`-good for all constant `ε₀ > 0`
in the i.i.d. setting when `llr p₁ q₁ ∈ L²(p₁)`. -/
theorem isKLGood_iid_of_tendsto_div_sqrt {b : ℝ} {p₁ q₁ : Measure α}
    [IsProbabilityMeasure p₁] [IsProbabilityMeasure q₁] (hpq : p₁ ≪ q₁)
    (hL2 : MemLp (llr p₁ q₁) 2 p₁) {δ : ℕ → ℝ}
    (hδ : Tendsto (fun n : ℕ ↦ δ n / √(n : ℝ)) atTop atTop) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    isKLGood b (fun n ↦ Measure.pi (fun _ : Fin n ↦ p₁))
      (fun n ↦ Measure.pi (fun _ : Fin n ↦ q₁)) δ (fun _ ↦ ε₀) := by
  let Z : α → ℝ := fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal
  by_cases hv : Var[Z; p₁] = 0
  · have hae_Z : ∀ᵐ x ∂p₁, Z x = klDivBase b p₁ q₁ := by
      simpa [integral_logb_rnDeriv hpq] using
        ae_eq_integral_of_variance_eq_zero (memLp_logb_rnDeriv (b := b) hL2) hv
    rw [isKLGood_iff]
    filter_upwards [(tendsto_atTop.mp hδ) 0, eventually_gt_atTop 0] with n hn_div hn_pos
    have hsq : 0 < √(n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)
    have hn_nonneg : 0 ≤ δ n :=
      (div_nonneg_iff.mp hn_div).elim (·.1) fun h ↦ absurd h.2 hsq.not_ge
    clear hn_div; let P := Measure.pi (fun _ : Fin n ↦ p₁)
    have hprob_one : P.real (klTypicalSet b P (Measure.pi fun _ ↦ q₁) (δ n)) = 1 := by
      rw [← probReal_univ (μ := P)]; refine measureReal_congr ?_
      filter_upwards [eventually_mem_klTypicalSet_pi_iff b hpq n (δ n), ae_all_iff.mpr fun k ↦
        (measurePreserving_eval _ k).quasiMeasurePreserving.ae hae_Z] with x hx hxk
      change x ∈ klTypicalSet b P (Measure.pi fun _ ↦ q₁) (δ n) ↔ x ∈ Set.univ
      simp only [Set.mem_univ, iff_true]
      rw [hx, show ∑ k : Fin n, Z (x k) = n * klDivBase b p₁ q₁ by simp [hxk]]
      exact ⟨by linarith, by linarith⟩
    linarith
  · have htail : Tendsto (fun u : ℝ ↦ (gaussianReal 0 1).real (Set.Ioi u)) atTop (𝓝 0) := by
      simpa [Measure.measureReal_Ioi_eq_one_sub_cdf] using
        (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_cdf_atTop (gaussianReal 0 1))
    have hv_pos : 0 < √Var[Z; p₁] :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) (Ne.symm hv))
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp htail).2 (ε₀ / 2) (half_pos hε₀))
    let c : ℝ := max 0 (M * √Var[Z; p₁])
    refine (isKLGood_iid_clt_of_lt hpq hL2 hv (le_max_left _ _) <| by
      have hm := hM (c / √Var[Z; p₁]) ((le_div_iff₀ hv_pos).mpr (le_max_right _ _))
      linarith).mono_eventually ?_ (.of_forall fun _ ↦ le_rfl)
    filter_upwards [(tendsto_atTop.mp hδ) c, eventually_gt_atTop 0] with n hn hn_pos
    exact (le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))).mp hn

/-- Counterexample to the unrestricted Section III IID CLT criterion (`ISIT_arxiv.tex` L549–560):
taking `p₁ = N(0, 2)`, `q₁ = N(0, 1)`, `b = exp 1`, `δ n = 2 n`, and `ε n = 2 Q(√(8 n))`
satisfies `ε n ≥ 2 Q(δ n / (σ √n))` and `δ n ≥ σ √n Q⁻¹(ε n / 2)` for all `n ≥ 1`, yet fails
`isKLGood` (`p₁^n(A^[n]) < 1 - ε n` for all `n ≥ 20`). -/
theorem not_kl_iid_clt_iff_unrestricted :
    ∃ (p₁ q₁ : Measure ℝ) (b : ℝ) (δ ε : ℕ → ℝ),
      IsProbabilityMeasure p₁ ∧ IsProbabilityMeasure q₁ ∧ 1 < b ∧
      p₁ ≪ q₁ ∧ MemLp (llr p₁ q₁) 2 p₁ ∧
      0 < Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] ∧
      (∀ᶠ n in atTop, 0 < δ n ∧ 0 < ε n ∧ ε n < 1) ∧
      (∀ᶠ n in atTop, ε n ≥ 2 * gaussianQ (δ n /
        (√Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] * √(n : ℝ)))) ∧
      (∀ᶠ n in atTop, δ n ≥ √Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] *
        √(n : ℝ) * gaussianQInv (ε n / 2)) ∧
      ¬ isKLGood b (fun n ↦ Measure.pi fun _ : Fin n ↦ p₁)
          (fun n ↦ Measure.pi fun _ : Fin n ↦ q₁) δ ε := by
  let p₁ : Measure ℝ := gaussianReal 0 2
  let q₁ : Measure ℝ := gaussianReal 0 1
  let b : ℝ := Real.exp 1
  let δ : ℕ → ℝ := fun n ↦ 2 * (n : ℝ)
  let ε : ℕ → ℝ := fun n ↦ 2 * gaussianQ (√(8 * (n : ℝ)))
  have hv2 : (2 : ℝ≥0) ≠ 0 := two_ne_zero
  have hv1 : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  have hpq : p₁ ≪ q₁ := gaussianReal_absolutelyContinuous_gaussianReal 0 0 hv2 hv1
  have hllr_ae : llr p₁ q₁ =ᵐ[p₁] fun x : ℝ ↦ -2⁻¹ * Real.log 2 + 4⁻¹ * x ^ 2 := by
    refine (llr_gaussianReal_ae 0 0 hv2 hv1).mono fun x hx ↦ ?_
    rw [hx]
    norm_num [Real.log_div]
    ring
  have hZ_ae : (fun x : ℝ ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal) =ᵐ[p₁]
      fun x : ℝ ↦ -2⁻¹ * Real.log 2 + 4⁻¹ * x ^ 2 := by
    rw [show (fun x : ℝ ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal) = llr p₁ q₁ from by
      ext x; simp [b, Real.logb, Real.log_exp, llr]]
    exact hllr_ae
  have hsq_memLp : MemLp (fun x : ℝ ↦ x ^ 2) 2 p₁ :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr
      ((show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ x ^ 4 from by ext x; ring) ▸
        TauCeti.integrable_pow_gaussianReal 0 2 4)
  have hllr_memLp : MemLp (llr p₁ q₁) 2 p₁ :=
    MemLp.ae_eq hllr_ae.symm ((memLp_const (-2⁻¹ * Real.log 2)).add (hsq_memLp.const_mul 4⁻¹))
  have hvar_sq : Var[fun x : ℝ ↦ x ^ 2; p₁] = 8 := by
    rw [variance_eq_sub hsq_memLp]
    simp only [Pi.pow_apply, p₁, TauCeti.Probability.integral_sq_gaussianReal]
    rw [show (fun x : ℝ ↦ (x ^ 2) ^ 2) = fun x ↦ (x - 0) ^ (2 * 2) by ext x; ring,
      TauCeti.Probability.integral_sub_pow_four_gaussianReal]
    norm_num
  have hvar : Var[fun x ↦ Real.logb b (p₁.rnDeriv q₁ x).toReal; p₁] = 1 / 2 := by
    rw [variance_congr hZ_ae,
      variance_const_add (hsq_memLp.aestronglyMeasurable.const_mul _) _,
      variance_const_mul, hvar_sq]
    norm_num
  have hD₁ : klDivBase b p₁ q₁ = -2⁻¹ * Real.log 2 + 2⁻¹ := by
    rw [klDivBase_exp_one, toReal_klDiv_gaussianReal 0 0 hv2 hv1]
    norm_num [Real.log_div]
    ring
  refine ⟨p₁, q₁, b, δ, ε, inferInstance, inferInstance, Real.one_lt_exp_iff.mpr zero_lt_one,
    hpq, hllr_memLp, by linarith [hvar], ?_, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hq := strictAnti_gaussianQ (by positivity : 0 < √(8 * (n : ℝ)))
    exact ⟨by positivity, mul_pos two_pos (gaussianQ_pos _), by linarith [gaussianQ_zero]⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [hvar, ← Real.sqrt_sq (by positivity : 0 ≤ δ n / (√(1 / 2 : ℝ) * √(n : ℝ))),
      show (δ n / (√(1 / 2 : ℝ) * √(n : ℝ))) ^ 2 = 8 * (n : ℝ) by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hp.le]
        field_simp; ring]
  · refine Eventually.of_forall fun n ↦ ?_
    rw [hvar, show ε n / 2 = gaussianQ (√(8 * (n : ℝ))) by dsimp only [ε]; ring,
      gaussianQInv_gaussianQ, mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg n),
      ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      show (1 / 2 : ℝ) * ((n : ℝ) * (8 * (n : ℝ))) = (2 * (n : ℝ)) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · intro hgood
    refine not_eventually_gaussianQ_eight_mul_le_chiSquared (hgood.eventually.mono fun n hn ↦ ?_)
    let P : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ p₁
    let Q : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ q₁
    let T : (Fin n → ℝ) → ℝ := fun x ↦ ∑ k : Fin n, x k ^ 2 / 2
    have hae_coord : ∀ᵐ x ∂P, ∀ k : Fin n,
        Real.logb b (p₁.rnDeriv q₁ (x k)).toReal = -2⁻¹ * Real.log 2 + 4⁻¹ * x k ^ 2 :=
      ae_all_iff.mpr fun k ↦
        (measurePreserving_eval (fun _ : Fin n ↦ p₁) k).quasiMeasurePreserving.ae hZ_ae
    have hprob_eq : P.real (klTypicalSet b P Q (δ n)) =
        P.real (T ⁻¹' Set.Icc ((n : ℝ) - 2 * (2 * (n : ℝ))) ((n : ℝ) + 2 * (2 * (n : ℝ)))) := by
      refine measureReal_congr ?_
      filter_upwards [eventually_mem_klTypicalSet_pi_iff b hpq n (δ n), hae_coord] with x hx hxk
      rw [hx, Set.mem_preimage, Set.mem_Icc]
      have hsum : ∑ k : Fin n, Real.logb b (p₁.rnDeriv q₁ (x k)).toReal - n * klDivBase b p₁ q₁ =
          2⁻¹ * (T x - (n : ℝ)) := by
        simp_rw [hxk, hD₁, T, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
        ring
      dsimp only [δ]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith [hsum], by linarith [hsum]⟩
    have hscale : (gaussianReal 0 1).map (fun t : ℝ ↦ √2 * t) = p₁ := by
      rw [gaussianReal_map_const_mul (μ := 0) (v := 1) (√2)]
      congr 1
      · ring
      · exact Subtype.ext (by simp)
    have hpi_map : (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun (y : Fin n → ℝ) k ↦ √2 * y k) = P := by
      rw [Measure.pi_map_pi (f := fun _ (t : ℝ) ↦ √2 * t)
        fun _ ↦ (measurable_const.mul measurable_id).aemeasurable]
      simp_rw [hscale]; rfl
    have hT_meas : Measurable T := Finset.measurable_sum Finset.univ fun k _ ↦
      ((measurable_pi_apply k).pow_const 2).div_const 2
    have hf_meas : Measurable (fun (y : Fin n → ℝ) k ↦ √2 * y k) :=
      Measurable.of_eval fun k ↦ measurable_const.mul (measurable_pi_apply k)
    have hchi : P.map T = TauCeti.Probability.chiSquaredMeasure (n : ℝ) := by
      rw [← hpi_map, Measure.map_map hT_meas hf_meas]
      have hcomp : T ∘ (fun (y : Fin n → ℝ) k ↦ √2 * y k) = fun y : Fin n → ℝ ↦ ∑ k, y k ^ 2 := by
        ext y
        exact Finset.sum_congr rfl fun k _ ↦ by
          dsimp only [T]; rw [mul_pow, Real.sq_sqrt zero_le_two]; ring
      rw [hcomp]
      simpa [Fintype.card_fin] using
        TauCeti.Probability.map_sum_sq_pi_gaussianReal (ι := Fin n) 1
    rw [hprob_eq, ← map_measureReal_apply hT_meas measurableSet_Icc, hchi] at hn
    exact hn

end IIDExamples

end Papers.arxiv_2501_12066
