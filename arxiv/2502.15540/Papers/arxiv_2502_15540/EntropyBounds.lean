module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi, Piotr
   Krasnowski, "Generalization Guarantees for Representation Learning via Data-Dependent
   Gaussian Mixture Priors", arXiv:2502.15540 (v2), https://arxiv.org/abs/2502.15540. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
public import Papers.arxiv_2502_15540.Defs
import PaperLib.InformationTheory.Entropy.Shannon
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# Binary Jensen-Shannon Entropy Bounds, Label-Matching Swaps, and Symmetric-Prior MGF Bounds

This module establishes the analytical properties of the binary Shannon entropy $h_b$, binary
Jensen-Shannon divergence $h_D$, label-shift envelope $h_C$, and upper inverse $h_D^{-1}$, together
with the label-matching swap permutations, Lemma 1, and the symmetric-prior
moment-generating-function bound under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_15540.bernoulliMeasure`,
  `Papers.arxiv_2502_15540.hD_eq_two_div_log_two_mul_jensenShannonDiv`: bridge from $h_D(x_1,x_2)$
  to `InformationTheory.jensenShannonDiv` on Bernoulli measures over `Bool`.
* `Papers.arxiv_2502_15540.hD_nonneg`, `hD_le_two`, `convexOn_hD`, `antitoneOn_hD_left`,
  `monotoneOn_hD_right`, `le_hD_zero`, `sub_sq_le_hD`: range, joint convexity, section monotonicity,
  realizable linear lower bound, and squared-difference lower bound for $h_D$.
* `Papers.arxiv_2502_15540.hC_nonneg`, `hC_zero`, `hC_comm`, `hC_eq_at_right_endpoint`,
  `continuousOn_hC`, `le_hDInv`, `hDInv_le_one`, `le_hDInv_min_two`: properties of $h_C$ and
  $h_D^{-1}$.
* `Papers.arxiv_2502_15540.hD_sub_hC_le_hD_add_sub`, `matchedLabelCount`, `labelMatchPermLeft`,
  `labelMatchPermRight`, `swapPermPartial`, `swapPermFull`, `lem_claim`: scalar shift inequality,
  label-matching permutations, and Lemma 1.
* `Papers.arxiv_2502_15540.bernoulli_mgf_hD_le_n`, `prior_mgf_le_n`, `predLawP2_mgf_le_n`:
  $\mathrm{Bern}(1/2)^{\otimes n}$ MGF bound ($\le n$ for $n \ge 3$) and conditional/marginal MGF
  bounds under symmetric priors.

## Source correspondence

* `arXiv:2502.15540v2`, Section 3.1, Appendix A, and Appendix G.2:
  properties of $h_b$, $h_D$, $h_C$, and $h_D^{-1}$.
* `arXiv:2502.15540v2`, Appendix G.1, Lemma 1, and Appendix G.5: label-matching permutations, scalar
  shift bound, Lemma 1, and symmetric-prior MGF inequality.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_15540

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

/-! ### 1. Properties of $h_b$, $h_D$, $h_C$, and $h_D^{-1}$ -/

section EntropyProperties

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

private theorem log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp zero_lt_two]; linarith [Real.add_one_lt_exp one_ne_zero]

theorem binEntropy2_nonneg {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ binEntropy2 x := by
  rw [binEntropy2_def]; exact div_nonneg (Real.binEntropy_nonneg hx.1 hx.2) log_two_pos.le

theorem binEntropy2_le_one (x : ℝ) : binEntropy2 x ≤ 1 := by
  rw [binEntropy2_def]; exact (div_le_one log_two_pos).mpr Real.binEntropy_le_log_two

@[fun_prop]
theorem continuous_binEntropy2 : Continuous binEntropy2 := by
  rw [funext binEntropy2_def]; exact Real.binEntropy_continuous.div_const _

theorem strictConcaveOn_binEntropy2 : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEntropy2 := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [binEntropy2_def, smul_eq_mul]
  have h := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
  simp only [smul_eq_mul] at h
  rw [mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_lt_div_of_pos_right h log_two_pos

theorem concaveOn_binEntropy2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEntropy2 :=
  strictConcaveOn_binEntropy2.concaveOn

theorem strictMonoOn_binEntropy2 : StrictMonoOn binEntropy2 (Set.Icc (0 : ℝ) 2⁻¹) := by
  intro a ha b hb hab; rw [binEntropy2_def, binEntropy2_def]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictMonoOn ha hb hab) log_two_pos

theorem strictAntiOn_binEntropy2 : StrictAntiOn binEntropy2 (Set.Icc (2⁻¹ : ℝ) 1) := by
  intro a ha b hb hab; rw [binEntropy2_def, binEntropy2_def]
  exact div_lt_div_of_pos_right (Real.binEntropy_strictAntiOn ha hb hab) log_two_pos

private noncomputable def bernoulliPMF (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal x else ENNReal.ofReal (1 - x)) (by
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, ← ENNReal.ofReal_add hx.1 (sub_nonneg.mpr hx.2)]
    norm_num)

/-- Bernoulli probability measure on `Bool` assigning probability $x \in [0, 1]$ to `true` and
$1 - x$ to `false`. -/
noncomputable def bernoulliMeasure (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) : Measure Bool :=
  (bernoulliPMF x hx).toMeasure

instance instIsProbabilityMeasureBernoulliMeasure (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (bernoulliMeasure x hx) := by unfold bernoulliMeasure; infer_instance

@[simp, grind =]
theorem bernoulliMeasure_singleton_true (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure x hx {true} = ENNReal.ofReal x := by simp [bernoulliMeasure, bernoulliPMF]

@[simp, grind =]
theorem bernoulliMeasure_singleton_false (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure x hx {false} = ENNReal.ofReal (1 - x) := by
  simp [bernoulliMeasure, bernoulliPMF]

private theorem pmfShannonEntropyReal_bernoulliPMF (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    pmfShannonEntropyReal (bernoulliPMF x hx) = Real.binEntropy x := by
  rw [pmfShannonEntropyReal_def, Fintype.sum_bool,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp [bernoulliPMF, ENNReal.toReal_ofReal hx.1, ENNReal.toReal_ofReal (sub_nonneg.mpr hx.2)]

private theorem bernoulliPMF_mix {a b : ℝ≥0} (hab : a + b = 1) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliPMF x hx).mix hab (bernoulliPMF y hy) =
      bernoulliPMF ((a : ℝ) * x + (b : ℝ) * y) (convex_Icc 0 1 hx hy a.coe_nonneg b.coe_nonneg
        (by exact_mod_cast congrArg NNReal.toReal hab)) := by
  ext s
  have hab_r : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast congrArg NNReal.toReal hab
  rw [PMF.mix_apply]
  cases s <;> simp only [bernoulliPMF, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg (sub_nonneg.mpr hx.2))
        (mul_nonneg b.coe_nonneg (sub_nonneg.mpr hy.2))]
    congr 1; linarith
  · rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul a.coe_nonneg, ← ENNReal.ofReal_mul b.coe_nonneg,
      ← ENNReal.ofReal_add (mul_nonneg a.coe_nonneg hx.1) (mul_nonneg b.coe_nonneg hy.1)]

theorem hD_eq_two_div_log_two_mul_jensenShannonDiv {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    hD x₁ x₂ = (2 / Real.log 2) *
      (jensenShannonDiv (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂)).toReal := by
  have hhalf : (2⁻¹ : ℝ≥0) + 2⁻¹ = 1 := by ext; norm_num
  have hgap := pmfShannonEntropyReal_midpoint_sub_eq_jensenShannonDiv
    (bernoulliPMF x₁ hx₁) (bernoulliPMF x₂ hx₂)
  rw [bernoulliPMF_mix hhalf hx₁ hx₂, pmfShannonEntropyReal_bernoulliPMF,
    pmfShannonEntropyReal_bernoulliPMF, pmfShannonEntropyReal_bernoulliPMF] at hgap
  change Real.binEntropy ((2⁻¹ : ℝ) * x₁ + (2⁻¹ : ℝ) * x₂) -
      ((2⁻¹ : ℝ) * Real.binEntropy x₁ + (2⁻¹ : ℝ) * Real.binEntropy x₂) =
    (jensenShannonDiv (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂)).toReal at hgap
  rw [← hgap, show (2⁻¹ : ℝ) * x₁ + (2⁻¹ : ℝ) * x₂ = (x₁ + x₂) / 2 by ring,
    hD_def, binEntropy2_def, binEntropy2_def, binEntropy2_def]
  have hne : Real.log 2 ≠ 0 := log_two_pos.ne'
  field_simp; ring

theorem hD_nonneg {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ hD x₁ x₂ := by
  rw [hD_eq_two_div_log_two_mul_jensenShannonDiv hx₁ hx₂]
  exact mul_nonneg (div_nonneg zero_le_two log_two_pos.le) ENNReal.toReal_nonneg

theorem hD_le_two {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    hD x₁ x₂ ≤ 2 := by
  rw [hD_eq_two_div_log_two_mul_jensenShannonDiv hx₁ hx₂]
  have hjs : (jensenShannonDiv (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂)).toReal ≤
      Real.log 2 :=
    ENNReal.toReal_le_of_le_ofReal log_two_pos.le jensenShannonDiv_le_ofReal_log_two
  exact (mul_le_mul_of_nonneg_left hjs (div_nonneg zero_le_two log_two_pos.le)).trans_eq
    (div_mul_cancel₀ 2 log_two_pos.ne')

theorem hD_mem_Icc {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    hD x₁ x₂ ∈ Set.Icc (0 : ℝ) 2 := ⟨hD_nonneg hx₁ hx₂, hD_le_two hx₁ hx₂⟩

theorem hD_one_sub (x₁ x₂ : ℝ) : hD (1 - x₁) (1 - x₂) = hD x₁ x₂ := by
  rw [hD_def, hD_def, show (1 - x₁ + (1 - x₂)) / 2 = 1 - (x₁ + x₂) / 2 by ring,
    binEntropy2_one_sub, binEntropy2_one_sub, binEntropy2_one_sub]

theorem hD_self_one_sub (x : ℝ) : hD x (1 - x) = 2 - 2 * binEntropy2 x := by
  rw [hD_def, show (x + (1 - x)) / 2 = 1 / 2 by ring, binEntropy2_half, binEntropy2_one_sub]; ring

@[fun_prop]
theorem continuous_hD : Continuous (fun p : ℝ × ℝ ↦ hD p.1 p.2) := by
  have h : (fun p : ℝ × ℝ ↦ hD p.1 p.2) =
      fun p ↦ 2 * binEntropy2 ((p.1 + p.2) / 2) - binEntropy2 p.1 - binEntropy2 p.2 :=
    funext fun p ↦ hD_def p.1 p.2
  rw [h]; fun_prop

theorem continuousOn_hD :
    ContinuousOn (fun p : ℝ × ℝ ↦ hD p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
  continuous_hD.continuousOn

@[fun_prop]
theorem measurable_hD : Measurable (fun p : ℝ × ℝ ↦ hD p.1 p.2) := continuous_hD.measurable

private theorem bernoulliMeasure_congr {x y : ℝ} (hxy : x = y)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    bernoulliMeasure x hx = bernoulliMeasure y hy := by
  subst hxy; rfl

theorem convexOn_hD :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun p : ℝ × ℝ ↦ hD p.1 p.2) := by
  refine ⟨(convex_Icc 0 1).prod (convex_Icc 0 1), fun p hp q hq a b ha hb hab ↦ ?_⟩
  let a' : ℝ≥0 := ⟨a, ha⟩; let b' : ℝ≥0 := ⟨b, hb⟩
  have ha' : (a' : ℝ) = a := NNReal.coe_mk a ha
  have hb' : (b' : ℝ) = b := NNReal.coe_mk b hb
  have hab' : a' + b' = 1 := Subtype.ext hab
  have hpq1 : a * p.1 + b * q.1 ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hp.1 hq.1 ha hb hab
  have hpq2 : a * p.2 + b * q.2 ∈ Set.Icc (0 : ℝ) 1 := convex_Icc 0 1 hp.2 hq.2 ha hb hab
  have hm1 : bernoulliMeasure (a * p.1 + b * q.1) hpq1 =
      a' • bernoulliMeasure p.1 hp.1 + b' • bernoulliMeasure q.1 hq.1 :=
    (bernoulliMeasure_congr (by rw [ha', hb']) _ hpq1).symm.trans <|
      (congrArg PMF.toMeasure (bernoulliPMF_mix hab' hp.1 hq.1)).symm.trans
        (PMF.toMeasure_mix hab' (bernoulliPMF p.1 hp.1) (bernoulliPMF q.1 hq.1))
  have hm2 : bernoulliMeasure (a * p.2 + b * q.2) hpq2 =
      a' • bernoulliMeasure p.2 hp.2 + b' • bernoulliMeasure q.2 hq.2 :=
    (bernoulliMeasure_congr (by rw [ha', hb']) _ hpq2).symm.trans <|
      (congrArg PMF.toMeasure (bernoulliPMF_mix hab' hp.2 hq.2)).symm.trans
        (PMF.toMeasure_mix hab' (bernoulliPMF p.2 hp.2) (bernoulliPMF q.2 hq.2))
  simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
  rw [hD_eq_two_div_log_two_mul_jensenShannonDiv hpq1 hpq2,
    hD_eq_two_div_log_two_mul_jensenShannonDiv hp.1 hp.2,
    hD_eq_two_div_log_two_mul_jensenShannonDiv hq.1 hq.2, hm1, hm2]
  have hjs := jensenShannonDiv_smul_add_smul_le_add (μ₁ := bernoulliMeasure p.1 hp.1)
    (μ₂ := bernoulliMeasure q.1 hq.1) (ν₁ := bernoulliMeasure p.2 hp.2)
    (ν₂ := bernoulliMeasure q.2 hq.2) hab'
  have h1 : (a' : ℝ≥0∞) *
      jensenShannonDiv (bernoulliMeasure p.1 hp.1) (bernoulliMeasure p.2 hp.2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top jensenShannonDiv_ne_top
  have h2 : (b' : ℝ≥0∞) *
      jensenShannonDiv (bernoulliMeasure q.1 hq.1) (bernoulliMeasure q.2 hq.2) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top jensenShannonDiv_ne_top
  have htr := (ENNReal.toReal_le_toReal jensenShannonDiv_ne_top
    (ENNReal.add_ne_top.mpr ⟨h1, h2⟩)).mpr hjs
  rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.coe_toReal, ha', hb'] at htr
  exact (mul_le_mul_of_nonneg_left htr (div_nonneg zero_le_two log_two_pos.le)).trans_eq (by ring)

theorem monotoneOn_hD_right {x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun x ↦ hD x x₂) (Set.Icc x₂ 1) := by
  intro u hu v hv huv
  rcases eq_or_lt_of_le (hu.1.trans huv) with hvx | hvx
  · have hu_eq : u = x₂ := le_antisymm (huv.trans hvx.symm.le) hu.1
    rw [hu_eq, ← hvx]
  · set b := (u - x₂) / (v - x₂); set a := (v - u) / (v - x₂)
    have hpos : 0 < v - x₂ := sub_pos.mpr hvx
    have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr huv) hpos.le
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hu.1) hpos.le
    have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, sub_add_sub_cancel, div_self hpos.ne']
    have hcvx := convexOn_hD.2 (x := (x₂, x₂)) ⟨hx₂, hx₂⟩ (y := (v, x₂))
      ⟨⟨hx₂.1.trans hvx.le, hv.2⟩, hx₂⟩ ha hb hab
    simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, hD_self,
      mul_zero, zero_add] at hcvx
    have hu_eq : a * x₂ + b * v = u := by dsimp [a, b]; have := hpos.ne'; field_simp; ring
    have hx₂_eq : a * x₂ + b * x₂ = x₂ := by linear_combination x₂ * hab
    rw [hu_eq, hx₂_eq] at hcvx
    exact hcvx.trans
      (mul_le_of_le_one_left (hD_nonneg ⟨hx₂.1.trans hvx.le, hv.2⟩ hx₂) (by linarith))

theorem antitoneOn_hD_left {x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    AntitoneOn (fun x ↦ hD x x₂) (Set.Icc 0 x₂) := by
  intro u hu v hv huv
  have hmono := monotoneOn_hD_right (x₂ := 1 - x₂) ⟨sub_nonneg.mpr hx₂.2, sub_le_self _ hx₂.1⟩
    (a := 1 - v) ⟨sub_le_sub_left hv.2 1, sub_le_self _ hv.1⟩
    (b := 1 - u) ⟨sub_le_sub_left hu.2 1, sub_le_self _ hu.1⟩ (sub_le_sub_left huv 1)
  simpa [hD_one_sub] using hmono

theorem antitoneOn_hD_snd_left {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) :
    AntitoneOn (fun x ↦ hD x₁ x) (Set.Icc 0 x₁) :=
  fun _ hu _ hv huv ↦ by simpa [hD_comm] using antitoneOn_hD_left hx₁ hu hv huv

theorem monotoneOn_hD_snd_right {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (fun x ↦ hD x₁ x) (Set.Icc x₁ 1) :=
  fun _ hu _ hv huv ↦ by simpa [hD_comm] using monotoneOn_hD_right hx₁ hu hv huv

theorem le_hD_zero {x₁ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) : x₁ ≤ hD x₁ 0 := by
  rw [hD_def, add_zero, binEntropy2_zero, sub_zero, binEntropy2_def, binEntropy2_def,
    show 2 * (Real.binEntropy (x₁ / 2) / Real.log 2) - Real.binEntropy x₁ / Real.log 2 =
      (2 * Real.binEntropy (x₁ / 2) - Real.binEntropy x₁) / Real.log 2 by ring,
    le_div_iff₀ log_two_pos, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1 : 2 * Real.negMulLog (x₁ / 2) - Real.negMulLog x₁ = x₁ * Real.log 2 := by
    rw [show x₁ / 2 = 2⁻¹ * x₁ by ring, Real.negMulLog_mul, Real.negMulLog, Real.log_inv]; ring
  have h2 : Real.negMulLog (1 - x₁) ≤ 2 * Real.negMulLog (1 - x₁ / 2) := by
    have hcc := Real.concaveOn_negMulLog.right
      (Set.mem_Ici.mpr (sub_nonneg.mpr hx₁.2)) (Set.mem_Ici.mpr zero_le_one)
      (inv_nonneg.mpr zero_le_two) (inv_nonneg.mpr zero_le_two) (by norm_num)
    simp only [smul_eq_mul, Real.negMulLog_one, mul_zero, add_zero] at hcc
    rw [show (2⁻¹ : ℝ) * (1 - x₁) + 2⁻¹ * 1 = 1 - x₁ / 2 by ring] at hcc; linarith
  linarith

theorem sub_sq_le_hD {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    (x₁ - x₂) ^ 2 ≤ hD x₁ x₂ := by
  wlog hle : x₂ ≤ x₁ generalizing x₁ x₂
  · rw [show (x₁ - x₂) ^ 2 = (x₂ - x₁) ^ 2 by ring, hD_comm]; exact this hx₂ hx₁ (le_of_not_ge hle)
  have htv : ENNReal.ofReal (2 * (x₁ - x₂)) ≤
      etvDist (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂) := by
    rw [MeasureTheory.etvDist_eq_iSup_sub_add_iSup_sub,
      show ENNReal.ofReal (2 * (x₁ - x₂)) =
        ENNReal.ofReal (x₁ - x₂) + ENNReal.ofReal (x₁ - x₂) by
        rw [← ENNReal.ofReal_add (sub_nonneg.mpr hle) (sub_nonneg.mpr hle), two_mul]]
    refine add_le_add ?_ ?_
    · refine (?_ : _ ≤ bernoulliMeasure x₁ hx₁ {true} - bernoulliMeasure x₂ hx₂ {true}).trans
        (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦
          bernoulliMeasure x₁ hx₁ A - bernoulliMeasure x₂ hx₂ A) {true} trivial)
      rw [bernoulliMeasure_singleton_true, bernoulliMeasure_singleton_true,
        ENNReal.ofReal_sub _ hx₂.1]
    · refine (?_ : _ ≤ bernoulliMeasure x₂ hx₂ {false} - bernoulliMeasure x₁ hx₁ {false}).trans
        (le_iSup₂ (f := fun A (_ : MeasurableSet A) ↦
          bernoulliMeasure x₂ hx₂ A - bernoulliMeasure x₁ hx₁ A) {false} trivial)
      rw [bernoulliMeasure_singleton_false, bernoulliMeasure_singleton_false,
        ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hx₁.2)]
      exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have hsq : ENNReal.ofReal (4 * (x₁ - x₂) ^ 2) ≤
      8 * jensenShannonDiv (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂) := by
    calc ENNReal.ofReal (4 * (x₁ - x₂) ^ 2)
        = ENNReal.ofReal (2 * (x₁ - x₂)) ^ 2 := by
            rw [sq (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by linarith)]; congr 1; ring
      _ ≤ etvDist (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂) ^ 2 := pow_le_pow_left' htv 2
      _ ≤ 8 * jensenShannonDiv (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂) :=
            etvDist_sq_le_eight_mul_jensenShannonDiv
  have hfin : 8 * jensenShannonDiv (bernoulliMeasure x₁ hx₁) (bernoulliMeasure x₂ hx₂) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofNat_ne_top jensenShannonDiv_ne_top
  have htr := (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hfin).mpr hsq
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul, ENNReal.toReal_ofNat] at htr
  rw [hD_eq_two_div_log_two_mul_jensenShannonDiv hx₁ hx₂]
  have hjs_nn : 0 ≤ (jensenShannonDiv (bernoulliMeasure x₁ hx₁)
      (bernoulliMeasure x₂ hx₂)).toReal := ENNReal.toReal_nonneg
  have h2le : 2 ≤ 2 / Real.log 2 := by rw [le_div_iff₀ log_two_pos]; linarith [log_two_lt_one]
  nlinarith

private noncomputable def hCFun (x₁ x₂ ε' : ℝ) : ℝ :=
  binEntropy2 (min x₁ x₂ + ε') - binEntropy2 (min x₁ x₂) +
    binEntropy2 (max x₁ x₂ - ε') - binEntropy2 (max x₁ x₂)

private theorem continuous_hCFun (x₁ x₂ : ℝ) : Continuous (hCFun x₁ x₂) := by
  unfold hCFun; fun_prop

theorem hC_nonneg (x₁ x₂ : ℝ) {ε : ℝ} (hε : 0 ≤ ε) : 0 ≤ hC x₁ x₂ ε := by
  rw [hC_def]
  set B := min ε ((max x₁ x₂ - min x₁ x₂) / 2)
  have hB : 0 ≤ B := le_min hε (div_nonneg (sub_nonneg.mpr min_le_max) zero_le_two)
  exact le_csSup (isCompact_Icc.image (continuous_hCFun x₁ x₂)).bddAbove
    ⟨0, ⟨le_rfl, hB⟩, by simp⟩

@[simp, grind =]
theorem hC_zero (x₁ x₂ : ℝ) : hC x₁ x₂ 0 = 0 := by
  have hle : min (0 : ℝ) ((max x₁ x₂ - min x₁ x₂) / 2) = 0 :=
    min_eq_left (div_nonneg (sub_nonneg.mpr min_le_max) zero_le_two)
  rw [hC_def, hle, Set.Icc_self, Set.image_singleton]; simp

theorem hC_comm (x₁ x₂ ε : ℝ) : hC x₁ x₂ ε = hC x₂ x₁ ε := by
  simp only [hC_def, min_comm x₁ x₂, max_comm x₁ x₂]

private theorem monotoneOn_hCFun {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) :
    MonotoneOn (hCFun x₁ x₂) (Set.Icc 0 ((max x₁ x₂ - min x₁ x₂) / 2)) := by
  intro u hu v hv huv
  set a := min x₁ x₂; set b := max x₁ x₂
  have ha0 : 0 ≤ a := le_min hx₁.1 hx₂.1
  have hb1 : b ≤ 1 := max_le hx₁.2 hx₂.2
  have hu0 : 0 ≤ u := hu.1; have hu2 : u ≤ (b - a) / 2 := hu.2
  have hv0 : 0 ≤ v := hv.1; have hv2 : v ≤ (b - a) / 2 := hv.2
  rcases eq_or_lt_of_le (show a + u ≤ b - u by linarith) with heq | hlt
  · rw [show v = u by linarith]
  · have hqp : 0 < (b - u) - (a + u) := sub_pos.mpr hlt
    have hne : (b - u) - (a + u) ≠ 0 := hqp.ne'
    set t := (v - u) / ((b - u) - (a + u))
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr huv) hqp.le
    have ht1 : 0 ≤ 1 - t := by rw [sub_nonneg, div_le_one hqp]; linarith
    have hp_mem : a + u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hq_mem : b - u ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hc1 := concaveOn_binEntropy2.2 hp_mem hq_mem ht1 ht0 (by ring)
    have hc2 := concaveOn_binEntropy2.2 hp_mem hq_mem ht0 ht1 (by ring)
    simp only [smul_eq_mul] at hc1 hc2
    have hp'_eq : (1 - t) * (a + u) + t * (b - u) = a + v := by dsimp [t]; field_simp [hne]; ring
    have hq'_eq : t * (a + u) + (1 - t) * (b - u) = b - v := by dsimp [t]; field_simp [hne]; ring
    rw [hp'_eq] at hc1; rw [hq'_eq] at hc2
    dsimp [hCFun, a, b] at hc1 hc2 ⊢; linarith

theorem hC_eq_at_right_endpoint {x₁ x₂ ε : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) :
    hC x₁ x₂ ε =
      binEntropy2 (min x₁ x₂ + min ε ((max x₁ x₂ - min x₁ x₂) / 2)) - binEntropy2 (min x₁ x₂) +
      binEntropy2 (max x₁ x₂ - min ε ((max x₁ x₂ - min x₁ x₂) / 2)) -
      binEntropy2 (max x₁ x₂) := by
  set B := min ε ((max x₁ x₂ - min x₁ x₂) / 2)
  have hB0 : 0 ≤ B := le_min hε (div_nonneg (sub_nonneg.mpr min_le_max) zero_le_two)
  have hB_mem : B ∈ Set.Icc 0 ((max x₁ x₂ - min x₁ x₂) / 2) := ⟨hB0, min_le_right _ _⟩
  rw [hC_def]; change sSup (hCFun x₁ x₂ '' Set.Icc 0 B) = hCFun x₁ x₂ B
  refine le_antisymm (csSup_le ⟨hCFun x₁ x₂ B, B, ⟨hB0, le_rfl⟩, rfl⟩ ?_)
    (le_csSup (isCompact_Icc.image (continuous_hCFun x₁ x₂)).bddAbove ⟨B, ⟨hB0, le_rfl⟩, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩
  exact monotoneOn_hCFun hx₁ hx₂ ⟨hu.1, hu.2.trans hB_mem.2⟩ hB_mem hu.2

theorem hC_le_two {x₁ x₂ ε : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hε : 0 ≤ ε) : hC x₁ x₂ ε ≤ 2 := by
  rw [hC_eq_at_right_endpoint hx₁ hx₂ hε]
  have h1 := binEntropy2_le_one (min x₁ x₂ + min ε ((max x₁ x₂ - min x₁ x₂) / 2))
  have h2 := binEntropy2_le_one (max x₁ x₂ - min ε ((max x₁ x₂ - min x₁ x₂) / 2))
  have h3 := binEntropy2_nonneg (x := min x₁ x₂) ⟨le_min hx₁.1 hx₂.1, (min_le_left _ _).trans hx₁.2⟩
  have h4 := binEntropy2_nonneg (x := max x₁ x₂) ⟨hx₁.1.trans (le_max_left _ _), max_le hx₁.2 hx₂.2⟩
  linarith

theorem continuousOn_hC :
    ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ hC p.1 p.2.1 p.2.2)
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) := by
  have hcont : Continuous (fun p : ℝ × ℝ × ℝ ↦
      binEntropy2 (min p.1 p.2.1 + min p.2.2 ((max p.1 p.2.1 - min p.1 p.2.1) / 2)) -
      binEntropy2 (min p.1 p.2.1) +
      binEntropy2 (max p.1 p.2.1 - min p.2.2 ((max p.1 p.2.1 - min p.1 p.2.1) / 2)) -
      binEntropy2 (max p.1 p.2.1)) := by fun_prop
  exact hcont.continuousOn.congr fun p hp ↦ hC_eq_at_right_endpoint hp.1 hp.2.1 hp.2.2

@[fun_prop]
theorem measurable_hLabelShift {n C : ℕ} (ε : ℝ) :
    Measurable (fun q : (Fin n → Fin C) × (Fin n → Fin C) × (Fin n → Fin C) × (Fin n → Fin C) ↦
      hLabelShift q.1 q.2.1 q.2.2.1 q.2.2.2 ε) := Measurable.of_discrete

theorem hDInv_le_one (y x₂ : ℝ) : hDInv y x₂ ≤ 1 := by
  rw [hDInv_def]
  rcases Set.eq_empty_or_nonempty {x₁ ∈ Set.Icc (0 : ℝ) 1 | hD x₁ x₂ ≤ y} with he | hne
  · rw [he]; simp
  · exact csSup_le hne fun _ hx ↦ hx.1.2

theorem le_hDInv_of_hD_le {x₁ y x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (h : hD x₁ x₂ ≤ y) :
    x₁ ≤ hDInv y x₂ := by
  rw [hDInv_def]; exact le_csSup (bddAbove_Icc.mono fun _ hz ↦ hz.1) ⟨hx₁, h⟩

theorem le_hDInv {y x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy : 0 ≤ y) :
    x₂ ≤ hDInv y x₂ := le_hDInv_of_hD_le hx₂ (by simpa using hy)

theorem hDInv_nonneg {y x₂ : ℝ} (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hy : 0 ≤ y) :
    0 ≤ hDInv y x₂ := hx₂.1.trans (le_hDInv hx₂ hy)

theorem le_hDInv_min_two {x₁ x₂ Δ : ℝ} (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hΔ : hD x₁ x₂ ≤ Δ) :
    x₁ ≤ hDInv (min 2 Δ) x₂ := le_hDInv_of_hD_le hx₁ (le_min (hD_le_two hx₁ hx₂) hΔ)

end EntropyProperties

/-! ### 2. Scalar Shift Bound, Label-Matching Permutations, and Lemma 1 -/

section LabelMatchingAndClaim

theorem hD_sub_hC_le_hD_add_sub {x₁ x₂ εTilde ε : ℝ}
    (hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1) (hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1) (hεTilde : 0 ≤ εTilde)
    (hx₁ε : x₁ + ε ∈ Set.Icc (0 : ℝ) 1) (hx₂ε : x₂ - ε ∈ Set.Icc (0 : ℝ) 1)
    (hε : |ε| ≤ εTilde) :
    hD x₁ x₂ - hC x₁ x₂ εTilde ≤ hD (x₁ + ε) (x₂ - ε) := by
  wlog hle : x₁ ≤ x₂ generalizing x₁ x₂ ε
  · have h := this (x₁ := x₂) (x₂ := x₁) (ε := -ε) hx₂ hx₁
      (by rwa [← sub_eq_add_neg]) (by rwa [sub_neg_eq_add]) (by simpa using hε) (le_of_not_ge hle)
    rwa [hD_comm x₂ x₁, hC_comm x₂ x₁, ← sub_eq_add_neg, sub_neg_eq_add, hD_comm (x₂ - ε)] at h
  have hnonneg : 0 ≤ hC x₁ x₂ εTilde := hC_nonneg x₁ x₂ hεTilde
  have h_neg : ∀ δ : ℝ, δ ≤ 0 → x₁ + δ ∈ Set.Icc (0 : ℝ) 1 → x₂ - δ ∈ Set.Icc (0 : ℝ) 1 →
      hD x₁ x₂ - hC x₁ x₂ εTilde ≤ hD (x₁ + δ) (x₂ - δ) := fun δ hδ hx₁δ hx₂δ ↦ by
    have h1 := antitoneOn_hD_left hx₂ ⟨hx₁δ.1, by linarith⟩ ⟨hx₁.1, hle⟩ (by linarith : x₁ + δ ≤ x₁)
    have h2 := monotoneOn_hD_snd_right hx₁δ ⟨by linarith, hx₂.2⟩ ⟨by linarith, hx₂δ.2⟩
      (by linarith : x₂ ≤ x₂ - δ)
    linarith
  have h_mid : ∀ δ : ℝ, 0 ≤ δ → δ ≤ (x₂ - x₁) / 2 → δ ≤ εTilde →
      hD x₁ x₂ - hD (x₁ + δ) (x₂ - δ) ≤ hC x₁ x₂ εTilde := fun δ hδ0 hδmid hδT ↦ by
    have hdiff : hD x₁ x₂ - hD (x₁ + δ) (x₂ - δ) = hCFun x₁ x₂ δ := by
      simp only [hD_def, hCFun, min_eq_left hle, max_eq_right hle,
        show (x₁ + δ + (x₂ - δ)) / 2 = (x₁ + x₂) / 2 by ring]; ring
    rw [hdiff, hC_def]
    exact le_csSup (isCompact_Icc.image (continuous_hCFun x₁ x₂)).bddAbove
      ⟨δ, ⟨hδ0, le_min hδT (by simpa [min_eq_left hle, max_eq_right hle] using hδmid)⟩, rfl⟩
  rcases le_or_gt ε 0 with hε0 | hε0
  · exact h_neg ε hε0 hx₁ε hx₂ε
  rcases le_or_gt ε ((x₂ - x₁) / 2) with hεmid | hεmid
  · linarith [h_mid ε hε0.le hεmid ((le_abs_self ε).trans hε)]
  set δ := (x₂ - x₁) - ε
  have hsym : hD (x₁ + ε) (x₂ - ε) = hD (x₁ + δ) (x₂ - δ) := by
    rw [hD_comm (x₁ + ε) (x₂ - ε)]; congr 1 <;> (dsimp [δ]; ring)
  rw [hsym]
  rcases le_or_gt ε (x₂ - x₁) with hεtop | hεtop
  · linarith [h_mid δ (by dsimp [δ]; linarith) (by dsimp [δ]; linarith)
      (by dsimp [δ]; linarith [(le_abs_self ε).trans hε])]
  · exact h_neg δ (by dsimp [δ]; linarith)
      ⟨by dsimp [δ]; linarith [hx₂ε.1], by dsimp [δ]; linarith [hx₂ε.2]⟩
      ⟨by dsimp [δ]; linarith [hx₁ε.1], by dsimp [δ]; linarith [hx₁ε.2]⟩

/-- Number of matched label pairs $R = \sum_{c} \min(|y^{-1}(c)|, |y'^{-1}(c)|)$. -/
def matchedLabelCount {n C : ℕ} (y y' : Fin n → Fin C) : ℕ :=
  ∑ c : Fin C, min ((Finset.univ.filter fun i : Fin n ↦ y i = c).card)
    ((Finset.univ.filter fun i : Fin n ↦ y' i = c).card)

theorem matchedLabelCount_def {n C : ℕ} (y y' : Fin n → Fin C) :
    matchedLabelCount y y' =
      ∑ c : Fin C, min ((Finset.univ.filter fun i : Fin n ↦ y i = c).card)
        ((Finset.univ.filter fun i : Fin n ↦ y' i = c).card) := by rfl

theorem matchedLabelCount_le {n C : ℕ} (y y' : Fin n → Fin C) :
    matchedLabelCount y y' ≤ n := by
  refine (Finset.sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq ?_
  simpa using (Finset.card_eq_sum_card_fiberwise (f := y) (s := Finset.univ) (t := Finset.univ)
    (fun i _ ↦ Finset.mem_univ (y i))).symm

theorem cast_matchedLabelCount {n C : ℕ} (y y' : Fin n → Fin C) :
    (matchedLabelCount y y' : ℝ) = n - (n : ℝ) / 2 * empLabelL1Dist y y' := by
  rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
  · simp [matchedLabelCount_def]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hfib : ∀ z : Fin n → Fin C,
        (∑ c : Fin C, ((Finset.univ.filter fun i : Fin n ↦ z i = c).card : ℝ)) = n := fun z ↦ by
      norm_cast; simpa using (Finset.card_eq_sum_card_fiberwise (f := z) (s := Finset.univ)
        (t := Finset.univ) (fun i _ ↦ Finset.mem_univ (z i))).symm
    have hl1 : (n : ℝ) * empLabelL1Dist y y' =
        ∑ c : Fin C, |((Finset.univ.filter fun i : Fin n ↦ y i = c).card : ℝ) -
          ((Finset.univ.filter fun i : Fin n ↦ y' i = c).card : ℝ)| := by
      rw [empLabelL1Dist_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [empLabelDist_def, empLabelDist_def, ← sub_div, abs_div, Nat.abs_cast,
        mul_div_cancel₀ _ hn0]
    have h2min : ∀ a b : ℝ, 2 * min a b = a + b - |a - b| := fun a b ↦ by
      rcases le_or_gt a b with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h.le, abs_of_pos (by linarith)]; ring
    have hcast : 2 * (matchedLabelCount y y' : ℝ) =
        2 * (n : ℝ) - (n : ℝ) * empLabelL1Dist y y' := by
      rw [matchedLabelCount_def, Nat.cast_sum, Finset.mul_sum]; simp_rw [Nat.cast_min, h2min]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hfib y, hfib y', hl1]; ring
    linarith

private theorem card_filter_lt_eq {n R : ℕ} (hR : R ≤ n) :
    (Finset.univ.filter fun r : Fin n ↦ r.1 < R).card = R := by
  have heq : (Finset.univ.filter fun r : Fin n ↦ r.1 < R) =
      Finset.map ⟨fun r : Fin R ↦ ⟨r.1, r.2.trans_le hR⟩,
        fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩ Finset.univ := by
    ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [heq, Finset.card_map, Finset.card_fin]

private def glueFinsetPerm {n : ℕ} (S T : Finset (Fin n)) (α₁ : S ≃ T)
    (α₂ : (Sᶜ : Finset (Fin n)) ≃ (Tᶜ : Finset (Fin n))) : Equiv.Perm (Fin n) where
  toFun r := if hr : r ∈ S then (α₁ ⟨r, hr⟩).1 else (α₂ ⟨r, Finset.mem_compl.mpr hr⟩).1
  invFun i := if hi : i ∈ T then (α₁.symm ⟨i, hi⟩).1 else (α₂.symm ⟨i, Finset.mem_compl.mpr hi⟩).1
  left_inv r := by
    by_cases hr : r ∈ S
    · simp [hr, (α₁ ⟨r, hr⟩).2]
    · simp [hr, Finset.mem_compl.mp (α₂ ⟨r, Finset.mem_compl.mpr hr⟩).2]
  right_inv i := by
    by_cases hi : i ∈ T
    · simp [hi, (α₁.symm ⟨i, hi⟩).2]
    · simp [hi, Finset.mem_compl.mp (α₂.symm ⟨i, Finset.mem_compl.mpr hi⟩).2]

private theorem exists_label_match_perms {n C : ℕ} (y y' : Fin n → Fin C) :
    ∃ σ σ' : Equiv.Perm (Fin n),
      ∀ r : Fin n, r.1 < matchedLabelCount y y' → y (σ r) = y' (σ' r) := by
  classical
  let A : Fin C → Finset (Fin n) := fun c ↦ Finset.univ.filter fun i ↦ y i = c
  let B : Fin C → Finset (Fin n) := fun c ↦ Finset.univ.filter fun i ↦ y' i = c
  choose A' hA'_sub hA'_card using fun c ↦
    Finset.exists_subset_card_eq (min_le_left (A c).card (B c).card)
  choose B' hB'_sub hB'_card using fun c ↦
    Finset.exists_subset_card_eq (min_le_right (A c).card (B c).card)
  let ec : ∀ c, A' c ≃ B' c := fun c ↦ Finset.equivOfCardEq ((hA'_card c).trans (hB'_card c).symm)
  let UA : Finset (Fin n) := Finset.univ.biUnion A'
  let UB : Finset (Fin n) := Finset.univ.biUnion B'
  have hdisjA : (Set.univ : Set (Fin C)).PairwiseDisjoint A' := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp (hA'_sub c₁ hi₁)).2.symm.trans
        (Finset.mem_filter.mp (hA'_sub c₂ hi₂)).2)
  have hdisjB : (Set.univ : Set (Fin C)).PairwiseDisjoint B' := fun c₁ _ c₂ _ hne ↦
    Finset.disjoint_left.mpr fun i hi₁ hi₂ ↦
      hne ((Finset.mem_filter.mp (hB'_sub c₁ hi₁)).2.symm.trans
        (Finset.mem_filter.mp (hB'_sub c₂ hi₂)).2)
  have hcardUA : UA.card = matchedLabelCount y y' := by
    rw [Finset.card_biUnion (by simpa using hdisjA), matchedLabelCount_def]
    exact Finset.sum_congr rfl fun c _ ↦ hA'_card c
  have hcardUB : UB.card = matchedLabelCount y y' := by
    rw [Finset.card_biUnion (by simpa using hdisjB), matchedLabelCount_def]
    exact Finset.sum_congr rfl fun c _ ↦ hB'_card c
  have hmemA : ∀ {i : Fin n}, i ∈ UA → i ∈ A' (y i) := fun hi ↦ by
    obtain ⟨c, _, hic⟩ := Finset.mem_biUnion.mp hi; rwa [(Finset.mem_filter.mp (hA'_sub c hic)).2]
  have hmemB : ∀ {j : Fin n}, j ∈ UB → j ∈ B' (y' j) := fun hj ↦ by
    obtain ⟨c, _, hjc⟩ := Finset.mem_biUnion.mp hj; rwa [(Finset.mem_filter.mp (hB'_sub c hjc)).2]
  have hsymmB : ∀ (c d : Fin C), c = d → ∀ (z : Fin n) (hz1 : z ∈ B' c) (hz2 : z ∈ B' d),
      ((ec d).symm ⟨z, hz2⟩).1 = ((ec c).symm ⟨z, hz1⟩).1 := by
    rintro c _ rfl z hz1 hz2; rfl
  have happA : ∀ (c d : Fin C), c = d → ∀ (x : Fin n) (hx1 : x ∈ A' c) (hx2 : x ∈ A' d),
      (ec d ⟨x, hx2⟩).1 = (ec c ⟨x, hx1⟩).1 := by
    rintro c _ rfl x hx1 hx2; rfl
  let φ : UA ≃ UB :=
    { toFun := fun x ↦ ⟨(ec (y x.1) ⟨x.1, hmemA x.2⟩).1,
        Finset.mem_biUnion.mpr ⟨y x.1, Finset.mem_univ _, (ec (y x.1) ⟨x.1, hmemA x.2⟩).2⟩⟩
      invFun := fun z ↦ ⟨((ec (y' z.1)).symm ⟨z.1, hmemB z.2⟩).1,
        Finset.mem_biUnion.mpr ⟨y' z.1, Finset.mem_univ _, ((ec (y' z.1)).symm ⟨z.1, hmemB z.2⟩).2⟩⟩
      left_inv := fun x ↦ by
        apply Subtype.ext; dsimp only
        have hy' := (Finset.mem_filter.mp (hB'_sub (y x.1) (ec (y x.1) ⟨x.1, hmemA x.2⟩).2)).2
        rw [hsymmB (y x.1) _ hy'.symm _ (ec (y x.1) ⟨x.1, hmemA x.2⟩).2]
        exact congrArg Subtype.val ((ec (y x.1)).symm_apply_apply _)
      right_inv := fun z ↦ by
        apply Subtype.ext; dsimp only
        have hy :=
          (Finset.mem_filter.mp (hA'_sub (y' z.1) ((ec (y' z.1)).symm ⟨z.1, hmemB z.2⟩).2)).2
        rw [happA (y' z.1) _ hy.symm _ ((ec (y' z.1)).symm ⟨z.1, hmemB z.2⟩).2]
        exact congrArg Subtype.val ((ec (y' z.1)).apply_symm_apply _) }
  let τ := glueFinsetPerm UA UB φ
    (Finset.equivOfCardEq (by rw [Finset.card_compl, Finset.card_compl, hcardUA, hcardUB]))
  let L : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ r.1 < matchedLabelCount y y'
  have hcardL : L.card = UA.card :=
    (card_filter_lt_eq (matchedLabelCount_le y y')).trans hcardUA.symm
  let α₁ : L ≃ UA := Finset.equivOfCardEq hcardL
  let σ := glueFinsetPerm L UA α₁
    (Finset.equivOfCardEq (by rw [Finset.card_compl, Finset.card_compl, hcardL]))
  refine ⟨σ, σ.trans τ, fun r hr ↦ ?_⟩
  have hrL : r ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
  have hσr : σ r ∈ UA := by simp [σ, glueFinsetPerm, hrL, (α₁ ⟨r, hrL⟩).2]
  have hτ : τ (σ r) = (ec (y (σ r)) ⟨σ r, hmemA hσr⟩).1 := by simp [τ, glueFinsetPerm, hσr, φ]
  simp only [Equiv.trans_apply, hτ]
  exact ((Finset.mem_filter.mp (hB'_sub (y (σ r)) (ec (y (σ r)) ⟨σ r, hmemA hσr⟩).2)).2).symm

/-- Reordering permutation $\sigma$ of $S$ aligning the first `matchedLabelCount y y'` labels. -/
noncomputable def labelMatchPermLeft {n C : ℕ} (y y' : Fin n → Fin C) : Equiv.Perm (Fin n) :=
  (exists_label_match_perms y y').choose

/-- Reordering permutation $\sigma'$ of $S'$ aligning the first `matchedLabelCount y y'` labels. -/
noncomputable def labelMatchPermRight {n C : ℕ} (y y' : Fin n → Fin C) : Equiv.Perm (Fin n) :=
  (exists_label_match_perms y y').choose_spec.choose

theorem labelMatchPerm_eq_of_lt {n C : ℕ} (y y' : Fin n → Fin C) {r : Fin n}
    (hr : r.1 < matchedLabelCount y y') :
    y (labelMatchPermLeft y y' r) = y' (labelMatchPermRight y y' r) :=
  (exists_label_match_perms y y').choose_spec.choose_spec r hr

private def pairedSwapFun {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool)
    (j : Fin (2 * n)) : Fin (2 * n) :=
  if hj : j.1 < n then
    if p (σ.symm ⟨j.1, hj⟩) then ⟨n + (σ' (σ.symm ⟨j.1, hj⟩)).1, by omega⟩ else j
  else
    if p (σ'.symm ⟨j.1 - n, by omega⟩) then ⟨(σ (σ'.symm ⟨j.1 - n, by omega⟩)).1, by omega⟩ else j

private theorem pairedSwapFun_involutive {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool) :
    Function.Involutive (pairedSwapFun σ σ' p) := by
  intro j
  by_cases hj : j.1 < n
  · let r : Fin n := σ.symm ⟨j.1, hj⟩
    by_cases hp : p r = true
    · have h1 : pairedSwapFun σ σ' p j = ⟨n + (σ' r).1, by omega⟩ := by
        dsimp only [r] at hp ⊢; simp only [pairedSwapFun, hj, ↓reduceDIte, hp, ↓reduceIte]
      rw [h1]
      have hlt : ¬ n + (σ' r).1 < n := by omega
      have hsub : (⟨n + (σ' r).1 - n, by omega⟩ : Fin n) = σ' r := by ext; dsimp; omega
      simp only [pairedSwapFun, hlt, ↓reduceDIte, hsub, σ'.symm_apply_apply, hp, ↓reduceIte]
      ext; dsimp; exact congrArg Fin.val (σ.apply_symm_apply ⟨j.1, hj⟩)
    · have h1 : pairedSwapFun σ σ' p j = j := by
        dsimp only [r] at hp
        simp only [pairedSwapFun, hj, ↓reduceDIte, hp, Bool.false_eq_true, ↓reduceIte]
      rw [h1, h1]
  · let r : Fin n := σ'.symm ⟨j.1 - n, by omega⟩
    by_cases hp : p r = true
    · have h1 : pairedSwapFun σ σ' p j = ⟨(σ r).1, by omega⟩ := by
        dsimp only [r] at hp ⊢; simp only [pairedSwapFun, hj, ↓reduceDIte, hp, ↓reduceIte]
      rw [h1]
      simp only [pairedSwapFun, (σ r).2, ↓reduceDIte, Fin.eta, σ.symm_apply_apply, hp, ↓reduceIte]
      have hσ'r : (σ' r).1 = j.1 - n := congrArg Fin.val (σ'.apply_symm_apply ⟨j.1 - n, by omega⟩)
      ext; dsimp; omega
    · have h1 : pairedSwapFun σ σ' p j = j := by
        dsimp only [r] at hp
        simp only [pairedSwapFun, hj, ↓reduceDIte, hp, Bool.false_eq_true, ↓reduceIte]
      rw [h1, h1]

private def pairedSwapPerm {n : ℕ} (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool) :
    Equiv.Perm (Fin (2 * n)) := (pairedSwapFun_involutive σ σ' p).toPerm _

private theorem firstHalf2n_permVec_pairedSwapPerm {n : ℕ} {α : Type*}
    (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool) (u u' : Fin n → α) (r : Fin n) :
    firstHalf2n (permVec (pairedSwapPerm σ σ' p) (concat2n u u')) (σ r) =
      if p r then u' (σ' r) else u (σ r) := by
  simp only [firstHalf2n_apply, permVec_apply, pairedSwapPerm, Function.Involutive.coe_toPerm,
    pairedSwapFun, (σ r).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
  cases p r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [concat2n_apply_lt u u' (j := ⟨(σ r).1, by omega⟩) (σ r).2]
  · simp only [↓reduceIte]
    rw [concat2n_apply_ge u u' (j := ⟨n + (σ' r).1, by omega⟩) (Nat.le_add_right n (σ' r).1)]
    apply congrArg u'; ext; dsimp; omega

private theorem secondHalf2n_permVec_pairedSwapPerm {n : ℕ} {α : Type*}
    (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool) (u u' : Fin n → α) (r : Fin n) :
    secondHalf2n (permVec (pairedSwapPerm σ σ' p) (concat2n u u')) (σ' r) =
      if p r then u (σ r) else u' (σ' r) := by
  have hlt : ¬ n + (σ' r).1 < n := by omega
  have hr' : σ'.symm ⟨n + (σ' r).1 - n, by omega⟩ = r := by
    have heq : (⟨n + (σ' r).1 - n, by omega⟩ : Fin n) = σ' r := by ext; dsimp; omega
    rw [heq, σ'.symm_apply_apply]
  simp only [secondHalf2n_apply, permVec_apply, pairedSwapPerm, Function.Involutive.coe_toPerm,
    pairedSwapFun, hlt, ↓reduceDIte, hr']
  cases p r
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [concat2n_apply_ge u u' (j := ⟨n + (σ' r).1, by omega⟩) (Nat.le_add_right n (σ' r).1)]
    apply congrArg u'; ext; dsimp; omega
  · simp only [↓reduceIte]
    rw [concat2n_apply_lt u u' (j := ⟨(σ r).1, by omega⟩) (σ r).2]

private theorem empZeroOneLoss_firstHalf2n_pairedSwapPerm {n C : ℕ}
    (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool) (y y' yHat yHat' : Fin n → Fin C) :
    empZeroOneLoss (firstHalf2n (permVec (pairedSwapPerm σ σ' p) (concat2n y y')))
        (firstHalf2n (permVec (pairedSwapPerm σ σ' p) (concat2n yHat yHat'))) =
      (∑ r : Fin n, if (if p r then decide (yHat' (σ' r) ≠ y' (σ' r))
          else decide (yHat (σ r) ≠ y (σ r))) then (1 : ℝ) else 0) / n := by
  rw [← empZeroOneLoss_comp_perm _ _ σ, empZeroOneLoss_def]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_apply, firstHalf2n_permVec_pairedSwapPerm]; cases p r <;> simp

private theorem empZeroOneLoss_secondHalf2n_pairedSwapPerm {n C : ℕ}
    (σ σ' : Equiv.Perm (Fin n)) (p : Fin n → Bool) (y y' yHat yHat' : Fin n → Fin C) :
    empZeroOneLoss (secondHalf2n (permVec (pairedSwapPerm σ σ' p) (concat2n y y')))
        (secondHalf2n (permVec (pairedSwapPerm σ σ' p) (concat2n yHat yHat'))) =
      (∑ r : Fin n, if (if p r then decide (yHat (σ r) ≠ y (σ r))
          else decide (yHat' (σ' r) ≠ y' (σ' r))) then (1 : ℝ) else 0) / n := by
  rw [← empZeroOneLoss_comp_perm _ _ σ', empZeroOneLoss_def]; congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Function.comp_apply, secondHalf2n_permVec_pairedSwapPerm]; cases p r <;> simp

/-- Partial swap permutation $\pi_R(J) \in \mathrm{Perm}(\mathrm{Fin}(2n))$ swapping matched label
pairs $(\sigma(r), n + \sigma'(r))$ when $r < R$ and $J_r = \mathrm{true}$. -/
noncomputable def swapPermPartial {n C : ℕ} (y y' : Fin n → Fin C) (J : Fin n → Bool) :
    Equiv.Perm (Fin (2 * n)) :=
  pairedSwapPerm (labelMatchPermLeft y y') (labelMatchPermRight y y')
    (fun r ↦ decide (r.1 < matchedLabelCount y y') && J r)

/-- Full swap permutation $\pi(J) \in \mathrm{Perm}(\mathrm{Fin}(2n))$ swapping paired coordinates
$(\sigma(r), n + \sigma'(r))$ whenever $J_r = \mathrm{true}$ across all $r \in \mathrm{Fin}\,n$. -/
noncomputable def swapPermFull {n C : ℕ} (y y' : Fin n → Fin C) (J : Fin n → Bool) :
    Equiv.Perm (Fin (2 * n)) :=
  pairedSwapPerm (labelMatchPermLeft y y') (labelMatchPermRight y y') J

@[simp, grind =]
theorem firstHalf2n_permVec_swapPermPartial_labels {n C : ℕ} (y y' : Fin n → Fin C)
    (J : Fin n → Bool) :
    firstHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')) = y := by
  ext i; obtain ⟨r, rfl⟩ := (labelMatchPermLeft y y').surjective i
  rw [swapPermPartial, firstHalf2n_permVec_pairedSwapPerm]
  by_cases hr : r.1 < matchedLabelCount y y'
  · simp [hr, (labelMatchPerm_eq_of_lt y y' hr).symm]
  · simp [hr]

@[simp, grind =]
theorem secondHalf2n_permVec_swapPermPartial_labels {n C : ℕ} (y y' : Fin n → Fin C)
    (J : Fin n → Bool) :
    secondHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')) = y' := by
  ext i; obtain ⟨r, rfl⟩ := (labelMatchPermRight y y').surjective i
  rw [swapPermPartial, secondHalf2n_permVec_pairedSwapPerm]
  by_cases hr : r.1 < matchedLabelCount y y'
  · simp [hr, labelMatchPerm_eq_of_lt y y' hr]
  · simp [hr]

theorem preservesLabels_swapPermPartial {n C : ℕ} (y y' : Fin n → Fin C) (J : Fin n → Bool) :
    PreservesLabels y y' (swapPermPartial y y' J) :=
  (preservesLabels_iff_halves y y' _).mpr
    ⟨firstHalf2n_permVec_swapPermPartial_labels y y' J,
      secondHalf2n_permVec_swapPermPartial_labels y y' J⟩

/-- Label-shifted $h_D$ upper bound comparing a label-preserving partial swap permutation
$\pi_R(J)$ against the full paired swap permutation $\pi(J)$. -/
theorem lem_claim {n C : ℕ} (y y' yHat yHat' : Fin n → Fin C) (J : Fin n → Bool) :
    hD (empZeroOneLoss
          (secondHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')))
          (secondHalf2n (permVec (swapPermPartial y y' J) (concat2n yHat yHat'))))
        (empZeroOneLoss
          (firstHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')))
          (firstHalf2n (permVec (swapPermPartial y y' J) (concat2n yHat yHat')))) -
      hLabelShift
        (firstHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')))
        (secondHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')))
        (firstHalf2n (permVec (swapPermPartial y y' J) (concat2n yHat yHat')))
        (secondHalf2n (permVec (swapPermPartial y y' J) (concat2n yHat yHat')))
        ((1 / 2 : ℝ) * empLabelL1Dist y y') ≤
    hD (empZeroOneLoss
          (secondHalf2n (permVec (swapPermFull y y' J) (concat2n y y')))
          (secondHalf2n (permVec (swapPermFull y y' J) (concat2n yHat yHat'))))
        (empZeroOneLoss
          (firstHalf2n (permVec (swapPermFull y y' J) (concat2n y y')))
          (firstHalf2n (permVec (swapPermFull y y' J) (concat2n yHat yHat')))) := by
  let e : Fin n → Bool := fun r ↦
    decide (yHat (labelMatchPermLeft y y' r) ≠ y (labelMatchPermLeft y y' r))
  let e' : Fin n → Bool := fun r ↦
    decide (yHat' (labelMatchPermRight y y' r) ≠ y' (labelMatchPermRight y y' r))
  let pR : Fin n → Bool := fun r ↦ decide (r.1 < matchedLabelCount y y') && J r
  set x₁ := empZeroOneLoss
    (secondHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')))
    (secondHalf2n (permVec (swapPermPartial y y' J) (concat2n yHat yHat')))
  set x₂ := empZeroOneLoss
    (firstHalf2n (permVec (swapPermPartial y y' J) (concat2n y y')))
    (firstHalf2n (permVec (swapPermPartial y y' J) (concat2n yHat yHat')))
  set x₁F := empZeroOneLoss
    (secondHalf2n (permVec (swapPermFull y y' J) (concat2n y y')))
    (secondHalf2n (permVec (swapPermFull y y' J) (concat2n yHat yHat')))
  set x₂F := empZeroOneLoss
    (firstHalf2n (permVec (swapPermFull y y' J) (concat2n y y')))
    (firstHalf2n (permVec (swapPermFull y y' J) (concat2n yHat yHat')))
  set εTilde := (1 / 2 : ℝ) * empLabelL1Dist y y'
  set ε := x₁F - x₁
  have hx₁ : x₁ ∈ Set.Icc (0 : ℝ) 1 := empZeroOneLoss_mem_Icc _ _
  have hx₂ : x₂ ∈ Set.Icc (0 : ℝ) 1 := empZeroOneLoss_mem_Icc _ _
  have hx₁F : x₁F ∈ Set.Icc (0 : ℝ) 1 := empZeroOneLoss_mem_Icc _ _
  have hx₂F : x₂F ∈ Set.Icc (0 : ℝ) 1 := empZeroOneLoss_mem_Icc _ _
  have hx₁_eq : x₁ = (∑ r : Fin n, if (if pR r then e r else e' r) then (1 : ℝ) else 0) / n :=
    empZeroOneLoss_secondHalf2n_pairedSwapPerm _ _ pR y y' yHat yHat'
  have hx₂_eq : x₂ = (∑ r : Fin n, if (if pR r then e' r else e r) then (1 : ℝ) else 0) / n :=
    empZeroOneLoss_firstHalf2n_pairedSwapPerm _ _ pR y y' yHat yHat'
  have hx₁F_eq : x₁F = (∑ r : Fin n, if (if J r then e r else e' r) then (1 : ℝ) else 0) / n :=
    empZeroOneLoss_secondHalf2n_pairedSwapPerm _ _ J y y' yHat yHat'
  have hx₂F_eq : x₂F = (∑ r : Fin n, if (if J r then e' r else e r) then (1 : ℝ) else 0) / n :=
    empZeroOneLoss_firstHalf2n_pairedSwapPerm _ _ J y y' yHat yHat'
  have hsum : x₁ + x₂ = x₁F + x₂F := by
    rw [hx₁_eq, hx₂_eq, hx₁F_eq, hx₂F_eq, ← add_div, ← add_div, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    cases pR r <;> cases J r <;> cases e r <;> cases e' r <;> norm_num
  have hx₁ε : x₁ + ε = x₁F := by dsimp [ε]; ring
  have hx₂ε : x₂ - ε = x₂F := by dsimp [ε]; linarith
  have hε_le : |ε| ≤ εTilde := by
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
    · have : ε = 0 := by simp [ε, hx₁_eq, hx₁F_eq]
      rw [this, abs_zero]; exact mul_nonneg (by norm_num) (empLabelL1Dist_nonneg y y')
    · dsimp [ε]
      rw [hx₁F_eq, hx₁_eq, ← sub_div, abs_div, Nat.abs_cast, ← Finset.sum_sub_distrib]
      let U : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ ¬ r.1 < matchedLabelCount y y'
      let term : Fin n → ℝ := fun r ↦
        (if (if J r then e r else e' r) then (1 : ℝ) else 0) -
          (if (if pR r then e r else e' r) then (1 : ℝ) else 0)
      have hsub_sum : ∑ r : Fin n, term r = ∑ r ∈ U, term r := by
        symm; refine Finset.sum_subset (Finset.subset_univ U) fun r _ hrU ↦ ?_
        have hr : r.1 < matchedLabelCount y y' := by simpa [U] using hrU
        simp [term, pR, hr]
      have hcardU : U.card = n - matchedLabelCount y y' := by
        have hcomp : U = (Finset.univ.filter fun r : Fin n ↦ r.1 < matchedLabelCount y y')ᶜ := by
          ext r; simp [U]
        rw [hcomp, Finset.card_compl, Fintype.card_fin,
          card_filter_lt_eq (matchedLabelCount_le y y')]
      have habs_le : |∑ r ∈ U, term r| ≤ ((n - matchedLabelCount y y' : ℕ) : ℝ) := by
        rw [← hcardU]
        calc |∑ r ∈ U, term r|
            ≤ ∑ r ∈ U, |term r| := Finset.abs_sum_le_sum_abs term U
          _ ≤ ∑ _ ∈ U, (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ by dsimp [term]; split_ifs <;> norm_num
          _ = U.card := by simp
      refine (div_le_div_of_nonneg_right (hsub_sum ▸ habs_le) (Nat.cast_nonneg n)).trans_eq ?_
      rw [Nat.cast_sub (matchedLabelCount_le y y'), cast_matchedLabelCount y y']
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp [εTilde]; field_simp; ring
  have hshift := hD_sub_hC_le_hD_add_sub hx₁ hx₂
    (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg y y'))
    (hx₁ε.symm ▸ hx₁F) (hx₂ε.symm ▸ hx₂F) hε_le
  rw [hx₁ε, hx₂ε, hC_comm x₁ x₂] at hshift
  simpa only [hLabelShift_def] using hshift

end LabelMatchingAndClaim

/-! ### 3. Bernoulli MGF Bound and Symmetric-Prior Conditional MGF Bound -/

section MgfBounds

private theorem bool_subset_sum_card {n : ℕ} :
    ∀ (D : Finset (Fin n)) (g : ℕ → ℝ),
      (2 : ℝ)⁻¹ ^ n * ∑ B : Fin n → Bool, g ((D.filter fun i ↦ B i = true).card) =
        (2 : ℝ)⁻¹ ^ D.card *
          ∑ k ∈ Finset.range (D.card + 1), (D.card.choose k : ℝ) * g k := by
  classical
  intro D
  induction D using Finset.induction_on with
  | empty =>
      intro g
      simp only [Finset.filter_empty, Finset.card_empty, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, pow_zero, one_mul,
        zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self, Nat.cast_one,
        Nat.cast_pow, Nat.cast_ofNat]
      rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)), one_mul]
  | insert i₀ D hi₀ ih =>
      intro g
      let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
        { toFun := fun B ↦ Function.update B i₀ (!B i₀)
          invFun := fun B ↦ Function.update B i₀ (!B i₀)
          left_inv := fun B ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj]
          right_inv := fun B ↦ by ext j; by_cases hj : j = i₀ <;> simp [hj] }
      let c : (Fin n → Bool) → ℕ := fun B ↦ (D.filter fun i ↦ B i = true).card
      let c' : (Fin n → Bool) → ℕ := fun B ↦ ((insert i₀ D).filter fun i ↦ B i = true).card
      have hcard_upd : ∀ B : Fin n → Bool, c (flip B) = c B := fun B ↦ by
        apply congrArg Finset.card; ext i
        simp only [Finset.mem_filter]; refine and_congr_right fun hiD ↦ ?_
        simp [flip, Function.update_of_ne (fun h : i = i₀ ↦ hi₀ (h ▸ hiD))]
      have hpair : ∀ B : Fin n → Bool, g (c' B) + g (c' (flip B)) = g (c B) + g (c B + 1) := by
        intro B
        have hflip_i₀ : flip B i₀ = !B i₀ := by simp [flip]
        cases hB : B i₀
        · have h1 : c' B = c B := by simp [c', c, Finset.filter_insert, hB]
          have hni : i₀ ∉ D.filter fun i ↦ flip B i = true := fun h ↦ hi₀ (Finset.mem_filter.mp h).1
          have h2 : c' (flip B) = c B + 1 := by
            simp only [c', Finset.filter_insert, hflip_i₀, hB, Bool.not_false, ↓reduceIte,
              Finset.card_insert_of_notMem hni]; exact congrArg (· + 1) (hcard_upd B)
          rw [h1, h2]
        · have hni : i₀ ∉ D.filter fun i ↦ B i = true := fun h ↦ hi₀ (Finset.mem_filter.mp h).1
          have h1 : c' B = c B + 1 := by
            simp [c', c, Finset.filter_insert, hB, Finset.card_insert_of_notMem hni]
          have h2 : c' (flip B) = c B := by
            simp only [c', Finset.filter_insert, hflip_i₀, hB, Bool.not_true, Bool.false_eq_true,
              ↓reduceIte]; exact hcard_upd B
          rw [h1, h2, add_comm]
      have h2sum : ∑ B : Fin n → Bool, g (c' B) =
          ∑ B : Fin n → Bool, (2 : ℝ)⁻¹ * (g (c B) + g (c B + 1)) := by
        have hbij : ∑ B : Fin n → Bool, g (c' (flip B)) = ∑ B : Fin n → Bool, g (c' B) :=
          Equiv.sum_comp flip (fun B ↦ g (c' B))
        have hadd : (∑ B : Fin n → Bool, g (c' B)) + (∑ B : Fin n → Bool, g (c' (flip B))) =
            ∑ B : Fin n → Bool, (g (c B) + g (c B + 1)) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun B _ ↦ hpair B
        rw [← Finset.mul_sum]; linarith
      change (2 : ℝ)⁻¹ ^ n * ∑ B : Fin n → Bool, g (c' B) = _
      rw [h2sum, ih (fun k ↦ (2 : ℝ)⁻¹ * (g k + g (k + 1))), Finset.card_insert_of_notMem hi₀,
        pow_succ]
      set m := D.card
      have hsplit : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (g k + g (k + 1)) =
          ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * g k := by
        simp_rw [mul_add, Finset.sum_add_distrib]
        rw [Finset.sum_range_succ' (fun k ↦ (m.choose k : ℝ) * g k) m, Nat.choose_zero_right,
          Nat.cast_one, one_mul,
          Finset.sum_range_succ (fun k ↦ (m.choose k : ℝ) * g (k + 1)) m, Nat.choose_self,
          Nat.cast_one, one_mul]
        have hmid : (∑ k ∈ Finset.range m, (m.choose (k + 1) : ℝ) * g (k + 1)) +
            (∑ k ∈ Finset.range m, (m.choose k : ℝ) * g (k + 1)) =
            ∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℝ) * g (k + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← add_mul, ← Nat.cast_add, Nat.add_comm (m.choose (k + 1)), ← Nat.choose_succ_succ]
        have hrhs : ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * g k =
            g 0 + (∑ k ∈ Finset.range m, ((m + 1).choose (k + 1) : ℝ) * g (k + 1)) + g (m + 1) := by
          rw [Finset.sum_range_succ' _ (m + 1), Nat.choose_zero_right, Nat.cast_one, one_mul,
            Finset.sum_range_succ _ m, Nat.choose_self, Nat.cast_one, one_mul]; ring
        linarith
      calc (2 : ℝ)⁻¹ ^ m *
            ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * ((2 : ℝ)⁻¹ * (g k + g (k + 1)))
          = (2 : ℝ)⁻¹ ^ m * ((2 : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) * (g k + g (k + 1))) := by
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (2 : ℝ)⁻¹ ^ m * (2 : ℝ)⁻¹ *
              ∑ k ∈ Finset.range (m + 2), ((m + 1).choose k : ℝ) * g k := by
              rw [hsplit, mul_assoc]

private theorem exp_s_hD_self_one_sub {s k : ℕ} (hs : 0 < s) (hk : k ≤ s) :
    Real.exp (((s : ℝ) * Real.log 2 / 2) * hD ((k : ℝ) / s) (1 - (k : ℝ) / s)) =
      (2 : ℝ) ^ s * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have h1sub : 1 - (k : ℝ) / s = ((s - k : ℕ) : ℝ) / s := by rw [Nat.cast_sub hk]; field_simp
  have hexp_log2 : Real.exp ((s : ℝ) * Real.log 2) = (2 : ℝ) ^ s := by
    rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
  rw [hD_self_one_sub, binEntropy2_def]
  have halg : ((s : ℝ) * Real.log 2 / 2) * (2 - 2 * (Real.binEntropy ((k : ℝ) / s) / Real.log 2)) =
      (s : ℝ) * Real.log 2 - (s : ℝ) * Real.binEntropy ((k : ℝ) / s) := by
    have := log_two_pos.ne'; field_simp
  rw [halg]
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk0
  · simp [hexp_log2, hs0]
  rcases eq_or_lt_of_le hk with rfl | hks
  · simp [hexp_log2, hs0]
  · have hp : 0 < (k : ℝ) / s := div_pos (Nat.cast_pos.mpr hk0) (Nat.cast_pos.mpr hs)
    have hq : 0 < ((s - k : ℕ) : ℝ) / s :=
      div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hks)) (Nat.cast_pos.mpr hs)
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, h1sub, Real.negMulLog, Real.negMulLog]
    have hmul : (s : ℝ) * (-(k : ℝ) / s * Real.log ((k : ℝ) / s) +
          -(((s - k : ℕ) : ℝ) / s) * Real.log (((s - k : ℕ) : ℝ) / s)) =
        -((k : ℝ) * Real.log ((k : ℝ) / s) + ((s - k : ℕ) : ℝ) *
          Real.log (((s - k : ℕ) : ℝ) / s)) := by field_simp; ring
    have hmul' : (s : ℝ) * (-((k : ℝ) / s) * Real.log ((k : ℝ) / s) +
          -(((s - k : ℕ) : ℝ) / s) * Real.log (((s - k : ℕ) : ℝ) / s)) =
        -((k : ℝ) * Real.log ((k : ℝ) / s) + ((s - k : ℕ) : ℝ) *
          Real.log (((s - k : ℕ) : ℝ) / s)) := by simpa [neg_div] using hmul
    rw [hmul', sub_neg_eq_add, Real.exp_add, Real.exp_add, hexp_log2,
      Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hp, Real.exp_log hq]; ring

private theorem binom_self_pow_le_one {s k : ℕ} (hs : 0 < s) (hk : k ≤ s) :
    (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) ≤ 1 := by
  have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.ne'
  have h1 : ((k : ℝ) / s + ((s - k : ℕ) : ℝ) / s) ^ s = 1 := by
    rw [← add_div, Nat.cast_sub hk, add_sub_cancel, div_self hs0, one_pow]
  rw [add_pow] at h1
  have hle := Finset.single_le_sum
    (f := fun m ↦ ((k : ℝ) / s) ^ m * (((s - k : ℕ) : ℝ) / s) ^ (s - m) * (s.choose m : ℝ))
    (fun m _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  linarith [show (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) =
    ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) * (s.choose k : ℝ) by ring]

private theorem sub_one_div_pow_le_half {n : ℕ} (hn : 2 ≤ n) :
    (((n - 1 : ℕ) : ℝ) / n) ^ (n - 1) ≤ 1 / 2 := by
  have hm_pos : 0 < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : 0 < (n : ℝ) := by positivity
  have hbern := one_add_mul_le_pow
    (le_trans (by norm_num : (-2 : ℝ) ≤ 0) (div_nonneg zero_le_one hm_pos.le)) (n - 1)
  have htwo : (2 : ℝ) ≤ ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) := by
    have h1 : 1 + ((n - 1 : ℕ) : ℝ) * (1 / ((n - 1 : ℕ) : ℝ)) = 2 := by
      rw [mul_one_div_cancel hm_pos.ne']; norm_num
    have h2 : 1 + (1 : ℝ) / ((n - 1 : ℕ) : ℝ) = (n : ℝ) / ((n - 1 : ℕ) : ℝ) := by
      rw [one_add_div hm_pos.ne', Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
    rwa [h1, h2] at hbern
  have hprod : (((n - 1 : ℕ) : ℝ) / n) ^ (n - 1) *
      ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (n - 1) = 1 := by
    rw [← mul_pow]; have := hm_pos.ne'; have := hn_pos.ne'
    have hmul1 : ((n - 1 : ℕ) : ℝ) / n * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) = 1 := by field_simp
    rw [hmul1, one_pow]
  have hmul := mul_le_mul_of_nonneg_left htwo (pow_nonneg (div_nonneg hm_pos.le hn_pos.le) (n - 1))
  linarith

/-- Uniform Bernoulli swap MGF bound: for $n \ge 3$ and any binary error vectors
$e, e' \in \{0, 1\}^n$, the $\mathrm{Bern}(1/2)^{\otimes n}$ MGF of $\frac{n \ln 2}{2} h_D$ is at
most $n$. -/
theorem bernoulli_mgf_hD_le_n {n : ℕ} (hn : 3 ≤ n) (e e' : Fin n → Bool) :
    (2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool,
      Real.exp (((n : ℝ) * Real.log 2 / 2) *
        hD ((∑ i : Fin n, if (if J i then e i else e' i) then (1 : ℝ) else 0) / n)
           ((∑ i : Fin n, if (if J i then e' i else e i) then (1 : ℝ) else 0) / n)) ≤ n := by
  classical
  have hn_pos : 0 < n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
  let Diff : Finset (Fin n) := Finset.univ.filter fun i ↦ e i ≠ e' i
  set s := Diff.card
  rcases eq_or_lt_of_le (Nat.zero_le s) with hs0 | hs_pos
  · have heq_e : ∀ i : Fin n, e i = e' i := fun i ↦ by
      by_contra hne
      have hiD : i ∈ Diff := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have h0 : Diff = ∅ := Finset.card_eq_zero.mp hs0.symm
      simp [h0] at hiD
    have hterm : ∀ J : Fin n → Bool,
        Real.exp (((n : ℝ) * Real.log 2 / 2) *
          hD ((∑ i : Fin n, if (if J i then e i else e' i) then (1 : ℝ) else 0) / n)
             ((∑ i : Fin n, if (if J i then e' i else e i) then (1 : ℝ) else 0) / n)) = 1 := by
      intro J; simp_rw [heq_e, ite_self, hD_self, mul_zero, Real.exp_zero]
    simp_rw [hterm]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ))]
    exact_mod_cast (by omega : 1 ≤ n)
  · let Same : Finset (Fin n) := Diffᶜ
    have hcard_Same : Same.card = n - s := by rw [Finset.card_compl, Fintype.card_fin]
    let c1 : ℕ := (Same.filter fun i ↦ e i = true).card
    have hc1_le : c1 ≤ n - s := (Finset.card_filter_le _ _).trans_eq hcard_Same
    have hs_le : s ≤ n := by simpa using Finset.card_le_univ Diff
    let kOf : (Fin n → Bool) → ℕ := fun J ↦
      (Diff.filter fun i ↦ (if J i then e i else e' i) = true).card
    have hk_le : ∀ J, kOf J ≤ s := fun J ↦ Finset.card_filter_le _ _
    have ha_eq : ∀ J : Fin n → Bool,
        (∑ i : Fin n, if (if J i then e i else e' i) then (1 : ℝ) else 0) / n =
          ((c1 : ℝ) + (kOf J : ℝ)) / n := fun J ↦ by
      congr 1; rw [← Finset.sum_add_sum_compl Diff, add_comm]; congr 1
      · have heq : (∑ i ∈ Same, if (if J i then e i else e' i) then (1 : ℝ) else 0) =
            ∑ i ∈ Same, if e i = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hei : e i = e' i := by simpa [Same, Diff] using hi
            rw [hei, ite_self]
        rw [heq, Finset.sum_boole]
      · simp only [kOf, Finset.sum_boole]
    have hb_eq : ∀ J : Fin n → Bool,
        (∑ i : Fin n, if (if J i then e' i else e i) then (1 : ℝ) else 0) / n =
          ((c1 : ℝ) + ((s - kOf J : ℕ) : ℝ)) / n := fun J ↦ by
      congr 1; rw [← Finset.sum_add_sum_compl Diff, add_comm]; congr 1
      · have heq : (∑ i ∈ Same, if (if J i then e' i else e i) then (1 : ℝ) else 0) =
            ∑ i ∈ Same, if e i = true then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hei : e i = e' i := by simpa [Same, Diff] using hi
            rw [hei, ite_self]
        rw [heq, Finset.sum_boole]
      · have hpart : (Diff.filter fun i ↦ (if J i then e' i else e i) = true) =
            Diff \ (Diff.filter fun i ↦ (if J i then e i else e' i) = true) := by
          ext i; simp only [Finset.mem_filter, Finset.mem_sdiff]
          refine ⟨fun ⟨hiD, h1⟩ ↦ ⟨hiD, fun ⟨_, h2⟩ ↦ ?_⟩, fun ⟨hiD, hnot⟩ ↦ ⟨hiD, ?_⟩⟩ <;>
            · have hne : e i ≠ e' i := (Finset.mem_filter.mp hiD).2
              cases hJ : J i <;> cases he : e i <;> cases he' : e' i <;> simp_all
        simp only [Finset.sum_boole, hpart,
          Finset.card_sdiff_of_subset (Finset.filter_subset _ Diff)]; rfl
    have hpt_bound : ∀ J : Fin n → Bool,
        ((n : ℝ) * Real.log 2 / 2) *
          hD (((c1 : ℝ) + (kOf J : ℝ)) / n) (((c1 : ℝ) + ((s - kOf J : ℕ) : ℝ)) / n) ≤
        ((s : ℝ) * Real.log 2 / 2) * hD ((kOf J : ℝ) / s) (1 - (kOf J : ℝ) / s) := fun J ↦ by
      have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
      have h1sub : 1 - (kOf J : ℝ) / s = ((s - kOf J : ℕ) : ℝ) / s := by
        rw [Nat.cast_sub (hk_le J)]; field_simp
      suffices (n : ℝ) * hD (((c1 : ℝ) + (kOf J : ℝ)) / n)
          (((c1 : ℝ) + ((s - kOf J : ℕ) : ℝ)) / n) ≤
          (s : ℝ) * hD ((kOf J : ℝ) / s) (1 - (kOf J : ℝ) / s) by
        have := mul_le_mul_of_nonneg_right this (div_nonneg log_two_pos.le zero_le_two)
        linarith
      rcases eq_or_lt_of_le hs_le with hsn | hsn
      · have hc10 : c1 = 0 := by omega
        rw [hc10, Nat.cast_zero, zero_add, zero_add, ← hsn, ← h1sub]
      · set m := n - s
        have hm_pos : 0 < m := Nat.sub_pos_of_lt hsn
        have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
        set p₀ := (c1 : ℝ) / m
        have hp₀ : p₀ ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hm_pos)).mpr (Nat.cast_le.mpr hc1_le)⟩
        have hk_mem : (kOf J : ℝ) / s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by positivity, (div_le_one (Nat.cast_pos.mpr hs_pos)).mpr (Nat.cast_le.mpr (hk_le J))⟩
        have h1k_mem : 1 - (kOf J : ℝ) / s ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr hk_mem.2, sub_le_self _ hk_mem.1⟩
        set w₁ := (m : ℝ) / n; set w₂ := (s : ℝ) / n
        have hw : w₁ + w₂ = 1 := by
          dsimp [w₁, w₂, m]; rw [← add_div, Nat.cast_sub hs_le, sub_add_cancel, div_self hn0]
        have hcvx := convexOn_hD.2 (x := (p₀, p₀)) ⟨hp₀, hp₀⟩
          (y := ((kOf J : ℝ) / s, 1 - (kOf J : ℝ) / s)) ⟨hk_mem, h1k_mem⟩
          (by positivity) (by positivity) hw
        simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
          hD_self, mul_zero, zero_add] at hcvx
        have hc1_eq : w₁ * p₀ + w₂ * ((kOf J : ℝ) / s) = ((c1 : ℝ) + (kOf J : ℝ)) / n := by
          dsimp [w₁, w₂, p₀]; field_simp
        have hc2_eq : w₁ * p₀ + w₂ * (1 - (kOf J : ℝ) / s) =
            ((c1 : ℝ) + ((s - kOf J : ℕ) : ℝ)) / n := by rw [h1sub]; dsimp [w₁, w₂, p₀]; field_simp
        rw [hc1_eq, hc2_eq] at hcvx
        have hmul := mul_le_mul_of_nonneg_left hcvx (Nat.cast_nonneg n)
        dsimp [w₂] at hmul; rwa [← mul_assoc, mul_div_cancel₀ _ hn0] at hmul
    let xFlip : (Fin n → Bool) ≃ (Fin n → Bool) :=
      { toFun := fun J i ↦ if J i then e i else !e i
        invFun := fun B i ↦ if e i then B i else !B i
        left_inv := fun J ↦ by
          ext i; dsimp
          rcases Bool.dichotomy (e i) with he | he <;>
            rcases Bool.dichotomy (J i) with hJ | hJ <;> (simp only [he, hJ]; rfl)
        right_inv := fun B ↦ by
          ext i; dsimp
          rcases Bool.dichotomy (e i) with he | he <;>
            rcases Bool.dichotomy (B i) with hB | hB <;> (simp only [he, hB]; rfl) }
    have hk_xFlip : ∀ J : Fin n → Bool,
        kOf J = (Diff.filter fun i ↦ xFlip J i = true).card := fun J ↦ by
      apply congrArg Finset.card; ext i
      simp only [Finset.mem_filter]; refine and_congr_right fun hiD ↦ ?_
      have hne : e i ≠ e' i := (Finset.mem_filter.mp hiD).2
      dsimp [xFlip]
      by_cases hJ : J i = true
      · simp only [hJ, ↓reduceIte]
      · simp only [hJ]
        rcases Bool.dichotomy (e i) with he | he <;>
            rcases Bool.dichotomy (e' i) with he' | he'
        · exact absurd (he.trans he'.symm) hne
        · rw [he, he']; decide
        · rw [he, he']; decide
        · exact absurd (he.trans he'.symm) hne
    let g : ℕ → ℝ := fun k ↦
      if k ≤ s then (2 : ℝ) ^ s * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) else 0
    calc (2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool,
          Real.exp (((n : ℝ) * Real.log 2 / 2) *
            hD ((∑ i : Fin n, if (if J i then e i else e' i) then (1 : ℝ) else 0) / n)
               ((∑ i : Fin n, if (if J i then e' i else e i) then (1 : ℝ) else 0) / n))
        ≤ (2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool, g (kOf J) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ ↦ ?_) (by positivity)
          rw [ha_eq J, hb_eq J]
          refine (Real.exp_le_exp.mpr (hpt_bound J)).trans_eq ?_
          rw [exp_s_hD_self_one_sub hs_pos (hk_le J)]; simp [g, hk_le J]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ B : Fin n → Bool, g ((Diff.filter fun i ↦ B i = true).card) := by
          congr 1; simp_rw [hk_xFlip]
          exact Equiv.sum_comp xFlip (fun B ↦ g ((Diff.filter fun i ↦ B i = true).card))
      _ = (2 : ℝ)⁻¹ ^ s * ∑ k ∈ Finset.range (s + 1), (s.choose k : ℝ) * g k :=
          bool_subset_sum_card Diff g
      _ = ∑ k ∈ Finset.range (s + 1),
            (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [g, hks, ↓reduceIte]
          calc (2 : ℝ)⁻¹ ^ s * ((s.choose k : ℝ) *
                ((2 : ℝ) ^ s * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k)))
              = ((2 : ℝ)⁻¹ * 2) ^ s * ((s.choose k : ℝ) * ((k : ℝ) / s) ^ k *
                  (((s - k : ℕ) : ℝ) / s) ^ (s - k)) := by rw [mul_pow]; ring
            _ = (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k) := by
                norm_num
      _ ≤ n := by
          rcases lt_or_eq_of_le hs_le with hsn | hsn
          · calc ∑ k ∈ Finset.range (s + 1),
                  (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k)
                ≤ ∑ _ ∈ Finset.range (s + 1), (1 : ℝ) := Finset.sum_le_sum fun k hk ↦
                    binom_self_pow_le_one hs_pos (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
              _ = s + 1 := by simp
              _ ≤ n := by exact_mod_cast hsn
          · let b : ℕ → ℝ := fun k ↦ if k = 1 ∨ k = s - 1 then 1 / 2 else 1
            have hs3 : 3 ≤ s := by omega
            have hle_b : ∀ k ∈ Finset.range (s + 1),
                (s.choose k : ℝ) * ((k : ℝ) / s) ^ k *
                  (((s - k : ℕ) : ℝ) / s) ^ (s - k) ≤ b k := by
              intro k hk
              have hks : k ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              by_cases hk1 : k = 1
              · subst hk1
                simp only [b, true_or, ↓reduceIte, Nat.choose_one_right, Nat.cast_one, pow_one]
                have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
                rw [show (s : ℝ) * (1 / (s : ℝ)) * (((s - 1 : ℕ) : ℝ) / s) ^ (s - 1) =
                  (((s - 1 : ℕ) : ℝ) / s) ^ (s - 1) by field_simp]
                exact sub_one_div_pow_le_half (by omega)
              by_cases hks1 : k = s - 1
              · subst hks1
                have hs1_lt : s - 1 < s := by omega
                have hsub : s - (s - 1) = 1 := by omega
                simp only [b, or_true, ↓reduceIte, hsub, pow_one]
                rw [← Nat.choose_symm hs1_lt.le, hsub, Nat.choose_one_right, Nat.cast_one]
                have hs0 : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_pos.ne'
                rw [show (s : ℝ) * (((s - 1 : ℕ) : ℝ) / s) ^ (s - 1) * ((1 : ℝ) / s) =
                  (((s - 1 : ℕ) : ℝ) / s) ^ (s - 1) by field_simp]
                exact sub_one_div_pow_le_half (by omega)
              · simp only [b, hk1, hks1, or_self, ↓reduceIte]
                exact binom_self_pow_le_one hs_pos hks
            calc ∑ k ∈ Finset.range (s + 1),
                  (s.choose k : ℝ) * ((k : ℝ) / s) ^ k * (((s - k : ℕ) : ℝ) / s) ^ (s - k)
                ≤ ∑ k ∈ Finset.range (s + 1), b k := Finset.sum_le_sum hle_b
              _ = s := by
                  have h1_mem : 1 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
                  have hs1_mem : s - 1 ∈ Finset.range (s + 1) := Finset.mem_range.mpr (by omega)
                  have hne1 : (1 : ℕ) ≠ s - 1 := by omega
                  have hb_eq : ∀ k, b k = 1 - (if k = 1 then (1 / 2 : ℝ) else 0) -
                      (if k = s - 1 then (1 / 2 : ℝ) else 0) := fun k ↦ by
                    by_cases h1 : k = 1
                    · subst h1; simp only [b, hne1, true_or, ↓reduceIte]; norm_num
                    · by_cases h2 : k = s - 1
                      · subst h2; simp only [b, h1, or_true, ↓reduceIte]; norm_num
                      · simp only [b, h1, h2, or_self, ↓reduceIte]; norm_num
                  simp_rw [hb_eq, Finset.sum_sub_distrib]; simp [h1_mem, hs1_mem]; ring
              _ = n := by rw [hsn]

@[fun_prop]
theorem measurable_priorMgfIntegrand {X : Type*} [MeasurableSpace X] {C n : ℕ} :
    Measurable (fun q : ((Fin n → X × Fin C) × (Fin n → X × Fin C)) × (Fin (2 * n) → Fin C) ↦
      Real.exp (((n : ℝ) * Real.log 2 / 2) *
        (hD (empZeroOneLoss (datasetLabels q.1.2) (secondHalf2n q.2))
            (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2)) -
          hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2)
            (firstHalf2n q.2) (secondHalf2n q.2)
            ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2))))) := by
  let proj : (((Fin n → X × Fin C) × (Fin n → X × Fin C)) × (Fin (2 * n) → Fin C)) →
      (Fin n → Fin C) × (Fin n → Fin C) × (Fin (2 * n) → Fin C) :=
    fun q ↦ (datasetLabels q.1.1, datasetLabels q.1.2, q.2)
  have hm_proj : Measurable proj := by unfold proj; fun_prop
  let disc : ((Fin n → Fin C) × (Fin n → Fin C) × (Fin (2 * n) → Fin C)) → ℝ :=
    fun r ↦ Real.exp (((n : ℝ) * Real.log 2 / 2) *
      (hD (empZeroOneLoss r.2.1 (secondHalf2n r.2.2))
          (empZeroOneLoss r.1 (firstHalf2n r.2.2)) -
        hLabelShift r.1 r.2.1 (firstHalf2n r.2.2) (secondHalf2n r.2.2)
          ((1 / 2 : ℝ) * empLabelL1Dist r.1 r.2.1)))
  exact (Measurable.of_discrete (f := disc)).comp hm_proj

theorem integrable_priorPred2nKernel_exp_hD {X U We Wd : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}
    (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel dec] [IsMarkovKernel Q]
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    Integrable (fun yHat2n : Fin (2 * n) → Fin C ↦
      Real.exp (((n : ℝ) * Real.log 2 / 2) *
        (hD (empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n))
            (empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n)) -
          hLabelShift (datasetLabels s) (datasetLabels s')
            (firstHalf2n yHat2n) (secondHalf2n yHat2n)
            ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels s) (datasetLabels s')))))
      (priorPred2nKernel n dec Q (s, s', w)) :=
  Integrable.of_finite

theorem integrable_predLawP2_exp_hD {X U We Wd : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}
    (μ : Measure (X × Fin C)) (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel dec] [IsMarkovKernel Q] :
    Integrable
      (fun q : ((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C) ↦
        Real.exp (((n : ℝ) * Real.log 2 / 2) *
          (hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
              (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2)) -
            hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
              (firstHalf2n q.2) (secondHalf2n q.2)
              ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1)))))
      (predLawP2 μ n alg dec Q) := by
  let π : (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C)) →
      ((Fin n → X × Fin C) × (Fin n → X × Fin C)) × (Fin (2 * n) → Fin C) :=
    fun q ↦ ((q.1.1, q.1.2.1), q.2)
  have hπ : Measurable π := by unfold π; fun_prop
  have hm := measurable_priorMgfIntegrand.comp hπ
  refine Integrable.of_mem_Icc 0 ((2 : ℝ) ^ n) hm.aemeasurable
    (Filter.Eventually.of_forall fun q ↦ ⟨(Real.exp_pos _).le, ?_⟩)
  have hhD := hD_le_two (empZeroOneLoss_mem_Icc (datasetLabels q.1.2.1) (secondHalf2n q.2))
    (empZeroOneLoss_mem_Icc (datasetLabels q.1.1) (firstHalf2n q.2))
  have hhC : 0 ≤ hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
      (firstHalf2n q.2) (secondHalf2n q.2)
      ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1)) := by
    rw [hLabelShift_def]
    exact hC_nonneg _ _ (mul_nonneg (by norm_num) (empLabelL1Dist_nonneg _ _))
  have hc : 0 ≤ (n : ℝ) * Real.log 2 / 2 :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_two_pos.le) zero_le_two
  have hexp_le : ((n : ℝ) * Real.log 2 / 2) *
      (hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2)) -
        hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
          (firstHalf2n q.2) (secondHalf2n q.2)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))) ≤
      (n : ℝ) * Real.log 2 :=
    (mul_le_mul_of_nonneg_left ((sub_le_self _ hhC).trans hhD) hc).trans_eq (by ring)
  exact (Real.exp_le_exp.mpr hexp_le).trans_eq
    (by rw [Real.exp_nat_mul, Real.exp_log zero_lt_two])

/-- Conditional symmetric-prior MGF bound: for $n \ge 3$ and any symmetric prior $\mathbf{Q}$,
the conditional expectation under `priorPred2nKernel` of the exponential label-shifted $h_D$
contrast is at most $n$. -/
theorem prior_mgf_le_n {X U We Wd : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}
    (hn : 3 ≤ n) (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsMarkovKernel dec] [IsMarkovKernel Q] (hQ : IsSymmetricPrior Q)
    (s s' : Fin n → X × Fin C) (w : We × Wd) :
    ∫ yHat2n, Real.exp (((n : ℝ) * Real.log 2 / 2) *
      (hD (empZeroOneLoss (datasetLabels s') (secondHalf2n yHat2n))
          (empZeroOneLoss (datasetLabels s) (firstHalf2n yHat2n)) -
        hLabelShift (datasetLabels s) (datasetLabels s')
          (firstHalf2n yHat2n) (secondHalf2n yHat2n)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels s) (datasetLabels s'))))
      ∂(priorPred2nKernel n dec Q (s, s', w)) ≤ n := by
  let y := datasetLabels s; let y' := datasetLabels s'
  let μQ := priorPred2nKernel n dec Q (s, s', w)
  have hprob : IsProbabilityMeasure μQ := by dsimp [μQ]; infer_instance
  let c := (n : ℝ) * Real.log 2 / 2
  have hc_nn : 0 ≤ c := div_nonneg (mul_nonneg (Nat.cast_nonneg n) log_two_pos.le) zero_le_two
  let F : (Fin (2 * n) → Fin C) → ℝ := fun yHat2n ↦
    Real.exp (c * (hD (empZeroOneLoss y' (secondHalf2n yHat2n))
        (empZeroOneLoss y (firstHalf2n yHat2n)) -
      hLabelShift y y' (firstHalf2n yHat2n) (secondHalf2n yHat2n)
        ((1 / 2 : ℝ) * empLabelL1Dist y y')))
  have hinv : ∀ J : Fin n → Bool,
      ∫ yHat2n, F yHat2n ∂μQ =
        ∫ yHat2n, F (permVec (swapPermPartial y y' J) yHat2n) ∂μQ := fun J ↦ by
    have hmap := hQ.map_permVec_priorPred2nKernel dec s s' w (swapPermPartial y y' J)
      (preservesLabels_swapPermPartial y y' J)
    have hmp := integral_map (measurable_permVec (swapPermPartial y y' J)).aemeasurable
      (Measurable.of_discrete (f := F)).aestronglyMeasurable (μ := μQ)
    rwa [hmap] at hmp
  have havg : ∫ yHat2n, F yHat2n ∂μQ =
      ∫ yHat2n, ((2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool,
        F (permVec (swapPermPartial y y' J) yHat2n)) ∂μQ := by
    calc ∫ yHat2n, F yHat2n ∂μQ
        = (2 : ℝ)⁻¹ ^ n * ∑ _ : Fin n → Bool, ∫ yHat2n, F yHat2n ∂μQ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n (two_ne_zero' ℝ)), one_mul]
      _ = (2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool,
            ∫ yHat2n, F (permVec (swapPermPartial y y' J) yHat2n) ∂μQ := by
            congr 1; exact Finset.sum_congr rfl fun J _ ↦ hinv J
      _ = ∫ yHat2n, ((2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool,
            F (permVec (swapPermPartial y y' J) yHat2n)) ∂μQ := by
            rw [← integral_finsetSum Finset.univ (fun _ _ ↦ Integrable.of_finite),
              ← integral_const_mul]
  have hpt : ∀ yHat2n : Fin (2 * n) → Fin C,
      (2 : ℝ)⁻¹ ^ n * ∑ J : Fin n → Bool, F (permVec (swapPermPartial y y' J) yHat2n) ≤ n := by
    intro yHat2n
    set yHat := firstHalf2n yHat2n; set yHat' := secondHalf2n yHat2n
    have hconcat : concat2n yHat yHat' = yHat2n := concat2n_firstHalf2n_secondHalf2n yHat2n
    let e : Fin n → Bool := fun r ↦
      decide (yHat (labelMatchPermLeft y y' r) ≠ y (labelMatchPermLeft y y' r))
    let e' : Fin n → Bool := fun r ↦
      decide (yHat' (labelMatchPermRight y y' r) ≠ y' (labelMatchPermRight y y' r))
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun J _ ↦ ?_) (by positivity)).trans
      (bernoulli_mgf_hD_le_n hn e e')
    have hclaim := lem_claim y y' yHat yHat' J
    rw [firstHalf2n_permVec_swapPermPartial_labels y y' J,
      secondHalf2n_permVec_swapPermPartial_labels y y' J, hconcat] at hclaim
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hclaim hc_nn)).trans_eq ?_
    congr 2
    rw [← hconcat, swapPermFull, empZeroOneLoss_secondHalf2n_pairedSwapPerm,
      empZeroOneLoss_firstHalf2n_pairedSwapPerm]
  rw [havg]
  exact (integral_mono Integrable.of_finite (integrable_const _) hpt).trans_eq (by simp)

/-- Marginalized prior-law MGF bound: for $n \ge 3$ and any symmetric prior $\mathbf{Q}$, the
expectation under `predLawP2` of the exponential label-shifted $h_D$ contrast is at most $n$. -/
theorem predLawP2_mgf_le_n {X U We Wd : Type*} [MeasurableSpace X]
    [MeasurableSpace U] [MeasurableSpace We] [MeasurableSpace Wd] {C n : ℕ}
    (hn : 3 ≤ n) (μ : Measure (X × Fin C)) (alg : Kernel (Fin n → X × Fin C) (We × Wd))
    (dec : Kernel (U × Wd) (Fin C))
    (Q : Kernel ((Fin n → X × Fin C) × (Fin n → X × Fin C) × We) (Fin (2 * n) → U))
    [IsProbabilityMeasure μ] [IsMarkovKernel alg] [IsMarkovKernel dec] [IsMarkovKernel Q]
    (hQ : IsSymmetricPrior Q) :
    ∫ q, Real.exp (((n : ℝ) * Real.log 2 / 2) *
      (hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2)) -
        hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
          (firstHalf2n q.2) (secondHalf2n q.2)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))))
      ∂(predLawP2 μ n alg dec Q) ≤ n := by
  let G : (((Fin n → X × Fin C) × (Fin n → X × Fin C) × (We × Wd)) × (Fin (2 * n) → Fin C)) → ℝ :=
    fun q ↦ Real.exp (((n : ℝ) * Real.log 2 / 2) *
      (hD (empZeroOneLoss (datasetLabels q.1.2.1) (secondHalf2n q.2))
          (empZeroOneLoss (datasetLabels q.1.1) (firstHalf2n q.2)) -
        hLabelShift (datasetLabels q.1.1) (datasetLabels q.1.2.1)
          (firstHalf2n q.2) (secondHalf2n q.2)
          ((1 / 2 : ℝ) * empLabelL1Dist (datasetLabels q.1.1) (datasetLabels q.1.2.1))))
  have hint : Integrable G (predLawP2 μ n alg dec Q) := integrable_predLawP2_exp_hD μ alg dec Q
  rw [predLawP2_def] at hint ⊢
  change ∫ q, G q ∂(baseSS'WLaw μ n alg ⊗ₘ priorPred2nKernel n dec Q) ≤ n
  rw [Measure.integral_compProd hint]
  have hm_base : Measurable (fun p ↦ ∫ yHat2n, G (p, yHat2n) ∂(priorPred2nKernel n dec Q p)) := by
    have heq : (fun p ↦ ∫ yHat2n, G (p, yHat2n) ∂(priorPred2nKernel n dec Q p)) =
        fun p ↦ ∑ yHat2n : Fin (2 * n) → Fin C,
          (priorPred2nKernel n dec Q p {yHat2n}).toReal * G (p, yHat2n) := by
      ext p; rw [integral_fintype Integrable.of_finite]; rfl
    rw [heq]
    refine Finset.measurable_fun_sum Finset.univ fun yHat2n _ ↦ ?_
    exact (Kernel.measurable_coe (priorPred2nKernel n dec Q)
      (MeasurableSet.singleton yHat2n)).ennreal_toReal.mul
      (measurable_priorMgfIntegrand.comp
        ((measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk measurable_const))
  have hint_base : Integrable (fun p ↦ ∫ yHat2n, G (p, yHat2n) ∂(priorPred2nKernel n dec Q p))
      (baseSS'WLaw μ n alg) :=
    Integrable.of_mem_Icc 0 n hm_base.aemeasurable
      (Filter.Eventually.of_forall fun p ↦
        ⟨integral_nonneg fun _ ↦ (Real.exp_pos _).le, prior_mgf_le_n hn dec Q hQ p.1 p.2.1 p.2.2⟩)
  exact (integral_mono hint_base (integrable_const _)
    (fun p ↦ prior_mgf_le_n hn dec Q hQ p.1 p.2.1 p.2.2)).trans_eq (by simp)

end MgfBounds

end Papers.arxiv_2502_15540
