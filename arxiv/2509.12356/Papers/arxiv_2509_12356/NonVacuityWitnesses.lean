module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob R. Juergens, "Jackknife Variance
   Estimation for Hájek-Dominated Generalized U-Statistics", arXiv:2509.12356,
   https://arxiv.org/abs/2509.12356. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_12356.CompleteJackknife
public import Papers.arxiv_2509_12356.IncompleteJackknife
public import Papers.arxiv_2509_12356.TDNNMain

import Papers.arxiv_2509_12356.HoeffdingDecomp
import Papers.arxiv_2509_12356.HoeffdingOrthogonality
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Joint Non-Vacuity Witnesses for Main Consistency Theorems

Unconditional, non-degenerate joint witnesses showing that all hypotheses of the complete and
incomplete generalized $U$-statistic jackknife variance consistency theorems
(`completeJkdVarEst_ratio_consistency`, `completeJkVarEst_ratio_consistency`,
`incomplJkdVarEst_ratio_consistency`, `incomplJkVarEst_ratio_consistency`,
`tendsto_variance_genUStat_div`) and the two-scale TDNN consistency and variance-scaling theorems
(`tdnnEst_variance_pos_and_scale`, `tdnnJkdVarEst_ratio_consistency`,
`tdnnJkVarEst_ratio_consistency`) are simultaneously satisfied.

- **General U-statistic witness:** symmetric Rademacher ($\pm 1$) observations, additive
  randomized pair kernel $h(y, w) = y_0 + y_1 + (\mathbf{1}_w - \mathbf{1}_{\neg w})$ ($s = 2$,
  $d = 1$), Bernoulli($1/2$) auxiliary randomness $W_\ell$, Bernoulli subsampling rate $p = 1/2$,
  with $\theta = 0$, $\zeta_1 = 1 > 0$, $\zeta_{\mathrm{full}} = 3$.
- **TDNN witness:** 1D uniform design on $[0, 1]$, $\mu(u) = u_0$, homoskedastic Rademacher errors
  ($\sigma_\varepsilon^2 = 1$), query $x = 1/2$, subsampling scales $s_1(n) = \lfloor\sqrt{n}\rfloor
  + 1$ and $s_2(n) = 3(\lfloor\sqrt{n}\rfloor + 1)$, and $d_n = 1$.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

section GenUStatJointWitness

private noncomputable def rademacherMeasure : Measure ℝ :=
  bernoulliMeasure (1 : ℝ) (-1) ⟨1 / 2, by norm_num⟩

private noncomputable def boolCoinMeasure : Measure Bool :=
  bernoulliMeasure true false ⟨1 / 2, by norm_num⟩

private instance instIsProbabilityMeasureRademacher :
    IsProbabilityMeasure rademacherMeasure := by
  unfold rademacherMeasure; infer_instance

private instance instIsProbabilityMeasureBoolCoin :
    IsProbabilityMeasure boolCoinMeasure := by
  unfold boolCoinMeasure; infer_instance

private lemma rademacher_ae_pm : ∀ᵐ x ∂rademacherMeasure, x = 1 ∨ x = -1 := by
  rw [ae_iff]; simp [rademacherMeasure, bernoulliMeasure_def, Measure.dirac_apply]

private lemma rademacher_ae_abs_le_one : ∀ᵐ x ∂rademacherMeasure, |x| ≤ 1 :=
  rademacher_ae_pm.mono fun _ hx ↦ by rcases hx with rfl | rfl <;> norm_num

private lemma integral_rademacher_id : ∫ x : ℝ, x ∂rademacherMeasure = 0 := by
  dsimp only [rademacherMeasure]; rw [integral_bernoulliMeasure]; norm_num

private lemma integral_rademacher_sq : ∫ x : ℝ, x ^ 2 ∂rademacherMeasure = 1 := by
  dsimp only [rademacherMeasure]; rw [integral_bernoulliMeasure]; norm_num

private lemma integral_rademacher_abs_cube :
    ∫ x : ℝ, |x| ^ (3 : ℝ) ∂rademacherMeasure = 1 := by
  dsimp only [rademacherMeasure]; rw [integral_bernoulliMeasure]; norm_num

private def boolSign (w : Bool) : ℝ := if w then 1 else -1

private lemma abs_boolSign (w : Bool) : |boolSign w| = 1 := by
  cases w <;> simp [boolSign]

private lemma boolSign_sq (w : Bool) : (boolSign w) ^ 2 = 1 := by
  cases w <;> simp [boolSign]

private lemma integral_boolSign : ∫ w : Bool, boolSign w ∂boolCoinMeasure = 0 := by
  dsimp only [boolCoinMeasure, boolSign]; rw [integral_bernoulliMeasure]; norm_num

private lemma integrable_boolSign : Integrable boolSign boolCoinMeasure :=
  Integrable.of_finite

private lemma memLp_rademacher_id : MemLp (fun x : ℝ ↦ x) 2 rademacherMeasure :=
  MemLp.of_bound measurable_id.aestronglyMeasurable 1
    (rademacher_ae_abs_le_one.mono fun _ hx ↦ by simpa [Real.norm_eq_abs] using hx)

private lemma integrable_rademacher_id : Integrable (fun x : ℝ ↦ x) rademacherMeasure :=
  memLp_rademacher_id.integrable one_le_two

private noncomputable def pairSumKernel (y : Fin 2 → ℝ) (w : Bool) : ℝ :=
  y 0 + y 1 + boolSign w

private lemma memLp_pairSum :
    MemLp (Function.uncurry pairSumKernel) 2
      ((Measure.pi fun _ : Fin 2 ↦ rademacherMeasure).prod boolCoinMeasure) := by
  let π₂ := Measure.pi fun _ : Fin 2 ↦ rademacherMeasure
  have hm : Measurable (Function.uncurry pairSumKernel) :=
    (((measurable_pi_apply 0).comp measurable_fst).add
      ((measurable_pi_apply 1).comp measurable_fst)).add
      ((measurable_of_finite boolSign).comp measurable_snd)
  have h0 : ∀ᵐ q ∂(π₂.prod boolCoinMeasure), |q.1 0| ≤ 1 :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0).comp
      measurePreserving_fst).quasiMeasurePreserving.ae rademacher_ae_abs_le_one
  have h1 : ∀ᵐ q ∂(π₂.prod boolCoinMeasure), |q.1 1| ≤ 1 :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 1).comp
      measurePreserving_fst).quasiMeasurePreserving.ae rademacher_ae_abs_le_one
  refine MemLp.of_bound hm.aestronglyMeasurable 3 ?_
  filter_upwards [h0, h1] with q hq0 hq1
  rw [Real.norm_eq_abs]
  dsimp only [Function.uncurry, pairSumKernel]
  calc |q.1 0 + q.1 1 + boolSign q.2|
      ≤ |q.1 0 + q.1 1| + |boolSign q.2| := abs_add_le _ _
    _ ≤ (|q.1 0| + |q.1 1|) + 1 := by rw [abs_boolSign]; gcongr; exact abs_add_le _ _
    _ ≤ 3 := by linarith

private lemma genKernelMean_pairSum_eq_zero :
    genKernelMean rademacherMeasure boolCoinMeasure 2 pairSumKernel = 0 := by
  let π₂ := Measure.pi fun _ : Fin 2 ↦ rademacherMeasure
  have h0_int : Integrable (fun y : Fin 2 → ℝ ↦ y 0) π₂ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0).integrable_comp_of_integrable
      integrable_rademacher_id
  have h1_int : Integrable (fun y : Fin 2 → ℝ ↦ y 1) π₂ :=
    (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 1).integrable_comp_of_integrable
      integrable_rademacher_id
  have hf_int : Integrable (fun p : (Fin 2 → ℝ) × Bool ↦ p.1 0 + p.1 1)
      (π₂.prod boolCoinMeasure) :=
    measurePreserving_fst.integrable_comp_of_integrable (h0_int.add h1_int)
  have hg_int : Integrable (fun p : (Fin 2 → ℝ) × Bool ↦ boolSign p.2)
      (π₂.prod boolCoinMeasure) :=
    measurePreserving_snd.integrable_comp_of_integrable integrable_boolSign
  have h0_eq : ∫ y : Fin 2 → ℝ, y 0 ∂π₂ = 0 :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0).hasLaw.integral_comp
      measurable_id.aestronglyMeasurable).trans integral_rademacher_id
  have h1_eq : ∫ y : Fin 2 → ℝ, y 1 ∂π₂ = 0 :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 1).hasLaw.integral_comp
      measurable_id.aestronglyMeasurable).trans integral_rademacher_id
  have hg_eq : ∫ p : (Fin 2 → ℝ) × Bool, boolSign p.2 ∂(π₂.prod boolCoinMeasure) = 0 :=
    ((measurePreserving_snd (μ := π₂) (ν := boolCoinMeasure)).hasLaw.integral_comp
      (measurable_of_finite boolSign).aestronglyMeasurable).trans integral_boolSign
  rw [genKernelMean_def]
  change ∫ p : (Fin 2 → ℝ) × Bool, (p.1 0 + p.1 1) + boolSign p.2
      ∂(π₂.prod boolCoinMeasure) = 0
  rw [integral_add hf_int hg_int, integral_prod_symm _ hf_int]
  simp_rw [integral_const, probReal_univ, one_smul]
  rw [integral_add h0_int h1_int, h0_eq, h1_eq, hg_eq]; norm_num

private lemma hoeffdingKernel_one_pairSum (x : Fin 1 → ℝ) :
    hoeffdingKernel rademacherMeasure boolCoinMeasure 2 pairSumKernel 1 x = x 0 := by
  let π₁ := Measure.pi fun _ : Fin (2 - 1) ↦ rademacherMeasure
  have h0_const : ∀ p : (Fin (2 - 1) → ℝ) × Bool,
      joinTuple (by omega : 1 ≤ 2) x p.1 0 = x 0 := fun p ↦ by
    conv_lhs => rw [show (0 : Fin 2) = Fin.castLE (by omega : 1 ≤ 2) 0 from rfl, joinTuple_castAdd]
  have h1_eval : ∀ p : (Fin (2 - 1) → ℝ) × Bool,
      joinTuple (by omega : 1 ≤ 2) x p.1 1 = p.1 0 := fun p ↦ by
    conv_lhs => rw [show (1 : Fin 2) =
      Fin.cast (Nat.add_sub_cancel' (by omega : 1 ≤ 2)) (Fin.natAdd 1 0) from rfl,
      joinTuple_natAdd]
  have hint_snd : Integrable (fun y : Fin (2 - 1) → ℝ ↦ y 0) π₁ :=
    (measurePreserving_eval (fun _ : Fin (2 -
      1) ↦ rademacherMeasure) 0).integrable_comp_of_integrable
      integrable_rademacher_id
  have hint_p : Integrable (fun p : (Fin (2 - 1) → ℝ) × Bool ↦ x 0 + p.1 0)
      (π₁.prod boolCoinMeasure) :=
    measurePreserving_fst.integrable_comp_of_integrable ((integrable_const (x 0)).add hint_snd)
  have hint_w : Integrable (fun p : (Fin (2 - 1) → ℝ) × Bool ↦ boolSign p.2)
      (π₁.prod boolCoinMeasure) :=
    measurePreserving_snd.integrable_comp_of_integrable integrable_boolSign
  have h_snd_eq : ∫ y : Fin (2 - 1) → ℝ, y 0 ∂π₁ = 0 :=
    ((measurePreserving_eval (fun _ : Fin (2 - 1) ↦ rademacherMeasure) 0).hasLaw.integral_comp
      measurable_id.aestronglyMeasurable).trans integral_rademacher_id
  have hw_eq : ∫ p : (Fin (2 - 1) → ℝ) × Bool, boolSign p.2 ∂(π₁.prod boolCoinMeasure) = 0 :=
    ((measurePreserving_snd (μ := π₁) (ν := boolCoinMeasure)).hasLaw.integral_comp
      (measurable_of_finite boolSign).aestronglyMeasurable).trans integral_boolSign
  rw [hoeffdingKernel_one, hoeffdingCondProj_of_le rademacherMeasure boolCoinMeasure
    (by omega : 1 ≤ 2), genKernelMean_pairSum_eq_zero, sub_zero]
  dsimp only [pairSumKernel]
  simp_rw [h0_const, h1_eval]
  rw [integral_add hint_p hint_w, integral_prod_symm _ hint_p]
  simp_rw [integral_const, probReal_univ, one_smul]
  rw [integral_add (integrable_const (x 0)) hint_snd, integral_const, probReal_univ, one_smul,
    h_snd_eq, hw_eq, add_zero, add_zero]

private lemma hoeffdingProjVar_one_pairSum_eq_one :
    hoeffdingProjVar rademacherMeasure boolCoinMeasure 2 pairSumKernel 1 = 1 := by
  let π₁ := Measure.pi fun _ : Fin 1 ↦ rademacherMeasure
  have hfn : hoeffdingKernel rademacherMeasure boolCoinMeasure 2 pairSumKernel 1 =
      fun x : Fin 1 → ℝ ↦ x 0 := funext hoeffdingKernel_one_pairSum
  have h0_eq : ∫ x : Fin 1 → ℝ, x 0 ∂π₁ = 0 :=
    ((measurePreserving_eval (fun _ : Fin 1 ↦ rademacherMeasure) 0).hasLaw.integral_comp
      measurable_id.aestronglyMeasurable).trans integral_rademacher_id
  have hsq_eq : ∫ x : Fin 1 → ℝ, x 0 ^ 2 ∂π₁ = 1 :=
    ((measurePreserving_eval (fun _ : Fin 1 ↦ rademacherMeasure) 0).hasLaw.integral_comp
      (measurable_id.pow_const 2).aestronglyMeasurable).trans integral_rademacher_sq
  rw [hoeffdingProjVar_def, hfn,
    variance_of_integral_eq_zero (measurable_pi_apply 0).aemeasurable h0_eq, hsq_eq]

private lemma zetaFullVar_pairSum_eq_three :
    zetaFullVar rademacherMeasure boolCoinMeasure 2 pairSumKernel = 3 := by
  let π₂ := Measure.pi fun _ : Fin 2 ↦ rademacherMeasure
  have hm : Measurable (fun p : (Fin 2 → ℝ) × Bool ↦ pairSumKernel p.1 p.2) :=
    (((measurable_pi_apply 0).comp measurable_fst).add
      ((measurable_pi_apply 1).comp measurable_fst)).add
      ((measurable_of_finite boolSign).comp measurable_snd)
  have h0_mean : ∫ p : (Fin 2 → ℝ) × Bool, pairSumKernel p.1 p.2
      ∂(π₂.prod boolCoinMeasure) = 0 :=
    (genKernelMean_def _ _ _ _).symm.trans genKernelMean_pairSum_eq_zero
  have h0_mem : MemLp (fun y : Fin 2 → ℝ ↦ y 0) 2 π₂ :=
    memLp_rademacher_id.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0)
  have h1_mem : MemLp (fun y : Fin 2 → ℝ ↦ y 1) 2 π₂ :=
    memLp_rademacher_id.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 1)
  have h0_sq_int : Integrable (fun y : Fin 2 → ℝ ↦ y 0 ^ 2) π₂ := h0_mem.integrable_sq
  have h1_sq_int : Integrable (fun y : Fin 2 → ℝ ↦ y 1 ^ 2) π₂ := h1_mem.integrable_sq
  have h01_int : Integrable (fun y : Fin 2 → ℝ ↦ 2 * (y 0 * y 1)) π₂ :=
    (h0_mem.integrable_mul h1_mem).const_mul 2
  have hsum_sq_int : Integrable (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) ^ 2) π₂ := by
    have hexp : (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) ^ 2) =
        fun y ↦ y 0 ^ 2 + 2 * (y 0 * y 1) + y 1 ^ 2 := funext fun y ↦ by ring
    rw [hexp]; exact (h0_sq_int.add h01_int).add h1_sq_int
  have hsum_sq_prod : Integrable (fun p : (Fin 2 → ℝ) × Bool ↦ (p.1 0 + p.1 1) ^ 2)
      (π₂.prod boolCoinMeasure) :=
    measurePreserving_fst.integrable_comp_of_integrable hsum_sq_int
  have h0_int : Integrable (fun y : Fin 2 → ℝ ↦ y 0) π₂ := h0_mem.integrable one_le_two
  have h1_int : Integrable (fun y : Fin 2 → ℝ ↦ y 1) π₂ := h1_mem.integrable one_le_two
  have hcross_int : Integrable
      (fun p : (Fin 2 → ℝ) × Bool ↦ 2 * ((p.1 0 + p.1 1) * boolSign p.2))
      (π₂.prod boolCoinMeasure) :=
    ((h0_int.add h1_int).mul_prod integrable_boolSign).const_mul 2
  have hw_sq_int : Integrable (fun p : (Fin 2 → ℝ) × Bool ↦ (boolSign p.2) ^ 2)
      (π₂.prod boolCoinMeasure) := by
    simp_rw [boolSign_sq]; exact integrable_const 1
  have h0_sq_eq : ∫ y : Fin 2 → ℝ, y 0 ^ 2 ∂π₂ = 1 :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 0).hasLaw.integral_comp
      (measurable_id.pow_const 2).aestronglyMeasurable).trans integral_rademacher_sq
  have h1_sq_eq : ∫ y : Fin 2 → ℝ, y 1 ^ 2 ∂π₂ = 1 :=
    ((measurePreserving_eval (fun _ : Fin 2 ↦ rademacherMeasure) 1).hasLaw.integral_comp
      (measurable_id.pow_const 2).aestronglyMeasurable).trans integral_rademacher_sq
  have h01_eq : ∫ y : Fin 2 → ℝ, y 0 * y 1 ∂π₂ = 0 := by
    let π₁ := Measure.pi fun _ : Fin 1 ↦ rademacherMeasure
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ rademacherMeasure) 0).symm
    have hprod_meas : Measurable (fun y : Fin 2 → ℝ ↦ y 0 * y 1) :=
      (measurable_pi_apply 0).mul (measurable_pi_apply 1)
    rw [← hmp.hasLaw.integral_comp hprod_meas.aestronglyMeasurable]
    have hexp : (fun p : ℝ × (Fin 1 → ℝ) ↦
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p 0 *
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p 1) =
        fun p ↦ p.1 * p.2 0 := by
      ext p; simp
    change ∫ p : ℝ × (Fin 1 → ℝ),
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p 0 *
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).symm p 1
      ∂(rademacherMeasure.prod π₁) = 0
    rw [hexp, integral_prod_mul (fun x : ℝ ↦ x) (fun v : Fin 1 → ℝ ↦ v 0),
      integral_rademacher_id, zero_mul]
  have hsum_sq_eq : ∫ y : Fin 2 → ℝ, (y 0 + y 1) ^ 2 ∂π₂ = 2 := by
    have hexp : (fun y : Fin 2 → ℝ ↦ (y 0 + y 1) ^ 2) =
        fun y ↦ y 0 ^ 2 + 2 * (y 0 * y 1) + y 1 ^ 2 := funext fun y ↦ by ring
    rw [hexp,
      integral_add (f := fun y : Fin 2 → ℝ ↦ y 0 ^ 2 + 2 * (y 0 * y 1))
        (g := fun y : Fin 2 → ℝ ↦ y 1 ^ 2) (h0_sq_int.add h01_int) h1_sq_int,
      integral_add (f := fun y : Fin 2 → ℝ ↦ y 0 ^ 2)
        (g := fun y : Fin 2 → ℝ ↦ 2 * (y 0 * y 1)) h0_sq_int h01_int,
      integral_const_mul, h0_sq_eq, h01_eq, h1_sq_eq]
    norm_num
  have hcross_eq :
      ∫ p : (Fin 2 → ℝ) × Bool, 2 * ((p.1 0 + p.1 1) * boolSign p.2)
        ∂(π₂.prod boolCoinMeasure) = 0 := by
    rw [integral_const_mul, integral_prod_mul (fun y : Fin 2 → ℝ ↦ y 0 + y 1) boolSign,
      integral_boolSign, mul_zero, mul_zero]
  rw [zetaFullVar_def, variance_of_integral_eq_zero hm.aemeasurable h0_mean]
  have hexp : (fun p : (Fin 2 → ℝ) × Bool ↦ (pairSumKernel p.1 p.2) ^ 2) =
      fun p ↦ (p.1 0 + p.1 1) ^ 2 + 2 * ((p.1 0 + p.1 1) * boolSign p.2) +
        (boolSign p.2) ^ 2 := funext fun p ↦ by dsimp only [pairSumKernel]; ring
  rw [hexp,
    integral_add (f := fun p : (Fin 2 → ℝ) × Bool ↦
        (p.1 0 + p.1 1) ^ 2 + 2 * ((p.1 0 + p.1 1) * boolSign p.2))
      (g := fun p : (Fin 2 → ℝ) × Bool ↦ (boolSign p.2) ^ 2)
      (hsum_sq_prod.add hcross_int) hw_sq_int,
    integral_add (f := fun p : (Fin 2 → ℝ) × Bool ↦ (p.1 0 + p.1 1) ^ 2)
      (g := fun p : (Fin 2 → ℝ) × Bool ↦ 2 * ((p.1 0 + p.1 1) * boolSign p.2))
      hsum_sq_prod hcross_int,
    integral_prod_symm _ hsum_sq_prod]
  simp_rw [integral_const, probReal_univ, one_smul, boolSign_sq]
  rw [hsum_sq_eq, hcross_eq, integral_const, probReal_univ, one_smul]
  norm_num

/-- Joint non-vacuity witness showing that all hypotheses of `completeJkdVarEst_ratio_consistency`,
`completeJkVarEst_ratio_consistency`, `incomplJkdVarEst_ratio_consistency`,
`incomplJkVarEst_ratio_consistency`, and `tendsto_variance_genUStat_div` are simultaneously
satisfied by a non-degenerate Rademacher additive pair kernel with `Bool` auxiliary randomness
($s = 2$, $d = 1$, $p = 1/2$). -/
theorem exists_jackknife_consistency_joint_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n)) (μ : ℕ → Measure ℝ) (ν : ℕ → Measure Bool)
      (s d : ℕ → ℕ) (p : ℕ → unitInterval)
      (Z : ∀ n, Fin n → Ω n → ℝ) (W : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
      (ρ : ∀ n, (Fin (s n) ↪o Fin n) → Ω n → Bool)
      (h : ∀ n, (Fin (s n) → ℝ) → Bool → ℝ),
      (∀ n, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n)) ∧
      (∀ n, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n)) ∧
      (∀ n, 2 ≤ s n) ∧ (∀ n, 1 ≤ d n) ∧ (∀ᶠ n in atTop, s n + d n ≤ n) ∧
      Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, Measurable (Function.uncurry (h n))) ∧
      (∀ n w, IsSymmetricKernel (fun y ↦ h n y w)) ∧
      (∀ n, MemLp (Function.uncurry (h n)) 2 ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n))) ∧
      IsAsymptoticHajekDominance s μ ν h ∧
      IsRowLrCondition s μ ν h ∧
      IsAsymptoticallySufficientSampling s μ ν h
        (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)) ∧
      (∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C) ∧
      (∃ M : ℝ, ∀ᶠ n in atTop, |genKernelMean (μ n) (ν n) (s n) (h n)| ≤ M) ∧
      TendstoInProbAtTop P (fun n ω ↦
        completeJkdVarEst (s n) (d n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) /
          Var[fun ω' ↦ completeGenUStat (s n) n (h n)
            (fun i ↦ Z n i ω') (fun e ↦ W n e ω'); P n]) 1 ∧
      TendstoInProbAtTop P (fun n ω ↦
        jkdVarEst (s n) (d n) n (h n) (fun i ↦ Z n i ω) (fun e ↦ W n e ω) (fun e ↦ ρ n e ω) /
          Var[fun ω' ↦ genUStat (s n) n (h n)
            (fun i ↦ Z n i ω') (fun e ↦ W n e ω') (fun e ↦ ρ n e ω'); P n]) 1 := by
  let μ : ∀ _ : ℕ, Measure ℝ := fun _ ↦ rademacherMeasure
  let ν : ∀ _ : ℕ, Measure Bool := fun _ ↦ boolCoinMeasure
  let s : ℕ → ℕ := fun _ ↦ 2
  let d : ℕ → ℕ := fun _ ↦ 1
  let p : ℕ → unitInterval := fun _ ↦ ⟨1 / 2, by norm_num⟩
  let P_Z : ∀ n, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ ↦ μ n
  let P_W : ∀ n, Measure ((Fin 2 ↪o Fin n) → Bool) := fun n ↦ Measure.pi fun _ ↦ ν n
  let P_ρ : ∀ n, Measure ((Fin 2 ↪o Fin n) → Bool) :=
    fun n ↦ Measure.pi fun _ ↦ bernoulliMeasure true false (p n)
  let Ω : ℕ → Type := fun n ↦
    ((Fin n → ℝ) × ((Fin 2 ↪o Fin n) → Bool)) × ((Fin 2 ↪o Fin n) → Bool)
  let P : ∀ n, Measure (Ω n) := fun n ↦ ((P_Z n).prod (P_W n)).prod (P_ρ n)
  let Z : ∀ n, Fin n → Ω n → ℝ := fun _ i ω ↦ ω.1.1 i
  let W : ∀ n, (Fin 2 ↪o Fin n) → Ω n → Bool := fun _ e ω ↦ ω.1.2 e
  let ρ : ∀ n, (Fin 2 ↪o Fin n) → Ω n → Bool := fun _ e ω ↦ ω.2 e
  let h : ∀ n, (Fin (s n) → ℝ) → Bool → ℝ := fun _ ↦ pairSumKernel
  have hD : ∀ n, IsGenUStatDesign (P n) (μ n) (ν n) (s n) n (p n) (Z n) (W n) (ρ n) := fun n ↦ by
    have : IsProbabilityMeasure (μ n) := inferInstance
    have : IsProbabilityMeasure (ν n) := inferInstance
    have : IsProbabilityMeasure (bernoulliMeasure true false (p n)) := inferInstance
    have : IsProbabilityMeasure (P_Z n) := inferInstance
    have : IsProbabilityMeasure (P_W n) := inferInstance
    have : IsProbabilityMeasure (P_ρ n) := inferInstance
    have : IsProbabilityMeasure ((P_Z n).prod (P_W n)) := inferInstance
    have : IsProbabilityMeasure (P n) := inferInstance
    have mp_ZW : MeasurePreserving
        (Prod.fst : Ω n → (Fin n → ℝ) × ((Fin 2 ↪o Fin n) → Bool))
        (P n) ((P_Z n).prod (P_W n)) := measurePreserving_fst
    have mp_Z : MeasurePreserving (fun ω : Ω n ↦ ω.1.1) (P n) (P_Z n) :=
      (measurePreserving_fst (μ := P_Z n) (ν := P_W n)).comp mp_ZW
    have mp_W : MeasurePreserving (fun ω : Ω n ↦ ω.1.2) (P n) (P_W n) :=
      (measurePreserving_snd (μ := P_Z n) (ν := P_W n)).comp mp_ZW
    have mp_ρ : MeasurePreserving (Prod.snd : Ω n → (Fin 2 ↪o Fin n) → Bool) (P n) (P_ρ n) :=
      measurePreserving_snd
    have hLaw_Z : ∀ i, HasLaw (Z n i) (μ n) (P n) := fun i ↦
      ((measurePreserving_eval (fun _ ↦ μ n) i).comp mp_Z).hasLaw
    have hLaw_W : ∀ e, HasLaw (W n e) (ν n) (P n) := fun e ↦
      ((measurePreserving_eval (fun _ ↦ ν n) e).comp mp_W).hasLaw
    have hLaw_ρ : ∀ e, HasLaw (ρ n e) (bernoulliMeasure true false (p n)) (P n) := fun e ↦
      ((measurePreserving_eval (fun _ ↦ bernoulliMeasure true false (p n)) e).comp mp_ρ).hasLaw
    exact ⟨⟨inferInstance, inferInstance, inferInstance, hLaw_Z, hLaw_W,
      (iIndepFun_iff_hasLaw_pi_pi hLaw_Z).mpr mp_Z.hasLaw,
      (iIndepFun_iff_hasLaw_pi_pi hLaw_W).mpr mp_W.hasLaw,
      (indepFun_iff_hasLaw_prodMk_prod mp_Z.hasLaw mp_W.hasLaw).mpr mp_ZW.hasLaw⟩,
      hLaw_ρ, (iIndepFun_iff_hasLaw_pi_pi hLaw_ρ).mpr mp_ρ.hasLaw,
      (indepFun_iff_hasLaw_prodMk_prod mp_ZW.hasLaw mp_ρ.hasLaw).mpr HasLaw.id⟩
  have hDc : ∀ n, IsCompleteGenUStatDesign (P n) (μ n) (ν n) (s n) n (Z n) (W n) :=
    fun n ↦ (hD n).toIsCompleteGenUStatDesign
  have hs2 : ∀ n, 2 ≤ s n := fun _ ↦ le_rfl
  have hd1 : ∀ n, 1 ≤ d n := fun _ ↦ le_rfl
  have hsd : ∀ᶠ n in atTop, s n + d n ≤ n :=
    eventually_ge_atTop 3 |>.mono fun n hn ↦ by dsimp only [s, d]; omega
  have hsd_o : Tendsto (fun n : ℕ ↦ ((s n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have ht := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    simpa [s, d] using ht
  have hh_meas : ∀ n, Measurable (Function.uncurry (h n)) := fun _ ↦
    (((measurable_pi_apply 0).comp measurable_fst).add
      ((measurable_pi_apply 1).comp measurable_fst)).add
      ((measurable_of_finite boolSign).comp measurable_snd)
  have hh_sym : ∀ n w, IsSymmetricKernel (fun y ↦ h n y w) := fun n _ ↦
    isSymmetricKernel_iff.mpr fun e y ↦ by
      have h0_lt : (e 0).1 < 2 := (e 0).2
      have h1_lt : (e 1).1 < 2 := (e 1).2
      dsimp only [h, pairSumKernel, Function.comp_apply]
      have hne : e 0 ≠ e 1 := fun heq ↦ absurd (e.injective heq) Fin.zero_ne_one
      rcases (by omega : (e 0).1 = 0 ∨ (e 0).1 = 1) with h0 | h0 <;>
        rcases (by omega : (e 1).1 = 0 ∨ (e 1).1 = 1) with h1 | h1
      · exact absurd (Fin.ext (h0.trans h1.symm)) hne
      · rw [show e 0 = 0 from Fin.ext h0, show e 1 = 1 from Fin.ext h1]
      · rw [show e 0 = 1 from Fin.ext h0, show e 1 = 0 from Fin.ext h1, add_comm (y 1) (y 0)]
      · exact absurd (Fin.ext (h0.trans h1.symm)) hne
  have hh2 : ∀ n, MemLp (Function.uncurry (h n)) 2
      ((Measure.pi fun _ : Fin (s n) ↦ μ n).prod (ν n)) := fun _ ↦ memLp_pairSum
  have hζ₁_eq : ∀ n, hoeffdingProjVar (μ n) (ν n) (s n) (h n) 1 = 1 :=
    fun _ ↦ hoeffdingProjVar_one_pairSum_eq_one
  have hζ_full_eq : ∀ n, zetaFullVar (μ n) (ν n) (s n) (h n) = 3 :=
    fun _ ↦ zetaFullVar_pairSum_eq_three
  have hH : IsAsymptoticHajekDominance s μ ν h := by
    rw [isAsymptoticHajekDominance_iff]
    refine ⟨Eventually.of_forall fun _ ↦ by dsimp only [s]; omega, ?_,
      Eventually.of_forall fun n ↦ by rw [hζ₁_eq n]; norm_num, ?_⟩
    · simpa [s] using (tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    · refine ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        tendsto_natCast_atTop_atTop).congr (fun n ↦ ?_)
      rw [hζ_full_eq n, hζ₁_eq n]; dsimp only [s]; ring
  have hLr : IsRowLrCondition s μ ν h := by
    refine isRowLrCondition_of_standardized_moment_bound s μ ν h
      (η := 1) (C := 1) zero_lt_one (by norm_num)
      (Eventually.of_forall fun n ↦ by rw [hζ₁_eq n]; norm_num)
      (Eventually.of_forall fun n ↦ ?_)
      (Eventually.of_forall fun n ↦ ?_)
    · rw [hζ₁_eq n]
      have hfn : (fun z : ℝ ↦
          |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + (1 : ℝ)) /
            (1 : ℝ) ^ (1 + (1 : ℝ) / 2)) = fun z ↦ |z| ^ (3 : ℝ) := by
        ext z; dsimp only [μ, ν, s, h]; rw [hoeffdingKernel_one_pairSum]; norm_num
      rw [hfn]
      refine (integrable_const (1 : ℝ)).mono
        ((continuous_abs.measurable.pow_const (3 : ℝ)).aestronglyMeasurable)
        (rademacher_ae_abs_le_one.mono fun z hz ↦ ?_)
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), Real.norm_of_nonneg zero_le_one]
      exact Real.rpow_le_one (abs_nonneg _) hz (by norm_num)
    · rw [hζ₁_eq n]
      have hfn : (fun z : ℝ ↦
          |hoeffdingKernel (μ n) (ν n) (s n) (h n) 1 (fun _ ↦ z)| ^ (2 + (1 : ℝ)) /
            (1 : ℝ) ^ (1 + (1 : ℝ) / 2)) = fun z ↦ |z| ^ (3 : ℝ) := by
        ext z; dsimp only [μ, ν, s, h]; rw [hoeffdingKernel_one_pairSum]; norm_num
      rw [hfn, integral_rademacher_abs_cube]
  have hAS : IsAsymptoticallySufficientSampling s μ ν h
      (fun n ↦ (p n : ℝ) * (n.choose (s n) : ℝ)) := by
    rw [isAsymptoticallySufficientSampling_iff]
    refine ⟨Eventually.of_forall fun _ ↦ by dsimp only [s]; omega, ?_, ?_,
      Eventually.of_forall fun n ↦ by rw [hζ₁_eq n]; norm_num, ?_⟩
    · refine eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_
      have hch : 0 < (n.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hn)
      dsimp only [s, p]; positivity
    · refine Eventually.of_forall fun n ↦ ?_
      have hp1 : ((p n : ℝ) ≤ 1) := (p n).2.2
      calc (p n : ℝ) * (n.choose (s n) : ℝ) ≤ 1 * (n.choose (s n) : ℝ) :=
            mul_le_mul_of_nonneg_right hp1 (Nat.cast_nonneg _)
        _ = (n.choose (s n) : ℝ) := one_mul _
    · have htop : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) - 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      refine htop.congr' (eventually_ge_atTop 2 |>.mono fun n hn ↦ ?_)
      dsimp only
      rw [hζ₁_eq n]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hch2 : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have h1 : (n * (n - 1) / 2 : ℕ) * 2 = n * (n - 1) := by
          exact Nat.div_mul_cancel (Nat.even_mul_pred_self n).two_dvd
        have h1r : ((n * (n - 1) / 2 : ℕ) : ℝ) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
          have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring
          rw [← this]; exact_mod_cast h1
        linarith
      dsimp only [s, p]
      rw [hch2]
      field_simp [hn_pos.ne', hn1_pos.ne']
      norm_num
  have hζ_bdd : ∃ C : ℝ, ∀ᶠ n in atTop, zetaFullVar (μ n) (ν n) (s n) (h n) ≤ C :=
    ⟨3, Eventually.of_forall fun n ↦ (hζ_full_eq n).le⟩
  have hθ_bdd : ∃ M : ℝ, ∀ᶠ n in atTop, |genKernelMean (μ n) (ν n) (s n) (h n)| ≤ M :=
    ⟨0, Eventually.of_forall fun n ↦ by rw [genKernelMean_pairSum_eq_zero, abs_zero]⟩
  have hcompl := completeJkdVarEst_ratio_consistency P μ ν s d Z W h
    (Eventually.of_forall hDc) (Eventually.of_forall hs2) (Eventually.of_forall hd1) hsd hsd_o
    (Eventually.of_forall hh_meas) (Eventually.of_forall hh_sym) (Eventually.of_forall hh2) hH hLr
  have hincompl := incomplJkdVarEst_ratio_consistency P μ ν s d p Z W ρ h
    (Eventually.of_forall hD) (Eventually.of_forall hs2) (Eventually.of_forall hd1) hsd hsd_o
    (Eventually.of_forall hh_meas) (Eventually.of_forall hh_sym) (Eventually.of_forall hh2)
    hH hLr hAS hζ_bdd hθ_bdd
  exact ⟨Ω, fun _ ↦ inferInstance, P, μ, ν, s, d, p, Z, W, ρ, h, hD, hDc, hs2, hd1, hsd, hsd_o,
    hh_meas, hh_sym, hh2, hH, hLr, hAS, hζ_bdd, hθ_bdd, hcompl, hincompl⟩

end GenUStatJointWitness

section TdnnJointWitness

private lemma tdnn_iid_to_completeDesign {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} {μ : Measure α} (s n : ℕ) (Z : Fin n → Ω → α)
    (hP : IsProbabilityMeasure P) (hμ : IsProbabilityMeasure μ)
    (hLaw : ∀ i, HasLaw (Z i) μ P) (hIndep : iIndepFun Z P) :
    IsCompleteGenUStatDesign P μ (Measure.dirac ()) s n Z (fun _ _ ↦ ()) := by
  have hLaw_W : ∀ e : Fin s ↪o Fin n, HasLaw (fun _ : Ω ↦ ()) (Measure.dirac ()) P :=
    fun _ ↦ ⟨aemeasurable_const, Measure.map_const _ _ |>.trans (by simp)⟩
  have hIndep_W : iIndepFun (fun (_ : Fin s ↪o Fin n) (_ : Ω) ↦ ()) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    by_cases hmem : ∀ i ∈ S, () ∈ sets i
    · have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ ()) ⁻¹' sets i) = Set.univ := by
        ext ω; simpa only [mem_iInter, mem_preimage, mem_univ, iff_true] using hmem
      have hprod : (∏ i ∈ S, P ((fun _ : Ω ↦ ()) ⁻¹' sets i)) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hpre : ((fun _ : Ω ↦ ()) ⁻¹' sets i) = Set.univ := by ext ω; simp [hmem i hi]
        rw [hpre, measure_univ]
      rw [hinter, hprod, measure_univ]
    · push Not at hmem
      obtain ⟨i₀, hi₀, hi₀_not⟩ := hmem
      have hinter : (⋂ i ∈ S, (fun _ : Ω ↦ ()) ⁻¹' sets i) = ∅ := by
        ext ω; simp only [mem_iInter, mem_preimage, mem_empty_iff_false, iff_false, not_forall]
        exact ⟨i₀, hi₀, hi₀_not⟩
      have hzero : P ((fun _ : Ω ↦ ()) ⁻¹' sets i₀) = 0 := by
        have hpre : ((fun _ : Ω ↦ ()) ⁻¹' sets i₀) = ∅ := by ext ω; simp [hi₀_not]
        rw [hpre, measure_empty]
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ hzero]
  have hIndep_ZW : IndepFun (fun ω i ↦ Z i ω)
      (fun (_ : Ω) (_ : Fin s ↪o Fin n) ↦ ()) P :=
    indepFun_const_right (fun ω i ↦ Z i ω) (fun (_ : Fin s ↪o Fin n) ↦ ())
  exact ⟨hP, hμ, inferInstance, hLaw, hLaw_W, hIndep, hIndep_W, hIndep_ZW⟩

/-- Joint non-vacuity witness showing that all hypotheses of `tdnnEst_variance_pos_and_scale`,
`tdnnJkdVarEst_ratio_consistency`, and `tdnnJkVarEst_ratio_consistency` (as well as all design,
moment, and smoothness structures `IsNprModel`, `IsTdnnVarianceDesign`, `IsResponseMomentCondition`,
`IsTdnnCltSmoothness`, and `IsKernelOrderRatio`, together with i.i.d. data `(P, Z)`) are
simultaneously satisfied by a non-degenerate 1D design with $s_1(n) = \lfloor\sqrt{n}\rfloor + 1$,
$s_2(n) = 3(\lfloor\sqrt{n}\rfloor + 1)$, and $d_n = 1$. -/
theorem exists_tdnn_consistency_joint_witness :
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n))
      (P : ∀ n, Measure (Ω n))
      (φ : Measure (EuclideanSpace ℝ (Fin 1)))
      (f μ σSq : EuclideanSpace ℝ (Fin 1) → ℝ)
      (P_XY : Measure (EuclideanSpace ℝ (Fin 1) × ℝ))
      (s₁ s₂ d : ℕ → ℕ)
      (Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin 1) × ℝ)
      (x : EuclideanSpace ℝ (Fin 1)),
      IsNprModel φ f μ σSq P_XY ∧
      IsTdnnVarianceDesign φ f μ σSq ∧
      IsResponseMomentCondition φ P_XY ∧
      IsTdnnCltSmoothness φ f μ P_XY x ∧
      IsKernelOrderRatio s₁ s₂ ∧
      Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, 1 ≤ d n) ∧ (∀ᶠ n in atTop, s₂ n + d n ≤ n) ∧
      Tendsto (fun n : ℕ ↦ ((s₂ n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0) ∧
      (∀ n, IsProbabilityMeasure (P n)) ∧
      (∀ n i, HasLaw (Z n i) P_XY (P n)) ∧
      (∀ n, iIndepFun (Z n) (P n)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
        0 < Var[fun ω ↦ tdnnEst (k := 1) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω); P n] ∧
        Var[fun ω ↦ tdnnEst (k := 1) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω); P n] ≤
          C * ((s₂ n : ℝ) / (n : ℝ))) ∧
      TendstoInProbAtTop P (fun n ω ↦
        completeJkdVarEst (s₂ n) (d n) n (tdnnKernel (k := 1) (s₁ n) (s₂ n) x)
            (fun i ↦ Z n i ω) (fun _ ↦ ()) /
          Var[fun ω' ↦ tdnnEst (k := 1) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]) 1 ∧
      TendstoInProbAtTop P (fun n ω ↦
        jkVarEst (s₂ n) n (tdnnKernel (k := 1) (s₁ n) (s₂ n) x)
            (fun i ↦ Z n i ω) (fun _ ↦ ()) (fun _ ↦ true) /
          Var[fun ω' ↦ tdnnEst (k := 1) (s₁ n) (s₂ n) n x (fun i ↦ Z n i ω'); P n]) 1 := by
  obtain ⟨φ, f, μ, σSq, P_XY, x, hM, hD, hR, hS⟩ := exists_tdnnDesign_witness
  have := hM.prob_P_XY
  let s₁ : ℕ → ℕ := fun n ↦ Nat.sqrt n + 1
  let s₂ : ℕ → ℕ := fun n ↦ 3 * (Nat.sqrt n + 1)
  let d : ℕ → ℕ := fun _ ↦ 1
  let Ω : ℕ → Type := fun n ↦ Fin n → EuclideanSpace ℝ (Fin 1) × ℝ
  let P : ∀ n, Measure (Ω n) := fun n ↦ Measure.pi fun _ : Fin n ↦ P_XY
  let Z : ∀ n, Fin n → Ω n → EuclideanSpace ℝ (Fin 1) × ℝ := fun _ i ω ↦ ω i
  have hK : IsKernelOrderRatio s₁ s₂ := by
    refine ⟨fun _ ↦ by dsimp only [s₁]; omega, fun _ ↦ by dsimp only [s₁, s₂]; omega,
      ⟨1 / 3, by norm_num, by norm_num, fun n ↦ ?_⟩⟩
    have hpos : (0 : ℝ) < (Nat.sqrt n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hrat : (s₁ n : ℝ) / (s₂ n : ℝ) = 1 / 3 := by
      dsimp only [s₁, s₂]; push_cast; field_simp [hpos.ne']
    exact ⟨by rw [hrat], by rw [hrat]; norm_num⟩
  have hs₂_o : Tendsto (fun n : ℕ ↦ (s₂ n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    have hsqrt_tend : Tendsto (fun n : ℕ ↦ 3 * (Real.sqrt n + 1) / (n : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 3 / Real.sqrt n) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
      have h2 : Tendsto (fun n : ℕ ↦ (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h12 : Tendsto (fun n : ℕ ↦ 3 / Real.sqrt n + (3 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa only [add_zero] using h1.add h2
      refine h12.congr' (eventually_ge_atTop 1 |>.mono fun n hn1 ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
      have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
      nlinarith [hsq]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_tend
      (Eventually.of_forall fun _ ↦ by positivity) (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_)
    have hle : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      refine Real.le_sqrt_of_sq_le ?_
      have hnat : Nat.sqrt n ^ 2 ≤ n := Nat.sqrt_le' n
      have hnat_r : (Nat.sqrt n : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnat
      nlinarith
    dsimp only [s₂]; push_cast
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hd1 : ∀ n, 1 ≤ d n := fun _ ↦ le_rfl
  have hs₂d : ∀ᶠ n in atTop, s₂ n + d n ≤ n := by
    filter_upwards [eventually_ge_atTop 2,
      (Metric.tendsto_nhds.mp hs₂_o) (1 / 4) (by norm_num)] with n hn2 hlt
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have h4 : 4 * s₂ n ≤ n := by
      exact_mod_cast (by rw [div_lt_iff₀ hn_pos] at hlt; linarith : 4 * (s₂ n : ℝ) ≤ n)
    have hs2_pos : 1 ≤ s₂ n := by dsimp only [s₂]; omega
    dsimp only [d]; omega
  have hs₂d_o : Tendsto (fun n : ℕ ↦ ((s₂ n : ℝ) * (d n : ℝ)) / (n : ℝ)) atTop (𝓝 0) :=
    hs₂_o.congr fun n ↦ by simp [d]
  have hProb : ∀ n, IsProbabilityMeasure (P n) := fun n ↦ inferInstance
  have hLaw : ∀ n i, HasLaw (Z n i) P_XY (P n) := fun n i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ P_XY) i).hasLaw
  have hIndep : ∀ n, iIndepFun (Z n) (P n) := fun n ↦
    (iIndepFun_iff_hasLaw_pi_pi (hLaw n)).mpr HasLaw.id
  have hZ := fun n ↦ tdnn_iid_to_completeDesign (s₂ n) n (Z n) (hProb n)
    inferInstance (hLaw n) (hIndep n)
  have hscale := tdnnEst_variance_pos_and_scale P s₁ s₂ Z x hM hD hK hs₂_o
    (Eventually.of_forall hZ)
  have hjkd := tdnnJkdVarEst_ratio_consistency P s₁ s₂ d Z x hM hD hR hK hs₂_o
    (Eventually.of_forall hd1) hs₂d hs₂d_o (Eventually.of_forall hZ)
  have hjk := tdnnJkVarEst_ratio_consistency P s₁ s₂ Z x hM hD hR hK hs₂_o
    (Eventually.of_forall hZ)
  exact ⟨Ω, fun _ ↦ inferInstance, P, φ, f, μ, σSq, P_XY, s₁, s₂, d, Z, x,
    hM, hD, hR, hS, hK, hs₂_o, hd1, hs₂d, hs₂d_o, hProb, hLaw, hIndep, hscale, hjkd, hjk⟩

end TdnnJointWitness

end Papers.arxiv_2509_12356
