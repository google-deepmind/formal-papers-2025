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

public import Papers.arxiv_2509_12356.DNNFirstProjection
public import Papers.arxiv_2509_12356.GenUStatAssumptions
public import Papers.arxiv_2509_12356.DNNHajekDominance

import PaperLib.Probability.Copula.Measure
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Papers.arxiv_2509_12356.HoeffdingDecomp
import Papers.arxiv_2509_12356.HoeffdingVariance
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Single-Scale DNN First-Projection Bounds, Hájek Dominance, and $L^r$ Condition

Bounds on the first-order Hoeffding bias and projection variance (`lem:psi_s_1`), verification of
asymptotic Hájek dominance (`lem:dnn_hajek_input`), and verification of the row-wise $L^r$
square-LLN condition (`lem:dnn_row_Lr`) for the single-scale DNN kernel under standard Lean axioms.

## Source correspondence

From `arXiv:2509.12356` (`Parts/Supp_DNN_HajekDominance.tex`,
`Parts/Supp_TDNN_Expectations.tex`) under standard Lean axioms:

- Lemma 13: `abs_dnnFirstProjBias_le`, `integral_dnnFirstProjBias_sq_le`,
  `hoeffdingProjVar_one_dnnKernel_bounds`.
- Lemma 17: `dnn_hajek_dominance`.
- Lemma 18: `IsResponseMomentCondition.integral_mul_abs_err_rpow_le`,
  `dnn_row_Lr_moment_bound`, `dnn_row_Lr`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal unitInterval Topology

namespace Papers.arxiv_2509_12356

section FirstHoeffdingProjection

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma ae_injective_dist_pi (hM : IsNprModel φ f μ σSq P_XY) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ X' : Fin m → EuclideanSpace ℝ (Fin k) ∂(Measure.pi fun _ ↦ φ),
      Function.Injective (fun j ↦ dist x (X' j)) := by
  have := hM.prob_φ
  let π := Measure.pi fun _ : Fin m ↦ φ
  have hpair_null : ∀ {a b : Fin m}, a ≠ b →
      π {X' | dist x (X' a) = dist x (X' b)} = 0 := fun {a b} hab ↦ by
    have hpair : HasLaw (fun X' : Fin m → EuclideanSpace ℝ (Fin k) ↦ (X' a, X' b))
        (φ.prod φ) π :=
      (TauCeti.measurePreserving_eval_pair (fun _ : Fin m ↦ φ) hab).hasLaw
    have hdist : Measurable (dist x) := (continuous_const.dist continuous_id).measurable
    have hset : MeasurableSet {p : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) |
        dist x p.1 = dist x p.2} :=
      measurableSet_eq_fun (hdist.comp measurable_fst) (hdist.comp measurable_snd)
    rw [show {X' : Fin m → EuclideanSpace ℝ (Fin k) | dist x (X' a) = dist x (X' b)} =
        (fun X' ↦ (X' a, X' b)) ⁻¹' {p | dist x p.1 = dist x p.2} from rfl,
      ← Measure.map_apply₀ hpair.aemeasurable hset.nullMeasurableSet, hpair.map_eq]
    exact hM.prod_measure_dist_eq_zero x
  have hfin : ∀ a b : Fin m, ∀ᵐ X' ∂π, a ≠ b → dist x (X' a) ≠ dist x (X' b) := by
    intro a b
    by_cases hab : a = b
    · exact Eventually.of_forall fun _ h ↦ absurd hab h
    · rw [ae_iff]
      refine measure_mono_null (fun X' hX' ↦ ?_) (hpair_null hab)
      simp only [mem_ofPred_eq, not_forall, not_not] at hX'
      exact hX'.2
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hfin a)] with X' hX' a b heq
  by_contra hab
  exact hX' a b hab heq

private lemma abs_integral_nat_mul_dnnSelectorProfile_le
    (hM : IsNprModel φ f μ σSq P_XY) {M_mu : ℝ} (_hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ v ∈ Measure.support φ, |μ v| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    |(s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ| ≤ M_mu := by
  have := hM.prob_φ
  have h_int : Integrable (fun v ↦ μ v * ((s : ℝ) * dnnSelectorProfile φ s x v)) φ :=
    integrable_mul_dnnSelectorProfile hM x s hM.integrable_mu
  have hae : ∀ᵐ v ∂φ, |μ v * ((s : ℝ) * dnnSelectorProfile φ s x v)| ≤
      M_mu * ((s : ℝ) * dnnSelectorProfile φ s x v) := by
    filter_upwards [Measure.support_mem_ae (μ := φ)] with v hv
    have hq0 := (dnnSelectorProfile_nonneg_le_one φ s x v).1
    rw [abs_mul, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg s) hq0)]
    exact mul_le_mul_of_nonneg_right (hmu_bdd v hv) (mul_nonneg (Nat.cast_nonneg s) hq0)
  have h2_int : Integrable (fun v ↦ M_mu * ((s : ℝ) * dnnSelectorProfile φ s x v)) φ :=
    (integrable_mul_dnnSelectorProfile hM x s (integrable_const M_mu)).congr
      (Eventually.of_forall fun _ ↦ by ring)
  calc |(s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ|
      = |∫ v, μ v * ((s : ℝ) * dnnSelectorProfile φ s x v) ∂φ| := by
        rw [← integral_const_mul]
        congr 1; exact integral_congr_ae (Eventually.of_forall fun v ↦ by ring)
    _ ≤ ∫ v, |μ v * ((s : ℝ) * dnnSelectorProfile φ s x v)| ∂φ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v, M_mu * ((s : ℝ) * dnnSelectorProfile φ s x v) ∂φ :=
        integral_mono_ae h_int.abs h2_int hae
    _ = M_mu * ∫ v, (s : ℝ) * dnnSelectorProfile φ s x v ∂φ := integral_const_mul _ _
    _ = M_mu := by rw [integral_nat_mul_dnnSelectorProfile_eq_one hM x hs, mul_one]

private lemma ae_sphere_ne_pi (hM : IsNprModel φ f μ σSq P_XY) (m : ℕ)
    (x u : EuclideanSpace ℝ (Fin k)) :
    ∀ᵐ X' : Fin m → EuclideanSpace ℝ (Fin k) ∂(Measure.pi fun _ ↦ φ),
      ∀ j : Fin m, dist x (X' j) ≠ dist x u := by
  have := hM.prob_φ
  rw [ae_all_iff]; intro j
  have hnull : φ {v : EuclideanSpace ℝ (Fin k) | dist x v = dist x u} = 0 := by
    have heq : {v : EuclideanSpace ℝ (Fin k) | dist x v = dist x u} =
      Metric.sphere x (dist x u) := by
      ext v; rw [mem_ofPred_eq, Metric.mem_sphere, dist_comm]
    rw [heq]; exact hM.measure_sphere_eq_zero x (dist x u)
  have hae : ∀ᵐ v ∂φ, dist x v ≠ dist x u := by rw [ae_iff]; simpa only [not_not] using hnull
  exact (measurePreserving_eval (fun _ : Fin m ↦ φ) j).quasiMeasurePreserving.ae hae

private lemma ae_mem_support_pi (hM : IsNprModel φ f μ σSq P_XY) (m : ℕ) :
    ∀ᵐ X' : Fin m → EuclideanSpace ℝ (Fin k) ∂(Measure.pi fun _ ↦ φ),
      ∀ j : Fin m, X' j ∈ Measure.support φ := by
  have := hM.prob_φ
  rw [ae_all_iff]; intro j
  exact (measurePreserving_eval (fun _ : Fin m ↦ φ) j).quasiMeasurePreserving.ae
    Measure.support_mem_ae

/-- Uniform bound on the first-order Hoeffding bias on $\mathrm{supp}(\varphi)$:
$|b_s(u)| \le 2 M_\mu$. -/
theorem abs_dnnFirstProjBias_le (hM : IsNprModel φ f μ σSq P_XY)
    {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ v ∈ Measure.support φ, |μ v| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) (s : ℕ) {u : EuclideanSpace ℝ (Fin k)}
    (hu : u ∈ Measure.support φ) :
    |dnnFirstProjBias φ μ s x u| ≤ 2 * M_mu := by
  have := hM.prob_φ
  by_cases hs : 1 ≤ s
  · let π' : Measure (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) := Measure.pi fun _ ↦ φ
    let D_u : (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) →
        Fin s → EuclideanSpace ℝ (Fin k) × ℝ :=
      fun X' ↦ joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ)))
    let F : (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) → ℝ :=
      fun X' ↦ ∑ i : Fin s, dnnSelector x (D_u X') i * μ (D_u X' i).1
    have hF_split : ∀ X', F X' =
        dnnSelector x (D_u X') (Fin.castLE hs 0) * μ u +
          ∑ j : Fin (s - 1),
            dnnSelector x (D_u X') (Fin.cast (by omega) j.succ) * μ (X' j) := fun X' ↦ by
      let eFin : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
      dsimp only [F]
      rw [← eFin.sum_comp, Fin.sum_univ_succ]
      have he0 : eFin 0 = Fin.castLE hs 0 := Fin.ext rfl
      have hesucc : ∀ j : Fin (s - 1), eFin j.succ = Fin.cast (by omega) j.succ :=
        fun _ ↦ Fin.ext rfl
      rw [he0, show (D_u X' (Fin.castLE hs 0)).1 = u by simp [D_u, joinTuple_castAdd]]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hesucc, show Fin.cast (by omega) j.succ =
          Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 j) from Fin.ext (by simp; omega)]
      simp [D_u, joinTuple_natAdd]
    have h0_int : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
        dnnSelector x (D_u X') (Fin.castLE hs 0) * μ u) π' := by
      have hm : Measurable (fun X' ↦ dnnSelector x (D_u X') (Fin.castLE hs 0)) :=
        (measurable_dnnSelector x _).comp ((measurable_joinTuple hs).comp
          (measurable_const.prodMk (measurable_pi_iff.mpr fun r ↦
            (measurable_pi_apply r).prodMk measurable_const)))
      exact (integrable_const (|μ u|)).mono (hm.mul measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun X' ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dnnSelector_nonneg x _ _),
            Real.norm_of_nonneg (abs_nonneg _)]
          exact mul_le_of_le_one_left (abs_nonneg _) (dnnSelector_le_one x _ _))
    have hsum_int : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
        ∑ j : Fin (s - 1), dnnSelector x (D_u X') (Fin.cast (by omega) j.succ) * μ (X' j)) π' :=
      integrable_finset_sum_fun _ fun j _ ↦ integrable_joinTuple_mul_mu hM hs x u j
    have hF_int : Integrable F π' :=
      (h0_int.add hsum_int).congr (Eventually.of_forall fun X' ↦ (hF_split X').symm)
    have hm_eq : μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u =
      ∫ X', F X' ∂π' := by
      rw [show ∫ X', F X' ∂π' =
          ∫ X', dnnSelector x (D_u X') (Fin.castLE hs 0) * μ u ∂π' +
          ∫ X', ∑ j : Fin (s - 1),
            dnnSelector x (D_u X') (Fin.cast (by omega) j.succ) * μ (X' j) ∂π' from by
          rw [← integral_add h0_int hsum_int]
          exact integral_congr_ae (Eventually.of_forall hF_split)]
      rw [integral_mul_const, integral_dnnSelector_joinTuple_zero_eq_profile hM hs x u,
        dnnFirstProjTail_of_le φ μ hs, mul_comm (μ u)]
    have hae_F : ∀ᵐ X' ∂π', |F X'| ≤ M_mu := by
      filter_upwards [ae_injective_dist_pi hM (s - 1) x, ae_sphere_ne_pi hM (s - 1) x u,
        ae_mem_support_pi hM (s - 1)] with X' hinj hne hsupp
      have hinj_D : Function.Injective (fun i : Fin s ↦ dist x (D_u X' i).1) := by
        intro a b hab
        rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos <;>
          rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
        · exact Fin.ext (ha0.trans hb0.symm)
        · have ha_eq : a = Fin.castLE hs 0 := Fin.ext ha0
          have hb_eq : b = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨b.1 - 1, by omega⟩) :=
            Fin.ext (by simp; omega)
          rw [ha_eq, hb_eq] at hab
          simp only [D_u, joinTuple_castAdd, joinTuple_natAdd] at hab
          exact absurd hab.symm (hne _)
        · have ha_eq : a = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨a.1 - 1, by omega⟩) :=
            Fin.ext (by simp; omega)
          have hb_eq : b = Fin.castLE hs 0 := Fin.ext hb0
          rw [ha_eq, hb_eq] at hab
          simp only [D_u, joinTuple_castAdd, joinTuple_natAdd] at hab
          exact absurd hab (hne _)
        · have ha_eq : a = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨a.1 - 1, by omega⟩) :=
            Fin.ext (by simp; omega)
          have hb_eq : b = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨b.1 - 1, by omega⟩) :=
            Fin.ext (by simp; omega)
          rw [ha_eq, hb_eq] at hab
          simp only [D_u, joinTuple_natAdd] at hab
          have hfin := hinj hab
          have hval := congrArg Fin.val hfin
          exact Fin.ext (by dsimp only at hval; omega)
      have hsupp_D : ∀ i : Fin s, (D_u X' i).1 ∈ Measure.support φ := fun i ↦ by
        rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
        · rw [show i = Fin.castLE hs 0 from Fin.ext hi0]
          dsimp only [D_u]; rw [joinTuple_castAdd]; exact hu
        · rw [show i = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨i.1 - 1, by omega⟩)
            from Fin.ext (by simp; omega)]
          dsimp only [D_u]; rw [joinTuple_natAdd]; exact hsupp ⟨i.1 - 1, by omega⟩
      calc |F X'| ≤ ∑ i : Fin s, |dnnSelector x (D_u X') i * μ (D_u X' i).1| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s, dnnSelector x (D_u X') i * |μ (D_u X' i).1| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (dnnSelector_nonneg x _ i)]
        _ ≤ ∑ i : Fin s, dnnSelector x (D_u X') i * M_mu :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
              (hmu_bdd _ (hsupp_D i)) (dnnSelector_nonneg x _ i)
        _ = (∑ i : Fin s, dnnSelector x (D_u X') i) * M_mu := (Finset.sum_mul _ _ _).symm
        _ = M_mu := by rw [sum_dnnSelector_eq_one_of_injective hs x (D_u X') hinj_D, one_mul]
    have hm_abs : |μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u| ≤ M_mu := by
      rw [hm_eq]
      calc |∫ X', F X' ∂π'| ≤ ∫ X', |F X'| ∂π' := abs_integral_le_integral_abs
        _ ≤ ∫ _ : Fin (s - 1) → EuclideanSpace ℝ (Fin k), M_mu ∂π' :=
            integral_mono_ae hF_int.abs (integrable_const M_mu) hae_F
        _ = M_mu := by rw [integral_const, probReal_univ, one_smul]
    have hc_abs := abs_integral_nat_mul_dnnSelectorProfile_le hM hM_nn hmu_bdd x hs
    rw [dnnFirstProjBias_of_le φ μ hs]
    calc |μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u -
          (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ|
        ≤ |μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u| +
          |(s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ| := abs_sub _ _
      _ ≤ M_mu + M_mu := add_le_add hm_abs hc_abs
      _ = 2 * M_mu := (two_mul M_mu).symm
  · rw [dnnFirstProjBias_def]
    split_ifs
    simpa only [abs_zero] using mul_nonneg zero_le_two hM_nn

private lemma integral_dnnFirstProjBias_eq_zero (hM : IsNprModel φ f μ σSq P_XY)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    ∫ u, dnnFirstProjBias φ μ s x u ∂φ = 0 := by
  have := hM.prob_φ; have := hM.prob_P_XY
  have hk0 := integral_hoeffdingKernel_eq_zero P_XY (Measure.dirac ())
    ((memLp_dnnKernel hM x s).integrable one_le_two) 1
  have hmp1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1)
      (EuclideanSpace ℝ (Fin k) × ℝ)).symm P_XY
      (Measure.pi fun _ : Fin 1 ↦ P_XY) := (measurePreserving_funUnique P_XY (Fin 1)).symm
  have hk_int := (memLp_hoeffdingKernel P_XY (Measure.dirac ())
    ((measurable_dnnKernel x).comp measurable_fst) (memLp_dnnKernel hM x s) 1).integrable
    one_le_two
  have hP0 : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
      hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ∂P_XY = 0 := by
    rw [← hmp1.hasLaw.integral_comp hk_int.aestronglyMeasurable] at hk0
    exact hk0
  have hq_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1)) P_XY := by
    refine hM.integrable_err.bdd_mul (c := (1 : ℝ))
      ((measurable_dnnSelectorProfile φ s x).comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x z.1
    rw [Real.norm_of_nonneg hbd.1]; exact hbd.2
  have hq0 : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
      dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1) ∂P_XY = 0 :=
    hM.integral_mul_err_eq_zero (measurable_dnnSelectorProfile φ s x) ⟨1, fun u ↦ by
      have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
      rw [abs_of_nonneg hbd.1]; exact hbd.2⟩
  have hb_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      dnnFirstProjBias φ μ s x z.1) P_XY :=
    ((memLp_dnnFirstProjBias hM x s).comp_measurePreserving hM.measurePreserving_fst).integrable
      one_le_two
  have hsplit : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
      hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ∂P_XY =
      (∫ z, dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1) ∂P_XY) +
        ∫ z, dnnFirstProjBias φ μ s x z.1 ∂P_XY := by
    rw [← integral_add hq_int hb_int]
    exact integral_congr_ae (Eventually.of_forall fun z ↦
      hoeffdingKernel_one_dnnKernel_eq hM x hs z)
  have hphi : ∫ z : EuclideanSpace ℝ (Fin k) × ℝ, dnnFirstProjBias φ μ s x z.1 ∂P_XY =
      ∫ u, dnnFirstProjBias φ μ s x u ∂φ :=
    hM.measurePreserving_fst.hasLaw.integral_comp
      (measurable_dnnFirstProjBias φ hM.measurable_mu s x).aestronglyMeasurable
  linarith

/-- Sharp bias variance bound $\int b_s(u)^2\,\varphi(du) \le \frac{4 M_\mu^2}{2s - 1}$ for
$s \ge 1$. -/
theorem integral_dnnFirstProjBias_sq_le (hM : IsNprModel φ f μ σSq P_XY)
    {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    ∫ u, dnnFirstProjBias φ μ s x u ^ 2 ∂φ ≤ 4 * M_mu ^ 2 / ((2 * s - 1 : ℕ) : ℝ) := by
  have := hM.prob_φ
  have hb_int : Integrable (fun u ↦ dnnFirstProjBias φ μ s x u ^ 2) φ :=
    (memLp_dnnFirstProjBias hM x s).integrable_sq
  by_cases hs1 : s = 1
  · subst hs1
    have hae : ∀ᵐ u ∂φ, dnnFirstProjBias φ μ 1 x u ^ 2 ≤ 4 * M_mu ^ 2 := by
      filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu
      have h1 := abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x 1 hu
      calc dnnFirstProjBias φ μ 1 x u ^ 2 = |dnnFirstProjBias φ μ 1 x u| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M_mu) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * M_mu ^ 2 := by ring
    calc ∫ u, dnnFirstProjBias φ μ 1 x u ^ 2 ∂φ
        ≤ ∫ _, (4 * M_mu ^ 2 : ℝ) ∂φ := integral_mono_ae hb_int (integrable_const _) hae
      _ = 4 * M_mu ^ 2 / ((2 * 1 - 1 : ℕ) : ℝ) := by
          rw [integral_const, probReal_univ, one_smul]; norm_num
  · have hs2 : 2 ≤ s := by omega
    let π' : Measure (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) := Measure.pi fun _ ↦ φ
    let m : EuclideanSpace ℝ (Fin k) → ℝ :=
      fun u ↦ μ u * dnnSelectorProfile φ s x u + dnnFirstProjTail φ μ s x u
    let θ : ℝ := (s : ℝ) * ∫ v, μ v * dnnSelectorProfile φ s x v ∂φ
    let G : (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) → ℝ :=
      fun X' ↦ ∑ j : Fin (s - 1), dnnSelector x (fun r ↦ (X' r, (0 : ℝ))) j * μ (X' j)
    have hG_int : Integrable G π' := by
      refine integrable_finset_sum_fun _ fun j _ ↦ ?_
      have hμj : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦ μ (X' j)) π' :=
        (measurePreserving_eval (fun _ : Fin (s - 1) ↦ φ) j).integrable_comp_of_integrable
          hM.integrable_mu
      have hsel_m : Measurable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
          dnnSelector x (fun r ↦ (X' r, (0 : ℝ))) j) :=
        (measurable_dnnSelector x j).comp
          (measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply r).prodMk measurable_const)
      refine hμj.bdd_mul (c := (1 : ℝ)) hsel_m.aestronglyMeasurable
        (Eventually.of_forall fun X' ↦ ?_)
      rw [Real.norm_of_nonneg (dnnSelector_nonneg x _ j)]
      exact dnnSelector_le_one x _ j
    let c_s : ℝ := ∫ X', G X' ∂π'
    have hmc_eq : (fun u ↦ m u - c_s) = fun u ↦ dnnFirstProjBias φ μ s x u + (θ - c_s) :=
      funext fun u ↦ by rw [dnnFirstProjBias_of_le φ μ hs]; dsimp only [m, θ]; ring
    have hmc_lp : MemLp (fun u ↦ m u - c_s) 2 φ := by
      rw [hmc_eq]; exact (memLp_dnnFirstProjBias hM x s).add (memLp_const _)
    have hvar_le : ∫ u, dnnFirstProjBias φ μ s x u ^ 2 ∂φ ≤ ∫ u, (m u - c_s) ^ 2 ∂φ := by
      have hb_lp := memLp_dnnFirstProjBias hM x s
      have h1 := variance_of_integral_eq_zero hb_lp.aestronglyMeasurable.aemeasurable
        (integral_dnnFirstProjBias_eq_zero hM x hs)
      have h2 := variance_add_const hb_lp.aestronglyMeasurable (θ - c_s)
      have h3 := variance_eq_sub hmc_lp
      rw [← hmc_eq] at h2
      have h4 : Var[fun u ↦ m u - c_s; φ] ≤ ∫ u, (m u - c_s) ^ 2 ∂φ :=
        h3.trans_le (sub_le_self _ (sq_nonneg _))
      linarith
    have hpt_u : ∀ u ∈ Measure.support φ, |m u - c_s| ≤ 2 * M_mu * dnnSelectorProfile φ s x u := by
      intro u hu
      let D_u : (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) →
          Fin s → EuclideanSpace ℝ (Fin k) × ℝ :=
        fun X' ↦ joinTuple hs (fun _ ↦ (u, (0 : ℝ))) (fun r ↦ (X' r, (0 : ℝ)))
      let F : (Fin (s - 1) → EuclideanSpace ℝ (Fin k)) → ℝ :=
        fun X' ↦ ∑ i : Fin s, dnnSelector x (D_u X') i * μ (D_u X' i).1
      have hF_split : ∀ X', F X' =
          dnnSelector x (D_u X') (Fin.castLE hs 0) * μ u +
            ∑ j : Fin (s - 1),
              dnnSelector x (D_u X') (Fin.cast (by omega) j.succ) * μ (X' j) := fun X' ↦ by
        let eFin : Fin ((s - 1) + 1) ≃ Fin s := finCongr (by omega)
        dsimp only [F]
        rw [← eFin.sum_comp, Fin.sum_univ_succ]
        have he0 : eFin 0 = Fin.castLE hs 0 := Fin.ext rfl
        have hesucc : ∀ j : Fin (s - 1), eFin j.succ = Fin.cast (by omega) j.succ :=
          fun _ ↦ Fin.ext rfl
        rw [he0, show (D_u X' (Fin.castLE hs 0)).1 = u by simp [D_u, joinTuple_castAdd]]
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hesucc, show Fin.cast (by omega) j.succ =
            Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 j) from Fin.ext (by simp; omega)]
        simp [D_u, joinTuple_natAdd]
      have h0_int : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
          dnnSelector x (D_u X') (Fin.castLE hs 0) * μ u) π' := by
        have hm : Measurable (fun X' ↦ dnnSelector x (D_u X') (Fin.castLE hs 0)) :=
          (measurable_dnnSelector x _).comp ((measurable_joinTuple hs).comp
            (measurable_const.prodMk (measurable_pi_iff.mpr fun r ↦
              (measurable_pi_apply r).prodMk measurable_const)))
        exact (integrable_const (|μ u|)).mono (hm.mul measurable_const).aestronglyMeasurable
          (Eventually.of_forall fun X' ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (dnnSelector_nonneg x _ _),
              Real.norm_of_nonneg (abs_nonneg _)]
            exact mul_le_of_le_one_left (abs_nonneg _) (dnnSelector_le_one x _ _))
      have hsum_int : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
          ∑ j : Fin (s - 1),
            dnnSelector x (D_u X') (Fin.cast (by omega) j.succ) * μ (X' j)) π' :=
        integrable_finset_sum_fun _ fun j _ ↦ integrable_joinTuple_mul_mu hM hs x u j
      have hF_int : Integrable F π' :=
        (h0_int.add hsum_int).congr (Eventually.of_forall fun X' ↦ (hF_split X').symm)
      have hm_eq : m u = ∫ X', F X' ∂π' := by
        dsimp only [m]
        rw [show ∫ X', F X' ∂π' =
            ∫ X', dnnSelector x (D_u X') (Fin.castLE hs 0) * μ u ∂π' +
            ∫ X', ∑ j : Fin (s - 1),
              dnnSelector x (D_u X') (Fin.cast (by omega) j.succ) * μ (X' j) ∂π' from by
            rw [← integral_add h0_int hsum_int]
            exact integral_congr_ae (Eventually.of_forall hF_split)]
        rw [integral_mul_const, integral_dnnSelector_joinTuple_zero_eq_profile hM hs x u,
          dnnFirstProjTail_of_le φ μ hs, mul_comm (μ u)]
      have hae_diff : ∀ᵐ X' ∂π', |F X' - G X'| ≤ 2 * M_mu *
          dnnSelector x (D_u X') (Fin.castLE hs 0) := by
        filter_upwards [ae_injective_dist_pi hM (s - 1) x, ae_sphere_ne_pi hM (s - 1) x u,
          ae_mem_support_pi hM (s - 1)] with X' hinj hne hsupp
        by_cases hall : ∀ j : Fin (s - 1), dist x u < dist x (X' j)
        · have h_sel0 : dnnSelector x (D_u X') (Fin.castLE hs 0) = 1 := by
            rw [dnnSelector_joinTuple_zero_eq_prod_ite hs x u X']
            exact Finset.prod_eq_one fun r _ ↦ by simp [hall r]
          have hinj_D : Function.Injective (fun i : Fin s ↦ dist x (D_u X' i).1) := by
            intro a b hab
            rcases Nat.eq_zero_or_pos a.1 with ha0 | hapos <;>
              rcases Nat.eq_zero_or_pos b.1 with hb0 | hbpos
            · exact Fin.ext (ha0.trans hb0.symm)
            · rw [show a = Fin.castLE hs 0 from Fin.ext ha0,
                show b = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨b.1 - 1, by omega⟩)
                  from Fin.ext (by simp; omega)] at hab
              simp only [D_u, joinTuple_castAdd, joinTuple_natAdd] at hab
              exact absurd hab.symm (hne _)
            · rw [show a = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨a.1 - 1, by omega⟩)
                  from Fin.ext (by simp; omega),
                show b = Fin.castLE hs 0 from Fin.ext hb0] at hab
              simp only [D_u, joinTuple_castAdd, joinTuple_natAdd] at hab
              exact absurd hab (hne _)
            · rw [show a = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨a.1 - 1, by omega⟩)
                  from Fin.ext (by simp; omega),
                show b = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨b.1 - 1, by omega⟩)
                  from Fin.ext (by simp; omega)] at hab
              simp only [D_u, joinTuple_natAdd] at hab
              have hval := congrArg Fin.val (hinj hab)
              exact Fin.ext (by dsimp only at hval; omega)
          have hsupp_D : ∀ i : Fin s, (D_u X' i).1 ∈ Measure.support φ := fun i ↦ by
            rcases Nat.eq_zero_or_pos i.1 with hi0 | hipos
            · rw [show i = Fin.castLE hs 0 from Fin.ext hi0]
              dsimp only [D_u]; rw [joinTuple_castAdd]; exact hu
            · rw [show i = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 ⟨i.1 - 1, by omega⟩)
                from Fin.ext (by simp; omega)]
              dsimp only [D_u]; rw [joinTuple_natAdd]; exact hsupp ⟨i.1 - 1, by omega⟩
          have hF_abs : |F X'| ≤ M_mu := by
            calc |F X'| ≤ ∑ i : Fin s, dnnSelector x (D_u X') i * |μ (D_u X' i).1| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                    rw [abs_mul, abs_of_nonneg (dnnSelector_nonneg x _ i)])
              _ ≤ ∑ i : Fin s, dnnSelector x (D_u X') i * M_mu :=
                  Finset.sum_le_sum fun i _ ↦
                    mul_le_mul_of_nonneg_left (hmu_bdd _ (hsupp_D i)) (dnnSelector_nonneg x _ i)
              _ = M_mu := by
                  rw [← Finset.sum_mul, sum_dnnSelector_eq_one_of_injective hs x (D_u X') hinj_D,
                    one_mul]
          have hG_abs : |G X'| ≤ M_mu := by
            calc |G X'| ≤ ∑ j : Fin (s - 1),
                    dnnSelector x (fun r ↦ (X' r, (0 : ℝ))) j * |μ (X' j)| :=
                  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ by
                    rw [abs_mul, abs_of_nonneg (dnnSelector_nonneg x _ j)])
              _ ≤ ∑ j : Fin (s - 1), dnnSelector x (fun r ↦ (X' r, (0 : ℝ))) j * M_mu :=
                  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                    (hmu_bdd _ (hsupp j)) (dnnSelector_nonneg x _ j)
              _ = M_mu := by
                  rw [← Finset.sum_mul, sum_dnnSelector_eq_one_of_injective (by omega : 1 ≤ s - 1)
                    x (fun r ↦ (X' r, (0 : ℝ))) hinj, one_mul]
          rw [h_sel0, mul_one]
          exact (abs_sub _ _).trans (by linarith)
        · push Not at hall
          rcases hall with ⟨j₀, hj₀⟩
          have hj₀_lt : dist x (X' j₀) < dist x u := lt_of_le_of_ne hj₀ (hne j₀)
          have hne_fin : (Finset.univ : Finset (Fin (s - 1))).Nonempty :=
            ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          obtain ⟨jStar, _, hjStar⟩ := Finset.exists_min_image Finset.univ
            (fun j : Fin (s - 1) ↦ dist x (X' j)) hne_fin
          have hjStar_lt : ∀ j : Fin (s - 1), j ≠ jStar →
              dist x (X' jStar) < dist x (X' j) := fun j hj ↦
            lt_of_le_of_ne (hjStar j (Finset.mem_univ j)) fun hEq ↦ hj (hinj hEq).symm
          have hjStar_u : dist x (X' jStar) < dist x u :=
            (hjStar j₀ (Finset.mem_univ j₀)).trans_lt hj₀_lt
          have hG_eq : G X' = μ (X' jStar) := by
            have hsel_G : ∀ j : Fin (s - 1),
                dnnSelector x (fun r ↦ (X' r, (0 : ℝ))) j = if j = jStar then 1 else 0 := by
              intro j
              rw [dnnSelector_eq_ite_lt]
              by_cases hj : j = jStar
              · subst hj
                rw [ite_eq_left rfl, ite_eq_left fun r hr ↦ hjStar_lt r hr]
              · rw [ite_eq_right hj, ite_eq_right fun hcond ↦
                  absurd (hcond jStar (Ne.symm hj)) (lt_asymm (hjStar_lt j hj))]
            calc G X' = ∑ j : Fin (s - 1), (if j = jStar then μ (X' j) else 0) :=
                  Finset.sum_congr rfl fun j _ ↦ by
                    rw [hsel_G j]; split_ifs <;> simp
              _ = μ (X' jStar) := by
                  simpa only [Finset.mem_univ, ↓reduceIte] using
                    Finset.sum_ite_eq' Finset.univ jStar (fun j ↦ μ (X' j))
          let iStar : Fin s := Fin.cast (by omega) jStar.succ
          have hiStar_val : iStar.1 = jStar.1 + 1 := rfl
          have hiStar_fst : (D_u X' iStar).1 = X' jStar := by
            rw [show iStar = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 jStar)
              from Fin.ext (by simp [iStar]; omega)]
            simp [D_u, joinTuple_natAdd]
          have hiStar_lt : ∀ i' : Fin s, i' ≠ iStar →
              dist x (D_u X' iStar).1 < dist x (D_u X' i').1 := by
            intro i' hi'
            rw [hiStar_fst]
            rcases Nat.eq_zero_or_pos i'.1 with hi0 | hipos
            · rw [show i' = Fin.castLE hs 0 from Fin.ext hi0]
              dsimp only [D_u]; rw [joinTuple_castAdd]; exact hjStar_u
            · let r : Fin (s - 1) := ⟨i'.1 - 1, by omega⟩
              have hr_ne : r ≠ jStar := fun heq ↦ hi' (Fin.ext (by
                have hval := congrArg Fin.val heq
                dsimp only [r] at hval; omega))
              rw [show i' = Fin.cast (Nat.add_sub_cancel' hs) (Fin.natAdd 1 r)
                  from Fin.ext (by simp [r]; omega)]
              dsimp only [D_u]; rw [joinTuple_natAdd]
              exact hjStar_lt r hr_ne
          have hF_eq : F X' = μ (X' jStar) := by
            have hsel_F : ∀ i : Fin s,
                dnnSelector x (D_u X') i = if i = iStar then 1 else 0 := by
              intro i
              rw [dnnSelector_eq_ite_lt]
              by_cases hi : i = iStar
              · subst hi
                rw [ite_eq_left rfl, ite_eq_left hiStar_lt]
              · rw [ite_eq_right hi, ite_eq_right fun hcond ↦
                  absurd (hcond iStar (Ne.symm hi)) (lt_asymm (hiStar_lt i hi))]
            calc F X' = ∑ i : Fin s, (if i = iStar then μ (D_u X' i).1 else 0) :=
                  Finset.sum_congr rfl fun i _ ↦ by rw [hsel_F i]; split_ifs <;> simp
              _ = μ (D_u X' iStar).1 := by
                  simpa only [Finset.mem_univ, ↓reduceIte] using
                    Finset.sum_ite_eq' Finset.univ iStar (fun i ↦ μ (D_u X' i).1)
              _ = μ (X' jStar) := by rw [hiStar_fst]
          rw [hF_eq, hG_eq, sub_self, abs_zero]
          exact mul_nonneg (mul_nonneg zero_le_two hM_nn) (dnnSelector_nonneg x _ _)
      have hsel0_int : Integrable (fun X' : Fin (s - 1) → EuclideanSpace ℝ (Fin k) ↦
          2 * M_mu * dnnSelector x (D_u X') (Fin.castLE hs 0)) π' := by
        have hm : Measurable (fun X' ↦ dnnSelector x (D_u X') (Fin.castLE hs 0)) :=
          (measurable_dnnSelector x _).comp ((measurable_joinTuple hs).comp
            (measurable_const.prodMk (measurable_pi_iff.mpr fun r ↦
              (measurable_pi_apply r).prodMk measurable_const)))
        exact (integrable_const (2 * M_mu)).mono (hm.const_mul (2 * M_mu)).aestronglyMeasurable
          (Eventually.of_forall fun X' ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hM_nn),
              abs_of_nonneg (dnnSelector_nonneg x _ _),
              Real.norm_of_nonneg (mul_nonneg zero_le_two hM_nn)]
            exact mul_le_of_le_one_right (mul_nonneg zero_le_two hM_nn)
              (dnnSelector_le_one x _ _))
      calc |m u - c_s| = |∫ X', (F X' - G X') ∂π'| := by
            rw [hm_eq]; dsimp only [c_s]; rw [← integral_sub hF_int hG_int]
        _ ≤ ∫ X', |F X' - G X'| ∂π' := abs_integral_le_integral_abs
        _ ≤ ∫ X', 2 * M_mu * dnnSelector x (D_u X') (Fin.castLE hs 0) ∂π' :=
            integral_mono_ae (hF_int.sub hG_int).abs hsel0_int hae_diff
        _ = 2 * M_mu * dnnSelectorProfile φ s x u := by
            rw [integral_const_mul, integral_dnnSelector_joinTuple_zero_eq_profile hM hs x u]
    have hq2_int : Integrable (fun u ↦ 4 * M_mu ^ 2 * dnnSelectorProfile φ s x u ^ 2) φ := by
      have hm := ((measurable_dnnSelectorProfile φ s x).pow_const 2).const_mul (4 * M_mu ^ 2)
      refine (integrable_const (4 * M_mu ^ 2)).mono hm.aestronglyMeasurable
        (Eventually.of_forall fun u ↦ ?_)
      have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _)),
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hbd.1 hbd.2)
    have hsq_ae : ∀ᵐ u ∂φ, (m u - c_s) ^ 2 ≤ 4 * M_mu ^ 2 * dnnSelectorProfile φ s x u ^ 2 := by
      filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu
      calc (m u - c_s) ^ 2 = |m u - c_s| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * M_mu * dnnSelectorProfile φ s x u) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) (hpt_u u hu) 2
        _ = 4 * M_mu ^ 2 * dnnSelectorProfile φ s x u ^ 2 := by ring
    have hq2_val : ∫ u, dnnSelectorProfile φ s x u ^ 2 ∂φ = ((2 * s - 1 : ℕ) : ℝ)⁻¹ := by
      have hr := integral_dnnSelectorProfile_rpow hM x hs (a := 2) zero_lt_two
      have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * ((s - 1 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * s - 1 = 2 * (s - 1) + 1)
      rw [hcast]
      simpa only [Real.rpow_two] using hr
    calc ∫ u, dnnFirstProjBias φ μ s x u ^ 2 ∂φ
        ≤ ∫ u, (m u - c_s) ^ 2 ∂φ := hvar_le
      _ ≤ ∫ u, 4 * M_mu ^ 2 * dnnSelectorProfile φ s x u ^ 2 ∂φ :=
          integral_mono_ae hmc_lp.integrable_sq hq2_int hsq_ae
      _ = 4 * M_mu ^ 2 * ∫ u, dnnSelectorProfile φ s x u ^ 2 ∂φ := integral_const_mul _ _
      _ = 4 * M_mu ^ 2 / ((2 * s - 1 : ℕ) : ℝ) := by rw [hq2_val, div_eq_mul_inv]

/-- Two-sided $O(s^{-1})$ rate bounds on the first-order Hoeffding projection variance of
`dnnKernel`: $\underline{\sigma}_\varepsilon^2 / (2s - 1) \le \zeta_{s,\omega}^1(x) \le
(\overline{\sigma}_\varepsilon^2 + 4 M_\mu^2) / (2s - 1)$ for $s \ge 1$. -/
theorem hoeffdingProjVar_one_dnnKernel_bounds (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    (x : EuclideanSpace ℝ (Fin k)) {s : ℕ} (hs : 1 ≤ s) :
    hD.σSqLo / ((2 * s - 1 : ℕ) : ℝ) ≤
        hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1 ∧
      hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1 ≤
        (hD.σSqHi + 4 * M_mu ^ 2) / ((2 * s - 1 : ℕ) : ℝ) := by
  have := hM.prob_φ
  have hq2_int : Integrable (fun u ↦ dnnSelectorProfile φ s x u ^ 2) φ := by
    refine (integrable_const (1 : ℝ)).mono
      ((measurable_dnnSelectorProfile φ s x).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_one]
    exact pow_le_one₀ hbd.1 hbd.2
  have hqσ_int : Integrable (fun u ↦ dnnSelectorProfile φ s x u ^ 2 * σSq u) φ := by
    refine hM.integrable_σSq.bdd_mul (c := (1 : ℝ))
      ((measurable_dnnSelectorProfile φ s x).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ ?_)
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
    rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ hbd.1 hbd.2
  have hq2_val : ∫ u, dnnSelectorProfile φ s x u ^ 2 ∂φ = ((2 * s - 1 : ℕ) : ℝ)⁻¹ := by
    have hr := integral_dnnSelectorProfile_rpow hM x hs (a := 2) zero_lt_two
    have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * ((s - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * s - 1 = 2 * (s - 1) + 1)
    rw [hcast]
    simpa only [Real.rpow_two] using hr
  have hqσ_lo : hD.σSqLo / ((2 * s - 1 : ℕ) : ℝ) ≤
      ∫ u, dnnSelectorProfile φ s x u ^ 2 * σSq u ∂φ := by
    calc hD.σSqLo / ((2 * s - 1 : ℕ) : ℝ)
        = ∫ u, hD.σSqLo * dnnSelectorProfile φ s x u ^ 2 ∂φ := by
          rw [integral_const_mul, hq2_val, div_eq_mul_inv]
      _ ≤ ∫ u, dnnSelectorProfile φ s x u ^ 2 * σSq u ∂φ := by
          refine integral_mono_ae (hq2_int.const_mul _) hqσ_int ?_
          filter_upwards [hD.ae_mem_support] with u hu
          rw [mul_comm hD.σSqLo]
          exact mul_le_mul_of_nonneg_left (hD.σSq_bounds u hu).1 (sq_nonneg _)
  have hqσ_hi : ∫ u, dnnSelectorProfile φ s x u ^ 2 * σSq u ∂φ ≤
      hD.σSqHi / ((2 * s - 1 : ℕ) : ℝ) := by
    calc ∫ u, dnnSelectorProfile φ s x u ^ 2 * σSq u ∂φ
        ≤ ∫ u, hD.σSqHi * dnnSelectorProfile φ s x u ^ 2 ∂φ := by
          refine integral_mono_ae hqσ_int (hq2_int.const_mul _) ?_
          filter_upwards [hD.ae_mem_support] with u hu
          rw [mul_comm hD.σSqHi]
          exact mul_le_mul_of_nonneg_left (hD.σSq_bounds u hu).2 (sq_nonneg _)
      _ = hD.σSqHi / ((2 * s - 1 : ℕ) : ℝ) := by
          rw [integral_const_mul, hq2_val, div_eq_mul_inv]
  have hb_nn : 0 ≤ ∫ u, dnnFirstProjBias φ μ s x u ^ 2 ∂φ := integral_nonneg fun _ ↦ sq_nonneg _
  have hb_hi := integral_dnnFirstProjBias_sq_le hM hM_nn hmu_bdd x hs
  rw [hoeffdingProjVar_one_dnnKernel_eq hM x hs]
  refine ⟨by linarith, ?_⟩
  calc (∫ u, dnnSelectorProfile φ s x u ^ 2 * σSq u ∂φ) +
        ∫ u, dnnFirstProjBias φ μ s x u ^ 2 ∂φ
      ≤ hD.σSqHi / ((2 * s - 1 : ℕ) : ℝ) + 4 * M_mu ^ 2 / ((2 * s - 1 : ℕ) : ℝ) :=
        add_le_add hqσ_hi hb_hi
    _ = (hD.σSqHi + 4 * M_mu ^ 2) / ((2 * s - 1 : ℕ) : ℝ) := (add_div _ _ _).symm

end FirstHoeffdingProjection

/-! ### 3. Asymptotic Hájek Dominance for Single-Scale DNN (`lem:dnn_hajek_input`) -/

section DnnHajekDominance

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

/-- Verification of `IsAsymptoticHajekDominance` for the single-scale DNN kernel
(`lem:dnn_hajek_input`). -/
theorem dnn_hajek_dominance (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) (x : EuclideanSpace ℝ (Fin k)) (s : ℕ → ℕ)
    (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    IsAsymptoticHajekDominance s (fun _ ↦ P_XY) (fun _ ↦ Measure.dirac ())
      (fun _ ↦ dnnKernel x) := by
  obtain ⟨M_mu, hM_nn, hmu_bdd⟩ := hD.abs_mu_le_bound
  have hζ₁_pos : ∀ᶠ n in atTop,
      0 < hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1 := by
    filter_upwards [hs1] with n hsn
    have hden_pos : (0 : ℝ) < ((2 * s n - 1 : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos hD.hσSq_lo hden_pos)
      (hoeffdingProjVar_one_dnnKernel_bounds hM hD hM_nn hmu_bdd x hsn).1
  rw [isAsymptoticHajekDominance_iff]
  refine ⟨hs1, hs_o, hζ₁_pos, ?_⟩
  let C : ℝ := (M_mu ^ 2 + hD.σSqHi) / (hD.σSqLo / 2) + 1
  have hC_tend : Tendsto (fun n : ℕ ↦ ((s n : ℝ) / (n : ℝ)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul] using hs_o.mul_const C
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC_tend
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hs1, hζ₁_pos] with n hsn hζn
  have hs_pos : (0 : ℝ) < (s n : ℝ) := Nat.cast_pos.mpr hsn
  have hden_pos : (0 : ℝ) < ((2 * s n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_le : ((2 * s n - 1 : ℕ) : ℝ) ≤ 2 * (s n : ℝ) := by
    exact_mod_cast (by omega : 2 * s n - 1 ≤ 2 * s n)
  have hs_div_ge : (1 : ℝ) / 2 ≤ (s n : ℝ) / ((2 * s n - 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ zero_lt_two hden_pos]; linarith
  have hsζ_lo : hD.σSqLo / 2 ≤
      (s n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1 := by
    have hlo := (hoeffdingProjVar_one_dnnKernel_bounds hM hD hM_nn hmu_bdd x hsn).1
    calc hD.σSqLo / 2 = hD.σSqLo * (1 / 2) := by ring
      _ ≤ hD.σSqLo * ((s n : ℝ) / ((2 * s n - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hs_div_ge hD.hσSq_lo.le
      _ = (s n : ℝ) * (hD.σSqLo / ((2 * s n - 1 : ℕ) : ℝ)) := by ring
      _ ≤ (s n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1 :=
          mul_le_mul_of_nonneg_left hlo hs_pos.le
  have hfull_nn : 0 ≤ zetaFullVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) := by
    rw [zetaFullVar_def]; exact variance_nonneg _ _
  have hfull_le := zetaFullVar_dnnKernel_le hM hD hM_nn hmu_bdd x hsn
  have hratio_nn : 0 ≤ zetaFullVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) /
      ((s n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1) :=
    div_nonneg hfull_nn (mul_pos hs_pos hζn).le
  have hratio_le : zetaFullVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) /
      ((s n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1) ≤
      (M_mu ^ 2 + hD.σSqHi) / (hD.σSqLo / 2) :=
    div_le_div₀ (hfull_nn.trans hfull_le) hfull_le (div_pos hD.hσSq_lo zero_lt_two) hsζ_lo
  have hbr_abs : |zetaFullVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) /
      ((s n : ℝ) * hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1) - 1| ≤ C := by
    rw [abs_le]
    dsimp only [C]
    refine ⟨by linarith, by linarith⟩
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))]
  exact mul_le_mul_of_nonneg_left hbr_abs (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end DnnHajekDominance

/-! ### 4. Row-wise $L^r$ Square-LLN Condition for Single-Scale DNN (`lem:dnn_row_Lr`) -/

section DnnRowLr

variable {k : ℕ} {φ : Measure (EuclideanSpace ℝ (Fin k))}
  {f μ σSq : EuclideanSpace ℝ (Fin k) → ℝ}
  {P_XY : Measure (EuclideanSpace ℝ (Fin k) × ℝ)}

private lemma rpow_le_one_add_rpow {y q p : ℝ} (hy : 0 ≤ y) (hq0 : 0 ≤ q) (hqp : q ≤ p) :
    y ^ q ≤ 1 + y ^ p := by
  rcases le_or_gt y 1 with hy1 | hy1
  · calc y ^ q ≤ 1 ^ q := Real.rpow_le_rpow hy hy1 hq0
      _ = 1 := Real.one_rpow q
      _ ≤ 1 + y ^ p := le_add_of_nonneg_right (Real.rpow_nonneg hy p)
  · calc y ^ q ≤ y ^ p := Real.rpow_le_rpow_of_exponent_le hy1.le hqp
      _ ≤ 1 + y ^ p := le_add_of_nonneg_left zero_le_one

private lemma abs_add_rpow_le {a b q : ℝ} (hq : 0 ≤ q) :
    |a + b| ^ q ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) := by
  let m := max |a| |b|
  have hm0 : 0 ≤ m := le_trans (abs_nonneg a) (le_max_left _ _)
  have hab : |a + b| ≤ 2 * m := by
    calc |a + b| ≤ |a| + |b| := abs_add_le a b
      _ ≤ m + m := add_le_add (le_max_left _ _) (le_max_right _ _)
      _ = 2 * m := (two_mul m).symm
  have hm_pow : m ^ q ≤ |a| ^ q + |b| ^ q := by
    dsimp only [m]
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg a) q)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg b) q)
  calc |a + b| ^ q ≤ (2 * m) ^ q := Real.rpow_le_rpow (abs_nonneg _) hab hq
    _ = (2 : ℝ) ^ q * m ^ q := Real.mul_rpow zero_le_two hm0
    _ ≤ (2 : ℝ) ^ q * (|a| ^ q + |b| ^ q) :=
        mul_le_mul_of_nonneg_left hm_pow (Real.rpow_nonneg zero_le_two q)

/-- Integrability of `g z.1 * |z.2 - μ z.1| ^ q` under `IsResponseMomentCondition`. -/
theorem IsResponseMomentCondition.integrable_mul_abs_err_rpow
    (hR : IsResponseMomentCondition φ P_XY) (hM : IsNprModel φ f μ σSq P_XY)
    {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_bdd : ∃ B, ∀ u, g u ≤ B)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 2 + hR.η) :
    Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * |z.2 - μ z.1| ^ q) P_XY := by
  have := hM.prob_φ; have := hM.prob_P_XY
  rcases hg_bdd with ⟨B, hB⟩
  have hg_abs_bdd : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ, |g z.1| ≤ B := fun z ↦ by
    rw [abs_of_nonneg (hg_nonneg z.1)]; exact hB z.1
  have hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * |z.2| ^ q) P_XY := by
    have hpow : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |z.2| ^ q) P_XY := by
      refine ((integrable_const 1).add hR.integrable_abs_Y_pow).mono
        (((continuous_abs.measurable.comp measurable_snd).pow_const q).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) _),
        Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg z.2) _))]
      exact rpow_le_one_add_rpow (abs_nonneg _) hq0 hq
    refine hpow.bdd_mul (c := B) (hg_meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; exact hg_abs_bdd z
  have hconst_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * M_mu ^ q) P_XY := by
    refine (integrable_const (M_mu ^ q)).bdd_mul (c := B)
      (hg_meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; exact hg_abs_bdd z
  have hae_supp : ∀ᵐ z ∂P_XY, z.1 ∈ Measure.support φ :=
    hM.measurePreserving_fst.quasiMeasurePreserving.ae Measure.support_mem_ae
  have htri_ae : ∀ᵐ z ∂P_XY,
      g z.1 * |z.2 - μ z.1| ^ q ≤ (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) := by
    filter_upwards [hae_supp] with z hz
    have htri : |z.2 - μ z.1| ^ q ≤ (2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q) :=
      calc |z.2 - μ z.1| ^ q = |z.2 + (-μ z.1)| ^ q := by ring_nf
        _ ≤ (2 : ℝ) ^ q * (|z.2| ^ q + |-μ z.1| ^ q) := abs_add_rpow_le hq0
        _ = (2 : ℝ) ^ q * (|z.2| ^ q + |μ z.1| ^ q) := by rw [abs_neg]
        _ ≤ (2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q) :=
            mul_le_mul_of_nonneg_left (add_le_add_right
              (Real.rpow_le_rpow (abs_nonneg _) (hmu_bdd z.1 hz) hq0) _)
              (Real.rpow_nonneg zero_le_two _)
    calc g z.1 * |z.2 - μ z.1| ^ q ≤ g z.1 * ((2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q)) :=
          mul_le_mul_of_nonneg_left htri (hg_nonneg z.1)
      _ = (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) := by ring
  refine ((hY_int.add hconst_int).const_mul ((2 : ℝ) ^ q)).mono
    (((hg_meas.comp measurable_fst).mul ((continuous_abs.measurable.comp
      (measurable_snd.sub
        (hM.measurable_mu.comp measurable_fst))).pow_const q)).aestronglyMeasurable)
    ?_
  filter_upwards [htri_ae] with z hz
  dsimp only [Pi.add_apply]
  rw [Real.norm_of_nonneg (mul_nonneg (hg_nonneg z.1) (Real.rpow_nonneg (abs_nonneg _) _)),
    Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (mul_nonneg (hg_nonneg z.1) (Real.rpow_nonneg (abs_nonneg _) _))
        (mul_nonneg (hg_nonneg z.1) (Real.rpow_nonneg hM_nn _))))]
  exact hz

/-- Weighted conditional $(2 + \eta)$-moment envelope on regression errors. -/
theorem IsResponseMomentCondition.integral_mul_abs_err_rpow_le
    (hR : IsResponseMomentCondition φ P_XY) (hM : IsNprModel φ f μ σSq P_XY)
    {M_mu : ℝ} (hM_nn : 0 ≤ M_mu)
    (hmu_bdd : ∀ u ∈ Measure.support φ, |μ u| ≤ M_mu)
    {g : EuclideanSpace ℝ (Fin k) → ℝ} (hg_meas : Measurable g)
    (hg_nonneg : ∀ u, 0 ≤ g u) (hg_bdd : ∃ B, ∀ u, g u ≤ B)
    {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 2 + hR.η) :
    ∫ z, g z.1 * |z.2 - μ z.1| ^ q ∂P_XY ≤
      (2 : ℝ) ^ q * (1 + hR.cY + M_mu ^ q) * ∫ u, g u ∂φ := by
  have := hM.prob_φ; have := hM.prob_P_XY
  rcases hg_bdd with ⟨B, hB⟩
  have hg_abs_bdd : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ, |g z.1| ≤ B := fun z ↦ by
    rw [abs_of_nonneg (hg_nonneg z.1)]; exact hB z.1
  have herr_int := hR.integrable_mul_abs_err_rpow hM hM_nn hmu_bdd hg_meas hg_nonneg ⟨B, hB⟩ hq0 hq
  have hY_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ g z.1 * |z.2| ^ q) P_XY := by
    have hpow : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦ |z.2| ^ q) P_XY := by
      refine ((integrable_const 1).add hR.integrable_abs_Y_pow).mono
        (((continuous_abs.measurable.comp measurable_snd).pow_const q).aestronglyMeasurable)
        (Eventually.of_forall fun z ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg z.2) _),
        Real.norm_of_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (abs_nonneg z.2) _))]
      exact rpow_le_one_add_rpow (abs_nonneg _) hq0 hq
    refine hpow.bdd_mul (c := B) (hg_meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; exact hg_abs_bdd z
  have hconst_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      g z.1 * M_mu ^ q) P_XY := by
    refine (integrable_const (M_mu ^ q)).bdd_mul (c := B)
      (hg_meas.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs]; exact hg_abs_bdd z
  have hae_supp : ∀ᵐ z ∂P_XY, z.1 ∈ Measure.support φ :=
    hM.measurePreserving_fst.quasiMeasurePreserving.ae Measure.support_mem_ae
  have htri_ae : ∀ᵐ z ∂P_XY,
      g z.1 * |z.2 - μ z.1| ^ q ≤ (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) := by
    filter_upwards [hae_supp] with z hz
    have htri : |z.2 - μ z.1| ^ q ≤ (2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q) :=
      calc |z.2 - μ z.1| ^ q = |z.2 + (-μ z.1)| ^ q := by ring_nf
        _ ≤ (2 : ℝ) ^ q * (|z.2| ^ q + |-μ z.1| ^ q) := abs_add_rpow_le hq0
        _ = (2 : ℝ) ^ q * (|z.2| ^ q + |μ z.1| ^ q) := by rw [abs_neg]
        _ ≤ (2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q) :=
            mul_le_mul_of_nonneg_left (add_le_add_right
              (Real.rpow_le_rpow (abs_nonneg _) (hmu_bdd z.1 hz) hq0) _)
              (Real.rpow_nonneg zero_le_two _)
    calc g z.1 * |z.2 - μ z.1| ^ q ≤ g z.1 * ((2 : ℝ) ^ q * (|z.2| ^ q + M_mu ^ q)) :=
          mul_le_mul_of_nonneg_left htri (hg_nonneg z.1)
      _ = (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) := by ring
  have hY_le := hR.integral_mul_abs_Y_rpow_le hM.fst_eq hg_meas hg_nonneg ⟨B, hB⟩ hq0 hq
  have hg_fst_eq : ∫ z, g z.1 ∂P_XY = ∫ u, g u ∂φ :=
    hM.measurePreserving_fst.hasLaw.integral_comp hg_meas.aestronglyMeasurable
  calc ∫ z, g z.1 * |z.2 - μ z.1| ^ q ∂P_XY
      ≤ ∫ z, (2 : ℝ) ^ q * (g z.1 * |z.2| ^ q + g z.1 * M_mu ^ q) ∂P_XY :=
        integral_mono_ae herr_int ((hY_int.add hconst_int).const_mul _) htri_ae
    _ = (2 : ℝ) ^ q * (∫ z, g z.1 * |z.2| ^ q ∂P_XY + M_mu ^ q * ∫ z, g z.1 ∂P_XY) := by
        rw [integral_const_mul, integral_add hY_int hconst_int, integral_mul_const,
          mul_comm _ (M_mu ^ q)]
    _ ≤ (2 : ℝ) ^ q * ((1 + hR.cY) * ∫ u, g u ∂φ + M_mu ^ q * ∫ u, g u ∂φ) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rw [hg_fst_eq]; exact add_le_add_left hY_le _
    _ = (2 : ℝ) ^ q * (1 + hR.cY + M_mu ^ q) * ∫ u, g u ∂φ := by ring

/-- Quantitative $L^{r_\eta}$ moment bound from `lem:dnn_row_Lr`:
$\mathbb{E}[(h_s^{(1)}(x; Z_1)^2 / \zeta_s^1(x))^{r_\eta}] \lesssim s^{r_\eta - 1}$ for
$r_\eta = 1 + \frac{1}{2}\min\{\eta, 2\}$. -/
theorem dnn_row_Lr_moment_bound (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) (hR : IsResponseMomentCondition φ P_XY)
    (x : EuclideanSpace ℝ (Fin k)) :
    ∃ C : ℝ, 0 < C ∧ ∀ {s : ℕ}, 1 ≤ s →
      let r : ℝ := 1 + min hR.η 2 / 2
      Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
        (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1) ^ r) P_XY ∧
      ∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
        (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2 /
          hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1) ^ r ∂P_XY ≤
        C * (s : ℝ) ^ (r - 1) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  obtain ⟨M_mu, hM_nn, hmu_bdd⟩ := hD.abs_mu_le_bound
  let r : ℝ := 1 + min hR.η 2 / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith [lt_min hR.hη zero_lt_two]
  have h2r_le : 2 * r ≤ 2 + hR.η := by dsimp only [r]; linarith [min_le_left hR.η 2]
  have h2r_pos : 0 < 2 * r := by linarith
  have h2r_sub : 0 < 2 * r - 2 := by linarith
  have hae_supp : ∀ᵐ z ∂P_XY, z.1 ∈ Measure.support φ :=
    hM.measurePreserving_fst.quasiMeasurePreserving.ae Measure.support_mem_ae
  let C_all : ℝ := (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
    (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / hD.σSqLo ^ r * (2 : ℝ) ^ (r - 1)
  have hC_pos : 0 < C_all := by
    have h1 : 0 < 1 + hR.cY + M_mu ^ (2 * r) := by
      have := hR.hCY; positivity
    have h2 : 0 ≤ (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) := by positivity
    have h3 : 0 < (2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
        (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) :=
      add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h1) h2
    have h4 : 0 < hD.σSqLo ^ r := Real.rpow_pos_of_pos hD.hσSq_lo r
    exact mul_pos (div_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) h3) h4)
      (Real.rpow_pos_of_pos zero_lt_two _)
  refine ⟨C_all, hC_pos, fun {s} hs ↦ ?_⟩
  have hden_pos : (0 : ℝ) < ((2 * s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hζs : 0 < hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1 :=
    lt_of_lt_of_le (div_pos hD.hσSq_lo hden_pos)
      (hoeffdingProjVar_one_dnnKernel_bounds hM hD hM_nn hmu_bdd x hs).1
  let ζ₁ : ℝ := hoeffdingProjVar P_XY (Measure.dirac ()) s (dnnKernel x) 1
  let g : EuclideanSpace ℝ (Fin k) → ℝ := fun u ↦ dnnSelectorProfile φ s x u ^ (2 * r)
  have hg_meas : Measurable g := (measurable_dnnSelectorProfile φ s x).pow_const (2 * r)
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦
    Real.rpow_nonneg (dnnSelectorProfile_nonneg_le_one φ s x u).1 _
  have hg_bdd : ∃ B, ∀ u, g u ≤ B := ⟨1, fun u ↦ by
    have hbd := dnnSelectorProfile_nonneg_le_one φ s x u
    exact Real.rpow_le_one hbd.1 hbd.2 h2r_pos.le⟩
  have herr_int := hR.integrable_mul_abs_err_rpow hM hM_nn hmu_bdd hg_meas hg_nn hg_bdd
    h2r_pos.le h2r_le
  have herr_le := hR.integral_mul_abs_err_rpow_le hM hM_nn hmu_bdd hg_meas hg_nn hg_bdd
    h2r_pos.le h2r_le
  let b := dnnFirstProjBias φ μ s x
  have hb_meas : Measurable b := measurable_dnnFirstProjBias φ hM.measurable_mu s x
  have hb_rpow_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      |b z.1| ^ (2 * r)) P_XY := by
    refine (integrable_const ((2 * M_mu) ^ (2 * r))).mono
      (((continuous_abs.measurable.comp (hb_meas.comp measurable_fst)).pow_const
        (2 * r)).aestronglyMeasurable) ?_
    filter_upwards [hae_supp] with z hz
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _)]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x s hz)
      h2r_pos.le
  have hk_meas : Measurable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)) :=
    (measurable_hoeffdingKernel P_XY (Measure.dirac ())
      ((measurable_dnnKernel x).comp measurable_fst) 1).comp
      (measurable_pi_iff.mpr fun _ ↦ measurable_id)
  have hr_rew : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r =
        |hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z)| ^ (2 * r) /
          ζ₁ ^ r := fun z ↦ by
    rw [Real.div_rpow (sq_nonneg _) hζs.le, ← sq_abs, ← Real.rpow_two,
      ← Real.rpow_mul (abs_nonneg _), mul_comm 2 r]
  have hpt_le : ∀ z : EuclideanSpace ℝ (Fin k) × ℝ,
      (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2 / ζ₁) ^ r ≤
        ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
          (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r)) := fun z ↦ by
    rw [hr_rew z, hoeffdingKernel_one_dnnKernel_eq hM x hs z, div_eq_mul_inv]
    have htri := abs_add_rpow_le (a := dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1))
      (b := b z.1) h2r_pos.le
    have hq_nn := (dnnSelectorProfile_nonneg_le_one φ s x z.1).1
    rw [abs_mul, abs_of_nonneg hq_nn, Real.mul_rpow hq_nn (abs_nonneg _)] at htri
    calc |dnnSelectorProfile φ s x z.1 * (z.2 - μ z.1) + b z.1| ^ (2 * r) * (ζ₁ ^ r)⁻¹
        ≤ ((2 : ℝ) ^ (2 * r) * (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r))) *
            (ζ₁ ^ r)⁻¹ :=
          mul_le_mul_of_nonneg_right htri (inv_nonneg.mpr (Real.rpow_nonneg hζs.le _))
      _ = ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r)) := by ring
  have hdom_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
        (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r))) P_XY :=
    (herr_int.add hb_rpow_int).const_mul _
  have hk_r_int : Integrable (fun z : EuclideanSpace ℝ (Fin k) × ℝ ↦
      (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1 (fun _ ↦ z) ^ 2 /
        ζ₁) ^ r) P_XY := by
    refine hdom_int.mono
      ((((hk_meas.pow_const 2).div_const ζ₁).pow_const r).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg (sq_nonneg _) hζs.le) _),
      Real.norm_of_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg zero_le_two _)
        (Real.rpow_nonneg hζs.le _)) (add_nonneg (mul_nonneg (hg_nn z.1)
        (Real.rpow_nonneg (abs_nonneg _) _)) (Real.rpow_nonneg (abs_nonneg _) _)))]
    exact hpt_le z
  have hq_int_le : ∫ u, g u ∂φ ≤ ((2 * s - 1 : ℕ) : ℝ)⁻¹ := by
    rw [show ∫ u, g u ∂φ = (2 * r * ((s - 1 : ℕ) : ℝ) + 1)⁻¹ from
      integral_dnnSelectorProfile_rpow hM x hs h2r_pos]
    have hcast : ((2 * s - 1 : ℕ) : ℝ) = 2 * ((s - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (by omega : 2 * s - 1 = 2 * (s - 1) + 1)
    have hpos : (0 : ℝ) < ((2 * s - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hcast] at hpos ⊢
    exact inv_anti₀ hpos (by nlinarith [Nat.cast_nonneg (α := ℝ) (s - 1)])
  have herr_num_le : ∫ z, g z.1 * |z.2 - μ z.1| ^ (2 * r) ∂P_XY ≤
      (2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) / ((2 * s - 1 : ℕ) : ℝ) := by
    have hC_nn : 0 ≤ (2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) :=
      mul_nonneg (Real.rpow_nonneg zero_le_two _)
        (add_nonneg (add_nonneg zero_le_one hR.hCY) (Real.rpow_nonneg hM_nn _))
    exact herr_le.trans ((mul_le_mul_of_nonneg_left hq_int_le hC_nn).trans_eq
      (div_eq_mul_inv _ _).symm)
  have hb_rpow_le : ∫ z, |b z.1| ^ (2 * r) ∂P_XY ≤
      (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) / ((2 * s - 1 : ℕ) : ℝ) := by
    have hpush : ∫ z, |b z.1| ^ (2 * r) ∂P_XY = ∫ u, |b u| ^ (2 * r) ∂φ :=
      hM.measurePreserving_fst.hasLaw.integral_comp
        ((continuous_abs.measurable.comp hb_meas).pow_const (2 * r)).aestronglyMeasurable
    have hb_phi_int : Integrable (fun u ↦ |b u| ^ (2 * r)) φ := by
      refine (integrable_const ((2 * M_mu) ^ (2 * r))).mono
        (((continuous_abs.measurable.comp hb_meas).pow_const (2 * r)).aestronglyMeasurable) ?_
      filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
        Real.norm_of_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x s hu)
        h2r_pos.le
    have hb_dom : ∀ᵐ u ∂φ, |b u| ^ (2 * r) ≤ (2 * M_mu) ^ (2 * r - 2) * b u ^ 2 := by
      filter_upwards [Measure.support_mem_ae (μ := φ)] with u hu
      have hsplit : |b u| ^ (2 * r) = |b u| ^ (2 * r - 2) * b u ^ 2 := by
        rcases eq_or_lt_of_le (abs_nonneg (b u)) with h0 | hpos
        · rw [← h0, Real.zero_rpow h2r_pos.ne', Real.zero_rpow h2r_sub.ne', zero_mul]
        · rw [← sq_abs (b u), ← Real.rpow_two |b u|, ← Real.rpow_add hpos]
          congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) (abs_dnnFirstProjBias_le hM hM_nn hmu_bdd x s hu)
          h2r_sub.le)
        (sq_nonneg _)
    have hb2_int : Integrable (fun u ↦ (2 * M_mu) ^ (2 * r - 2) * b u ^ 2) φ :=
      (memLp_dnnFirstProjBias hM x s).integrable_sq.const_mul _
    calc ∫ z, |b z.1| ^ (2 * r) ∂P_XY = ∫ u, |b u| ^ (2 * r) ∂φ := hpush
      _ ≤ ∫ u, (2 * M_mu) ^ (2 * r - 2) * b u ^ 2 ∂φ :=
          integral_mono_ae hb_phi_int hb2_int hb_dom
      _ = (2 * M_mu) ^ (2 * r - 2) * ∫ u, b u ^ 2 ∂φ := integral_const_mul _ _
      _ ≤ (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2 / ((2 * s - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_dnnFirstProjBias_sq_le hM hM_nn hmu_bdd x hs)
            (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _)
      _ = (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) / ((2 * s - 1 : ℕ) : ℝ) := by ring
  have hden_rpow_pos : (0 : ℝ) < ((2 * s - 1 : ℕ) : ℝ) ^ r :=
    Real.rpow_pos_of_pos hden_pos r
  have hζ_rpow_lo : hD.σSqLo ^ r / ((2 * s - 1 : ℕ) : ℝ) ^ r ≤ ζ₁ ^ r := by
    rw [← Real.div_rpow hD.hσSq_lo.le hden_pos.le]
    exact Real.rpow_le_rpow (div_nonneg hD.hσSq_lo.le hden_pos.le)
      (hoeffdingProjVar_one_dnnKernel_bounds hM hD hM_nn hmu_bdd x hs).1 (by linarith)
  have hnum_sum_nn : 0 ≤ (2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
      (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2) :=
    add_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
      (add_nonneg (add_nonneg zero_le_one hR.hCY) (Real.rpow_nonneg hM_nn _)))
      (mul_nonneg (Real.rpow_nonneg (mul_nonneg zero_le_two hM_nn) _) (by positivity))
  have hC_num_nn : 0 ≤ (2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
      (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) :=
    mul_nonneg (Real.rpow_nonneg zero_le_two _) hnum_sum_nn
  have hint_le : ∫ z, (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1
        (fun _ ↦ z) ^ 2 / ζ₁) ^ r ∂P_XY ≤
      ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
        (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / ((2 * s - 1 : ℕ) : ℝ)) /
        (hD.σSqLo ^ r / ((2 * s - 1 : ℕ) : ℝ) ^ r) := by
    calc ∫ z, (hoeffdingKernel P_XY (Measure.dirac ()) s (dnnKernel x) 1
          (fun _ ↦ z) ^ 2 / ζ₁) ^ r ∂P_XY
        ≤ ∫ z, ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            (g z.1 * |z.2 - μ z.1| ^ (2 * r) + |b z.1| ^ (2 * r)) ∂P_XY :=
          integral_mono hk_r_int hdom_int hpt_le
      _ = ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            ((∫ z, g z.1 * |z.2 - μ z.1| ^ (2 * r) ∂P_XY) +
              ∫ z, |b z.1| ^ (2 * r) ∂P_XY) := by
          rw [integral_const_mul, integral_add herr_int hb_rpow_int]
      _ ≤ ((2 : ℝ) ^ (2 * r) / ζ₁ ^ r) *
            (((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
              (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / ((2 * s - 1 : ℕ) : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Real.rpow_nonneg zero_le_two _)
            (Real.rpow_nonneg hζs.le _))
          exact (add_le_add herr_num_le hb_rpow_le).trans_eq (add_div _ _ _).symm
      _ = ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
            (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / ((2 * s - 1 : ℕ) : ℝ)) / ζ₁ ^ r := by
          ring
      _ ≤ ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
            (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / ((2 * s - 1 : ℕ) : ℝ)) /
            (hD.σSqLo ^ r / ((2 * s - 1 : ℕ) : ℝ) ^ r) :=
          div_le_div_of_nonneg_left (div_nonneg hC_num_nn hden_pos.le)
            (div_pos (Real.rpow_pos_of_pos hD.hσSq_lo r) hden_rpow_pos) hζ_rpow_lo
  have hpow_eq : ((2 * s - 1 : ℕ) : ℝ) ^ r / ((2 * s - 1 : ℕ) : ℝ) =
      ((2 * s - 1 : ℕ) : ℝ) ^ (r - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hden_pos, sub_eq_add_neg]
  have hden_le : ((2 * s - 1 : ℕ) : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) * (s : ℝ) ^ (r - 1) := by
    have hcast : ((2 * s - 1 : ℕ) : ℝ) ≤ 2 * (s : ℝ) := by
      exact_mod_cast (by omega : 2 * s - 1 ≤ 2 * s)
    calc ((2 * s - 1 : ℕ) : ℝ) ^ (r - 1) ≤ (2 * (s : ℝ)) ^ (r - 1) :=
          Real.rpow_le_rpow hden_pos.le hcast (sub_pos.mpr hr1).le
      _ = (2 : ℝ) ^ (r - 1) * (s : ℝ) ^ (r - 1) :=
          Real.mul_rpow zero_le_two (Nat.cast_nonneg _)
  refine ⟨hk_r_int, hint_le.trans ?_⟩
  have hdiv_rw : ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
        (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / ((2 * s - 1 : ℕ) : ℝ)) /
        (hD.σSqLo ^ r / ((2 * s - 1 : ℕ) : ℝ) ^ r) =
      ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
        (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / hD.σSqLo ^ r) *
        (((2 * s - 1 : ℕ) : ℝ) ^ r / ((2 * s - 1 : ℕ) : ℝ)) := by
    field_simp [hden_pos.ne', (Real.rpow_pos_of_pos hD.hσSq_lo r).ne']
  rw [hdiv_rw, hpow_eq]
  calc ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
          (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / hD.σSqLo ^ r) *
          ((2 * s - 1 : ℕ) : ℝ) ^ (r - 1)
      ≤ ((2 : ℝ) ^ (2 * r) * ((2 : ℝ) ^ (2 * r) * (1 + hR.cY + M_mu ^ (2 * r)) +
            (2 * M_mu) ^ (2 * r - 2) * (4 * M_mu ^ 2)) / hD.σSqLo ^ r) *
          ((2 : ℝ) ^ (r - 1) * (s : ℝ) ^ (r - 1)) :=
        mul_le_mul_of_nonneg_left hden_le
          (div_nonneg hC_num_nn (Real.rpow_nonneg hD.hσSq_lo.le r))
    _ = C_all * (s : ℝ) ^ (r - 1) := by dsimp only [C_all]; ring

/-- Verification of the row-wise $L^r$ square-LLN condition (`lem:dnn_row_Lr`) for the
single-scale DNN kernel. -/
theorem dnn_row_Lr (hM : IsNprModel φ f μ σSq P_XY)
    (hD : IsTdnnVarianceDesign φ f μ σSq) (hR : IsResponseMomentCondition φ P_XY)
    (x : EuclideanSpace ℝ (Fin k)) (s : ℕ → ℕ) (hs1 : ∀ᶠ n in atTop, 1 ≤ s n)
    (hs_o : Tendsto (fun n : ℕ ↦ (s n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    IsRowLrCondition s (fun _ ↦ P_XY) (fun _ ↦ Measure.dirac ())
      (fun _ ↦ dnnKernel x) := by
  have := hM.prob_φ; have := hM.prob_P_XY
  obtain ⟨M_mu, hM_nn, hmu_bdd⟩ := hD.abs_mu_le_bound
  obtain ⟨C_all, _, hbound⟩ := dnn_row_Lr_moment_bound hM hD hR x
  have hζ₁_pos : ∀ᶠ n in atTop,
      0 < hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1 := by
    filter_upwards [hs1] with n hsn
    have hden_pos : (0 : ℝ) < ((2 * s n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact lt_of_lt_of_le (div_pos hD.hσSq_lo hden_pos)
      (hoeffdingProjVar_one_dnnKernel_bounds hM hD hM_nn hmu_bdd x hsn).1
  let r : ℝ := 1 + min hR.η 2 / 2
  have hr1 : 1 < r := by dsimp only [r]; linarith [lt_min hR.hη zero_lt_two]
  have hr2 : r ≤ 2 := by dsimp only [r]; linarith [min_le_right hR.η 2]
  have htop_tend : Tendsto (fun n : ℕ ↦ C_all * ((s n : ℝ) / (n : ℝ)) ^ (r - 1)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun n : ℕ ↦ ((s n : ℝ) / (n : ℝ)) ^ (r - 1)) atTop (𝓝 0) := by
      simpa only [Real.zero_rpow (sub_pos.mpr hr1).ne'] using
        hs_o.rpow_const (Or.inr (sub_pos.mpr hr1).le)
    simpa only [mul_zero] using hrpow.const_mul C_all
  rw [isRowLrCondition_iff]
  refine ⟨hζ₁_pos, r, hr1, hr2, hs1.mono fun _ hsn ↦ (hbound hsn).1, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop_tend ?_ ?_
  · filter_upwards [hζ₁_pos] with n hζn
    exact div_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (div_nonneg (sq_nonneg _) hζn.le) _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_ge_atTop 1, hs1] with n hn1 hsn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_rpow_pos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := Real.rpow_pos_of_pos hn_pos _
    calc (∫ z : EuclideanSpace ℝ (Fin k) × ℝ,
          (hoeffdingKernel P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1 (fun _ ↦ z) ^ 2 /
            hoeffdingProjVar P_XY (Measure.dirac ()) (s n) (dnnKernel x) 1) ^ r ∂P_XY) /
          (n : ℝ) ^ (r - 1)
        ≤ (C_all * (s n : ℝ) ^ (r - 1)) / (n : ℝ) ^ (r - 1) :=
          div_le_div_of_nonneg_right (hbound hsn).2 hn_rpow_pos.le
      _ = C_all * ((s n : ℝ) / (n : ℝ)) ^ (r - 1) := by
          rw [Real.div_rpow (Nat.cast_nonneg _) hn_pos.le]; ring

end DnnRowLr

end Papers.arxiv_2509_12356
