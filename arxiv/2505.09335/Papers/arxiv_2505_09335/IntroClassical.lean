module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Huabing Li, "Boundedness and
   norm of certain p-adic Hardy-Littlewood-Pólya-type operators", arXiv:2505.09335 (v7),
   https://arxiv.org/abs/2505.09335. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.Data.PNat.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.IntegralOperator.WeightedSchur
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Classical Continuous and Discrete Hardy-Littlewood-Pólya Operators

This file formalizes the two classical background Hardy-Littlewood-Pólya (HLP) theorems from
Section 1 of Jianjun Jin and Huabing Li, *Boundedness and norm of certain $p$-adic
Hardy-Littlewood-Pólya-type operators* (`arXiv:2505.09335v7`, `HLP-p-adic.tex:89-127`):

1. **Continuous HLP operator** `hlpRealOp` on $L^q(\mathbb{R}_+)$ ($q > 1$):
   `(hlpRealOp f y) = ∫ x in Set.Ioi (0 : ℝ), f x / max x y` is bounded on
   `L^q(volume.restrict (Set.Ioi 0))` with sharp operator norm `q + q'`, where `q'` is the
   Hölder conjugate exponent (`1 / q + 1 / q' = 1`). The upper bound is deduced from the weighted
   Schur test `MeasureTheory.eLpNorm_integral_mul_le_weighted` using power weights
   `x ^ (-1 / (q * q'))` and scaling `x = y * t`; the sharp lower bound uses power-cutoff
   extremals `x ↦ 1_{(1, ∞)}(x) x ^ (-1 / q - ε)` as `ε → 0⁺`.
2. **Discrete HLP operator** `hlpSeqOp` on $\ell^q(\mathbb{N}_+)$ ($q > 1$):
   `(hlpSeqOp a n) = ∑' m : ℕ+, a m / max m n` is bounded on `ℓ^q(ℕ+)` with sharp operator
   norm `q + q'`. Both the upper bound (via step functions constant on `(m - 1, m]`) and the
   sharp lower bound (via comparison on `[m, m + 1]` with the continuous power extremals) reduce
   directly to the continuous HLP estimate.

## Main declarations

* `Papers.arxiv_2505_09335.hlpRealOp`, `IsHlpRealBounded`, `hlpRealOpNorm`: continuous HLP
  operator, $L^q(\mathbb{R}_+)$ boundedness predicate, and operator norm.
* `Papers.arxiv_2505_09335.hlpReal_norm_le`, `hlpReal_bilinear_le`,
  `hlpReal_bounded_and_norm`: continuous HLP inequality, bilinear form, and sharp norm `q + q'`.
* `Papers.arxiv_2505_09335.hlpSeqOp`, `IsHlpSeqBounded`, `hlpSeqOpNorm`: discrete HLP
  operator on `ℕ+ → ℝ`, $\ell^q$ boundedness predicate, and operator norm.
* `Papers.arxiv_2505_09335.hlpSeq_norm_le`, `hlpSeq_bounded_and_norm`: discrete HLP
  inequality and sharp norm `q + q'`.

## Source correspondence

* `HLP-p-adic.tex` (Section 1, lines 89-127):
  - Eq. (1.1) (`HLP-p-adic.tex:95-98`): `hlpReal_bilinear_le`.
  - Eq. (1.2) (`HLP-p-adic.tex:100-104`): `hlpReal_norm_le`.
  - Theorem 1.1 (`HLP-p-adic.tex:111-116`): `hlpReal_bounded_and_norm`.
  - Theorem 1.2 (`HLP-p-adic.tex:122-127`): `hlpSeq_bounded_and_norm` (the source prints
    $\|\mathcal{H}\|_{l^p \rightarrow l^p}$ in place of $l^q \rightarrow l^q$).
-/

public section

noncomputable section

open MeasureTheory Set Filter Real Function
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2505_09335

section ContinuousHLPDefs

/-- The classical continuous Hardy-Littlewood-Pólya integral operator on `(0, ∞)`:
`hlpRealOp f y = ∫ x in Set.Ioi (0 : ℝ), f x / max x y`. -/
@[expose] def hlpRealOp (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), f x / max x y

/-- Definitional unfolding lemma for `hlpRealOp`. -/
theorem hlpRealOp_def (f : ℝ → ℝ) (y : ℝ) :
    hlpRealOp f y = ∫ x in Set.Ioi (0 : ℝ), f x / max x y :=
  rfl

@[simp]
theorem hlpRealOp_zero (y : ℝ) : hlpRealOp 0 y = 0 := by
  simp [hlpRealOp]

@[simp]
theorem hlpRealOp_neg (f : ℝ → ℝ) (y : ℝ) : hlpRealOp (-f) y = -hlpRealOp f y := by
  simp [hlpRealOp, neg_div, integral_neg]

@[simp]
theorem hlpRealOp_smul (c : ℝ) (f : ℝ → ℝ) (y : ℝ) :
    hlpRealOp (fun x ↦ c * f x) y = c * hlpRealOp f y := by
  simp [hlpRealOp, mul_div_assoc, integral_const_mul]

/-- Positivity of `hlpRealOp` on functions nonnegative on `(0, ∞)`. -/
theorem hlpRealOp_nonneg {f : ℝ → ℝ} (hf : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ f x) {y : ℝ} :
    0 ≤ hlpRealOp f y := by
  refine setIntegral_nonneg measurableSet_Ioi fun x hx ↦ ?_
  exact div_nonneg (hf x hx) (le_max_of_le_left (mem_Ioi.mp hx).le)

/-- Boundedness of the continuous Hardy-Littlewood-Pólya operator `hlpRealOp` on `L^q(Ioi 0)`:
every `f ∈ L^q(Ioi 0)` has `x ↦ f x / max x y` integrable on `(0, ∞)` for a.e. `y > 0` and
`hlpRealOp f ∈ L^q(Ioi 0)`, with a uniform operator norm bound `C ≥ 0`. -/
@[expose] def IsHlpRealBounded (q : ℝ) : Prop :=
  (∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
    (∀ᵐ y ∂volume.restrict (Set.Ioi (0 : ℝ)),
      IntegrableOn (fun x ↦ f x / max x y) (Set.Ioi (0 : ℝ))) ∧
    MemLp (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) ∧
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
      eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))

/-- Definitional characterization of `IsHlpRealBounded`. -/
theorem isHlpRealBounded_def (q : ℝ) :
    IsHlpRealBounded q ↔
      (∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
        (∀ᵐ y ∂volume.restrict (Set.Ioi (0 : ℝ)),
          IntegrableOn (fun x ↦ f x / max x y) (Set.Ioi (0 : ℝ))) ∧
        MemLp (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
          eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
            ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  Iff.rfl

/-- Operator norm of `hlpRealOp` on `L^q(Ioi 0)`, defined as the infimum of all nonnegative
constants `C` satisfying `‖hlpRealOp f‖_q ≤ C ‖f‖_q` for every `f ∈ L^q(Ioi 0)`. -/
@[expose] def hlpRealOpNorm (q : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧
    ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
      eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))}

/-- Definitional unfolding lemma for `hlpRealOpNorm`. -/
theorem hlpRealOpNorm_def (q : ℝ) :
    hlpRealOpNorm q = sInf {C : ℝ | 0 ≤ C ∧
      ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
        eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
          ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))} :=
  rfl

end ContinuousHLPDefs

section ContinuousHLPLemmas

private theorem kernel_base_integrableOn {r : ℝ} (hr1 : -1 < r) (hr2 : r < 0) :
    IntegrableOn (fun t : ℝ ↦ (max t 1)⁻¹ * t ^ r) (Set.Ioi 0) := by
  have h_Ioc : IntegrableOn (fun t : ℝ ↦ (max t 1)⁻¹ * t ^ r) (Set.Ioc 0 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ t ^ r) (Set.Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hr1)
    exact hpow.congr_fun (fun t ht ↦ by simp [max_eq_right ht.2]) measurableSet_Ioc
  have h_Ioi : IntegrableOn (fun t : ℝ ↦ (max t 1)⁻¹ * t ^ r) (Set.Ioi 1) := by
    have hpow : IntegrableOn (fun t : ℝ ↦ t ^ (r - 1)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hpow.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [max_eq_left ht.le, ← rpow_neg_one, ← rpow_add ht0, add_comm (-1 : ℝ) r, sub_eq_add_neg]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact h_Ioc.union h_Ioi

private theorem kernel_base_integral {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q') :
    ∫ t in Set.Ioi (0 : ℝ), (max t 1)⁻¹ * t ^ (-1 / q) = q + q' := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hr1 : -1 < -1 / q := by rw [neg_div, neg_lt_neg_iff, div_lt_one hq0]; exact hq
  have hr2 : -1 / q < 0 := by rw [neg_div, neg_lt_zero]; exact one_div_pos.2 hq0
  have hbase := kernel_base_integrableOn hr1 hr2
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
    Set.disjoint_iff.2 fun _ ⟨ht1, ht2⟩ ↦ not_lt_of_ge ht1.2 ht2
  have hIoc_eq : ∫ t in Set.Ioc (0 : ℝ) 1, (max t 1)⁻¹ * t ^ (-1 / q) = q' := by
    have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1, (max t 1)⁻¹ * t ^ (-1 / q) =
        ∫ t in Set.Ioc (0 : ℝ) 1, t ^ (-1 / q) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ by simp [max_eq_right ht.2]
    rw [hcongr, ← intervalIntegral.integral_of_le zero_le_one, integral_rpow (Or.inl hr1)]
    have hadd : -1 / q + 1 = 1 / q' := by
      have h := hconj.inv_add_inv_eq_one
      rw [← one_div q, ← one_div q'] at h
      rw [neg_div]
      linarith
    rw [hadd, Real.one_rpow, Real.zero_rpow (one_div_ne_zero hq'0.ne'), sub_zero, one_div_one_div]
  have hIoi_eq : ∫ t in Set.Ioi (1 : ℝ), (max t 1)⁻¹ * t ^ (-1 / q) = q := by
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), (max t 1)⁻¹ * t ^ (-1 / q) =
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - 1 / q) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [max_eq_left ht.le, ← rpow_neg_one, ← rpow_add ht0, sub_eq_add_neg, neg_div]
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith [one_div_pos.2 hq0]) zero_lt_one]
    have hadd : -1 - 1 / q + 1 = -(1 / q) := by ring
    rw [hadd, Real.one_rpow, div_neg, neg_div, neg_neg, one_div_one_div]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union hdisj measurableSet_Ioi (hbase.mono_set Set.Ioc_subset_Ioi_self)
      (hbase.mono_set (Set.Ioi_subset_Ioi zero_le_one)), hIoc_eq, hIoi_eq, add_comm]

private theorem kernel_slice_integrable_and_eq {q q' : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') {y : ℝ} (hy : 0 < y) :
    IntegrableOn (fun x : ℝ ↦ (max x y)⁻¹ * x ^ (-1 / q)) (Set.Ioi 0) ∧
      ∫ x in Set.Ioi (0 : ℝ), (max x y)⁻¹ * x ^ (-1 / q) = (q + q') * y ^ (-1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr1 : -1 < -1 / q := by rw [neg_div, neg_lt_neg_iff, div_lt_one hq0]; exact hq
  have hr2 : -1 / q < 0 := by rw [neg_div, neg_lt_zero]; exact one_div_pos.2 hq0
  have hbase_int := kernel_base_integrableOn hr1 hr2
  have hscaled_int :
      IntegrableOn (fun t : ℝ ↦ (max (y * t) y)⁻¹ * (y * t) ^ (-1 / q)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun (hbase_int.const_mul (y⁻¹ * y ^ (-1 / q))) (fun t ht ↦ ?_)
      measurableSet_Ioi
    have ht0 : 0 < t := mem_Ioi.1 ht
    have hmax : max (y * t) y = y * max t 1 := by
      simpa [mul_one] using (mul_max_of_nonneg t 1 hy.le).symm
    rw [hmax, mul_inv, Real.mul_rpow hy.le ht0.le]
    ring
  have hint : IntegrableOn (fun x : ℝ ↦ (max x y)⁻¹ * x ^ (-1 / q)) (Set.Ioi 0) := by
    rw [← mul_zero y]
    exact (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ (max x y)⁻¹ * x ^ (-1 / q)) 0 hy).1 (by simpa [mul_zero] using hscaled_int)
  refine ⟨hint, ?_⟩
  have hcomp := integral_comp_mul_left_Ioi' (fun x : ℝ ↦ (max x y)⁻¹ * x ^ (-1 / q)) 0 hy
  rw [mul_zero] at hcomp
  rw [← hcomp]
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), (max (y * t) y)⁻¹ * (y * t) ^ (-1 / q) =
      ∫ t in Set.Ioi (0 : ℝ), (y⁻¹ * y ^ (-1 / q)) * ((max t 1)⁻¹ * t ^ (-1 / q)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := mem_Ioi.1 ht
    have hmax : max (y * t) y = y * max t 1 := by
      simpa [mul_one] using (mul_max_of_nonneg t 1 hy.le).symm
    rw [hmax, mul_inv, Real.mul_rpow hy.le ht0.le]
    ring
  rw [smul_eq_mul, hcongr, integral_const_mul, kernel_base_integral hq hconj]
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul, mul_comm]

private theorem hlpReal_schur_hypotheses {q q' : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') :
    let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
    let K : ℝ → ℝ → ℝ := fun y x ↦ (max x y)⁻¹
    let h : ℝ → ℝ := fun x ↦ x ^ (-1 / (q * q'))
    AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) ∧
      (∀ᵐ p ∂(μ.prod μ), 0 ≤ K p.1 p.2) ∧
      AEStronglyMeasurable h μ ∧
      (∀ᵐ x ∂μ, 0 < h x) ∧
      (∀ᵐ x ∂μ, 0 ≤ h x) ∧
      (∀ᵐ y ∂μ, Integrable (fun x ↦ K y x ^ ((1 / q') * (ENNReal.ofReal q').toReal) *
        h x ^ (ENNReal.ofReal q').toReal) μ) ∧
      (∀ᵐ y ∂μ, ∫ x, K y x ^ ((1 / q') * (ENNReal.ofReal q').toReal) *
        h x ^ (ENNReal.ofReal q').toReal ∂μ ≤ (q + q') * h y ^ (ENNReal.ofReal q').toReal) ∧
      (∀ᵐ x ∂μ, Integrable (fun y ↦ K y x ^ ((1 / q) * (ENNReal.ofReal q).toReal) *
        h y ^ (ENNReal.ofReal q).toReal) μ) ∧
      (∀ᵐ x ∂μ, ∫ y, K y x ^ ((1 / q) * (ENNReal.ofReal q).toReal) *
        h y ^ (ENNReal.ofReal q).toReal ∂μ ≤ (q + q') * h x ^ (ENNReal.ofReal q).toReal) := by
  intro μ K h
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hq'gt1 : 1 < q' := hconj.symm.lt
  have hK_meas : AEStronglyMeasurable (Function.uncurry K) (μ.prod μ) :=
    ((measurable_snd.max measurable_fst).inv).aestronglyMeasurable
  have hprod_pos : ∀ᵐ p ∂(μ.prod μ), 0 < p.1 ∧ 0 < p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)).and
      (Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi))
  have hK_nn : ∀ᵐ p ∂(μ.prod μ), 0 ≤ K p.1 p.2 :=
    hprod_pos.mono fun _ hp ↦ inv_nonneg.2 (le_max_of_le_left hp.2.le)
  have hh_meas : AEStronglyMeasurable h μ :=
    (measurable_id.pow_const _).aestronglyMeasurable
  have hh_pos : ∀ᵐ x ∂μ, 0 < h x :=
    (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ rpow_pos_of_pos (mem_Ioi.1 hx) _
  have hh_nn : ∀ᵐ x ∂μ, 0 ≤ h x := hh_pos.mono fun _ hx ↦ hx.le
  have h_row_exp : (1 / q') * (ENNReal.ofReal q').toReal = 1 := by
    rw [ENNReal.toReal_ofReal hq'0.le, one_div_mul_cancel hq'0.ne']
  have h_col_exp : (1 / q) * (ENNReal.ofReal q).toReal = 1 := by
    rw [ENNReal.toReal_ofReal hq0.le, one_div_mul_cancel hq0.ne']
  have h_pow_q' : ∀ x : ℝ, 0 < x → h x ^ (ENNReal.ofReal q').toReal = x ^ (-1 / q) := by
    intro x hx
    rw [ENNReal.toReal_ofReal hq'0.le]
    dsimp only [h]
    rw [← rpow_mul hx.le]
    congr 1
    field_simp [hq0.ne', hq'0.ne']
  have h_pow_q : ∀ x : ℝ, 0 < x → h x ^ (ENNReal.ofReal q).toReal = x ^ (-1 / q') := by
    intro x hx
    rw [ENNReal.toReal_ofReal hq0.le]
    dsimp only [h]
    rw [← rpow_mul hx.le]
    congr 1
    field_simp [hq0.ne', hq'0.ne']
  have hrow_int : ∀ᵐ y ∂μ, Integrable (fun x ↦ K y x ^ ((1 / q') * (ENNReal.ofReal q').toReal) *
      h x ^ (ENNReal.ofReal q').toReal) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    refine (kernel_slice_integrable_and_eq hq hconj (mem_Ioi.1 hy)).1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [h_row_exp, rpow_one, h_pow_q' x (mem_Ioi.1 hx)]
  have hrow : ∀ᵐ y ∂μ, ∫ x, K y x ^ ((1 / q') * (ENNReal.ofReal q').toReal) *
      h x ^ (ENNReal.ofReal q').toReal ∂μ ≤ (q + q') * h y ^ (ENNReal.ofReal q').toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := mem_Ioi.1 hy
    have hcongr : ∫ x, K y x ^ ((1 / q') * (ENNReal.ofReal q').toReal) *
        h x ^ (ENNReal.ofReal q').toReal ∂μ =
        ∫ x in Set.Ioi (0 : ℝ), (max x y)⁻¹ * x ^ (-1 / q) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [h_row_exp, rpow_one, h_pow_q' x (mem_Ioi.1 hx)]
    rw [hcongr, (kernel_slice_integrable_and_eq hq hconj hy0).2, h_pow_q' y hy0]
  have hcol_int : ∀ᵐ x ∂μ, Integrable (fun y ↦ K y x ^ ((1 / q) * (ENNReal.ofReal q).toReal) *
      h y ^ (ENNReal.ofReal q).toReal) μ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    refine (kernel_slice_integrable_and_eq hq'gt1 hconj.symm (mem_Ioi.1 hx)).1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [h_col_exp, rpow_one, h_pow_q y (mem_Ioi.1 hy)]
    simp [K, max_comm]
  have hcol : ∀ᵐ x ∂μ, ∫ y, K y x ^ ((1 / q) * (ENNReal.ofReal q).toReal) *
      h y ^ (ENNReal.ofReal q).toReal ∂μ ≤ (q + q') * h x ^ (ENNReal.ofReal q).toReal := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := mem_Ioi.1 hx
    have hcongr : ∫ y, K y x ^ ((1 / q) * (ENNReal.ofReal q).toReal) *
        h y ^ (ENNReal.ofReal q).toReal ∂μ =
        ∫ y in Set.Ioi (0 : ℝ), (max y x)⁻¹ * y ^ (-1 / q') := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      rw [h_col_exp, rpow_one, h_pow_q y (mem_Ioi.1 hy)]
      simp [K, max_comm]
    rw [hcongr, (kernel_slice_integrable_and_eq hq'gt1 hconj.symm hx0).2, h_pow_q x hx0,
      add_comm q' q]
  exact ⟨hK_meas, hK_nn, hh_meas, hh_pos, hh_nn, hrow_int, hrow, hcol_int, hcol⟩

end ContinuousHLPLemmas

section ContinuousHLPUpper

/-- For `1 < q` and `f ∈ L^q(Ioi 0)`, the integrand `x ↦ f x / max x y` is integrable on
`(0, ∞)` for almost every `y > 0`. -/
theorem hlpReal_ae_integrable {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    ∀ᵐ y ∂volume.restrict (Set.Ioi (0 : ℝ)),
      IntegrableOn (fun x ↦ f x / max x y) (Set.Ioi (0 : ℝ)) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun y x ↦ (max x y)⁻¹
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq
  have := hconj.ennrealOfReal
  have hδ : 1 / q' + 1 / q = 1 := by
    rw [add_comm]
    simpa only [one_div] using hconj.inv_add_inv_eq_one
  obtain ⟨hK_meas, hK_nn, hh_meas, hh_pos, hh_nn, hrow_int, hrow, hcol_int, hcol⟩ :=
    hlpReal_schur_hypotheses hq hconj
  have hae := ae_integrable_integral_mul_weighted (μ := μ) (ν := μ) hK_meas hK_nn
    hp_enn le_rfl ENNReal.ofReal_ne_top (one_div_nonneg.2 hq'0.le) (one_div_nonneg.2 hq0.le) hδ
    hh_meas hh_pos hh_meas hh_nn (by linarith) (by linarith) hrow_int hrow hcol_int hcol hf
  refine hae.mono fun y hy ↦ ?_
  dsimp only [μ, K] at hy
  simpa only [IntegrableOn, inv_mul_eq_div, div_eq_mul_inv, mul_comm] using hy

/-- The continuous Hardy-Littlewood-Pólya inequality: for `1 < q` with conjugate `q'` and any
a.e. strongly measurable `f : ℝ → ℝ` on `(0, ∞)`,
`‖hlpRealOp f‖_{L^q(Ioi 0)} ≤ (q + q') ‖f‖_{L^q(Ioi 0)}`. -/
theorem hlpReal_norm_le {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    {f : ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict (Set.Ioi (0 : ℝ)))) :
    eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
      ENNReal.ofReal (q + q') *
        eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let K : ℝ → ℝ → ℝ := fun y x ↦ (max x y)⁻¹
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hp_enn : (1 : ℝ≥0∞) < ENNReal.ofReal q := by
    simpa only [ENNReal.ofReal_one] using (ENNReal.ofReal_lt_ofReal_iff hq0).2 hq
  have := hconj.ennrealOfReal
  have hδ : 1 / q' + 1 / q = 1 := by
    rw [add_comm]
    simpa only [one_div] using hconj.inv_add_inv_eq_one
  obtain ⟨hK_meas, hK_nn, hh_meas, hh_pos, hh_nn, hrow_int, hrow, hcol_int, hcol⟩ :=
    hlpReal_schur_hypotheses hq hconj
  have hschur := eLpNorm_integral_mul_le_weighted (μ := μ) (ν := μ) hK_meas hK_nn
    hp_enn le_rfl ENNReal.ofReal_ne_top (one_div_nonneg.2 hq'0.le) (one_div_nonneg.2 hq0.le) hδ
    hh_meas hh_pos hh_meas hh_nn (by linarith) (by linarith) hrow_int hrow hcol_int hcol hf
  have hop_eq : (fun y ↦ ∫ x, K y x * f x ∂μ) = hlpRealOp f := by
    ext y
    dsimp only [μ, K]
    simp only [hlpRealOp, div_eq_mul_inv, mul_comm]
  have hconst_eq : (q + q') ^ (1 / (ENNReal.ofReal q').toReal) *
      (q + q') ^ (1 / (ENNReal.ofReal q).toReal) = q + q' := by
    rw [ENNReal.toReal_ofReal hq'0.le, ENNReal.toReal_ofReal hq0.le,
      ← rpow_add (by linarith), hδ, rpow_one]
  rw [hop_eq, hconst_eq] at hschur
  exact hschur

/-- For `1 < q`, `hlpRealOp` maps `L^q(Ioi 0)` into `L^q(Ioi 0)`. -/
theorem hlpReal_memLp {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    {f : ℝ → ℝ} (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    MemLp (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) :=
  memLp_iff.2 ((hlpReal_norm_le hq hconj hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top))

/-- Bilinear form of the continuous Hardy-Littlewood-Pólya inequality: for `1 < q` with
conjugate `q'`, `f ∈ L^q(Ioi 0)`, and `g ∈ L^{q'}(Ioi 0)`,
`|∫ y in Ioi 0, ∫ x in Ioi 0, f x * g y / max x y| ≤ (q + q') * ‖f‖_q * ‖g‖_{q'}`. -/
theorem hlpReal_bilinear_le {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    {f g : ℝ → ℝ}
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))))
    (hg : MemLp g (ENNReal.ofReal q') (volume.restrict (Set.Ioi (0 : ℝ)))) :
    |∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), f x * g y / max x y| ≤
      (q + q') *
        (eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))).toReal *
        (eLpNorm g (ENNReal.ofReal q') (volume.restrict (Set.Ioi (0 : ℝ)))).toReal := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hHf : MemLp (hlpRealOp f) (ENNReal.ofReal q) μ := hlpReal_memLp hq hconj hf
  have hiter : ∫ y in Set.Ioi (0 : ℝ), ∫ x in Set.Ioi (0 : ℝ), f x * g y / max x y =
      ∫ y in Set.Ioi (0 : ℝ), hlpRealOp f y * g y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
    have hfun : (fun x ↦ f x * g y / max x y) = fun x ↦ g y * (f x / max x y) := by
      ext x; ring
    rw [hfun, integral_const_mul, mul_comm, hlpRealOp_def]
  rw [hiter, ← Real.norm_eq_abs]
  have hnorm_le : ‖∫ y, hlpRealOp f y * g y ∂μ‖ ≤ ∫ y, ‖hlpRealOp f y‖ * ‖g y‖ ∂μ := by
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp_rw [norm_mul]
  have hholder := integral_mul_norm_le_Lp_mul_Lq (μ := μ) hconj hHf hg
  have heLp_eq : ∀ (u : ℝ → ℝ) (r : ℝ), 0 < r → MemLp u (ENNReal.ofReal r) μ →
      (∫ y, ‖u y‖ ^ r ∂μ) ^ (1 / r) = (eLpNorm u (ENNReal.ofReal r) μ).toReal := by
    intro u r hr hu
    have hr0 : ENNReal.ofReal r ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hr
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun y ↦ by positivity)
      (hu.aestronglyMeasurable.norm.aemeasurable.pow aemeasurable_const).aestronglyMeasurable,
      ENNReal.toReal_rpow, eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top
      hu.aestronglyMeasurable, ENNReal.toReal_ofReal hr.le]
    congr 2
    refine lintegral_congr fun y ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr.le]
  have hbound : (eLpNorm (hlpRealOp f) (ENNReal.ofReal q) μ).toReal ≤
      (q + q') * (eLpNorm f (ENNReal.ofReal q) μ).toReal := by
    have hle := hlpReal_norm_le hq hconj hf.aestronglyMeasurable
    have hfin : ENNReal.ofReal (q + q') * eLpNorm f (ENNReal.ofReal q) μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top
    have hto := ENNReal.toReal_mono hfin hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
    exact hto
  calc ‖∫ y, hlpRealOp f y * g y ∂μ‖
      ≤ ∫ y, ‖hlpRealOp f y‖ * ‖g y‖ ∂μ := hnorm_le
    _ ≤ (∫ y, ‖hlpRealOp f y‖ ^ q ∂μ) ^ (1 / q) *
          (∫ y, ‖g y‖ ^ q' ∂μ) ^ (1 / q') := hholder
    _ = (eLpNorm (hlpRealOp f) (ENNReal.ofReal q) μ).toReal *
          (eLpNorm g (ENNReal.ofReal q') μ).toReal := by
        rw [heLp_eq (hlpRealOp f) q hq0 hHf, heLp_eq g q' hq'0 hg]
    _ ≤ ((q + q') * (eLpNorm f (ENNReal.ofReal q) μ).toReal) *
          (eLpNorm g (ENNReal.ofReal q') μ).toReal := by gcongr

end ContinuousHLPUpper

section ContinuousHLPLower

private def hlpTestFun (q ε : ℝ) : ℝ → ℝ :=
  Set.indicator (Set.Ioi (1 : ℝ)) (fun x ↦ x ^ (-1 / q - ε))

private theorem measurable_hlpTestFun (q ε : ℝ) : Measurable (hlpTestFun q ε) :=
  (measurable_id.pow_const _).indicator measurableSet_Ioi

private theorem hlpTestFun_eLpNorm {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    eLpNorm (hlpTestFun q ε) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal ((1 / (q * ε)) ^ (1 / q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_enn0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq0
  have hmeas : AEStronglyMeasurable (hlpTestFun q ε) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_hlpTestFun q ε).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn0 ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hq0.le]
  have hint_eq : ∫⁻ x in Set.Ioi (0 : ℝ), ‖hlpTestFun q ε x‖ₑ ^ q =
      ENNReal.ofReal (∫ x in Set.Ioi (1 : ℝ), x ^ (-1 - q * ε)) := by
    have hpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - q * ε)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by nlinarith) zero_lt_one
    have hae_nn : ∀ᵐ x ∂volume.restrict (Set.Ioi (1 : ℝ)), 0 ≤ x ^ (-1 - q * ε) :=
      (ae_restrict_mem measurableSet_Ioi).mono fun _ hx ↦ rpow_nonneg (zero_le_one.trans hx.le) _
    rw [ofReal_integral_eq_lintegral_ofReal hpow_int hae_nn]
    have hsplit : ∫⁻ x in Set.Ioi (0 : ℝ), ‖hlpTestFun q ε x‖ₑ ^ q =
        ∫⁻ x in Set.Ioi (1 : ℝ), ‖hlpTestFun q ε x‖ₑ ^ q := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one, lintegral_union measurableSet_Ioi
        (Set.disjoint_iff.2 fun _ ⟨h1, h2⟩ ↦ not_lt_of_ge h1.2 h2)]
      have hzero : ∫⁻ x in Set.Ioc (0 : ℝ) 1, ‖hlpTestFun q ε x‖ₑ ^ q = 0 := by
        refine lintegral_eq_zero_iff ((measurable_hlpTestFun q ε).eNorm.pow_const q) |>.2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hnot : x ∉ Set.Ioi (1 : ℝ) := not_lt_of_ge hx.2
        simp [hlpTestFun, hnot, hq0]
      rw [hzero, zero_add]
    rw [hsplit]
    refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx1 : (1 : ℝ) < x := mem_Ioi.1 hx
    have hx0 : 0 < x := zero_lt_one.trans hx1
    have hval : ‖hlpTestFun q ε x‖ₑ = ENNReal.ofReal (x ^ (-1 / q - ε)) := by
      simp [hlpTestFun, hx1, Real.eNorm_of_nonneg (rpow_nonneg hx0.le _)]
    rw [hval, ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg hx0.le _) hq0.le, ← rpow_mul hx0.le]
    congr 2
    field_simp [hq0.ne']
  rw [hint_eq, integral_Ioi_rpow_of_lt (by nlinarith) zero_lt_one]
  have hadd : -1 - q * ε + 1 = -(q * ε) := by ring
  rw [hadd, Real.one_rpow, div_neg, neg_div, neg_neg, ENNReal.ofReal_rpow_of_nonneg
    (one_div_nonneg.2 (mul_pos hq0 hε).le) (one_div_nonneg.2 hq0.le)]

private theorem hlpTestFun_memLp {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    MemLp (hlpTestFun q ε) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [memLp_iff, hlpTestFun_eLpNorm hq hε]
  exact ENNReal.ofReal_lt_top

private def hlpCutoffVal (q q' R ε : ℝ) : ℝ :=
  (1 - (1 / R) ^ (1 / q' - ε)) / (1 / q' - ε) + 1 / (1 / q + ε)

private theorem hlpCutoffVal_nonneg {q q' R ε : ℝ} (hq : 1 < q)
    (hR : 1 < R) (hε0 : 0 < ε) (hε1 : ε < 1 / q') :
    0 ≤ hlpCutoffVal q q' R ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1 : 0 < 1 / q' - ε := sub_pos.2 hε1
  have h2 : 1 / R ≤ 1 := (div_le_one (zero_lt_one.trans hR)).2 hR.le
  have h3 : (1 / R) ^ (1 / q' - ε) ≤ 1 := Real.rpow_le_one (by positivity) h2 h1.le
  exact add_nonneg (div_nonneg (sub_nonneg.2 h3) h1.le)
    (div_nonneg zero_le_one (add_pos (one_div_pos.2 hq0) hε0).le)

private theorem hlpTestFun_tail_integrableOn {q ε c : ℝ} (hq : 1 < q) (hε : 0 < ε)
    (hc : 0 < c) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-1 / q - ε) / max t 1) (Set.Ioi c) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-1 - 1 / q - ε)) (Set.Ioi (max c 1)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith [one_div_pos.2 hq0]) (hc.trans_le (le_max_left c 1))
  have h_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / q - ε) / max t 1) (Set.Ioi (max c 1)) := by
    refine hdom.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
    have ht1 : 1 < t := (le_max_right c 1).trans_lt (mem_Ioi.1 ht)
    have ht0 : 0 < t := zero_lt_one.trans ht1
    symm
    rw [max_eq_left ht1.le, div_eq_mul_inv, mul_comm _ t⁻¹, ← rpow_neg_one, ← rpow_add ht0]
    congr 1
    ring
  rcases le_or_gt 1 c with h1c | hc1
  · simpa only [max_eq_left h1c] using h_Ioi
  · rw [max_eq_right hc1.le] at h_Ioi
    have h_Ioc : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / q - ε) / max t 1) (Set.Ioc c 1) := by
      have hcont : ContinuousOn (fun t : ℝ ↦ t ^ (-1 / q - ε) / max t 1) (Set.Icc c 1) := by
        refine ContinuousOn.div ?_ (Continuous.continuousOn (continuous_id.max continuous_const))
          fun t _ ↦ ne_of_gt (zero_lt_one.trans_le (le_max_right t 1))
        exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl (hc.trans_le ht.1).ne'
      exact hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← Set.Ioc_union_Ioi_eq_Ioi hc1.le]
    exact h_Ioc.union h_Ioi

private theorem hlpTestFun_Ioi_one_eq (q ε y : ℝ) :
    hlpRealOp (hlpTestFun q ε) y =
      ∫ x in Set.Ioi (1 : ℝ), x ^ (-1 / q - ε) / max x y := by
  have hind : (fun x : ℝ ↦ hlpTestFun q ε x / max x y) =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun x ↦ x ^ (-1 / q - ε) / max x y) := by
    ext x
    by_cases hx : x ∈ Set.Ioi (1 : ℝ) <;> simp [hlpTestFun, hx]
  rw [hlpRealOp_def, hind, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.2 (Set.Ioi_subset_Ioi zero_le_one)]

private theorem hlpTestFun_cutoff_eq {q q' R ε : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hR : 1 < R) (hε0 : 0 < ε) (hε1 : ε < 1 / q') :
    ∫ t in Set.Ioi (1 / R), t ^ (-1 / q - ε) / max t 1 = hlpCutoffVal q q' R ε := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hR0 : 0 < R := zero_lt_one.trans hR
  have h1R_lt1 : 1 / R < 1 := (div_lt_one hR0).2 hR
  have hint := hlpTestFun_tail_integrableOn hq hε0 (one_div_pos.2 hR0)
  have hdisj : Disjoint (Set.Ioc (1 / R) 1) (Set.Ioi 1) :=
    Set.disjoint_iff.2 fun _ ⟨ht1, ht2⟩ ↦ not_lt_of_ge ht1.2 ht2
  have h_exp : -1 / q - ε + 1 = 1 / q' - ε := by
    have h := hconj.inv_add_inv_eq_one
    rw [← one_div, ← one_div] at h
    rw [neg_div]
    linarith
  have hr1 : -1 < -1 / q - ε := by linarith [sub_pos.2 hε1]
  have hIoc_val : ∫ t in Set.Ioc (1 / R) 1, t ^ (-1 / q - ε) / max t 1 =
      (1 - (1 / R) ^ (1 / q' - ε)) / (1 / q' - ε) := by
    have hcongr : ∫ t in Set.Ioc (1 / R) 1, t ^ (-1 / q - ε) / max t 1 =
        ∫ t in Set.Ioc (1 / R) 1, t ^ (-1 / q - ε) :=
      setIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ by simp [max_eq_right ht.2]
    rw [hcongr, ← intervalIntegral.integral_of_le h1R_lt1.le, integral_rpow (Or.inl hr1),
      h_exp, Real.one_rpow]
  have hIoi_val : ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 / q - ε) / max t 1 = 1 / (1 / q + ε) := by
    have hcongr : ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 / q - ε) / max t 1 =
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-1 - 1 / q - ε) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [max_eq_left ht.le, div_eq_mul_inv, mul_comm _ t⁻¹, ← rpow_neg_one, ← rpow_add ht0]
      congr 1
      ring
    rw [hcongr, integral_Ioi_rpow_of_lt (by linarith [one_div_pos.2 hq0]) zero_lt_one]
    have hadd : -1 - 1 / q - ε + 1 = -(1 / q + ε) := by ring
    rw [hadd, Real.one_rpow, div_neg, neg_div, neg_neg]
  rw [← Set.Ioc_union_Ioi_eq_Ioi h1R_lt1.le,
    setIntegral_union hdisj measurableSet_Ioi (hint.mono_set Set.Ioc_subset_Ioi_self)
      (hint.mono_set (Set.Ioi_subset_Ioi h1R_lt1.le)), hIoc_val, hIoi_val, hlpCutoffVal]

private theorem hlpTestFun_lower_pointwise {q q' R ε y : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hR : 1 < R) (hε0 : 0 < ε) (hε1 : ε < 1 / q')
    (hy : R < y) :
    hlpCutoffVal q q' R ε * y ^ (-1 / q - ε) ≤ hlpRealOp (hlpTestFun q ε) y := by
  have hy0 : 0 < y := zero_lt_one.trans (hR.trans hy)
  have h1y_lt : 1 / y < 1 / R := one_div_lt_one_div_of_lt (zero_lt_one.trans hR) hy
  have hint_tail_y := hlpTestFun_tail_integrableOn hq hε0 (one_div_pos.2 hy0)
  have hcomp := integral_comp_mul_left_Ioi' (fun x : ℝ ↦ x ^ (-1 / q - ε) / max x y) (1 / y) hy0
  rw [mul_one_div_cancel hy0.ne'] at hcomp
  have h_op_eq : hlpRealOp (hlpTestFun q ε) y =
      y ^ (-1 / q - ε) * ∫ t in Set.Ioi (1 / y), t ^ (-1 / q - ε) / max t 1 := by
    rw [hlpTestFun_Ioi_one_eq, ← hcomp, smul_eq_mul]
    have hcongr : ∫ t in Set.Ioi (1 / y), (y * t) ^ (-1 / q - ε) / max (y * t) y =
        ∫ t in Set.Ioi (1 / y), (y⁻¹ * y ^ (-1 / q - ε)) * (t ^ (-1 / q - ε) / max t 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := (one_div_pos.2 hy0).trans (mem_Ioi.1 ht)
      have hmax : max (y * t) y = y * max t 1 := by
        simpa [mul_one] using (mul_max_of_nonneg t 1 hy0.le).symm
      rw [hmax, Real.mul_rpow hy0.le ht0.le, div_mul_eq_div_div, div_eq_inv_mul]
      ring
    rw [hcongr, integral_const_mul, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hy0.ne', one_mul]
  have hmono : ∫ t in Set.Ioi (1 / R), t ^ (-1 / q - ε) / max t 1 ≤
      ∫ t in Set.Ioi (1 / y), t ^ (-1 / q - ε) / max t 1 := by
    refine setIntegral_mono_set hint_tail_y ?_
      (ae_of_all _ fun _ h ↦ Set.Ioi_subset_Ioi h1y_lt.le h)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := (one_div_pos.2 hy0).trans ht
    exact div_nonneg (rpow_nonneg ht0.le _) (le_max_of_le_left ht0.le)
  rw [h_op_eq, ← hlpTestFun_cutoff_eq hq hconj hR hε0 hε1, mul_comm (y ^ (-1 / q - ε))]
  exact mul_le_mul_of_nonneg_right hmono (rpow_nonneg hy0.le _)

private theorem hlpTestFun_IoiR_lintegral_le {q q' R ε : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hR : 1 < R) (hε0 : 0 < ε) (hε1 : ε < 1 / q') :
    ENNReal.ofReal (hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε))) ≤
      ∫⁻ y in Set.Ioi R, ‖hlpRealOp (hlpTestFun q ε) y‖ₑ ^ q := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hM0 : 0 ≤ hlpCutoffVal q q' R ε := hlpCutoffVal_nonneg hq hR hε0 hε1
  have hpow_int : IntegrableOn (fun y : ℝ ↦ y ^ (-1 - q * ε)) (Set.Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by nlinarith) hR0
  have h_real : hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε)) =
      ∫ y in Set.Ioi R, (hlpCutoffVal q q' R ε * y ^ (-1 / q - ε)) ^ q := by
    have hcongr : ∫ y in Set.Ioi R, (hlpCutoffVal q q' R ε * y ^ (-1 / q - ε)) ^ q =
        hlpCutoffVal q q' R ε ^ q * ∫ y in Set.Ioi R, y ^ (-1 - q * ε) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
      have hy0 : 0 < y := hR0.trans hy
      rw [mul_rpow hM0 (rpow_nonneg hy0.le _), ← rpow_mul hy0.le]
      congr 2
      field_simp [hq0.ne']
    rw [hcongr, integral_Ioi_rpow_of_lt (by nlinarith) hR0]
    have hadd : -1 - q * ε + 1 = -(q * ε) := by ring
    rw [hadd, div_neg, neg_div, neg_neg, neg_mul]
  have h_int_eq : ENNReal.ofReal (hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε))) =
      ∫⁻ y in Set.Ioi R, ENNReal.ofReal ((hlpCutoffVal q q' R ε * y ^ (-1 / q - ε)) ^ q) := by
    rw [h_real]
    refine ofReal_integral_eq_lintegral_ofReal ?_ ?_
    · refine IntegrableOn.congr_fun (hpow_int.const_mul (hlpCutoffVal q q' R ε ^ q))
        (fun y hy ↦ ?_) measurableSet_Ioi
      have hy0 : 0 < y := hR0.trans hy
      rw [mul_rpow hM0 (rpow_nonneg hy0.le _), ← rpow_mul hy0.le]
      congr 2
      field_simp [hq0.ne']
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      exact rpow_nonneg (mul_nonneg hM0 (rpow_nonneg (hR0.trans hy).le _)) _
  rw [h_int_eq]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have hpt : hlpCutoffVal q q' R ε * y ^ (-1 / q - ε) ≤ hlpRealOp (hlpTestFun q ε) y :=
    hlpTestFun_lower_pointwise hq hconj hR hε0 hε1 hy
  have hpt_nn : 0 ≤ hlpCutoffVal q q' R ε * y ^ (-1 / q - ε) :=
    mul_nonneg hM0 (rpow_nonneg (hR0.trans hy).le _)
  rw [← ENNReal.ofReal_rpow_of_nonneg hpt_nn hq0.le]
  refine ENNReal.rpow_le_rpow ?_ hq0.le
  rw [Real.eNorm_of_nonneg (hpt_nn.trans hpt)]
  exact ENNReal.ofReal_le_ofReal hpt

private theorem hlpTestFun_lower_Lp_bound {q q' R ε C : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hR : 1 < R) (hε0 : 0 < ε) (hε1 : ε < 1 / q')
    (hC0 : 0 ≤ C)
    (hC : eLpNorm (hlpRealOp (hlpTestFun q ε)) (ENNReal.ofReal q)
        (volume.restrict (Set.Ioi (0 : ℝ))) ≤
      ENNReal.ofReal C *
        eLpNorm (hlpTestFun q ε) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    hlpCutoffVal q q' R ε * R ^ (-ε) ≤ C := by
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hq_enn0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq0
  have hM0 : 0 ≤ hlpCutoffVal q q' R ε := hlpCutoffVal_nonneg hq hR hε0 hε1
  have hHf_meas : AEStronglyMeasurable (hlpRealOp (hlpTestFun q ε)) μ :=
    (hlpReal_memLp hq hconj (hlpTestFun_memLp hq hε0)).aestronglyMeasurable
  have h_eLp_pow : (eLpNorm (hlpRealOp (hlpTestFun q ε)) (ENNReal.ofReal q) μ) ^ q =
      ∫⁻ y in Set.Ioi (0 : ℝ), ‖hlpRealOp (hlpTestFun q ε) y‖ₑ ^ q := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn0 ENNReal.ofReal_ne_top hHf_meas,
      ENNReal.toReal_ofReal hq0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne',
      ENNReal.rpow_one]
  have h_rhs : (eLpNorm (hlpRealOp (hlpTestFun q ε)) (ENNReal.ofReal q) μ) ^ q ≤
      ENNReal.ofReal (C ^ q * (1 / (q * ε))) := by
    rw [hlpTestFun_eLpNorm hq hε0, ← ENNReal.ofReal_mul hC0] at hC
    refine (ENNReal.rpow_le_rpow hC hq0.le).trans_eq ?_
    have hqε_nn : 0 ≤ 1 / (q * ε) := one_div_nonneg.2 (mul_pos hq0 hε0).le
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hC0 (rpow_nonneg hqε_nn _)) hq0.le,
      mul_rpow hC0 (rpow_nonneg hqε_nn _), ← rpow_mul hqε_nn, one_div_mul_cancel hq0.ne', rpow_one]
  have hle_enn : ENNReal.ofReal (hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε))) ≤
      ENNReal.ofReal (C ^ q * (1 / (q * ε))) :=
    (hlpTestFun_IoiR_lintegral_le hq hconj hR hε0 hε1).trans
      ((lintegral_mono_set (Set.Ioi_subset_Ioi hR0.le)).trans
        (h_eLp_pow.symm.trans_le h_rhs))
  have hle_real := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rpow_nonneg hC0 _)
    (one_div_nonneg.2 (mul_pos hq0 hε0).le))).1 hle_enn
  have hpos_den : 0 < 1 / (q * ε) := one_div_pos.2 (mul_pos hq0 hε0)
  have hle_mul : hlpCutoffVal q q' R ε ^ q * R ^ (-q * ε) * (1 / (q * ε)) ≤
      C ^ q * (1 / (q * ε)) := by
    linarith [show hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε)) =
      hlpCutoffVal q q' R ε ^ q * R ^ (-q * ε) * (1 / (q * ε)) by ring]
  have hle_pow : (hlpCutoffVal q q' R ε * R ^ (-ε)) ^ q ≤ C ^ q := by
    refine Eq.trans_le ?_ (le_of_mul_le_mul_right hle_mul hpos_den)
    rw [mul_rpow hM0 (rpow_nonneg hR0.le _), ← rpow_mul hR0.le]
    ring_nf
  have hroot := Real.rpow_le_rpow (rpow_nonneg (mul_nonneg hM0 (rpow_nonneg hR0.le _)) _)
    hle_pow (one_div_nonneg.2 hq0.le)
  rwa [← rpow_mul (mul_nonneg hM0 (rpow_nonneg hR0.le _)), mul_one_div_cancel hq0.ne',
    rpow_one, ← rpow_mul hC0, mul_one_div_cancel hq0.ne', rpow_one] at hroot

private theorem hlpCutoffVal_tendsto_mul {q q' R : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hR : 1 < R) :
    Tendsto (fun ε ↦ hlpCutoffVal q q' R ε * R ^ (-ε)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (q' * (1 - (1 / R) ^ (1 / q')) + q)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hR0 : 0 < R := zero_lt_one.trans hR
  have ht_id : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    continuousWithinAt_id
  have ht_exp1 : Tendsto (fun ε : ℝ ↦ 1 / q' - ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / q')) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub ht_id
  have ht_rpow1 : Tendsto (fun ε : ℝ ↦ (1 / R) ^ (1 / q' - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 / R) ^ (1 / q'))) :=
    tendsto_const_nhds.rpow ht_exp1 (Or.inl (one_div_pos.2 hR0).ne')
  have ht_term1 : Tendsto (fun ε : ℝ ↦ (1 - (1 / R) ^ (1 / q' - ε)) / (1 / q' - ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (q' * (1 - (1 / R) ^ (1 / q')))) := by
    have hnum : Tendsto (fun ε : ℝ ↦ 1 - (1 / R) ^ (1 / q' - ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 - (1 / R) ^ (1 / q'))) :=
      tendsto_const_nhds.sub ht_rpow1
    have hdiv := hnum.div ht_exp1 (one_div_ne_zero hq'0.ne')
    convert hdiv using 1
    simp [mul_comm]
  have ht_exp2 : Tendsto (fun ε : ℝ ↦ 1 / q + ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds (1 / q)) := by
    simpa only [add_zero] using tendsto_const_nhds.add ht_id
  have ht_term2 : Tendsto (fun ε : ℝ ↦ 1 / (1 / q + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds q) := by
    have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div ht_exp2 (one_div_ne_zero hq0.ne')
    convert hdiv using 1
    simp [one_div]
  have ht_Rpow : Tendsto (fun ε : ℝ ↦ R ^ (-ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa only [neg_zero, Real.rpow_zero] using
      tendsto_const_nhds.rpow ht_id.neg (Or.inl hR0.ne')
  simpa only [hlpCutoffVal, mul_one] using (ht_term1.add ht_term2).mul ht_Rpow

private theorem hlpCutoffVal_tendsto_R {q q' : ℝ} (hconj : q.HolderConjugate q') :
    Tendsto (fun R : ℝ ↦ q' * (1 - (1 / R) ^ (1 / q')) + q) atTop (nhds (q + q')) := by
  have hq'0 : 0 < q' := hconj.symm.pos
  have hpow : Tendsto (fun R : ℝ ↦ (1 / R) ^ (1 / q')) atTop (nhds 0) := by
    refine (tendsto_rpow_neg_atTop (one_div_pos.2 hq'0)).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [one_div R, rpow_neg hR.le, Real.inv_rpow hR.le]
  have hlim := ((tendsto_const_nhds (x := q')).mul
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow)).add (tendsto_const_nhds (x := q))
  rw [sub_zero, mul_one, add_comm q' q] at hlim
  exact hlim

private theorem hlpReal_norm_ge {q q' C : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    (hC0 : 0 ≤ C)
    (hC : ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
      eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    q + q' ≤ C := by
  have hq'0 : 0 < q' := hconj.symm.pos
  have hR_le : ∀ R : ℝ, 1 < R → q' * (1 - (1 / R) ^ (1 / q')) + q ≤ C := by
    intro R hR
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        hlpCutoffVal q q' R ε * R ^ (-ε) ≤ C := by
      filter_upwards [Ioo_mem_nhdsGT (one_div_pos.2 hq'0)] with ε hε
      exact hlpTestFun_lower_Lp_bound hq hconj hR hε.1 hε.2 hC0 (hC _ (hlpTestFun_memLp hq hε.1))
    exact le_of_tendsto (hlpCutoffVal_tendsto_mul hq hconj hR) hev
  exact le_of_tendsto (hlpCutoffVal_tendsto_R hconj)
    (eventually_gt_atTop 1 |>.mono fun R hR ↦ hR_le R hR)

end ContinuousHLPLower

section ContinuousHLPMain

/-- **Continuous Hardy-Littlewood-Pólya theorem** (`L^q(ℝ₊) → L^q(ℝ₊)`): for `1 < q` with
Hölder conjugate `q'`, the operator `hlpRealOp` is bounded on `L^q(Ioi 0)` and its operator norm
equals `q + q'`. -/
theorem hlpReal_bounded_and_norm {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q') :
    IsHlpRealBounded q ∧ hlpRealOpNorm q = q + q' := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hbound : IsHlpRealBounded q :=
    ⟨fun f hf ↦ ⟨hlpReal_ae_integrable hq hconj hf, hlpReal_memLp hq hconj hf⟩,
      q + q', by linarith, fun f hf ↦ hlpReal_norm_le hq hconj hf.aestronglyMeasurable⟩
  refine ⟨hbound, ?_⟩
  rw [hlpRealOpNorm_def]
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧
    ∀ f : ℝ → ℝ, MemLp f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) →
      eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) ≤
        ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))}
  have hmem : q + q' ∈ S :=
    ⟨by linarith, fun f hf ↦ hlpReal_norm_le hq hconj hf.aestronglyMeasurable⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ hmem)
    (le_csInf ⟨q + q', hmem⟩ fun C hC ↦ hlpReal_norm_ge hq hconj hC.1 hC.2)

end ContinuousHLPMain

section DiscreteHLPDefs

/-- The classical discrete Hardy-Littlewood-Pólya operator on `ℕ+ → ℝ`:
`hlpSeqOp a n = ∑' m : ℕ+, a m / max (m : ℝ) (n : ℝ)`. -/
@[expose] def hlpSeqOp (a : ℕ+ → ℝ) (n : ℕ+) : ℝ :=
  ∑' m : ℕ+, a m / (max (m : ℕ) (n : ℕ) : ℝ)

/-- Definitional unfolding lemma for `hlpSeqOp`. -/
theorem hlpSeqOp_def (a : ℕ+ → ℝ) (n : ℕ+) :
    hlpSeqOp a n = ∑' m : ℕ+, a m / (max (m : ℕ) (n : ℕ) : ℝ) :=
  rfl

@[simp]
theorem hlpSeqOp_zero (n : ℕ+) : hlpSeqOp 0 n = 0 := by
  simp [hlpSeqOp]

@[simp]
theorem hlpSeqOp_neg (a : ℕ+ → ℝ) (n : ℕ+) : hlpSeqOp (-a) n = -hlpSeqOp a n := by
  simp [hlpSeqOp, neg_div, tsum_neg]

@[simp]
theorem hlpSeqOp_smul (c : ℝ) (a : ℕ+ → ℝ) (n : ℕ+) :
    hlpSeqOp (fun m ↦ c * a m) n = c * hlpSeqOp a n := by
  simp [hlpSeqOp, mul_div_assoc, tsum_mul_left]

/-- Positivity of `hlpSeqOp` on nonnegative sequences. -/
theorem hlpSeqOp_nonneg {a : ℕ+ → ℝ} (ha : ∀ m, 0 ≤ a m) (n : ℕ+) : 0 ≤ hlpSeqOp a n :=
  tsum_nonneg fun m ↦ div_nonneg (ha m) (by positivity)

/-- Boundedness of the discrete Hardy-Littlewood-Pólya operator `hlpSeqOp` on `ℓ^q(ℕ+)`:
every `a ∈ ℓ^q(ℕ+)` has summable defining series at every `n : ℕ+` and `hlpSeqOp a ∈ ℓ^q(ℕ+)`,
with a uniform operator norm bound `C ≥ 0`. -/
@[expose] def IsHlpSeqBounded (q : ℝ) : Prop :=
  (∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
    (∀ n : ℕ+, Summable (fun m : ℕ+ ↦ a m / (max (m : ℕ) (n : ℕ) : ℝ))) ∧
    Memℓp (hlpSeqOp a) (ENNReal.ofReal q)) ∧
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
      (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ C * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q)

/-- Definitional characterization of `IsHlpSeqBounded`. -/
theorem isHlpSeqBounded_def (q : ℝ) :
    IsHlpSeqBounded q ↔
      (∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
        (∀ n : ℕ+, Summable (fun m : ℕ+ ↦ a m / (max (m : ℕ) (n : ℕ) : ℝ))) ∧
        Memℓp (hlpSeqOp a) (ENNReal.ofReal q)) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
          (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ C * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q) :=
  Iff.rfl

/-- Operator norm of `hlpSeqOp` on `ℓ^q(ℕ+)`, defined as the infimum of all nonnegative constants
`C` satisfying `‖hlpSeqOp a‖_q ≤ C ‖a‖_q` for every `a ∈ ℓ^q(ℕ+)`. -/
@[expose] def hlpSeqOpNorm (q : ℝ) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧
    ∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
      (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ C * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q)}

/-- Definitional unfolding lemma for `hlpSeqOpNorm`. -/
theorem hlpSeqOpNorm_def (q : ℝ) :
    hlpSeqOpNorm q = sInf {C : ℝ | 0 ≤ C ∧
      ∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
        (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ C * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q)} :=
  rfl

end DiscreteHLPDefs

section DiscreteHLPLemmas

private def unitIoc (m : ℕ+) : Set ℝ :=
  Set.Ioc ((m : ℝ) - 1) (m : ℝ)

private def unitIocRight (m : ℕ+) : Set ℝ :=
  Set.Ioc (m : ℝ) ((m : ℝ) + 1)

private theorem measurableSet_unitIoc (m : ℕ+) : MeasurableSet (unitIoc m) :=
  measurableSet_Ioc

private theorem measurableSet_unitIocRight (m : ℕ+) : MeasurableSet (unitIocRight m) :=
  measurableSet_Ioc

private theorem volume_unitIoc (m : ℕ+) : volume (unitIoc m) = 1 := by
  rw [unitIoc, Real.volume_Ioc]
  ring_nf
  exact ENNReal.ofReal_one

private theorem volume_unitIocRight (m : ℕ+) : volume (unitIocRight m) = 1 := by
  rw [unitIocRight, Real.volume_Ioc]
  ring_nf
  exact ENNReal.ofReal_one

private theorem pairwise_disjoint_unitIoc : Pairwise (Disjoint on unitIoc) := by
  intro m n hmn
  wlog hlt : m < n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
  refine Set.disjoint_iff.2 fun _ ⟨hm, hn⟩ ↦ ?_
  have hreal : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hlt : (m : ℕ) + 1 ≤ n)
  exact not_lt_of_ge (hm.2.trans (by linarith)) hn.1

private theorem pairwise_disjoint_unitIocRight : Pairwise (Disjoint on unitIocRight) := by
  intro m n hmn
  wlog hlt : m < n
  · exact (this hmn.symm (lt_of_le_of_ne (not_lt.1 hlt) hmn.symm)).symm
  refine Set.disjoint_iff.2 fun _ ⟨hm, hn⟩ ↦ ?_
  have hreal : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (hlt : (m : ℕ) + 1 ≤ n)
  exact not_lt_of_ge (hm.2.trans hreal) hn.1

private theorem iUnion_unitIoc_eq_Ioi : (⋃ m : ℕ+, unitIoc m) = Set.Ioi (0 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioi, unitIoc, Set.mem_Ioc]
  constructor
  · rintro ⟨m, hm1, _⟩
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
    linarith
  · intro hx
    have hceil_pos : 0 < Nat.ceil x := Nat.ceil_pos.2 hx
    refine ⟨⟨Nat.ceil x, hceil_pos⟩, ?_, Nat.le_ceil x⟩
    have hsub : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := by
      rw [Nat.cast_sub hceil_pos, Nat.cast_one]
    rw [PNat.mk_coe, ← hsub]
    exact Nat.lt_ceil.1 (Nat.sub_lt hceil_pos zero_lt_one)

private theorem iUnion_unitIocRight_eq_Ioi : (⋃ m : ℕ+, unitIocRight m) = Set.Ioi (1 : ℝ) := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_Ioi, unitIocRight, Set.mem_Ioc]
  constructor
  · rintro ⟨m, hm1, _⟩
    have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
    exact hm_pos.trans_lt hm1
  · intro hx
    have h1_lt : 1 < Nat.ceil x := Nat.lt_ceil.2 (by simpa using hx)
    have hk_pos : 0 < Nat.ceil x - 1 := Nat.sub_pos_of_lt h1_lt
    refine ⟨⟨Nat.ceil x - 1, hk_pos⟩, ?_⟩
    have hsub : ((Nat.ceil x - 1 : ℕ) : ℝ) = (Nat.ceil x : ℝ) - 1 := by
      rw [Nat.cast_sub (zero_lt_one.trans h1_lt), Nat.cast_one]
    rw [PNat.mk_coe, hsub]
    refine ⟨?_, by linarith [Nat.le_ceil x]⟩
    simpa only [hsub] using Nat.lt_ceil.1 (Nat.sub_lt (zero_lt_one.trans h1_lt) zero_lt_one)

private def posCeil (x : ℝ) : ℕ+ :=
  ⟨max 1 (Nat.ceil x), le_max_left 1 _⟩

private theorem posCeil_eq_of_mem_unitIoc {m : ℕ+} {x : ℝ} (hx : x ∈ unitIoc m) :
    posCeil x = m := by
  apply PNat.coe_injective
  have hm1 : 1 ≤ (m : ℕ) := m.2
  have hle : Nat.ceil x ≤ (m : ℕ) := Nat.ceil_le.2 hx.2
  have hlt : (m : ℕ) - 1 < Nat.ceil x := by
    rw [Nat.lt_ceil, Nat.cast_sub hm1, Nat.cast_one]
    exact hx.1
  have hceil : Nat.ceil x = (m : ℕ) := by omega
  change max 1 (Nat.ceil x) = (m : ℕ)
  rw [hceil, max_eq_right hm1]

private theorem measurable_nat_ceil : Measurable (Nat.ceil : ℝ → ℕ) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpre : (Nat.ceil : ℝ → ℕ) ⁻¹' {0} = Set.Iic 0 := by
      ext x
      simp
    rw [hpre]
    exact measurableSet_Iic
  · have hpre : (Nat.ceil : ℝ → ℕ) ⁻¹' {k} = Set.Ioc ((k : ℝ) - 1) (k : ℝ) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ioc]
      constructor
      · intro h
        refine ⟨?_, h ▸ Nat.le_ceil x⟩
        have hlt : k - 1 < Nat.ceil x := by omega
        have := Nat.lt_ceil.1 hlt
        rwa [Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one] at this
      · intro hx
        have h1 : Nat.ceil x ≤ k := Nat.ceil_le.2 hx.2
        have h2 : k - 1 < Nat.ceil x := by
          rw [Nat.lt_ceil, Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
          exact hx.1
        omega
    rw [hpre]
    exact measurableSet_Ioc

private def seqStep (F : ℕ+ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then F (posCeil x) else 0

private theorem measurable_seqStep (F : ℕ+ → ℝ) : Measurable (seqStep F) := by
  have hcomp : (fun x : ℝ ↦ F (posCeil x)) =
      (fun n : ℕ ↦ F ⟨max 1 n, le_max_left 1 n⟩) ∘ Nat.ceil := rfl
  have hpos : Measurable (fun x : ℝ ↦ F (posCeil x)) := by
    rw [hcomp]
    exact measurable_from_top.comp measurable_nat_ceil
  exact Measurable.ite measurableSet_Ioi hpos measurable_const

private theorem seqStep_eq_on_unitIoc (F : ℕ+ → ℝ) {m : ℕ+} {x : ℝ} (hx : x ∈ unitIoc m) :
    seqStep F x = F m := by
  have hx0 : 0 < x := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
    linarith [hx.1]
  simp [seqStep, hx0, posCeil_eq_of_mem_unitIoc hx]

private theorem seqStep_eLpNorm_eq {q : ℝ} (hq : 0 < q) {a : ℕ+ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal q)) :
    eLpNorm (seqStep fun m ↦ |a m|) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) =
      ENNReal.ofReal ((∑' m : ℕ+, |a m| ^ q) ^ (1 / q)) := by
  have hq_enn0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq.le
  have hsum : Summable fun m : ℕ+ ↦ |a m| ^ q := by
    have h := ha.summable (by simpa [hq_toReal] using hq)
    simpa [hq_toReal, Real.norm_eq_abs] using h
  have hmeas : AEStronglyMeasurable (seqStep fun m ↦ |a m|) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (measurable_seqStep fun m ↦ |a m|).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn0 ENNReal.ofReal_ne_top hmeas, hq_toReal]
  have hlin : ∫⁻ x in Set.Ioi (0 : ℝ), ‖seqStep (fun m ↦ |a m|) x‖ₑ ^ q =
      ∑' m : ℕ+, ENNReal.ofReal (|a m| ^ q) := by
    rw [← iUnion_unitIoc_eq_Ioi, lintegral_iUnion measurableSet_unitIoc pairwise_disjoint_unitIoc]
    refine tsum_congr fun m ↦ ?_
    have hconst : ∫⁻ x in unitIoc m, ‖seqStep (fun m ↦ |a m|) x‖ₑ ^ q =
        ∫⁻ _ in unitIoc m, ENNReal.ofReal (|a m| ^ q) := by
      refine setLIntegral_congr_fun (measurableSet_unitIoc m) fun x hx ↦ ?_
      rw [seqStep_eq_on_unitIoc (fun m ↦ |a m|) hx, Real.eNorm_of_nonneg (abs_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
    rw [hconst, setLIntegral_const, volume_unitIoc, mul_one]
  rw [hlin, ← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ rpow_nonneg (abs_nonneg _) _) hsum,
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun m ↦ rpow_nonneg (abs_nonneg _) _)
      (one_div_nonneg.2 hq.le)]

private theorem seqStep_memLp {q : ℝ} (hq : 0 < q) {a : ℕ+ → ℝ}
    (ha : Memℓp a (ENNReal.ofReal q)) :
    MemLp (seqStep fun m ↦ |a m|) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  rw [memLp_iff, seqStep_eLpNorm_eq hq ha]
  exact ENNReal.ofReal_lt_top

end DiscreteHLPLemmas

section DiscreteHLPUpper

private theorem hlpSeq_abs_le_hlpReal_of_integrable {a : ℕ+ → ℝ} {n : ℕ+} {y : ℝ}
    (hy : y ∈ unitIoc n)
    (hint : IntegrableOn (fun x ↦ seqStep (fun m ↦ |a m|) x / max x y) (Set.Ioi (0 : ℝ))) :
    Summable (fun m : ℕ+ ↦ a m / (max (m : ℕ) (n : ℕ) : ℝ)) ∧
      |hlpSeqOp a n| ≤ hlpRealOp (seqStep fun m ↦ |a m|) y := by
  let f : ℝ → ℝ := seqStep fun m ↦ |a m|
  have hy_le : y ≤ (n : ℝ) := hy.2
  have hhasSum : HasSum (fun m : ℕ+ ↦ ∫ x in unitIoc m, f x / max x y) (hlpRealOp f y) := by
    rw [hlpRealOp_def, ← iUnion_unitIoc_eq_Ioi]
    exact hasSum_integral_iUnion measurableSet_unitIoc pairwise_disjoint_unitIoc
      (by rwa [iUnion_unitIoc_eq_Ioi])
  have hterm_le : ∀ m : ℕ+,
      |a m / (max (m : ℕ) (n : ℕ) : ℝ)| ≤ ∫ x in unitIoc m, f x / max x y := by
    intro m
    have hmax_pos : (0 : ℝ) < (max (m : ℕ) (n : ℕ) : ℝ) := by
      have hm1 : (1 : ℕ) ≤ m := m.2
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (le_max_left _ _)))
    rw [abs_div, abs_of_pos hmax_pos]
    have hint_m : IntegrableOn (fun x ↦ f x / max x y) (unitIoc m) :=
      hint.mono_set (iUnion_unitIoc_eq_Ioi ▸ Set.subset_iUnion unitIoc m)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ |a m| / (max (m : ℕ) (n : ℕ) : ℝ)) (unitIoc m) :=
      integrableOn_const (by rw [volume_unitIoc]; exact ENNReal.one_ne_top)
    have hconst_eq : ∫ _ in unitIoc m, |a m| / (max (m : ℕ) (n : ℕ) : ℝ) =
        |a m| / (max (m : ℕ) (n : ℕ) : ℝ) := by
      rw [setIntegral_const, measureReal_def, volume_unitIoc, ENNReal.toReal_one, one_smul]
    rw [← hconst_eq]
    refine setIntegral_mono_on hconst_int hint_m (measurableSet_unitIoc m) fun x hx ↦ ?_
    have hx_pos : 0 < x := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast m.2
      linarith [hx.1]
    have hmax_le : max x y ≤ (max (m : ℕ) (n : ℕ) : ℝ) := max_le_max hx.2 hy_le
    dsimp only [f]
    rw [seqStep_eq_on_unitIoc (fun m ↦ |a m|) hx]
    exact div_le_div_of_nonneg_left (abs_nonneg _) (lt_max_of_lt_left hx_pos) hmax_le
  have hsum_abs : Summable fun m : ℕ+ ↦ |a m / (max (m : ℕ) (n : ℕ) : ℝ)| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hterm_le hhasSum.summable
  refine ⟨hsum_abs.of_abs, ?_⟩
  calc |hlpSeqOp a n|
      = ‖∑' m : ℕ+, a m / (max (m : ℕ) (n : ℕ) : ℝ)‖ := rfl
    _ ≤ ∑' m : ℕ+, ‖a m / (max (m : ℕ) (n : ℕ) : ℝ)‖ := norm_tsum_le_tsum_norm hsum_abs
    _ ≤ ∑' m : ℕ+, ∫ x in unitIoc m, f x / max x y :=
        hsum_abs.tsum_le_tsum hterm_le hhasSum.summable
    _ = hlpRealOp f y := hhasSum.tsum_eq

/-- Summability of the defining series of `hlpSeqOp a n` for every `a ∈ ℓ^q(ℕ+)` (`1 < q`) and
every `n : ℕ+`. -/
theorem hlpSeq_summable {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    {a : ℕ+ → ℝ} (ha : Memℓp a (ENNReal.ofReal q)) (n : ℕ+) :
    Summable (fun m : ℕ+ ↦ a m / (max (m : ℕ) (n : ℕ) : ℝ)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  let f : ℝ → ℝ := seqStep fun m ↦ |a m|
  have hae := hlpReal_ae_integrable hq hconj (seqStep_memLp hq0 ha)
  have hae_n : ∀ᵐ y ∂volume.restrict (unitIoc n),
      IntegrableOn (fun x ↦ f x / max x y) (Set.Ioi (0 : ℝ)) :=
    ae_mono (Measure.restrict_mono (iUnion_unitIoc_eq_Ioi ▸ Set.subset_iUnion unitIoc n) le_rfl) hae
  have : NeZero (volume.restrict (unitIoc n)) := by
    refine ⟨fun h ↦ ?_⟩
    have h1 : (volume.restrict (unitIoc n)) (unitIoc n) = 0 := by rw [h]; rfl
    rw [Measure.restrict_apply (measurableSet_unitIoc n), Set.inter_self, volume_unitIoc] at h1
    exact one_ne_zero h1
  obtain ⟨y, hy_int, hy_mem⟩ := (hae_n.and (ae_restrict_mem (measurableSet_unitIoc n))).exists
  exact (hlpSeq_abs_le_hlpReal_of_integrable hy_mem hy_int).1

/-- The discrete Hardy-Littlewood-Pólya inequality: for `1 < q` with conjugate `q'` and
`a ∈ ℓ^q(ℕ+)`, `hlpSeqOp a ∈ ℓ^q(ℕ+)` and `‖hlpSeqOp a‖_q ≤ (q + q') ‖a‖_q`. -/
theorem hlpSeq_norm_le {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    {a : ℕ+ → ℝ} (ha : Memℓp a (ENNReal.ofReal q)) :
    Memℓp (hlpSeqOp a) (ENNReal.ofReal q) ∧
      (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ (q + q') * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hq_enn0 : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.2 hq0
  let f : ℝ → ℝ := seqStep fun m ↦ |a m|
  have hf_mem := seqStep_memLp hq0 ha
  have hHf_mem := hlpReal_memLp hq hconj hf_mem
  have hae := hlpReal_ae_integrable hq hconj hf_mem
  have h_term_le : ∀ n : ℕ+,
      ENNReal.ofReal (|hlpSeqOp a n| ^ q) ≤ ∫⁻ y in unitIoc n, ‖hlpRealOp f y‖ₑ ^ q := by
    intro n
    have hae_n : ∀ᵐ y ∂volume.restrict (unitIoc n),
        IntegrableOn (fun x ↦ f x / max x y) (Set.Ioi (0 : ℝ)) :=
      ae_mono (Measure.restrict_mono (iUnion_unitIoc_eq_Ioi ▸ Set.subset_iUnion unitIoc n) le_rfl)
        hae
    have hconst : ENNReal.ofReal (|hlpSeqOp a n| ^ q) =
        ∫⁻ _ in unitIoc n, ENNReal.ofReal (|hlpSeqOp a n| ^ q) := by
      rw [setLIntegral_const, volume_unitIoc, mul_one]
    rw [hconst]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_n, ae_restrict_mem (measurableSet_unitIoc n)] with y hy_int hy_mem
    have hle := (hlpSeq_abs_le_hlpReal_of_integrable hy_mem hy_int).2
    have hnn : 0 ≤ hlpRealOp f y := (abs_nonneg _).trans hle
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    rw [Real.eNorm_of_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal hle
  have h_sum_enn : ∑' n : ℕ+, ENNReal.ofReal (|hlpSeqOp a n| ^ q) ≤
      ENNReal.ofReal ((q + q') ^ q * ∑' m : ℕ+, |a m| ^ q) := by
    have h_int_bound : ∫⁻ y in Set.Ioi (0 : ℝ), ‖hlpRealOp f y‖ₑ ^ q ≤
        ENNReal.ofReal ((q + q') ^ q * ∑' m : ℕ+, |a m| ^ q) := by
      have h_pow_norm : ∫⁻ y in Set.Ioi (0 : ℝ), ‖hlpRealOp f y‖ₑ ^ q =
          (eLpNorm (hlpRealOp f) (ENNReal.ofReal q) (volume.restrict (Set.Ioi (0 : ℝ)))) ^ q := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_enn0 ENNReal.ofReal_ne_top
          hHf_mem.aestronglyMeasurable, hq_toReal, ← ENNReal.rpow_mul,
          one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
      have h_eLp_le := hlpReal_norm_le hq hconj hf_mem.aestronglyMeasurable
      rw [seqStep_eLpNorm_eq hq0 ha, ← ENNReal.ofReal_mul (by linarith)] at h_eLp_le
      have h_pow := ENNReal.rpow_le_rpow h_eLp_le hq0.le
      rw [← h_pow_norm] at h_pow
      refine h_pow.trans_eq ?_
      have hsum_nn : 0 ≤ ∑' m : ℕ+, |a m| ^ q := tsum_nonneg fun m ↦ rpow_nonneg (abs_nonneg _) _
      rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (by linarith) (rpow_nonneg hsum_nn _)) hq0.le,
        mul_rpow (by linarith) (rpow_nonneg hsum_nn _), ← rpow_mul hsum_nn,
        one_div_mul_cancel hq0.ne', rpow_one]
    calc ∑' n : ℕ+, ENNReal.ofReal (|hlpSeqOp a n| ^ q)
        ≤ ∑' n : ℕ+, ∫⁻ y in unitIoc n, ‖hlpRealOp f y‖ₑ ^ q := tsum_le_tsum h_term_le
      _ = ∫⁻ y in Set.Ioi (0 : ℝ), ‖hlpRealOp f y‖ₑ ^ q := by
          rw [← iUnion_unitIoc_eq_Ioi, lintegral_iUnion measurableSet_unitIoc
            pairwise_disjoint_unitIoc]
      _ ≤ ENNReal.ofReal ((q + q') ^ q * ∑' m : ℕ+, |a m| ^ q) := h_int_bound
  have hsum_out : Summable fun n : ℕ+ ↦ |hlpSeqOp a n| ^ q := by
    have hnn_eq : (fun n : ℕ+ ↦ ENNReal.ofReal (|hlpSeqOp a n| ^ q)) =
        fun n ↦ ((‖hlpSeqOp a n‖₊ ^ q : ℝ≥0) : ℝ≥0∞) := by
      ext n
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le, ← Real.eNorm_eq_ofReal_abs,
        eNorm_eq_nnNorm, ENNReal.coe_rpow_of_nonneg _ hq0.le]
    have hne_top : (∑' n : ℕ+, ((‖hlpSeqOp a n‖₊ ^ q : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := by
      rw [← hnn_eq]
      exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h_sum_enn
    have hnn_sum : Summable fun n : ℕ+ ↦ (‖hlpSeqOp a n‖₊ ^ q : ℝ≥0) :=
      ENNReal.tsum_coe_ne_top_iff_summable.1 hne_top
    simpa [NNReal.coe_rpow, coe_nnNorm, Real.norm_eq_abs] using NNReal.summable_coe.2 hnn_sum
  have hmem_out : Memℓp (hlpSeqOp a) (ENNReal.ofReal q) := by
    rw [memℓp_gen_iff (by simpa [hq_toReal] using hq0)]
    simpa [hq_toReal, Real.norm_eq_abs] using hsum_out
  refine ⟨hmem_out, ?_⟩
  have hsum_real_le : ∑' n : ℕ+, |hlpSeqOp a n| ^ q ≤
      (q + q') ^ q * ∑' m : ℕ+, |a m| ^ q := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rpow_nonneg (by linarith) _)
      (tsum_nonneg fun m ↦ rpow_nonneg (abs_nonneg _) _)),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ rpow_nonneg (abs_nonneg _) _) hsum_out]
    exact h_sum_enn
  have hroot := Real.rpow_le_rpow (tsum_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _)
    hsum_real_le (one_div_nonneg.2 hq0.le)
  refine hroot.trans_eq ?_
  have hsum_nn : 0 ≤ ∑' m : ℕ+, |a m| ^ q := tsum_nonneg fun m ↦ rpow_nonneg (abs_nonneg _) _
  rw [mul_rpow (rpow_nonneg (by linarith) _) hsum_nn, ← rpow_mul (by linarith),
    mul_one_div_cancel hq0.ne', rpow_one]

end DiscreteHLPUpper

section DiscreteHLPLower

private def hlpSeqTest (q ε : ℝ) (m : ℕ+) : ℝ :=
  (m : ℝ) ^ (-1 / q - ε)

private theorem hlpSeqTest_memℓp {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    Memℓp (hlpSeqTest q ε) (ENNReal.ofReal q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  rw [memℓp_gen_iff (by simpa [hq_toReal] using hq0)]
  have hnat : Summable fun m : ℕ ↦ ((m : ℝ) ^ (1 + q * ε))⁻¹ :=
    Real.summable_nat_rpow_inv.2 (by nlinarith)
  refine (hnat.comp_injective PNat.coe_injective).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
  dsimp only [Function.comp_def]
  rw [hq_toReal, Real.norm_eq_abs, hlpSeqTest, abs_of_nonneg (rpow_nonneg hm0.le _),
    ← rpow_mul hm0.le, ← rpow_neg hm0.le]
  have hexp : (-1 / q - ε) * q = -(1 + q * ε) := by field_simp [hq0.ne']; ring
  rw [hexp]

private theorem hlpSeqTest_tsum_le {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    ∑' m : ℕ+, |hlpSeqTest q ε m| ^ q ≤ 1 + 1 / (q * ε) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hsum_a : Summable fun m : ℕ+ ↦ |hlpSeqTest q ε m| ^ q := by
    have h := (hlpSeqTest_memℓp hq hε).summable (by simpa [hq_toReal] using hq0)
    simpa [hq_toReal, Real.norm_eq_abs] using h
  have hpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - q * ε)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by nlinarith) zero_lt_one
  have hhasSum_int : HasSum (fun k : ℕ+ ↦ ∫ x in unitIocRight k, x ^ (-1 - q * ε))
      (1 / (q * ε)) := by
    have hval : ∫ x in Set.Ioi (1 : ℝ), x ^ (-1 - q * ε) = 1 / (q * ε) := by
      rw [integral_Ioi_rpow_of_lt (by nlinarith) zero_lt_one]
      have hadd : -1 - q * ε + 1 = -(q * ε) := by ring
      rw [hadd, Real.one_rpow, div_neg, neg_div, neg_neg]
    rw [← hval, ← iUnion_unitIocRight_eq_Ioi]
    exact hasSum_integral_iUnion measurableSet_unitIocRight pairwise_disjoint_unitIocRight
      (by rwa [iUnion_unitIocRight_eq_Ioi])
  have hsum_shift : Summable fun k : ℕ+ ↦ |hlpSeqTest q ε (k + 1)| ^ q :=
    hsum_a.comp_injective fun _ _ h ↦ by simpa using h
  have htsum_split : ∑' m : ℕ+, |hlpSeqTest q ε m| ^ q =
      |hlpSeqTest q ε 1| ^ q + ∑' k : ℕ+, |hlpSeqTest q ε (k + 1)| ^ q := by
    let e : ℕ ≃ ℕ+ := Equiv.pnatEquivNat.symm
    have he0 : e 0 = 1 := rfl
    have he_succ : ∀ k : ℕ, e (k + 1) = e k + 1 := fun k ↦ by
      apply PNat.coe_injective
      simp [e, Equiv.pnatEquivNat]
    have hsum_nat_shift : Summable fun k : ℕ ↦ |hlpSeqTest q ε (e (k + 1))| ^ q :=
      (hsum_a.comp_injective e.injective).comp_injective Nat.succ_injective
    have h_zero_add :=
      HasSum.zero_add (f := fun k ↦ |hlpSeqTest q ε (e k)| ^ q) hsum_nat_shift.hasSum
    rw [he0] at h_zero_add
    have h1 := h_zero_add.tsum_eq
    rw [e.tsum_eq (fun m : ℕ+ ↦ |hlpSeqTest q ε m| ^ q)] at h1
    have h2 : ∑' k : ℕ, |hlpSeqTest q ε (e (k + 1))| ^ q =
        ∑' k : ℕ+, |hlpSeqTest q ε (k + 1)| ^ q := by
      simp_rw [he_succ]
      exact e.tsum_eq (fun k : ℕ+ ↦ |hlpSeqTest q ε (k + 1)| ^ q)
    rw [← h2]
    exact h1
  have h1 : |hlpSeqTest q ε 1| ^ q = 1 := by simp [hlpSeqTest]
  have h_le : ∀ k : ℕ+, |hlpSeqTest q ε (k + 1)| ^ q ≤
      ∫ x in unitIocRight k, x ^ (-1 - q * ε) := by
    intro k
    have hval : |hlpSeqTest q ε (k + 1)| ^ q = ((k : ℝ) + 1) ^ (-1 - q * ε) := by
      have hcast : ((k + 1 : ℕ+) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
      rw [hlpSeqTest, hcast, abs_of_nonneg (rpow_nonneg (by positivity) _),
        ← rpow_mul (by positivity)]
      congr 1
      field_simp [hq0.ne']
    rw [hval]
    have hint_k := hpow_int.mono_set (iUnion_unitIocRight_eq_Ioi ▸ Set.subset_iUnion unitIocRight k)
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ ((k : ℝ) + 1) ^ (-1 - q * ε))
        (unitIocRight k) :=
      integrableOn_const (by rw [volume_unitIocRight]; exact ENNReal.one_ne_top)
    have hconst_eq : ∫ _ in unitIocRight k, ((k : ℝ) + 1) ^ (-1 - q * ε) =
        ((k : ℝ) + 1) ^ (-1 - q * ε) := by
      rw [setIntegral_const, measureReal_def, volume_unitIocRight, ENNReal.toReal_one, one_smul]
    rw [← hconst_eq]
    refine setIntegral_mono_on hconst_int hint_k (measurableSet_unitIocRight k) fun x hx ↦ ?_
    have hx_pos : 0 < x := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast k.2
      exact hk_pos.trans hx.1
    exact Real.rpow_le_rpow_of_nonpos hx_pos hx.2 (by nlinarith)
  rw [htsum_split, h1]
  refine add_le_add_right ?_ 1
  rw [← hhasSum_int.tsum_eq]
  exact hsum_shift.tsum_le_tsum h_le hhasSum_int.summable

private theorem hlpReal_le_hlpSeqTest_on_unitIocRight {q q' ε : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hε : 0 < ε) {n : ℕ+} {y : ℝ} (hy : y ∈ unitIocRight n) :
    hlpRealOp (hlpTestFun q ε) y ≤ hlpSeqOp (hlpSeqTest q ε) n := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.2
  have hy0 : 0 < y := zero_lt_one.trans (hn1.trans_lt hy.1)
  have hint_Ioi : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / q - ε) / max x y) (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ x ^ (-1 - 1 / q - ε)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [one_div_pos.2 hq0]) zero_lt_one
    refine hdom.mono' ?_ ?_
    · refine ((ContinuousOn.rpow_const continuousOn_id fun x hx ↦
        Or.inl (zero_lt_one.trans hx).ne').div
        (Continuous.continuousOn (continuous_id.max continuous_const))
        fun x hx ↦ ne_of_gt (lt_max_of_lt_left (zero_lt_one.trans hx))).aestronglyMeasurable
        measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := zero_lt_one.trans (mem_Ioi.1 hx)
      rw [Real.norm_of_nonneg (div_nonneg (rpow_nonneg hx0.le _) (le_max_of_le_left hx0.le))]
      have hdiv : x ^ (-1 / q - ε) / max x y ≤ x ^ (-1 / q - ε) / x :=
        div_le_div_of_nonneg_left (rpow_nonneg hx0.le _) hx0 (le_max_left x y)
      refine hdiv.trans_eq ?_
      rw [div_eq_mul_inv, mul_comm _ x⁻¹, ← rpow_neg_one, ← rpow_add hx0]
      congr 1
      ring
  have hhasSum : HasSum (fun m : ℕ+ ↦ ∫ x in unitIocRight m, x ^ (-1 / q - ε) / max x y)
      (hlpRealOp (hlpTestFun q ε) y) := by
    rw [hlpTestFun_Ioi_one_eq, ← iUnion_unitIocRight_eq_Ioi]
    exact hasSum_integral_iUnion measurableSet_unitIocRight pairwise_disjoint_unitIocRight
      (by rwa [iUnion_unitIocRight_eq_Ioi])
  have hterm_le : ∀ m : ℕ+,
      ∫ x in unitIocRight m, x ^ (-1 / q - ε) / max x y ≤
        hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ) := by
    intro m
    have hint_m := hint_Ioi.mono_set (iUnion_unitIocRight_eq_Ioi ▸ Set.subset_iUnion unitIocRight m)
    have hconst_int : IntegrableOn
        (fun _ : ℝ ↦ hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ)) (unitIocRight m) :=
      integrableOn_const (by rw [volume_unitIocRight]; exact ENNReal.one_ne_top)
    have hconst_eq : ∫ _ in unitIocRight m, hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ) =
        hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ) := by
      rw [setIntegral_const, measureReal_def, volume_unitIocRight, ENNReal.toReal_one, one_smul]
    rw [← hconst_eq]
    refine setIntegral_mono_on hint_m hconst_int (measurableSet_unitIocRight m) fun x hx ↦ ?_
    have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast m.2
    have hmax_pos : (0 : ℝ) < (max (m : ℕ) (n : ℕ) : ℝ) := by
      have hm1 : (1 : ℕ) ≤ m := m.2
      exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hm1.trans (le_max_left _ _)))
    have hnum_le : x ^ (-1 / q - ε) ≤ hlpSeqTest q ε m := by
      refine Real.rpow_le_rpow_of_nonpos hm0 hx.1.le ?_
      rw [neg_div]
      linarith [one_div_pos.2 hq0]
    have hden_le : (max (m : ℕ) (n : ℕ) : ℝ) ≤ max x y := max_le_max hx.1.le hy.1.le
    calc x ^ (-1 / q - ε) / max x y
        ≤ hlpSeqTest q ε m / max x y :=
          div_le_div_of_nonneg_right hnum_le (hmax_pos.le.trans hden_le)
      _ ≤ hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (rpow_nonneg hm0.le _) hmax_pos hden_le
  have hsum_seq : Summable fun m : ℕ+ ↦ hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ) :=
    hlpSeq_summable hq hconj (hlpSeqTest_memℓp hq hε) n
  calc hlpRealOp (hlpTestFun q ε) y
      = ∑' m : ℕ+, ∫ x in unitIocRight m, x ^ (-1 / q - ε) / max x y := hhasSum.tsum_eq.symm
    _ ≤ ∑' m : ℕ+, hlpSeqTest q ε m / (max (m : ℕ) (n : ℕ) : ℝ) :=
        hhasSum.summable.tsum_le_tsum hterm_le hsum_seq
    _ = hlpSeqOp (hlpSeqTest q ε) n := rfl

private theorem hlpSeqTest_lower_lp_bound {q q' R ε C : ℝ} (hq : 1 < q)
    (hconj : q.HolderConjugate q') (hR : 1 < R) (hε0 : 0 < ε) (hε1 : ε < 1 / q')
    (hC0 : 0 ≤ C)
    (hC : (∑' n : ℕ+, |hlpSeqOp (hlpSeqTest q ε) n| ^ q) ^ (1 / q) ≤
      C * (∑' m : ℕ+, |hlpSeqTest q ε m| ^ q) ^ (1 / q)) :
    hlpCutoffVal q q' R ε * R ^ (-ε) ≤ C * (q * ε + 1) ^ (1 / q) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hR0 : 0 < R := zero_lt_one.trans hR
  have hM0 : 0 ≤ hlpCutoffVal q q' R ε := hlpCutoffVal_nonneg hq hR hε0 hε1
  have h_mid_enn : ∫⁻ y in Set.Ioi (1 : ℝ), ‖hlpRealOp (hlpTestFun q ε) y‖ₑ ^ q ≤
      ∑' n : ℕ+, ENNReal.ofReal (|hlpSeqOp (hlpSeqTest q ε) n| ^ q) := by
    rw [← iUnion_unitIocRight_eq_Ioi,
      lintegral_iUnion measurableSet_unitIocRight pairwise_disjoint_unitIocRight]
    refine tsum_le_tsum fun n ↦ ?_
    have hconst : ∫⁻ _ in unitIocRight n, ENNReal.ofReal (|hlpSeqOp (hlpSeqTest q ε) n| ^ q) =
        ENNReal.ofReal (|hlpSeqOp (hlpSeqTest q ε) n| ^ q) := by
      rw [setLIntegral_const, volume_unitIocRight, mul_one]
    rw [← hconst]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_unitIocRight n)] with y hy
    have hle := hlpReal_le_hlpSeqTest_on_unitIocRight hq hconj hε0 hy
    have hnn : 0 ≤ hlpRealOp (hlpTestFun q ε) y := by
      refine hlpRealOp_nonneg fun x hx ↦ ?_
      by_cases hx1 : x ∈ Set.Ioi (1 : ℝ)
      · simp [hlpTestFun, hx1, rpow_nonneg (mem_Ioi.1 hx).le]
      · simp [hlpTestFun, hx1]
    rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
    refine ENNReal.rpow_le_rpow ?_ hq0.le
    rw [Real.eNorm_of_nonneg hnn]
    exact ENNReal.ofReal_le_ofReal (hle.trans (le_abs_self _))
  have hmem_out := (hlpSeq_norm_le hq hconj (hlpSeqTest_memℓp hq hε0)).1
  have h_sum_out : Summable fun n : ℕ+ ↦ |hlpSeqOp (hlpSeqTest q ε) n| ^ q := by
    have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
    have h := hmem_out.summable (by simpa [hq_toReal] using hq0)
    simpa [hq_toReal, Real.norm_eq_abs] using h
  have h_enn_le : ENNReal.ofReal (hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε))) ≤
      ENNReal.ofReal (∑' n : ℕ+, |hlpSeqOp (hlpSeqTest q ε) n| ^ q) := by
    refine (hlpTestFun_IoiR_lintegral_le hq hconj hR hε0 hε1).trans
      ((lintegral_mono_set (Set.Ioi_subset_Ioi hR.le)).trans (h_mid_enn.trans_eq ?_))
    exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ rpow_nonneg (abs_nonneg _) _) h_sum_out).symm
  have h_real_le : hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε)) ≤
      ∑' n : ℕ+, |hlpSeqOp (hlpSeqTest q ε) n| ^ q :=
    (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _)).1 h_enn_le
  have h_C_pow : ∑' n : ℕ+, |hlpSeqOp (hlpSeqTest q ε) n| ^ q ≤
      C ^ q * ∑' m : ℕ+, |hlpSeqTest q ε m| ^ q := by
    have hsum_nn : 0 ≤ ∑' m : ℕ+, |hlpSeqTest q ε m| ^ q :=
      tsum_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _
    have hpow := Real.rpow_le_rpow
      (rpow_nonneg (tsum_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _) _) hC hq0.le
    rw [← rpow_mul (tsum_nonneg fun _ ↦ rpow_nonneg (abs_nonneg _) _),
      one_div_mul_cancel hq0.ne', rpow_one, mul_rpow hC0 (rpow_nonneg hsum_nn _),
      ← rpow_mul hsum_nn, one_div_mul_cancel hq0.ne', rpow_one] at hpow
    exact hpow
  have h_comb := h_real_le.trans (h_C_pow.trans (mul_le_mul_of_nonneg_left
    (hlpSeqTest_tsum_le hq hε0) (rpow_nonneg hC0 _)))
  have hqε_pos : 0 < q * ε := mul_pos hq0 hε0
  have hpos_den : 0 < 1 / (q * ε) := one_div_pos.2 hqε_pos
  have h_mul_form : hlpCutoffVal q q' R ε ^ q * R ^ (-q * ε) * (1 / (q * ε)) ≤
      C ^ q * (q * ε + 1) * (1 / (q * ε)) := by
    have h1 : 1 + 1 / (q * ε) = (q * ε + 1) * (1 / (q * ε)) := by field_simp [hqε_pos.ne']
    rw [h1] at h_comb
    linarith [show hlpCutoffVal q q' R ε ^ q * (R ^ (-q * ε) / (q * ε)) =
      hlpCutoffVal q q' R ε ^ q * R ^ (-q * ε) * (1 / (q * ε)) by ring,
      show C ^ q * ((q * ε + 1) * (1 / (q * ε))) = C ^ q * (q * ε + 1) * (1 / (q * ε)) by ring]
  have h_pow_lhs : (hlpCutoffVal q q' R ε * R ^ (-ε)) ^ q ≤ (C * (q * ε + 1) ^ (1 / q)) ^ q := by
    refine Eq.trans_le ?_ ((le_of_mul_le_mul_right h_mul_form hpos_den).trans_eq ?_)
    · rw [mul_rpow hM0 (rpow_nonneg hR0.le _), ← rpow_mul hR0.le]
      ring_nf
    · rw [mul_rpow hC0 (rpow_nonneg (by positivity) _), ← rpow_mul (by positivity),
        one_div_mul_cancel hq0.ne', rpow_one]
  have hroot := Real.rpow_le_rpow
    (rpow_nonneg (mul_nonneg hM0 (rpow_nonneg hR0.le _)) _) h_pow_lhs (one_div_nonneg.2 hq0.le)
  rwa [← rpow_mul (mul_nonneg hM0 (rpow_nonneg hR0.le _)), mul_one_div_cancel hq0.ne', rpow_one,
    ← rpow_mul (mul_nonneg hC0 (rpow_nonneg (by positivity) _)), mul_one_div_cancel hq0.ne',
    rpow_one] at hroot

private theorem hlpSeq_norm_ge {q q' C : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q')
    (hC0 : 0 ≤ C)
    (hC : ∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
      (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ C * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q)) :
    q + q' ≤ C := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hR_le : ∀ R : ℝ, 1 < R → q' * (1 - (1 / R) ^ (1 / q')) + q ≤ C := by
    intro R hR
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        hlpCutoffVal q q' R ε * R ^ (-ε) ≤ C * (q * ε + 1) ^ (1 / q) := by
      filter_upwards [Ioo_mem_nhdsGT (one_div_pos.2 hq'0)] with ε hε
      exact hlpSeqTest_lower_lp_bound hq hconj hR hε.1 hε.2 hC0 (hC _ (hlpSeqTest_memℓp hq hε.1))
    have ht_rhs : Tendsto (fun ε : ℝ ↦ C * (q * ε + 1) ^ (1 / q))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds C) := by
      have ht_id : Tendsto (fun ε : ℝ ↦ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        continuousWithinAt_id
      have ht_base : Tendsto (fun ε : ℝ ↦ q * ε + 1) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa only [mul_zero, zero_add] using
          ((tendsto_const_nhds (x := q)).mul ht_id).add tendsto_const_nhds
      have ht_pow : Tendsto (fun ε : ℝ ↦ (q * ε + 1) ^ (1 / q))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        simpa only [Real.one_rpow] using ht_base.rpow_const (Or.inl one_ne_zero)
      simpa only [mul_one] using tendsto_const_nhds.mul ht_pow
    exact le_of_tendsto_of_tendsto (hlpCutoffVal_tendsto_mul hq hconj hR) ht_rhs hev
  exact le_of_tendsto (hlpCutoffVal_tendsto_R hconj)
    (eventually_gt_atTop 1 |>.mono fun R hR ↦ hR_le R hR)

end DiscreteHLPLower

section DiscreteHLPMain

/-- **Discrete Hardy-Littlewood-Pólya theorem** (`ℓ^q(ℕ+) → ℓ^q(ℕ+)`): for `1 < q` with
Hölder conjugate `q'`, the operator `hlpSeqOp` is bounded on `ℓ^q(ℕ+)` and its operator norm
equals `q + q'`. -/
theorem hlpSeq_bounded_and_norm {q q' : ℝ} (hq : 1 < q) (hconj : q.HolderConjugate q') :
    IsHlpSeqBounded q ∧ hlpSeqOpNorm q = q + q' := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq'0 : 0 < q' := hconj.symm.pos
  have hbound : IsHlpSeqBounded q :=
    ⟨fun a ha ↦ ⟨hlpSeq_summable hq hconj ha, (hlpSeq_norm_le hq hconj ha).1⟩,
      q + q', by linarith, fun a ha ↦ (hlpSeq_norm_le hq hconj ha).2⟩
  refine ⟨hbound, ?_⟩
  rw [hlpSeqOpNorm_def]
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧
    ∀ a : ℕ+ → ℝ, Memℓp a (ENNReal.ofReal q) →
      (∑' n : ℕ+, |hlpSeqOp a n| ^ q) ^ (1 / q) ≤ C * (∑' m : ℕ+, |a m| ^ q) ^ (1 / q)}
  have hmem : q + q' ∈ S := ⟨by linarith, fun a ha ↦ (hlpSeq_norm_le hq hconj ha).2⟩
  exact le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ hmem)
    (le_csInf ⟨q + q', hmem⟩ fun C hC ↦ hlpSeq_norm_ge hq hconj hC.1 hC.2)

end DiscreteHLPMain

end Papers.arxiv_2505_09335

end
