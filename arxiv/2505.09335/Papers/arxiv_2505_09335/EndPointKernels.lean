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

public import Mathlib.Basic.ENNReal.Holder
public import Papers.arxiv_2505_09335.KernelIntegrals

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Endpoint Integral Operator Lemmas and $L^1_\alpha \to L^\infty$, $L^\infty \to L^\infty$ Bounds

This module formalizes the endpoint integral operator characterizations (Lemmas 2.1 and 2.3 and
their $q = 1$, $q = \infty$ remarks, Remarks 2.2 and 2.4) together with the endpoint boundedness
and norm theorems for the $p$-adic Hardy--Littlewood--Pólya-type operator $H_{\lambda, \mu, \nu}$
from $L^1_\alpha$ to $L^\infty$ (Theorem 1.4 and Section 4.1) and on $L^\infty$ (repaired
Theorem 1.8 and explicit counterexamples to the published version).

## Main declarations

* `integralOp_bounded_L1_iff`, `integralOpNorm_L1_eq`, `integralOp_bounded_L1_self_iff`,
  `integralOpNorm_L1_self_eq`: necessary and sufficient condition and exact operator norm for
  $L^q \to L^1$ ($1 \le q < \infty$) and $L^1 \to L^1$ integral operators.
* `integralOp_bounded_Linf_iff`, `integralOpNorm_Linf_eq`, `integralOp_bounded_Linf_self_iff`,
  `integralOpNorm_Linf_self_eq`: necessary and sufficient condition and exact operator norm for
  $L^\infty \to L^q$ ($1 \le q \le \infty$) and $L^\infty \to L^\infty$ integral operators.
* `hlp_L1_to_Linf_necessity`, `hlp_bounded_L1_to_Linf_iff`, `hlp_bounded_L1_to_Linf_iff_nu`:
  exact parameter characterization of $H_{\lambda, \mu, \nu} : L^1_\alpha \to L^\infty$.
* `hlp_bounded_Linf_to_Linf_iff`, `hlp_bounded_Linf_to_Linf_iff_mu`,
  `hlpOpNorm_Linf_to_Linf_eq`, `hlpOpNorm_Linf_to_Linf_eq_explicit`: repaired necessary and
  sufficient condition and exact operator norm for $H_{\lambda, \mu, \nu} : L^\infty \to L^\infty$.
* `th5_counterexample_unbounded`, `th5_counterexample_bounded_nonpos_mu`,
  `th5_counterexample_norm_mismatch`: counterexamples disproving the published
  $L^\infty \to L^\infty$ boundedness conditions and norm formula.

## Source correspondence

* `HLP-p-adic.tex`, Section 2 (Lemma 2.1 & Remark 2.2 at `HLP-p-adic.tex:285-297`, Lemma 2.3 &
  Remark 2.4 at `HLP-p-adic.tex:300-311`).
* `HLP-p-adic.tex`, Section 1 (Theorem 1.4 at `HLP-p-adic.tex:200-216`) and Section 4.1
  (Lemma 4.1 and proof of Theorem 1.4 at `HLP-p-adic.tex:681-777`).
* `HLP-p-adic.tex`, Section 1 (Theorem 1.8 at `HLP-p-adic.tex:260-278`) and Section 6
  (`HLP-p-adic.tex:889-917`, repaired statement and norm): the source proof applies Lemma 2.3 to
  $\int_{\mathbb{Q}_p^*} k_{\lambda,\mu,\nu}(x,y)\,dy$ instead of
  $\int_{\mathbb{Q}_p^*} k_{\lambda,\mu,\nu}(x,y)\,dx$, producing the incorrect condition
  $0 < \nu + 1 < \lambda$ ($0 < \mu < \lambda$) and norm $C_p(\nu, \lambda)$. The sharp condition
  is $0 < \nu < \lambda$ ($-1 < \mu < \lambda - 1$) with operator norm $C_p(\mu, \lambda)$; see
  `th5_counterexample_unbounded`, `th5_counterexample_bounded_nonpos_mu`, and
  `th5_counterexample_norm_mismatch`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_09335

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma prime_one_lt_real : (1 : ℝ) < (p : ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

private lemma prime_pos_real : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans prime_one_lt_real

private lemma one_sub_prime_inv_pos : 0 < 1 - (p : ℝ)⁻¹ :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ prime_one_lt_real)

private lemma exists_zpow_rpow_gt_of_pos_nat {θ : ℝ} (hθ : 0 < θ) (B : ℝ) :
    ∃ n : ℕ, B < ((p : ℝ) ^ (n : ℤ)) ^ θ := by
  have hbase : 1 < (p : ℝ) ^ θ := Real.one_lt_rpow prime_one_lt_real hθ
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hbase
  refine ⟨n, ?_⟩
  rw [zpow_natCast, ← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_mul prime_pos_real.le,
    mul_comm (n : ℝ) θ, Real.rpow_mul prime_pos_real.le, Real.rpow_natCast]
  exact hn

private lemma exists_zpow_rpow_gt_of_neg_nat {θ : ℝ} (hθ : θ < 0) (B : ℝ) :
    ∃ n : ℕ, B < ((p : ℝ) ^ (-(n : ℤ))) ^ θ := by
  have hbase : 1 < (p : ℝ) ^ (-θ) := Real.one_lt_rpow prime_one_lt_real (neg_pos.mpr hθ)
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hbase
  refine ⟨n, ?_⟩
  have hpn : (0 : ℝ) ≤ (p : ℝ) ^ n := pow_nonneg prime_pos_real.le n
  rw [zpow_neg, zpow_natCast, Real.inv_rpow hpn, ← Real.rpow_neg hpn,
    ← Real.rpow_natCast (p : ℝ) n, ← Real.rpow_mul prime_pos_real.le,
    mul_comm (n : ℝ) (-θ), Real.rpow_mul prime_pos_real.le, Real.rpow_natCast]
  exact hn

private lemma exists_zpow_rpow_gt {θ : ℝ} (hθ : θ ≠ 0) (B : ℝ) :
    ∃ k : ℤ, B < ((p : ℝ) ^ k) ^ θ := by
  rcases lt_or_gt_of_ne hθ with hneg | hpos
  · obtain ⟨n, hn⟩ := exists_zpow_rpow_gt_of_neg_nat (p := p) hneg B
    exact ⟨-(n : ℤ), hn⟩
  · obtain ⟨n, hn⟩ := exists_zpow_rpow_gt_of_pos_nat (p := p) hpos B
    exact ⟨(n : ℤ), hn⟩

section MeasureHelpers

variable [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma lintegral_ofReal_eq_enorm_integral {h : ℚ_[p] → ℝ}
    (h_nn : ∀ y, 0 ≤ h y) (h_int : Integrable h (padicHaar p)) :
    ∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p) = ‖∫ y, h y ∂(padicHaar p)‖ₑ := by
  have heq : (fun y ↦ ENNReal.ofReal (h y)) = fun y ↦ ‖h y‖ₑ := by
    ext y
    rw [← ofReal_norm, Real.norm_of_nonneg (h_nn y)]
  have h_fin : ∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p) < ∞ := by
    have hfi := h_int.hasFiniteIntegral
    rw [HasFiniteIntegral] at hfi
    simpa only [heq] using hfi
  have hint_eq : ∫ y, h y ∂(padicHaar p) = (∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (.of_forall h_nn) h_int.aestronglyMeasurable
  have hint_nn : 0 ≤ ∫ y, h y ∂(padicHaar p) := integral_nonneg h_nn
  rw [← ofReal_norm, Real.norm_of_nonneg hint_nn, hint_eq, ENNReal.ofReal_toReal h_fin.ne]

private lemma integrable_of_aestronglyMeasurable_of_lintegral_ofReal_lt_top {h : ℚ_[p] → ℝ}
    (h_nn : ∀ y, 0 ≤ h y) (h_meas : AEStronglyMeasurable h (padicHaar p))
    (h_fin : ∫⁻ y, ENNReal.ofReal (h y) ∂(padicHaar p) < ∞) :
    Integrable h (padicHaar p) := by
  refine ⟨h_meas, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun y ↦ ‖h y‖ₑ) = fun y ↦ ENNReal.ofReal (h y) := by
    ext y
    rw [← ofReal_norm, Real.norm_of_nonneg (h_nn y)]
  simpa only [heq] using h_fin

private lemma exists_mem_padicSphere_of_ae (k : ℤ) {P : ℚ_[p] → Prop}
    (hP : ∀ᵐ y ∂(padicHaar p), P y) :
    ∃ y ∈ padicSphere p k, P y := by
  by_contra! hno
  have hdisj : padicSphere p k ⊆ {y : ℚ_[p] | ¬ P y} := fun y hy ↦ hno y hy
  have hzero : padicHaar p (padicSphere p k) = 0 :=
    measure_mono_null hdisj (ae_iff.mp hP)
  exact (padicHaar_padicSphere_pos (p := p) k).ne' hzero

private lemma setIntegral_padicSphere_le {h : ℚ_[p] → ℝ} (h_nn : ∀ x, 0 ≤ h x)
    (h_int : Integrable h (padicHaar p)) (k : ℤ) :
    ∫ x in padicSphere p k, h x ∂(padicHaar p) ≤ ∫ x, h x ∂(padicHaar p) :=
  setIntegral_le_integral h_int (.of_forall h_nn)

end MeasureHelpers

end Helpers

/-! ### Continuous Essential-Supremum Bridge and $L^q \to L^1$ Integral Operators -/

section EndpointL1

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- For a nonnegative function $g$ continuous on $\mathbb{Q}_p^*$, membership in $L^\infty$
is equivalent to boundedness above on $\mathbb{Q}_p^*$. -/
theorem memLp_top_iff_bddAbove_of_continuousOn {g : ℚ_[p] → ℝ}
    (hg_cont : ContinuousOn g ({(0 : ℚ_[p])}ᶜ)) (hg_nn : ∀ x : ℚ_[p], x ≠ 0 → 0 ≤ g x) :
    MemLp g ∞ (padicHaar p) ↔ BddAbove (g '' {(0 : ℚ_[p])}ᶜ) := by
  have hopen : IsOpen ({(0 : ℚ_[p])}ᶜ : Set ℚ_[p]) := isClosed_singleton.isOpen_compl
  have hg_meas : AEStronglyMeasurable g (padicHaar p) := by
    rw [← padicHaar_restrict_compl_zero p]
    exact hg_cont.aestronglyMeasurable hopen.measurableSet
  constructor
  · intro hg_mem
    refine ⟨(eLpNorm g ∞ (padicHaar p)).toReal, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    by_contra! hgt
    let U : Set ℚ_[p] := {(0 : ℚ_[p])}ᶜ ∩ g ⁻¹' Set.Ioi (eLpNorm g ∞ (padicHaar p)).toReal
    have hxU : x ∈ U := ⟨hx, hgt⟩
    have hU_open : IsOpen U := hg_cont.isOpen_inter_preimage hopen isOpen_Ioi
    have hU_pos : 0 < padicHaar p U := hU_open.measure_pos (padicHaar p) ⟨x, hxU⟩
    have hae : ∀ᵐ y ∂(padicHaar p), ‖g y‖ₑ ≤ eLpNorm g ∞ (padicHaar p) := by
      rw [eLpNorm_exponent_top hg_meas]
      exact ae_le_eLpNormEssSup
    have hle_ae : ∀ᵐ y ∂(padicHaar p), g y ≤ (eLpNorm g ∞ (padicHaar p)).toReal := by
      filter_upwards [hae, ae_ne_zero_padicHaar p] with y hy hy0
      have h1 : ENNReal.ofReal (g y) ≤ eLpNorm g ∞ (padicHaar p) := by
        simpa [← ofReal_norm, Real.norm_of_nonneg (hg_nn y hy0)] using hy
      exact (ENNReal.ofReal_le_iff_le_toReal hg_mem.eLpNorm_lt_top.ne).mp h1
    have hU_sub : U ⊆ {y : ℚ_[p] | ¬ g y ≤ (eLpNorm g ∞ (padicHaar p)).toReal} :=
      fun _ hy ↦ not_le_of_gt hy.2
    exact hU_pos.ne' (measure_mono_null hU_sub (ae_iff.mp hle_ae))
  · rintro ⟨M, hM⟩
    refine memLp_top_of_bound hg_meas (max M 0) ?_
    filter_upwards [ae_ne_zero_padicHaar p] with x hx
    rw [Real.norm_of_nonneg (hg_nn x hx)]
    exact le_trans (hM ⟨x, hx, rfl⟩) (le_max_left M 0)

/-- For a nonnegative function $g$ continuous on $\mathbb{Q}_p^*$ and in $L^\infty$,
its $L^\infty$ norm equals $\sup_{x \in \mathbb{Q}_p^*} g(x)$. -/
theorem eLpNorm_top_eq_sSup_of_continuousOn {g : ℚ_[p] → ℝ}
    (hg_cont : ContinuousOn g ({(0 : ℚ_[p])}ᶜ)) (hg_nn : ∀ x : ℚ_[p], x ≠ 0 → 0 ≤ g x)
    (hg_mem : MemLp g ∞ (padicHaar p)) :
    (eLpNorm g ∞ (padicHaar p)).toReal = sSup (g '' {(0 : ℚ_[p])}ᶜ) := by
  have hbdd : BddAbove (g '' {(0 : ℚ_[p])}ᶜ) :=
    (memLp_top_iff_bddAbove_of_continuousOn hg_cont hg_nn).mp hg_mem
  have hne : (g '' {(0 : ℚ_[p])}ᶜ).Nonempty := ⟨g 1, 1, one_ne_zero, rfl⟩
  have hopen : IsOpen ({(0 : ℚ_[p])}ᶜ : Set ℚ_[p]) := isClosed_singleton.isOpen_compl
  have hg_meas : AEStronglyMeasurable g (padicHaar p) := hg_mem.aestronglyMeasurable
  refine le_antisymm ?_ ?_
  · have hbound : ∀ᵐ x ∂(padicHaar p), ‖g x‖ ≤ sSup (g '' {(0 : ℚ_[p])}ᶜ) := by
      filter_upwards [ae_ne_zero_padicHaar p] with x hx
      rw [Real.norm_of_nonneg (hg_nn x hx)]
      exact le_csSup hbdd ⟨x, hx, rfl⟩
    rw [eLpNorm_exponent_top hg_meas]
    exact ENNReal.toReal_le_of_le_ofReal (le_trans (hg_nn 1 one_ne_zero)
      (le_csSup hbdd ⟨1, one_ne_zero, rfl⟩)) (eLpNormEssSup_le_of_ae_bound hbound)
  · refine csSup_le hne ?_
    rintro _ ⟨x, hx, rfl⟩
    by_contra! hgt
    let U : Set ℚ_[p] := {(0 : ℚ_[p])}ᶜ ∩ g ⁻¹' Set.Ioi (eLpNorm g ∞ (padicHaar p)).toReal
    have hU_open : IsOpen U := hg_cont.isOpen_inter_preimage hopen isOpen_Ioi
    have hU_pos : 0 < padicHaar p U := hU_open.measure_pos (padicHaar p) ⟨x, hx, hgt⟩
    have hae : ∀ᵐ y ∂(padicHaar p), ‖g y‖ₑ ≤ eLpNorm g ∞ (padicHaar p) := by
      rw [eLpNorm_exponent_top hg_meas]
      exact ae_le_eLpNormEssSup
    have hle_ae : ∀ᵐ y ∂(padicHaar p), g y ≤ (eLpNorm g ∞ (padicHaar p)).toReal := by
      filter_upwards [hae, ae_ne_zero_padicHaar p] with y hy hy0
      have h1 : ENNReal.ofReal (g y) ≤ eLpNorm g ∞ (padicHaar p) := by
        simpa [← ofReal_norm, Real.norm_of_nonneg (hg_nn y hy0)] using hy
      exact (ENNReal.ofReal_le_iff_le_toReal hg_mem.eLpNorm_lt_top.ne).mp h1
    have hU_sub : U ⊆ {y : ℚ_[p] | ¬ g y ≤ (eLpNorm g ∞ (padicHaar p)).toReal} :=
      fun _ hy ↦ not_le_of_gt hy.2
    exact hU_pos.ne' (measure_mono_null hU_sub (ae_iff.mp hle_ae))

private lemma isIntegralOpBounded_L1_of_memLp {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q q' : ℝ≥0∞} [q.HolderConjugate q']
    (hInt : ∀ᵐ x ∂(padicHaar p), Integrable (fun y ↦ K x y) (padicHaar p))
    (hMem : MemLp (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p)) :
    IsIntegralOpBounded K q 1 (padicHaar p) (padicHaar p) ∧
      integralOpNorm K q 1 (padicHaar p) (padicHaar p) ≤
        (eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p)).toReal := by
  let μ := padicHaar p
  let g : ℚ_[p] → ℝ := fun x ↦ ∫ y, K x y ∂μ
  let C : ℝ := (eLpNorm g q' μ).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hC_eq : ENNReal.ofReal C = eLpNorm g q' μ :=
    ENNReal.ofReal_toReal hMem.eLpNorm_lt_top.ne
  have hg_slice : ∀ᵐ x ∂μ, ∫⁻ y, ENNReal.ofReal (K x y) ∂μ = ‖g x‖ₑ := by
    filter_upwards [hInt] with x hx
    exact lintegral_ofReal_eq_enorm_integral (hK_nn x) hx
  have h_double : ∀ {f : ℚ_[p] → ℝ}, MemLp f q μ →
      ∫⁻ y, ∫⁻ x, ‖K x y * f x‖ₑ ∂μ ∂μ ≤ ENNReal.ofReal C * eLpNorm f q μ := by
    intro f hf
    have hK_aemeas : AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ ENNReal.ofReal (K z.1 z.2))
        (μ.prod μ) :=
      hK_meas.aemeasurable.ennreal_ofReal
    have hf_aemeas : AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ ‖f z.1‖ₑ) (μ.prod μ) :=
      hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hprod_aemeas :
        AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ ENNReal.ofReal (K z.1 z.2) * ‖f z.1‖ₑ)
          (μ.prod μ) :=
      hK_aemeas.mul hf_aemeas
    have hswap : ∫⁻ y, ∫⁻ x, ‖K x y * f x‖ₑ ∂μ ∂μ =
        ∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) ∂μ) * ‖f x‖ₑ ∂μ := by
      have h_eq1 : ∫⁻ y, ∫⁻ x, ‖K x y * f x‖ₑ ∂μ ∂μ =
          ∫⁻ y, ∫⁻ x, ENNReal.ofReal (K x y) * ‖f x‖ₑ ∂μ ∂μ := by
        refine lintegral_congr fun y ↦ lintegral_congr fun x ↦ ?_
        rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg (hK_nn x y)]
      rw [h_eq1, ← lintegral_lintegral_swap hprod_aemeas]
      refine lintegral_congr fun x ↦ ?_
      exact lintegral_mul_const' ‖f x‖ₑ _ eNorm_ne_top
    have hmul_eq : ∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) ∂μ) * ‖f x‖ₑ ∂μ =
        ∫⁻ x, ‖g x‖ₑ * ‖f x‖ₑ ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hg_slice] with x hx
      rw [hx]
    have h_holder : ∫⁻ x, ‖g x‖ₑ * ‖f x‖ₑ ∂μ ≤ eLpNorm g q' μ * eLpNorm f q μ := by
      have hprod_meas : AEStronglyMeasurable (fun x ↦ g x * f x) μ :=
        hMem.aestronglyMeasurable.mul hf.aestronglyMeasurable
      have h1 : ∫⁻ x, ‖g x‖ₑ * ‖f x‖ₑ ∂μ = eLpNorm (fun x ↦ g x * f x) 1 μ := by
        rw [eLpNorm_one_eq_lintegral_eNorm hprod_meas]
        refine lintegral_congr fun x ↦ ?_
        rw [eNorm_mul]
      have : ENNReal.HolderTriple q' q 1 := inferInstance
      rw [h1]
      exact eLpNorm_smul_le_mul_eLpNorm hMem.aestronglyMeasurable hf.aestronglyMeasurable
    rw [hswap, hmul_eq, hC_eq]
    exact h_holder
  have hInt_op : ∀ f : ℚ_[p] → ℝ, MemLp f q μ →
      ∀ᵐ y ∂μ, Integrable (fun x ↦ K x y * f x) μ := by
    intro f hf
    have hprod_meas : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
        (μ.prod μ) :=
      hK_meas.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
    have h_fin_y : ∫⁻ y, ∫⁻ x, ‖K x y * f x‖ₑ ∂μ ∂μ ≠ ∞ :=
      ((h_double hf).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)).ne
    have h_lt_top : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y * f x‖ₑ ∂μ < ∞ :=
      ae_lt_top' hprod_meas.eNorm.lintegral_prod_left' h_fin_y
    filter_upwards [hprod_meas.prodMk_right, h_lt_top] with y hy_meas hy_fin
    exact ⟨hy_meas, hy_fin⟩
  have hBound_op : ∀ f : ℚ_[p] → ℝ, MemLp f q μ →
      eLpNorm (integralOp K f) 1 μ ≤ ENNReal.ofReal C * eLpNorm f q μ := by
    intro f hf
    have hprod_meas : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
        (μ.prod μ) :=
      hK_meas.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
    have hTf_meas : AEStronglyMeasurable (integralOp K f) μ :=
      hprod_meas.prod_swap.integral_prod_right'
    rw [eLpNorm_one_eq_lintegral_eNorm hTf_meas]
    calc ∫⁻ y, ‖integralOp K f y‖ₑ ∂μ
        ≤ ∫⁻ y, ∫⁻ x, ‖K x y * f x‖ₑ ∂μ ∂μ := by
          refine lintegral_mono fun y ↦ ?_
          rw [integralOp_def]
          exact eNorm_integral_le_lintegral_eNorm _
      _ ≤ ENNReal.ofReal C * eLpNorm f q μ := h_double hf
  exact ⟨IsIntegralOpBounded.mk' hC_nn hInt_op hBound_op,
    integralOpNorm_le_of_bound hC_nn hBound_op⟩

private lemma lintegral_mul_test_le_of_isIntegralOpBounded_L1 {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q : ℝ≥0∞}
    (hB : IsIntegralOpBounded K q 1 (padicHaar p) (padicHaar p))
    {f : ℚ_[p] → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf : MemLp f q (padicHaar p)) :
    ∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) ∂(padicHaar p)) * ENNReal.ofReal (f x) ∂(padicHaar p) ≤
      ENNReal.ofReal (integralOpNorm K q 1 (padicHaar p) (padicHaar p)) *
        eLpNorm f q (padicHaar p) := by
  let μ := padicHaar p
  have hK_aemeas : AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ ENNReal.ofReal (K z.1 z.2))
      (μ.prod μ) :=
    hK_meas.aemeasurable.ennreal_ofReal
  have hf_aemeas : AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ ENNReal.ofReal (f z.1)) (μ.prod μ) :=
    hf.aestronglyMeasurable.aemeasurable.ennreal_ofReal.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_fst
  have hprod_aemeas :
      AEMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ ENNReal.ofReal (K z.1 z.2) * ENNReal.ofReal (f z.1))
        (μ.prod μ) :=
    hK_aemeas.mul hf_aemeas
  have h_ae_int := hB.ae_integrable hf
  have h_mem := hB.memLp hf
  have h_bound := eLpNorm_integralOp_le_integralOpNorm hB hf
  have h_eq_rhs : eLpNorm (integralOp K f) 1 μ =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (K x y) * ENNReal.ofReal (f x) ∂μ ∂μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm h_mem.aestronglyMeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [h_ae_int] with y hy
    rw [integralOp_def, ← lintegral_ofReal_eq_enorm_integral
      (fun x ↦ mul_nonneg (hK_nn x y) (hf_nn x)) hy]
    refine lintegral_congr fun x ↦ ?_
    rw [ENNReal.ofReal_mul (hK_nn x y)]
  have h_swap :
      ∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) ∂μ) * ENNReal.ofReal (f x) ∂μ =
        ∫⁻ y, ∫⁻ x, ENNReal.ofReal (K x y) * ENNReal.ofReal (f x) ∂μ ∂μ := by
    calc ∫⁻ x, (∫⁻ y, ENNReal.ofReal (K x y) ∂μ) * ENNReal.ofReal (f x) ∂μ
        = ∫⁻ x, ∫⁻ y, ENNReal.ofReal (K x y) * ENNReal.ofReal (f x) ∂μ ∂μ := by
          refine lintegral_congr fun x ↦ ?_
          exact (lintegral_mul_const' (ENNReal.ofReal (f x)) _ ENNReal.ofReal_ne_top).symm
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (K x y) * ENNReal.ofReal (f x) ∂μ ∂μ :=
          lintegral_lintegral_swap hprod_aemeas
  rw [h_swap, ← h_eq_rhs]
  exact h_bound

private lemma eLpNorm_col_le_of_isIntegralOpBounded_L1 {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q q' : ℝ≥0∞} [q.HolderConjugate q']
    (hB : IsIntegralOpBounded K q 1 (padicHaar p) (padicHaar p))
    (hInt : ∀ᵐ x ∂(padicHaar p), Integrable (fun y ↦ K x y) (padicHaar p)) :
    eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p) ≤
      ENNReal.ofReal (integralOpNorm K q 1 (padicHaar p) (padicHaar p)) := by
  let μ := padicHaar p
  let g : ℚ_[p] → ℝ := fun x ↦ ∫ y, K x y ∂μ
  let G : ℚ_[p] → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) ∂μ
  have hg_slice : ∀ᵐ x ∂μ, G x = ‖g x‖ₑ := by
    filter_upwards [hInt] with x hx
    exact lintegral_ofReal_eq_enorm_integral (hK_nn x) hx
  have h_pair : ∀ σ : ℚ_[p] → ℝ, MemLp σ q μ →
      ‖∫ x, g x * σ x ∂μ‖ₑ ≤ ENNReal.ofReal (integralOpNorm K q 1 μ μ) * eLpNorm σ q μ := by
    intro σ hσ
    let f : ℚ_[p] → ℝ := fun x ↦ |σ x|
    have h_eq_abs : eLpNorm f q μ = eLpNorm σ q μ := by
      simpa [f, Real.norm_eq_abs] using eLpNorm_norm σ hσ.aestronglyMeasurable
    have hf_mem : MemLp f q μ := by
      rw [memLp_iff, h_eq_abs]
      exact hσ.eLpNorm_lt_top
    have hf_nn : ∀ x, 0 ≤ f x := fun x ↦ abs_nonneg _
    have h_le := lintegral_mul_test_le_of_isIntegralOpBounded_L1 hK_meas hK_nn hB hf_nn hf_mem
    calc ‖∫ x, g x * σ x ∂μ‖ₑ
        ≤ ∫⁻ x, ‖g x * σ x‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ x, G x * ENNReal.ofReal (f x) ∂μ := by
          refine lintegral_congr_ae ?_
          filter_upwards [hg_slice] with x hx
          rw [eNorm_mul, ← hx, ← ofReal_norm, Real.norm_eq_abs]
      _ ≤ ENNReal.ofReal (integralOpNorm K q 1 μ μ) * eLpNorm f q μ := h_le
      _ = ENNReal.ofReal (integralOpNorm K q 1 μ μ) * eLpNorm σ q μ := by rw [h_eq_abs]
  have hg_meas : AEStronglyMeasurable g μ := hK_meas.integral_prod_right'
  rcases eq_or_ne q' ∞ with rfl | hq'
  · obtain rfl : q = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q).mp rfl
    exact hg_meas.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun σ hσ ↦ h_pair σ hσ
  · refine hg_meas.eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℝ) (H := ℝ) (q' := q) hq'
      fun σ s hs hsupp hσ_top ↦ ?_
    have hσ_q : MemLp σ q μ := hσ_top.mono_exponent_of_measure_support_ne_top hsupp hs le_top
    have h_inner : (∫ x, inner ℝ (g x) (σ x) ∂μ) = ∫ x, g x * σ x ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      simp [RCLike.inner_apply, mul_comm]
    rw [h_inner]
    exact h_pair σ hσ_q

/-- Characterization of $L^q \to L^1$ boundedness ($1 \le q \le \infty$, in particular
$1 \le q < \infty$) for an integral operator with nonnegative measurable kernel $K$: bounded iff
$y \mapsto K(x, y)$ is Haar-integrable for a.e. $x$ and
$x \mapsto \int_{\mathbb{Q}_p^*} K(x, y)\,dy$ lies in $L^{q'}(\mathbb{Q}_p^*)$. -/
theorem integralOp_bounded_L1_iff {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q q' : ℝ≥0∞} [q.HolderConjugate q'] :
    IsIntegralOpBounded K q 1 (padicHaar p) (padicHaar p) ↔
      (∀ᵐ x ∂(padicHaar p), Integrable (fun y ↦ K x y) (padicHaar p)) ∧
      MemLp (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p) := by
  let μ := padicHaar p
  let G : ℚ_[p] → ℝ≥0∞ := fun x ↦ ∫⁻ y, ENNReal.ofReal (K x y) ∂μ
  constructor
  · intro hB
    have hG_meas : AEMeasurable G μ :=
      hK_meas.aemeasurable.ennreal_ofReal.lintegral_prod_right'
    have h_ae_lt_top_ball : ∀ n : ℕ, μ ({x : ℚ_[p] | G x = ∞} ∩ padicBall p n) = 0 := by
      intro n
      let f_n : ℚ_[p] → ℝ := (padicBall p (n : ℤ)).indicator (fun _ ↦ 1)
      have hf_mem : MemLp f_n q μ :=
        memLp_indicator_const q (measurableSet_padicBall (p := p) n).nullMeasurableSet (1 : ℝ)
          (Or.inr (padicHaar_padicBall_ne_top (p := p) n))
      have hf_nn : ∀ x, 0 ≤ f_n x := fun x ↦
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      have h_le := lintegral_mul_test_le_of_isIntegralOpBounded_L1 hK_meas hK_nn hB hf_nn hf_mem
      have h_set_eq : ∫⁻ x in padicBall p (n : ℤ), G x ∂μ =
          ∫⁻ x, G x * ENNReal.ofReal (f_n x) ∂μ := by
        rw [← lintegral_indicator (measurableSet_padicBall (p := p) n)]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ padicBall p (n : ℤ)
        · simp [f_n, hx]
        · simp [f_n, hx]
      have h_fin : ∫⁻ x in padicBall p (n : ℤ), G x ∂μ ≠ ∞ := by
        rw [h_set_eq]
        exact (h_le.trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_mem.eLpNorm_lt_top)).ne
      have hae_ball : ∀ᵐ x ∂(μ.restrict (padicBall p (n : ℤ))), G x < ∞ :=
        ae_lt_top' hG_meas.restrict h_fin
      have h_eq : {x : ℚ_[p] | G x = ∞} ∩ padicBall p (n : ℤ) =
          {x : ℚ_[p] | ¬ (G x < ∞)} ∩ padicBall p (n : ℤ) := by
        ext x
        simp [lt_top_iff_ne_top]
      rw [h_eq, ← Measure.restrict_apply' (measurableSet_padicBall (p := p) n)]
      exact ae_iff.mp hae_ball
    have h_ae_lt_top : ∀ᵐ x ∂μ, G x < ∞ := by
      rw [ae_iff]
      have hsub : {x : ℚ_[p] | ¬ G x < ∞} ⊆
          ⋃ n : ℕ, {x : ℚ_[p] | G x = ∞} ∩ padicBall p (n : ℤ) := by
        intro x hx
        have hxtop : G x = ∞ := by simpa [lt_top_iff_ne_top] using hx
        obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖x‖ (prime_one_lt_real (p := p))
        refine Set.mem_iUnion.mpr ⟨n, hxtop, ?_⟩
        rw [mem_padicBall_iff, zpow_natCast]
        exact hn.le
      exact measure_mono_null hsub (measure_iUnion_null h_ae_lt_top_ball)
    have hInt : ∀ᵐ x ∂μ, Integrable (fun y ↦ K x y) μ := by
      filter_upwards [hK_meas.prodMk_left, h_ae_lt_top] with x hx_meas hx_lt
      exact integrable_of_aestronglyMeasurable_of_lintegral_ofReal_lt_top (hK_nn x) hx_meas hx_lt
    have hg_eLpNorm := eLpNorm_col_le_of_isIntegralOpBounded_L1 (q' := q') hK_meas hK_nn hB hInt
    have hg_mem : MemLp (fun x ↦ ∫ y, K x y ∂μ) q' μ := by
      rw [memLp_iff]
      exact hg_eLpNorm.trans_lt ENNReal.ofReal_lt_top
    exact ⟨hInt, hg_mem⟩
  · rintro ⟨hInt, hMem⟩
    exact (isIntegralOpBounded_L1_of_memLp hK_meas hK_nn hInt hMem).1

/-- Operator norm formula for an $L^q \to L^1$ integral operator ($1 \le q \le \infty$, in
particular $1 \le q < \infty$) with nonnegative measurable kernel $K$:
$\|T\|_{L^q \to L^1} = \|\int_{\mathbb{Q}_p^*} K(x, y)\,dy\|_{q'}$. -/
theorem integralOpNorm_L1_eq {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q q' : ℝ≥0∞} [q.HolderConjugate q']
    (hB : IsIntegralOpBounded K q 1 (padicHaar p) (padicHaar p)) :
    integralOpNorm K q 1 (padicHaar p) (padicHaar p) =
      (eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p)).toReal := by
  obtain ⟨hInt, hMem⟩ := (integralOp_bounded_L1_iff (q' := q') hK_meas hK_nn).mp hB
  have hle : integralOpNorm K q 1 (padicHaar p) (padicHaar p) ≤
      (eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p)).toReal :=
    (isIntegralOpBounded_L1_of_memLp hK_meas hK_nn hInt hMem).2
  have hg_eLpNorm := eLpNorm_col_le_of_isIntegralOpBounded_L1 (q' := q') hK_meas hK_nn hB hInt
  have hge : (eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p)).toReal ≤
      integralOpNorm K q 1 (padicHaar p) (padicHaar p) :=
    ENNReal.toReal_le_of_le_ofReal (integralOpNorm_nonneg _ _ _ _ _) hg_eLpNorm
  exact le_antisymm hle hge

/-- Real-exponent form of `integralOp_bounded_L1_iff` ($1 \le q < \infty$). -/
theorem integralOp_bounded_L1_ofReal_iff {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q : ℝ} {q' : ℝ≥0∞}
    [(ENNReal.ofReal q).HolderConjugate q'] :
    IsIntegralOpBounded K (ENNReal.ofReal q) 1 (padicHaar p) (padicHaar p) ↔
      (∀ᵐ x ∂(padicHaar p), Integrable (fun y ↦ K x y) (padicHaar p)) ∧
      MemLp (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p) :=
  integralOp_bounded_L1_iff hK_meas hK_nn

/-- Real-exponent form of `integralOpNorm_L1_eq` ($1 \le q < \infty$). -/
theorem integralOpNorm_L1_ofReal_eq {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q : ℝ} {q' : ℝ≥0∞}
    [(ENNReal.ofReal q).HolderConjugate q']
    (hB : IsIntegralOpBounded K (ENNReal.ofReal q) 1 (padicHaar p) (padicHaar p)) :
    integralOpNorm K (ENNReal.ofReal q) 1 (padicHaar p) (padicHaar p) =
      (eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) q' (padicHaar p)).toReal :=
  integralOpNorm_L1_eq hK_meas hK_nn hB

/-- Specialization at $q = 1, q' = \infty$ ($L^1 \to L^1$): an integral operator with
nonnegative measurable kernel $K$ is bounded on $L^1(\mathbb{Q}_p^*)$ iff $y \mapsto K(x, y)$ is
integrable for Haar-a.e. $x$ and $x \mapsto \int_{\mathbb{Q}_p^*} K(x, y)\,dy$ belongs to
$L^\infty(\mathbb{Q}_p^*)$. -/
theorem integralOp_bounded_L1_self_iff {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) :
    IsIntegralOpBounded K 1 1 (padicHaar p) (padicHaar p) ↔
      (∀ᵐ x ∂(padicHaar p), Integrable (fun y ↦ K x y) (padicHaar p)) ∧
      MemLp (fun x ↦ ∫ y, K x y ∂(padicHaar p)) ∞ (padicHaar p) :=
  integralOp_bounded_L1_iff hK_meas hK_nn

/-- Operator norm formula for $L^1 \to L^1$ integral operators with nonnegative measurable kernel:
$\|T\|_{L^1 \to L^1} = \|\int_{\mathbb{Q}_p^*} K(x, y)\,dy\|_\infty$. -/
theorem integralOpNorm_L1_self_eq {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hB : IsIntegralOpBounded K 1 1 (padicHaar p) (padicHaar p)) :
    integralOpNorm K 1 1 (padicHaar p) (padicHaar p) =
      (eLpNorm (fun x ↦ ∫ y, K x y ∂(padicHaar p)) ∞ (padicHaar p)).toReal :=
  integralOpNorm_L1_eq hK_meas hK_nn hB

end EndpointL1

/-! ### Integral Operators from $L^\infty$ to $L^q$ ($1 \le q \le \infty$) -/

section EndpointLinf

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

private lemma isIntegralOpBounded_Linf_of_memLp {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q : ℝ≥0∞}
    (hInt : ∀ᵐ y ∂(padicHaar p), Integrable (fun x ↦ K x y) (padicHaar p))
    (hMem : MemLp (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p)) :
    IsIntegralOpBounded K ∞ q (padicHaar p) (padicHaar p) ∧
      integralOpNorm K ∞ q (padicHaar p) (padicHaar p) ≤
        (eLpNorm (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p)).toReal := by
  let μ := padicHaar p
  let g : ℚ_[p] → ℝ := fun y ↦ ∫ x, K x y ∂μ
  let C : ℝ := (eLpNorm g q μ).toReal
  have hC_nn : 0 ≤ C := ENNReal.toReal_nonneg
  have hC_eq : ENNReal.ofReal C = eLpNorm g q μ := ENNReal.ofReal_toReal hMem.eLpNorm_lt_top.ne
  have h_all_int : ∀ f : ℚ_[p] → ℝ, MemLp f ∞ μ →
      ∀ᵐ y ∂μ, Integrable (fun x ↦ K x y * f x) μ := by
    intro f hf
    let M : ℝ := (eLpNorm f ∞ μ).toReal
    have hf_ae : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
      have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
        rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      filter_upwards [hae] with x hx
      rw [← ofReal_norm] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne).mp hx
    have hprod_meas : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
        (μ.prod μ) :=
      hK_meas.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
    filter_upwards [hInt, hprod_meas.prodMk_right] with y hy_int hy_meas
    refine (hy_int.const_mul M).mono' hy_meas ?_
    filter_upwards [hf_ae] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn x y)]
    rw [Real.norm_eq_abs] at hx
    exact (mul_le_mul_of_nonneg_left hx (hK_nn x y)).trans_eq (mul_comm _ _)
  have h_all_bound : ∀ f : ℚ_[p] → ℝ, MemLp f ∞ μ →
      eLpNorm (integralOp K f) q μ ≤ ENNReal.ofReal C * eLpNorm f ∞ μ := by
    intro f hf
    let M : ℝ := (eLpNorm f ∞ μ).toReal
    have hM_eq : ENNReal.ofReal M = eLpNorm f ∞ μ := ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne
    have hf_ae : ∀ᵐ x ∂μ, ‖f x‖ ≤ M := by
      have hae : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ eLpNorm f ∞ μ := by
        rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
        exact ae_le_eLpNormEssSup
      filter_upwards [hae] with x hx
      rw [← ofReal_norm] at hx
      exact (ENNReal.ofReal_le_iff_le_toReal hf.eLpNorm_lt_top.ne).mp hx
    have hprod_meas : AEStronglyMeasurable (fun z : ℚ_[p] × ℚ_[p] ↦ K z.1 z.2 * f z.1)
        (μ.prod μ) :=
      hK_meas.mul (hf.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)
    have hTf_meas : AEStronglyMeasurable (integralOp K f) μ :=
      hprod_meas.prod_swap.integral_prod_right'
    have h_ae_bound : ∀ᵐ y ∂μ, ‖integralOp K f y‖ ≤ ‖M * g y‖ := by
      filter_upwards [hInt] with y hy_int
      calc ‖integralOp K f y‖
          ≤ ∫ x, ‖K x y * f x‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ x, M * K x y ∂μ := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
              (hy_int.const_mul M) ?_
            filter_upwards [hf_ae] with x hx
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hK_nn x y)]
            rw [Real.norm_eq_abs] at hx
            exact (mul_le_mul_of_nonneg_left hx (hK_nn x y)).trans_eq (mul_comm _ _)
        _ = M * g y := integral_const_mul M (fun x ↦ K x y)
        _ ≤ ‖M * g y‖ := le_abs_self _
    calc eLpNorm (integralOp K f) q μ
        ≤ eLpNorm (fun y ↦ M * g y) q μ := eLpNorm_mono_ae hTf_meas h_ae_bound
      _ = ‖M‖ₑ * eLpNorm g q μ := eLpNorm_const_smul M g q μ
      _ = ENNReal.ofReal M * ENNReal.ofReal C := by
          rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg, hC_eq]
      _ = ENNReal.ofReal C * eLpNorm f ∞ μ := by rw [hM_eq, mul_comm]
  exact ⟨IsIntegralOpBounded.mk' hC_nn h_all_int h_all_bound,
    integralOpNorm_le_of_bound hC_nn h_all_bound⟩

/-- Characterization of $L^\infty \to L^q$ boundedness ($0 \le q \le \infty$, in particular
$1 \le q \le \infty$) for an integral operator with nonnegative measurable kernel $K$: bounded iff
$x \mapsto K(x, y)$ is Haar-integrable for a.e. $y$ and
$y \mapsto \int_{\mathbb{Q}_p^*} K(x, y)\,dx$ lies in $L^q(\mathbb{Q}_p^*)$. -/
theorem integralOp_bounded_Linf_iff {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q : ℝ≥0∞} :
    IsIntegralOpBounded K ∞ q (padicHaar p) (padicHaar p) ↔
      (∀ᵐ y ∂(padicHaar p), Integrable (fun x ↦ K x y) (padicHaar p)) ∧
      MemLp (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p) := by
  constructor
  · intro hB
    have h1 : MemLp (fun _ : ℚ_[p] ↦ (1 : ℝ)) ∞ (padicHaar p) := memLp_top_const (1 : ℝ)
    have hInt : ∀ᵐ y ∂(padicHaar p), Integrable (fun x ↦ K x y) (padicHaar p) := by
      simpa only [mul_one] using hB.ae_integrable h1
    have h_op_eq : integralOp K (fun _ : ℚ_[p] ↦ (1 : ℝ)) =
        fun y ↦ ∫ x, K x y ∂(padicHaar p) := by
      ext y
      simp [integralOp_def]
    have hMem : MemLp (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p) :=
      h_op_eq ▸ hB.memLp h1
    exact ⟨hInt, hMem⟩
  · rintro ⟨hInt, hMem⟩
    exact (isIntegralOpBounded_Linf_of_memLp hK_meas hK_nn hInt hMem).1

/-- Operator norm formula for an $L^\infty \to L^q$ integral operator ($0 \le q \le \infty$, in
particular $1 \le q \le \infty$) with nonnegative measurable kernel $K$:
$\|T\|_{L^\infty \to L^q} = \|\int_{\mathbb{Q}_p^*} K(x, y)\,dx\|_q$. -/
theorem integralOpNorm_Linf_eq {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) {q : ℝ≥0∞}
    (hB : IsIntegralOpBounded K ∞ q (padicHaar p) (padicHaar p)) :
    integralOpNorm K ∞ q (padicHaar p) (padicHaar p) =
      (eLpNorm (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p)).toReal := by
  obtain ⟨hInt, hMem⟩ := (integralOp_bounded_Linf_iff hK_meas hK_nn).mp hB
  have hle : integralOpNorm K ∞ q (padicHaar p) (padicHaar p) ≤
      (eLpNorm (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p)).toReal :=
    (isIntegralOpBounded_Linf_of_memLp hK_meas hK_nn hInt hMem).2
  have h1 : MemLp (fun _ : ℚ_[p] ↦ (1 : ℝ)) ∞ (padicHaar p) := memLp_top_const (1 : ℝ)
  have he1 : eLpNorm (fun _ : ℚ_[p] ↦ (1 : ℝ)) ∞ (padicHaar p) = 1 := by
    rw [eLpNorm_exponent_top aestronglyMeasurable_const,
      eLpNormEssSup_const (1 : ℝ) (padicHaar_ne_zero p)]
    simp
  have h_test := eLpNorm_integralOp_le_integralOpNorm hB h1
  rw [he1, mul_one] at h_test
  have h_op_eq : integralOp K (fun _ : ℚ_[p] ↦ (1 : ℝ)) =
      fun y ↦ ∫ x, K x y ∂(padicHaar p) := by
    ext y
    simp [integralOp_def]
  rw [h_op_eq] at h_test
  have hge : (eLpNorm (fun y ↦ ∫ x, K x y ∂(padicHaar p)) q (padicHaar p)).toReal ≤
      integralOpNorm K ∞ q (padicHaar p) (padicHaar p) :=
    ENNReal.toReal_le_of_le_ofReal (integralOpNorm_nonneg _ _ _ _ _) h_test
  exact le_antisymm hle hge

/-- Specialization at $q = \infty$ ($L^\infty \to L^\infty$): an integral operator with nonnegative
measurable kernel $K$ is bounded on $L^\infty(\mathbb{Q}_p^*)$ iff $x \mapsto K(x, y)$ is
integrable for Haar-a.e. $y$ and $y \mapsto \int_{\mathbb{Q}_p^*} K(x, y)\,dx$ belongs to
$L^\infty(\mathbb{Q}_p^*)$. -/
theorem integralOp_bounded_Linf_self_iff {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y) :
    IsIntegralOpBounded K ∞ ∞ (padicHaar p) (padicHaar p) ↔
      (∀ᵐ y ∂(padicHaar p), Integrable (fun x ↦ K x y) (padicHaar p)) ∧
      MemLp (fun y ↦ ∫ x, K x y ∂(padicHaar p)) ∞ (padicHaar p) :=
  integralOp_bounded_Linf_iff hK_meas hK_nn

/-- Operator norm formula for $L^\infty \to L^\infty$ integral operators with nonnegative
measurable kernel: $\|T\|_{L^\infty \to L^\infty} = \|\int_{\mathbb{Q}_p^*} K(x, y)\,dx\|_\infty$.
-/
theorem integralOpNorm_Linf_self_eq {K : ℚ_[p] → ℚ_[p] → ℝ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K) ((padicHaar p).prod (padicHaar p)))
    (hK_nn : ∀ x y, 0 ≤ K x y)
    (hB : IsIntegralOpBounded K ∞ ∞ (padicHaar p) (padicHaar p)) :
    integralOpNorm K ∞ ∞ (padicHaar p) (padicHaar p) =
      (eLpNorm (fun y ↦ ∫ x, K x y ∂(padicHaar p)) ∞ (padicHaar p)).toReal :=
  integralOpNorm_Linf_eq hK_meas hK_nn hB

end EndpointLinf

/-! ### Boundedness from $L^1_\alpha$ to $L^\infty$ -/

section L1ToLinf

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Equivalence between the $\alpha$-form and $\nu$-form parameter conditions for
$L^1_\alpha \to L^\infty$ boundedness. -/
theorem hlp_L1_to_Linf_cond_iff (lam mu nu α : ℝ) :
    (lam = mu + nu - α ∧ mu - lam ≤ α ∧ α ≤ mu) ↔
      (lam = mu + nu - α ∧ 0 ≤ nu ∧ nu ≤ lam) := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

private lemma hlpOp_test1_sphere_lower {lam mu nu α ε : ℝ} (hε : 0 < ε)
    (hB : IsHlpBounded p lam mu nu 1 ∞ α 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ k : ℤ, 0 ≤ k →
        ∃ y ∈ padicSphere p k,
          (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (nu - lam) ≤ M) ∧
      (∀ k : ℤ, k ≤ 0 →
        ∃ y ∈ padicSphere p k,
          (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α + ε) ≤ M) := by
  have hB' := (isHlpBounded_top_right_iff p).mp hB
  let f1 : ℚ_[p] → ℝ :=
    (padicBall p 0 \ {0}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / 1 + ε / 1))
  have hf1_mem : MemLp f1 1 (weightedPadicMeasure p α) := by
    simpa only [ENNReal.ofReal_one] using
      memLp_testFn1 (p := p) (α := α) (q := 1) (ε := ε) one_pos hε
  have hInt := hB'.ae_integrable hf1_mem
  have hMem : MemLp (hlpOp p lam mu nu f1) ∞ (padicHaar p) := by
    have h_eq : hlpOp p lam mu nu f1 = integralOp (hlpKernel (p := p) lam mu nu) f1 :=
      funext fun y ↦ hlpOp_def p lam mu nu f1 y
    exact h_eq ▸ hB'.memLp hf1_mem
  let M : ℝ := (eLpNorm (hlpOp p lam mu nu f1) ∞ (padicHaar p)).toReal
  have hae_le : ∀ᵐ y ∂(padicHaar p), hlpOp p lam mu nu f1 y ≤ M := by
    have hae : ∀ᵐ y ∂(padicHaar p), ‖hlpOp p lam mu nu f1 y‖ₑ ≤
        eLpNorm (hlpOp p lam mu nu f1) ∞ (padicHaar p) := by
      rw [eLpNorm_exponent_top hMem.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    filter_upwards [hae] with y hy
    rw [← ofReal_norm] at hy
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hMem.eLpNorm_lt_top.ne).mp hy)
  have hae_both : ∀ᵐ y ∂(padicHaar p),
      Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f1 x) (padicHaar p) ∧
      hlpOp p lam mu nu f1 y ≤ M :=
    hInt.and hae_le
  have hf1_nn : ∀ x, 0 ≤ f1 x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x
  refine ⟨M, ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro k hk
    obtain ⟨y, hy_mem, hy_int, hy_le⟩ := exists_mem_padicSphere_of_ae k hae_both
    have hy0 : y ≠ 0 := ne_zero_of_mem_padicSphere hy_mem
    have hy_norm : ‖y‖ = (p : ℝ) ^ k := mem_padicSphere_iff.mp hy_mem
    have h_sphere : ∫ x in padicSphere p 0,
        hlpKernel (p := p) lam mu nu x y * f1 x ∂(padicHaar p) =
        (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (nu - lam) := by
      have h_congr : Set.EqOn
          (fun x ↦ hlpKernel (p := p) lam mu nu x y * f1 x)
          (fun _ ↦ ((p : ℝ) ^ k) ^ (nu - lam)) (padicSphere p 0) := by
        intro x hx
        dsimp only
        have hx0 : x ≠ 0 := ne_zero_of_mem_padicSphere hx
        have hx1 : ‖x‖ = 1 := by simpa using mem_padicSphere_iff.mp hx
        have hxb : x ∈ padicBall p 0 \ {0} := ⟨padicSphere_subset_padicBall 0 hx, hx0⟩
        have hxy : ‖x‖ ≤ ‖y‖ := by
          rw [hx1, hy_norm]
          exact one_le_zpow₀ prime_one_lt_real.le hk
        rw [hlpKernel_of_norm_le hx0 hy0 hxy, hx1, Real.one_rpow, one_mul,
          hy_norm]
        simp [f1, Set.indicator_of_mem hxb, hx1]
      rw [setIntegral_congr_fun (measurableSet_padicSphere 0) h_congr, setIntegral_const,
        padicHaar_real_padicSphere, zpow_zero, mul_one, smul_eq_mul]
    have h_low : (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (nu - lam) ≤ hlpOp p lam mu nu f1 y := by
      rw [← h_sphere, hlpOp_eq_integral]
      exact setIntegral_padicSphere_le
        (fun x ↦ mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf1_nn x)) hy_int 0
    exact ⟨y, hy_mem, h_low.trans hy_le⟩
  · intro k hk
    obtain ⟨y, hy_mem, hy_int, hy_le⟩ := exists_mem_padicSphere_of_ae k hae_both
    have hy0 : y ≠ 0 := ne_zero_of_mem_padicSphere hy_mem
    have hy_norm : ‖y‖ = (p : ℝ) ^ k := mem_padicSphere_iff.mp hy_mem
    have h_sphere : ∫ x in padicSphere p k,
        hlpKernel (p := p) lam mu nu x y * f1 x ∂(padicHaar p) =
        (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α + ε) := by
      have h_congr : Set.EqOn
          (fun x ↦ hlpKernel (p := p) lam mu nu x y * f1 x)
          (fun _ ↦ ((p : ℝ) ^ k) ^ (mu + nu - lam - α - 1 + ε)) (padicSphere p k) := by
        intro x hx
        dsimp only
        have hx0 : x ≠ 0 := ne_zero_of_mem_padicSphere hx
        have hx_norm : ‖x‖ = (p : ℝ) ^ k := mem_padicSphere_iff.mp hx
        have hxb : x ∈ padicBall p 0 \ {0} :=
          ⟨padicBall_mono hk (padicSphere_subset_padicBall k hx), hx0⟩
        have hxy : ‖x‖ ≤ ‖y‖ := by rw [hx_norm, hy_norm]
        have hpk_pos : 0 < (p : ℝ) ^ k := zpow_pos prime_pos_real k
        rw [hlpKernel_of_norm_le hx0 hy0 hxy, hx_norm, hy_norm]
        simp only [f1, Set.indicator_of_mem hxb, hx_norm, div_one]
        rw [mul_assoc, ← Real.rpow_add hpk_pos, ← Real.rpow_add hpk_pos]
        congr 1
        ring
      rw [setIntegral_congr_fun (measurableSet_padicSphere k) h_congr, setIntegral_const,
        padicHaar_real_padicSphere, smul_eq_mul]
      have hpk_pos : 0 < (p : ℝ) ^ k := zpow_pos prime_pos_real k
      calc (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ k * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - 1 + ε)
          = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - 1 + ε)) := by
            ring
        _ = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α + ε) := by
            nth_rw 1 [← Real.rpow_one ((p : ℝ) ^ k)]
            rw [← Real.rpow_add hpk_pos]
            congr 2
            ring
    have h_low : (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α + ε) ≤
        hlpOp p lam mu nu f1 y := by
      rw [← h_sphere, hlpOp_eq_integral]
      exact setIntegral_padicSphere_le
        (fun x ↦ mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf1_nn x)) hy_int k
    exact ⟨y, hy_mem, h_low.trans hy_le⟩

private lemma hlpOp_test2_sphere_lower {lam mu nu α ε : ℝ} (hε : 0 < ε)
    (hB : IsHlpBounded p lam mu nu 1 ∞ α 0) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ k : ℤ, k ≤ 0 →
        ∃ y ∈ padicSphere p k,
          (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ nu ≤ M) ∧
      (∀ k : ℤ, 0 ≤ k →
        ∃ y ∈ padicSphere p k,
          (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - ε) ≤ M) := by
  have hB' := (isHlpBounded_top_right_iff p).mp hB
  let f2 : ℚ_[p] → ℝ :=
    ({x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖}).indicator (fun x : ℚ_[p] ↦ ‖x‖ ^ (-(α + 1) / 1 - ε / 1))
  have hf2_mem : MemLp f2 1 (weightedPadicMeasure p α) := by
    simpa only [ENNReal.ofReal_one] using
      memLp_testFn2 (p := p) (α := α) (q := 1) (ε := ε) one_pos hε
  have hInt := hB'.ae_integrable hf2_mem
  have hMem : MemLp (hlpOp p lam mu nu f2) ∞ (padicHaar p) := by
    have h_eq : hlpOp p lam mu nu f2 = integralOp (hlpKernel (p := p) lam mu nu) f2 :=
      funext fun y ↦ hlpOp_def p lam mu nu f2 y
    exact h_eq ▸ hB'.memLp hf2_mem
  let M : ℝ := (eLpNorm (hlpOp p lam mu nu f2) ∞ (padicHaar p)).toReal
  have hae_le : ∀ᵐ y ∂(padicHaar p), hlpOp p lam mu nu f2 y ≤ M := by
    have hae : ∀ᵐ y ∂(padicHaar p), ‖hlpOp p lam mu nu f2 y‖ₑ ≤
        eLpNorm (hlpOp p lam mu nu f2) ∞ (padicHaar p) := by
      rw [eLpNorm_exponent_top hMem.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    filter_upwards [hae] with y hy
    rw [← ofReal_norm] at hy
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hMem.eLpNorm_lt_top.ne).mp hy)
  have hae_both : ∀ᵐ y ∂(padicHaar p),
      Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y * f2 x) (padicHaar p) ∧
      hlpOp p lam mu nu f2 y ≤ M :=
    hInt.and hae_le
  have hf2_nn : ∀ x, 0 ≤ f2 x := fun x ↦
    Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) x
  refine ⟨M, ENNReal.toReal_nonneg, ?_, ?_⟩
  · intro k hk
    obtain ⟨y, hy_mem, hy_int, hy_le⟩ := exists_mem_padicSphere_of_ae k hae_both
    have hy0 : y ≠ 0 := ne_zero_of_mem_padicSphere hy_mem
    have hy_norm : ‖y‖ = (p : ℝ) ^ k := mem_padicSphere_iff.mp hy_mem
    have h_sphere : ∫ x in padicSphere p 0,
        hlpKernel (p := p) lam mu nu x y * f2 x ∂(padicHaar p) =
        (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ nu := by
      have h_congr : Set.EqOn
          (fun x ↦ hlpKernel (p := p) lam mu nu x y * f2 x)
          (fun _ ↦ ((p : ℝ) ^ k) ^ nu) (padicSphere p 0) := by
        intro x hx
        dsimp only
        have hx0 : x ≠ 0 := ne_zero_of_mem_padicSphere hx
        have hx1 : ‖x‖ = 1 := by simpa using mem_padicSphere_iff.mp hx
        have hxge : x ∈ {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} := by simp [hx1]
        have hyx : ‖y‖ ≤ ‖x‖ := by
          rw [hx1, hy_norm]
          exact zpow_le_one_of_nonpos₀ prime_one_lt_real.le hk
        rw [hlpKernel_of_norm_ge hx0 hy0 hyx, hx1, Real.one_rpow, one_mul, hy_norm]
        simp [f2, hx1]
      rw [setIntegral_congr_fun (measurableSet_padicSphere 0) h_congr, setIntegral_const,
        padicHaar_real_padicSphere, zpow_zero, mul_one, smul_eq_mul]
    have h_low : (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ nu ≤ hlpOp p lam mu nu f2 y := by
      rw [← h_sphere, hlpOp_eq_integral]
      exact setIntegral_padicSphere_le
        (fun x ↦ mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf2_nn x)) hy_int 0
    exact ⟨y, hy_mem, h_low.trans hy_le⟩
  · intro k hk
    obtain ⟨y, hy_mem, hy_int, hy_le⟩ := exists_mem_padicSphere_of_ae k hae_both
    have hy0 : y ≠ 0 := ne_zero_of_mem_padicSphere hy_mem
    have hy_norm : ‖y‖ = (p : ℝ) ^ k := mem_padicSphere_iff.mp hy_mem
    have h_sphere : ∫ x in padicSphere p k,
        hlpKernel (p := p) lam mu nu x y * f2 x ∂(padicHaar p) =
        (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - ε) := by
      have h_congr : Set.EqOn
          (fun x ↦ hlpKernel (p := p) lam mu nu x y * f2 x)
          (fun _ ↦ ((p : ℝ) ^ k) ^ (mu + nu - lam - α - 1 - ε)) (padicSphere p k) := by
        intro x hx
        dsimp only
        have hx0 : x ≠ 0 := ne_zero_of_mem_padicSphere hx
        have hx_norm : ‖x‖ = (p : ℝ) ^ k := mem_padicSphere_iff.mp hx
        have hxge : x ∈ {x : ℚ_[p] | (1 : ℝ) ≤ ‖x‖} := by
          rw [mem_ofPred_eq, hx_norm]
          exact one_le_zpow₀ prime_one_lt_real.le hk
        have hyx : ‖y‖ ≤ ‖x‖ := by rw [hx_norm, hy_norm]
        have hpk_pos : 0 < (p : ℝ) ^ k := zpow_pos prime_pos_real k
        rw [hlpKernel_of_norm_ge hx0 hy0 hyx, hx_norm, hy_norm]
        simp only [f2, Set.indicator_of_mem hxge, hx_norm, div_one]
        rw [mul_assoc, ← Real.rpow_add hpk_pos, ← Real.rpow_add hpk_pos]
        congr 1
        ring
      rw [setIntegral_congr_fun (measurableSet_padicSphere k) h_congr, setIntegral_const,
        padicHaar_real_padicSphere, smul_eq_mul]
      have hpk_pos : 0 < (p : ℝ) ^ k := zpow_pos prime_pos_real k
      calc (1 - (p : ℝ)⁻¹) * (p : ℝ) ^ k * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - 1 - ε)
          = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - 1 - ε)) := by
            ring
        _ = (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - ε) := by
            nth_rw 1 [← Real.rpow_one ((p : ℝ) ^ k)]
            rw [← Real.rpow_add hpk_pos]
            congr 2
            ring
    have h_low : (1 - (p : ℝ)⁻¹) * ((p : ℝ) ^ k) ^ (mu + nu - lam - α - ε) ≤
        hlpOp p lam mu nu f2 y := by
      rw [← h_sphere, hlpOp_eq_integral]
      exact setIntegral_padicSphere_le
        (fun x ↦ mul_nonneg (hlpKernel_nonneg lam mu nu x y) (hf2_nn x)) hy_int k
    exact ⟨y, hy_mem, h_low.trans hy_le⟩

/-- Necessity of the parameter constraints for $H_{\lambda, \mu, \nu} : L^1_\alpha \to L^\infty$:
boundedness implies $\lambda = \mu + \nu - \alpha$ and $\mu - \lambda \le \alpha \le \mu$. -/
theorem hlp_L1_to_Linf_necessity {lam mu nu α : ℝ}
    (hB : IsHlpBounded p lam mu nu 1 ∞ α 0) :
    lam = mu + nu - α ∧ mu - lam ≤ α ∧ α ≤ mu := by
  have hc_pos : 0 < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos
  have hnu_le_lam : nu ≤ lam := by
    by_contra! hgt
    obtain ⟨M, _, h1, _⟩ := hlpOp_test1_sphere_lower (p := p) one_pos hB
    obtain ⟨n, hn⟩ :=
      exists_zpow_rpow_gt_of_pos_nat (p := p) (sub_pos.mpr hgt) (M / (1 - (p : ℝ)⁻¹))
    obtain ⟨y, _, hy⟩ := h1 (n : ℤ) (Int.natCast_nonneg n)
    have hdiv : ((p : ℝ) ^ (n : ℤ)) ^ (nu - lam) ≤ M / (1 - (p : ℝ)⁻¹) :=
      (le_div_iff₀' hc_pos).mpr hy
    exact hdiv.not_gt hn
  have htau_nonneg : 0 ≤ mu + nu - lam - α := by
    by_contra! hlt
    have hε : 0 < (-(mu + nu - lam - α)) / 2 := by linarith
    obtain ⟨M, _, _, h2⟩ := hlpOp_test1_sphere_lower (p := p) hε hB
    have hexp : mu + nu - lam - α + (-(mu + nu - lam - α)) / 2 < 0 := by linarith
    obtain ⟨n, hn⟩ := exists_zpow_rpow_gt_of_neg_nat (p := p) hexp (M / (1 - (p : ℝ)⁻¹))
    obtain ⟨y, _, hy⟩ := h2 (-(n : ℤ)) (by omega)
    have hdiv : ((p : ℝ) ^ (-(n : ℤ))) ^ (mu + nu - lam - α + (-(mu + nu - lam - α)) / 2) ≤
        M / (1 - (p : ℝ)⁻¹) :=
      (le_div_iff₀' hc_pos).mpr hy
    exact hdiv.not_gt hn
  have hnu_nonneg : 0 ≤ nu := by
    by_contra! hlt
    obtain ⟨M, _, h1, _⟩ := hlpOp_test2_sphere_lower (p := p) one_pos hB
    obtain ⟨n, hn⟩ := exists_zpow_rpow_gt_of_neg_nat (p := p) hlt (M / (1 - (p : ℝ)⁻¹))
    obtain ⟨y, _, hy⟩ := h1 (-(n : ℤ)) (by omega)
    have hdiv : ((p : ℝ) ^ (-(n : ℤ))) ^ nu ≤ M / (1 - (p : ℝ)⁻¹) :=
      (le_div_iff₀' hc_pos).mpr hy
    exact hdiv.not_gt hn
  have htau_nonpos : mu + nu - lam - α ≤ 0 := by
    by_contra! hgt
    have hε : 0 < (mu + nu - lam - α) / 2 := by linarith
    obtain ⟨M, _, _, h2⟩ := hlpOp_test2_sphere_lower (p := p) hε hB
    have hexp : 0 < mu + nu - lam - α - (mu + nu - lam - α) / 2 := by linarith
    obtain ⟨n, hn⟩ := exists_zpow_rpow_gt_of_pos_nat (p := p) hexp (M / (1 - (p : ℝ)⁻¹))
    obtain ⟨y, _, hy⟩ := h2 (n : ℤ) (Int.natCast_nonneg n)
    have hdiv : ((p : ℝ) ^ (n : ℤ)) ^ (mu + nu - lam - α - (mu + nu - lam - α) / 2) ≤
        M / (1 - (p : ℝ)⁻¹) :=
      (le_div_iff₀' hc_pos).mpr hy
    exact hdiv.not_gt hn
  have hlam : lam = mu + nu - α := by linarith
  exact (hlp_L1_to_Linf_cond_iff lam mu nu α).mpr ⟨hlam, hnu_nonneg, hnu_le_lam⟩

omit [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]] in
private lemma hlpKernel_eq_shifted_mul_norm_rpow (lam mu nu α : ℝ) (x y : ℚ_[p]) :
    hlpKernel (p := p) lam mu nu x y =
      hlpKernel (p := p) lam (mu - α) nu x y * ‖x‖ ^ α := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [hlpKernel_of_ne_zero hx hy, hlpKernel_of_ne_zero hx hy]
  have hpow : ‖x‖ ^ (mu - α) * ‖x‖ ^ α = ‖x‖ ^ mu := by
    rw [← Real.rpow_add hx0]
    congr 1
    ring
  calc ‖x‖ ^ mu * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam
      = (‖x‖ ^ (mu - α) * ‖x‖ ^ α) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam := by rw [hpow]
    _ = ‖x‖ ^ (mu - α) * ‖y‖ ^ nu / max ‖x‖ ‖y‖ ^ lam * ‖x‖ ^ α := by ring

/-- Characterization of $L^1_\alpha \to L^\infty$ boundedness ($\alpha$-form):
$H_{\lambda, \mu, \nu}$ is bounded from $L^1_\alpha$ to $L^\infty$ if and only if
$\lambda = \mu + \nu - \alpha$ and $\mu - \lambda \le \alpha \le \mu$. -/
theorem hlp_bounded_L1_to_Linf_iff (lam mu nu α : ℝ) :
    IsHlpBounded p lam mu nu 1 ∞ α 0 ↔ lam = mu + nu - α ∧ mu - lam ≤ α ∧ α ≤ mu := by
  constructor
  · exact hlp_L1_to_Linf_necessity
  · intro hcond
    obtain ⟨hlam, hnu0, hnulam⟩ := (hlp_L1_to_Linf_cond_iff lam mu nu α).mp hcond
    have ha : 0 ≤ mu - α := by linarith
    have hlam_eq : lam = (mu - α) + nu := by linarith
    have hk_le : ∀ x y : ℚ_[p], hlpKernel (p := p) lam (mu - α) nu x y ≤ 1 := by
      intro x y
      rw [hlam_eq]
      exact hlpKernel_le_one_of_nonneg ha hnu0 x y
    rw [isHlpBounded_top_right_iff p]
    refine IsIntegralOpBounded.mk' (C := 1) zero_le_one ?_ ?_
    · intro f hf
      have hf_int : Integrable (fun x ↦ ‖x‖ ^ α * f x) (padicHaar p) :=
        (integrable_weightedPadicMeasure_iff p α).mp (memLp_one_iff_integrable.mp hf)
      refine .of_forall fun y ↦ ?_
      have hmeas : AEStronglyMeasurable
          (fun x ↦ hlpKernel (p := p) lam mu nu x y * f x) (padicHaar p) :=
        (measurable_hlpKernel_left lam mu nu y).aestronglyMeasurable.mul
          (hf.aestronglyMeasurable.mono_ac
            (padicHaar_absolutelyContinuous_weightedPadicMeasure p α))
      refine hf_int.norm.mono' hmeas ?_
      refine .of_forall fun x ↦ ?_
      rw [hlpKernel_eq_shifted_mul_norm_rpow lam mu nu α x y, mul_assoc, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlpKernel_nonneg lam (mu - α) nu x y)]
      exact mul_le_of_le_one_left (abs_nonneg _) (hk_le x y)
    · intro f hf
      have hf_int : Integrable (fun x ↦ ‖x‖ ^ α * f x) (padicHaar p) :=
        (integrable_weightedPadicMeasure_iff p α).mp (memLp_one_iff_integrable.mp hf)
      have hf_haar : AEStronglyMeasurable f (padicHaar p) :=
        hf.aestronglyMeasurable.mono_ac (padicHaar_absolutelyContinuous_weightedPadicMeasure p α)
      have hprod_meas : AEStronglyMeasurable
          (fun z : ℚ_[p] × ℚ_[p] ↦ hlpKernel (p := p) lam mu nu z.1 z.2 * f z.1)
          ((padicHaar p).prod (padicHaar p)) :=
        (aestronglyMeasurable_hlpKernel lam mu nu (padicHaar p) (padicHaar p)).mul
          (hf_haar.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
      have hTf_meas : AEStronglyMeasurable (hlpOp p lam mu nu f) (padicHaar p) :=
        hprod_meas.prod_swap.integral_prod_right'
      have h_int_norm_eq : ∫ x, ‖‖x‖ ^ α * f x‖ ∂(padicHaar p) =
          (eLpNorm f 1 (weightedPadicMeasure p α)).toReal := by
        have h_eq : (fun x : ℚ_[p] ↦ ‖‖x‖ ^ α * f x‖) = fun x ↦ ‖x‖ ^ α * ‖f x‖ := by
          ext x
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) α)]
        rw [h_eq, ← integral_weightedPadicMeasure p α (fun x ↦ ‖f x‖),
          integral_norm_eq_lintegral_eNorm hf.aestronglyMeasurable,
          ← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
      have h_pt : ∀ y,
          ‖hlpOp p lam mu nu f y‖ ≤ (eLpNorm f 1 (weightedPadicMeasure p α)).toReal := by
        intro y
        rw [← h_int_norm_eq, hlpOp_eq_integral]
        calc ‖∫ x, hlpKernel (p := p) lam mu nu x y * f x ∂(padicHaar p)‖
            ≤ ∫ x, ‖hlpKernel (p := p) lam mu nu x y * f x‖ ∂(padicHaar p) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ x, ‖‖x‖ ^ α * f x‖ ∂(padicHaar p) := by
              refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) hf_int.norm ?_
              refine .of_forall fun x ↦ ?_
              dsimp only
              rw [hlpKernel_eq_shifted_mul_norm_rpow lam mu nu α x y, mul_assoc, Real.norm_eq_abs,
                Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlpKernel_nonneg lam (mu - α) nu x y)]
              exact mul_le_of_le_one_left (abs_nonneg _) (hk_le x y)
      have h_op_eq : integralOp (hlpKernel (p := p) lam mu nu) f = hlpOp p lam mu nu f :=
        funext fun y ↦ (hlpOp_def p lam mu nu f y).symm
      rw [h_op_eq, eLpNorm_exponent_top hTf_meas, ENNReal.ofReal_one, one_mul]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun y ↦ ?_)
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (h_pt y)).trans_eq
        (ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne)

/-- Characterization of $L^1_\alpha \to L^\infty$ boundedness ($\nu$-form):
$H_{\lambda, \mu, \nu}$ is bounded from $L^1_\alpha$ to $L^\infty$ if and only if
$\lambda = \mu + \nu - \alpha$ and $0 \le \nu \le \lambda$. -/
theorem hlp_bounded_L1_to_Linf_iff_nu (lam mu nu α : ℝ) :
    IsHlpBounded p lam mu nu 1 ∞ α 0 ↔ lam = mu + nu - α ∧ 0 ≤ nu ∧ nu ≤ lam := by
  rw [hlp_bounded_L1_to_Linf_iff, hlp_L1_to_Linf_cond_iff]

end L1ToLinf

/-! ### Repaired Boundedness and Norm on $L^\infty$ and Source Discrepancy Counterexamples -/

section LinfToLinf

variable {p : ℕ} [Fact p.Prime] [MeasurableSpace ℚ_[p]] [BorelSpace ℚ_[p]]

/-- Equivalence between the $\nu$-form and $\mu$-form parameter conditions for
$L^\infty \to L^\infty$ boundedness. -/
theorem hlp_Linf_to_Linf_cond_iff (lam mu nu : ℝ) :
    (lam = mu + nu + 1 ∧ 0 < nu ∧ nu < lam) ↔
      (lam = mu + nu + 1 ∧ -1 < mu ∧ mu < lam - 1) := by
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

private lemma isHlpBounded_Linf_eq_integralOp {lam mu nu : ℝ} :
    IsHlpBounded p lam mu nu ∞ ∞ 0 0 =
      IsIntegralOpBounded (hlpKernel (p := p) lam mu nu) ∞ ∞ (padicHaar p) (padicHaar p) := by
  rw [isHlpBounded_def, weightedPadicMeasure_zero]

private lemma hlpOpNorm_Linf_eq_integralOpNorm {lam mu nu : ℝ} :
    hlpOpNorm p lam mu nu ∞ ∞ 0 0 =
      integralOpNorm (hlpKernel (p := p) lam mu nu) ∞ ∞ (padicHaar p) (padicHaar p) := by
  rw [hlpOpNorm_def, weightedPadicMeasure_zero]

private lemma not_memLp_top_of_ae_mul_norm_rpow {c θ : ℝ} (hc : 0 < c) (hθ : θ ≠ 0)
    {g : ℚ_[p] → ℝ} (hg : ∀ᵐ y ∂(padicHaar p), g y = c * ‖y‖ ^ θ) :
    ¬ MemLp g ∞ (padicHaar p) := by
  intro hg_mem
  let M : ℝ := (eLpNorm g ∞ (padicHaar p)).toReal
  have hae_le : ∀ᵐ y ∂(padicHaar p), g y ≤ M := by
    have hae : ∀ᵐ y ∂(padicHaar p), ‖g y‖ₑ ≤ eLpNorm g ∞ (padicHaar p) := by
      rw [eLpNorm_exponent_top hg_mem.aestronglyMeasurable]
      exact ae_le_eLpNormEssSup
    filter_upwards [hae] with y hy
    rw [← ofReal_norm] at hy
    exact (le_abs_self _).trans ((ENNReal.ofReal_le_iff_le_toReal hg_mem.eLpNorm_lt_top.ne).mp hy)
  obtain ⟨k, hk⟩ := exists_zpow_rpow_gt (p := p) hθ (M / c)
  obtain ⟨y, hy_mem, hy_eq, hy_le⟩ := exists_mem_padicSphere_of_ae k (hg.and hae_le)
  rw [hy_eq, mem_padicSphere_iff.mp hy_mem] at hy_le
  have hdiv : ((p : ℝ) ^ k) ^ θ ≤ M / c := (le_div_iff₀' hc).mpr hy_le
  exact hdiv.not_gt hk

/-- Characterization of $L^\infty \to L^\infty$ boundedness ($\nu$-form):
$H_{\lambda, \mu, \nu}$ is bounded on $L^\infty(\mathbb{Q}_p^*)$ if and only if
$\lambda = \mu + \nu + 1$ and $0 < \nu < \lambda$. -/
theorem hlp_bounded_Linf_to_Linf_iff (lam mu nu : ℝ) :
    IsHlpBounded p lam mu nu ∞ ∞ 0 0 ↔ lam = mu + nu + 1 ∧ 0 < nu ∧ nu < lam := by
  rw [isHlpBounded_Linf_eq_integralOp,
    integralOp_bounded_Linf_self_iff (aestronglyMeasurable_hlpKernel (p := p) lam mu nu _ _)
      (hlpKernel_nonneg (p := p) lam mu nu)]
  constructor
  · rintro ⟨hInt, hMem⟩
    have : (ae (padicHaar p)).NeBot := ae_neBot.mpr (padicHaar_ne_zero p)
    obtain ⟨y₀, hy₀_ne, hy₀_int⟩ := ((ae_ne_zero_padicHaar p).and hInt).exists
    obtain ⟨hmu, hlam_mu⟩ := (integrable_hlpKernel_left_general_iff hy₀_ne).mp hy₀_int
    have hθ : mu + nu + 1 - lam = 0 := by
      by_contra hne
      have hg_ae : ∀ᵐ y ∂(padicHaar p),
          (∫ x, hlpKernel (p := p) lam mu nu x y ∂(padicHaar p)) =
            hlpKernelConst p mu lam * ‖y‖ ^ (mu + nu + 1 - lam) := by
        filter_upwards [ae_ne_zero_padicHaar p] with y hy
        exact integral_hlpKernel_left_general hmu hlam_mu hy
      exact not_memLp_top_of_ae_mul_norm_rpow (hlpKernelConst_pos hmu hlam_mu) hne hg_ae hMem
    exact (hlp_Linf_to_Linf_cond_iff lam mu nu).mpr ⟨by linarith, hmu, by linarith⟩
  · intro hcond
    obtain ⟨hlam, hmu, hmulam⟩ := (hlp_Linf_to_Linf_cond_iff lam mu nu).mp hcond
    have hlam_mu : 0 < lam - mu - 1 := by linarith
    have hInt : ∀ᵐ y ∂(padicHaar p),
        Integrable (fun x ↦ hlpKernel (p := p) lam mu nu x y) (padicHaar p) := by
      filter_upwards [ae_ne_zero_padicHaar p] with y hy
      exact (integrable_hlpKernel_left_general_iff hy).mpr ⟨hmu, hlam_mu⟩
    have hg_ae : (fun y ↦ ∫ x, hlpKernel (p := p) lam mu nu x y ∂(padicHaar p)) =ᵐ[padicHaar p]
        fun _ ↦ hlpKernelConst p mu lam := by
      filter_upwards [ae_ne_zero_padicHaar p] with y hy
      rw [integral_hlpKernel_left_general hmu hlam_mu hy,
        show mu + nu + 1 - lam = 0 by linarith, Real.rpow_zero, mul_one]
    have hMem : MemLp (fun y ↦ ∫ x, hlpKernel (p := p) lam mu nu x y ∂(padicHaar p))
        ∞ (padicHaar p) :=
      (memLp_top_const (hlpKernelConst p mu lam)).ae_eq hg_ae.symm
    exact ⟨hInt, hMem⟩

/-- Characterization of $L^\infty \to L^\infty$ boundedness ($\mu$-form):
$H_{\lambda, \mu, \nu}$ is bounded on $L^\infty(\mathbb{Q}_p^*)$ if and only if
$\lambda = \mu + \nu + 1$ and $-1 < \mu < \lambda - 1$. -/
theorem hlp_bounded_Linf_to_Linf_iff_mu (lam mu nu : ℝ) :
    IsHlpBounded p lam mu nu ∞ ∞ 0 0 ↔ lam = mu + nu + 1 ∧ -1 < mu ∧ mu < lam - 1 := by
  rw [hlp_bounded_Linf_to_Linf_iff, hlp_Linf_to_Linf_cond_iff]

/-- Operator norm of $H_{\lambda, \mu, \nu}$ on $L^\infty(\mathbb{Q}_p^*)$: when bounded,
$\|H_{\lambda, \mu, \nu}\|_{L^\infty \to L^\infty} = C_p(\mu, \lambda) =
(1 - p^{-1})\bigl(1 + (p^{\mu + 1} - 1)^{-1} + (p^{\lambda - \mu - 1} - 1)^{-1}\bigr)$. -/
theorem hlpOpNorm_Linf_to_Linf_eq {lam mu nu : ℝ}
    (hB : IsHlpBounded p lam mu nu ∞ ∞ 0 0) :
    hlpOpNorm p lam mu nu ∞ ∞ 0 0 = hlpKernelConst p mu lam := by
  obtain ⟨hlam, hmu, hmulam⟩ := (hlp_bounded_Linf_to_Linf_iff_mu lam mu nu).mp hB
  have hlam_mu : 0 < lam - mu - 1 := by linarith
  have hc_nn : 0 ≤ hlpKernelConst p mu lam := (hlpKernelConst_pos hmu hlam_mu).le
  rw [hlpOpNorm_Linf_eq_integralOpNorm,
    integralOpNorm_Linf_self_eq (aestronglyMeasurable_hlpKernel (p := p) lam mu nu _ _)
      (hlpKernel_nonneg (p := p) lam mu nu) (isHlpBounded_Linf_eq_integralOp (p := p) ▸ hB)]
  have hg_ae : (fun y ↦ ∫ x, hlpKernel (p := p) lam mu nu x y ∂(padicHaar p)) =ᵐ[padicHaar p]
      fun _ ↦ hlpKernelConst p mu lam := by
    filter_upwards [ae_ne_zero_padicHaar p] with y hy
    rw [integral_hlpKernel_left_general hmu hlam_mu hy,
      show mu + nu + 1 - lam = 0 by linarith, Real.rpow_zero, mul_one]
  rw [eLpNorm_congr_ae hg_ae, eLpNorm_exponent_top aestronglyMeasurable_const,
    eLpNormEssSup_const (hlpKernelConst p mu lam) (padicHaar_ne_zero p),
    ← ofReal_norm, Real.norm_of_nonneg hc_nn, ENNReal.toReal_ofReal hc_nn]

/-- Explicit expanded operator norm formula for $H_{\lambda, \mu, \nu}$ on
$L^\infty(\mathbb{Q}_p^*)$: when bounded,
$\|H_{\lambda, \mu, \nu}\|_{L^\infty \to L^\infty} =
(1 - p^{-1})\bigl(1 + (p^{\mu + 1} - 1)^{-1} + (p^{\lambda - \mu - 1} - 1)^{-1}\bigr)$. -/
theorem hlpOpNorm_Linf_to_Linf_eq_explicit {lam mu nu : ℝ}
    (hB : IsHlpBounded p lam mu nu ∞ ∞ 0 0) :
    hlpOpNorm p lam mu nu ∞ ∞ 0 0 =
      (1 - (p : ℝ)⁻¹) * (1 + 1 / ((p : ℝ) ^ (mu + 1) - 1) +
        1 / ((p : ℝ) ^ (lam - mu - 1) - 1)) := by
  rw [hlpOpNorm_Linf_to_Linf_eq hB, hlpKernelConst_def]

/-- Counterexample showing unboundedness on $L^\infty(\mathbb{Q}_p^*)$ at parameters
$(\lambda, \mu, \nu) = (3/2, 1, -1/2)$, where $\lambda = \mu + \nu + 1$,
$0 < \nu + 1 < \lambda$, and $0 < \mu < \lambda$ all hold. -/
theorem th5_counterexample_unbounded :
    (3 / 2 : ℝ) = 1 + (-1 / 2) + 1 ∧
      0 < (-1 / 2 : ℝ) + 1 ∧ (-1 / 2 : ℝ) + 1 < 3 / 2 ∧
      0 < (1 : ℝ) ∧ (1 : ℝ) < 3 / 2 ∧
      ¬ IsHlpBounded p (3 / 2) 1 (-1 / 2) ∞ ∞ 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hlp_bounded_Linf_to_Linf_iff]
  norm_num

/-- Counterexample showing boundedness on $L^\infty(\mathbb{Q}_p^*)$ at parameters
$(\lambda, \mu, \nu) = (3/2, -1/2, 1)$, where $0 < \mu < \lambda$ and $0 < \nu + 1 < \lambda$
both fail. -/
theorem th5_counterexample_bounded_nonpos_mu :
    (3 / 2 : ℝ) = -1 / 2 + 1 + 1 ∧
      ¬ (0 < (-1 / 2 : ℝ)) ∧ ¬ ((1 : ℝ) + 1 < 3 / 2) ∧
      IsHlpBounded p (3 / 2) (-1 / 2) 1 ∞ ∞ 0 0 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  rw [hlp_bounded_Linf_to_Linf_iff]
  norm_num

/-- Counterexample showing that at parameters $(\lambda, \mu, \nu) = (4, 1, 2)$, the operator
is bounded on $L^\infty(\mathbb{Q}_p^*)$ and satisfies both $0 < \nu + 1 < \lambda$ and
$0 < \mu < \lambda$, yet $\|H_{4, 1, 2}\|_{L^\infty \to L^\infty} = C_p(1, 4) \ne C_p(2, 4)$
for every prime $p$. -/
theorem th5_counterexample_norm_mismatch :
    (4 : ℝ) = 1 + 2 + 1 ∧
      0 < (2 : ℝ) + 1 ∧ (2 : ℝ) + 1 < 4 ∧
      0 < (1 : ℝ) ∧ (1 : ℝ) < 4 ∧
      IsHlpBounded p 4 1 2 ∞ ∞ 0 0 ∧
      hlpOpNorm p 4 1 2 ∞ ∞ 0 0 ≠ hlpKernelConst p 2 4 := by
  have hB : IsHlpBounded p 4 1 2 ∞ ∞ 0 0 := by
    rw [hlp_bounded_Linf_to_Linf_iff]
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, hB, ?_⟩
  rw [hlpOpNorm_Linf_to_Linf_eq hB, hlpKernelConst_def, hlpKernelConst_def]
  have hp1 : (1 : ℝ) < (p : ℝ) := prime_one_lt_real
  have hfac_pos : 0 < 1 - (p : ℝ)⁻¹ := one_sub_prime_inv_pos
  have h_diff :
      1 / ((p : ℝ) ^ ((2 : ℝ) + 1) - 1) + 1 / ((p : ℝ) ^ ((4 : ℝ) - 2 - 1) - 1) -
        (1 / ((p : ℝ) ^ ((1 : ℝ) + 1) - 1) + 1 / ((p : ℝ) ^ ((4 : ℝ) - 1 - 1) - 1)) =
      1 / ((p : ℝ) + 1) + 1 / ((p : ℝ) ^ 3 - 1) := by
    have hpow1 : (p : ℝ) ^ ((2 : ℝ) + 1) = (p : ℝ) ^ 3 := by norm_num
    have hpow2 : (p : ℝ) ^ ((4 : ℝ) - 2 - 1) = (p : ℝ) := by norm_num
    have hpow3 : (p : ℝ) ^ ((1 : ℝ) + 1) = (p : ℝ) ^ 2 := by norm_num
    have hpow4 : (p : ℝ) ^ ((4 : ℝ) - 1 - 1) = (p : ℝ) ^ 2 := by norm_num
    rw [hpow1, hpow2, hpow3, hpow4]
    have hp_sub1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp_add1 : (p : ℝ) + 1 ≠ 0 := by linarith
    have hp2_sub1 : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hp3_sub1 : (p : ℝ) ^ 3 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  have h_pos : 0 < 1 / ((p : ℝ) + 1) + 1 / ((p : ℝ) ^ 3 - 1) := by
    have h1 : 0 < (p : ℝ) + 1 := by linarith
    have h2 : 0 < (p : ℝ) ^ 3 - 1 := by nlinarith
    positivity
  intro heq
  have h_cancel := mul_left_cancel₀ hfac_pos.ne' heq
  linarith

end LinfToLinf

end Papers.arxiv_2505_09335
