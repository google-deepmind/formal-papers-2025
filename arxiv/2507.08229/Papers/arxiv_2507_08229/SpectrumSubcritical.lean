module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emer Lopera, Nsoki Mavinga, Diana Sanchez,
   "Nonresonance for problems involving $(p,q)$-Laplacian equations with nonlinear
   perturbations", arXiv:2507.08229 (v1), https://arxiv.org/abs/2507.08229. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import PaperLib.Analysis.Sobolev.WkpReflexive
public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2507_08229.RayleighFunctional

import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Coercivity and Subcritical Eigenvalue Existence ($q < p$) (`arxiv-2507.08229`)

In Lean with standard Lean axioms, this module formalizes Lemma 10 (`Manuscript.tex:499`) and
Lemma 11 (`Manuscript.tex:523`) from Section 3 of `arXiv:2507.08229v1`:
* Lemma 10: norm coercivity of `J_\lambda` when `q < p` and `\lambda > 0`.
* Lemma 11: sequential weak lower semicontinuity of `J_\lambda` and existence
  of an eigenfunction for every `\lambda > \Lambda_q` when `q < p`.

## Main declarations

* `isNormCoercive_rayleighFunctional_of_lt`: Lemma 10 (`Manuscript.tex:499`).
* `tendsto_K_q_W_of_tendsto_toWeakSpace`, `isWeakSeqLowerSemicontinuous_rayleighFunctional`,
  `isEigenvalue_of_lt_of_gt_Lambda_q`: Lemma 11 (`Manuscript.tex:523`, repaired over `\Lambda_q`).

## Source correspondence

Corresponds to `Manuscript.tex` (`arXiv:2507.08229v1`):
* Lemma 10 (`Manuscript.tex:499–520`).
* Lemma 11 (`Manuscript.tex:523–571`).

## Formalization notes

In `Manuscript.tex:160–171`, `\Lambda_q` is defined as the infimum over
`\mathcal{C} \setminus \{0\}`. Over the unconstrained principal Rayleigh infimum `\Lambda_q`,
Lemma 11 holds unconditionally without restricting to `\mathcal{C}`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TauCeti TauCeti.PDE
  TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace Papers.arxiv_2507_08229

/-! ### 1. Norm Coercivity of $J_\lambda$ when $q < p$ (Lemma 10) -/

section SubcriticalCoercivity

/-- Lemma 10 (`Manuscript.tex:499`): when `q < p` and `\lambda > 0`, `rayleighFunctional` is
norm-coercive on `W = W^{1,\max\{p,q\}}(\Omega)`. -/
theorem isNormCoercive_rayleighFunctional_of_lt {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hqp : q < p)
    {lam : ℝ} (hlam : 0 < lam) :
    IsNormCoercive (fun u : W1p volume Ω (max p q) ↦
      (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u : EReal)) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, _, hc₁_nn, hc₂_nn, hc₁_pos, _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  have hqp_real : q.toReal < p.toReal := ENNReal.toReal_strict_mono hp_top hqp
  obtain ⟨α, hα_pos, hα_le⟩ :=
    exists_pos_mul_norm_rpow_le_weightedEnergy hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos
  obtain ⟨C₁, hC₁_pos, hK_le⟩ := exists_K_q_W_le_mul_norm_rpow hΩ hc2 p q hq_top
  have hΩ_bdd : IsBounded (Ω : Set (EuclideanSpace ℝ (Fin N))) :=
    (isBoundedLipschitzDomain_iff.mp hΩ).1
  have hmax_le_p : max p q ≤ p := by rw [max_eq_left hqp.le]
  let Tp : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω p := toW1p hΩ p q
  let Tq : W1p volume Ω (max p q) →L[ℝ] W1p volume Ω q := toW1q hΩ p q
  let invW : W1p volume Ω p →L[ℝ] W1p volume Ω (max p q) := w1pToW1pOfLe hΩ_bdd hmax_le_p
  have hinvW_apply : ∀ u : W1p volume Ω (max p q), invW (Tp u) = u := fun u ↦ by
    apply W1p.ext_value; apply Lp.ext
    filter_upwards [value_w1pToW1pOfLe_ae hΩ_bdd hmax_le_p (Tp u),
      value_toW1p_ae hΩ p q u] with x hx1 hx2
    exact hx1.trans hx2
  let M_inv : ℝ := ‖invW‖ + 1
  have hM_pos : 0 < M_inv := by positivity
  have hnorm_le_inv : ∀ u : W1p volume Ω (max p q), ‖u‖ ≤ M_inv * ‖Tp u‖ := fun u ↦ by
    calc ‖u‖ = ‖invW (Tp u)‖ := by rw [hinvW_apply]
      _ ≤ ‖invW‖ * ‖Tp u‖ := invW.le_opNorm _
      _ ≤ M_inv * ‖Tp u‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
  rw [isNormCoercive_iff]
  intro C
  rw [isBounded_iff_forall_norm_le]
  let c₀ : ℝ := (α / p.toReal) / (M_inv ^ p.toReal)
  have hc₀_pos : 0 < c₀ := div_pos (div_pos hα_pos hp_pos) (Real.rpow_pos_of_pos hM_pos _)
  let c₁' : ℝ := (lam / q.toReal) * C₁
  have hc₁'_nn : 0 ≤ c₁' := mul_nonneg (div_nonneg hlam.le hq_pos.le) hC₁_pos.le
  let B : ℝ := max 1 (((c₁' + max C 0) / c₀) ^ (1 / (p.toReal - q.toReal)))
  refine ⟨B, fun u hu ↦ ?_⟩
  have hu_le_C : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u ≤ C :=
    EReal.coe_le_coe_iff.mp hu
  let T₁ : ℝ := (1 / p.toReal) * weightedEnergy Ω c₁ p (Tp u)
  let T₂ : ℝ := (1 / q.toReal) * weightedEnergy Ω c₂ q (Tq u)
  let T₃ : ℝ := (lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u
  have hJ_eq : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u = T₁ + T₂ - T₃ :=
    rayleighFunctional_def hΩ c₁ c₂ m ρ p q hq_top lam u
  have hE1 : c₀ * ‖u‖ ^ p.toReal ≤ T₁ := by
    have hpow : ‖u‖ ^ p.toReal ≤ M_inv ^ p.toReal * ‖Tp u‖ ^ p.toReal := by
      rw [← Real.mul_rpow hM_pos.le (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hnorm_le_inv u) hp_pos.le
    calc c₀ * ‖u‖ ^ p.toReal
        ≤ c₀ * (M_inv ^ p.toReal * ‖Tp u‖ ^ p.toReal) :=
          mul_le_mul_of_nonneg_left hpow hc₀_pos.le
      _ = (1 / p.toReal) * (α * ‖Tp u‖ ^ p.toReal) := by
          dsimp only [c₀]; field_simp [hp_pos.ne', hM_pos.ne']
      _ ≤ T₁ := mul_le_mul_of_nonneg_left (hα_le (Tp u)) (one_div_pos.mpr hp_pos).le
  have hE2 : 0 ≤ T₂ := mul_nonneg (one_div_pos.mpr hq_pos).le (weightedEnergy_nonneg hc₂_nn _)
  have hK : T₃ ≤ c₁' * ‖u‖ ^ q.toReal := by
    have hmul := mul_le_mul_of_nonneg_left (hK_le u) (div_nonneg hlam.le hq_pos.le)
    exact hmul.trans_eq (mul_assoc (lam / q.toReal) C₁ (‖u‖ ^ q.toReal)).symm
  have hmain : c₀ * ‖u‖ ^ p.toReal ≤ c₁' * ‖u‖ ^ q.toReal + max C 0 := by
    linarith only [hu_le_C, hJ_eq, hE1, hE2, hK, le_max_left C 0]
  by_contra hgtB
  push Not at hgtB
  have hu_gt1 : 1 < ‖u‖ := lt_of_le_of_lt (le_max_left _ _) hgtB
  have hu_pos : 0 < ‖u‖ := zero_lt_one.trans hu_gt1
  have h1_le_q : 1 ≤ ‖u‖ ^ q.toReal := Real.one_le_rpow hu_gt1.le hq_pos.le
  have hdiv : c₀ * ‖u‖ ^ (p.toReal - q.toReal) ≤ c₁' + max C 0 := by
    have hmul : c₀ * ‖u‖ ^ (p.toReal - q.toReal) * ‖u‖ ^ q.toReal ≤
        (c₁' + max C 0) * ‖u‖ ^ q.toReal := by
      have hmax_nn : 0 ≤ max C 0 := le_max_right C 0
      calc c₀ * ‖u‖ ^ (p.toReal - q.toReal) * ‖u‖ ^ q.toReal
          = c₀ * (‖u‖ ^ (p.toReal - q.toReal) * ‖u‖ ^ q.toReal) := by ring
        _ = c₀ * ‖u‖ ^ p.toReal := by
            rw [← Real.rpow_add hu_pos, sub_add_cancel]
        _ ≤ c₁' * ‖u‖ ^ q.toReal + max C 0 * 1 := by linarith only [hmain]
        _ ≤ c₁' * ‖u‖ ^ q.toReal + max C 0 * ‖u‖ ^ q.toReal :=
            add_le_add_right (mul_le_mul_of_nonneg_left h1_le_q hmax_nn) _
        _ = (c₁' + max C 0) * ‖u‖ ^ q.toReal := by ring
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hu_pos _)
  have hpq_pos : 0 < p.toReal - q.toReal := sub_pos.mpr hqp_real
  have hpow_le : ‖u‖ ^ (p.toReal - q.toReal) ≤ (c₁' + max C 0) / c₀ :=
    (le_div_iff₀' hc₀_pos).mpr hdiv
  have hu_le : ‖u‖ ≤ ((c₁' + max C 0) / c₀) ^ (1 / (p.toReal - q.toReal)) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg u) _) hpow_le
      (one_div_pos.mpr hpq_pos).le
    rwa [← Real.rpow_mul (norm_nonneg u), mul_one_div_cancel hpq_pos.ne', Real.rpow_one] at hr
  have hB_ge : ((c₁' + max C 0) / c₀) ^ (1 / (p.toReal - q.toReal)) ≤ B := le_max_right _ _
  linarith only [hgtB, hu_le, hB_ge]

end SubcriticalCoercivity

/-! ### 2. Weak Lower Semicontinuity and Eigenvalue Existence (Lemma 11) -/

section SubcriticalEigenvalueExistence

/-- Continuity of `K_q_W` along weakly convergent sequences in `W = W^{1,\max\{p,q\}}(\Omega)`
(Eq. (35), `Manuscript.tex:545`). -/
theorem tendsto_K_q_W_of_tendsto_toWeakSpace {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {m ρ : EuclideanSpace ℝ (Fin N) → ℝ} (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ max p q)] (hq1 : 1 < q) (hq_top : q ≠ ⊤)
    {u : ℕ → W1p volume Ω (max p q)} {u₀ : W1p volume Ω (max p q)}
    (hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ (W1p volume Ω (max p q)) (u n)) atTop
      (𝓝 (toWeakSpace ℝ (W1p volume Ω (max p q)) u₀))) :
    Tendsto (fun n ↦ K_q_W hΩ m ρ p q hq_top (u n)) atTop
      (𝓝 (K_q_W hΩ m ρ p q hq_top u₀)) := by
  rcases condC2_iff Ω m ρ |>.mp hc2 with ⟨hm, hρ, _, _, _⟩
  have hbdd : IsBounded (range u) := Filter.Tendsto.isBounded_range_of_toWeakSpace hu_weak
  let valOp := (W1p.valueL (mu := volume) (Omega := Ω) (p := q)).comp (toW1q hΩ p q)
  let trOp := traceLq hΩ p q hq_top
  have htr_eq : (trOp : W1p volume Ω (max p q) → _) =
      (euclideanFrontierTraceLp hΩ hq_top).comp (toW1q hΩ p q) :=
    funext fun w ↦ traceLq_def hΩ p q hq_top w
  have htr_comp : IsCompactOperator trOp := by
    rw [htr_eq]
    exact (isCompactOperator_euclideanFrontierTraceLp hΩ hq1 hq_top).comp_clm (toW1q hΩ p q)
  have hv_Ω_lim : Tendsto (fun n ↦ valOp (u n)) atTop (𝓝 (valOp u₀)) := by
    have hK := (isCompactOperator_valueLq_W hΩ p q).isCompact_closure_image_of_bounded hbdd
    have hweak_val : Tendsto (fun n ↦ toWeakSpace ℝ _ (valOp (u n))) atTop
        (𝓝 (toWeakSpace ℝ _ (valOp u₀))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (f.comp valOp)
    exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK
      (Eventually.of_forall fun n ↦ subset_closure (mem_image_of_mem valOp (mem_range_self n)))
      hweak_val
  have hv_bdry_lim : Tendsto (fun n ↦ trOp (u n)) atTop (𝓝 (trOp u₀)) := by
    have hK := htr_comp.isCompact_closure_image_of_bounded hbdd
    have hweak_tr : Tendsto (fun n ↦ toWeakSpace ℝ _ (trOp (u n))) atTop
        (𝓝 (toWeakSpace ℝ _ (trOp u₀))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      exact (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hu_weak) (f.comp trOp)
    exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact hK
      (Eventually.of_forall fun n ↦ subset_closure (mem_image_of_mem trOp (mem_range_self n)))
      hweak_tr
  have hcont1 := (contDiff_weightedLpPower_real hq1 hq_top hm).continuous
  have hcont2 := (contDiff_weightedLpPower_real hq1 hq_top hρ).continuous
  have hlim1 := (hcont1.tendsto (valOp u₀)).comp hv_Ω_lim
  have hlim2 := (hcont2.tendsto (trOp u₀)).comp hv_bdry_lim
  have hlim_all := (hlim1.add hlim2).const_mul q.toReal
  have htgt_eq : K_q_W hΩ m ρ p q hq_top u₀ =
      q.toReal * (weightedLpPower m q (valOp u₀) + weightedLpPower ρ q (trOp u₀)) :=
    kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top u₀
  rw [htgt_eq]
  exact hlim_all.congr (fun n ↦ (kqW_eq_weightedLpPower hΩ m ρ p q hq1 hq_top (u n)).symm)

private lemma integrable_bdd_mul_abs_rpow {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc_mem : MemLp c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))))
    {r : ℝ≥0∞} [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) (v : Lp ℝ r (volume.restrict (Ω : Set _))) :
    Integrable (fun x ↦ c x * |v x| ^ r.toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ r)).ne'
  have hint_rpow := (Lp.memLp v).integrable_norm_rpow hr0 hr_top
  have haes : AEStronglyMeasurable (fun x ↦ |v x| ^ r.toReal)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N)))) :=
    ((Lp.aestronglyMeasurable v).norm.aemeasurable.pow_const r.toReal).aestronglyMeasurable
  refine (hint_rpow.const_mul
    ((eLpNorm c ⊤ (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))))).toReal)).mono'
    (hc_mem.aestronglyMeasurable.mul haes) ?_
  filter_upwards [memLp_top_ae_abs_le hc_mem] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (Real.rpow_nonneg (abs_nonneg _) _)

private lemma convexOn_weightedEnergy {N : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin N)))
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc_mem : MemLp c ⊤ (volume.restrict (Ω : Set _)))
    (hc_nn : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))), 0 ≤ c x)
    (r : ℝ≥0∞) [Fact (1 ≤ r)] (hr_top : r ≠ ⊤) :
    ConvexOn ℝ univ (weightedEnergy Ω c r) := by
  have hr_ge1 : (1 : ℝ) ≤ r.toReal := ENNReal.toReal_mono hr_top (Fact.out : 1 ≤ r)
  have hr_pos : 0 < r.toReal := zero_lt_one.trans_le hr_ge1
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hgrad_le : ‖W1p.gradient (a • u + b • v)‖ ^ r.toReal ≤
      a * ‖W1p.gradient u‖ ^ r.toReal + b * ‖W1p.gradient v‖ ^ r.toReal := by
    have hgrad_eq : W1p.gradient (a • u + b • v) = a • W1p.gradient u + b • W1p.gradient v := by
      rw [← W1p.gradientL_apply, map_add, map_smul, map_smul, W1p.gradientL_apply,
        W1p.gradientL_apply]
    have hnorm_le : ‖W1p.gradient (a • u + b • v)‖ ≤
        a * ‖W1p.gradient u‖ + b * ‖W1p.gradient v‖ := by
      rw [hgrad_eq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm_le hr_pos.le).trans
      ((convexOn_rpow hr_ge1).2 (mem_Ici.mpr (norm_nonneg _)) (mem_Ici.mpr (norm_nonneg _))
        ha hb hab)
  have hval_ae : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin N))),
      c x * |W1p.value (a • u + b • v) x| ^ r.toReal ≤
        a * (c x * |W1p.value u x| ^ r.toReal) + b * (c x * |W1p.value v x| ^ r.toReal) := by
    filter_upwards [W1p.value_add_ae (a • u) (b • v), W1p.value_smul_ae a u,
      W1p.value_smul_ae b v, hc_nn] with x hadd hsm1 hsm2 hcx
    rw [hadd, Pi.add_apply, hsm1, Pi.smul_apply, smul_eq_mul, hsm2, Pi.smul_apply, smul_eq_mul]
    have habs_le : |a * W1p.value u x + b * W1p.value v x| ≤
        a * |W1p.value u x| + b * |W1p.value v x| := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have hpow := (Real.rpow_le_rpow (abs_nonneg _) habs_le hr_pos.le).trans
      ((convexOn_rpow hr_ge1).2 (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _))
        ha hb hab)
    calc c x * |a * W1p.value u x + b * W1p.value v x| ^ r.toReal
        ≤ c x * (a * |W1p.value u x| ^ r.toReal + b * |W1p.value v x| ^ r.toReal) :=
          mul_le_mul_of_nonneg_left hpow hcx
      _ = a * (c x * |W1p.value u x| ^ r.toReal) + b * (c x * |W1p.value v x| ^ r.toReal) := by
          ring
  have hint_u := (integrable_bdd_mul_abs_rpow Ω hc_mem hr_top (W1p.value u)).const_mul a
  have hint_v := (integrable_bdd_mul_abs_rpow Ω hc_mem hr_top (W1p.value v)).const_mul b
  have hval_le : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))),
        c x * |W1p.value (a • u + b • v) x| ^ r.toReal ≤
      a * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value u x| ^ r.toReal) +
        b * (∫ x in (Ω : Set (EuclideanSpace ℝ (Fin N))), c x * |W1p.value v x| ^ r.toReal) := by
    refine (integral_mono_ae
      (integrable_bdd_mul_abs_rpow Ω hc_mem hr_top (W1p.value (a • u + b • v)))
      (hint_u.add hint_v) hval_ae).trans ?_
    dsimp only [Pi.add_apply]
    rw [integral_add hint_u hint_v, integral_const_mul, integral_const_mul]
  rw [weightedEnergy_def, weightedEnergy_def, weightedEnergy_def, smul_eq_mul, smul_eq_mul]
  linarith

/-- Sequential weak lower semicontinuity of `rayleighFunctional` on `W` (lines 529–556). -/
theorem isWeakSeqLowerSemicontinuous_rayleighFunctional {N : ℕ}
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (lam : ℝ) :
    IsWeakSeqLowerSemicontinuous (fun u : W1p volume Ω (max p q) ↦
      (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u : EReal)) := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, _, _⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  let Tp := toW1p hΩ p q
  let Tq := toW1q hΩ p q
  let Φ : W1p volume Ω (max p q) → ℝ := fun u ↦
    (1 / p.toReal) * weightedEnergy Ω c₁ p (Tp u) +
      (1 / q.toReal) * weightedEnergy Ω c₂ q (Tq u)
  have hΦ_conv : ConvexOn ℝ univ Φ :=
    ((convexOn_weightedEnergy Ω hc₁_mem hc₁_nn p hp_top).comp_linearMap
      Tp.toLinearMap |>.smul (one_div_pos.mpr hp_pos).le).add
      ((convexOn_weightedEnergy Ω hc₂_mem hc₂_nn q hq_top).comp_linearMap
      Tq.toLinearMap |>.smul (one_div_pos.mpr hq_pos).le)
  have hΦ_cont : Continuous Φ :=
    ((contDiff_weightedEnergy_w1p Ω hc₁_mem hp1 hp_top).continuous.comp
      Tp.continuous).const_mul (1 / p.toReal) |>.add
      (((contDiff_weightedEnergy_w1p Ω hc₂_mem hq1 hq_top).continuous.comp
        Tq.continuous).const_mul (1 / q.toReal))
  have hΦ_wlsc : IsWeakSeqLowerSemicontinuous (fun u ↦ (Φ u : EReal)) :=
    isWeakSeqLowerSemicontinuousOn_univ.mp
      (hΦ_conv.isWeakSeqLowerSemicontinuousOn_coe isClosed_univ
        (hΦ_cont.lowerSemicontinuous.lowerSemicontinuousOn univ))
  have hK_wlsc : IsWeakSeqLowerSemicontinuous
      (fun u : W1p volume Ω (max p q) ↦
        ((-((lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u) : ℝ) : EReal)) := by
    rw [isWeakSeqLowerSemicontinuous_iff]
    intro u₀ u hu_weak
    have hK_lim :
        Tendsto (fun n ↦ ((-((lam / q.toReal) * K_q_W hΩ m ρ p q hq_top (u n)) : ℝ) : EReal))
          atTop (𝓝 ((-((lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u₀) : ℝ) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (((tendsto_K_q_W_of_tendsto_toWeakSpace hΩ hc2 hq1 hq_top hu_weak).const_mul
          (lam / q.toReal)).neg)
    exact hK_lim.liminf_eq.ge
  have hsum_eq : (fun u : W1p volume Ω (max p q) ↦
      (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u : EReal)) =
      fun u ↦ (Φ u : EReal) +
        ((-((lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u) : ℝ) : EReal) := by
    ext u
    rw [← EReal.coe_add]
    have hdef : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam u =
        Φ u + -((lam / q.toReal) * K_q_W hΩ m ρ p q hq_top u) := by
      rw [rayleighFunctional_def]
      dsimp only [Φ, Tp, Tq]
      ring
    exact congrArg (fun x : ℝ ↦ (x : EReal)) hdef
  rw [hsum_eq]
  exact hΦ_wlsc.add hK_wlsc

/-- Lemma 11 (`Manuscript.tex:523`, repaired over unconstrained `\Lambda_q`): when `N \ge 2`,
`(C1)` and `(C2)` hold, `q < p`, and `\lambda > \Lambda_q`, `\lambda` is an eigenvalue of
problem `(2)`. -/
theorem isEigenvalue_of_lt_of_gt_Lambda_q {N : ℕ} (hN : 2 ≤ N)
    {Ω : Opens (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin N))))
    (hconn : IsPreconnected (Ω : Set (EuclideanSpace ℝ (Fin N))))
    {c₁ c₂ m ρ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hc1 : CondC1 Ω c₁ c₂) (hc2 : CondC2 Ω m ρ)
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ max p q)]
    (hp1 : 1 < p) (hp_top : p ≠ ⊤) (hq1 : 1 < q) (hq_top : q ≠ ⊤) (hqp : q < p)
    {lam : ℝ} (hlam : Lambda_q hΩ c₂ m ρ p q hq_top < lam) :
    IsEigenvalue hΩ c₁ c₂ m ρ p q hq_top lam := by
  rcases condC1_iff Ω c₁ c₂ |>.mp hc1 with ⟨hc₁_mem, hc₂_mem, hc₁_nn, hc₂_nn, hc₁_pos, hc₂_pos⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hp_top
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans hq1).ne' hq_top
  obtain ⟨hlam_q_pos, hlam_q_le⟩ :=
    lambda_q_le_Lambda_q hN hΩ hconn hc2 p q hp_top hq1 hq_top hc₂_mem hc₂_nn hc₂_pos
  have hlam_pos : 0 < lam := lt_trans (lt_of_lt_of_le hlam_q_pos hlam_q_le) hlam
  have hmax1 : 1 < max p q := lt_max_of_lt_left hp1
  have hmax_top : max p q ≠ ⊤ := max_ne_top hp_top hq_top
  have hrefl : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (W1p volume Ω (max p q))) :=
    TauCeti.Wkp.surjective_inclusionInDoubleDual hmax1 hmax_top 1
  have hcoerc := isNormCoercive_rayleighFunctional_of_lt hΩ hconn hc1 hc2 hp1 hp_top hq1 hq_top
    hqp hlam_pos
  have hwlsc := isWeakSeqLowerSemicontinuous_rayleighFunctional hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam
  obtain ⟨w_star, _, hmin_ereal, _⟩ := exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn hrefl
    univ_nonempty isWeakSeqClosed_univ (hwlsc.isWeakSeqLowerSemicontinuousOn univ)
    (Or.inr (isNormCoerciveOn_univ.mpr hcoerc))
  have hmin : IsMinOn (rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam) univ w_star := by
    intro w hw
    exact EReal.coe_le_coe_iff.mp (hmin_ereal hw)
  have htilde_lt : tildeLambda_q hΩ c₁ c₂ m ρ p q hq_top < lam := by
    rwa [tildeLambda_q_eq_Lambda_q hΩ hconn hc1 hc2 p q hp_top hq_top hqp.ne']
  obtain ⟨u₀, _, hu₀_nZ⟩ := exists_mem_coneC_diff_zeroWeightSet hN hΩ hc2 p q hp_top hq1 hq_top
  have hu₀_K : 0 < K_q_W hΩ m ρ p q hq_top u₀ :=
    lt_of_le_of_ne (K_q_W_nonneg hΩ hc2 p q hq_top u₀)
      (Ne.symm (mt (mem_zeroWeightSet_W_iff hΩ m ρ p q hq_top u₀).mpr hu₀_nZ))
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hu₀_K.ne' (h0 ▸ K_q_W_zero hΩ m ρ p q hq_top)
  have htilde_ne_top : tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top ≠ ⊤ := by
    rw [tildeLambda_q_ennreal_def]
    exact ne_top_of_le_ne_top
      (ENNReal.div_ne_top ENNReal.ofReal_ne_top
        (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (one_div_pos.mpr hq_pos) hu₀_K)))
      (sInf_le ⟨u₀, hu₀_ne, rfl⟩)
  have htilde_enn_lt : tildeLambda_q_ennreal hΩ c₁ c₂ m ρ p q hq_top < ENNReal.ofReal lam := by
    rwa [← ENNReal.ofReal_toReal htilde_ne_top, ← tildeLambda_q_def,
      ENNReal.ofReal_lt_ofReal_iff hlam_pos]
  rw [tildeLambda_q_ennreal_def] at htilde_enn_lt
  have hset_ne : {r : ℝ≥0∞ | ∃ v : W1p volume Ω (max p q), v ≠ 0 ∧
      r = ENNReal.ofReal ((1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q v) +
            (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q v)) /
          ENNReal.ofReal ((1 / q.toReal) * K_q_W hΩ m ρ p q hq_top v)}.Nonempty :=
    ⟨_, ⟨u₀, hu₀_ne, rfl⟩⟩
  obtain ⟨r, ⟨w_lam, hw_lam_ne, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hset_ne htilde_enn_lt
  have hK_wlam_pos : 0 < K_q_W hΩ m ρ p q hq_top w_lam := by
    rcases lt_or_eq_of_le (K_q_W_nonneg hΩ hc2 p q hq_top w_lam) with hlt | heq0
    · exact hlt
    · have hwp : toW1p hΩ p q w_lam ≠ 0 :=
        fun h0 ↦ hw_lam_ne (injective_toW1p hΩ p q (h0.trans (map_zero _).symm))
      have hnum_pos : 0 < (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w_lam) +
          (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w_lam) :=
        add_pos_of_pos_of_nonneg
          (mul_pos (one_div_pos.mpr hp_pos)
            (weightedEnergy_pos_of_ne_zero hΩ hconn hp_top hc₁_mem hc₁_nn hc₁_pos hwp))
          (mul_nonneg (one_div_pos.mpr hq_pos).le (weightedEnergy_nonneg hc₂_nn _))
      rw [← heq0, mul_zero, ENNReal.ofReal_zero,
        ENNReal.div_zero (ENNReal.ofReal_ne_zero_iff.mpr hnum_pos)] at hr_lt
      exact absurd hr_lt (not_lt_of_ge le_top)
  rw [ENNReal.div_lt_iff
    (Or.inl (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos (one_div_pos.mpr hq_pos) hK_wlam_pos)))
    (Or.inl ENNReal.ofReal_ne_top), ← ENNReal.ofReal_mul hlam_pos.le,
    ENNReal.ofReal_lt_ofReal_iff
      (mul_pos hlam_pos (mul_pos (one_div_pos.mpr hq_pos) hK_wlam_pos))] at hr_lt
  have hJ_wlam_neg : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam w_lam < 0 := by
    let A : ℝ := (1 / p.toReal) * weightedEnergy Ω c₁ p (toW1p hΩ p q w_lam) +
      (1 / q.toReal) * weightedEnergy Ω c₂ q (toW1q hΩ p q w_lam)
    let K : ℝ := K_q_W hΩ m ρ p q hq_top w_lam
    have hdef : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam w_lam =
        A - (lam / q.toReal) * K :=
      rayleighFunctional_def hΩ c₁ c₂ m ρ p q hq_top lam w_lam
    have hr_lt' : A < lam * ((1 / q.toReal) * K) := hr_lt
    have heq_mul : (lam / q.toReal) * K = lam * ((1 / q.toReal) * K) := by ring
    linarith only [hdef, hr_lt', heq_mul]
  have hw_star_ne : w_star ≠ 0 := by
    intro h0
    have hle : rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam w_star ≤
        rayleighFunctional hΩ c₁ c₂ m ρ p q hq_top lam w_lam := hmin (mem_univ w_lam)
    rw [h0, rayleighFunctional_zero hΩ c₁ c₂ m ρ p q hp_top hq_top lam] at hle
    linarith only [hle, hJ_wlam_neg]
  refine (isEigenvalue_iff_exists_ne_zero_fderiv_eq_zero
    hΩ hc1 hc2 hp1 hp_top hq1 hq_top lam).mpr ?_
  exact ⟨w_star, hw_star_ne, (hmin.isLocalMin univ_mem).fderiv_eq_zero⟩

end SubcriticalEigenvalueExistence

end Papers.arxiv_2507_08229
