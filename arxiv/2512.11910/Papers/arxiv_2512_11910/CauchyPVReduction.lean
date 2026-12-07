module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2512_11910.AlgebraicIdentities

/-!
# General Cauchy Principal Value Reductions (Core & Positive-Weight Eq. (2))

Formalizes the Cauchy principal value prescription stated in Section 1 (`EIMT.tex:31–35`,
Equations (1)–(2)) when the outer function `F` has a simple pole at `c : ℝ`:

- `glasser_pv_of_simplePole`: core branch-reduction theorem for general smooth weights `w` and
  sum weights `H`.
- `sum_glasserBranch_poly_deriv_eq`: branch-derivative sum identity for polynomials.
- `glasser_polynomial_reduction_pv_of_simplePole`: for positive weights `a_k > 0` and strictly
  increasing poles `b_k`, excising symmetric `ε`-balls around the `n + 1` simple preimages
  `r_j = glasserBranch a b ha hb j c` of `u(x) = c` yields the same Cauchy principal value limit
  as excising `(c - ε, c + ε)` in `u`-space for `q(u) * F u`.
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology Real

public section

private lemma setIntegral_Ioc_one_div_sub_right {c ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    ∫ u : ℝ in Ioc (c + ε) (c + δ), 1 / (u - c) = Real.log (δ / ε) := by
  have hle : c + ε ≤ c + δ := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  simp_rw [one_div]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) c, add_sub_cancel_left,
    add_sub_cancel_left, integral_inv_of_pos hε (lt_of_lt_of_le hε hεδ)]

private lemma setIntegral_Ioc_one_div_sub_left {c ε δ : ℝ} (hε : 0 < ε) (hεδ : ε ≤ δ) :
    ∫ u : ℝ in Ioc (c - δ) (c - ε), 1 / (u - c) = -Real.log (δ / ε) := by
  have hle : c - δ ≤ c - ε := by linarith
  rw [← intervalIntegral.integral_of_le hle]
  simp_rw [one_div]
  rw [intervalIntegral.integral_comp_sub_right (fun t : ℝ => t⁻¹) c, sub_sub_cancel_left,
    sub_sub_cancel_left, integral_inv_of_neg (by linarith) (by linarith),
    neg_div_neg_eq, ← inv_div δ ε, Real.log_inv]

private lemma integrableOn_one_div_sub_Ioc_right {c ε δ : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => 1 / (u - c)) (Ioc (c + ε) (c + δ)) := by
  by_cases hlt : c + ε < c + δ
  · have hcont : ContinuousOn (fun u : ℝ => 1 / (u - c)) (Icc (c + ε) (c + δ)) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun u hu => by
        linarith [hu.1]
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [Ioc_eq_empty hlt]; exact integrableOn_empty

private lemma integrableOn_one_div_sub_Ioc_left {c ε δ : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun u : ℝ => 1 / (u - c)) (Ioc (c - δ) (c - ε)) := by
  by_cases hlt : c - δ < c - ε
  · have hcont : ContinuousOn (fun u : ℝ => 1 / (u - c)) (Icc (c - δ) (c - ε)) :=
      continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun u hu => by
        linarith [hu.2]
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · rw [Ioc_eq_empty hlt]; exact integrableOn_empty

private lemma aestronglyMeasurable_comp_glasserBranch {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (j : Fin (n + 1)) {w : ℝ → ℝ}
    (hw : AEStronglyMeasurable w volume) :
    AEStronglyMeasurable (fun u : ℝ => w (glasserBranch a b ha hb j u)) volume := by
  let w₀ : ℝ → ℝ := hw.mk w
  obtain ⟨S₀, hS_sub, _, hS_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hw.ae_eq_mk)
  let xj : ℝ → ℝ := glasserBranch a b ha hb j
  have hzero : S₀.indicator (fun _ => (1 : ℝ)) =ᵐ[volume] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hS_null
    by_contra hx_not
    exact hx (Set.indicator_of_notMem hx_not _)
  have hS_int_zero : IntegrableOn (S₀.indicator (fun _ => (1 : ℝ))) (glasserInterval n b j) :=
    (integrable_zero ℝ ℝ _).congr (ae_restrict_of_ae hzero.symm)
  have hu_int : Integrable (fun u : ℝ => deriv xj u * S₀.indicator (fun _ => (1 : ℝ)) (xj u)) :=
    (integrableOn_glasserInterval_iff ha hb j _).mp hS_int_zero
  have hu_integral_zero : ∫ u : ℝ, deriv xj u * S₀.indicator (fun _ => (1 : ℝ)) (xj u) = 0 := by
    rw [← setIntegral_glasserInterval_eq ha hb j]
    exact integral_eq_zero_of_ae (ae_restrict_of_ae hzero)
  have hu_nn : ∀ᵐ u ∂volume, 0 ≤ deriv xj u * S₀.indicator (fun _ => (1 : ℝ)) (xj u) :=
    Filter.Eventually.of_forall fun u => mul_nonneg (deriv_glasserBranch_pos ha hb j u).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  have hu_ae_zero := (integral_eq_zero_iff_of_nonneg_ae hu_nn hu_int).mp hu_integral_zero
  have hw_ae : (fun u : ℝ => w (xj u)) =ᵐ[volume] fun u : ℝ => w₀ (xj u) := by
    refine hu_ae_zero.mono fun u hu => ?_
    dsimp only [Pi.zero_apply] at hu
    rcases mul_eq_zero.mp hu with hderiv | hind
    · exact absurd hderiv (deriv_glasserBranch_pos ha hb j u).ne'
    · by_contra hne
      have hmem : xj u ∈ S₀ := hS_sub hne
      rw [Set.indicator_of_mem hmem] at hind
      exact one_ne_zero hind
  exact (hw.stronglyMeasurable_mk.measurable.comp
    (continuous_glasserBranch ha hb j).measurable).aestronglyMeasurable.congr hw_ae.symm

private lemma differentiableAt_deriv_glasserBranch {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) (j : Fin (n + 1)) (c : ℝ) :
    DifferentiableAt ℝ (deriv (glasserBranch a b ha hb j)) c := by
  have hderiv_eq : deriv (glasserBranch a b ha hb j) = fun u : ℝ =>
      (1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2)⁻¹ := by
    ext u; exact (hasDerivAt_glasserBranch ha hb j u).deriv
  rw [hderiv_eq]
  have hx_diff : DifferentiableAt ℝ (glasserBranch a b ha hb j) c :=
    (hasDerivAt_glasserBranch ha hb j c).differentiableAt
  have hsum_diff : DifferentiableAt ℝ
      (fun u : ℝ => 1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j u - b k) ^ 2) c := by
    refine (differentiableAt_const _).add (DifferentiableAt.fun_sum fun k _ => ?_)
    have hne : glasserBranch a b ha hb j c - b k ≠ 0 :=
      sub_ne_zero.mpr (notMem_range_of_mem_glasserInterval hb
        (glasserBranch_mem_interval ha hb j c) k)
    exact (differentiableAt_const _).div ((hx_diff.sub (differentiableAt_const _)).pow 2)
      (pow_ne_zero 2 hne)
  have hpos : 0 < 1 + ∑ k : Fin n, a k / (glasserBranch a b ha hb j c - b k) ^ 2 := by
    have hsum_nn : 0 ≤ ∑ k : Fin n, a k / (glasserBranch a b ha hb j c - b k) ^ 2 :=
      Finset.sum_nonneg fun k _ => div_nonneg (ha k).le (sq_nonneg _)
    linarith
  exact hsum_diff.inv hpos.ne'

private lemma integrableOn_sub_div_of_differentiableAt {h : ℝ → ℝ} {c : ℝ}
    (hh_meas : AEStronglyMeasurable h volume) (hh_diff : DifferentiableAt ℝ h c) :
    ∃ δ > 0, IntegrableOn (fun u : ℝ => (h u - h c) / (u - c)) (Ioo (c - δ) (c + δ)) := by
  obtain ⟨C, hbound⟩ := hh_diff.isBigO_sub.bound
  rw [Metric.eventually_nhds_iff] at hbound
  obtain ⟨δ, hδ_pos, hδ_bound⟩ := hbound
  refine ⟨δ, hδ_pos, ?_⟩
  have h_inv : AEStronglyMeasurable (fun u : ℝ => (u - c)⁻¹) volume :=
    (measurable_id.sub measurable_const).inv.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (h u - h c) / (u - c)) (volume.restrict
      (Ioo (c - δ) (c + δ))) :=
    (((hh_meas.sub aestronglyMeasurable_const).mul h_inv).congr
      (Filter.Eventually.of_forall fun u => (div_eq_mul_inv _ _).symm)).restrict
  have hconst : IntegrableOn (fun _ : ℝ => max C 0) (Ioo (c - δ) (c + δ)) :=
    integrableOn_const (by simp)
  refine hconst.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  by_cases huc : u = c
  · subst huc; simp
  · have hdist : dist u c < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hb := hδ_bound hdist
    rw [Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr huc))]
    simpa [Real.norm_eq_abs] using hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 0)
      (abs_nonneg _))

private lemma glasserInterval_diff_Ioo_image {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) {c ε : ℝ}
    (hsub : glasserBranch a b ha hb j c - ε ∈ glasserInterval n b j)
    (hadd : glasserBranch a b ha hb j c + ε ∈ glasserInterval n b j) :
    glasserBranch a b ha hb j ''
        (Iic (glasserMap n a b (glasserBranch a b ha hb j c - ε)) ∪
          Ici (glasserMap n a b (glasserBranch a b ha hb j c + ε))) =
      glasserInterval n b j \
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε) := by
  let xj := glasserBranch a b ha hb j
  let r := xj c
  let aε := glasserMap n a b (r - ε)
  let bε := glasserMap n a b (r + ε)
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨glasserBranch_mem_interval ha hb j v, ?_⟩
    rintro ⟨h1, h2⟩
    rcases hv with hvL | hvR
    · have hle : xj v ≤ xj aε := (strictMono_glasserBranch ha hb j).monotone hvL
      dsimp only [aε, r, xj] at hle
      rw [glasserBranch_glasserMap ha hb hsub] at hle
      linarith
    · have hle : xj bε ≤ xj v := (strictMono_glasserBranch ha hb j).monotone hvR
      dsimp only [bε, r, xj] at hle
      rw [glasserBranch_glasserMap ha hb hadd] at hle
      linarith
  · rintro ⟨hx_int, hx_not⟩
    refine ⟨glasserMap n a b x, ?_, glasserBranch_glasserMap ha hb hx_int⟩
    simp only [mem_Ioo, not_and_or, not_lt] at hx_not
    rcases hx_not with h1 | h2
    · left
      change glasserMap n a b x ≤ aε
      rw [← (strictMono_glasserBranch ha hb j).le_iff_le, glasserBranch_glasserMap ha hb hx_int]
      dsimp only [aε, r, xj]
      rw [glasserBranch_glasserMap ha hb hsub]
      exact h1
    · right
      change bε ≤ glasserMap n a b x
      rw [← (strictMono_glasserBranch ha hb j).le_iff_le, glasserBranch_glasserMap ha hb hx_int]
      dsimp only [bε, r, xj]
      rw [glasserBranch_glasserMap ha hb hadd]
      exact h2

private lemma compl_Ioo_eq (a b : ℝ) : (Ioo a b)ᶜ = Iic a ∪ Ici b := by
  ext x; simp only [mem_compl_iff, mem_Ioo, mem_union, mem_Iic, mem_Ici, not_and_or, not_lt]

private lemma compl_Ioo_ae_eq (a b : ℝ) : (Ioo a b : Set ℝ)ᶜ =ᵐ[volume] Iic a ∪ Ioi b := by
  rw [compl_Ioo_eq]
  exact Filter.EventuallyEqSet.union (MeasureTheory.ae_eq_set.mpr ⟨by simp, by simp⟩)
    Ioi_ae_eq_Ici.symm

private lemma integrableOn_uSpace_all_eps {H g F : ℝ → ℝ} {c δ₀ : ℝ}
    (hF_eq : ∀ u ≠ c, F u = g u / (u - c))
    (h_out : IntegrableOn (fun u : ℝ => H u * F u) (Ioo (c - δ₀) (c + δ₀))ᶜ)
    (h_in : IntegrableOn (fun u : ℝ => (H u * g u - H c * g c) / (u - c))
      (Ioo (c - δ₀) (c + δ₀))) :
    ∀ ε > 0, IntegrableOn (fun u : ℝ => H u * F u) (Ioo (c - ε) (c + ε))ᶜ := by
  intro ε hε
  by_cases hle : δ₀ ≤ ε
  · exact h_out.mono_set (compl_subset_compl.mpr (Ioo_subset_Ioo (by linarith) (by linarith)))
  · push Not at hle
    have h_in_Icc : IntegrableOn (fun u : ℝ => (H u * g u - H c * g c) / (u - c))
        (Icc (c - δ₀) (c + δ₀)) :=
      (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp h_in
    let L := Ioc (c - δ₀) (c - ε)
    let R := Ioc (c + ε) (c + δ₀)
    have hqL : IntegrableOn (fun u => (H u * g u - H c * g c) / (u - c)) L :=
      h_in_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
    have hqR : IntegrableOn (fun u => (H u * g u - H c * g c) / (u - c)) R :=
      h_in_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))
    have hpL : IntegrableOn (fun u => H c * g c * (1 / (u - c))) L :=
      (integrableOn_one_div_sub_Ioc_left hε).const_mul _
    have hpR : IntegrableOn (fun u => H c * g c * (1 / (u - c))) R :=
      (integrableOn_one_div_sub_Ioc_right hε).const_mul _
    have hInt_L : IntegrableOn (fun u => H u * F u) L := by
      refine (hqL.add hpL).congr_fun (fun u hu => ?_) measurableSet_Ioc
      have hne : u ≠ c := by linarith [hu.2]
      simp only [Pi.add_apply]
      rw [hF_eq u hne]
      have hsub : u - c ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]
      ring
    have hInt_R : IntegrableOn (fun u => H u * F u) R := by
      refine (hqR.add hpR).congr_fun (fun u hu => ?_) measurableSet_Ioc
      have hne : u ≠ c := by linarith [hu.1]
      simp only [Pi.add_apply]
      rw [hF_eq u hne]
      have hsub : u - c ≠ 0 := sub_ne_zero.mpr hne
      field_simp [hsub]
      ring
    have hInt_Iic : IntegrableOn (fun u => H u * F u) (Iic (c - δ₀)) :=
      h_out.mono_set fun u hu => by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inl hu
    have hInt_Ioi : IntegrableOn (fun u => H u * F u) (Ioi (c + δ₀)) :=
      h_out.mono_set fun u hu => by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inr (le_of_lt hu)
    have hInt_Iic_eps : IntegrableOn (fun u => H u * F u) (Iic (c - ε)) := by
      rw [← Iic_union_Ioc_eq_Iic (by linarith : c - δ₀ ≤ c - ε)]
      exact hInt_Iic.union hInt_L
    have hInt_Ioi_eps : IntegrableOn (fun u => H u * F u) (Ioi (c + ε)) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by linarith : c + ε ≤ c + δ₀)]
      exact hInt_R.union hInt_Ioi
    have hAE_eps : (Ioo (c - ε) (c + ε) : Set ℝ)ᶜ =ᵐ[volume] Iic (c - ε) ∪ Ioi (c + ε) :=
      compl_Ioo_ae_eq (c - ε) (c + ε)
    rw [integrableOn_congr_set_ae hAE_eps]
    exact hInt_Iic_eps.union hInt_Ioi_eps

private lemma tendsto_uSpace_pv_of_simplePole {H g F : ℝ → ℝ} {c δ₀ : ℝ} (hδ0 : 0 < δ₀)
    (hF_eq : ∀ u ≠ c, F u = g u / (u - c))
    (h_out : IntegrableOn (fun u : ℝ => H u * F u) (Ioo (c - δ₀) (c + δ₀))ᶜ)
    (h_in : IntegrableOn (fun u : ℝ => (H u * g u - H c * g c) / (u - c))
      (Ioo (c - δ₀) (c + δ₀))) :
    (∀ ε > 0, IntegrableOn (fun u : ℝ => H u * F u) (Ioo (c - ε) (c + ε))ᶜ) ∧
    Tendsto (fun ε : ℝ => ∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ, H u * F u) (𝓝[>] 0)
      (𝓝 ((∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, H u * F u) +
        ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀), (H u * g u - H c * g c) / (u - c))) := by
  have h_all_out := integrableOn_uSpace_all_eps hF_eq h_out h_in
  refine ⟨h_all_out, ?_⟩
  have h_in_Icc : IntegrableOn (fun u : ℝ => (H u * g u - H c * g c) / (u - c))
      (Icc (c - δ₀) (c + δ₀)) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp h_in
  let q : ℝ → ℝ := fun u => (H u * g u - H c * g c) / (u - c)
  have hlim_in : Tendsto (fun ε : ℝ =>
      ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
        (Ioc (c - δ₀) (c - ε) ∪ Ioc (c + ε) (c + δ₀)).indicator q u)
      (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioo (c - δ₀) (c + δ₀), q u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖q u‖) ?_ ?_ h_in.norm ?_
    · refine Eventually.of_forall fun ε => ?_
      exact h_in.aestronglyMeasurable.indicator (measurableSet_Ioc.union measurableSet_Ioc)
    · refine Eventually.of_forall fun ε => ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Ioc (c - δ₀) (c - ε) ∪ Ioc (c + ε) (c + δ₀) <;> simp [hu]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rcases lt_trichotomy u c with hlt | heq | hgt
      · have hdist : 0 < c - u := sub_pos.mpr hlt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min hdist hδ0)] with ε hε
        have hmem : u ∈ Ioc (c - δ₀) (c - ε) ∪ Ioc (c + ε) (c + δ₀) :=
          Or.inl ⟨hu.1, by linarith [hε.2, min_le_left (c - u) δ₀]⟩
        simp [hmem]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hε_pos : 0 < ε := mem_Ioi.mp hε
        have hnot : u ∉ Ioc (c - δ₀) (c - ε) ∪ Ioc (c + ε) (c + δ₀) := by
          rw [heq]; rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
        rw [Set.indicator_of_notMem hnot]; dsimp only [q]; rw [heq, sub_self, zero_div]
      · have hdist : 0 < u - c := sub_pos.mpr hgt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT (lt_min hdist hδ0)] with ε hε
        have hmem : u ∈ Ioc (c - δ₀) (c - ε) ∪ Ioc (c + ε) (c + δ₀) :=
          Or.inr ⟨by linarith [hε.2, min_le_left (u - c) δ₀], hu.2.le⟩
        simp [hmem]
  have h_eq : ∀ ε ∈ Ioo (0 : ℝ) δ₀,
      (∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ, H u * F u) =
        (∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, H u * F u) +
          ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
            (Ioc (c - δ₀) (c - ε) ∪ Ioc (c + ε) (c + δ₀)).indicator q u := by
    intro ε hε
    have hε_pos : 0 < ε := hε.1
    have hεδ : ε < δ₀ := hε.2
    let L := Ioc (c - δ₀) (c - ε)
    let R := Ioc (c + ε) (c + δ₀)
    have hAE_eps : (Ioo (c - ε) (c + ε) : Set ℝ)ᶜ =ᵐ[volume] Iic (c - ε) ∪ Ioi (c + ε) :=
      compl_Ioo_ae_eq (c - ε) (c + ε)
    have hAE_d0 : (Ioo (c - δ₀) (c + δ₀) : Set ℝ)ᶜ =ᵐ[volume] Iic (c - δ₀) ∪ Ioi (c + δ₀) :=
      compl_Ioo_ae_eq (c - δ₀) (c + δ₀)
    have hL_sub : L ⊆ (Ioo (c - ε) (c + ε))ᶜ := fun u hu => by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inl hu.2
    have hR_sub : R ⊆ (Ioo (c - ε) (c + ε))ᶜ := fun u hu => by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inr hu.1.le
    have hInt_L : IntegrableOn (fun u => H u * F u) L := (h_all_out ε hε_pos).mono_set hL_sub
    have hInt_R : IntegrableOn (fun u => H u * F u) R := (h_all_out ε hε_pos).mono_set hR_sub
    have hInt_Iic : IntegrableOn (fun u => H u * F u) (Iic (c - δ₀)) :=
      h_out.mono_set fun u hu => by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inl hu
    have hInt_Ioi : IntegrableOn (fun u => H u * F u) (Ioi (c + δ₀)) :=
      h_out.mono_set fun u hu => by
        simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inr (le_of_lt hu)
    have hInt_Iic_eps : IntegrableOn (fun u => H u * F u) (Iic (c - ε)) := by
      rw [← Iic_union_Ioc_eq_Iic (by linarith : c - δ₀ ≤ c - ε)]
      exact hInt_Iic.union hInt_L
    have hInt_Ioi_eps : IntegrableOn (fun u => H u * F u) (Ioi (c + ε)) := by
      rw [← Ioc_union_Ioi_eq_Ioi (by linarith : c + ε ≤ c + δ₀)]
      exact hInt_R.union hInt_Ioi
    have hdisj_eps : Disjoint (Iic (c - ε)) (Ioi (c + ε)) :=
      disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iic.mp h1, mem_Ioi.mp h2]
    have hdisj_d0 : Disjoint (Iic (c - δ₀)) (Ioi (c + δ₀)) :=
      disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iic.mp h1, mem_Ioi.mp h2]
    have hdisj_L : Disjoint (Iic (c - δ₀)) L :=
      disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iic.mp h1, h2.1]
    have hdisj_R : Disjoint R (Ioi (c + δ₀)) :=
      disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
    have hdisj_LR : Disjoint L R :=
      disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, h2.1]
    have hqL : IntegrableOn q L :=
      h_in_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
    have hqR : IntegrableOn q R :=
      h_in_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))
    have hL_eq : ∫ u in L, H u * F u =
        (∫ u in L, q u) + H c * g c * ∫ u in L, 1 / (u - c) := by
      have hpL : IntegrableOn (fun u => H c * g c * (1 / (u - c))) L :=
        (integrableOn_one_div_sub_Ioc_left hε_pos).const_mul _
      rw [← integral_const_mul, ← integral_add hqL hpL]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hne : u ≠ c := by linarith [hu.2]
      rw [hF_eq u hne]; dsimp only [q]; field_simp [sub_ne_zero.mpr hne]; ring
    have hR_eq : ∫ u in R, H u * F u =
        (∫ u in R, q u) + H c * g c * ∫ u in R, 1 / (u - c) := by
      have hpR : IntegrableOn (fun u => H c * g c * (1 / (u - c))) R :=
        (integrableOn_one_div_sub_Ioc_right hε_pos).const_mul _
      rw [← integral_const_mul, ← integral_add hqR hpR]
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hne : u ≠ c := by linarith [hu.1]
      rw [hF_eq u hne]; dsimp only [q]; field_simp [sub_ne_zero.mpr hne]; ring
    have hcancel : (∫ u in L, 1 / (u - c)) + ∫ u in R, 1 / (u - c) = 0 := by
      rw [setIntegral_Ioc_one_div_sub_left hε_pos hεδ.le,
        setIntegral_Ioc_one_div_sub_right hε_pos hεδ.le]
      ring
    have hind_eq : ∫ u in Ioo (c - δ₀) (c + δ₀), (L ∪ R).indicator q u =
        (∫ u in L, q u) + ∫ u in R, q u := by
      have hLR_sub : L ∪ R ⊆ Icc (c - δ₀) (c + δ₀) := union_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))
      rw [setIntegral_congr_set Ioo_ae_eq_Icc,
        setIntegral_indicator (measurableSet_Ioc.union measurableSet_Ioc),
        inter_eq_self_of_subset_right hLR_sub,
        setIntegral_union hdisj_LR measurableSet_Ioc hqL hqR]
    rw [setIntegral_congr_set hAE_eps,
      setIntegral_union hdisj_eps measurableSet_Ioi hInt_Iic_eps hInt_Ioi_eps,
      setIntegral_congr_set hAE_d0,
      setIntegral_union hdisj_d0 measurableSet_Ioi hInt_Iic hInt_Ioi,
      show Iic (c - ε) = Iic (c - δ₀) ∪ L from (Iic_union_Ioc_eq_Iic (by linarith)).symm,
      setIntegral_union hdisj_L measurableSet_Ioc hInt_Iic hInt_L,
      show Ioi (c + ε) = R ∪ Ioi (c + δ₀) from (Ioc_union_Ioi_eq_Ioi (by linarith)).symm,
      setIntegral_union hdisj_R measurableSet_Ioi hInt_R hInt_Ioi,
      hL_eq, hR_eq, hind_eq]
    linear_combination (H c * g c) * hcancel
  refine (tendsto_const_nhds.add hlim_in).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ0] with ε hε
  exact (h_eq ε hε).symm

private lemma branch_pv_of_simplePole {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (j : Fin (n + 1)) {w g F : ℝ → ℝ} {c δ₁ δ₀ : ℝ}
    (hδ1 : 0 < δ₁) (hδ0 : 0 < δ₀)
    (hF_eq : ∀ u ≠ c, F u = g u / (u - c))
    (hI_sub : ∀ ε ∈ Ioo (0 : ℝ) δ₁,
      glasserBranch a b ha hb j c - ε ∈ glasserInterval n b j ∧
      glasserBranch a b ha hb j c + ε ∈ glasserInterval n b j)
    (hmap_sub : c - δ₀ < glasserMap n a b (glasserBranch a b ha hb j c - δ₁ / 2) ∧
      glasserMap n a b (glasserBranch a b ha hb j c + δ₁ / 2) < c + δ₀)
    (h_out : ∀ ε ∈ Ioo (0 : ℝ) δ₁, IntegrableOn (fun x : ℝ => w x * F (glasserMap n a b x))
      (glasserInterval n b j \
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)))
    (h_in : IntegrableOn (fun u : ℝ =>
      (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
        w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) / (u - c))
      (Ioo (c - δ₀) (c + δ₀))) :
    IntegrableOn (fun u : ℝ =>
      w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u)
      (Ioo (c - δ₀) (c + δ₀))ᶜ ∧
    Tendsto (fun ε : ℝ => ∫ x : ℝ in glasserInterval n b j \
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε),
      w x * F (glasserMap n a b x)) (𝓝[>] 0)
      (𝓝 ((∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ,
        w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u) +
        ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
          (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
            w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) /
            (u - c))) := by
  let xj := glasserBranch a b ha hb j
  let r := xj c
  let p : ℝ → ℝ := fun u => w (xj u) * deriv xj u
  let h : ℝ → ℝ := fun u => p u * g u
  let q : ℝ → ℝ := fun u => (h u - h c) / (u - c)
  have h_in_Icc : IntegrableOn q (Icc (c - δ₀) (c + δ₀)) :=
    (integrableOn_congr_set_ae Ioo_ae_eq_Icc).mp h_in
  have hx_diff : ∀ u : ℝ, DifferentiableAt ℝ xj u := fun u =>
    (hasDerivAt_glasserBranch ha hb j u).differentiableAt
  have ha_half : c - δ₀ < glasserMap n a b (r - δ₁ / 2) := hmap_sub.1
  have hb_half : glasserMap n a b (r + δ₁ / 2) < c + δ₀ := hmap_sub.2
  have hderiv_r : HasDerivAt (glasserMap n a b)
      (1 + ∑ k : Fin n, a k / (r - b k) ^ 2) r :=
    hasDerivAt_glasserMap n a b
      (notMem_range_of_mem_glasserInterval hb (glasserBranch_mem_interval ha hb j c))
  set u' : ℝ := 1 + ∑ k : Fin n, a k / (r - b k) ^ 2
  have hu'_pos : 0 < u' := by
    have : 0 ≤ ∑ k : Fin n, a k / (r - b k) ^ 2 :=
      Finset.sum_nonneg fun k _ => div_nonneg (ha k).le (sq_nonneg _)
    linarith
  have hx_j_image_int : ∀ ε ∈ Ioo (0 : ℝ) δ₁,
      IntegrableOn (fun u : ℝ => p u * F u)
        (Iic (glasserMap n a b (r - ε)) ∪ Ici (glasserMap n a b (r + ε))) ∧
      ∫ x : ℝ in glasserInterval n b j \ Ioo (r - ε) (r + ε), w x * F (glasserMap n a b x) =
        ∫ u : ℝ in (Ioo (glasserMap n a b (r - ε)) (glasserMap n a b (r + ε)))ᶜ, p u * F u := by
    intro ε hε
    obtain ⟨h1, h2⟩ := hI_sub ε hε
    let U := Iic (glasserMap n a b (r - ε)) ∪ Ici (glasserMap n a b (r + ε))
    have hU_meas : MeasurableSet U := measurableSet_Iic.union measurableSet_Ici
    have himg : xj '' U = glasserInterval n b j \ Ioo (r - ε) (r + ε) :=
      glasserInterval_diff_Ioo_image ha hb j h1 h2
    have hderiv_at : ∀ u ∈ U, HasDerivAt xj (deriv xj u) u := fun u _ => (hx_diff u).hasDerivAt
    have hmono : MonotoneOn xj U := (strictMono_glasserBranch ha hb j).monotone.monotoneOn U
    have hint_S : IntegrableOn (fun x : ℝ => w x * F (glasserMap n a b x)) (xj '' U) := by
      rw [himg]; exact h_out ε hε
    have hint_U' : IntegrableOn
        (fun u : ℝ => deriv xj u • (w (xj u) * F (glasserMap n a b (xj u)))) U :=
      (integrableOn_image_iff_integrableOn_deriv_smul_of_monotoneOn hU_meas
        (fun u hu => (hderiv_at u hu).hasDerivWithinAt) hmono _).mp hint_S
    have hint_U : IntegrableOn (fun u : ℝ => p u * F u) U := by
      refine hint_U'.congr_fun (fun u _ => ?_) hU_meas
      dsimp only [p, xj]
      rw [glasserMap_glasserBranch, smul_eq_mul]; ring
    have hAE_U : (U : Set ℝ) =ᵐ[volume]
        (Ioo (glasserMap n a b (r - ε)) (glasserMap n a b (r + ε)))ᶜ := by
      rw [compl_Ioo_eq]
    refine ⟨hint_U, ?_⟩
    rw [← himg, integral_image_eq_integral_deriv_smul_of_monotoneOn hU_meas
      (fun u hu => (hderiv_at u hu).hasDerivWithinAt) hmono _, setIntegral_congr_set hAE_U]
    refine setIntegral_congr_fun measurableSet_Ioo.compl fun u _ => ?_
    dsimp only [p, xj]
    rw [glasserMap_glasserBranch, smul_eq_mul]; ring
  have h_out_d0 : IntegrableOn (fun u : ℝ => p u * F u) (Ioo (c - δ₀) (c + δ₀))ᶜ := by
    have hhalf_int := (hx_j_image_int (δ₁ / 2) ⟨by linarith, by linarith⟩).1
    refine hhalf_int.mono_set fun u hu => ?_
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt] at hu
    rcases hu with hle | hge
    · left; exact mem_Iic.mpr (hle.trans ha_half.le)
    · right; exact mem_Ici.mpr (hb_half.le.trans hge)
  refine ⟨h_out_d0, ?_⟩
  let aε : ℝ → ℝ := fun ε => c - glasserMap n a b (r - ε)
  let bε : ℝ → ℝ := fun ε => glasserMap n a b (r + ε) - c
  have hid_nhds : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ha_tend : Tendsto aε (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hu_r : glasserMap n a b r = c := glasserMap_glasserBranch ha hb j c
    have hsub_r : Tendsto (fun ε : ℝ => r - ε) (𝓝[>] 0) (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).sub hid_nhds
    have hlim := (tendsto_const_nhds (x := c)).sub (hderiv_r.continuousAt.tendsto.comp hsub_r)
    change Tendsto aε (𝓝[>] 0) (𝓝 (c - glasserMap n a b r)) at hlim
    rwa [hu_r, sub_self] at hlim
  have hb_tend : Tendsto bε (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hu_r : glasserMap n a b r = c := glasserMap_glasserBranch ha hb j c
    have hadd_r : Tendsto (fun ε : ℝ => r + ε) (𝓝[>] 0) (𝓝 r) := by
      simpa using (tendsto_const_nhds (x := r)).add hid_nhds
    have hlim := (hderiv_r.continuousAt.tendsto.comp hadd_r).sub (tendsto_const_nhds (x := c))
    change Tendsto bε (𝓝[>] 0) (𝓝 (glasserMap n a b r - c)) at hlim
    rwa [hu_r, sub_self] at hlim
  have hb_div : Tendsto (fun ε : ℝ => bε ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 u') := by
    have hadd_within : Tendsto (fun ε : ℝ => r + ε) (𝓝[>] 0) (𝓝[≠] r) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := r)).add hid_nhds)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [mem_Ioi.mp hε]))
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hderiv_r).comp hadd_within
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    change slope (glasserMap n a b) r (r + ε) = bε ε / ε
    rw [slope_def_field, glasserMap_glasserBranch, add_sub_cancel_left]
  have ha_div : Tendsto (fun ε : ℝ => aε ε / ε) (𝓝[>] (0 : ℝ)) (𝓝 u') := by
    have hsub_within : Tendsto (fun ε : ℝ => r - ε) (𝓝[>] 0) (𝓝[≠] r) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using (tendsto_const_nhds (x := r)).sub hid_nhds)
        (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun ε hε => by
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          linarith [mem_Ioi.mp hε]))
    have hsl := (hasDerivAt_iff_tendsto_slope.mp hderiv_r).comp hsub_within
    refine hsl.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    change slope (glasserMap n a b) r (r - ε) = aε ε / ε
    rw [slope_def_field, glasserMap_glasserBranch, sub_sub_cancel_left]
    dsimp [aε]; ring
  have hratio : Tendsto (fun ε : ℝ => aε ε / bε ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hq := ha_div.div hb_div hu'_pos.ne'
    rw [div_self hu'_pos.ne'] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := (mem_Ioi.mp hε).ne'
    change (aε ε / ε) / (bε ε / ε) = aε ε / bε ε
    field_simp [hε_ne]
  have hlog_tend : Tendsto (fun ε : ℝ => Real.log (aε ε / bε ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
  have hlim_in : Tendsto (fun ε : ℝ =>
      ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
        (Ioc (c - δ₀) (c - aε ε) ∪ Ioc (c + bε ε) (c + δ₀)).indicator q u)
      (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioo (c - δ₀) (c + δ₀), q u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖q u‖) ?_ ?_ h_in.norm ?_
    · refine Eventually.of_forall fun ε => ?_
      exact h_in.aestronglyMeasurable.indicator (measurableSet_Ioc.union measurableSet_Ioc)
    · refine Eventually.of_forall fun ε => ae_of_all _ fun u => ?_
      by_cases hu : u ∈ Ioc (c - δ₀) (c - aε ε) ∪ Ioc (c + bε ε) (c + δ₀) <;> simp [hu]
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rcases lt_trichotomy u c with hlt | heq | hgt
      · have hdist : 0 < c - u := sub_pos.mpr hlt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [ha_tend (Iio_mem_nhds hdist)] with ε hε
        have hmem : u ∈ Ioc (c - δ₀) (c - aε ε) ∪ Ioc (c + bε ε) (c + δ₀) :=
          Or.inl ⟨hu.1, by linarith [mem_Iio.mp hε]⟩
        simp [hmem]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [Ioo_mem_nhdsGT hδ1] with ε hε
        have hr_mem := glasserBranch_mem_interval ha hb j c
        have h12 := hI_sub ε hε
        have ha_pos : 0 < aε ε := by
          dsimp [aε]; rw [sub_pos, ← glasserMap_glasserBranch ha hb j c]
          exact strictMonoOn_glasserMap_interval ha hb j h12.1 hr_mem (by linarith [hε.1])
        have hb_pos : 0 < bε ε := by
          dsimp [bε]; rw [sub_pos, ← glasserMap_glasserBranch ha hb j c]
          exact strictMonoOn_glasserMap_interval ha hb j hr_mem h12.2 (by linarith [hε.1])
        have hnot : u ∉ Ioc (c - δ₀) (c - aε ε) ∪ Ioc (c + bε ε) (c + δ₀) := by
          rw [heq]; rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
        rw [Set.indicator_of_notMem hnot]; dsimp only [q]; rw [heq, sub_self, zero_div]
      · have hdist : 0 < u - c := sub_pos.mpr hgt
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hb_tend (Iio_mem_nhds hdist)] with ε hε
        have hmem : u ∈ Ioc (c - δ₀) (c - aε ε) ∪ Ioc (c + bε ε) (c + δ₀) :=
          Or.inr ⟨by linarith [mem_Iio.mp hε], hu.2.le⟩
        simp [hmem]
  have hlim_all : Tendsto (fun ε : ℝ =>
      ((∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, p u * F u) +
        ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
          (Ioc (c - δ₀) (c - aε ε) ∪ Ioc (c + bε ε) (c + δ₀)).indicator q u) +
        h c * Real.log (aε ε / bε ε))
      (𝓝[>] 0)
      (𝓝 ((∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, p u * F u) +
        ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀), q u)) := by
    have := ((tendsto_const_nhds (x := ∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, p u * F u)).add
      hlim_in).add (hlog_tend.const_mul (h c))
    simpa [mul_zero, add_zero] using this
  refine hlim_all.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hδ1, ha_tend (Iio_mem_nhds hδ0),
    hb_tend (Iio_mem_nhds hδ0)] with ε hε ha_lt hb_lt
  have hr_mem := glasserBranch_mem_interval ha hb j c
  have h12 := hI_sub ε hε
  have ha_pos : 0 < aε ε := by
    dsimp [aε]; rw [sub_pos, ← glasserMap_glasserBranch ha hb j c]
    exact strictMonoOn_glasserMap_interval ha hb j h12.1 hr_mem (by linarith [hε.1])
  have hb_pos : 0 < bε ε := by
    dsimp [bε]; rw [sub_pos, ← glasserMap_glasserBranch ha hb j c]
    exact strictMonoOn_glasserMap_interval ha hb j hr_mem h12.2 (by linarith [hε.1])
  have ha_d0 : aε ε < δ₀ := mem_Iio.mp ha_lt
  have hb_d0 : bε ε < δ₀ := mem_Iio.mp hb_lt
  obtain ⟨hint_U, hint_eq⟩ := hx_j_image_int ε hε
  rw [hint_eq]
  have ha_eq : glasserMap n a b (r - ε) = c - aε ε := by dsimp [aε]; ring
  have hb_eq : glasserMap n a b (r + ε) = c + bε ε := by dsimp [bε]; ring
  rw [ha_eq, hb_eq]
  let L := Ioc (c - δ₀) (c - aε ε)
  let R := Ioc (c + bε ε) (c + δ₀)
  have hAE_eps : (Ioo (c - aε ε) (c + bε ε) : Set ℝ)ᶜ =ᵐ[volume]
      Iic (c - aε ε) ∪ Ioi (c + bε ε) :=
    compl_Ioo_ae_eq (c - aε ε) (c + bε ε)
  have hAE_d0 : (Ioo (c - δ₀) (c + δ₀) : Set ℝ)ᶜ =ᵐ[volume] Iic (c - δ₀) ∪ Ioi (c + δ₀) :=
    compl_Ioo_ae_eq (c - δ₀) (c + δ₀)
  have hU_compl : (Ioo (c - aε ε) (c + bε ε) : Set ℝ)ᶜ =
      Iic (glasserMap n a b (r - ε)) ∪ Ici (glasserMap n a b (r + ε)) := by
    rw [ha_eq, hb_eq, compl_Ioo_eq]
  have hint_compl : IntegrableOn (fun u => p u * F u) (Ioo (c - aε ε) (c + bε ε))ᶜ := by
    rw [hU_compl]; exact hint_U
  have hL_sub : L ⊆ (Ioo (c - aε ε) (c + bε ε))ᶜ := fun u hu => by
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inl hu.2
  have hR_sub : R ⊆ (Ioo (c - aε ε) (c + bε ε))ᶜ := fun u hu => by
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inr hu.1.le
  have hInt_L : IntegrableOn (fun u => p u * F u) L := hint_compl.mono_set hL_sub
  have hInt_R : IntegrableOn (fun u => p u * F u) R := hint_compl.mono_set hR_sub
  have hInt_Iic : IntegrableOn (fun u => p u * F u) (Iic (c - δ₀)) :=
    h_out_d0.mono_set fun u hu => by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inl hu
  have hInt_Ioi : IntegrableOn (fun u => p u * F u) (Ioi (c + δ₀)) :=
    h_out_d0.mono_set fun u hu => by
      simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt]; exact Or.inr (le_of_lt hu)
  have hInt_Iic_eps : IntegrableOn (fun u => p u * F u) (Iic (c - aε ε)) := by
    rw [← Iic_union_Ioc_eq_Iic (by linarith : c - δ₀ ≤ c - aε ε)]
    exact hInt_Iic.union hInt_L
  have hInt_Ioi_eps : IntegrableOn (fun u => p u * F u) (Ioi (c + bε ε)) := by
    rw [← Ioc_union_Ioi_eq_Ioi (by linarith : c + bε ε ≤ c + δ₀)]
    exact hInt_R.union hInt_Ioi
  have hdisj_eps : Disjoint (Iic (c - aε ε)) (Ioi (c + bε ε)) :=
    disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iic.mp h1, mem_Ioi.mp h2]
  have hdisj_d0 : Disjoint (Iic (c - δ₀)) (Ioi (c + δ₀)) :=
    disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iic.mp h1, mem_Ioi.mp h2]
  have hdisj_L : Disjoint (Iic (c - δ₀)) L :=
    disjoint_left.mpr fun u h1 h2 => by linarith [mem_Iic.mp h1, h2.1]
  have hdisj_R : Disjoint R (Ioi (c + δ₀)) :=
    disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, mem_Ioi.mp h2]
  have hdisj_LR : Disjoint L R :=
    disjoint_left.mpr fun u h1 h2 => by linarith [h1.2, h2.1]
  have hqL : IntegrableOn q L :=
    h_in_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
  have hqR : IntegrableOn q R :=
    h_in_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))
  have hL_eq : ∫ u in L, p u * F u = (∫ u in L, q u) + h c * ∫ u in L, 1 / (u - c) := by
    have hpL : IntegrableOn (fun u => h c * (1 / (u - c))) L :=
      (integrableOn_one_div_sub_Ioc_left ha_pos).const_mul _
    rw [← integral_const_mul, ← integral_add hqL hpL]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hne : u ≠ c := by linarith [hu.2]
    rw [hF_eq u hne]; dsimp only [q, h]; field_simp [sub_ne_zero.mpr hne]; ring
  have hR_eq : ∫ u in R, p u * F u = (∫ u in R, q u) + h c * ∫ u in R, 1 / (u - c) := by
    have hpR : IntegrableOn (fun u => h c * (1 / (u - c))) R :=
      (integrableOn_one_div_sub_Ioc_right hb_pos).const_mul _
    rw [← integral_const_mul, ← integral_add hqR hpR]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
    have hne : u ≠ c := by linarith [hu.1]
    rw [hF_eq u hne]; dsimp only [q, h]; field_simp [sub_ne_zero.mpr hne]; ring
  have hlog_eq : (∫ u in L, 1 / (u - c)) + ∫ u in R, 1 / (u - c) = Real.log (aε ε / bε ε) := by
    rw [setIntegral_Ioc_one_div_sub_left ha_pos ha_d0.le,
      setIntegral_Ioc_one_div_sub_right hb_pos hb_d0.le,
      Real.log_div hδ0.ne' ha_pos.ne', Real.log_div hδ0.ne' hb_pos.ne',
      Real.log_div ha_pos.ne' hb_pos.ne']
    ring
  have hind_eq : ∫ u in Ioo (c - δ₀) (c + δ₀), (L ∪ R).indicator q u =
      (∫ u in L, q u) + ∫ u in R, q u := by
    have hLR_sub : L ∪ R ⊆ Icc (c - δ₀) (c + δ₀) := union_subset
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl (by linarith)))
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc (by linarith) le_rfl))
    rw [setIntegral_congr_set Ioo_ae_eq_Icc,
      setIntegral_indicator (measurableSet_Ioc.union measurableSet_Ioc),
      inter_eq_self_of_subset_right hLR_sub,
      setIntegral_union hdisj_LR measurableSet_Ioc hqL hqR]
  rw [setIntegral_congr_set hAE_eps,
    setIntegral_union hdisj_eps measurableSet_Ioi hInt_Iic_eps hInt_Ioi_eps,
    setIntegral_congr_set hAE_d0,
    setIntegral_union hdisj_d0 measurableSet_Ioi hInt_Iic hInt_Ioi,
    show Iic (c - aε ε) = Iic (c - δ₀) ∪ L from (Iic_union_Ioc_eq_Iic (by linarith)).symm,
    setIntegral_union hdisj_L measurableSet_Ioc hInt_Iic hInt_L,
    show Ioi (c + bε ε) = R ∪ Ioi (c + δ₀) from (Ioc_union_Ioi_eq_Ioi (by linarith)).symm,
    setIntegral_union hdisj_R measurableSet_Ioi hInt_R hInt_Ioi,
    hL_eq, hR_eq, hind_eq]
  linear_combination h c * hlog_eq.symm

private lemma tendsto_finset_sum' {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun a => ∑ i ∈ s, f i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integrableOn_finset_sum' {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    IntegrableOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι) {S : Set ℝ}
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn (f i) S) :
    ∫ x in S, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in S, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 : IntegrableOn (fun x => ∑ j ∈ s, f j x) S :=
      integrableOn_finset_sum' s f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add h1 h2, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

private lemma integrableOn_biUnion_finset {ι : Type*} (s : Finset ι) (T : ι → Set ℝ)
    (f : ℝ → ℝ) (hf : ∀ i ∈ s, IntegrableOn f (T i)) :
    IntegrableOn f (⋃ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact (hf i (Finset.mem_insert_self i s)).union
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private lemma setIntegral_biUnion_pairwise {ι : Type*} (s : Finset ι) (T : ι → Set ℝ)
    (f : ℝ → ℝ) (hmeas : ∀ i, MeasurableSet (T i))
    (hdisj : Pairwise fun i j => Disjoint (T i) (T j))
    (hf : ∀ i ∈ s, IntegrableOn f (T i)) :
    ∫ x in ⋃ i ∈ s, T i, f x = ∑ i ∈ s, ∫ x in T i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.set_biUnion_insert, Finset.sum_insert his]
    have hdisj' : Disjoint (T i) (⋃ j ∈ s, T j) := by
      rw [Set.disjoint_iUnion_right]
      intro j
      rw [Set.disjoint_iUnion_right]
      intro hj
      exact hdisj (ne_of_mem_of_not_mem hj his).symm
    have hmeas' : MeasurableSet (⋃ j ∈ s, T j) :=
      Finset.measurableSet_biUnion s fun j _ => hmeas j
    have hint_s : IntegrableOn f (⋃ j ∈ s, T j) :=
      integrableOn_biUnion_finset s T f fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [setIntegral_union hdisj' hmeas' (hf i (Finset.mem_insert_self i s)) hint_s,
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

/-- **Core Cauchy principal value branch-reduction theorem**: for positive weights `a_k > 0`,
strictly increasing poles `b_k`, weight `w` and sum function `H` satisfying the branch-derivative
identity `∑ j, w (x_j u) * x_j' u = H u`, and `F` with a simple pole at `c : ℝ`, excising
symmetric `ε`-balls around the `n + 1` simple roots `r_j = glasserBranch a b ha hb j c` of
`u(x) = c` yields the same Cauchy principal value limit as excising `(c - ε, c + ε)` for `H * F`.
-/
theorem glasser_pv_of_simplePole {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) {c : ℝ} {w H F : ℝ → ℝ}
    (hw_meas : AEStronglyMeasurable w volume)
    (hw_diff : ∀ j : Fin (n + 1), DifferentiableAt ℝ w (glasserBranch a b ha hb j c))
    (hH_meas : AEStronglyMeasurable H volume)
    (hH_diff : DifferentiableAt ℝ H c)
    (hsum_eq : ∀ u : ℝ,
      (∑ j : Fin (n + 1),
        w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) = H u)
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g c ∧ ∀ u ≠ c, F u = g u / (u - c))
    (hF_out : ∀ δ > 0, IntegrableOn (fun x : ℝ => w x * F (glasserMap n a b x))
      (⋃ j : Fin (n + 1),
        Ioo (glasserBranch a b ha hb j c - δ) (glasserBranch a b ha hb j c + δ))ᶜ) :
    ∃ L : ℝ,
      (∀ ε > 0, IntegrableOn (fun x : ℝ => w x * F (glasserMap n a b x))
        (⋃ j : Fin (n + 1),
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε))ᶜ) ∧
      (∀ ε > 0, IntegrableOn (fun u : ℝ => H u * F u) (Ioo (c - ε) (c + ε))ᶜ) ∧
      Tendsto (fun ε : ℝ =>
        ∫ x : ℝ in (⋃ j : Fin (n + 1),
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε))ᶜ,
          w x * F (glasserMap n a b x)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun ε : ℝ =>
        ∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ, H u * F u) (𝓝[>] 0) (𝓝 L) := by
  obtain ⟨g, hg_diff, hF_eq⟩ := hF_pole
  have hg_meas : AEStronglyMeasurable g volume := by
    have hne_c : ∀ᵐ u ∂volume, u ≠ c := by
      rw [ae_iff]; simp
    have hae : g =ᵐ[volume] fun u : ℝ => (u - c) * F u := by
      filter_upwards [hne_c] with u hu
      rw [hF_eq u hu]; field_simp [sub_ne_zero.mpr hu]
    exact ((continuous_id.sub continuous_const).aestronglyMeasurable.mul hF_meas).congr hae.symm
  have hbranch_in : ∀ j : Fin (n + 1), ∃ δ' > 0,
      IntegrableOn (fun u : ℝ =>
        (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
          w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) / (u - c))
        (Ioo (c - δ') (c + δ')) := by
    intro j
    have hx_diff := (hasDerivAt_glasserBranch ha hb j c).differentiableAt
    have hd_diff := differentiableAt_deriv_glasserBranch ha hb j c
    have hh_diff : DifferentiableAt ℝ
        (fun u => w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u)
        c :=
      (((hw_diff j).comp c hx_diff).mul hd_diff).mul hg_diff
    have hh_meas : AEStronglyMeasurable
        (fun u => w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u)
        volume := by
      refine ((aestronglyMeasurable_comp_glasserBranch ha hb j hw_meas).mul ?_).mul hg_meas
      exact (continuous_iff_continuousAt.mpr fun u =>
        (differentiableAt_deriv_glasserBranch ha hb j u).continuousAt).aestronglyMeasurable
    exact integrableOn_sub_div_of_differentiableAt hh_meas hh_diff
  choose δb hδb_pos hδb_int using hbranch_in
  obtain ⟨δH, hδH_pos, hδH_int⟩ := integrableOn_sub_div_of_differentiableAt
    (hH_meas.mul hg_meas) (hH_diff.mul hg_diff)
  let δb_min : ℝ := Finset.univ.inf' Finset.univ_nonempty δb
  have hδb_min_pos : 0 < δb_min := (Finset.lt_inf'_iff _).mpr fun j _ => hδb_pos j
  let δ₀ : ℝ := min δH δb_min
  have hδ0_pos : 0 < δ₀ := lt_min hδH_pos hδb_min_pos
  have hbranch_open : ∀ j : Fin (n + 1), ∃ δj > 0,
      Ioo (glasserBranch a b ha hb j c - δj) (glasserBranch a b ha hb j c + δj) ⊆
        glasserInterval n b j ∧
      ∀ x ∈ Ioo (glasserBranch a b ha hb j c - δj) (glasserBranch a b ha hb j c + δj),
        glasserMap n a b x ∈ Ioo (c - δ₀) (c + δ₀) := by
    intro j
    obtain ⟨δa, hδa_pos, hδa_sub⟩ := Metric.isOpen_iff.mp (isOpen_glasserInterval n b j)
      (glasserBranch a b ha hb j c) (glasserBranch_mem_interval ha hb j c)
    have hcont : ContinuousAt (glasserMap n a b) (glasserBranch a b ha hb j c) :=
      (hasDerivAt_glasserMap n a b (notMem_range_of_mem_glasserInterval hb
        (glasserBranch_mem_interval ha hb j c))).continuousAt
    obtain ⟨δc, hδc_pos, hδc_sub⟩ := Metric.continuousAt_iff.mp hcont δ₀ hδ0_pos
    refine ⟨min δa δc, lt_min hδa_pos hδc_pos, fun x hx => hδa_sub ?_, fun x hx => ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hx.2, min_le_left δa δc], by linarith [hx.1, min_le_left δa δc]⟩
    · have hdist : dist x (glasserBranch a b ha hb j c) < δc := by
        rw [Real.dist_eq, abs_sub_lt_iff]
        exact ⟨by linarith [hx.2, min_le_right δa δc], by linarith [hx.1, min_le_right δa δc]⟩
      have hmap_dist := hδc_sub hdist
      rw [glasserMap_glasserBranch, Real.dist_eq, abs_sub_lt_iff] at hmap_dist
      exact ⟨by linarith [hmap_dist.2], by linarith [hmap_dist.1]⟩
  choose δj hδj_pos hδj_sub using hbranch_open
  let δ₁ : ℝ := Finset.univ.inf' Finset.univ_nonempty δj
  have hδ1_pos : 0 < δ₁ := (Finset.lt_inf'_iff _).mpr fun j _ => hδj_pos j
  have hI_sub : ∀ j : Fin (n + 1), ∀ ε ∈ Ioo (0 : ℝ) δ₁,
      glasserBranch a b ha hb j c - ε ∈ glasserInterval n b j ∧
      glasserBranch a b ha hb j c + ε ∈ glasserInterval n b j := by
    intro j ε hε
    have hle : δ₁ ≤ δj j := Finset.inf'_le δj (Finset.mem_univ j)
    exact ⟨(hδj_sub j).1 ⟨by linarith [hε.1, hε.2, hle], by linarith [hε.1, hε.2, hle]⟩,
      (hδj_sub j).1 ⟨by linarith [hε.1, hε.2, hle], by linarith [hε.1, hε.2, hle]⟩⟩
  have hbranch_res : ∀ j : Fin (n + 1),
      IntegrableOn (fun u : ℝ =>
        w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u)
        (Ioo (c - δ₀) (c + δ₀))ᶜ ∧
      Tendsto (fun ε : ℝ => ∫ x : ℝ in glasserInterval n b j \
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε),
        w x * F (glasserMap n a b x)) (𝓝[>] 0)
        (𝓝 ((∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ,
          w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u) +
          ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
            (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
              w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) /
              (u - c))) := by
    intro j
    have hle1 : δ₁ ≤ δj j := Finset.inf'_le δj (Finset.mem_univ j)
    have hmap_sub : c - δ₀ < glasserMap n a b (glasserBranch a b ha hb j c - δ₁ / 2) ∧
        glasserMap n a b (glasserBranch a b ha hb j c + δ₁ / 2) < c + δ₀ := by
      have hm1 := (hδj_sub j).2 (glasserBranch a b ha hb j c - δ₁ / 2)
        ⟨by linarith [hδ1_pos, hle1], by linarith [hδ1_pos, hle1]⟩
      have hm2 := (hδj_sub j).2 (glasserBranch a b ha hb j c + δ₁ / 2)
        ⟨by linarith [hδ1_pos, hle1], by linarith [hδ1_pos, hle1]⟩
      exact ⟨hm1.1, hm2.2⟩
    have h_out_j : ∀ ε ∈ Ioo (0 : ℝ) δ₁, IntegrableOn (fun x : ℝ => w x * F (glasserMap n a b x))
        (glasserInterval n b j \
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)) := by
      intro ε hε
      refine (hF_out ε hε.1).mono_set fun x hx => ?_
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij; exact hx.2 hi
      · have hle_i : δ₁ ≤ δj i := Finset.inf'_le δj (Finset.mem_univ i)
        have hx_i : x ∈ glasserInterval n b i :=
          (hδj_sub i).1 ⟨by linarith [hi.1, hε.2, hle_i], by linarith [hi.2, hε.2, hle_i]⟩
        exact disjoint_left.mp (pairwise_disjoint_glasserInterval hb hij) hx_i hx.1
    have h_in_j : IntegrableOn (fun u : ℝ =>
        (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
          w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) / (u - c))
        (Ioo (c - δ₀) (c + δ₀)) := by
      refine (hδb_int j).mono_set (Ioo_subset_Ioo ?_ ?_)
      · have : δ₀ ≤ δb j := (min_le_right δH δb_min).trans (Finset.inf'_le δb (Finset.mem_univ j))
        linarith
      · have : δ₀ ≤ δb j := (min_le_right δH δb_min).trans (Finset.inf'_le δb (Finset.mem_univ j))
        linarith
    exact branch_pv_of_simplePole ha hb j hδ1_pos hδ0_pos hF_eq (hI_sub j) hmap_sub h_out_j h_in_j
  let L : ℝ := (∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, H u * F u) +
    ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀), (H u * g u - H c * g c) / (u - c)
  have hH_out : IntegrableOn (fun u : ℝ => H u * F u) (Ioo (c - δ₀) (c + δ₀))ᶜ := by
    have hsum_int : IntegrableOn (fun u : ℝ => ∑ j : Fin (n + 1),
        w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u)
        (Ioo (c - δ₀) (c + δ₀))ᶜ :=
      integrableOn_finset_sum' Finset.univ _ fun j _ => (hbranch_res j).1
    refine hsum_int.congr_fun (fun u _ => ?_) measurableSet_Ioo.compl
    change (∑ j : Fin (n + 1),
      w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u) = H u * F u
    rw [← Finset.sum_mul, hsum_eq u]
  have hH_in : IntegrableOn (fun u : ℝ => (H u * g u - H c * g c) / (u - c))
      (Ioo (c - δ₀) (c + δ₀)) :=
    hδH_int.mono_set (Ioo_subset_Ioo (by linarith [min_le_left δH δb_min])
      (by linarith [min_le_left δH δb_min]))
  obtain ⟨hH_out_all, hH_lim⟩ := tendsto_uSpace_pv_of_simplePole hδ0_pos hF_eq hH_out hH_in
  have hsum_L : ∑ j : Fin (n + 1),
      ((∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ,
        w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u) +
        ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
          (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
            w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) /
            (u - c)) = L := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin (n + 1), ∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ,
        w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * F u =
        ∫ u : ℝ in (Ioo (c - δ₀) (c + δ₀))ᶜ, H u * F u := by
      rw [← integral_finset_sum' Finset.univ _ fun j _ => (hbranch_res j).1]
      refine setIntegral_congr_fun measurableSet_Ioo.compl fun u _ => ?_
      rw [← Finset.sum_mul, hsum_eq u]
    have h2 : ∑ j : Fin (n + 1), ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀),
        (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
          w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) /
          (u - c) =
        ∫ u : ℝ in Ioo (c - δ₀) (c + δ₀), (H u * g u - H c * g c) / (u - c) := by
      have h_in_j : ∀ j : Fin (n + 1), IntegrableOn (fun u : ℝ =>
          (w (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u * g u -
            w (glasserBranch a b ha hb j c) * deriv (glasserBranch a b ha hb j) c * g c) /
            (u - c)) (Ioo (c - δ₀) (c + δ₀)) := fun j =>
        (hδb_int j).mono_set (Ioo_subset_Ioo
          (by linarith [(min_le_right δH δb_min).trans (Finset.inf'_le δb (Finset.mem_univ j))])
          (by linarith [(min_le_right δH δb_min).trans (Finset.inf'_le δb (Finset.mem_univ j))]))
      rw [← integral_finset_sum' Finset.univ _ fun j _ => h_in_j j]
      refine setIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      simp_rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_eq u, hsum_eq c]
    rw [h1, h2]
  have hx_lim_sum : Tendsto (fun ε : ℝ => ∑ j : Fin (n + 1),
      ∫ x : ℝ in glasserInterval n b j \
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε),
        w x * F (glasserMap n a b x)) (𝓝[>] 0) (𝓝 L) := by
    rw [← hsum_L]
    exact tendsto_finset_sum' Finset.univ fun j _ => (hbranch_res j).2
  have hx_lim : Tendsto (fun ε : ℝ =>
      ∫ x : ℝ in (⋃ j : Fin (n + 1),
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε))ᶜ,
        w x * F (glasserMap n a b x)) (𝓝[>] 0) (𝓝 L) := by
    refine hx_lim_sum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ1_pos] with ε hε
    have hdisj : Pairwise fun i j : Fin (n + 1) => Disjoint
        (glasserInterval n b i \
          Ioo (glasserBranch a b ha hb i c - ε) (glasserBranch a b ha hb i c + ε))
        (glasserInterval n b j \
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)) :=
      fun i j hij => (pairwise_disjoint_glasserInterval hb hij).mono sdiff_subset sdiff_subset
    have hmeas_j : ∀ j : Fin (n + 1), MeasurableSet (glasserInterval n b j \
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)) := fun j =>
      (measurableSet_glasserInterval n b j).diff measurableSet_Ioo
    have hint_j : ∀ j : Fin (n + 1), IntegrableOn (fun x : ℝ => w x * F (glasserMap n a b x))
        (glasserInterval n b j \
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)) := fun j => by
      refine (hF_out ε hε.1).mono_set fun x hx => ?_
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij; exact hx.2 hi
      · have hle_i : δ₁ ≤ δj i := Finset.inf'_le δj (Finset.mem_univ i)
        have hx_i : x ∈ glasserInterval n b i :=
          (hδj_sub i).1 ⟨by linarith [hi.1, hε.2, hle_i], by linarith [hi.2, hε.2, hle_i]⟩
        exact disjoint_left.mp (pairwise_disjoint_glasserInterval hb hij) hx_i hx.1
    let S₁ : Set ℝ := ⋃ j : Fin (n + 1), glasserInterval n b j \
      Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)
    let S₂ : Set ℝ := (⋃ j : Fin (n + 1),
      Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε))ᶜ
    have hS_sub : S₁ ⊆ S₂ := by
      intro x hx
      rw [mem_iUnion] at hx
      obtain ⟨j, hj, hnotj⟩ := hx
      rw [mem_compl_iff, mem_iUnion]
      rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij; exact hnotj hi
      · have hle_i : δ₁ ≤ δj i := Finset.inf'_le δj (Finset.mem_univ i)
        have hx_i : x ∈ glasserInterval n b i :=
          (hδj_sub i).1 ⟨by linarith [hi.1, hε.2, hle_i], by linarith [hi.2, hε.2, hle_i]⟩
        exact disjoint_left.mp (pairwise_disjoint_glasserInterval hb hij) hx_i hj
    have hS_diff_sub : S₂ \ S₁ ⊆ Set.range b := by
      intro x ⟨hx2, hx1⟩
      by_contra hnot_b
      have hxU : x ∈ ⋃ j : Fin (n + 1), glasserInterval n b j := by
        rw [iUnion_glasserInterval hb]; exact hnot_b
      rw [mem_iUnion] at hxU
      obtain ⟨j, hj⟩ := hxU
      rw [mem_compl_iff, mem_iUnion] at hx2
      exact hx1 (mem_iUnion.mpr ⟨j, hj, fun h => hx2 ⟨j, h⟩⟩)
    have hAE_set : S₁ =ᵐ[volume] S₂ := by
      refine MeasureTheory.ae_eq_set.mpr
        ⟨by rw [sdiff_eq_empty.mpr hS_sub, measure_empty],
          measure_mono_null hS_diff_sub ((Set.finite_range b).measure_zero volume)⟩
    have hbiU : (⋃ j ∈ (Finset.univ : Finset (Fin (n + 1))), glasserInterval n b j \
        Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε)) = S₁ := by
      simp [S₁]
    rw [setIntegral_congr_set hAE_set.symm, ← hbiU,
      setIntegral_biUnion_pairwise Finset.univ _ _ hmeas_j hdisj fun j _ => hint_j j]
  exact ⟨L, hF_out, hH_out_all, hx_lim, hH_lim⟩

/-- Branch-derivative sum identity for polynomials:
`∑ j, p (x_j u) * x_j' u = (glasserPolyTransform n a b p).eval u`. -/
theorem sum_glasserBranch_poly_deriv_eq {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k)
    (hb : StrictMono b) (p : Polynomial ℝ) (u : ℝ) :
    (∑ j : Fin (n + 1),
      p.eval (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) =
      (glasserPolyTransform n a b p).eval u := by
  rw [glasserPolyTransform_eval, Polynomial.sum_def]
  conv_lhs =>
    arg 2; ext j
    rw [eval_eq_sum, Polynomial.sum_def, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_branch_pow_mul_deriv_eq_weightPoly ha hb m u]

/-- **General Equation (2) Cauchy principal value reduction (`EIMT.tex:31–35`)**:
for positive weights `a_k > 0`, strictly increasing poles `b_k`, polynomial `p : Polynomial ℝ`,
and `F : ℝ → ℝ` with a simple pole at `c : ℝ`, excising symmetric `ε`-balls around the `n + 1`
simple roots `r_j = glasserBranch a b ha hb j c` of `u(x) = c` yields the same Cauchy principal
value limit as excising `(c - ε, c + ε)` for `(glasserPolyTransform n a b p).eval u * F u`. -/
theorem glasser_polynomial_reduction_pv_of_simplePole
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : StrictMono b)
    (p : Polynomial ℝ) {F : ℝ → ℝ} {c : ℝ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g c ∧ ∀ u ≠ c, F u = g u / (u - c))
    (hF_out : ∀ δ > 0, IntegrableOn (fun x : ℝ => p.eval x * F (glasserMap n a b x))
      (⋃ j : Fin (n + 1),
        Ioo (glasserBranch a b ha hb j c - δ) (glasserBranch a b ha hb j c + δ))ᶜ) :
    ∃ L : ℝ,
      (∀ ε > 0, IntegrableOn (fun u : ℝ => (glasserPolyTransform n a b p).eval u * F u)
        (Ioo (c - ε) (c + ε))ᶜ) ∧
      Tendsto (fun ε : ℝ =>
        ∫ x : ℝ in (⋃ j : Fin (n + 1),
          Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε))ᶜ,
          p.eval x * F (glasserMap n a b x)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun ε : ℝ =>
        ∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ,
          (glasserPolyTransform n a b p).eval u * F u) (𝓝[>] 0) (𝓝 L) := by
  let q := glasserPolyTransform n a b p
  obtain ⟨L, _, hq_out, hx_lim, hu_lim⟩ := glasser_pv_of_simplePole ha hb
    (w := fun x => p.eval x) (H := fun u => q.eval u)
    (continuous_iff_continuousAt.mpr fun _ =>
      p.differentiableAt.continuousAt).aestronglyMeasurable
    (fun _ => p.differentiableAt)
    (continuous_iff_continuousAt.mpr fun _ =>
      q.differentiableAt.continuousAt).aestronglyMeasurable
    q.differentiableAt
    (sum_glasserBranch_poly_deriv_eq ha hb p)
    hF_meas hF_pole hF_out
  exact ⟨L, hq_out, hx_lim, hu_lim⟩

end

end Papers.arxiv_2512_11910
