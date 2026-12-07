module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. L. Glasser, "Meromorphic Reduction in
   Integration", arXiv:2512.11910 (v1), https://arxiv.org/abs/2512.11910. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Papers.arxiv_2512_11910.BranchCalculus
public import Papers.arxiv_2512_11910.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Papers.arxiv_2512_11910.AlgebraicIdentities
import Papers.arxiv_2512_11910.CauchyPVReduction
import Papers.arxiv_2512_11910.GeneralReduction
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Analytic, Arbitrary-Sequence, and Cauchy–Schlömilch PV Reductions & Witnesses

Formalizes the arbitrary-sequence Equation (2) simple-pole PV reduction, the classical
Cauchy–Schlömilch (Equation (1)) simple-pole PV reduction, the analytic-function Cauchy principal
value reduction from the Abstract of `EIMT.tex` (`EIMT.tex:16–19`) on open complex neighborhoods
`U, V ⊆ ℂ` containing `ℝ`, and concrete non-vacuity witnesses using `F(u) = exp (-u^2) / u`:

- `glasser_polynomial_reduction_abs_pv_of_simplePole`: arbitrary-sequence `(N, a, b)` Equation (2)
  Cauchy PV reduction with `|a_k|`.
- `cauchy_schlomilch_pv_of_simplePole`: Equation (1) Cauchy PV reduction around `r₀, r₁`.
- `glasser_analytic_reduction_pv_of_simplePole`: locally uniform limits `A₁` on `U` and `A₂` on `V`
  are analytic and satisfy the Cauchy principal value reduction for `F` with a simple pole at `c`.
- `nonvacuity_cauchy_schlomilch_pv`: `F(u) = exp (-u^2) / u` is not Lebesgue-integrable on `ℝ`, yet
  satisfies `cauchy_schlomilch_pv_of_simplePole` at `c = 0` with principal value `0`.
- `nonvacuity_glasser_analytic_pv`: `A₁ = exp`, `u(x) = x - 1/x`, and `F(u) = exp (-u^2) / u`
  satisfy `glasser_analytic_reduction_pv_of_simplePole` at `c = 0`.
-/

namespace Papers.arxiv_2512_11910

open Polynomial MeasureTheory Set Filter Topology Real

public section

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

/-- **Analytic-function Cauchy principal value reduction (Abstract, `EIMT.tex:16–19`)**:
if polynomials `p_N` and their transforms `q_N = glasserPolyTransform n a b (p_N)` converge
locally uniformly on open sets `U, V ⊆ ℂ` containing `ℝ` to `A₁` and `A₂`, then `A₁` is analytic
on `U`, `A₂` is analytic on `V`, and for any `F` with a simple pole at `c : ℝ` such that
`(A₁ x).re * F (u x)` is integrable outside every neighborhood of the `n + 1` simple preimages
`r_j = glasserBranch a b ha hb j c`, both excised Cauchy principal values converge to the same
limit `L`. -/
theorem glasser_analytic_reduction_pv_of_simplePole
    {n : ℕ} {a b : Fin n → ℝ} (ha : ∀ k, 0 < a k) (hb : StrictMono b)
    {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (hUR : ∀ x : ℝ, (x : ℂ) ∈ U) (hVR : ∀ u : ℝ, (u : ℂ) ∈ V)
    {p : ℕ → Polynomial ℝ} {A₁ A₂ : ℂ → ℂ}
    (hp₁ : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ((p N).map (algebraMap ℝ ℂ)).eval z) A₁ atTop U)
    (hp₂ : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) =>
        ((glasserPolyTransform n a b (p N)).map (algebraMap ℝ ℂ)).eval z)
      A₂ atTop V)
    {F : ℝ → ℝ} {c : ℝ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g c ∧ ∀ u ≠ c, F u = g u / (u - c))
    (hF_out : ∀ δ > 0, IntegrableOn (fun x : ℝ => (A₁ x).re * F (glasserMap n a b x))
      (⋃ j : Fin (n + 1),
        Ioo (glasserBranch a b ha hb j c - δ) (glasserBranch a b ha hb j c + δ))ᶜ) :
    AnalyticOnNhd ℂ A₁ U ∧
      AnalyticOnNhd ℂ A₂ V ∧
      ∃ L : ℝ,
        (∀ ε > 0, IntegrableOn (fun u : ℝ => (A₂ u).re * F u) (Ioo (c - ε) (c + ε))ᶜ) ∧
        Tendsto (fun ε : ℝ =>
          ∫ x : ℝ in (⋃ j : Fin (n + 1),
            Ioo (glasserBranch a b ha hb j c - ε) (glasserBranch a b ha hb j c + ε))ᶜ,
            (A₁ x).re * F (glasserMap n a b x)) (𝓝[>] 0) (𝓝 L) ∧
        Tendsto (fun ε : ℝ =>
          ∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ, (A₂ u).re * F u) (𝓝[>] 0) (𝓝 L) := by
  have hA₁ : AnalyticOnNhd ℂ A₁ U := (Complex.analyticOnNhd_iff_differentiableOn hU).mpr <|
    hp₁.differentiableOn (Eventually.of_forall fun N z _ =>
      (((p N).map (algebraMap ℝ ℂ)).hasDerivAt z).differentiableAt.differentiableWithinAt) hU
  have hA₂ : AnalyticOnNhd ℂ A₂ V := (Complex.analyticOnNhd_iff_differentiableOn hV).mpr <|
    hp₂.differentiableOn (Eventually.of_forall fun N z _ =>
      (((glasserPolyTransform n a b (p N)).map (algebraMap ℝ ℂ)).hasDerivAt
        z).differentiableAt.differentiableWithinAt) hV
  have hlim₁ : ∀ x : ℝ, Tendsto (fun N : ℕ => (p N).eval x) atTop (𝓝 (A₁ x).re) := fun x => by
    have hc := hp₁.tendsto_at (hUR x)
    refine (Complex.continuous_re.continuousAt.tendsto.comp hc).congr fun N => ?_
    dsimp only [Function.comp_def]
    rw [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap,
      Complex.ofReal_re]
  have hlim₂ : ∀ u : ℝ, Tendsto (fun N : ℕ => (glasserPolyTransform n a b (p N)).eval u)
      atTop (𝓝 (A₂ u).re) := fun u => by
    have hc := hp₂.tendsto_at (hVR u)
    refine (Complex.continuous_re.continuousAt.tendsto.comp hc).congr fun N => ?_
    dsimp only [Function.comp_def]
    rw [eval_map, ← Complex.coe_algebraMap, eval₂_at_apply, Complex.coe_algebraMap,
      Complex.ofReal_re]
  have hsum_eq : ∀ u : ℝ,
      (∑ j : Fin (n + 1),
        (A₁ (glasserBranch a b ha hb j u)).re * deriv (glasserBranch a b ha hb j) u) =
        (A₂ u).re := by
    intro u
    have h1 : Tendsto (fun N : ℕ => ∑ j : Fin (n + 1),
        (p N).eval (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u)
        atTop (𝓝 (∑ j : Fin (n + 1),
          (A₁ (glasserBranch a b ha hb j u)).re * deriv (glasserBranch a b ha hb j) u)) :=
      tendsto_finset_sum' Finset.univ fun j _ => (hlim₁ _).mul_const _
    have h2 : (fun N : ℕ => ∑ j : Fin (n + 1),
        (p N).eval (glasserBranch a b ha hb j u) * deriv (glasserBranch a b ha hb j) u) =
        fun N : ℕ => (glasserPolyTransform n a b (p N)).eval u :=
      funext fun N => sum_glasserBranch_poly_deriv_eq ha hb (p N) u
    rw [h2] at h1
    exact tendsto_nhds_unique h1 (hlim₂ u)
  have hdiff₁ : ∀ x : ℝ, DifferentiableAt ℝ (fun y : ℝ => (A₁ y).re) x := fun x =>
    Complex.reCLM.differentiableAt.comp x
      (((hA₁ _ (hUR x)).differentiableAt.restrictScalars ℝ).comp x
        Complex.ofRealCLM.differentiableAt)
  have hdiff₂ : ∀ u : ℝ, DifferentiableAt ℝ (fun v : ℝ => (A₂ v).re) u := fun u =>
    Complex.reCLM.differentiableAt.comp u
      (((hA₂ _ (hVR u)).differentiableAt.restrictScalars ℝ).comp u
        Complex.ofRealCLM.differentiableAt)
  have hmeas₁ : AEStronglyMeasurable (fun x : ℝ => (A₁ x).re) volume :=
    (continuous_iff_continuousAt.mpr fun x => (hdiff₁ x).continuousAt).aestronglyMeasurable
  have hmeas₂ : AEStronglyMeasurable (fun u : ℝ => (A₂ u).re) volume :=
    (continuous_iff_continuousAt.mpr fun u => (hdiff₂ u).continuousAt).aestronglyMeasurable
  obtain ⟨L, _, hA₂_out, hx_lim, hu_lim⟩ := glasser_pv_of_simplePole ha hb
    hmeas₁ (fun j => hdiff₁ _) hmeas₂ (hdiff₂ c) hsum_eq hF_meas hF_pole hF_out
  exact ⟨hA₁, hA₂, L, hA₂_out, hx_lim, hu_lim⟩

private lemma measurable_glasserMap_local (n : ℕ) (a b : Fin n → ℝ) :
    Measurable (glasserMap n a b) := by
  have heq : glasserMap n a b = fun x : ℝ => x - ∑ k : Fin n, a k / (x - b k) := by
    ext x; simp [glasserMap_apply]
  rw [heq]
  exact measurable_id.sub (Finset.measurable_sum Finset.univ fun k _ =>
    measurable_const.div (measurable_id.sub measurable_const))

private lemma aestronglyMeasurable_comp_glasserMap_pos {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ k, 0 < a k) (hb : StrictMono b) {F : ℝ → ℝ} (hF : AEStronglyMeasurable F volume) :
    AEStronglyMeasurable (fun x : ℝ => F (glasserMap n a b x)) volume := by
  let F₀ : ℝ → ℝ := hF.mk F
  obtain ⟨S₀, hS_sub, _, hS₀_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hF.ae_eq_mk)
  let χ : ℝ → ℝ := fun x => S₀.indicator (fun _ => (1 : ℝ)) (glasserMap n a b x)
  have hind_ae : (fun y : ℝ => S₀.indicator (fun _ => (1 : ℝ)) y) =ᵐ[volume]
      fun _ => (0 : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun y hy => ?_) hS₀_null
    by_contra hy_not; exact hy (Set.indicator_of_notMem hy_not _)
  have hzero_ae : ∀ j : Fin (n + 1), (fun u : ℝ =>
      deriv (glasserBranch a b ha hb j) u * χ (glasserBranch a b ha hb j u)) =ᵐ[volume]
      fun _ => (0 : ℝ) := fun j => hind_ae.mono fun u hu => by
    dsimp only [χ]; dsimp only at hu; rw [glasserMap_glasserBranch, hu, mul_zero]
  have hχ_int : Integrable χ := by
    rw [integrable_iff_integrableOn_glasserInterval hb]
    exact fun j => (integrableOn_glasserInterval_iff ha hb j _).mpr
      ((integrable_zero ℝ ℝ volume).congr (hzero_ae j).symm)
  have hχ_ae_zero : χ =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      hχ_int).mp (by
        rw [integral_eq_sum_glasserInterval hb hχ_int]
        exact Finset.sum_eq_zero fun j _ => by
          rw [setIntegral_glasserInterval_eq ha hb j]; exact integral_eq_zero_of_ae (hzero_ae j))
  have hae_eq : (fun x : ℝ => F (glasserMap n a b x)) =ᵐ[volume]
      fun x : ℝ => F₀ (glasserMap n a b x) := by
    filter_upwards [hχ_ae_zero] with x hx_χ
    by_contra hne
    have hmem : glasserMap n a b x ∈ S₀ := hS_sub hne
    have h1 : χ x = 1 := Set.indicator_of_mem hmem _
    rw [h1] at hx_χ; exact one_ne_zero hx_χ
  exact (hF.stronglyMeasurable_mk.measurable.comp
    (measurable_glasserMap_local n a b)).aestronglyMeasurable.congr hae_eq.symm

private lemma continuousAt_glasserMap_of_ne {n : ℕ} {a b : Fin n → ℝ} {x : ℝ}
    (hx : ∀ k : Fin n, b k = x → a k = 0) :
    ContinuousAt (glasserMap n a b) x := by
  have heq : glasserMap n a b = fun t : ℝ =>
      t - ∑ k : Fin n, if a k = 0 then (0 : ℝ) else a k / (t - b k) := by
    ext t; simp only [glasserMap_apply]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h0
    · simp [h0]
    · rfl
  rw [heq]
  refine continuousAt_id.sub (tendsto_finset_sum' Finset.univ fun k _ => ?_)
  by_cases h0 : a k = 0
  · simp only [h0, ↓reduceIte]; exact continuousAt_const
  · simp only [h0, ↓reduceIte]
    have hne : x - b k ≠ 0 := sub_ne_zero.mpr fun h => h0 (hx k h.symm)
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) hne

private lemma no_active_pole_of_ae_eq {N M : ℕ} {a b : Fin N → ℝ} {a' b' : Fin M → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hmap : glasserMap N a b =ᵐ[volume] glasserMap M a' b')
    {x : ℝ} (hx' : ∀ i : Fin M, b' i = x → a' i = 0) :
    ∀ k : Fin N, b k = x → a k = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨k₀, hk₀_eq, hk₀_ne⟩ := hcon
  let α : ℝ := ∑ k : Fin N with b k = x, a k
  have hα_pos : 0 < α := lt_of_lt_of_le (lt_of_le_of_ne (ha k₀) (Ne.symm hk₀_ne))
    (Finset.single_le_sum (fun k _ => ha k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, hk₀_eq⟩))
  let g : ℝ → ℝ := fun t =>
    glasserMap M a' b' t - (t - ∑ k : Fin N with b k ≠ x, a k / (t - b k))
  have hg_cont : ContinuousAt g x := by
    refine (continuousAt_glasserMap_of_ne hx').sub ?_
    refine continuousAt_id.sub (tendsto_finset_sum' _ fun k hk => ?_)
    exact continuousAt_const.div (continuousAt_id.sub continuousAt_const)
      (sub_ne_zero.mpr (Finset.mem_filter.mp hk).2.symm)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.continuousAt_iff.mp hg_cont 1 zero_lt_one
  let η : ℝ := min δ (α / (|g x| + 2))
  have hη_pos : 0 < η := lt_min hδ_pos (div_pos hα_pos (by positivity))
  have hpos_vol : volume (Ioo x (x + η)) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]
    linarith
  have hne_on : ∀ t ∈ Ioo x (x + η), glasserMap N a b t ≠ glasserMap M a' b' t := by
    intro t ht
    have hdist : dist t x < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
      exact (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_left _ _)
    have hgt : g x - 1 < g t := by
      have hg1 := hδ_sub hdist
      rw [Real.dist_eq, abs_sub_lt_iff] at hg1
      linarith [hg1.2]
    have hsplit : glasserMap M a' b' t - glasserMap N a b t = g t + α / (t - x) := by
      dsimp only [g]
      simp only [glasserMap_apply]
      have hpart : ∑ k : Fin N, a k / (t - b k) =
          (∑ k : Fin N with b k = x, a k / (t - b k)) +
          ∑ k : Fin N with b k ≠ x, a k / (t - b k) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k => b k = x)]
      have hα_eq : ∑ k : Fin N with b k = x, a k / (t - b k) = α / (t - x) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hpart, hα_eq]
      ring
    have hdiv_big : |g x| + 2 < α / (t - x) := by
      have htx_pos : 0 < t - x := sub_pos.mpr ht.1
      have htx_lt : t - x < α / (|g x| + 2) :=
        (sub_lt_iff_lt_add'.mpr ht.2).trans_le (min_le_right _ _)
      rw [lt_div_iff₀ htx_pos, mul_comm, ← lt_div_iff₀ (by positivity : 0 < |g x| + 2)]
      exact htx_lt
    have hdiff_pos : 0 < glasserMap M a' b' t - glasserMap N a b t := by
      rw [hsplit]
      linarith [neg_abs_le (g x)]
    exact ne_of_lt (sub_pos.mp hdiff_pos)
  exact hpos_vol (measure_mono_null (fun t ht => hne_on t ht) (ae_iff.mp hmap))

private lemma glasserMap_eq_of_ae_eq {N M : ℕ} {a b : Fin N → ℝ} {a' b' : Fin M → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hmap : glasserMap N a b =ᵐ[volume] glasserMap M a' b')
    {x : ℝ} (hx' : ∀ i : Fin M, x ≠ b' i) :
    glasserMap N a b x = glasserMap M a' b' x := by
  have hx_zero : ∀ k : Fin N, b k = x → a k = 0 :=
    no_active_pole_of_ae_eq ha hmap fun i hi => absurd hi.symm (hx' i)
  have hcontN : ContinuousAt (glasserMap N a b) x := continuousAt_glasserMap_of_ne hx_zero
  have hcontM : ContinuousAt (glasserMap M a' b') x :=
    continuousAt_glasserMap_of_ne fun i hi => absurd hi.symm (hx' i)
  refine eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.continuousAt_iff.mp hcontN (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.continuousAt_iff.mp hcontM (ε / 2) (half_pos hε)
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hex : ∃ t ∈ Ioo (x - δ) (x + δ), glasserMap N a b t = glasserMap M a' b' t := by
    by_contra hnone
    push Not at hnone
    have hpos_vol : volume (Ioo (x - δ) (x + δ)) ≠ 0 := by
      rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith
    exact hpos_vol (measure_mono_null (fun t ht => hnone t ht) (ae_iff.mp hmap))
  obtain ⟨t, ht, hteq⟩ := hex
  have hdist1 : dist t x < δ₁ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2, min_le_left δ₁ δ₂], by linarith [ht.1, min_le_left δ₁ δ₂]⟩
  have hdist2 : dist t x < δ₂ := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [ht.2, min_le_right δ₁ δ₂], by linarith [ht.1, min_le_right δ₁ δ₂]⟩
  calc dist (glasserMap N a b x) (glasserMap M a' b' x)
      ≤ dist (glasserMap N a b x) (glasserMap N a b t) +
          dist (glasserMap M a' b' t) (glasserMap M a' b' x) := by
        rw [← hteq]; exact dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := by
        rw [dist_comm (glasserMap N a b x)]
        exact add_le_add (hδ₁_sub hdist1).le (hδ₂_sub hdist2).le
    _ = ε := add_halves ε

/-- **Arbitrary-sequence Equation (2) Cauchy principal value reduction (`EIMT.tex:33–35`)**:
for arbitrary real sequences `a, b : Fin N → ℝ` (with `|a_k|`), polynomial `p : Polynomial ℝ`,
and `F` with a simple pole at `c : ℝ` integrable away from `{x | |u(x) - c| < δ}`, there exists a
nonempty finite set `S` equal to the full set of regular (non-pole) preimages
`{x : ℝ | (∀ k, a k ≠ 0 → x ≠ b k) ∧ u(x) = c}` such that both excised integrands are integrable
for every `ε > 0` and their Cauchy principal values converge to the same limit `L`. -/
theorem glasser_polynomial_reduction_abs_pv_of_simplePole
    (N : ℕ) (a b : Fin N → ℝ) (p : Polynomial ℝ)
    {F : ℝ → ℝ} {c : ℝ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g c ∧ ∀ u ≠ c, F u = g u / (u - c))
    (hF_out : ∀ δ > 0, IntegrableOn
      (fun x : ℝ => p.eval x * F (glasserMap N (fun k => |a k|) b x))
      {x : ℝ | δ ≤ |glasserMap N (fun k => |a k|) b x - c|}) :
    ∃ (S : Finset ℝ) (L : ℝ),
      S.Nonempty ∧
      (∀ r ∈ S, ∀ k : Fin N, a k ≠ 0 → r ≠ b k) ∧
      (∀ x : ℝ, (∀ k : Fin N, a k ≠ 0 → x ≠ b k) →
        (x ∈ S ↔ glasserMap N (fun k => |a k|) b x = c)) ∧
      (∀ r ∈ S, glasserMap N (fun k => |a k|) b r = c) ∧
      (∀ ε > 0, IntegrableOn
        (fun x : ℝ => p.eval x * F (glasserMap N (fun k => |a k|) b x))
        (⋃ r ∈ S, Ioo (r - ε) (r + ε))ᶜ) ∧
      (∀ ε > 0, IntegrableOn
        (fun u : ℝ => (glasserPolyTransform N (fun k => |a k|) b p).eval u * F u)
        (Ioo (c - ε) (c + ε))ᶜ) ∧
      Tendsto (fun ε : ℝ =>
        ∫ x : ℝ in (⋃ r ∈ S, Ioo (r - ε) (r + ε))ᶜ,
          p.eval x * F (glasserMap N (fun k => |a k|) b x)) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun ε : ℝ =>
        ∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ,
          (glasserPolyTransform N (fun k => |a k|) b p).eval u * F u) (𝓝[>] 0) (𝓝 L) := by
  let aabs : Fin N → ℝ := fun k => |a k|
  obtain ⟨M, a', b', ha', hb', hmap_ae, hq_eq⟩ :=
    glasserWeightPoly_nonneg_eq_reduced N aabs b (fun k => abs_nonneg (a k))
  have hpoly : glasserPolyTransform N aabs b p = glasserPolyTransform M a' b' p := by
    simp only [glasserPolyTransform_def, hq_eq]
  let r : Fin (M + 1) → ℝ := fun j => glasserBranch a' b' ha' hb' j c
  let S : Finset ℝ := Finset.univ.image r
  have hS_iUnion : ∀ ε : ℝ,
      (⋃ r0 ∈ S, Ioo (r0 - ε) (r0 + ε)) = ⋃ j : Fin (M + 1), Ioo (r j - ε) (r j + ε) := by
    intro ε; ext x; simp [S]
  have hbranch_open : ∀ j : Fin (M + 1), ∃ δj > 0,
      Ioo (r j - δj) (r j + δj) ⊆ glasserInterval M b' j := by
    intro j
    obtain ⟨δj, hδj_pos, hδj_sub⟩ := Metric.isOpen_iff.mp (isOpen_glasserInterval M b' j)
      (r j) (glasserBranch_mem_interval ha' hb' j c)
    refine ⟨δj, hδj_pos, fun x hx => hδj_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  choose δj hδj_pos hδj_sub using hbranch_open
  have hF_out' : ∀ δ > 0, IntegrableOn (fun x : ℝ => p.eval x * F (glasserMap M a' b' x))
      (⋃ j : Fin (M + 1), Ioo (r j - δ) (r j + δ))ᶜ := by
    intro δ hδ
    let δ' : Fin (M + 1) → ℝ := fun j => min (δ / 2) (δj j / 2)
    have hδ'_pos : ∀ j, 0 < δ' j := fun j => lt_min (by linarith) (by linarith [hδj_pos j])
    let gap : Fin (M + 1) → ℝ := fun j =>
      min (c - glasserMap M a' b' (r j - δ' j)) (glasserMap M a' b' (r j + δ' j) - c)
    have hgap_pos : ∀ j, 0 < gap j := by
      intro j
      have h1 : r j - δ' j ∈ glasserInterval M b' j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have h2 : r j + δ' j ∈ glasserInterval M b' j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have hr := glasserBranch_mem_interval ha' hb' j c
      have hm1 : glasserMap M a' b' (r j - δ' j) < c := by
        change glasserMap M a' b' (glasserBranch a' b' ha' hb' j c - δ' j) < c
        conv_rhs => rw [← glasserMap_glasserBranch ha' hb' j c]
        exact strictMonoOn_glasserMap_interval ha' hb' j h1 hr (by linarith [hδ'_pos j])
      have hm2 : c < glasserMap M a' b' (r j + δ' j) := by
        change c < glasserMap M a' b' (glasserBranch a' b' ha' hb' j c + δ' j)
        conv_lhs => rw [← glasserMap_glasserBranch ha' hb' j c]
        exact strictMonoOn_glasserMap_interval ha' hb' j hr h2 (by linarith [hδ'_pos j])
      exact lt_min (sub_pos.mpr hm1) (sub_pos.mpr hm2)
    let η : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
    have hη_pos : 0 < η := (Finset.lt_inf'_iff _).mpr fun j _ => hgap_pos j
    have h_abs_int : IntegrableOn (fun x : ℝ => p.eval x * F (glasserMap M a' b' x))
        {x : ℝ | η ≤ |glasserMap M a' b' x - c|} := by
      have hae_set : {x : ℝ | η ≤ |glasserMap N aabs b x - c|} =ᵐ[volume]
          {x : ℝ | η ≤ |glasserMap M a' b' x - c|} := by
        refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
        · refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hmap_ae)
          intro heq; apply hx.2; simpa only [Set.mem_ofPred_eq, ← heq] using hx.1
        · refine measure_mono_null (fun x hx => ?_) (ae_iff.mp hmap_ae)
          intro heq; apply hx.2; simpa only [Set.mem_ofPred_eq, heq] using hx.1
      have hint_congr : IntegrableOn (fun x : ℝ => p.eval x * F (glasserMap M a' b' x))
          {x : ℝ | η ≤ |glasserMap N aabs b x - c|} :=
        (hF_out η hη_pos).congr (ae_restrict_of_ae (hmap_ae.mono fun x hx => by
          dsimp only; rw [hx]))
      exact (integrableOn_congr_set_ae hae_set).mp hint_congr
    have hAE_sub : ∀ᵐ x ∂volume, x ∈ (⋃ j : Fin (M + 1), Ioo (r j - δ) (r j + δ))ᶜ →
        η ≤ |glasserMap M a' b' x - c| := by
      have hmem_U : ∀ᵐ x ∂volume, x ∈ ⋃ j : Fin (M + 1), glasserInterval M b' j := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬x ∈ ⋃ j : Fin (M + 1), glasserInterval M b' j} = Set.range b' := by
          ext x; simp [iUnion_glasserInterval hb']
        rw [hset]
        exact (Set.finite_range b').measure_zero volume
      filter_upwards [hmem_U] with x hx_mem hx_compl
      rw [mem_iUnion] at hx_mem
      obtain ⟨j, hj⟩ := hx_mem
      rw [mem_compl_iff, mem_iUnion] at hx_compl
      have hnotj : x ∉ Ioo (r j - δ) (r j + δ) := fun h => hx_compl ⟨j, h⟩
      have hnotj' : x ∉ Ioo (r j - δ' j) (r j + δ' j) := fun h =>
        hnotj ⟨by linarith [h.1, min_le_left (δ / 2) (δj j / 2)],
          by linarith [h.2, min_le_left (δ / 2) (δj j / 2)]⟩
      have h1j : r j - δ' j ∈ glasserInterval M b' j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have h2j : r j + δ' j ∈ glasserInterval M b' j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have hη_le : η ≤ gap j := Finset.inf'_le gap (Finset.mem_univ j)
      simp only [mem_Ioo, not_and_or, not_lt] at hnotj'
      rcases hnotj' with hle | hge
      · have hmap_le : glasserMap M a' b' x ≤ glasserMap M a' b' (r j - δ' j) :=
          (strictMonoOn_glasserMap_interval ha' hb' j).monotoneOn hj h1j hle
        have hgap1 : η ≤ c - glasserMap M a' b' (r j - δ' j) := hη_le.trans (min_le_left _ _)
        rw [abs_of_neg (by linarith), neg_sub]
        linarith
      · have hmap_ge : glasserMap M a' b' (r j + δ' j) ≤ glasserMap M a' b' x :=
          (strictMonoOn_glasserMap_interval ha' hb' j).monotoneOn h2j hj hge
        have hgap2 : η ≤ glasserMap M a' b' (r j + δ' j) - c := hη_le.trans (min_le_right _ _)
        rw [abs_of_nonneg (by linarith)]
        linarith
    have h_meas_set : MeasurableSet (⋃ j : Fin (M + 1), Ioo (r j - δ) (r j + δ))ᶜ :=
      (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl
    have h_set_meas : MeasurableSet {x : ℝ | η ≤ |glasserMap M a' b' x - c|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((measurable_glasserMap_local M a' b').sub measurable_const))
    have hind_int : Integrable (fun x : ℝ =>
        (⋃ j : Fin (M + 1), Ioo (r j - δ) (r j + δ))ᶜ.indicator
          (fun y => p.eval y * F (glasserMap M a' b' y)) x) := by
      refine ((integrable_indicator_iff h_set_meas).mpr h_abs_int).mono ?_ ?_
      · exact (((continuous_iff_continuousAt.mpr fun _ =>
          p.differentiableAt.continuousAt).aestronglyMeasurable.mul
          (aestronglyMeasurable_comp_glasserMap_pos ha' hb' hF_meas)).indicator h_meas_set)
      · filter_upwards [hAE_sub] with x hx
        by_cases hx1 : x ∈ (⋃ j : Fin (M + 1), Ioo (r j - δ) (r j + δ))ᶜ
        · have hx2 : x ∈ {x : ℝ | η ≤ |glasserMap M a' b' x - c|} := hx hx1
          rw [Set.indicator_of_mem hx1, Set.indicator_of_mem hx2]
        · rw [Set.indicator_of_notMem hx1, norm_zero]
          exact norm_nonneg _
    exact (integrable_indicator_iff h_meas_set).mp hind_int
  obtain ⟨L, hq_out, hx_lim, hu_lim⟩ :=
    glasser_polynomial_reduction_pv_of_simplePole ha' hb' p hF_meas hF_pole hF_out'
  have hS_ne : S.Nonempty := ⟨r 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
  have hS_reg : ∀ r0 ∈ S, ∀ k : Fin N, a k ≠ 0 → r0 ≠ b k := by
    intro r0 hr0 k hak hrb
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr0
    have hrj : r j ∈ glasserInterval M b' j := glasserBranch_mem_interval ha' hb' j c
    have hzero : aabs k = 0 := no_active_pole_of_ae_eq (fun i => abs_nonneg (a i)) hmap_ae
      (fun i hi => absurd hi.symm (notMem_range_of_mem_glasserInterval hb' hrj i)) k hrb.symm
    exact hak (abs_eq_zero.mp hzero)
  have hS_roots : ∀ r0 ∈ S, glasserMap N aabs b r0 = c := by
    intro r0 hr0
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hr0
    have hrj : r j ∈ glasserInterval M b' j := glasserBranch_mem_interval ha' hb' j c
    rw [glasserMap_eq_of_ae_eq (fun k => abs_nonneg (a k)) hmap_ae
      (notMem_range_of_mem_glasserInterval hb' hrj)]
    exact glasserMap_glasserBranch ha' hb' j c
  have hS_iff : ∀ x : ℝ, (∀ k : Fin N, a k ≠ 0 → x ≠ b k) →
      (x ∈ S ↔ glasserMap N aabs b x = c) := by
    intro x hx_reg
    refine ⟨fun hxS => hS_roots x hxS, fun hmap_x => ?_⟩
    have hx_ab : ∀ k : Fin N, b k = x → aabs k = 0 := fun k hbk => by
      by_contra hne
      exact hx_reg k (fun h0 => hne (by simp [aabs, h0])) hbk.symm
    have hx_b'0 : ∀ i : Fin M, b' i = x → a' i = 0 :=
      no_active_pole_of_ae_eq (fun i => (ha' i).le) hmap_ae.symm hx_ab
    have hx_ne_b' : ∀ i : Fin M, x ≠ b' i := fun i hxi => (ha' i).ne' (hx_b'0 i hxi.symm)
    have hx_mem : x ∈ ⋃ j : Fin (M + 1), glasserInterval M b' j := by
      rw [iUnion_glasserInterval hb']
      exact fun ⟨i, hi⟩ => hx_ne_b' i hi.symm
    rw [mem_iUnion] at hx_mem
    obtain ⟨j, hj⟩ := hx_mem
    have hmap_M : glasserMap M a' b' x = c := by
      rw [← glasserMap_eq_of_ae_eq (fun i => abs_nonneg (a i)) hmap_ae hx_ne_b']
      exact hmap_x
    have hxj : x = r j :=
      (existsUnique_glasserBranch ha' hb' j c).unique ⟨hj, hmap_M⟩
        ⟨glasserBranch_mem_interval ha' hb' j c, glasserMap_glasserBranch ha' hb' j c⟩
    exact hxj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hS_int_x : ∀ ε > 0, IntegrableOn (fun x : ℝ => p.eval x * F (glasserMap N aabs b x))
      (⋃ r0 ∈ S, Ioo (r0 - ε) (r0 + ε))ᶜ := by
    intro ε hε
    rw [hS_iUnion ε]
    exact (hF_out' ε hε).congr (ae_restrict_of_ae (hmap_ae.symm.mono fun x hx => by
      dsimp only; rw [hx]))
  refine ⟨S, L, hS_ne, hS_reg, hS_iff, hS_roots, hS_int_x, ?_, ?_, ?_⟩
  · rw [hpoly]; exact hq_out
  · refine hx_lim.congr fun ε => ?_
    rw [hS_iUnion ε]
    refine setIntegral_congr_ae (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl ?_
    exact hmap_ae.mono fun x hx _ => by rw [hx]
  · rw [hpoly]; exact hu_lim

/-- **Classical Cauchy–Schlömilch identity in the Cauchy principal value sense
(`EIMT.tex:31–33`, Equation (1))**: when `F : ℝ → ℝ` has a simple pole at `c : ℝ` and is
integrable outside every neighborhood of `c`, both the excised integral of `F (x - 1 / x)`
around the two simple roots `r₀ = (c - √(c^2 + 4)) / 2` and `r₁ = (c + √(c^2 + 4)) / 2` and
the excised integral of `F` around `c` converge as `ε → 0⁺` to the same Cauchy principal
value `L`. -/
theorem cauchy_schlomilch_pv_of_simplePole {F : ℝ → ℝ} {c : ℝ}
    (hF_meas : AEStronglyMeasurable F volume)
    (hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g c ∧ ∀ u ≠ c, F u = g u / (u - c))
    (hF_out : ∀ δ > 0, IntegrableOn F (Ioo (c - δ) (c + δ))ᶜ) :
    let r₀ : ℝ := (c - Real.sqrt (c ^ 2 + 4)) / 2
    let r₁ : ℝ := (c + Real.sqrt (c ^ 2 + 4)) / 2
    ∃ L : ℝ,
      (∀ ε > 0, IntegrableOn (fun x : ℝ => F (x - 1 / x))
        (Ioo (r₀ - ε) (r₀ + ε) ∪ Ioo (r₁ - ε) (r₁ + ε))ᶜ) ∧
      (∀ ε > 0, IntegrableOn F (Ioo (c - ε) (c + ε))ᶜ) ∧
      Tendsto (fun ε : ℝ =>
        ∫ x : ℝ in (Ioo (r₀ - ε) (r₀ + ε) ∪ Ioo (r₁ - ε) (r₁ + ε))ᶜ, F (x - 1 / x))
        (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun ε : ℝ => ∫ u : ℝ in (Ioo (c - ε) (c + ε))ᶜ, F u) (𝓝[>] 0) (𝓝 L) := by
  intro r₀ r₁
  let a : Fin 1 → ℝ := fun _ => 1
  let b : Fin 1 → ℝ := fun _ => 0
  have ha : ∀ k : Fin 1, 0 < a k := fun _ => zero_lt_one
  have hb : StrictMono b := fun i j hij => absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (by simp)
  have hmap_eq : ∀ x : ℝ, glasserMap 1 a b x = x - 1 / x := fun x => by
    simp [glasserMap_apply, a, b]
  have hr₀_mem : r₀ ∈ glasserInterval 1 b 0 := by
    rw [glasserInterval_zero_of_pos zero_lt_one b, mem_Iio]
    have hlt : c < Real.sqrt (c ^ 2 + 4) := by
      have hsq : c ^ 2 < c ^ 2 + 4 := by linarith
      exact lt_of_le_of_lt (le_abs_self c)
        (by rw [← Real.sqrt_sq (abs_nonneg c), sq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq)
    change (c - Real.sqrt (c ^ 2 + 4)) / 2 < (0 : ℝ)
    linarith
  have hr₁_mem : r₁ ∈ glasserInterval 1 b 1 := by
    change r₁ ∈ glasserInterval 1 b (Fin.last 1)
    rw [glasserInterval_last_of_pos zero_lt_one b, mem_Ioi]
    have hlt : -c < Real.sqrt (c ^ 2 + 4) := by
      have hsq : (-c) ^ 2 < c ^ 2 + 4 := by ring_nf; linarith
      exact lt_of_le_of_lt (le_abs_self (-c))
        (by rw [← Real.sqrt_sq (abs_nonneg (-c)), sq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith))
    change (0 : ℝ) < (c + Real.sqrt (c ^ 2 + 4)) / 2
    linarith
  have hr₀_eq : glasserBranch a b ha hb 0 c = r₀ := by
    refine (existsUnique_glasserBranch ha hb 0 c).unique
      ⟨glasserBranch_mem_interval ha hb 0 c, glasserMap_glasserBranch ha hb 0 c⟩
      ⟨hr₀_mem, ?_⟩
    rw [hmap_eq]
    have hr0_ne : r₀ ≠ 0 := by
      have := hr₀_mem
      rw [glasserInterval_zero_of_pos zero_lt_one b, mem_Iio] at this
      exact this.ne
    have hr0_num : c - Real.sqrt (c ^ 2 + 4) ≠ 0 := by
      intro h; apply hr0_ne; dsimp only [r₀]; rw [h, zero_div]
    have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
    dsimp only [r₀]
    field_simp [hr0_num]
    linear_combination hsq
  have hr₁_eq : glasserBranch a b ha hb 1 c = r₁ := by
    refine (existsUnique_glasserBranch ha hb 1 c).unique
      ⟨glasserBranch_mem_interval ha hb 1 c, glasserMap_glasserBranch ha hb 1 c⟩
      ⟨hr₁_mem, ?_⟩
    rw [hmap_eq]
    have hr1_ne : r₁ ≠ 0 := by
      have := hr₁_mem
      change r₁ ∈ glasserInterval 1 b (Fin.last 1) at this
      rw [glasserInterval_last_of_pos zero_lt_one b, mem_Ioi] at this; exact this.ne'
    have hr1_num : c + Real.sqrt (c ^ 2 + 4) ≠ 0 := by
      intro h; apply hr1_ne; dsimp only [r₁]; rw [h, zero_div]
    have hsq : Real.sqrt (c ^ 2 + 4) ^ 2 = c ^ 2 + 4 := Real.sq_sqrt (by positivity)
    dsimp only [r₁]
    field_simp [hr1_num]
    linear_combination hsq
  have hr_union : ∀ δ : ℝ,
      (⋃ j : Fin 2, Ioo (glasserBranch a b ha hb j c - δ) (glasserBranch a b ha hb j c + δ)) =
        Ioo (r₀ - δ) (r₀ + δ) ∪ Ioo (r₁ - δ) (r₁ + δ) := by
    intro δ; ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Fin.isValue, mem_union]
    rw [hr₀_eq, hr₁_eq]
  have hF_out_x : ∀ δ > 0,
      IntegrableOn (fun x : ℝ => (1 : Polynomial ℝ).eval x * F (glasserMap 1 a b x))
      (⋃ j : Fin 2,
        Ioo (glasserBranch a b ha hb j c - δ) (glasserBranch a b ha hb j c + δ))ᶜ := by
    intro δ hδ
    have hbranch_open : ∀ j : Fin 2, ∃ δj > 0,
        Ioo (glasserBranch a b ha hb j c - δj) (glasserBranch a b ha hb j c + δj) ⊆
          glasserInterval 1 b j := by
      intro j
      obtain ⟨δj, hδj_pos, hδj_sub⟩ := Metric.isOpen_iff.mp (isOpen_glasserInterval 1 b j)
        (glasserBranch a b ha hb j c) (glasserBranch_mem_interval ha hb j c)
      refine ⟨δj, hδj_pos, fun x hx => hδj_sub ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    choose δj hδj_pos hδj_sub using hbranch_open
    let δ' : Fin 2 → ℝ := fun j => min (δ / 2) (δj j / 2)
    have hδ'_pos : ∀ j, 0 < δ' j := fun j => lt_min (by linarith) (by linarith [hδj_pos j])
    let gap : Fin 2 → ℝ := fun j =>
      min (c - glasserMap 1 a b (glasserBranch a b ha hb j c - δ' j))
        (glasserMap 1 a b (glasserBranch a b ha hb j c + δ' j) - c)
    have hgap_pos : ∀ j, 0 < gap j := by
      intro j
      have h1 : glasserBranch a b ha hb j c - δ' j ∈ glasserInterval 1 b j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have h2 : glasserBranch a b ha hb j c + δ' j ∈ glasserInterval 1 b j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have hr := glasserBranch_mem_interval ha hb j c
      have hm1 : glasserMap 1 a b (glasserBranch a b ha hb j c - δ' j) < c := by
        conv_rhs => rw [← glasserMap_glasserBranch ha hb j c]
        exact strictMonoOn_glasserMap_interval ha hb j h1 hr (by linarith [hδ'_pos j])
      have hm2 : c < glasserMap 1 a b (glasserBranch a b ha hb j c + δ' j) := by
        conv_lhs => rw [← glasserMap_glasserBranch ha hb j c]
        exact strictMonoOn_glasserMap_interval ha hb j hr h2 (by linarith [hδ'_pos j])
      exact lt_min (sub_pos.mpr hm1) (sub_pos.mpr hm2)
    let η : ℝ := min (gap 0) (gap 1)
    have hη_pos : 0 < η := lt_min (hgap_pos 0) (hgap_pos 1)
    let Fη : ℝ → ℝ := fun u => if u ∈ Ioo (c - η) (c + η) then 0 else F u
    have hFη_int : Integrable Fη := by
      have h_meas_η : MeasurableSet (Ioo (c - η) (c + η))ᶜ := measurableSet_Ioo.compl
      have hind : Integrable ((Ioo (c - η) (c + η))ᶜ.indicator F) :=
        (integrable_indicator_iff h_meas_η).mpr (hF_out η hη_pos)
      refine hind.congr (Filter.Eventually.of_forall fun u => ?_)
      by_cases hu : u ∈ Ioo (c - η) (c + η)
      · have hnot : u ∉ (Ioo (c - η) (c + η))ᶜ := fun h => h hu
        simp only [Fη, Set.indicator_of_notMem hnot, hu, ↓reduceIte]
      · have hmem : u ∈ (Ioo (c - η) (c + η))ᶜ := hu
        simp only [Fη, Set.indicator_of_mem hmem, hu, ↓reduceIte]
    have hcomp_int : Integrable (fun x : ℝ => Fη (glasserMap 1 a b x)) :=
      (integrable_comp_glasserMap_iff (fun k => (ha k).le)).mpr hFη_int
    have h_meas_set : MeasurableSet
        (⋃ j : Fin 2, Ioo (glasserBranch a b ha hb j c - δ) (glasserBranch a b ha hb j c + δ))ᶜ :=
      (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl
    refine hcomp_int.norm.integrableOn.mono' ?_ ?_
    · exact (((aestronglyMeasurable_const (b := (1 : ℝ))).mul
        (aestronglyMeasurable_comp_glasserMap_pos ha hb hF_meas)).congr
        (Filter.Eventually.of_forall fun x => by simp)).restrict
    · have hmem_U : ∀ᵐ x ∂volume, x ∈ ⋃ j : Fin 2, glasserInterval 1 b j := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬x ∈ ⋃ j : Fin 2, glasserInterval 1 b j} = Set.range b := by
          ext x; simp [iUnion_glasserInterval hb, eq_comm]
        rw [hset]
        exact (Set.finite_range b).measure_zero volume
      filter_upwards [ae_restrict_mem h_meas_set,
        ae_restrict_of_ae hmem_U] with x hx_compl hx_mem
      rw [mem_iUnion] at hx_mem
      obtain ⟨j, hj⟩ := hx_mem
      rw [mem_compl_iff, mem_iUnion] at hx_compl
      have hnotj : x ∉ Ioo (glasserBranch a b ha hb j c - δ)
          (glasserBranch a b ha hb j c + δ) := fun h => hx_compl ⟨j, h⟩
      have hnotj' : x ∉ Ioo (glasserBranch a b ha hb j c - δ' j)
          (glasserBranch a b ha hb j c + δ' j) := fun h =>
        hnotj ⟨by linarith [h.1, min_le_left (δ / 2) (δj j / 2)],
          by linarith [h.2, min_le_left (δ / 2) (δj j / 2)]⟩
      have h1j : glasserBranch a b ha hb j c - δ' j ∈ glasserInterval 1 b j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have h2j : glasserBranch a b ha hb j c + δ' j ∈ glasserInterval 1 b j :=
        hδj_sub j ⟨by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)],
          by linarith [hδ'_pos j, min_le_right (δ / 2) (δj j / 2)]⟩
      have hη_le : η ≤ gap j := by fin_cases j <;> [exact min_le_left _ _; exact min_le_right _ _]
      simp only [mem_Ioo, not_and_or, not_lt] at hnotj'
      have hu_out : glasserMap 1 a b x ∉ Ioo (c - η) (c + η) := by
        simp only [mem_Ioo, not_and_or, not_lt]
        rcases hnotj' with hle | hge
        · left
          have hm := (strictMonoOn_glasserMap_interval ha hb j).monotoneOn hj h1j hle
          have hg1 : η ≤ c - glasserMap 1 a b (glasserBranch a b ha hb j c - δ' j) :=
            hη_le.trans (min_le_left _ _)
          linarith
        · right
          have hm := (strictMonoOn_glasserMap_interval ha hb j).monotoneOn h2j hj hge
          have hg2 : η ≤ glasserMap 1 a b (glasserBranch a b ha hb j c + δ' j) - c :=
            hη_le.trans (min_le_right _ _)
          linarith
      simp only [eval_one, one_mul, Real.norm_eq_abs, Fη, hu_out, ↓reduceIte, le_rfl]
  obtain ⟨L, _, hx_lim, hu_lim⟩ :=
    glasser_polynomial_reduction_pv_of_simplePole ha hb 1 hF_meas hF_pole hF_out_x
  have hpoly1 : glasserPolyTransform 1 a b 1 = 1 := by
    apply Polynomial.funext; intro u
    rw [glasserPolyTransform_eval, ← C_1, sum_C_index (by simp)]
    simp [glasserWeightPoly_zero_eq]
  simp only [eval_one, one_mul, hpoly1] at hx_lim hu_lim
  refine ⟨L, ?_, hF_out, ?_, hu_lim⟩
  · intro ε hε
    have hx := hF_out_x ε hε
    rw [hr_union ε] at hx
    exact hx.congr_fun (fun x _ => by simp only [eval_one, one_mul, hmap_eq])
      (measurableSet_Ioo.union measurableSet_Ioo).compl
  · refine hx_lim.congr fun ε => ?_
    rw [hr_union ε]
    refine setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo).compl fun x _ => ?_
    rw [hmap_eq]

/-- **Concrete non-vacuity witness for `cauchy_schlomilch_pv_of_simplePole`**:
for `F(u) = exp (-u^2) / u` with simple pole at `c = 0` (`r₀ = -1`, `r₁ = 1`), `F` fails to be
Lebesgue-integrable on `ℝ`, yet both excised integrals are integrable for every `ε > 0` and
converge as `ε → 0⁺` to `0`. -/
theorem nonvacuity_cauchy_schlomilch_pv :
    let F : ℝ → ℝ := fun u => Real.exp (-u ^ 2) / u
    ¬ Integrable F ∧
      (∀ ε > 0, IntegrableOn (fun x : ℝ => F (x - 1 / x))
        (Ioo (-1 - ε) (-1 + ε) ∪ Ioo (1 - ε) (1 + ε))ᶜ) ∧
      (∀ ε > 0, IntegrableOn F (Ioo (-ε) ε)ᶜ) ∧
      Tendsto (fun ε : ℝ =>
        ∫ x : ℝ in (Ioo (-1 - ε) (-1 + ε) ∪ Ioo (1 - ε) (1 + ε))ᶜ, F (x - 1 / x))
        (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ => ∫ u : ℝ in (Ioo (-ε) ε)ᶜ, F u) (𝓝[>] 0) (𝓝 0) := by
  intro F
  have hF_meas : AEStronglyMeasurable F volume :=
    ((Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).measurable.div
      measurable_id).aestronglyMeasurable
  have hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g 0 ∧ ∀ u ≠ 0, F u = g u / (u - 0) :=
    ⟨fun u => Real.exp (-u ^ 2), (differentiableAt_id.pow 2).neg.exp,
      fun u _ => by simp [F]⟩
  have hF_out : ∀ δ > 0, IntegrableOn F (Ioo (0 - δ) (0 + δ))ᶜ := by
    intro δ hδ
    have hgauss : Integrable (fun u : ℝ => (1 / δ) * Real.exp (-u ^ 2)) :=
      (integrable_exp_neg_mul_sq zero_lt_one).const_mul (1 / δ) |>.congr
        (Filter.Eventually.of_forall fun u => by simp)
    refine hgauss.integrableOn.mono' hF_meas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo.compl] with u hu
    simp only [mem_compl_iff, mem_Ioo, not_and_or, not_lt, zero_sub, zero_add] at hu
    have hδ_le_abs : δ ≤ |u| := by
      rcases hu with hle | hge
      · rw [abs_of_nonpos (hle.trans (neg_nonpos.mpr hδ.le))]; linarith
      · rw [abs_of_nonneg (hδ.le.trans hge)]; exact hge
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, mul_comm, one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hδ hδ_le_abs) (Real.exp_pos _).le
  have hnot_int : ¬ Integrable F := by
    intro hF_int
    have hpos_int : IntegrableOn F (Ioc 0 1) := hF_int.integrableOn
    have h_low : ∀ u ∈ Ioc (0 : ℝ) 1, Real.exp (-1) * (1 / u) ≤ F u := by
      intro u hu
      have hsq : -1 ≤ -u ^ 2 := by nlinarith [hu.1, hu.2]
      have hexp : Real.exp (-1) ≤ Real.exp (-u ^ 2) := Real.exp_le_exp.mpr hsq
      dsimp only [F]
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right hexp hu.1.le
    have h_inv_int : IntegrableOn (fun u : ℝ => (1 : ℝ) / u) (Ioc 0 1) := by
      have hscaled : IntegrableOn (fun u : ℝ => Real.exp 1 * F u) (Ioc 0 1) := hpos_int.const_mul _
      refine hscaled.mono'
        ((measurable_const.div measurable_id).aestronglyMeasurable).restrict (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        have hpos : 0 < F u := div_pos (Real.exp_pos _) hu.1
        rw [Real.norm_eq_abs, abs_of_pos (div_pos one_pos hu.1)]
        have h1 := h_low u hu
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul)
    have : ¬ IntegrableOn (fun u : ℝ => u⁻¹) (Ioc (0 : ℝ) 1) := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact intervalIntegrable_inv_iff.not.mpr (by simp)
    exact this (h_inv_int.congr_fun (fun u _ => one_div u) measurableSet_Ioc)
  obtain ⟨L, hx_int, hu_int, hx_lim, hu_lim⟩ :=
    cauchy_schlomilch_pv_of_simplePole hF_meas hF_pole hF_out
  have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hr0 : (0 - Real.sqrt ((0 : ℝ) ^ 2 + 4)) / 2 = -1 := by norm_num [h4]
  have hr1 : (0 + Real.sqrt ((0 : ℝ) ^ 2 + 4)) / 2 = 1 := by norm_num [h4]
  rw [hr0, hr1] at hx_int hx_lim
  simp only [zero_sub, zero_add] at hu_int hu_lim
  have hodd_zero : ∀ ε > 0, ∫ u : ℝ in (Ioo (-ε) ε)ᶜ, F u = 0 := by
    intro ε hε
    have hsymm : Neg.neg '' (Ioo (-ε) ε)ᶜ = (Ioo (-ε) ε)ᶜ := by
      ext u; simp only [mem_image, mem_compl_iff, mem_Ioo, not_and_or, not_lt]
      constructor
      · rintro ⟨v, hv, rfl⟩; rcases hv with h1 | h2 <;> [right; left] <;> linarith
      · intro hu; refine ⟨-u, ?_, neg_neg u⟩; rcases hu with h1 | h2 <;> [right; left] <;> linarith
    have heq : ∫ u : ℝ in (Ioo (-ε) ε)ᶜ, F u = ∫ u : ℝ in (Ioo (-ε) ε)ᶜ, F (-u) := by
      conv_lhs => rw [← hsymm, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo.compl
        (fun x _ => (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn]
      simp [abs_neg]
    have hneg : ∫ u : ℝ in (Ioo (-ε) ε)ᶜ, F (-u) = -∫ u : ℝ in (Ioo (-ε) ε)ᶜ, F u := by
      rw [← integral_neg]
      refine setIntegral_congr_fun measurableSet_Ioo.compl fun u _ => ?_
      dsimp only [F]; rw [neg_sq, div_neg]
    linarith
  have hL0 : L = 0 := by
    refine tendsto_nhds_unique hu_lim (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (hodd_zero ε hε).symm
  subst hL0
  exact ⟨hnot_int, hx_int, hu_int, hx_lim, hu_lim⟩

/-- **Concrete non-vacuity witness for `glasser_analytic_reduction_pv_of_simplePole`**:
using `A₁(x) = exp x`, `u(x) = x - 1 / x`, and `F(u) = exp (-u^2) / u` with simple pole at
`c = 0`, `A₁` and `A₂` are analytic on `ℂ`, both excised integrands are integrable for every
`ε > 0`, and both excised Cauchy principal values converge to the same limit `L`. -/
theorem nonvacuity_glasser_analytic_pv :
    let a : Fin 1 → ℝ := fun _ => 1
    let b : Fin 1 → ℝ := fun _ => 0
    let c : ℕ → ℝ := fun m => 1 / (m.factorial : ℝ)
    let A₂ : ℂ → ℂ := fun u =>
      ∑' m : ℕ, (c m : ℂ) * ((glasserWeightPoly 1 a b m).map (algebraMap ℝ ℂ)).eval u
    let F : ℝ → ℝ := fun u => Real.exp (-u ^ 2) / u
    AnalyticOnNhd ℂ Complex.exp Set.univ ∧
      AnalyticOnNhd ℂ A₂ Set.univ ∧
      ∃ L : ℝ,
        (∀ ε > 0, IntegrableOn (fun x : ℝ => Real.exp x * F (glasserMap 1 a b x))
          (Ioo (-1 - ε) (-1 + ε) ∪ Ioo (1 - ε) (1 + ε))ᶜ) ∧
        (∀ ε > 0, IntegrableOn (fun u : ℝ => (A₂ u).re * F u) (Ioo (-ε) ε)ᶜ) ∧
        Tendsto (fun ε : ℝ =>
          ∫ x : ℝ in (Ioo (-1 - ε) (-1 + ε) ∪ Ioo (1 - ε) (1 + ε))ᶜ,
            Real.exp x * F (glasserMap 1 a b x)) (𝓝[>] 0) (𝓝 L) ∧
        Tendsto (fun ε : ℝ => ∫ u : ℝ in (Ioo (-ε) ε)ᶜ, (A₂ u).re * F u) (𝓝[>] 0) (𝓝 L) := by
  intro a b c A₂ F
  have ha : ∀ k : Fin 1, 0 < a k := fun _ => zero_lt_one
  have hb : StrictMono b := fun i j hij => absurd (Fin.eq_zero i ▸ Fin.eq_zero j ▸ hij) (by simp)
  have hc : ∀ R : ℝ, Summable (fun m : ℕ => ‖c m‖ * R ^ m) := fun R =>
    (Real.summable_pow_div_factorial R).congr fun m => by
      dsimp only [c]; rw [Real.norm_of_nonneg (by positivity)]; ring
  let p : ℕ → Polynomial ℝ := fun N => ∑ m ∈ Finset.range N, C (c m) * X ^ m
  have hp₁_ball : ∀ K : ℕ, TendstoUniformlyOn
      (fun N (z : ℂ) => ((p N).map (algebraMap ℝ ℂ)).eval z) Complex.exp atTop
      (Metric.ball 0 K) := by
    intro K
    have hA₁_eq : (fun z : ℂ => ∑' m : ℕ, (c m : ℂ) * z ^ m) = Complex.exp := by
      ext z; rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum ℂ]; refine tsum_congr fun m => ?_
      dsimp only [c]; rw [smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_natCast, one_div]
    rw [← hA₁_eq]
    have heq : (fun N (z : ℂ) => ((p N).map (algebraMap ℝ ℂ)).eval z) =
        fun N (z : ℂ) => ∑ m ∈ Finset.range N, (c m : ℂ) * z ^ m := by
      ext N z; dsimp only [p]; rw [Polynomial.map_sum, ← Polynomial.coe_evalRingHom z, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, eval_mul, eval_C, eval_pow, eval_X,
        Complex.coe_algebraMap]
    rw [heq]
    refine tendstoUniformlyOn_tsum_nat (hc K) fun m z hz => ?_
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [norm_mul, Complex.norm_real, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le m) (norm_nonneg _)
  have hp₁ : TendstoLocallyUniformlyOn
      (fun N (z : ℂ) => ((p N).map (algebraMap ℝ ℂ)).eval z) Complex.exp atTop Set.univ := by
    rw [show (Set.univ : Set ℂ) = ⋃ K : ℕ, Metric.ball 0 K by
      ext z; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_ball, dist_zero_right, true_iff]
      exact exists_nat_gt ‖z‖]
    exact tendstoLocallyUniformlyOn_iUnion (fun _ => Metric.isOpen_ball)
      fun K => (hp₁_ball K).tendstoLocallyUniformlyOn
  obtain ⟨_, hA₂, hp₂_unif, _⟩ := glasser_powerSeries_entire_reduction (n := 1) (a := a) (b := b)
    (fun k => (ha k).le) hc (F := fun _ => (0 : ℝ)) aestronglyMeasurable_const
    (integrable_zero ℝ ℝ volume) (integrable_zero ℝ ℝ volume)
    (fun _ => Filter.Eventually.of_forall fun _ => by simp)
    (fun _ => Filter.Eventually.of_forall fun _ => by simp)
  have hp₂ : TendstoLocallyUniformlyOn
      (fun N (u : ℂ) => ((glasserPolyTransform 1 a b (p N)).map (algebraMap ℝ ℂ)).eval u)
      A₂ atTop Set.univ :=
    tendstoLocallyUniformlyOn_univ.mpr hp₂_unif
  have hF_meas_strict : Measurable F :=
    (Real.continuous_exp.comp (continuous_neg.comp (continuous_pow 2))).measurable.div measurable_id
  have hF_meas : AEStronglyMeasurable F volume := hF_meas_strict.aestronglyMeasurable
  have hF_pole : ∃ g : ℝ → ℝ, DifferentiableAt ℝ g 0 ∧ ∀ u ≠ 0, F u = g u / (u - 0) :=
    ⟨fun u => Real.exp (-u ^ 2), (differentiableAt_id.pow 2).neg.exp,
      fun u _ => by simp [F]⟩
  have hr₀_eq : glasserBranch a b ha hb 0 0 = -1 := by
    refine (existsUnique_glasserBranch ha hb 0 0).unique
      ⟨glasserBranch_mem_interval ha hb 0 0, glasserMap_glasserBranch ha hb 0 0⟩
      ⟨by rw [glasserInterval_zero_of_pos zero_lt_one b]; norm_num [b], ?_⟩
    simp [glasserMap_apply, a, b]
  have hr₁_eq : glasserBranch a b ha hb 1 0 = 1 := by
    refine (existsUnique_glasserBranch ha hb 1 0).unique
      ⟨glasserBranch_mem_interval ha hb 1 0, glasserMap_glasserBranch ha hb 1 0⟩
      ⟨?_, ?_⟩
    · change (1 : ℝ) ∈ glasserInterval 1 b (Fin.last 1)
      rw [glasserInterval_last_of_pos zero_lt_one b]; norm_num [b]
    · simp [glasserMap_apply, a, b]
  have hr_union : ∀ δ : ℝ,
      (⋃ j : Fin 2, Ioo (glasserBranch a b ha hb j 0 - δ) (glasserBranch a b ha hb j 0 + δ)) =
        Ioo (-1 - δ) (-1 + δ) ∪ Ioo (1 - δ) (1 + δ) := by
    intro δ; ext x; simp only [mem_iUnion, Fin.exists_fin_two, Fin.isValue, mem_union]
    rw [hr₀_eq, hr₁_eq]
  have hF_out : ∀ δ > 0, IntegrableOn (fun x : ℝ => (Complex.exp x).re * F (glasserMap 1 a b x))
      (⋃ j : Fin 2,
        Ioo (glasserBranch a b ha hb j 0 - δ) (glasserBranch a b ha hb j 0 + δ))ᶜ := by
    intro δ hδ
    let η : ℝ := min δ (1 / 2)
    have hη_pos : 0 < η := lt_min hδ (by norm_num)
    have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
    have h_low : ∀ x ∈ (⋃ j : Fin 2,
        Ioo (glasserBranch a b ha hb j 0 - δ) (glasserBranch a b ha hb j 0 + δ))ᶜ,
        x ≠ 0 → η / 2 ≤ |glasserMap 1 a b x| := by
      intro x hx hx0
      rw [hr_union δ, mem_compl_iff, mem_union, not_or] at hx
      have hmap_eq : glasserMap 1 a b x = (x ^ 2 - 1) / x := by
        simp [glasserMap_apply, a, b]; field_simp [hx0]
      rw [hmap_eq, abs_div]
      have hnot_neg : x ∉ Ioo (-1 - η) (-1 + η) := fun h =>
        hx.1 ⟨by linarith [h.1, min_le_left δ (1 / 2)], by linarith [h.2, min_le_left δ (1 / 2)]⟩
      have hnot_pos : x ∉ Ioo (1 - η) (1 + η) := fun h =>
        hx.2 ⟨by linarith [h.1, min_le_left δ (1 / 2)], by linarith [h.2, min_le_left δ (1 / 2)]⟩
      have h1 : η ≤ |x + 1| := by
        rw [mem_Ioo, not_and_or, not_lt] at hnot_neg
        rcases hnot_neg with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have h2 : η ≤ |x - 1| := by
        rw [mem_Ioo, not_and_or, not_lt] at hnot_pos
        rcases hnot_pos with h | h
        · rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      have hfac : |x ^ 2 - 1| = |x - 1| * |x + 1| := by
        rw [← abs_mul]; congr 1; ring
      rw [hfac, le_div_iff₀ (abs_pos.mpr hx0)]
      by_cases hx_big : 2 ≤ |x|
      · have hsub1 : 1 ≤ |x - 1| := by
          have : |x| - |1| ≤ |x - 1| := abs_sub_abs_le_abs_sub x 1
          norm_num at this; linarith
        have hadd1 : |x| / 2 ≤ |x + 1| := by
          have : |x| - |(-1 : ℝ)| ≤ |x - (-1)| := abs_sub_abs_le_abs_sub x (-1)
          norm_num at this; linarith
        nlinarith [abs_pos.mpr hx0]
      · push Not at hx_big
        by_cases hx_sign : 0 ≤ x
        · have hadd1 : 1 ≤ |x + 1| := by rw [abs_of_nonneg (by linarith)]; linarith
          nlinarith [abs_nonneg (x - 1)]
        · have hsub1 : 1 ≤ |x - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
          nlinarith [abs_nonneg (x + 1)]
    have hg_int : Integrable (fun x : ℝ =>
        (2 / η) * Real.exp (5 / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    have hmap_meas : Measurable (glasserMap 1 a b) := by
      have heq : glasserMap 1 a b = fun x : ℝ => x - 1 / x := by
        ext x; simp [glasserMap_apply, a, b]
      rw [heq]
      exact measurable_id.sub (measurable_const.div measurable_id)
    have hmeas_out : AEStronglyMeasurable
        (fun x : ℝ => (Complex.exp x).re * F (glasserMap 1 a b x))
        (volume.restrict (⋃ j : Fin 2,
          Ioo (glasserBranch a b ha hb j 0 - δ) (glasserBranch a b ha hb j 0 + δ))ᶜ) := by
      refine ((Real.continuous_exp.aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun x => Complex.exp_ofReal_re x |>.symm)).mul
        (hF_meas_strict.comp hmap_meas).aestronglyMeasurable).restrict
    refine hg_int.integrableOn.mono' hmeas_out ?_
    have hmeas_set : MeasurableSet (⋃ j : Fin 2,
        Ioo (glasserBranch a b ha hb j 0 - δ) (glasserBranch a b ha hb j 0 + δ))ᶜ :=
      (MeasurableSet.iUnion fun _ => measurableSet_Ioo).compl
    have hne0_ae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [ae_restrict_mem hmeas_set, ae_restrict_of_ae hne0_ae] with x hx hx0
    have hx_ne : x ≠ 0 := hx0
    have hmap_sq : x ^ 2 - 2 ≤ (glasserMap 1 a b x) ^ 2 := by
      simp only [glasserMap_apply, Fin.sum_univ_one, a, b, sub_zero]
      have hsq : (x - 1 / x) ^ 2 = x ^ 2 - 2 + (1 / x) ^ 2 := by field_simp; ring
      linarith [sq_nonneg (1 / x)]
    have hexp_abs : x ≤ x ^ 2 / 2 + 1 / 2 := by nlinarith [sq_nonneg (x - 1)]
    have hlow := h_low x hx hx_ne
    have hinv : 1 / |glasserMap 1 a b x| ≤ 2 / η := by
      rw [one_div_le (by linarith) (by positivity)]
      linarith
    rw [Complex.exp_ofReal_re, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    dsimp only [F]
    rw [abs_div, abs_of_pos (Real.exp_pos _), div_eq_mul_inv, ← one_div]
    have hle1 : Real.exp x * (Real.exp (-glasserMap 1 a b x ^ 2) * (1 / |glasserMap 1 a b x|)) ≤
        Real.exp (x ^ 2 / 2 + 1 / 2) * (Real.exp (2 - x ^ 2) * (2 / η)) := by
      refine mul_le_mul (Real.exp_le_exp.mpr hexp_abs)
        (mul_le_mul (Real.exp_le_exp.mpr (by linarith)) hinv (by positivity)
          (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le
    refine hle1.trans_eq ?_
    have hexp_comb : Real.exp (x ^ 2 / 2 + 1 / 2) * Real.exp (2 - x ^ 2) =
        Real.exp (5 / 2) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [mul_comm (Real.exp (2 - x ^ 2)) (2 / η), ← mul_assoc, mul_comm (Real.exp _) (2 / η),
      mul_assoc, hexp_comb, ← mul_assoc]
  obtain ⟨hA₁, hA₂', L, hu_int, hx_lim, hu_lim⟩ :=
    glasser_analytic_reduction_pv_of_simplePole ha hb isOpen_univ isOpen_univ
      (fun _ => Set.mem_univ _) (fun _ => Set.mem_univ _) hp₁ hp₂ hF_meas hF_pole hF_out
  refine ⟨hA₁, hA₂', L, ?_, ?_, ?_, ?_⟩
  · intro ε hε
    have hx := hF_out ε hε
    rw [hr_union ε] at hx
    exact hx.congr_fun (fun x _ => by dsimp only; rw [Complex.exp_ofReal_re])
      (measurableSet_Ioo.union measurableSet_Ioo).compl
  · simpa only [zero_sub, zero_add] using hu_int
  · refine hx_lim.congr fun ε => ?_
    rw [hr_union ε]
    refine setIntegral_congr_fun (measurableSet_Ioo.union measurableSet_Ioo).compl fun x _ => ?_
    rw [Complex.exp_ofReal_re]
  · simpa only [zero_sub, zero_add] using hu_lim

end

end Papers.arxiv_2512_11910
