module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Tanmoy Paul, "A study on
   $\mr{F}$-simultaneous approximative $\tau$-compactness property in Banach spaces",
   arXiv:2501.03347, https://arxiv.org/abs/2501.03347, DOI:
   https://doi.org/10.1134/S1234567826010015. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2501_03347.Defs

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.Encodable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Polish
import Papers.arxiv_2501_03347.JamesWeakCompactness
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Diestel–Ülger Weak Compactness in Bochner–Lebesgue Spaces

This module proves Diestel's weak compactness theorem (Diestel 1977, Theorem 2; Ülger 1991) for
Bochner–Lebesgue subsets $L_p(\Sigma, C) \subseteq L_p(\Sigma, X)$ (`1 ≤ p < ∞`) on a finite
measure space when $C \subseteq X$ is a weakly compact convex subset of a Banach space $X$, used
in Corollary 2.5 of Das and Paul (`arXiv:2501.03347`).

## Main declarations

- `bochnerLpSubset`: the subset $L_p(\Sigma, C) = \{g \in L_p(\Sigma, X) \mid g(t) \in C
  \text{ a.e.}\}$.
- `isClosed_bochnerLpSubset`, `nonempty_bochnerLpSubset`, `convex_bochnerLpSubset`,
  `mem_nonemptyClosedConvexSets_bochnerLpSubset`: topological and convexity properties of
  `bochnerLpSubset`.
- `isCompactTau_weak_bochnerLpSubset`: Diestel's weak compactness theorem establishing
  `IsCompactTau .weak (bochnerLpSubset μ p C)` for finite `μ`, `1 ≤ p < ∞`, complete `X`, and
  weakly compact convex `C ⊆ X`.

## Source correspondence

- Section 2 (`arXiv:2501.03347v1`, Corollary 2.5, `main.tex` lines 252–257) and cited Theorem 2 of
  Diestel (1977, *Glasgow Math. J.* 18, 87–91).
-/

public section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2501_03347

/-! ### Basic properties of `bochnerLpSubset` -/

section BochnerLpDefs

variable {X : Type*} [NormedAddCommGroup X] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- The subset $L_p(\Sigma, C) = \{g \in L_p(\Sigma, X) \mid g(t) \in C \text{ a.e.}\}$ for a
subset $C \subseteq X$. -/
@[expose] def bochnerLpSubset (μ : Measure Ω) (p : ℝ≥0∞) (C : Set X) : Set (Lp X p μ) :=
  {g : Lp X p μ | ∀ᵐ t ∂μ, g t ∈ C}

@[simp]
theorem mem_bochnerLpSubset_iff {C : Set X} {g : Lp X p μ} :
    g ∈ bochnerLpSubset μ p C ↔ ∀ᵐ t ∂μ, g t ∈ C := Iff.rfl

/-- `bochnerLpSubset μ p C` is norm-closed in `Lp X p μ` for `1 ≤ p` whenever `C` is closed. -/
theorem isClosed_bochnerLpSubset [Fact (1 ≤ p)] {C : Set X} (hC : IsClosed C) :
    IsClosed (bochnerLpSubset μ p C) := by
  refine isSeqClosed_iff_isClosed.mp fun u _ hu hlim ↦ ?_
  obtain ⟨φ, _, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [hae, ae_all_iff.mpr fun k ↦ hu (φ k)] with t ht_lim ht_mem
  exact hC.mem_of_tendsto ht_lim (Eventually.of_forall ht_mem)

/-- `bochnerLpSubset μ p C` is nonempty when `C` is nonempty and `μ` is a finite measure. -/
theorem nonempty_bochnerLpSubset [IsFiniteMeasure μ] {C : Set X} (hC : C.Nonempty) :
    (bochnerLpSubset μ p C).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := hC; have hmem : MemLp (fun _ : Ω ↦ x₀) p μ := memLp_const x₀
  exact ⟨hmem.toLp _, by filter_upwards [hmem.coeFn_toLp] with t ht; rw [ht]; exact hx₀⟩

/-- `bochnerLpSubset μ p C` is convex in `Lp X p μ` whenever `C` is convex. -/
theorem convex_bochnerLpSubset [NormedSpace ℝ X] {C : Set X} (hC : Convex ℝ C) :
    Convex ℝ (bochnerLpSubset μ p C) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab; change ∀ᵐ t ∂μ, (a • g₁ + b • g₂) t ∈ C
  filter_upwards [Lp.coeFn_add (a • g₁) (b • g₂), Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂,
    hg₁, hg₂] with t ht h1 h2 h1t h2t
  rw [show (⇑(a • g₁ + b • g₂) : Ω → X) t = a • g₁ t + b • g₂ t by
    rw [ht, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply]]
  exact hC h1t h2t ha hb hab

/-- `bochnerLpSubset μ p C` belongs to `NonemptyClosedConvexSets (Lp X p μ)` when `C` is nonempty,
closed, and convex, `μ` is finite, and `1 ≤ p`. -/
theorem mem_nonemptyClosedConvexSets_bochnerLpSubset [NormedSpace ℝ X] [Fact (1 ≤ p)]
    [IsFiniteMeasure μ] {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) : bochnerLpSubset μ p C ∈ NonemptyClosedConvexSets (Lp X p μ) :=
  ⟨nonempty_bochnerLpSubset hC_ne, isClosed_bochnerLpSubset hC_closed,
    convex_bochnerLpSubset hC_conv⟩

end BochnerLpDefs

/-! ### Dunford–Pettis dual density & weak measurable maximization on $L_1(\mu, C_0)$ -/

section SeparableL1Maximization

private lemma ae_eq_zero_of_forall_setIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {h : Ω → ℝ} (hh_meas : Measurable h)
    (hh_int : Integrable h μ) (hzero : ∀ A : Set Ω, MeasurableSet A → ∫ t in A, h t ∂μ = 0) :
    h =ᵐ[μ] 0 := by
  have hpos_zero : μ {t | 0 < h t} = 0 := by
    let A := {t : Ω | 0 < h t}
    have hA : MeasurableSet A := measurableSet_lt measurable_const hh_meas
    have hae_eq : ∀ᵐ t ∂(μ.restrict A), h t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ ht ↦ le_of_lt ht))
        hh_int.integrableOn).mp (hzero A hA)
    have hbot : ∀ᵐ _ ∂(μ.restrict A), False := by
      filter_upwards [hae_eq, (ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ ht ↦ ht)] with
        t h0 hgt
      exact (ne_of_gt hgt) h0
    have h0_univ : (μ.restrict A) Set.univ = 0 := by simpa [ae_iff] using hbot
    simpa [Measure.restrict_apply_univ] using h0_univ
  have hneg_zero : μ {t | h t < 0} = 0 := by
    let A := {t : Ω | h t < 0}
    have hA : MeasurableSet A := measurableSet_lt hh_meas measurable_const
    have hint_neg : ∫ t in A, -h t ∂μ = 0 := by rw [integral_neg, hzero A hA, neg_zero]
    have hae_eq : ∀ᵐ t ∂(μ.restrict A), -h t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ ht ↦ neg_nonneg.mpr (le_of_lt ht)))
        hh_int.neg.integrableOn).mp hint_neg
    have hbot : ∀ᵐ _ ∂(μ.restrict A), False := by
      filter_upwards [hae_eq, (ae_restrict_iff' hA).mpr (Eventually.of_forall fun _ ht ↦ ht)] with
        t h0 hlt
      have hlt' : h t < 0 := hlt
      linarith
    have h0_univ : (μ.restrict A) Set.univ = 0 := by simpa [ae_iff] using hbot
    simpa [Measure.restrict_apply_univ] using h0_univ
  have hcompl : {t : Ω | h t ≠ 0} = {t | 0 < h t} ∪ {t | h t < 0} := by
    ext t; simp only [mem_ofPred_eq, mem_union]; exact ne_iff_lt_or_gt.trans or_comm
  rw [Filter.EventuallyEq, ae_iff]
  change μ {t : Ω | h t ≠ 0} = 0
  rw [hcompl]
  exact measure_union_null hpos_zero hneg_zero

/-- Scalar Radon–Nikodym density for `A ↦ Λ (indicatorConstLp 1 hA _ x)` when `‖Λ‖ ≤ 1`. -/
private lemma exists_rn_density_single_vec {X₀ Ω : Type*} [NormedAddCommGroup X₀]
    [NormedSpace ℝ X₀] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {Λ : StrongDual ℝ (Lp X₀ 1 μ₀)} (hΛ : ‖Λ‖ ≤ 1) (x : X₀) :
    ∃ ρ : Ω → ℝ, Measurable ρ ∧ (∀ᵐ t ∂μ₀, |ρ t| ≤ ‖x‖) ∧
      ∀ (A : Set Ω) (hA : MeasurableSet A),
        ∫ t in A, ρ t ∂μ₀ = Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x) := by
  let valA (A : Set Ω) (hA : MeasurableSet A) : ℝ :=
    Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x) + ‖x‖ * μ₀.real A
  have hbound_Λ (A : Set Ω) (hA : MeasurableSet A) :
      |Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x)| ≤ ‖x‖ * μ₀.real A := by
    have h1 := (Λ.le_opNorm (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x)).trans
      (mul_le_of_le_one_left (norm_nonneg _) hΛ)
    have h2 : ‖indicatorConstLp 1 hA (measure_ne_top μ₀ A) x‖ ≤ ‖x‖ * μ₀.real A := by
      simpa using (norm_indicatorConstLp_le (p := 1) (hs := hA) (hμs := measure_ne_top μ₀ A)
        (c := x))
    exact (Real.norm_eq_abs _).symm.trans_le (h1.trans h2)
  have hval_nonneg (A : Set Ω) (hA : MeasurableSet A) : 0 ≤ valA A hA := by
    dsimp [valA]; linarith [neg_abs_le (Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x)),
      hbound_Λ A hA]
  have hval_le (A : Set Ω) (hA : MeasurableSet A) : valA A hA ≤ 2 * ‖x‖ * μ₀.real A := by
    dsimp [valA]; linarith [le_abs_self (Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x)),
      hbound_Λ A hA]
  let ν : Measure Ω := Measure.ofMeasurable (fun A hA ↦ ENNReal.ofReal (valA A hA))
    (by simp [valA])
    (fun f hf hdisj ↦ by
      have hU : MeasurableSet (⋃ k, f k) := MeasurableSet.iUnion hf
      have hsum_μ : Summable (fun k ↦ μ₀.real (f k)) ∧
          (∑' k, μ₀.real (f k)) = μ₀.real (⋃ k, f k) := by
        have htsum_enn : ∑' k, μ₀ (f k) = μ₀ (⋃ k, f k) := (measure_iUnion hdisj hf).symm
        have hne_top : ∑' k, μ₀ (f k) ≠ ∞ := htsum_enn ▸ measure_ne_top μ₀ _
        have hsumm_r : Summable (fun k ↦ (μ₀ (f k)).toReal) :=
          ENNReal.summable_toReal hne_top
        refine ⟨hsumm_r, ?_⟩
        simp only [measureReal_def]
        rw [← htsum_enn, ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top μ₀ (f k)]
      have hconv_Lp : Tendsto
          (fun N ↦ ∑ k ∈ Finset.range N, indicatorConstLp 1 (hf k) (measure_ne_top μ₀ (f k)) x)
          atTop (𝓝 (indicatorConstLp 1 hU (measure_ne_top μ₀ _) x)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
          (by
            have htail0 : Tendsto (fun N ↦ ‖x‖ * ∑' k, μ₀.real (f (k + N))) atTop (𝓝 0) := by
              simpa using tendsto_const_nhds.mul
                (tendsto_sum_nat_add (fun k ↦ μ₀.real (f k)))
            exact htail0)
        let rem (N : ℕ) : Set Ω := ⋃ k, f (k + N)
        have hrem_meas (N : ℕ) : MeasurableSet (rem N) :=
          MeasurableSet.iUnion fun k ↦ hf (k + N)
        have hsub_eq : indicatorConstLp 1 hU (measure_ne_top μ₀ _) x -
            ∑ k ∈ Finset.range N, indicatorConstLp 1 (hf k) (measure_ne_top μ₀ (f k)) x =
            indicatorConstLp 1 (hrem_meas N) (measure_ne_top μ₀ _) x := by
          rw [Lp.ext_iff]
          have hsum_fn : ∀ᵐ t ∂μ₀,
              (∑ k ∈ Finset.range N, indicatorConstLp 1 (hf k) (measure_ne_top μ₀ (f k)) x) t =
                ∑ k ∈ Finset.range N, (f k).indicator (fun _ ↦ x) t := by
            induction N with
            | zero =>
              filter_upwards [Lp.coeFn_zero X₀ 1 μ₀] with t ht
              simp only [Finset.range_zero, Finset.sum_empty]
              exact ht
            | succ M ih =>
              rw [Finset.sum_range_succ]
              filter_upwards [Lp.coeFn_add
                (∑ k ∈ Finset.range M, indicatorConstLp 1 (hf k) (measure_ne_top μ₀ (f k)) x)
                (indicatorConstLp 1 (hf M) (measure_ne_top μ₀ (f M)) x), ih,
                indicatorConstLp_coeFn (p := 1) (hs := hf M) (hμs := measure_ne_top μ₀ (f M))
                  (c := x)] with t hadd hM hlast
              rw [hadd, Pi.add_apply, hM, hlast, Finset.sum_range_succ]
          filter_upwards [Lp.coeFn_sub (indicatorConstLp 1 hU (measure_ne_top μ₀ _) x)
            (∑ k ∈ Finset.range N, indicatorConstLp 1 (hf k) (measure_ne_top μ₀ (f k)) x),
            indicatorConstLp_coeFn (p := 1) (hs := hU) (hμs := measure_ne_top μ₀ _) (c := x),
            hsum_fn,
            indicatorConstLp_coeFn (p := 1) (hs := hrem_meas N) (hμs := measure_ne_top μ₀ _)
              (c := x)] with t hsub hUt hsumt hremt
          rw [hsub, Pi.sub_apply, hUt, hsumt, hremt]
          by_cases htU : t ∈ ⋃ k, f k
          · obtain ⟨m, htm⟩ := mem_iUnion.mp htU
            have hnot_other (k : ℕ) (hkm : k ≠ m) : t ∉ f k :=
              fun htk ↦ Set.disjoint_left.mp (hdisj hkm) htk htm
            rw [indicator_of_mem htU]
            by_cases hmN : m < N
            · have hsum_x : ∑ k ∈ Finset.range N, (f k).indicator (fun _ ↦ x) t = x := by
                rw [Finset.sum_eq_single m
                  (fun k _ hkm ↦ indicator_of_notMem (hnot_other k hkm) _)
                  (fun hm_not ↦ absurd (Finset.mem_range.mpr hmN) hm_not),
                  indicator_of_mem htm]
              have ht_not_rem : t ∉ rem N := by
                intro ht_r
                obtain ⟨k, htk⟩ := mem_iUnion.mp ht_r
                exact hnot_other (k + N) (by omega) htk
              rw [hsum_x, indicator_of_notMem ht_not_rem, sub_self]
            · have hsum_0 : ∑ k ∈ Finset.range N, (f k).indicator (fun _ ↦ x) t = 0 :=
                Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem
                  (hnot_other k (by have := Finset.mem_range.mp hk; omega)) _
              have ht_rem : t ∈ rem N := mem_iUnion.mpr ⟨m - N, by
                rwa [Nat.sub_add_cancel (not_lt.mp hmN)]⟩
              rw [hsum_0, indicator_of_mem ht_rem, sub_zero]
          · have hnot (k : ℕ) : t ∉ f k := fun htk ↦ htU (mem_iUnion.mpr ⟨k, htk⟩)
            have ht_not_rem : t ∉ rem N := by
              intro ht_r
              obtain ⟨k, htk⟩ := mem_iUnion.mp ht_r
              exact hnot (k + N) htk
            simp [indicator_of_notMem htU, indicator_of_notMem (hnot _),
              indicator_of_notMem ht_not_rem]
        rw [norm_sub_rev, hsub_eq]
        have hnorm_rem : ‖indicatorConstLp 1 (hrem_meas N) (measure_ne_top μ₀ _) x‖ ≤
            ‖x‖ * μ₀.real (rem N) := by
          simpa using (norm_indicatorConstLp_le (p := 1) (hs := hrem_meas N)
            (hμs := measure_ne_top μ₀ (rem N)) (c := x))
        have hdisj_shift : Pairwise (Function.onFun Disjoint fun k ↦ f (k + N)) :=
          fun i j hij ↦ hdisj (by omega)
        have hrem_eq : μ₀.real (rem N) = ∑' k, μ₀.real (f (k + N)) := by
          have henn : μ₀ (rem N) = ∑' k, μ₀ (f (k + N)) :=
            measure_iUnion hdisj_shift fun k ↦ hf (k + N)
          simp only [measureReal_def, henn]
          exact ENNReal.tsum_toReal_eq fun k ↦ measure_ne_top μ₀ _
        exact hnorm_rem.trans_eq (by rw [hrem_eq])
      have hconv_val : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, valA (f k) (hf k))
          atTop (𝓝 (valA (⋃ k, f k) hU)) := by
        have hΛ_tend : Tendsto
            (fun N ↦ ∑ k ∈ Finset.range N, Λ (indicatorConstLp 1 (hf k) (measure_ne_top μ₀ _) x))
            atTop (𝓝 (Λ (indicatorConstLp 1 hU (measure_ne_top μ₀ _) x))) :=
          ((Λ.continuous.tendsto _).comp hconv_Lp).congr fun N ↦ map_sum Λ _ _
        have hμ_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ‖x‖ * μ₀.real (f k))
            atTop (𝓝 (‖x‖ * μ₀.real (⋃ k, f k))) := by
          rw [← hsum_μ.2, ← tsum_mul_left]
          exact (hsum_μ.1.mul_left ‖x‖).hasSum.tendsto_sum_nat
        simpa only [valA, Finset.sum_add_distrib] using hΛ_tend.add hμ_tend
      have hsumm_val : Summable (fun k ↦ valA (f k) (hf k)) :=
        ⟨valA (⋃ k, f k) hU, hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ hval_nonneg _ _) _ |>.mpr
          hconv_val⟩
      have htsum_val : ∑' k, valA (f k) (hf k) = valA (⋃ k, f k) hU :=
        tendsto_nhds_unique hsumm_val.hasSum.tendsto_sum_nat hconv_val
      rw [← htsum_val, ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hval_nonneg _ _) hsumm_val])
  have hν_apply {A : Set Ω} (hA : MeasurableSet A) : ν A = ENNReal.ofReal (valA A hA) :=
    Measure.ofMeasurable_apply A hA
  have hν_le : ν ≤ ENNReal.ofReal (2 * ‖x‖) • μ₀ := by
    refine Measure.le_iff.mpr fun A hA ↦ ?_
    rw [hν_apply hA, smul_apply, smul_eq_mul]
    calc ENNReal.ofReal (valA A hA)
        ≤ ENNReal.ofReal (2 * ‖x‖ * (μ₀ A).toReal) := ENNReal.ofReal_le_ofReal (hval_le A hA)
      _ = ENNReal.ofReal (2 * ‖x‖) * ENNReal.ofReal (μ₀ A).toReal :=
          ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (2 * ‖x‖) * μ₀ A := by
          rw [ENNReal.ofReal_toReal (measure_ne_top μ₀ A)]
  have hν_fin : IsFiniteMeasure ν :=
    ⟨lt_of_le_of_lt (hν_le Set.univ)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₀ _))⟩
  have hν_ac : ν ≪ μ₀ := Measure.absolutelyContinuous_of_le_smul hν_le
  let ρ : Ω → ℝ := fun t ↦ (ν.rnDeriv μ₀ t).toReal - ‖x‖
  have hρ_meas : Measurable ρ := (ν.measurable_rnDeriv μ₀).ennreal_toReal.sub measurable_const
  have hrn_le : ν.rnDeriv μ₀ ≤ᵐ[μ₀] fun _ ↦ ENNReal.ofReal (2 * ‖x‖) := by
    refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (ν.measurable_rnDeriv μ₀) fun A hA _ ↦ ?_
    have h1 : ∫⁻ t in A, ν.rnDeriv μ₀ t ∂μ₀ ≤ ν A := Measure.setLIntegral_rnDeriv_le A
    have h2 : ∫⁻ _ in A, ENNReal.ofReal (2 * ‖x‖) ∂μ₀ = ENNReal.ofReal (2 * ‖x‖) * μ₀ A := by
      simp
    rw [h2]; exact h1.trans (hν_le A)
  have hρ_bound : ∀ᵐ t ∂μ₀, |ρ t| ≤ ‖x‖ := by
    filter_upwards [hrn_le, Measure.rnDeriv_lt_top ν μ₀] with t hle hlt
    dsimp [ρ]
    have h0 : 0 ≤ (ν.rnDeriv μ₀ t).toReal := ENNReal.toReal_nonneg
    have h2 : (ν.rnDeriv μ₀ t).toReal ≤ 2 * ‖x‖ := by
      have := (ENNReal.toReal_le_toReal hlt.ne ENNReal.ofReal_ne_top).mpr hle
      rwa [ENNReal.toReal_ofReal (by positivity)] at this
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨ρ, hρ_meas, hρ_bound, fun A hA ↦ ?_⟩
  have hint_rn : IntegrableOn (fun t ↦ (ν.rnDeriv μ₀ t).toReal) A μ₀ :=
    Measure.integrableOn_toReal_rnDeriv (measure_ne_top ν A)
  have hint_const : IntegrableOn (fun _ : Ω ↦ ‖x‖) A μ₀ := integrableOn_const (measure_ne_top μ₀ A)
  dsimp [ρ]
  rw [integral_sub hint_rn hint_const, Measure.setIntegral_toReal_rnDeriv hν_ac A,
    setIntegral_const, smul_eq_mul, mul_comm (μ₀.real A) ‖x‖]
  have hreal_ν : ν.real A = valA A hA := by
    rw [measureReal_def, hν_apply hA, ENNReal.toReal_ofReal (hval_nonneg A hA)]
  rw [hreal_ν]; dsimp [valA]; ring

/-- Dunford–Pettis / Radon–Nikodym representation of `Λ : StrongDual ℝ (Lp X₀ 1 μ₀)` on a
separable Banach space `X₀` by a pointwise norm-1 functional family `φ : Ω → StrongDual ℝ X₀` with
scalarly measurable evaluations. -/
private lemma exists_dual_density_separable_L1 {X₀ Ω : Type*} [NormedAddCommGroup X₀]
    [NormedSpace ℝ X₀] [SeparableSpace X₀]
    [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    (hX₀_ne : Nonempty X₀) {Λ : StrongDual ℝ (Lp X₀ 1 μ₀)} (hΛ : ‖Λ‖ ≤ 1) :
    ∃ φ : Ω → StrongDual ℝ X₀, (∀ t, ‖φ t‖ ≤ 1) ∧
      (∀ x : X₀, Measurable (fun t ↦ φ t x)) ∧
      ∀ g : Lp X₀ 1 μ₀, Integrable (fun t ↦ φ t (g t)) μ₀ ∧ Λ g = ∫ t, φ t (g t) ∂μ₀ := by
  have := hX₀_ne
  obtain ⟨e, he_dense⟩ := exists_dense_seq X₀
  let qVec (v : ℕ →₀ ℚ) : X₀ := v.sum fun i q ↦ (q : ℝ) • e i
  have hqVec_zero : qVec 0 = 0 := by simp [qVec]
  have hqVec_add (v₁ v₂ : ℕ →₀ ℚ) : qVec (v₁ + v₂) = qVec v₁ + qVec v₂ :=
    Finsupp.sum_add_index' (fun _ ↦ by simp)
      (fun _ q₁ q₂ ↦ by push_cast; exact add_smul _ _ _)
  have hqVec_smul (q : ℚ) (v : ℕ →₀ ℚ) : qVec (q • v) = (q : ℝ) • qVec v := by
    dsimp [qVec]
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_smul]
  have hqVec_sub (v₁ v₂ : ℕ →₀ ℚ) : qVec (v₁ - v₂) = qVec v₁ - qVec v₂ := by
    have h1 := hqVec_add (v₁ - v₂) v₂
    rw [sub_add_cancel] at h1
    exact eq_sub_of_add_eq h1.symm
  have hqVec_dense : DenseRange qVec := fun x ↦ by
    refine closure_mono ?_ (he_dense x)
    rintro _ ⟨k, rfl⟩
    exact ⟨Finsupp.single k 1, by simp [qVec]⟩
  choose ρ hρ_meas hρ_bdd hρ_int using
    fun v : ℕ →₀ ℚ ↦ exists_rn_density_single_vec hΛ (qVec v)
  have hρ_int_v (v : ℕ →₀ ℚ) : Integrable (ρ v) μ₀ :=
    Integrable.of_bound (hρ_meas v).aestronglyMeasurable ‖qVec v‖ (hρ_bdd v)
  have hρ_add_ae (v₁ v₂ : ℕ →₀ ℚ) : ∀ᵐ t ∂μ₀, ρ (v₁ + v₂) t = ρ v₁ t + ρ v₂ t := by
    have hzero := ae_eq_zero_of_forall_setIntegral_eq_zero
      (h := fun t ↦ ρ (v₁ + v₂) t - (ρ v₁ t + ρ v₂ t))
      ((hρ_meas (v₁ + v₂)).sub ((hρ_meas v₁).add (hρ_meas v₂)))
      ((hρ_int_v (v₁ + v₂)).sub ((hρ_int_v v₁).add (hρ_int_v v₂))) fun A hA ↦ by
        have hint1 : IntegrableOn (fun t ↦ ρ (v₁ + v₂) t) A μ₀ := (hρ_int_v _).integrableOn
        have hint2 : IntegrableOn (fun t ↦ ρ v₁ t + ρ v₂ t) A μ₀ :=
          ((hρ_int_v v₁).add (hρ_int_v v₂)).integrableOn
        rw [integral_sub hint1 hint2,
          integral_add (hρ_int_v v₁).integrableOn (hρ_int_v v₂).integrableOn,
          hρ_int (v₁ + v₂) A hA, hρ_int v₁ A hA, hρ_int v₂ A hA, hqVec_add,
          ← indicatorConstLp_add, map_add, sub_self]
    filter_upwards [hzero] with t ht
    linarith [show ρ (v₁ + v₂) t - (ρ v₁ t + ρ v₂ t) = 0 from ht]
  have hρ_smul_ae (q : ℚ) (v : ℕ →₀ ℚ) : ∀ᵐ t ∂μ₀, ρ (q • v) t = (q : ℝ) * ρ v t := by
    have hzero := ae_eq_zero_of_forall_setIntegral_eq_zero
      (h := fun t ↦ ρ (q • v) t - (q : ℝ) * ρ v t)
      ((hρ_meas (q • v)).sub ((hρ_meas v).const_mul (q : ℝ)))
      ((hρ_int_v (q • v)).sub ((hρ_int_v v).const_mul (q : ℝ))) fun A hA ↦ by
        have hint1 : IntegrableOn (fun t ↦ ρ (q • v) t) A μ₀ := (hρ_int_v _).integrableOn
        have hint2 : IntegrableOn (fun t ↦ (q : ℝ) * ρ v t) A μ₀ :=
          ((hρ_int_v v).const_mul (q : ℝ)).integrableOn
        have hind_smul : indicatorConstLp 1 hA (measure_ne_top μ₀ A) ((q : ℝ) • qVec v) =
            (q : ℝ) • indicatorConstLp 1 hA (measure_ne_top μ₀ A) (qVec v) := by
          rw [Lp.ext_iff]
          filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hA)
              (hμs := measure_ne_top μ₀ A) (c := (q : ℝ) • qVec v),
            Lp.coeFn_smul (q : ℝ) (indicatorConstLp 1 hA (measure_ne_top μ₀ A) (qVec v)),
            indicatorConstLp_coeFn (p := 1) (hs := hA)
              (hμs := measure_ne_top μ₀ A) (c := qVec v)] with t h1 h2 h3
          rw [h1, h2, Pi.smul_apply, h3]
          by_cases htA : t ∈ A <;> simp [htA]
        rw [integral_sub hint1 hint2,
          integral_const_mul, hρ_int (q • v) A hA, hρ_int v A hA, hqVec_smul,
          hind_smul, map_smul, smul_eq_mul, sub_self]
    filter_upwards [hzero] with t ht
    linarith [show ρ (q • v) t - (q : ℝ) * ρ v t = 0 from ht]
  have hae_good : ∀ᵐ t ∂μ₀,
      (∀ v : ℕ →₀ ℚ, |ρ v t| ≤ ‖qVec v‖) ∧
      (∀ p : (ℕ →₀ ℚ) × (ℕ →₀ ℚ), ρ (p.1 + p.2) t = ρ p.1 t + ρ p.2 t) ∧
      (∀ p : ℚ × (ℕ →₀ ℚ), ρ (p.1 • p.2) t = (p.1 : ℝ) * ρ p.2 t) :=
    (ae_all_iff.mpr hρ_bdd).and
      ((ae_all_iff.mpr fun p : (ℕ →₀ ℚ) × (ℕ →₀ ℚ) ↦ hρ_add_ae p.1 p.2).and
        (ae_all_iff.mpr fun p : ℚ × (ℕ →₀ ℚ) ↦ hρ_smul_ae p.1 p.2))
  let Good : Set Ω := {t |
    (∀ v : ℕ →₀ ℚ, |ρ v t| ≤ ‖qVec v‖) ∧
    (∀ p : (ℕ →₀ ℚ) × (ℕ →₀ ℚ), ρ (p.1 + p.2) t = ρ p.1 t + ρ p.2 t) ∧
    (∀ p : ℚ × (ℕ →₀ ℚ), ρ (p.1 • p.2) t = (p.1 : ℝ) * ρ p.2 t)}
  let N_bad : Set Ω := toMeasurable μ₀ Goodᶜ
  have hN_meas : MeasurableSet N_bad := measurableSet_toMeasurable μ₀ Goodᶜ
  have hN_null : μ₀ N_bad = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hae_good
  have hgood_of_notMem {t : Ω} (ht : t ∉ N_bad) : t ∈ Good := by
    by_contra hnot; exact ht (subset_toMeasurable μ₀ Goodᶜ hnot)
  have hex_approx (x : X₀) (k : ℕ) : ∃ v : ℕ →₀ ℚ, ‖qVec v - x‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨v, hv⟩ := Metric.mem_closure_range_iff.mp
      (hqVec_dense.closure_eq.symm ▸ mem_univ x) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨v, by simpa [dist_eq_norm, norm_sub_rev] using hv⟩
  choose approxV happroxV using hex_approx
  have hρ_lip {t : Ω} (ht : t ∈ Good) (v₁ v₂ : ℕ →₀ ℚ) :
      |ρ v₁ t - ρ v₂ t| ≤ ‖qVec v₁ - qVec v₂‖ := by
    have hsub : ρ v₁ t - ρ v₂ t = ρ (v₁ - v₂) t := by
      have hadd := ht.2.1 (v₁ - v₂, v₂)
      simp only [sub_add_cancel] at hadd; linarith
    rw [hsub, ← hqVec_sub]; exact ht.1 (v₁ - v₂)
  have hcauchy_good {t : Ω} (ht : t ∈ Good) (x : X₀) :
      CauchySeq (fun k ↦ ρ (approxV x k) t) := by
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hm_lt : ‖qVec (approxV x m) - x‖ < ε / 2 :=
      (happroxV x m).trans ((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hm 1) |>.trans_lt hK)
    have hn_lt : ‖qVec (approxV x n) - x‖ < ε / 2 :=
      (happroxV x n).trans ((one_div_le_one_div (by positivity) (by positivity)).mpr
        (by exact_mod_cast Nat.add_le_add_right hn 1) |>.trans_lt hK)
    have htri : ‖qVec (approxV x m) - qVec (approxV x n)‖ ≤
        ‖qVec (approxV x m) - x‖ + ‖qVec (approxV x n) - x‖ := by
      simpa [sub_sub_sub_cancel_right] using
        norm_sub_le (qVec (approxV x m) - x) (qVec (approxV x n) - x)
    linarith [hρ_lip ht (approxV x m) (approxV x n)]
  let seqVal (x : X₀) (k : ℕ) (t : Ω) : ℝ := N_badᶜ.indicator (ρ (approxV x k)) t
  have hseq_tend (x : X₀) (t : Ω) :
      ∃ L : ℝ, Tendsto (fun k ↦ seqVal x k t) atTop (𝓝 L) := by
    by_cases ht : t ∈ N_bad
    · exact ⟨0, tendsto_const_nhds.congr fun k ↦ by simp [seqVal, ht]⟩
    · obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy_good (hgood_of_notMem ht) x)
      exact ⟨L, hL.congr fun k ↦ by simp [seqVal, ht]⟩
  let evalLim (t : Ω) (x : X₀) : ℝ := limUnder atTop (fun k ↦ seqVal x k t)
  have heval_tend (t : Ω) (x : X₀) :
      Tendsto (fun k ↦ seqVal x k t) atTop (𝓝 (evalLim t x)) := by
    obtain ⟨L, hL⟩ := hseq_tend x t
    rwa [show evalLim t x = L from hL.limUnder_eq]
  have heval_bad {t : Ω} (ht : t ∈ N_bad) (x : X₀) : evalLim t x = 0 := by
    refine tendsto_nhds_unique (heval_tend t x) ?_
    exact tendsto_const_nhds.congr fun k ↦ by simp [seqVal, ht]
  have heval_any_seq {t : Ω} (ht : t ∉ N_bad) {x : X₀} {v : ℕ → ℕ →₀ ℚ}
      (hv : Tendsto (fun k ↦ qVec (v k)) atTop (𝓝 x)) :
      Tendsto (fun k ↦ ρ (v k) t) atTop (𝓝 (evalLim t x)) := by
    have hdiff : Tendsto (fun k ↦ ρ (v k) t - seqVal x k t) atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero (g := fun k ↦ ‖qVec (v k) - qVec (approxV x k)‖)
          (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_)
      · simp only [seqVal, mem_compl_iff, ht, not_false_eq_true, indicator_of_mem, Real.norm_eq_abs]
        exact hρ_lip (hgood_of_notMem ht) (v k) (approxV x k)
      · have hax : Tendsto (fun k ↦ qVec (approxV x k)) atTop (𝓝 x) :=
          tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ (happroxV x k).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        simpa using (hv.sub hax).norm
    simpa using hdiff.add (heval_tend t x)
  have heval_bound (t : Ω) (x : X₀) : |evalLim t x| ≤ ‖x‖ := by
    by_cases ht : t ∈ N_bad
    · simp [heval_bad ht x]
    · have hax : Tendsto (fun k ↦ ‖qVec (approxV x k)‖) atTop (𝓝 ‖x‖) :=
        (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ (happroxV x k).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))).norm
      exact le_of_tendsto_of_tendsto' (heval_tend t x).abs hax fun k ↦ by
        simp only [seqVal, mem_compl_iff, ht, not_false_eq_true, indicator_of_mem]
        exact (hgood_of_notMem ht).1 (approxV x k)
  have heval_add (t : Ω) (x y : X₀) : evalLim t (x + y) = evalLim t x + evalLim t y := by
    by_cases ht : t ∈ N_bad
    · simp [heval_bad ht]
    · have hxy_conv : Tendsto (fun k ↦ qVec (approxV x k + approxV y k)) atTop (𝓝 (x + y)) := by
        simp only [hqVec_add]
        exact (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ (happroxV x k).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))).add
          (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
            (fun k ↦ (happroxV y k).le) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
      have h1 := heval_any_seq ht hxy_conv
      have h2 : (fun k ↦ ρ (approxV x k + approxV y k) t) =
          fun k ↦ seqVal x k t + seqVal y k t := by
        ext k; simp only [seqVal, mem_compl_iff, ht, not_false_eq_true, indicator_of_mem]
        exact (hgood_of_notMem ht).2.1 (approxV x k, approxV y k)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 ((heval_tend t x).add (heval_tend t y))
  have heval_smul (t : Ω) (c : ℝ) (x : X₀) : evalLim t (c • x) = c * evalLim t x := by
    by_cases ht : t ∈ N_bad
    · simp [heval_bad ht]
    · obtain ⟨qSeq, hqSeq⟩ : ∃ qSeq : ℕ → ℚ, Tendsto (fun k ↦ (qSeq k : ℝ)) atTop (𝓝 c) := by
        have hrat : DenseRange ((↑) : ℚ → ℝ) := Rat.denseRange_cast
        choose qSeq hqSeq using fun k : ℕ ↦ Metric.mem_closure_range_iff.mp
          (hrat.closure_eq.symm ▸ mem_univ c) (1 / ((k : ℝ) + 1)) (by positivity)
        refine ⟨qSeq, tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun k ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))⟩
        simpa [dist_eq_norm, norm_sub_rev] using (hqSeq k).le
      have hcx_conv : Tendsto (fun k ↦ qVec (qSeq k • approxV x k)) atTop (𝓝 (c • x)) := by
        simp only [hqVec_smul]
        exact hqSeq.smul (tendsto_iff_norm_sub_tendsto_zero.mpr
          (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (happroxV x k).le)
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))
      have h1 := heval_any_seq ht hcx_conv
      have h2 : (fun k ↦ ρ (qSeq k • approxV x k) t) =
          fun k ↦ (qSeq k : ℝ) * seqVal x k t := by
        ext k; simp only [seqVal, mem_compl_iff, ht, not_false_eq_true, indicator_of_mem]
        exact (hgood_of_notMem ht).2.2 (qSeq k, approxV x k)
      rw [h2] at h1
      exact tendsto_nhds_unique h1 (hqSeq.mul (heval_tend t x))
  let φ (t : Ω) : StrongDual ℝ X₀ := LinearMap.mkContinuous
    { toFun := evalLim t
      map_add' := heval_add t
      map_smul' := fun c x ↦ by simp [heval_smul t c x] }
    1 (fun x ↦ by rw [one_mul, Real.norm_eq_abs]; exact heval_bound t x)
  have hφ_norm (t : Ω) : ‖φ t‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _
  have hφ_meas (x : X₀) : Measurable (fun t ↦ φ t x) :=
    measurable_of_tendsto_metrizable (fun k ↦ (hρ_meas (approxV x k)).indicator hN_meas.compl)
      (tendsto_pi_nhds.mpr fun t ↦ heval_tend t x)
  have hφ_ind (x : X₀) (A : Set Ω) (hA : MeasurableSet A) :
      ∫ t in A, φ t x ∂μ₀ = Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x) := by
    have hseq_int : Tendsto (fun k ↦ ∫ t in A, ρ (approxV x k) t ∂μ₀) atTop
        (𝓝 (∫ t in A, φ t x ∂μ₀)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖x‖ + 1)
        (fun k ↦ (hρ_meas (approxV x k)).aestronglyMeasurable)
        (integrableOn_const (measure_ne_top μ₀ A)) (fun k ↦ ?_) ?_
      · refine ae_restrict_of_ae ?_
        filter_upwards [hρ_bdd (approxV x k)] with t ht
        rw [Real.norm_eq_abs]
        have h1 : ‖qVec (approxV x k)‖ ≤ ‖x‖ + 1 := by
          have hk := happroxV x k
          have hle1 : 1 / ((k : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
          linarith [norm_sub_norm_le (qVec (approxV x k)) x]
        exact ht.trans h1
      · refine ae_restrict_of_ae ?_
        have hae_notN : ∀ᵐ t ∂μ₀, t ∉ N_bad := ae_iff.mpr (by simpa using hN_null)
        filter_upwards [hae_notN] with t ht
        exact (heval_tend t x).congr fun k ↦ by simp [seqVal, ht]
    have hΛ_tend : Tendsto
        (fun k ↦ Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) (qVec (approxV x k))))
        atTop (𝓝 (Λ (indicatorConstLp 1 hA (measure_ne_top μ₀ A) x))) := by
      refine (Λ.continuous.tendsto _).comp (tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (μ₀.real A))))
      rw [indicatorConstLp_sub]
      have hle : ‖indicatorConstLp 1 hA (measure_ne_top μ₀ A) (qVec (approxV x k) - x)‖ ≤
          ‖qVec (approxV x k) - x‖ * μ₀.real A := by
        simpa using (norm_indicatorConstLp_le (p := 1) (hs := hA)
          (hμs := measure_ne_top μ₀ A) (c := qVec (approxV x k) - x))
      exact hle.trans (by
        rw [← one_div]
        exact mul_le_mul_of_nonneg_right (happroxV x k).le measureReal_nonneg)
    exact tendsto_nhds_unique hseq_int (hΛ_tend.congr fun k ↦ (hρ_int (approxV x k) A hA).symm)
  have hs_memLp (s : SimpleFunc Ω X₀) : MemLp s 1 μ₀ :=
    SimpleFunc.memLp_of_finite_measure_preimage 1 fun _ _ ↦ measure_lt_top μ₀ _
  have hφ_simple (s : SimpleFunc Ω X₀) :
      Integrable (fun t ↦ φ t (s t)) μ₀ ∧
        Λ ((hs_memLp s).toLp s) = ∫ t, φ t (s t) ∂μ₀ := by
    have hmeas_s : Measurable (fun t ↦ φ t (s t)) := by
      have heq : (fun t ↦ φ t (s t)) =
          fun t ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun ω ↦ φ ω y) t := by
        ext t
        rw [Finset.sum_eq_single (s t)
          (fun y _ hne ↦ indicator_of_notMem (by simp [hne.symm]) _)
          (fun hnot ↦ absurd (SimpleFunc.mem_range_self s t) hnot),
          indicator_of_mem (mem_preimage.mpr rfl)]
      rw [heq]
      exact Finset.measurable_sum s.range fun y _ ↦ (hφ_meas y).indicator (s.measurableSet_fiber y)
    have hbdd_s : ∃ C_s : ℝ, ∀ t, |φ t (s t)| ≤ C_s := by
      refine ⟨∑ y ∈ s.range, ‖y‖, fun t ↦ ?_⟩
      have h1 : |φ t (s t)| ≤ ‖s t‖ :=
        ((φ t).le_opNorm (s t)).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm t))
      exact h1.trans (Finset.single_le_sum (fun y _ ↦ norm_nonneg y)
        (SimpleFunc.mem_range_self s t))
    obtain ⟨C_s, hC_s⟩ := hbdd_s
    have hint_s : Integrable (fun t ↦ φ t (s t)) μ₀ :=
      Integrable.of_bound hmeas_s.aestronglyMeasurable C_s
        (Eventually.of_forall fun t ↦ by rw [Real.norm_eq_abs]; exact hC_s t)
    refine ⟨hint_s, ?_⟩
    have hLp_decomp : (hs_memLp s).toLp s =
        ∑ y ∈ s.range, indicatorConstLp 1 (s.measurableSet_fiber y) (measure_ne_top μ₀ _) y := by
      rw [Lp.ext_iff]
      have hsum_ae : ∀ᵐ t ∂μ₀,
          (∑ y ∈ s.range,
            indicatorConstLp 1 (s.measurableSet_fiber y) (measure_ne_top μ₀ _) y) t =
          ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun _ ↦ y) t := by
        classical
        induction s.range using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero X₀ 1 μ₀] with t ht
          simp only [Finset.sum_empty]
          exact ht
        | @insert z F hz ih =>
          rw [Finset.sum_insert hz]
          filter_upwards [Lp.coeFn_add
              (indicatorConstLp 1 (s.measurableSet_fiber z) (measure_ne_top μ₀ _) z)
              (∑ y ∈ F, indicatorConstLp 1 (s.measurableSet_fiber y) (measure_ne_top μ₀ _) y),
            indicatorConstLp_coeFn (p := 1) (hs := s.measurableSet_fiber z)
              (hμs := measure_ne_top μ₀ _) (c := z), ih] with t hadd hzt hFt
          rw [hadd, Pi.add_apply, hzt, hFt, Finset.sum_insert hz]
      filter_upwards [(hs_memLp s).coeFn_toLp, hsum_ae] with t hst hsumt
      rw [hst, hsumt, Finset.sum_eq_single (s t)
        (fun y _ hne ↦ indicator_of_notMem (by simp [hne.symm]) _)
        (fun hnot ↦ absurd (SimpleFunc.mem_range_self s t) hnot),
        indicator_of_mem (mem_preimage.mpr rfl)]
    have hfun_decomp : (fun t ↦ φ t (s t)) =
        fun t ↦ ∑ y ∈ s.range, (s ⁻¹' {y}).indicator (fun ω ↦ φ ω y) t := by
      ext t
      rw [Finset.sum_eq_single (s t)
        (fun y _ hne ↦ indicator_of_notMem (by simp [hne.symm]) _)
        (fun hnot ↦ absurd (SimpleFunc.mem_range_self s t) hnot),
        indicator_of_mem (mem_preimage.mpr rfl)]
    rw [hLp_decomp, map_sum, hfun_decomp,
      integral_finsetSum s.range fun y _ ↦
        (Integrable.of_bound (hφ_meas y).aestronglyMeasurable ‖y‖
          (Eventually.of_forall fun t ↦ by
            rw [Real.norm_eq_abs]
            exact ((φ t).le_opNorm y).trans
              (mul_le_of_le_one_left (norm_nonneg y) (hφ_norm t)))).indicator
          (s.measurableSet_fiber y)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [integral_indicator (s.measurableSet_fiber y), hφ_ind y _ (s.measurableSet_fiber y)]
  refine ⟨φ, hφ_norm, hφ_meas, fun g ↦ ?_⟩
  borelize X₀
  let fn : Ω → X₀ := (Lp.aestronglyMeasurable g).mk g
  have hfn_meas : Measurable fn := (Lp.aestronglyMeasurable g).measurable_mk
  have hfn_ae : g =ᵐ[μ₀] fn := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hfn_memLp : MemLp fn 1 μ₀ := (Lp.memLp g).ae_eq hfn_ae
  let sSeq (n : ℕ) : SimpleFunc Ω X₀ := SimpleFunc.approxOn fn hfn_meas univ 0 (mem_univ 0) n
  have hs_Lp : Tendsto (fun n ↦ (hs_memLp (sSeq n)).toLp (sSeq n)) atTop (𝓝 g) := by
    have h1 := SimpleFunc.tendsto_approxOn_Lp_eLpNorm hfn_meas (mem_univ (0 : X₀))
      (by simp : (1 : ℝ≥0∞) ≠ ∞) (Eventually.of_forall fun _ ↦ subset_closure (mem_univ _))
      (by simpa using hfn_memLp.eLpNorm_lt_top)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq (n : ℕ) :
        ‖(hs_memLp (sSeq n)).toLp (sSeq n) - g‖ =
          (eLpNorm (⇑(sSeq n) - fn) 1 μ₀).toReal := by
      rw [Lp.norm_def]
      congr 1
      refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hs_memLp (sSeq n)).toLp (sSeq n)) g,
        (hs_memLp (sSeq n)).coeFn_toLp, hfn_ae] with t hsub hst hgt
      rw [hsub, Pi.sub_apply, hst, hgt, Pi.sub_apply]
    simpa only [hnorm_eq, ENNReal.toReal_zero, Function.comp_def, sSeq] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
  obtain ⟨ψ_idx, _, hae_s⟩ := (tendstoInMeasure_of_tendsto_Lp hs_Lp).exists_seq_tendsto_ae
  have hae_s' : ∀ᵐ t ∂μ₀, Tendsto (fun k ↦ sSeq (ψ_idx k) t) atTop (𝓝 (g t)) := by
    filter_upwards [hae_s, ae_all_iff.mpr fun k ↦
      (hs_memLp (sSeq (ψ_idx k))).coeFn_toLp] with t hlim hcoe
    exact hlim.congr fun k ↦ hcoe k
  have hmeas_φg : AEStronglyMeasurable (fun t ↦ φ t (g t)) μ₀ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (hφ_simple (sSeq (ψ_idx k))).1.aestronglyMeasurable)
      (hae_s'.mono fun t ht ↦ ((φ t).continuous.tendsto (g t)).comp ht)
  have hint_φg : Integrable (fun t ↦ φ t (g t)) μ₀ :=
    ((Lp.memLp g).integrable le_rfl).norm.mono' hmeas_φg
      (Eventually.of_forall fun t ↦ by
        rw [Real.norm_eq_abs]
        exact ((φ t).le_opNorm (g t)).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm t)))
  refine ⟨hint_φg, ?_⟩
  have hint_tend : Tendsto (fun n ↦ ∫ t, φ t (sSeq n t) ∂μ₀) atTop (𝓝 (∫ t, φ t (g t) ∂μ₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs_Lp)
    rw [← integral_sub (hφ_simple (sSeq n)).1 hint_φg, Real.norm_eq_abs]
    have hdiff_le : ∀ᵐ t ∂μ₀,
        |φ t (sSeq n t) - φ t (g t)| ≤
          ‖((hs_memLp (sSeq n)).toLp (sSeq n) - g) t‖ := by
      filter_upwards [Lp.coeFn_sub ((hs_memLp (sSeq n)).toLp (sSeq n)) g,
        (hs_memLp (sSeq n)).coeFn_toLp] with t hsub hst
      rw [hsub, Pi.sub_apply, hst, ← map_sub]
      exact ((φ t).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hφ_norm t))
    have hint_norm : Integrable
        (fun t ↦ ‖((hs_memLp (sSeq n)).toLp (sSeq n) - g) t‖) μ₀ :=
      (Lp.memLp ((hs_memLp (sSeq n)).toLp (sSeq n) - g)).integrable le_rfl |>.norm
    calc |∫ t, (φ t (sSeq n t) - φ t (g t)) ∂μ₀|
        ≤ ∫ t, |φ t (sSeq n t) - φ t (g t)| ∂μ₀ := abs_integral_le_integral_abs
      _ ≤ ∫ t, ‖((hs_memLp (sSeq n)).toLp (sSeq n) - g) t‖ ∂μ₀ :=
          integral_mono_ae ((hφ_simple (sSeq n)).1.sub hint_φg).abs hint_norm hdiff_le
      _ = ‖(hs_memLp (sSeq n)).toLp (sSeq n) - g‖ := by
          have h := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (1 : ℝ≥0∞) ≠ 0)
            (by simp : (1 : ℝ≥0∞) ≠ ∞) ((hs_memLp (sSeq n)).toLp (sSeq n) - g)
          simpa using h
  have hΛ_tend : Tendsto (fun n ↦ Λ ((hs_memLp (sSeq n)).toLp (sSeq n)))
      atTop (𝓝 (Λ g)) := (Λ.continuous.tendsto g).comp hs_Lp
  exact tendsto_nhds_unique hΛ_tend (hint_tend.congr fun n ↦ ((hφ_simple (sSeq n)).2).symm)

/-- Every continuous linear functional on `Lp X₀ 1 μ₀` attains its supremum on
`bochnerLpSubset μ₀ 1 C₀` when `X₀` is a separable Banach space, `μ₀` is finite, and `C₀ ⊆ X₀` is
nonempty, convex, and weakly compact. -/
private lemma exists_bochnerLpSubset_one_max_strongDual
    {X₀ Ω : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [SeparableSpace X₀] [MeasurableSpace Ω] {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {C₀ : Set X₀} (hC₀_ne : C₀.Nonempty) (hC₀_comp : IsCompact (toWeakSpace ℝ X₀ '' C₀))
    (Λ : StrongDual ℝ (Lp X₀ 1 μ₀)) :
    ∃ g₀ ∈ bochnerLpSubset μ₀ 1 C₀, ∀ g ∈ bochnerLpSubset μ₀ 1 C₀, Λ g ≤ Λ g₀ := by
  by_cases hΛ0 : ‖Λ‖ = 0
  · obtain ⟨g₀, hg₀⟩ := nonempty_bochnerLpSubset (μ := μ₀) (p := 1) hC₀_ne
    have hzero : Λ = 0 := norm_eq_zero.mp hΛ0
    exact ⟨g₀, hg₀, fun g _ ↦ by simp [hzero]⟩
  have hΛ_pos : 0 < ‖Λ‖ := norm_pos_iff.mpr (norm_ne_zero_iff.mp hΛ0)
  let Λ₁ : StrongDual ℝ (Lp X₀ 1 μ₀) := ‖Λ‖⁻¹ • Λ
  have hΛ₁_norm : ‖Λ₁‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hΛ_pos.le), inv_mul_cancel₀ hΛ_pos.ne']
  obtain ⟨φ, hφ_norm, hφ_meas, hφ_rep⟩ :=
    exists_dual_density_separable_L1 hC₀_ne.nonempty hΛ₁_norm
  -- Equip `Kw = toWeakSpace ℝ X₀ '' C₀` with its Borel Polish structure
  let Kw := toWeakSpace ℝ X₀ '' C₀
  have hKw_comp : CompactSpace Kw := isCompact_iff_compactSpace.mp hC₀_comp
  obtain ⟨f_sep, hf_sep_norm, hf_sep_inj⟩ :=
    TauCeti.exists_seq_dual_injOn_of_isSeparable ℝ
      (TopologicalSpace.IsSeparable.of_separableSpace (univ : Set X₀))
  let embKw : Kw → (ℕ → ℝ) := fun w n ↦ f_sep n ((toWeakSpace ℝ X₀).symm w.1)
  have hemb_cont : Continuous embKw := continuous_pi fun n ↦
    (WeakBilin.eval_continuous (topDualPairing ℝ X₀).flip (f_sep n)).comp continuous_subtype_val
  have hemb_inj : Function.Injective embKw := by
    rintro ⟨_, x, hx, rfl⟩ ⟨_, y, hy, rfl⟩ heq
    refine Subtype.ext (congrArg (toWeakSpace ℝ X₀) ?_)
    exact hf_sep_inj (mem_univ x) (mem_univ y)
      (funext fun n ↦ by simpa [embKw] using congrFun heq n)
  have hemb_closed : Topology.IsClosedEmbedding embKw := hemb_cont.isClosedEmbedding hemb_inj
  have hKw_polish : PolishSpace Kw := hemb_closed.polishSpace
  let : MeasurableSpace Kw := borel Kw
  have : BorelSpace Kw := ⟨rfl⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable Kw
  obtain ⟨M_C₀, hM_C₀⟩ := isBounded_iff_forall_norm_le.mp
    (by
      have := hC₀_comp.isBounded_toWeakSpace_preimage
      rwa [Set.preimage_image_eq _ (toWeakSpace ℝ X₀).injective] at this)
  obtain ⟨cDense, hcDense_sub, hcDense_cnt, hcDense_cl⟩ :=
    (TopologicalSpace.IsSeparable.of_separableSpace C₀).exists_countable_dense_subset
  obtain ⟨cSeq, hcSeq_range⟩ := hcDense_cnt.exists_eq_range (by
    rcases cDense.eq_empty_or_nonempty with rfl | hne
    · exfalso
      obtain ⟨x₀, hx₀⟩ := hC₀_ne
      exact notMem_empty x₀ (by simpa using hcDense_cl hx₀)
    · exact hne)
  have hcSeq_mem (k : ℕ) : cSeq k ∈ C₀ := hcDense_sub (hcSeq_range ▸ mem_range_self k)
  let wSeq (k : ℕ) : Kw := ⟨toWeakSpace ℝ X₀ (cSeq k), mem_image_of_mem _ (hcSeq_mem k)⟩
  have hwSeq_dense : DenseRange wSeq := by
    rw [denseRange_iff_closure_range]
    ext ⟨w, x, hxC₀, rfl⟩
    simp only [mem_univ, iff_true]
    rw [_root_.mem_closure_iff]
    intro U hU hxU
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU
    have hxV_pre : x ∈ (toWeakSpaceCLM ℝ X₀) ⁻¹' V := hxU
    obtain ⟨y, hy_in⟩ := _root_.mem_closure_iff.mp (hcDense_cl hxC₀) ((toWeakSpaceCLM ℝ X₀) ⁻¹' V)
      (hV_open.preimage (toWeakSpaceCLM ℝ X₀).continuous) hxV_pre
    obtain ⟨k, rfl⟩ : y ∈ range cSeq := hcSeq_range ▸ hy_in.2
    exact ⟨wSeq k, hy_in.1, mem_range_self k⟩
  let ψ (t : Ω) (w : Kw) : ℝ := φ t ((toWeakSpace ℝ X₀).symm w.1)
  have hψ_cont (t : Ω) : Continuous (ψ t) :=
    (WeakBilin.eval_continuous (topDualPairing ℝ X₀).flip (φ t)).comp continuous_subtype_val
  have hψ_bdd (t : Ω) (w : Kw) : |ψ t w| ≤ max M_C₀ 0 := by
    rcases w with ⟨_, x, hxC₀, rfl⟩
    dsimp [ψ]
    rw [LinearEquiv.symm_apply_apply]
    exact ((φ t).le_opNorm x).trans
      ((mul_le_of_le_one_left (norm_nonneg x) (hφ_norm t)).trans
        ((hM_C₀ x hxC₀).trans (le_max_left _ _)))
  let mFun (t : Ω) : ℝ := ⨆ k : ℕ, ψ t (wSeq k)
  have hmFun_meas : Measurable mFun := Measurable.iSup fun k ↦ by
    simpa [ψ, wSeq] using hφ_meas (cSeq k)
  have hmFun_ge (t : Ω) (w : Kw) : ψ t w ≤ mFun t := by
    have hbdd_w : BddAbove (range fun k ↦ ψ t (wSeq k)) :=
      ⟨max M_C₀ 0, by rintro _ ⟨k, rfl⟩; exact (le_abs_self _).trans (hψ_bdd t (wSeq k))⟩
    have hcl : ψ t w ∈ closure (range fun k ↦ ψ t (wSeq k)) := by
      have himg : ψ t w ∈ ψ t '' closure (range wSeq) := by
        rw [hwSeq_dense.closure_eq]; exact ⟨w, mem_univ w, rfl⟩
      have hsub := image_closure_subset_closure_image (hψ_cont t) himg
      rwa [← range_comp] at hsub
    exact isClosed_Iic.closure_subset_iff.mpr
      (range_subset_iff.mpr fun k ↦ le_ciSup hbdd_w k) hcl
  let Φ_sel (t : Ω) : Set Kw := {w : Kw | ψ t w = mFun t}
  have hΦ_ne (t : Ω) : (Φ_sel t).Nonempty := by
    have : Nonempty Kw := ⟨wSeq 0⟩
    obtain ⟨w₀, _, hw₀_max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty (hψ_cont t).continuousOn
    refine ⟨w₀, le_antisymm (hmFun_ge t w₀) ?_⟩
    exact ciSup_le fun k ↦ hw₀_max (mem_univ (wSeq k))
  have hΦ_closed (t : Ω) : IsClosed (Φ_sel t) :=
    isClosed_eq (hψ_cont t) continuous_const
  have hΦ_effros : IsEffrosMeasurable Φ_sel := by
    have : Nonempty Kw := ⟨wSeq 0⟩
    obtain ⟨wDense, hwDense⟩ := exists_dense_seq Kw
    intro U hU
    let K_mk (m k : ℕ) : Set Kw := closure (Metric.ball (wDense m) ((2 : ℝ)⁻¹ ^ k))
    have hU_eq : U = ⋃ (m : ℕ) (k : ℕ) (_ : K_mk m k ⊆ U), K_mk m k := by
      refine Subset.antisymm (fun z hzU ↦ ?_)
        (iUnion₂_subset fun m k ↦ iUnion_subset fun hsub ↦ hsub)
      obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hU z hzU
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 3)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp
        (hwDense.closure_eq.symm ▸ mem_univ z) ((2 : ℝ)⁻¹ ^ k) (by positivity)
      have hK_sub : K_mk m k ⊆ U := by
        refine (closure_ball_subset_closedBall.trans fun y hy ↦ hball_sub ?_)
        rw [mem_closedBall] at hy; rw [mem_ball]
        have h1 : dist z (wDense m) < (2 : ℝ)⁻¹ ^ k := hm
        have htri := dist_triangle y (wDense m) z
        rw [dist_comm z (wDense m)] at h1; linarith
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hK_sub,
        subset_closure (by rwa [mem_ball])⟩⟩⟩
    have hpre_eq : SetValuedMap.preimage Φ_sel U =
        ⋃ (m : ℕ) (k : ℕ) (_ : K_mk m k ⊆ U), SetValuedMap.preimage Φ_sel (K_mk m k) := by
      ext t
      simp only [SetValuedMap.mem_preimage_iff, mem_iUnion]
      constructor
      · rintro ⟨z, hzΦ, hzU⟩
        rw [hU_eq] at hzU
        simp only [mem_iUnion] at hzU
        obtain ⟨m, k, hsub, hzK⟩ := hzU
        exact ⟨m, k, hsub, z, hzΦ, hzK⟩
      · rintro ⟨m, k, hsub, z, hzΦ, hzK⟩
        exact ⟨z, hzΦ, hsub hzK⟩
    rw [hpre_eq]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun k ↦ ?_
    by_cases hsub : K_mk m k ⊆ U
    · simp only [hsub, iUnion_true]
      let B_open : Set Kw := Metric.ball (wDense m) ((2 : ℝ)⁻¹ ^ k)
      let Idx := {j : ℕ // wSeq j ∈ B_open}
      have hB_ne : B_open.Nonempty := ⟨wDense m, Metric.mem_ball_self (by positivity)⟩
      have hIdx_ne : Nonempty Idx := by
        obtain ⟨_, hjB, j, rfl⟩ := hwSeq_dense.inter_open_nonempty B_open isOpen_ball hB_ne
        exact ⟨⟨j, hjB⟩⟩
      let supK (t : Ω) : ℝ := ⨆ i : Idx, ψ t (wSeq i.1)
      have hsupK_meas : Measurable supK := Measurable.iSup fun i ↦ by
        simpa [ψ, wSeq] using hφ_meas (cSeq i.1)
      have hK_dense : closure (range fun i : Idx ↦ wSeq i.1) = K_mk m k := by
        refine Subset.antisymm ((isClosed_closure).closure_subset_iff.mpr
          (range_subset_iff.mpr fun i ↦ subset_closure i.2)) (fun z hzK ↦ ?_)
        rw [Metric.mem_closure_iff] at hzK ⊢
        intro δ hδ
        obtain ⟨y, hyB, hzy⟩ := hzK (δ / 2) (half_pos hδ)
        obtain ⟨r_b, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_ball y hyB
        let η := min (δ / 2) r_b
        have hη_pos : 0 < η := lt_min (half_pos hδ) hr_pos
        obtain ⟨_, hj_ball, j, rfl⟩ := hwSeq_dense.inter_open_nonempty (Metric.ball y η)
          isOpen_ball ⟨y, Metric.mem_ball_self hη_pos⟩
        have hj_in_y : wSeq j ∈ Metric.ball y η := hj_ball
        have hjB : wSeq j ∈ B_open :=
          hr_sub (Metric.ball_subset_ball (min_le_right _ _) hj_in_y)
        refine ⟨wSeq j, ⟨⟨j, hjB⟩, rfl⟩, ?_⟩
        have h1 : dist (wSeq j) y < δ / 2 := lt_of_lt_of_le hj_in_y (min_le_left _ _)
        have htri := dist_triangle z y (wSeq j)
        rw [dist_comm (wSeq j) y] at h1; linarith
      have hpre_K_eq : SetValuedMap.preimage Φ_sel (K_mk m k) = {t : Ω | supK t = mFun t} := by
        ext t
        simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq]
        have hbdd_idx : BddAbove (range fun i : Idx ↦ ψ t (wSeq i.1)) :=
          ⟨max M_C₀ 0, by rintro _ ⟨i, rfl⟩; exact (le_abs_self _).trans (hψ_bdd t (wSeq i.1))⟩
        have hle_supK (z : Kw) (hz : z ∈ K_mk m k) : ψ t z ≤ supK t := by
          have himg : ψ t z ∈ ψ t '' closure (range fun i : Idx ↦ wSeq i.1) := by
            rw [hK_dense]; exact ⟨z, hz, rfl⟩
          have hsub_cl := image_closure_subset_closure_image (hψ_cont t) himg
          rw [← range_comp] at hsub_cl
          exact isClosed_Iic.closure_subset_iff.mpr
            (range_subset_iff.mpr fun i ↦ le_ciSup hbdd_idx i) hsub_cl
        constructor
        · rintro ⟨z, hzΦ, hzK⟩
          exact le_antisymm (ciSup_le fun i ↦ hmFun_ge t _) (hzΦ ▸ hle_supK z hzK)
        · intro heq
          obtain ⟨z, hzK, hz_max⟩ := (isClosed_closure.isCompact).exists_isMaxOn
            (hB_ne.mono subset_closure) (hψ_cont t).continuousOn
          refine ⟨z, le_antisymm (hmFun_ge t z) ?_, hzK⟩
          rw [← heq]
          exact ciSup_le fun i ↦ hz_max (subset_closure i.2)
      rw [hpre_K_eq]
      exact measurableSet_eq_fun hsupK_meas hmFun_meas
    · simp only [hsub, iUnion_false, MeasurableSet.empty]
  obtain ⟨wStar, hwStar_meas, hwStar_mem⟩ :=
    exists_everywhereMeasurableSelection_of_isEffrosMeasurable hΦ_ne hΦ_closed hΦ_effros
  let gStar (t : Ω) : X₀ := (toWeakSpace ℝ X₀).symm (wStar t).1
  have hgStar_mem (t : Ω) : gStar t ∈ C₀ := by
    obtain ⟨x, hxC₀, hx_eq⟩ := (wStar t).2
    simpa [gStar, ← hx_eq] using hxC₀
  have hgStar_max (t : Ω) (x : X₀) (hx : x ∈ C₀) : φ t x ≤ φ t (gStar t) := by
    have h1 : φ t (gStar t) = mFun t := hwStar_mem t
    rw [h1]
    simpa [ψ] using hmFun_ge t ⟨toWeakSpace ℝ X₀ x, mem_image_of_mem _ hx⟩
  -- Norm-Borel measurability of `gStar : Ω → X₀` via countable norming functionals
  let : MeasurableSpace X₀ := borel X₀
  have : BorelSpace X₀ := ⟨rfl⟩
  have hgStar_meas : Measurable gStar := by
    obtain ⟨dX, hdX⟩ := exists_dense_seq X₀
    choose ℓ hℓ_norm hℓ_apply using fun n : ℕ ↦ exists_dual_vector'' ℝ (dX n)
    have hnorm_le_iff (z : X₀) {r : ℝ} (hr : 0 ≤ r) : ‖z‖ ≤ r ↔ ∀ n : ℕ, |ℓ n z| ≤ r := by
      refine ⟨fun hz n ↦ (((ℓ n).le_opNorm z).trans
        (mul_le_of_le_one_left (norm_nonneg z) (hℓ_norm n))).trans hz, fun hall ↦ ?_⟩
      by_contra! hgt
      let ε := (‖z‖ - r) / 3
      have hε : 0 < ε := by dsimp [ε]; linarith
      obtain ⟨n, hn⟩ := Metric.mem_closure_range_iff.mp
        (hdX.closure_eq.symm ▸ mem_univ z) ε hε
      rw [dist_eq_norm] at hn
      have hdX_ge : ‖z‖ - ε < ‖dX n‖ := by linarith [norm_sub_norm_le z (dX n)]
      have hdiff_le : |ℓ n (dX n) - ℓ n z| ≤ ε := by
        rw [← map_sub]
        exact (((ℓ n).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hℓ_norm n))).trans
          (by simpa [norm_sub_rev] using hn.le)
      have hℓn_eq : ℓ n (dX n) = ‖dX n‖ := by simpa using hℓ_apply n
      have h1 := hall n
      have h2 : ℓ n (dX n) ≤ |ℓ n z| + |ℓ n (dX n) - ℓ n z| := by
        linarith [le_abs_self (ℓ n z), le_abs_self (ℓ n (dX n) - ℓ n z)]
      dsimp [ε] at hdX_ge hdiff_le; linarith
    have hℓ_gStar_meas (n : ℕ) : Measurable (fun t ↦ ℓ n (gStar t)) := by
      have hcont : Continuous (fun w : Kw ↦ ℓ n ((toWeakSpace ℝ X₀).symm w.1)) :=
        (WeakBilin.eval_continuous (topDualPairing ℝ X₀).flip (ℓ n)).comp continuous_subtype_val
      exact hcont.measurable.comp hwStar_meas
    have hcb_meas (x₀ : X₀) {r : ℝ} (hr : 0 ≤ r) :
        MeasurableSet (gStar ⁻¹' Metric.closedBall x₀ r) := by
      have heq_cb : gStar ⁻¹' Metric.closedBall x₀ r =
          ⋂ n : ℕ, {t : Ω | |ℓ n (gStar t) - ℓ n x₀| ≤ r} := by
        ext t
        simp only [mem_preimage, mem_closedBall, dist_eq_norm, hnorm_le_iff _ hr,
          map_sub, mem_iInter, mem_ofPred_eq]
      rw [heq_cb]
      exact MeasurableSet.iInter fun n ↦ measurableSet_le
        (continuous_abs.measurable.comp ((hℓ_gStar_meas n).sub measurable_const)) measurable_const
    refine measurable_of_isOpen fun V hV ↦ ?_
    have hV_eq : V = ⋃ (m : ℕ) (k : ℕ) (_ : Metric.closedBall (dX m) ((2 : ℝ)⁻¹ ^ k) ⊆ V),
        Metric.closedBall (dX m) ((2 : ℝ)⁻¹ ^ k) := by
      refine Subset.antisymm (fun z hzV ↦ ?_) (iUnion₂_subset fun m k ↦ iUnion_subset fun h ↦ h)
      obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hV z hzV
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / 3)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      obtain ⟨m, hm⟩ := Metric.mem_closure_range_iff.mp
        (hdX.closure_eq.symm ▸ mem_univ z) ((2 : ℝ)⁻¹ ^ k) (by positivity)
      have hsub : Metric.closedBall (dX m) ((2 : ℝ)⁻¹ ^ k) ⊆ V := fun y hy ↦ hball_sub (by
        rw [mem_closedBall] at hy; rw [mem_ball]
        have htri := dist_triangle y (dX m) z
        rw [dist_comm z (dX m)] at hm; linarith)
      exact mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hsub,
        by rw [mem_closedBall]; exact hm.le⟩⟩⟩
    rw [hV_eq, preimage_iUnion₂]
    refine MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun k ↦ ?_
    by_cases hsub : Metric.closedBall (dX m) ((2 : ℝ)⁻¹ ^ k) ⊆ V
    · simp only [hsub, iUnion_true]
      exact hcb_meas (dX m) (by positivity)
    · simp only [hsub, iUnion_false, preimage_empty, MeasurableSet.empty]
  have hgStar_memLp : MemLp gStar 1 μ₀ :=
    MemLp.of_bound hgStar_meas.stronglyMeasurable.aestronglyMeasurable (max M_C₀ 0)
      (Eventually.of_forall fun t ↦ (hM_C₀ (gStar t) (hgStar_mem t)).trans (le_max_left _ _))
  let g₀ : Lp X₀ 1 μ₀ := hgStar_memLp.toLp gStar
  have hg₀_mem : g₀ ∈ bochnerLpSubset μ₀ 1 C₀ := by
    filter_upwards [hgStar_memLp.coeFn_toLp] with t ht
    rw [ht]; exact hgStar_mem t
  refine ⟨g₀, hg₀_mem, fun g hg ↦ ?_⟩
  suffices h1 : Λ₁ g ≤ Λ₁ g₀ by
    have hmul := mul_le_mul_of_nonneg_left h1 hΛ_pos.le
    dsimp [Λ₁] at hmul
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hΛ_pos.ne', one_mul] at hmul
    exact hmul
  rw [(hφ_rep g).2, (hφ_rep g₀).2]
  refine integral_mono_ae (hφ_rep g).1 (hφ_rep g₀).1 ?_
  filter_upwards [hg, hgStar_memLp.coeFn_toLp] with t hgt hg₀t
  rw [hg₀t]
  exact hgStar_max t (g t) hgt

end SeparableL1Maximization

/-! ### Separable reduction for $p = 1$ and Mazur lift to $1 \le p < \infty$ -/

section DiestelTheorem

private lemma tendsto_toWeakSpace_iff_forall_dual {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {x : E} :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 (toWeakSpace ℝ E x)) ↔
      ∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f x)) := by
  refine ⟨fun h f ↦ ?_, fun h ↦ ?_⟩
  · exact (((WeakBilin.eval_continuous (topDualPairing ℝ E).flip f).tendsto
      (toWeakSpace ℝ E x)).comp h)
  · refine (WeakBilin.tendsto_iff_forall_eval_tendsto (B := (topDualPairing ℝ E).flip) ?_).mpr h
    intro y₁ y₂ heq
    by_contra hne
    obtain ⟨f, _, hfy⟩ := exists_dual_vector ℝ (y₁ - y₂)
      (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
    have h0 : f (y₁ - y₂) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun heq f
    rw [h0] at hfy
    exact sub_ne_zero.mpr hne (norm_eq_zero.mp (by simpa using hfy.symm))

private lemma measurable_of_generateFrom_balls {X₀ Ω : Type*} [MetricSpace X₀]
    [MeasurableSpace X₀] [BorelSpace X₀] {eX₀ : ℕ → X₀} (heX₀ : DenseRange eX₀)
    (kn : ℕ → Ω → X₀) [m₀ : MeasurableSpace Ω]
    (hm₀_gen : ∀ n i j, MeasurableSet[m₀] ((kn n) ⁻¹' Metric.ball (eX₀ i) ((2 : ℝ)⁻¹ ^ j)))
    (n : ℕ) : Measurable[m₀] (kn n) := by
  refine measurable_of_isOpen fun V hV ↦ ?_
  have hV_eq : V = ⋃ (i : ℕ) (j : ℕ) (_ : Metric.ball (eX₀ i) ((2 : ℝ)⁻¹ ^ j) ⊆ V),
      Metric.ball (eX₀ i) ((2 : ℝ)⁻¹ ^ j) := by
    refine Subset.antisymm (fun z hzV ↦ ?_) (iUnion₂_subset fun i j ↦ iUnion_subset fun h ↦ h)
    obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp hV z hzV
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (2 : ℝ)⁻¹ < 1)
    obtain ⟨i, hi⟩ := Metric.mem_closure_range_iff.mp
      (heX₀.closure_eq.symm ▸ mem_univ z) ((2 : ℝ)⁻¹ ^ j) (by positivity)
    have hsub : Metric.ball (eX₀ i) ((2 : ℝ)⁻¹ ^ j) ⊆ V := fun y hy ↦ hball_sub (by
      rw [mem_ball] at hy ⊢
      have htri := dist_triangle y (eX₀ i) z
      rw [dist_comm z (eX₀ i)] at hi; linarith)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hsub, by rwa [mem_ball]⟩⟩⟩
  rw [hV_eq, preimage_iUnion₂]
  refine MeasurableSet.iUnion fun i ↦ MeasurableSet.iUnion fun j ↦ ?_
  by_cases hsub : Metric.ball (eX₀ i) ((2 : ℝ)⁻¹ ^ j) ⊆ V
  · simp only [hsub, iUnion_true]
    exact hm₀_gen n i j
  · simp only [hsub, iUnion_false, preimage_empty, MeasurableSet.empty]

private lemma exists_subseq_bochnerLpSubset_one_cg
    {X₀ Ω : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
    [SeparableSpace X₀] [MeasurableSpace X₀] [BorelSpace X₀]
    [MeasurableSpace Ω] [MeasurableSpace.CountablyGenerated Ω]
    {μ₀ : Measure Ω} [IsFiniteMeasure μ₀]
    {C₀ : Set X₀} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀) (hC₀_conv : Convex ℝ C₀)
    (hC₀_comp : IsCompact (toWeakSpace ℝ X₀ '' C₀))
    {R₀ : ℝ} (kn : ℕ → Ω → X₀) (hkn_meas : ∀ n, Measurable (kn n))
    (hkn_C₀ : ∀ n t, kn n t ∈ C₀) (hkn_bdd : ∀ x ∈ C₀, ‖x‖ ≤ R₀) :
    ∃ (fn_lim : Ω → X₀) (N₀ : Set Ω) (σ : ℕ → ℕ)
      (hmem_k : ∀ n, MemLp (kn n) 1 μ₀) (hmem_lim : MemLp fn_lim 1 μ₀),
      StrictMono σ ∧ StronglyMeasurable fn_lim ∧ MeasurableSet N₀ ∧ μ₀ N₀ = 0 ∧
      {t : Ω | fn_lim t ∉ C₀} ⊆ N₀ ∧
      Tendsto (fun r ↦ toWeakSpace ℝ (Lp X₀ 1 μ₀) ((hmem_k (σ r)).toLp (kn (σ r)))) atTop
        (𝓝 (toWeakSpace ℝ (Lp X₀ 1 μ₀) (hmem_lim.toLp fn_lim))) := by
  have : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : SecondCountableTopology (Lp X₀ 1 μ₀) := inferInstance
  have : SeparableSpace (Lp X₀ 1 μ₀) := inferInstance
  have hZ₀_bdd : IsBounded (bochnerLpSubset μ₀ 1 C₀) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨max R₀ 0 * μ₀.real univ, fun f hf ↦ ?_⟩
    have hint_f : Integrable f μ₀ := (Lp.memLp f).integrable le_rfl
    have h1 := Lp.integral_norm_rpow_eq_norm_rpow (by norm_num : (1 : ℝ≥0∞) ≠ 0)
      (by simp : (1 : ℝ≥0∞) ≠ ∞) f
    simp only [ENNReal.toReal_one, Real.rpow_one] at h1
    rw [← h1]
    calc ∫ t, ‖f t‖ ∂μ₀ ≤ ∫ _, max R₀ 0 ∂μ₀ :=
          integral_mono_ae hint_f.norm (integrable_const _)
            ((mem_bochnerLpSubset_iff.mp hf).mono fun t ht ↦
              (hkn_bdd (f t) ht).trans (le_max_left _ _))
      _ = max R₀ 0 * μ₀.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hZ₀_comp : IsCompact (toWeakSpace ℝ (Lp X₀ 1 μ₀) '' bochnerLpSubset μ₀ 1 C₀) :=
    isCompactTau_weak_iff.mp (isCompactTau_weak_of_forall_strongDual_attains_sup
      (nonempty_bochnerLpSubset hC₀_ne) (isClosed_bochnerLpSubset hC₀_closed)
      (convex_bochnerLpSubset hC₀_conv) hZ₀_bdd
      (exists_bochnerLpSubset_one_max_strongDual hC₀_ne hC₀_comp))
  have hmem_k (n : ℕ) : MemLp (kn n) 1 μ₀ :=
    MemLp.of_bound (hkn_meas n).stronglyMeasurable.aestronglyMeasurable (max R₀ 0)
      (Eventually.of_forall fun t ↦ (hkn_bdd _ (hkn_C₀ n t)).trans (le_max_left _ _))
  let f₀ (n : ℕ) : Lp X₀ 1 μ₀ := (hmem_k n).toLp (kn n)
  have hf₀_mem (n : ℕ) : f₀ n ∈ bochnerLpSubset μ₀ 1 C₀ := by
    rw [mem_bochnerLpSubset_iff]
    filter_upwards [(hmem_k n).coeFn_toLp] with t ht
    rw [ht]; exact hkn_C₀ n t
  obtain ⟨_, ⟨f_lim, hf_lim_C₀, rfl⟩, σ, hσ, hlim₀⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hZ₀_comp
      (x := fun n ↦ toWeakSpace ℝ (Lp X₀ 1 μ₀) (f₀ n))
      (fun n ↦ mem_image_of_mem _ (hf₀_mem n))
  let fn_lim : Ω → X₀ := (Lp.aestronglyMeasurable f_lim).mk f_lim
  have hfn_lim_sm : StronglyMeasurable fn_lim :=
    (Lp.aestronglyMeasurable f_lim).stronglyMeasurable_mk
  have hfn_lim_ae : f_lim =ᵐ[μ₀] fn_lim := (Lp.aestronglyMeasurable f_lim).ae_eq_mk
  have hae_C₀ : ∀ᵐ t ∂μ₀, fn_lim t ∈ C₀ := by
    filter_upwards [mem_bochnerLpSubset_iff.mp hf_lim_C₀, hfn_lim_ae] with t ht heq
    rwa [← heq]
  let N₀ : Set Ω := toMeasurable μ₀ {t : Ω | fn_lim t ∉ C₀}
  have hN₀_meas : MeasurableSet N₀ := measurableSet_toMeasurable μ₀ _
  have hN₀_null : μ₀ N₀ = 0 := by
    rw [measure_toMeasurable]; exact ae_iff.mp hae_C₀
  have hmem_lim : MemLp fn_lim 1 μ₀ := (Lp.memLp f_lim).ae_eq hfn_lim_ae
  have hf_lim_eq : f_lim = hmem_lim.toLp fn_lim := by
    rw [Lp.ext_iff]; exact hfn_lim_ae.trans hmem_lim.coeFn_toLp.symm
  refine ⟨fn_lim, N₀, σ, hmem_k, hmem_lim, hσ, hfn_lim_sm, hN₀_meas, hN₀_null,
    subset_toMeasurable μ₀ _, ?_⟩
  simpa only [Function.comp_def, f₀, ← hf_lim_eq] using hlim₀

private lemma isCompactTau_weak_bochnerLpSubset_one
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [m : MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {C : Set X} (hC_ne : C.Nonempty) (hC_comp : IsCompactTau .weak C) (hC_conv : Convex ℝ C) :
    IsCompactTau .weak (bochnerLpSubset μ 1 C) := by
  let : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  rw [isCompactTau_weak_iff] at hC_comp ⊢
  refine TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mpr fun w hw ↦ ?_
  choose g hgC hw_eq using hw
  obtain ⟨c₀, hc₀⟩ := hC_ne
  let fn (n : ℕ) : Ω → X := (Lp.aestronglyMeasurable (g n)).mk (g n)
  have hfn_sm (n : ℕ) : StronglyMeasurable (fn n) :=
    (Lp.aestronglyMeasurable (g n)).stronglyMeasurable_mk
  have hfn_ae (n : ℕ) : g n =ᵐ[μ] fn n := (Lp.aestronglyMeasurable (g n)).ae_eq_mk
  let An (n : ℕ) : Set Ω := toMeasurable μ {t : Ω | fn n t ∉ C}
  have hAn_meas (n : ℕ) : MeasurableSet (An n) := measurableSet_toMeasurable μ _
  have hAn_null (n : ℕ) : μ (An n) = 0 := by
    rw [measure_toMeasurable]
    have hae_in : ∀ᵐ t ∂μ, fn n t ∈ C := by
      filter_upwards [mem_bochnerLpSubset_iff.mp (hgC n), hfn_ae n] with t ht heq
      rwa [← heq]
    exact ae_iff.mp hae_in
  let hn (n : ℕ) (t : Ω) : X := (An n)ᶜ.indicator (fn n) t + (An n).indicator (fun _ ↦ c₀) t
  have hhn_sm (n : ℕ) : StronglyMeasurable (hn n) :=
    ((hfn_sm n).indicator (hAn_meas n).compl).add (stronglyMeasurable_const.indicator (hAn_meas n))
  have hhn_C (n : ℕ) (t : Ω) : hn n t ∈ C := by
    by_cases ht : t ∈ An n
    · simp [hn, ht, hc₀]
    · have ht_not : t ∉ {ω : Ω | fn n ω ∉ C} :=
        fun h ↦ ht (subset_toMeasurable μ {ω : Ω | fn n ω ∉ C} h)
      simp only [mem_ofPred_eq, not_not] at ht_not
      simp [hn, ht, ht_not]
  have hhn_ae (n : ℕ) : g n =ᵐ[μ] hn n := by
    have hae_notAn : ∀ᵐ t ∂μ, t ∉ An n := ae_iff.mpr (by simpa using hAn_null n)
    filter_upwards [hfn_ae n, hae_notAn] with t h1 ht
    simp [hn, ht, h1]
  let S_gen : Set X := insert c₀ (⋃ n : ℕ, range (hn n))
  have hS_sep : TopologicalSpace.IsSeparable S_gen := by
    rw [show S_gen = {c₀} ∪ ⋃ n : ℕ, range (hn n) from insert_eq _ _]
    refine (countable_singleton c₀).isSeparable.union (.iUnion fun n ↦ ?_)
    have hsep_u : SeparableSpace (range (hn n) ∪ {c₀} : Set X) :=
      (hhn_sm n).separableSpace_range_union_singleton
    have h1 : TopologicalSpace.IsSeparable
        ((Subtype.val : (range (hn n) ∪ {c₀} : Set X) → X) '' univ) :=
      (TopologicalSpace.IsSeparable.of_separableSpace univ).image continuous_subtype_val
    refine h1.mono ?_
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨hn n t, Or.inl (mem_range_self t)⟩, mem_univ _, rfl⟩
  let X₀ : Submodule ℝ X := (Submodule.span ℝ S_gen).topologicalClosure
  have hX₀_closed : IsClosed (X₀ : Set X) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace X₀ := hX₀_closed.completeSpace_coe
  have : SeparableSpace X₀ :=
    TopologicalSpace.IsSeparable.separableSpace (hS_sep.span.closure)
  let c₀' : X₀ := ⟨c₀, Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_insert _ _))⟩
  let C₀ : Set X₀ := (Subtype.val : X₀ → X) ⁻¹' C
  have hC₀_ne : C₀.Nonempty := ⟨c₀', hc₀⟩
  have hC₀_conv : Convex ℝ C₀ := hC_conv.linear_preimage X₀.subtype
  have hC₀_closed : IsClosed C₀ := by
    have hcl : IsClosed (toWeakSpace ℝ X '' C) := hC_comp.isClosed
    have hC_cl : IsClosed C := by
      rw [← preimage_image_eq C (toWeakSpace ℝ X).injective]
      exact hcl.preimage (toWeakSpaceCLM ℝ X).continuous
    exact hC_cl.preimage continuous_subtype_val
  have hC₀_comp : IsCompact (toWeakSpace ℝ X₀ '' C₀) := by
    refine TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mpr fun u hu ↦ ?_
    choose y hyC₀ hu_eq using hu
    obtain ⟨w_lim, ⟨x_lim, hxC, rfl⟩, φ, hφ, hlim_X⟩ :=
      TauCeti.isSeqCompact_toWeakSpace_of_isCompact hC_comp
        (x := fun k ↦ toWeakSpace ℝ X (y k).1) (fun k ↦ mem_image_of_mem _ (hyC₀ k))
    have hxX₀ : x_lim ∈ X₀ :=
      mem_of_isClosedTau_of_tendstoTau
        (isClosedTau_of_isClosed_of_convex .weak hX₀_closed X₀.convex)
        (fun k ↦ (y (φ k)).2) (tendstoTau_weak_iff.mpr hlim_X)
    let y_lim : X₀ := ⟨x_lim, hxX₀⟩
    refine ⟨toWeakSpace ℝ X₀ y_lim, mem_image_of_mem _ hxC, φ, hφ, ?_⟩
    have heq_u : u ∘ φ = fun k ↦ toWeakSpace ℝ X₀ (y (φ k)) := by
      ext k; exact (hu_eq (φ k)).symm
    rw [heq_u, tendsto_toWeakSpace_iff_forall_dual]
    intro f₀
    obtain ⟨F, hF_ext, _⟩ := exists_extension_norm_eq X₀ f₀
    have hF_lim := (tendsto_toWeakSpace_iff_forall_dual.mp hlim_X) F
    have heq_seq : (fun k ↦ f₀ (y (φ k))) = fun k ↦ F (y (φ k)).1 := by
      ext k; exact (hF_ext (y (φ k))).symm
    rw [heq_seq]
    simpa [y_lim, hF_ext y_lim] using hF_lim
  let kn (n : ℕ) (t : Ω) : X₀ :=
    ⟨hn n t, Submodule.le_topologicalClosure _
      (Submodule.subset_span (mem_insert_of_mem _ (mem_iUnion.mpr ⟨n, mem_range_self t⟩)))⟩
  have hkn_meas_m (n : ℕ) : Measurable[m] (kn n) :=
    (hX₀_closed.isClosedEmbedding_subtypeVal.measurableEmbedding).measurable_comp_iff.mp
      (hhn_sm n).measurable
  have : Nonempty X₀ := ⟨c₀'⟩
  obtain ⟨eX₀, heX₀⟩ := exists_dense_seq X₀
  let m₀ : MeasurableSpace Ω := MeasurableSpace.generateFrom
    (range fun p : ℕ × ℕ × ℕ ↦ (kn p.1) ⁻¹' Metric.ball (eX₀ p.2.1) ((2 : ℝ)⁻¹ ^ p.2.2))
  let := m
  have hm₀ : m₀ ≤ m := MeasurableSpace.generateFrom_le (by
    rintro _ ⟨⟨n, i, j⟩, rfl⟩
    exact hkn_meas_m n isOpen_ball.measurableSet)
  have hcg : @MeasurableSpace.CountablyGenerated Ω m₀ :=
    @MeasurableSpace.CountablyGenerated.mk Ω m₀ ⟨_, countable_range _, rfl⟩
  have hkn_meas_m₀ (n : ℕ) : Measurable[m₀] (kn n) :=
    @measurable_of_generateFrom_balls X₀ Ω _ _ _ eX₀ heX₀ kn m₀
      (fun r i j ↦ MeasurableSpace.measurableSet_generateFrom ⟨(r, i, j), rfl⟩) n
  let μ₀ : Measure[m₀] Ω := μ.trim hm₀
  have hμ₀_fin : @IsFiniteMeasure Ω m₀ μ₀ :=
    @IsFiniteMeasure.mk Ω m₀ μ₀ (by
      rw [trim_measurableSet_eq hm₀ (@MeasurableSet.univ Ω m₀)]
      exact measure_lt_top μ univ)
  obtain ⟨M_C, hM_C⟩ := isBounded_iff_forall_norm_le.mp
    (by
      have := hC_comp.isBounded_toWeakSpace_preimage
      rwa [Set.preimage_image_eq _ (toWeakSpace ℝ X).injective] at this)
  obtain ⟨fn_lim, N₀, σ, hmem_k, hmem_lim, hσ, hfn_lim_sm, hN₀_m₀, hN₀_null₀, hN₀_sub, hlim₀⟩ :=
    @exists_subseq_bochnerLpSubset_one_cg X₀ Ω _ _ _ _ _ _ m₀ hcg μ₀ hμ₀_fin
      C₀ hC₀_ne hC₀_closed hC₀_conv hC₀_comp M_C kn hkn_meas_m₀
      (fun n t ↦ hhn_C n t) (fun y hy ↦ hM_C y.1 hy)
  let T₁ : Lp (m := m₀) X₀ 1 μ₀ →L[ℝ] Lp X₀ 1 μ :=
    (lpMeas X₀ ℝ m₀ 1 μ).subtypeL.comp
      (lpMeasToLpTrimLie X₀ ℝ 1 μ hm₀).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let T : Lp (m := m₀) X₀ 1 μ₀ →L[ℝ] Lp X 1 μ := (X₀.subtypeL.compLpL 1 μ).comp T₁
  let f₀ (n : ℕ) : Lp (m := m₀) X₀ 1 μ₀ := (hmem_k n).toLp (kn n)
  let f_lim : Lp (m := m₀) X₀ 1 μ₀ := hmem_lim.toLp fn_lim
  have hT_f₀ (n : ℕ) : T (f₀ n) = g n := by
    rw [Lp.ext_iff]
    have h2 : T₁ (f₀ n) =ᵐ[μ] kn n := by
      change (((lpMeasToLpTrimLie X₀ ℝ 1 μ hm₀).symm (f₀ n) : lpMeas X₀ ℝ m₀ 1 μ) : Lp X₀ 1 μ)
        =ᵐ[μ] kn n
      rw [lpMeasToLpTrimLie_symm_toLp hm₀ (kn n) (hmem_k n)]
      exact MemLp.coeFn_toLp _
    filter_upwards [(X₀.subtypeL).coeFn_compLpL (T₁ (f₀ n)), h2, hhn_ae n] with t hc ht1 hgt
    rw [show T (f₀ n) = (X₀.subtypeL.compLpL 1 μ) (T₁ (f₀ n)) from rfl, hc, ht1, hgt]; rfl
  have hTf_lim_mem : T f_lim ∈ bochnerLpSubset μ 1 C := by
    rw [mem_bochnerLpSubset_iff]
    have hN₀_null_μ : μ N₀ = 0 := by
      rw [← trim_measurableSet_eq hm₀ hN₀_m₀]
      exact hN₀_null₀
    have hae_μ_C₀ : ∀ᵐ t ∂μ, fn_lim t ∈ C₀ :=
      ae_iff.mpr (measure_mono_null hN₀_sub hN₀_null_μ)
    have hT₁_lim : T₁ f_lim =ᵐ[μ] fn_lim := by
      change (((lpMeasToLpTrimLie X₀ ℝ 1 μ hm₀).symm (hmem_lim.toLp fn_lim) :
        lpMeas X₀ ℝ m₀ 1 μ) : Lp X₀ 1 μ) =ᵐ[μ] fn_lim
      rw [lpMeasToLpTrimLie_symm_toLp hm₀ fn_lim hmem_lim]
      exact MemLp.coeFn_toLp _
    filter_upwards [(X₀.subtypeL).coeFn_compLpL (T₁ f_lim), hT₁_lim, hae_μ_C₀] with
      t hc ht1 htC₀
    change ((X₀.subtypeL.compLpL 1 μ) (T₁ f_lim)) t ∈ C
    rw [hc, ht1]; exact htC₀
  refine ⟨toWeakSpace ℝ (Lp X 1 μ) (T f_lim), mem_image_of_mem _ hTf_lim_mem, σ, hσ, ?_⟩
  have heq_w : w ∘ σ = fun r ↦ WeakSpace.map T (toWeakSpace ℝ (Lp (m := m₀) X₀ 1 μ₀) (f₀ (σ r))) :=
    funext fun r ↦ by simp [← hw_eq (σ r), ← hT_f₀ (σ r)]; rfl
  rw [heq_w]
  exact ((WeakSpace.map T).continuous.tendsto
    (toWeakSpace ℝ (Lp (m := m₀) X₀ 1 μ₀) f_lim)).comp hlim₀

/-- **Diestel's weak compactness theorem (Diestel 1977, Theorem 2; Ülger 1991)**: on a finite
measure space $(\Omega, \Sigma, \mu)$, for any Banach space $X$, $1 \le p < \infty$, and weakly
compact convex subset $C \subseteq X$, the Bochner–Lebesgue subset
$L_p(\Sigma, C) = \mathrm{bochnerLpSubset}\ \mu\ p\ C$ is weakly compact in $L_p(\Sigma, X)$. -/
theorem isCompactTau_weak_bochnerLpSubset
    {X Ω : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    {C : Set X} (hC_comp : IsCompactTau .weak C) (hC_conv : Convex ℝ C) :
    IsCompactTau .weak (bochnerLpSubset μ p C) := by
  rcases C.eq_empty_or_nonempty with rfl | hC_ne
  · rw [isCompactTau_weak_iff]
    by_cases hμ0 : μ univ = 0
    · have hsub : bochnerLpSubset μ p (∅ : Set X) = {0} := by
        ext g
        simp only [bochnerLpSubset, mem_ofPred_eq, mem_singleton_iff]
        refine ⟨fun _ ↦ ?_, fun hg0 ↦ ?_⟩
        · rw [Lp.ext_iff, Filter.EventuallyEq, ae_iff]
          exact measure_mono_null (subset_univ _) hμ0
        · subst hg0; rw [ae_iff]; exact measure_mono_null (subset_univ _) hμ0
      rw [hsub, image_singleton]; exact isCompact_singleton
    · have hsub : bochnerLpSubset μ p (∅ : Set X) = ∅ := by
        ext g; simp only [bochnerLpSubset, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hg; apply hμ0
        simpa [ae_iff] using hg
      rw [hsub, image_empty]; exact isCompact_empty
  have hp1 : 1 ≤ p := Fact.out
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    (by
      have := (isCompactTau_weak_iff.mp hC_comp).isBounded_toWeakSpace_preimage
      rwa [Set.preimage_image_eq _ (toWeakSpace ℝ X).injective] at this)
  let B : ℝ := max M 0
  have hB_nonneg : 0 ≤ B := le_max_right M 0
  have hC_B (x : X) (hx : x ∈ C) : ‖x‖ ≤ B := (hM x hx).trans (le_max_left M 0)
  have hL1_comp := isCompactTau_weak_bochnerLpSubset_one (μ := μ) hC_ne hC_comp hC_conv
  rw [isCompactTau_weak_iff] at hL1_comp ⊢
  refine TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mpr fun w hw ↦ ?_
  choose g hgC hw_eq using hw
  have hg_mem1 (n : ℕ) : MemLp (g n) 1 μ :=
    MemLp.of_bound (Lp.aestronglyMeasurable (g n)) B
      ((mem_bochnerLpSubset_iff.mp (hgC n)).mono fun t ht ↦ hC_B _ ht)
  let g₁ (n : ℕ) : Lp X 1 μ := (hg_mem1 n).toLp (g n)
  have hg₁_C (n : ℕ) : g₁ n ∈ bochnerLpSubset μ 1 C := by
    rw [mem_bochnerLpSubset_iff]
    filter_upwards [(hg_mem1 n).coeFn_toLp, mem_bochnerLpSubset_iff.mp (hgC n)] with t ht hgt
    rwa [ht]
  obtain ⟨_, ⟨f₁, hf₁_C, rfl⟩, σ, hσ, hlim₁⟩ :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hL1_comp
      (x := fun n ↦ toWeakSpace ℝ (Lp X 1 μ) (g₁ n))
      (fun n ↦ mem_image_of_mem _ (hg₁_C n))
  have hf_mem_p : MemLp f₁ p μ :=
    MemLp.of_bound (Lp.aestronglyMeasurable f₁) B
      ((mem_bochnerLpSubset_iff.mp hf₁_C).mono fun t ht ↦ hC_B _ ht)
  let f_p : Lp X p μ := hf_mem_p.toLp f₁
  have hf_p_C : f_p ∈ bochnerLpSubset μ p C := by
    rw [mem_bochnerLpSubset_iff]
    filter_upwards [hf_mem_p.coeFn_toLp, mem_bochnerLpSubset_iff.mp hf₁_C] with t ht hft
    rwa [ht]
  refine ⟨toWeakSpace ℝ (Lp X p μ) f_p, mem_image_of_mem _ hf_p_C, σ, hσ, ?_⟩
  have heq_w : w ∘ σ = fun k ↦ toWeakSpace ℝ (Lp X p μ) (g (σ k)) := by
    ext k; exact (hw_eq (σ k)).symm
  rw [heq_w, tendsto_toWeakSpace_iff_forall_dual]
  intro Λ
  by_contra hnot_tend
  rw [Metric.tendsto_atTop] at hnot_tend; push Not at hnot_tend
  obtain ⟨ε, hε, hfreq⟩ := hnot_tend
  let τ : ℕ → ℕ := Nat.rec (hfreq 0).choose (fun _ prev ↦ (hfreq (prev + 1)).choose)
  have hτ_mono : StrictMono τ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hfreq _).choose_spec.1
  have hτ_ge (k : ℕ) : ε ≤ |Λ (g (σ (τ k)) - f_p)| := by
    have hk : ε ≤ dist (Λ (g (σ (τ k)))) (Λ f_p) := by
      cases k <;> exact (hfreq _).choose_spec.2
    rwa [Real.dist_eq, ← map_sub] at hk
  -- Either `ε ≤ Λ (g (σ (τ k)) - f_p)` infinitely often or `ε ≤ (-Λ) (g (σ (τ k)) - f_p)`
  have hex_sign : ∃ (Λ' : StrongDual ℝ (Lp X p μ)) (ν_sub : ℕ → ℕ),
      StrictMono ν_sub ∧ ∀ k, ε ≤ Λ' (g (σ (τ (ν_sub k))) - f_p) := by
    by_cases hpos_inf : ∀ m : ℕ, ∃ k ≥ m, ε ≤ Λ (g (σ (τ k)) - f_p)
    · let ν_sub : ℕ → ℕ := Nat.rec (hpos_inf 0).choose
        (fun _ prev ↦ (hpos_inf (prev + 1)).choose)
      refine ⟨Λ, ν_sub, strictMono_nat_of_lt_succ fun k ↦
        Nat.lt_of_succ_le (hpos_inf _).choose_spec.1, fun k ↦ ?_⟩
      cases k <;> exact (hpos_inf _).choose_spec.2
    · push Not at hpos_inf
      obtain ⟨M₀, hM₀⟩ := hpos_inf
      refine ⟨-Λ, fun k ↦ k + M₀, fun i j hij ↦ Nat.add_lt_add_right hij M₀, fun k ↦ ?_⟩
      have habs := hτ_ge (k + M₀)
      have hlt := hM₀ (k + M₀) (Nat.le_add_left M₀ k)
      rcases le_abs.mp habs with h1 | h2
      · linarith
      · simpa using h2
  obtain ⟨Λ', ν_sub, hν_mono, hΛ'_ge⟩ := hex_sign
  let idx : ℕ → ℕ := σ ∘ τ ∘ ν_sub
  have hidx_mono : StrictMono idx := hσ.comp (hτ_mono.comp hν_mono)
  let u₁ (k : ℕ) : Lp X 1 μ := g₁ (idx k) - f₁
  let u_p (k : ℕ) : Lp X p μ := g (idx k) - f_p
  have hu₁_weak0 : Tendsto (fun k ↦ toWeakSpace ℝ (Lp X 1 μ) (u₁ k)) atTop (𝓝 0) := by
    have hsub := (hlim₁.comp (hτ_mono.comp hν_mono).tendsto_atTop).sub
      (tendsto_const_nhds (x := toWeakSpace ℝ (Lp X 1 μ) f₁))
    simpa only [u₁, idx, Function.comp_apply, map_sub, sub_self] using hsub
  obtain ⟨s, wt, hwt_nonneg, hwt_sum1, hconv_L1⟩ :=
    TauCeti.exists_tendsto_sum_smul_of_tendsto_weak (x := (0 : Lp X 1 μ))
      (by simpa using hu₁_weak0)
  obtain ⟨ρ_sub, _, hae_conv1⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hconv_L1).exists_seq_tendsto_ae
  have hu_ae_eq (k : ℕ) : u₁ k =ᵐ[μ] u_p k := by
    filter_upwards [Lp.coeFn_sub (g₁ (idx k)) f₁, Lp.coeFn_sub (g (idx k)) f_p,
      (hg_mem1 (idx k)).coeFn_toLp, hf_mem_p.coeFn_toLp] with t hs1 hsp hg1 hf1
    rw [hs1, hsp, Pi.sub_apply, Pi.sub_apply, hg1, hf1]
  have hu_p_bdd (k : ℕ) : ∀ᵐ t ∂μ, ‖u_p k t‖ ≤ 2 * B := by
    filter_upwards [Lp.coeFn_sub (g (idx k)) f_p, mem_bochnerLpSubset_iff.mp (hgC (idx k)),
      mem_bochnerLpSubset_iff.mp hf_p_C] with t hsub hgt hft
    rw [hsub, Pi.sub_apply]
    exact (norm_sub_le _ _).trans ((add_le_add (hC_B _ hgt) (hC_B _ hft)).trans_eq (by ring))
  let v_p (j : ℕ) : Lp X p μ := ∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k • u_p (ρ_sub j + k)
  have hsum_Lp_ae {q : ℝ≥0∞} (u : ℕ → Lp X q μ) (j : ℕ) (F : Finset ℕ) :
      (∑ k ∈ F, wt (ρ_sub j) k • u (ρ_sub j + k) : Lp X q μ) =ᵐ[μ]
        fun t ↦ ∑ k ∈ F, wt (ρ_sub j) k • u (ρ_sub j + k) t := by
    classical
    induction F using Finset.induction_on with
    | empty =>
      filter_upwards [Lp.coeFn_zero X q μ] with t ht
      simp only [Finset.sum_empty]
      exact ht
    | @insert a F ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (wt (ρ_sub j) a • u (ρ_sub j + a))
        (∑ k ∈ F, wt (ρ_sub j) k • u (ρ_sub j + k)),
        Lp.coeFn_smul (wt (ρ_sub j) a) (u (ρ_sub j + a)), ih] with t hadd hsm hF
      rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, hF, Finset.sum_insert ha]
  have hv_sum_ae_eq (j : ℕ) :
      (∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k • u₁ (ρ_sub j + k) : Lp X 1 μ) =ᵐ[μ] v_p j := by
    filter_upwards [hsum_Lp_ae u₁ j (s (ρ_sub j)), hsum_Lp_ae u_p j (s (ρ_sub j)),
      ae_all_iff.mpr hu_ae_eq] with t ht1 ht2 heq
    rw [ht1]
    exact (Finset.sum_congr rfl fun k _ ↦ by rw [heq (ρ_sub j + k)]).trans ht2.symm
  have hv_p_ae0 : ∀ᵐ t ∂μ, Tendsto (fun j ↦ v_p j t) atTop (𝓝 0) := by
    filter_upwards [hae_conv1, Lp.coeFn_zero X 1 μ, ae_all_iff.mpr hv_sum_ae_eq] with t hlim h0 heq
    rw [h0, Pi.zero_apply] at hlim
    exact hlim.congr fun j ↦ heq j
  have hv_p_bdd (j : ℕ) : ∀ᵐ t ∂μ, ‖v_p j t‖ ≤ 2 * B := by
    filter_upwards [hsum_Lp_ae u_p j (s (ρ_sub j)), ae_all_iff.mpr hu_p_bdd] with t ht hub
    rw [ht]
    calc ‖∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k • u_p (ρ_sub j + k) t‖
        ≤ ∑ k ∈ s (ρ_sub j), ‖wt (ρ_sub j) k • u_p (ρ_sub j + k) t‖ := norm_sum_le _ _
      _ = ∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k * ‖u_p (ρ_sub j + k) t‖ :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hwt_nonneg (ρ_sub j) k hk)]
      _ ≤ ∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k * (2 * B) :=
          Finset.sum_le_sum fun k hk ↦
            mul_le_mul_of_nonneg_left (hub (ρ_sub j + k)) (hwt_nonneg (ρ_sub j) k hk)
      _ = 2 * B := by rw [← Finset.sum_mul, hwt_sum1 (ρ_sub j), one_mul]
  have hv_p_tend0 : Tendsto v_p atTop (𝓝 0) := by
    have hint_tend : Tendsto (fun j ↦ ∫ t, ‖v_p j t‖ ^ p.toReal ∂μ) atTop (𝓝 0) := by
      have hdom := tendsto_integral_of_dominated_convergence (f := fun _ : Ω ↦ (0 : ℝ))
        (fun _ ↦ (2 * B) ^ p.toReal)
        (fun j ↦ ((Lp.memLp (v_p j)).integrable_norm_rpow hp0 hp).1)
        (integrable_const _)
        (fun j ↦ (hv_p_bdd j).mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _) ht hp_pos.le)
        (hv_p_ae0.mono fun t ht ↦ by
          have htn : Tendsto (fun j ↦ ‖v_p j t‖) atTop (𝓝 0) := by simpa using ht.norm
          have hrp := ((Real.continuousAt_rpow_const 0 p.toReal
            (Or.inr hp_pos.le)).tendsto).comp htn
          simpa [Function.comp_def, Real.zero_rpow hp_pos.ne'] using hrp)
      simpa using hdom
    have hnorm_rpow (j : ℕ) : ‖v_p j‖ = (∫ t, ‖v_p j t‖ ^ p.toReal ∂μ) ^ (p.toReal)⁻¹ := by
      rw [Lp.integral_norm_rpow_eq_norm_rpow hp0 hp (v_p j),
        Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne']
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hp_inv_pos : 0 < (p.toReal)⁻¹ := inv_pos.mpr hp_pos
    have hpow := ((Real.continuousAt_rpow_const 0 (p.toReal)⁻¹
      (Or.inr hp_inv_pos.le)).tendsto).comp hint_tend
    rw [Real.zero_rpow hp_inv_pos.ne'] at hpow
    exact hpow.congr fun j ↦ (hnorm_rpow j).symm
  have hΛ'_tend0 : Tendsto (fun j ↦ Λ' (v_p j)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Λ'.continuous.tendsto 0).comp hv_p_tend0
  have hΛ'_ge_ε (j : ℕ) : ε ≤ Λ' (v_p j) := by
    dsimp [v_p]
    rw [map_sum]
    calc ε = (∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k) * ε := by rw [hwt_sum1 (ρ_sub j), one_mul]
      _ = ∑ k ∈ s (ρ_sub j), wt (ρ_sub j) k * ε := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ s (ρ_sub j), Λ' (wt (ρ_sub j) k • u_p (ρ_sub j + k)) :=
          Finset.sum_le_sum fun k hk ↦ by
            rw [map_smul, smul_eq_mul]
            exact mul_le_mul_of_nonneg_left (hΛ'_ge (ρ_sub j + k)) (hwt_nonneg (ρ_sub j) k hk)
  linarith [ge_of_tendsto' hΛ'_tend0 hΛ'_ge_ε]

end DiestelTheorem

end Papers.arxiv_2501_03347
