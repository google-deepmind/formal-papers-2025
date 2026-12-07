module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Kondo, Sachiko Nakajima, Makiko
   Sasada, "Ultra-Discretization of Yang-Baxter Maps, Probability Distributions and Independence
   Preserving Property", arXiv:2504.21359 (v3), https://arxiv.org/abs/2504.21359v3, DOI:
   https://doi.org/10.3842/SIGMA.2025.084. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.WeakConvergence.Pushforward
public import Papers.arxiv_2504_21359.ParametricDistributions

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UniformSpace.UniformConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Weak Pushforward Convergence and Ultra-Discretization of Probability Distributions

This module formalizes the abstract weak pushforward convergence results, inheritance of the
independence preserving (IP) property under ultra-discretization, and the zero-temperature limits
of the Gamma (`Ga_⋆ = sExp`), generalized beta prime (`gBe'_⋆ = mExpB`), Kummer Type 2
(`K_⋆ = mExpK`), generalized inverse Gaussian (`GIG_⋆ = mExpGIG`), and beta prime (`Be'_⋆ = AL`)
probability distributions for Kondo, Nakajima, and Sasada (`arXiv:2504.21359v3`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2504_21359.tendsto_map_seq_open_euclidean`,
  `Papers.arxiv_2504_21359.tendsto_map_seq_open_euclidean_subset`,
  `Papers.arxiv_2504_21359.tendsto_map_seq_posReal_pair`
* `Papers.arxiv_2504_21359.continuous_of_tendstoUniformlyOn_compact_tropConj`,
  `Papers.arxiv_2504_21359.ultraDiscretization_preserves_ip`,
  `Papers.arxiv_2504_21359.ultraDiscretization_preserves_ip_prob`
* `Papers.arxiv_2504_21359.map_tropUnscale_posRealProbOfMeasure`,
  `Papers.arxiv_2504_21359.map_tropUnscale_withDensity_ofReal`,
  `Papers.arxiv_2504_21359.map_tropUnscale_posRealProbOfMeasure_withDensity`
* `Papers.arxiv_2504_21359.sExpProb`, `Papers.arxiv_2504_21359.gaScaledPosProb`,
  `Papers.arxiv_2504_21359.isUltraDiscretizationDist_ga_sExp`,
  `Papers.arxiv_2504_21359.isUltraDiscretizationDist_of_gaMeasure`
* `Papers.arxiv_2504_21359.mExpBProb`, `Papers.arxiv_2504_21359.mExpKProb`,
  `Papers.arxiv_2504_21359.mExpGIGProb`,
  `Papers.arxiv_2504_21359.gBePrimeScaledPosProb`,
  `Papers.arxiv_2504_21359.kummerScaledPosProb`,
  `Papers.arxiv_2504_21359.gigParamScaledPosProb`,
  `Papers.arxiv_2504_21359.isUltraDiscretizationDist_gBePrime`,
  `Papers.arxiv_2504_21359.isUltraDiscretizationDist_kummer`,
  `Papers.arxiv_2504_21359.isUltraDiscretizationDist_gigParam`,
  `Papers.arxiv_2504_21359.ultraDiscretization_gBePrime_kummer_gigParam`,
  `Papers.arxiv_2504_21359.betaPrimeScaledPosProb`,
  `Papers.arxiv_2504_21359.isUltraDiscretizationDist_betaPrime_asymmetricLaplace`

## Source correspondence

* `sigma25-084.tex`:
  Section 3.1 (Lemma 3.2 `\label{lem:convergence}` lines 449--486; Remark 3.3 lines 488--490;
  Theorem 3.4 `\label{thm:ip}` lines 494--501),
  Section 3.2 (Proposition 3.5 `\label{prop:gam}` lines 518--536; Theorem 3.7
  `\label{thm:trop-dist}` lines 572--635; special case `Be'_⋆ = AL` line 637).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_21359

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Topology

/-! ### 1. Weak convergence of pushforwards along compactly converging maps -/

/-- If probability measures `μs n` on an open subset `D ⊆ ℝ^m` converge weakly to `μ`, and
continuous maps `fs n : D → ℝ^l` converge uniformly on every compact subset `K` of `D` to a
continuous map `f : D → ℝ^l`, then the pushforwards `(μs n).map (fs n)` converge weakly to
`μ.map f`. -/
theorem tendsto_map_seq_open_euclidean {m l : ℕ} {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {μs : ℕ → ProbabilityMeasure D} {μ : ProbabilityMeasure D}
    {fs : ℕ → D → (Fin l → ℝ)} {f : D → (Fin l → ℝ)}
    (hfs : ∀ n, Continuous (fs n)) (hf : Continuous f)
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hlim : ∀ K : Set D, IsCompact K → TendstoUniformlyOn (fun n (x : D) ↦ fs n x) f atTop K) :
    Tendsto (fun n ↦ (μs n).map (fs n)) atTop (𝓝 (μ.map f)) :=
  MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact hD hμ hfs hf hlim

/-- Ambient-compact-subset formulation of `tendsto_map_seq_open_euclidean` for compact subsets
`K ⊆ D` of `ℝ^m`. -/
theorem tendsto_map_seq_open_euclidean_subset {m l : ℕ} {D : Set (Fin m → ℝ)} (hD : IsOpen D)
    {μs : ℕ → ProbabilityMeasure D} {μ : ProbabilityMeasure D}
    {fs : ℕ → D → (Fin l → ℝ)} {f : D → (Fin l → ℝ)}
    (hfs : ∀ n, Continuous (fs n)) (hf : Continuous f)
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hlim : ∀ K : Set (Fin m → ℝ), IsCompact K → K ⊆ D →
      TendstoUniformlyOn (fun n (x : D) ↦ fs n x) f atTop ((↑) ⁻¹' K)) :
    Tendsto (fun n ↦ (μs n).map (fs n)) atTop (𝓝 (μ.map f)) :=
  MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact_subset
    hD hμ hfs hf hlim

/-- Positive-orthant counterpart of weak pushforward stability: if probability measures `μs n` on
`PosReal × PosReal` converge weakly to `μ`, and continuous maps `fs n : PosReal × PosReal →
PosReal × PosReal` converge uniformly on every compact subset of `PosReal × PosReal` to a
continuous map `f`, then `(μs n).map (fs n)` converges weakly to `μ.map f`. -/
theorem tendsto_map_seq_posReal_pair
    {μs : ℕ → ProbabilityMeasure (PosReal × PosReal)}
    {μ : ProbabilityMeasure (PosReal × PosReal)}
    {fs : ℕ → PosReal × PosReal → PosReal × PosReal}
    {f : PosReal × PosReal → PosReal × PosReal}
    (hfs : ∀ n, Continuous (fs n)) (hf : Continuous f)
    (hμ : Tendsto μs atTop (𝓝 μ))
    (hlim : ∀ K : Set (PosReal × PosReal), IsCompact K →
      TendstoUniformlyOn (fun n (x : PosReal × PosReal) ↦ fs n x) f atTop K) :
    Tendsto (fun n ↦ (μs n).map (fs n)) atTop (𝓝 (μ.map f)) := by
  let e : (ℝ × ℝ) ≃ₜ (PosReal × PosReal) := tropScalePairHomeomorph one_ne_zero
  have hμ' : Tendsto (fun n ↦ (μs n).map e.symm) atTop (𝓝 (μ.map e.symm)) :=
    (ProbabilityMeasure.continuous_map e.symm.continuous).continuousAt.tendsto.comp hμ
  have hlim' : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn (fun n x ↦ fs n (e x)) (fun x ↦ f (e x)) atTop K := fun K hK ↦ by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hlim (e '' K) (hK.image e.continuous)))
      δ hδ] with n hn x hx
    exact hn (e x) (mem_image_of_mem e hx)
  have hpush := MeasureTheory.ProbabilityMeasure.tendsto_map_of_tendstoUniformlyOn_compact_univ
    hμ' (fun n ↦ (hfs n).comp e.continuous) (hf.comp e.continuous) hlim'
  have htarget : (μ.map e.symm).map (f ∘ e) = μ.map f := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    simp only [ProbabilityMeasure.toMeasure_map,
      Measure.map_map (hf.comp e.continuous).measurable e.symm.continuous.measurable]
    exact congrArg (Measure.map · (μ : Measure (PosReal × PosReal)))
      (funext fun q ↦ congrArg f (e.apply_symm_apply q))
  rw [htarget] at hpush
  refine hpush.congr' (Eventually.of_forall fun n ↦ ProbabilityMeasure.toMeasure_injective ?_)
  simp only [ProbabilityMeasure.toMeasure_map,
    Measure.map_map ((hfs n).comp e.continuous).measurable e.symm.continuous.measurable]
  exact congrArg (Measure.map · (μs n : Measure (PosReal × PosReal)))
    (funext fun q ↦ congrArg (fs n) (e.apply_symm_apply q))

/-! ### 2. Inheritance of the independence preserving property under ultra-discretization -/

private theorem tropScalePairHomeomorph_eq {ε : ℝ} (hε : ε ≠ 0) (p : ℝ × ℝ) :
    tropScalePairHomeomorph hε p =
      (⟨tropScale ε p.1, tropScale_pos ε p.1⟩, ⟨tropScale ε p.2, tropScale_pos ε p.2⟩) := by
  rw [tropScalePairHomeomorph_apply]
  exact Prod.ext (Subtype.ext (tropScaleHomeomorph_apply_coe hε p.1))
    (Subtype.ext (tropScaleHomeomorph_apply_coe hε p.2))

private theorem tropConj_eq_homeomorph {ε : ℝ} (hε : ε ≠ 0)
    (G : PosReal × PosReal → PosReal × PosReal) :
    (fun p : ℝ × ℝ ↦
      let q := G (⟨tropScale ε p.1, tropScale_pos ε p.1⟩,
        ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
      (tropUnscale ε q.1.1, tropUnscale ε q.2.1)) =
      (tropScalePairHomeomorph hε).symm ∘ G ∘ tropScalePairHomeomorph hε := by
  funext p
  simp only [Function.comp_apply, ← tropScalePairHomeomorph_eq hε p,
    tropScalePairHomeomorph_symm_apply]

/-- If positive-orthant continuous maps `Fs ε : PosReal × PosReal → PosReal × PosReal` (`ε > 0`)
have tropical conjugations `S_ε⁻¹ ∘ Fs ε ∘ S_ε` converging uniformly on compact subsets of `ℝ × ℝ`
as `ε ↓ 0` to `F : ℝ × ℝ → ℝ × ℝ`, then the limit map `F` is continuous on `ℝ × ℝ`. -/
theorem continuous_of_tendstoUniformlyOn_compact_tropConj
    {Fs : ℝ → PosReal × PosReal → PosReal × PosReal}
    {F : ℝ × ℝ → ℝ × ℝ}
    (hFs : ∀ ⦃ε : ℝ⦄, 0 < ε → Continuous (Fs ε))
    (hunif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦
          let q := Fs ε (⟨tropScale ε p.1, tropScale_pos ε p.1⟩,
            ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
          (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
        F (𝓝[>] (0 : ℝ)) K) :
    Continuous F := by
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  rw [continuous_iff_continuousAt]
  intro p₀
  let K : Set (ℝ × ℝ) := Metric.closedBall p₀ 1
  have hK : IsCompact K := isCompact_closedBall p₀ 1
  have hcont_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ContinuousOn
        (fun p : ℝ × ℝ ↦
          let q := Fs ε (⟨tropScale ε p.1, tropScale_pos ε p.1⟩,
            ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
          (tropUnscale ε q.1.1, tropUnscale ε q.2.1)) K := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [tropConj_eq_homeomorph hε.ne' (Fs ε)]
    exact ((tropScalePairHomeomorph hε.ne').symm.continuous.comp
      ((hFs hε).comp (tropScalePairHomeomorph hε.ne').continuous)).continuousOn
  exact ((hunif K hK).continuousOn hcont_ev.frequently).continuousAt
    (Metric.closedBall_mem_nhds p₀ zero_lt_one)

/-- Inheritance of product-distribution pushforward identities under ultra-discretization: if
`(Fs ε)_*(μs ε × νs ε) = μs' ε × νs' ε` holds for all sufficiently small `ε > 0`,
`S_ε⁻¹ ∘ Fs ε ∘ S_ε` converges uniformly on compact subsets of `ℝ × ℝ` to `F`, and `μ, ν, μ', ν'`
are the ultra-discretizations of `μs, νs, μs', νs'`, respectively, then `F_*(μ × ν) = μ' × ν'`. -/
theorem ultraDiscretization_preserves_ip
    {Fs : ℝ → PosReal × PosReal → PosReal × PosReal}
    {F : ℝ × ℝ → ℝ × ℝ}
    {μs νs μs' νs' : ℝ → ProbabilityMeasure PosReal}
    {μ ν μ' ν' : ProbabilityMeasure ℝ}
    (hFs : ∀ ⦃ε : ℝ⦄, 0 < ε → Continuous (Fs ε))
    (hIP : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (((μs ε).prod (νs ε) : ProbabilityMeasure (PosReal × PosReal)) :
        Measure (PosReal × PosReal)).map (Fs ε) =
        (((μs' ε).prod (νs' ε) : ProbabilityMeasure (PosReal × PosReal)) :
          Measure (PosReal × PosReal)))
    (hunif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦
          let q := Fs ε (⟨tropScale ε p.1, tropScale_pos ε p.1⟩,
            ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
          (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
        F (𝓝[>] (0 : ℝ)) K)
    (hμ : IsUltraDiscretizationDist μs μ)
    (hν : IsUltraDiscretizationDist νs ν)
    (hμ' : IsUltraDiscretizationDist μs' μ')
    (hν' : IsUltraDiscretizationDist νs' ν') :
    (((μ.prod ν : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)).map F) =
      ((μ'.prod ν' : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) := by
  have _ : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hF : Continuous F := continuous_of_tendstoUniformlyOn_compact_tropConj hFs hunif
  let Fbar : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε p ↦
    let q := Fs ε (⟨tropScale ε p.1, tropScale_pos ε p.1⟩,
      ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
    (tropUnscale ε q.1.1, tropUnscale ε q.2.1)
  let G : ℝ → ℝ × ℝ → ℝ × ℝ := fun ε ↦ if 0 < ε then Fbar ε else F
  have hG_cont : ∀ ε, Continuous (G ε) := fun ε ↦ by
    dsimp only [G]
    split_ifs with hε
    · dsimp only [Fbar]
      rw [tropConj_eq_homeomorph hε.ne' (Fs ε)]
      exact (tropScalePairHomeomorph hε.ne').symm.continuous.comp
        ((hFs hε).comp (tropScalePairHomeomorph hε.ne').continuous)
    · exact hF
  have hG_unif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn G F (𝓝[>] (0 : ℝ)) K := fun K hK ↦ by
    refine (hunif K hK).congr ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε) p _
    dsimp only [G]
    rw [ite_eq_left hε]
  rw [isUltraDiscretizationDist_iff] at hμ hν hμ' hν'
  have hlhs := MeasureTheory.ProbabilityMeasure.tendsto_map_prod_of_tendstoUniformlyOn_compact
    hμ hν hG_cont hF hG_unif
  have hrhs : Tendsto
      (fun ε : ℝ ↦
        ((μs' ε).map (fun y : PosReal ↦ tropUnscale ε y.1)).prod
          ((νs' ε).map (fun y : PosReal ↦ tropUnscale ε y.1)))
      (𝓝[>] (0 : ℝ)) (𝓝 (μ'.prod ν')) :=
    (ProbabilityMeasure.continuous_prod (α := ℝ) (β := ℝ)).continuousAt.tendsto.comp
      ((hμ'.prodMk hν').mono_right nhds_prod_eq.ge)
  have hev_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((((μs ε).map (fun y : PosReal ↦ tropUnscale ε y.1)).prod
          ((νs ε).map (fun y : PosReal ↦ tropUnscale ε y.1))).map (G ε)) =
        ((μs' ε).map (fun y : PosReal ↦ tropUnscale ε y.1)).prod
          ((νs' ε).map (fun y : PosReal ↦ tropUnscale ε y.1)) := by
    filter_upwards [self_mem_nhdsWithin, hIP] with ε (hε : 0 < ε) hIPε
    refine ProbabilityMeasure.toMeasure_injective ?_
    let u : PosReal → ℝ := fun y ↦ tropUnscale ε y.1
    have hu_eq : u = (tropScaleHomeomorph hε.ne').symm :=
      funext fun y ↦ (tropScaleHomeomorph_symm_apply hε.ne' y).symm
    have hu : Measurable u := hu_eq ▸ (tropScaleHomeomorph hε.ne').symm.continuous.measurable
    let E : (ℝ × ℝ) ≃ₜ (PosReal × PosReal) := tropScalePairHomeomorph hε.ne'
    have hE_symm : Prod.map u u = (E.symm : PosReal × PosReal → ℝ × ℝ) :=
      funext fun ⟨q₁, q₂⟩ ↦ (tropScalePairHomeomorph_symm_apply hε.ne' (q₁, q₂)).symm
    have hGε : G ε = E.symm ∘ Fs ε ∘ E := by
      dsimp only [G]
      rw [ite_eq_left hε]
      exact tropConj_eq_homeomorph hε.ne' (Fs ε)
    rw [ProbabilityMeasure.map_prod_map (μs ε) (νs ε) hu hu,
      ProbabilityMeasure.map_prod_map (μs' ε) (νs' ε) hu hu, hE_symm]
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [hGε,
      Measure.map_map (E.symm.continuous.comp ((hFs hε).comp E.continuous)).measurable
        E.symm.continuous.measurable]
    have hcomp : (E.symm ∘ Fs ε ∘ E) ∘ E.symm = E.symm ∘ Fs ε :=
      funext fun q ↦ by simp only [Function.comp_apply, E.apply_symm_apply]
    rw [hcomp, ← Measure.map_map E.symm.continuous.measurable (hFs hε).measurable, hIPε]
  have hprob_eq : (μ.prod ν).map F = μ'.prod ν' :=
    tendsto_nhds_unique (hlhs.congr' hev_eq) hrhs
  exact congrArg ProbabilityMeasure.toMeasure hprob_eq

/-- `ProbabilityMeasure`-level formulation of `ultraDiscretization_preserves_ip`. -/
theorem ultraDiscretization_preserves_ip_prob
    {Fs : ℝ → PosReal × PosReal → PosReal × PosReal}
    {F : ℝ × ℝ → ℝ × ℝ}
    {μs νs μs' νs' : ℝ → ProbabilityMeasure PosReal}
    {μ ν μ' ν' : ProbabilityMeasure ℝ}
    (hFs : ∀ ⦃ε : ℝ⦄, 0 < ε → Continuous (Fs ε))
    (hIP : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ((μs ε).prod (νs ε)).map (Fs ε) = (μs' ε).prod (νs' ε))
    (hunif : ∀ K : Set (ℝ × ℝ), IsCompact K →
      TendstoUniformlyOn
        (fun ε (p : ℝ × ℝ) ↦
          let q := Fs ε (⟨tropScale ε p.1, tropScale_pos ε p.1⟩,
            ⟨tropScale ε p.2, tropScale_pos ε p.2⟩)
          (tropUnscale ε q.1.1, tropUnscale ε q.2.1))
        F (𝓝[>] (0 : ℝ)) K)
    (hμ : IsUltraDiscretizationDist μs μ)
    (hν : IsUltraDiscretizationDist νs ν)
    (hμ' : IsUltraDiscretizationDist μs' μ')
    (hν' : IsUltraDiscretizationDist νs' ν') :
    (μ.prod ν).map F = μ'.prod ν' := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  rw [ProbabilityMeasure.toMeasure_map]
  exact ultraDiscretization_preserves_ip hFs
    (hIP.mono fun ε hε ↦ by
      simpa only [ProbabilityMeasure.toMeasure_map] using
        congrArg ProbabilityMeasure.toMeasure hε)
    hunif hμ hν hμ' hν'

/-! ### 3. One-dimensional `tropUnscale` density pushforward formula -/

private theorem map_tropUnscale_withDensity_of_neg {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf0 : ∀ y < 0, f y = 0) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).map (tropUnscale ε) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (ε⁻¹ * tropScale ε x * f (tropScale ε x)) := by
  have himg : tropScale ε '' (Set.univ : Set ℝ) = Set.Ioi 0 := by
    ext y
    refine ⟨fun ⟨x, _, hxy⟩ ↦ hxy ▸ tropScale_pos ε x, fun hy ↦ ?_⟩
    exact ⟨tropUnscale ε y, trivial, tropScale_tropUnscale hε.ne' hy⟩
  have hinj : InjOn (tropScale ε) Set.univ := fun x₁ _ x₂ _ h12 ↦ by
    have h := congrArg (tropUnscale ε) h12
    rwa [tropUnscale_tropScale hε.ne', tropUnscale_tropScale hε.ne'] at h
  have hderiv : ∀ x ∈ (Set.univ : Set ℝ),
      HasDerivWithinAt (tropScale ε) (-ε⁻¹ * tropScale ε x) Set.univ x := fun x _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -ε⁻¹ * x) (-ε⁻¹ * 1) x :=
      (hasDerivAt_id' x).const_mul (-ε⁻¹)
    rw [mul_one] at hlin
    have hd := hlin.exp
    rw [← funext (tropScale_def ε), mul_comm, ← tropScale_def] at hd
    exact hd.hasDerivWithinAt
  have hjac := TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul
    (f := fun y ↦ ENNReal.ofReal (f y)) MeasurableSet.univ hderiv hinj
  rw [Measure.restrict_univ, himg] at hjac
  have hrhs_eq : (volume.restrict (Set.Ioi (0 : ℝ))).withDensity
      (fun y ↦ ENNReal.ofReal (f y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (f y)) := by
    rw [← withDensity_indicator measurableSet_Ioi]
    refine withDensity_congr_ae ?_
    have hae0 : ∀ᵐ y : ℝ ∂volume, y ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [hae0] with y hy0
    rcases lt_or_gt_of_ne hy0 with hy | hy
    · rw [indicator_of_notMem (not_lt.mpr hy.le), hf0 y hy, ENNReal.ofReal_zero]
    · exact indicator_of_mem hy _
  rw [hrhs_eq] at hjac
  have hmap := congrArg (fun m : Measure ℝ ↦ m.map (tropUnscale ε)) hjac.symm
  rw [Measure.map_map (measurable_tropUnscale ε) (continuous_tropScale ε).measurable] at hmap
  have hcomp : tropUnscale ε ∘ tropScale ε = id :=
    funext fun x ↦ tropUnscale_tropScale hε.ne' x
  rw [hcomp, Measure.map_id] at hmap
  refine hmap.trans (congrArg (volume.withDensity ·) (funext fun x ↦ ?_))
  have hpos : 0 < ε⁻¹ * tropScale ε x := mul_pos (inv_pos.mpr hε) (tropScale_pos ε x)
  have habs : |-ε⁻¹ * tropScale ε x| = ε⁻¹ * tropScale ε x := by
    rw [neg_mul, abs_neg, abs_of_pos hpos]
  rw [habs, ← ENNReal.ofReal_mul hpos.le]

/-- Pushing forward a Lebesgue density `f` vanishing on `(-∞, 0]` along `tropUnscale ε` (`ε > 0`)
yields the Lebesgue density `x ↦ ε⁻¹ * tropScale ε x * f (tropScale ε x)` on `ℝ`. -/
theorem map_tropUnscale_withDensity_ofReal {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf0 : ∀ y ≤ 0, f y = 0) :
    (volume.withDensity fun y ↦ ENNReal.ofReal (f y)).map (tropUnscale ε) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (ε⁻¹ * tropScale ε x * f (tropScale ε x)) :=
  map_tropUnscale_withDensity_of_neg hε fun y hy ↦ hf0 y hy.le

/-- Pushing forward `posRealProbOfMeasure ν hpos` along `y ↦ tropUnscale ε y.1` agrees as a Borel
measure on `ℝ` with `ν.map (tropUnscale ε)`. -/
theorem map_tropUnscale_posRealProbOfMeasure (ε : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hpos : ν (Set.Iic 0) = 0) :
    (((posRealProbOfMeasure ν hpos).map (fun y : PosReal ↦ tropUnscale ε y.1) :
      ProbabilityMeasure ℝ) : Measure ℝ) = ν.map (tropUnscale ε) := by
  rw [ProbabilityMeasure.toMeasure_map]
  have hcomp : (fun y : PosReal ↦ tropUnscale ε y.1) = tropUnscale ε ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map (measurable_tropUnscale ε) measurable_subtype_coe,
    map_subtype_val_posRealProbOfMeasure ν hpos]

/-- Explicit `withDensity` pushforward formula for `posRealProbOfMeasure` of a Lebesgue density
vanishing on `(-∞, 0]` under `tropUnscale ε` (`ε > 0`). -/
theorem map_tropUnscale_posRealProbOfMeasure_withDensity {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ} (hf0 : ∀ y ≤ 0, f y = 0)
    [IsProbabilityMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y))]
    (hpos : (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) (Set.Iic 0) = 0) :
    (((posRealProbOfMeasure (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) hpos).map
      (fun y : PosReal ↦ tropUnscale ε y.1) : ProbabilityMeasure ℝ) : Measure ℝ) =
      volume.withDensity fun x ↦
        ENNReal.ofReal (ε⁻¹ * tropScale ε x * f (tropScale ε x)) := by
  rw [map_tropUnscale_posRealProbOfMeasure, map_tropUnscale_withDensity_ofReal hε hf0]

/-! ### 4. Shared analytic and measure-theoretic helpers for distribution limits -/

private def posRealDiracOne : ProbabilityMeasure PosReal :=
  ⟨Measure.dirac ⟨1, zero_lt_one⟩, Measure.dirac.isProbabilityMeasure⟩

private theorem posReal_probMeasure_eq_of_map_subtype_val
    {ν₁ ν₂ : ProbabilityMeasure PosReal}
    (h : ((ν₁ : Measure PosReal).map Subtype.val) = ((ν₂ : Measure PosReal).map Subtype.val)) :
    ν₁ = ν₂ := by
  refine ProbabilityMeasure.toMeasure_injective ?_
  have hemb : MeasurableEmbedding (Subtype.val : PosReal → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ioi
  rw [← hemb.comap_map (ν₁ : Measure PosReal), h, hemb.comap_map (ν₂ : Measure PosReal)]

private theorem isUltraDiscretizationDist_congr
    {μs₁ μs₂ : ℝ → ProbabilityMeasure PosReal} {μ : ProbabilityMeasure ℝ}
    (h : IsUltraDiscretizationDist μs₁ μ)
    (heq : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ((μs₂ ε : Measure PosReal).map Subtype.val) =
        ((μs₁ ε : Measure PosReal).map Subtype.val)) :
    IsUltraDiscretizationDist μs₂ μ := by
  rw [isUltraDiscretizationDist_iff] at h ⊢
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [posReal_probMeasure_eq_of_map_subtype_val (heq hε)]

private theorem integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    [hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f x))] :
    Integrable f ∧ ∫ x, f x = 1 := by
  have huniv : ∫⁻ x, ENNReal.ofReal (f x) = 1 := by
    have hu := hprob.measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hu
  have hint : Integrable f :=
    ⟨hf_meas.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf_nn)).mpr (huniv ▸ ENNReal.one_lt_top)⟩
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)] at huniv
  exact ENNReal.ofReal_eq_one.mp huniv

private theorem tendsto_div_nhdsGT_zero_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c / ε) (𝓝[>] (0 : ℝ)) atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  rcases le_or_gt M 0 with hM | hM
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact hM.trans (div_pos hc hε).le
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (div_pos hc hM)] with ε hball (hε : 0 < ε)
    have hlt : ε < c / M := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε] using hball
    exact (le_div_iff₀ hε).mpr
      ((mul_lt_mul_of_pos_left hlt hM).le.trans_eq (mul_div_cancel₀ c hM.ne'))

private theorem tendsto_exp_neg_exp_neg_div {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ ↦ Real.exp (-Real.exp (-u / ε))) (𝓝[>] (0 : ℝ))
      (𝓝 (if 0 < u then 1 else 0)) := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [ite_eq_right (not_lt_of_gt hlt)]
    have h1 : Tendsto (fun ε : ℝ ↦ (-u) / ε) (𝓝[>] (0 : ℝ)) atTop :=
      tendsto_div_nhdsGT_zero_atTop (neg_pos.mpr hlt)
    have h2 : Tendsto (fun ε : ℝ ↦ -Real.exp (-u / ε)) (𝓝[>] (0 : ℝ)) atBot := by
      simpa only [Function.comp_def, neg_div] using
        tendsto_neg_atTop_atBot.comp (Real.tendsto_exp_atTop.comp h1)
    simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp h2
  · rw [ite_eq_left hgt]
    have h1 : Tendsto (fun ε : ℝ ↦ -(u / ε)) (𝓝[>] (0 : ℝ)) atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_div_nhdsGT_zero_atTop hgt)
    have h2 : Tendsto (fun ε : ℝ ↦ -Real.exp (-u / ε)) (𝓝[>] (0 : ℝ)) (𝓝 (-0)) := by
      simpa only [Function.comp_def, neg_div] using (Real.tendsto_exp_atBot.comp h1).neg
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp h2

private theorem exp_neg_exp_neg_div_le {ε r : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r)
    {u : ℝ} (hu : u ≠ 0) :
    Real.exp (-Real.exp (-u / ε)) ≤
      max 1 (Real.exp (r * (Real.log r - 1))) *
        ((if u < 0 then Real.exp (r * u) else 0) + (if 0 < u then 1 else 0)) := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), add_zero]
    have hdiv : -u ≤ -u / ε := by
      simpa only [div_one] using div_le_div_of_nonneg_left (neg_pos.mpr hlt).le hε0 hε1
    have hexp_le : Real.exp (-u) ≤ Real.exp (-u / ε) := Real.exp_le_exp.mpr hdiv
    have hlin : -u - Real.log r + 1 ≤ Real.exp (-u) / r := by
      simpa only [Real.exp_sub, Real.exp_log hr] using Real.add_one_le_exp (-u - Real.log r)
    have hmul : (-u - Real.log r + 1) * r ≤ Real.exp (-u / ε) :=
      ((le_div_iff₀ hr).mp hlin).trans hexp_le
    have hneg : -Real.exp (-u / ε) ≤ r * (Real.log r - 1) + r * u := by linarith
    calc Real.exp (-Real.exp (-u / ε))
        ≤ Real.exp (r * (Real.log r - 1) + r * u) := Real.exp_le_exp.mpr hneg
      _ = Real.exp (r * (Real.log r - 1)) * Real.exp (r * u) := Real.exp_add _ _
      _ ≤ max 1 (Real.exp (r * (Real.log r - 1))) * Real.exp (r * u) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_add, mul_one]
    exact (Real.exp_le_one_iff.mpr (by linarith [Real.exp_pos (-u / ε)])).trans
      (le_max_left _ _)

private theorem tendsto_rpow_one_add_exp_neg_div (s : ℝ) {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (1 + Real.exp (-u / ε)) ^ (-ε * s)) (𝓝[>] (0 : ℝ))
      (𝓝 ((if u < 0 then Real.exp (s * u) else 0) + (if 0 < u then 1 else 0))) := by
  have hexp_zero : Tendsto (fun ε : ℝ ↦ -ε * s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (continuous_id.continuousAt (x := 0))
    simpa only [neg_zero, zero_mul] using h0.neg.mul_const s
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), add_zero]
    have hbase : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (u / ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun ε : ℝ ↦ -((-u) / ε)) (𝓝[>] (0 : ℝ)) atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_div_nhdsGT_zero_atTop (neg_pos.mpr hlt))
      have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (u / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Function.comp_def, neg_div, neg_neg] using Real.tendsto_exp_atBot.comp h1
      simpa only [add_zero] using tendsto_const_nhds.add h2
    have hrpow : Tendsto (fun ε : ℝ ↦ (1 + Real.exp (u / ε)) ^ (-ε * s)) (𝓝[>] (0 : ℝ))
        (𝓝 1) := by
      simpa only [Real.one_rpow] using hbase.rpow hexp_zero (Or.inl one_ne_zero)
    have hmul : Tendsto (fun ε : ℝ ↦ Real.exp (s * u) * (1 + Real.exp (u / ε)) ^ (-ε * s))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.exp (s * u))) := by
      simpa only [mul_one] using hrpow.const_mul (Real.exp (s * u))
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hfac : 1 + Real.exp (-u / ε) = Real.exp (-u / ε) * (1 + Real.exp (u / ε)) := by
      rw [mul_add, mul_one, ← Real.exp_add,
        show -u / ε + u / ε = 0 by ring, Real.exp_zero, add_comm]
    rw [hfac, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
      show (-u / ε) * (-ε * s) = s * u by field_simp [hε.ne']]
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_add]
    have hbase : Tendsto (fun ε : ℝ ↦ 1 + Real.exp (-u / ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      have h1 : Tendsto (fun ε : ℝ ↦ -(u / ε)) (𝓝[>] (0 : ℝ)) atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_div_nhdsGT_zero_atTop hgt)
      have h2 : Tendsto (fun ε : ℝ ↦ Real.exp (-u / ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Function.comp_def, neg_div] using Real.tendsto_exp_atBot.comp h1
      simpa only [add_zero] using tendsto_const_nhds.add h2
    simpa only [Real.one_rpow] using hbase.rpow hexp_zero (Or.inl one_ne_zero)

private theorem rpow_le_two_rpow_abs {w t s : ℝ} (hw1 : 1 ≤ w) (hw2 : w ≤ 2)
    (ht : |t| ≤ |s|) : w ^ t ≤ max 1 ((2 : ℝ) ^ |s|) := by
  rcases le_or_gt 0 t with ht0 | ht0
  · have h1 : w ^ t ≤ (2 : ℝ) ^ t := Real.rpow_le_rpow (by linarith) hw2 ht0
    have h2 : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ |s| :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) ((le_abs_self t).trans ht)
    exact (h1.trans h2).trans (le_max_right _ _)
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hw1 ht0.le).trans (le_max_left _ _)

private theorem rpow_one_add_exp_neg_div_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (s : ℝ)
    {u : ℝ} (hu : u ≠ 0) :
    (1 + Real.exp (-u / ε)) ^ (-ε * s) ≤
      max 1 ((2 : ℝ) ^ |s|) *
        ((if u < 0 then Real.exp (s * u) else 0) + (if 0 < u then 1 else 0)) := by
  have htabs : |-ε * s| ≤ |s| := by
    rw [abs_mul, abs_neg, abs_of_pos hε0]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hε1 (abs_nonneg s)
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt), add_zero]
    have hfac : 1 + Real.exp (-u / ε) = Real.exp (-u / ε) * (1 + Real.exp (u / ε)) := by
      rw [mul_add, mul_one, ← Real.exp_add,
        show -u / ε + u / ε = 0 by ring, Real.exp_zero, add_comm]
    have hb : (1 + Real.exp (u / ε)) ^ (-ε * s) ≤ max 1 ((2 : ℝ) ^ |s|) := by
      refine rpow_le_two_rpow_abs (by linarith [Real.exp_pos (u / ε)]) ?_ htabs
      have hexp1 : Real.exp (u / ε) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos hlt hε0).le
      linarith
    calc (1 + Real.exp (-u / ε)) ^ (-ε * s)
        = Real.exp (s * u) * (1 + Real.exp (u / ε)) ^ (-ε * s) := by
          rw [hfac, Real.mul_rpow (Real.exp_pos _).le (by positivity), ← Real.exp_mul,
            show (-u / ε) * (-ε * s) = s * u by field_simp [hε0.ne']]
      _ ≤ Real.exp (s * u) * max 1 ((2 : ℝ) ^ |s|) :=
          mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
      _ = max 1 ((2 : ℝ) ^ |s|) * Real.exp (s * u) := mul_comm _ _
  · rw [ite_eq_right (not_lt_of_gt hgt), ite_eq_left hgt, zero_add, mul_one]
    refine rpow_le_two_rpow_abs (by linarith [Real.exp_pos (-u / ε)]) ?_ htabs
    have hexp1 : Real.exp (-u / ε) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hgt) hε0).le
    linarith

private theorem exp_mul_le_const_mul_mExpBKernel (lam a' b' P Q x : ℝ)
    {A B C₁ C₂ : ℝ} (hB_nn : 0 ≤ B) (hC₁_nn : 0 ≤ C₁)
    (hA : A ≤ C₁ * ((if x + P < 0 then Real.exp ((a' + lam / 2) * (x + P)) else 0) +
      (if 0 < x + P then 1 else 0)))
    (hB : B ≤ C₂ * ((if Q - x < 0 then Real.exp ((b' - lam / 2) * (Q - x)) else 0) +
      (if 0 < Q - x then 1 else 0))) :
    Real.exp (-lam * x) * A * B ≤ (C₁ * C₂) * mExpBKernel lam a' b' P Q x := by
  have h1 : ((if x + P < 0 then Real.exp ((a' + lam / 2) * (x + P)) else 0) +
      (if 0 < x + P then (1 : ℝ) else 0)) =
      (if x < -P then Real.exp ((a' + lam / 2) * (x + P)) else 0) +
        (if -P < x then 1 else 0) :=
    congrArg₂ (· + ·)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
  have h2 : ((if Q - x < 0 then Real.exp ((b' - lam / 2) * (Q - x)) else 0) +
      (if 0 < Q - x then (1 : ℝ) else 0)) =
      (if x < Q then 1 else 0) +
        (if Q < x then Real.exp (-(b' - lam / 2) * (x - Q)) else 0) := by
    rw [add_comm]
    exact congrArg₂ (· + ·)
      (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
      (by
        rw [show (b' - lam / 2) * (Q - x) = -(b' - lam / 2) * (x - Q) by ring]
        exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
  rw [h1] at hA
  rw [h2] at hB
  rw [mExpBKernel_def]
  have hL_nn : 0 ≤ C₁ * ((if x < -P then Real.exp ((a' + lam / 2) * (x + P)) else 0) +
      (if -P < x then 1 else 0)) :=
    mul_nonneg hC₁_nn (add_nonneg (by split_ifs <;> positivity) (by split_ifs <;> positivity))
  calc Real.exp (-lam * x) * A * B
      ≤ Real.exp (-lam * x) *
          (C₁ * ((if x < -P then Real.exp ((a' + lam / 2) * (x + P)) else 0) +
            (if -P < x then 1 else 0))) *
          (C₂ * ((if x < Q then 1 else 0) +
            (if Q < x then Real.exp (-(b' - lam / 2) * (x - Q)) else 0))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hA (Real.exp_pos _).le) hB
          hB_nn (mul_nonneg (Real.exp_pos _).le hL_nn)
    _ = (C₁ * C₂) *
          (Real.exp (-lam * x) *
            ((if x < -P then Real.exp ((a' + lam / 2) * (x + P)) else 0) +
              (if -P < x then 1 else 0)) *
            ((if x < Q then 1 else 0) +
              (if Q < x then Real.exp (-(b' - lam / 2) * (x - Q)) else 0))) := by ring

private theorem map_tropUnscale_eq_withDensity_div {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c)
    {μ : ProbabilityMeasure PosReal} {f h : ℝ → ℝ}
    (hsub : ((μ : Measure PosReal).map Subtype.val) =
      volume.withDensity fun y ↦ ENNReal.ofReal (f y))
    (hf0 : ∀ y ≤ 0, f y = 0)
    (hh_meas : Measurable h) (hh_nn : ∀ x, 0 ≤ h x)
    (hfeq : ∀ x, ε⁻¹ * tropScale ε x * f (tropScale ε x) = c * h x) :
    (((μ.map (fun y : PosReal ↦ tropUnscale ε y.1) : ProbabilityMeasure ℝ) : Measure ℝ)) =
      volume.withDensity fun x ↦ ENNReal.ofReal (h x / ∫ y, h y) := by
  have hm_eq : (((μ.map (fun y : PosReal ↦ tropUnscale ε y.1) : ProbabilityMeasure ℝ) :
      Measure ℝ)) = volume.withDensity fun x ↦ ENNReal.ofReal (c * h x) := by
    rw [ProbabilityMeasure.toMeasure_map]
    have hcomp : (fun y : PosReal ↦ tropUnscale ε y.1) = tropUnscale ε ∘ Subtype.val := rfl
    rw [hcomp, ← Measure.map_map (measurable_tropUnscale ε) measurable_subtype_coe, hsub,
      map_tropUnscale_withDensity_ofReal hε hf0]
    congr 1; ext x; rw [hfeq x]
  have _ : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (c * h x)) := by
    rw [← hm_eq]; infer_instance
  obtain ⟨_, hint1⟩ := integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity
    (f := fun x ↦ c * h x) (by fun_prop) (fun x ↦ mul_nonneg hc.le (hh_nn x))
  rw [integral_const_mul] at hint1
  have hZ : ∫ y, h y = c⁻¹ := by
    apply mul_left_cancel₀ hc.ne'
    rw [hint1, mul_inv_cancel₀ hc.ne']
  refine hm_eq.trans ?_
  congr 1; ext x; rw [hZ, div_inv_eq_mul, mul_comm]

private theorem isUltraDiscretizationDist_of_unnormalized_dom
    {μs : ℝ → ProbabilityMeasure PosReal} {μ : ProbabilityMeasure ℝ}
    {h : ℝ → ℝ → ℝ} {h₀ G : ℝ → ℝ}
    (hh_meas : ∀ ⦃ε : ℝ⦄, 0 < ε → Measurable (h ε))
    (hh_nn : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ x, 0 ≤ h ε x)
    (hh₀_meas : Measurable h₀) (hh₀_nn : ∀ x, 0 ≤ h₀ x) (hh₀_int : Integrable h₀)
    (hG_int : Integrable G) (hG_nn : ∀ x, 0 ≤ G x)
    (hdom : ∀ ⦃ε : ℝ⦄, 0 < ε → ε ≤ 1 → ∀ᵐ x ∂volume, h ε x ≤ G x)
    (hlim : ∀ᵐ x ∂volume, Tendsto (fun ε ↦ h ε x) (𝓝[>] (0 : ℝ)) (𝓝 (h₀ x)))
    (hpos : 0 < ∫ x, h₀ x)
    (hmap : ∀ ⦃ε : ℝ⦄, 0 < ε →
      (((μs ε).map (fun y : PosReal ↦ tropUnscale ε y.1) : ProbabilityMeasure ℝ) : Measure ℝ) =
        volume.withDensity fun x ↦ ENNReal.ofReal (h ε x / ∫ y, h ε y))
    (hμ_eq : (μ : Measure ℝ) = volume.withDensity fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y)) :
    IsUltraDiscretizationDist μs μ := by
  rw [isUltraDiscretizationDist_iff, Filter.tendsto_iff_seq_tendsto]
  intro εs hεs
  obtain ⟨hεs_zero, hεs_pos⟩ := tendsto_nhdsWithin_iff.mp hεs
  have hεs_le1 : ∀ᶠ n in atTop, εs n ≤ 1 := by
    filter_upwards [hεs_zero (Iio_mem_nhds zero_lt_one)] with _ h
    exact h.le
  let hn : ℕ → ℝ → ℝ := fun n x ↦ if 0 < εs n ∧ εs n ≤ 1 then h (εs n) x else h₀ x
  let G' : ℝ → ℝ := fun x ↦ G x + h₀ x
  have hn_meas : ∀ n, AEStronglyMeasurable (hn n) volume := fun n ↦ by
    dsimp only [hn]
    split_ifs with hnε
    · exact (hh_meas hnε.1).aestronglyMeasurable
    · exact hh₀_meas.aestronglyMeasurable
  have hn_nn : ∀ n, 0 ≤ᵐ[volume] hn n := fun n ↦ ae_of_all _ fun x ↦ by
    dsimp only [hn]
    split_ifs with hnε
    · exact hh_nn hnε.1 x
    · exact hh₀_nn x
  have hn_dom : ∀ n, ∀ᵐ x ∂volume, hn n x ≤ G' x := fun n ↦ by
    dsimp only [hn, G']
    split_ifs with hnε
    · exact (hdom hnε.1 hnε.2).mono fun x hx ↦ le_add_of_le_of_nonneg hx (hh₀_nn x)
    · exact ae_of_all _ fun x ↦ le_add_of_nonneg_left (hG_nn x)
  have hn_lim : ∀ᵐ x ∂volume, Tendsto (fun n ↦ hn n x) atTop (𝓝 (h₀ x)) := by
    filter_upwards [hlim] with x hx
    refine (hx.comp hεs).congr' ?_
    filter_upwards [hεs_pos, hεs_le1] with n hp hl
    dsimp only [Function.comp_apply, hn]
    rw [ite_eq_left ⟨hp, hl⟩]
  have hdom_thm := MeasureTheory.tendsto_probabilityMeasure_withDensity_unnormalized_of_dom
    hn_meas hn_nn (hG_int.add hh₀_int) hn_dom hn_lim hpos
  have htend := hdom_thm.2.2.1 (fun n ↦ (μs (εs n)).map (fun y : PosReal ↦ tropUnscale (εs n) y.1))
    (by
      filter_upwards [hεs_pos, hεs_le1] with n hp hl
      have heq : hn n = h (εs n) := funext fun x ↦ ite_eq_left ⟨hp, hl⟩
      rw [hmap hp, heq])
  have htarget : @Measure.toProbabilityMeasure ℝ _
      (volume.withDensity fun x ↦ ENNReal.ofReal (h₀ x / ∫ y, h₀ y))
      (isProbabilityMeasure_withDensity_div hh₀_int hh₀_nn hpos) = μ :=
    ProbabilityMeasure.toMeasure_injective (by rw [Measure.coe_toProbabilityMeasure, hμ_eq])
  exact htarget ▸ htend

private theorem tropScale_mul_rpow_sub_one {ε : ℝ} (hε : ε ≠ 0) (lam x : ℝ) :
    tropScale ε x * (tropScale ε x) ^ (lam * ε - 1) = Real.exp (-lam * x) := by
  have hy : 0 < tropScale ε x := tropScale_pos ε x
  calc tropScale ε x * (tropScale ε x) ^ (lam * ε - 1)
      = (tropScale ε x) ^ (1 : ℝ) * (tropScale ε x) ^ (lam * ε - 1) := by rw [Real.rpow_one]
    _ = (tropScale ε x) ^ (1 + (lam * ε - 1)) := (Real.rpow_add hy _ _).symm
    _ = (tropScale ε x) ^ (lam * ε) := by congr 1; ring
    _ = Real.exp (-lam * x) := by
        rw [tropScale_def, ← Real.exp_mul]
        congr 1; field_simp [hε]

private theorem tropScale_mul_tropScale (ε a x : ℝ) :
    tropScale ε a * tropScale ε x = Real.exp (-(x + a) / ε) := by
  rw [tropScale_def, tropScale_def, ← Real.exp_add]; congr 1; ring

private theorem tropScale_mul_inv_tropScale (ε q x : ℝ) :
    tropScale ε q * (tropScale ε x)⁻¹ = Real.exp (-(q - x) / ε) := by
  rw [tropScale_def, tropScale_def, ← Real.exp_neg, ← Real.exp_add]; congr 1; ring

/-! ### 5. Ultra-discretization of Gamma distributions (`Ga_⋆ = sExp`) -/

/-- Bundled `ProbabilityMeasure ℝ` for the shifted exponential distribution `sExp(lam, a)` with
`0 < lam`. -/
def sExpProb {lam : ℝ} (hlam : 0 < lam) (a : ℝ) : ProbabilityMeasure ℝ :=
  ⟨sExpMeasure lam a, isProbabilityMeasure_sExpMeasure hlam a⟩

theorem sExpProb_def {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    sExpProb hlam a = ⟨sExpMeasure lam a, isProbabilityMeasure_sExpMeasure hlam a⟩ := by rfl

@[simp] theorem coe_sExpProb {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    (sExpProb hlam a : Measure ℝ) = sExpMeasure lam a := by rfl

/-- `sExpProb hlam a` is atomless and hence non-Dirac. -/
theorem isNonDirac_sExpProb {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IsNonDirac (sExpProb hlam a) := by
  have _ : NullSingletonClass (sExpProb hlam a : Measure ℝ) := by
    rw [coe_sExpProb, sExpMeasure_def]; infer_instance
  exact IsNonDirac.of_nullSingletonClass (sExpProb hlam a)

/-- Canonical positive-orthant probability family `ε ↦ Ga(lam * ε, S_ε(a))` for `0 < lam` and
`0 < ε`, totalized to `dirac 1` outside the parameter domain. -/
def gaScaledPosProb (lam a ε : ℝ) : ProbabilityMeasure PosReal :=
  if h : 0 < lam ∧ 0 < ε then
    let _ : IsProbabilityMeasure (gaMeasure (lam * ε) (tropScale ε a)) :=
      ProbabilityTheory.isProbabilityMeasure_gammaMeasure (mul_pos h.1 h.2) (tropScale_pos ε a)
    posRealProbOfMeasure (gaMeasure (lam * ε) (tropScale ε a))
      (gaMeasure_Iic_zero (lam * ε) (tropScale ε a))
  else
    posRealDiracOne

@[simp] theorem map_subtype_val_gaScaledPosProb {lam : ℝ} (hlam : 0 < lam) (a : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ((gaScaledPosProb lam a ε : Measure PosReal).map Subtype.val) =
      gaMeasure (lam * ε) (tropScale ε a) := by
  dsimp only [gaScaledPosProb]
  rw [dite_eq_left ⟨hlam, hε⟩]
  let _ : IsProbabilityMeasure (gaMeasure (lam * ε) (tropScale ε a)) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (mul_pos hlam hε) (tropScale_pos ε a)
  exact map_subtype_val_posRealProbOfMeasure _ _

/-- The shifted exponential distribution `sExp(lam, -a)` (`0 < lam`, `a ∈ ℝ`) is the
ultra-discretization of the scaled Gamma family `Ga(lam * ε, S_ε(a))`. -/
theorem isUltraDiscretizationDist_ga_sExp {lam : ℝ} (hlam : 0 < lam) (a : ℝ) :
    IsUltraDiscretizationDist (gaScaledPosProb lam a) (sExpProb hlam (-a)) := by
  rw [isUltraDiscretizationDist_iff]
  let f : ℝ → ℝ → ℝ := fun ε x ↦
    if 0 < ε then
      ε⁻¹ * tropScale ε x *
        ProbabilityTheory.gammaPDFReal (lam * ε) (tropScale ε a) (tropScale ε x)
    else sExpPDFReal lam (-a) x
  have hg_meas : Measurable (sExpPDFReal lam (-a)) := by
    have heq : sExpPDFReal lam (-a) = fun x ↦ sExpKernel lam (-a) x / sExpNormConst lam (-a) :=
      funext fun x ↦ by rw [sExpPDFReal_def, ite_eq_left hlam]
    rw [heq]
    exact (measurable_sExpKernel lam (-a)).div_const _
  have hg_nn : ∀ x, 0 ≤ sExpPDFReal lam (-a) x := fun x ↦ by
    rw [sExpPDFReal_def, ite_eq_left hlam]
    exact div_nonneg (sExpKernel_nonneg lam (-a) x) (sExpNormConst_pos hlam (-a)).le
  have _ : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (sExpPDFReal lam (-a) x)) := by
    rw [← sExpMeasure_def]
    exact isProbabilityMeasure_sExpMeasure hlam (-a)
  obtain ⟨hg_int, hg_one⟩ :=
    integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity hg_meas hg_nn
  have hf_map : ∀ ⦃ε : ℝ⦄, 0 < ε →
      (((gaScaledPosProb lam a ε).map (fun y : PosReal ↦ tropUnscale ε y.1) :
        ProbabilityMeasure ℝ) : Measure ℝ) =
        volume.withDensity fun x ↦ ENNReal.ofReal (f ε x) := fun ε hε ↦ by
    rw [ProbabilityMeasure.toMeasure_map]
    have hcomp : (fun y : PosReal ↦ tropUnscale ε y.1) = tropUnscale ε ∘ Subtype.val := rfl
    have hga : gaMeasure (lam * ε) (tropScale ε a) = volume.withDensity fun y ↦
        ENNReal.ofReal (ProbabilityTheory.gammaPDFReal (lam * ε) (tropScale ε a) y) :=
      TauCeti.Probability.gammaMeasure_eq_withDensity_ofReal _ _
    rw [hcomp, ← Measure.map_map (measurable_tropUnscale ε) measurable_subtype_coe,
      map_subtype_val_gaScaledPosProb hlam a hε, hga,
      map_tropUnscale_withDensity_of_neg hε fun y hy ↦ by
        have h0 := ProbabilityTheory.gammaPDF_of_neg (a := lam * ε) (r := tropScale ε a) hy
        rw [ProbabilityTheory.gammaPDF, ENNReal.ofReal_eq_zero] at h0
        exact le_antisymm h0
          (ProbabilityTheory.gammaPDFReal_nonneg (mul_pos hlam hε) (tropScale_pos ε a) y)]
    congr 1; ext x; dsimp only [f]; rw [ite_eq_left hε]
  have hf_nn : ∀ ε x, 0 ≤ f ε x := fun ε x ↦ by
    dsimp only [f]
    split_ifs with hε
    · exact mul_nonneg (mul_nonneg (inv_pos.mpr hε).le (tropScale_pos ε x).le)
        (ProbabilityTheory.gammaPDFReal_nonneg (mul_pos hlam hε) (tropScale_pos ε a) _)
    · exact hg_nn x
  have hf_int_one : ∀ ε, Integrable (f ε) ∧ ∫ x, f ε x = 1 := fun ε ↦ by
    by_cases hε : 0 < ε
    · have hm : Measurable (f ε) := by
        have heq : f ε = fun x ↦ ε⁻¹ * tropScale ε x *
            ProbabilityTheory.gammaPDFReal (lam * ε) (tropScale ε a) (tropScale ε x) :=
          funext fun x ↦ ite_eq_left hε
        rw [heq]
        exact (measurable_const.mul (continuous_tropScale ε).measurable).mul
          ((ProbabilityTheory.measurable_gammaPDFReal _ _).comp
            (continuous_tropScale ε).measurable)
      have _ : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (f ε x)) := by
        rw [← hf_map hε]; infer_instance
      exact integrable_and_integral_eq_one_of_isProbabilityMeasure_withDensity hm (hf_nn ε)
    · have heq : f ε = sExpPDFReal lam (-a) := funext fun x ↦ ite_eq_right hε
      rw [heq]; exact ⟨hg_int, hg_one⟩
  have hlim : ∀ᵐ x ∂volume,
      Tendsto (fun ε ↦ f ε x) (𝓝[>] (0 : ℝ)) (𝓝 (sExpPDFReal lam (-a) x)) := by
    have hae : ∀ᵐ x : ℝ ∂volume, x ≠ -a := by rw [ae_iff]; simp
    filter_upwards [hae] with x hxa
    have hxa0 : x + a ≠ 0 := fun h ↦ hxa (by linarith)
    have hgamma_lim : Tendsto (fun ε : ℝ ↦ lam * (Real.Gamma (lam * ε + 1))⁻¹)
        (𝓝[>] (0 : ℝ)) (𝓝 lam) := by
      have hc : Continuous fun ε : ℝ ↦ lam * (Real.Gamma (lam * ε + 1))⁻¹ :=
        continuous_const.mul (Real.continuous_inv_Gamma.comp (by fun_prop))
      simpa only [mul_zero, zero_add, Real.Gamma_one, inv_one, mul_one] using
        tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (hc.continuousAt (x := 0))
    have hprod := ((hgamma_lim.mul_const (Real.exp (-lam * a))).mul_const
      (Real.exp (-lam * x))).mul (tendsto_exp_neg_exp_neg_div hxa0)
    have htarget_val : lam * Real.exp (-lam * a) * Real.exp (-lam * x) *
        (if 0 < x + a then (1 : ℝ) else 0) = sExpPDFReal lam (-a) x := by
      rw [sExpPDFReal_eq hlam (-a) x,
        if_congr (show (0 < x + a) ↔ (-a < x) from ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩)
          rfl rfl]
      split_ifs with hlt
      · rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
      · ring
    rw [htarget_val] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    dsimp only [f]
    rw [ite_eq_left hε, TauCeti.Probability.gammaPDFReal_of_nonneg (tropScale_pos ε x).le]
    have hra : (tropScale ε a) ^ (lam * ε) = Real.exp (-lam * a) := by
      rw [tropScale_def, ← Real.exp_mul]; congr 1; field_simp [hε.ne']
    have hgam : Real.Gamma (lam * ε + 1) = (lam * ε) * Real.Gamma (lam * ε) :=
      Real.Gamma_add_one (mul_pos hlam hε).ne'
    have hGpos : 0 < Real.Gamma (lam * ε) := Real.Gamma_pos_of_pos (mul_pos hlam hε)
    have hinv : ε⁻¹ / Real.Gamma (lam * ε) = lam * (Real.Gamma (lam * ε + 1))⁻¹ := by
      rw [hgam]; field_simp [hlam.ne', hε.ne', hGpos.ne']
    calc lam * (Real.Gamma (lam * ε + 1))⁻¹ * Real.exp (-lam * a) * Real.exp (-lam * x) *
            Real.exp (-Real.exp (-(x + a) / ε))
        = (ε⁻¹ / Real.Gamma (lam * ε)) * (tropScale ε a) ^ (lam * ε) *
            (tropScale ε x * (tropScale ε x) ^ (lam * ε - 1)) *
            Real.exp (-(tropScale ε a * tropScale ε x)) := by
            rw [hinv, hra, tropScale_mul_rpow_sub_one hε.ne' lam x, tropScale_mul_tropScale]
      _ = ε⁻¹ * tropScale ε x *
            ((tropScale ε a) ^ (lam * ε) / Real.Gamma (lam * ε) *
              (tropScale ε x) ^ (lam * ε - 1) *
              Real.exp (-(tropScale ε a * tropScale ε x))) := by ring
  have hscheffe := MeasureTheory.tendsto_probabilityMeasure_withDensity_of_tendsto_ae
    (fun ε ↦ (hf_int_one ε).1) hg_int
    (fun ε ↦ ae_of_all _ (hf_nn ε)) (ae_of_all _ hg_nn)
    (fun ε ↦ (hf_int_one ε).2) hg_one hlim
  have hgoal_eq : @Measure.toProbabilityMeasure ℝ _
      (volume.withDensity fun x ↦ ENNReal.ofReal (sExpPDFReal lam (-a) x))
      (MeasureTheory.isProbabilityMeasure_withDensity_ofReal hg_int (ae_of_all _ hg_nn) hg_one) =
      sExpProb hlam (-a) :=
    ProbabilityMeasure.toMeasure_injective
      (by rw [Measure.coe_toProbabilityMeasure, coe_sExpProb, sExpMeasure_def])
  rw [hgoal_eq] at hscheffe
  refine hscheffe.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  exact ProbabilityMeasure.toMeasure_injective
    (by rw [Measure.coe_toProbabilityMeasure, hf_map hε])

/-- Any positive-orthant probability family `μs` whose Borel pushforward to `ℝ` equals
`gaMeasure (lam * ε) (tropScale ε a)` for all `ε > 0` (`0 < lam`) has ultra-discretization
`sExpProb hlam (-a)`. -/
theorem isUltraDiscretizationDist_of_gaMeasure {lam : ℝ} (hlam : 0 < lam) (a : ℝ)
    {μs : ℝ → ProbabilityMeasure PosReal}
    (hμs : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ((μs ε : Measure PosReal).map Subtype.val) = gaMeasure (lam * ε) (tropScale ε a)) :
    IsUltraDiscretizationDist μs (sExpProb hlam (-a)) :=
  isUltraDiscretizationDist_congr (isUltraDiscretizationDist_ga_sExp hlam a) fun ε hε ↦ by
    rw [hμs hε, map_subtype_val_gaScaledPosProb hlam a hε]

/-! ### 6. Ultra-discretization of `gBe'`, `K`, and `GIG` distributions -/

/-- Bundled `ProbabilityMeasure ℝ` for `mExpB(lam, a, b; p, q)` (`-b < lam / 2 < a`). -/
def mExpBProb {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ) :
    ProbabilityMeasure ℝ :=
  ⟨mExpBMeasure lam a b p q, isProbabilityMeasure_mExpBMeasure hba hla p q⟩

theorem mExpBProb_def {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ) :
    mExpBProb hba hla p q =
      ⟨mExpBMeasure lam a b p q, isProbabilityMeasure_mExpBMeasure hba hla p q⟩ := by rfl

@[simp] theorem coe_mExpBProb {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ) :
    (mExpBProb hba hla p q : Measure ℝ) = mExpBMeasure lam a b p q := by rfl

/-- `mExpBProb hba hla p q` is atomless and hence non-Dirac. -/
theorem isNonDirac_mExpBProb {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ) :
    IsNonDirac (mExpBProb hba hla p q) := by
  have _ : NullSingletonClass (mExpBProb hba hla p q : Measure ℝ) := by
    rw [coe_mExpBProb, mExpBMeasure_def]; infer_instance
  exact IsNonDirac.of_nullSingletonClass (mExpBProb hba hla p q)

/-- Bundled `ProbabilityMeasure ℝ` for `mExpK(lam, a, b; p, q)` (`-b < lam / 2`). -/
def mExpKProb {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) : ProbabilityMeasure ℝ :=
  ⟨mExpKMeasure lam a b p q, isProbabilityMeasure_mExpKMeasure hba a p q⟩

theorem mExpKProb_def {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) :
    mExpKProb hba a p q =
      ⟨mExpKMeasure lam a b p q, isProbabilityMeasure_mExpKMeasure hba a p q⟩ := by rfl

@[simp] theorem coe_mExpKProb {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) :
    (mExpKProb hba a p q : Measure ℝ) = mExpKMeasure lam a b p q := by rfl

/-- `mExpKProb hba a p q` is atomless and hence non-Dirac. -/
theorem isNonDirac_mExpKProb {lam b : ℝ} (hba : -b < lam / 2) (a p q : ℝ) :
    IsNonDirac (mExpKProb hba a p q) := by
  have _ : NullSingletonClass (mExpKProb hba a p q : Measure ℝ) := by
    rw [coe_mExpKProb, mExpKMeasure_def]; infer_instance
  exact IsNonDirac.of_nullSingletonClass (mExpKProb hba a p q)

/-- Bundled `ProbabilityMeasure ℝ` for `mExpGIG(lam, a, b; p, q)` (`0 < a + b + p + q`). -/
def mExpGIGProb (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) : ProbabilityMeasure ℝ :=
  ⟨mExpGIGMeasure lam a b p q, isProbabilityMeasure_mExpGIGMeasure lam hsum⟩

theorem mExpGIGProb_def (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) :
    mExpGIGProb lam hsum =
      ⟨mExpGIGMeasure lam a b p q, isProbabilityMeasure_mExpGIGMeasure lam hsum⟩ := by rfl

@[simp] theorem coe_mExpGIGProb (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) :
    (mExpGIGProb lam hsum : Measure ℝ) = mExpGIGMeasure lam a b p q := by rfl

/-- `mExpGIGProb lam hsum` is atomless and hence non-Dirac. -/
theorem isNonDirac_mExpGIGProb (lam : ℝ) {a b p q : ℝ} (hsum : 0 < a + b + p + q) :
    IsNonDirac (mExpGIGProb lam hsum) := by
  have _ : NullSingletonClass (mExpGIGProb lam hsum : Measure ℝ) := by
    rw [coe_mExpGIGProb, mExpGIGMeasure_def]; infer_instance
  exact IsNonDirac.of_nullSingletonClass (mExpGIGProb lam hsum)

/-- Canonical positive-orthant probability family
`ε ↦ gBe'(lam * ε, a * ε, b * ε; S_ε(p), S_ε(q))` for `-b < lam / 2 < a` and `0 < ε`, totalized
to `dirac 1` outside the parameter domain. -/
def gBePrimeScaledPosProb (lam a b p q ε : ℝ) : ProbabilityMeasure PosReal :=
  if h : -b < lam / 2 ∧ lam / 2 < a ∧ 0 < ε then
    let _ : IsProbabilityMeasure
        (gBePrimeMeasure (lam * ε) (a * ε) (b * ε) (tropScale ε p) (tropScale ε q)) :=
      isProbabilityMeasure_gBePrimeMeasure (tropScale_pos ε p) (tropScale_pos ε q)
        (by nlinarith [h.1, h.2.2]) (by nlinarith [h.2.1, h.2.2])
    posRealProbOfMeasure
      (gBePrimeMeasure (lam * ε) (a * ε) (b * ε) (tropScale ε p) (tropScale ε q))
      (gBePrimeMeasure_Iic_zero _ _ _ _ _)
  else
    posRealDiracOne

@[simp] theorem map_subtype_val_gBePrimeScaledPosProb {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((gBePrimeScaledPosProb lam a b p q ε : Measure PosReal).map Subtype.val) =
      gBePrimeMeasure (lam * ε) (a * ε) (b * ε) (tropScale ε p) (tropScale ε q) := by
  dsimp only [gBePrimeScaledPosProb]
  rw [dite_eq_left ⟨hba, hla, hε⟩]
  let _ : IsProbabilityMeasure
      (gBePrimeMeasure (lam * ε) (a * ε) (b * ε) (tropScale ε p) (tropScale ε q)) :=
    isProbabilityMeasure_gBePrimeMeasure (tropScale_pos ε p) (tropScale_pos ε q)
      (by nlinarith) (by nlinarith)
  exact map_subtype_val_posRealProbOfMeasure _ _

/-- Canonical positive-orthant probability family
`ε ↦ K(lam * ε, S_ε(a), b * ε; S_ε(p), S_ε(q))` for `-b < lam / 2` and `0 < ε`, totalized to
`dirac 1` outside the parameter domain. -/
def kummerScaledPosProb (lam a b p q ε : ℝ) : ProbabilityMeasure PosReal :=
  if h : -b < lam / 2 ∧ 0 < ε then
    let _ : IsProbabilityMeasure
        (kummerMeasure (lam * ε) (tropScale ε a) (b * ε) (tropScale ε p) (tropScale ε q)) :=
      isProbabilityMeasure_kummerMeasure (tropScale_pos ε p) (tropScale_pos ε q)
        (tropScale_pos ε a) (by nlinarith [h.1, h.2])
    posRealProbOfMeasure
      (kummerMeasure (lam * ε) (tropScale ε a) (b * ε) (tropScale ε p) (tropScale ε q))
      (kummerMeasure_Iic_zero _ _ _ _ _)
  else
    posRealDiracOne

@[simp] theorem map_subtype_val_kummerScaledPosProb {lam b : ℝ} (hba : -b < lam / 2)
    (a p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((kummerScaledPosProb lam a b p q ε : Measure PosReal).map Subtype.val) =
      kummerMeasure (lam * ε) (tropScale ε a) (b * ε) (tropScale ε p) (tropScale ε q) := by
  dsimp only [kummerScaledPosProb]
  rw [dite_eq_left ⟨hba, hε⟩]
  let _ : IsProbabilityMeasure
      (kummerMeasure (lam * ε) (tropScale ε a) (b * ε) (tropScale ε p) (tropScale ε q)) :=
    isProbabilityMeasure_kummerMeasure (tropScale_pos ε p) (tropScale_pos ε q)
      (tropScale_pos ε a) (by nlinarith)
  exact map_subtype_val_posRealProbOfMeasure _ _

/-- Canonical positive-orthant probability family
`ε ↦ GIG(lam * ε, S_ε(a), S_ε(b); S_ε(p), S_ε(q))` for `0 < ε`, totalized to `dirac 1` for
`ε ≤ 0`. -/
def gigParamScaledPosProb (lam a b p q ε : ℝ) : ProbabilityMeasure PosReal :=
  if 0 < ε then
    let _ : IsProbabilityMeasure (gigParamMeasure (lam * ε) (tropScale ε a) (tropScale ε b)
        (tropScale ε p) (tropScale ε q)) :=
      isProbabilityMeasure_gigParamMeasure (lam * ε) (tropScale_pos ε p) (tropScale_pos ε q)
        (tropScale_pos ε a) (tropScale_pos ε b)
    posRealProbOfMeasure
      (gigParamMeasure (lam * ε) (tropScale ε a) (tropScale ε b) (tropScale ε p) (tropScale ε q))
      (gigParamMeasure_Iic_zero _ _ _ _ _)
  else
    posRealDiracOne

@[simp] theorem map_subtype_val_gigParamScaledPosProb (lam a b p q : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ((gigParamScaledPosProb lam a b p q ε : Measure PosReal).map Subtype.val) =
      gigParamMeasure (lam * ε) (tropScale ε a) (tropScale ε b)
        (tropScale ε p) (tropScale ε q) := by
  dsimp only [gigParamScaledPosProb]
  rw [ite_eq_left hε]
  let _ : IsProbabilityMeasure (gigParamMeasure (lam * ε) (tropScale ε a) (tropScale ε b)
      (tropScale ε p) (tropScale ε q)) :=
    isProbabilityMeasure_gigParamMeasure (lam * ε) (tropScale_pos ε p) (tropScale_pos ε q)
      (tropScale_pos ε a) (tropScale_pos ε b)
  exact map_subtype_val_posRealProbOfMeasure _ _

private theorem ae_compl_pair (r₁ r₂ : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ r₁ ∧ x ≠ r₂ := by
  have h1 : ∀ᵐ x : ℝ ∂volume, x ≠ r₁ := by rw [ae_iff]; simp
  have h2 : ∀ᵐ x : ℝ ∂volume, x ≠ r₂ := by rw [ae_iff]; simp
  exact h1.and h2

/-- Ultra-discretization of the generalized beta prime distribution: for `-b < lam / 2` and
`lam / 2 < a`, `mExpB(lam, a, b; p, q)` is the ultra-discretization of
`gBe'(lam * ε, a * ε, b * ε; S_ε(p), S_ε(q))`. -/
theorem isUltraDiscretizationDist_gBePrime {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ) :
    IsUltraDiscretizationDist (gBePrimeScaledPosProb lam a b p q) (mExpBProb hba hla p q) := by
  let h : ℝ → ℝ → ℝ := fun ε x ↦
    Real.exp (-lam * x) *
      (1 + Real.exp (-(x + p) / ε)) ^ (-ε * (a + lam / 2)) *
      (1 + Real.exp (-(q - x) / ε)) ^ (-ε * (b - lam / 2))
  let C : ℝ := max 1 ((2 : ℝ) ^ |a + lam / 2|) * max 1 ((2 : ℝ) ^ |b - lam / 2|)
  have hh_meas : ∀ ⦃ε : ℝ⦄, 0 < ε → Measurable (h ε) := fun ε _ ↦ by
    dsimp only [h]
    exact (((by fun_prop : Measurable fun x : ℝ ↦ Real.exp (-lam * x)).mul
      ((by fun_prop : Measurable fun x : ℝ ↦ 1 + Real.exp (-(x + p) / ε)).pow_const _)).mul
      ((by fun_prop : Measurable fun x : ℝ ↦ 1 + Real.exp (-(q - x) / ε)).pow_const _))
  have hh_nn : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ x, 0 ≤ h ε x := fun ε _ x ↦ by dsimp only [h]; positivity
  refine isUltraDiscretizationDist_of_unnormalized_dom hh_meas hh_nn
    (measurable_mExpBKernel lam a b p q) (mExpBKernel_nonneg lam a b p q)
    (integrable_mExpBKernel hba hla p q)
    ((integrable_mExpBKernel hba hla p q).const_mul C)
    (fun x ↦ mul_nonneg (by dsimp only [C]; positivity) (mExpBKernel_nonneg lam a b p q x))
    (fun ε hε0 hε1 ↦ ?_) ?_
    (by rw [← mExpBNormConst_def]; exact mExpBNormConst_pos hba hla p q)
    (fun ε hε ↦ ?_)
    (by
      rw [coe_mExpBProb, mExpBMeasure_def]
      congr 1; ext x
      rw [mExpBPDFReal_def, ite_eq_left ⟨hba, hla⟩, mExpBNormConst_def])
  · filter_upwards [ae_compl_pair (-p) q] with x ⟨hxp, hxq⟩
    exact exp_mul_le_const_mul_mExpBKernel lam a b p q x (by positivity) (by positivity)
      (rpow_one_add_exp_neg_div_le hε0 hε1 (a + lam / 2) fun h0 ↦ hxp (by linarith))
      (rpow_one_add_exp_neg_div_le hε0 hε1 (b - lam / 2) fun h0 ↦ hxq (by linarith))
  · filter_upwards [ae_compl_pair (-p) q] with x ⟨hxp, hxq⟩
    have hl1 := tendsto_rpow_one_add_exp_neg_div (a + lam / 2)
      (show x + p ≠ 0 from fun h0 ↦ hxp (by linarith))
    have hl2 := tendsto_rpow_one_add_exp_neg_div (b - lam / 2)
      (show q - x ≠ 0 from fun h0 ↦ hxq (by linarith))
    have hprod := (hl1.const_mul (Real.exp (-lam * x))).mul hl2
    have htarget_eq : Real.exp (-lam * x) *
        ((if x + p < 0 then Real.exp ((a + lam / 2) * (x + p)) else 0) +
          (if 0 < x + p then 1 else 0)) *
        ((if q - x < 0 then Real.exp ((b - lam / 2) * (q - x)) else 0) +
          (if 0 < q - x then 1 else 0)) = mExpBKernel lam a b p q x := by
      rw [mExpBKernel_def]
      congr 1
      · congr 1
        exact congrArg₂ (· + ·)
          (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
          (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
      · rw [add_comm]
        exact congrArg₂ (· + ·)
          (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
          (by
            rw [show (b - lam / 2) * (q - x) = -(b - lam / 2) * (x - q) by ring]
            exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
    rwa [htarget_eq] at hprod
  · have hbaε : -(b * ε) < (lam * ε) / 2 := by nlinarith
    have hlaε : (lam * ε) / 2 < a * ε := by nlinarith
    have hZpos := gBePrimeNormConst_pos (tropScale_pos ε p) (tropScale_pos ε q) hbaε hlaε
    refine map_tropUnscale_eq_withDensity_div hε (div_pos (inv_pos.mpr hε) hZpos)
      (by rw [map_subtype_val_gBePrimeScaledPosProb hba hla p q hε, gBePrimeMeasure_def])
      (fun y hy ↦ by
        rw [gBePrimePDFReal_def, gBePrimeKernel_def, ite_eq_right (not_lt.mpr hy), zero_div,
          ite_self])
      (hh_meas hε) (hh_nn hε) fun x ↦ ?_
    rw [gBePrimePDFReal_def, ite_eq_left ⟨tropScale_pos ε p, tropScale_pos ε q, hbaε, hlaε⟩,
      gBePrimeKernel_def, ite_eq_left (tropScale_pos ε x)]
    dsimp only [h]
    rw [show -(a * ε) - (lam * ε) / 2 = -ε * (a + lam / 2) by ring,
      show -(b * ε) + (lam * ε) / 2 = -ε * (b - lam / 2) by ring,
      tropScale_mul_tropScale, tropScale_mul_inv_tropScale,
      ← tropScale_mul_rpow_sub_one hε.ne' lam x]
    ring

/-- General-family version of `isUltraDiscretizationDist_gBePrime`. -/
theorem isUltraDiscretizationDist_of_gBePrimeMeasure {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) (p q : ℝ)
    {μs : ℝ → ProbabilityMeasure PosReal}
    (hμs : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ((μs ε : Measure PosReal).map Subtype.val) =
        gBePrimeMeasure (lam * ε) (a * ε) (b * ε) (tropScale ε p) (tropScale ε q)) :
    IsUltraDiscretizationDist μs (mExpBProb hba hla p q) :=
  isUltraDiscretizationDist_congr (isUltraDiscretizationDist_gBePrime hba hla p q) fun ε hε ↦ by
    rw [hμs hε, map_subtype_val_gBePrimeScaledPosProb hba hla p q hε]

/-- Ultra-discretization of the Kummer distribution of Type 2: for `-b < lam / 2`,
`mExpK(lam, a, b; p, q)` is the ultra-discretization of
`K(lam * ε, S_ε(a), b * ε; S_ε(p), S_ε(q))`. -/
theorem isUltraDiscretizationDist_kummer {lam b : ℝ}
    (hba : -b < lam / 2) (a p q : ℝ) :
    IsUltraDiscretizationDist (kummerScaledPosProb lam a b p q) (mExpKProb hba a p q) := by
  let a' : ℝ := |lam| + 1
  have hla' : lam / 2 < a' := by dsimp only [a']; linarith [le_abs_self lam, abs_nonneg lam]
  let r : ℝ := a' + lam / 2
  have hr : 0 < r := by dsimp only [r, a']; linarith [neg_abs_le lam, abs_nonneg lam]
  let h : ℝ → ℝ → ℝ := fun ε x ↦
    Real.exp (-lam * x) * Real.exp (-Real.exp (-(x + (p + a)) / ε)) *
      (1 + Real.exp (-(q - x) / ε)) ^ (-ε * (b - lam / 2))
  let C : ℝ := max 1 (Real.exp (r * (Real.log r - 1))) * max 1 ((2 : ℝ) ^ |b - lam / 2|)
  have hh_meas : ∀ ⦃ε : ℝ⦄, 0 < ε → Measurable (h ε) := fun ε _ ↦ by
    dsimp only [h]
    exact ((by fun_prop : Measurable fun x : ℝ ↦
      Real.exp (-lam * x) * Real.exp (-Real.exp (-(x + (p + a)) / ε)))).mul
      ((by fun_prop : Measurable fun x : ℝ ↦ 1 + Real.exp (-(q - x) / ε)).pow_const _)
  have hh_nn : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ x, 0 ≤ h ε x := fun ε _ x ↦ by dsimp only [h]; positivity
  refine isUltraDiscretizationDist_of_unnormalized_dom hh_meas hh_nn
    (measurable_mExpKKernel lam a b p q) (mExpKKernel_nonneg lam a b p q)
    (integrable_mExpKKernel hba a p q)
    ((integrable_mExpBKernel hba hla' (p + a) q).const_mul C)
    (fun x ↦ mul_nonneg (by dsimp only [C]; positivity)
      (mExpBKernel_nonneg lam a' b (p + a) q x))
    (fun ε hε0 hε1 ↦ ?_) ?_
    (by rw [← mExpKNormConst_def]; exact mExpKNormConst_pos hba a p q)
    (fun ε hε ↦ ?_)
    (by
      rw [coe_mExpKProb, mExpKMeasure_def]
      congr 1; ext x
      rw [mExpKPDFReal_def, ite_eq_left hba, mExpKNormConst_def])
  · filter_upwards [ae_compl_pair (-(p + a)) q] with x ⟨hxp, hxq⟩
    exact exp_mul_le_const_mul_mExpBKernel lam a' b (p + a) q x (by positivity) (by positivity)
      (exp_neg_exp_neg_div_le hε0 hε1 hr fun h0 ↦ hxp (by linarith))
      (rpow_one_add_exp_neg_div_le hε0 hε1 (b - lam / 2) fun h0 ↦ hxq (by linarith))
  · filter_upwards [ae_compl_pair (-(p + a)) q] with x ⟨hxp, hxq⟩
    have hl1 := tendsto_exp_neg_exp_neg_div (show x + (p + a) ≠ 0 from fun h0 ↦ hxp (by linarith))
    have hl2 := tendsto_rpow_one_add_exp_neg_div (b - lam / 2)
      (show q - x ≠ 0 from fun h0 ↦ hxq (by linarith))
    have hprod := (hl1.const_mul (Real.exp (-lam * x))).mul hl2
    have htarget_eq : Real.exp (-lam * x) * (if 0 < x + (p + a) then 1 else 0) *
        ((if q - x < 0 then Real.exp ((b - lam / 2) * (q - x)) else 0) +
          (if 0 < q - x then 1 else 0)) = mExpKKernel lam a b p q x := by
      rw [mExpKKernel_def]
      congr 1
      · congr 1
        exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
      · rw [add_comm]
        exact congrArg₂ (· + ·)
          (if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
          (by
            rw [show (b - lam / 2) * (q - x) = -(b - lam / 2) * (x - q) by ring]
            exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl)
    rwa [htarget_eq] at hprod
  · have hbaε : -(b * ε) < (lam * ε) / 2 := by nlinarith
    have hZpos := kummerNormConst_pos (tropScale_pos ε p) (tropScale_pos ε q)
      (tropScale_pos ε a) hbaε
    refine map_tropUnscale_eq_withDensity_div hε (div_pos (inv_pos.mpr hε) hZpos)
      (by rw [map_subtype_val_kummerScaledPosProb hba a p q hε, kummerMeasure_def])
      (fun y hy ↦ by
        rw [kummerPDFReal_def, kummerKernel_def, ite_eq_right (not_lt.mpr hy), zero_div, ite_self])
      (hh_meas hε) (hh_nn hε) fun x ↦ ?_
    rw [kummerPDFReal_def,
      ite_eq_left ⟨tropScale_pos ε p, tropScale_pos ε q, tropScale_pos ε a, hbaε⟩,
      kummerKernel_def, ite_eq_left (tropScale_pos ε x)]
    dsimp only [h]
    have hapx : -tropScale ε a * tropScale ε p * tropScale ε x =
        -Real.exp (-(x + (p + a)) / ε) := by
      rw [neg_mul, neg_mul, neg_inj, tropScale_def, tropScale_def, tropScale_def,
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    rw [show -(b * ε) + (lam * ε) / 2 = -ε * (b - lam / 2) by ring,
      hapx, tropScale_mul_inv_tropScale, ← tropScale_mul_rpow_sub_one hε.ne' lam x]
    ring

/-- General-family version of `isUltraDiscretizationDist_kummer`. -/
theorem isUltraDiscretizationDist_of_kummerMeasure {lam b : ℝ}
    (hba : -b < lam / 2) (a p q : ℝ)
    {μs : ℝ → ProbabilityMeasure PosReal}
    (hμs : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ((μs ε : Measure PosReal).map Subtype.val) =
        kummerMeasure (lam * ε) (tropScale ε a) (b * ε) (tropScale ε p) (tropScale ε q)) :
    IsUltraDiscretizationDist μs (mExpKProb hba a p q) :=
  isUltraDiscretizationDist_congr (isUltraDiscretizationDist_kummer hba a p q) fun ε hε ↦ by
    rw [hμs hε, map_subtype_val_kummerScaledPosProb hba a p q hε]

/-- Ultra-discretization of the generalized inverse Gaussian distribution: for
`0 < a + b + p + q`, `mExpGIG(lam, a, b; p, q)` is the ultra-discretization of
`GIG(lam * ε, S_ε(a), S_ε(b); S_ε(p), S_ε(q))`. -/
theorem isUltraDiscretizationDist_gigParam (lam : ℝ) {a b p q : ℝ}
    (hsum : 0 < a + b + p + q) :
    IsUltraDiscretizationDist (gigParamScaledPosProb lam a b p q) (mExpGIGProb lam hsum) := by
  let a' : ℝ := |lam| + 1
  let b' : ℝ := |lam| + 1
  have hba' : -b' < lam / 2 := by dsimp only [b']; linarith [neg_abs_le lam, abs_nonneg lam]
  have hla' : lam / 2 < a' := by dsimp only [a']; linarith [le_abs_self lam, abs_nonneg lam]
  let r₁ : ℝ := a' + lam / 2
  let r₂ : ℝ := b' - lam / 2
  have hr₁ : 0 < r₁ := by dsimp only [r₁, a']; linarith [neg_abs_le lam, abs_nonneg lam]
  have hr₂ : 0 < r₂ := by dsimp only [r₂, b']; linarith [le_abs_self lam, abs_nonneg lam]
  let h : ℝ → ℝ → ℝ := fun ε x ↦
    Real.exp (-lam * x) * Real.exp (-Real.exp (-(x + (p + a)) / ε)) *
      Real.exp (-Real.exp (-((b + q) - x) / ε))
  let C : ℝ :=
    max 1 (Real.exp (r₁ * (Real.log r₁ - 1))) * max 1 (Real.exp (r₂ * (Real.log r₂ - 1)))
  have hh_meas : ∀ ⦃ε : ℝ⦄, 0 < ε → Measurable (h ε) := fun ε _ ↦ by dsimp only [h]; fun_prop
  have hh_nn : ∀ ⦃ε : ℝ⦄, 0 < ε → ∀ x, 0 ≤ h ε x := fun ε _ x ↦ by dsimp only [h]; positivity
  have hm_gig : Measurable (mExpGIGKernel lam a b p q) := by
    rw [funext (mExpGIGKernel_eq_indicator lam a b p q)]
    exact (by fun_prop : Measurable fun y : ℝ ↦ Real.exp (-lam * y)).indicator measurableSet_Ioo
  refine isUltraDiscretizationDist_of_unnormalized_dom hh_meas hh_nn
    hm_gig (mExpGIGKernel_nonneg lam a b p q) (integrable_mExpGIGKernel lam a b p q)
    ((integrable_mExpBKernel hba' hla' (p + a) (b + q)).const_mul C)
    (fun x ↦ mul_nonneg (by dsimp only [C]; positivity)
      (mExpBKernel_nonneg lam a' b' (p + a) (b + q) x))
    (fun ε hε0 hε1 ↦ ?_) ?_
    (by rw [← mExpGIGNormConst_def]; exact mExpGIGNormConst_pos lam hsum)
    (fun ε hε ↦ ?_)
    (by
      rw [coe_mExpGIGProb, mExpGIGMeasure_def]
      congr 1; ext x
      rw [mExpGIGPDFReal_def, ite_eq_left hsum, mExpGIGNormConst_def])
  · filter_upwards [ae_compl_pair (-(p + a)) (b + q)] with x ⟨hxp, hxq⟩
    exact exp_mul_le_const_mul_mExpBKernel lam a' b' (p + a) (b + q) x (by positivity)
      (by positivity)
      (exp_neg_exp_neg_div_le hε0 hε1 hr₁ fun h0 ↦ hxp (by linarith))
      (exp_neg_exp_neg_div_le hε0 hε1 hr₂ fun h0 ↦ hxq (by linarith))
  · filter_upwards [ae_compl_pair (-(p + a)) (b + q)] with x ⟨hxp, hxq⟩
    have hl1 := tendsto_exp_neg_exp_neg_div (show x + (p + a) ≠ 0 from fun h0 ↦ hxp (by linarith))
    have hl2 := tendsto_exp_neg_exp_neg_div (show (b + q) - x ≠ 0 from fun h0 ↦ hxq (by linarith))
    have hprod := (hl1.const_mul (Real.exp (-lam * x))).mul hl2
    have htarget_eq : Real.exp (-lam * x) * (if 0 < x + (p + a) then 1 else 0) *
        (if 0 < (b + q) - x then 1 else 0) = mExpGIGKernel lam a b p q x := by
      rw [mExpGIGKernel_def]
      congr 1
      · congr 1; exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
      · exact if_congr ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩ rfl rfl
    rwa [htarget_eq] at hprod
  · have hZpos := gigParamNormConst_pos (lam * ε) (tropScale_pos ε p) (tropScale_pos ε q)
      (tropScale_pos ε a) (tropScale_pos ε b)
    refine map_tropUnscale_eq_withDensity_div hε (div_pos (inv_pos.mpr hε) hZpos)
      (by rw [map_subtype_val_gigParamScaledPosProb lam a b p q hε, gigParamMeasure_def])
      (fun y hy ↦ by
        rw [gigParamPDFReal_def, gigParamKernel_def, ite_eq_right (not_lt.mpr hy), zero_div,
          ite_self])
      (hh_meas hε) (hh_nn hε) fun x ↦ ?_
    rw [gigParamPDFReal_def,
      ite_eq_left ⟨tropScale_pos ε p, tropScale_pos ε q, tropScale_pos ε a, tropScale_pos ε b⟩,
      gigParamKernel_def, ite_eq_left (tropScale_pos ε x)]
    dsimp only [h]
    have hexp_both : Real.exp (-tropScale ε a * tropScale ε p * tropScale ε x -
        tropScale ε b * tropScale ε q * (tropScale ε x)⁻¹) =
        Real.exp (-Real.exp (-(x + (p + a)) / ε)) *
          Real.exp (-Real.exp (-((b + q) - x) / ε)) := by
      rw [sub_eq_add_neg, Real.exp_add]
      congr 1
      · congr 1
        rw [neg_mul, neg_mul, neg_inj, tropScale_def, tropScale_def, tropScale_def,
          ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
      · congr 1
        rw [neg_inj, mul_assoc, tropScale_mul_inv_tropScale, tropScale_def, ← Real.exp_add]
        congr 1; ring
    rw [hexp_both, ← tropScale_mul_rpow_sub_one hε.ne' lam x]
    ring

/-- General-family version of `isUltraDiscretizationDist_gigParam`. -/
theorem isUltraDiscretizationDist_of_gigParamMeasure (lam : ℝ) {a b p q : ℝ}
    (hsum : 0 < a + b + p + q)
    {μs : ℝ → ProbabilityMeasure PosReal}
    (hμs : ∀ ⦃ε : ℝ⦄, 0 < ε →
      ((μs ε : Measure PosReal).map Subtype.val) =
        gigParamMeasure (lam * ε) (tropScale ε a) (tropScale ε b)
          (tropScale ε p) (tropScale ε q)) :
    IsUltraDiscretizationDist μs (mExpGIGProb lam hsum) :=
  isUltraDiscretizationDist_congr (isUltraDiscretizationDist_gigParam lam hsum) fun ε hε ↦ by
    rw [hμs hε, map_subtype_val_gigParamScaledPosProb lam a b p q hε]

/-- Combined ultra-discretization theorem for the generalized beta prime (`gBe'_⋆ = mExpB`),
Kummer Type 2 (`K_⋆ = mExpK`), and generalized inverse Gaussian (`GIG_⋆ = mExpGIG`) families. -/
theorem ultraDiscretization_gBePrime_kummer_gigParam (p q : ℝ) :
    (∀ {lam a b : ℝ} (hba : -b < lam / 2) (hla : lam / 2 < a),
      IsUltraDiscretizationDist (gBePrimeScaledPosProb lam a b p q) (mExpBProb hba hla p q)) ∧
    (∀ {lam b : ℝ} (hba : -b < lam / 2) (a : ℝ),
      IsUltraDiscretizationDist (kummerScaledPosProb lam a b p q) (mExpKProb hba a p q)) ∧
    (∀ (lam : ℝ) {a b : ℝ} (hsum : 0 < a + b + p + q),
      IsUltraDiscretizationDist (gigParamScaledPosProb lam a b p q) (mExpGIGProb lam hsum)) :=
  ⟨fun {_ _ _} hba hla ↦ isUltraDiscretizationDist_gBePrime hba hla p q,
   fun {_ _} hba a ↦ isUltraDiscretizationDist_kummer hba a p q,
   fun lam {_ _} hsum ↦ isUltraDiscretizationDist_gigParam lam hsum⟩

/-- Canonical positive-orthant beta prime family
`ε ↦ Be'(b * ε + lam * ε / 2, a * ε - lam * ε / 2)` (`-b < lam / 2 < a`, `0 < ε`), totalized to
`dirac 1` outside the parameter domain. -/
def betaPrimeScaledPosProb (lam a b ε : ℝ) : ProbabilityMeasure PosReal :=
  if h : -b < lam / 2 ∧ lam / 2 < a ∧ 0 < ε then
    have hα : 0 < b * ε + (lam * ε) / 2 := by nlinarith [h.1, h.2.2]
    have hβ : 0 < a * ε - (lam * ε) / 2 := by nlinarith [h.2.1, h.2.2]
    let _ : IsProbabilityMeasure
        (TauCeti.Probability.betaPrimeMeasure (b * ε + (lam * ε) / 2) (a * ε - (lam * ε) / 2)) :=
      TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure hα hβ
    posRealProbOfMeasure
      (TauCeti.Probability.betaPrimeMeasure (b * ε + (lam * ε) / 2) (a * ε - (lam * ε) / 2))
      (by
        rw [← gBePrimeMeasure_one_one_eq_betaPrimeMeasure (by nlinarith [h.1, h.2.2])
          (by nlinarith [h.2.1, h.2.2])]
        exact gBePrimeMeasure_Iic_zero _ _ _ _ _)
  else
    posRealDiracOne

@[simp] theorem map_subtype_val_betaPrimeScaledPosProb {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) {ε : ℝ} (hε : 0 < ε) :
    ((betaPrimeScaledPosProb lam a b ε : Measure PosReal).map Subtype.val) =
      TauCeti.Probability.betaPrimeMeasure (b * ε + (lam * ε) / 2) (a * ε - (lam * ε) / 2) := by
  dsimp only [betaPrimeScaledPosProb]
  rw [dite_eq_left ⟨hba, hla, hε⟩]
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.betaPrimeMeasure (b * ε + (lam * ε) / 2) (a * ε - (lam * ε) / 2)) :=
    TauCeti.Probability.isProbabilityMeasure_betaPrimeMeasure (by nlinarith) (by nlinarith)
  exact map_subtype_val_posRealProbOfMeasure _ _

/-- Special case `Be'_⋆ = AL` (`p = q = 0`, `S_ε(0) = 1`): for `-b < lam / 2` and `lam / 2 < a`,
the asymmetric Laplace distribution `AL(0, a - lam / 2, b + lam / 2)` is the ultra-discretization
of the beta prime family `Be'(b * ε + lam * ε / 2, a * ε - lam * ε / 2)`. -/
theorem isUltraDiscretizationDist_betaPrime_asymmetricLaplace {lam a b : ℝ}
    (hba : -b < lam / 2) (hla : lam / 2 < a) :
    IsUltraDiscretizationDist (betaPrimeScaledPosProb lam a b)
      ⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 (a - lam / 2) (b + lam / 2),
        TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure
          (by linarith) (by linarith) 0⟩ := by
  have hal_eq : (⟨TauCeti.Probability.asymmetricLaplaceMeasure 0 (a - lam / 2) (b + lam / 2),
      TauCeti.Probability.isProbabilityMeasure_asymmetricLaplaceMeasure
        (by linarith) (by linarith) 0⟩ : ProbabilityMeasure ℝ) = mExpBProb hba hla 0 0 :=
    ProbabilityMeasure.toMeasure_injective
      (mExpBMeasure_zero_zero_eq_asymmetricLaplaceMeasure hba hla).symm
  rw [hal_eq]
  refine isUltraDiscretizationDist_of_gBePrimeMeasure hba hla 0 0 fun ε hε ↦ ?_
  rw [map_subtype_val_betaPrimeScaledPosProb hba hla hε, tropScale_zero_right,
    gBePrimeMeasure_one_one_eq_betaPrimeMeasure (by nlinarith) (by nlinarith)]

end Papers.arxiv_2504_21359
