module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Cai, Shuixin Fang, Tao Zhou, "Deep
   random difference method for high-dimensional quasilinear parabolic partial differential
   equations", arXiv:2506.20308 (v2), https://arxiv.org/abs/2506.20308v2. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20308.DiffusionSDE
public import Papers.arxiv_2506_20308.SpaceTimeRegularity
public import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticCalculus.PathwiseStieltjes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Algebra.BigOperators.Fin

/-!
# Space-Time Multidimensional `C^{1,2}` Itô Formula (`arXiv:2506.20308v2`)

This module proves the simultaneous `P`-a.s. anisotropic `C^{1,2}` multidimensional space-time
Itô formula on `[0, T₀]` for general filtered-Brownian semimartingales
(`spacetime_multidim_ito_formula`, `spacetime_multidim_ito_formula_predictable`) and for
`IsDiffusionSDESolution` (`IsDiffusionSDESolution.spacetime_ito`,
`IsDiffusionSDESolution.spacetime_ito_predictable`).

## Main declarations

- `spacetime_multidim_ito_formula`: simultaneous `P`-a.s. anisotropic `C^{1,2}` multidimensional
  space-time Itô formula on `[0, T₀]`.
- `spacetime_multidim_ito_formula_predictable`: simplified formula without `predictableLeftSample`
  when `X` is `IsStronglyPredictable ℱ X`.
- `IsDiffusionSDESolution.spacetime_ito`, `IsDiffusionSDESolution.spacetime_ito_predictable`:
  space-time Itô formula along `IsDiffusionSDESolution` written with `gradX`, `hessianX`, and
  `Matrix.trace`.
-/

public section

namespace Papers.arxiv_2506_20308

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped Matrix.Norms.Frobenius ENNReal NNReal Topology

local notation:max "Euc" n:max => EuclideanSpace ℝ (Fin n)
local notation:max "Mat" m:max n:max => Matrix (Fin m) (Fin n) ℝ

section SpaceTimeItoFormula

private lemma nnvolume_restrict_Iic_eq_Ioc_ito (t : ℝ≥0) :
    nnvolume.restrict (Set.Iic t) = nnvolume.restrict (Set.Ioc 0 t) := by
  rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl

private lemma integral_Iic_eq_Ioc_ito {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    ∫ s in Set.Iic t, f s ∂nnvolume = ∫ s in Set.Ioc 0 t, f s ∂nnvolume := by
  rw [nnvolume_restrict_Iic_eq_Ioc_ito]

private lemma integrableOn_Iic_iff_Ioc_ito {f : ℝ≥0 → ℝ} (t : ℝ≥0) :
    IntegrableOn f (Set.Iic t) nnvolume ↔ IntegrableOn f (Set.Ioc 0 t) nnvolume := by
  simp only [IntegrableOn, nnvolume_restrict_Iic_eq_Ioc_ito]

private lemma spacetime_multidim_ito_formula_fixed_time
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {r₀ : ℝ} {T₀ : ℝ≥0} {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F)
    {X : ℝ≥0 → Ω → Euc d} {b : ℝ≥0 → Ω → Euc d} {σ : Fin d → Fin q → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i : Fin d, ∀ k : Fin q, LocallyBrownianIntegrable ℱ P (σ i k))
    (hb : ∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω i) (Set.Iic T₀) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) t ω +
        ∫ s in Set.Iic t, b s ω i ∂nnvolume)
    (u : ℝ≥0) (hu : u ≤ T₀) :
    (fun ω ↦ F (r₀ + (u : ℝ)) (X u ω) - F r₀ (X 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') * σ i k r ω')
        r) u ω +
      ∫ s in Set.Iic u, (partialT F (r₀ + (s : ℝ)) (X s ω) +
        ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω) ∂nnvolume := by
  classical
  have := hB.isProbabilityMeasure
  let 𝒢 := ℱ.ambientNullAugmentation P
  let hB' := hB.ambientNullAugmentation
  have hle := ℱ.le_ambientNullAugmentation P
  have hσ' (i : Fin d) (k : Fin q) : LocallyBrownianIntegrable 𝒢 P (σ i k) :=
    locallyBrownianIntegrable_mono hle (hσ i k)
  choose τ_ik hτ_loc hτ_mono hτ_pos hτ_bi using fun p : Fin d × Fin q ↦
    (hσ' p.1 p.2).exists_isLocalizingSequence_brownianIntegrable
  let τ (R : ℕ) (ω : Ω) : WithTop ℝ≥0 :=
    Finset.univ.inf fun p : Fin d × Fin q ↦ τ_ik p R ω
  have hτ_stop (R : ℕ) : IsStoppingTime 𝒢 (τ R) := by
    intro t
    have heq : {ω | τ R ω ≤ (t : WithTop ℝ≥0)} =
        ⋃ p : Fin d × Fin q, {ω | τ_ik p R ω ≤ (t : WithTop ℝ≥0)} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro h; by_contra hno; push Not at hno
        rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin d × Fin q)) with he | hne
        · have hbot : (Finset.univ : Finset (Fin d × Fin q)).inf (fun p ↦ τ_ik p R ω) = ⊤ := by
            rw [he, Finset.inf_empty]
          exact not_le_of_gt (WithTop.coe_lt_top t) (hbot ▸ h)
        · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ (fun p ↦ τ_ik p R ω) hne
          have hinf : τ R ω = τ_ik p₀ R ω := le_antisymm (Finset.inf_le (Finset.mem_univ p₀))
            (Finset.le_inf fun p _ ↦ hp₀ p (Finset.mem_univ p))
          exact not_lt_of_ge (hinf ▸ h) (hno p₀)
      · rintro ⟨p, hp⟩; exact (Finset.inf_le (Finset.mem_univ p)).trans hp
    rw [heq]; exact MeasurableSet.iUnion fun p ↦ (hτ_loc p).isStoppingTime R t
  have hτ_top : ∀ᵐ ω ∂P, Tendsto (fun R ↦ τ R ω) atTop (𝓝 ⊤) := by
    filter_upwards [ae_all_iff.mpr fun p ↦ (hτ_loc p).tendsto_top] with ω hω
    refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun _ h ↦ absurd h not_top_lt⟩
    have hev : ∀ p : Fin d × Fin q, ∀ᶠ R in atTop, a < τ_ik p R ω :=
      fun p ↦ (tendsto_order.mp (hω p)).1 a ha
    filter_upwards [Filter.eventually_all.mpr hev] with R hR
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin d × Fin q)) with he | hne
    · have hbot : τ R ω = ⊤ := by dsimp [τ]; rw [he, Finset.inf_empty]
      exact hbot ▸ ha
    · obtain ⟨p₀, _, hp₀⟩ := Finset.exists_min_image Finset.univ (fun p ↦ τ_ik p R ω) hne
      have hinf : τ R ω = τ_ik p₀ R ω := le_antisymm (Finset.inf_le (Finset.mem_univ p₀))
        (Finset.le_inf fun p _ ↦ hp₀ p (Finset.mem_univ p))
      exact hinf ▸ hR p₀
  let clampT (t : ℝ) : ℝ := max r₀ (min (r₀ + (T₀ : ℝ)) t)
  have hcl_eq {r : ℝ≥0} (hr : r ≤ T₀) : clampT (r₀ + (r : ℝ)) = r₀ + (r : ℝ) := by
    dsimp only [clampT]
    rw [min_eq_right (add_le_add_right (NNReal.coe_le_coe.mpr hr) r₀),
      max_eq_right (le_add_of_nonneg_right r.coe_nonneg)]
  let G_clamp (i : Fin d) (r : ℝ≥0) (ω : Ω) : ℝ :=
    partialX i F (clampT (r₀ + (r : ℝ))) (X r ω)
  have hG_ad (i : Fin d) : Adapted ℱ (G_clamp i) := fun r ↦
    ((continuous_clamped_partialX hF i).comp
      (continuous_const.prodMk continuous_id)).measurable.comp (hX_ad r)
  have hG_cont (i : Fin d) : ∀ᵐ ω ∂P, Continuous (fun r ↦ G_clamp i r ω) :=
    hX_cont.mono fun ω hcX ↦ (continuous_clamped_partialX hF i).comp
      ((continuous_const.add NNReal.continuous_coe).prodMk hcX)
  let H_i (i : Fin d) (k : Fin q) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T₀).indicator
      (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω) * σ i k r ω) r
  let H_sum (k : Fin q) (r : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦ ∑ i : Fin d,
      partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω) * σ i k r ω) r
  have hHi_loc (i : Fin d) (k : Fin q) : LocallyBrownianIntegrable ℱ P (H_i i k) :=
    locallyBrownianIntegrable_spacetime_grad hF hX_ad hX_cont hσ i k
  have hHsum_eq (k : Fin q) : H_sum k = fun r ω ↦ ∑ i : Fin d, H_i i k r ω := by
    ext r ω; dsimp only [H_sum, H_i]
    by_cases hr : r ≤ T₀ <;> simp [hr]
  have hG_stoch_eq (i : Fin d) :
      multiLocalItoIntegral hB (fun k r ω' ↦ predictableLeftSample (G_clamp i) r ω' * σ i k r ω')
        u =ᵐ[P] multiLocalItoIntegral hB (H_i i) u := by
    have hagree (k : Fin q) : ∀ᵐ ω ∂P,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
          (fun r ω' ↦ predictableLeftSample (G_clamp i) r ω' * σ i k r ω') u ω =
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H_i i k) u ω := by
      let A := fun r ω' ↦ predictableLeftSample (G_clamp i) r ω' * σ i k r ω'
      have hA_loc : LocallyBrownianIntegrable ℱ P A := (hσ i k).mul_continuous_predictable
        (isStronglyPredictable_predictableLeftSample fun t ↦ ((hG_ad i t).stronglyMeasurable))
        ((hG_cont i).mono fun _ hcG ↦ hcG.congr fun r ↦
          (predictableLeftSample_eq_of_continuous hcG r).symm)
      filter_upwards [hX_cont, hG_cont i,
        ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral_sub_indist (hcW k) hA_loc
          (hHi_loc i k)).ae_eq_eval u,
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_eq_zero_on_event_ae (hcW k)
          (hA_loc.sub (hHi_loc i k)) u] with ω hcX hcG hsub hzero
      have hz : (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (A - H_i i k) u ω = 0 :=
        hzero fun s hs ↦ by
          have hsT : s ≤ T₀ := hs.2.trans hu
          simp only [Pi.sub_apply, A, H_i, Set.indicator_of_mem (show s ∈ Set.Iic T₀ from hsT),
            predictableLeftSample_eq_of_continuous hcG s,
            predictableLeftSample_eq_of_continuous hcX s, G_clamp, hcl_eq hsT, sub_self]
      dsimp only [Pi.sub_apply] at hsub; linarith
    filter_upwards [ae_all_iff.mpr hagree] with ω hω
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hω k
  have hsum_stoch_eq : multiLocalItoIntegral hB H_sum u =ᵐ[P]
      fun ω ↦ ∑ i : Fin d, multiLocalItoIntegral hB (H_i i) u ω := by
    have hk_eq (k : Fin q) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H_sum k) u =ᵐ[P]
          fun ω ↦ ∑ i : Fin d, (hB.coord_isFilteredPreBrownianReal k).localItoIntegral
            (H_i i k) u ω := by
      rw [hHsum_eq k]
      exact (localItoIntegral_finset_sum_indist (hB.coord_isFilteredPreBrownianReal k) (hcW k)
        Finset.univ fun i _ ↦ hHi_loc i k).ae_eq_eval u
    filter_upwards [ae_all_iff.mpr hk_eq] with ω hω
    simp only [multiLocalItoIntegral_apply]
    rw [Finset.sum_congr rfl fun k _ ↦ hω k, Finset.sum_comm]
  have hmem_sq : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ k : Fin q,
      MemLp (fun s ↦ σ i k s ω) 2 (nnvolume.restrict (Set.Ioc 0 u)) := by
    filter_upwards [ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦ (hσ i k).ae_memLp]
      with ω hω i k
    simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω i k u
  have hon_R (R : ℕ) : ∀ᵐ ω ∂P, (u : WithTop ℝ≥0) < τ R ω →
      F (r₀ + (u : ℝ)) (X u ω) - F r₀ (X 0 ω) =
        multiLocalItoIntegral hB H_sum u ω +
        ∫ s in Set.Iic u, (partialT F (r₀ + (s : ℝ)) (X s ω) +
          ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
              ∑ k : Fin q, σ i k s ω * σ j k s ω) ∂nnvolume := by
    let σR_s (i : Fin d) (k : Fin q) (r : ℝ≥0) (ω : Ω) : ℝ :=
      if (r : WithTop ℝ≥0) ≤ τ R ω then σ i k r ω else 0
    have hσR_s (i : Fin d) (k : Fin q) : BrownianIntegrable 𝒢 P (σR_s i k) := by
      have heq : σR_s i k = fun (r : ℝ≥0) ω ↦ if (r : WithTop ℝ≥0) ≤ τ R ω then
          (if (r : WithTop ℝ≥0) ≤ τ_ik (i, k) R ω then σ i k r ω else 0) else 0 := by
        ext r ω; dsimp only [σR_s]
        by_cases hr : (r : WithTop ℝ≥0) ≤ τ R ω
        · rw [ite_eq_left hr, ite_eq_left hr,
            ite_eq_left (hr.trans (Finset.inf_le (Finset.mem_univ (i, k))))]
        · rw [ite_eq_right hr, ite_eq_right hr]
      rw [heq]; exact (hτ_bi (i, k) R).ite_le (hτ_stop R)
    let σR_p (i j : Fin d) (pos : Bool) (k : Fin q) (r : ℝ≥0) (ω : Ω) : ℝ :=
      if pos then σR_s i k r ω + σR_s j k r ω else σR_s i k r ω + (-1 : ℝ) * σR_s j k r ω
    have hσR_p (i j : Fin d) (pos : Bool) (k : Fin q) :
        BrownianIntegrable 𝒢 P (σR_p i j pos k) := by
      cases pos
      · exact (hσR_s i k).add ((hσR_s j k).const_mul (-1))
      · exact (hσR_s i k).add (hσR_s j k)
    let g_p (i j : Fin d) (pos : Bool) (r : ℝ≥0) (ω : Ω) : ℝ :=
      ∑ k : Fin q, (σR_p i j pos k r ω) ^ 2
    have hgp_nn (i j : Fin d) (pos : Bool) (r : ℝ≥0) (ω : Ω) : 0 ≤ g_p i j pos r ω :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgp_int (i j : Fin d) (pos : Bool) : ∀ᵐ ω ∂P, ∀ S : ℝ≥0,
        IntegrableOn (fun r ↦ g_p i j pos r ω) (Set.Ioc 0 S) nnvolume := by
      filter_upwards [ae_all_iff.mpr fun k ↦ (hσR_p i j pos k).locallyBrownianIntegrable.ae_memLp]
        with ω hω S
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have hmem : MemLp (fun r ↦ σR_p i j pos k r ω) 2 (nnvolume.restrict (Set.Ioc 0 S)) := by
        simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω k S
      exact hmem.integrable_sq
    let Q_rat := {q : ℚ // (q : ℝ) ∈ Set.Icc 0 (u : ℝ)}
    let α := Fin d ⊕ (Fin d × Fin d × Bool × (Unit ⊕ Q_rat))
    let f_seq : α → ℕ → Ω → ℝ
      | Sum.inl i, m, ω => ∑ l ∈ Finset.range (2 ^ m),
          G_clamp i (((l : ℝ≥0) * u) / (2 ^ m : ℝ≥0)) ω *
            (X ((((l + 1 : ℕ) : ℝ≥0) * u) / (2 ^ m : ℝ≥0)) ω i -
              X (((l : ℝ≥0) * u) / (2 ^ m : ℝ≥0)) ω i)
      | Sum.inr (i, j, pos, Sum.inl ()), m, ω =>
          covariationSum (fun s ↦ indepMultiIto hB' (σR_p i j pos) s ω)
            (fun s ↦ indepMultiIto hB' (σR_p i j pos) s ω)
            (fun l ↦ min (uniformNNRealGrid u m l) u)
      | Sum.inr (i, j, pos, Sum.inr q), m, ω =>
          covariationSum (fun s ↦ indepMultiIto hB' (σR_p i j pos) s ω)
            (fun s ↦ indepMultiIto hB' (σR_p i j pos) s ω)
            (fun l ↦ min (uniformNNRealGrid u m l) ⟨(q.1 : ℝ), q.2.1⟩)
    let f_lim : α → Ω → ℝ
      | Sum.inl i, ω =>
          multiLocalItoIntegral hB (fun k r ω' ↦ predictableLeftSample (G_clamp i) r ω' *
            σ i k r ω') u ω +
          ∫ r in Set.Iic u, G_clamp i r ω * b r ω i ∂nnvolume
      | Sum.inr (i, j, pos, Sum.inl ()), ω =>
          ∫ s in Set.Ioc 0 u, g_p i j pos s ω ∂nnvolume
      | Sum.inr (i, j, pos, Sum.inr q), ω =>
          ∫ s in Set.Ioc 0 ⟨(q.1 : ℝ), q.2.1⟩, g_p i j pos s ω ∂nnvolume
    have hπ (m : ℕ) := isGridPartition_uniformNNRealGrid u m
    have hmesh : Tendsto (fun m ↦ (partitionMesh (uniformNNRealGrid u m) : ℝ)) atTop (𝓝 0) := by
      simpa only [NNReal.coe_zero] using
        NNReal.tendsto_coe.mpr (tendsto_partitionMesh_uniformNNRealGrid u)
    have hQV_eq (i j : Fin d) (pos : Bool) (v : ℝ≥0) :
        multiItoQuadVar (σR_p i j pos) v =ᵐ[P]
          fun ω ↦ ∫ s in Set.Ioc 0 v, g_p i j pos s ω ∂nnvolume := by
      filter_upwards [ae_all_iff.mpr fun k ↦
        (hσR_p i j pos k).locallyBrownianIntegrable.ae_memLp] with ω hω
      have hint_k (k : Fin q) :
          IntegrableOn (fun s ↦ (σR_p i j pos k s ω) ^ 2) (Set.Ioc 0 v) nnvolume := by
        have hmem : MemLp (fun s ↦ σR_p i j pos k s ω) 2 (nnvolume.restrict (Set.Ioc 0 v)) := by
          simpa only [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def] using hω k v
        exact hmem.integrable_sq
      simp only [multiItoQuadVar_apply, itoQuadVar_def, g_p]
      exact (MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_k k).symm
    obtain ⟨φ, hφ, hφ_ae⟩ := exists_strictMono_ae_forall_countable (f := f_seq) (g := f_lim)
      fun a ↦ by
        rcases a with i | ⟨i, j, pos, idx⟩
        · exact hB.tendstoInMeasure_dyadic_riemannIto_multiLocal hcW (hG_ad i) (hG_cont i)
            (fun r ↦ ((continuous_apply i).comp
              (PiLp.continuous_ofLp 2 fun _ : Fin d ↦ ℝ)).measurable.comp (hX_ad r))
            (hσ i) ((hb i).mono fun _ h ↦ h.mono_set (Set.Iic_subset_Iic.mpr hu))
            ((hX i).mono fun _ h t ht ↦ h t (ht.trans hu))
        · rcases idx with ⟨⟩ | q
          · exact (hB'.tendstoInMeasure_covariationSum_indepMultiIto hcW (hσR_p i j pos)
              (fun m ↦ isGridPartition_min le_rfl (hπ m))
              (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
                (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone u))
                hmesh)).congr_right (hQV_eq i j pos u)
          · exact (hB'.tendstoInMeasure_covariationSum_indepMultiIto hcW (hσR_p i j pos)
              (fun m ↦ isGridPartition_min (NNReal.coe_le_coe.mp
                (show ((⟨(q.1 : ℝ), q.2.1⟩ : ℝ≥0) : ℝ) ≤ (u : ℝ) from q.2.2)) (hπ m))
              (squeeze_zero (fun _ ↦ NNReal.coe_nonneg _)
                (fun m ↦ NNReal.coe_le_coe.mpr (partitionMesh_min_le (hπ m).monotone
                  ⟨(q.1 : ℝ), q.2.1⟩)) hmesh)).congr_right
              (hQV_eq i j pos ⟨(q.1 : ℝ), q.2.1⟩)
    have hstop_all : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ k : Fin q, ∀ s : ℝ≥0,
        stoppedProcess ((hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σ i k))
          (τ R) s ω =
        (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_s i k) s ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        IsFilteredPreBrownianReal.stoppedProcess_localItoIntegral_eq_itoIntegral_indist
          (hB'.coord_isFilteredPreBrownianReal k) (hcW k) (hσ' i k) (hτ_stop R) (hσR_s i k)
    have haug_all : ∀ᵐ ω ∂P, ∀ i : Fin d, ∀ k : Fin q, ∀ s : ℝ≥0,
        (hB'.coord_isFilteredPreBrownianReal k).localItoIntegral (σ i k) s ω =
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σ i k) s ω :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun k ↦
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_ambientNullAugmentation_indist
          (hcW k) (hσ i k)
    have hpair_cont : ∀ᵐ ω ∂P, ∀ i j : Fin d, ∀ pos : Bool,
        Continuous (fun r ↦ indepMultiIto hB' (σR_p i j pos) r ω) :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun pos ↦
        hB'.ae_continuous_indepMultiIto hcW (hσR_p i j pos)
    have hpair_int : ∀ᵐ ω ∂P, ∀ i j : Fin d, ∀ pos : Bool, ∀ S : ℝ≥0,
        IntegrableOn (fun r ↦ g_p i j pos r ω) (Set.Ioc 0 S) nnvolume :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun pos ↦ hgp_int i j pos
    have hlin_ito : ∀ᵐ ω ∂P, ∀ i j : Fin d, ∀ pos : Bool, ∀ k : Fin q, ∀ s : ℝ≥0,
        (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_p i j pos k) s ω =
        if pos then
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_s i k) s ω +
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_s j k) s ω
        else
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_s i k) s ω -
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_s j k) s ω := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ae_all_iff.mpr fun pos ↦
        ae_all_iff.mpr fun k ↦ ?_
      cases pos
      · filter_upwards [(hB'.coord_isFilteredPreBrownianReal k).itoIntegral_add_indist (hcW k)
          (hσR_s i k) ((hσR_s j k).const_mul (-1)),
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral_const_mul_indist (hcW k)
            (hσR_s j k) (-1)] with ω hadd hneg s
        have hfun : σR_p i j false k = σR_s i k + fun r ω ↦ (-1 : ℝ) * σR_s j k r ω := rfl
        rw [hfun, hadd s]; dsimp only [Pi.add_apply]; rw [hneg s]
        simp [sub_eq_add_neg]
      · filter_upwards [(hB'.coord_isFilteredPreBrownianReal k).itoIntegral_add_indist (hcW k)
          (hσR_s i k) (hσR_s j k)] with ω hadd s
        exact hadd s
    filter_upwards [hX_cont, ae_all_iff.mpr hX, ae_all_iff.mpr hb, hφ_ae, hstop_all, haug_all,
      hpair_cont, hpair_int, hlin_ito, ae_all_iff.mpr hG_stoch_eq, hsum_stoch_eq, hmem_sq] with
      ω hcX hXω hbω hφω hstopω haugω hpcω hpiω hlω hGsω hsumω hσlp htτ
    have hM_eq (i j : Fin d) (pos : Bool) (r : ℝ≥0) (hr : r ≤ u) :
        indepMultiIto hB' (σR_p i j pos) r ω =
          if pos then
            multiLocalItoIntegral hB (σ i) r ω + multiLocalItoIntegral hB (σ j) r ω
          else
            multiLocalItoIntegral hB (σ i) r ω - multiLocalItoIntegral hB (σ j) r ω := by
      have hcoord_s (i' : Fin d) (k : Fin q) :
          (hB'.coord_isFilteredPreBrownianReal k).itoIntegral (σR_s i' k) r ω =
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (σ i' k) r ω := by
        have hst := hstopω i' k r
        rw [stoppedProcess_eq_of_le ((WithTop.coe_le_coe.mpr hr).trans htτ.le)] at hst
        exact hst.symm.trans (haugω i' k r)
      cases pos
      · simp only [Bool.false_eq_true, ↓reduceIte, indepMultiIto_apply, multiLocalItoIntegral_apply]
        simp_rw [hlω i j false, ite_eq_right Bool.false_ne_true, hcoord_s, Finset.sum_sub_distrib]
      · simp only [↓reduceIte, indepMultiIto_apply, multiLocalItoIntegral_apply]
        simp only [hlω i j true, ↓reduceIte, hcoord_s, Finset.sum_add_distrib]
    have hqv_pair (i j : Fin d) (pos : Bool) :
        HasPathwiseQuadVarAlong
          (fun r : ℝ ↦ if pos then X r.toNNReal ω i + X r.toNNReal ω j
            else X r.toNNReal ω i - X r.toNNReal ω j)
          (densityStieltjes (hgp_nn i j pos · ω) (hpiω i j pos)) 0 (u : ℝ) atTop
          (fun m l ↦ (uniformNNRealGrid u (φ m) l : ℝ)) := by
      have hqv_M := hasPathwiseQuadVarAlong_of_clipped_covariationSum
        (V := densityStieltjes (hgp_nn i j pos · ω) (hpiω i j pos))
        (hpcω i j pos) (continuous_densityStieltjes _ (hpiω i j pos))
        (by simp [densityStieltjes_apply])
        (fun m ↦ hπ (φ m)) (hmesh.comp hφ.tendsto_atTop)
        (by simpa [f_seq, f_lim, densityStieltjes_apply, Real.toNNReal_coe] using
          hφω (Sum.inr (i, j, pos, Sum.inl ())))
        (fun q hq ↦ by
          have hq_nn : (⟨q, hq.1⟩ : ℝ≥0) = (q : ℝ).toNNReal := by ext; simp [hq.1]
          simpa [f_seq, f_lim, densityStieltjes_apply, hq_nn] using
            hφω (Sum.inr (i, j, pos, Sum.inr ⟨q, hq⟩)))
      have hb_int : IntegrableOn (fun s ↦ if pos then b s ω i + b s ω j else b s ω i - b s ω j)
          (Set.Ioc 0 u) nnvolume := by
        have hi := ((integrableOn_Iic_iff_Ioc_ito T₀).mp (hbω i)).mono_set
          (Set.Ioc_subset_Ioc_right hu)
        have hj := ((integrableOn_Iic_iff_Ioc_ito T₀).mp (hbω j)).mono_set
          (Set.Ioc_subset_Ioc_right hu)
        cases pos
        · exact hi.sub hj
        · exact hi.add hj
      let c₀ : ℝ := if pos then X 0 ω i + X 0 ω j else X 0 ω i - X 0 ω j
      have hAbv := continuousOn_and_bv_real_integral c₀ hb_int
      refine hasPathwiseQuadVarAlong_congr_Icc
        (hqv_M.add_of_boundedVariationOn u.coe_nonneg hAbv.1 hAbv.2) fun r hr ↦ ?_
      have hr_le : r.toNNReal ≤ u := Real.toNNReal_le_iff_le_coe.mpr hr.2
      have hXi := hXω i r.toNNReal (hr_le.trans hu)
      have hXj := hXω j r.toNNReal (hr_le.trans hu)
      dsimp only [Pi.add_apply]
      rw [hM_eq i j pos r.toNNReal hr_le, min_eq_left hr_le]
      cases pos
      · have hbi := ((integrableOn_Iic_iff_Ioc_ito T₀).mp (hbω i)).mono_set
          (Set.Ioc_subset_Ioc_right (hr_le.trans hu))
        have hbj := ((integrableOn_Iic_iff_Ioc_ito T₀).mp (hbω j)).mono_set
          (Set.Ioc_subset_Ioc_right (hr_le.trans hu))
        simp only [Bool.false_eq_true, ↓reduceIte, c₀]
        rw [integral_sub hbi hbj, ← integral_Iic_eq_Ioc_ito, ← integral_Iic_eq_Ioc_ito, hXi, hXj]
        ring
      · have hbi := ((integrableOn_Iic_iff_Ioc_ito T₀).mp (hbω i)).mono_set
          (Set.Ioc_subset_Ioc_right (hr_le.trans hu))
        have hbj := ((integrableOn_Iic_iff_Ioc_ito T₀).mp (hbω j)).mono_set
          (Set.Ioc_subset_Ioc_right (hr_le.trans hu))
        simp only [↓reduceIte, c₀]
        rw [integral_add hbi hbj, ← integral_Iic_eq_Ioc_ito, ← integral_Iic_eq_Ioc_ito, hXi, hXj]
        ring
    have hcross_lim (i j : Fin d) {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc 0 (u : ℝ))) :
        Tendsto (fun m : ℕ ↦ ∑ l : Fin (2 ^ φ m),
            h (uniformNNRealGrid u (φ m) l.castSucc : ℝ) *
              ((X (uniformNNRealGrid u (φ m) l.succ) ω i -
                  X (uniformNNRealGrid u (φ m) l.castSucc) ω i) *
                (X (uniformNNRealGrid u (φ m) l.succ) ω j -
                  X (uniformNNRealGrid u (φ m) l.castSucc) ω j)))
          atTop (𝓝 (∫ s in Set.Ioc 0 u,
            h (s : ℝ) * ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume)) := by
      have hraw := tendsto_weighted_cross_of_hasPathwiseQuadVarAlong
        (hgp_nn i j true · ω) (hgp_nn i j false · ω) (hpiω i j true) (hpiω i j false)
        (hqv_pair i j true) (hqv_pair i j false) hh
      simp_rw [Real.toNNReal_coe] at hraw
      have hint_eq : (1 / 4 : ℝ) * ∫ s in Set.Ioc 0 u,
          h (s : ℝ) * (g_p i j true s ω - g_p i j false s ω) ∂nnvolume =
          ∫ s in Set.Ioc 0 u, h (s : ℝ) * ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hs_lt : (s : WithTop ℝ≥0) ≤ τ R ω := (WithTop.coe_le_coe.mpr hs.2).trans htτ.le
        simp only [g_p, σR_p, σR_s, ite_eq_left hs_lt, ↓reduceIte, Bool.false_eq_true,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rwa [hint_eq] at hraw
    have hX_maps : Set.MapsTo (fun r : ℝ ↦ (r₀ + r, X r.toNNReal ω))
        (Set.Icc 0 (u : ℝ)) (Set.Icc r₀ (r₀ + (T₀ : ℝ)) ×ˢ Set.univ) := fun r hr ↦
      ⟨⟨le_add_of_nonneg_right hr.1,
        add_le_add_right (hr.2.trans (NNReal.coe_le_coe.mpr hu)) r₀⟩, trivial⟩
    have hX_real_cont : Continuous (fun r : ℝ ↦ (r₀ + r, X r.toNNReal ω)) :=
      (continuous_const.add continuous_id).prodMk (hcX.comp continuous_real_toNNReal)
    have ht_lim : Tendsto (fun m : ℕ ↦ ∑ l : Fin (2 ^ φ m),
        partialT F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
          (X (uniformNNRealGrid u (φ m) l.castSucc) ω) *
          ((uniformNNRealGrid u (φ m) l.succ : ℝ) -
            (uniformNNRealGrid u (φ m) l.castSucc : ℝ)))
        atTop (𝓝 (∫ s in Set.Ioc 0 u, partialT F (r₀ + (s : ℝ)) (X s ω) ∂nnvolume)) := by
      have ht_cont : ContinuousOn (fun r : ℝ ↦ partialT F (r₀ + r) (X r.toNNReal ω))
          (Set.Icc 0 (u : ℝ)) :=
        hF.continuousOn_partialT.comp hX_real_cont.continuousOn hX_maps
      simpa only [Real.toNNReal_coe] using tendsto_leftRiemannSum_nnvolume ht_cont hφ
    have hx_lim (i : Fin d) : Tendsto (fun m : ℕ ↦ ∑ l : Fin (2 ^ φ m),
        partialX i F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
          (X (uniformNNRealGrid u (φ m) l.castSucc) ω) *
          (X (uniformNNRealGrid u (φ m) l.succ) ω i -
            X (uniformNNRealGrid u (φ m) l.castSucc) ω i))
        atTop (𝓝 (multiLocalItoIntegral hB (H_i i) u ω +
          ∫ s in Set.Iic u, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i ∂nnvolume)) := by
      have hraw := hφω (Sum.inl i)
      dsimp only [f_lim] at hraw
      rw [hGsω i] at hraw
      have hrew1 (m : ℕ) : f_seq (Sum.inl i) (φ m) ω = ∑ l : Fin (2 ^ φ m),
          partialX i F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
            (X (uniformNNRealGrid u (φ m) l.castSucc) ω) *
            (X (uniformNNRealGrid u (φ m) l.succ) ω i -
              X (uniformNNRealGrid u (φ m) l.castSucc) ω i) := by
        dsimp only [f_seq]; rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hl_le : uniformNNRealGrid u (φ m) l.castSucc ≤ T₀ :=
          ((hπ (φ m)).mem_Icc l.castSucc).2.trans hu
        have ht1 : (((l : ℝ≥0) * u) / (2 ^ (φ m) : ℝ≥0)) =
            uniformNNRealGrid u (φ m) l.castSucc := by simp [uniformNNRealGrid_apply]
        have ht2 : ((((l + 1 : ℕ) : ℝ≥0) * u) / (2 ^ (φ m) : ℝ≥0)) =
            uniformNNRealGrid u (φ m) l.succ := by simp [uniformNNRealGrid_apply]
        dsimp only [G_clamp]; rw [ht1, ht2, hcl_eq hl_le]
      have hrew2 : ∫ s in Set.Iic u, G_clamp i s ω * b s ω i ∂nnvolume =
          ∫ s in Set.Iic u, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
          dsimp only [G_clamp]; rw [hcl_eq (hs.trans hu)]
      rw [hrew2] at hraw
      exact hraw.congr fun m ↦ hrew1 m
    have hxx_lim : Tendsto (fun m : ℕ ↦ ∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin (2 ^ φ m),
        hessianX F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
          (X (uniformNNRealGrid u (φ m) l.castSucc) ω) i j *
          ((X (uniformNNRealGrid u (φ m) l.succ) ω i -
              X (uniformNNRealGrid u (φ m) l.castSucc) ω i) *
            (X (uniformNNRealGrid u (φ m) l.succ) ω j -
              X (uniformNNRealGrid u (φ m) l.castSucc) ω j)))
        atTop (𝓝 (∑ i : Fin d, ∑ j : Fin d, ∫ s in Set.Ioc 0 u,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦ by
        simpa only [Function.comp_apply, Real.toNNReal_coe] using
          hcross_lim i j ((hF.continuousOn_hessianX i j).comp hX_real_cont.continuousOn hX_maps)
    have hqv_tot : Tendsto (fun m : ℕ ↦ ∑ i : Fin d, ∑ l : Fin (2 ^ φ m),
        (X (uniformNNRealGrid u (φ m) l.succ) ω i -
          X (uniformNNRealGrid u (φ m) l.castSucc) ω i) ^ 2)
        atTop (𝓝 (∑ i : Fin d, ∫ s in Set.Ioc 0 u,
          1 * ∑ k : Fin q, σ i k s ω * σ i k s ω ∂nnvolume)) := by
      have hsum := tendsto_finsetSum Finset.univ fun i _ ↦
        hcross_lim i i (continuousOn_const (c := (1 : ℝ)))
      refine hsum.congr fun m ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    obtain ⟨M_qv, hM_qv⟩ := hqv_tot.bddAbove_range
    obtain ⟨C_X, hC_X⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := u)).exists_bound_of_continuousOn
      hcX.continuousOn
    let Rem (m : ℕ) : ℝ := ∑ l : Fin (2 ^ φ m),
      let t₁ := r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ)
      let t₂ := r₀ + (uniformNNRealGrid u (φ m) l.succ : ℝ)
      let x₁ := X (uniformNNRealGrid u (φ m) l.castSucc) ω
      let x₂ := X (uniformNNRealGrid u (φ m) l.succ) ω
      (F t₂ x₂ - F t₁ x₁ - partialT F t₁ x₁ * (t₂ - t₁) -
        ∑ i : Fin d, partialX i F t₁ x₁ * (x₂ i - x₁ i) -
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F t₁ x₁ i j * (x₂ i - x₁ i) * (x₂ j - x₁ j))
    have hRem_zero : Tendsto Rem atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]; intro ε hε
      let L_bd : ℝ := (u : ℝ) + max M_qv 0 + 1
      have hL_pos : 0 < L_bd := by linarith [u.coe_nonneg, le_max_right M_qv 0]
      obtain ⟨δ, hδ, htaylor⟩ := exists_pos_spacetime_multidim_taylor_bound hF
        (C := C_X) (ε := ε / (2 * L_bd)) (div_pos hε (by positivity))
      obtain ⟨η, hη, hosc⟩ := Metric.uniformContinuousOn_iff_le.mp
        ((isCompact_Icc (a := (0 : ℝ)) (b := (u : ℝ))).uniformContinuousOn_of_continuous
          (hcX.comp continuous_real_toNNReal).continuousOn) δ hδ
      have hmesh_lim := (hmesh.comp hφ.tendsto_atTop).eventually
        (Iio_mem_nhds (lt_min hδ hη))
      filter_upwards [hmesh_lim] with m hm
      have hdt_δ : (partitionMesh (uniformNNRealGrid u (φ m)) : ℝ) ≤ δ :=
        hm.le.trans (min_le_left _ _)
      have hdt_η : (partitionMesh (uniformNNRealGrid u (φ m)) : ℝ) ≤ η :=
        hm.le.trans (min_le_right _ _)
      rw [Real.dist_eq, sub_zero]
      calc |Rem m|
          ≤ ∑ l : Fin (2 ^ φ m), (ε / (2 * L_bd)) *
              (((uniformNNRealGrid u (φ m) l.succ : ℝ) -
                  (uniformNNRealGrid u (φ m) l.castSucc : ℝ)) +
                ∑ i : Fin d, (X (uniformNNRealGrid u (φ m) l.succ) ω i -
                  X (uniformNNRealGrid u (φ m) l.castSucc) ω i) ^ 2) := by
            refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            have h1 := ((hπ (φ m)).mem_Icc l.castSucc)
            have h2 := ((hπ (φ m)).mem_Icc l.succ)
            have ht1_mem : r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ) ∈
                Set.Icc r₀ (r₀ + (T₀ : ℝ)) :=
              ⟨le_add_of_nonneg_right (uniformNNRealGrid u (φ m) l.castSucc).coe_nonneg,
                add_le_add_right (NNReal.coe_le_coe.mpr (h1.2.trans hu)) r₀⟩
            have ht2_mem : r₀ + (uniformNNRealGrid u (φ m) l.succ : ℝ) ∈
                Set.Icc r₀ (r₀ + (T₀ : ℝ)) :=
              ⟨le_add_of_nonneg_right (uniformNNRealGrid u (φ m) l.succ).coe_nonneg,
                add_le_add_right (NNReal.coe_le_coe.mpr (h2.2.trans hu)) r₀⟩
            have ht12 : r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ) ≤
                r₀ + (uniformNNRealGrid u (φ m) l.succ : ℝ) :=
              add_le_add_right (NNReal.coe_le_coe.mpr ((hπ (φ m)).monotone
                (Fin.castSucc_le_succ l))) r₀
            have hdt_le : (r₀ + (uniformNNRealGrid u (φ m) l.succ : ℝ)) -
                (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ)) ≤ δ := by
              rw [add_sub_add_left_eq_sub]
              exact (coe_sub_coe_le_partitionMesh (hπ (φ m)).monotone l).trans hdt_δ
            have hdist_sub : dist (uniformNNRealGrid u (φ m) l.succ : ℝ)
                (uniformNNRealGrid u (φ m) l.castSucc : ℝ) ≤ η := by
              rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr
                ((hπ (φ m)).monotone (Fin.castSucc_le_succ l))))]
              exact (coe_sub_coe_le_partitionMesh (hπ (φ m)).monotone l).trans hdt_η
            have hdx_le : ‖X (uniformNNRealGrid u (φ m) l.succ) ω -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω‖ ≤ δ := by
              rw [← dist_eq_norm]
              have hosc' := hosc (uniformNNRealGrid u (φ m) l.succ : ℝ)
                ⟨(uniformNNRealGrid u (φ m) l.succ).coe_nonneg, NNReal.coe_le_coe.mpr h2.2⟩
                (uniformNNRealGrid u (φ m) l.castSucc : ℝ)
                ⟨(uniformNNRealGrid u (φ m) l.castSucc).coe_nonneg, NNReal.coe_le_coe.mpr h1.2⟩
                hdist_sub
              dsimp only [Function.comp_apply] at hosc'
              rwa [Real.toNNReal_coe, Real.toNNReal_coe] at hosc'
            simpa only [add_sub_add_left_eq_sub] using
              htaylor _ ht1_mem _ ht2_mem ht12 _ _ (hC_X _ h1) (hC_X _ h2) hdt_le hdx_le
        _ = (ε / (2 * L_bd)) * ((u : ℝ) + ∑ i : Fin d, ∑ l : Fin (2 ^ φ m),
              (X (uniformNNRealGrid u (φ m) l.succ) ω i -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω i) ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Fin.sum_univ_succ_sub_castSucc
              (fun j ↦ (uniformNNRealGrid u (φ m) j : ℝ)), (hπ (φ m)).last_eq,
              (hπ (φ m)).zero_eq, NNReal.coe_zero, sub_zero, Finset.sum_comm]
        _ ≤ (ε / (2 * L_bd)) * L_bd := by
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hε.le (by positivity))
            have hmem_rg : (∑ i : Fin d, ∑ l : Fin (2 ^ φ m),
                (X (uniformNNRealGrid u (φ m) l.succ) ω i -
                  X (uniformNNRealGrid u (φ m) l.castSucc) ω i) ^ 2) ≤ M_qv :=
              hM_qv ⟨m, rfl⟩
            dsimp only [L_bd]; linarith [le_max_left M_qv 0]
        _ < ε := by rw [show ε / (2 * L_bd) * L_bd = ε / 2 by field_simp]; exact half_lt_self hε
    have htel (m : ℕ) : F (r₀ + (u : ℝ)) (X u ω) - F r₀ (X 0 ω) =
        (∑ l : Fin (2 ^ φ m),
          partialT F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
            (X (uniformNNRealGrid u (φ m) l.castSucc) ω) *
            ((uniformNNRealGrid u (φ m) l.succ : ℝ) -
              (uniformNNRealGrid u (φ m) l.castSucc : ℝ))) +
        (∑ i : Fin d, ∑ l : Fin (2 ^ φ m),
          partialX i F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
            (X (uniformNNRealGrid u (φ m) l.castSucc) ω) *
            (X (uniformNNRealGrid u (φ m) l.succ) ω i -
              X (uniformNNRealGrid u (φ m) l.castSucc) ω i)) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin (2 ^ φ m),
          hessianX F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
            (X (uniformNNRealGrid u (φ m) l.castSucc) ω) i j *
            ((X (uniformNNRealGrid u (φ m) l.succ) ω i -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω i) *
              (X (uniformNNRealGrid u (φ m) l.succ) ω j -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω j))) + Rem m := by
      have hsum_F : ∑ l : Fin (2 ^ φ m),
          (F (r₀ + (uniformNNRealGrid u (φ m) l.succ : ℝ))
              (X (uniformNNRealGrid u (φ m) l.succ) ω) -
            F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
              (X (uniformNNRealGrid u (φ m) l.castSucc) ω)) =
          F (r₀ + (u : ℝ)) (X u ω) - F r₀ (X 0 ω) := by
        simpa only [(hπ (φ m)).last_eq, (hπ (φ m)).zero_eq, NNReal.coe_zero, add_zero] using
          Fin.sum_univ_succ_sub_castSucc (fun l : Fin (2 ^ φ m + 1) ↦
            F (r₀ + (uniformNNRealGrid u (φ m) l : ℝ)) (X (uniformNNRealGrid u (φ m) l) ω))
      rw [← hsum_F]; dsimp only [Rem]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      have hcomm2 : (∑ i : Fin d, ∑ j : Fin d, ∑ l : Fin (2 ^ φ m),
          hessianX F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
            (X (uniformNNRealGrid u (φ m) l.castSucc) ω) i j *
            ((X (uniformNNRealGrid u (φ m) l.succ) ω i -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω i) *
              (X (uniformNNRealGrid u (φ m) l.succ) ω j -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω j))) =
          ∑ l : Fin (2 ^ φ m), ∑ i : Fin d, ∑ j : Fin d,
            hessianX F (r₀ + (uniformNNRealGrid u (φ m) l.castSucc : ℝ))
              (X (uniformNNRealGrid u (φ m) l.castSucc) ω) i j *
              (X (uniformNNRealGrid u (φ m) l.succ) ω i -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω i) *
              (X (uniformNNRealGrid u (φ m) l.succ) ω j -
                X (uniformNNRealGrid u (φ m) l.castSucc) ω j) := by
        simp_rw [Finset.sum_comm (t := Finset.univ (α := Fin (2 ^ φ m)))]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcomm2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [← Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        ring
    have hRHS_lim := (((ht_lim.add (tendsto_finsetSum Finset.univ fun i _ ↦ hx_lim i)).add
      (hxx_lim.const_mul (1 / 2 : ℝ))).add hRem_zero)
    rw [add_zero] at hRHS_lim
    have heq_lim := tendsto_nhds_unique
      ((tendsto_const_nhds (x := F (r₀ + (u : ℝ)) (X u ω) - F r₀ (X 0 ω))).congr
        fun m ↦ htel m) hRHS_lim
    have hpath_cont : Continuous (fun s : ℝ≥0 ↦ (r₀ + (s : ℝ), X s ω)) :=
      (continuous_const.add NNReal.continuous_coe).prodMk hcX
    have hmaps_u : Set.MapsTo (fun s : ℝ≥0 ↦ (r₀ + (s : ℝ), X s ω)) (Set.Icc 0 u)
        (Set.Icc r₀ (r₀ + (T₀ : ℝ)) ×ˢ Set.univ) := fun s hs ↦
      ⟨⟨le_add_of_nonneg_right s.coe_nonneg,
        add_le_add_right (NNReal.coe_le_coe.mpr (hs.2.trans hu)) r₀⟩, trivial⟩
    have ht_int_u : IntegrableOn (fun s : ℝ≥0 ↦ partialT F (r₀ + (s : ℝ)) (X s ω))
        (Set.Iic u) nnvolume :=
      ((hF.continuousOn_partialT.comp hpath_cont.continuousOn hmaps_u).integrableOn_compact
        isCompact_Icc).mono_set fun _ hs ↦ ⟨zero_le, hs⟩
    have hi_int_u (i : Fin d) : IntegrableOn (fun s : ℝ≥0 ↦
        partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i) (Set.Iic u) nnvolume := by
      have hi_cont : ContinuousOn (fun s : ℝ≥0 ↦ partialX i F (r₀ + (s : ℝ)) (X s ω))
          (Set.Icc 0 u) :=
        (hF.continuousOn_partialX i).comp hpath_cont.continuousOn hmaps_u
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hi_cont
      have hbi := (hbω i).mono_set (Set.Iic_subset_Iic.mpr hu)
      have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ partialX i F (r₀ + (s : ℝ)) (X s ω))
          (nnvolume.restrict (Set.Iic u)) :=
        (hi_cont.mono fun _ hs ↦ ⟨zero_le, hs⟩).aestronglyMeasurable measurableSet_Iic
      exact (hbi.norm.const_mul C).mono'
        (show AEStronglyMeasurable (fun s : ℝ≥0 ↦ partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i)
          (nnvolume.restrict (Set.Iic u)) from hsm.mul hbi.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Iic).mono fun s hs ↦ by
          have hbd := hC s ⟨zero_le, hs⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using hbd) (abs_nonneg _))
    have hdrift_int_u : IntegrableOn (fun s : ℝ≥0 ↦
        ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i) (Set.Iic u) nnvolume :=
      integrable_finsetSum Finset.univ fun i _ ↦ hi_int_u i
    have hsum_drift_int : ∑ i : Fin d,
        ∫ s in Set.Iic u, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i ∂nnvolume =
        ∫ s in Set.Iic u, ∑ i : Fin d,
          partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i ∂nnvolume :=
      (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hi_int_u i).symm
    have hij_int (i j : Fin d) : IntegrableOn (fun s : ℝ≥0 ↦
        hessianX F (r₀ + (s : ℝ)) (X s ω) i j * ∑ k : Fin q, σ i k s ω * σ j k s ω)
        (Set.Ioc 0 u) nnvolume := by
      have hij_cont : ContinuousOn (fun s : ℝ≥0 ↦ hessianX F (r₀ + (s : ℝ)) (X s ω) i j)
          (Set.Icc 0 u) :=
        (hF.continuousOn_hessianX i j).comp hpath_cont.continuousOn hmaps_u
      obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hij_cont
      have hprod_int : IntegrableOn (fun s : ℝ≥0 ↦ ∑ k : Fin q, σ i k s ω * σ j k s ω)
          (Set.Ioc 0 u) nnvolume :=
        integrable_finsetSum Finset.univ fun k _ ↦ (hσlp i k).integrable_mul (hσlp j k)
      have hsm : AEStronglyMeasurable (fun s : ℝ≥0 ↦ hessianX F (r₀ + (s : ℝ)) (X s ω) i j)
          (nnvolume.restrict (Set.Ioc 0 u)) :=
        (hij_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
      exact (hprod_int.norm.const_mul C).mono'
        (show AEStronglyMeasurable (fun s : ℝ≥0 ↦
            hessianX F (r₀ + (s : ℝ)) (X s ω) i j * ∑ k : Fin q, σ i k s ω * σ j k s ω)
          (nnvolume.restrict (Set.Ioc 0 u)) from hsm.mul hprod_int.aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          have hbd := hC s ⟨zero_le, hs.2⟩
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (by simpa only [Real.norm_eq_abs] using hbd) (abs_nonneg _))
    have hhess_int_u : IntegrableOn (fun s : ℝ≥0 ↦ (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        hessianX F (r₀ + (s : ℝ)) (X s ω) i j * ∑ k : Fin q, σ i k s ω * σ j k s ω)
        (Set.Iic u) nnvolume := by
      rw [integrableOn_Iic_iff_Ioc_ito]
      exact Integrable.const_mul (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hij_int i j) _
    have hsum_hess_int : (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d,
        ∫ s in Set.Ioc 0 u, hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
          ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume) =
        ∫ s in Set.Iic u, (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume := by
      have hinner (i : Fin d) : (∑ j : Fin d,
          ∫ s in Set.Ioc 0 u, hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume) =
          ∫ s in Set.Ioc 0 u, ∑ j : Fin d, hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume :=
        (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hij_int i j).symm
      simp_rw [hinner]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ hij_int i j,
        ← integral_const_mul, integral_Iic_eq_Ioc_ito]
    have hsplit_int : ∫ s in Set.Iic u, (partialT F (r₀ + (s : ℝ)) (X s ω) +
        ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω) ∂nnvolume =
        (∫ s in Set.Iic u, partialT F (r₀ + (s : ℝ)) (X s ω) ∂nnvolume) +
        (∫ s in Set.Iic u, ∑ i : Fin d,
          partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i ∂nnvolume) +
        ∫ s in Set.Iic u, (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω ∂nnvolume := by
      have h12 : IntegrableOn (fun s : ℝ≥0 ↦ partialT F (r₀ + (s : ℝ)) (X s ω) +
          ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i) (Set.Iic u) nnvolume :=
        ht_int_u.add hdrift_int_u
      exact (MeasureTheory.integral_add h12 hhess_int_u).trans
        (congrArg (· + _) (MeasureTheory.integral_add ht_int_u hdrift_int_u))
    rw [hsplit_int, ← hsum_hess_int, ← hsum_drift_int, integral_Iic_eq_Ioc_ito u]
    rw [Finset.sum_add_distrib, ← hsumω] at heq_lim
    linarith
  filter_upwards [hτ_top, ae_all_iff.mpr hon_R] with ω htop hR
  obtain ⟨R, hR'⟩ := (htop.eventually (eventually_gt_nhds (WithTop.coe_lt_top u))).exists
  exact hR R hR'

/-- Simultaneous `P`-a.s. anisotropic `C^{1,2}` multidimensional space-time Itô formula on
`[0, T₀]` for a continuous adapted semimartingale `X` driven by `IsFilteredIndepPreBrownian`
(`multiLocalItoIntegral`). -/
theorem spacetime_multidim_ito_formula
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {r₀ : ℝ} {T₀ : ℝ≥0} {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F)
    {X : ℝ≥0 → Ω → Euc d} {b : ℝ≥0 → Ω → Euc d} {σ : Fin d → Fin q → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i : Fin d, ∀ k : Fin q, LocallyBrownianIntegrable ℱ P (σ i k))
    (hb : ∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω i) (Set.Iic T₀) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) t ω +
        ∫ s in Set.Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      F (r₀ + (t : ℝ)) (X t ω) - F r₀ (X 0 ω) =
        multiLocalItoIntegral hB (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') * σ i k r ω')
          r) t ω +
        ∫ s in Set.Iic t, (partialT F (r₀ + (s : ℝ)) (X s ω) +
          ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
              ∑ k : Fin q, σ i k s ω * σ j k s ω) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  let H_sum (k : Fin q) (r : ℝ≥0) (ω' : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') * σ i k r ω') r
  have hH_sum_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H_sum k) := by
    have heq : H_sum k = fun (r : ℝ≥0) ω' ↦ ∑ i : Fin d, (Set.Iic T₀).indicator
        (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') * σ i k r ω') r := by
      ext r ω'; dsimp only [H_sum]; by_cases hr : r ≤ T₀ <;> simp [hr]
    rw [heq]
    exact locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_spacetime_grad hF hX_ad hX_cont hσ i k
  have hLc : ∀ᵐ ω ∂P,
      ContinuousOn (fun t : ℝ≥0 ↦ F (r₀ + (t : ℝ)) (X t ω) - F r₀ (X 0 ω)) (Set.Icc 0 T₀) := by
    filter_upwards [hX_cont] with ω hcX
    have hmaps : Set.MapsTo (fun t : ℝ≥0 ↦ (r₀ + (t : ℝ), X t ω)) (Set.Icc 0 T₀)
        (Set.Icc r₀ (r₀ + (T₀ : ℝ)) ×ˢ Set.univ) := fun t ht ↦
      ⟨⟨le_add_of_nonneg_right t.coe_nonneg,
        add_le_add_right (NNReal.coe_le_coe.mpr ht.2) r₀⟩, trivial⟩
    exact (hF.continuousOn_val.comp
      ((continuous_const.add NNReal.continuous_coe).prodMk hcX).continuousOn hmaps).sub
      continuousOn_const
  have hRc : ∀ᵐ ω ∂P, ContinuousOn (fun t : ℝ≥0 ↦ multiLocalItoIntegral hB H_sum t ω +
      ∫ s in Set.Iic t, (partialT F (r₀ + (s : ℝ)) (X s ω) +
        ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
        (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
            ∑ k : Fin q, σ i k s ω * σ j k s ω) ∂nnvolume) (Set.Icc 0 T₀) := by
    filter_upwards [hB.ae_continuous_multiLocalItoIntegral hcW hH_sum_loc,
      ae_integrableOn_spacetime_ito_drift hF hX_cont hσ hb] with ω hcM hdrift
    have hAbv := (continuousOn_and_boundedVariationOn_integral_Ioc
      ((integrableOn_Iic_iff_Ioc_ito T₀).mp hdrift)).1
    exact hcM.continuousOn.add (hAbv.congr fun t ht ↦ by
      dsimp only; rw [min_eq_left ht.2, integral_Iic_eq_Ioc_ito])
  exact ae_forall_Iic_of_rat_and_T hLc hRc
    (spacetime_multidim_ito_formula_fixed_time hB hcW hF hX_ad hX_cont hσ hb hX T₀ le_rfl)
    (spacetime_multidim_ito_formula_fixed_time hB hcW hF hX_ad hX_cont hσ hb hX 0 zero_le)
    fun r hr ↦ spacetime_multidim_ito_formula_fixed_time hB hcW hF hX_ad hX_cont hσ hb hX
      ⟨r, hr.1⟩ (NNReal.coe_le_coe.mp hr.2)

/-- Anisotropic `C^{1,2}` multidimensional space-time Itô formula when `X` is strongly
predictable (`IsStronglyPredictable ℱ X`), eliminating `predictableLeftSample`. -/
theorem spacetime_multidim_ito_formula_predictable
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ W P)
    (hcW : ∀ k : Fin q, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω))
    {r₀ : ℝ} {T₀ : ℝ≥0} {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F)
    {X : ℝ≥0 → Ω → Euc d} {b : ℝ≥0 → Ω → Euc d} {σ : Fin d → Fin q → ℝ≥0 → Ω → ℝ}
    (hX_ad : Adapted ℱ X) (hX_pred : IsStronglyPredictable ℱ X)
    (hX_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (hσ : ∀ i : Fin d, ∀ k : Fin q, LocallyBrownianIntegrable ℱ P (σ i k))
    (hb : ∀ i : Fin d, ∀ᵐ ω ∂P, IntegrableOn (fun s ↦ b s ω i) (Set.Iic T₀) nnvolume)
    (hX : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      X t ω i = X 0 ω i + multiLocalItoIntegral hB (σ i) t ω +
        ∫ s in Set.Iic t, b s ω i ∂nnvolume) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      F (r₀ + (t : ℝ)) (X t ω) - F r₀ (X 0 ω) =
        multiLocalItoIntegral hB (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
          ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω') * σ i k r ω') r) t ω +
        ∫ s in Set.Iic t, (partialT F (r₀ + (s : ℝ)) (X s ω) +
          ∑ i : Fin d, partialX i F (r₀ + (s : ℝ)) (X s ω) * b s ω i +
          (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
            hessianX F (r₀ + (s : ℝ)) (X s ω) i j *
              ∑ k : Fin q, σ i k s ω * σ j k s ω) ∂nnvolume := by
  have := hB.isProbabilityMeasure
  let clampT (t : ℝ) : ℝ := max r₀ (min (r₀ + (T₀ : ℝ)) t)
  let H_sum (k : Fin q) (r : ℝ≥0) (ω' : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') * σ i k r ω') r
  let H_clean (k : Fin q) (r : ℝ≥0) (ω' : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦
      ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω') * σ i k r ω') r
  have hH_sum_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H_sum k) := by
    have heq : H_sum k = fun (r : ℝ≥0) ω' ↦ ∑ i : Fin d, (Set.Iic T₀).indicator
        (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') * σ i k r ω') r := by
      ext r ω'; dsimp only [H_sum]; by_cases hr : r ≤ T₀ <;> simp [hr]
    rw [heq]
    exact locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦
      locallyBrownianIntegrable_spacetime_grad hF hX_ad hX_cont hσ i k
  have hH_clean_loc (k : Fin q) : LocallyBrownianIntegrable ℱ P (H_clean k) := by
    have hci (i : Fin d) : LocallyBrownianIntegrable ℱ P (fun r ω' ↦ (Set.Iic T₀).indicator
        (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (X r ω') * σ i k r ω') r) := by
      let g_cont (r : ℝ≥0) (ω : Ω) : ℝ := partialX i F (clampT (r₀ + (r : ℝ))) (X r ω)
      have hcont := continuous_clamped_partialX hF i
      have hg_pred : IsStronglyPredictable ℱ g_cont := by
        let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        have hr_meas : Measurable (fun p : ℝ≥0 × Ω ↦ r₀ + (p.1 : ℝ)) :=
          measurable_const.add (NNReal.continuous_coe.measurable.comp ℱ.measurable_fst_predictable)
        exact (hcont.measurable.comp (hr_meas.prodMk hX_pred.measurable)).stronglyMeasurable
      have hg_cont : ∀ᵐ ω ∂P, Continuous (fun r ↦ g_cont r ω) :=
        hX_cont.mono fun ω hcX ↦
          hcont.comp ((continuous_const.add NNReal.continuous_coe).prodMk hcX)
      have hcut := locallyBrownianIntegrable_indicator_Iic
        ((hσ i k).mul_continuous_predictable hg_pred hg_cont) T₀
      have hfn : (fun (r : ℝ≥0) ω' ↦ (Set.Iic T₀).indicator
            (fun _ ↦ g_cont r ω' * σ i k r ω') r) =
          fun (r : ℝ≥0) ω' ↦ (Set.Iic T₀).indicator
            (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (X r ω') * σ i k r ω') r := by
        ext r ω'; by_cases hr : r ≤ T₀
        · have hcl : clampT (r₀ + (r : ℝ)) = r₀ + (r : ℝ) := by
            dsimp only [clampT]
            rw [min_eq_right (add_le_add_right (NNReal.coe_le_coe.mpr hr) r₀),
              max_eq_right (le_add_of_nonneg_right r.coe_nonneg)]
          simp [g_cont, hr, hcl]
        · simp [hr]
      rwa [hfn] at hcut
    have heq : H_clean k = fun (r : ℝ≥0) ω' ↦ ∑ i : Fin d, (Set.Iic T₀).indicator
        (fun _ ↦ partialX i F (r₀ + (r : ℝ)) (X r ω') * σ i k r ω') r := by
      ext r ω'; dsimp only [H_clean]; by_cases hr : r ≤ T₀ <;> simp [hr]
    rw [heq]
    exact locallyBrownianIntegrable_finset_sum Finset.univ fun i _ ↦ hci i
  have hM_indist : multiLocalItoIntegral hB H_sum ≡ᵐ[P] multiLocalItoIntegral hB H_clean := by
    have hk_ind (k : Fin q) :
        (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H_sum k) ≡ᵐ[P]
          (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H_clean k) :=
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral_congr_indist (hcW k)
        (hH_sum_loc k) (hH_clean_loc k).isStronglyPredictable fun T ↦ by
        filter_upwards [hX_cont] with ω hcX
        filter_upwards with s
        dsimp only [H_sum, H_clean]
        by_cases hs : s ≤ T₀
        · simp only [Set.indicator_of_mem (show s ∈ Set.Iic T₀ from hs),
            predictableLeftSample_eq_of_continuous hcX s]
        · simp only [Set.indicator_of_notMem (show s ∉ Set.Iic T₀ from hs)]
    filter_upwards [ae_all_iff.mpr hk_ind] with ω hω r
    simp only [multiLocalItoIntegral_apply]
    exact Finset.sum_congr rfl fun k _ ↦ hω k r
  filter_upwards [spacetime_multidim_ito_formula hB hcW hF hX_ad hX_cont hσ hb hX,
    hM_indist] with ω hito hM t ht
  rw [← hM t]
  exact hito t ht

private lemma spaceTime_drift_inner_trace_eq {d q : ℕ} (F : ℝ → Euc d → ℝ)
    (b_val : Euc d) (σ_val : Mat d q) (t : ℝ) (x : Euc d) :
    (partialT F t x + ∑ i : Fin d, partialX i F t x * b_val i +
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
        hessianX F t x i j * ∑ k : Fin q, σ_val i k * σ_val j k) =
    partialT F t x + inner ℝ b_val (gradX F t x) +
      (1 / 2 : ℝ) * Matrix.trace (σ_val * σ_val.transpose * hessianX F t x) := by
  have h1 : ∑ i : Fin d, partialX i F t x * b_val i = inner ℝ b_val (gradX F t x) := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, gradX_apply,
      partialX_apply]
  have h2 : ∑ i : Fin d, ∑ j : Fin d,
        hessianX F t x i j * ∑ k : Fin q, σ_val i k * σ_val j k =
      Matrix.trace (σ_val * σ_val.transpose * hessianX F t x) := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h1, h2]

/-- Space-time multidimensional `C^{1,2}` Itô formula along an `IsDiffusionSDESolution`. -/
theorem IsDiffusionSDESolution.spacetime_ito
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {r₀ : ℝ} {T₀ : ℝ≥0} {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X)
    {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      F (r₀ + (t : ℝ)) (X t ω) - F r₀ (X₀ ω) =
        multiLocalItoIntegral hX.isBrownian
          (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
            ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') *
              σ (r₀ + (r : ℝ)) (X r ω') i k) r) t ω +
        ∫ s in Set.Iic t, (partialT F (r₀ + (s : ℝ)) (X s ω) +
          inner ℝ (b (r₀ + (s : ℝ)) (X s ω)) (gradX F (r₀ + (s : ℝ)) (X s ω)) +
          (1 / 2 : ℝ) * Matrix.trace (σ (r₀ + (s : ℝ)) (X s ω) *
            (σ (r₀ + (s : ℝ)) (X s ω)).transpose *
              hessianX F (r₀ + (s : ℝ)) (X s ω))) ∂nnvolume := by
  let b_proc (s : ℝ≥0) (ω : Ω) : Euc d := b (r₀ + (s : ℝ)) (X s ω)
  let σ_proc (i : Fin d) (k : Fin q) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (s : ℝ)) (X s ω) i k) s
  have hX_eq : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      X t ω i = X 0 ω i + multiLocalItoIntegral hX.isBrownian (σ_proc i) t ω +
        ∫ s in Set.Iic t, b_proc s ω i ∂nnvolume := fun i ↦ by
    filter_upwards [hX.sde_ae_eq i, hX.zero_ae_eq] with ω hω h0 t ht
    simpa only [h0, b_proc, σ_proc] using hω t ht
  have hito := spacetime_multidim_ito_formula hX.isBrownian hX.ae_continuous_W hF
    hX.adapted_X hX.ae_continuous_X hX.locallyBrownianIntegrable_diff hX.ae_integrableOn_drift
    hX_eq
  have hrew_st : (fun (k : Fin q) (r : ℝ≥0) (ω' : Ω) ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') *
          σ_proc i k r ω') r) =
      fun (k : Fin q) (r : ℝ≥0) (ω' : Ω) ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (predictableLeftSample X r ω') *
          σ (r₀ + (r : ℝ)) (X r ω') i k) r := by
    ext k r ω'; dsimp only [σ_proc]
    by_cases hr : r ≤ T₀ <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
      Set.mem_Iic, hr, not_false_eq_true]
  filter_upwards [hito, hX.zero_ae_eq] with ω hω hX0 t ht
  have h1 := hω t ht
  rw [hX0, hrew_st] at h1
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
  have hsT : s ∈ Set.Iic T₀ := hs.trans ht
  simp only [Set.indicator_of_mem hsT]
  exact spaceTime_drift_inner_trace_eq F (b (r₀ + (s : ℝ)) (X s ω))
    (σ (r₀ + (s : ℝ)) (X s ω)) (r₀ + (s : ℝ)) (X s ω)

/-- Space-time multidimensional `C^{1,2}` Itô formula along an `IsDiffusionSDESolution` when
`X` is strongly predictable (`IsStronglyPredictable ℱ X`), without `predictableLeftSample`. -/
theorem IsDiffusionSDESolution.spacetime_ito_predictable
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {d q : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin q → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {b : ℝ → Euc d → Euc d} {σ : ℝ → Euc d → Mat d q}
    {r₀ : ℝ} {T₀ : ℝ≥0} {X₀ : Ω → Euc d} {X : ℝ≥0 → Ω → Euc d}
    (hX : IsDiffusionSDESolution ℱ W P b σ r₀ T₀ X₀ X)
    (hX_pred : IsStronglyPredictable ℱ X)
    {F : ℝ → Euc d → ℝ} (hF : IsC12On r₀ (r₀ + (T₀ : ℝ)) F) :
    ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      F (r₀ + (t : ℝ)) (X t ω) - F r₀ (X₀ ω) =
        multiLocalItoIntegral hX.isBrownian
          (fun k r ω' ↦ (Set.Iic T₀).indicator (fun _ ↦
            ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω') *
              σ (r₀ + (r : ℝ)) (X r ω') i k) r) t ω +
        ∫ s in Set.Iic t, (partialT F (r₀ + (s : ℝ)) (X s ω) +
          inner ℝ (b (r₀ + (s : ℝ)) (X s ω)) (gradX F (r₀ + (s : ℝ)) (X s ω)) +
          (1 / 2 : ℝ) * Matrix.trace (σ (r₀ + (s : ℝ)) (X s ω) *
            (σ (r₀ + (s : ℝ)) (X s ω)).transpose *
              hessianX F (r₀ + (s : ℝ)) (X s ω))) ∂nnvolume := by
  let b_proc (s : ℝ≥0) (ω : Ω) : Euc d := b (r₀ + (s : ℝ)) (X s ω)
  let σ_proc (i : Fin d) (k : Fin q) (s : ℝ≥0) (ω : Ω) : ℝ :=
    (Set.Iic T₀).indicator (fun _ ↦ σ (r₀ + (s : ℝ)) (X s ω) i k) s
  have hX_eq : ∀ i : Fin d, ∀ᵐ ω ∂P, ∀ t ≤ T₀,
      X t ω i = X 0 ω i + multiLocalItoIntegral hX.isBrownian (σ_proc i) t ω +
        ∫ s in Set.Iic t, b_proc s ω i ∂nnvolume := fun i ↦ by
    filter_upwards [hX.sde_ae_eq i, hX.zero_ae_eq] with ω hω h0 t ht
    simpa only [h0, b_proc, σ_proc] using hω t ht
  have hito := spacetime_multidim_ito_formula_predictable hX.isBrownian hX.ae_continuous_W hF
    hX.adapted_X hX_pred hX.ae_continuous_X hX.locallyBrownianIntegrable_diff
    hX.ae_integrableOn_drift hX_eq
  have hrew_st : (fun (k : Fin q) (r : ℝ≥0) (ω' : Ω) ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω') * σ_proc i k r ω') r) =
      fun (k : Fin q) (r : ℝ≥0) (ω' : Ω) ↦ (Set.Iic T₀).indicator (fun _ ↦
        ∑ i : Fin d, partialX i F (r₀ + (r : ℝ)) (X r ω') *
          σ (r₀ + (r : ℝ)) (X r ω') i k) r := by
    ext k r ω'; dsimp only [σ_proc]
    by_cases hr : r ≤ T₀ <;> simp only [Set.indicator_of_mem, Set.indicator_of_notMem,
      Set.mem_Iic, hr, not_false_eq_true]
  filter_upwards [hito, hX.zero_ae_eq] with ω hω hX0 t ht
  have h1 := hω t ht
  rw [hX0, hrew_st] at h1
  refine h1.trans (congrArg _ (setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_))
  have hsT : s ∈ Set.Iic T₀ := hs.trans ht
  simp only [Set.indicator_of_mem hsT]
  exact spaceTime_drift_inner_trace_eq F (b (r₀ + (s : ℝ)) (X s ω))
    (σ (r₀ + (s : ℝ)) (X s ω)) (r₀ + (s : ℝ)) (X s ω)

end SpaceTimeItoFormula

end Papers.arxiv_2506_20308
