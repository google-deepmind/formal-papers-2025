module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Bayon, P. Fortuny Ayuso, P. J.
   Garcia-Nieto, J. M. Grau, M. M. Ruiz, "Optimal control of counter-terrorism tactics",
   arXiv:2501.08706, https://arxiv.org/abs/2501.08706, DOI:
   https://doi.org/10.1016/j.amc.2018.11.022. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08706.MaximumCondition

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coupled Trajectory-Space Two-Block Cyclic Coordinate Descent (Section 3.1)

Instantiates two-block Zangwill cyclic coordinate descent (`Papers.arxiv_2501_08706.ccdIter`) on the
full infinite-horizon trajectory objective
`trajectoryCost cost eval₁ eval₂ state z = ∫₀^∞ cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t) dt`
for both `linearCost` and `quadCost`, together with a concrete non-separable infinite-horizon
`linearCost` witness (`coupledTrajectoryCCD_nonVacuity_witness`) where both coordinate best-response
maps `T₁` and `T₂` are genuinely coupled and non-constant. (The companion concrete `quadCost`
witness `coupledQuadTrajectoryCCD_nonVacuity_witness` is formalized in
`Papers.arxiv_2501_08706.TrajectoryCCDQuad`.)

## Main declarations

- `Papers.arxiv_2501_08706.trajectoryCost`: improper infinite-horizon discounted trajectory cost.
- `Papers.arxiv_2501_08706.counterTerror_linear_trajectory_ccd_clusterPt`,
  `Papers.arxiv_2501_08706.counterTerror_linear_trajectory_ccd_tendsto`,
  `Papers.arxiv_2501_08706.counterTerror_quad_trajectory_ccd_clusterPt`,
  `Papers.arxiv_2501_08706.counterTerror_quad_trajectory_ccd_tendsto`: trajectory-space two-block
  CCD cluster-point and global convergence theorems over `Dynamics.IsInfiniteHorizonProcess`,
  establishing admissibility of the limit process, improper-integral convergence, monotone descent
  of the improper integral along CCD iterates, and coordinatewise optimality.
- `Papers.arxiv_2501_08706.coupledCCDParams`, `Papers.arxiv_2501_08706.coupledJ`,
  `Papers.arxiv_2501_08706.coupledTrajectoryCCD_nonVacuity_witness`: concrete `StrictAdmissible`
  infinite-horizon ODE instance for `linearCost` with coupled non-constant contraction best-response
  maps `T₁`, `T₂` and global trajectory-space CCD convergence.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2501_08706

open Dynamics

/-- Improper infinite-horizon trajectory objective
`∫₀^∞ cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t) dt`, defined as the `atTop` limit of the
finite-horizon interval integrals. -/
@[expose] noncomputable def trajectoryCost {U₁ U₂ : Type*}
    (cost : ℝ → ℝ → ℝ × ℝ → ℝ) (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ)
    (state : U₁ × U₂ → ℝ → ℝ) (z : U₁ × U₂) : ℝ :=
  Filter.limUnder atTop
    (fun T ↦ ∫ t in (0 : ℝ)..T, cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t))

/-- Definitional unfolding of `Papers.arxiv_2501_08706.trajectoryCost`. -/
lemma trajectoryCost_def {U₁ U₂ : Type*}
    (cost : ℝ → ℝ → ℝ × ℝ → ℝ) (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ)
    (state : U₁ × U₂ → ℝ → ℝ) :
    trajectoryCost cost eval₁ eval₂ state = fun z ↦
      Filter.limUnder atTop
        (fun T ↦ ∫ t in (0 : ℝ)..T, cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2501_08706.trajectoryCost`. -/
@[simp, grind =]
lemma trajectoryCost_apply {U₁ U₂ : Type*}
    (cost : ℝ → ℝ → ℝ × ℝ → ℝ) (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ)
    (state : U₁ × U₂ → ℝ → ℝ) (z : U₁ × U₂) :
    trajectoryCost cost eval₁ eval₂ state z =
      Filter.limUnder atTop
        (fun T ↦ ∫ t in (0 : ℝ)..T, cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) :=
  rfl

private lemma counterTerror_trajectory_ccd_cluster_core {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace U₂] [T2Space U₂]
    (p : CounterTerrorParams) (cost : ℝ → ℝ → ℝ × ℝ → ℝ) (x₀ : ℝ)
    {K₁ : Set U₁} {K₂ : Set U₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ) (state : U₁ × U₂ → ℝ → ℝ)
    (hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) cost controlSet 0 x₀
      (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)))
    (hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦
      ∫ t in (0 : ℝ)..T, cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz))
    (hJ_cont : ContinuousOn (trajectoryCost cost eval₁ eval₂ state) (K₁ ×ˢ K₂))
    {T₁ : U₂ → U₁} {T₂ : U₁ → U₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost cost eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost cost eval₁ eval₂ state (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost cost eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost cost eval₁ eval₂ state (u, v))
    {z₀ : U₁ × U₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) {zStar : U₁ × U₂} (hzStar : zStar ∈ K₁ ×ˢ K₂)
    (hzStar_cl : MapClusterPt zStar atTop (ccdIter T₁ T₂ z₀)) :
    Dynamics.IsInfiniteHorizonProcess (vecFlow p) cost controlSet 0 x₀
        (state zStar) (fun t ↦ (eval₁ zStar.1 t, eval₂ zStar.2 t)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
        cost t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t))
        atTop (𝓝 (trajectoryCost cost eval₁ eval₂ state zStar)) ∧
      (zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1) ∧
      Antitone (fun n ↦ trajectoryCost cost eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n)) ∧
      Tendsto (fun n ↦ trajectoryCost cost eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n))
        atTop (𝓝 (trajectoryCost cost eval₁ eval₂ state zStar)) ∧
      (∀ u ∈ K₁, u ≠ zStar.1 →
        trajectoryCost cost eval₁ eval₂ state zStar <
          trajectoryCost cost eval₁ eval₂ state (u, zStar.2)) ∧
      (∀ v ∈ K₂, v ≠ zStar.2 →
        trajectoryCost cost eval₁ eval₂ state zStar <
          trajectoryCost cost eval₁ eval₂ state (zStar.1, v)) := by
  let J := trajectoryCost cost eval₁ eval₂ state
  have hadm_star := hadm zStar hzStar
  obtain ⟨Jz, hJz⟩ := hconv zStar hzStar
  have hconv_star : Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
      cost t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t)) atTop (𝓝 (J zStar)) := by
    simpa only [J, trajectoryCost_apply, hJz.limUnder_eq] using hJz
  have hfp := ccdIter_clusterPt_fixedPoint hK₁ hK₂ hJ_cont hT₁_map hT₂_map
    hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hzStar hzStar_cl
  have hanti : Antitone (fun n ↦ J (ccdIter T₁ T₂ z₀ n)) := by
    intro a b hab
    have hmem_a := mem_prod_ccdIter hT₁_map hT₂_map hz₀ a
    have hmem_b := mem_prod_ccdIter hT₁_map hT₂_map hz₀ b
    have hmono : Monotone ((fun z ↦ -J z) ∘ ccdIter T₁ T₂ z₀) := by
      refine monotone_nat_of_le_succ fun n ↦ ?_
      have hn := mem_prod_ccdIter hT₁_map hT₂_map hz₀ n
      have hdec := (ccd_twoBlock_strictDecrease J hT₁_map hT₁_min hT₂_min hn.1 hn.2).1
      simpa only [Function.comp_def, ccdIter_succ, neg_le_neg_iff] using hdec
    simpa only [Function.comp_def, neg_le_neg_iff] using hmono hab
  have hbdd : BddBelow (range (fun n ↦ J (ccdIter T₁ T₂ z₀ n))) := by
    obtain ⟨b, hb⟩ := ((hK₁.prod hK₂).image_of_continuousOn hJ_cont).bddBelow
    refine ⟨b, fun y ⟨n, hn⟩ ↦ ?_⟩
    rw [← hn]
    exact hb ⟨ccdIter T₁ T₂ z₀ n, mem_prod_ccdIter hT₁_map hT₂_map hz₀ n, rfl⟩
  have hlim_inf := tendsto_atTop_ciInf hanti hbdd
  have hlim_J : Tendsto (fun n ↦ J (ccdIter T₁ T₂ z₀ n)) atTop (𝓝 (J zStar)) := by
    let F : Filter (U₁ × U₂) := 𝓝 zStar ⊓ map (ccdIter T₁ T₂ z₀) atTop
    have hF_ne : F.NeBot := hzStar_cl.neBot
    have hmem_F : K₁ ×ˢ K₂ ∈ F :=
      mem_inf_of_right (mem_map.mpr (Eventually.of_forall (mem_prod_ccdIter hT₁_map hT₂_map hz₀)))
    have hF_le_within : F ≤ 𝓝[K₁ ×ˢ K₂] zStar :=
      le_inf inf_le_left (le_principal_iff.mpr hmem_F)
    have hF_star : Tendsto J F (𝓝 (J zStar)) := (hJ_cont zStar hzStar).mono_left hF_le_within
    have hF_inf : Tendsto J F (𝓝 (⨅ n, J (ccdIter T₁ T₂ z₀ n))) :=
      fun _ hs ↦ mem_inf_of_right (hlim_inf hs)
    rw [tendsto_nhds_unique hF_inf hF_star] at hlim_inf
    exact hlim_inf
  refine ⟨hadm_star, hconv_star, hfp, hanti, hlim_J, ?_, ?_⟩
  · intro u hu hne
    have h := hT₁_min zStar.2 hzStar.2 u hu (by rwa [← hfp.1])
    simpa only [← hfp.1, Prod.mk.eta] using h
  · intro v hv hne
    have h := hT₂_min zStar.1 hzStar.1 v hv (by rwa [← hfp.2])
    simpa only [← hfp.2, Prod.mk.eta] using h

private lemma counterTerror_trajectory_ccd_tendsto_core {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace U₂] [T2Space U₂]
    (p : CounterTerrorParams) (cost : ℝ → ℝ → ℝ × ℝ → ℝ) (x₀ : ℝ)
    {K₁ : Set U₁} {K₂ : Set U₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ) (state : U₁ × U₂ → ℝ → ℝ)
    (hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) cost controlSet 0 x₀
      (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)))
    (hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦
      ∫ t in (0 : ℝ)..T, cost t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz))
    (hJ_cont : ContinuousOn (trajectoryCost cost eval₁ eval₂ state) (K₁ ×ˢ K₂))
    {T₁ : U₂ → U₁} {T₂ : U₁ → U₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost cost eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost cost eval₁ eval₂ state (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost cost eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost cost eval₁ eval₂ state (u, v))
    {z₀ : U₁ × U₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) {zStar : U₁ × U₂}
    (hunique : ∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar) :
    zStar ∈ K₁ ×ˢ K₂ ∧
      Dynamics.IsInfiniteHorizonProcess (vecFlow p) cost controlSet 0 x₀
        (state zStar) (fun t ↦ (eval₁ zStar.1 t, eval₂ zStar.2 t)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
        cost t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t))
        atTop (𝓝 (trajectoryCost cost eval₁ eval₂ state zStar)) ∧
      Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar) ∧
      (zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1) ∧
      Antitone (fun n ↦ trajectoryCost cost eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n)) ∧
      Tendsto (fun n ↦ trajectoryCost cost eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n))
        atTop (𝓝 (trajectoryCost cost eval₁ eval₂ state zStar)) ∧
      (∀ u ∈ K₁, u ≠ zStar.1 →
        trajectoryCost cost eval₁ eval₂ state zStar <
          trajectoryCost cost eval₁ eval₂ state (u, zStar.2)) ∧
      (∀ v ∈ K₂, v ≠ zStar.2 →
        trajectoryCost cost eval₁ eval₂ state zStar <
          trajectoryCost cost eval₁ eval₂ state (zStar.1, v)) := by
  have htend := ccdIter_tendsto_of_unique_fixedPoint hK₁ hK₂ hJ_cont hT₁_map hT₂_map
    hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hunique
  have hzStar_mem : zStar ∈ K₁ ×ˢ K₂ :=
    (hK₁.prod hK₂).isClosed.mem_of_tendsto htend
      (Eventually.of_forall (mem_prod_ccdIter hT₁_map hT₂_map hz₀))
  have hcl := counterTerror_trajectory_ccd_cluster_core p cost x₀ hK₁ hK₂ eval₁ eval₂ state
    hadm hconv hJ_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hzStar_mem
    htend.mapClusterPt
  exact ⟨hzStar_mem, hcl.1, hcl.2.1, htend, hcl.2.2⟩

/-- **Trajectory-space two-block CCD cluster-point theorem for `linearCost` (Section 3.1).**
Every cluster point `zStar ∈ K₁ ×ˢ K₂` of `ccdIter T₁ T₂ z₀` generates an admissible
infinite-horizon process with convergent improper `linearCost` integral, is a coordinatewise
strict minimizer of `trajectoryCost (linearCost p) eval₁ eval₂ state`, and is the limit of the
monotonically decreasing improper-integral cost sequence along `ccdIter T₁ T₂ z₀`. -/
theorem counterTerror_linear_trajectory_ccd_clusterPt {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace U₂] [T2Space U₂]
    (p : CounterTerrorParams) (x₀ : ℝ)
    {K₁ : Set U₁} {K₂ : Set U₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ) (state : U₁ × U₂ → ℝ → ℝ)
    (hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p)
      controlSet 0 x₀ (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)))
    (hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦
      ∫ t in (0 : ℝ)..T, linearCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz))
    (hJ_cont : ContinuousOn (trajectoryCost (linearCost p) eval₁ eval₂ state) (K₁ ×ˢ K₂))
    {T₁ : U₂ → U₁} {T₂ : U₁ → U₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost (linearCost p) eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost (linearCost p) eval₁ eval₂ state (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost (linearCost p) eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost (linearCost p) eval₁ eval₂ state (u, v))
    {z₀ : U₁ × U₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) {zStar : U₁ × U₂} (hzStar : zStar ∈ K₁ ×ˢ K₂)
    (hzStar_cl : MapClusterPt zStar atTop (ccdIter T₁ T₂ z₀)) :
    Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet 0 x₀
        (state zStar) (fun t ↦ (eval₁ zStar.1 t, eval₂ zStar.2 t)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
        linearCost p t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t))
        atTop (𝓝 (trajectoryCost (linearCost p) eval₁ eval₂ state zStar)) ∧
      (zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1) ∧
      Antitone (fun n ↦
        trajectoryCost (linearCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n)) ∧
      Tendsto (fun n ↦
        trajectoryCost (linearCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n))
        atTop (𝓝 (trajectoryCost (linearCost p) eval₁ eval₂ state zStar)) ∧
      (∀ u ∈ K₁, u ≠ zStar.1 →
        trajectoryCost (linearCost p) eval₁ eval₂ state zStar <
          trajectoryCost (linearCost p) eval₁ eval₂ state (u, zStar.2)) ∧
      (∀ v ∈ K₂, v ≠ zStar.2 →
        trajectoryCost (linearCost p) eval₁ eval₂ state zStar <
          trajectoryCost (linearCost p) eval₁ eval₂ state (zStar.1, v)) :=
  counterTerror_trajectory_ccd_cluster_core p (linearCost p) x₀ hK₁ hK₂ eval₁ eval₂ state
    hadm hconv hJ_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hzStar hzStar_cl

/-- **Trajectory-space two-block CCD global convergence theorem for `linearCost` (Section 3.1).**
Under a unique coupled coordinate fixed point `zStar` on `K₁ ×ˢ K₂`, `ccdIter T₁ T₂ z₀` converges
to `zStar ∈ K₁ ×ˢ K₂`, the limit process `(state zStar, eval zStar)` is an admissible
`IsInfiniteHorizonProcess` with convergent improper `linearCost` integral, the improper-integral
objectives decrease monotonically to `trajectoryCost (linearCost p) eval₁ eval₂ state zStar`, and
`zStar` is coordinatewise strictly optimal. -/
theorem counterTerror_linear_trajectory_ccd_tendsto {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace U₂] [T2Space U₂]
    (p : CounterTerrorParams) (x₀ : ℝ)
    {K₁ : Set U₁} {K₂ : Set U₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ) (state : U₁ × U₂ → ℝ → ℝ)
    (hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p)
      controlSet 0 x₀ (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)))
    (hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦
      ∫ t in (0 : ℝ)..T, linearCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz))
    (hJ_cont : ContinuousOn (trajectoryCost (linearCost p) eval₁ eval₂ state) (K₁ ×ˢ K₂))
    {T₁ : U₂ → U₁} {T₂ : U₁ → U₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost (linearCost p) eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost (linearCost p) eval₁ eval₂ state (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost (linearCost p) eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost (linearCost p) eval₁ eval₂ state (u, v))
    {z₀ : U₁ × U₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) {zStar : U₁ × U₂}
    (hunique : ∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar) :
    zStar ∈ K₁ ×ˢ K₂ ∧
      Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet 0 x₀
        (state zStar) (fun t ↦ (eval₁ zStar.1 t, eval₂ zStar.2 t)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
        linearCost p t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t))
        atTop (𝓝 (trajectoryCost (linearCost p) eval₁ eval₂ state zStar)) ∧
      Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar) ∧
      (zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1) ∧
      Antitone (fun n ↦
        trajectoryCost (linearCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n)) ∧
      Tendsto (fun n ↦
        trajectoryCost (linearCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n))
        atTop (𝓝 (trajectoryCost (linearCost p) eval₁ eval₂ state zStar)) ∧
      (∀ u ∈ K₁, u ≠ zStar.1 →
        trajectoryCost (linearCost p) eval₁ eval₂ state zStar <
          trajectoryCost (linearCost p) eval₁ eval₂ state (u, zStar.2)) ∧
      (∀ v ∈ K₂, v ≠ zStar.2 →
        trajectoryCost (linearCost p) eval₁ eval₂ state zStar <
          trajectoryCost (linearCost p) eval₁ eval₂ state (zStar.1, v)) :=
  counterTerror_trajectory_ccd_tendsto_core p (linearCost p) x₀ hK₁ hK₂ eval₁ eval₂ state
    hadm hconv hJ_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hunique

/-- **Trajectory-space two-block CCD cluster-point theorem for Section 6.2 `quadCost`.** -/
theorem counterTerror_quad_trajectory_ccd_clusterPt {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace U₂] [T2Space U₂]
    (p : CounterTerrorParams) (x₀ : ℝ)
    {K₁ : Set U₁} {K₂ : Set U₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ) (state : U₁ × U₂ → ℝ → ℝ)
    (hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p)
      controlSet 0 x₀ (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)))
    (hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦
      ∫ t in (0 : ℝ)..T, quadCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz))
    (hJ_cont : ContinuousOn (trajectoryCost (quadCost p) eval₁ eval₂ state) (K₁ ×ˢ K₂))
    {T₁ : U₂ → U₁} {T₂ : U₁ → U₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost (quadCost p) eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost (quadCost p) eval₁ eval₂ state (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost (quadCost p) eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost (quadCost p) eval₁ eval₂ state (u, v))
    {z₀ : U₁ × U₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) {zStar : U₁ × U₂} (hzStar : zStar ∈ K₁ ×ˢ K₂)
    (hzStar_cl : MapClusterPt zStar atTop (ccdIter T₁ T₂ z₀)) :
    Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet 0 x₀
        (state zStar) (fun t ↦ (eval₁ zStar.1 t, eval₂ zStar.2 t)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
        quadCost p t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t))
        atTop (𝓝 (trajectoryCost (quadCost p) eval₁ eval₂ state zStar)) ∧
      (zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1) ∧
      Antitone (fun n ↦
        trajectoryCost (quadCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n)) ∧
      Tendsto (fun n ↦
        trajectoryCost (quadCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n))
        atTop (𝓝 (trajectoryCost (quadCost p) eval₁ eval₂ state zStar)) ∧
      (∀ u ∈ K₁, u ≠ zStar.1 →
        trajectoryCost (quadCost p) eval₁ eval₂ state zStar <
          trajectoryCost (quadCost p) eval₁ eval₂ state (u, zStar.2)) ∧
      (∀ v ∈ K₂, v ≠ zStar.2 →
        trajectoryCost (quadCost p) eval₁ eval₂ state zStar <
          trajectoryCost (quadCost p) eval₁ eval₂ state (zStar.1, v)) :=
  counterTerror_trajectory_ccd_cluster_core p (quadCost p) x₀ hK₁ hK₂ eval₁ eval₂ state
    hadm hconv hJ_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hzStar hzStar_cl

/-- **Trajectory-space two-block CCD global convergence theorem for Section 6.2 `quadCost`.** -/
theorem counterTerror_quad_trajectory_ccd_tendsto {U₁ U₂ : Type*}
    [TopologicalSpace U₁] [T2Space U₁] [TopologicalSpace U₂] [T2Space U₂]
    (p : CounterTerrorParams) (x₀ : ℝ)
    {K₁ : Set U₁} {K₂ : Set U₂} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (eval₁ : U₁ → ℝ → ℝ) (eval₂ : U₂ → ℝ → ℝ) (state : U₁ × U₂ → ℝ → ℝ)
    (hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p)
      controlSet 0 x₀ (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)))
    (hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦
      ∫ t in (0 : ℝ)..T, quadCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz))
    (hJ_cont : ContinuousOn (trajectoryCost (quadCost p) eval₁ eval₂ state) (K₁ ×ˢ K₂))
    {T₁ : U₂ → U₁} {T₂ : U₁ → U₂}
    (hT₁_map : MapsTo T₁ K₂ K₁) (hT₂_map : MapsTo T₂ K₁ K₂)
    (hT₁_cont : ContinuousOn T₁ K₂) (hT₂_cont : ContinuousOn T₂ K₁)
    (hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost (quadCost p) eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost (quadCost p) eval₁ eval₂ state (u, v))
    (hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost (quadCost p) eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost (quadCost p) eval₁ eval₂ state (u, v))
    {z₀ : U₁ × U₂} (hz₀ : z₀ ∈ K₁ ×ˢ K₂) {zStar : U₁ × U₂}
    (hunique : ∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar) :
    zStar ∈ K₁ ×ˢ K₂ ∧
      Dynamics.IsInfiniteHorizonProcess (vecFlow p) (quadCost p) controlSet 0 x₀
        (state zStar) (fun t ↦ (eval₁ zStar.1 t, eval₂ zStar.2 t)) ∧
      Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
        quadCost p t (state zStar t) (eval₁ zStar.1 t, eval₂ zStar.2 t))
        atTop (𝓝 (trajectoryCost (quadCost p) eval₁ eval₂ state zStar)) ∧
      Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar) ∧
      (zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1) ∧
      Antitone (fun n ↦
        trajectoryCost (quadCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n)) ∧
      Tendsto (fun n ↦
        trajectoryCost (quadCost p) eval₁ eval₂ state (ccdIter T₁ T₂ z₀ n))
        atTop (𝓝 (trajectoryCost (quadCost p) eval₁ eval₂ state zStar)) ∧
      (∀ u ∈ K₁, u ≠ zStar.1 →
        trajectoryCost (quadCost p) eval₁ eval₂ state zStar <
          trajectoryCost (quadCost p) eval₁ eval₂ state (u, zStar.2)) ∧
      (∀ v ∈ K₂, v ≠ zStar.2 →
        trajectoryCost (quadCost p) eval₁ eval₂ state zStar <
          trajectoryCost (quadCost p) eval₁ eval₂ state (zStar.1, v)) :=
  counterTerror_trajectory_ccd_tendsto_core p (quadCost p) x₀ hK₁ hK₂ eval₁ eval₂ state
    hadm hconv hJ_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_min hT₂_min hz₀ hunique

/-- `StrictAdmissible` parameter tuple with `α = θ = 0`, producing an explicitly solvable,
genuinely coupled two-control infinite-horizon linear-cost problem. -/
@[expose] noncomputable def coupledCCDParams : CounterTerrorParams where
  τ := 2; ρ := 1 / 10; k := 1; α := 0; μ := 1; β := 1 / 2; θ := 0; γ := 1; c := 1; r := 1

private lemma log_one_add_bounds {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    0 ≤ Real.log (1 + s) ∧ Real.log (1 + s) ≤ 1 :=
  ⟨Real.log_nonneg (by linarith [hs.1]),
   (Real.log_le_sub_one_of_pos (by linarith [hs.1])).trans (by linarith [hs.2])⟩

private lemma log_one_add_lipschitz {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a b]; exact this hb ha (le_of_not_ge hab)
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp
  have hcont : ContinuousOn (fun s : ℝ ↦ Real.log (1 + s)) (Icc a b) :=
    Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
      fun s hs ↦ by simp; linarith [ha, hs.1]
  have hderiv : ∀ s ∈ Ioo a b, HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
    fun s hs ↦ by
      simpa [one_div] using ((hasDerivAt_id' s).const_add 1).log (by linarith [ha, hs.1])
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hderiv
  have hc_pos : 1 ≤ 1 + c := by linarith [ha, hc.1]
  have hdiff : Real.log (1 + b) - Real.log (1 + a) = (b - a) / (1 + c) := by
    rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hslope
    linarith [show (b - a) / (1 + c) = (b - a) * (1 / (1 + c)) by ring]
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, hdiff]
  exact div_le_self (sub_nonneg.mpr hab) hc_pos

private lemma strictMinOn_Icc_of_deriv {g g' : ℝ → ℝ} {xStar : ℝ} (hxStar : xStar ∈ Ioo (0 : ℝ) 1)
    (hderiv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' s) s)
    (hg'_mono : StrictMonoOn g' (Icc 0 1)) (hzero : g' xStar = 0)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hne : x ≠ xStar) : g xStar < g x := by
  have hcont : ∀ a b, 0 ≤ a → b ≤ 1 → a ≤ b → ContinuousOn g (Icc a b) := fun a b ha hb _ s hs ↦
    (hderiv s ⟨ha.trans hs.1, hs.2.trans hb⟩).continuousAt.continuousWithinAt
  rcases ne_iff_lt_or_gt.mp hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt
      (hcont x xStar hx.1 hxStar.2.le hlt.le)
      fun s hs ↦ hderiv s ⟨hx.1.trans hs.1.le, hs.2.le.trans hxStar.2.le⟩
    have hc_lt : g' c < 0 := hzero ▸ hg'_mono ⟨hx.1.trans hc.1.le, hc.2.le.trans hxStar.2.le⟩
      ⟨hxStar.1.le, hxStar.2.le⟩ hc.2
    rw [hslope, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hc_lt; linarith
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hgt
      (hcont xStar x hxStar.1.le hx.2 hgt.le)
      fun s hs ↦ hderiv s ⟨hxStar.1.le.trans hs.1.le, hs.2.le.trans hx.2⟩
    have hc_pos : 0 < g' c := hzero ▸ hg'_mono ⟨hxStar.1.le, hxStar.2.le⟩
      ⟨hxStar.1.le.trans hc.1.le, hc.2.le.trans hx.2⟩ hc.1
    rw [hslope, lt_div_iff₀ (sub_pos.mpr hgt), zero_mul] at hc_pos; linarith

/-- Exact infinite-horizon discounted objective value `coupledJ (u, v)` along constant controls
`(u, v) ∈ [0, 1] × [0, 1]` for `coupledCCDParams` starting from `x₀ = 2`. -/
@[expose] noncomputable def coupledJ (z : ℝ × ℝ) : ℝ :=
  z.1 ^ 2 + z.2 ^ 2 + (5 + z.2 / 10 - (1 / 2) * Real.log (1 + z.1)) / (2 + Real.log (1 + z.2))

private noncomputable def coupledG' (u v : ℝ) : ℝ :=
  2 * v + (1 / 10 * (2 + Real.log (1 + v)) -
    (5 + v / 10 - 1 / 2 * Real.log (1 + u)) / (1 + v)) / (2 + Real.log (1 + v)) ^ 2

private lemma coupledG'_hasDerivAt_J {u v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ coupledJ (u, s)) (coupledG' u v) v := by
  let φ : ℝ → ℝ := fun s ↦ 2 + Real.log (1 + s)
  let N : ℝ → ℝ := fun s ↦ 5 + s / 10 - 1 / 2 * Real.log (1 + u)
  have h1v : 0 < 1 + v := by linarith [hv.1]
  have hφ_pos : 0 < φ v := by linarith [log_one_add_bounds hv |>.1]
  have hN_d : HasDerivAt N (1 / 10) v := by
    simpa [N] using (((hasDerivAt_id' v).div_const 10).const_add 5).sub_const
      (1 / 2 * Real.log (1 + u))
  have hφ_d : HasDerivAt φ ((1 + v)⁻¹) v := by
    simpa [φ] using (((hasDerivAt_id' v).const_add 1).log h1v.ne').const_add 2
  have hq := hN_d.div hφ_d hφ_pos.ne'
  have hsq : HasDerivAt (fun s : ℝ ↦ u ^ 2 + s ^ 2) (2 * v) v := by
    simpa using ((hasDerivAt_pow 2 v).const_add (u ^ 2))
  refine (hsq.add hq).congr_deriv ?_
  dsimp [coupledG', φ, N]; rw [inv_eq_one_div, mul_one_div]

private lemma coupledG'_deriv_ge {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    let g'' : ℝ → ℝ := fun v ↦ 2 - 1 / 10 * (1 + v)⁻¹ / (2 + Real.log (1 + v)) ^ 2 -
      1 / 10 / ((1 + v) * (2 + Real.log (1 + v)) ^ 2) +
      (5 + v / 10 - 1 / 2 * Real.log (1 + u)) *
        ((2 + Real.log (1 + v)) ^ 2 + 2 * (2 + Real.log (1 + v))) /
        ((1 + v) * (2 + Real.log (1 + v)) ^ 2) ^ 2
    (∀ v ∈ Icc (0 : ℝ) 1, HasDerivAt (coupledG' u) (g'' v) v ∧ (39 / 20 : ℝ) ≤ g'' v) ∧
      coupledG' u 0 < 0 ∧ 0 < coupledG' u 1 := by
  intro g''
  have hlu := log_one_add_bounds hu
  refine ⟨fun v hv ↦ ?_, ?_, ?_⟩
  · have hlv := log_one_add_bounds hv
    have h1v : 0 < 1 + v := by linarith [hv.1]
    have hφ_ge : 2 ≤ 2 + Real.log (1 + v) := by linarith [hlv.1]
    have hφ_pos : 0 < 2 + Real.log (1 + v) := by linarith
    have hφ2 : 4 ≤ (2 + Real.log (1 + v)) ^ 2 := by nlinarith
    have hden_ge : 4 ≤ (1 + v) * (2 + Real.log (1 + v)) ^ 2 := by nlinarith [hv.1, hφ2]
    have hφ_d : HasDerivAt (fun s ↦ 2 + Real.log (1 + s)) ((1 + v)⁻¹) v := by
      simpa using (((hasDerivAt_id' v).const_add 1).log h1v.ne').const_add 2
    have hden_d : HasDerivAt (fun s ↦ (1 + s) * (2 + Real.log (1 + s)) ^ 2)
        ((2 + Real.log (1 + v)) ^ 2 + 2 * (2 + Real.log (1 + v))) v := by
      have hd1 := ((hasDerivAt_id' v).const_add 1).mul (hφ_d.pow 2)
      refine hd1.congr_deriv ?_
      dsimp only [Pi.pow_apply]; norm_num; field_simp [h1v.ne']
    have hN_d : HasDerivAt (fun s ↦ 5 + s / 10 - 1 / 2 * Real.log (1 + u)) (1 / 10) v := by
      simpa using (((hasDerivAt_id' v).div_const 10).const_add 5).sub_const
        (1 / 2 * Real.log (1 + u))
    have ht1 : HasDerivAt (fun s ↦ 2 * s + 1 / 10 * (2 + Real.log (1 + s))⁻¹)
        (2 - 1 / 10 * (1 + v)⁻¹ / (2 + Real.log (1 + v)) ^ 2) v := by
      have hlin : HasDerivAt (fun s ↦ 2 * s) 2 v := by
        simpa only [mul_one] using (hasDerivAt_id' v).const_mul 2
      refine (hlin.add ((hφ_d.inv hφ_pos.ne').const_mul (1 / 10))).congr_deriv ?_; ring
    have ht2 := hN_d.mul (hden_d.inv (by linarith : (1 + v) * (2 + Real.log (1 + v)) ^ 2 ≠ 0))
    have hev : (fun s ↦ coupledG' u s) =ᶠ[𝓝 v] fun s ↦
        (2 * s + 1 / 10 * (2 + Real.log (1 + s))⁻¹) -
          (5 + s / 10 - 1 / 2 * Real.log (1 + u)) *
            ((1 + s) * (2 + Real.log (1 + s)) ^ 2)⁻¹ := by
      filter_upwards [(isOpen_Ioi (a := (-1 : ℝ))).mem_nhds (mem_Ioi.mpr (by linarith [hv.1])),
        hφ_d.continuousAt.eventually_ne hφ_pos.ne'] with s hs1 hφs
      have h1s : 1 + s ≠ 0 := by linarith [mem_Ioi.mp hs1]
      dsimp [coupledG']; field_simp [hφs, h1s]; ring
    have hd := (ht1.sub ht2).congr_of_eventuallyEq hev
    have hder : g'' v = 2 - 1 / 10 * (1 + v)⁻¹ / (2 + Real.log (1 + v)) ^ 2 -
        (1 / 10 * ((1 + v) * (2 + Real.log (1 + v)) ^ 2)⁻¹ +
          (5 + v / 10 - 1 / 2 * Real.log (1 + u)) *
            (-((2 + Real.log (1 + v)) ^ 2 + 2 * (2 + Real.log (1 + v))) /
              ((1 + v) * (2 + Real.log (1 + v)) ^ 2) ^ 2)) := by dsimp [g'']; ring
    refine ⟨hd.congr_deriv hder.symm, ?_⟩
    have hinv1 : (1 + v)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [hv.1])
    have hb1 : 1 / 10 * (1 + v)⁻¹ / (2 + Real.log (1 + v)) ^ 2 ≤ 1 / 40 := by
      rw [div_le_iff₀ (by positivity)]
      calc 1 / 10 * (1 + v)⁻¹ ≤ 1 / 10 * 1 := by gcongr
        _ = 1 / 40 * 4 := by norm_num
        _ ≤ 1 / 40 * (2 + Real.log (1 + v)) ^ 2 := by gcongr
    have hb2 : 1 / 10 / ((1 + v) * (2 + Real.log (1 + v)) ^ 2) ≤ 1 / 40 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hb3 : 0 ≤ (5 + v / 10 - 1 / 2 * Real.log (1 + u)) *
        ((2 + Real.log (1 + v)) ^ 2 + 2 * (2 + Real.log (1 + v))) /
        ((1 + v) * (2 + Real.log (1 + v)) ^ 2) ^ 2 := by
      have hN_nn : 0 ≤ 5 + v / 10 - 1 / 2 * Real.log (1 + u) := by linarith [hv.1, hlu.2]
      positivity
    dsimp [g'']; linarith
  · simp [coupledG']; linarith [hlu.2]
  · have hl2 : 0 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
      simpa only [one_add_one_eq_two] using log_one_add_bounds (show (1 : ℝ) ∈ Icc 0 1 by norm_num)
    have hφ2 : 4 ≤ (2 + Real.log 2) ^ 2 := by nlinarith [hl2.1]
    have h1 : (5 + 1 / 10 - 1 / 2 * Real.log (1 + u)) / 2 -
        1 / 10 * (2 + Real.log 2) ≤ 51 / 20 := by linarith [hlu.1, hl2.1]
    have hbound : -((1 / 10 * (2 + Real.log 2) -
        (5 + 1 / 10 - 1 / 2 * Real.log (1 + u)) / 2) /
        (2 + Real.log 2) ^ 2) ≤ 51 / 80 := by
      rw [neg_div', div_le_iff₀ (by positivity)]; nlinarith
    dsimp [coupledG']; rw [show (1 + 1 : ℝ) = 2 by norm_num]; linarith

/-- **Concrete coupled non-separable infinite-horizon trajectory CCD witness.**
On `coupledCCDParams` (`StrictAdmissible`), constant control trajectories `u(·) ≡ u ∈ [0, 1]`,
`v(·) ≡ v ∈ [0, 1]` with `x₀ = 2` generate coupled `IsInfiniteHorizonProcess` trajectories
`state (u, v)` solving `vecFlow coupledCCDParams`, improper integral cost `coupledJ (u, v)`, and
genuinely coupled, non-constant Lipschitz contraction best-response maps `T₁`, `T₂` satisfying
`counterTerror_linear_trajectory_ccd_tendsto`. -/
theorem coupledTrajectoryCCD_nonVacuity_witness :
    let p := coupledCCDParams
    let K₁ : Set ℝ := Icc 0 1
    let K₂ : Set ℝ := Icc 0 1
    let eval₁ : ℝ → ℝ → ℝ := fun u _ ↦ u
    let eval₂ : ℝ → ℝ → ℝ := fun v _ ↦ v
    let A : ℝ → ℝ → ℝ := fun u v ↦ 3 + v / 10 - (1 / 2) * Real.log (1 + u)
    let B : ℝ → ℝ := fun v ↦ 1 + Real.log (1 + v)
    let state : ℝ × ℝ → ℝ → ℝ := fun z t ↦
      A z.1 z.2 / B z.2 + (2 - A z.1 z.2 / B z.2) * Real.exp (-B z.2 * t)
    p.StrictAdmissible ∧
      (∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p) controlSet
        0 2 (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t))) ∧
      (∀ z ∈ K₁ ×ˢ K₂, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, linearCost p t (state z t)
        (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 (coupledJ z))) ∧
      ∃ T₁ T₂ : ℝ → ℝ, ∃ zStar ∈ K₁ ×ˢ K₂,
        MapsTo T₁ K₂ K₁ ∧ MapsTo T₂ K₁ K₂ ∧ ContinuousOn T₁ K₂ ∧ ContinuousOn T₂ K₁ ∧
        T₁ 1 < T₁ 0 ∧ T₂ 0 ≠ T₂ 1 ∧
        (∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → coupledJ (T₁ v, v) < coupledJ (u, v)) ∧
        (∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → coupledJ (u, T₂ u) < coupledJ (u, v)) ∧
        (∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar) ∧
        (∀ z₀ ∈ K₁ ×ˢ K₂, Tendsto (ccdIter T₁ T₂ z₀) atTop (𝓝 zStar)) := by
  dsimp only
  let p := coupledCCDParams; let K₁ : Set ℝ := Icc 0 1; let K₂ : Set ℝ := Icc 0 1
  let eval₁ : ℝ → ℝ → ℝ := fun u _ ↦ u; let eval₂ : ℝ → ℝ → ℝ := fun v _ ↦ v
  let A : ℝ → ℝ → ℝ := fun u v ↦ 3 + v / 10 - (1 / 2) * Real.log (1 + u)
  let B : ℝ → ℝ := fun v ↦ 1 + Real.log (1 + v)
  let state : ℝ × ℝ → ℝ → ℝ := fun z t ↦
    A z.1 z.2 / B z.2 + (2 - A z.1 z.2 / B z.2) * Real.exp (-B z.2 * t)
  have hp : p.StrictAdmissible := by
    simp only [CounterTerrorParams.strictAdmissible_iff, CounterTerrorParams.admissible_iff,
      p, coupledCCDParams]; norm_num
  have hadm : ∀ z ∈ K₁ ×ˢ K₂, Dynamics.IsInfiniteHorizonProcess (vecFlow p) (linearCost p)
      controlSet 0 2 (state z) (fun t ↦ (eval₁ z.1 t, eval₂ z.2 t)) := by
    intro z hz
    have hlu := log_one_add_bounds hz.1; have hlv := log_one_add_bounds hz.2
    have hA : 5 / 2 ≤ A z.1 z.2 := by dsimp [A]; linarith [hz.2.1, hlu.2]
    have hB_ge : 1 ≤ B z.2 := by dsimp [B]; linarith [hlv.1]
    have hB_pos : 0 < B z.2 := by linarith
    have hAB_pos : 0 < A z.1 z.2 / B z.2 := div_pos (by linarith) hB_pos
    have hstate_pos : ∀ t ≥ 0, 0 < state z t := fun t ht ↦ by
      have hE_pos : 0 < Real.exp (-B z.2 * t) := Real.exp_pos _
      have hE_le : Real.exp (-B z.2 * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hB_pos.le) ht)
      have hid : state z t = (1 - Real.exp (-B z.2 * t)) * (A z.1 z.2 / B z.2) +
          Real.exp (-B z.2 * t) * 2 := by dsimp [state]; ring
      rw [hid]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hE_le) hAB_pos.le) (by linarith)
    have hderiv : ∀ t ≥ 0, HasDerivAt (state z) (vecFlow p t (state z t) (z.1, z.2)) t :=
        fun t ht ↦ by
      have hE_d : HasDerivAt (fun s : ℝ ↦ Real.exp (-B z.2 * s))
          (-B z.2 * Real.exp (-B z.2 * t)) t := by
        simpa [mul_one, mul_comm] using ((hasDerivAt_id' t).const_mul (-B z.2)).exp
      have hs_d := ((hE_d.const_mul (2 - A z.1 z.2 / B z.2)).const_add (A z.1 z.2 / B z.2))
      have hrp : (state z t) ^ (0 : ℝ) = 1 := Real.rpow_zero (state z t)
      have hflow : vecFlow p t (state z t) (z.1, z.2) =
          -B z.2 * (2 - A z.1 z.2 / B z.2) * Real.exp (-B z.2 * t) := by
        rw [vecFlow_apply, flow_apply]
        simp only [p, coupledCCDParams, hrp, mul_one, one_mul]
        have h1 : A z.1 z.2 - B z.2 * state z t =
            -B z.2 * (2 - A z.1 z.2 / B z.2) * Real.exp (-B z.2 * t) := by
          dsimp [state]; field_simp [hB_pos.ne']; ring
        dsimp [A, B] at h1 ⊢; linarith
      exact hs_d.congr_deriv (by rw [hflow]; ring)
    rw [Dynamics.isInfiniteHorizonProcess_iff]
    intro T hT
    rw [Dynamics.isPiecewiseAdmissibleProcess_iff]
    refine ⟨by dsimp [state]; simp, ?_, fun t _ ↦ ⟨hz.1.1, hz.2.1⟩, ?_, ?_, ∅,
      fun t ht ↦ hderiv t ht.1.1.le⟩
    · refine ContinuousOn.congr (f := fun t ↦ A z.1 z.2 / B z.2 + (2 - A z.1 z.2 / B z.2) *
        Real.exp (-B z.2 * t)) (by fun_prop) fun _ _ ↦ rfl
    · have hcont : ContinuousOn (fun t ↦ vecFlow p t (state z t) (eval₁ z.1 t, eval₂ z.2 t))
          (Icc 0 T) := by
        refine ContinuousOn.congr (f := fun t ↦ A z.1 z.2 - B z.2 * state z t) (by fun_prop)
          fun t ht ↦ ?_
        rw [vecFlow_apply, flow_apply]
        simp only [p, coupledCCDParams, Real.rpow_zero, mul_one, one_mul, eval₁, eval₂]
        dsimp [A, B]; ring
      exact hcont.intervalIntegrable_of_Icc hT
    · have hcont : ContinuousOn (fun t ↦ linearCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t))
          (Icc 0 T) := by
        refine ContinuousOn.congr (f := fun t ↦ (1 * state z t + z.1 ^ 2 + z.2 ^ 2) *
            Real.exp (-1 * t)) (by fun_prop) fun _ _ ↦ by
          simp [linearCost_apply, p, coupledCCDParams, eval₁, eval₂]
      exact hcont.intervalIntegrable_of_Icc hT
  have hJ : ∀ z ∈ K₁ ×ˢ K₂, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T, linearCost p t (state z t)
      (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 (coupledJ z)) := by
    intro z hz
    have hlv := log_one_add_bounds hz.2
    have hB_ge : 1 ≤ B z.2 := by dsimp [B]; linarith [hlv.1]
    have hB1_pos : 0 < B z.2 + 1 := by linarith
    have hB_ne : B z.2 ≠ 0 := by linarith
    let C₁ : ℝ := A z.1 z.2 / B z.2 + z.1 ^ 2 + z.2 ^ 2
    let C₂ : ℝ := 2 - A z.1 z.2 / B z.2
    let F_int : ℝ → ℝ :=
      fun t ↦ -C₁ * Real.exp (-t) - C₂ / (B z.2 + 1) * Real.exp (-(B z.2 + 1) * t)
    have hint_eq : ∀ T : ℝ, (∫ t in (0 : ℝ)..T, linearCost p t (state z t)
        (eval₁ z.1 t, eval₂ z.2 t)) = F_int T - F_int 0 := fun T ↦ by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F_int) (fun t _ ↦ ?_)
        (Continuous.intervalIntegrable (by
          refine Continuous.congr (f := fun t ↦ (state z t + z.1 ^ 2 + z.2 ^ 2) * Real.exp (-t))
            (by fun_prop) fun s ↦ by
            simp [linearCost_apply, p, coupledCCDParams, eval₁, eval₂]) 0 T)
      have hd1 : HasDerivAt (fun s ↦ -C₁ * Real.exp (-s)) (C₁ * Real.exp (-t)) t := by
        simpa [neg_neg] using (((hasDerivAt_neg' t).exp).const_mul (-C₁)).congr_deriv (by ring)
      have hd2 : HasDerivAt (fun s ↦ C₂ / (B z.2 + 1) * Real.exp (-(B z.2 + 1) * s))
          (-C₂ * Real.exp (-(B z.2 + 1) * t)) t := by
        have hl : HasDerivAt (fun s ↦ -(B z.2 + 1) * s) (-(B z.2 + 1)) t := by
          simpa only [mul_one] using (hasDerivAt_id' t).const_mul (-(B z.2 + 1))
        refine ((hl.exp).const_mul (C₂ / (B z.2 + 1))).congr_deriv ?_
        field_simp [hB1_pos.ne']
      refine (hd1.sub hd2).congr_deriv ?_
      rw [linearCost_apply]; simp only [p, coupledCCDParams, one_mul, neg_one_mul, eval₁, eval₂]
      dsimp [state, C₁, C₂]
      have hexp : Real.exp (-(B z.2 + 1) * t) = Real.exp (-B z.2 * t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp]; ring
    have hlim_F : Tendsto (fun T ↦ F_int T - F_int 0) atTop (𝓝 (-F_int 0)) := by
      have he1 : Tendsto (fun T : ℝ ↦ Real.exp (-T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
      have he2 : Tendsto (fun T : ℝ ↦ Real.exp (-(B z.2 + 1) * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      have hlim' := ((tendsto_const_nhds (x := -C₁)).mul he1).sub
        ((tendsto_const_nhds (x := C₂ / (B z.2 + 1))).mul he2) |>.sub_const (F_int 0)
      simpa only [mul_zero, sub_zero, zero_sub] using hlim'
    have hJ_eq : -F_int 0 = coupledJ z := by
      have hB0 : 1 + Real.log (1 + z.2) ≠ 0 := hB_ne
      have hB2 : 2 + Real.log (1 + z.2) ≠ 0 := by linarith
      have hB1 : B z.2 + 1 = 2 + Real.log (1 + z.2) := by dsimp [B]; ring
      dsimp [F_int, C₁, C₂, coupledJ]
      rw [hB1]
      dsimp [A, B]
      simp only [neg_zero, mul_zero, Real.exp_zero, mul_one]
      field_simp [hB0, hB2]; ring
    simp_rw [hint_eq]; rwa [hJ_eq] at hlim_F
  have hJ_cont : ContinuousOn coupledJ (K₁ ×ˢ K₂) := by
    have hlog1 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.log (1 + z.1)) (K₁ ×ˢ K₂) :=
      (Real.continuousOn_log.comp (continuous_const.add continuous_fst).continuousOn)
        fun z hz ↦ by simp; linarith [hz.1.1]
    have hlog2 : ContinuousOn (fun z : ℝ × ℝ ↦ Real.log (1 + z.2)) (K₁ ×ˢ K₂) :=
      (Real.continuousOn_log.comp (continuous_const.add continuous_snd).continuousOn)
        fun z hz ↦ by simp; linarith [hz.2.1]
    have hnum : ContinuousOn (fun z : ℝ × ℝ ↦ 5 + z.2 / 10 - (1 / 2) * Real.log (1 + z.1))
        (K₁ ×ˢ K₂) := ((continuousOn_const.add (continuousOn_snd.div_const 10)).sub
      (continuousOn_const.mul hlog1))
    have hden : ContinuousOn (fun z : ℝ × ℝ ↦ 2 + Real.log (1 + z.2)) (K₁ ×ˢ K₂) :=
      continuousOn_const.add hlog2
    exact ((continuousOn_fst.pow 2 |>.add (continuousOn_snd.pow 2)).add
      (hnum.div hden fun z hz ↦ by linarith [(log_one_add_bounds hz.2).1])).congr fun _ _ ↦ rfl
  let T₁ : ℝ → ℝ := fun v ↦ (Real.sqrt (1 + 1 / (2 + Real.log (1 + v))) - 1) / 2
  have hT₁_oo : ∀ v ∈ K₂, T₁ v ∈ Ioo (0 : ℝ) 1 := fun v hv ↦ by
    have hlv := log_one_add_bounds hv
    have h1 : 1 < 1 + 1 / (2 + Real.log (1 + v)) := by
      have : 0 < 1 / (2 + Real.log (1 + v)) := div_pos one_pos (by linarith [hlv.1])
      linarith
    have h2 : 1 + 1 / (2 + Real.log (1 + v)) < 9 := by
      have : 1 / (2 + Real.log (1 + v)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) (by linarith [hlv.1])
      linarith
    have hs1 : 1 < Real.sqrt (1 + 1 / (2 + Real.log (1 + v))) := by
      simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt (by norm_num) h1
    have hs2 : Real.sqrt (1 + 1 / (2 + Real.log (1 + v))) < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith
    exact ⟨by dsimp [T₁]; linarith, by dsimp [T₁]; linarith⟩
  have hT₁_lip : ∀ v₁ ∈ K₂, ∀ v₂ ∈ K₂, |T₁ v₁ - T₁ v₂| ≤ (1 / 16 : ℝ) * |v₁ - v₂| :=
      fun v₁ hv₁ v₂ hv₂ ↦ by
    let h : ℝ → ℝ := fun v ↦ 1 + 1 / (2 + Real.log (1 + v))
    have hh1 : 1 ≤ h v₁ := by
      have hpos : 0 ≤ 1 / (2 + Real.log (1 + v₁)) :=
        div_nonneg zero_le_one (by linarith [(log_one_add_bounds hv₁).1])
      dsimp [h]; linarith
    have hh2 : 1 ≤ h v₂ := by
      have hpos : 0 ≤ 1 / (2 + Real.log (1 + v₂)) :=
        div_nonneg zero_le_one (by linarith [(log_one_add_bounds hv₂).1])
      dsimp [h]; linarith
    have hs1 : 1 ≤ Real.sqrt (h v₁) := Real.one_le_sqrt.mpr hh1
    have hs2 : 1 ≤ Real.sqrt (h v₂) := Real.one_le_sqrt.mpr hh2
    have hmul : (Real.sqrt (h v₁) - Real.sqrt (h v₂)) * (Real.sqrt (h v₁) + Real.sqrt (h v₂)) =
        h v₁ - h v₂ := by
      calc (Real.sqrt (h v₁) - Real.sqrt (h v₂)) * (Real.sqrt (h v₁) + Real.sqrt (h v₂))
          = Real.sqrt (h v₁) ^ 2 - Real.sqrt (h v₂) ^ 2 := by ring
        _ = h v₁ - h v₂ := by rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
    have hsqrt_le : |Real.sqrt (h v₁) - Real.sqrt (h v₂)| ≤ |h v₁ - h v₂| / 2 := by
      have hpos : 0 < Real.sqrt (h v₁) + Real.sqrt (h v₂) := by linarith
      rw [le_div_iff₀ (by norm_num)]
      calc |Real.sqrt (h v₁) - Real.sqrt (h v₂)| * 2
          ≤ |Real.sqrt (h v₁) - Real.sqrt (h v₂)| * (Real.sqrt (h v₁) + Real.sqrt (h v₂)) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = |(Real.sqrt (h v₁) - Real.sqrt (h v₂)) * (Real.sqrt (h v₁) + Real.sqrt (h v₂))| := by
            rw [abs_mul, abs_of_pos hpos]
        _ = |h v₁ - h v₂| := by rw [hmul]
    have hφ1 : 2 ≤ 2 + Real.log (1 + v₁) := by linarith [(log_one_add_bounds hv₁).1]
    have hφ2 : 2 ≤ 2 + Real.log (1 + v₂) := by linarith [(log_one_add_bounds hv₂).1]
    have hh_eq : h v₁ - h v₂ = -(Real.log (1 + v₁) - Real.log (1 + v₂)) /
        ((2 + Real.log (1 + v₁)) * (2 + Real.log (1 + v₂))) := by
      dsimp [h]; field_simp [(by linarith : 2 + Real.log (1 + v₁) ≠ 0),
        (by linarith : 2 + Real.log (1 + v₂) ≠ 0)]; ring
    have hh_le : |h v₁ - h v₂| ≤ (1 / 4 : ℝ) * |v₁ - v₂| := by
      have hden : 0 < (2 + Real.log (1 + v₁)) * (2 + Real.log (1 + v₂)) := by nlinarith
      rw [hh_eq, abs_div, abs_neg, abs_of_pos hden]
      calc |Real.log (1 + v₁) - Real.log (1 + v₂)| /
            ((2 + Real.log (1 + v₁)) * (2 + Real.log (1 + v₂)))
          ≤ |v₁ - v₂| / 4 := div_le_div₀ (abs_nonneg _)
            (log_one_add_lipschitz hv₁.1 hv₂.1) (by norm_num) (by nlinarith)
        _ = 1 / 4 * |v₁ - v₂| := by ring
    have hT_eq : T₁ v₁ - T₁ v₂ = (Real.sqrt (h v₁) - Real.sqrt (h v₂)) / 2 := by
      dsimp [T₁, h]; ring
    rw [hT_eq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hT₁_min : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v → coupledJ (T₁ v, v) < coupledJ (u, v) := by
    intro v hv u hu hne
    have hlv := log_one_add_bounds hv
    have hφ : 0 < 2 + Real.log (1 + v) := by linarith [hlv.1]
    let g' : ℝ → ℝ := fun s ↦ 2 * s - 1 / (2 * (2 + Real.log (1 + v)) * (1 + s))
    have hd : ∀ s ∈ K₁, HasDerivAt (fun x ↦ coupledJ (x, v)) (g' s) s := fun s hs ↦ by
      have hs1 : 0 < 1 + s := by linarith [hs.1]
      have hd_log : HasDerivAt (fun x ↦ Real.log (1 + x)) ((1 + s)⁻¹) s := by
        simpa using ((hasDerivAt_id' s).const_add 1).log hs1.ne'
      have hd_n := (((hd_log.const_mul (1 / 2 : ℝ)).const_sub
        (5 + v / 10)).div_const (2 + Real.log (1 + v)))
      have hd_sq : HasDerivAt (fun x ↦ x ^ 2 + v ^ 2) (2 * s) s := by
        simpa using (hasDerivAt_pow 2 s).add_const (v ^ 2)
      refine (hd_sq.add hd_n).congr_deriv ?_
      dsimp [g']; field_simp [hφ.ne', hs1.ne']; ring
    have hmono : StrictMonoOn g' K₁ := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
      have hdiv : 1 / (2 * (2 + Real.log (1 + v)) * (1 + s₂)) ≤
          1 / (2 * (2 + Real.log (1 + v)) * (1 + s₁)) :=
        one_div_le_one_div_of_le (by have := hs₁.1; positivity)
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      dsimp [g']; linarith
    have hzero : g' (T₁ v) = 0 := by
      have h1T : 0 < 1 + T₁ v := by linarith [(hT₁_oo v hv).1]
      have hsq : Real.sqrt (1 + 1 / (2 + Real.log (1 + v))) ^ 2 =
          1 + 1 / (2 + Real.log (1 + v)) := Real.sq_sqrt (by positivity)
      have hid : 2 * T₁ v * (2 * (2 + Real.log (1 + v)) * (1 + T₁ v)) = 1 := by
        calc 2 * T₁ v * (2 * (2 + Real.log (1 + v)) * (1 + T₁ v))
            = (Real.sqrt (1 + 1 / (2 + Real.log (1 + v))) ^ 2 - 1) * (2 + Real.log (1 + v)) := by
              dsimp [T₁]; ring
          _ = 1 := by rw [hsq]; field_simp [hφ.ne']; ring
      dsimp [g']; rw [sub_eq_zero, eq_div_iff (by positivity)]; exact hid
    exact strictMinOn_Icc_of_deriv (hT₁_oo v hv) hd hmono hzero hu hne
  have hex_T₂ : ∀ u ∈ K₁, ∃ v ∈ Ioo (0 : ℝ) 1, coupledG' u v = 0 := fun u hu ↦ by
    obtain ⟨hd, h0, h1⟩ := coupledG'_deriv_ge hu
    have hcont : ContinuousOn (coupledG' u) (Icc 0 1) := fun v hv ↦
      (hd v hv).1.continuousAt.continuousWithinAt
    exact intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1) hcont ⟨h0, h1⟩
  let T₂ : ℝ → ℝ := fun u ↦
    @dite _ (u ∈ K₁) (Classical.propDecidable _) (fun hu ↦ Classical.choose (hex_T₂ u hu))
      (fun _ ↦ 0)
  have hT₂_spec : ∀ u ∈ K₁, T₂ u ∈ Ioo (0 : ℝ) 1 ∧ coupledG' u (T₂ u) = 0 := fun u hu ↦ by
    have : T₂ u = Classical.choose (hex_T₂ u hu) := by dsimp [T₂]; exact dite_eq_left hu
    rw [this]; exact Classical.choose_spec (hex_T₂ u hu)
  have hT₂_lip : ∀ u₁ ∈ K₁, ∀ u₂ ∈ K₁, |T₂ u₁ - T₂ u₂| ≤ (1 / 15 : ℝ) * |u₁ - u₂| := by
    intro u₁ hu₁ u₂ hu₂
    obtain ⟨hv₁, hz₁⟩ := hT₂_spec u₁ hu₁
    obtain ⟨hv₂, hz₂⟩ := hT₂_spec u₂ hu₂
    rcases eq_or_ne (T₂ u₁) (T₂ u₂) with heq | hne
    · rw [heq, sub_self, abs_zero]; positivity
    obtain ⟨hd₁, _, _⟩ := coupledG'_deriv_ge hu₁
    have hlower : (39 / 20 : ℝ) * |T₂ u₁ - T₂ u₂| ≤
        |coupledG' u₁ (T₂ u₁) - coupledG' u₁ (T₂ u₂)| := by
      wlog hlt : T₂ u₁ < T₂ u₂ generalizing u₁ u₂
      · have hlt' : T₂ u₂ < T₂ u₁ := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (coupledG' u₁) _ hlt'
          (fun v hv ↦ (hd₁ v
            ⟨hv₂.1.le.trans hv.1, hv.2.trans hv₁.2.le⟩).1.continuousAt.continuousWithinAt)
          fun v hv ↦ (hd₁ v ⟨hv₂.1.le.trans hv.1.le, hv.2.le.trans hv₁.2.le⟩).1
        have hge := (hd₁ c ⟨hv₂.1.le.trans hc.1.le, hc.2.le.trans hv₁.2.le⟩).2
        dsimp only at hge
        rw [hslope, le_div_iff₀ (sub_pos.mpr hlt')] at hge
        have hpos : 0 ≤ coupledG' u₁ (T₂ u₁) - coupledG' u₁ (T₂ u₂) := by
          nlinarith [sub_pos.mpr hlt']
        rw [abs_of_pos (sub_pos.mpr hlt'), abs_of_nonneg hpos]
        exact hge
      · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (coupledG' u₁) _ hlt
          (fun v hv ↦ (hd₁ v
            ⟨hv₁.1.le.trans hv.1, hv.2.trans hv₂.2.le⟩).1.continuousAt.continuousWithinAt)
          fun v hv ↦ (hd₁ v ⟨hv₁.1.le.trans hv.1.le, hv.2.le.trans hv₂.2.le⟩).1
        have hge := (hd₁ c ⟨hv₁.1.le.trans hc.1.le, hc.2.le.trans hv₂.2.le⟩).2
        dsimp only at hge
        rw [hslope, le_div_iff₀ (sub_pos.mpr hlt)] at hge
        have hpos : 0 ≤ coupledG' u₁ (T₂ u₂) - coupledG' u₁ (T₂ u₁) := by
          nlinarith [sub_pos.mpr hlt]
        rw [abs_of_neg (sub_neg.mpr hlt), abs_sub_comm, abs_of_nonneg hpos, neg_sub]
        exact hge
    have hdiff_u : |coupledG' u₁ (T₂ u₂) - coupledG' u₂ (T₂ u₂)| ≤ (1 / 8 : ℝ) * |u₁ - u₂| := by
      have hlv₂ := log_one_add_bounds ⟨hv₂.1.le, hv₂.2.le⟩
      have hden_ge : 4 ≤ (1 + T₂ u₂) * (2 + Real.log (1 + T₂ u₂)) ^ 2 := by
        have hφ2 : 4 ≤ (2 + Real.log (1 + T₂ u₂)) ^ 2 := by nlinarith [hlv₂.1]
        nlinarith [hv₂.1]
      have hden_pos : 0 < 2 * (1 + T₂ u₂) * (2 + Real.log (1 + T₂ u₂)) ^ 2 := by linarith
      have heq : coupledG' u₁ (T₂ u₂) - coupledG' u₂ (T₂ u₂) =
          (Real.log (1 + u₁) - Real.log (1 + u₂)) /
            (2 * (1 + T₂ u₂) * (2 + Real.log (1 + T₂ u₂)) ^ 2) := by
        dsimp [coupledG']; field_simp [(by linarith [hv₂.1] : 1 + T₂ u₂ ≠ 0),
          (by linarith [hlv₂.1] : 2 + Real.log (1 + T₂ u₂) ≠ 0)]; ring
      rw [heq, abs_div, abs_of_pos hden_pos]
      calc |Real.log (1 + u₁) - Real.log (1 + u₂)| /
            (2 * (1 + T₂ u₂) * (2 + Real.log (1 + T₂ u₂)) ^ 2)
          ≤ |u₁ - u₂| / 8 := div_le_div₀ (abs_nonneg _)
            (log_one_add_lipschitz hu₁.1 hu₂.1) (by norm_num) (by linarith)
        _ = (1 / 8 : ℝ) * |u₁ - u₂| := by ring
    rw [hz₁, zero_sub, abs_neg] at hlower
    rw [hz₂, sub_zero] at hdiff_u
    linarith [abs_nonneg (u₁ - u₂)]
  have hT₂_min : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u → coupledJ (u, T₂ u) < coupledJ (u, v) := by
    intro u hu v hv hne
    obtain ⟨hd_all, _, _⟩ := coupledG'_deriv_ge hu
    have hmono : StrictMonoOn (coupledG' u) K₂ :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 1)
        (fun s hs ↦ (hd_all s hs).1.continuousAt.continuousWithinAt)
        fun s hs ↦ by
          have hs_mem := interior_subset hs
          linarith [(hd_all s hs_mem).2, (hd_all s hs_mem).1.deriv]
    exact strictMinOn_Icc_of_deriv (hT₂_spec u hu).1 (fun s hs ↦ coupledG'_hasDerivAt_J hs)
      hmono (hT₂_spec u hu).2 hv hne
  have hT₁_map : MapsTo T₁ K₂ K₁ := fun v hv ↦ ⟨(hT₁_oo v hv).1.le, (hT₁_oo v hv).2.le⟩
  have hT₂_map : MapsTo T₂ K₁ K₂ := fun u hu ↦
    ⟨(hT₂_spec u hu).1.1.le, (hT₂_spec u hu).1.2.le⟩
  have hT₁_cont : ContinuousOn T₁ K₂ := Metric.continuousOn_iff.mpr fun v hv ε hε ↦
    ⟨16 * ε, by positivity, fun v' hv' hd ↦ by
      rw [Real.dist_eq] at hd ⊢; linarith [hT₁_lip v' hv' v hv]⟩
  have hT₂_cont : ContinuousOn T₂ K₁ := Metric.continuousOn_iff.mpr fun u hu ε hε ↦
    ⟨15 * ε, by positivity, fun u' hu' hd ↦ by
      rw [Real.dist_eq] at hd ⊢; linarith [hT₂_lip u' hu' u hu]⟩
  have hF_cont : ContinuousOn (fun v ↦ T₂ (T₁ v) - v) K₂ :=
    (hT₂_cont.comp hT₁_cont hT₁_map).sub continuousOn_id
  have h0_mem : (0 : ℝ) ∈ Icc (T₂ (T₁ 1) - 1) (T₂ (T₁ 0) - 0) :=
    ⟨by linarith [(hT₂_map (hT₁_map (show (1 : ℝ) ∈ K₂ by norm_num [K₂]))).2],
     by linarith [(hT₂_map (hT₁_map (show (0 : ℝ) ∈ K₂ by norm_num [K₂]))).1]⟩
  obtain ⟨vStar, hvStar, hvStar_eq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1)
    hF_cont h0_mem
  let zStar : ℝ × ℝ := (T₁ vStar, vStar)
  have hzStar_mem : zStar ∈ K₁ ×ˢ K₂ := ⟨hT₁_map hvStar, hvStar⟩
  have hzStar_fp : zStar.1 = T₁ zStar.2 ∧ zStar.2 = T₂ zStar.1 := ⟨rfl, by dsimp [zStar]; linarith⟩
  have hunique : ∀ z ∈ K₁ ×ˢ K₂, z.1 = T₁ z.2 ∧ z.2 = T₂ z.1 → z = zStar := fun z hz hfp ↦ by
    have h1 : |z.1 - zStar.1| ≤ (1 / 16 : ℝ) * |z.2 - zStar.2| := by
      rw [hfp.1, hzStar_fp.1]; exact hT₁_lip z.2 hz.2 zStar.2 hzStar_mem.2
    have h2 : |z.2 - zStar.2| ≤ (1 / 15 : ℝ) * |z.1 - zStar.1| := by
      rw [hfp.2, hzStar_fp.2]; exact hT₂_lip z.1 hz.1 zStar.1 hzStar_mem.1
    have hx_zero : z.1 - zStar.1 = 0 := by
      have : |z.1 - zStar.1| ≤ (1 / 240 : ℝ) * |z.1 - zStar.1| := by linarith
      have : |z.1 - zStar.1| ≤ 0 := by linarith
      exact abs_nonpos_iff.mp (le_antisymm this (abs_nonneg _) ▸ le_rfl)
    have hy_zero : z.2 - zStar.2 = 0 := by
      have : |z.2 - zStar.2| ≤ 0 := by rw [hx_zero, abs_zero] at h2; linarith
      exact abs_nonpos_iff.mp (le_antisymm this (abs_nonneg _) ▸ le_rfl)
    exact Prod.ext (sub_eq_zero.mp hx_zero) (sub_eq_zero.mp hy_zero)
  have hT₁_nc : T₁ 1 < T₁ 0 := by
    have hlog2 : 0 < Real.log (1 + 1) := by norm_num1; exact Real.log_pos one_lt_two
    have hlt : 1 + 1 / (2 + Real.log (1 + 1)) < 1 + 1 / (2 + Real.log (1 + 0)) := by
      rw [add_zero, Real.log_one, add_zero]
      linarith [one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2)
        (by linarith : 2 < 2 + Real.log (1 + 1))]
    have hsq := Real.sqrt_lt_sqrt (by positivity) hlt
    dsimp [T₁]; linarith
  have hT₂_nc : T₂ 0 ≠ T₂ 1 := by
    intro heq
    have h0 := (hT₂_spec 0 (by norm_num [K₁])).2
    have h1 := (hT₂_spec 1 (by norm_num [K₁])).2
    rw [← heq] at h1
    have hlog2 : 0 < Real.log (1 + 1) := by norm_num1; exact Real.log_pos one_lt_two
    have hv0 := (hT₂_spec 0 (by norm_num [K₁])).1
    have hlv := log_one_add_bounds ⟨hv0.1.le, hv0.2.le⟩
    dsimp [coupledG'] at h0 h1
    have hdiff : coupledG' 1 (T₂ 0) - coupledG' 0 (T₂ 0) =
        (1 / 2 * Real.log (1 + 1)) / ((1 + T₂ 0) * (2 + Real.log (1 + T₂ 0)) ^ 2) := by
      dsimp [coupledG']; rw [add_zero, Real.log_one]
      field_simp [(by linarith [hv0.1] : 1 + T₂ 0 ≠ 0),
        (by linarith [hlv.1] : 2 + Real.log (1 + T₂ 0) ≠ 0)]
      ring
    have hden_pos : 0 < (1 + T₂ 0) * (2 + Real.log (1 + T₂ 0)) ^ 2 := by
      have : 0 < 1 + T₂ 0 := by linarith [hv0.1]
      have : 0 < 2 + Real.log (1 + T₂ 0) := by linarith [hlv.1]
      positivity
    have hpos : 0 < (1 / 2 * Real.log (1 + 1)) /
        ((1 + T₂ 0) * (2 + Real.log (1 + T₂ 0)) ^ 2) :=
      div_pos (mul_pos (by norm_num) hlog2) hden_pos
    dsimp [coupledG'] at hdiff; linarith
  refine ⟨hp, hadm, hJ, T₁, T₂, zStar, hzStar_mem, hT₁_map, hT₂_map, hT₁_cont, hT₂_cont,
    hT₁_nc, hT₂_nc, hT₁_min, hT₂_min, hunique, fun z₀ hz₀ ↦ ?_⟩
  have htraj_eq : ∀ z ∈ K₁ ×ˢ K₂, trajectoryCost (linearCost p) eval₁ eval₂ state z = coupledJ z :=
    fun z hz ↦ (hJ z hz).limUnder_eq
  have hconv : ∀ z ∈ K₁ ×ˢ K₂, ∃ Jz : ℝ, Tendsto (fun T ↦ ∫ t in (0 : ℝ)..T,
      linearCost p t (state z t) (eval₁ z.1 t, eval₂ z.2 t)) atTop (𝓝 Jz) :=
    fun z hz ↦ ⟨coupledJ z, hJ z hz⟩
  have htraj_cont : ContinuousOn (trajectoryCost (linearCost p) eval₁ eval₂ state) (K₁ ×ˢ K₂) :=
    hJ_cont.congr fun z hz ↦ htraj_eq z hz
  have hT₁_tmin : ∀ v ∈ K₂, ∀ u ∈ K₁, u ≠ T₁ v →
      trajectoryCost (linearCost p) eval₁ eval₂ state (T₁ v, v) <
        trajectoryCost (linearCost p) eval₁ eval₂ state (u, v) := by
    intro v hv u hu hne
    rw [htraj_eq _ ⟨hT₁_map hv, hv⟩, htraj_eq _ ⟨hu, hv⟩]
    exact hT₁_min v hv u hu hne
  have hT₂_tmin : ∀ u ∈ K₁, ∀ v ∈ K₂, v ≠ T₂ u →
      trajectoryCost (linearCost p) eval₁ eval₂ state (u, T₂ u) <
        trajectoryCost (linearCost p) eval₁ eval₂ state (u, v) := by
    intro u hu v hv hne
    rw [htraj_eq _ ⟨hu, hT₂_map hu⟩, htraj_eq _ ⟨hu, hv⟩]
    exact hT₂_min u hu v hv hne
  exact (counterTerror_linear_trajectory_ccd_tendsto p 2 isCompact_Icc isCompact_Icc eval₁ eval₂
    state hadm hconv htraj_cont hT₁_map hT₂_map hT₁_cont hT₂_cont hT₁_tmin hT₂_tmin
    hz₀ hunique).2.2.2.1

attribute [nolint defsWithUnderscore] trajectoryCost coupledCCDParams coupledJ

end Papers.arxiv_2501_08706
