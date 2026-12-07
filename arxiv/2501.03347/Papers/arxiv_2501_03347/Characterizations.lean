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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Papers.arxiv_2501_03347.BochnerCompactness
public import Papers.arxiv_2501_03347.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Sequences
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.James
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.EberleinSmulian

/-!
# Characterizations of $\mathscr{F}$-Simultaneous Approximative $\tau$-Compactness

This module formalizes Section 2 of Das and Paul (`arXiv:2501.03347`), establishing the
counterexample of an approximatively compact $L$-summand failing $\tau$-$\mathscr{F}_{cm}$-SACP,
the characterization of $\tau$-$\mathscr{F}_{cm}$-SACP via
$\tau$-$\mathscr{F}_{cm}$-property-$(P_1)$ and $\tau$-compactness of restricted $f$-centers,
weak-$\mathscr{F}_{cmc}$-SACP in reflexive spaces and Bochner–Lebesgue spaces $L_p(\Sigma, X)$,
the equivalence of reflexivity plus the Kadec–Klee property with norm-$\mathscr{F}_{cwmc}$-SACP on
closed convex sets, the Kadec–Klee bridge between weak and norm $\mathscr{F}_{cwm}$-SACP, and
norm-$\mathscr{F}_{cwmc}$-SACP on weak-$*$ closed subspaces of duals of separable spaces with the
Namioka–Phelps property. All results are proved under standard Lean axioms.

## Main declarations

- `l1ProdFstProj`, `isLProjection_l1ProdFstProj`, `isApproxTauCompact_range_of_isLProjection`,
  `isApproxTauCompact_l1ProdSlice`, `not_hasTauFSACP_l1ProdSlice_of_empty_restrictedCent` (Ex. 2.1).
- `hasTauFSACP_iff_hasTauFPropertyP1_and_isCompactTau_restrictedCent` (Theorem 2.2).
- `hasTauFSACP_weak_of_surjective_inclusionInDoubleDual` (Theorem 2.3).
- `hasTauFSACP_weak_of_isCompactTau_weak` (Corollary 2.4).
- `hasTauFSACP_weak_bochnerLpSubset_of_isCompactTau`,
  `hasTauFSACP_weak_bochnerLpSubset_of_surjective_inclusionInDoubleDual` (Corollary 2.5).
- `surjective_inclusionInDoubleDual_and_hasKadecKlee_iff_hasTauFSACP_norm` (Theorem 2.6).
- `exists_mem_nonemptyClosedConvexSets_hasTauFSACP_weak_and_not_norm` (Remark 2.7).
- `hasKadecKlee_iff_weak_imp_norm_hasTauFSACP` (Proposition 2.8).
- `hasTauFSACP_norm_strongDual_of_separable_of_hasNamiokaPhelps` (Theorem 2.9).
-/

public section

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2501_03347

section InternalHelpers

/-- Any sequence along which `genRadius f (v n) hF` converges is norm-bounded whenever `f` is
coercive and `F` is nonempty. -/
private lemma exists_norm_le_of_tendsto_genRadius_of_isCoerciveFn
    {X : Type*} [NormedAddCommGroup X] {F : Set X} (hF_ne : F.Nonempty) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf_coer : IsCoerciveFn f) {v : ℕ → X} {c : ℝ}
    (hlim : Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖v n‖ ≤ C := by
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ hlim)
  obtain ⟨R, hR⟩ := hf_coer (max M 0 + 1)
  obtain ⟨t₀, ht₀⟩ := hF_ne
  refine ⟨max R 0 + ‖t₀‖, by positivity, fun n ↦ ?_⟩
  have hsup_lt : (distProfile (v n) hF).supNorm < R := by
    by_contra! hge
    have h1 : max M 0 + 1 ≤ genRadius f (v n) hF := hR (distProfile (v n) hF) hge
    have h2 : genRadius f (v n) hF ≤ M :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (hM _ (mem_range_self n)))
    linarith [le_max_left M 0]
  have hdist_le : ‖v n - t₀‖ ≤ max R 0 :=
    ((distProfile (v n) hF).apply_le_supNorm ⟨t₀, ht₀⟩).trans (hsup_lt.le.trans (le_max_left _ _))
  have htri : ‖v n‖ ≤ ‖v n - t₀‖ + ‖t₀‖ := by simpa [sub_add_cancel] using norm_add_le (v n - t₀) t₀
  linarith

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Diagonal extraction of a jointly convergent subsequence for finitely many bounded real
sequences. -/
private lemma exists_subseq_tendsto_finite {ι : Type*} [Finite ι] (a : ι → ℕ → ℝ)
    (hbdd : ∀ i, ∃ C : ℝ, ∀ n, |a i n| ≤ C) :
    ∃ (μ : ι → ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ∀ i, Tendsto (fun k ↦ a i (ψ k)) atTop (𝓝 (μ i)) := by
  classical
  cases nonempty_fintype ι
  suffices hfin : ∀ s : Finset ι, ∃ (μ : ι → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ ∀ i ∈ s, Tendsto (fun k ↦ a i (ψ k)) atTop (𝓝 (μ i)) by
    obtain ⟨μ, ψ, hψ, hlim⟩ := hfin Finset.univ
    exact ⟨μ, ψ, hψ, fun i ↦ hlim i (Finset.mem_univ i)⟩
  intro s; induction s using Finset.induction_on with
  | empty => exact ⟨fun _ ↦ 0, id, strictMono_id, fun _ hi ↦ by simp at hi⟩
  | @insert j s hj ih =>
    obtain ⟨μ₀, ψ₀, hψ₀, hlim₀⟩ := ih
    obtain ⟨C, hC⟩ := hbdd j
    obtain ⟨m₀, _, θ, hθ, hlim_j⟩ := isCompact_Icc.tendsto_subseq fun k : ℕ ↦ abs_le.mp (hC (ψ₀ k))
    refine ⟨Function.update μ₀ j m₀, ψ₀ ∘ θ, hψ₀.comp hθ, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | his
    · simpa [Function.update_self, Function.comp_def] using hlim_j
    · have hne : i ≠ j := fun h ↦ hj (h ▸ his)
      simpa [Function.update_of_ne hne, Function.comp_def] using (hlim₀ i his).comp hθ.tendsto_atTop

omit [NormedSpace ℝ X] in
/-- Continuity of `genRadius f · hF` along a bounded sequence whose coordinate distances to a
finite nonempty `F` converge to `φ_lim`. -/
private lemma tendsto_genRadius_of_tendsto_distProfile
    {F : Set X} (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCm F)
    {u : ℕ → X} {M : ℝ} (hu : ∀ n, ‖u n‖ ≤ M) {φ_lim : BoundedNonnegFn F}
    (hdist_lim : ∀ t : F, Tendsto (fun n ↦ ‖u n - (t : X)‖) atTop (𝓝 (φ_lim t))) :
    Tendsto (fun n ↦ genRadius f (u n) hF) atTop (𝓝 (f φ_lim)) := by
  have : Finite F := hF_fin.to_subtype; cases nonempty_fintype F; classical
  let R : ℝ := max M 0 + max (sSup (range fun t : F ↦ ‖(t : X)‖)) 0
  have hR : 0 ≤ R := by positivity
  obtain ⟨L, _, hLip⟩ := lipschitzOn_bounded_of_mem_familyCm hF_ne hf hR
  have hsum_zero : ∀ s : Finset F,
      Tendsto (fun n ↦ ∑ t ∈ s, |‖u n - (t : X)‖ - φ_lim t|) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      simp only [Finset.sum_insert ht]
      simpa using (tendsto_iff_norm_sub_tendsto_zero.mp (hdist_lim t)).add ih
  have hsup_dist : Tendsto (fun n ↦ BoundedNonnegFn.supDist (distProfile (u n) hF) φ_lim)
      atTop (𝓝 0) := by
    refine squeeze_zero (g := fun n ↦ ∑ t : F, |‖u n - (t : X)‖ - φ_lim t|)
      (fun n ↦ BoundedNonnegFn.supDist_nonneg hF_ne _ _) (fun n ↦ ?_) (hsum_zero Finset.univ)
    rw [BoundedNonnegFn.supDist_le_iff hF_ne]
    exact fun t ↦ Finset.single_le_sum (f := fun s : F ↦ |‖u n - (s : X)‖ - φ_lim s|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ t)
  have hφ_lim_sup : φ_lim.supNorm ≤ R := by
    rw [BoundedNonnegFn.supNorm_le_iff hF_ne]; intro t
    have hle_lim : φ_lim t ≤ M + ‖(t : X)‖ := le_of_tendsto' (hdist_lim t) fun n ↦
      (norm_sub_le _ _).trans (add_le_add (hu n) le_rfl)
    have ht_le : ‖(t : X)‖ ≤ sSup (range fun s : F ↦ ‖(s : X)‖) :=
      le_csSup (finite_range _).bddAbove (mem_range_self t)
    dsimp [R]; linarith [le_max_left M 0, le_max_left (sSup (range fun s : F ↦ ‖(s : X)‖)) 0]
  have hprof_sup (n : ℕ) : (distProfile (u n) hF).supNorm ≤ R := by
    let M₀ : ℝ := sSup (range fun s : F ↦ ‖(s : X)‖)
    refine (distProfile_supNorm_le (u n) hF_ne hF (M := M₀) fun t ht ↦ ?_).trans ?_
    · exact le_csSup (finite_range _).bddAbove (mem_range_self (⟨t, ht⟩ : F))
    · dsimp [R, M₀]; exact add_le_add ((hu n).trans (le_max_left _ _)) (le_max_left _ _)
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (g := fun n ↦ L * BoundedNonnegFn.supDist (distProfile (u n) hF) φ_lim)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using tendsto_const_nhds.mul hsup_dist))
  rw [Real.norm_eq_abs]; exact hLip (hprof_sup n) hφ_lim_sup

/-- Shared Kadec–Klee extraction step: if `(v n)` in `V` minimizes `r_f(·, F)` for a finite
nonempty `F` and `f ∈ familyCwm F`, and admits a weakly convergent subsequence with limit
`v₀ ∈ V`, then `(v n)` has a norm-convergent subsequence with limit `v₀`. -/
private lemma exists_tendsto_norm_subseq_of_tendstoTau_weak_of_hasKadecKlee
    [NormedSpace.HasKadecKlee ℝ X] {V : Set X} {F : Set X}
    (hF_ne : F.Nonempty) (hF_fin : F.Finite) (hF : IsBounded F)
    {f : BoundedNonnegFn F → ℝ} (hf : f ∈ familyCwm F)
    {v : ℕ → X}
    (hlim : Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 (restrictedRad V f hF)))
    {v₀ : X} (hv₀V : v₀ ∈ V) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hφ_weak : TendstoTau .weak (v ∘ φ) v₀) :
    HasSubseqTau .norm V v := by
  have ⟨hf0, _, hf_wsm⟩ := hf
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hφ_weak.isBounded_range_of_toWeakSpace
  have : Finite F := hF_fin.to_subtype
  obtain ⟨μ, ψ, hψ, hμ⟩ := exists_subseq_tendsto_finite
    (fun t : F ↦ fun k ↦ ‖v (φ k) - (t : X)‖) fun t ↦
      ⟨M + ‖(t : X)‖, fun k ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hM _ (mem_range_self k)) le_rfl)⟩
  let σ : ℕ → ℕ := φ ∘ ψ; have hσ : StrictMono σ := hφ.comp hψ
  have hσ_weak : TendstoTau .weak (v ∘ σ) v₀ := by
    rw [tendstoTau_weak_iff] at hφ_weak ⊢; exact hφ_weak.comp hψ.tendsto_atTop
  have hσ_rad : Tendsto (fun k ↦ genRadius f (v (σ k)) hF) atTop (𝓝 (restrictedRad V f hF)) :=
    hlim.comp hσ.tendsto_atTop
  have hv₀_rad : genRadius f v₀ hF = restrictedRad V f hF :=
    le_antisymm (genRadius_le_liminf_of_tendstoTau .weak hF_ne
      (familyCwm_subset_familyCm hf) hF hσ_weak hσ_rad)
      (restrictedRad_le_genRadius hf0 hF hv₀V)
  let φ_lim : BoundedNonnegFn F :=
    { toFun := μ, nonneg' := fun t ↦ ge_of_tendsto' (hμ t) fun _ ↦ norm_nonneg _,
      bddAbove' := (finite_range μ).bddAbove }
  have hshift_weak (t : F) : Tendsto (fun k ↦ toWeakSpace ℝ X (v (σ k) - (t : X))) atTop
      (𝓝 (toWeakSpace ℝ X (v₀ - (t : X)))) := by
    simpa only [map_sub, Function.comp_apply] using
      hσ_weak.sub (tendsto_const_nhds (x := toWeakSpace ℝ X (t : X)))
  have hle_μ (t : F) : ‖v₀ - (t : X)‖ ≤ μ t := by
    have hliminf := NormedSpace.norm_le_liminf_of_tendsto_weak (hshift_weak t)
    have hμt : Tendsto (fun k ↦ ‖v (σ k) - (t : X)‖) atTop (𝓝 (μ t)) := hμ t
    rwa [hμt.liminf_eq] at hliminf
  have hf_φ_lim : f φ_lim = restrictedRad V f hF :=
    tendsto_nhds_unique (tendsto_genRadius_of_tendsto_distProfile hF_ne hF_fin hF
      (familyCwm_subset_familyCm hf) (fun k ↦ hM _ (mem_range_self (ψ k))) hμ) hσ_rad
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, ‖v₀ - (t₀ : X)‖ = μ t₀ := by
    by_contra hnot_eq; push Not at hnot_eq
    have hstrict := hf_wsm.2 (φ₁ := distProfile v₀ hF) (φ₂ := φ_lim)
      fun t : F ↦ lt_of_le_of_ne (hle_μ t) (hnot_eq t)
    change genRadius f v₀ hF < f φ_lim at hstrict; linarith [hv₀_rad, hf_φ_lim]
  have hshift_norm : Tendsto (fun k ↦ ‖v (σ k) - (t₀ : X)‖) atTop (𝓝 ‖v₀ - (t₀ : X)‖) := by
    simpa only [ht₀, σ, Function.comp_apply] using hμ t₀
  have hshift_tend :=
    NormedSpace.HasKadecKlee.tendsto_of_tendsto_weak_of_tendsto_norm (hshift_weak t₀) hshift_norm
  refine ⟨v₀, hv₀V, σ, hσ, tendstoTau_norm_iff.mpr ?_⟩
  simpa [Function.comp_def] using hshift_tend.add (tendsto_const_nhds (x := (t₀ : X)))

/-- If `HasTauFSACP .norm V (NonemptyFiniteSets X) ℱ` holds and `ℱ {x}` contains the evaluation
functional `φ ↦ φ ⟨x, mem_singleton x⟩`, then `V` is approximatively norm-compact. -/
private lemma isApproxTauCompact_norm_of_hasTauFSACP_singleton {V : Set X} {ℱ : FunctionFamily X}
    (hsacp : HasTauFSACP .norm V (NonemptyFiniteSets X) ℱ)
    (hmem : ∀ x : X, (fun φ : BoundedNonnegFn ({x} : Set X) ↦ φ ⟨x, mem_singleton x⟩) ∈ ℱ {x}) :
    IsApproxTauCompact .norm V := by
  intro x v hvV hlim
  let F : Set X := {x}
  have hF_fin : F.Finite := finite_singleton x
  have hF_bdd : IsBounded F := hF_fin.isBounded
  let f : BoundedNonnegFn F → ℝ := fun φ ↦ φ ⟨x, mem_singleton x⟩
  have hrad_eq : restrictedRad V f hF_bdd = infDist x V := by
    rcases V.eq_empty_or_nonempty with rfl | hV
    · rw [restrictedRad_def]; simp [Metric.infDist_empty]
    · refine le_antisymm ((Metric.le_infDist hV).mpr fun y hy ↦ ?_) (le_csInf (hV.image _) ?_)
      · rw [dist_eq_norm, norm_sub_rev]
        exact restrictedRad_le_genRadius (fun φ ↦ φ.nonneg _) hF_bdd hy
      · rintro _ ⟨y, hy, rfl⟩
        refine (Metric.infDist_le_dist_of_mem hy).trans_eq ?_
        dsimp only; rw [genRadius_def]; simp [f, dist_eq_norm, norm_sub_rev]
  have hlim' : Tendsto (fun n ↦ genRadius f (v n) hF_bdd) atTop (𝓝 (restrictedRad V f hF_bdd)) := by
    rw [hrad_eq]; exact hlim.congr fun n ↦ by rw [genRadius_def]; simp [f, norm_sub_rev]
  exact hsacp F ⟨singleton_nonempty x, hF_fin⟩ hF_bdd f (hmem x) v hvV hlim'

/-- Shared sphere-to-hyperplane Kadec–Klee reduction: if for every unit vector `x'`, support
functional `φ`, and weakly convergent normalized sequence `v k → x'` with `φ (v k) = 1`, there
exists an approximatively norm-compact set `V` containing `x'` and `range v` on which `φ = 1`,
then `X` has the Kadec–Klee property. -/
private lemma hasKadecKlee_of_unitSphere_hyperplane_approxCompact
    (hslice : ∀ (x' : X) (φ : StrongDual ℝ X) (v : ℕ → X),
      ‖x'‖ = 1 → ‖φ‖ = 1 → φ x' = 1 → (∀ k, ‖v k‖ ≤ 2) → (∀ k, φ (v k) = 1) →
      Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X x')) →
      ∃ V : Set X, x' ∈ V ∧ (∀ k, v k ∈ V) ∧ (∀ y ∈ V, φ y = 1) ∧ IsApproxTauCompact .norm V) :
    NormedSpace.HasKadecKlee ℝ X := by
  rw [NormedSpace.hasKadecKlee_iff]
  intro u x hu_weak hu_norm
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero] at hu_norm; exact tendsto_zero_iff_norm_tendsto_zero.mpr hu_norm
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
      (hu_norm.eventually (Ioi_mem_nhds (half_lt_self hx_pos)))
    have hu_pos (n : ℕ) : 0 < ‖u (n + N₁)‖ :=
      lt_trans (half_pos hx_pos) (hN₁ (n + N₁) (Nat.le_add_left N₁ n))
    let x' : X := ‖x‖⁻¹ • x
    have hx'_norm : ‖x'‖ = 1 := by simp [x', norm_smul, inv_mul_cancel₀ hx_pos.ne']
    let u' : ℕ → X := fun n ↦ ‖u (n + N₁)‖⁻¹ • u (n + N₁)
    have hu'_norm (n : ℕ) : ‖u' n‖ = 1 := by simp [u', norm_smul, inv_mul_cancel₀ (hu_pos n).ne']
    have hu'_weak : Tendsto (fun n ↦ toWeakSpace ℝ X (u' n)) atTop (𝓝 (toWeakSpace ℝ X x')) := by
      simpa only [u', x', map_smul, Function.comp_apply] using
        ((hu_norm.comp (tendsto_add_atTop_nat N₁)).inv₀ hx_pos.ne').smul
          (hu_weak.comp (tendsto_add_atTop_nat N₁))
    obtain ⟨φ, hφ_norm, hφx'_raw⟩ := exists_dual_vector ℝ x' (by simp [hx'_norm])
    have hφx' : φ x' = 1 := by rw [hφx'_raw, hx'_norm]; simp
    have hφ_lim : Tendsto (fun n ↦ φ (u' n)) atTop (𝓝 1) := by
      have hev : Tendsto (fun n ↦ φ (u' n)) atTop (𝓝 (φ x')) :=
        ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip φ).tendsto _).comp hu'_weak
      rwa [hφx'] at hev
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
      (hφ_lim.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hφ_pos (k : ℕ) : 0 < φ (u' (k + N₂)) :=
      lt_trans (by norm_num) (hN₂ (k + N₂) (Nat.le_add_left N₂ k))
    let v : ℕ → X := fun k ↦ (φ (u' (k + N₂)))⁻¹ • u' (k + N₂)
    have hv_norm_le (k : ℕ) : ‖v k‖ ≤ 2 := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hφ_pos k).le), hu'_norm, mul_one,
        inv_le_comm₀ (hφ_pos k) (by norm_num)]
      linarith [hN₂ (k + N₂) (Nat.le_add_left N₂ k)]
    have hφv (k : ℕ) : φ (v k) = 1 := by
      simp [v, map_smul, inv_mul_cancel₀ (hφ_pos k).ne']
    have hv_weak : Tendsto (fun k ↦ toWeakSpace ℝ X (v k)) atTop (𝓝 (toWeakSpace ℝ X x')) := by
      have hprod := (((hφ_lim.comp (tendsto_add_atTop_nat N₂)).inv₀ one_ne_zero).smul
        (hu'_weak.comp (tendsto_add_atTop_nat N₂)))
      change Tendsto (fun k ↦ (φ (u' (k + N₂)))⁻¹ • toWeakSpace ℝ X (u' (k + N₂))) atTop
        (𝓝 ((1 : ℝ)⁻¹ • toWeakSpace ℝ X x')) at hprod
      simpa only [v, map_smul, inv_one, one_smul] using hprod
    obtain ⟨V, hx'V, hvV, hφV, happrox_V⟩ :=
      hslice x' φ v hx'_norm hφ_norm hφx' hv_norm_le hφv hv_weak
    have hinf_V : infDist 0 V = 1 := by
      refine le_antisymm
        ((Metric.infDist_le_dist_of_mem hx'V).trans_eq (by simp [dist_zero_left, hx'_norm]))
        ((Metric.le_infDist ⟨x', hx'V⟩).mpr fun y hy ↦ ?_)
      rw [dist_zero_left]
      exact le_trans ((hφV y hy).symm.trans_le (le_abs_self _))
        ((φ.le_opNorm y).trans (by rw [hφ_norm, one_mul]))
    have hv_norm_lim : Tendsto (fun k ↦ ‖0 - v k‖) atTop (𝓝 (infDist 0 V)) := by
      rw [hinf_V]
      refine (by simpa using ((hφ_lim.comp (tendsto_add_atTop_nat N₂)).inv₀ one_ne_zero) :
        Tendsto (fun k ↦ (φ (u' (k + N₂)))⁻¹) atTop (𝓝 1)).congr' (Eventually.of_forall fun k ↦ ?_)
      simp [v, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hφ_pos k).le), hu'_norm]
    have hv_norm_tend : Tendsto v atTop (𝓝 x') := by
      refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
      obtain ⟨y₀, _, ψ, hψ, hy₀_norm⟩ :=
        happrox_V 0 (fun m ↦ v (ns m)) (fun m ↦ hvV (ns m)) (hv_norm_lim.comp hns)
      have hy₀_eq : y₀ = x' := (toWeakSpace ℝ X).injective (tendsto_nhds_unique
        (((toWeakSpaceCLM ℝ X).continuous.tendsto y₀).comp hy₀_norm)
        (hv_weak.comp (hns.comp hψ.tendsto_atTop)))
      exact ⟨ψ, hy₀_eq ▸ hy₀_norm⟩
    have hu'_tend : Tendsto u' atTop (𝓝 x') := (tendsto_add_atTop_iff_nat N₂).mp (by
      simpa [v, smul_smul, mul_inv_cancel₀ (hφ_pos _).ne', Function.comp_apply] using
        (hφ_lim.comp (tendsto_add_atTop_nat N₂)).smul hv_norm_tend)
    exact (tendsto_add_atTop_iff_nat N₁).mp (by
      simpa [u', x', smul_smul, mul_inv_cancel₀ (hu_pos _).ne',
        mul_inv_cancel₀ hx_pos.ne', Function.comp_apply] using
        (hu_norm.comp (tendsto_add_atTop_nat N₁)).smul hu'_tend)

/-- If every nonempty closed convex subset of `X` is approximatively norm-compact, then `X` has
the Kadec–Klee property. -/
private lemma hasKadecKlee_of_forall_isApproxNormCompact
    (h : ∀ V ∈ NonemptyClosedConvexSets X, IsApproxTauCompact .norm V) :
    NormedSpace.HasKadecKlee ℝ X := by
  refine hasKadecKlee_of_unitSphere_hyperplane_approxCompact
    fun x' φ v _ _ hφx' _ hφv _ ↦ ?_
  let V : Set X := {y : X | φ y = 1}
  have hV_mem : V ∈ NonemptyClosedConvexSets X := by
    refine ⟨⟨x', hφx'⟩, isClosed_singleton.preimage φ.continuous, ?_⟩
    intro y₁ hy₁ y₂ hy₂ a b _ _ hab
    simp only [V, mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hy₁ hy₂ ⊢
    rw [hy₁, hy₂]; linear_combination hab
  exact ⟨V, hφx', hφv, fun _ hy ↦ hy, h V hV_mem⟩

private def simonsWeight (N : ℕ) (a : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ a n) ∧ Summable a ∧ (∑' n, a n = 1) ∧ ∀ n < N, a n = 0

private lemma simonsWeight_pi_single (N : ℕ) : simonsWeight N (Pi.single N 1) := by
  classical
  have hsupp : ∀ n ∉ ({N} : Finset ℕ), Pi.single (M := fun _ ↦ ℝ) N (1 : ℝ) n = 0 := fun n hn ↦
    Pi.single_eq_of_ne (M := fun _ ↦ ℝ) (Finset.notMem_singleton.mp hn) (1 : ℝ)
  exact ⟨fun n ↦ by by_cases h : n = N <;> simp [h], summable_of_ne_finset_zero hsupp,
    tsum_pi_single N (1 : ℝ), fun n hn ↦ by simp [Nat.ne_of_lt hn]⟩

private lemma opNorm_tsum_le_tsum_norm {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {g : ℕ → StrongDual ℝ M} (hg : Summable g) (hgn : Summable (fun n ↦ ‖g n‖)) :
    ‖∑' n, g n‖ ≤ ∑' n, ‖g n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (tsum_nonneg fun n ↦ norm_nonneg _) fun y ↦ ?_
  let ev := ContinuousLinearMap.apply ℝ ℝ y
  change ‖ev (∑' n, g n)‖ ≤ _
  rw [ev.map_tsum hg]
  have hgy : Summable (fun n ↦ ev (g n)) := (hg.hasSum.map ev ev.continuous).summable
  exact (norm_tsum_le_tsum_norm hgy.norm).trans
    ((hgy.norm.tsum_le_tsum (fun n ↦ (g n).le_opNorm y) (hgn.mul_right ‖y‖)).trans_eq
      tsum_mul_right)

private lemma summable_smul_strongDual {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℕ → StrongDual ℝ M} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hasum : Summable a) :
    Summable (fun n ↦ a n • f n) :=
  Summable.of_norm_bounded (g := a) hasum fun n ↦ by
    rw [norm_smul, Real.norm_of_nonneg (ha0 n)]
    exact mul_le_of_le_one_right (ha0 n) (hf_norm n)

private lemma opNorm_tsum_smul_le_one {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℕ → StrongDual ℝ M} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (hasum : Summable a) (ha1 : ∑' n, a n = 1) :
    ‖∑' n, a n • f n‖ ≤ 1 := by
  have hterm (n : ℕ) : ‖a n • f n‖ ≤ a n := by
    rw [norm_smul, Real.norm_of_nonneg (ha0 n)]; exact mul_le_of_le_one_right (ha0 n) (hf_norm n)
  have hns : Summable (fun n ↦ ‖a n • f n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hasum
  exact (opNorm_tsum_le_tsum_norm (summable_smul_strongDual hf_norm ha0 hasum) hns).trans
    ((hns.tsum_le_tsum hterm hasum).trans_eq ha1)

private lemma exists_fin_approx_simonsSigma {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℕ → StrongDual ℝ M} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    (u : StrongDual ℝ M) (r : ℝ) (hr : 0 < r) (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ (N' : ℕ) (b : ℕ → ℝ), N < N' ∧ simonsWeight N b ∧ (∀ n, N' ≤ n → b n = 0) ∧
      ‖u + r • ∑' n, b n • f n‖ <
        sInf ((fun a : ℕ → ℝ ↦ ‖u + r • ∑' n, a n • f n‖) '' {a | simonsWeight N a}) + ε := by
  classical
  let evalSum (a : ℕ → ℝ) : StrongDual ℝ M := ∑' n, a n • f n
  let S₀ : Set ℝ := (fun a : ℕ → ℝ ↦ ‖u + r • evalSum a‖) '' {a | simonsWeight N a}
  have hS₀_ne : S₀.Nonempty :=
    ⟨‖u + r • evalSum (Pi.single N 1)‖, Pi.single N 1, simonsWeight_pi_single N, rfl⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ :=
    exists_lt_of_csInf_lt hS₀_ne (by linarith : sInf S₀ < sInf S₀ + ε / 2)
  obtain ⟨ha0, hasum, ha1, haN⟩ := ha
  have htail : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, a n) atTop (𝓝 1) := by
    simpa only [ha1] using hasum.hasSum.tendsto_sum_nat
  have hmin_pos : 0 < min (1 / 2 : ℝ) (ε / (4 * r)) := lt_min (by norm_num) (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (htail.eventually (Ioi_mem_nhds (sub_lt_self 1 hmin_pos)))
  let N' : ℕ := max (N + 1) K₀
  let S : ℝ := ∑ n ∈ Finset.range N', a n
  have hS_gt : 1 - min (1 / 2 : ℝ) (ε / (4 * r)) < S := hK₀ N' (le_max_right _ _)
  have hS_le : S ≤ 1 := by
    simpa only [ha1] using hasum.sum_le_tsum (Finset.range N') (fun n _ ↦ ha0 n)
  have hmin_le : min (1 / 2 : ℝ) (ε / (4 * r)) ≤ 1 / 2 := min_le_left _ _
  have hS_pos : 0 < S := by linarith
  let b : ℕ → ℝ := fun n ↦ if n < N' then S⁻¹ * a n else 0
  have hb0 (n : ℕ) : 0 ≤ b n := by
    dsimp [b]; split_ifs
    · exact mul_nonneg (inv_nonneg.2 hS_pos.le) (ha0 n)
    · exact le_rfl
  have hbfin (n : ℕ) (hn : N' ≤ n) : b n = 0 := by simp [b, not_lt.mpr hn]
  have hbsum : Summable b := summable_of_ne_finset_zero (s := Finset.range N') fun n hn ↦
    hbfin n (not_lt.mp (Finset.mem_range.not.mp hn))
  have hb1 : ∑' n, b n = 1 := by
    rw [tsum_eq_sum (s := Finset.range N') fun n hn ↦
      hbfin n (not_lt.mp (Finset.mem_range.not.mp hn))]
    have hsum_eq : ∑ n ∈ Finset.range N', b n = ∑ n ∈ Finset.range N', S⁻¹ * a n :=
      Finset.sum_congr rfl fun n hn ↦ ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hn) h
    rw [hsum_eq, ← Finset.mul_sum, inv_mul_cancel₀ hS_pos.ne']
  have hbN (n : ℕ) (hn : n < N) : b n = 0 := by
    have hn' : n < N' := lt_of_lt_of_le hn (le_trans (Nat.lt_succ_self N).le (le_max_left _ _))
    simp [b, hn', haN n hn]
  have hdiff_norm : ‖evalSum b - evalSum a‖ ≤ ε / (2 * r) := by
    have heq : evalSum b - evalSum a = ∑' n, (b n - a n) • f n := by
      rw [← (summable_smul_strongDual hf_norm hb0 hbsum).tsum_sub
        (summable_smul_strongDual hf_norm ha0 hasum)]
      congr 1; funext n; exact (sub_smul (b n) (a n) (f n)).symm
    have hsumm_diff : Summable (fun n ↦ (b n - a n) • f n) :=
      ((summable_smul_strongDual hf_norm hb0 hbsum).sub
        (summable_smul_strongDual hf_norm ha0 hasum)).congr
        fun n ↦ (sub_smul (b n) (a n) (f n)).symm
    have hsumm_abs : Summable (fun n ↦ |b n - a n|) := (hbsum.sub hasum).abs
    have habs_sum : ∑' n, |b n - a n| ≤ 2 * (1 - S) := by
      have hsplit := (hsumm_abs.sum_add_tsum_nat_add N').symm
      have hhead : ∑ n ∈ Finset.range N', |b n - a n| = 1 - S := by
        have heq' : ∑ n ∈ Finset.range N', |b n - a n| =
            ∑ n ∈ Finset.range N', (S⁻¹ - 1) * a n := by
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          have hn' : n < N' := Finset.mem_range.mp hn
          have hnonneg : 0 ≤ (S⁻¹ - 1) * a n :=
            mul_nonneg (sub_nonneg.2 ((one_le_inv₀ hS_pos).mpr hS_le)) (ha0 n)
          rw [show b n - a n = (S⁻¹ - 1) * a n by simp [b, hn']; ring, abs_of_nonneg hnonneg]
        rw [heq', ← Finset.mul_sum, sub_mul, inv_mul_cancel₀ hS_pos.ne', one_mul]
      have htail' : ∑' n, |b (n + N') - a (n + N')| = 1 - S := by
        have heq' : (fun n ↦ |b (n + N') - a (n + N')|) = fun n ↦ a (n + N') := by
          ext n; rw [hbfin (n + N') (Nat.le_add_left N' n), zero_sub, abs_neg,
            abs_of_nonneg (ha0 _)]
        rw [heq']; linarith [hasum.sum_add_tsum_nat_add N']
      linarith
    have h1 : ‖evalSum b - evalSum a‖ ≤ ∑' n, |b n - a n| := by
      rw [heq]
      have hterm_le (n : ℕ) : ‖(b n - a n) • f n‖ ≤ |b n - a n| := by
        rw [norm_smul, Real.norm_eq_abs]; exact mul_le_of_le_one_right (abs_nonneg _) (hf_norm n)
      have hnorm_diff : Summable (fun n ↦ ‖(b n - a n) • f n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsumm_abs
      exact (opNorm_tsum_le_tsum_norm hsumm_diff hnorm_diff).trans
        (hnorm_diff.tsum_le_tsum hterm_le hsumm_abs)
    have h2 : 2 * (1 - S) ≤ ε / (2 * r) := by
      have h3 : 2 * (1 - S) ≤ 2 * (ε / (4 * r)) := by
        linarith [min_le_right (1 / 2 : ℝ) (ε / (4 * r))]
      linarith [show 2 * (ε / (4 * r)) = ε / (2 * r) by field_simp; ring]
    linarith
  refine ⟨N', b, lt_of_lt_of_le (Nat.lt_succ_self N) (le_max_left _ _),
    ⟨hb0, hbsum, hb1, hbN⟩, hbfin, ?_⟩
  have hrew : u + r • evalSum b = (u + r • evalSum a) + r • (evalSum b - evalSum a) := by
    rw [smul_sub]; abel
  have htri : ‖u + r • evalSum b‖ ≤ ‖u + r • evalSum a‖ + r * ‖evalSum b - evalSum a‖ := by
    rw [hrew]; refine (norm_add_le _ _).trans_eq ?_; rw [norm_smul, Real.norm_of_nonneg hr.le]
  have hr_mul : r * (ε / (2 * r)) = ε / 2 := by field_simp
  nlinarith

private lemma tsum_strongDual_apply {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {g : ℕ → StrongDual ℝ M} (hg : Summable g) (y : M) :
    (∑' n, g n) y = ∑' n, g n y :=
  ((ContinuousLinearMap.apply ℝ ℝ y).map_tsum hg).trans (by simp)

private lemma tsum_comm_nonneg {u : ℕ → ℕ → ℝ} (hu0 : ∀ i n, 0 ≤ u i n)
    (hu_row : ∀ i, Summable (u i)) (hu_row_sum : Summable (fun i ↦ ∑' n, u i n))
    (hu_col : ∀ n, Summable (fun i ↦ u i n)) :
    Summable (fun n ↦ ∑' i, u i n) ∧ (∑' n, ∑' i, u i n) = ∑' i, ∑' n, u i n := by
  have hcol_sum : Summable (fun n ↦ ∑' i, u i n) := by
    refine summable_of_sum_range_le (c := ∑' i, ∑' n, u i n)
      (fun n ↦ tsum_nonneg fun i ↦ hu0 i n) fun K ↦ ?_
    rw [← Summable.tsum_finsetSum fun n _ ↦ hu_col n]
    exact (summable_sum fun n _ ↦ hu_col n).tsum_le_tsum
      (fun i ↦ (hu_row i).sum_le_tsum (Finset.range K) fun n _ ↦ hu0 i n) hu_row_sum
  have heq_enn : ENNReal.ofReal (∑' n, ∑' i, u i n) = ENNReal.ofReal (∑' i, ∑' n, u i n) := by
    have h1 : (∑' n, ENNReal.ofReal (∑' i, u i n)) = ∑' n, ∑' i, ENNReal.ofReal (u i n) :=
      tsum_congr fun n ↦ ENNReal.ofReal_tsum_of_nonneg (fun i ↦ hu0 i n) (hu_col n)
    have h2 : (∑' i, ENNReal.ofReal (∑' n, u i n)) = ∑' i, ∑' n, ENNReal.ofReal (u i n) :=
      tsum_congr fun i ↦ ENNReal.ofReal_tsum_of_nonneg (hu0 i) (hu_row i)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n ↦ tsum_nonneg fun i ↦ hu0 i n) hcol_sum,
      ENNReal.ofReal_tsum_of_nonneg (fun i ↦ tsum_nonneg fun n ↦ hu0 i n) hu_row_sum, h1, h2]
    exact tsum_comm
  exact ⟨hcol_sum, (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun n ↦ tsum_nonneg fun i ↦ hu0 i n)
    (tsum_nonneg fun i ↦ tsum_nonneg fun n ↦ hu0 i n)).mp heq_enn⟩

private lemma simonsTailWeight_exists {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : ℕ → StrongDual ℝ M} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    {b : ℕ → ℕ → ℝ} {N : ℕ → ℕ} (hN_mono : Monotone N)
    (hb_nonneg : ∀ k m, 0 ≤ b k m) (hb_summ : ∀ k, Summable (b k))
    (hb_sum1 : ∀ k, ∑' m, b k m = 1) (hb_ltN : ∀ k m, m < N k → b k m = 0)
    (hgeom_summ : Summable (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1))) (j : ℕ) :
    ∃ c : ℕ → ℝ, simonsWeight (N j) c ∧
      (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1)) • (∑' n, b (j + i) n • f n)) = ∑' n, c n • f n := by
  let u : ℕ → ℕ → ℝ := fun i n ↦ ((2 : ℝ)⁻¹ ^ (i + 1)) * b (j + i) n
  have hu0 (i n : ℕ) : 0 ≤ u i n := mul_nonneg (by positivity) (hb_nonneg _ n)
  have hu_row (i : ℕ) : Summable (u i) := (hb_summ (j + i)).mul_left _
  have hu_row_sum (i : ℕ) : ∑' n, u i n = (2 : ℝ)⁻¹ ^ (i + 1) := by
    rw [tsum_mul_left, hb_sum1 (j + i), mul_one]
  have hu_col (n : ℕ) : Summable (fun i ↦ u i n) :=
    Summable.of_nonneg_of_le (fun i ↦ hu0 i n) (fun i ↦ mul_le_of_le_one_right (by positivity)
      (le_trans ((hb_summ (j + i)).le_tsum n fun _ _ ↦ hb_nonneg _ _) (hb_sum1 (j + i)).le))
      hgeom_summ
  obtain ⟨hcsum, hcomm_u⟩ :=
    tsum_comm_nonneg hu0 hu_row (hgeom_summ.congr fun i ↦ (hu_row_sum i).symm) hu_col
  have hc0 (n : ℕ) : 0 ≤ ∑' i, u i n := tsum_nonneg fun i ↦ hu0 i n
  have hcN (n : ℕ) (hn : n < N j) : (∑' i, u i n) = 0 :=
    (tsum_congr fun i ↦ by
      rw [show u i n = 0 by
        simp [u, hb_ltN (j + i) n (lt_of_lt_of_le hn (hN_mono (Nat.le_add_right j i)))]]).trans
      tsum_zero
  have hc1 : (∑' n, ∑' i, u i n) = 1 := by
    rw [hcomm_u, tsum_congr hu_row_sum]
    have h0 : ∑' i : ℕ, (2 : ℝ)⁻¹ ^ i = 2 := by simpa [one_div] using tsum_geometric_two
    have h1 : (fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) = fun i : ℕ ↦ (2 : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ i) := by
      ext i; rw [pow_succ']
    rw [h1, tsum_mul_left, h0]; norm_num
  refine ⟨fun n ↦ ∑' i, u i n, ⟨hc0, hcsum, hc1, hcN⟩, ?_⟩; ext y
  have hbi (i : ℕ) : ‖∑' n, b (j + i) n • f n‖ ≤ 1 :=
    opNorm_tsum_smul_le_one hf_norm (hb_nonneg (j + i)) (hb_summ (j + i)) (hb_sum1 (j + i))
  have hw_summ : Summable (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ (i + 1)) • (∑' n, b (j + i) n • f n)) := by
    refine Summable.of_norm_bounded (g := fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) hgeom_summ fun i ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hbi i)
  have happ_w : (∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1)) • (∑' n, b (j + i) n • f n)) y =
      ∑' i : ℕ, ∑' n : ℕ, u i n * f n y := by
    rw [tsum_strongDual_apply hw_summ]; congr 1; ext i
    rw [smul_apply, smul_eq_mul, tsum_strongDual_apply
      (summable_smul_strongDual hf_norm (hb_nonneg (j + i)) (hb_summ (j + i))), ← tsum_mul_left]
    congr 1; ext n; simp [u, mul_assoc]
  have happ_c : (∑' n, (∑' i, u i n) • f n) y = ∑' n : ℕ, ∑' i : ℕ, u i n * f n y := by
    rw [tsum_strongDual_apply (summable_smul_strongDual hf_norm hc0 hcsum)]; congr 1; ext n
    simp only [smul_apply, smul_eq_mul, ← tsum_mul_right]
  rw [happ_w, happ_c]
  let w : ℕ → ℕ → ℝ := fun i n ↦ u i n * ‖y‖
  let v : ℕ → ℕ → ℝ := fun i n ↦ u i n * (‖y‖ + f n y)
  have hfy (n : ℕ) : |(f n) y| ≤ ‖y‖ := (Real.norm_eq_abs _).symm.trans_le
    (((f n).le_opNorm y).trans (mul_le_of_le_one_left (norm_nonneg y) (hf_norm n)))
  have hw0 (i n : ℕ) : 0 ≤ w i n := mul_nonneg (hu0 i n) (norm_nonneg y)
  have hv0 (i n : ℕ) : 0 ≤ v i n :=
    mul_nonneg (hu0 i n) (by linarith [neg_abs_le (f n y), hfy n])
  have hw_row (i : ℕ) : Summable (w i) := (hu_row i).mul_right ‖y‖
  have hv_le_2 (i n : ℕ) : v i n ≤ w i n * 2 := by
    dsimp [v, w]; nlinarith [hu0 i n, le_abs_self (f n y), hfy n]
  have hv_row (i : ℕ) : Summable (v i) :=
    Summable.of_nonneg_of_le (hv0 i) (hv_le_2 i) ((hw_row i).mul_right 2)
  have hw_col (n : ℕ) : Summable (fun i ↦ w i n) := (hu_col n).mul_right ‖y‖
  have hv_col (n : ℕ) : Summable (fun i ↦ v i n) := (hu_col n).mul_right (‖y‖ + f n y)
  have hw_row_sum : Summable (fun i ↦ ∑' n, w i n) :=
    (hgeom_summ.mul_right ‖y‖).congr fun i ↦ by simp [w, tsum_mul_right, hu_row_sum i]
  have hv_row_sum : Summable (fun i ↦ ∑' n, v i n) :=
    (hw_row_sum.mul_right 2).of_nonneg_of_le (fun i ↦ tsum_nonneg (hv0 i)) fun i ↦ by
      rw [← tsum_mul_right]; exact (hv_row i).tsum_le_tsum (hv_le_2 i) ((hw_row i).mul_right 2)
  obtain ⟨hw_col_sum, hcomm_w⟩ := tsum_comm_nonneg hw0 hw_row hw_row_sum hw_col
  obtain ⟨hv_col_sum, hcomm_v⟩ := tsum_comm_nonneg hv0 hv_row hv_row_sum hv_col
  have hsub_row : (∑' i, ∑' n, u i n * f n y) =
      (∑' i, ∑' n, v i n) - (∑' i, ∑' n, w i n) := by
    rw [← hv_row_sum.tsum_sub hw_row_sum]; congr 1; ext i
    rw [← (hv_row i).tsum_sub (hw_row i)]; congr 1; ext n; dsimp [v, w]; ring
  have hsub_col : (∑' n, ∑' i, u i n * f n y) =
      (∑' n, ∑' i, v i n) - (∑' n, ∑' i, w i n) := by
    rw [← hv_col_sum.tsum_sub hw_col_sum]; congr 1; ext n
    rw [← (hv_col n).tsum_sub (hw_col n)]; congr 1; ext i; dsimp [v, w]; ring
  rw [hsub_row, hsub_col, hcomm_v, hcomm_w]

/-- Simons's boundary non-attainment lemma on a Banach space: if `(f n)` in the closed unit ball
of `StrongDual ℝ M` converges pointwise to `0` on `M` while every infinite convex combination of
`(f n)` has norm at least `θ > 0`, then some functional in `StrongDual ℝ M` fails to attain its
norm on `closedBall (0 : M) 1`. -/
theorem exists_strongDual_not_attains_norm_of_triangular {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M]
    {θ : ℝ} (hθ : 0 < θ) {f : ℕ → StrongDual ℝ M} (hf_norm : ∀ n, ‖f n‖ ≤ 1)
    (hf_zero : ∀ y : M, Tendsto (fun n ↦ f n y) atTop (𝓝 0))
    (hf_lb : ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable a → ∑' n, a n = 1 →
      θ ≤ ‖∑' n, a n • f n‖) :
    ∃ g : StrongDual ℝ M, 0 < ‖g‖ ∧ ∀ y ∈ Metric.closedBall (0 : M) 1, g y < ‖g‖ := by
  let evalSum (a : ℕ → ℝ) : StrongDual ℝ M := ∑' n, a n • f n
  let sigma (u : StrongDual ℝ M) (r : ℝ) (N : ℕ) : ℝ :=
    sInf ((fun a : ℕ → ℝ ↦ ‖u + r • evalSum a‖) '' {a | simonsWeight N a})
  have hsigma_bdd (u : StrongDual ℝ M) (r : ℝ) (N : ℕ) :
      BddBelow ((fun a : ℕ → ℝ ↦ ‖u + r • evalSum a‖) '' {a | simonsWeight N a}) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact norm_nonneg _⟩
  have hsigma_ne (u : StrongDual ℝ M) (r : ℝ) (N : ℕ) :
      ((fun a : ℕ → ℝ ↦ ‖u + r • evalSum a‖) '' {a | simonsWeight N a}).Nonempty :=
    ⟨‖u + r • evalSum (Pi.single N 1)‖, Pi.single N 1, simonsWeight_pi_single N, rfl⟩
  have step (j : ℕ) (st : ℕ × StrongDual ℝ M) : ∃ st' : (ℕ × StrongDual ℝ M) × (ℕ → ℝ),
      st.1 < st'.1.1 ∧ simonsWeight st.1 st'.2 ∧ (∀ n, st'.1.1 ≤ n → st'.2 n = 0) ∧
      st'.1.2 = st.2 + ((2 : ℝ)⁻¹ ^ (j + 1)) • evalSum st'.2 ∧
      ‖st.2 + ((2 : ℝ)⁻¹ ^ j) • evalSum st'.2‖ <
        sigma st.2 ((2 : ℝ)⁻¹ ^ j) st.1 + ((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ := by
    obtain ⟨N', b, hNN', hbW, hbfin, hlt⟩ :=
      exists_fin_approx_simonsSigma hf_norm st.2 ((2 : ℝ)⁻¹ ^ j) (by positivity) st.1
        (((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ) (by positivity)
    exact ⟨((N', st.2 + ((2 : ℝ)⁻¹ ^ (j + 1)) • evalSum b), b), hNN', hbW, hbfin, rfl, hlt⟩
  choose next hnext_lt hnext_W _ hnext_u hnext_est using step
  obtain ⟨st, hst_zero, hst_succ⟩ : ∃ st : ℕ → ℕ × StrongDual ℝ M,
      st 0 = (0, 0) ∧ ∀ j, st (j + 1) = (next j (st j)).1 :=
    ⟨Nat.rec (0, 0) (fun j prev ↦ (next j prev).1), rfl, fun _ ↦ rfl⟩
  let b : ℕ → ℕ → ℝ := fun j ↦ (next j (st j)).2
  let N : ℕ → ℕ := fun j ↦ (st j).1
  let u : ℕ → StrongDual ℝ M := fun j ↦ (st j).2
  have hN_strict : StrictMono N := strictMono_nat_of_lt_succ fun j ↦ by
    dsimp [N]; rw [hst_succ j]; exact hnext_lt j (st j)
  have hu_zero : u 0 = 0 := congrArg Prod.snd hst_zero
  have hu_succ (j : ℕ) : u (j + 1) = u j + ((2 : ℝ)⁻¹ ^ (j + 1)) • evalSum (b j) := by
    dsimp [u, b]; rw [hst_succ j]; exact hnext_u j (st j)
  have hb_nonneg (k m : ℕ) : 0 ≤ b k m := (hnext_W k (st k)).1 m
  have hb_summ (k : ℕ) : Summable (b k) := (hnext_W k (st k)).2.1
  have hb_sum1 (k : ℕ) : ∑' m, b k m = 1 := (hnext_W k (st k)).2.2.1
  have hb_ltN (k m : ℕ) (hm : m < N k) : b k m = 0 := (hnext_W k (st k)).2.2.2 m hm
  let v : ℕ → StrongDual ℝ M := fun j ↦ evalSum (b j)
  have hv_norm (j : ℕ) : ‖v j‖ ≤ 1 :=
    opNorm_tsum_smul_le_one hf_norm (hb_nonneg j) (hb_summ j) (hb_sum1 j)
  have hgeom_summ : Summable (fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) :=
    (summable_geometric_two' 1).congr fun j ↦ by simp [pow_succ', div_eq_mul_inv]
  have hsmul_le (i k : ℕ) : ‖((2 : ℝ)⁻¹ ^ (i + 1)) • v k‖ ≤ (2 : ℝ)⁻¹ ^ (i + 1) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (hv_norm k)
  have hv_summable : Summable (fun j : ℕ ↦ ((2 : ℝ)⁻¹ ^ (j + 1)) • v j) :=
    Summable.of_norm_bounded (g := fun j : ℕ ↦ (2 : ℝ)⁻¹ ^ (j + 1)) hgeom_summ fun j ↦ hsmul_le j j
  let g : StrongDual ℝ M := ∑' j : ℕ, ((2 : ℝ)⁻¹ ^ (j + 1)) • v j
  have hu_sum (j : ℕ) : u j = ∑ i ∈ Finset.range j, ((2 : ℝ)⁻¹ ^ (i + 1)) • v i := by
    induction j with
    | zero => simp [hu_zero]
    | succ j ih => rw [Finset.sum_range_succ, ← ih, hu_succ j]
  let w : ℕ → StrongDual ℝ M := fun j ↦ ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + 1)) • v (j + i)
  have hw_summable (j : ℕ) : Summable (fun i : ℕ ↦ ((2 : ℝ)⁻¹ ^ (i + 1)) • v (j + i)) :=
    Summable.of_norm_bounded (g := fun i : ℕ ↦ (2 : ℝ)⁻¹ ^ (i + 1)) hgeom_summ
      fun i ↦ hsmul_le i (j + i)
  have hw_zero : w 0 = g := by simp [w, g]
  have hw_succ (j : ℕ) : w j = (2 : ℝ)⁻¹ • v j + (2 : ℝ)⁻¹ • w (j + 1) := by
    dsimp [w]; rw [(hw_summable j).tsum_eq_zero_add, pow_one, Nat.add_zero,
      ← (hw_summable (j + 1)).tsum_const_smul (2 : ℝ)⁻¹]
    congr 2; ext i; rw [pow_succ', mul_smul, show j + (i + 1) = j + 1 + i by omega]
  have hg_split (j : ℕ) : g = u j + ((2 : ℝ)⁻¹ ^ j) • w j := by
    have hsplit := (hv_summable.sum_add_tsum_nat_add j).symm
    have htail : ∑' i : ℕ, ((2 : ℝ)⁻¹ ^ (i + j + 1)) • v (i + j) = ((2 : ℝ)⁻¹ ^ j) • w j := by
      dsimp [w]; rw [← (hw_summable j).tsum_const_smul ((2 : ℝ)⁻¹ ^ j)]
      congr 1; ext i
      rw [show i + j + 1 = j + (i + 1) by omega, Nat.add_comm i j, pow_add, mul_smul]
    dsimp [g]; rw [hsplit, hu_sum j, htail]
  have hw_weight (j : ℕ) : ∃ c : ℕ → ℝ, simonsWeight (N j) c ∧ w j = evalSum c :=
    simonsTailWeight_exists hf_norm hN_strict.monotone hb_nonneg hb_summ hb_sum1 hb_ltN
      hgeom_summ j
  have hsigma_le_g (j : ℕ) : sigma (u j) ((2 : ℝ)⁻¹ ^ j) (N j) ≤ ‖g‖ := by
    obtain ⟨c, hcW, hwc⟩ := hw_weight j
    exact (csInf_le (hsigma_bdd _ _ _) ⟨c, hcW, rfl⟩).trans_eq
      (by dsimp only; rw [← hwc, ← hg_split j])
  have hg_ge_theta : θ ≤ ‖g‖ := by
    refine le_trans (le_csInf (hsigma_ne _ _ _) ?_) (hsigma_le_g 0)
    rintro _ ⟨a, haW, rfl⟩; simpa [u, hu_zero, N, evalSum] using hf_lb a haW.1 haW.2.1 haW.2.2.1
  refine ⟨g, lt_of_lt_of_le hθ hg_ge_theta, fun y hy ↦ ?_⟩; by_contra! hge
  have hy_norm : ‖y‖ ≤ 1 := mem_closedBall_zero_iff.mp hy
  have hgy_eq : g y = ‖g‖ := le_antisymm (le_trans (le_abs_self _) (le_trans (g.le_opNorm y)
    (mul_le_of_le_one_right (norm_nonneg g) hy_norm))) hge
  have hstep_gap (j : ℕ) : w j y - w (j + 1) y < ((2 : ℝ)⁻¹ ^ (j + 6)) * θ := by
    have h2g : 2 * ‖g‖ =
        (u j + ((2 : ℝ)⁻¹ ^ j) • v j) y + (u j + ((2 : ℝ)⁻¹ ^ j) • w (j + 1)) y := by
      have hcomb : (2 : ℝ) • g =
          (u j + ((2 : ℝ)⁻¹ ^ j) • v j) + (u j + ((2 : ℝ)⁻¹ ^ j) • w (j + 1)) := by
        rw [hg_split j, hw_succ j, smul_add, smul_smul]; module
      simpa [hgy_eq] using congrArg (fun φ : StrongDual ℝ M ↦ φ y) hcomb
    have hv_part : (u j + ((2 : ℝ)⁻¹ ^ j) • v j) y < ‖g‖ + ((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ := by
      have h1 : (u j + ((2 : ℝ)⁻¹ ^ j) • v j) y ≤ ‖u j + ((2 : ℝ)⁻¹ ^ j) • v j‖ :=
        le_trans (le_abs_self _) (le_trans ((u j + ((2 : ℝ)⁻¹ ^ j) • v j).le_opNorm y)
          (mul_le_of_le_one_right (norm_nonneg _) hy_norm))
      linarith [hnext_est j (st j), hsigma_le_g j]
    have hw0_part : (u j + ((2 : ℝ)⁻¹ ^ j) • w j) y = ‖g‖ := by rw [← hg_split j, hgy_eq]
    have hsub : ((2 : ℝ)⁻¹ ^ j) * (w j y - w (j + 1) y) < ((2 : ℝ)⁻¹ ^ (2 * j + 6)) * θ := by
      simp only [add_apply, smul_apply, smul_eq_mul] at hw0_part h2g hv_part; linarith
    have hpow_eq : (2 : ℝ)⁻¹ ^ (2 * j + 6) = ((2 : ℝ)⁻¹ ^ j) * ((2 : ℝ)⁻¹ ^ (j + 6)) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow_eq, mul_assoc] at hsub; exact lt_of_mul_lt_mul_left hsub (by positivity)
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((hf_zero y).eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < θ / 4)))
  have hwL_le : w L y ≤ θ / 4 := by
    obtain ⟨c, hcW, hwc⟩ := hw_weight L
    have hsumm_c := summable_smul_strongDual hf_norm hcW.1 hcW.2.1
    have hsumm_lhs : Summable (fun n : ℕ ↦ c n * f n y) :=
      ((hsumm_c.hasSum.map (ContinuousLinearMap.apply ℝ ℝ y)
        (ContinuousLinearMap.apply ℝ ℝ y).continuous).summable).congr fun n ↦ by simp
    rw [hwc]; dsimp [evalSum]; rw [tsum_strongDual_apply hsumm_c]
    simp only [smul_apply, smul_eq_mul]
    refine (hsumm_lhs.tsum_le_tsum (fun n ↦ ?_) (hcW.2.1.mul_right (θ / 4))).trans_eq
      (by simp [tsum_mul_right, hcW.2.2.1])
    by_cases hn : n < N L
    · simp [hcW.2.2.2 n hn]
    · exact mul_le_mul_of_nonneg_left
        (hL n (le_trans (hN_strict.id_le L) (not_lt.mp hn))) (hcW.1 n)
  have htele : ‖g‖ - w L y ≤ θ / 4 := by
    have hsum_eq : ∑ j ∈ Finset.range L, (w j y - w (j + 1) y) = w 0 y - w L y :=
      Finset.sum_range_sub' (fun j ↦ w j y) L
    have hsum_lt : ∑ j ∈ Finset.range L, (w j y - w (j + 1) y) ≤
        ∑ j ∈ Finset.range L, ((2 : ℝ)⁻¹ ^ (j + 6)) * θ :=
      Finset.sum_le_sum fun j _ ↦ (hstep_gap j).le
    have hgeom_lt : ∑ j ∈ Finset.range L, ((2 : ℝ)⁻¹ ^ (j + 6)) * θ ≤ θ / 4 := by
      have hfactor : ∑ j ∈ Finset.range L, ((2 : ℝ)⁻¹ ^ (j + 6)) * θ =
          ((2 : ℝ)⁻¹ ^ 6 * θ) * ∑ j ∈ Finset.range L, (2 : ℝ)⁻¹ ^ j := by
        rw [Finset.mul_sum]; congr 1; ext j; rw [pow_add]; ring
      have hsum_le2 : ∑ j ∈ Finset.range L, (2 : ℝ)⁻¹ ^ j ≤ 2 := by
        have ht : ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j = 2 := by simpa [one_div] using tsum_geometric_two
        have h0 : ∑ j ∈ Finset.range L, (2 : ℝ)⁻¹ ^ j ≤ ∑' j : ℕ, (2 : ℝ)⁻¹ ^ j :=
          (summable_geometric_two.congr fun j ↦ by simp [one_div]).sum_le_tsum
            (Finset.range L) (fun j _ ↦ by positivity)
        linarith
      rw [hfactor]; nlinarith [show (0 : ℝ) < (2 : ℝ)⁻¹ ^ 6 * θ by positivity]
    rw [hw_zero, hgy_eq] at hsum_eq; linarith
  linarith

/-- If every nonempty closed convex subset of a Banach space `X` is approximatively norm-compact,
then `X` is reflexive. -/
private lemma surjective_inclusionInDoubleDual_of_forall_isApproxNormCompact [CompleteSpace X]
    (h : ∀ V ∈ NonemptyClosedConvexSets X, IsApproxTauCompact .norm V) :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) := by
  by_contra hnot
  obtain ⟨θ, x, f, hθ, hx_norm, hf_norm, hdiag, hzero⟩ :=
    TauCeti.exists_seq_dual_triangular_of_not_surjective_inclusionInDoubleDual hnot
  let M : Submodule ℝ X := (Submodule.span ℝ (range x)).topologicalClosure
  have hM_closed : IsClosed (M : Set X) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace M := hM_closed.completeSpace_coe
  have hxM (n : ℕ) : x n ∈ M :=
    Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self n))
  let fM : ℕ → StrongDual ℝ M := fun n ↦ (f n).comp M.subtypeL
  have hfM_norm (n : ℕ) : ‖fM n‖ ≤ 1 :=
    le_trans ((f n).opNorm_comp_le _)
      (le_trans (mul_le_of_le_one_left (norm_nonneg _) (hf_norm n)) M.norm_subtypeL_le)
  have hfM_zero (y : M) : Tendsto (fun n ↦ fM n y) atTop (𝓝 0) := by
    let N₀ : Submodule ℝ X :=
      { carrier := {z : X | Tendsto (fun n ↦ f n z) atTop (𝓝 0)}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by simpa using ha.add hb
        smul_mem' := fun c _ hz ↦ by simpa using hz.const_smul c }
    have hequi : Equicontinuous (fun n z ↦ f n z) :=
      ((NormedSpace.equicontinuous_tfae f).out 6 2).mp (⟨1, hf_norm⟩ : ∃ C : ℝ, ∀ n, ‖f n‖ ≤ C)
    have hspan_le : Submodule.span ℝ (range x) ≤ N₀ := by
      rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
      exact tendsto_const_nhds.congr'
        (eventually_atTop.2 ⟨j + 1, fun n hn ↦ (hzero n j (by omega)).symm⟩)
    exact (Submodule.topologicalClosure_minimal _ hspan_le
      (hequi.isClosed_setOfPred_tendsto continuous_const)) y.2
  have hfM_lb (a : ℕ → ℝ) (ha0 : ∀ n, 0 ≤ a n) (hasum : Summable a) (ha1 : ∑' n, a n = 1) :
      θ / 2 ≤ ‖∑' n, a n • fM n‖ := by
    have htail : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range K, a n) atTop (𝓝 1) := by
      simpa only [ha1] using hasum.hasSum.tendsto_sum_nat
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (htail.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    have hsumm : Summable (fun n ↦ a n • fM n) := summable_smul_strongDual hfM_norm ha0 hasum
    have hval : (∑' n, a n • fM n) ⟨x N, hxM N⟩ = (∑ n ∈ Finset.range (N + 1), a n) * θ := by
      rw [tsum_strongDual_apply hsumm, tsum_eq_sum (s := Finset.range (N + 1)) fun n hn ↦ ?_]
      · simp only [smul_apply, fM, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
          smul_eq_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun n hn ↦
          congrArg (a n * ·) (hdiag n N (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
      · simp [fM, hzero n N (Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hn)))]
    have hxN_norm : ‖(⟨x N, hxM N⟩ : M)‖ ≤ 1 := hx_norm N
    have h1 : (∑ n ∈ Finset.range (N + 1), a n) * θ ≤ ‖∑' n, a n • fM n‖ := by
      rw [← hval]
      exact le_trans (le_abs_self _) (le_trans ((∑' n, a n • fM n).le_opNorm _)
        ((mul_le_mul_of_nonneg_left hxN_norm (norm_nonneg _)).trans_eq (mul_one _)))
    have hsum_ge : 1 / 2 ≤ ∑ n ∈ Finset.range (N + 1), a n := (hN (N + 1) (Nat.le_succ N)).le
    nlinarith
  obtain ⟨gM, hgM_pos, hgM_strict⟩ :=
    exists_strongDual_not_attains_norm_of_triangular (half_pos hθ) hfM_norm hfM_zero hfM_lb
  obtain ⟨g, hg_comp, hg_norm⟩ := exists_extension_norm_eq M gM
  have hg_pos : 0 < ‖g‖ := hg_norm ▸ hgM_pos
  let V : Set X := {y : X | y ∈ (M : Set X) ∧ g y = ‖g‖}
  have hV_ne : V.Nonempty := by
    obtain ⟨z, hz⟩ := ContinuousLinearMap.exists_ne_zero (norm_ne_zero_iff.mp hgM_pos.ne')
    exact ⟨(‖g‖ / gM z) • (z : X), M.smul_mem _ z.2,
      by simp [map_smul, hg_comp z, div_mul_cancel₀ _ hz]⟩
  have hV_mem : V ∈ NonemptyClosedConvexSets X := by
    refine ⟨hV_ne, hM_closed.inter (isClosed_singleton.preimage g.continuous), ?_⟩
    rintro y₁ ⟨hy₁M, hy₁g⟩ y₂ ⟨hy₂M, hy₂g⟩ a b ha hb hab
    refine ⟨M.add_mem (M.smul_mem a hy₁M) (M.smul_mem b hy₂M), ?_⟩
    simp only [map_add, map_smul, smul_eq_mul, hy₁g, hy₂g]; linear_combination ‖g‖ * hab
  have hinf_V : infDist 0 V = 1 := by
    refine le_antisymm ?_ ((Metric.le_infDist hV_ne).mpr fun y hy ↦ ?_)
    · have hle_n (n : ℕ) : infDist 0 V ≤ 1 + 1 / ((n : ℝ) + 1) := by
        let r : ℝ := 1 + 1 / ((n : ℝ) + 1)
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have hr1 : 1 < r := by dsimp [r]; linarith
        have hlt : ‖gM‖ * r⁻¹ < ‖gM‖ := mul_lt_of_lt_one_right hgM_pos (inv_lt_one_of_one_lt₀ hr1)
        have hbdd_im : BddAbove ((fun w : M ↦ ‖gM w‖) '' Metric.ball (0 : M) 1) := by
          refine ⟨‖gM‖, ?_⟩
          rintro _ ⟨w, hw, rfl⟩
          exact (gM.le_opNorm w).trans
            (mul_le_of_le_one_right (norm_nonneg gM) (mem_ball_zero_iff.mp hw).le)
        rw [← gM.sSup_unit_ball_eq_norm] at hlt
        obtain ⟨_, ⟨w, hw_ball, rfl⟩, hw_gt⟩ :=
          (lt_csSup_iff hbdd_im ⟨‖gM (0 : M)‖, (0 : M), mem_ball_self zero_lt_one, rfl⟩).mp hlt
        have hw_pos : 0 < ‖gM w‖ := by
          have hnonneg : 0 ≤ sSup ((fun x : M ↦ ‖gM x‖) '' Metric.ball (0 : M) 1) * r⁻¹ :=
            mul_nonneg (gM.sSup_unit_ball_eq_norm ▸ norm_nonneg gM) (inv_nonneg.2 (by positivity))
          exact lt_of_le_of_lt hnonneg hw_gt
        have hw_ne : gM w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
        let y : X := (‖g‖ / gM w) • (w : X)
        have hyV : y ∈ V := ⟨M.smul_mem _ w.2,
          by simp [y, map_smul, hg_comp w, div_mul_cancel₀ _ hw_ne]⟩
        have hy_norm : ‖y‖ ≤ r := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hg_pos, ← Real.norm_eq_abs]
          change (‖g‖ / ‖gM w‖) * ‖w‖ ≤ r
          have h1 : (‖g‖ / ‖gM w‖) * ‖w‖ ≤ (‖g‖ / ‖gM w‖) * 1 :=
            mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hw_ball).le
              (div_nonneg hg_pos.le (norm_nonneg _))
          rw [gM.sSup_unit_ball_eq_norm] at hw_gt
          have hdiv_le : ‖g‖ / ‖gM w‖ ≤ r := by
            rw [div_le_iff₀ hw_pos, hg_norm, mul_comm]
            have hmul : ‖gM‖ < ‖gM w‖ * r := by
              have h0 := mul_lt_mul_of_pos_right hw_gt (by positivity : 0 < r)
              dsimp only at h0
              rwa [mul_assoc, inv_mul_cancel₀ (by positivity : r ≠ 0), mul_one] at h0
            exact hmul.le
          exact h1.trans (by simpa using hdiv_le)
        exact (Metric.infDist_le_dist_of_mem hyV).trans_eq (dist_zero_left y) |>.trans hy_norm
      exact ge_of_tendsto' (by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))) hle_n
    · rw [dist_zero_left]
      have h1 : ‖g‖ ≤ ‖g‖ * ‖y‖ :=
        le_trans (hy.2.symm.trans_le (le_abs_self _)) (g.le_opNorm y)
      exact le_of_mul_le_mul_left (by linarith) hg_pos
  choose v hvV hv_dist using fun n : ℕ ↦ by
    simpa only [dist_eq_norm] using (Metric.infDist_lt_iff hV_ne).mp
      (lt_add_of_pos_right (infDist 0 V) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
  have hv_lim : Tendsto (fun n ↦ ‖0 - v n‖) atTop (𝓝 (infDist 0 V)) := by
    have hup : Tendsto (fun n : ℕ ↦ infDist 0 V + 1 / ((n : ℝ) + 1)) atTop (𝓝 (infDist 0 V)) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun n ↦ by simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem (hvV n))
      (fun n ↦ (hv_dist n).le)
  obtain ⟨v₀, hv₀V, φ, hφ, hφ_lim⟩ := h V hV_mem 0 v hvV hv_lim
  have hv₀_norm : ‖v₀‖ = 1 := by
    have heq := tendsto_nhds_unique ((tendsto_const_nhds.sub hφ_lim).norm)
      (hv_lim.comp hφ.tendsto_atTop)
    simpa [hinf_V, dist_zero_left] using heq
  have hv₀_att : gM ⟨v₀, hv₀V.1⟩ = ‖gM‖ := by
    rw [← hg_comp ⟨v₀, hv₀V.1⟩, ← hg_norm, hv₀V.2]
  exact (hgM_strict ⟨v₀, hv₀V.1⟩ (by simp [hv₀_norm])).ne hv₀_att

end InternalHelpers

/-! ### Example 2.1: $L$-summand failing $\tau$-$\mathscr{F}_{cm}$-SACP -/

section Example21

variable (Y' : Type*) [NormedAddCommGroup Y'] [NormedSpace ℝ Y']

/-- Canonical $L$-projection of `WithLp 1 (Y' × ℝ)` onto its first summand `Y' × {0}`. -/
@[expose] noncomputable def l1ProdFstProj : WithLp 1 (Y' × ℝ) →L[ℝ] WithLp 1 (Y' × ℝ) :=
  ((WithLp.prodContinuousLinearEquiv 1 ℝ Y' ℝ).symm.toContinuousLinearMap).comp
    ((ContinuousLinearMap.inl ℝ Y' ℝ).comp
      ((ContinuousLinearMap.fst ℝ Y' ℝ).comp
        (WithLp.prodContinuousLinearEquiv 1 ℝ Y' ℝ).toContinuousLinearMap))

@[simp]
theorem l1ProdFstProj_apply (p : WithLp 1 (Y' × ℝ)) :
    l1ProdFstProj Y' p = (WithLp.equiv 1 (Y' × ℝ)).symm ((WithLp.equiv 1 (Y' × ℝ) p).1, 0) := rfl

/-- `l1ProdFstProj Y'` is an $L$-projection (`NormedSpace.IsLProjection`) on
`WithLp 1 (Y' × ℝ)`. -/
theorem isLProjection_l1ProdFstProj :
    NormedSpace.IsLProjection (WithLp 1 (Y' × ℝ)) (l1ProdFstProj Y') := by
  rw [NormedSpace.isLProjection_iff]; refine ⟨by ext p; simp, fun p ↦ ?_⟩
  rw [WithLp.prod_norm_eq_of_L1]
  have h1 : ‖l1ProdFstProj Y' p‖ = ‖(WithLp.equiv 1 (Y' × ℝ) p).1‖ := by
    rw [l1ProdFstProj_apply, WithLp.prod_norm_eq_of_L1]; simp
  have h2 : ‖(1 - l1ProdFstProj Y') p‖ = ‖(WithLp.equiv 1 (Y' × ℝ) p).2‖ := by
    have hsub : (1 - l1ProdFstProj Y') p =
        (WithLp.equiv 1 (Y' × ℝ)).symm (0, (WithLp.equiv 1 (Y' × ℝ) p).2) := by
      apply (WithLp.equiv 1 (Y' × ℝ)).injective; exact Prod.ext (by simp) (by simp)
    rw [hsub, WithLp.prod_norm_eq_of_L1]; simp
  change ‖p.fst‖ + ‖p.snd‖ = ‖l1ProdFstProj Y' p‖ + ‖(1 - l1ProdFstProj Y') p‖; rw [h1, h2]; rfl

/-- The range of `l1ProdFstProj Y'` is `{p | (WithLp.equiv 1 (Y' × ℝ) p).2 = 0}`. -/
theorem range_l1ProdFstProj :
    range (l1ProdFstProj Y') = {p : WithLp 1 (Y' × ℝ) | (WithLp.equiv 1 (Y' × ℝ) p).2 = 0} := by
  ext p; simp only [mem_range, l1ProdFstProj_apply, mem_ofPred_eq]
  refine ⟨by rintro ⟨q, rfl⟩; simp, fun hp ↦ ⟨p, ?_⟩⟩
  apply (WithLp.equiv 1 (Y' × ℝ)).injective; exact Prod.ext rfl hp.symm

variable {Y'}

/-- The range of any continuous linear $L$-projection on a real normed space is approximatively
$\tau$-compact for both the norm and weak topologies. -/
theorem isApproxTauCompact_range_of_isLProjection {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : E →L[ℝ] E} (hP : NormedSpace.IsLProjection E P)
    (mode : TopologyMode) : IsApproxTauCompact mode (range P) := by
  obtain ⟨hP_idem, hP_norm⟩ := NormedSpace.isLProjection_iff.mp hP
  intro x v hvV hlim
  have hPv (n : ℕ) : P (v n) = v n := by
    obtain ⟨w, hw⟩ := hvV n; rw [← hw]; exact congrArg (fun Q : E →L[ℝ] E ↦ Q w) hP_idem
  have hdist_eq (w : E) (hw : P w = w) : ‖x - w‖ = ‖P x - w‖ + ‖(1 - P) x‖ := by
    have hL : ‖x - w‖ = ‖P (x - w)‖ + ‖(1 - P) (x - w)‖ := hP_norm (x - w)
    have h1 : P (x - w) = P x - w := by rw [map_sub, hw]
    have h2 : (1 - P) (x - w) = (1 - P) x := by simp [map_sub, hw]
    rw [h1, h2] at hL; exact hL
  have hinf_eq : infDist x (range P) = ‖(1 - P) x‖ := by
    have hxP : P x ∈ range P := mem_range_self x
    have hdist_Px : dist x (P x) = ‖(1 - P) x‖ := by simp [dist_eq_norm]
    refine le_antisymm ((Metric.infDist_le_dist_of_mem hxP).trans_eq hdist_Px)
      ((Metric.le_infDist ⟨P x, hxP⟩).mpr ?_)
    rintro _ ⟨w, rfl⟩
    rw [dist_eq_norm, hdist_eq (P w) (congrArg (fun Q : E →L[ℝ] E ↦ Q w) hP_idem)]
    linarith [norm_nonneg (P x - P w)]
  have hnorm_zero : Tendsto (fun n ↦ ‖P x - v n‖) atTop (𝓝 0) := by
    have hsub := hlim.sub (tendsto_const_nhds (x := ‖(1 - P) x‖))
    have heq : (fun n ↦ ‖x - v n‖ - ‖(1 - P) x‖) = fun n ↦ ‖P x - v n‖ := by
      ext n; rw [hdist_eq (v n) (hPv n)]; ring
    rw [heq, hinf_eq, sub_self] at hsub; exact hsub
  exact ⟨P x, ⟨x, rfl⟩, id, strictMono_id, tendstoTau_of_tendsto_norm mode
    (tendsto_iff_norm_sub_tendsto_zero.mpr (hnorm_zero.congr fun n ↦ norm_sub_rev _ _))⟩

/-- **Example 2.1 (first part)**: in $X = Y' \oplus_{\ell_1} \mathbb{R}$, the
copy $V = Y' \times \{0\}$ is approximatively $\tau$-compact for both norm and weak topologies. -/
theorem isApproxTauCompact_l1ProdSlice (mode : TopologyMode) :
    IsApproxTauCompact mode {p : WithLp 1 (Y' × ℝ) | (WithLp.equiv 1 (Y' × ℝ) p).2 = 0} := by
  rw [← range_l1ProdFstProj Y']
  exact isApproxTauCompact_range_of_isLProjection (isLProjection_l1ProdFstProj Y') mode

/-- **Example 2.1 (second part)**: if $Y'$ admits a nonempty finite set $F_0$
and $f_0 \in \mathscr{F}_{cm}(F_0)$ with $\mathrm{Cent}_{Y'}^{f_0}(F_0) = \emptyset$ (as in
Veselý 1997, Theorem 2.4 for a renormed non-reflexive space), then lifting $F_0$ to
$V = Y' \times \{0\} \subseteq X = Y' \oplus_{\ell_1} \mathbb{R}$ gives $F \in \mathcal{F}(X)$
and $f \in \mathscr{F}_{cm}(F)$ with $\mathrm{Cent}_V^f(F) = \emptyset$, so
$(X, V, \mathcal{F}(X))$ does not have $\tau$-$\mathscr{F}_{cm}$-SACP. -/
theorem not_hasTauFSACP_l1ProdSlice_of_empty_restrictedCent
    {F₀ : Set Y'} (hF₀_ne : F₀.Nonempty) (hF₀_fin : F₀.Finite)
    {f₀ : BoundedNonnegFn F₀ → ℝ} (hf₀ : f₀ ∈ familyCm F₀)
    (hempty : restrictedCent univ f₀ hF₀_fin.isBounded = ∅) (mode : TopologyMode) :
    let X := WithLp 1 (Y' × ℝ)
    let V : Set X := {p : X | (WithLp.equiv 1 (Y' × ℝ) p).2 = 0}
    (∃ (F : Set X) (hF : IsBounded F) (f : BoundedNonnegFn F → ℝ),
      F ∈ NonemptyFiniteSets X ∧ F ⊆ V ∧ f ∈ familyCm F ∧ restrictedCent V f hF = ∅) ∧
      ¬ HasTauFSACP mode V (NonemptyFiniteSets X) familyCm := by
  dsimp only; let X := WithLp 1 (Y' × ℝ)
  let V : Set X := {p : X | (WithLp.equiv 1 (Y' × ℝ) p).2 = 0}
  let ι : Y' →ₗᵢ[ℝ] X :=
    { toLinearMap :=
        ((WithLp.prodContinuousLinearEquiv 1 ℝ Y' ℝ).symm.toLinearEquiv.toLinearMap).comp
          (LinearMap.inl ℝ Y' ℝ)
      norm_map' := fun y ↦ by rw [WithLp.prod_norm_eq_of_L1]; simp }
  let F : Set X := ι '' F₀
  have hF_ne : F.Nonempty := hF₀_ne.image ι; have hF_fin : F.Finite := hF₀_fin.image ι
  have hF_bdd : IsBounded F := hF_fin.isBounded
  have hFV : F ⊆ V := by rintro _ ⟨y, _, rfl⟩; simp [V, ι]
  let pullbackFn (φ : BoundedNonnegFn F) : BoundedNonnegFn F₀ :=
    { toFun := fun t ↦ φ ⟨ι t.1, mem_image_of_mem ι t.2⟩
      nonneg' := fun t ↦ φ.nonneg _
      bddAbove' := by
        obtain ⟨M, hM⟩ := φ.bddAbove; exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM (mem_range_self _)⟩ }
  let f : BoundedNonnegFn F → ℝ := fun φ ↦ f₀ (pullbackFn φ)
  have hf_cm : f ∈ familyCm F := by
    obtain ⟨hf₀0, hf₀_conv, hf₀_mon⟩ := hf₀
    refine ⟨fun φ ↦ hf₀0 _, fun φ₁ φ₂ a b ha hb hab ↦ ?_,
      fun φ₁ φ₂ hle ↦ hf₀_mon fun t ↦ hle ⟨ι t.1, mem_image_of_mem ι t.2⟩⟩
    have hlin : pullbackFn (BoundedNonnegFn.linComb a ha φ₁ b hb φ₂) =
        BoundedNonnegFn.linComb a ha (pullbackFn φ₁) b hb (pullbackFn φ₂) := by ext t; rfl
    simpa [f, hlin] using hf₀_conv ha hb hab
  have hgen_eq (y : Y') : genRadius f (ι y) hF_bdd = genRadius f₀ y hF₀_fin.isBounded := by
    rw [genRadius_def, genRadius_def]; dsimp [f]; congr 1; ext t
    simp only [pullbackFn, distProfile_apply, ← map_sub]; exact ι.norm_map (y - t.1)
  have hV_range : V = range ι := by
    ext p; simp only [V, ι, mem_ofPred_eq, mem_range]
    refine ⟨fun hp ↦ ⟨(WithLp.equiv 1 (Y' × ℝ) p).1, ?_⟩, fun ⟨y, hy⟩ ↦ by subst hy; simp⟩
    apply (WithLp.equiv 1 (Y' × ℝ)).injective; exact Prod.ext rfl hp.symm
  have hrad_eq : restrictedRad V f hF_bdd = restrictedRad univ f₀ hF₀_fin.isBounded := by
    have himg_eq : (fun x : X ↦ genRadius f x hF_bdd) '' V =
        (fun y : Y' ↦ genRadius f₀ y hF₀_fin.isBounded) '' univ := by
      ext r; simp only [hV_range, mem_image, mem_range, mem_univ, true_and]
      exact ⟨by rintro ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨y, (hgen_eq y).symm⟩,
        by rintro ⟨y, rfl⟩; exact ⟨ι y, ⟨y, rfl⟩, hgen_eq y⟩⟩
    rw [restrictedRad_def, restrictedRad_def, himg_eq]
  have hcent_empty : restrictedCent V f hF_bdd = ∅ := by
    ext p; simp only [mem_empty_iff_false, iff_false]; rintro ⟨hpV, hprad⟩
    rw [hV_range] at hpV; obtain ⟨y, rfl⟩ := hpV; rw [hgen_eq, hrad_eq] at hprad
    have hy_mem : y ∈ restrictedCent univ f₀ hF₀_fin.isBounded := ⟨mem_univ y, hprad⟩
    rw [hempty] at hy_mem; exact hy_mem
  refine ⟨⟨F, hF_bdd, f, ⟨hF_ne, hF_fin⟩, hFV, hf_cm, hcent_empty⟩, fun hsacp ↦ ?_⟩
  obtain ⟨v₀, hv₀⟩ := hsacp.nonempty_restrictedCent ⟨0, by simp⟩
    ⟨hF_ne, hF_fin⟩ hF_ne hF_bdd hf_cm hf_cm
  rw [hcent_empty] at hv₀; exact hv₀

end Example21

/-! ### Theorem 2.2: Property-$(P_1)$ and $\tau$-compact centers -/

section Theorem22

private lemma isCompact_union_range_of_nhds_add {T : Type*} [AddCommGroup T]
    [TopologicalSpace T] [IsTopologicalAddGroup T] {K : Set T} (hK : IsCompact K)
    {u : ℕ → T} (hcap : ∀ U₀ : Set T, U₀ ∈ 𝓝 (0 : T) → ∀ᶠ n in atTop, u n ∈ K + U₀) :
    IsCompact (K ∪ range u) := by
  rw [isCompact_iff_finite_subcover]; intro ι U hU hcov
  obtain ⟨s₁, hs₁⟩ := (isCompact_iff_finite_subcover.mp hK) U hU (subset_union_left.trans hcov)
  let O : Set T := ⋃ i ∈ s₁, U i
  have hex_nhd (y : T) (hy : y ∈ K) :
      ∃ A B : Set T, IsOpen A ∧ IsOpen B ∧ y ∈ A ∧ (0 : T) ∈ B ∧ A + B ⊆ O := by
    have hy0 : y + (0 : T) ∈ O := by simpa using (show y ∈ O from hs₁ hy)
    obtain ⟨A, B, hA, hB, hyA, h0B, hAB⟩ :=
      isOpen_prod_iff.mp ((isOpen_biUnion fun i _ ↦ hU i).preimage continuous_add) y 0 hy0
    exact ⟨A, B, hA, hB, hyA, h0B, by rintro _ ⟨a, ha, b, hb, rfl⟩; exact hAB (mk_mem_prod ha hb)⟩
  choose A B hA hB hyA h0B hAB using fun y : K ↦ hex_nhd y.1 y.2
  obtain ⟨sK, hsK⟩ := (isCompact_iff_finite_subcover.mp hK) A hA fun z hz ↦
    mem_iUnion.mpr ⟨⟨z, hz⟩, hyA ⟨z, hz⟩⟩
  let U₀ : Set T := ⋂ y ∈ sK, B y
  have hKU₀ : K + U₀ ⊆ O := by
    rintro _ ⟨z, hz, w, hw, rfl⟩
    obtain ⟨y, hysK, hzA⟩ := mem_iUnion₂.mp (hsK hz)
    exact hAB y (add_mem_add hzA (mem_iInter₂.mp hw y hysK))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hcap U₀
    ((isOpen_biInter_finset fun y _ ↦ hB y).mem_nhds
      (mem_iInter.mpr fun y ↦ mem_iInter.mpr fun _ ↦ h0B y)))
  choose idx hidx using fun n : ℕ ↦ mem_iUnion.mp (hcov (Or.inr (mem_range_self n)))
  classical
  let t : Finset ι := s₁ ∪ (Finset.range N).image idx
  refine ⟨t, ?_⟩
  rintro z (hzK | ⟨n, rfl⟩)
  · obtain ⟨i, his₁, hzi⟩ := mem_iUnion₂.mp (hs₁ hzK)
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ his₁, hzi⟩
  · by_cases hn : n < N
    · exact mem_iUnion₂.mpr ⟨idx n,
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)), hidx n⟩
    · obtain ⟨i, his₁, hzi⟩ := mem_iUnion₂.mp (hKU₀ (hN n (not_lt.mp hn)))
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ his₁, hzi⟩

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma isCompactTau_union_range_of_eventually_add {mode : TopologyMode}
    {K : Set X} (hK : IsCompactTau mode K) {v : ℕ → X}
    (hcap : ∀ W : Set X, IsNhdsTau mode 0 W →
      ∀ᶠ n in atTop, v n ∈ {z : X | ∃ p ∈ K, ∃ w ∈ W, z = p + w}) :
    IsCompactTau mode (K ∪ range v) := by
  cases mode
  · rw [isCompactTau_norm_iff] at hK ⊢
    exact isCompact_union_range_of_nhds_add hK fun U₀ hU₀ ↦
      (hcap U₀ hU₀).mono fun n ⟨p, hpK, w, hw, hrew⟩ ↦ ⟨p, hpK, w, hw, hrew.symm⟩
  · rw [isCompactTau_weak_iff] at hK ⊢; rw [image_union, ← range_comp]
    refine isCompact_union_range_of_nhds_add hK fun U₀ hU₀ ↦ ?_
    have hW : IsNhdsTau .weak 0 ((toWeakSpace ℝ X) ⁻¹' U₀) := by
      rw [isNhdsTau_weak_iff, (toWeakSpace ℝ X).surjective.image_preimage]; exact hU₀
    refine (hcap _ hW).mono fun n ⟨p, hpK, w, hw, hrew⟩ ↦
      ⟨toWeakSpace ℝ X p, mem_image_of_mem _ hpK, toWeakSpace ℝ X w, hw, ?_⟩
    change (toWeakSpace ℝ X) p + (toWeakSpace ℝ X) w = (toWeakSpace ℝ X) (v n); rw [hrew, map_add]

/-- **Theorem 2.2**: for a `mode`-closed nonempty subset $V \subseteq X$ and
$\mathcal{A} \subseteq \mathcal{F}(X)$, $(X, V, \mathcal{A})$ has
$\tau$-$\mathscr{F}_{cm}$-SACP if and only if $(X, V, \mathcal{A})$ has
$\tau$-$\mathscr{F}_{cm}$-property-$(P_1)$ and $\mathrm{Cent}_V^f(F)$ is $\tau$-compact for
all $F \in \mathcal{A}$ and $f \in \mathscr{F}_{cm}(F)$. -/
theorem hasTauFSACP_iff_hasTauFPropertyP1_and_isCompactTau_restrictedCent
    {mode : TopologyMode} {V : Set X} (hV_closed : IsClosedTau mode V) (hV : V.Nonempty)
    {𝒜 : Set (Set X)} (h𝒜 : 𝒜 ⊆ NonemptyFiniteSets X) :
    HasTauFSACP mode V 𝒜 familyCm ↔ HasTauFPropertyP1 mode V 𝒜 familyCm ∧
      ∀ F ∈ 𝒜, ∀ hF : IsBounded F, ∀ f ∈ familyCm F, IsCompactTau mode (restrictedCent V f hF) := by
  refine ⟨fun hsacp ↦ ⟨fun F hF𝒜 hF f hf ↦ ?_, fun F hF𝒜 hF f hf ↦ ?_⟩, ?_⟩
  · obtain ⟨hF_ne, _⟩ := h𝒜 hF𝒜
    refine ⟨hsacp.nonempty_restrictedCent hV hF𝒜 hF_ne hF hf hf, fun W hW ↦ ?_⟩
    by_contra! hno
    choose v hv_approx hv_not using fun n : ℕ ↦
      not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity))
    have hvV (n : ℕ) : v n ∈ V := (hv_approx n).1
    have hlim : Tendsto (fun n ↦ genRadius f (v n) hF) atTop (𝓝 (restrictedRad V f hF)) := by
      have hup : Tendsto (fun n : ℕ ↦ restrictedRad V f hF + 1 / ((n : ℝ) + 1)) atTop
          (𝓝 (restrictedRad V f hF)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n ↦ restrictedRad_le_genRadius hf.1 hF (hvV n)) (fun n ↦ (hv_approx n).2)
    obtain ⟨v₀, hv₀V, φ, hφ, hφ_lim⟩ := hsacp F hF𝒜 hF f hf v hvV hlim
    have hv₀_cent : v₀ ∈ restrictedCent V f hF := ⟨hv₀V, le_antisymm
      (genRadius_le_liminf_of_tendstoTau mode hF_ne hf hF hφ_lim (hlim.comp hφ.tendsto_atTop))
      (restrictedRad_le_genRadius hf.1 hF hv₀V)⟩
    have hev_W : ∀ᶠ k in atTop, v (φ k) - v₀ ∈ W := by
      cases mode
      · rw [tendstoTau_norm_iff] at hφ_lim; rw [isNhdsTau_norm_iff] at hW
        exact (by simpa using hφ_lim.sub (tendsto_const_nhds (x := v₀)) :
          Tendsto (fun k ↦ v (φ k) - v₀) atTop (𝓝 0)).eventually hW
      · rw [tendstoTau_weak_iff] at hφ_lim; rw [isNhdsTau_weak_iff] at hW
        exact ((by simpa only [map_sub, sub_self] using
          hφ_lim.sub (tendsto_const_nhds (x := toWeakSpace ℝ X v₀)) :
            Tendsto (fun k ↦ toWeakSpace ℝ X ((v ∘ φ) k - v₀)) atTop (𝓝 0)).eventually hW).mono
          fun k hk ↦ (toWeakSpace ℝ X).injective.mem_set_image.mp hk
    obtain ⟨k, hk⟩ := hev_W.exists; exact hv_not (φ k) ⟨v₀, hv₀_cent, v (φ k) - v₀, hk, by abel⟩
  · obtain ⟨hF_ne, _⟩ := h𝒜 hF𝒜
    have hseq (u : ℕ → X) (hu : ∀ n, u n ∈ restrictedCent V f hF) :
        ∃ v₀ ∈ restrictedCent V f hF, ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoTau mode (u ∘ φ) v₀ := by
      have hlim : Tendsto (fun n ↦ genRadius f (u n) hF) atTop (𝓝 (restrictedRad V f hF)) :=
        tendsto_const_nhds.congr fun n ↦ (hu n).2.symm
      obtain ⟨v₀, hv₀V, φ, hφ, hφ_lim⟩ := hsacp F hF𝒜 hF f hf u (fun n ↦ (hu n).1) hlim
      exact ⟨v₀, ⟨hv₀V, le_antisymm
        (genRadius_le_liminf_of_tendstoTau mode hF_ne hf hF hφ_lim (hlim.comp hφ.tendsto_atTop))
        (restrictedRad_le_genRadius hf.1 hF hv₀V)⟩, φ, hφ, hφ_lim⟩
    cases mode
    · rw [isCompactTau_norm_iff]; refine IsSeqCompact.isCompact fun u hu ↦ ?_
      obtain ⟨v₀, hv₀, φ, hφ, hφ_lim⟩ := hseq u hu
      exact ⟨v₀, hv₀, φ, hφ, tendstoTau_norm_iff.mp hφ_lim⟩
    · rw [isCompactTau_weak_iff]
      refine TauCeti.isCompact_toWeakSpace_iff_isSeqCompact.mpr fun w hw ↦ ?_
      choose u hu hw_eq using hw; obtain ⟨v₀, hv₀, φ, hφ, hφ_lim⟩ := hseq u hu
      refine ⟨toWeakSpace ℝ X v₀, mem_image_of_mem _ hv₀, φ, hφ, ?_⟩
      have heq : w ∘ φ = fun k ↦ toWeakSpace ℝ X (u (φ k)) := by ext k; exact (hw_eq (φ k)).symm
      rw [heq]; exact tendstoTau_weak_iff.mp hφ_lim
  · rintro ⟨hP1, hcomp⟩ F hF𝒜 hF f hf v hvV hlim
    have hcap : ∀ W : Set X, IsNhdsTau mode 0 W →
        ∀ᶠ n in atTop, v n ∈ {z : X | ∃ p ∈ restrictedCent V f hF, ∃ w ∈ W, z = p + w} := by
      intro W hW; obtain ⟨δ, hδ, hδ_sub⟩ := (hP1 F hF𝒜 hF f hf).2 W hW
      exact (hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))).mono fun n hn ↦
        hδ_sub ⟨hvV n, hn.le⟩
    obtain ⟨w, _, φ, hφ, hφ_lim⟩ := isCompactTau_hasSubseqTau
      (isCompactTau_union_range_of_eventually_add (hcomp F hF𝒜 hF f hf) hcap)
      fun n ↦ Or.inr (mem_range_self n)
    exact ⟨w, mem_of_isClosedTau_of_tendstoTau hV_closed (fun k ↦ hvV (φ k)) hφ_lim, φ, hφ, hφ_lim⟩

end Theorem22

/-! ### Theorem 2.3, Corollary 2.4, and Corollary 2.5 -/

section ReflexiveAndBochner

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Theorem 2.3**: if `X` is reflexive, then for every $V \in \mathcal{CC}(X)$,
the triplet $(X, V, \mathcal{CB}(X))$ has weak-$\mathscr{F}_{cmc}$-SACP. -/
theorem hasTauFSACP_weak_of_surjective_inclusionInDoubleDual
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    {V : Set X} (hV : V ∈ NonemptyClosedConvexSets X) :
    HasTauFSACP .weak V (NonemptyClosedBoundedSets X) familyCmc := by
  intro F hF𝒞ℬ hF f hf v hvV hlim
  obtain ⟨_, hV_closed, hV_conv⟩ := hV
  obtain ⟨C, _, hC⟩ := exists_norm_le_of_tendsto_genRadius_of_isCoerciveFn hF𝒞ℬ.1 hF hf.2.2.2 hlim
  obtain ⟨w, _, φ, hφ, hφ_lim⟩ := isCompactTau_hasSubseqTau
    (isCompactTau_weak_iff.mpr (TauCeti.isCompact_toWeakSpace_closedBall hrefl (0 : X) C))
    fun n ↦ mem_closedBall_zero_iff.mpr (hC n)
  exact ⟨w, mem_of_isClosedTau_of_tendstoTau
    (isClosedTau_of_isClosed_of_convex .weak hV_closed hV_conv) (fun k ↦ hvV (φ k)) hφ_lim,
    φ, hφ, hφ_lim⟩

/-- **Corollary 2.4**: if $C \subseteq X$ is weakly compact, then
$(X, C, \mathcal{CB}(X))$ has weak-$\mathscr{F}_{cmc}$-SACP. -/
theorem hasTauFSACP_weak_of_isCompactTau_weak {C : Set X} (hC : IsCompactTau .weak C) :
    HasTauFSACP .weak C (NonemptyClosedBoundedSets X) familyCmc :=
  fun _ _ _ _ _ _ hvC _ ↦ isCompactTau_hasSubseqTau hC hvC

end ReflexiveAndBochner

section BochnerLp

open MeasureTheory

variable {X : Type*} [NormedAddCommGroup X] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} {p : ℝ≥0∞}

/-- **Corollary 2.5 (via Diestel 1977, Theorem 2; Ülger 1991)**: on a finite measure space
$(\Omega, \Sigma, \mu)$, for any Banach space $X$, $1 \le p < \infty$, and weakly compact convex
subset $C \subseteq X$, the Bochner–Lebesgue subset $L_p(\Sigma, C)$ is weakly compact in
$L_p(\Sigma, X)$ (`isCompactTau_weak_bochnerLpSubset`), and therefore
$(L_p(\Sigma, X), L_p(\Sigma, C), \mathcal{CB}(L_p(\Sigma, X)))$ has
weak-$\mathscr{F}_{cmc}$-SACP. -/
theorem hasTauFSACP_weak_bochnerLpSubset_of_isCompactTau [CompleteSpace X] [NormedSpace ℝ X]
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) [IsFiniteMeasure μ]
    {C : Set X} (hC_comp : IsCompactTau .weak C) (hC_conv : Convex ℝ C) :
    HasTauFSACP .weak (bochnerLpSubset μ p C) (NonemptyClosedBoundedSets (Lp X p μ)) familyCmc :=
  hasTauFSACP_weak_of_isCompactTau_weak (isCompactTau_weak_bochnerLpSubset hp hC_comp hC_conv)

/-- **Corollary 2.5 (reflexive $L_p(\Sigma, X)$ case)**: when $L_p(\Sigma, X)$ is reflexive,
$\mu$ is finite, $1 \le p$, and $C \subseteq X$ is nonempty, closed, and convex,
$(L_p(\Sigma, X), L_p(\Sigma, C), \mathcal{CB}(L_p(\Sigma, X)))$ unconditionally has
weak-$\mathscr{F}_{cmc}$-SACP. -/
theorem hasTauFSACP_weak_bochnerLpSubset_of_surjective_inclusionInDoubleDual [NormedSpace ℝ X]
    [Fact (1 ≤ p)] [IsFiniteMeasure μ]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ (Lp X p μ)))
    {C : Set X} (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) :
    HasTauFSACP .weak (bochnerLpSubset μ p C) (NonemptyClosedBoundedSets (Lp X p μ)) familyCmc :=
  hasTauFSACP_weak_of_surjective_inclusionInDoubleDual hrefl
    (mem_nonemptyClosedConvexSets_bochnerLpSubset hC_ne hC_closed hC_conv)

end BochnerLp

/-! ### Theorem 2.6, Remark 2.7, Proposition 2.8, and Theorem 2.9 -/

section ReflexiveKadecKleeAndDual

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Theorem 2.6**: for a Banach space `X`, `X` is reflexive and has the
Kadec–Klee property if and only if for every $V \in \mathcal{CC}(X)$, the triplet
$(X, V, \mathcal{F}(X))$ has norm-$\mathscr{F}_{cwmc}$-SACP. -/
theorem surjective_inclusionInDoubleDual_and_hasKadecKlee_iff_hasTauFSACP_norm
    [CompleteSpace X] :
    (Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X) ∧ NormedSpace.HasKadecKlee ℝ X) ↔
      ∀ V ∈ NonemptyClosedConvexSets X, HasTauFSACP .norm V (NonemptyFiniteSets X) familyCwmc := by
  refine ⟨?_, fun hb ↦ ?_⟩
  · rintro ⟨hrefl, hKK⟩ V hV F hF_mem hF f hf v hvV hlim
    obtain ⟨v₀, hv₀V, φ, hφ, hφ_weak⟩ :=
      hasTauFSACP_weak_of_surjective_inclusionInDoubleDual hrefl hV F
        (nonemptyFiniteSets_subset_nonemptyClosedBoundedSets hF_mem) hF f
        (familyCwmc_subset_familyCmc hf) v hvV hlim
    exact exists_tendsto_norm_subseq_of_tendstoTau_weak_of_hasKadecKlee
      hF_mem.1 hF_mem.2 hF (familyCwmc_subset_familyCwm hf) hlim hv₀V hφ hφ_weak
  · have happrox : ∀ V ∈ NonemptyClosedConvexSets X, IsApproxTauCompact .norm V := by
      intro V hV; refine isApproxTauCompact_norm_of_hasTauFSACP_singleton (hb V hV) fun x ↦ ?_
      refine ⟨fun φ ↦ φ.nonneg _, fun φ₁ φ₂ a b ha hb _ ↦ by simp,
        ⟨fun φ₁ φ₂ hle ↦ hle ⟨x, mem_singleton x⟩, fun φ₁ φ₂ hlt ↦ hlt ⟨x, mem_singleton x⟩⟩,
        fun R ↦ ⟨R, fun φ hφ ↦ ?_⟩⟩
      have heq : φ.supNorm = φ ⟨x, mem_singleton x⟩ := le_antisymm
        ((BoundedNonnegFn.supNorm_le_iff (singleton_nonempty x) φ).mpr
          fun ⟨y, hy⟩ ↦ by rcases mem_singleton_iff.mp hy with rfl; exact le_rfl)
        (φ.apply_le_supNorm _)
      linarith
    exact ⟨surjective_inclusionInDoubleDual_of_forall_isApproxNormCompact happrox,
      hasKadecKlee_of_forall_isApproxNormCompact happrox⟩

/-- **Remark 2.7**: if a reflexive Banach space `X` does not have the Kadec–Klee property, then
there exists $V \in \mathcal{CC}(X)$ such that $(X, V, \mathcal{F}(X))$ has
weak-$\mathscr{F}_{cwmc}$-SACP but does not have norm-$\mathscr{F}_{cwmc}$-SACP. -/
theorem exists_mem_nonemptyClosedConvexSets_hasTauFSACP_weak_and_not_norm [CompleteSpace X]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ X))
    (hnotKK : ¬ NormedSpace.HasKadecKlee ℝ X) :
    ∃ V ∈ NonemptyClosedConvexSets X, HasTauFSACP .weak V (NonemptyFiniteSets X) familyCwmc ∧
      ¬ HasTauFSACP .norm V (NonemptyFiniteSets X) familyCwmc := by
  have hnot_all : ¬ ∀ V ∈ NonemptyClosedConvexSets X,
      HasTauFSACP .norm V (NonemptyFiniteSets X) familyCwmc := fun hall ↦
    hnotKK (surjective_inclusionInDoubleDual_and_hasKadecKlee_iff_hasTauFSACP_norm.mpr hall).2
  push Not at hnot_all; obtain ⟨V, hV, hnot_norm⟩ := hnot_all
  exact ⟨V, hV, ((hasTauFSACP_weak_of_surjective_inclusionInDoubleDual hrefl hV).mono_sets
    nonemptyFiniteSets_subset_nonemptyClosedBoundedSets).mono_family
    fun _ ↦ familyCwmc_subset_familyCmc, hnot_norm⟩

/-- **Proposition 2.8**: for a Banach space `X`, `X` has the Kadec–Klee property if and only if
for every $V \in \mathcal{CC}(X)$, weak-$\mathscr{F}_{cwm}$-SACP for $(X, V, \mathcal{F}(X))$
implies norm-$\mathscr{F}_{cwm}$-SACP for $(X, V, \mathcal{F}(X))$. -/
theorem hasKadecKlee_iff_weak_imp_norm_hasTauFSACP [CompleteSpace X] :
    NormedSpace.HasKadecKlee ℝ X ↔ ∀ V ∈ NonemptyClosedConvexSets X,
      HasTauFSACP .weak V (NonemptyFiniteSets X) familyCwm →
        HasTauFSACP .norm V (NonemptyFiniteSets X) familyCwm := by
  refine ⟨fun hKK V _ hw F hF_mem hF f hf v hvV hlim ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨v₀, hv₀V, φ, hφ, hφ_weak⟩ := hw F hF_mem hF f hf v hvV hlim
    exact exists_tendsto_norm_subseq_of_tendstoTau_weak_of_hasKadecKlee
      hF_mem.1 hF_mem.2 hF hf hlim hv₀V hφ hφ_weak
  · refine hasKadecKlee_of_unitSphere_hyperplane_approxCompact
      fun x' φ v hx'_norm _ hφx' hv_norm_le hφv hv_weak ↦ ?_
    let Δ : Set (ℕ → ℝ) := {c : ℕ → ℝ | (∀ k, 0 ≤ c k) ∧ ∀ N : ℕ, ∑ k ∈ Finset.range N, c k ≤ 1}
    have hΔ_compact : IsCompact Δ := by
      have hsub : Δ ⊆ univ.pi fun _ : ℕ ↦ Icc (0 : ℝ) 1 := fun c ⟨hc0, hcsum⟩ k _ ↦
        ⟨hc0 k, le_trans (Finset.single_le_sum (fun j _ ↦ hc0 j)
          (Finset.mem_range.mpr (Nat.lt_succ_self k))) (hcsum (k + 1))⟩
      have hsum_cont (N : ℕ) : Continuous (fun c : ℕ → ℝ ↦ ∑ k ∈ Finset.range N, c k) := by
        induction N with
        | zero => simp [continuous_const]
        | succ N ih => simp only [Finset.sum_range_succ]; exact ih.add (continuous_apply N)
      have hclosed : IsClosed Δ := by
        rw [show Δ = (⋂ k : ℕ, {c : ℕ → ℝ | 0 ≤ c k}) ∩
            (⋂ N : ℕ, {c : ℕ → ℝ | ∑ k ∈ Finset.range N, c k ≤ 1}) by ext c; simp [Δ]]
        exact (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)).inter
          (isClosed_iInter fun N ↦ isClosed_le (hsum_cont N) continuous_const)
      exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
    have hΔ_conv : Convex ℝ Δ := by
      rintro c₁ ⟨hc₁0, hc₁s⟩ c₂ ⟨hc₂0, hc₂s⟩ a b ha hb hab
      refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (hc₁0 k)) (mul_nonneg hb (hc₂0 k)), fun N ↦ ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [hc₁s N, hc₂s N]
    have hΔ_summ {c : ℕ → ℝ} (hc : c ∈ Δ) : Summable c ∧ ∑' k, c k ≤ 1 :=
      ⟨summable_of_sum_range_le hc.1 hc.2, Real.tsum_le_of_sum_range_le hc.1 hc.2⟩
    have hΨ_summ {c : ℕ → ℝ} (hc : c ∈ Δ) : Summable (fun k ↦ c k • (v k - x')) := by
      refine Summable.of_norm_bounded (g := fun k ↦ 3 * c k) ((hΔ_summ hc).1.mul_left 3) fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (hc.1 k)]
      have hvkx : ‖v k - x'‖ ≤ 3 :=
        (norm_sub_le _ _).trans ((add_le_add (hv_norm_le k) hx'_norm.le).trans_eq (by norm_num))
      nlinarith [hc.1 k]
    let Ψ : (ℕ → ℝ) → X := fun c ↦ x' + ∑' k : ℕ, c k • (v k - x')
    let V : Set X := Ψ '' Δ
    have hΨ_cont_weak : ContinuousOn (fun c ↦ toWeakSpace ℝ X (Ψ c)) Δ := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine WeakBilin.continuous_of_continuous_eval_re (topDualPairing ℝ X).flip fun f ↦ ?_
      rw [continuous_iff_continuousAt]; rintro ⟨c₀, hc₀⟩
      refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
      have hf_lim : Tendsto (fun k ↦ f (v k) - f x') atTop (𝓝 0) := by
        have hev : Tendsto (fun k ↦ f (v k)) atTop (𝓝 (f x')) :=
          ((WeakBilin.eval_continuous (topDualPairing ℝ X).flip f).tendsto _).comp hv_weak
        simpa using hev.sub (tendsto_const_nhds (x := f x'))
      obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hf_lim (ε / 4) (by positivity))
      let finPart : Δ → ℝ := fun c ↦ ∑ k ∈ Finset.range M, c.1 k * (f (v k) - f x')
      have hfin_cont : Continuous finPart := by
        have haux (K : ℕ) :
            Continuous (fun c : Δ ↦ ∑ k ∈ Finset.range K, c.1 k * (f (v k) - f x')) := by
          induction K with
          | zero => simp [continuous_const]
          | succ K ih =>
            simp only [Finset.sum_range_succ]
            exact ih.add (((continuous_apply K).comp continuous_subtype_val).mul continuous_const)
        exact haux M
      have hf_summ {d : ℕ → ℝ} (hd : d ∈ Δ) : Summable (fun k : ℕ ↦ d k * (f (v k) - f x')) := by
        simpa [Function.comp_def, map_smul, map_sub, smul_eq_mul] using
          ((hΨ_summ hd).hasSum.map f f.continuous).summable
      have htail_bound (d : ℕ → ℝ) (hd : d ∈ Δ) :
          |∑' k : ℕ, d (k + M) * (f (v (k + M)) - f x')| ≤ ε / 4 := by
        have hsumm_d := (summable_nat_add_iff M).mpr (hf_summ hd)
        have h1 : ‖∑' k : ℕ, d (k + M) * (f (v (k + M)) - f x')‖ ≤
            ∑' k : ℕ, d (k + M) * (ε / 4) := by
          refine (norm_tsum_le_tsum_norm hsumm_d.norm).trans
            (hsumm_d.norm.tsum_le_tsum (fun k ↦ ?_)
              (((summable_nat_add_iff M).mpr (hΔ_summ hd).1).mul_right _))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hd.1 _)]
          have hkM := hM (k + M) (Nat.le_add_left M k)
          rw [dist_zero_right, Real.norm_eq_abs] at hkM
          exact mul_le_mul_of_nonneg_left hkM.le (hd.1 _)
        have hle1 : ∑' k : ℕ, d (k + M) ≤ 1 := by
          linarith [(hΔ_summ hd).1.sum_add_tsum_nat_add M,
            (Finset.sum_nonneg fun k (_ : k ∈ Finset.range M) ↦ hd.1 k), (hΔ_summ hd).2]
        rw [Real.norm_eq_abs, tsum_mul_right] at h1; nlinarith
      have heval (d : ℕ → ℝ) (hd : d ∈ Δ) :
          f (Ψ d) = f x' + finPart ⟨d, hd⟩ + ∑' k : ℕ, d (k + M) * (f (v (k + M)) - f x') := by
        simp only [Ψ, map_add, f.map_tsum (hΨ_summ hd), map_smul, map_sub, smul_eq_mul, finPart]
        rw [← (hf_summ hd).sum_add_tsum_nat_add M, add_assoc]
      refine (Metric.tendsto_nhds.mp hfin_cont.continuousAt.tendsto (ε / 4) (by positivity)).mono
        fun ⟨c, hc⟩ hfin_lt ↦ ?_
      change dist (f (Ψ c)) (f (Ψ c₀)) < ε; rw [Real.dist_eq] at hfin_lt ⊢
      rw [heval c hc, heval c₀ hc₀]
      set T1 := ∑' k, c (k + M) * (f (v (k + M)) - f x')
      set T2 := ∑' k, c₀ (k + M) * (f (v (k + M)) - f x')
      have habs_tri : |(finPart ⟨c, hc⟩ - finPart ⟨c₀, hc₀⟩) + T1 - T2| ≤
          |finPart ⟨c, hc⟩ - finPart ⟨c₀, hc₀⟩| + |T1| + |T2| :=
        (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      rw [show (f x' + finPart ⟨c, hc⟩ + T1) - (f x' + finPart ⟨c₀, hc₀⟩ + T2) =
        (finPart ⟨c, hc⟩ - finPart ⟨c₀, hc₀⟩) + T1 - T2 by ring]
      linarith [hfin_lt.le, htail_bound c hc, htail_bound c₀ hc₀]
    have hV_weak_comp : IsCompact (toWeakSpace ℝ X '' V) := by
      simpa only [V, image_image] using hΔ_compact.image_of_continuousOn hΨ_cont_weak
    have hV_closed : IsClosed V := by
      rw [← preimage_image_eq V (toWeakSpace ℝ X).injective]
      exact hV_weak_comp.isClosed.preimage (toWeakSpaceCLM ℝ X).continuous
    have hV_conv : Convex ℝ V := by
      rintro _ ⟨c₁, hc₁, rfl⟩ _ ⟨c₂, hc₂, rfl⟩ a b ha hb hab
      refine ⟨a • c₁ + b • c₂, hΔ_conv hc₁ hc₂ ha hb hab, ?_⟩
      simp only [Ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]
      rw [((hΨ_summ hc₁).const_smul a).tsum_add ((hΨ_summ hc₂).const_smul b),
        (hΨ_summ hc₁).tsum_const_smul a, (hΨ_summ hc₂).tsum_const_smul b]
      calc x' + (a • ∑' k, c₁ k • (v k - x') + b • ∑' k, c₂ k • (v k - x'))
        _ = (a + b) • x' + a • ∑' k, c₁ k • (v k - x') + b • ∑' k, c₂ k • (v k - x') := by
          rw [hab, one_smul, add_assoc]
        _ = a • (x' + ∑' k, c₁ k • (v k - x')) + b • (x' + ∑' k, c₂ k • (v k - x')) := by module
    have hvV (k : ℕ) : v k ∈ V := ⟨Pi.single k 1, ⟨fun j ↦ by by_cases h : j = k <;> simp [h],
      fun N ↦ by by_cases hk : k < N <;> simp [hk]⟩, by
      simp only [Ψ]; rw [tsum_eq_single k (fun j hj ↦ by simp [Pi.single_eq_of_ne hj])]; simp⟩
    have hx'V : x' ∈ V := ⟨0, ⟨fun _ ↦ le_rfl, fun _ ↦ by simp⟩, by simp [Ψ]⟩
    have hV_mem : V ∈ NonemptyClosedConvexSets X := ⟨⟨x', hx'V⟩, hV_closed, hV_conv⟩
    have hw_sacp : HasTauFSACP .weak V (NonemptyFiniteSets X) familyCwm :=
      fun _ _ _ _ _ _ hv'V _ ↦
        isCompactTau_hasSubseqTau (isCompactTau_weak_iff.mpr hV_weak_comp) hv'V
    have happrox_V : IsApproxTauCompact .norm V :=
      isApproxTauCompact_norm_of_hasTauFSACP_singleton (hb V hV_mem hw_sacp) fun z ↦
        ⟨fun ψ ↦ ψ.nonneg _, fun ψ₁ ψ₂ a b ha hb _ ↦ by simp,
          ⟨fun ψ₁ ψ₂ hle ↦ hle ⟨z, mem_singleton z⟩, fun ψ₁ ψ₂ hlt ↦ hlt ⟨z, mem_singleton z⟩⟩⟩
    have hφV (y : X) (hy : y ∈ V) : φ y = 1 := by
      obtain ⟨c, hc, rfl⟩ := hy
      simp only [Ψ, map_add, φ.map_tsum (hΨ_summ hc), map_smul, map_sub, smul_eq_mul, hφx',
        hφv, sub_self, mul_zero, tsum_zero, add_zero]
    exact ⟨V, hx'V, hvV, hφV, happrox_V⟩

/-- **Theorem 2.9**: if `X` is a separable Banach space with the Namioka–Phelps property, then
for every weak-$*$ closed subspace $Y \subseteq X^*$, the triplet $(X^*, Y, \mathcal{F}(X^*))$
has norm-$\mathscr{F}_{cwmc}$-SACP. -/
theorem hasTauFSACP_norm_strongDual_of_separable_of_hasNamiokaPhelps
    [TopologicalSpace.SeparableSpace X] (hNP : HasNamiokaPhelps X)
    {Y : Submodule ℝ (StrongDual ℝ X)}
    (hY_closed : IsClosed (StrongDual.toWeakDual '' (Y : Set (StrongDual ℝ X)))) :
    HasTauFSACP .norm (Y : Set (StrongDual ℝ X))
      (NonemptyFiniteSets (StrongDual ℝ X)) familyCwmc := by
  intro F hF_mem hF f hf yn hynY hlim
  obtain ⟨hF_ne, hF_fin⟩ := hF_mem; have ⟨hf0, _, hf_wsm, hf_coer⟩ := hf
  obtain ⟨R, _, hR⟩ := exists_norm_le_of_tendsto_genRadius_of_isCoerciveFn hF_ne hF hf_coer hlim
  obtain ⟨w₀, _, φ, hφ, hφ_wstar⟩ := (WeakDual.isSeqCompact_closedBall ℝ X (0 : StrongDual ℝ X) R)
    (x := fun n ↦ StrongDual.toWeakDual (yn n)) fun n ↦ by
      simpa only [mem_preimage, StrongDual.toStrongDual_toWeakDual, mem_closedBall_zero_iff]
        using hR n
  let y₀ : StrongDual ℝ X := WeakDual.toStrongDual w₀
  have hφ_wstar' : Tendsto (fun k ↦ StrongDual.toWeakDual (yn (φ k))) atTop
      (𝓝 (StrongDual.toWeakDual y₀)) := by
    simpa only [y₀, WeakDual.toWeakDual_toStrongDual, Function.comp_def] using hφ_wstar
  have hy₀Y : y₀ ∈ Y := (StrongDual.toWeakDual (𝕜 := ℝ) (E := X)).injective.mem_set_image.mp
    (hY_closed.mem_of_tendsto hφ_wstar'
      (Eventually.of_forall fun k ↦ mem_image_of_mem _ (hynY (φ k))))
  have hfin_F : Finite F := hF_fin.to_subtype
  obtain ⟨μ, ψ, hψ, hμ⟩ := exists_subseq_tendsto_finite
    (fun t : F ↦ fun k ↦ ‖yn (φ k) - (t : StrongDual ℝ X)‖) fun t ↦
      ⟨R + ‖(t : StrongDual ℝ X)‖, fun k ↦ by
        rw [abs_of_nonneg (norm_nonneg _)]
        exact (norm_sub_le _ _).trans (add_le_add (hR (φ k)) le_rfl)⟩
  let σ : ℕ → ℕ := φ ∘ ψ; have hσ : StrictMono σ := hφ.comp hψ
  have hσ_wstar : Tendsto (fun k ↦ StrongDual.toWeakDual (yn (σ k))) atTop
      (𝓝 (StrongDual.toWeakDual y₀)) := hφ_wstar'.comp hψ.tendsto_atTop
  have hσ_rad : Tendsto (fun k ↦ genRadius f (yn (σ k)) hF) atTop
      (𝓝 (restrictedRad (Y : Set (StrongDual ℝ X)) f hF)) := hlim.comp hσ.tendsto_atTop
  let φ_lim : BoundedNonnegFn F :=
    { toFun := μ, nonneg' := fun t ↦ ge_of_tendsto' (hμ t) fun _ ↦ norm_nonneg _,
      bddAbove' := (finite_range μ).bddAbove }
  have hle_μ (t : F) : ‖y₀ - (t : StrongDual ℝ X)‖ ≤ μ t := by
    refine ContinuousLinearMap.opNorm_le_bound _ (φ_lim.nonneg t) fun x ↦ ?_
    have heval : Tendsto (fun k ↦ |(yn (σ k) - (t : StrongDual ℝ X)) x|) atTop
        (𝓝 |(y₀ - (t : StrongDual ℝ X)) x|) :=
      ((Tendsto.sub (((WeakBilin.eval_continuous (topDualPairing ℝ X) x).tendsto _).comp hσ_wstar)
        tendsto_const_nhds :
        Tendsto (fun k ↦ yn (σ k) x - (t : StrongDual ℝ X) x) atTop _)).abs
    exact le_of_tendsto_of_tendsto' heval ((hμ t).mul tendsto_const_nhds) fun k ↦
      (yn (σ k) - (t : StrongDual ℝ X)).le_opNorm x
  have hf_φ_lim : f φ_lim = restrictedRad (Y : Set (StrongDual ℝ X)) f hF :=
    tendsto_nhds_unique (tendsto_genRadius_of_tendsto_distProfile hF_ne hF_fin hF
      (familyCwm_subset_familyCm (familyCwmc_subset_familyCwm hf)) (fun k ↦ hR (σ k)) hμ) hσ_rad
  have hy₀_rad : genRadius f y₀ hF = restrictedRad (Y : Set (StrongDual ℝ X)) f hF :=
    le_antisymm (by rw [← hf_φ_lim]; exact hf_wsm.1 hle_μ) (restrictedRad_le_genRadius hf0 hF hy₀Y)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : F, ‖y₀ - (t₀ : StrongDual ℝ X)‖ = μ t₀ := by
    by_contra hnot_eq; push Not at hnot_eq
    have hstrict := hf_wsm.2 (φ₁ := distProfile y₀ hF) (φ₂ := φ_lim)
      fun t : F ↦ lt_of_le_of_ne (hle_μ t) (hnot_eq t)
    change genRadius f y₀ hF < f φ_lim at hstrict; linarith [hy₀_rad, hf_φ_lim]
  let zk : ℕ → StrongDual ℝ X := fun k ↦ yn (σ k) - (t₀ : StrongDual ℝ X)
  let z₀ : StrongDual ℝ X := y₀ - (t₀ : StrongDual ℝ X)
  have hzk_norm : Tendsto (fun k ↦ ‖zk k‖) atTop (𝓝 ‖z₀‖) := by
    simpa only [zk, z₀, ht₀, σ, Function.comp_apply] using hμ t₀
  have hzk_tend : Tendsto zk atTop (𝓝 z₀) := by
    by_cases hz₀ : z₀ = 0
    · rw [hz₀] at hzk_norm ⊢; rw [norm_zero] at hzk_norm
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hzk_norm
    · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀
      obtain ⟨N, hN⟩ := eventually_atTop.mp
        (hzk_norm.eventually (Ioi_mem_nhds (half_lt_self hz₀_pos)))
      have hpos (k : ℕ) : 0 < ‖zk (k + N)‖ :=
        lt_trans (half_pos hz₀_pos) (hN _ (Nat.le_add_left N k))
      let wk : ℕ → StrongDual ℝ X := fun k ↦ ‖zk (k + N)‖⁻¹ • zk (k + N)
      let w₀' : StrongDual ℝ X := ‖z₀‖⁻¹ • z₀
      have hwk_norm (k : ℕ) : ‖wk k‖ = 1 := by simp [wk, norm_smul, inv_mul_cancel₀ (hpos k).ne']
      have hw₀'_norm : ‖w₀'‖ = 1 := by simp [w₀', norm_smul, inv_mul_cancel₀ hz₀_pos.ne']
      have hzk_wstar : Tendsto (fun k ↦ StrongDual.toWeakDual (zk k)) atTop
          (𝓝 (StrongDual.toWeakDual z₀)) := by
        simpa only [zk, z₀, map_sub] using
          hσ_wstar.sub (tendsto_const_nhds (x := StrongDual.toWeakDual (t₀ : StrongDual ℝ X)))
      have hwk_wstar : Tendsto (fun k ↦ StrongDual.toWeakDual (wk k)) atTop
          (𝓝 (StrongDual.toWeakDual w₀')) := by
        simpa only [wk, w₀', map_smul, Function.comp_apply] using
          ((hzk_norm.comp (tendsto_add_atTop_nat N)).inv₀ hz₀_pos.ne').smul
            (hzk_wstar.comp (tendsto_add_atTop_nat N))
      exact (tendsto_add_atTop_iff_nat N).mp (by
        simpa [wk, w₀', smul_smul, mul_inv_cancel₀ (hpos _).ne', mul_inv_cancel₀ hz₀_pos.ne'] using
          (hzk_norm.comp (tendsto_add_atTop_nat N)).smul (hNP w₀' wk hw₀'_norm hwk_norm hwk_wstar))
  have hσ_lim : Tendsto (yn ∘ σ) atTop (𝓝 y₀) := by
    simpa [Function.comp_def, zk, z₀] using
      hzk_tend.add (tendsto_const_nhds (x := (t₀ : StrongDual ℝ X)))
  exact ⟨y₀, hy₀Y, σ, hσ, tendstoTau_norm_iff.mpr hσ_lim⟩

end ReflexiveKadecKleeAndDual

end Papers.arxiv_2501_03347
